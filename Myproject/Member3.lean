-- member 3 Peerawit Suriya
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic
local allow_unused_tactic Lean.Parser.Tactic.done
set_option linter.style.emptyLine false

open SimpleGraph
--check and print
#check Walk.take
#check Walk.drop
#check Walk.reverse
#check Walk.cons
#check Walk.append
#print Walk.IsHamiltonian

#check Walk.support
#check Walk.support_append
#check Walk.support_cons
#check Walk.support_take
#check Walk.support_reverse

#check Walk.drop_support_eq_support_drop_min
#check List.reverse_perm
#check List.Perm.append_left
#check List.Perm.count_eq
#check List.take_append_drop
#check Walk.IsHamiltonian.length_eq
#check Walk.IsHamiltonian.isPath
#check Walk.isPath_copy
#check Walk.isCycle_iff_isPath_tail_and_le_length
#check Walk.isHamiltonianCycle_iff_isCycle_and_length_eq

namespace TeamOre

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V)

-- Lemma 3.1 construct hamiltonian cycle
theorem cycle_construction
    {x y : V}
    (p : H.Walk x y)
    (hp : p.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V)
    (j : ℕ)
    (hj1 : 1 ≤ j)
    (hj2 : j ≤ p.length)
    (hx : H.Adj x (p.getVert j))
    (hy : H.Adj (p.getVert (j - 1)) y) :
    H.IsHamiltonian := by

  --construct new walk
  --construct the first part of new walk
  let p1 : H.Walk x (p.getVert (j - 1)) :=
    p.take (j - 1)
  --construct the second part
  let p2 : H.Walk y (p.getVert j) :=
    (p.drop j).reverse
  let p3 : H.Walk (p.getVert (j - 1)) (p.getVert j) :=
    Walk.cons hy p2
  --join p1 and p3 together
  let q : H.Walk x (p.getVert j) :=
    p1.append p3

  --have hq : q.IsHamiltonian := by
    --exact hp
  --the problem here is lean does not know that q is hamiltonian

  --need to describe the support of q
  have hs : q.support =
      p.support.take j ++ (p.support.drop j).reverse := by
    --simp [q, p1, p2, p3]
    simp only[q, p1, p2, p3]
    rw [Walk.support_append]
    rw [Walk.support_cons]
    rw [List.tail]
    rw [Walk.support_take]
    rw [Walk.support_reverse]
    rw [Walk.drop_support_eq_support_drop_min]
    rw [Nat.min_eq_left hj2]
    --simplify j - 1 + 1 term
    have hj : j - 1 + 1 = j := by
      -- simp
      exact Nat.sub_add_cancel hj1
    rw [hj]
    done

  --we will show that q.support = permutation of p.support
  have hperm : q.support.Perm p.support := by
    rw [hs]
    --lemma showing that reversing a list preserves its elements
    have hreverse : (p.support.drop j).reverse.Perm (p.support.drop j) := by
      exact List.reverse_perm (p.support.drop j)
  -- append the first part
    have happend : (p.support.take j ++ (p.support.drop j).reverse).Perm
      (p.support.take j ++ p.support.drop j) := by
      apply List.Perm.append_left
      exact hreverse
    -- exact happend
    rw [List.take_append_drop] at happend
    exact happend
    done

  --we now show that q is hamiltonian path
  have hq : q.IsHamiltonian := by
    -- exact hp
    rw [Walk.IsHamiltonian] at hp
    rw [Walk.IsHamiltonian]
    intro v
    -- exact hp v
    --use the fact that permutations preserve counts
    rw [hperm.count_eq v]
    exact hp v
    done

  -- now we will construct hamiltonian cycle
  --reverse the direction of the closing edge
  have hx' : H.Adj (p.getVert j) x := by
    apply H.adj_symm
    exact hx
  --construct closed walk
  let c : H.Walk (p.getVert j) (p.getVert j) :=
    Walk.cons hx' q
  --calculating the length of closed walk
  have hlen : c.length = Fintype.card V := by
    have hqLength := hq.length_eq
    simp only [c, Walk.length_cons]
    grind
    done
  --show that the closed walk is a cycle
  have hc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · have hqPath : q.IsPath := by
        exact hq.isPath
      simp only [c, Walk.tail_cons]
      -- exact hqPath
      -- simpa using hqPath
      --need to deal with Walk.copy
      exact (Walk.isPath_copy q _ _).2 hqPath
    · grind
    done
  --Show that the cycle is Hamiltonian
  have hcHam : c.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    constructor
    · exact hc
    · exact hlen
    done

  --conclude that H is Hamiltonian
  -- exact hcHam
  unfold SimpleGraph.IsHamiltonian
  intro hV
  refine ⟨p.getVert j, c, ?_⟩
  exact hcHam
  done

-- Lemma 3.2
theorem no_cross_edges
    {x y : V}
    (p : H.Walk x y)
    (hp : p.IsHamiltonian)
    (hn : 3 ≤ Fintype.card V)
    (hH : ¬ H.IsHamiltonian)
    (j : ℕ)
    (hj1 : 1 ≤ j)
    (hj2 : j ≤ p.length) :
    ¬ (H.Adj x (p.getVert j) ∧
       H.Adj (p.getVert (j - 1)) y) := by
  contrapose hH
  exact cycle_construction H p hp hn j hj1 hj2 hH.1 hH.2
  done

end TeamOre
