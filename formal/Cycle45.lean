import Graph45

/-!
# The 18-vertex boundary example

Rows 0,1 meet columns 2 through 8. Each further row i meets 0,1,i and the
cyclic successor of i in 2,...,8. All decisions are checked by Lean's kernel.
-/

namespace Problem45
open Finset

/-- Successor on the seven low vertices. -/
def step (i : Fin 9) : Fin 9 := if i = 8 then 2 else i + 1

/-- Incidence of the two complete blocks and one 14-cycle. -/
def ring : Graph 9 := fun i ↦
  if i.val < 2 then {2,3,4,5,6,7,8} else {0,1,i,step i}

theorem size_ring : size ring = 42 := by decide +kernel

theorem connected_ring : Connected ring :=
  connected_of_hub ring 2 (by decide +kernel) (by decide +kernel)

theorem not_standard : ¬ Isomorphic ring (standard 3 9) := by
  intro h
  have bound : ∀ v, (nbr (standard 3 9) v).card ≤ 6 := by
    rintro (i | j)
    · revert i
      decide +kernel
    · revert j
      decide +kernel
  have hi : (nbr ring (.inl 0)).card = 7 := by decide +kernel
  exact (by decide : ¬ (7 ≤ 6)) (hi ▸ degree_bound h bound (.inl 0))

/-- Every low index occurs among the first seven iterates from any low index. -/
theorem orbit : ∀ x y : Fin 9, 2 ≤ x.val → 2 ≤ y.val →
    ∃ i : Fin 7, (step^[i.val]) x = y := by decide +kernel

theorem step_low : ∀ i : Fin 9, 2 ≤ i.val → 2 ≤ (step i).val := by decide +kernel

theorem high_row : ∀ i j : Fin 9, i.val < 2 → 2 ≤ j.val → j ∈ ring i := by
  decide +kernel

theorem high_degree : ∀ i : Fin 9, i.val < 2 → (ring i).card = 7 := by
  decide +kernel

theorem low_row (i : Fin 9) (hi : 2 ≤ i.val) : ring i = {0,1,i,step i} := by
  simp [ring, Nat.not_lt.mpr hi]

theorem small_index : ∀ i : Fin 9, i.val < 2 → i = 0 ∨ i = 1 := by decide +kernel

/-- A nonempty subset of the low indices either has an outgoing step or contains all
seven low indices. This avoids computing a powerset in the kernel. -/
theorem low_dichotomy (s : Finset (Fin 9)) (hs : s.Nonempty)
    (low : ∀ x ∈ s, 2 ≤ x.val) :
    (∃ i ∈ s, step i ∉ s) ∨ ∀ y : Fin 9, 2 ≤ y.val → y ∈ s := by
  by_cases h : ∃ i ∈ s, step i ∉ s
  · exact Or.inl h
  right
  obtain ⟨x, hx⟩ := hs
  have closed (i) (hi : i ∈ s) : step i ∈ s := by
    by_contra hn
    exact h ⟨i, hi, hn⟩
  have it (n : ℕ) : (step^[n]) x ∈ s := by
    induction n with
    | zero => exact hx
    | succ n hn =>
      rw [Function.iterate_succ_apply']
      exact closed _ hn
  intro y hy
  obtain ⟨i, rfl⟩ := orbit x y (low x hx) hy
  exact it i.val

/-- Neighborhood expansion for an arbitrary nonempty subset on the left. -/
theorem expansion_ring : Expansion 3 ring := by
  intro s hs
  have row (i) (hi : i ∈ s) : ring i ⊆ s.biUnion ring :=
    fun _ hj ↦ mem_biUnion.mpr ⟨i,hi,hj⟩
  have full (h : ∀ j : Fin 9, j ∈ s.biUnion ring) :
      min 9 (s.card+3) ≤ (s.biUnion ring).card := by
    rw [eq_univ_of_forall h, card_univ, Fintype.card_fin]
    exact Nat.min_le_left _ _
  by_cases h : ∃ i ∈ s, i.val < 2
  · obtain ⟨i, hi, hi'⟩ := h
    by_cases h' : ∃ x ∈ s, 2 ≤ x.val
    · obtain ⟨x, hx, hx'⟩ := h'
      apply full
      intro j
      by_cases hj : j.val < 2
      · apply row x hx
        rw [low_row x hx']
        rcases small_index j hj with rfl | rfl <;> simp
      · exact row i hi (high_row i j hi' (Nat.le_of_not_lt hj))
    · have sm : s ⊆ ({0,1} : Finset (Fin 9)) := by
        intro j hj
        have lt : j.val < 2 := Nat.lt_of_not_ge fun hge ↦ h' ⟨j,hj,hge⟩
        simpa using small_index j lt
      have cs : s.card ≤ 2 := (card_le_card sm).trans (by decide)
      have big := card_le_card (row i hi)
      rw [high_degree i hi'] at big
      have le : s.card + 3 ≤ 7 := (Nat.add_le_add_right cs 3).trans (by decide)
      exact (Nat.min_le_right _ _).trans (le.trans big)
  · have low (x) (hx : x ∈ s) : 2 ≤ x.val := Nat.le_of_not_lt fun e ↦ h ⟨x,hx,e⟩
    have same : s ⊆ s.biUnion ring := by
      intro x hx
      apply row x hx
      rw [low_row x (low x hx)]
      simp
    have small (j : Fin 9) (hj : j.val < 2) : j ∈ s.biUnion ring := by
      obtain ⟨x,hx⟩ := hs
      apply row x hx
      rw [low_row x (low x hx)]
      rcases small_index j hj with rfl | rfl <;> simp
    rcases low_dichotomy s hs low with ⟨i,hi,hn⟩ | hall
    · have hnbr : step i ∈ s.biUnion ring := by
        apply row i hi
        rw [low_row i (low i hi)]
        simp
      have sub := insert_subset (small 0 (by decide)) (insert_subset (small 1 (by decide))
        (insert_subset hnbr same))
      have a : (0 : Fin 9) ∉ s := fun h0 ↦ (by decide : ¬ 2 ≤ (0 : Fin 9).val) (low 0 h0)
      have b : (1 : Fin 9) ∉ s := fun h1 ↦ (by decide : ¬ 2 ≤ (1 : Fin 9).val) (low 1 h1)
      have hn0 : (0 : Fin 9) ≠ step i := by
        have hstep := step_low i (low i hi)
        intro eq
        rw [← eq] at hstep
        exact (by decide : ¬ 2 ≤ (0 : Fin 9).val) hstep
      have hn1 : (1 : Fin 9) ≠ step i := by
        have hstep := step_low i (low i hi)
        intro eq
        rw [← eq] at hstep
        exact (by decide : ¬ 2 ≤ (1 : Fin 9).val) hstep
      have ht := card_le_card sub
      rw [card_insert_of_notMem (by simp [hn0, a]), card_insert_of_notMem (by simp [hn1, b]),
        card_insert_of_notMem hn] at ht
      exact (Nat.min_le_right _ _).trans ht
    · apply full
      intro j
      by_cases hj : j.val < 2
      · exact small j hj
      · exact same (hall j (Nat.le_of_not_lt hj))

end Problem45
