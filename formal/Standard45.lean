import Blocks45

/-! # Neighborhood growth and the full sufficient direction of the proposed equivalence -/
namespace Problem45.Block
open Finset
variable {m k t : ℕ} {G : Graph m} {H : Finset (Fin m)}

/-- When there is one fewer high vertex, one edge out of every proper nonempty low
index subset compensates for it. -/
theorem expansion (shape : Shape k H G) (hk : k ≤ H.card+1)
    (hr : H.card+k ≤ m-H.card)
    (out : H.card < k → ∀ s : Finset (Fin m), s.Nonempty → s ⊆ Hᶜ → s ≠ Hᶜ →
      ∃ i ∈ s, ∃ j ∈ G i, j ∉ H ∪ s) : Expansion k G := by
  intro s hs
  have row (i) (hi : i ∈ s) : G i ⊆ s.biUnion G := fun _ hj ↦ mem_biUnion.mpr ⟨i,hi,hj⟩
  have full (h : ∀ j, j ∈ s.biUnion G) :
      min m (s.card + k) ≤ (s.biUnion G).card := by
    rw [eq_univ_of_forall h, card_univ, Fintype.card_fin]
    exact Nat.min_le_left _ _
  by_cases hh : ∃ x ∈ s, x ∈ H
  · obtain ⟨x,hx,hxH⟩ := hh
    have sub : Hᶜ ⊆ s.biUnion G := (shape.high x hxH) ▸ row x hx
    by_cases hl : ∃ i ∈ s, i ∉ H
    · obtain ⟨i,hi,hlo⟩ := hl
      apply full
      intro j
      by_cases hj : j ∈ H
      · exact row i hi ((shape.low i hlo).1 hj)
      · exact sub (mem_compl.mpr hj)
    · have ss : s ⊆ H := by
        intro i hi
        by_contra hn
        exact hl ⟨i,hi,hn⟩
      have hbig := card_le_card sub
      rw [card_compl, Fintype.card_fin] at hbig
      have hsmall := card_le_card ss
      omega
  · have low (x) (hx : x ∈ s) : x ∉ H := fun e ↦ hh ⟨x,hx,e⟩
    have ss : s ⊆ Hᶜ := fun x hx ↦ mem_compl.mpr (low x hx)
    obtain ⟨x,hx⟩ := hs
    have sub : H ∪ s ⊆ s.biUnion G := union_subset
      (Subset.trans (shape.low x (low x hx)).1 (row x hx))
      (fun i hi ↦ row i hi (shape.low i (low i hi)).2.1)
    by_cases hall : s = Hᶜ
    · apply full
      intro j
      apply sub
      rw [hall]
      simp
    have dis : Disjoint H s := disjoint_left.mpr fun i hi his ↦ low i his hi
    by_cases lt : H.card < k
    · obtain ⟨i,hi,j,hj,hout⟩ := out lt s ⟨x,hx⟩ ss hall
      have gt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨j,row i hi hj,hout⟩)
      rw [card_union_of_disjoint dis] at gt
      omega
    · have b := card_le_card sub
      rw [card_union_of_disjoint dis] at b
      omega

/-- Initial segment of high indices on each shore. -/
def highs (m t : ℕ) : Finset (Fin m) := univ.filter fun i ↦ i.val < t

@[simp] theorem mem_highs {i : Fin m} : i ∈ highs m t ↔ i.val < t := by simp [highs]

theorem high_count (h : t ≤ m) : (highs m t).card = t := by
  unfold highs
  rw [Fin.card_filter_val_lt, Nat.min_eq_right h]

theorem standard_shape (hm : k ≤ m) : Shape k (highs m k) (standard k m) := by
  have hc := high_count hm
  constructor
  · intro i hi
    ext j
    simp [standard, mem_highs.mp hi]
  · intro i hi
    have row : standard k m i = insert i (highs m k) := by
      ext j
      simp [standard, mt mem_highs.mpr hi, or_comm]
    rw [row]
    exact ⟨subset_insert _ _,mem_insert_self _ _,by rw [card_insert_of_notMem hi, hc]⟩

theorem standard_flip (k m : ℕ) : flipGraph (standard k m) = standard k m := by
  funext i
  ext j
  rw [mem_flip]
  simp only [standard, mem_filter, mem_univ, true_and]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi,hj,eq_comm] <;> omega

/-- All standard graphs in the range meet the specified bound and are minimal. -/
theorem standard_good (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    Minimal k (standard k m) ∧ size (standard k m) = (2*k+1)*(m-k) := by
  have le : k ≤ m := by omega
  have c := high_count le
  have shape := standard_shape le
  constructor
  · apply minimal shape
    · rw [standard_flip]; exact shape
    · omega
    · omega
    · apply expansion shape (by omega) (by omega)
      intro h
      omega
  · rw [edge_count shape, c, show k + (k+1) = 2*k+1 by omega]

theorem standard_bound (hk : 3 ≤ k) (hm : 3*k ≤ m) (v : Vertex m) :
    (nbr (standard k m) v).card ≤ m-k := by
  have le : k ≤ m := by omega
  have shape := standard_shape le
  have rows (i : Fin m) : (standard k m i).card ≤ m-k := by
    by_cases hi : i ∈ highs m k
    · rw [shape.high i hi, card_compl, Fintype.card_fin, high_count le]
    · rw [(shape.low i hi).2.2]
      omega
  cases v with
  | inl i => simpa only [nbr, card_image_of_injective _ Sum.inr_injective] using rows i
  | inr j =>
    change ((flipGraph (standard k m) j).image (Sum.inl : Fin m → Vertex m)).card ≤ m-k
    rw [standard_flip, card_image_of_injective _ Sum.inl_injective]
    exact rows j

end Problem45.Block
