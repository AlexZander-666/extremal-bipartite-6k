import Multi45
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Shared arguments for the standard graph and the boundary family -/

namespace Problem45.Block
open Finset
variable {m k : ℕ} {G : Graph m} {H : Finset (Fin m)}

/-- A complete high-to-low block and the required neighborhood of each low vertex. -/
structure Shape (k : ℕ) (H : Finset (Fin m)) (G : Graph m) : Prop where
  high : ∀ i ∈ H, G i = Hᶜ
  low : ∀ i ∉ H, H ⊆ G i ∧ i ∈ G i ∧ (G i).card = k+1

/-- Swap the two parts. -/
def flipGraph (G : Graph m) : Graph m := fun j ↦ univ.filter fun i ↦ j ∈ G i

@[simp] theorem mem_flip (i j : Fin m) : i ∈ flipGraph G j ↔ j ∈ G i := by
  simp [flipGraph]

@[simp] theorem flip_delete (G : Graph m) (i j : Fin m) :
    delete (flipGraph G) j i = flipGraph (delete G i j) := by
  funext x
  ext y
  by_cases hx : x = j <;> by_cases hy : y = i <;> simp [delete, hx, hy]

theorem edge_count (shape : Shape k H G) :
    size G = (H.card + (k+1)) * (m-H.card) := by
  unfold size
  rw [← sum_add_sum_compl H]
  have h₁ : (∑ i ∈ H, (G i).card) = H.card * (m-H.card) := by
    calc
      _ = ∑ _i ∈ H, (m-H.card) := by
        apply sum_congr rfl
        intro i hi
        rw [shape.high i hi, card_compl, Fintype.card_fin]
      _ = _ := by simp
  have h₂ : (∑ i ∈ Hᶜ, (G i).card) = (m-H.card) * (k+1) := by
    calc
      _ = ∑ _i ∈ Hᶜ, (k+1) := by
        apply sum_congr rfl
        intro i hi
        exact (shape.low i (mem_compl.mp hi)).2.2
      _ = _ := by simp [card_compl]
  rw [h₁, h₂, Nat.add_mul, Nat.mul_comm (k+1)]

theorem connected (shape : Shape k H G) (hp : 0 < H.card) (ht : H.card < m) :
    Connected G := by
  obtain ⟨a,ha⟩ := card_pos.mp hp
  have hc : 0 < Hᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨b,hb⟩ := card_pos.mp hc
  have lowb := shape.low b (mem_compl.mp hb)
  apply connected_of_hub G b
  · intro x
    by_cases hx : x ∈ H
    · exact ⟨b,lowb.2.1, by rw [shape.high x hx]; exact hb⟩
    · exact ⟨a,lowb.1 ha,(shape.low x hx).1 ha⟩
  · intro y
    by_cases hy : y ∈ H
    · exact ⟨b,lowb.1 hy⟩
    · exact ⟨y,(shape.low y hy).2.1⟩

/-- After an edge at a low vertex is erased, match all its remaining neighbors using
only the two complete blocks. The two possible target sets have enough room by Hall. -/
theorem block_low (shape : Shape k H G) (hk : k+1 ≤ H.card+H.card)
    (hr : H.card+k+1 ≤ m) (i j : Fin m) (hi : i ∉ H) (hj : j ∈ G i) :
    ∃ l r : Fin k → Fin m, Matching (delete G i j) l r ∧ Blocks (delete G i j) l r (.inl i) := by
  have deg := (shape.low i hi).2.2
  let s := (G i).erase j
  have cs : s.card = k := by simp [s, card_erase_of_mem hj, deg]
  let e : Fin k ≃ ↥s := (equivFinOfCardEq cs).symm
  let r := fun a ↦ (e a).val
  have rinj : Function.Injective r :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  have rs (a) : r a ∈ G i := (mem_erase.mp (e a).property).2
  let T := Hᶜ.erase i
  have big : k ≤ T.card := by
    rw [show T = Hᶜ.erase i from rfl, card_erase_of_mem (mem_compl.mpr hi),
      card_compl, Fintype.card_fin]
    omega
  let F := fun a ↦ if r a ∈ H then T else H
  have hall (u : Finset (Fin k)) : u.card ≤ (u.biUnion F).card := by
    by_cases hu : u.Nonempty
    · by_cases hex : ∃ a ∈ u, r a ∈ H
      · obtain ⟨a,ha,hra⟩ := hex
        have sub : T ⊆ u.biUnion F := fun y hy ↦
          mem_biUnion.mpr ⟨a,ha,by simpa [F,hra] using hy⟩
        exact (card_le_univ u).trans (by rw [Fintype.card_fin]; exact big.trans (card_le_card sub))
      · have no (a) (ha : a ∈ u) : r a ∉ H := fun hh ↦ hex ⟨a,ha,hh⟩
        have cap : u.card ≤ ((G i) \ H).card := by
          apply card_le_card_of_injOn r _ rinj.injOn
          intro a ha
          exact mem_sdiff.mpr ⟨rs a,no a ha⟩
        rw [card_sdiff_of_subset (shape.low i hi).1, deg] at cap
        obtain ⟨a,ha⟩ := hu
        have sub : H ⊆ u.biUnion F := fun y hy ↦
          mem_biUnion.mpr ⟨a,ha,by simpa [F,no a ha] using hy⟩
        exact le_trans (by omega : u.card ≤ H.card) (card_le_card sub)
    · rw [not_nonempty_iff_eq_empty.mp hu]
      simp
  obtain ⟨l,linj,lF⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  have fits (a) : l a ≠ i ∧ r a ∈ G (l a) := by
    have h := lF a
    unfold F at h
    split at h
    next hy =>
      obtain ⟨hne,hlo⟩ := mem_erase.mp h
      exact ⟨hne,(shape.low _ (mem_compl.mp hlo)).1 hy⟩
    next hy =>
      have hne : l a ≠ i := by rintro he; exact hi (he ▸ h)
      exact ⟨hne, by rw [shape.high _ h]; exact mem_compl.mpr hy⟩
  refine ⟨l,r,⟨linj,rinj,?_⟩,fun a ↦ (fits a).1,?_⟩
  · intro a
    simpa [delete, (fits a).1] using (fits a).2
  · intro y hy
    have hys : y ∈ s := by simpa [s, delete] using hy
    exact ⟨e.symm ⟨y,hys⟩,congrArg Subtype.val (e.apply_symm_apply ⟨y,hys⟩)⟩

theorem minimal (shape : Shape k H G) (rev : Shape k H (flipGraph G))
    (hk : k+1 ≤ H.card+H.card) (hr : H.card+k+1 ≤ m) (exp : Expansion k G) :
    Minimal k G := by
  have conn := connected shape (by omega) (by omega)
  have h0 : Expansion 0 G := by
    intro s hs
    exact le_trans (by omega : min m (s.card+0) ≤ min m (s.card+k)) (exp _ hs)
  have empty : Matching G (Fin.elim0 : Fin 0 → Fin m) Fin.elim0 :=
    ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  obtain ⟨f,hf,hedge,_⟩ := extends_of_expansion h0 empty
  let l : Fin k → Fin m := Fin.castLE (by omega)
  have hinj : Function.Injective l := fun _ _ h ↦ Fin.ext (congrArg (@Fin.val m) h)
  refine ⟨⟨conn,by omega,⟨l,f ∘ l,hinj,hf.1.comp hinj,fun a ↦ hedge (l a)⟩,
    fun _ _ h ↦ extends_of_expansion exp h⟩,?_⟩
  intro i j hj
  by_cases hi : i ∈ H
  · have hj' : j ∉ H := mem_compl.mp (shape.high i hi ▸ hj)
    obtain ⟨l',r',hm,hb⟩ := block_low rev hk hr j i hj' (mem_flip _ _ |>.mpr hj)
    rw [flip_delete] at hm hb
    have match' : Matching (delete G i j) r' l' :=
      ⟨hm.2.1,hm.1,fun a ↦ (mem_flip _ _).mp (hm.2.2 a)⟩
    have block' : Blocks (delete G i j) r' l' (.inr j) :=
      ⟨hb.1,fun _ h ↦ hb.2 _ ((mem_flip _ _).mpr h)⟩
    exact not_extendable_of_block match' block'
  · obtain ⟨l',r',hm,hb⟩ := block_low shape hk hr i j hi hj
    exact not_extendable_of_block hm hb

end Problem45.Block
