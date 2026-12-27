import Standard45

/-! # Counterexamples at every boundary m = 3k, k ≥ 3 -/

namespace Problem45.Family
open Finset Block
variable {m k t : ℕ}

/-- Cyclic successor on the tail t,...,m-1. -/
def forward (h : t+1 < m) (i : Fin m) : Fin m :=
  if hi : i.val + 1 < m then ⟨i.val+1,hi⟩ else ⟨t,by omega⟩

/-- Cyclic predecessor on the same tail. -/
def backward (h : t+1 < m) (i : Fin m) : Fin m :=
  if t < i.val then ⟨i.val-1,by omega⟩ else ⟨m-1,by omega⟩

/-- Use the identity and the given map for the two low-to-low edges. -/
def join (t : ℕ) (p : Fin m → Fin m) : Graph m := fun i ↦
  if i ∈ highs m t then (highs m t)ᶜ else insert (p i) (insert i (highs m t))

theorem shape (lt : t+1 < m) (p : Fin m → Fin m)
    (move : ∀ i, t ≤ i.val → t ≤ (p i).val ∧ p i ≠ i) :
    Shape (t+1) (highs m t) (join t p) := by
  constructor
  · intro i hi
    simp only [join, if_pos hi]
  · intro i hi
    have low := Nat.le_of_not_lt (mt mem_highs.mpr hi)
    obtain ⟨hp,hne⟩ := move i low
    have hn : p i ∉ insert i (highs m t) := by simp [hne,Nat.not_lt.mpr hp]
    simp only [join, if_neg hi]
    refine ⟨fun _ hx ↦ mem_insert_of_mem (mem_insert_of_mem hx),by simp,?_⟩
    rw [card_insert_of_notMem hn, card_insert_of_notMem hi, high_count (by omega : t ≤ m)]

theorem moves (h : t+1 < m) (i : Fin m) (hi : t ≤ i.val) :
    t ≤ (forward h i).val ∧ forward h i ≠ i := by
  unfold forward
  split <;> simp only [ne_eq, Fin.ext_iff] <;> omega

theorem back_moves (h : t+1 < m) (i : Fin m) (hi : t ≤ i.val) :
    t ≤ (backward h i).val ∧ backward h i ≠ i := by
  unfold backward
  split <;> simp only [ne_eq, Fin.ext_iff] <;> omega

theorem inverse (h : t+1 < m) (x y : Fin m) (hx : t ≤ x.val) (hy : t ≤ y.val) :
    y = forward h x ↔ x = backward h y := by
  unfold forward backward
  split <;> split <;> simp only [Fin.ext_iff] <;> omega

theorem reversed (h : t+1 < m) :
    flipGraph (join t (forward h)) = join t (backward h) := by
  funext i
  ext j
  rw [mem_flip]
  by_cases hi : i ∈ highs m t
  · by_cases hj : j ∈ highs m t <;> simp only [join, mem_compl, hj, hi,
      if_true, if_false, mem_insert]
    simp
  · by_cases hj : j ∈ highs m t
    · simp only [join,hj,hi,if_true,if_false,mem_compl,mem_insert]
      simp
    · have hlo := Nat.le_of_not_lt (mt mem_highs.mpr hi)
      have hro := Nat.le_of_not_lt (mt mem_highs.mpr hj)
      simp only [join,hi,hj,if_false,mem_insert,or_false,inverse h j i hro hlo]
      rw [eq_comm (a := i) (b := j)]

/-- A low index set closed under the cyclic successor contains every low index. -/
theorem closed_all (h : t+1 < m) (s : Finset (Fin m)) (hs : s.Nonempty)
    (ss : s ⊆ (highs m t)ᶜ) (cl : ∀ i ∈ s, forward h i ∈ s) : s = (highs m t)ᶜ := by
  have up (i : Fin m) (hi : i ∈ s) (j : Fin m) (ij : i.val ≤ j.val) : j ∈ s := by
    have climb (d : ℕ) (hd : i.val+d < m) : (⟨i.val+d,hd⟩ : Fin m) ∈ s := by
      induction d with
      | zero => exact hi
      | succ d ih =>
        have hd' : i.val+d < m := by omega
        have z := cl _ (ih hd')
        simp only [forward, dif_pos (show i.val+d+1 < m from hd)] at z
        simpa only [Nat.add_assoc] using z
    have z := climb (j.val-i.val) (by omega)
    simpa only [Nat.add_sub_of_le ij, Fin.eta] using z
  obtain ⟨x,hx⟩ := hs
  let top : Fin m := ⟨m-1,by omega⟩
  have last := up x hx top (by dsimp [top]; omega)
  have first : (⟨t,by omega⟩ : Fin m) ∈ s := by
    have lastStep := cl top last
    have hn : ¬ top.val + 1 < m := by dsimp [top]; omega
    simpa only [forward, dif_neg hn] using lastStep
  apply Subset.antisymm ss
  intro j hj
  exact up _ first j (Nat.le_of_not_lt (mt mem_highs.mpr (mem_compl.mp hj)))

theorem expands (h : t+1 < m) (hm : 3*(t+1) ≤ m) : Expansion (t+1) (join t (forward h)) := by
  have hc := high_count (by omega : t ≤ m)
  apply expansion (shape h _ (moves h)) (by omega) (by omega)
  intro _ s hs ss hne
  by_contra hn
  apply hne
  apply closed_all h s hs ss
  intro i hi
  have hi' := mem_compl.mp (ss hi)
  have hlo := (moves h i (Nat.le_of_not_lt (mt mem_highs.mpr hi'))).1
  by_contra hout
  apply hn
  refine ⟨i,hi,forward h i,?_,?_⟩
  · simp only [join, if_neg hi', mem_insert, true_or]
  · simp [hout,Nat.not_lt.mpr hlo]

/-- The boundary graph has k-1 high vertices on each side. -/
def exampleGraph (k : ℕ) (hk : 3 ≤ k) : Graph (3*k) :=
  join (k-1) (forward (show k-1+1 < 3*k by omega))

theorem boundary (hk : 3 ≤ k) :
    Minimal k (exampleGraph k hk) ∧
    size (exampleGraph k hk) = (2*k+1)*(3*k-k) ∧
    ¬ Isomorphic (exampleGraph k hk) (standard k (3*k)) := by
  have h : k-1+1 < 3*k := by omega
  have e : k-1+1 = k := by omega
  have hc := high_count (by omega : k-1 ≤ 3*k)
  have direct : Shape k (highs (3*k) (k-1)) (exampleGraph k hk) := by
    have f := shape h _ (moves h)
    rw [e] at f
    exact f
  have rev : Shape k (highs (3*k) (k-1)) (flipGraph (exampleGraph k hk)) := by
    have f := shape h _ (back_moves h)
    rw [e] at f
    unfold exampleGraph
    rw [reversed]
    exact f
  refine ⟨minimal direct rev (by omega) (by omega) ?_, ?_, ?_⟩
  · have f := expands h (by omega)
    rw [e] at f
    exact f
  · rw [edge_count direct,hc, show k-1+(k+1) = 3*k-k by omega,
        show 3*k-(k-1) = 2*k+1 by omega, Nat.mul_comm]
  · intro iso
    let z : Fin (3*k) := ⟨0,by omega⟩
    have hz : z ∈ highs (3*k) (k-1) := mem_highs.mpr (by dsimp [z]; omega)
    have deg := degree_bound iso (standard_bound hk le_rfl) (.inl z)
    simp only [nbr, card_image_of_injective _ Sum.inr_injective, direct.high z hz,
      card_compl, Fintype.card_fin, hc] at deg
    omega

/-- The abstract family specializes to the very same labeled rows as the finite check. -/
theorem agrees : exampleGraph 3 (by decide) = Problem45.ring := by
  funext i
  revert i
  decide +kernel

/-- Original domain, including edge labels and unrestricted isomorphisms. -/
theorem multigraph_boundary (hk : 3 ≤ k) :
    Multi.EdgeMinimal k (Multi.unitGraph (exampleGraph k hk)) ∧
    Multi.edgeCount (Multi.unitGraph (exampleGraph k hk)) = (2*k+1)*(3*k-k) ∧
    ¬ Multi.Iso (Multi.unitGraph (exampleGraph k hk)) (Multi.unitGraph (standard k (3*k))) := by
  obtain ⟨hm,he,hn⟩ := boundary hk
  refine ⟨Multi.minimal_unit hm,(Multi.unit_size _).trans he,?_⟩
  intro hiso
  apply hn
  simpa only [Multi.support_unit] using Multi.iso_support hiso

/-- The standard construction also belongs to the original domain for every allowed m. -/
theorem multigraph_standard (hk : 3 ≤ k) (hm : 3*k ≤ m) :
    Multi.EdgeMinimal k (Multi.unitGraph (standard k m)) ∧
    Multi.edgeCount (Multi.unitGraph (standard k m)) = (2*k+1)*(m-k) := by
  obtain ⟨h,e⟩ := standard_good hk hm
  exact ⟨Multi.minimal_unit h,(Multi.unit_size _).trans e⟩

/-- Failure for each k separately by specializing to its first allowed shore size. -/
theorem every_k (hk : 3 ≤ k) :
    ¬ (∀ m : ℕ, 3*k ≤ m → ∀ G : Multi.Matrix m, Multi.EdgeMinimal k G →
      (Multi.edgeCount G = (2*k+1)*(m-k) ↔ Multi.Iso G (Multi.unitGraph (standard k m)))) := by
  intro claim
  obtain ⟨hm,he,hn⟩ := multigraph_boundary hk
  exact hn ((claim (3*k) le_rfl _ hm).mp he)

end Problem45.Family
