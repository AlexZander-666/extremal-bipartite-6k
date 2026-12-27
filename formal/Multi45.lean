import Delete45

/-!
# A literal multigraph version

A matrix gives the number of edges at each pair of vertices. The edges joining i to j
are labeled by the natural numbers below the multiplicity. This keeps prescribed edge
labels, as well as both endpoints, when extending a matching. Deleting any one copy
reduces its multiplicity by one, with the remaining copies numbered consecutively.
-/

namespace Problem45.Multi
open Finset
variable {m k : ℕ}

/-- Finite loopless bipartite multigraph with m vertices on each shore. -/
abbrev Matrix (m : ℕ) := Fin m → Fin m → ℕ

/-- Underlying unweighted incidence. -/
def support (G : Matrix m) : Graph m := fun i ↦ univ.filter fun j ↦ 0 < G i j

/-- The same graph with unit multiplicities. -/
def unitGraph (G : Graph m) : Matrix m := fun i j ↦ if j ∈ G i then 1 else 0

/-- Multigraph size counts all copies. -/
def edgeCount (G : Matrix m) : ℕ := ∑ i, ∑ j, G i j

/-- Remove one of the parallel edges at (i,j). -/
def remove (G : Matrix m) (i j : Fin m) : Matrix m :=
  fun x y ↦ if x = i ∧ y = j then G x y - 1 else G x y

/-- Multiplicity between arbitrary vertices, in either order. -/
def mult (G : Matrix m) : Vertex m → Vertex m → ℕ
  | .inl i, .inr j => G i j
  | .inr j, .inl i => G i j
  | _, _ => 0

/-- Isomorphism for loopless multigraphs with no requirement to preserve either part. -/
def Iso (G H : Matrix m) : Prop :=
  ∃ f : Equiv.Perm (Vertex m), ∀ x y, mult G x y = mult H (f x) (f y)

/-- The label c a selects a specific copy of the edge with ends l a and r a. -/
def Match (G : Matrix m) (l r : Fin k → Fin m) (c : Fin k → ℕ) : Prop :=
  Function.Injective l ∧ Function.Injective r ∧ ∀ a, c a < G (l a) (r a)

/-- Both the prescribed endpoints and the individual edge labels must be retained. -/
def Completion (G : Matrix m) (l r : Fin k → Fin m) (c : Fin k → ℕ) : Prop :=
  ∃ (f : Fin m → Fin m) (d : Fin m → ℕ), Function.Bijective f ∧
    (∀ i, d i < G i (f i)) ∧ ∀ a, f (l a) = r a ∧ d (l a) = c a

/-- Extendability in the multigraph domain. -/
def Good (k : ℕ) (G : Matrix m) : Prop :=
  Connected (support G) ∧ 2*k+2 ≤ 2*m ∧
    (∃ (l r : Fin k → Fin m) (c : Fin k → ℕ), Match G l r c) ∧
    ∀ (l r : Fin k → Fin m) (c : Fin k → ℕ), Match G l r c → Completion G l r c

/-- Minimal extension, requiring loss of extendability at every present edge pair. -/
def EdgeMinimal (k : ℕ) (G : Matrix m) : Prop :=
  Good k G ∧ ∀ i j, 0 < G i j → ¬ Good k (remove G i j)

/-- The universal biconditional including graphs with multiple edges. -/
def Claim : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 3*k ≤ m → ∀ G : Matrix m, EdgeMinimal k G →
    (edgeCount G = (2*k+1)*(m-k) ↔ Iso G (unitGraph (standard k m)))

@[simp] theorem mem_support (G : Matrix m) (i j : Fin m) : j ∈ support G i ↔ 0 < G i j := by
  simp [support]

@[simp] theorem support_unit (G : Graph m) : support (unitGraph G) = G := by
  funext i
  ext j
  by_cases h : j ∈ G i <;> simp [unitGraph, h]

theorem forget {G : Matrix m} {l r : Fin k → Fin m} {c : Fin k → ℕ}
    (h : Match G l r c) : Matching (support G) l r :=
  ⟨h.1, h.2.1, fun a ↦ (mem_support _ _ _).mpr (Nat.zero_le _ |>.trans_lt (h.2.2 a))⟩

theorem choose_zero {G : Matrix m} {l r : Fin k → Fin m}
    (h : Matching (support G) l r) : Match G l r (fun _ ↦ 0) :=
  ⟨h.1, h.2.1, fun a ↦ (mem_support _ _ _).mp (h.2.2 a)⟩

/-- Passing to the support does not weaken the quantifier over prescribed copies. -/
theorem good_iff (G : Matrix m) : Good k G ↔ Extendable k (support G) := by
  constructor
  · rintro ⟨hc,ho,⟨l,r,c,hm⟩,ha⟩
    refine ⟨hc, ho, ⟨l,r,forget hm⟩, ?_⟩
    intro l' r' hm'
    obtain ⟨f,d,hf,hd,he⟩ := ha l' r' _ (choose_zero hm')
    refine ⟨f,hf,?_,fun a ↦ (he a).1⟩
    exact fun i ↦ (mem_support _ _ _).mpr ((Nat.zero_le _).trans_lt (hd i))
  · rintro ⟨hc,ho,⟨l,r,hm⟩,ha⟩
    refine ⟨hc, ho, ⟨l,r,_,choose_zero hm⟩, ?_⟩
    intro l' r' c h
    obtain ⟨f,hf,hg,he⟩ := ha l' r' (forget h)
    let d (i : Fin m) := if hi : ∃ a, l' a = i then c hi.choose else 0
    have keep (a) : d (l' a) = c a := by
      have hmem : ∃ b, l' b = l' a := ⟨a,rfl⟩
      dsimp [d]
      rw [dif_pos hmem, h.1 hmem.choose_spec]
    refine ⟨f,d,hf,?_,fun a ↦ ⟨he a,keep a⟩⟩
    intro i
    by_cases hi : ∃ a, l' a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [keep, he]
      exact h.2.2 a
    · simpa [d, hi] using (mem_support _ _ _).mp (hg i)

/-- A minimal graph can have no parallel pair. -/
theorem simple {G : Matrix m} (h : EdgeMinimal k G) (i j : Fin m) : G i j ≤ 1 := by
  by_contra hn
  have gt : 1 < G i j := Nat.lt_of_not_ge hn
  have same : support (remove G i j) = support G := by
    funext x
    ext y
    by_cases hxy : x = i ∧ y = j
    · obtain ⟨rfl,rfl⟩ := hxy
      simp [remove, Nat.zero_lt_of_lt gt, Nat.sub_pos_of_lt gt]
    · simp [remove, hxy]
  apply h.2 i j (Nat.zero_lt_of_lt gt)
  rw [good_iff, same]
  exact (good_iff _).mp h.1

theorem support_remove (G : Graph m) (i j : Fin m) :
    support (remove (unitGraph G) i j) = delete G i j := by
  funext x
  ext y
  by_cases hi : x = i
  · subst x
    by_cases hj : y = j
    · subst y
      by_cases he : j ∈ G i <;> simp [delete, remove, unitGraph, he]
    · by_cases he : y ∈ G i <;> simp [delete, remove, unitGraph, hj, he]
  · by_cases he : y ∈ G x <;> simp [delete, remove, unitGraph, hi, he]

theorem minimal_unit {G : Graph m} (h : Minimal k G) : EdgeMinimal k (unitGraph G) := by
  constructor
  · rw [good_iff, support_unit]
    exact h.1
  · intro i j he
    have he' := (mem_support _ _ _).mpr he
    rw [support_unit] at he'
    rw [good_iff, support_remove]
    exact h.2 i j he'

theorem unit_size (G : Graph m) : edgeCount (unitGraph G) = size G := by
  unfold edgeCount unitGraph size
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp

theorem adj_iff (G : Matrix m) (x y : Vertex m) : Adj (support G) x y ↔ 0 < mult G x y := by
  cases x <;> cases y <;> simp [Adj, mult]

theorem iso_support {G H : Matrix m} (h : Iso G H) : Isomorphic (support G) (support H) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun x y ↦ by rw [adj_iff, adj_iff, hf]⟩

/-- The witness lies in the explicitly labeled multigraph domain as well. -/
theorem witness : EdgeMinimal 3 (unitGraph ring) ∧ edgeCount (unitGraph ring) = 42 ∧
    ¬ Iso (unitGraph ring) (unitGraph (standard 3 9)) := by
  refine ⟨minimal_unit ring_minimal, (unit_size _).trans size_ring, ?_⟩
  intro hiso
  have h := iso_support hiso
  rw [support_unit, support_unit] at h
  exact not_standard h

/-- The question as stated is false. -/
theorem refutation : ¬ Claim := by
  intro h
  exact witness.2.2 ((h 3 9 le_rfl le_rfl _ witness.1).mp witness.2.1)

end Problem45.Multi
