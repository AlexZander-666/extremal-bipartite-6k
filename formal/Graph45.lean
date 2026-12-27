import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Problem 45. Incidence formulation for a simple counterexample.

The two parts are disjoint copies of Fin m. A size k matching is an enumeration by
Fin k of edges with both coordinate maps injective. A perfect matching is a bijection
of the parts respecting incidence. Isomorphisms below need not preserve the parts.
-/

namespace Problem45
open Finset
variable {m k : ℕ}

/-- The row at a left vertex lists exactly its right neighbors. -/
abbrev Graph (m : ℕ) := Fin m → Finset (Fin m)

/-- The two copies of the index set are disjoint. -/
abbrev Vertex (m : ℕ) := Fin m ⊕ Fin m

/-- Undirected incidence, with no loops or edges inside a part. -/
def Adj (G : Graph m) : Vertex m → Vertex m → Prop
  | .inl i, .inr j => j ∈ G i
  | .inr j, .inl i => j ∈ G i
  | _, _ => False

/-- Connectivity by finite walks. -/
def Connected (G : Graph m) : Prop :=
  ∀ x y, Relation.ReflTransGen (Adj G) x y

/-- An ordinary graph isomorphism may exchange the parts. -/
def Isomorphic (G H : Graph m) : Prop :=
  ∃ f : Equiv.Perm (Vertex m), ∀ x y, Adj G x y ↔ Adj H (f x) (f y)

/-- Number of edges, counting once on the left. -/
def size (G : Graph m) : ℕ := ∑ i, (G i).card

/-- Delete a single edge, leaving the vertex sets unchanged. -/
def delete (G : Graph m) (i j : Fin m) : Graph m :=
  fun x ↦ if x = i then (G x).erase j else G x

/-- Every edge of the matching is present and the endpoints are all disjoint. -/
def Matching (G : Graph m) (l r : Fin k → Fin m) : Prop :=
  Function.Injective l ∧ Function.Injective r ∧ ∀ a, r a ∈ G (l a)

/-- A perfect matching including the given matching. -/
def Extends (G : Graph m) (l r : Fin k → Fin m) : Prop :=
  ∃ f : Fin m → Fin m, Function.Bijective f ∧ (∀ x, f x ∈ G x) ∧ ∀ a, f (l a) = r a

/-- All four clauses of extendability, including existence. -/
def Extendable (k : ℕ) (G : Graph m) : Prop :=
  Connected G ∧ 2*k+2 ≤ 2*m ∧ (∃ l r : Fin k → Fin m, Matching G l r) ∧
    ∀ l r : Fin k → Fin m, Matching G l r → Extends G l r

/-- Edge minimality, with no deletion excluded. -/
def Minimal (k : ℕ) (G : Graph m) : Prop :=
  Extendable k G ∧ ∀ i, ∀ j ∈ G i, ¬ Extendable k (delete G i j)

/-- Two opposite K_{k,m-k} blocks and an identity matching between large parts. -/
def standard (k m : ℕ) : Graph m :=
  fun i ↦ univ.filter fun j ↦ if i.val < k then k ≤ j.val else j.val < k ∨ j = i

/-- The proposed universal assertion on the simple subdomain. -/
def Uniqueness : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → 3*k ≤ m → ∀ G : Graph m, Minimal k G →
    (size G = (2*k+1)*(m-k) ↔ Isomorphic G (standard k m))

/-- The saturated form of the bipartite expansion inequality. -/
def Expansion (k : ℕ) (G : Graph m) : Prop :=
  ∀ s : Finset (Fin m), s.Nonempty → min m (s.card+k) ≤ (s.biUnion G).card

/-- Force the matched rows to use their prescribed columns. -/
theorem extends_of_expansion {G : Graph m} (exp : Expansion k G)
    {l r : Fin k → Fin m} (h : Matching G l r) : Extends G l r := by
  obtain ⟨hl, hr, he⟩ := h
  let L := univ.image l
  let F : Graph m := fun x ↦ if x ∈ L then
    (univ.filter fun a ↦ l a = x).image r else G x
  have Lcard : L.card = k := by
    unfold L
    rw [card_image_of_injective _ hl, card_univ, Fintype.card_fin]
  have fixed (a : Fin k) : F (l a) = {r a} := by
    have ha : l a ∈ L := mem_image.mpr ⟨a, mem_univ _, rfl⟩
    ext y
    simp [F, ha, hl.eq_iff]
    exact eq_comm
  have hall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion F).card := by
    intro s
    by_cases hfree : (s \ L).Nonempty
    · have sub : (s \ L).biUnion G ⊆ s.biUnion F := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
        obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
        exact mem_biUnion.mpr ⟨x, hs, by simpa [F, hn] using hxy⟩
      refine le_trans (Nat.le_min.mpr ⟨?_, ?_⟩) ((exp _ hfree).trans (card_le_card sub))
      · simpa using card_le_univ s
      · have hi := card_le_card (inter_subset_right (s₁ := s) (s₂ := L))
        rw [Lcard] at hi
        exact (card_sdiff_add_card_inter s L).symm.le.trans (Nat.add_le_add_left hi _)
    · let t := univ.filter fun a ↦ l a ∈ s
      have sub : s ⊆ t.image l := by
        intro x hx
        have hxL : x ∈ L := by
          by_contra hnot
          exact hfree ⟨x, mem_sdiff.mpr ⟨hx, hnot⟩⟩
        obtain ⟨a, _, rfl⟩ := mem_image.mp hxL
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      have sub' : t.image r ⊆ s.biUnion F := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨l a, (mem_filter.mp ha).2, by rw [fixed]; simp⟩
      calc
        s.card ≤ (t.image l).card := card_le_card sub
        _ = (t.image r).card := by rw [card_image_of_injective _ hl, card_image_of_injective _ hr]
        _ ≤ _ := card_le_card sub'
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  have prescribed (a) : f (l a) = r a := by simpa [fixed] using hf (l a)
  refine ⟨f, ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩, ?_, prescribed⟩
  intro x
  by_cases hx : x ∈ L
  · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact (prescribed a).symm ▸ he a
  · simpa [F, hx] using hf x

/-- A common neighbor with a fixed left vertex, plus no isolated right vertex, suffices. -/
theorem connected_of_hub (G : Graph m) (u : Fin m)
    (hub : ∀ x, ∃ y, y ∈ G u ∧ y ∈ G x) (cover : ∀ y, ∃ x, y ∈ G x) :
    Connected G := by
  let base : Vertex m := .inl u
  have reach (x : Fin m) : Relation.ReflTransGen (Adj G) base (.inl x) ∧
      Relation.ReflTransGen (Adj G) (.inl x) base := by
    obtain ⟨y, hy, hx⟩ := hub x
    constructor
    · exact .tail (.single (b := Sum.inr y) hy) hx
    · exact .tail (.single (b := Sum.inr y) hx) hy
  have all (v : Vertex m) : Relation.ReflTransGen (Adj G) base v ∧
      Relation.ReflTransGen (Adj G) v base := by
    cases v with
    | inl x => exact reach x
    | inr y =>
      obtain ⟨x, hx⟩ := cover y
      exact ⟨.tail (reach x).1 hx, .head (b := Sum.inl x) hx (reach x).2⟩
  exact fun x y ↦ (all x).2.trans (all y).1

/-- The chosen matching avoids a vertex but exhausts its neighbors. -/
def Blocks (G : Graph m) (l r : Fin k → Fin m) (v : Vertex m) : Prop :=
  match v with
  | .inl i => (∀ a, l a ≠ i) ∧ ∀ y ∈ G i, ∃ a, r a = y
  | .inr j => (∀ a, r a ≠ j) ∧ ∀ x, j ∈ G x → ∃ a, l a = x

/-- A matching blocking even one vertex cannot be part of a perfect matching. -/
theorem not_extendable_of_block {G : Graph m} {l r : Fin k → Fin m} {v : Vertex m}
    (hm : Matching G l r) (hb : Blocks G l r v) : ¬ Extendable k G := by
  intro he
  obtain ⟨f, hf, edges, inc⟩ := he.2.2.2 l r hm
  cases v with
  | inl i =>
    obtain ⟨a, ha⟩ := hb.2 (f i) (edges i)
    exact hb.1 a (hf.1 ((inc a).trans ha))
  | inr j =>
    obtain ⟨x, hx⟩ := hf.2 j
    obtain ⟨a, ha⟩ := hb.2 x (hx ▸ edges x)
    exact hb.1 a ((inc a).symm.trans ((congrArg f ha).trans hx))

/-- A finite neighbor list on the whole vertex type, for the isomorphism test. -/
def nbr (G : Graph m) : Vertex m → Finset (Vertex m)
  | .inl i => (G i).image Sum.inr
  | .inr j => (univ.filter fun i ↦ j ∈ G i).image Sum.inl

theorem mem_nbr (G : Graph m) (x y : Vertex m) : y ∈ nbr G x ↔ Adj G x y := by
  cases x <;> cases y <;> simp [nbr, Adj]

/-- A degree upper bound is inherited along every graph isomorphism. -/
theorem degree_bound {G H : Graph m} {d : ℕ} (iso : Isomorphic G H)
    (bound : ∀ v, (nbr H v).card ≤ d) (x : Vertex m) : (nbr G x).card ≤ d := by
  obtain ⟨f, hf⟩ := iso
  refine le_trans (card_le_card_of_injOn f ?_ f.injective.injOn) (bound (f x))
  intro y hy
  exact (mem_nbr H _ _).mpr ((hf x y).mp ((mem_nbr G _ _).mp hy))

end Problem45
