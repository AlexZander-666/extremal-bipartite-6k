import Cycle45

/-!
# A direct obstruction after each edge deletion

Match the remaining neighbors of an endpoint of degree four but leave that endpoint
itself unmatched. The three cases distinguish which of the complete blocks or the
cycle contains the erased edge.
-/

namespace Problem45

/-- A convenient enumeration of the ends of a three-edge matching. -/
def triple (x y z : Fin 9) (a : Fin 3) : Fin 9 :=
  match a.val with
  | 0 => x
  | 1 => y
  | _ => z

theorem ring_extendable : Extendable 3 ring := by
  refine ⟨connected_ring, by decide, ⟨triple 2 3 4, triple 2 3 4, ?_⟩,
    fun _ _ h ↦ extends_of_expansion expansion_ring h⟩
  unfold Matching Function.Injective
  decide +kernel

/-- Predecessor on the seven low vertices. -/
def back (i : Fin 9) : Fin 9 := if i = 2 then 8 else i - 1

/-- The other high vertex, used only on indices zero and one. -/
def other (i : Fin 9) : Fin 9 := if i = 0 then 1 else 0

/-- Left ends of the obstructing matching for deletion of (i,j). -/
def L (i j : Fin 9) : Fin 3 → Fin 9 :=
  if i.val < 2 then triple (other i) j (back j)
  else if j.val < 2 then triple (step i) 0 1
  else triple (step i) (step (step i)) 0

/-- Right ends of the same matching. -/
def R (i j : Fin 9) : Fin 3 → Fin 9 :=
  if i.val < 2 then triple (step j) 0 1
  else if j.val < 2 then triple (other j) i (step i)
  else triple 0 1 (if i = j then step i else i)

/-- Choose a low endpoint even for edges in the first complete block. -/
def endpoint (i j : Fin 9) : Vertex 9 :=
  if i.val < 2 then .inr j else .inl i

theorem valid : ∀ i j, j ∈ ring i → Matching (delete ring i j) (L i j) (R i j) := by
  unfold Matching Function.Injective
  decide +kernel

private instance blocksDecidable {m k : ℕ} (G : Graph m) (l r : Fin k → Fin m)
    (v : Vertex m) : Decidable (Blocks G l r v) := by
  cases v <;> simp only [Blocks] <;> infer_instance

theorem exhausts : ∀ i j, j ∈ ring i →
    Blocks (delete ring i j) (L i j) (R i j) (endpoint i j) := by
  decide +kernel

theorem ring_minimal : Minimal 3 ring :=
  ⟨ring_extendable, fun i j h ↦ not_extendable_of_block (valid i j h) (exhausts i j h)⟩

/-- A witness in the original domain, with a degree obstruction to isomorphism. -/
theorem counterexample : 3 ≤ (3 : ℕ) ∧ 3*3 ≤ (9 : ℕ) ∧ Minimal 3 ring ∧
    size ring = (2*3+1)*(9-3) ∧ ¬ Isomorphic ring (standard 3 9) :=
  ⟨le_rfl, le_rfl, ring_minimal, size_ring, not_standard⟩

/-- The universal assertion fails already on simple graphs. -/
theorem refutation : ¬ Uniqueness := by
  intro h
  exact not_standard ((h 3 9 le_rfl le_rfl ring ring_minimal).mp size_ring)

end Problem45
