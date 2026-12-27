import Family45

namespace Problem45

/-- The entire mathematical claim of the note. The bound itself is prior work. -/
def Contract : Prop :=
  (¬ Multi.Claim) ∧
  (∀ k m : ℕ, ∀ G : Multi.Matrix m, Multi.EdgeMinimal k G →
    ∀ i j, G i j ≤ 1) ∧
  (∀ k m : ℕ, 3 ≤ k → 3*k ≤ m →
    Multi.EdgeMinimal k (Multi.unitGraph (standard k m)) ∧
    Multi.edgeCount (Multi.unitGraph (standard k m)) = (2*k+1)*(m-k)) ∧
  (∀ (k : ℕ) (hk : 3 ≤ k),
    Multi.EdgeMinimal k (Multi.unitGraph (Family.exampleGraph k hk)) ∧
    Multi.edgeCount (Multi.unitGraph (Family.exampleGraph k hk)) = (2*k+1)*(3*k-k) ∧
    ¬ Multi.Iso (Multi.unitGraph (Family.exampleGraph k hk)) (Multi.unitGraph (standard k (3*k))))

theorem checked : Contract :=
  ⟨Multi.refutation, fun _ _ _ h ↦ Multi.simple h,
    fun _ _ hk hm ↦ Family.multigraph_standard hk hm, fun _ hk ↦ Family.multigraph_boundary hk⟩

end Problem45
