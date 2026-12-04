module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BoxVolume

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Diffeomorphism Realization for Nonempty Cone-Step Densities

Proves `Manifold.exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_nonempty`: for finite-step
cone maps `coneStep m U ...` and `coneStep m V ...` supported on nonempty pairwise disjoint open
sets inside `I.interior M`, an orientation-preserving smooth diffeomorphism
`Φ : M ≃ₘ^∞⟮I, I⟯ M` brings `coneL2Dist δ q₁ (coneAct q₂ γ)` within
`wfrDist δ μ_{q₁} μ_{q₂} + ε`.

## Main declarations

- `Manifold.exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_nonempty`
-/

@[expose] public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Manifold

section StepRealizationHelpers

section ChartDisjointHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private lemma disjoint_extChartAt_symm_image
    (α : M) {A B : Set E} (hAt : A ⊆ (extChartAt I α).target)
    (hBt : B ⊆ (extChartAt I α).target) (hAB : Disjoint A B) :
    Disjoint ((extChartAt I α).symm '' A) ((extChartAt I α).symm '' B) := by
  refine Set.disjoint_left.2 fun _ ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ ↦ ?_
  have hpq : p = q := by
    have := congrArg (extChartAt I α) (hpx.trans hqx.symm)
    rwa [(extChartAt I α).right_inv (hAt hp), (extChartAt I α).right_inv (hBt hq)] at this
  exact hAB.notMem_of_mem_left hp (hpq ▸ hq)

private lemma coneStep_matchS_disj [FiniteDimensional ℝ E]
    {n₁ n₂ : ℕ} {N₁ : Fin n₁ → ℕ} {N₂ : Fin n₂ → ℕ}
    (α₁ : ∀ i, Fin (N₁ i) → M) (c₁ : ∀ i, Fin (N₁ i) → E)
    (w₁ : ∀ i, Fin (N₁ i) → (Fin (Module.finrank ℝ E) → ℝ))
    (ht₁ : ∀ i p, closedCoordBox (Module.finBasis ℝ E) (c₁ i p) (w₁ i p) ⊆
      interior (extChartAt I (α₁ i p)).target)
    (hS_disj : Pairwise (Disjoint on fun x : Σ i, Fin (N₁ i) ↦
      (extChartAt I (α₁ x.1 x.2)).symm ''
        closedCoordBox (Module.finBasis ℝ E) (c₁ x.1 x.2) (w₁ x.1 x.2)))
    {i₀ : Fin n₁} {p₀ : Fin (N₁ i₀)}
    (cS1 : ∀ i, Fin (N₁ i) → Option (Σ j : Fin n₂, Fin (N₂ j)) → E)
    (wS1 : ∀ i, Fin (N₁ i) → Option (Σ j : Fin n₂, Fin (N₂ j)) →
      (Fin (Module.finrank ℝ E) → ℝ))
    (hS1_sub : ∀ i p x, closedCoordBox (Module.finBasis ℝ E) (cS1 i p x) (wS1 i p x) ⊆
      closedCoordBox (Module.finBasis ℝ E) (c₁ i p) (w₁ i p))
    (hS1_disj : ∀ i p, Pairwise (Disjoint on fun x ↦
      closedCoordBox (Module.finBasis ℝ E) (cS1 i p x) (wS1 i p x)))
    (cDump : (Σ j : Fin n₂, Fin (N₂ j)) → E)
    (wDump : (Σ j : Fin n₂, Fin (N₂ j)) → (Fin (Module.finrank ℝ E) → ℝ))
    (hDump_sub : ∀ jq, closedCoordBox (Module.finBasis ℝ E) (cDump jq) (wDump jq) ⊆
      closedCoordBox (Module.finBasis ℝ E) (cS1 i₀ p₀ none) (wS1 i₀ p₀ none))
    (hDump_disj : Pairwise (Disjoint on fun jq ↦
      closedCoordBox (Module.finBasis ℝ E) (cDump jq) (wDump jq))) :
    Pairwise (Disjoint on fun idx :
        ((Σ i : Fin n₁, Fin (N₁ i)) × (Σ j : Fin n₂, Fin (N₂ j))) ⊕
        (Σ j : Fin n₂, Fin (N₂ j)) ↦
      match idx with
      | .inl (ip, jq) =>
        (extChartAt I (α₁ ip.1 ip.2)).symm ''
          closedCoordBox (Module.finBasis ℝ E)
            (cS1 ip.1 ip.2 (some jq)) (wS1 ip.1 ip.2 (some jq))
      | .inr jq =>
        (extChartAt I (α₁ i₀ p₀)).symm ''
          closedCoordBox (Module.finBasis ℝ E) (cDump jq) (wDump jq)) := by
  intro a₁ a₂ hne
  cases a₁ with
  | inl p₁ =>
    cases a₂ with
    | inl p₂ =>
      rcases p₁ with ⟨⟨i₁, p₁⟩, jq₁⟩; rcases p₂ with ⟨⟨i₂, p₂⟩, jq₂⟩
      by_cases hip : (⟨i₁, p₁⟩ : Σ i, Fin (N₁ i)) = ⟨i₂, p₂⟩
      · have hS_eq :
            (extChartAt I (α₁ i₂ p₂)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₂ p₂ (some jq₂)) (wS1 i₂ p₂ (some jq₂)) =
            (extChartAt I (α₁ i₁ p₁)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₁ p₁ (some jq₂)) (wS1 i₁ p₁ (some jq₂)) := by
          rcases Sigma.ext_iff.1 hip with ⟨rfl, hp_eq⟩; obtain rfl := eq_of_heq hp_eq; rfl
        have hjq : jq₁ ≠ jq₂ := fun h ↦ hne <| by
          rcases Sigma.ext_iff.1 hip with ⟨rfl, hp_eq⟩; obtain rfl := eq_of_heq hp_eq
          exact congrArg Sum.inl (Prod.ext rfl h)
        change Disjoint
          ((extChartAt I (α₁ i₁ p₁)).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cS1 i₁ p₁ (some jq₁)) (wS1 i₁ p₁ (some jq₁)))
          ((extChartAt I (α₁ i₂ p₂)).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cS1 i₂ p₂ (some jq₂)) (wS1 i₂ p₂ (some jq₂)))
        rw [hS_eq]
        exact disjoint_extChartAt_symm_image (α₁ i₁ p₁)
          ((hS1_sub i₁ p₁ (some jq₁)).trans ((ht₁ i₁ p₁).trans interior_subset))
          ((hS1_sub i₁ p₁ (some jq₂)).trans ((ht₁ i₁ p₁).trans interior_subset))
          (hS1_disj i₁ p₁ (Option.some_injective _ |>.ne hjq))
      · exact (hS_disj hip).mono (image_mono (hS1_sub i₁ p₁ (some jq₁)))
          (image_mono (hS1_sub i₂ p₂ (some jq₂)))
    | inr jq₂ =>
      rcases p₁ with ⟨⟨i₁, p₁⟩, jq₁⟩
      by_cases hip : (⟨i₁, p₁⟩ : Σ i, Fin (N₁ i)) = ⟨i₀, p₀⟩
      · have hS_eq :
            (extChartAt I (α₁ i₁ p₁)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₁ p₁ (some jq₁)) (wS1 i₁ p₁ (some jq₁)) =
            (extChartAt I (α₁ i₀ p₀)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₀ p₀ (some jq₁)) (wS1 i₀ p₀ (some jq₁)) := by
          rcases Sigma.ext_iff.1 hip with ⟨rfl, hp_eq⟩; obtain rfl := eq_of_heq hp_eq; rfl
        change Disjoint
          ((extChartAt I (α₁ i₁ p₁)).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cS1 i₁ p₁ (some jq₁)) (wS1 i₁ p₁ (some jq₁)))
          ((extChartAt I (α₁ i₀ p₀)).symm ''
            closedCoordBox (Module.finBasis ℝ E) (cDump jq₂) (wDump jq₂))
        rw [hS_eq]
        exact disjoint_extChartAt_symm_image (α₁ i₀ p₀)
          ((hS1_sub i₀ p₀ (some jq₁)).trans ((ht₁ i₀ p₀).trans interior_subset))
          (((hDump_sub jq₂).trans (hS1_sub i₀ p₀ none)).trans
            ((ht₁ i₀ p₀).trans interior_subset))
          ((hS1_disj i₀ p₀ (Option.some_ne_none jq₁)).mono_right (hDump_sub jq₂))
      · exact (hS_disj hip).mono (image_mono (hS1_sub i₁ p₁ (some jq₁)))
          (image_mono ((hDump_sub jq₂).trans (hS1_sub i₀ p₀ none)))
  | inr jq₁ =>
    cases a₂ with
    | inl p₂ =>
      rcases p₂ with ⟨⟨i₂, p₂⟩, jq₂⟩
      by_cases hip : (⟨i₂, p₂⟩ : Σ i, Fin (N₁ i)) = ⟨i₀, p₀⟩
      · have hS_eq :
            (extChartAt I (α₁ i₂ p₂)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₂ p₂ (some jq₂)) (wS1 i₂ p₂ (some jq₂)) =
            (extChartAt I (α₁ i₀ p₀)).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cS1 i₀ p₀ (some jq₂)) (wS1 i₀ p₀ (some jq₂)) := by
          rcases Sigma.ext_iff.1 hip with ⟨rfl, hp_eq⟩; obtain rfl := eq_of_heq hp_eq; rfl
        change Disjoint ((extChartAt I (α₁ i₀ p₀)).symm ''
            closedCoordBox (Module.finBasis ℝ E) (cDump jq₁) (wDump jq₁))
          ((extChartAt I (α₁ i₂ p₂)).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cS1 i₂ p₂ (some jq₂)) (wS1 i₂ p₂ (some jq₂)))
        rw [hS_eq]
        exact disjoint_extChartAt_symm_image (α₁ i₀ p₀)
          (((hDump_sub jq₁).trans (hS1_sub i₀ p₀ none)).trans
            ((ht₁ i₀ p₀).trans interior_subset))
          ((hS1_sub i₀ p₀ (some jq₂)).trans ((ht₁ i₀ p₀).trans interior_subset))
          ((hS1_disj i₀ p₀ (Option.some_ne_none jq₂).symm).mono_left (hDump_sub jq₁))
      · exact (hS_disj (Ne.symm hip)).mono
          (image_mono ((hDump_sub jq₁).trans (hS1_sub i₀ p₀ none)))
          (image_mono (hS1_sub i₂ p₂ (some jq₂)))
    | inr jq₂ =>
      have hne' : jq₁ ≠ jq₂ := fun h ↦ hne (congrArg Sum.inr h)
      exact disjoint_extChartAt_symm_image (α₁ i₀ p₀)
        (((hDump_sub jq₁).trans (hS1_sub i₀ p₀ none)).trans
          ((ht₁ i₀ p₀).trans interior_subset))
        (((hDump_sub jq₂).trans (hS1_sub i₀ p₀ none)).trans
          ((ht₁ i₀ p₀).trans interior_subset))
        (hDump_disj hne')

private lemma coneStep_matchT_disj [FiniteDimensional ℝ E]
    {n₁ n₂ : ℕ} {N₁ : Fin n₁ → ℕ} {N₂ : Fin n₂ → ℕ}
    (α₂ : ∀ j, Fin (N₂ j) → M) (c₂ : ∀ j, Fin (N₂ j) → E)
    (w₂ : ∀ j, Fin (N₂ j) → (Fin (Module.finrank ℝ E) → ℝ))
    (ht₂ : ∀ j q, closedCoordBox (Module.finBasis ℝ E) (c₂ j q) (w₂ j q) ⊆
      interior (extChartAt I (α₂ j q)).target)
    (hT_disj : Pairwise (Disjoint on fun y : Σ j, Fin (N₂ j) ↦
      (extChartAt I (α₂ y.1 y.2)).symm ''
        closedCoordBox (Module.finBasis ℝ E) (c₂ y.1 y.2) (w₂ y.1 y.2)))
    (cT1 : ∀ j, Fin (N₂ j) → Option (Σ i : Fin n₁, Fin (N₁ i)) → E)
    (wT1 : ∀ j, Fin (N₂ j) → Option (Σ i : Fin n₁, Fin (N₁ i)) →
      (Fin (Module.finrank ℝ E) → ℝ))
    (hT1_sub : ∀ j q y, closedCoordBox (Module.finBasis ℝ E) (cT1 j q y) (wT1 j q y) ⊆
      closedCoordBox (Module.finBasis ℝ E) (c₂ j q) (w₂ j q))
    (hT1_disj : ∀ j q, Pairwise (Disjoint on fun y ↦
      closedCoordBox (Module.finBasis ℝ E) (cT1 j q y) (wT1 j q y))) :
    Pairwise (Disjoint on fun idx :
        ((Σ i : Fin n₁, Fin (N₁ i)) × (Σ j : Fin n₂, Fin (N₂ j))) ⊕
        (Σ j : Fin n₂, Fin (N₂ j)) ↦
      match idx with
      | .inl (ip, jq) =>
        (extChartAt I (α₂ jq.1 jq.2)).symm ''
          closedCoordBox (Module.finBasis ℝ E)
            (cT1 jq.1 jq.2 (some ip)) (wT1 jq.1 jq.2 (some ip))
      | .inr jq =>
        (extChartAt I (α₂ jq.1 jq.2)).symm ''
          closedCoordBox (Module.finBasis ℝ E) (cT1 jq.1 jq.2 none) (wT1 jq.1 jq.2 none)) := by
  intro a₁ a₂ hne
  cases a₁ with
  | inl p₁ =>
    cases a₂ with
    | inl p₂ =>
      rcases p₁ with ⟨ip₁, ⟨j₁, q₁'⟩⟩
      rcases p₂ with ⟨ip₂, ⟨j₂, q₂'⟩⟩
      by_cases hjq : (⟨j₁, q₁'⟩ : Σ j, Fin (N₂ j)) = ⟨j₂, q₂'⟩
      · have hT_eq :
            (extChartAt I (α₂ j₂ q₂')).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cT1 j₂ q₂' (some ip₂)) (wT1 j₂ q₂' (some ip₂)) =
            (extChartAt I (α₂ j₁ q₁')).symm '' closedCoordBox (Module.finBasis ℝ E)
              (cT1 j₁ q₁' (some ip₂)) (wT1 j₁ q₁' (some ip₂)) := by
          rcases Sigma.ext_iff.1 hjq with ⟨rfl, hq_eq⟩; obtain rfl := eq_of_heq hq_eq; rfl
        have hip : ip₁ ≠ ip₂ := fun h ↦ hne <| by
          rcases Sigma.ext_iff.1 hjq with ⟨rfl, hq_eq⟩; obtain rfl := eq_of_heq hq_eq
          exact congrArg Sum.inl (Prod.ext h rfl)
        change Disjoint
          ((extChartAt I (α₂ j₁ q₁')).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cT1 j₁ q₁' (some ip₁)) (wT1 j₁ q₁' (some ip₁)))
          ((extChartAt I (α₂ j₂ q₂')).symm '' closedCoordBox (Module.finBasis ℝ E)
            (cT1 j₂ q₂' (some ip₂)) (wT1 j₂ q₂' (some ip₂)))
        rw [hT_eq]
        exact disjoint_extChartAt_symm_image (α₂ j₁ q₁')
          ((hT1_sub j₁ q₁' (some ip₁)).trans ((ht₂ j₁ q₁').trans interior_subset))
          ((hT1_sub j₁ q₁' (some ip₂)).trans ((ht₂ j₁ q₁').trans interior_subset))
          (hT1_disj j₁ q₁' (Option.some_injective _ |>.ne hip))
      · exact (hT_disj hjq).mono (image_mono (hT1_sub j₁ q₁' (some ip₁)))
          (image_mono (hT1_sub j₂ q₂' (some ip₂)))
    | inr jq₂ =>
      rcases p₁ with ⟨ip₁, jq₁⟩
      by_cases hjq : jq₁ = jq₂
      · obtain rfl := hjq
        exact disjoint_extChartAt_symm_image (α₂ jq₁.1 jq₁.2)
          ((hT1_sub jq₁.1 jq₁.2 (some ip₁)).trans
            ((ht₂ jq₁.1 jq₁.2).trans interior_subset))
          ((hT1_sub jq₁.1 jq₁.2 none).trans ((ht₂ jq₁.1 jq₁.2).trans interior_subset))
          (hT1_disj jq₁.1 jq₁.2 (Option.some_ne_none ip₁))
      · exact (hT_disj hjq).mono (image_mono (hT1_sub jq₁.1 jq₁.2 (some ip₁)))
          (image_mono (hT1_sub jq₂.1 jq₂.2 none))
  | inr jq₁ =>
    cases a₂ with
    | inl p₂ =>
      rcases p₂ with ⟨ip₂, jq₂⟩
      by_cases hjq : jq₁ = jq₂
      · obtain rfl := hjq
        exact disjoint_extChartAt_symm_image (α₂ jq₁.1 jq₁.2)
          ((hT1_sub jq₁.1 jq₁.2 none).trans ((ht₂ jq₁.1 jq₁.2).trans interior_subset))
          ((hT1_sub jq₁.1 jq₁.2 (some ip₂)).trans
            ((ht₂ jq₁.1 jq₁.2).trans interior_subset))
          (hT1_disj jq₁.1 jq₁.2 (Option.some_ne_none ip₂).symm)
      · exact (hT_disj hjq).mono (image_mono (hT1_sub jq₁.1 jq₁.2 none))
          (image_mono (hT1_sub jq₂.1 jq₂.2 (some ip₂)))
    | inr jq₂ =>
      have hjq : jq₁ ≠ jq₂ := fun h ↦ hne (congrArg Sum.inr h)
      exact (hT_disj hjq).mono (image_mono (hT1_sub jq₁.1 jq₁.2 none))
        (image_mono (hT1_sub jq₂.1 jq₂.2 none))

end ChartDisjointHelpers

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

section ManifoldHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma shrink_closedCoordBox_vol_bounds
    [T2Space M]
    {α : M} {c₀ c : E} {w₀ w : Fin (Module.finrank ℝ E) → ℝ}
    (hw₀ : ∀ l, 0 < w₀ l) (hw : ∀ l, 0 < w l)
    (ht₀ : closedCoordBox (Module.finBasis ℝ E) c₀ w₀ ⊆ interior (extChartAt I α).target)
    (hsub : closedCoordBox (Module.finBasis ℝ E) c w ⊆
      closedCoordBox (Module.finBasis ℝ E) c₀ w₀)
    {ρ₀ η : ℝ} (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hρ : ∀ x ∈ (extChartAt I α).symm '' closedCoordBox (Module.finBasis ℝ E) c₀ w₀,
      ρ₀ ≤ TauCeti.chartVolumeDensity (I := I) α x ∧
        TauCeti.chartVolumeDensity (I := I) α x ≤ (1 + η) * ρ₀)
    {τ wt : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hwt : 0 < wt)
    (hhaar : (Module.finBasis ℝ E).addHaar (closedCoordBox (Module.finBasis ℝ E) c w) =
      ENNReal.ofReal wt *
        (Module.finBasis ℝ E).addHaar (closedCoordBox (Module.finBasis ℝ E) c₀ w₀)) :
    let b₀ := Module.finBasis ℝ E
    let m := TauCeti.riemannianVolume I M
    let S₀ := (extChartAt I α).symm '' closedCoordBox b₀ c₀ w₀
    let S' := (extChartAt I α).symm '' closedCoordBox b₀ c (fun l ↦ τ * w l)
    (1 + η)⁻¹ * τ ^ Module.finrank ℝ E * wt * m.real S₀ ≤ m.real S' ∧
      m.real S' ≤ (1 + η) * τ ^ Module.finrank ℝ E * wt * m.real S₀ ∧ 0 < m.real S' := by
  let b₀ := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  have hsub_full : closedCoordBox b₀ c (fun l ↦ τ * w l) ⊆ closedCoordBox b₀ c₀ w₀ :=
    (closedCoordBox_mono b₀ c fun l ↦ mul_le_of_le_one_left (hw l).le hτ₁.le).trans hsub
  have hhaar_eq : b₀.addHaar (closedCoordBox b₀ c (fun l ↦ τ * w l)) =
      ENNReal.ofReal (τ ^ d * wt) * b₀.addHaar (closedCoordBox b₀ c₀ w₀) := by
    rw [addHaar_closedCoordBox_smul b₀ c hw hτ₀, hhaar, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hτ₀.le d)]
  have hbd := closedCoordBox_subset_ball_bounds hw₀ (fun l ↦ mul_pos hτ₀ (hw l)) ht₀
    hsub_full hρ₀ hη hρ (mul_pos (pow_pos hτ₀ d) hwt) hhaar_eq
  simpa only [mul_assoc] using hbd

private lemma coneStep_abs_integral_dump_lt
    {N : Type*} {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} {n₁ n₂ : ℕ}
    {U : Fin n₁ → Set M} {hUo : ∀ i, IsOpen (U i)} {hUd : Pairwise (Disjoint on U)}
    {hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤}
    {V : Fin n₂ → Set M} {hVo : ∀ j, IsOpen (V j)} {hVd : Pairwise (Disjoint on V)}
    {hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < ⊤}
    {u : Fin n₁ → N} {r₁ : Fin n₁ → ℝ} {hr₁ : ∀ i, 0 < r₁ i}
    {v : Fin n₂ → N} {r₂ : Fin n₂ → ℝ} {hr₂ : ∀ j, 0 < r₂ j}
    (u₀ : N) (γ : OrientedBiLipDiffeo o)
    {K_dump : Set M} (hK_meas : MeasurableSet K_dump)
    (hK_fin : TauCeti.riemannianVolume I M K_dump < ⊤)
    {R₁_max η_dump ε₁ : ℝ} (hR₁_pos : 0 < R₁_max)
    (hR₁_bd : ∀ i, r₁ i ^ 2 ≤ R₁_max) (hη_dump : 0 < η_dump) (hε₁ : 0 < ε₁)
    (hK_vol : (TauCeti.riemannianVolume I M).real K_dump ≤ η_dump)
    (b : Fin n₂ → ℝ) (hb : ∀ j, 0 < b j)
    (hμ₂_eq : conePushforwardMeasure
      (coneStep (TauCeti.riemannianVolume I M) V
        (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂) u₀ =
      ∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j))
    (hη_mul : 64 * δ ^ 4 * (R₁_max * η_dump) * (∑ j, b j) < ε₁ ^ 2) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
    let F_cross : M → ℝ := fun x ↦ (q₁ x).rad * (coneAct q₂ γ x).rad *
      wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
    8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m| < ε₁ := by
  intro m q₁ q₂ F_cross
  have hF_int : Integrable F_cross m := integrable_rad_mul_wfrKernel δ u₀ q₁ (coneAct q₂ γ)
  have hcs := abs_setIntegral_mul_wfrKernel_le hK_meas
    (fun x _ ↦ MetricCone.rad_nonneg _) (fun x _ ↦ MetricCone.rad_nonneg _)
    q₁.integrable_rad_sq.integrableOn (coneAct q₂ γ).integrable_rad_sq.integrableOn
    hF_int.integrableOn (integrable_rad_mul q₁ (coneAct q₂ γ)).integrableOn
  have hq₁_bd : ∫ x in K_dump, (q₁ x).rad ^ 2 ∂m ≤ R₁_max * η_dump := by
    have hpt : ∀ x, (q₁ x).rad ^ 2 ≤ R₁_max := fun x ↦ by
      by_cases hex : ∃ i, x ∈ U i
      · obtain ⟨i, hxi⟩ := hex
        rw [coneStep_apply_of_mem hxi, MetricCone.rad_ray]
        exact hR₁_bd i
      · push Not at hex
        rw [coneStep_apply_of_notMem hex, MetricCone.rad_vertex, sq, mul_zero]; exact hR₁_pos.le
    calc ∫ x in K_dump, (q₁ x).rad ^ 2 ∂m
        ≤ ∫ _ in K_dump, R₁_max ∂m := setIntegral_mono_on
          q₁.integrable_rad_sq.integrableOn (integrableOn_const (hs := hK_fin.ne))
          hK_meas fun x _ ↦ hpt x
      _ = R₁_max * m.real K_dump := by simp [smul_eq_mul, mul_comm]
      _ ≤ R₁_max * η_dump := mul_le_mul_of_nonneg_left hK_vol hR₁_pos.le
  have hq₂_bd : ∫ x in K_dump, (coneAct q₂ γ x).rad ^ 2 ∂m ≤ ∑ j, b j := by
    have h1 : ∫ x in K_dump, (coneAct q₂ γ x).rad ^ 2 ∂m ≤
        ∫ x, (coneAct q₂ γ x).rad ^ 2 ∂m :=
      setIntegral_le_integral (coneAct q₂ γ).integrable_rad_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2 : ∫ x, (coneAct q₂ γ x).rad ^ 2 ∂m = ∫ y, (q₂ y).rad ^ 2 ∂m := by
      simp_rw [coneAct_rad_sq]; exact γ.integral_jacobian_mul_comp (fun y ↦ (q₂ y).rad ^ 2)
    have h3 := integral_rad_sq_eq_sum_of_conePushforwardMeasure
      q₂ u₀ v b (fun j ↦ (hb j).le) hμ₂_eq
    linarith
  have hsq_lt : (8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m|) ^ 2 < ε₁ ^ 2 := by
    have hpow : (8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m|) ^ 2 ≤
        64 * δ ^ 4 * (R₁_max * η_dump) * (∑ j, b j) := by
      calc (8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m|) ^ 2
          ≤ (8 * δ ^ 2 * (Real.sqrt (R₁_max * η_dump) * Real.sqrt (∑ j, b j))) ^ 2 := by
            gcongr
            exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hq₁_bd) (Real.sqrt_le_sqrt hq₂_bd)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = 64 * δ ^ 4 * (Real.sqrt (R₁_max * η_dump) ^ 2) *
              (Real.sqrt (∑ j, b j) ^ 2) := by ring
        _ = 64 * δ ^ 4 * (R₁_max * η_dump) * (∑ j, b j) := by
            rw [Real.sq_sqrt (by positivity),
              Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ (hb j).le)]
    exact hpow.trans_lt hη_mul
  exact lt_of_pow_lt_pow_left₀ 2 hε₁.le hsq_lt

private lemma coneStep_abs_integral_compl_lt
    {N : Type*} {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} {n₁ n₂ : ℕ}
    {U : Fin n₁ → Set M} {hUo : ∀ i, IsOpen (U i)} {hUd : Pairwise (Disjoint on U)}
    {hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤}
    {V : Fin n₂ → Set M} {hVo : ∀ j, IsOpen (V j)} {hVd : Pairwise (Disjoint on V)}
    {hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < ⊤}
    {u : Fin n₁ → N} {r₁ : Fin n₁ → ℝ} {hr₁ : ∀ i, 0 < r₁ i}
    {v : Fin n₂ → N} {r₂ : Fin n₂ → ℝ} {hr₂ : ∀ j, 0 < r₂ j}
    (u₀ : N) (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o)
    {K_all T_all : Set M} (hK_meas : MeasurableSet K_all) (hT_meas : MeasurableSet T_all)
    (hK_map : Φ '' K_all = T_all)
    {R₂_max η_res ε₁ : ℝ} (hR₂_pos : 0 < R₂_max)
    (hR₂_bd : ∀ j, r₂ j ^ 2 ≤ R₂_max) (hη_res : 0 < η_res) (hε₁ : 0 < ε₁)
    (hE_res_vol : (TauCeti.riemannianVolume I M).real ((⋃ j, V j) \ T_all) ≤ η_res)
    (a : Fin n₁ → ℝ) (ha : ∀ i, 0 < a i)
    (hμ₁_eq : conePushforwardMeasure
      (coneStep (TauCeti.riemannianVolume I M) U
        (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁) u₀ =
      ∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i))
    (hη_mul : 64 * δ ^ 4 * (∑ i, a i) * (R₂_max * η_res) < ε₁ ^ 2) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
    let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
    let F_cross : M → ℝ := fun x ↦ (q₁ x).rad * (coneAct q₂ γ x).rad *
      wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
    8 * δ ^ 2 * |∫ x in K_allᶜ, F_cross x ∂m| < ε₁ := by
  intro m q₁ q₂ γ F_cross
  have hF_int : Integrable F_cross m := integrable_rad_mul_wfrKernel δ u₀ q₁ (coneAct q₂ γ)
  let V_union : Set M := ⋃ j, V j
  let E_res : Set M := V_union \ T_all
  have hV_union_meas : MeasurableSet V_union := MeasurableSet.iUnion fun j ↦ (hVo j).measurableSet
  have hE_res_meas : MeasurableSet E_res := hV_union_meas.diff hT_meas
  let S_res : Set M := Φ ⁻¹' E_res
  have hS_res_meas : MeasurableSet S_res := hE_res_meas.preimage Φ.continuous.measurable
  have hS_res_sub : S_res ⊆ K_allᶜ := fun x hx hxK ↦ hx.2 (hK_map ▸ ⟨x, hxK, rfl⟩)
  have hcompl_eq : ∫ x in K_allᶜ, F_cross x ∂m = ∫ x in S_res, F_cross x ∂m := by
    rw [← integral_indicator hK_meas.compl, ← integral_indicator hS_res_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxS : x ∈ S_res
    · simp [hxS, hS_res_sub hxS]
    · simp only [indicator_of_notMem hxS]
      by_cases hxK : x ∈ K_allᶜ
      · rw [indicator_of_mem hxK]
        have hΦx_notT : Φ x ∉ T_all := fun hT ↦ by
          obtain ⟨y, hyK, hy⟩ := hK_map ▸ hT; exact hxK (Φ.injective hy ▸ hyK)
        have hq₂0 : q₂ (Φ x) = .vertex :=
          coneStep_apply_of_notMem fun j hj ↦ hxS ⟨mem_iUnion.2 ⟨j, hj⟩, hΦx_notT⟩
        have hγ0 : coneAct q₂ γ x = .vertex := by
          rw [coneAct_apply]; change Metric.coneScale _ (q₂ (Φ x)) = _; rw [hq₂0]; simp
        have hF0 : F_cross x = 0 := by
          change (q₁ x).rad * (coneAct q₂ γ x).rad *
            wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x) = 0
          rw [hγ0, MetricCone.rad_vertex, mul_zero, zero_mul]
        rw [hF0]
      · rw [indicator_of_notMem hxK]
  have hcs := abs_setIntegral_mul_wfrKernel_le hS_res_meas
    (fun x _ ↦ MetricCone.rad_nonneg _) (fun x _ ↦ MetricCone.rad_nonneg _)
    q₁.integrable_rad_sq.integrableOn (coneAct q₂ γ).integrable_rad_sq.integrableOn
    hF_int.integrableOn (integrable_rad_mul q₁ (coneAct q₂ γ)).integrableOn
  have hq₁_bd : ∫ x in S_res, (q₁ x).rad ^ 2 ∂m ≤ ∑ i, a i := by
    have h1 : ∫ x in S_res, (q₁ x).rad ^ 2 ∂m ≤ ∫ x, (q₁ x).rad ^ 2 ∂m :=
      setIntegral_le_integral q₁.integrable_rad_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2 := integral_rad_sq_eq_sum_of_conePushforwardMeasure
      q₁ u₀ u a (fun i ↦ (ha i).le) hμ₁_eq
    linarith
  have hq₂_bd : ∫ x in S_res, (coneAct q₂ γ x).rad ^ 2 ∂m ≤ R₂_max * η_res := by
    have hind : ∫ x in S_res, (coneAct q₂ γ x).rad ^ 2 ∂m =
        ∫ x, γ.jacobian x * (E_res.indicator (fun y ↦ (q₂ y).rad ^ 2) (γ x)) ∂m := by
      rw [← integral_indicator hS_res_meas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hγ_eq : γ x = Φ x := rfl
      dsimp only
      by_cases hx : x ∈ S_res
      · have hx' : Φ x ∈ E_res := hx
        have hxE : γ x ∈ E_res := by rwa [hγ_eq]
        rw [indicator_of_mem hx, indicator_of_mem hxE, coneAct_rad_sq]
      · have hxE : γ x ∉ E_res := fun h ↦ hx (by change Φ x ∈ E_res; rwa [← hγ_eq])
        rw [indicator_of_notMem hx, indicator_of_notMem hxE, mul_zero]
    rw [hind]; dsimp only [m]
    rw [γ.integral_jacobian_mul_comp (E_res.indicator fun y ↦ (q₂ y).rad ^ 2),
      integral_indicator hE_res_meas]
    have hpt : ∀ y, (q₂ y).rad ^ 2 ≤ R₂_max := fun y ↦ by
      by_cases hex : ∃ j, y ∈ V j
      · obtain ⟨j, hyj⟩ := hex
        rw [coneStep_apply_of_mem hyj, MetricCone.rad_ray]
        exact hR₂_bd j
      · push Not at hex
        rw [coneStep_apply_of_notMem hex, MetricCone.rad_vertex, sq, mul_zero]; exact hR₂_pos.le
    have hE_fin : m E_res < ⊤ :=
      (measure_mono sdiff_subset).trans_lt (coneStep_measure_iUnion_lt_top hVfin)
    calc ∫ y in E_res, (q₂ y).rad ^ 2 ∂m
        ≤ ∫ _ in E_res, R₂_max ∂m := setIntegral_mono_on
          q₂.integrable_rad_sq.integrableOn (integrableOn_const (hs := hE_fin.ne))
          hE_res_meas fun y _ ↦ hpt y
      _ = R₂_max * m.real E_res := by simp [smul_eq_mul, mul_comm]
      _ ≤ R₂_max * η_res := mul_le_mul_of_nonneg_left hE_res_vol hR₂_pos.le
  rw [hcompl_eq]
  have hsq_lt : (8 * δ ^ 2 * |∫ x in S_res, F_cross x ∂m|) ^ 2 < ε₁ ^ 2 := by
    have hpow : (8 * δ ^ 2 * |∫ x in S_res, F_cross x ∂m|) ^ 2 ≤
        64 * δ ^ 4 * (∑ i, a i) * (R₂_max * η_res) := by
      calc (8 * δ ^ 2 * |∫ x in S_res, F_cross x ∂m|) ^ 2
          ≤ (8 * δ ^ 2 * (Real.sqrt (∑ i, a i) * Real.sqrt (R₂_max * η_res))) ^ 2 := by
            gcongr
            exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hq₁_bd) (Real.sqrt_le_sqrt hq₂_bd)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = 64 * δ ^ 4 * (Real.sqrt (∑ i, a i) ^ 2) *
              (Real.sqrt (R₂_max * η_res) ^ 2) := by ring
        _ = 64 * δ ^ 4 * (∑ i, a i) * (R₂_max * η_res) := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ (ha i).le),
              Real.sq_sqrt (by positivity)]
    exact hpow.trans_lt hη_mul
  exact lt_of_pow_lt_pow_left₀ 2 hε₁.le hsq_lt

private lemma coneStep_coneL2Dist_lt_of_err_bounds
    {N : Type*} {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ}
    (u : Fin n₁ → N) (v : Fin n₂ → N) (u₀ : N) {ε : ℝ} (hε : 0 < ε)
    (q₁ q₂ : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o)
    (a : Fin n₁ → ℝ) (ha : ∀ i, 0 < a i) (b : Fin n₂ → ℝ) (hb : ∀ j, 0 < b j)
    (hμ₁_eq : conePushforwardMeasure q₁ u₀ =
      ∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i))
    (hμ₂_eq : conePushforwardMeasure q₂ u₀ =
      ∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j))
    (A B : Fin n₁ → Fin n₂ → ℝ) {ε₁ : ℝ}
    (hAB_wfr : 4 * δ ^ 2 * (∑ i, a i + ∑ j, b j -
        2 * ∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) <
      wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) ^ 2 + ε₁)
    (hε₁_eq : 4 * ε₁ = ε ^ 2 + 2 * wfrDist δ (conePushforwardMeasure q₁ u₀)
      (conePushforwardMeasure q₂ u₀) * ε)
    {K_match K_dump : Set M}
    (hK_match_meas : MeasurableSet K_match) (hK_dump_meas : MeasurableSet K_dump)
    (hK_disj : Disjoint K_match K_dump)
    (hmatch_err : 8 * δ ^ 2 * |∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) *
        wfrKernel δ (u i) (v j) -
        ∫ x in K_match, (q₁ x).rad * (coneAct q₂ γ x).rad *
          wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
          ∂TauCeti.riemannianVolume I M| < ε₁)
    (hdump_err : 8 * δ ^ 2 * |∫ x in K_dump, (q₁ x).rad * (coneAct q₂ γ x).rad *
        wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
        ∂TauCeti.riemannianVolume I M| < ε₁)
    (hres_err : 8 * δ ^ 2 * |∫ x in (K_match ∪ K_dump)ᶜ,
        (q₁ x).rad * (coneAct q₂ γ x).rad *
          wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
          ∂TauCeti.riemannianVolume I M| < ε₁) :
    coneL2Dist δ q₁ (coneAct q₂ γ) <
      wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε := by
  let m := TauCeti.riemannianVolume I M
  let μ₁ := conePushforwardMeasure q₁ u₀
  let μ₂ := conePushforwardMeasure q₂ u₀
  let wfrD := wfrDist δ μ₁ μ₂
  have hwfrD_nn : 0 ≤ wfrD := wfrDist_nonneg δ μ₁ μ₂
  let F_cross : M → ℝ := fun x ↦ (q₁ x).rad * (coneAct q₂ γ x).rad *
    wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
  have hF_int : Integrable F_cross m := integrable_rad_mul_wfrKernel δ u₀ q₁ (coneAct q₂ γ)
  have hrad₁ : ∫ x, (q₁ x).rad ^ 2 ∂m = ∑ i, a i :=
    integral_rad_sq_eq_sum_of_conePushforwardMeasure q₁ u₀ u a (fun i ↦ (ha i).le) hμ₁_eq
  have hrad₂ : ∫ x, (coneAct q₂ γ x).rad ^ 2 ∂m = ∑ j, b j := by
    have h1 : ∫ x, (coneAct q₂ γ x).rad ^ 2 ∂m = ∫ y, (q₂ y).rad ^ 2 ∂m := by
      simp_rw [coneAct_rad_sq]; exact γ.integral_jacobian_mul_comp (fun y ↦ (q₂ y).rad ^ 2)
    exact h1.trans (integral_rad_sq_eq_sum_of_conePushforwardMeasure
      q₂ u₀ v b (fun j ↦ (hb j).le) hμ₂_eq)
  have hsplit_F : ∫ x, F_cross x ∂m =
      (∫ x in K_match, F_cross x ∂m) + (∫ x in K_dump, F_cross x ∂m) +
        (∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m) := by
    have h1 := setIntegral_union hK_disj hK_dump_meas hF_int.integrableOn hF_int.integrableOn
    have h2 := integral_add_compl (hK_match_meas.union hK_dump_meas) hF_int
    linarith
  have hsq_final : coneL2Dist δ q₁ (coneAct q₂ γ) ^ 2 < (wfrD + ε) ^ 2 := by
    rw [coneL2Dist_sq_eq_add_sub hδ u₀ q₁ (coneAct q₂ γ), hrad₁, hrad₂]
    change 4 * δ ^ 2 * (∑ i, a i + ∑ j, b j - 2 * ∫ x, F_cross x ∂m) < (wfrD + ε) ^ 2
    have hdecomp : 4 * δ ^ 2 * (∑ i, a i + ∑ j, b j - 2 * ∫ x, F_cross x ∂m) =
        4 * δ ^ 2 * (∑ i, a i + ∑ j, b j -
          2 * ∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) +
          8 * δ ^ 2 * (∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) *
            wfrKernel δ (u i) (v j) - ∫ x in K_match, F_cross x ∂m) -
          8 * δ ^ 2 * ∫ x in K_dump, F_cross x ∂m -
          8 * δ ^ 2 * ∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m := by
      rw [hsplit_F]; ring
    rw [hdecomp]
    have h1 : 8 * δ ^ 2 * (∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) *
        wfrKernel δ (u i) (v j) - ∫ x in K_match, F_cross x ∂m) < ε₁ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans_lt hmatch_err
    have h2' : -(8 * δ ^ 2 * ∫ x in K_dump, F_cross x ∂m) < ε₁ :=
      (show -(8 * δ ^ 2 * ∫ x in K_dump, F_cross x ∂m) ≤
          8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m| by
        nlinarith [neg_le_abs (∫ x in K_dump, F_cross x ∂m), sq_nonneg δ]).trans_lt hdump_err
    have h3' : -(8 * δ ^ 2 * ∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m) < ε₁ :=
      (show -(8 * δ ^ 2 * ∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m) ≤
          8 * δ ^ 2 * |∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m| by
        nlinarith [neg_le_abs (∫ x in (K_match ∪ K_dump)ᶜ, F_cross x ∂m),
          sq_nonneg δ]).trans_lt hres_err
    have h4 : wfrD ^ 2 + (ε ^ 2 + 2 * wfrD * ε) = (wfrD + ε) ^ 2 := by ring
    linarith [hAB_wfr, hε₁_eq, h1, h2', h3', h4]
  rw [← Real.sqrt_sq (coneL2Dist_nonneg δ q₁ (coneAct q₂ γ)),
    ← Real.sqrt_sq (add_nonneg hwfrD_nn hε.le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_final

private lemma coneStep_box_sqrt_jacobian_bounds
    [T2Space M]
    {N : Type*} {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    [PseudoMetricSpace N]
    {δ : ℝ} {n₁ n₂ : ℕ}
    {U : Fin n₁ → Set M} {hUo : ∀ i, IsOpen (U i)} {hUd : Pairwise (Disjoint on U)}
    {hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤}
    {V : Fin n₂ → Set M} {hVo : ∀ j, IsOpen (V j)} {hVd : Pairwise (Disjoint on V)}
    {hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < ⊤}
    (u : Fin n₁ → N) (r₁ : Fin n₁ → ℝ) (hr₁ : ∀ i, 0 < r₁ i)
    (v : Fin n₂ → N) (r₂ : Fin n₂ → ℝ) (hr₂ : ∀ j, 0 < r₂ j) (u₀ : N)
    (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o)
    {i : Fin n₁} {j : Fin n₂}
    {S_i U_m T_j V_m S_box_p T_box_q : ℝ}
    (hS_i : 0 < S_i) (hT_j : 0 < T_j) (hU_m : 0 < U_m) (hV_m : 0 < V_m)
    {A_ij B_ij η τ δ_gap θ₀ : ℝ} (hA_nn : 0 ≤ A_ij) (hB_nn : 0 ≤ B_ij)
    (hη : 0 < η) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hδg_lt : δ_gap < 1)
    (hfac_lo : 1 - θ₀ ≤ (1 + η)⁻¹ ^ 2 * τ ^ Module.finrank ℝ E * (1 - δ_gap))
    (hfac_hi : (1 + η) ^ 2 * τ ^ Module.finrank ℝ E * (1 - δ_gap) ≤ 1 + θ₀)
    {αS αT : M} {cS₀ cS cT₀ cT : E} {wS₀ wS wT₀ wT : Fin (Module.finrank ℝ E) → ℝ}
    (hS_sub_U :
      (extChartAt I αS).symm '' closedCoordBox (Module.finBasis ℝ E) cS₀ wS₀ ⊆ U i)
    (hT_sub_V :
      (extChartAt I αT).symm '' closedCoordBox (Module.finBasis ℝ E) cT₀ wT₀ ⊆ V j)
    (hS_box_eq : S_box_p = (TauCeti.riemannianVolume I M).real
      ((extChartAt I αS).symm '' closedCoordBox (Module.finBasis ℝ E) cS₀ wS₀))
    (hT_box_eq : T_box_q = (TauCeti.riemannianVolume I M).real
      ((extChartAt I αT).symm '' closedCoordBox (Module.finBasis ℝ E) cT₀ wT₀))
    (hwS : ∀ l, 0 < wS l) (hwT : ∀ l, 0 < wT l)
    (htS : closedCoordBox (Module.finBasis ℝ E) cS wS ⊆ interior (extChartAt I αS).target)
    (htT : closedCoordBox (Module.finBasis ℝ E) cT wT ⊆ interior (extChartAt I αT).target)
    (hBoxS_sub : closedCoordBox (Module.finBasis ℝ E) cS wS ⊆
      closedCoordBox (Module.finBasis ℝ E) cS₀ wS₀)
    (hBoxT_sub : closedCoordBox (Module.finBasis ℝ E) cT wT ⊆
      closedCoordBox (Module.finBasis ℝ E) cT₀ wT₀)
    {ρS ρT : ℝ} (hρS_pos : 0 < ρS) (hρT_pos : 0 < ρT)
    (hρS : ∀ x ∈ (extChartAt I αS).symm '' closedCoordBox (Module.finBasis ℝ E) cS₀ wS₀,
      ρS ≤ TauCeti.chartVolumeDensity (I := I) αS x ∧
        TauCeti.chartVolumeDensity (I := I) αS x ≤ (1 + η) * ρS)
    (hρT : ∀ y ∈ (extChartAt I αT).symm '' closedCoordBox (Module.finBasis ℝ E) cT₀ wT₀,
      ρT ≤ TauCeti.chartVolumeDensity (I := I) αT y ∧
        TauCeti.chartVolumeDensity (I := I) αT y ≤ (1 + η) * ρT)
    (hmap : Φ '' ((extChartAt I αS).symm ''
        closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l)) =
      (extChartAt I αT).symm '' closedCoordBox (Module.finBasis ℝ E) cT (fun l ↦ τ * wT l))
    (hjac : ∀ x ∈ (extChartAt I αS).symm ''
        closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l),
      (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x =
        ((∏ l, (τ * wT l)) / (∏ l, (τ * wS l))) *
          (TauCeti.chartVolumeDensity (I := I) αT (Φ x) /
            TauCeti.chartVolumeDensity (I := I) αS x))
    (hS'_meas : MeasurableSet ((extChartAt I αS).symm ''
      closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l)))
    (hSv_lo : (1 + η)⁻¹ * τ ^ Module.finrank ℝ E *
        ((1 - δ_gap) * ((A_ij / (r₁ i ^ 2 * U_m)) * (T_box_q / T_j))) * S_box_p ≤
      (TauCeti.riemannianVolume I M).real ((extChartAt I αS).symm ''
        closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l)))
    (hSv_hi : (TauCeti.riemannianVolume I M).real ((extChartAt I αS).symm ''
        closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l)) ≤
      (1 + η) * τ ^ Module.finrank ℝ E *
        ((1 - δ_gap) * ((A_ij / (r₁ i ^ 2 * U_m)) * (T_box_q / T_j))) * S_box_p)
    (hTv_lo : (1 + η)⁻¹ * τ ^ Module.finrank ℝ E *
        ((1 - δ_gap) * ((B_ij / (r₂ j ^ 2 * V_m)) * (S_box_p / S_i))) * T_box_q ≤
      (TauCeti.riemannianVolume I M).real ((extChartAt I αT).symm ''
        closedCoordBox (Module.finBasis ℝ E) cT (fun l ↦ τ * wT l)))
    (hTv_hi : (TauCeti.riemannianVolume I M).real ((extChartAt I αT).symm ''
        closedCoordBox (Module.finBasis ℝ E) cT (fun l ↦ τ * wT l)) ≤
      (1 + η) * τ ^ Module.finrank ℝ E *
        ((1 - δ_gap) * ((B_ij / (r₂ j ^ 2 * V_m)) * (S_box_p / S_i))) * T_box_q) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
    let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
    let S' :=
      (extChartAt I αS).symm '' closedCoordBox (Module.finBasis ℝ E) cS (fun l ↦ τ * wS l)
    let C_pq := Real.sqrt (A_ij * B_ij) *
      Real.sqrt (S_i / U_m) * Real.sqrt (T_j / V_m) *
      (S_box_p / S_i) * (T_box_q / T_j)
    let F_cross : M → ℝ := fun x ↦ (q₁ x).rad * (coneAct q₂ γ x).rad *
      wfrKernel δ (dirPart q₁ u₀ x) (dirPart (coneAct q₂ γ) u₀ x)
    (1 - θ₀) * C_pq ≤ r₁ i * r₂ j * ∫ x in S', Real.sqrt (γ.jacobian x) ∂m ∧
      r₁ i * r₂ j * ∫ x in S', Real.sqrt (γ.jacobian x) ∂m ≤ (1 + θ₀) * C_pq ∧
      ∫ x in S', F_cross x ∂m =
        (r₁ i * r₂ j * ∫ x in S', Real.sqrt (γ.jacobian x) ∂m) *
          wfrKernel δ (u i) (v j) := by
  intro m q₁ q₂ γ S' C_pq F_cross
  let b₀ := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let T' := (extChartAt I αT).symm '' closedCoordBox b₀ cT (fun l ↦ τ * wT l)
  have hS_t' :
      closedCoordBox b₀ cS (fun l ↦ τ * wS l) ⊆ interior (extChartAt I αS).target :=
    (closedCoordBox_mono b₀ cS fun l ↦ mul_le_of_le_one_left (hwS l).le hτ_lt.le).trans htS
  have hT_t' :
      closedCoordBox b₀ cT (fun l ↦ τ * wT l) ⊆ interior (extChartAt I αT).target :=
    (closedCoordBox_mono b₀ cT fun l ↦ mul_le_of_le_one_left (hwT l).le hτ_lt.le).trans htT
  have hSρ' : ∀ x ∈ S', ρS ≤ TauCeti.chartVolumeDensity (I := I) αS x ∧
      TauCeti.chartVolumeDensity (I := I) αS x ≤ (1 + η) * ρS := fun x ⟨y, hy, hxy⟩ ↦
    hxy ▸ hρS _ ⟨y, hBoxS_sub (closedCoordBox_mono b₀ cS
      (fun l ↦ mul_le_of_le_one_left (hwS l).le hτ_lt.le) hy), rfl⟩
  have hTρ' : ∀ y ∈ T', ρT ≤ TauCeti.chartVolumeDensity (I := I) αT y ∧
      TauCeti.chartVolumeDensity (I := I) αT y ≤ (1 + η) * ρT := fun y ⟨z, hz, hzy⟩ ↦
    hzy ▸ hρT _ ⟨z, hBoxT_sub (closedCoordBox_mono b₀ cT
      (fun l ↦ mul_le_of_le_one_left (hwT l).le hτ_lt.le) hz), rfl⟩
  obtain ⟨hjac_lo, hjac_hi⟩ := setIntegral_sqrt_jacobian_bounds
    (fun l ↦ mul_pos hτ_pos (hwS l)) (fun l ↦ mul_pos hτ_pos (hwT l))
    hS_t' hT_t' hρS_pos hρT_pos hη hSρ' hTρ' hmap hjac
  let pS_val := (A_ij / (r₁ i ^ 2 * U_m)) * (T_box_q / T_j)
  let pT_val := (B_ij / (r₂ j ^ 2 * V_m)) * (S_box_p / S_i)
  have hSbp : 0 ≤ S_box_p := hS_box_eq ▸ measureReal_nonneg
  have hTbq : 0 ≤ T_box_q := hT_box_eq ▸ measureReal_nonneg
  have hpS_nn : 0 ≤ pS_val := by positivity
  have hpT_nn : 0 ≤ pT_val := by positivity
  have hdg0 : 0 ≤ 1 - δ_gap := (sub_pos.2 hδg_lt).le
  have hST_sqrt : Real.sqrt (m.real S' * m.real T') ≤
      (1 + η) * (τ ^ d * (1 - δ_gap) * Real.sqrt (pS_val * pT_val * S_box_p * T_box_q)) := by
    have hprod : m.real S' * m.real T' ≤
        ((1 + η) * τ ^ d * (1 - δ_gap)) ^ 2 * (pS_val * pT_val * S_box_p * T_box_q) := by
      have h1 : m.real S' ≤ (1 + η) * τ ^ d * (1 - δ_gap) * (pS_val * S_box_p) := by
        linarith [hSv_hi]
      have h2 : m.real T' ≤ (1 + η) * τ ^ d * (1 - δ_gap) * (pT_val * T_box_q) := by
        linarith [hTv_hi]
      exact (mul_le_mul h1 h2 measureReal_nonneg (by positivity)).trans_eq (by ring)
    calc Real.sqrt (m.real S' * m.real T')
        ≤ Real.sqrt (((1 + η) * τ ^ d * (1 - δ_gap)) ^ 2 *
            (pS_val * pT_val * S_box_p * T_box_q)) := Real.sqrt_le_sqrt hprod
      _ = (1 + η) * (τ ^ d * (1 - δ_gap) * Real.sqrt (pS_val * pT_val * S_box_p * T_box_q)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hST_sqrt_lo :
      (1 + η)⁻¹ * (τ ^ d * (1 - δ_gap) * Real.sqrt (pS_val * pT_val * S_box_p * T_box_q)) ≤
        Real.sqrt (m.real S' * m.real T') := by
    have hprod : ((1 + η)⁻¹ * τ ^ d * (1 - δ_gap)) ^ 2 *
          (pS_val * pT_val * S_box_p * T_box_q) ≤ m.real S' * m.real T' := by
      have h1 : (1 + η)⁻¹ * τ ^ d * (1 - δ_gap) * (pS_val * S_box_p) ≤ m.real S' := by
        linarith [hSv_lo]
      have h2 : (1 + η)⁻¹ * τ ^ d * (1 - δ_gap) * (pT_val * T_box_q) ≤ m.real T' := by
        linarith [hTv_lo]
      exact (by ring : _ = ((1 + η)⁻¹ * τ ^ d * (1 - δ_gap) * (pS_val * S_box_p)) *
        ((1 + η)⁻¹ * τ ^ d * (1 - δ_gap) * (pT_val * T_box_q))).trans_le
        (mul_le_mul h1 h2 (by positivity) measureReal_nonneg)
    calc (1 + η)⁻¹ * (τ ^ d * (1 - δ_gap) * Real.sqrt (pS_val * pT_val * S_box_p * T_box_q))
        = Real.sqrt (((1 + η)⁻¹ * τ ^ d * (1 - δ_gap)) ^ 2 *
            (pS_val * pT_val * S_box_p * T_box_q)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      _ ≤ Real.sqrt (m.real S' * m.real T') := Real.sqrt_le_sqrt hprod
  have hr1p : 0 ≤ r₁ i := (hr₁ i).le
  have hr2p : 0 ≤ r₂ j := (hr₂ j).le
  have hC_eq : r₁ i * r₂ j * Real.sqrt (pS_val * pT_val * S_box_p * T_box_q) = C_pq := by
    have hrad : pS_val * pT_val * S_box_p * T_box_q =
        (A_ij * B_ij) * (S_i / U_m) * (T_j / V_m) *
          ((r₁ i)⁻¹ * (S_box_p / S_i) * ((r₂ j)⁻¹ * (T_box_q / T_j))) ^ 2 := by
      dsimp [pS_val, pT_val]
      field_simp [(hr₁ i).ne', (hr₂ j).ne', hU_m.ne', hV_m.ne', hS_i.ne', hT_j.ne']
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp [C_pq]; field_simp [(hr₁ i).ne', (hr₂ j).ne']
  have hC_nn : 0 ≤ C_pq := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (div_nonneg hSbp hS_i.le)) (div_nonneg hTbq hT_j.le)
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - θ₀) * C_pq
        ≤ ((1 + η)⁻¹ ^ 2 * τ ^ d * (1 - δ_gap)) * C_pq :=
          mul_le_mul_of_nonneg_right hfac_lo hC_nn
      _ = r₁ i * r₂ j * ((1 + η)⁻¹ * ((1 + η)⁻¹ * (τ ^ d * (1 - δ_gap) *
            Real.sqrt (pS_val * pT_val * S_box_p * T_box_q)))) := by rw [← hC_eq]; ring
      _ ≤ r₁ i * r₂ j * ((1 + η)⁻¹ * Real.sqrt (m.real S' * m.real T')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hST_sqrt_lo (by positivity))
            (by positivity)
      _ ≤ r₁ i * r₂ j * ∫ x in S', Real.sqrt (γ.jacobian x) ∂m :=
          mul_le_mul_of_nonneg_left hjac_lo (by positivity)
  · calc r₁ i * r₂ j * ∫ x in S', Real.sqrt (γ.jacobian x) ∂m
        ≤ r₁ i * r₂ j * ((1 + η) * Real.sqrt (m.real S' * m.real T')) :=
          mul_le_mul_of_nonneg_left hjac_hi (by positivity)
      _ ≤ r₁ i * r₂ j * ((1 + η) * ((1 + η) * (τ ^ d * (1 - δ_gap) *
            Real.sqrt (pS_val * pT_val * S_box_p * T_box_q)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hST_sqrt (by positivity))
            (by positivity)
      _ = ((1 + η) ^ 2 * τ ^ d * (1 - δ_gap)) * C_pq := by rw [← hC_eq]; ring
      _ ≤ (1 + θ₀) * C_pq := mul_le_mul_of_nonneg_right hfac_hi hC_nn
  · have hconst : ∫ x in S', F_cross x ∂m =
        ∫ x in S', (r₁ i * r₂ j * wfrKernel δ (u i) (v j)) *
          Real.sqrt (γ.jacobian x) ∂m := by
      refine setIntegral_congr_fun hS'_meas fun x hx ↦ ?_
      have hΦxT : Φ x ∈ T' := by dsimp only [T']; rw [← hmap]; exact ⟨x, hx, rfl⟩
      have hxU : x ∈ U i := hS_sub_U (image_mono (hBoxS_sub.trans'
        (closedCoordBox_mono b₀ cS fun l ↦ mul_le_of_le_one_left (hwS l).le hτ_lt.le)) hx)
      have hΦxV : Φ x ∈ V j := hT_sub_V (image_mono (hBoxT_sub.trans'
        (closedCoordBox_mono b₀ cT fun l ↦ mul_le_of_le_one_left (hwT l).le hτ_lt.le)) hΦxT)
      have hq₁x : q₁ x = .ray (u i) (r₁ i) (hr₁ i) := coneStep_apply_of_mem hxU
      have hq₂Φx : q₂ (Φ x) = .ray (v j) (r₂ j) (hr₂ j) := coneStep_apply_of_mem hΦxV
      have hγx_pos : 0 < γ.jacobian x := by
        rw [hjac x hx]
        exact mul_pos (div_pos (Finset.prod_pos fun _ _ ↦ mul_pos hτ_pos (hwT _))
          (Finset.prod_pos fun _ _ ↦ mul_pos hτ_pos (hwS _)))
          (div_pos (hρT_pos.trans_le (hTρ' (Φ x) hΦxT).1) (hρS_pos.trans_le (hSρ' x hx).1))
      have hγ_eq : γ x = Φ x := rfl
      simp only [F_cross, dirPart_def, hq₁x, coneAct_apply, hγ_eq, hq₂Φx,
        Metric.coneScale_ray (Real.sqrt_pos.2 hγx_pos), MetricCone.rad_ray, MetricCone.dirOr_ray]
      ring
    rw [hconst, integral_const_mul]; ring

private lemma coneStep_match_diffeo_boxes
    [ConnectedSpace M] [T2Space M] {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    {n₁ n₂ : ℕ} {U : Fin n₁ → Set M} (hUint : ∀ i, U i ⊆ I.interior M)
    {V : Fin n₂ → Set M} (hVint : ∀ j, V j ⊆ I.interior M)
    {η τ δ_gap : ℝ} (hη : 0 < η) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hδg_pos : 0 < δ_gap) (hδg_lt : δ_gap < 1)
    (N₁ : Fin n₁ → ℕ) (α₁ : ∀ i, Fin (N₁ i) → M)
    (c₁ : ∀ i, Fin (N₁ i) → E)
    (w₁ : ∀ i, Fin (N₁ i) → (Fin (Module.finrank ℝ E) → ℝ))
    (ρ₁ : ∀ i, Fin (N₁ i) → ℝ)
    (hw₁ : ∀ i p l, 0 < w₁ i p l)
    (ht₁ : ∀ i p, closedCoordBox (Module.finBasis ℝ E) (c₁ i p) (w₁ i p) ⊆
      interior (extChartAt I (α₁ i p)).target)
    (hS_sub : ∀ i p, (extChartAt I (α₁ i p)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (c₁ i p) (w₁ i p) ⊆ U i)
    (hS_disj : Pairwise (Disjoint on fun x : Σ i, Fin (N₁ i) ↦
      (extChartAt I (α₁ x.1 x.2)).symm ''
        closedCoordBox (Module.finBasis ℝ E) (c₁ x.1 x.2) (w₁ x.1 x.2)))
    (hρ₁ : ∀ i p, 0 < ρ₁ i p ∧
      ∀ x ∈ (extChartAt I (α₁ i p)).symm ''
          closedCoordBox (Module.finBasis ℝ E) (c₁ i p) (w₁ i p),
        ρ₁ i p ≤ TauCeti.chartVolumeDensity (I := I) (α₁ i p) x ∧
          TauCeti.chartVolumeDensity (I := I) (α₁ i p) x ≤ (1 + η) * ρ₁ i p)
    (N₂ : Fin n₂ → ℕ) (α₂ : ∀ j, Fin (N₂ j) → M)
    (c₂ : ∀ j, Fin (N₂ j) → E)
    (w₂ : ∀ j, Fin (N₂ j) → (Fin (Module.finrank ℝ E) → ℝ))
    (ρ₂ : ∀ j, Fin (N₂ j) → ℝ)
    (hw₂ : ∀ j q l, 0 < w₂ j q l)
    (ht₂ : ∀ j q, closedCoordBox (Module.finBasis ℝ E) (c₂ j q) (w₂ j q) ⊆
      interior (extChartAt I (α₂ j q)).target)
    (hT_sub : ∀ j q, (extChartAt I (α₂ j q)).symm ''
      closedCoordBox (Module.finBasis ℝ E) (c₂ j q) (w₂ j q) ⊆ V j)
    (hT_disj : Pairwise (Disjoint on fun y : Σ j, Fin (N₂ j) ↦
      (extChartAt I (α₂ y.1 y.2)).symm ''
        closedCoordBox (Module.finBasis ℝ E) (c₂ y.1 y.2) (w₂ y.1 y.2)))
    (hρ₂ : ∀ j q, 0 < ρ₂ j q ∧
      ∀ y ∈ (extChartAt I (α₂ j q)).symm ''
          closedCoordBox (Module.finBasis ℝ E) (c₂ j q) (w₂ j q),
        ρ₂ j q ≤ TauCeti.chartVolumeDensity (I := I) (α₂ j q) y ∧
          TauCeti.chartVolumeDensity (I := I) (α₂ j q) y ≤ (1 + η) * ρ₂ j q)
    {i₀ : Fin n₁} {p₀ : Fin (N₁ i₀)}
    (pS : Fin n₁ → Option (Σ j : Fin n₂, Fin (N₂ j)) → ℝ)
    (hpS_pos : ∀ i x, 0 < pS i x) (hpS_sum : ∀ i, ∑ x, pS i x = 1)
    (pT : Fin n₂ → Option (Σ i : Fin n₁, Fin (N₁ i)) → ℝ)
    (hpT_pos : ∀ j y, 0 < pT j y) (hpT_sum : ∀ j, ∑ y, pT j y = 1)
    (p_dump : Option (Σ j : Fin n₂, Fin (N₂ j)) → ℝ)
    (hp_dump_pos : ∀ x, 0 < p_dump x) (hp_dump_sum : ∑ x, p_dump x = 1) :
    let b₀ := Module.finBasis ℝ E
    let d := Module.finrank ℝ E
    let m := TauCeti.riemannianVolume I M
    let MatchIdx := ((Σ i : Fin n₁, Fin (N₁ i)) × (Σ j : Fin n₂, Fin (N₂ j))) ⊕
      (Σ j : Fin n₂, Fin (N₂ j))
    let S_box : ∀ i, Fin (N₁ i) → Set M := fun i p ↦
      (extChartAt I (α₁ i p)).symm '' closedCoordBox b₀ (c₁ i p) (w₁ i p)
    let T_box : ∀ j, Fin (N₂ j) → Set M := fun j q ↦
      (extChartAt I (α₂ j q)).symm '' closedCoordBox b₀ (c₂ j q) (w₂ j q)
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o)
      (α_S0 α_T0 : MatchIdx → M) (c_S0 c_T0 : MatchIdx → E)
      (w_S0 w_T0 : MatchIdx → (Fin d → ℝ)),
      let BoxS' : MatchIdx → Set M := fun idx ↦
        (extChartAt I (α_S0 idx)).symm ''
          closedCoordBox b₀ (c_S0 idx) (fun l ↦ τ * w_S0 idx l)
      let BoxT' : MatchIdx → Set M := fun idx ↦
        (extChartAt I (α_T0 idx)).symm ''
          closedCoordBox b₀ (c_T0 idx) (fun l ↦ τ * w_T0 idx l)
      (∀ idx l, 0 < w_S0 idx l) ∧ (∀ idx l, 0 < w_T0 idx l) ∧
      (∀ idx, closedCoordBox b₀ (c_S0 idx) (w_S0 idx) ⊆
        interior (extChartAt I (α_S0 idx)).target) ∧
      (∀ idx, closedCoordBox b₀ (c_T0 idx) (w_T0 idx) ⊆
        interior (extChartAt I (α_T0 idx)).target) ∧
      (∀ i p j q,
        α_S0 (.inl (⟨i, p⟩, ⟨j, q⟩)) = α₁ i p ∧
        α_T0 (.inl (⟨i, p⟩, ⟨j, q⟩)) = α₂ j q ∧
        closedCoordBox b₀ (c_S0 (.inl (⟨i, p⟩, ⟨j, q⟩)))
            (w_S0 (.inl (⟨i, p⟩, ⟨j, q⟩))) ⊆
          closedCoordBox b₀ (c₁ i p) (w₁ i p) ∧
        closedCoordBox b₀ (c_T0 (.inl (⟨i, p⟩, ⟨j, q⟩)))
            (w_T0 (.inl (⟨i, p⟩, ⟨j, q⟩))) ⊆
          closedCoordBox b₀ (c₂ j q) (w₂ j q)) ∧
      (∀ jq, BoxS' (.inr jq) ⊆ S_box i₀ p₀ ∧ BoxT' (.inr jq) ⊆ T_box jq.1 jq.2) ∧
      (∀ idx, Φ '' BoxS' idx = BoxT' idx) ∧
      (∀ idx, ∀ x ∈ BoxS' idx, (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo).jacobian x =
        ((∏ l, (τ * w_T0 idx l)) / (∏ l, (τ * w_S0 idx l))) *
          (TauCeti.chartVolumeDensity (I := I) (α_T0 idx) (Φ x) /
            TauCeti.chartVolumeDensity (I := I) (α_S0 idx) x)) ∧
      (∀ idx, MeasurableSet (BoxS' idx)) ∧ (∀ idx, MeasurableSet (BoxT' idx)) ∧
      Pairwise (Disjoint on BoxS') ∧ Pairwise (Disjoint on BoxT') ∧
      (∀ idx,
        let parent := match idx with
          | .inl (ip, _) => S_box ip.1 ip.2
          | .inr _ => S_box i₀ p₀
        let wt := match idx with
          | .inl (ip, jq) => (1 - δ_gap) * pS ip.1 (some jq)
          | .inr jq => (1 - δ_gap) ^ 2 * pS i₀ none * p_dump (some jq)
        (1 + η)⁻¹ * τ ^ d * wt * m.real parent ≤ m.real (BoxS' idx) ∧
          m.real (BoxS' idx) ≤ (1 + η) * τ ^ d * wt * m.real parent ∧
          0 < m.real (BoxS' idx)) ∧
      (∀ idx,
        let parent := match idx with
          | .inl (_, jq) => T_box jq.1 jq.2
          | .inr jq => T_box jq.1 jq.2
        let wt := match idx with
          | .inl (ip, jq) => (1 - δ_gap) * pT jq.1 (some ip)
          | .inr jq => (1 - δ_gap) * pT jq.1 none
        (1 + η)⁻¹ * τ ^ d * wt * m.real parent ≤ m.real (BoxT' idx) ∧
          m.real (BoxT' idx) ≤ (1 + η) * τ ^ d * wt * m.real parent ∧
          0 < m.real (BoxT' idx)) := by
  classical
  intro b₀ d m MatchIdx S_box T_box
  have hd_pos : 0 < d :=
    Module.finrank_pos_iff.2 (rank_pos_iff_nontrivial.1 (zero_lt_one.trans hdim))
  have hS_slice (i : Fin n₁) (p : Fin (N₁ i)) :=
    coordBox_slice_fintype hd_pos b₀ (c₁ i p) (w₁ i p) (hw₁ i p) (pS i) (hpS_pos i)
      (hpS_sum i) hδg_pos hδg_lt
  have hT_slice (j : Fin n₂) (q : Fin (N₂ j)) :=
    coordBox_slice_fintype hd_pos b₀ (c₂ j q) (w₂ j q) (hw₂ j q) (pT j) (hpT_pos j)
      (hpT_sum j) hδg_pos hδg_lt
  let cS1 := fun i p x ↦ (hS_slice i p).choose x
  let wS1 := fun i p x ↦ (hS_slice i p).choose_spec.choose x
  have hS1_spec (i : Fin n₁) (p : Fin (N₁ i)) := (hS_slice i p).choose_spec.choose_spec
  let cT1 := fun j q y ↦ (hT_slice j q).choose y
  let wT1 := fun j q y ↦ (hT_slice j q).choose_spec.choose y
  have hT1_spec (j : Fin n₂) (q : Fin (N₂ j)) := (hT_slice j q).choose_spec.choose_spec
  have hdump_slice := coordBox_slice_fintype hd_pos b₀ (cS1 i₀ p₀ none) (wS1 i₀ p₀ none)
    ((hS1_spec i₀ p₀).1 none) p_dump hp_dump_pos hp_dump_sum hδg_pos hδg_lt
  let cDump : (Σ j : Fin n₂, Fin (N₂ j)) → E := fun jq ↦ hdump_slice.choose (some jq)
  let wDump : (Σ j : Fin n₂, Fin (N₂ j)) → (Fin d → ℝ) :=
    fun jq ↦ hdump_slice.choose_spec.choose (some jq)
  have hdump_spec := hdump_slice.choose_spec.choose_spec
  let e_m := Fintype.equivFin MatchIdx
  let k_m := Fintype.card MatchIdx
  let α_S0 : MatchIdx → M := fun idx ↦ match idx with
    | .inl (ip, _) => α₁ ip.1 ip.2 | .inr _ => α₁ i₀ p₀
  let c_S0 : MatchIdx → E := fun idx ↦ match idx with
    | .inl (ip, jq) => cS1 ip.1 ip.2 (some jq) | .inr jq => cDump jq
  let w_S0 : MatchIdx → (Fin d → ℝ) := fun idx ↦ match idx with
    | .inl (ip, jq) => wS1 ip.1 ip.2 (some jq) | .inr jq => wDump jq
  let α_T0 : MatchIdx → M := fun idx ↦ match idx with
    | .inl (_, jq) => α₂ jq.1 jq.2 | .inr jq => α₂ jq.1 jq.2
  let c_T0 : MatchIdx → E := fun idx ↦ match idx with
    | .inl (ip, jq) => cT1 jq.1 jq.2 (some ip) | .inr jq => cT1 jq.1 jq.2 none
  let w_T0 : MatchIdx → (Fin d → ℝ) := fun idx ↦ match idx with
    | .inl (ip, jq) => wT1 jq.1 jq.2 (some ip) | .inr jq => wT1 jq.1 jq.2 none
  let BoxS0 : MatchIdx → Set M := fun idx ↦
    (extChartAt I (α_S0 idx)).symm '' closedCoordBox b₀ (c_S0 idx) (w_S0 idx)
  let BoxT0 : MatchIdx → Set M := fun idx ↦
    (extChartAt I (α_T0 idx)).symm '' closedCoordBox b₀ (c_T0 idx) (w_T0 idx)
  have hBoxS_sub (idx : MatchIdx) : closedCoordBox b₀ (c_S0 idx) (w_S0 idx) ⊆
      closedCoordBox b₀
        (match idx with | .inl (ip, _) => c₁ ip.1 ip.2 | .inr _ => c₁ i₀ p₀)
        (match idx with | .inl (ip, _) => w₁ ip.1 ip.2 | .inr _ => w₁ i₀ p₀) := by
    cases idx with
    | inl p => exact (hS1_spec p.1.1 p.1.2).2.1 (some p.2)
    | inr jq => exact (hdump_spec.2.1 (some jq)).trans ((hS1_spec i₀ p₀).2.1 none)
  have hBoxT_sub (idx : MatchIdx) : closedCoordBox b₀ (c_T0 idx) (w_T0 idx) ⊆
      closedCoordBox b₀
        (match idx with | .inl (_, jq) => c₂ jq.1 jq.2 | .inr jq => c₂ jq.1 jq.2)
        (match idx with | .inl (_, jq) => w₂ jq.1 jq.2 | .inr jq => w₂ jq.1 jq.2) := by
    cases idx with
    | inl p => exact (hT1_spec p.2.1 p.2.2).2.1 (some p.1)
    | inr jq => exact (hT1_spec jq.1 jq.2).2.1 none
  have hw_S0 (idx : MatchIdx) (l : Fin d) : 0 < w_S0 idx l := by
    cases idx with
    | inl p => exact (hS1_spec p.1.1 p.1.2).1 (some p.2) l
    | inr jq => exact hdump_spec.1 (some jq) l
  have hw_T0 (idx : MatchIdx) (l : Fin d) : 0 < w_T0 idx l := by
    cases idx with
    | inl p => exact (hT1_spec p.2.1 p.2.2).1 (some p.1) l
    | inr jq => exact (hT1_spec jq.1 jq.2).1 none l
  have ht_S0 (idx : MatchIdx) :
      closedCoordBox b₀ (c_S0 idx) (w_S0 idx) ⊆ interior (extChartAt I (α_S0 idx)).target := by
    cases idx with
    | inl p => exact (hBoxS_sub (.inl p)).trans (ht₁ p.1.1 p.1.2)
    | inr jq => exact (hBoxS_sub (.inr jq)).trans (ht₁ i₀ p₀)
  have ht_T0 (idx : MatchIdx) :
      closedCoordBox b₀ (c_T0 idx) (w_T0 idx) ⊆ interior (extChartAt I (α_T0 idx)).target := by
    cases idx with
    | inl p => exact (hBoxT_sub (.inl p)).trans (ht₂ p.2.1 p.2.2)
    | inr jq => exact (hBoxT_sub (.inr jq)).trans (ht₂ jq.1 jq.2)
  have hS0_eq : BoxS0 = fun idx : MatchIdx ↦ match idx with
      | .inl (ip, jq) =>
        (extChartAt I (α₁ ip.1 ip.2)).symm ''
          closedCoordBox b₀ (cS1 ip.1 ip.2 (some jq)) (wS1 ip.1 ip.2 (some jq))
      | .inr jq =>
        (extChartAt I (α₁ i₀ p₀)).symm ''
          closedCoordBox b₀ (cDump jq) (wDump jq) := funext fun idx ↦ by
    cases idx with | inl p => rfl | inr jq => rfl
  have hS0_disj : Pairwise (Disjoint on BoxS0) := by
    rw [hS0_eq]
    exact coneStep_matchS_disj α₁ c₁ w₁ ht₁ hS_disj cS1 wS1
      (fun i p x ↦ (hS1_spec i p).2.1 x)
      (fun i p ↦ (hS1_spec i p).2.2.1) cDump wDump (fun jq ↦ hdump_spec.2.1 (some jq))
      (fun jq₁ jq₂ hne ↦ hdump_spec.2.2.1 (Option.some_injective _ |>.ne hne))
  have hT0_eq : BoxT0 = fun idx : MatchIdx ↦ match idx with
      | .inl (ip, jq) =>
        (extChartAt I (α₂ jq.1 jq.2)).symm ''
          closedCoordBox b₀ (cT1 jq.1 jq.2 (some ip)) (wT1 jq.1 jq.2 (some ip))
      | .inr jq =>
        (extChartAt I (α₂ jq.1 jq.2)).symm ''
          closedCoordBox b₀ (cT1 jq.1 jq.2 none) (wT1 jq.1 jq.2 none) := funext fun idx ↦ by
    cases idx with | inl p => rfl | inr jq => rfl
  have hT0_disj : Pairwise (Disjoint on BoxT0) := by
    rw [hT0_eq]
    exact coneStep_matchT_disj α₂ c₂ w₂ ht₂ hT_disj cT1 wT1
      (fun j q y ↦ (hT1_spec j q).2.1 y)
      (fun j q ↦ (hT1_spec j q).2.2.1)
  let x_S (k : Fin k_m) : M := (extChartAt I (α_S0 (e_m.symm k))).symm (c_S0 (e_m.symm k))
  let y_T (k : Fin k_m) : M := (extChartAt I (α_T0 (e_m.symm k))).symm (c_T0 (e_m.symm k))
  have hxS_t (k : Fin k_m) : c_S0 (e_m.symm k) ∈ (extChartAt I (α_S0 (e_m.symm k))).target :=
    (ht_S0 (e_m.symm k)).trans interior_subset
      (mem_closedCoordBox_iff.2 fun j ↦ by simp [(hw_S0 (e_m.symm k) j).le])
  have hyT_t (k : Fin k_m) : c_T0 (e_m.symm k) ∈ (extChartAt I (α_T0 (e_m.symm k))).target :=
    (ht_T0 (e_m.symm k)).trans interior_subset
      (mem_closedCoordBox_iff.2 fun j ↦ by simp [(hw_T0 (e_m.symm k) j).le])
  have hcx_S (k : Fin k_m) : extChartAt I (α_S0 (e_m.symm k)) (x_S k) = c_S0 (e_m.symm k) :=
    (extChartAt I _).right_inv (hxS_t k)
  have hcy_T (k : Fin k_m) : extChartAt I (α_T0 (e_m.symm k)) (y_T k) = c_T0 (e_m.symm k) :=
    (extChartAt I _).right_inv (hyT_t k)
  have hS0_int (idx : MatchIdx) : BoxS0 idx ⊆ I.interior M := by
    cases idx with
    | inl p => exact (image_mono (hBoxS_sub (.inl p))).trans ((hS_sub p.1.1 p.1.2).trans (hUint _))
    | inr jq => exact (image_mono (hBoxS_sub (.inr jq))).trans ((hS_sub i₀ p₀).trans (hUint _))
  have hT0_int (idx : MatchIdx) : BoxT0 idx ⊆ I.interior M := by
    cases idx with
    | inl p => exact (image_mono (hBoxT_sub (.inl p))).trans ((hT_sub p.2.1 p.2.2).trans (hVint _))
    | inr jq => exact (image_mono (hBoxT_sub (.inr jq))).trans ((hT_sub jq.1 jq.2).trans (hVint _))
  obtain ⟨Φ, hΦo, hΦ_map, hΦ_jac⟩ := Diffeomorph.exists_diffeomorph_match_boxes hdim o
    (x_S := x_S) (α_S := fun k ↦ α_S0 (e_m.symm k))
    (y_T := y_T) (α_T := fun k ↦ α_T0 (e_m.symm k))
    (w_S := fun k ↦ w_S0 (e_m.symm k)) (w_T := fun k ↦ w_T0 (e_m.symm k))
    (fun k l ↦ hw_S0 _ l) (fun k l ↦ hw_T0 _ l)
    (fun k ↦ by rw [← extChartAt_source (I := I)]; exact (extChartAt I _).map_target (hxS_t k))
    (fun k ↦ by rw [← extChartAt_source (I := I)]; exact (extChartAt I _).map_target (hyT_t k))
    (fun k ↦ by rw [hcx_S k]; exact ht_S0 _) (fun k ↦ by rw [hcy_T k]; exact ht_T0 _)
    (fun k ↦ by rw [hcx_S k]; exact hS0_int _) (fun k ↦ by rw [hcy_T k]; exact hT0_int _)
    (fun k₁ k₂ hk ↦ hS0_disj (e_m.symm.injective.ne hk) |>.mono
      (by dsimp only; rw [hcx_S k₁]) (by dsimp only; rw [hcx_S k₂]))
    (fun k₁ k₂ hk ↦ hT0_disj (e_m.symm.injective.ne hk) |>.mono
      (by dsimp only; rw [hcy_T k₁]) (by dsimp only; rw [hcy_T k₂]))
    hτ_pos hτ_lt
  refine ⟨Φ, hΦo, α_S0, α_T0, c_S0, c_T0, w_S0, w_T0, hw_S0, hw_T0, ht_S0, ht_T0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p j q
    exact ⟨rfl, rfl, hBoxS_sub (.inl (⟨i, p⟩, ⟨j, q⟩)),
      hBoxT_sub (.inl (⟨i, p⟩, ⟨j, q⟩))⟩
  · intro jq
    refine ⟨(image_mono (closedCoordBox_mono b₀ (c_S0 (.inr jq)) fun l ↦
        mul_le_of_le_one_left (hw_S0 (.inr jq) l).le hτ_lt.le)).trans
        (image_mono (hBoxS_sub (.inr jq))),
      (image_mono (closedCoordBox_mono b₀ (c_T0 (.inr jq)) fun l ↦
        mul_le_of_le_one_left (hw_T0 (.inr jq) l).le hτ_lt.le)).trans
        (image_mono (hBoxT_sub (.inr jq)))⟩
  · intro idx
    have hcx' : extChartAt I (α_S0 idx) (x_S (e_m idx)) = c_S0 idx := by
      have hk := hcx_S (e_m idx); rwa [e_m.symm_apply_apply] at hk
    have hcy' : extChartAt I (α_T0 idx) (y_T (e_m idx)) = c_T0 idx := by
      have hk := hcy_T (e_m idx); rwa [e_m.symm_apply_apply] at hk
    have h := hΦ_map (e_m idx); dsimp only at h
    rwa [e_m.symm_apply_apply, hcx', hcy'] at h
  · intro idx x hx
    have hcx' : extChartAt I (α_S0 idx) (x_S (e_m idx)) = c_S0 idx := by
      have hk := hcx_S (e_m idx); rwa [e_m.symm_apply_apply] at hk
    have h := hΦ_jac (e_m idx) x (by dsimp only; rwa [e_m.symm_apply_apply, hcx'])
    rw [e_m.symm_apply_apply] at h
    have hprod_rat : (∏ l, τ * w_T0 idx l) / (∏ l, τ * w_S0 idx l) =
        (∏ l, w_T0 idx l) / (∏ l, w_S0 idx l) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      exact mul_div_mul_left _ _ (pow_ne_zero d hτ_pos.ne')
    simpa [hprod_rat] using h
  · intro idx
    have ht' := (closedCoordBox_mono b₀ (c_S0 idx) fun l ↦
      mul_le_of_le_one_left (hw_S0 idx l).le hτ_lt.le).trans (ht_S0 idx)
    exact ((isCompact_closedCoordBox b₀ _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm _).mono (ht'.trans interior_subset))).measurableSet
  · intro idx
    have ht' := (closedCoordBox_mono b₀ (c_T0 idx) fun l ↦
      mul_le_of_le_one_left (hw_T0 idx l).le hτ_lt.le).trans (ht_T0 idx)
    exact ((isCompact_closedCoordBox b₀ _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm _).mono (ht'.trans interior_subset))).measurableSet
  · exact fun a b hne ↦ (hS0_disj hne).mono
      (image_mono (closedCoordBox_mono b₀ _ fun l ↦
        mul_le_of_le_one_left (hw_S0 a l).le hτ_lt.le))
      (image_mono (closedCoordBox_mono b₀ _ fun l ↦
        mul_le_of_le_one_left (hw_S0 b l).le hτ_lt.le))
  · exact fun a b hne ↦ (hT0_disj hne).mono
      (image_mono (closedCoordBox_mono b₀ _ fun l ↦
        mul_le_of_le_one_left (hw_T0 a l).le hτ_lt.le))
      (image_mono (closedCoordBox_mono b₀ _ fun l ↦
        mul_le_of_le_one_left (hw_T0 b l).le hτ_lt.le))
  · intro idx
    cases idx with
    | inl p =>
      rcases p with ⟨⟨i, p⟩, jq⟩
      exact shrink_closedCoordBox_vol_bounds (hw₁ i p) (fun l ↦ hw_S0 (.inl (⟨i, p⟩, jq)) l)
        (ht₁ i p) (hBoxS_sub (.inl (⟨i, p⟩, jq))) (hρ₁ i p).1 hη (hρ₁ i p).2
        hτ_pos hτ_lt (mul_pos (sub_pos.2 hδg_lt) (hpS_pos i (some jq)))
        ((hS1_spec i p).2.2.2.2 (some jq))
    | inr jq =>
      have hhaar_eq : b₀.addHaar (closedCoordBox b₀ (c_S0 (.inr jq)) (w_S0 (.inr jq))) =
          ENNReal.ofReal ((1 - δ_gap) ^ 2 * pS i₀ none * p_dump (some jq)) *
            b₀.addHaar (closedCoordBox b₀ (c₁ i₀ p₀) (w₁ i₀ p₀)) := by
        rw [hdump_spec.2.2.2.2 (some jq), (hS1_spec i₀ p₀).2.2.2.2 none, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg (sub_pos.2 hδg_lt).le (hp_dump_pos (some jq)).le)]
        congr 2; ring
      exact shrink_closedCoordBox_vol_bounds (hw₁ i₀ p₀) (fun l ↦ hw_S0 (.inr jq) l)
        (ht₁ i₀ p₀) (hBoxS_sub (.inr jq)) (hρ₁ i₀ p₀).1 hη (hρ₁ i₀ p₀).2
        hτ_pos hτ_lt
        (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.2 hδg_lt)) (hpS_pos i₀ none))
          (hp_dump_pos (some jq)))
        hhaar_eq
  · intro idx
    cases idx with
    | inl p =>
      rcases p with ⟨ip, ⟨j, q⟩⟩
      exact shrink_closedCoordBox_vol_bounds (hw₂ j q)
        (fun l ↦ hw_T0 (.inl (ip, ⟨j, q⟩)) l)
        (ht₂ j q) (hBoxT_sub (.inl (ip, ⟨j, q⟩))) (hρ₂ j q).1 hη (hρ₂ j q).2
        hτ_pos hτ_lt (mul_pos (sub_pos.2 hδg_lt) (hpT_pos j (some ip)))
        ((hT1_spec j q).2.2.2.2 (some ip))
    | inr jq =>
      rcases jq with ⟨j, q⟩
      exact shrink_closedCoordBox_vol_bounds (hw₂ j q) (fun l ↦ hw_T0 (.inr ⟨j, q⟩) l)
        (ht₂ j q) (hBoxT_sub (.inr ⟨j, q⟩)) (hρ₂ j q).1 hη (hρ₂ j q).2 hτ_pos hτ_lt
        (mul_pos (sub_pos.2 hδg_lt) (hpT_pos j none)) ((hT1_spec j q).2.2.2.2 none)

end ManifoldHelpers

end StepRealizationHelpers

section
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- Smooth diffeomorphism realization for finite cone-step maps on nonempty pairwise disjoint
open sets inside `I.interior M`. -/
theorem exists_diffeomorph_coneL2Dist_coneAct_lt_of_coneStep_nonempty
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : 1 < Module.rank ℝ E)
    (o : TauCeti.Manifold.Orientation I M ι)
    [MetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {U : Fin n₁ → Set M} (hUo : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U))
    (hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ⊤)
    (hUint : ∀ i, U i ⊆ I.interior M)
    (hUpos : ∀ i, 0 < (TauCeti.riemannianVolume I M).real (U i))
    {V : Fin n₂ → Set M} (hVo : ∀ j, IsOpen (V j)) (hVd : Pairwise (Disjoint on V))
    (hVfin : ∀ j, TauCeti.riemannianVolume I M (V j) < ⊤)
    (hVint : ∀ j, V j ⊆ I.interior M)
    (hVpos : ∀ j, 0 < (TauCeti.riemannianVolume I M).real (V j))
    (u : Fin n₁ → N) (r₁ : Fin n₁ → ℝ) (hr₁ : ∀ i, 0 < r₁ i)
    (v : Fin n₂ → N) (r₂ : Fin n₂ → ℝ) (hr₂ : ∀ j, 0 < r₂ j)
    (u₀ : N) {ε : ℝ} (hε : 0 < ε) :
    let m := TauCeti.riemannianVolume I M
    let q₁ := coneStep m U (fun i ↦ (hUo i).measurableSet) hUd hUfin u r₁ hr₁
    let q₂ := coneStep m V (fun j ↦ (hVo j).measurableSet) hVd hVfin v r₂ hr₂
    ∃ (Φ : M ≃ₘ^∞⟮I, I⟯ M) (hΦo : Φ.IsOrientationPreserving o o),
      coneL2Dist δ q₁ (coneAct q₂ (OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo)) <
        wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) + ε := by
  classical
  intro m q₁ q₂
  set d : ℕ := Module.finrank ℝ E
  let b₀ := Module.finBasis ℝ E
  have hd_pos : 0 < d :=
    Module.finrank_pos_iff.2 (rank_pos_iff_nontrivial.1 (zero_lt_one.trans hdim))
  let a : Fin n₁ → ℝ := fun i ↦ r₁ i ^ 2 * m.real (U i)
  let b : Fin n₂ → ℝ := fun j ↦ r₂ j ^ 2 * m.real (V j)
  have ha : ∀ i, 0 < a i := fun i ↦ mul_pos (sq_pos_of_pos (hr₁ i)) (hUpos i)
  have hb : ∀ j, 0 < b j := fun j ↦ mul_pos (sq_pos_of_pos (hr₂ j)) (hVpos j)
  set μ₁ := conePushforwardMeasure q₁ u₀
  set μ₂ := conePushforwardMeasure q₂ u₀
  have hμ₁_eq : μ₁ = ∑ i : Fin n₁, ENNReal.ofReal (a i) • Measure.dirac (u i) :=
    conePushforwardMeasure_coneStep U _ hUd hUfin u r₁ hr₁ u₀
  have hμ₂_eq : μ₂ = ∑ j : Fin n₂, ENNReal.ofReal (b j) • Measure.dirac (v j) :=
    conePushforwardMeasure_coneStep V _ hVd hVfin v r₂ hr₂ u₀
  set wfrD := wfrDist δ μ₁ μ₂
  set ε_sq : ℝ := ε ^ 2 + 2 * wfrD * ε
  have hwfrD_nn : 0 ≤ wfrD := wfrDist_nonneg δ μ₁ μ₂
  set ε₁ : ℝ := ε_sq / 4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨A, B, hAB_pos, hrow_lt, hcol_lt, hAB_wfr⟩ :=
    exists_strict_discrete_weights_wfrDist_sq_add_gt δ hn₁ hn₂ u v ha hb hε₁
  rw [← hμ₁_eq, ← hμ₂_eq] at hAB_wfr
  set M_AB : ℝ := ∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) + 1
  have hM_AB : 0 < M_AB := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) one_pos
  let i₀ : Fin n₁ := ⟨0, hn₁⟩
  let j₀ : Fin n₂ := ⟨0, hn₂⟩
  set R₁_max : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ r₁ i ^ 2) + 1
  set R₂_max : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ _⟩ (fun j ↦ r₂ j ^ 2) + 1
  have hR₁_bd (i : Fin n₁) : r₁ i ^ 2 ≤ R₁_max :=
    (Finset.le_sup' (fun i ↦ r₁ i ^ 2) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hR₂_bd (j : Fin n₂) : r₂ j ^ 2 ≤ R₂_max :=
    (Finset.le_sup' (fun j ↦ r₂ j ^ 2) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hR₁_pos : 0 < R₁_max := lt_of_lt_of_le (sq_pos_of_pos (hr₁ i₀)) (hR₁_bd i₀)
  have hR₂_pos : 0 < R₂_max := lt_of_lt_of_le (sq_pos_of_pos (hr₂ j₀)) (hR₂_bd j₀)
  set V_tot : ℝ := ∑ j, m.real (V j)
  set θ₀ : ℝ := min (1 / 4) (ε₁ / (16 * δ ^ 2 * M_AB + 1))
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (by positivity)
  have hθ₀_half : θ₀ ≤ 1 / 4 := min_le_left _ _
  have hθ₀_err : 16 * δ ^ 2 * θ₀ * M_AB < ε₁ := by
    have h1 : θ₀ ≤ ε₁ / (16 * δ ^ 2 * M_AB + 1) := min_le_right _ _
    have h2 : 16 * δ ^ 2 * θ₀ * M_AB ≤
        (16 * δ ^ 2 * M_AB) * (ε₁ / (16 * δ ^ 2 * M_AB + 1)) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * δ ^ 2 * M_AB by positivity); linarith
    have h3 : (16 * δ ^ 2 * M_AB) * (ε₁ / (16 * δ ^ 2 * M_AB + 1)) < ε₁ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hM_AB, sq_nonneg δ]
    exact h2.trans_lt h3
  set η_dump : ℝ := ε₁ ^ 2 / (128 * δ ^ 4 * R₁_max * (∑ j, b j + 1) + 1)
  set η_res : ℝ := ε₁ ^ 2 / (128 * δ ^ 4 * (∑ i, a i + 1) * R₂_max + 1)
  have hη_dump : 0 < η_dump := by positivity
  have hη_res : 0 < η_res := by positivity
  set γ_tol : ℝ := min (θ₀ / 10) (η_res / (10 * V_tot + 1))
  have hγ_pos : 0 < γ_tol := lt_min (by positivity) (by positivity)
  set η : ℝ := γ_tol / 3
  set δ_gap : ℝ := γ_tol
  set τ : ℝ := 1 - γ_tol / (d : ℝ)
  obtain ⟨hη_pos, hτ_pos, hτ_lt, hγ_half, hτ_pow, hη_inv, hη_inv_sq, hη_sq_hi,
      hfactor_lo, hfactor_hi⟩ :=
    coneStep_tol_ineqs hd_pos hθ₀_pos hθ₀_half hγ_pos (min_le_left _ _)
  have hδg_pos : 0 < δ_gap := hγ_pos
  have hδg_lt : δ_gap < 1 := hγ_half.trans_lt (by norm_num)
  set U_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ fun i ↦ m.real (U i)
  set V_min : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ _⟩ fun j ↦ m.real (V j)
  have hU_min : 0 < U_min := (Finset.lt_inf'_iff _).2 fun i _ ↦ hUpos i
  have hV_min : 0 < V_min := (Finset.lt_inf'_iff _).2 fun j _ ↦ hVpos j
  set ε_cov : ℝ := min (γ_tol * min U_min V_min) (η_res / (2 * (n₂ : ℝ) + 1))
  have hε_cov : 0 < ε_cov := lt_min (mul_pos hγ_pos (lt_min hU_min hV_min)) (by positivity)
  obtain ⟨N₁, α₁, c₁, w₁, ρ₁, hN₁_pos, hw₁, ht₁,
      hS_sub, hS_disj, hρ₁, hS_meas, hS_cov⟩ :=
    exists_boxes_cover_family hUo hUd hUfin hUint hUpos hη_pos hε_cov
  obtain ⟨N₂, α₂, c₂, w₂, ρ₂, hN₂_pos, hw₂, ht₂,
      hT_sub, hT_disj, hρ₂, hT_meas, hT_cov⟩ :=
    exists_boxes_cover_family hVo hVd hVfin hVint hVpos hη_pos hε_cov
  let S_box : ∀ i, Fin (N₁ i) → Set M := fun i p ↦
    (extChartAt I (α₁ i p)).symm '' closedCoordBox b₀ (c₁ i p) (w₁ i p)
  let T_box : ∀ j, Fin (N₂ j) → Set M := fun j q ↦
    (extChartAt I (α₂ j q)).symm '' closedCoordBox b₀ (c₂ j q) (w₂ j q)
  let S_tot : Fin n₁ → ℝ := fun i ↦ ∑ p, m.real (S_box i p)
  let T_tot : Fin n₂ → ℝ := fun j ↦ ∑ q, m.real (T_box j q)
  let κS := Option (Σ j : Fin n₂, Fin (N₂ j))
  let κT := Option (Σ i : Fin n₁, Fin (N₁ i))
  let pS : Fin n₁ → κS → ℝ := fun i x ↦ match x with
    | some ⟨j, q⟩ => (A i j / a i) * (m.real (T_box j q) / T_tot j)
    | none => 1 - ∑ j, A i j / a i
  let pT : Fin n₂ → κT → ℝ := fun j y ↦ match y with
    | some ⟨i, p⟩ => (B i j / b j) * (m.real (S_box i p) / S_tot i)
    | none => 1 - ∑ i, B i j / b j
  have hpS_pos (i : Fin n₁) (x : κS) : 0 < pS i x := by
    cases x with
    | some jq =>
      exact mul_pos (div_pos (hAB_pos i jq.1).1 (ha i))
        (div_pos (hT_meas jq.1 jq.2).1 (hT_cov jq.1).1)
    | none =>
      have hdiv : ∑ j, A i j / a i < 1 := by
        rw [← Finset.sum_div, div_lt_one (ha i)]; exact hrow_lt i
      exact sub_pos.2 hdiv
  have hpS_sum (i : Fin n₁) : ∑ x : κS, pS i x = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    have hsum : ∑ j : Fin n₂, ∑ q : Fin (N₂ j), pS i (some ⟨j, q⟩) =
        ∑ j, A i j / a i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [pS, ← Finset.mul_sum, ← Finset.sum_div]
      change A i j / a i * (T_tot j / T_tot j) = _
      rw [div_self (hT_cov j).1.ne', mul_one]
    rw [hsum]; simp [pS]
  have hpT_pos (j : Fin n₂) (y : κT) : 0 < pT j y := by
    cases y with
    | some ip =>
      exact mul_pos (div_pos (hAB_pos ip.1 j).2 (hb j))
        (div_pos (hS_meas ip.1 ip.2).1 (hS_cov ip.1).1)
    | none =>
      have hdiv : ∑ i, B i j / b j < 1 := by
        rw [← Finset.sum_div, div_lt_one (hb j)]; exact hcol_lt j
      exact sub_pos.2 hdiv
  have hpT_sum (j : Fin n₂) : ∑ y : κT, pT j y = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    have hsum : ∑ i : Fin n₁, ∑ p : Fin (N₁ i), pT j (some ⟨i, p⟩) =
        ∑ i, B i j / b j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pT, ← Finset.mul_sum, ← Finset.sum_div]
      change B i j / b j * (S_tot i / S_tot i) = _
      rw [div_self (hS_cov i).1.ne', mul_one]
    rw [hsum]; simp [pT]
  let p₀ : Fin (N₁ i₀) := ⟨0, hN₁_pos i₀⟩
  set K_V : ℕ := ∑ j : Fin n₂, N₂ j
  have hKV_pos : 0 < K_V := Finset.sum_pos (fun j _ ↦ hN₂_pos j) ⟨j₀, Finset.mem_univ _⟩
  set lam_dump : ℝ := min (1 / 2) (η_dump / (2 * m.real (U i₀) + 1))
  have hlam_pos : 0 < lam_dump := lt_min (by norm_num) (by positivity)
  have hlam_lt : lam_dump < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let p_dump : κS → ℝ := fun x ↦ match x with
    | some _ => lam_dump / (K_V : ℝ)
    | none => 1 - lam_dump
  have hp_dump_pos (x : κS) : 0 < p_dump x := by
    cases x with
    | some _ => exact div_pos hlam_pos (Nat.cast_pos.2 hKV_pos)
    | none => exact sub_pos.2 hlam_lt
  have hp_dump_sum : ∑ x : κS, p_dump x = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    have hcnt : ∑ j : Fin n₂, ∑ _q : Fin (N₂ j), p_dump (some ⟨j, _q⟩) = lam_dump := by
      simp only [p_dump, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        ← Nat.cast_sum]
      change (K_V : ℝ) * (lam_dump / (K_V : ℝ)) = lam_dump
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hKV_pos.ne')]
    rw [hcnt]; simp [p_dump]
  obtain ⟨Φ, hΦo, α_S0, α_T0, c_S0, c_T0, w_S0, w_T0, hw_S0, hw_T0, ht_S0, ht_T0, h_inl_prop,
      h_inr_sub, hBoxS'_map, hBoxS'_jac, hS'_meas, hT'_meas, hS'_disj, hT'_disj, hBoxS'_vol,
      hBoxT'_vol⟩ :=
    coneStep_match_diffeo_boxes hdim o hUint hVint hη_pos hτ_pos hτ_lt hδg_pos hδg_lt
      N₁ α₁ c₁ w₁ ρ₁ hw₁ ht₁ hS_sub hS_disj hρ₁
      N₂ α₂ c₂ w₂ ρ₂ hw₂ ht₂ hT_sub hT_disj hρ₂
      pS hpS_pos hpS_sum pT hpT_pos hpT_sum p_dump hp_dump_pos hp_dump_sum
  refine ⟨Φ, hΦo, ?_⟩
  let γ := OrientedBiLipDiffeo.ofDiffeomorph Φ hΦo
  let MatchIdx := ((Σ i : Fin n₁, Fin (N₁ i)) × (Σ j : Fin n₂, Fin (N₂ j))) ⊕
    (Σ j : Fin n₂, Fin (N₂ j))
  let BoxS' : MatchIdx → Set M := fun idx ↦
    (extChartAt I (α_S0 idx)).symm '' closedCoordBox b₀ (c_S0 idx) (fun l ↦ τ * w_S0 idx l)
  let BoxT' : MatchIdx → Set M := fun idx ↦
    (extChartAt I (α_T0 idx)).symm '' closedCoordBox b₀ (c_T0 idx) (fun l ↦ τ * w_T0 idx l)
  set K_match : Set M :=
    ⋃ p : ((Σ i : Fin n₁, Fin (N₁ i)) × (Σ j : Fin n₂, Fin (N₂ j))), BoxS' (.inl p)
  set K_dump : Set M := ⋃ jq : (Σ j : Fin n₂, Fin (N₂ j)), BoxS' (.inr jq)
  set T_all : Set M := ⋃ idx : MatchIdx, BoxT' idx
  set K_all : Set M := K_match ∪ K_dump
  have hK_match_meas : MeasurableSet K_match := MeasurableSet.iUnion fun p ↦ hS'_meas (.inl p)
  have hK_dump_meas : MeasurableSet K_dump := MeasurableSet.iUnion fun jq ↦ hS'_meas (.inr jq)
  have hK_all_meas : MeasurableSet K_all := hK_match_meas.union hK_dump_meas
  have hT_all_meas : MeasurableSet T_all := MeasurableSet.iUnion fun idx ↦ hT'_meas idx
  have hK_disj : Disjoint K_match K_dump :=
    disjoint_iUnion_left.2 fun _ ↦ disjoint_iUnion_right.2 fun _ ↦ hS'_disj (by simp)
  have hK_map : Φ '' K_all = T_all := by
    ext y; constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · obtain ⟨p, hxp⟩ := mem_iUnion.1 hx
        have hm : Φ '' BoxS' (.inl p) = BoxT' (.inl p) := hBoxS'_map (.inl p)
        exact mem_iUnion.2 ⟨.inl p, hm ▸ ⟨x, hxp, rfl⟩⟩
      · obtain ⟨jq, hxjq⟩ := mem_iUnion.1 hx
        have hm : Φ '' BoxS' (.inr jq) = BoxT' (.inr jq) := hBoxS'_map (.inr jq)
        exact mem_iUnion.2 ⟨.inr jq, hm ▸ ⟨x, hxjq, rfl⟩⟩
    · intro hy
      obtain ⟨idx, hyidx⟩ := mem_iUnion.1 hy
      have hm : Φ '' BoxS' idx = BoxT' idx := hBoxS'_map idx
      obtain ⟨x, hx, rfl⟩ := hm ▸ hyidx
      cases idx with
      | inl p => exact ⟨x, Or.inl (mem_iUnion.2 ⟨p, hx⟩), rfl⟩
      | inr jq => exact ⟨x, Or.inr (mem_iUnion.2 ⟨jq, hx⟩), rfl⟩
  let u₁ : M → N := dirPart q₁ u₀
  let u₂ : M → N := dirPart (coneAct q₂ γ) u₀
  let F_cross : M → ℝ := fun x ↦
    (q₁ x).rad * (coneAct q₂ γ x).rad * wfrKernel δ (u₁ x) (u₂ x)
  have hF_int : Integrable F_cross m := integrable_rad_mul_wfrKernel δ u₀ q₁ (coneAct q₂ γ)
  have hMatch_box_int (i : Fin n₁) (p : Fin (N₁ i)) (j : Fin n₂) (q : Fin (N₂ j)) :
      let idx : MatchIdx := .inl (⟨i, p⟩, ⟨j, q⟩)
      let C_pq := Real.sqrt (A i j * B i j) *
        Real.sqrt (S_tot i / m.real (U i)) * Real.sqrt (T_tot j / m.real (V j)) *
        (m.real (S_box i p) / S_tot i) * (m.real (T_box j q) / T_tot j)
      (1 - θ₀) * C_pq ≤
          r₁ i * r₂ j * ∫ x in BoxS' idx, Real.sqrt (γ.jacobian x) ∂m ∧
        r₁ i * r₂ j * ∫ x in BoxS' idx, Real.sqrt (γ.jacobian x) ∂m ≤
          (1 + θ₀) * C_pq ∧
        ∫ x in BoxS' idx, F_cross x ∂m =
          (r₁ i * r₂ j * ∫ x in BoxS' idx, Real.sqrt (γ.jacobian x) ∂m) *
            wfrKernel δ (u i) (v j) := by
    let idx : MatchIdx := .inl (⟨i, p⟩, ⟨j, q⟩)
    obtain ⟨hαS, hαT, hsubS, hsubT⟩ := h_inl_prop i p j q
    obtain ⟨hSv_lo, hSv_hi, _⟩ := hBoxS'_vol idx
    obtain ⟨hTv_lo, hTv_hi, _⟩ := hBoxT'_vol idx
    have hmap' := hBoxS'_map idx
    have hjac' := hBoxS'_jac idx
    have hmeas' := hS'_meas idx
    have hwS' := hw_S0 idx
    have hwT' := hw_T0 idx
    have htS' := ht_S0 idx
    have htT' := ht_T0 idx
    dsimp only [idx] at hwS' hwT' htS' htT' hmap' hjac' hmeas' hSv_lo hSv_hi hTv_lo hTv_hi
    rw [hαS] at htS' hmap' hjac' hmeas' hSv_lo hSv_hi
    rw [hαT] at htT' hmap' hjac' hTv_lo hTv_hi
    dsimp only [BoxS', idx]
    rw [hαS]
    exact coneStep_box_sqrt_jacobian_bounds (hUo := hUo) (hVo := hVo)
      u r₁ hr₁ v r₂ hr₂ u₀ Φ hΦo
      (hS_cov i).1 (hT_cov j).1 (hUpos i) (hVpos j) (hAB_pos i j).1.le
      (hAB_pos i j).2.le hη_pos hτ_pos hτ_lt hδg_lt hfactor_lo hfactor_hi
      (hS_sub i p) (hT_sub j q) rfl rfl hwS' hwT' htS' htT' hsubS hsubT
      (hρ₁ i p).1 (hρ₂ j q).1 (hρ₁ i p).2 (hρ₂ j q).2 hmap' hjac' hmeas'
      hSv_lo hSv_hi hTv_lo hTv_hi
  have hK_match_eq : ∫ x in K_match, F_cross x ∂m =
      ∑ i, ∑ j, ∑ p, ∑ q,
        ∫ x in BoxS' (.inl (⟨i, p⟩, ⟨j, q⟩)), F_cross x ∂m := by
    have hsplit : ∫ x in K_match, F_cross x ∂m =
        ∑ p, ∫ x in BoxS' (.inl p), F_cross x ∂m :=
      integral_iUnion_fintype (fun p ↦ hS'_meas (.inl p))
        (fun a b hab ↦ hS'_disj (fun h ↦ hab (Sum.inl.inj h))) (fun _ ↦ hF_int.integrableOn)
    rw [hsplit, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Fintype.sum_sigma]
    exact Finset.sum_comm
  have hmatch_err :
      8 * δ ^ 2 * |∑ i, ∑ j, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) -
          ∫ x in K_match, F_cross x ∂m| < ε₁ :=
    coneStep_match_sum_error_le hUpos hVpos S_tot T_tot ε_cov hS_cov hT_cov
      (fun i p ↦ m.real (S_box i p)) (fun j q ↦ m.real (T_box j q))
      (fun _ ↦ rfl) (fun _ ↦ rfl) A B hAB_pos u v r₁ r₂
      hθ₀_pos hθ₀_half hγ_pos hγ_half
      ((min_le_left _ _).trans (by linarith))
      (fun i ↦ (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) hγ_pos.le))
      (fun j ↦ (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))) hγ_pos.le))
      (le_add_of_nonneg_right zero_le_one) hθ₀_err
      (fun i p j q ↦ BoxS' (.inl (⟨i, p⟩, ⟨j, q⟩))) F_cross
      (fun i p j q ↦
        ∫ x in BoxS' (.inl (⟨i, p⟩, ⟨j, q⟩)), Real.sqrt (γ.jacobian x) ∂m)
      hK_match_eq hMatch_box_int
  have hK_dump_fin : m K_dump < ⊤ :=
    coneStep_measure_iUnion_lt_top fun jq ↦
      (measure_mono ((h_inr_sub jq).1.trans (hS_sub i₀ p₀))).trans_lt (hUfin i₀)
  have hK_dump_vol : m.real K_dump ≤ η_dump :=
    coneStep_dump_vol_le hUfin hUpos (S_box i₀ p₀) (hS_sub i₀ p₀)
      (fun jq ↦ BoxS' (.inr jq))
      (fun a b hab ↦ hS'_disj (fun h ↦ hab (Sum.inr.inj h))) (fun jq ↦ hS'_meas (.inr jq))
      (fun jq ↦ ((measure_mono ((h_inr_sub jq).1.trans (hS_sub i₀ p₀))).trans_lt
        (hUfin i₀)).ne)
      (by linarith [hγ_half]) hτ_pos hτ_lt hδg_pos.le hδg_lt (hpS_pos i₀ none)
      (sub_le_self 1 (Finset.sum_nonneg fun j _ ↦ div_nonneg (hAB_pos i₀ j).1.le (ha i₀).le))
      hlam_pos hη_dump (min_le_right _ _) (fun jq ↦ (hBoxS'_vol (.inr jq)).2.1)
  have hη_dump_mul : 64 * δ ^ 4 * (R₁_max * η_dump) * (∑ j, b j) < ε₁ ^ 2 := by
    have hbn : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ ↦ (hb j).le
    have hpos : 0 < δ ^ 4 * R₁_max := mul_pos (pow_pos hδ 4) hR₁_pos
    calc 64 * δ ^ 4 * (R₁_max * η_dump) * (∑ j, b j)
        = ε₁ ^ 2 * ((64 * δ ^ 4 * R₁_max * (∑ j, b j)) /
            (128 * δ ^ 4 * R₁_max * (∑ j, b j + 1) + 1)) := by dsimp [η_dump]; ring
      _ < ε₁ ^ 2 * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).2 (by nlinarith only [hpos, hbn])) (sq_pos_of_pos hε₁)
      _ = ε₁ ^ 2 := mul_one _
  have hdump_err : 8 * δ ^ 2 * |∫ x in K_dump, F_cross x ∂m| < ε₁ :=
    coneStep_abs_integral_dump_lt (hUo := hUo) (hVo := hVo) u₀ γ hK_dump_meas hK_dump_fin
      hR₁_pos hR₁_bd hη_dump hε₁ hK_dump_vol b hb hμ₂_eq hη_dump_mul
  let e_T : MatchIdx ≃ (Σ j : Fin n₂, Fin (N₂ j) × κT) :=
    { toFun := fun idx ↦ match idx with
        | .inl (ip, ⟨j, q⟩) => ⟨j, q, some ip⟩
        | .inr ⟨j, q⟩ => ⟨j, q, none⟩
      invFun := fun s ↦ match s.2.2 with
        | some ip => .inl (ip, ⟨s.1, s.2.1⟩)
        | none => .inr ⟨s.1, s.2.1⟩
      left_inv := fun idx ↦ by rcases idx with ⟨ip, ⟨j, q⟩⟩ | ⟨j, q⟩ <;> rfl
      right_inv := fun ⟨j, q, y⟩ ↦ by cases y <;> rfl }
  have hBoxT'_sub (idx : MatchIdx) : BoxT' idx ⊆ ⋃ j, V j := by
    cases idx with
    | inl p =>
      have hαT := (h_inl_prop p.1.1 p.1.2 p.2.1 p.2.2).2.1
      have hsubT := (h_inl_prop p.1.1 p.1.2 p.2.1 p.2.2).2.2.2
      have hbox_sub : BoxT' (.inl p) ⊆ T_box p.2.1 p.2.2 := by
        dsimp only [BoxT', T_box]; rw [hαT]
        exact (image_mono (closedCoordBox_mono b₀ _ fun l ↦
          mul_le_of_le_one_left (hw_T0 _ l).le hτ_lt.le)).trans (image_mono hsubT)
      exact (hbox_sub.trans (hT_sub p.2.1 p.2.2)).trans (subset_iUnion V p.2.1)
    | inr jq =>
      exact ((h_inr_sub jq).2.trans (hT_sub jq.1 jq.2)).trans (subset_iUnion V jq.1)
  have hE_res_vol : m.real ((⋃ j, V j) \ T_all) ≤ η_res :=
    coneStep_res_vol_le (fun j ↦ (hVo j).measurableSet) hVd hVfin T_box T_tot (fun _ ↦ rfl)
      κT pT hpT_pos hpT_sum MatchIdx e_T BoxT' hBoxT'_sub hT'_disj hT'_meas
      (fun idx ↦ ((measure_mono (hBoxT'_sub idx)).trans_lt
        (coneStep_measure_iUnion_lt_top hVfin)).ne)
      hη_inv hτ_pow hγ_pos hγ_half rfl hη_pos hτ_pos hη_res rfl
      (fun j ↦ (hT_cov j).2) (min_le_right _ _) (min_le_right _ _)
      (fun j q y ↦ by cases y with
        | some ip => exact (hBoxT'_vol (.inl (ip, ⟨j, q⟩))).1
        | none => exact (hBoxT'_vol (.inr ⟨j, q⟩)).1)
  have hη_res_mul : 64 * δ ^ 4 * (∑ i, a i) * (R₂_max * η_res) < ε₁ ^ 2 := by
    have han : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ (ha i).le
    have hpos : 0 < δ ^ 4 * R₂_max := mul_pos (pow_pos hδ 4) hR₂_pos
    calc 64 * δ ^ 4 * (∑ i, a i) * (R₂_max * η_res)
        = ε₁ ^ 2 * ((64 * δ ^ 4 * (∑ i, a i) * R₂_max) /
            (128 * δ ^ 4 * (∑ i, a i + 1) * R₂_max + 1)) := by dsimp [η_res]; ring
      _ < ε₁ ^ 2 * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).2 (by nlinarith only [hpos, han]))
          (sq_pos_of_pos hε₁)
      _ = ε₁ ^ 2 := mul_one _
  have hres_err : 8 * δ ^ 2 * |∫ x in K_allᶜ, F_cross x ∂m| < ε₁ :=
    coneStep_abs_integral_compl_lt (o := o) (δ := δ) (U := U) (hUo := hUo) (hUd := hUd)
      (hUfin := hUfin) (V := V) (hVo := hVo) (hVd := hVd) (hVfin := hVfin) (u := u)
      (r₁ := r₁) (hr₁ := hr₁) (v := v) (r₂ := r₂) (hr₂ := hr₂) (K_all := K_all)
      (T_all := T_all) u₀ Φ hΦo hK_all_meas hT_all_meas hK_map hR₂_pos hR₂_bd hη_res hε₁
      hE_res_vol a ha hμ₁_eq hη_res_mul
  exact coneStep_coneL2Dist_lt_of_err_bounds hδ u v u₀ hε q₁ q₂ γ a ha b hb hμ₁_eq
    hμ₂_eq A B hAB_wfr (by dsimp [ε₁, ε_sq]; ring) hK_match_meas hK_dump_meas hK_disj
    hmatch_err hdump_err hres_err

end

end Manifold

end
