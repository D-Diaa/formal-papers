module

public import PaperLib.Dynamics.HybridSystem.RobustStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Semiglobal and Uniform Practical Stability for Parameterized Hybrid Inclusions

Parameterized semiglobal and uniform practical $\mathcal{KL}$-stability for single-parameter and
sequential two-parameter families of hybrid inclusions, projected-approximation stability transfer
from nominal Carathéodory UGpAS hybrid inclusions, and scalar separation witnesses on $\mathbb{R}$
proved under standard Lean axioms.

## Main declarations
- `Dynamics.IsRelaxedClassKL.exists_add_left_le_add`,
  `Dynamics.IsSemigloballyPracticallyStableOn`, `Dynamics.IsUniformlyPracticallyStableOn`,
  `Dynamics.isUniformlyPracticallyStableOn_iff_of_isCompact`,
  `Dynamics.IsSeqSemigloballyPracticallyStableOn`, `Dynamics.IsSeqUniformlyPracticallyStableOn`,
  `Dynamics.isSeqUniformlyPracticallyStableOn_iff_of_isCompact`
- `Dynamics.HybridInclusion.isSemigloballyPracticallyStableOn_enlarge`,
  `Dynamics.HybridInclusion.isSemigloballyPracticallyStableOn_of_projected_enlarge`,
  `Dynamics.HybridInclusion.isSeqSemigloballyPracticallyStableOn_of_projected_enlarge`,
  `Dynamics.HybridInclusion.exists_isUniformlyPracticallyStableOn_nontrivial`,
  `Dynamics.HybridInclusion.exists_isSemigloballyPracticallyStableOn_not_uniform`
-/

public section
open Filter Metric Set
open scoped Topology

namespace Dynamics

open PaperLib.Dynamics

namespace IsRelaxedClassKL

/-- **Uniform left-additive perturbation for continuous relaxed class-$\mathcal{KL}$ functions**:
if `β` is a relaxed class-$\mathcal{KL}$ function continuous on `[0, ∞) × [0, ∞)`, then for every
`R ≥ 0` and `ε > 0` there exists `δ > 0` with `β (r + d) s ≤ β r s + ε` for `0 ≤ r ≤ R`,
`0 ≤ d ≤ δ`, and `0 ≤ s`. -/
theorem exists_add_left_le_add {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β)
    (hcont : ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ ⦃r d s : ℝ⦄,
      0 ≤ r → r ≤ R → 0 ≤ d → d ≤ δ → 0 ≤ s → β (r + d) s ≤ β r s + ε := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨S₀, hS₀⟩ := tendsto_atTop.mp (hβ.tendsto_atTop_right hR1) ε hε
  let S : ℝ := max S₀ 1
  have huc : UniformContinuousOn (Function.uncurry β) (Icc 0 (R + 1) ×ˢ Icc 0 S) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hcont.mono fun _ hp ↦ ⟨hp.1.1, hp.2.1⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min (δ₁ / 2) 1, lt_min (half_pos hδ₁_pos) zero_lt_one, fun r d s hr hrR hd hdδ hs ↦ ?_⟩
  have hd_le1 : d ≤ 1 := hdδ.trans (min_le_right _ _)
  have hd_lt : d < δ₁ := (hdδ.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  by_cases hsS : S ≤ s
  · have h1 : β (r + d) s ≤ β (R + 1) s := hβ.mono_left (add_nonneg hr hd) (by linarith) hs
    have h2 : dist (β (R + 1) s) 0 < ε := hS₀ s ((le_max_left S₀ 1).trans hsS)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg hR1 hs)] at h2
    linarith [hβ.nonneg hr hs]
  · push Not at hsS
    have hdist : dist (r + d, s) (r, s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hd,
        max_eq_left hd]; exact hd_lt
    have hclose := hδ₁ (r + d, s) ⟨⟨add_nonneg hr hd, by linarith⟩, ⟨hs, hsS.le⟩⟩
      (r, s) ⟨⟨hr, by linarith⟩, ⟨hs, hsS.le⟩⟩ hdist
    simp only [Function.uncurry_apply_pair, Real.dist_eq] at hclose
    linarith [le_abs_self (β (r + d) s - β r s)]

end IsRelaxedClassKL

section PracticalStabilityPredicates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Single-parameter semiglobal practical $\mathcal{KL}$-stability** of a family
`H : ℝ → HybridInclusion E` on `S` with respect to compact `A`. -/
def IsSemigloballyPracticallyStableOn (H : ℝ → HybridInclusion E) (S A : Set E) : Prop :=
  IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ),
      ∀ ε ∈ Set.Ioc (0 : ℝ) ε_star, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
        (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν

lemma isSemigloballyPracticallyStableOn_def (H : ℝ → HybridInclusion E) (S A : Set E) :
    IsSemigloballyPracticallyStableOn H S A = (IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε_star, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν) := by rfl

@[simp] lemma isSemigloballyPracticallyStableOn_iff {H : ℝ → HybridInclusion E} {S A : Set E} :
    IsSemigloballyPracticallyStableOn H S A ↔ IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε_star, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := Iff.rfl

lemma IsSemigloballyPracticallyStableOn.isCompact {H : ℝ → HybridInclusion E} {S A : Set E}
    (h : IsSemigloballyPracticallyStableOn H S A) : IsCompact A := h.1

lemma IsSemigloballyPracticallyStableOn.mono_domain {H : ℝ → HybridInclusion E}
    {S₁ S₂ A : Set E} (h : IsSemigloballyPracticallyStableOn H S₂ A) (hsub : S₁ ⊆ S₂) :
    IsSemigloballyPracticallyStableOn H S₁ A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ hK hKS₁ _ hν ↦ hbd hK (hKS₁.trans hsub) hν⟩⟩

/-- **Single-parameter uniform practical $\mathcal{KL}$-stability** of a family
`H : ℝ → HybridInclusion E` on `S` with respect to compact `A`. -/
def IsUniformlyPracticallyStableOn (H : ℝ → HybridInclusion E) (S A : Set E) : Prop :=
  IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) ε_star,
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
        (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν

lemma isUniformlyPracticallyStableOn_def (H : ℝ → HybridInclusion E) (S A : Set E) :
    IsUniformlyPracticallyStableOn H S A = (IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε_star,
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, (H ε).IsCaratheodorySolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν) := by rfl

@[simp] lemma isUniformlyPracticallyStableOn_iff {H : ℝ → HybridInclusion E} {S A : Set E} :
    IsUniformlyPracticallyStableOn H S A ↔ IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε_star > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε_star,
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, (H ε).IsCaratheodorySolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := Iff.rfl

lemma IsUniformlyPracticallyStableOn.isCompact {H : ℝ → HybridInclusion E} {S A : Set E}
    (h : IsUniformlyPracticallyStableOn H S A) : IsCompact A := h.1

lemma IsUniformlyPracticallyStableOn.mono_domain {H : ℝ → HybridInclusion E} {S₁ S₂ A : Set E}
    (h : IsUniformlyPracticallyStableOn H S₂ A) (hsub : S₁ ⊆ S₂) :
    IsUniformlyPracticallyStableOn H S₁ A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ hν ↦ let ⟨εs, hεs, hε⟩ := hbd hν
    ⟨εs, hεs, fun ε hεm _ _ hsol h0 hi ↦ hε ε hεm hsol h0 (hsub hi)⟩⟩⟩

/-- Uniform practical stability on `S` implies semiglobal practical stability on `S`. -/
theorem IsUniformlyPracticallyStableOn.isSemigloballyPracticallyStableOn
    {H : ℝ → HybridInclusion E} {S A : Set E} (h : IsUniformlyPracticallyStableOn H S A) :
    IsSemigloballyPracticallyStableOn H S A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ _ hKS _ hν ↦ let ⟨εs, hεs, hε⟩ := hbd hν
    ⟨εs, hεs, fun ε hεm _ _ hsol h0 hi ↦ hε ε hεm hsol h0 (hKS hi)⟩⟩⟩

/-- On a compact initial domain `S`, uniform and semiglobal practical stability coincide. -/
theorem isUniformlyPracticallyStableOn_iff_of_isCompact
    {H : ℝ → HybridInclusion E} {S A : Set E} (hS : IsCompact S) :
    IsUniformlyPracticallyStableOn H S A ↔ IsSemigloballyPracticallyStableOn H S A :=
  ⟨IsUniformlyPracticallyStableOn.isSemigloballyPracticallyStableOn, fun ⟨hA, β, hβ, hbd⟩ ↦
    ⟨hA, β, hβ, fun _ hν ↦ hbd hS Subset.rfl hν⟩⟩

/-- **Sequential two-parameter semiglobal practical $\mathcal{KL}$-stability** of
`H : ℝ → ℝ → HybridInclusion E` on `S` with respect to compact `A`. -/
def IsSeqSemigloballyPracticallyStableOn (H : ℝ → ℝ → HybridInclusion E) (S A : Set E) : Prop :=
  IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν →
      ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Set.Ioc (0 : ℝ) ε₁_star,
        ∃ ε₂_star > (0 : ℝ), ∀ ε₂ ∈ Set.Ioc (0 : ℝ) ε₂_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
            (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
                Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν

lemma isSeqSemigloballyPracticallyStableOn_def (H : ℝ → ℝ → HybridInclusion E) (S A : Set E) :
    IsSeqSemigloballyPracticallyStableOn H S A = (IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ,
      IsRelaxedClassKL β ∧ ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν →
        ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Ioc (0 : ℝ) ε₁_star, ∃ ε₂_star > (0 : ℝ),
          ∀ ε₂ ∈ Ioc (0 : ℝ) ε₂_star, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
            (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
                infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν) := by rfl

@[simp] lemma isSeqSemigloballyPracticallyStableOn_iff
    {H : ℝ → ℝ → HybridInclusion E} {S A : Set E} :
    IsSeqSemigloballyPracticallyStableOn H S A ↔ IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ,
      IsRelaxedClassKL β ∧ ∀ ⦃K : Set E⦄, IsCompact K → K ⊆ S → ∀ ⦃ν : ℝ⦄, 0 < ν →
        ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Ioc (0 : ℝ) ε₁_star, ∃ ε₂_star > (0 : ℝ),
          ∀ ε₂ ∈ Ioc (0 : ℝ) ε₂_star, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
            (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ K →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
                infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := Iff.rfl

lemma IsSeqSemigloballyPracticallyStableOn.isCompact {H : ℝ → ℝ → HybridInclusion E} {S A : Set E}
    (h : IsSeqSemigloballyPracticallyStableOn H S A) : IsCompact A := h.1

lemma IsSeqSemigloballyPracticallyStableOn.mono_domain {H : ℝ → ℝ → HybridInclusion E}
    {S₁ S₂ A : Set E} (h : IsSeqSemigloballyPracticallyStableOn H S₂ A) (hsub : S₁ ⊆ S₂) :
    IsSeqSemigloballyPracticallyStableOn H S₁ A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ hK hKS₁ _ hν ↦ hbd hK (hKS₁.trans hsub) hν⟩⟩

/-- **Sequential two-parameter uniform practical $\mathcal{KL}$-stability** of
`H : ℝ → ℝ → HybridInclusion E` on `S` with respect to compact `A`. -/
def IsSeqUniformlyPracticallyStableOn (H : ℝ → ℝ → HybridInclusion E) (S A : Set E) : Prop :=
  IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Set.Ioc (0 : ℝ) ε₁_star,
      ∃ ε₂_star > (0 : ℝ), ∀ ε₂ ∈ Set.Ioc (0 : ℝ) ε₂_star,
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              Metric.infDist (φ (t, j)) A ≤ β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν

lemma isSeqUniformlyPracticallyStableOn_def (H : ℝ → ℝ → HybridInclusion E) (S A : Set E) :
    IsSeqUniformlyPracticallyStableOn H S A = (IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Ioc (0 : ℝ) ε₁_star,
        ∃ ε₂_star > (0 : ℝ), ∀ ε₂ ∈ Ioc (0 : ℝ) ε₂_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, (H ε₁ ε₂).IsCaratheodorySolution E_dom φ →
            (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν) := by rfl

@[simp] lemma isSeqUniformlyPracticallyStableOn_iff
    {H : ℝ → ℝ → HybridInclusion E} {S A : Set E} :
    IsSeqUniformlyPracticallyStableOn H S A ↔ IsCompact A ∧ ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ∀ ⦃ν : ℝ⦄, 0 < ν → ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Ioc (0 : ℝ) ε₁_star,
        ∃ ε₂_star > (0 : ℝ), ∀ ε₂ ∈ Ioc (0 : ℝ) ε₂_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, (H ε₁ ε₂).IsCaratheodorySolution E_dom φ →
            (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + ν := Iff.rfl

lemma IsSeqUniformlyPracticallyStableOn.isCompact {H : ℝ → ℝ → HybridInclusion E} {S A : Set E}
    (h : IsSeqUniformlyPracticallyStableOn H S A) : IsCompact A := h.1

lemma IsSeqUniformlyPracticallyStableOn.mono_domain {H : ℝ → ℝ → HybridInclusion E}
    {S₁ S₂ A : Set E} (h : IsSeqUniformlyPracticallyStableOn H S₂ A) (hsub : S₁ ⊆ S₂) :
    IsSeqUniformlyPracticallyStableOn H S₁ A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ hν ↦ let ⟨ε₁s, hε₁s, hε₁⟩ := hbd hν
    ⟨ε₁s, hε₁s, fun ε₁ hε₁m ↦ let ⟨ε₂s, hε₂s, hε₂⟩ := hε₁ ε₁ hε₁m
      ⟨ε₂s, hε₂s, fun ε₂ hε₂m _ _ hsol h0 hi ↦ hε₂ ε₂ hε₂m hsol h0 (hsub hi)⟩⟩⟩⟩

/-- Sequential uniform practical stability on `S` implies sequential semiglobal practical
stability on `S`. -/
theorem IsSeqUniformlyPracticallyStableOn.isSeqSemigloballyPracticallyStableOn
    {H : ℝ → ℝ → HybridInclusion E} {S A : Set E} (h : IsSeqUniformlyPracticallyStableOn H S A) :
    IsSeqSemigloballyPracticallyStableOn H S A :=
  ⟨h.1, let ⟨β, hβ, hbd⟩ := h.2; ⟨β, hβ, fun _ _ hKS _ hν ↦ let ⟨ε₁s, hε₁s, hε₁⟩ := hbd hν
    ⟨ε₁s, hε₁s, fun ε₁ hε₁m ↦ let ⟨ε₂s, hε₂s, hε₂⟩ := hε₁ ε₁ hε₁m
      ⟨ε₂s, hε₂s, fun ε₂ hε₂m _ _ hsol h0 hi ↦ hε₂ ε₂ hε₂m hsol h0 (hKS hi)⟩⟩⟩⟩

/-- On a compact initial domain `S`, sequential uniform and sequential semiglobal practical
stability coincide. -/
theorem isSeqUniformlyPracticallyStableOn_iff_of_isCompact
    {H : ℝ → ℝ → HybridInclusion E} {S A : Set E} (hS : IsCompact S) :
    IsSeqUniformlyPracticallyStableOn H S A ↔ IsSeqSemigloballyPracticallyStableOn H S A :=
  ⟨IsSeqUniformlyPracticallyStableOn.isSeqSemigloballyPracticallyStableOn,
    fun ⟨hA, β, hβ, hbd⟩ ↦ ⟨hA, β, hβ, fun _ hν ↦ hbd hS Subset.rfl hν⟩⟩

end PracticalStabilityPredicates

namespace HybridInclusion
section EnlargePracticalStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Semiglobal practical stability of outer $\varepsilon$-enlargements** from
`SatisfiesBasicConditions` and `IsCaratheodoryUGpAS`. -/
theorem isSemigloballyPracticallyStableOn_enlarge
    {H₀ : HybridInclusion E} (hH : H₀.SatisfiesBasicConditions)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hug : H₀.IsCaratheodoryUGpAS A) (S : Set E) :
    IsSemigloballyPracticallyStableOn (fun ε ↦ H₀.enlarge ε) S A := by
  obtain ⟨β, hβ_kl, _, hrob⟩ := H₀.exists_pos_delta_enlarge_infDist_kl_bound hH hA_comp hA_ne hug
  refine ⟨hA_comp, β, hβ_kl, fun K hK _ ν hν ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hbd⟩ := hrob hK hν
  exact ⟨δ, hδ_pos, fun ε hε _ _ hsol h0 hi _ _ hp ↦ hbd (hsol.enlarge_mono hε.2) h0 hi hp⟩
end EnlargePracticalStability

section ProjectedEnlargeTransfer
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma projected_infDist_kl_bound_of_approx
    {H_nom : HybridInclusion E} {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    {β : ℝ → ℝ → ℝ} (hβ_kl : IsRelaxedClassKL β)
    (hβ_cont : ContinuousOn (Function.uncurry β) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (hrob : ∀ {K : Set E}, IsCompact K → ∀ {κ : ℝ}, 0 < κ → ∃ δ > (0 : ℝ),
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, (H_nom.enlarge δ).IsCaratheodorySolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) ∈ K → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          infDist (φ (t, j)) A ≤ β (infDist (φ (0, 0)) A) (t + (j : ℝ)) + κ)
    {S A_F : Set F} {π : F → E} (hπ_cont : Continuous π)
    (hdist_init : ∀ y ∈ S, infDist (π y) A ≤ infDist y A_F)
    {K : Set F} (hK : IsCompact K) (hK_ne : K.Nonempty) (hKS : K ⊆ S)
    {κ : ℝ} (hκ : 0 < κ) {P_jump : Set E → Set E → Prop}
    (hex_jump : ∀ ⦃M_in : Set E⦄, IsCompact M_in →
      ∃ M_out : Set E, IsCompact M_out ∧ M_in ⊆ M_out ∧ P_jump M_in M_out) :
    ∃ (M_in M_out : Set E) (δ : ℝ), IsCompact M_out ∧ P_jump M_in M_out ∧ 0 < δ ∧
      ∀ ⦃H_cur : HybridInclusion F⦄,
        (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄, H_cur.IsCaratheodorySolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            (t, j + 1) ∈ E_dom → π (φ (t, j)) ∈ M_in → π (φ (t, j + 1)) ∈ M_out) →
        (∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄, H_cur.IsCaratheodorySolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ S → ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E_dom →
            (∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → π (φ p) ∈ M_out) → ∃ z : ℝ × ℕ → E,
              (H_nom.enlarge δ).IsCaratheodorySolution (E_dom ∩ (Icc 0 T ×ˢ Iic J)) z ∧
              ∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → ‖z p - π (φ p)‖ ≤ δ) →
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄, H_cur.IsCaratheodorySolution E_dom φ →
          (0, 0) ∈ E_dom → φ (0, 0) ∈ K → ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            infDist (π (φ (t, j))) A ≤ β (infDist (φ (0, 0)) A_F) (t + (j : ℝ)) + κ := by
  classical
  have hKπ : IsCompact (π '' K) := hK.image hπ_cont
  obtain ⟨x_m, _, hmax⟩ :=
    hKπ.exists_isMaxOn (hK_ne.image π) (continuous_infDist_pt A).continuousOn
  let R₀ : ℝ := max (infDist x_m A) 1
  have hR₀_nn : 0 ≤ R₀ := zero_le_one.trans (le_max_right _ _)
  have hK_R₀ : ∀ y ∈ K, infDist (π y) A ≤ R₀ := fun y hy ↦
    (hmax ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  let R_trap : ℝ := max (R₀ + 1) (β (R₀ + 1) 0) + κ + 2
  have hR_trap : 0 ≤ R_trap := by linarith [le_max_left (R₀ + 1) (β (R₀ + 1) 0)]
  let U_in : Set E := {x : E | infDist x A < R_trap}
  let M_in : Set E := {x : E | infDist x A ≤ R_trap}
  have hU_open : IsOpen U_in := isOpen_Iio.preimage (continuous_infDist_pt A)
  have hMin_cl : IsClosed M_in := isClosed_le (continuous_infDist_pt A) continuous_const
  have hMin_comp : IsCompact M_in := by
    simpa [M_in] using
      (isProperIndicatorOn_infDist_univ hA_comp hA_ne).isCompact_sublevel_of_nonneg hR_trap
  have hU_Min : U_in ⊆ M_in := fun _ (hx : infDist _ A < R_trap) ↦ hx.le
  have hK_U : ∀ y ∈ K, π y ∈ U_in := fun y hy ↦ show infDist (π y) A < R_trap by
    linarith [hK_R₀ y hy, le_max_left (R₀ + 1) (β (R₀ + 1) 0)]
  obtain ⟨M_out, hMout_comp, hMin_Mout, hPjump⟩ := hex_jump hMin_comp
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    hβ_kl.exists_add_left_le_add hβ_cont hR₀_nn (by positivity : 0 < κ / 3)
  obtain ⟨δ_rob, hδ_rob_pos, hδ_rob⟩ := hrob hKπ.cthickening (by positivity : 0 < κ / 3)
  let δ : ℝ := min (min δ_rob δ_uc) (min (κ / 3) (1 / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ_rob_pos hδ_uc_pos) (lt_min (by positivity) (by norm_num))
  have hδ_le_rob : δ ≤ δ_rob := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_uc : δ ≤ δ_uc := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_κ3 : δ ≤ κ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M_in, M_out, δ, hMout_comp, hPjump, hδ_pos,
    fun H_cur hjump_cur happrox_cur E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
  have hinit_S : φ (0, 0) ∈ S := hKS hinit
  have hprefix_bd : ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E_dom →
      (∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → π (φ p) ∈ M_out) →
        ∃ z0 : E, infDist z0 A ≤ infDist (π (φ (0, 0))) A + δ ∧
          infDist (π (φ (T, J))) A ≤ β (infDist z0 A) (T + (J : ℝ)) + κ / 3 + δ := by
    intro T J hTJ hM; obtain ⟨z, hz_sol, hz_close⟩ := happrox_cur hsol h0 hinit_S hTJ hM
    have hT_nn : 0 ≤ T := hsol.isHybridTimeDomain.nonneg_of_mem hTJ
    have hz0_dist : dist (z (0, 0)) (π (φ (0, 0))) ≤ δ := by
      rw [dist_eq_norm]; exact hz_close (0, 0) h0 hT_nn (Nat.zero_le J)
    have hz_bd := hδ_rob (hz_sol.enlarge_mono hδ_le_rob)
      ⟨h0, ⟨le_rfl, hT_nn⟩, mem_Iic.mpr (Nat.zero_le J)⟩
      (mem_cthickening_of_dist_le _ _ 1 (π '' K) ⟨φ (0, 0), hinit, rfl⟩
        (hz0_dist.trans (by linarith)))
      ⟨hTJ, ⟨hT_nn, le_rfl⟩, mem_Iic.mpr le_rfl⟩
    have hTJ_dist : dist (π (φ (T, J))) (z (T, J)) ≤ δ := by
      rw [dist_comm, dist_eq_norm]; exact hz_close (T, J) hTJ le_rfl le_rfl
    have htri0 := infDist_le_infDist_add_dist (x := z (0, 0)) (y := π (φ (0, 0))) (s := A)
    have htriT := infDist_le_infDist_add_dist (x := π (φ (T, J))) (y := z (T, J)) (s := A)
    exact ⟨z (0, 0), by linarith, by linarith⟩
  have hstay_U : ∀ ⦃s : ℝ⦄ ⦃q : ℕ⦄, (s, q) ∈ E_dom → π (φ (s, q)) ∈ U_in := by
    intro t_bad j_bad hbad_mem; by_contra hbad_out
    have hexit : ∃ (Te : ℝ) (Je : ℕ), (Te, Je) ∈ E_dom ∧ π (φ (Te, Je)) ∉ U_in ∧
        ∀ p ∈ E_dom, p.1 ≤ Te → p.2 ≤ Je → π (φ p) ∈ M_out := by
      obtain ⟨τ, hτ0, hτ_end, hτ_step, hτ_eq⟩ :=
        hsol.isHybridTimeDomain.exists_truncation_of_mem hbad_mem
      have hmem_tr : ∀ q ≤ j_bad, ∀ s ∈ Icc (τ q) (τ (q + 1)), (s, q) ∈ E_dom :=
        fun q hq s hs ↦ by
          have h1 : (s, q) ∈ ⋃ m ≤ j_bad, Icc (τ m) (τ (m + 1)) ×ˢ {m} :=
            mem_iUnion₂.mpr ⟨q, hq, hs, rfl⟩
          exact (hτ_eq ▸ h1).1
      have hτ_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ j_bad + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          exact (ih (Nat.le_of_succ_le hb)).trans (hτ_step m (Nat.le_of_succ_le_succ hb))
      have hj_ex : ∃ q ≤ j_bad, ∃ s ∈ Icc (τ q) (τ (q + 1)), π (φ (s, q)) ∉ U_in :=
        ⟨j_bad, le_rfl, t_bad, ⟨hτ_end ▸ hτ_step j_bad le_rfl, hτ_end.ge⟩, hbad_out⟩
      let j₀ : ℕ := Nat.find hj_ex; have hj₀_spec := Nat.find_spec hj_ex
      have hj₀_le : j₀ ≤ j_bad := hj₀_spec.1
      have hprev_U : ∀ q < j₀, ∀ s ∈ Icc (τ q) (τ (q + 1)), π (φ (s, q)) ∈ U_in :=
        fun q hq s hs ↦ by
          by_contra hnot_U; exact Nat.find_min hj_ex hq ⟨hq.le.trans hj₀_le, s, hs, hnot_U⟩
      have hslice_mem : ∀ {T_up : ℝ}, T_up ≤ t_bad → ∀ {pt : ℝ} {pj : ℕ},
          (pt, pj) ∈ E_dom → pt ≤ T_up → pj ≤ j₀ → pt ∈ Icc (τ pj) (τ (pj + 1)) := by
        intro T_up hT_up pt pj hp' hp1 hp2
        have hp_in : (pt, pj) ∈ E_dom ∩ (Icc 0 t_bad ×ˢ Iic j_bad) :=
          ⟨hp', ⟨hsol.isHybridTimeDomain.nonneg_of_mem hp', hp1.trans hT_up⟩,
            mem_Iic.mpr (hp2.trans hj₀_le)⟩
        rw [hτ_eq, mem_iUnion₂] at hp_in; rcases hp_in with ⟨m, _, hm_Icc, hmp⟩
        obtain rfl : pj = m := mem_singleton_iff.mp hmp; exact hm_Icc
      by_cases hstart : π (φ (τ j₀, j₀)) ∉ U_in
      · refine ⟨τ j₀, j₀, hmem_tr j₀ hj₀_le (τ j₀) ⟨le_rfl, hτ_step j₀ hj₀_le⟩, hstart, ?_⟩
        rintro ⟨pt, pj⟩ hp' hp1 hp2
        have hm_Icc := hslice_mem
          ((hτ_mono (hj₀_le.trans (Nat.le_succ _)) le_rfl).trans_eq hτ_end) hp' hp1 hp2
        rcases lt_or_eq_of_le hp2 with hlt | heq
        · exact hMin_Mout (hU_Min (hprev_U pj hlt pt hm_Icc))
        · subst heq; obtain rfl : pt = τ j₀ := le_antisymm hp1 hm_Icc.1
          rcases Nat.eq_zero_or_pos j₀ with hj0_zero | hj0_pos
          · exfalso; rw [hj0_zero, hτ0] at hstart; exact hstart (hK_U _ hinit)
          · have hlt1 : j₀ - 1 < j₀ := Nat.sub_lt hj0_pos zero_lt_one
            have hsucc : j₀ - 1 + 1 = j₀ := Nat.sub_add_cancel hj0_pos
            have hpre : τ (j₀ - 1) ≤ τ j₀ := hsucc ▸ hτ_step (j₀ - 1) (hlt1.le.trans hj₀_le)
            have hpost := hjump_cur hsol h0 hinit_S
              (hmem_tr (j₀ - 1) (hlt1.le.trans hj₀_le) (τ j₀) ⟨hpre, hsucc ▸ le_rfl⟩)
              (hsucc.symm ▸ hmem_tr j₀ hj₀_le (τ j₀) ⟨le_rfl, hτ_step j₀ hj₀_le⟩)
              (hU_Min (hprev_U (j₀ - 1) hlt1 (τ j₀) ⟨hpre, hsucc ▸ le_rfl⟩))
            rwa [hsucc] at hpost
      · push Not at hstart
        let BadT : Set ℝ := {s ∈ Icc (τ j₀) (τ (j₀ + 1)) | π (φ (s, j₀)) ∉ U_in}
        have hBadT_comp : IsCompact BadT := isCompact_Icc.of_isClosed_subset
          ((hπ_cont.comp_continuousOn (hsol.isHybridArc.continuousOn_Icc fun s hs ↦
            hmem_tr j₀ hj₀_le s hs)).preimage_isClosed_of_isClosed isClosed_Icc
            hU_open.isClosed_compl) fun _ hx ↦ hx.1
        obtain ⟨t_ex, ht_ex_mem, ht_ex_min⟩ := hBadT_comp.exists_isMinOn
          (let ⟨s, hs, hns⟩ := hj₀_spec.2; ⟨s, hs, hns⟩) continuousOn_id
        have hlt_U : ∀ s ∈ Ico (τ j₀) t_ex, π (φ (s, j₀)) ∈ U_in := fun s hs ↦ by
          by_contra hnot_U
          have hle : t_ex ≤ s := ht_ex_min ⟨⟨hs.1, hs.2.le.trans ht_ex_mem.1.2⟩, hnot_U⟩
          linarith [hs.2]
        have ht_ex_gt : τ j₀ < t_ex :=
          lt_of_le_of_ne ht_ex_mem.1.1 fun heq ↦ ht_ex_mem.2 (heq ▸ hstart)
        have htex_Min : π (φ (t_ex, j₀)) ∈ M_in := by
          have hcont : ContinuousOn (fun s ↦ π (φ (s, j₀))) (Icc (τ j₀) t_ex) :=
            hπ_cont.comp_continuousOn (hsol.isHybridArc.continuousOn_Icc fun s hs ↦
              hmem_tr j₀ hj₀_le s ⟨hs.1, hs.2.trans ht_ex_mem.1.2⟩)
          have hsub : closure (Ico (τ j₀) t_ex) ⊆ {s ∈ Icc (τ j₀) t_ex | π (φ (s, j₀)) ∈ M_in} :=
            closure_minimal (fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hU_Min (hlt_U s hs)⟩)
              (hcont.preimage_isClosed_of_isClosed isClosed_Icc hMin_cl)
          rw [closure_Ico ht_ex_gt.ne] at hsub; exact (hsub ⟨ht_ex_gt.le, le_rfl⟩).2
        refine ⟨t_ex, j₀, hmem_tr j₀ hj₀_le t_ex ht_ex_mem.1, ht_ex_mem.2, ?_⟩
        rintro ⟨pt, pj⟩ hp' hp1 hp2
        have hm_Icc := hslice_mem (ht_ex_mem.1.2.trans
          ((hτ_mono (Nat.succ_le_succ hj₀_le) le_rfl).trans_eq hτ_end)) hp' hp1 hp2
        rcases lt_or_eq_of_le hp2 with hlt | rfl
        · exact hMin_Mout (hU_Min (hprev_U pj hlt pt hm_Icc))
        · rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
          · exact hMin_Mout htex_Min
          · exact hMin_Mout (hU_Min (hlt_U pt ⟨hm_Icc.1, hp1_lt⟩))
    obtain ⟨Te, Je, hTe_mem, hTe_out, hTe_Mout⟩ := hexit
    obtain ⟨z0, hz0_le, hTe_bd⟩ := hprefix_bd hTe_mem hTe_Mout
    have hβ_le : β (infDist z0 A) (Te + (Je : ℝ)) ≤ β (R₀ + 1) 0 :=
      hβ_kl.le_of_le_of_ge infDist_nonneg (by linarith [hK_R₀ _ hinit]) le_rfl
        (add_nonneg (hsol.isHybridTimeDomain.nonneg_of_mem hTe_mem) (Nat.cast_nonneg Je))
    exact hTe_out (show infDist (π (φ (Te, Je))) A < R_trap by
      linarith [le_max_right (R₀ + 1) (β (R₀ + 1) 0)])
  obtain ⟨z0, hz0_le, hp_bd⟩ :=
    hprefix_bd hp fun p hp' _ _ ↦ hMin_Mout (hU_Min (hstay_U hp'))
  have hs_nn : 0 ≤ t + (j : ℝ) :=
    add_nonneg (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.cast_nonneg j)
  set r₀ : ℝ := infDist (π (φ (0, 0))) A
  have hβ1 := hβ_kl.mono_left infDist_nonneg hz0_le hs_nn
  have hβ2 := hδ_uc infDist_nonneg (hK_R₀ _ hinit) hδ_pos.le hδ_le_uc hs_nn
  have hβ3 := hβ_kl.mono_left infDist_nonneg (hdist_init _ hinit_S) hs_nn
  linarith

/-- **Single-parameter projected-enlargement practical stability transfer**: transfers nominal
`IsCaratheodoryUGpAS` across a continuous projection `π : F → E` via compact-prefix enlarged
approximations. -/
theorem isSemigloballyPracticallyStableOn_of_projected_enlarge
    {H_nom : HybridInclusion E} (hH_nom : H_nom.SatisfiesBasicConditions)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty) (hug : H_nom.IsCaratheodoryUGpAS A)
    {H : ℝ → HybridInclusion F} {S A_F : Set F} (hAF_comp : IsCompact A_F)
    {π : F → E} (hπ_cont : Continuous π)
    (hdist_init : ∀ y ∈ S, Metric.infDist (π y) A ≤ Metric.infDist y A_F)
    (hdist_sol : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
      (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          Metric.infDist (φ (t, j)) A_F ≤ Metric.infDist (π (φ (t, j))) A)
    (hjump_bdd : ∀ ⦃M_in : Set E⦄, IsCompact M_in →
      ∃ M_out : Set E, IsCompact M_out ∧ M_in ⊆ M_out ∧
        ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
          (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
              π (φ (t, j)) ∈ M_in → π (φ (t, j + 1)) ∈ M_out)
    (happrox : ∀ ⦃M : Set E⦄, IsCompact M → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ ε_star > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) ε_star,
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
          (H ε).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
            ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E_dom →
              (∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → π (φ p) ∈ M) →
                ∃ z : ℝ × ℕ → E,
                  (H_nom.enlarge δ).IsCaratheodorySolution
                    (E_dom ∩ (Set.Icc 0 T ×ˢ Set.Iic J)) z ∧
                  ∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → ‖z p - π (φ p)‖ ≤ δ) :
    IsSemigloballyPracticallyStableOn H S A_F := by
  obtain ⟨β, hβ_kl, hβ_cont, hrob⟩ :=
    H_nom.exists_pos_delta_enlarge_infDist_kl_bound hH_nom hA_comp hA_ne hug
  refine ⟨hAF_comp, β, hβ_kl, fun K hK hKS ν hν ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ hinit ↦ hinit.elim⟩
  obtain ⟨M_in, M_out, δ, hMout_comp, hjump_M, hδ_pos, hcore⟩ :=
    projected_infDist_kl_bound_of_approx hA_comp hA_ne hβ_kl hβ_cont hrob hπ_cont hdist_init
      hK hK_ne hKS hν hjump_bdd
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := happrox hMout_comp hδ_pos
  refine ⟨min ε₀ 1, lt_min hε₀_pos zero_lt_one, fun ε hε E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
  have hπ_bd := hcore (hjump_M ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)
    (hε₀ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩) hsol h0 hinit hp
  exact (hdist_sol hε.1 hsol h0 (hKS hinit) hp).trans hπ_bd

/-- **Sequential two-parameter projected-enlargement practical stability transfer**: sequential
analogue of `isSemigloballyPracticallyStableOn_of_projected_enlarge` with additive trajectory
distance error `c_dist * ε₂` (`0 ≤ c_dist`). -/
theorem isSeqSemigloballyPracticallyStableOn_of_projected_enlarge
    {H_nom : HybridInclusion E} (hH_nom : H_nom.SatisfiesBasicConditions)
    {A : Set E} (hA_comp : IsCompact A) (hA_ne : A.Nonempty) (hug : H_nom.IsCaratheodoryUGpAS A)
    {H : ℝ → ℝ → HybridInclusion F} {S A_F : Set F} (hAF_comp : IsCompact A_F)
    {π : F → E} (hπ_cont : Continuous π)
    (hdist_init : ∀ y ∈ S, Metric.infDist (π y) A ≤ Metric.infDist y A_F)
    {c_dist : ℝ} (hc_dist : 0 ≤ c_dist)
    (hdist_sol : ∀ ε₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ ε₂ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
        (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A_F ≤ Metric.infDist (π (φ (t, j))) A + c_dist * ε₂)
    (hjump_bdd : ∀ ⦃M_in : Set E⦄, IsCompact M_in →
      ∃ M_out : Set E, IsCompact M_out ∧ M_in ⊆ M_out ∧
        ∀ ε₁ ∈ Set.Ioc (0 : ℝ) 1, ∀ ε₂ ∈ Set.Ioc (0 : ℝ) 1,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
            (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
              ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
                π (φ (t, j)) ∈ M_in → π (φ (t, j + 1)) ∈ M_out)
    (happrox : ∀ ⦃M : Set E⦄, IsCompact M → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ ε₁_star > (0 : ℝ), ∀ ε₁ ∈ Set.Ioc (0 : ℝ) ε₁_star,
        ∃ ε₂_star > (0 : ℝ), ∀ ε₂ ∈ Set.Ioc (0 : ℝ) ε₂_star,
          ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → F⦄,
            (H ε₁ ε₂).IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ S →
              ∀ ⦃T : ℝ⦄ ⦃J : ℕ⦄, (T, J) ∈ E_dom →
                (∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → π (φ p) ∈ M) →
                  ∃ z : ℝ × ℕ → E,
                    (H_nom.enlarge δ).IsCaratheodorySolution
                      (E_dom ∩ (Set.Icc 0 T ×ˢ Set.Iic J)) z ∧
                    ∀ p ∈ E_dom, p.1 ≤ T → p.2 ≤ J → ‖z p - π (φ p)‖ ≤ δ) :
    IsSeqSemigloballyPracticallyStableOn H S A_F := by
  obtain ⟨β, hβ_kl, hβ_cont, hrob⟩ :=
    H_nom.exists_pos_delta_enlarge_infDist_kl_bound hH_nom hA_comp hA_ne hug
  refine ⟨hAF_comp, β, hβ_kl, fun K hK hKS ν hν ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ hinit ↦ hinit.elim⟩⟩
  obtain ⟨M_in, M_out, δ, hMout_comp, hjump_M, hδ_pos, hcore⟩ :=
    projected_infDist_kl_bound_of_approx hA_comp hA_ne hβ_kl hβ_cont hrob hπ_cont hdist_init
      hK hK_ne hKS (half_pos hν) hjump_bdd
  obtain ⟨ε₁_0, hε₁_0_pos, hε₁_0⟩ := happrox hMout_comp hδ_pos
  refine ⟨min ε₁_0 1, lt_min hε₁_0_pos zero_lt_one, fun ε₁ hε₁ ↦ ?_⟩
  have hε₁_1 : ε₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε₁.1, hε₁.2.trans (min_le_right _ _)⟩
  obtain ⟨ε₂_0, hε₂_0_pos, hε₂_0⟩ := hε₁_0 ε₁ ⟨hε₁.1, hε₁.2.trans (min_le_left _ _)⟩
  refine ⟨min (min ε₂_0 1) (ν / (2 * (c_dist + 1))),
    lt_min (lt_min hε₂_0_pos zero_lt_one) (div_pos hν (by positivity)),
    fun ε₂ hε₂ E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
  have hε₂_1 : ε₂ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hε₂.1, hε₂.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε₂_err : c_dist * ε₂ ≤ ν / 2 := by
    have h1 : c_dist * ε₂ ≤ (c_dist + 1) * (ν / (2 * (c_dist + 1))) :=
      (mul_le_mul_of_nonneg_right (by linarith) hε₂.1.le).trans
        (mul_le_mul_of_nonneg_left (hε₂.2.trans (min_le_right _ _)) (by positivity))
    have hc1 : c_dist + 1 ≠ 0 := by positivity
    exact h1.trans_eq (by field_simp [hc1])
  have hπ_bd := hcore (hjump_M ε₁ hε₁_1 ε₂ hε₂_1)
    (hε₂_0 ε₂ ⟨hε₂.1, hε₂.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) hsol h0 hinit hp
  linarith [hdist_sol ε₁ hε₁_1 ε₂ hε₂_1 hsol h0 (hKS hinit) hp]

end ProjectedEnlargeTransfer

section SeparationWitnesses
private lemma isRelaxedClassKL_mul_exp {c : ℝ} (hc : 0 < c) :
    IsRelaxedClassKL (fun r s ↦ r * Real.exp (-c * s)) := by
  rw [isRelaxedClassKL_iff]
  refine ⟨fun s _ ↦ ⟨fun r hr ↦ mul_nonneg hr (Real.exp_nonneg _),
    fun a _ b _ hab ↦ mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _), ?_⟩,
    fun r hr ↦ ⟨fun s₁ _ s₂ _ hs ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hr, ?_⟩⟩
  · have hcont : Continuous (fun r : ℝ ↦ r * Real.exp (-c * s)) :=
      continuous_id.mul continuous_const
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.continuousAt (x := 0)).tendsto
  · simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))

private lemma pure_flow_deriv_of_caratheodory {f : ℝ → ℝ} (hf : Continuous f)
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → ℝ}
    (hsol : (ofDeterministic univ f ∅ (fun x ↦ x)).IsCaratheodorySolution E_dom φ)
    (h0 : (0, 0) ∈ E_dom) {t : ℝ} {j : ℕ} (hp : (t, j) ∈ E_dom) :
    j = 0 ∧ 0 ≤ t ∧ ContinuousOn (fun s ↦ φ (s, 0)) (Icc 0 t) ∧
      ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ φ (u, 0)) (f (φ (s, 0))) s := by
  have hcls := (isCaratheodorySolution_ofDeterministic_iff isClosed_univ hf.continuousOn).mp hsol
  have hj0 : j = 0 := by
    by_contra hj_ne; have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj_ne
    obtain ⟨τ, _, _, hτ_step, hτ_eq⟩ := hcls.isHybridTimeDomain.exists_truncation_of_mem hp
    have hmem : ∀ q ≤ j, ∀ s ∈ Icc (τ q) (τ (q + 1)), (s, q) ∈ E_dom := fun q hq s hs ↦ by
      have h1 : (s, q) ∈ ⋃ m ≤ j, Icc (τ m) (τ (m + 1)) ×ˢ {m} := mem_iUnion₂.mpr ⟨q, hq, hs, rfl⟩
      exact (hτ_eq ▸ h1).1
    exact hcls.mem_jumpSet (hmem 0 (Nat.zero_le j) (τ 1) ⟨hτ_step 0 (Nat.zero_le j), le_rfl⟩)
      (hmem 1 hj1 (τ 1) ⟨le_rfl, hτ_step 1 hj1⟩)
  subst hj0; have ht0 : 0 ≤ t := hcls.isHybridTimeDomain.nonneg_of_mem hp
  have hsub := hcls.isHybridTimeDomain.Icc_subset_hybridTimeSlice h0 hp
  refine ⟨rfl, ht0, hcls.isHybridArc.continuousOn_Icc hsub, fun s hs ↦ ?_⟩
  exact ((isSolution_ofDeterministic_iff.mp hcls).2.1 0
    ⟨0, hsub ⟨le_rfl, ht0⟩, t, hsub ⟨ht0, le_rfl⟩, (hs.1.trans hs.2).ne⟩ s
    (interior_mono hsub (by rwa [interior_Icc]))).2

private lemma isCaratheodorySolution_const_eq {f : ℝ → ℝ} (hf : Continuous f)
    {c : ℝ} (hfc : f c = 0) :
    (ofDeterministic univ f ∅ (fun x ↦ x)).IsCaratheodorySolution
      pureFlowTimeDomain (pureFlowArc (fun _ ↦ c)) :=
  (isCaratheodorySolution_ofDeterministic_iff isClosed_univ hf.continuousOn).mpr <|
    isSolution_pureFlowArc_ofDeterministic continuous_const.continuousOn fun t _ ↦
      ⟨mem_univ _, by simpa [hfc] using hasDerivAt_const t c⟩

/-- **Uniformly practically stable family that is never asymptotically stable at fixed `ε > 0`**:
`H ε = ofDeterministic univ (fun x ↦ -x + ε) ∅ (fun x ↦ x)` is uniformly practically stable on
`Set.univ` relative to `{0}`, yet fails `IsCaratheodoryUGpAS {0}` at every `ε > 0`. -/
theorem exists_isUniformlyPracticallyStableOn_nontrivial :
    ∃ H : ℝ → HybridInclusion ℝ,
      IsUniformlyPracticallyStableOn H Set.univ {0} ∧
      ∀ ε > (0 : ℝ), ¬ (H ε).IsCaratheodoryUGpAS {0} := by
  let H : ℝ → HybridInclusion ℝ := fun ε ↦ ofDeterministic univ (fun x ↦ -x + ε) ∅ (fun x ↦ x)
  refine ⟨H, ⟨isCompact_singleton, fun r s ↦ r * Real.exp (-1 * s),
    isRelaxedClassKL_mul_exp zero_lt_one, fun ν hν ↦ ?_⟩, fun ε hε hug ↦ ?_⟩
  · refine ⟨ν, hν, fun ε hε E_dom φ hsol h0 _ t j hp ↦ ?_⟩
    obtain ⟨rfl, ht0, hcont, hderiv⟩ := pure_flow_deriv_of_caratheodory
      (f := fun x : ℝ ↦ -x + ε) (continuous_id.neg.add continuous_const) hsol h0 hp
    simp only [infDist_singleton, Real.dist_eq, sub_zero, Nat.cast_zero, add_zero, neg_one_mul]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [hν.le]
    · let g : ℝ → ℝ := fun s ↦ Real.exp s * (φ (s, 0) - ε)
      have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
        convert (Real.hasDerivAt_exp s).mul ((hderiv s hs).sub_const ε) using 1; ring
      obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos
        (Real.continuous_exp.continuousOn.mul (hcont.sub continuousOn_const)) hg_deriv
      have hgt : g t = g 0 := by
        have h0' : (g t - g 0) / (t - 0) = 0 := hc_eq.symm
        rw [sub_zero, div_eq_zero_iff] at h0'; exact sub_eq_zero.mp (h0'.resolve_right ht_pos.ne')
      have hform : φ (t, 0) = φ (0, 0) * Real.exp (-t) + ε * (1 - Real.exp (-t)) := by
        have h2 := congrArg (· * Real.exp (-t))
          (show Real.exp t * (φ (t, 0) - ε) = φ (0, 0) - ε by simpa [g] using hgt)
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
        linarith
      have habs : |φ (t, 0)| ≤ |φ (0, 0)| * Real.exp (-t) + ε * (1 - Real.exp (-t)) := by
        rw [hform]; refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos (-t)), abs_mul, abs_of_pos hε.1,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      linarith [(mul_le_of_le_one_right hε.1.le
        (by linarith [Real.exp_pos (-t)] : 1 - Real.exp (-t) ≤ 1)).trans hε.2]
  · have hsol_eq := isCaratheodorySolution_const_eq
      (f := fun x : ℝ ↦ -x + ε) (continuous_id.neg.add continuous_const) (c := ε) (by ring)
    obtain ⟨T, hT_pos, hT⟩ :=
      (isCaratheodoryUGpAS_iff.mp hug).2 (ε / 2) (half_pos hε) (ε + 1) (by positivity)
    have hinit_le : infDist (pureFlowArc (fun _ ↦ ε) (0, 0)) ({0} : Set ℝ) ≤ ε + 1 := by
      rw [pureFlowArc_apply, infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hε]; linarith
    have hbd := hT hsol_eq hinit_le (t := T) (j := 0)
      (mem_pureFlowTimeDomain_iff.mpr ⟨hT_pos.le, rfl⟩) (by simp)
    simp only [pureFlowArc_apply, infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hε] at hbd
    linarith

/-- **Semiglobally practically stable family that is not uniformly practically stable on `ℝ`**:
`H ε = ofDeterministic univ (fun x ↦ -x + ε * x ^ 2) ∅ (fun x ↦ x)` is semiglobally practically
stable on `Set.univ` relative to `{0}`, yet not uniformly practically stable on `Set.univ`. -/
theorem exists_isSemigloballyPracticallyStableOn_not_uniform :
    ∃ H : ℝ → HybridInclusion ℝ,
      IsSemigloballyPracticallyStableOn H Set.univ {0} ∧
      ¬ IsUniformlyPracticallyStableOn H Set.univ {0} := by
  let H : ℝ → HybridInclusion ℝ :=
    fun ε ↦ ofDeterministic univ (fun x ↦ -x + ε * x ^ 2) ∅ (fun x ↦ x)
  refine ⟨H, ⟨isCompact_singleton, fun r s ↦ r * Real.exp (-(1 / 2) * s),
    isRelaxedClassKL_mul_exp (by norm_num), fun K hK _ ν hν ↦ ?_⟩, fun hunif ↦ ?_⟩
  · obtain ⟨R₁, _, hR₁⟩ := hK.isBounded.exists_pos_norm_le; let R : ℝ := max R₁ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK_R : ∀ x ∈ K, |x| ≤ R := fun x hx ↦
      (Real.norm_eq_abs x ▸ hR₁ x hx).trans (le_max_left _ _)
    refine ⟨1 / (3 * R), by positivity, fun ε hε E_dom φ hsol h0 hinit t j hp ↦ ?_⟩
    obtain ⟨rfl, ht0, hcont, hderiv⟩ := pure_flow_deriv_of_caratheodory
      (f := fun x : ℝ ↦ -x + ε * x ^ 2)
      (continuous_id.neg.add (continuous_const.mul (continuous_pow 2))) hsol h0 hp
    simp only [infDist_singleton, Real.dist_eq, sub_zero, Nat.cast_zero, add_zero]
    let w : ℝ → ℝ := fun s ↦ Real.exp s * (φ (s, 0)) ^ 2
    have hw_cont : ContinuousOn w (Icc 0 t) := Real.continuous_exp.continuousOn.mul (hcont.pow 2)
    have hw_decay : ∀ ⦃τ : ℝ⦄, 0 < τ → τ ≤ t →
        (∀ s ∈ Ioo 0 τ, |φ (s, 0)| ≤ 3 * R / 2) → w τ ≤ w 0 := fun τ hτ_pos hτ_le hbound ↦ by
      have hw_deriv : ∀ s ∈ Ioo 0 τ,
          HasDerivAt w (Real.exp s * (φ (s, 0)) ^ 2 * (2 * ε * φ (s, 0) - 1)) s := fun s hs ↦ by
        have hs_t : s ∈ Ioo 0 t := ⟨hs.1, hs.2.trans_le hτ_le⟩
        have hsq : HasDerivAt (fun u ↦ (φ (u, 0)) ^ 2)
            (2 * φ (s, 0) * (-φ (s, 0) + ε * (φ (s, 0)) ^ 2)) s := by
          convert (hderiv s hs_t).mul (hderiv s hs_t) using 1
          · ext u; simp [sq]
          · ring
        convert (Real.hasDerivAt_exp s).mul hsq using 1; ring
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope w
        (fun s ↦ Real.exp s * (φ (s, 0)) ^ 2 * (2 * ε * φ (s, 0) - 1)) hτ_pos
        (hw_cont.mono (Icc_subset_Icc_right hτ_le)) hw_deriv
      have h2ε : 2 * ε * φ (c, 0) ≤ 1 := by
        have h1 : 2 * ε * φ (c, 0) ≤ 2 * (1 / (3 * R)) * (3 * R / 2) :=
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound c hc_mem))
            (by linarith [hε.1])).trans
            (mul_le_mul_of_nonneg_right (by linarith [hε.2]) (by positivity))
        exact h1.trans_eq (by field_simp [hR_pos.ne'])
      have hslope : (w τ - w 0) / (τ - 0) ≤ 0 :=
        hc_eq ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hm := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hτ_pos.le)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hτ_pos.ne')] at hm; linarith
    have hstay : ∀ s ∈ Icc 0 t, |φ (s, 0)| < 3 * R / 2 := fun s_bad hs_bad ↦ by
      by_contra hbad; push Not at hbad
      have hBad : IsCompact {s ∈ Icc 0 t | 3 * R / 2 ≤ |φ (s, 0)|} :=
        isCompact_Icc.of_isClosed_subset
          ((continuous_abs.comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Ici) fun _ hx ↦ hx.1
      obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hBad.exists_isMinOn ⟨s_bad, hs_bad, hbad⟩ continuousOn_id
      have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq ↦ by
        have : 3 * R / 2 ≤ |φ (0, 0)| := heq ▸ hs₁_mem.2; linarith [hK_R _ hinit]
      have hw_le := hw_decay hs₁_pos hs₁_mem.1.2 fun s hs ↦ by
        by_contra hgt; push Not at hgt
        have hle : s₁ ≤ s := hs₁_min ⟨⟨hs.1.le, hs.2.le.trans hs₁_mem.1.2⟩, hgt.le⟩
        linarith [hs.2]
      have hw0_le : w 0 ≤ R ^ 2 := by
        dsimp [w]; rw [Real.exp_zero, one_mul, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK_R _ hinit) 2
      have hws1_ge : (3 * R / 2) ^ 2 ≤ w s₁ := by
        dsimp [w]; have h1 := pow_le_pow_left₀ (by positivity) hs₁_mem.2 2; rw [sq_abs] at h1
        linarith [le_mul_of_one_le_left (sq_nonneg (φ (s₁, 0))) (Real.one_le_exp hs₁_pos.le)]
      nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [hν.le]
    · have hw_le := hw_decay ht_pos le_rfl fun s hs ↦ (hstay s (Ioo_subset_Icc_self hs)).le
      have hsq_le : |φ (t, 0)| ^ 2 ≤ (|φ (0, 0)| * Real.exp (-(1 / 2) * t)) ^ 2 := by
        rw [sq_abs]; have hm := mul_le_mul_of_nonneg_right hw_le (Real.exp_nonneg (-t))
        have hl : w t * Real.exp (-t) = (φ (t, 0)) ^ 2 := by
          dsimp [w]; rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        have hr : w 0 * Real.exp (-t) = (|φ (0, 0)| * Real.exp (-(1 / 2) * t)) ^ 2 := by
          dsimp [w]; rw [Real.exp_zero, one_mul, mul_pow, sq_abs, ← Real.exp_nat_mul]
          congr 2; ring
        linarith
      linarith [le_of_sq_le_sq hsq_le (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
  · obtain ⟨_, β, hβ_kl, hbd⟩ := hunif
    obtain ⟨ε_star, hε_pos, hε_all⟩ := hbd (by norm_num : (0 : ℝ) < 1 / 2)
    let ε : ℝ := min ε_star 1; have hε_gt0 : 0 < ε := lt_min hε_pos zero_lt_one
    have hsol_eq := isCaratheodorySolution_const_eq (f := fun x : ℝ ↦ -x + ε * x ^ 2)
      (continuous_id.neg.add (continuous_const.mul (continuous_pow 2)))
      (c := 1 / ε) (by field_simp [hε_gt0.ne']; ring)
    obtain ⟨T₀, hT₀⟩ := tendsto_atTop.mp (hβ_kl.tendsto_atTop_right (by positivity : 0 ≤ 1 / ε))
      (1 / 4) (by norm_num)
    let T : ℝ := max T₀ 0; have hT_nn : 0 ≤ T := le_max_right T₀ 0
    have hlt := hT₀ T (le_max_left T₀ 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_kl.nonneg (by positivity) hT_nn)] at hlt
    have hval := hε_all ε ⟨hε_gt0, min_le_left _ _⟩ hsol_eq
      (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩) (mem_univ _)
      (mem_pureFlowTimeDomain_iff.mpr ⟨hT_nn, rfl⟩)
    simp only [pureFlowArc_apply, infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos (one_div_pos.mpr hε_gt0), Nat.cast_zero, add_zero] at hval
    linarith [one_le_one_div hε_gt0 (min_le_right _ _)]

end SeparationWitnesses
end HybridInclusion
end Dynamics
