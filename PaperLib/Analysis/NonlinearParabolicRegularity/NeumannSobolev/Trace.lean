module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian

/-!
# Parabolic Cylinder Measure, Bochner `W^{1,p}` Trace, and `W^{2,p}` Weak Laplacian

Under standard Lean axioms, measure-theoretic, Bochner–Sobolev, and weak-Laplacian foundations for
homogeneous
Neumann parabolic problems on open Euclidean domains `Ω ⊆ EuclideanSpace ℝ (Fin N)`.

## Main declarations

* `TauCeti.PDE.parabolicCylinderMeasure`, `TauCeti.PDE.isFiniteMeasure_parabolicCylinderMeasure`,
  `TauCeti.PDE.measurePreserving_swap_parabolicCylinderMeasure`,
  `TauCeti.PDE.slice_ae_of_ae_eq_parabolicCylinderMeasure`,
  `TauCeti.PDE.ae_eq_parabolicCylinderMeasure_of_slice_ae`.
* `TauCeti.PDE.BochnerW1p`, `TauCeti.PDE.bochnerW1pDerivL`, `TauCeti.PDE.bochnerW1pValue`,
  `TauCeti.PDE.bochnerW1pDeriv`, `TauCeti.PDE.hasWeakLineDerivOn_bochnerW1p`,
  `TauCeti.PDE.bochnerW1pHasTraceZero`, `TauCeti.PDE.bochnerW1pHasTraceZero_unique`,
  `TauCeti.PDE.exists_bochnerW1pHasTraceZero`, `TauCeti.PDE.bochnerW1pHasTraceZero_zero`,
  `TauCeti.PDE.exists_bochnerW1pHasTraceZero_and_not`, `TauCeti.PDE.bochnerW1p_ibp_clm`,
  `TauCeti.PDE.bochnerW1pMk`, `TauCeti.PDE.norm_bochnerW1pMk_le`.
* `TauCeti.PDE.wkpWeakLaplacianL`, `TauCeti.PDE.wkpWeakLaplacian`,
  `TauCeti.PDE.wkpWeakLaplacian_apply_ae`, `TauCeti.PDE.wkpWeakLaplacian_ae_eq_of_contDiffOn`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Parabolic cylinder measure -/

/-- Product Lebesgue measure `(volume.restrict Ω).prod (volume.restrict (Ioo 0 T))`. -/
def parabolicCylinderMeasure {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    Measure (EuclideanSpace ℝ (Fin N) × ℝ) :=
  (volume.restrict Ω).prod (volume.restrict (Ioo 0 T))

/-- Definitional unfolding of `parabolicCylinderMeasure Ω T` as the product of restricted Lebesgue
measures on `Ω` and `(0, T)`. -/
theorem parabolicCylinderMeasure_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    parabolicCylinderMeasure Ω T = (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := by
  rw [parabolicCylinderMeasure]

/-- Measure of a Cartesian rectangle `s ×ˢ t` under `parabolicCylinderMeasure Ω T`. -/
@[simp, grind =]
theorem parabolicCylinderMeasure_prod {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (t : Set ℝ) :
    parabolicCylinderMeasure Ω T (s ×ˢ t) = volume.restrict Ω s * volume.restrict (Ioo 0 T) t := by
  rw [parabolicCylinderMeasure_def, Measure.prod_prod]

/-- Total measure of `univ` under `parabolicCylinderMeasure Ω T` equals
`volume Ω * ENNReal.ofReal T`. -/
@[simp, grind =]
theorem parabolicCylinderMeasure_apply_univ {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    parabolicCylinderMeasure Ω T univ = volume Ω * ENNReal.ofReal T := by
  rw [← univ_prod_univ, parabolicCylinderMeasure_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

/-- On any bounded spatial set `Ω`, the restricted Lebesgue measure `volume.restrict Ω` is
finite. -/
lemma isFiniteMeasure_restrict_of_isBounded {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma isFiniteMeasure_restrict_Ioo_zero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- On any bounded spatial set `Ω`, the parabolic cylinder measure is finite. -/
theorem isFiniteMeasure_parabolicCylinderMeasure {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) : IsFiniteMeasure (parabolicCylinderMeasure Ω T) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ; have := isFiniteMeasure_restrict_Ioo_zero T
  rw [parabolicCylinderMeasure_def]; infer_instance

/-- Swapping time and space coordinates is measure-preserving into `parabolicCylinderMeasure`. -/
theorem measurePreserving_swap_parabolicCylinderMeasure {N : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    MeasurePreserving Prod.swap ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω))
      (parabolicCylinderMeasure Ω T) := by
  rw [parabolicCylinderMeasure_def]; exact Measure.measurePreserving_swap

/-- Almost-everywhere equality on the parabolic cylinder implies slicewise a.e. equality on `Ω`. -/
theorem slice_ae_of_ae_eq_parabolicCylinderMeasure {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : f₁ =ᵐ[parabolicCylinderMeasure Ω T] f₂) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ f₁ (x, t)) =ᵐ[volume.restrict Ω] fun x ↦ f₂ (x, t) :=
  (Measure.ae_ae_eq_curry_of_prod
    ((measurePreserving_swap_parabolicCylinderMeasure Ω T).quasiMeasurePreserving.ae_eq_comp
      h)).mono fun _ ht ↦ ht

/-- Slicewise almost-everywhere equality on `Ω` for a.e. `t ∈ (0, T)` implies a.e. equality on
the parabolic cylinder for a.e. strongly measurable functions. -/
theorem ae_eq_parabolicCylinderMeasure_of_slice_ae {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (parabolicCylinderMeasure Ω T))
    (hf₂ : AEStronglyMeasurable f₂ (parabolicCylinderMeasure Ω T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ f₁ (x, t)) =ᵐ[volume.restrict Ω] fun x ↦ f₂ (x, t)) :
    f₁ =ᵐ[parabolicCylinderMeasure Ω T] f₂ := by
  let μ := volume.restrict Ω; let ν := volume.restrict (Ioo (0 : ℝ) T)
  have h1m : AEMeasurable f₁ (μ.prod ν) := hf₁.aemeasurable
  have h2m : AEMeasurable f₂ (μ.prod ν) := hf₂.aemeasurable
  have hf_s := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h1m.ae_eq_mk
  have hg_s := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h2m.ae_eq_mk
  have hmk : h1m.mk f₁ ∘ Prod.swap =ᵐ[ν.prod μ] h2m.mk f₂ ∘ Prod.swap :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (h1m.measurable_mk.comp measurable_swap)
      (h2m.measurable_mk.comp measurable_swap))).mpr <| by
      filter_upwards [h, Measure.ae_ae_of_ae_prod hf_s, Measure.ae_ae_of_ae_prod hg_s] with t
        ht hft hgt
      filter_upwards [ht, hft, hgt] with x hxt hfx hgx; exact hfx.symm.trans (hxt.trans hgx)
  simpa [Function.comp_def, parabolicCylinderMeasure_def] using
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      (hf_s.trans (hmk.trans hg_s.symm))

/-! ### Bochner `W^{1,p}` trace and integration by parts -/

/-- Canonical Bochner–Sobolev space `W^{1,p}(0, T; X)` via `TauCeti.WeakDerivStep`. -/
abbrev BochnerW1p (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :=
  TauCeti.WeakDerivStep volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ p
    (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T))))

/-- Continuous linear weak time-derivative operator `W^{1,p}(0, T; X) →L[ℝ] L^p(0, T; X)`. -/
def bochnerW1pDerivL (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    BochnerW1p T p X →L[ℝ] Lp X p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p
    (volume.restrict (Ioo (0 : ℝ) T))).comp (TauCeti.WeakDerivStep.weakFDerivL _)

/-- Definitional unfolding of `bochnerW1pDerivL T p X` as evaluation in direction `1` composed
with `TauCeti.WeakDerivStep.weakFDerivL`. -/
theorem bochnerW1pDerivL_def (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    bochnerW1pDerivL T p X =
      ((ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))).comp (TauCeti.WeakDerivStep.weakFDerivL _) := by
  rw [bochnerW1pDerivL]

/-- Underlying `L^p(0, T; X)` value component of `U ∈ W^{1,p}(0, T; X)`. -/
def bochnerW1pValue {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    Lp X p (volume.restrict (Ioo (0 : ℝ) T)) := TauCeti.WeakDerivStep.prev _ U

/-- Definitional unfolding of `bochnerW1pValue U` as `TauCeti.WeakDerivStep.prev _ U`. -/
theorem bochnerW1pValue_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    bochnerW1pValue U = TauCeti.WeakDerivStep.prev _ U := by rw [bochnerW1pValue]

/-- Weak time derivative `∂_t U ∈ L^p(0, T; X)` of `U ∈ W^{1,p}(0, T; X)`. -/
def bochnerW1pDeriv {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    Lp X p (volume.restrict (Ioo (0 : ℝ) T)) := bochnerW1pDerivL T p X U

/-- Evaluates `bochnerW1pDeriv U` via pointwise evaluation of `TauCeti.WeakDerivStep.weakFDeriv`
in direction `1`. -/
theorem bochnerW1pDeriv_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    bochnerW1pDeriv U = (ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p
      (volume.restrict (Ioo (0 : ℝ) T)) (TauCeti.WeakDerivStep.weakFDeriv _ U) := by
  rw [bochnerW1pDeriv, bochnerW1pDerivL, ContinuousLinearMap.comp_apply,
    TauCeti.WeakDerivStep.weakFDerivL_apply]

/-- Applying `bochnerW1pDerivL T p X` to `U` yields `bochnerW1pDeriv U`. -/
@[simp, grind =]
theorem bochnerW1pDerivL_apply {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    bochnerW1pDerivL T p X U = bochnerW1pDeriv U := by rw [bochnerW1pDeriv]

/-- `bochnerW1pDeriv U` is the weak line derivative of `bochnerW1pValue U` in direction `1`. -/
theorem hasWeakLineDerivOn_bochnerW1p {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (bochnerW1pValue U) (bochnerW1pDeriv U) 1 := by
  have hld := (TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev _ U).hasWeakLineDerivOn (1 : ℝ)
  rw [bochnerW1pValue_def, bochnerW1pDeriv_def]
  exact hld.congr_ae_deriv ((ContinuousLinearMap.apply ℝ X (1 : ℝ)).coeFn_compLpL _).symm

/-- Initial trace predicate `tr_0(U) = x₀` for `U ∈ W^{1,p}(0, T; X)` with `0 < T`. -/
def bochnerW1pHasTraceZero {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) (x₀ : X) : Prop :=
  0 < T ∧ ∃ v : ℝ → X, ContinuousOn v (Icc 0 T) ∧
    (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] v ∧ v 0 = x₀

/-- Characterization of `bochnerW1pHasTraceZero U x₀` via `0 < T` and a continuous representative
on `[0, T]` agreeing a.e. with `bochnerW1pValue U` on `(0, T)` and taking value `x₀` at `0`. -/
@[grind =]
theorem bochnerW1pHasTraceZero_iff {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {U : BochnerW1p T p X} {x₀ : X} :
    bochnerW1pHasTraceZero U x₀ ↔ 0 < T ∧ ∃ v : ℝ → X, ContinuousOn v (Icc 0 T) ∧
      (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] v ∧ v 0 = x₀ := by
  rw [bochnerW1pHasTraceZero]

/-- Uniqueness of the initial trace `tr_0(U)` for any `U ∈ W^{1,p}(0, T; X)`. -/
theorem bochnerW1pHasTraceZero_unique {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {U : BochnerW1p T p X}
    {x₁ x₂ : X} (h₁ : bochnerW1pHasTraceZero U x₁) (h₂ : bochnerW1pHasTraceZero U x₂) :
    x₁ = x₂ := by
  rcases h₁ with ⟨hT, v₁, hc₁, ha₁, rfl⟩; rcases h₂ with ⟨-, v₂, hc₂, ha₂, rfl⟩
  exact ((Measure.eqOn_open_of_ae_eq (ha₁.symm.trans ha₂) isOpen_Ioo
    (hc₁.mono Ioo_subset_Icc_self) (hc₂.mono Ioo_subset_Icc_self)).of_subset_closure
    hc₁ hc₂ Ioo_subset_Icc_self (closure_Ioo hT.ne).ge) ⟨le_rfl, hT.le⟩

/-- Existence of a continuous representative and initial trace at `t = 0` when `0 < T`. -/
theorem exists_bochnerW1pHasTraceZero {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hT : 0 < T) (U : BochnerW1p T p X) : ∃ x₀ : X, bochnerW1pHasTraceZero U x₀ := by
  have := isFiniteMeasure_restrict_Ioo_zero T
  obtain ⟨v, hv_c, hv_ae⟩ := (hasWeakLineDerivOn_bochnerW1p U).exists_continuousOn_ae_eq
    ((Lp.memLp (bochnerW1pDeriv U)).integrable Fact.out)
  exact ⟨v 0, hT, v, hv_c, hv_ae, rfl⟩

/-- When `0 < T`, the zero element of `BochnerW1p T p X` has initial trace `0` at `t = 0`. -/
theorem bochnerW1pHasTraceZero_zero {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (hT : 0 < T) :
    bochnerW1pHasTraceZero (0 : BochnerW1p T p X) 0 := by
  refine bochnerW1pHasTraceZero_iff.mpr ⟨hT, fun _ ↦ 0, continuousOn_const, ?_, rfl⟩
  rw [bochnerW1pValue_def, TauCeti.WeakDerivStep.prev_zero]
  exact Lp.coeFn_zero X p _

/-- Non-vacuity and sharpness witness for `bochnerW1pHasTraceZero`: when `0 < T` and `X` is
nontrivial, `(0 : BochnerW1p T p X)` has initial trace `0` and fails to have initial trace `x`
for some `x : X`. -/
theorem exists_bochnerW1pHasTraceZero_and_not {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] (hT : 0 < T) :
    bochnerW1pHasTraceZero (0 : BochnerW1p T p X) 0 ∧
      ∃ x : X, ¬ bochnerW1pHasTraceZero (0 : BochnerW1p T p X) x := by
  have h0 : bochnerW1pHasTraceZero (0 : BochnerW1p T p X) 0 := bochnerW1pHasTraceZero_zero hT
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨h0, x, fun h ↦ hx (bochnerW1pHasTraceZero_unique h h0)⟩

/-- Integration by parts for `U ∈ W^{1,p}(0, T; X)` paired with `L : X →L[ℝ] ℝ` against
`φ ∈ C¹(ℝ)` satisfying `φ T = 0`. -/
theorem bochnerW1p_ibp_clm {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (L : X →L[ℝ] ℝ) {U : BochnerW1p T p X} {x₀ : X}
    (htr : bochnerW1pHasTraceZero U x₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    ∫ t in Ioo 0 T, deriv φ t * L (bochnerW1pValue U t) =
      -φ 0 * L x₀ - ∫ t in Ioo 0 T, φ t * L (bochnerW1pDeriv U t) := by
  have := isFiniteMeasure_restrict_Ioo_zero T; rcases htr with ⟨hT, v, hv_c, hv_ae, hv0⟩
  have hibp := ((hasWeakLineDerivOn_bochnerW1p U).clm_comp L).integral_deriv_smul_eq_sub
    (L.integrable_comp ((Lp.memLp (bochnerW1pDeriv U)).integrable Fact.out))
    (L.continuous.comp_continuousOn hv_c) (hv_ae.fun_comp L) hT.le hφ
  simp only [Function.comp_apply, smul_eq_mul, hφT, zero_mul, zero_sub, hv0] at hibp
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  rw [integral_congr_ae (hv_ae.mono fun t ht ↦ congrArg (deriv φ t * L ·) ht), hibp]; ring

/-- Constructor for `BochnerW1p T p X` from an `L^p` trajectory and its weak Fréchet derivative. -/
def bochnerW1pMk {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (D : Lp (ℝ →L[ℝ] X) p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u) D) :
    BochnerW1p T p X :=
  TauCeti.WeakDerivStep.mk (mu := volume) (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ))
    (p := p) (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u D h

/-- Definitional unfolding of `bochnerW1pMk u D h` as `TauCeti.WeakDerivStep.mk`. -/
theorem bochnerW1pMk_def {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (D : Lp (ℝ →L[ℝ] X) p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u) D) :
    bochnerW1pMk u D h =
      TauCeti.WeakDerivStep.mk (mu := volume) (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ))
        (p := p) (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u D h := by
  rw [bochnerW1pMk]

/-- The underlying `L^p(0, T; X)` value of `bochnerW1pMk u D h` is `u`. -/
@[simp, grind =]
theorem bochnerW1pValue_mk {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (D : Lp (ℝ →L[ℝ] X) p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u) D) :
    bochnerW1pValue (bochnerW1pMk u D h) = u := by
  rw [bochnerW1pValue_def, bochnerW1pMk_def]
  exact TauCeti.WeakDerivStep.prev_mk (mu := volume)
    (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p) _ u D h

/-- The weak time derivative of `bochnerW1pMk u D h` is `D` evaluated in direction `1`. -/
@[simp, grind =]
theorem bochnerW1pDeriv_mk {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (D : Lp (ℝ →L[ℝ] X) p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u) D) :
    bochnerW1pDeriv (bochnerW1pMk u D h) =
      (ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) D := by
  rw [bochnerW1pDeriv_def, bochnerW1pMk_def]
  exact congrArg _ (TauCeti.WeakDerivStep.weakFDeriv_mk (mu := volume)
    (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p) _ u D h)

/-- Norm bound for `bochnerW1pMk u D h` in terms of `‖u‖ + ‖D‖`. -/
theorem norm_bochnerW1pMk_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T)))
    (D : Lp (ℝ →L[ℝ] X) p (volume.restrict (Ioo (0 : ℝ) T)))
    (h : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) u) D) :
    ‖bochnerW1pMk u D h‖ ≤ ‖u‖ + ‖D‖ := by
  have h1 := TauCeti.WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv (mu := volume)
    (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p)
    (ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) (bochnerW1pMk u D h)
  rw [bochnerW1pMk_def, TauCeti.WeakDerivStep.prev_mk (mu := volume)
      (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p) _ u D h,
    TauCeti.WeakDerivStep.weakFDeriv_mk (mu := volume)
      (Omega := (⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ : Opens ℝ)) (p := p) _ u D h] at h1
  exact h1

/-! ### `W^{2,p}` weak Laplacian -/

/-- Continuous linear weak Laplacian `Δ_w : W^{2,p}(Ω) →L[ℝ] L^p(Ω)` via weak Hessian trace. -/
def wkpWeakLaplacianL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume Ω p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL p
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).comp
    (TauCeti.Wkp.iteratedGradientL 1)

/-- Definitional unfolding of `wkpWeakLaplacianL Ω p` as pointwise trace composed with
`TauCeti.Wkp.iteratedGradientL 1`. -/
theorem wkpWeakLaplacianL_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    wkpWeakLaplacianL Ω p =
      ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).comp
        (TauCeti.Wkp.iteratedGradientL 1) := by
  rfl

/-- Weak Laplacian `Δ_w u ∈ L^p(Ω)` of `u ∈ W^{2,p}(Ω)`. -/
def wkpWeakLaplacian {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume Ω p 2) :
    Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := wkpWeakLaplacianL Ω p u

/-- Evaluates `wkpWeakLaplacian u` as the pointwise trace of `TauCeti.Wkp.iteratedGradient 1 u`. -/
theorem wkpWeakLaplacian_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacian u = (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
      (TauCeti.Wkp.iteratedGradient 1 u) := by
  change (((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).compLpL p
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).comp
    (TauCeti.Wkp.iteratedGradientL 1)) u = _
  rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]

/-- Applying `wkpWeakLaplacianL Ω p` to `u` yields `wkpWeakLaplacian u`. -/
@[grind =]
theorem wkpWeakLaplacianL_apply {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacianL Ω p u = wkpWeakLaplacian u := by rfl

/-- The weak Laplacian of `0 ∈ W^{2,p}(Ω)` is `0`. -/
@[simp, grind =]
theorem wkpWeakLaplacian_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : wkpWeakLaplacian (0 : TauCeti.Wkp volume Ω p 2) = 0 := by
  exact map_zero (wkpWeakLaplacianL Ω p)

/-- Additivity of the weak Laplacian `wkpWeakLaplacian` on `W^{2,p}(Ω)`. -/
@[grind =]
theorem wkpWeakLaplacian_add {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u v : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacian (u + v) = wkpWeakLaplacian u + wkpWeakLaplacian v := by
  exact map_add (wkpWeakLaplacianL Ω p) u v

/-- Real scalar homogeneity of the weak Laplacian `wkpWeakLaplacian` on `W^{2,p}(Ω)`. -/
@[grind =]
theorem wkpWeakLaplacian_smul {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (c : ℝ) (u : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacian (c • u) = c • wkpWeakLaplacian u := by
  exact map_smul (wkpWeakLaplacianL Ω p) c u

/-- Negation property of the weak Laplacian `wkpWeakLaplacian` on `W^{2,p}(Ω)`. -/
@[grind =]
theorem wkpWeakLaplacian_neg {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacian (-u) = -wkpWeakLaplacian u := by
  exact map_neg (wkpWeakLaplacianL Ω p) u

/-- Subtractivity of the weak Laplacian `wkpWeakLaplacian` on `W^{2,p}(Ω)`. -/
@[grind =]
theorem wkpWeakLaplacian_sub {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u v : TauCeti.Wkp volume Ω p 2) :
    wkpWeakLaplacian (u - v) = wkpWeakLaplacian u - wkpWeakLaplacian v := by
  exact map_sub (wkpWeakLaplacianL Ω p) u v

/-- Almost everywhere on `Ω`, `wkpWeakLaplacian u` equals the trace of the weak Hessian. -/
theorem wkpWeakLaplacian_apply_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.Wkp volume Ω p 2) :
    (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (TauCeti.Wkp.iteratedGradient 1 u x) := by
  rw [wkpWeakLaplacian_def]
  filter_upwards [(TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))).coeFn_compLpL
    (TauCeti.Wkp.iteratedGradient 1 u)] with x hx; simpa only [TauCeti.traceCLM_apply] using hx

/-- Classical identification: for `C²` representatives `f`, `Δ_w u =ᵐ Laplacian.laplacian f`. -/
theorem wkpWeakLaplacian_ae_eq_of_contDiffOn {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.Wkp volume Ω p 2)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ 2 f ↑Ω)
    (hu : (TauCeti.Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict ↑Ω] f) :
    (wkpWeakLaplacian u : _ → ℝ) =ᵐ[volume.restrict ↑Ω] Laplacian.laplacian f := by
  filter_upwards [wkpWeakLaplacian_apply_ae u,
    TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hf hu] with x h1 h2
  rw [h1, h2, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one]

end TauCeti.PDE
