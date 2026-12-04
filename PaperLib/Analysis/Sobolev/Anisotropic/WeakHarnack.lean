module

public import PaperLib.Analysis.Sobolev.Anisotropic.Exponents
public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import PaperLib.Analysis.Sobolev.Anisotropic.Truncation
public import PaperLib.Analysis.Sobolev.Anisotropic.BoundedProduct
public import PaperLib.Analysis.NonlinearPotentialPDE.LogCrossoverMoser

import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.Sobolev.Anisotropic.Embedding
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Weak Harnack Inequality and Strong Minimum Principle for Anisotropic Sobolev Supersolutions

This module develops weak supersolution testing and truncation theory for anisotropic
`p_j`-Laplace operators `- ∑ j, ∂_j (a(x) |∂_j u|^{p_j - 2} ∂_j u) ≥ h(x)`, coordinate `ℓ^∞`
cubes and cube essential infima, and the negative-power Caccioppoli estimate for bounded
nonnegative weak supersolutions under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.partialDerivTestFun`, `AnisotropicSobolev.IsAnisoWeakSupersol`:
  directional test-function derivatives and the distributional weak supersolution predicate on
  `W1pAniso Omega p`.
* `AnisotropicSobolev.IsAnisoWeakSupersol.test_w1p0Aniso`,
  `AnisotropicSobolev.IsAnisoWeakSupersol.of_nonneg_source`,
  `AnisotropicSobolev.IsAnisoWeakSupersol.clamp_zero_one`: density extension of the weak
  supersolution inequality to nonnegative bounded test functions in `W1p0Aniso Omega p`, source
  reduction for `h ≥ 0` a.e., and upper truncation stability for nonnegative supersolutions.
* `AnisotropicSobolev.anisoOpenCube`, `AnisotropicSobolev.anisoClosedCube`,
  `AnisotropicSobolev.cubeEssInf`: coordinate-aligned `ℓ^∞` cubes and essential infima on cubes.
* `AnisotropicSobolev.IsAnisoWeakSupersol.caccioppoli_negPow_ball`: negative-power Caccioppoli
  gradient estimate for `(u + ε)^{-γ - 1} |∂_j u|^{p₀}` on subballs in the isotropic regime
  `p_j = p₀ ≥ 2`.

## References

* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–747.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### 1. Test-Function Partial Derivatives and Weak Supersolutions -/

section WeakSupersolution

/-- The `j`-th classical partial derivative `(∇ φ x) j` of a smooth compactly supported test
function `φ : 𝓓(Omega, ℝ)`. -/
@[expose] def partialDerivTestFun {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (φ : 𝓓(Omega, ℝ)) (j : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) j

/-- Definitional unfolding of `partialDerivTestFun`. -/
theorem partialDerivTestFun_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (φ : 𝓓(Omega, ℝ)) (j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialDerivTestFun φ j x = (∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) j := rfl

/-- Evaluation of `partialDerivTestFun` as a coordinate of the Euclidean gradient. -/
@[simp]
theorem partialDerivTestFun_apply {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (φ : 𝓓(Omega, ℝ)) (j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    partialDerivTestFun φ j x = (∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) j := rfl

/-- Anisotropic weak supersolution predicate for `- ∑ j, ∂_j (a |∂_j u|^{p_j - 2} ∂_j u) ≥ h`
on an open set `Omega ⊆ ℝ^N`. -/
@[expose] def IsAnisoWeakSupersol {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (a h : EuclideanSpace ℝ (Fin N) → ℝ) (u : W1pAniso Omega p) : Prop :=
  ∀ φ : 𝓓(Omega, ℝ), (∀ x, 0 ≤ φ x) →
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), h x * φ x ∂volume ≤
      ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x * partialDerivTestFun φ j x

/-- Definitional unfolding of `IsAnisoWeakSupersol`. -/
theorem isAnisoWeakSupersol_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (a h : EuclideanSpace ℝ (Fin N) → ℝ) (u : W1pAniso Omega p) :
    IsAnisoWeakSupersol a h u =
      (∀ φ : 𝓓(Omega, ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), h x * φ x ∂volume ≤
          ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
              W1pAniso.partialDerivLp Fact.out u j x * partialDerivTestFun φ j x) := rfl

/-- Characterization of `IsAnisoWeakSupersol` via testing against nonnegative `𝓓(Omega, ℝ)`
functions. -/
theorem isAnisoWeakSupersol_iff {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (a h : EuclideanSpace ℝ (Fin N) → ℝ) (u : W1pAniso Omega p) :
    IsAnisoWeakSupersol a h u ↔
      ∀ φ : 𝓓(Omega, ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), h x * φ x ∂volume ≤
          ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
              W1pAniso.partialDerivLp Fact.out u j x * partialDerivTestFun φ j x := Iff.rfl

private def smoothRamp (ε t : ℝ) : ℝ := Real.smoothTransition (t / ε) * t

private lemma contDiff_smoothRamp {ε : ℝ} : ContDiff ℝ ∞ (smoothRamp ε) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).mul contDiff_id

private lemma smoothRamp_eq_zero_of_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    smoothRamp ε t = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le)]

private lemma smoothRamp_eq_self_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    smoothRamp ε t = t := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr ht)]

private lemma smoothRamp_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ smoothRamp ε t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothRamp_eq_zero_of_nonpos hε ht]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) ht.le

private lemma smoothRamp_le_max_zero {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    smoothRamp ε t ≤ max t 0 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [smoothRamp_eq_zero_of_nonpos hε ht]; exact le_max_right _ _
  · exact ((mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) ht.le).trans_eq
      (one_mul t)).trans (le_max_left _ _)

private lemma exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff (n := 1))).2.continuousOn
  simp only [Real.norm_eq_abs] at hC
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  rcases lt_or_ge s 0 with hlt | hs0
  · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hlt) fun _ hr ↦
      Real.smoothTransition.zero_of_nonpos hr.le), deriv_const', abs_zero]; exact le_max_right _ _
  · rcases le_or_gt s 1 with hs1 | hs1
    · exact (hC s ⟨hs0, hs1⟩).trans (le_max_left _ _)
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hs1) fun _ hr ↦
        Real.smoothTransition.one_of_one_le hr.le), deriv_const', abs_zero]; exact le_max_right _ _

private lemma exists_smoothRamp_deriv_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ε : ℝ}, 0 < ε → ∀ t : ℝ, |deriv (smoothRamp ε) t| ≤ L := by
  obtain ⟨C, hC0, hC⟩ := exists_smoothTransition_deriv_bound
  refine ⟨C + 1, by positivity, fun {ε} hε t ↦ ?_⟩
  have hd0 : HasDerivAt (fun s : ℝ ↦ s / ε) ε⁻¹ t := by simpa using (hasDerivAt_id t).div_const ε
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (s / ε))
      (deriv Real.smoothTransition (t / ε) * ε⁻¹) t := by
    simpa only [Function.comp_def] using
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (t / ε)).hasDerivAt.comp
        t hd0
  have hd : HasDerivAt (smoothRamp ε)
      (deriv Real.smoothTransition (t / ε) * (t / ε) + Real.smoothTransition (t / ε)) t := by
    have hmul := hd1.mul (hasDerivAt_id t); simp only [id_eq] at hmul
    rwa [show (deriv Real.smoothTransition (t / ε) * ε⁻¹) * t + Real.smoothTransition (t / ε) * 1 =
      deriv Real.smoothTransition (t / ε) * (t / ε) + Real.smoothTransition (t / ε) by ring] at hmul
  rw [hd.deriv]
  have hprod : |deriv Real.smoothTransition (t / ε) * (t / ε)| ≤ C := by
    rcases lt_or_ge (t / ε) 0 with h0 | h0
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h0) fun _ hr ↦
        Real.smoothTransition.zero_of_nonpos hr.le), deriv_const', zero_mul, abs_zero]; exact hC0
    · rcases le_or_gt (t / ε) 1 with h1 | h1
      · rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_mul (hC _) h1 h0 hC0).trans_eq (mul_one C)
      · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h1) fun _ hr ↦
          Real.smoothTransition.one_of_one_le hr.le), deriv_const', zero_mul, abs_zero]; exact hC0
  exact (abs_add_le _ _).trans (add_le_add hprod (by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _))

private def smoothClampPos (ε M t : ℝ) : ℝ := smoothRamp ε t - smoothRamp ε (t - M)

private lemma contDiff_smoothClampPos {ε M : ℝ} : ContDiff ℝ ∞ (smoothClampPos ε M) :=
  contDiff_smoothRamp.sub (contDiff_smoothRamp.comp (contDiff_id.sub contDiff_const))

private lemma smoothClampPos_eq_zero_of_nonpos {ε M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ≤ 0) :
    smoothClampPos ε M t = 0 := by
  dsimp only [smoothClampPos]
  rw [smoothRamp_eq_zero_of_nonpos hε ht, smoothRamp_eq_zero_of_nonpos hε (by linarith), sub_zero]

private lemma smoothClampPos_nonneg {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) (t : ℝ) :
    0 ≤ smoothClampPos ε M t := by
  dsimp only [smoothClampPos]
  rcases le_or_gt t M with htM | htM
  · linarith [smoothRamp_eq_zero_of_nonpos hε (by linarith : t - M ≤ 0), smoothRamp_nonneg hε t]
  · linarith [smoothRamp_eq_self_of_le hε (by linarith : ε ≤ t),
      (smoothRamp_le_max_zero hε (t - M)).trans (max_le le_rfl (by linarith))]

private lemma smoothClampPos_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (t : ℝ) :
    smoothClampPos ε M t ≤ M + ε := by
  dsimp only [smoothClampPos]
  rcases le_or_gt t (M + ε) with ht | ht
  · linarith [(smoothRamp_le_max_zero hε t).trans (max_le ht (by linarith)),
      smoothRamp_nonneg hε (t - M)]
  · linarith [smoothRamp_eq_self_of_le hε (by linarith : ε ≤ t),
      smoothRamp_eq_self_of_le hε (by linarith : ε ≤ t - M)]

private lemma smoothClampPos_eq_smoothRamp_of_le {ε M t : ℝ} (hε : 0 < ε) (ht : t ≤ M) :
    smoothClampPos ε M t = smoothRamp ε t := by
  dsimp only [smoothClampPos]
  rw [smoothRamp_eq_zero_of_nonpos hε (by linarith : t - M ≤ 0), sub_zero]

private lemma deriv_smoothClampPos_eq_deriv_smoothRamp_of_lt {ε M t : ℝ} (hε : 0 < ε) (ht : t < M) :
    deriv (smoothClampPos ε M) t = deriv (smoothRamp ε) t :=
  Filter.EventuallyEq.deriv_eq
    (eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ smoothClampPos_eq_smoothRamp_of_le hε hs.le)

private lemma exists_smoothClampPos_deriv_bound :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {ε M : ℝ}, 0 < ε → ∀ t : ℝ, ‖deriv (smoothClampPos ε M) t‖₊ ≤ L.toNNReal := by
  obtain ⟨L₀, hL₀, hB₀⟩ := exists_smoothRamp_deriv_bound
  refine ⟨2 * L₀, by positivity, fun {ε M} hε t ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
  have hd1 := ((contDiff_smoothRamp (ε := ε)).differentiable (by decide) t).hasDerivAt
  have h0 : HasDerivAt (fun s : ℝ ↦ s - M) 1 t := (hasDerivAt_id t).sub_const M
  have hd2 : HasDerivAt (fun s ↦ smoothRamp ε (s - M)) (deriv (smoothRamp ε) (t - M)) t := by
    simpa only [Function.comp_def, mul_one] using HasDerivAt.comp t
      ((contDiff_smoothRamp (ε := ε)).differentiable (by decide) (t - M)).hasDerivAt h0
  have hd : HasDerivAt (smoothClampPos ε M)
      (deriv (smoothRamp ε) t - deriv (smoothRamp ε) (t - M)) t := hd1.sub hd2
  rw [hd.deriv]
  linarith [abs_sub (deriv (smoothRamp ε) t) (deriv (smoothRamp ε) (t - M)),
    hB₀ hε t, hB₀ hε (t - M)]

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rpow_pred_mul_le_add {q A B : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (q - 1) * B ≤ A ^ q + B ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases le_total A B with hab | hba
  · calc A ^ (q - 1) * B ≤ B ^ (q - 1) * B :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA hab (by linarith)) hB
      _ = B ^ q := by
          rcases eq_or_lt_of_le hB with rfl | hBp
          · rw [Real.zero_rpow hq0.ne']; simp
          · rw [← Real.rpow_add_one hBp.ne']; congr 1; ring
      _ ≤ A ^ q + B ^ q := le_add_of_nonneg_left (Real.rpow_nonneg hA _)
  · calc A ^ (q - 1) * B ≤ A ^ (q - 1) * A :=
          mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg hA _)
      _ = A ^ q := by
          rcases eq_or_lt_of_le hA with rfl | hAp
          · rw [Real.zero_rpow hq0.ne']; simp
          · rw [← Real.rpow_add_one hAp.ne']; congr 1; ring
      _ ≤ A ^ q + B ^ q := le_add_of_nonneg_right (Real.rpow_nonneg hB _)

private lemma rpow_sub_two_mul_self_le {t : ℝ} (q : ℝ) (ht : 0 ≤ t) :
    t ^ (q - 2) * t ≤ t ^ (q - 1) := by
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [Real.rpow_nonneg le_rfl]
  · rw [← Real.rpow_add_one htp.ne']; exact le_of_eq (by congr 1; ring)

private lemma integrableOn_abs_rpow_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {q : ℝ} (hq : 0 < q)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal q) (μ.restrict S)) :
    IntegrableOn (fun x ↦ |f x| ^ q) S μ := by
  change Integrable _ (μ.restrict S)
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top

private lemma setIntegral_abs_rpow_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {q : ℝ} (hq : 0 < q)
    {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal q) (μ.restrict S)) :
    ∫ x in S, |f x| ^ q ∂μ = (eLpNorm f (ENNReal.ofReal q) (μ.restrict S)).toReal ^ q := by
  have hint := integrableOn_abs_rpow_of_memLp hq hf
  have hcongr : ∫⁻ x in S, ‖f x‖ₑ ^ q ∂μ = ∫⁻ x in S, ENNReal.ofReal (|f x| ^ q) ∂μ :=
    setLIntegral_congr_fun hS fun x _ ↦ by
      simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hq.ne', Real.rpow_one, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

private lemma flux_integrable_mul_memLp {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set _)))
    {Λ : ℝ} (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set _), 0 ≤ a x ∧ a x ≤ Λ)
    (u : W1pAniso Omega p) (j : Fin N)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set _))) :
    IntegrableOn (fun x ↦ a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
      W1pAniso.partialDerivLp Fact.out u j x * g x) (Omega : Set _) volume := by
  have hpj : 1 ≤ p j := (Fact.out (p := ∀ i, 1 ≤ p i)) j
  have hpj_pos : 0 < p j := zero_lt_one.trans_le hpj
  set du := W1pAniso.partialDerivLp Fact.out u j
  have hmeas : AEStronglyMeasurable (fun x ↦ a x * |du x| ^ (p j - 2) * du x * g x)
      (volume.restrict (Omega : Set _)) :=
    (((ha_meas.mul ((Lp.memLp du).aestronglyMeasurable.norm.aemeasurable.pow_const
      (p j - 2)).aestronglyMeasurable).mul (Lp.memLp du).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
  refine (((integrableOn_abs_rpow_of_memLp hpj_pos (Lp.memLp du)).add
    (integrableOn_abs_rpow_of_memLp hpj_pos hg)).const_mul (max Λ 0)).mono' hmeas ?_
  filter_upwards [ha_bounds] with x ⟨ha0, haΛ⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc (a x), mul_assoc (a x)]
  exact mul_le_mul (haΛ.trans (le_max_left _ _))
    ((mul_le_mul_of_nonneg_right (rpow_sub_two_mul_self_le (p j) (abs_nonneg _))
      (abs_nonneg _)).trans (rpow_pred_mul_le_add hpj (abs_nonneg _) (abs_nonneg _)))
    (by positivity) (le_max_right _ _)

private lemma tendsto_integral_flux_mul_of_tendsto_Lp {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {Λ : ℝ}
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ a x ∧ a x ≤ Λ)
    (u : W1pAniso Omega p) (j : Fin N)
    {gSeq : ℕ → Lp ℝ (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))}
    {g : Lp ℝ (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))}
    (hg : have _ := aniso_fact_one_le ((Fact.out (p := ∀ i, 1 ≤ p i)) j)
      Tendsto gSeq atTop (𝓝 g)) :
    Tendsto (fun n ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
        W1pAniso.partialDerivLp Fact.out u j x * gSeq n x ∂volume) atTop
      (𝓝 (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x * g x ∂volume)) := by
  have hpj : 1 ≤ p j := (Fact.out (p := ∀ i, 1 ≤ p i)) j
  have _ := aniso_fact_one_le hpj
  have hpj_pos : 0 < p j := zero_lt_one.trans_le hpj
  set Λ' : ℝ := max Λ 0; have hΛ : 0 ≤ Λ' := le_max_right _ _
  set du := W1pAniso.partialDerivLp Fact.out u j
  set F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ a x * |du x| ^ (p j - 2) * du x
  have hdu_int := integrableOn_abs_rpow_of_memLp hpj_pos (Lp.memLp du)
  rw [Metric.tendsto_atTop]; intro δ hδ
  have h_eLp : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ^ p j) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hg).congr fun n ↦ by
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (gSeq n) g)]; rfl
    simpa only [Function.comp_def, Real.zero_rpow hpj_pos.ne'] using
      ((Real.continuous_rpow_const hpj_pos.le).tendsto 0).comp h2
  set Idu : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |du x| ^ p j ∂volume
  have hIdu_nn : 0 ≤ Idu := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set η : ℝ := min 1 ((δ / (4 * (Λ' + 1) * (Idu + 1))) ^ (1 / p j))
  have hη_pos : 0 < η := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  set C_y : ℝ := (η ^ (-(p j - 1))) ^ p j
  have hCy_pos : 0 < C_y := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hη_pos _) _
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp h_eLp (δ / (4 * (Λ' + 1) * C_y)) (by positivity)
  refine ⟨M₀, fun n hn ↦ ?_⟩
  have hsub : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), F x * gSeq n x ∂volume -
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), F x * g x ∂volume =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), F x * (gSeq n x - g x) ∂volume := by
    rw [← integral_sub (flux_integrable_mul_memLp ha_meas ha_bounds u j (Lp.memLp (gSeq n)))
      (flux_integrable_mul_memLp ha_meas ha_bounds u j (Lp.memLp g))]
    exact setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ by ring
  rw [Real.dist_eq, hsub]
  have hdiff_mem : MemLp (fun x ↦ gSeq n x - g x) (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Lp.memLp (gSeq n - g)).ae_eq (Lp.coeFn_sub (gSeq n) g)
  have hdiff_int := integrableOn_abs_rpow_of_memLp hpj_pos hdiff_mem
  have hdom_int := ((hdu_int.const_mul (η ^ p j)).add (hdiff_int.const_mul C_y)).const_mul Λ'
  have hpt : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ‖F x * (gSeq n x - g x)‖ ≤ Λ' * (η ^ p j * |du x| ^ p j + C_y * |gSeq n x - g x| ^ p j) := by
    filter_upwards [ha_bounds] with x ⟨ha0, haΛ⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hY := rpow_pred_mul_le_add hpj (A := η * |du x|) (B := η ^ (-(p j - 1)) * |gSeq n x - g x|)
      (mul_nonneg hη_pos.le (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hη_pos.le _) (abs_nonneg _))
    rw [Real.mul_rpow hη_pos.le (abs_nonneg _), Real.mul_rpow hη_pos.le (abs_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) (abs_nonneg _),
      mul_mul_mul_comm (η ^ (p j - 1)), Real.rpow_neg hη_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hη_pos _).ne', one_mul,
      ← Real.rpow_neg hη_pos.le] at hY
    calc |F x| * |gSeq n x - g x|
        = a x * (|du x| ^ (p j - 2) * |du x| * |gSeq n x - g x|) := by
          dsimp only [F]; rw [abs_mul, abs_mul, abs_of_nonneg ha0,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; ring
      _ ≤ Λ' * (η ^ p j * |du x| ^ p j + C_y * |gSeq n x - g x| ^ p j) :=
          mul_le_mul (haΛ.trans (le_max_left _ _))
            ((mul_le_mul_of_nonneg_right (rpow_sub_two_mul_self_le (p j) (abs_nonneg _))
              (abs_nonneg _)).trans hY) (by positivity) hΛ
  have hint_le := (norm_integral_le_of_norm_le hdom_int hpt).trans_eq (by
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hdu_int.const_mul _) (hdiff_int.const_mul _),
      integral_const_mul, integral_const_mul])
  have hn_lt := hM₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hn_lt
  have hηp : η ^ p j ≤ δ / (4 * (Λ' + 1) * (Idu + 1)) :=
    (Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hpj_pos.le).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpj_pos.ne', Real.rpow_one])
  have hterm1 : Λ' * (η ^ p j * Idu) ≤ δ / 4 := by
    calc Λ' * (η ^ p j * Idu) ≤ (Λ' + 1) * ((δ / (4 * (Λ' + 1) * (Idu + 1))) * (Idu + 1)) := by
          gcongr <;> linarith
      _ = δ / 4 := by field_simp [show Λ' + 1 ≠ 0 by positivity, show Idu + 1 ≠ 0 by positivity]
  have hterm2 : Λ' * (C_y * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |gSeq n x - g x| ^ p j ∂volume) ≤ δ / 4 := by
    rw [setIntegral_abs_rpow_eq_eLpNorm_rpow Omega.isOpen.measurableSet hpj_pos hdiff_mem]
    calc Λ' * (C_y * (eLpNorm (fun x ↦ gSeq n x - g x) (ENNReal.ofReal (p j))
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ^ p j)
        ≤ (Λ' + 1) * (C_y * (δ / (4 * (Λ' + 1) * C_y))) := by gcongr; linarith
      _ = δ / 4 := by field_simp [show Λ' + 1 ≠ 0 by positivity, hCy_pos.ne']
  rw [mul_add, Real.norm_eq_abs] at hint_le
  change |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), F x * (gSeq n x - g x) ∂volume| ≤
    Λ' * (η ^ p j * Idu) + Λ' * (C_y * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |gSeq n x - g x| ^ p j ∂volume) at hint_le
  linarith

private lemma tendsto_integral_flux_mul_of_dominated {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set _)))
    {Λ : ℝ} (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set _), 0 ≤ a x ∧ a x ≤ Λ)
    (u : W1pAniso Omega p) (j : Fin N)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hgSeq_mem : ∀ m, MemLp (gSeq m) (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set _)))
    {B : EuclideanSpace ℝ (Fin N) → ℝ}
    (hB_mem : MemLp B (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set _)))
    (hB_le : ∀ m, ∀ᵐ x ∂volume.restrict (Omega : Set _), |gSeq m x| ≤ B x)
    (hg_ae : ∀ᵐ x ∂volume.restrict (Omega : Set _), Tendsto (fun m ↦ gSeq m x) atTop (𝓝 (g x))) :
    Tendsto (fun m ↦ ∫ x in (Omega : Set _), a x * |W1pAniso.partialDerivLp Fact.out u j x| ^
        (p j - 2) * W1pAniso.partialDerivLp Fact.out u j x * gSeq m x ∂volume) atTop
      (𝓝 (∫ x in (Omega : Set _), a x * |W1pAniso.partialDerivLp Fact.out u j x| ^
        (p j - 2) * W1pAniso.partialDerivLp Fact.out u j x * g x ∂volume)) := by
  have hdom := (flux_integrable_mul_memLp ha_meas ha_bounds u j hB_mem).norm.congr (by
    filter_upwards [ha_bounds, hB_le 0] with x ⟨ha0, _⟩ hB0
    have hBnn : 0 ≤ B x := (abs_nonneg _).trans hB0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hBnn])
  refine tendsto_integral_of_dominated_convergence _
    (fun m ↦ (flux_integrable_mul_memLp ha_meas ha_bounds u j (hgSeq_mem m)).aestronglyMeasurable)
    hdom (fun m ↦ ?_) ?_
  · filter_upwards [ha_bounds, hB_le m] with x ⟨ha0, _⟩ hBx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left hBx
      (mul_nonneg (mul_nonneg ha0 (Real.rpow_nonneg (abs_nonneg _) _)) (abs_nonneg _))
  · filter_upwards [hg_ae] with x hx; exact tendsto_const_nhds.mul hx

private def invAddTwo (m : ℕ) : ℝ := ((m : ℝ) + 2)⁻¹

private lemma invAddTwo_pos (m : ℕ) : 0 < invAddTwo m := by dsimp [invAddTwo]; positivity

private lemma invAddTwo_lt_one (m : ℕ) : invAddTwo m < 1 := by
  dsimp [invAddTwo]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tendsto_invAddTwo : Tendsto invAddTwo atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma ae_abs_le_eLpNormEssSup_toReal {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f (∞ : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |f x| ≤
        (eLpNormEssSup f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal := by
  have hlt : eLpNormEssSup f (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≠
      (∞ : ℝ≥0∞) := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f)
    (μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))] with x hx
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hlt hx

/-- Density extension of `IsAnisoWeakSupersol` to all nonnegative essentially bounded functions
`φ : W1p0Aniso Omega p` when `0 ≤ a x ≤ Λ` a.e. and `h ∈ L¹(Omega)`. -/
theorem IsAnisoWeakSupersol.test_w1p0Aniso {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a h : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
    (hu : IsAnisoWeakSupersol a h u)
    {Λ : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ a x ∧ a x ≤ Λ)
    (hh_int : IntegrableOn h (Omega : Set (EuclideanSpace ℝ (Fin N))) volume)
    {φ : W1p0Aniso Omega p}
    (hφ_nn : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ W1p0Aniso.value φ x)
    (hφ_top : MemLp (W1p0Aniso.value φ) (∞ : ℝ≥0∞)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), h x * W1p0Aniso.value φ x ∂volume ≤
      ∑ j : Fin N, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x * W1p0Aniso.partialDerivLp φ j x := by
  set Ω := (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨L_cl, hL_cl, hB_cl⟩ := exists_smoothClampPos_deriv_bound
  set M : ℝ := (eLpNormEssSup (W1p0Aniso.value φ) (volume.restrict Ω)).toReal + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hφ_le_M : ∀ᵐ x ∂volume.restrict Ω, W1p0Aniso.value φ x ≤ M - 1 :=
    (ae_abs_le_eLpNormEssSup_toReal hφ_top).mono fun _ hx ↦
      (le_abs_self _).trans (hx.trans (by dsimp only [M]; linarith))
  have hstep_eps : ∀ {ε : ℝ} (hε : 0 < ε), ε < 1 →
      ∫ x in Ω, h x * smoothClampPos ε M (W1p0Aniso.value φ x) ∂volume ≤
      ∑ j : Fin N, ∫ x in Ω, a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
        W1pAniso.partialDerivLp Fact.out u j x *
        W1p0Aniso.partialDerivLp (W1p0Aniso.contDiffComp (M := L_cl.toNNReal)
          (contDiff_smoothClampPos.of_le (by simp)) (hB_cl hε)
          (smoothClampPos_eq_zero_of_nonpos hε hM_pos.le le_rfl) φ) j x := fun {ε} hε _ ↦ by
    have hεM : ε < M := by
      have : 0 ≤ (eLpNormEssSup (W1p0Aniso.value φ) (volume.restrict Ω)).toReal :=
        ENNReal.toReal_nonneg
      dsimp only [M]; linarith
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp
      (W1p0Aniso.denseRange_ofTestFunction (Omega := Omega) (p := p) φ)
    choose χ hχ using fun k ↦ hseq_mem k
    have hχ_lim : Tendsto (fun k ↦ W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (χ k))
        atTop (𝓝 φ) := hseq_lim.congr fun k ↦ (hχ k).symm
    let F_cl : ℝ → ℝ := smoothClampPos ε M
    have hF_cd : ContDiff ℝ 1 F_cl := contDiff_smoothClampPos.of_le (by simp)
    have hF0 : F_cl 0 = 0 := smoothClampPos_eq_zero_of_nonpos hε hM_pos.le le_rfl
    let ψ (k : ℕ) : 𝓓(Omega, ℝ) :=
      ⟨fun x ↦ F_cl (χ k x), contDiff_smoothClampPos.comp (χ k).contDiff,
        (χ k).hasCompactSupport.comp_left hF0,
        (closure_minimal ((Function.support_comp_subset hF0 _).trans subset_closure)
          isClosed_closure).trans (χ k).tsupport_subset⟩
    have hψ_w1p (k : ℕ) : W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (ψ k) =
        W1p0Aniso.contDiffComp hF_cd (hB_cl hε) hF0
          (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (χ k)) := by
      apply W1p0Aniso.ext_value; apply Lp.ext
      filter_upwards [W1p0Aniso.value_ofTestFunction_ae (p := p) (ψ k),
        W1p0Aniso.value_contDiffComp_ae hF_cd (hB_cl hε) hF0
          (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (χ k)),
        W1p0Aniso.value_ofTestFunction_ae (p := p) (χ k)] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    have hψ_tendsto : Tendsto (fun k ↦ W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (ψ k))
        atTop (𝓝 (W1p0Aniso.contDiffComp hF_cd (hB_cl hε) hF0 φ)) := by
      simp_rw [hψ_w1p]
      exact (W1p0Aniso.continuous_contDiffComp hF_cd (hB_cl hε) hF0).tendsto φ |>.comp hχ_lim
    have hval_lim : Tendsto
        (fun k ↦ W1p0Aniso.value (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (ψ k)))
        atTop (𝓝 (W1p0Aniso.value (W1p0Aniso.contDiffComp hF_cd (hB_cl hε) hF0 φ))) := by
      have h1 := (W1pAniso.tendsto_iff.mp
        ((W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).continuous.tendsto _ |>.comp
          hψ_tendsto)).1
      simpa only [Function.comp_def, W1p.valueL_apply, W1p0Aniso.toW1pAnisoₗᵢ_apply,
        ← W1pAniso.value_def, ← W1p0Aniso.value_def] using (W1p.valueL.continuous.tendsto _).comp h1
    obtain ⟨ns, hns, hae_val⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
    have hLHS : Tendsto (fun k ↦ ∫ x in Ω, h x * ψ (ns k) x ∂volume) atTop
        (𝓝 (∫ x in Ω, h x * F_cl (W1p0Aniso.value φ x) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |h x| * (M + ε))
        (fun k ↦ hh_int.aestronglyMeasurable.mul
          (ψ (ns k)).contDiff.continuous.aestronglyMeasurable.restrict)
        (hh_int.norm.mul_const (M + ε)) (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        change |smoothClampPos ε M (χ (ns k) x)| ≤ M + ε
        rw [abs_of_nonneg (smoothClampPos_nonneg hε hεM _)]; exact smoothClampPos_le hε hM_pos.le _
      · filter_upwards [hae_val, W1p0Aniso.value_contDiffComp_ae hF_cd (hB_cl hε) hF0 φ,
          ae_all_iff.mpr fun k ↦ W1p0Aniso.value_ofTestFunction_ae (p := p) (ψ (ns k))]
          with x hv hcomp htest
        exact tendsto_const_nhds.mul (by rw [← hcomp]; exact hv.congr fun k ↦ htest k)
    have hRHS : Tendsto (fun k ↦ ∑ j : Fin N, ∫ x in Ω,
          a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
            W1pAniso.partialDerivLp Fact.out u j x *
            W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) (ψ (ns k)))
              j x ∂volume) atTop
        (𝓝 (∑ j : Fin N, ∫ x in Ω, a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x *
          W1p0Aniso.partialDerivLp (W1p0Aniso.contDiffComp hF_cd (hB_cl hε) hF0 φ)
            j x ∂volume)) := by
      refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
      have _ := aniso_fact_one_le ((Fact.out (p := ∀ i, 1 ≤ p i)) j)
      have h_all := (W1pAniso.tendsto_iff.mp
        ((W1p0Aniso.toW1pAnisoₗᵢ (Omega := Omega) (p := p)).continuous.tendsto _ |>.comp
          hψ_tendsto)).2 j
      exact tendsto_integral_flux_mul_of_tendsto_Lp ha_meas ha_bounds u j (by
        simpa only [Function.comp_def, W1p0Aniso.toW1pAnisoₗᵢ_apply,
          ← W1p0Aniso.partialDerivLp_def] using h_all.comp hns.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun k ↦ by
      refine (hu (ψ (ns k)) fun x ↦ smoothClampPos_nonneg hε hεM (χ (ns k) x)).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ setIntegral_congr_ae Omega.isOpen.measurableSet ?_)
      filter_upwards [ae_imp_of_ae_restrict
        (W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) (ψ (ns k)) j)] with x hx hxΩ
      rw [hx hxΩ]; rfl)
  let φ_m (m : ℕ) : W1p0Aniso Omega p :=
    W1p0Aniso.contDiffComp (M := L_cl.toNNReal) (contDiff_smoothClampPos.of_le (by simp))
      (hB_cl (invAddTwo_pos m))
      (smoothClampPos_eq_zero_of_nonpos (invAddTwo_pos m) hM_pos.le le_rfl) φ
  have hLHS_eps : Tendsto
      (fun m ↦ ∫ x in Ω, h x * smoothClampPos (invAddTwo m) M (W1p0Aniso.value φ x) ∂volume)
      atTop (𝓝 (∫ x in Ω, h x * W1p0Aniso.value φ x ∂volume)) := by
    have hφ_aem := (Lp.aestronglyMeasurable (W1p0Aniso.value φ)).aemeasurable
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |h x| * (M + 1))
      (fun m ↦ hh_int.aestronglyMeasurable.mul
        ((contDiff_smoothClampPos.continuous.measurable.comp
          hφ_aem.measurable_mk).aestronglyMeasurable.congr
          (Eventually.mono hφ_aem.ae_eq_mk fun _ hx ↦
            (congrArg (smoothClampPos (invAddTwo m) M) hx).symm)))
      (hh_int.norm.mul_const (M + 1)) (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · have hεM : invAddTwo m < M := by
        have := invAddTwo_lt_one m
        have : 0 ≤ (eLpNormEssSup (W1p0Aniso.value φ) (volume.restrict Ω)).toReal :=
          ENNReal.toReal_nonneg
        dsimp only [M]; linarith
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (smoothClampPos_nonneg (invAddTwo_pos m) hεM _)]
      exact (smoothClampPos_le (invAddTwo_pos m) hM_pos.le _).trans
        (by linarith [invAddTwo_lt_one m])
    · filter_upwards [hφ_nn, hφ_le_M] with x hx0 hxM
      refine tendsto_const_nhds.mul ?_
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
      · simp [← hx_eq, smoothClampPos_eq_zero_of_nonpos (invAddTwo_pos _) hM_pos.le le_rfl]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_invAddTwo.eventually (eventually_le_nhds hx_pos)] with m hm
        rw [smoothClampPos_eq_smoothRamp_of_le (invAddTwo_pos m) (by linarith),
          smoothRamp_eq_self_of_le (invAddTwo_pos m) hm]
  have hRHS_eps : Tendsto (fun m ↦ ∑ j : Fin N, ∫ x in Ω,
        a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x * W1p0Aniso.partialDerivLp (φ_m m) j x ∂volume)
      atTop (𝓝 (∑ j : Fin N, ∫ x in Ω, a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
        W1pAniso.partialDerivLp Fact.out u j x * W1p0Aniso.partialDerivLp φ j x ∂volume)) := by
    refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
    refine tendsto_integral_flux_mul_of_dominated ha_meas ha_bounds u j
      (fun m ↦ Lp.memLp _)
      ((Lp.memLp (W1p0Aniso.partialDerivLp φ j)).norm.const_mul L_cl)
      (fun m ↦ ?_) ?_
    · filter_upwards [W1p0Aniso.partialDerivLp_contDiffComp_ae (M := L_cl.toNNReal)
        (contDiff_smoothClampPos.of_le (by simp)) (hB_cl (invAddTwo_pos m))
        (smoothClampPos_eq_zero_of_nonpos (invAddTwo_pos m) hM_pos.le le_rfl) φ j] with x hder
      rw [hder, abs_mul]
      have hd_le : |deriv (smoothClampPos (invAddTwo m) M) (W1p0Aniso.value φ x)| ≤ L_cl := by
        have h1 := hB_cl (M := M) (invAddTwo_pos m) (W1p0Aniso.value φ x)
        rwa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hL_cl] at h1
      exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
    · have hlev0 := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top φ.toW1pAniso.toW1p1 0
      filter_upwards [hφ_nn, hφ_le_M, hlev0, W1p0Aniso.coeFn_partialDerivLp_ae φ j,
        ae_all_iff.mpr fun m ↦ W1p0Aniso.partialDerivLp_contDiffComp_ae (M := L_cl.toNNReal)
          (contDiff_smoothClampPos.of_le (by simp)) (hB_cl (invAddTwo_pos m))
          (smoothClampPos_eq_zero_of_nonpos (invAddTwo_pos m) hM_pos.le le_rfl) φ j]
        with x hx0 hxM hlev hcoe hder
      refine Tendsto.congr (fun m ↦ (hder m).symm) ?_
      rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
      · have hdφ0 : W1p0Aniso.partialDerivLp φ j x = 0 := by
          rw [hcoe, AnisotropicSobolev.anisoPartialDerivFun_def]
          change (W1p.gradient φ.toW1pAniso.toW1p1 x) j = 0
          rw [hlev (by rw [← W1pAniso.value_def, ← W1p0Aniso.value_def, hx_eq]), PiLp.zero_apply]
        exact tendsto_const_nhds.congr fun _ ↦ by simp [hdφ0]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_invAddTwo.eventually (eventually_lt_nhds hx_pos)] with m hm
        rw [deriv_smoothClampPos_eq_deriv_smoothRamp_of_lt (invAddTwo_pos m)
          (by linarith : W1p0Aniso.value φ x < M)]
        have hev : smoothRamp (invAddTwo m) =ᶠ[𝓝 (W1p0Aniso.value φ x)] fun y ↦ y :=
          eventually_of_mem (Ioi_mem_nhds hm) fun _ hy ↦
            smoothRamp_eq_self_of_le (invAddTwo_pos m) hy.le
        rw [hev.deriv_eq, deriv_id'', one_mul]
  exact le_of_tendsto_of_tendsto hLHS_eps hRHS_eps
    (Eventually.of_forall fun m ↦ hstep_eps (invAddTwo_pos m) (invAddTwo_lt_one m))

/-- A weak supersolution with a.e. nonnegative source `h ≥ 0` is a weak supersolution with
zero source. -/
theorem IsAnisoWeakSupersol.of_nonneg_source {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a h : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
    (hu : IsAnisoWeakSupersol a h u)
    (hh_nn : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ h x) :
    IsAnisoWeakSupersol a 0 u := by
  intro φ hφ
  rw [show (∫ x in (Omega : Set _), (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * φ x ∂volume) = 0 by simp]
  exact (integral_nonneg_of_ae (hh_nn.mono fun x hx ↦ mul_nonneg hx (hφ x))).trans (hu φ hφ)

end WeakSupersolution

/-! ### 2. Coordinate `ℓ^∞` Cubes and Essential Infima -/

section CubeEssInf

/-- Open coordinate-aligned `ℓ^∞` cube `K(x₀, r) = {x | ∀ j, |x j - x₀ j| < r}` in `ℝ^N`. -/
@[expose] def anisoOpenCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ j : Fin N, |x j - x₀ j| < r}

/-- Definitional unfolding of `anisoOpenCube`. -/
theorem anisoOpenCube_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    anisoOpenCube x₀ r = {x | ∀ j : Fin N, |x j - x₀ j| < r} := rfl

/-- Membership characterization for `anisoOpenCube`. -/
@[simp]
theorem mem_anisoOpenCube_iff {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} :
    x ∈ anisoOpenCube x₀ r ↔ ∀ j : Fin N, |x j - x₀ j| < r := Iff.rfl

/-- Radius monotonicity for `anisoOpenCube`. -/
theorem anisoOpenCube_mono_radius {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (h : r₁ ≤
    r₂) :
    anisoOpenCube x₀ r₁ ⊆ anisoOpenCube x₀ r₂ := fun _ hx j ↦ (hx j).trans_le h

/-- Euclidean ball `Metric.ball x₀ r` is contained in `anisoOpenCube x₀ r`. -/
theorem ball_subset_anisoOpenCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Metric.ball x₀ r ⊆ anisoOpenCube x₀ r := fun x hx j ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x₀) j).trans_lt hx

/-- `anisoOpenCube x₀ r` is contained in `Metric.ball x₀ (√(N : ℝ) * r)` for `0 < r` and
`[NeZero N]`. -/
theorem anisoOpenCube_subset_ball {N : ℕ} [NeZero N] (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : 0 < r) :
    anisoOpenCube x₀ r ⊆ Metric.ball x₀ (√(N : ℝ) * r) := fun x hx ↦ by
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin N, ‖(x - x₀) j‖ ^ 2 < (√(N : ℝ) * r) ^ 2 := by
    calc ∑ j : Fin N, ‖(x - x₀) j‖ ^ 2
        < ∑ _ : Fin N, r ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          have hj := hx j; have hnn := abs_nonneg (x j - x₀ j); nlinarith
      _ = (N : ℝ) * r ^ 2 := by simp
      _ = (√(N : ℝ) * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc √(∑ j : Fin N, ‖(x - x₀) j‖ ^ 2) < √((√(N : ℝ) * r) ^ 2) :=
        Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
    _ = √(N : ℝ) * r := Real.sqrt_sq (by positivity)

/-- `anisoOpenCube x₀ r` is open in `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_anisoOpenCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    IsOpen (anisoOpenCube x₀ r) := by
  have heq : anisoOpenCube x₀ r =
    ⋂ j : Fin N, {x : EuclideanSpace ℝ (Fin N) | |x j - x₀ j| < r} := by
    ext x; simp [anisoOpenCube]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.sub continuous_const).abs
      continuous_const

/-- `anisoOpenCube x₀ r` is measurable in `EuclideanSpace ℝ (Fin N)`. -/
theorem measurableSet_anisoOpenCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    MeasurableSet (anisoOpenCube x₀ r) := (isOpen_anisoOpenCube x₀ r).measurableSet

/-- Closed coordinate-aligned `ℓ^∞` cube `{x | ∀ j, |x j - x₀ j| ≤ r}` in `ℝ^N`. -/
@[expose] def anisoClosedCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ j : Fin N, |x j - x₀ j| ≤ r}

/-- Definitional unfolding of `anisoClosedCube`. -/
theorem anisoClosedCube_def {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    anisoClosedCube x₀ r = {x | ∀ j : Fin N, |x j - x₀ j| ≤ r} := rfl

/-- Membership characterization for `anisoClosedCube`. -/
@[simp]
theorem mem_anisoClosedCube_iff {N : ℕ} {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} :
    x ∈ anisoClosedCube x₀ r ↔ ∀ j : Fin N, |x j - x₀ j| ≤ r := Iff.rfl

/-- `anisoOpenCube x₀ r` is contained in `anisoClosedCube x₀ r`. -/
theorem anisoOpenCube_subset_anisoClosedCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    anisoOpenCube x₀ r ⊆ anisoClosedCube x₀ r := fun _ hx j ↦ (hx j).le

/-- `anisoClosedCube x₀ r₁` is contained in `anisoOpenCube x₀ r₂` whenever `r₁ < r₂`. -/
theorem anisoClosedCube_subset_anisoOpenCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ}
    (h : r₁ < r₂) :
    anisoClosedCube x₀ r₁ ⊆ anisoOpenCube x₀ r₂ := fun _ hx j ↦ (hx j).trans_lt h

/-- `anisoClosedCube x₀ r` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_anisoClosedCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    IsClosed (anisoClosedCube x₀ r) := by
  have heq : anisoClosedCube x₀ r =
    ⋂ j : Fin N, {x : EuclideanSpace ℝ (Fin N) | |x j - x₀ j| ≤ r} := by
    ext x; simp [anisoClosedCube]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.sub continuous_const).abs
      continuous_const

/-- `anisoClosedCube x₀ r` is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_anisoClosedCube {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    IsCompact (anisoClosedCube x₀ r) := by
  by_cases hN : N = 0
  · subst hN
    exact isCompact_singleton.of_isClosed_subset (isClosed_anisoClosedCube x₀ r)
      fun x _ ↦ Subsingleton.elim x x₀
  · have : NeZero N := ⟨hN⟩
    rcases lt_or_ge r 0 with hr | hr
    · have hemp : anisoClosedCube x₀ r = ∅ := eq_empty_of_forall_notMem fun x hx ↦
        not_le.mpr hr ((abs_nonneg (x ⟨0, NeZero.pos N⟩ - x₀ ⟨0, NeZero.pos N⟩)).trans (hx _))
      rw [hemp]; exact isCompact_empty
    · exact (isCompact_closedBall x₀ (√(N : ℝ) * (r + 1))).of_isClosed_subset
        (isClosed_anisoClosedCube x₀ r)
          ((anisoClosedCube_subset_anisoOpenCube x₀ (by linarith)).trans
          ((anisoOpenCube_subset_ball x₀ (by linarith)).trans Metric.ball_subset_closedBall))

/-- Essential infimum of `u : EuclideanSpace ℝ (Fin N) → EReal` on `anisoOpenCube x₀ r` with
respect to Lebesgue measure. -/
@[expose] def cubeEssInf {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : EReal :=
  sSup {c : EReal | ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)), c ≤ u x}

/-- Definitional unfolding of `cubeEssInf`. -/
theorem cubeEssInf_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    cubeEssInf u x₀ r =
      sSup {c : EReal | ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)), c ≤ u x} := rfl

/-- Characterization of lower bounds on `cubeEssInf u x₀ r`. -/
theorem le_cubeEssInf_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → EReal}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} {c : EReal} :
    c ≤ cubeEssInf u x₀ r ↔ ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)), c ≤ u x := by
  refine ⟨fun hc ↦ ?_, fun h ↦ le_sSup h⟩
  have hnat : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)),
      ((n : ℝ) : EReal) < c → ((n : ℝ) : EReal) ≤ u x := fun n ↦ by
    by_cases hnc : ((n : ℝ) : EReal) < c
    · obtain ⟨d, hd, hnd⟩ := lt_sSup_iff.mp (hnc.trans_le hc)
      exact hd.mono fun _ hy _ ↦ hnd.le.trans hy
    · exact Eventually.of_forall fun _ h ↦ absurd h hnc
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)),
      ((q : ℝ) : EReal) < c → ((q : ℝ) : EReal) ≤ u x := fun q ↦ by
    by_cases hqc : ((q : ℝ) : EReal) < c
    · obtain ⟨d, hd, hqd⟩ := lt_sSup_iff.mp (hqc.trans_le hc)
      exact hd.mono fun _ hy _ ↦ hqd.le.trans hy
    · exact Eventually.of_forall fun _ h ↦ absurd h hqc
  filter_upwards [ae_all_iff.mpr hnat, ae_all_iff.mpr hrat] with x hn hq
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  cases a with
  | bot => exact bot_le
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe s =>
    cases c with
    | bot => exact absurd ha (not_lt_of_ge bot_le)
    | top =>
      obtain ⟨n, hns⟩ := exists_nat_gt s
      exact (EReal.coe_le_coe_iff.mpr hns.le).trans (hn n (EReal.coe_lt_top n))
    | coe c₀ =>
      rcases exists_rat_btwn (EReal.coe_lt_coe_iff.mp ha) with ⟨q, hsq, hqc⟩
      exact (EReal.coe_le_coe_iff.mpr hsq.le).trans (hq q (EReal.coe_lt_coe_iff.mpr hqc))

/-- `cubeEssInf u x₀ r ≤ u x` almost everywhere on `anisoOpenCube x₀ r`. -/
theorem cubeEssInf_ae_le {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    ∀ᵐ x ∂(volume.restrict (anisoOpenCube x₀ r)), cubeEssInf u x₀ r ≤ u x :=
  le_cubeEssInf_iff.mp le_rfl

/-- Subset comparison: `anisoOpenCube x₀ r ⊆ Metric.ball y R` implies
`PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf u y R ≤ cubeEssInf u x₀ r`. -/
theorem ballEssInf_le_cubeEssInf_of_subset {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    {x₀ y : EuclideanSpace ℝ (Fin N)} {r R : ℝ} (hsub : anisoOpenCube x₀ r ⊆ Metric.ball y R) :
    PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf u y R ≤ cubeEssInf u x₀ r :=
  le_cubeEssInf_iff.mpr (ae_mono (Measure.restrict_mono hsub le_rfl)
    (PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf_ae_le u y R))

/-- Subset comparison: `Metric.ball y R ⊆ anisoOpenCube x₀ r` implies
`cubeEssInf u x₀ r ≤ PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf u y R`. -/
theorem cubeEssInf_le_ballEssInf_of_subset {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    {x₀ y : EuclideanSpace ℝ (Fin N)} {r R : ℝ} (hsub : Metric.ball y R ⊆ anisoOpenCube x₀ r) :
    cubeEssInf u x₀ r ≤ PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf u y R :=
  PaperLib.Analysis.NonlinearPotentialPDE.le_ballEssInf_iff.mpr
    (ae_mono (Measure.restrict_mono hsub le_rfl) (cubeEssInf_ae_le u x₀ r))

/-- Radius anti-monotonicity of `cubeEssInf`:
`r₁ ≤ r₂ → cubeEssInf u x₀ r₂ ≤ cubeEssInf u x₀ r₁`. -/
theorem cubeEssInf_mono_radius {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    cubeEssInf u x₀ r₂ ≤ cubeEssInf u x₀ r₁ :=
  le_cubeEssInf_iff.mpr
    (ae_mono (Measure.restrict_mono (anisoOpenCube_mono_radius x₀ h) le_rfl)
      (cubeEssInf_ae_le u x₀ r₂))

end CubeEssInf

/-! ### 3. Upper Truncation Stability and Isotropic Weak Harnack Inequality -/

section IsoWeakHarnack

private lemma smoothTransition_deriv_nonneg (s : ℝ) : 0 ≤ deriv Real.smoothTransition s :=
  Real.smoothTransition.monotone.deriv_nonneg

private lemma memLp_bdd_mul_partialDerivTestFun {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (φ : 𝓓(Omega, ℝ)) (j : Fin N) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Omega : Set _)))
    (hg_le1 : ∀ᵐ x ∂volume.restrict (Omega : Set _), |g x| ≤ 1) :
    MemLp (fun x ↦ g x * partialDerivTestFun φ j x) (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set _)) := by
  have hpj : 1 ≤ p j := (Fact.out (p := ∀ i, 1 ≤ p i)) j
  have _ := aniso_fact_one_le hpj
  have hm : AEStronglyMeasurable (partialDerivTestFun φ j) (volume.restrict (Omega : Set _)) :=
    (Lp.aestronglyMeasurable (W1p0Aniso.partialDerivLp
      (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) φ) j)).congr
      (W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) φ j)
  refine (Lp.memLp (W1p0Aniso.partialDerivLp
    (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) φ) j)).norm.mono'
    (hg_meas.mul hm) ?_
  filter_upwards [W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) φ j, hg_le1] with x hdx hg1
  rw [hdx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hg1 (abs_nonneg _)).trans_eq (one_mul _)

/-- If `u ≥ 0` a.e. is a weak supersolution with zero source and `0 ≤ a ≤ Λ` a.e., then the upper
truncation `min(u, 1)` (`W1pAniso.clamp (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u`) is also a weak
supersolution with zero source. -/
theorem IsAnisoWeakSupersol.clamp_zero_one {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
    (hu : IsAnisoWeakSupersol a 0 u)
    {Λ : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ a x ∧ a x ≤ Λ)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ W1pAniso.value u x) :
    IsAnisoWeakSupersol a 0 (W1pAniso.clamp (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u) := by
  intro φ hφ
  let u₁ : W1pAniso Omega p := W1pAniso.clamp (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u
  rw [show (∫ x in (Omega : Set _), (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * φ x ∂volume) = 0 by simp]
  obtain ⟨C_st, hC_st0, hC_st⟩ := exists_smoothTransition_deriv_bound
  let h_fn : ℕ → ℝ → ℝ := fun m t ↦ Real.smoothTransition ((t - (1 - invAddTwo m)) / invAddTwo m)
  have hh_cd : ∀ m, ContDiff ℝ 1 (h_fn m) := fun m ↦
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const (invAddTwo m))
  have hh_deriv : ∀ m t, deriv (h_fn m) t =
      deriv Real.smoothTransition ((t - (1 - invAddTwo m)) / invAddTwo m) * (invAddTwo m)⁻¹ :=
    fun m t ↦ by
      have hd0 : HasDerivAt (fun s : ℝ ↦ (s - (1 - invAddTwo m)) / invAddTwo m) (invAddTwo m)⁻¹ t :=
        by simpa using ((hasDerivAt_id t).sub_const (1 - invAddTwo m)).div_const (invAddTwo m)
      have hd1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((t - (1 - invAddTwo m)) / invAddTwo m)).hasDerivAt
      exact (by simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hd1.scomp t hd0 :
        HasDerivAt (h_fn m) _ t).deriv
  have hh_lip : ∀ m, ∃ L : ℝ≥0, ∀ t, ‖deriv (h_fn m) t‖₊ ≤ L := fun m ↦ by
    refine ⟨(C_st * (invAddTwo m)⁻¹).toNNReal, fun t ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (mul_nonneg hC_st0 (inv_nonneg.mpr (invAddTwo_pos m).le)),
      hh_deriv, abs_mul, abs_of_pos (inv_pos.mpr (invAddTwo_pos m))]
    exact mul_le_mul_of_nonneg_right (hC_st _) (inv_nonneg.mpr (invAddTwo_pos m).le)
  have hh0 : ∀ m, h_fn m 0 = 0 := fun m ↦
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [invAddTwo_lt_one m]) (invAddTwo_pos m).le)
  let φ_w : W1p0Aniso Omega p := W1p0Aniso.ofTestFunction (Omega := Omega) (p := p) φ
  have hφ_top : MemLp (W1p0Aniso.value φ_w) ∞ (volume.restrict (Omega : Set _)) := by
    obtain ⟨C_φ, hC_φ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (max C_φ 0) ?_
    filter_upwards [W1p0Aniso.value_ofTestFunction_ae (p := p) φ] with x hx
    rw [Real.norm_eq_abs, hx]; exact (hC_φ x).trans (le_max_left _ _)
  have hφ_top' : MemLp (W1pAniso.value φ_w.toW1pAniso) ∞ (volume.restrict (Omega : Set _)) := by
    rwa [← W1p0Aniso.value_def]
  have h1m_le1 : ∀ m x, |1 - h_fn m (W1pAniso.value u x)| ≤ 1 := fun m x ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((W1pAniso.value u x - (1 - invAddTwo m)) / invAddTwo m)]
  have h1m_meas : ∀ m, AEStronglyMeasurable (fun x ↦ 1 - h_fn m (W1pAniso.value u x))
      (volume.restrict (Omega : Set _)) := fun m ↦
    aestronglyMeasurable_const.sub
      ((hh_cd m).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j : Fin N, ∫ x in (Omega : Set _),
      a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
        W1pAniso.partialDerivLp Fact.out u j x *
        ((1 - h_fn m (W1pAniso.value u x)) * partialDerivTestFun φ j x) ∂volume) atTop
      (𝓝 (∑ j : Fin N, ∫ x in (Omega : Set _),
        a x * |W1pAniso.partialDerivLp Fact.out u₁ j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u₁ j x * partialDerivTestFun φ j x ∂volume)) := by
    refine tendsto_finset_sum_atTop Finset.univ fun j _ ↦ ?_
    have hlim_j := tendsto_integral_flux_mul_of_dominated ha_meas ha_bounds u j
      (g := fun x ↦ (if W1pAniso.value u x < 1 then (1 : ℝ) else 0) * partialDerivTestFun φ j x)
      (fun m ↦ memLp_bdd_mul_partialDerivTestFun φ j (h1m_meas m)
        (Eventually.of_forall (h1m_le1 m)))
      ((memLp_bdd_mul_partialDerivTestFun (g := fun _ ↦ 1) φ j aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by norm_num)).norm)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul, Real.norm_eq_abs, one_mul]
        exact (mul_le_mul_of_nonneg_right (h1m_le1 m x) (abs_nonneg _)).trans_eq (one_mul _))
      (Eventually.of_forall fun x ↦ by
        refine Tendsto.mul ?_ tendsto_const_nhds
        by_cases hx1 : W1pAniso.value u x < 1
        · simp only [hx1, ↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [tendsto_invAddTwo.eventually (eventually_lt_nhds (sub_pos.mpr hx1))]
            with m hm
          have h0m : h_fn m (W1pAniso.value u x) = 0 :=
            Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (invAddTwo_pos m).le)
          simp [h0m]
        · simp only [hx1, ↓reduceIte]
          have hge1 : 1 ≤ W1pAniso.value u x := not_lt.mp hx1
          have heq : (fun m ↦ 1 - h_fn m (W1pAniso.value u x)) = fun _ ↦ (0 : ℝ) :=
            funext fun m ↦ by
              have h1m : h_fn m (W1pAniso.value u x) = 1 :=
                Real.smoothTransition.one_of_one_le
                  ((one_le_div (invAddTwo_pos m)).mpr (by linarith))
              simp [h1m]
          rw [heq]; exact tendsto_const_nhds)
    have hcongr : ∫ x in (Omega : Set _), a x * |W1pAniso.partialDerivLp Fact.out u j x| ^
          (p j - 2) * W1pAniso.partialDerivLp Fact.out u j x *
          ((if W1pAniso.value u x < 1 then (1 : ℝ) else 0) * partialDerivTestFun φ j x) ∂volume =
        ∫ x in (Omega : Set _), a x * |W1pAniso.partialDerivLp Fact.out u₁ j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u₁ j x * partialDerivTestFun φ j x ∂volume := by
      refine integral_congr_ae ?_
      have hlev0 := W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u.toW1p1 0
      filter_upwards [hu_nn,
        W1pAniso.partialDerivLp_clamp_ae (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u j,
        hlev0, W1pAniso.coeFn_partialDerivLp_ae Fact.out u j] with x hxnn hcl hlev hcoe
      dsimp only [u₁]; rw [hcl]
      rcases eq_or_lt_of_le hxnn with hx0 | hxpos
      · have hdu0 : W1pAniso.partialDerivLp Fact.out u j x = 0 := by
          rw [hcoe, AnisotropicSobolev.anisoPartialDerivFun_def]; dsimp only
          rw [hlev (by rw [← W1pAniso.value_def, hx0]), PiLp.zero_apply]
        rw [indicator_of_notMem (by simp [← hx0]), hdu0]; simp
      · by_cases hx1 : W1pAniso.value u x < 1
        · rw [indicator_of_mem (s := {y | 0 < W1pAniso.value u y ∧ W1pAniso.value u y < 1})
            ⟨hxpos, hx1⟩]; simp only [hx1, ↓reduceIte, one_mul]
        · rw [indicator_of_notMem (s := {y | 0 < W1pAniso.value u y ∧ W1pAniso.value u y < 1})
            (fun h ↦ hx1 h.2)]; simp only [hx1, ↓reduceIte, zero_mul, mul_zero, abs_zero]
    rwa [hcongr] at hlim_j
  refine ge_of_tendsto' hlim fun m ↦ ?_
  obtain ⟨L_m, hL_m⟩ := hh_lip m
  let v_m : W1pAniso Omega p := W1pAniso.contDiffComp (hh_cd m) hL_m (hh0 m) u
  have hv_le1 : ∀ᵐ x ∂volume.restrict (Omega : Set _), |W1pAniso.value v_m x| ≤ 1 := by
    filter_upwards [W1pAniso.value_contDiffComp_ae (hh_cd m) hL_m (hh0 m) u] with x hx
    rw [hx, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hv_top : MemLp (W1pAniso.value v_m) ∞ (volume.restrict (Omega : Set _)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1
      (hv_le1.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  let ψ_m : W1p0Aniso Omega p :=
    φ_w - ⟨W1pAniso.mulBounded v_m φ_w.toW1pAniso,
      W1pAniso.mulBounded_mem_w1p0AnisoSubmodule hv_top hφ_top' φ_w.mem_w1p0AnisoSubmodule⟩
  have hψ_val : (W1p0Aniso.value ψ_m : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set _)] fun x ↦ (1 - h_fn m (W1pAniso.value u x)) * φ x := by
    filter_upwards [Lp.coeFn_sub (W1p0Aniso.value φ_w)
        (W1p0Aniso.value (⟨W1pAniso.mulBounded v_m φ_w.toW1pAniso, _⟩ : W1p0Aniso Omega p)),
      W1pAniso.value_mulBounded_ae hv_top hφ_top',
      W1pAniso.value_contDiffComp_ae (hh_cd m) hL_m (hh0 m) u,
      W1p0Aniso.value_ofTestFunction_ae (p := p) φ] with x hsub hmul hv hφx
    rw [W1p0Aniso.value_sub, hsub, Pi.sub_apply, W1p0Aniso.value_def, W1p0Aniso.value_def,
      hmul, hv, ← W1p0Aniso.value_def, hφx]; ring
  have hψ_nn : ∀ᵐ x ∂volume.restrict (Omega : Set _), 0 ≤ W1p0Aniso.value ψ_m x :=
    hψ_val.mono fun x hx ↦ hx ▸ mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (hφ x)
  have hψ_top : MemLp (W1p0Aniso.value ψ_m) ∞ (volume.restrict (Omega : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _)
      (eLpNormEssSup (W1p0Aniso.value φ_w) (volume.restrict (Omega : Set _))).toReal ?_
    filter_upwards [hψ_val, W1p0Aniso.value_ofTestFunction_ae (p := p) φ,
      ae_abs_le_eLpNormEssSup_toReal hφ_top] with x hx hφx hess
    rw [hφx, abs_of_nonneg (hφ x)] at hess
    rw [Real.norm_eq_abs, hx, abs_mul, abs_of_nonneg (sub_nonneg.mpr
      (Real.smoothTransition.le_one _)), abs_of_nonneg (hφ x)]
    have hle1 : 1 - h_fn m (W1pAniso.value u x) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg
        ((W1pAniso.value u x - (1 - invAddTwo m)) / invAddTwo m)]
    exact ((mul_le_mul_of_nonneg_right hle1 (hφ x)).trans_eq (one_mul _)).trans hess
  have htest := hu.test_w1p0Aniso ha_meas ha_bounds integrableOn_zero hψ_nn hψ_top
  rw [show (∫ x in (Omega : Set _),
      (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * W1p0Aniso.value ψ_m x ∂volume) = 0 by simp]
    at htest
  refine htest.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have _ := aniso_fact_one_le ((Fact.out (p := ∀ i, 1 ≤ p i)) j)
  refine integral_mono_ae
    (flux_integrable_mul_memLp ha_meas ha_bounds u j (Lp.memLp (W1p0Aniso.partialDerivLp ψ_m j)))
    (flux_integrable_mul_memLp ha_meas ha_bounds u j
      (memLp_bdd_mul_partialDerivTestFun φ j (h1m_meas m)
        (Eventually.of_forall (h1m_le1 m)))) ?_
  filter_upwards [Lp.coeFn_sub (W1p0Aniso.partialDerivLp φ_w j)
      (W1p0Aniso.partialDerivLp (⟨W1pAniso.mulBounded v_m φ_w.toW1pAniso, _⟩ :
        W1p0Aniso Omega p) j),
    W1pAniso.partialDerivLp_mulBounded_ae hv_top hφ_top' j,
    W1pAniso.partialDerivLp_contDiffComp_ae (hh_cd m) hL_m (hh0 m) Fact.out u j,
    W1pAniso.value_contDiffComp_ae (hh_cd m) hL_m (hh0 m) u,
    W1p0Aniso.value_ofTestFunction_ae (p := p) φ,
    W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) φ j,
    ha_bounds] with x hsub hmul hdu hv hφx hdφ ⟨ha0, _⟩
  have hdψ : W1p0Aniso.partialDerivLp ψ_m j x =
      (1 - h_fn m (W1pAniso.value u x)) * partialDerivTestFun φ j x -
        φ x * deriv (h_fn m) (W1pAniso.value u x) * W1pAniso.partialDerivLp Fact.out u j x := by
    rw [W1p0Aniso.partialDerivLp_sub, hsub, Pi.sub_apply, W1p0Aniso.partialDerivLp_def,
      W1p0Aniso.partialDerivLp_def, hmul, hdu, hv, ← W1p0Aniso.value_def,
      ← W1p0Aniso.partialDerivLp_def, hφx, hdφ, partialDerivTestFun_apply]; ring
  rw [hdψ]
  have hd_nn : 0 ≤ deriv (h_fn m) (W1pAniso.value u x) := by
    rw [hh_deriv]
    exact mul_nonneg (smoothTransition_deriv_nonneg _) (inv_nonneg.mpr (invAddTwo_pos m).le)
  have hpos : 0 ≤ a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
      (W1pAniso.partialDerivLp Fact.out u j x * W1pAniso.partialDerivLp Fact.out u j x) *
      φ x * deriv (h_fn m) (W1pAniso.value u x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0
      (Real.rpow_nonneg (abs_nonneg _) _)) (mul_self_nonneg _)) (hφ x)) hd_nn
  linarith [show a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
      W1pAniso.partialDerivLp Fact.out u j x *
      ((1 - h_fn m (W1pAniso.value u x)) * partialDerivTestFun φ j x -
        φ x * deriv (h_fn m) (W1pAniso.value u x) * W1pAniso.partialDerivLp Fact.out u j x) =
    a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
      W1pAniso.partialDerivLp Fact.out u j x *
      ((1 - h_fn m (W1pAniso.value u x)) * partialDerivTestFun φ j x) -
    a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
      (W1pAniso.partialDerivLp Fact.out u j x * W1pAniso.partialDerivLp Fact.out u j x) *
      φ x * deriv (h_fn m) (W1pAniso.value u x) by ring]

private def restrictToSubOpen {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) : W1pAniso U p :=
  have hv : MemLp (W1p.value u.toW1p1 : EuclideanSpace ℝ (Fin N) → ℝ) 1
      (volume.restrict (U : Set _)) :=
    (Lp.memLp (W1p.value u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)
  have hg : MemLp (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) 1
      (volume.restrict (U : Set _)) :=
    (Lp.memLp (W1p.gradient u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)
  let w1 : W1p volume U 1 := W1p.mk (hv.toLp _) (hg.toLp _)
    (((W1p.hasWeakFDerivOn u.toW1p1).mono hU).congr_ae hv.coeFn_toLp.symm |>.congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
  { toW1p1 := w1
    memLp_partialDeriv := fun j ↦
      ((u.memLp_partialDeriv j).mono_measure (Measure.restrict_mono hU le_rfl)).ae_eq (by
        have hg' : (W1p.gradient w1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
            =ᵐ[volume.restrict (U : Set _)]
              (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
          dsimp only [w1]; rw [W1p.gradient_mk]; exact hg.coeFn_toLp
        filter_upwards [hg'] with x hx
        rw [AnisotropicSobolev.anisoPartialDerivFun_def,
          AnisotropicSobolev.anisoPartialDerivFun_def]
        dsimp only; rw [hx]) }

private lemma restrictToSubOpen_value_ae {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) :
    (W1pAniso.value (restrictToSubOpen hU u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set _)] (W1pAniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [W1pAniso.value_def, W1pAniso.value_def]; dsimp only [restrictToSubOpen]; rw [W1p.value_mk]
  exact ((Lp.memLp (W1p.value u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)).coeFn_toLp

private lemma restrictToSubOpen_partialDerivLp_ae {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j)
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hp (restrictToSubOpen hU u) j : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set _)]
        (W1pAniso.partialDerivLp hp u j : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have hg : (W1p.gradient (restrictToSubOpen hU u).toW1p1 :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (U : Set _)]
        (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
    dsimp only [restrictToSubOpen]; rw [W1p.gradient_mk]
    exact ((Lp.memLp (W1p.gradient u.toW1p1)).mono_measure
      (Measure.restrict_mono hU le_rfl)).coeFn_toLp
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae hp (restrictToSubOpen hU u) j,
    ae_mono (Measure.restrict_mono hU le_rfl) (W1pAniso.coeFn_partialDerivLp_ae hp u j),
    hg] with x h1 h2 h3
  rw [h1, h2, AnisotropicSobolev.anisoPartialDerivFun_def,
    AnisotropicSobolev.anisoPartialDerivFun_def]
  dsimp only; rw [h3]

private lemma isAnisoWeakSupersol_restrictToSubOpen {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
    (hu : IsAnisoWeakSupersol a 0 u) :
    IsAnisoWeakSupersol a 0 (restrictToSubOpen hU u) := by
  intro φ hφ
  rw [show (∫ x in (U : Set _), (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * φ x ∂volume) = 0 by simp]
  let ψ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hsup := hu ψ hφ
  rw [show (∫ x in (Omega : Set _), (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * ψ x ∂volume) = 0 by simp]
    at hsup
  refine hsup.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← integral_indicator Omega.isOpen.measurableSet, ← integral_indicator U.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict
    (restrictToSubOpen_partialDerivLp_ae Fact.out hU u j)] with x hx
  by_cases hxU : x ∈ (U : Set _)
  · rw [indicator_of_mem (hU hxU), indicator_of_mem hxU, hx hxU]; rfl
  · rw [indicator_of_notMem hxU]
    by_cases hxOm : x ∈ (Omega : Set _)
    · rw [indicator_of_mem hxOm]
      have hev : (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hxU (φ.tsupport_subset ht)
      rw [partialDerivTestFun_apply,
        show ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 from
          by simp only [gradient, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]]
      simp
    · rw [indicator_of_notMem hxOm]

/-- Negative-power Caccioppoli gradient estimate for `(u + ε)^{-γ - 1} |∂_j u|^{p₀}` on subballs
in the isotropic regime `p_j = p₀ ≥ 2`. -/
theorem IsAnisoWeakSupersol.caccioppoli_negPow_ball {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {p₀ : ℝ} (hp₀2 : 2 ≤ p₀) (hp_iso : ∀ j, p j = p₀)
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso U p}
    (hu : IsAnisoWeakSupersol a 0 u)
    {α Λ M ε γ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) (hε : 0 < ε) (hγ : 0 < γ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set _)))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (U : Set _), α ≤ a x ∧ a x ≤ Λ)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (U : Set _), 0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M)
    (u_cut : W1p0Aniso U p) (η : 𝓓(U, ℝ)) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (huc_nn : ∀ᵐ x ∂volume.restrict (U : Set _), 0 ≤ W1p0Aniso.value u_cut x)
    (hu_eq : ∀ᵐ x ∂volume.restrict (U : Set _),
      η x ≠ 0 → W1p0Aniso.value u_cut x = W1pAniso.value u x ∧
        ∀ j, W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.partialDerivLp Fact.out u j x) :
    let n : ℕ := Nat.ceil p₀
    ∑ j : Fin N, ∫ x in (U : Set _), η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
        |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀ ∂volume ≤
      ((2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ * p₀)) ^ (p₀ - 1) *
        (Λ * (n : ℝ) / p₀) / (α * γ / 2)) *
      ∑ j : Fin N, ∫ x in (U : Set _),
        (W1pAniso.value u x + ε) ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀ ∂volume := by
  intro n
  set ΩU := (U : Set (EuclideanSpace ℝ (Fin N)))
  have hp₀1 : 1 < p₀ := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hΛ : 0 < Λ := hα.trans_le hαΛ
  have hn2 : 2 ≤ n := by exact_mod_cast hp₀2.trans (Nat.le_ceil p₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let η_pow : 𝓓(U, ℝ) :=
    ⟨fun x ↦ η x ^ n, η.contDiff.pow n,
      TauCeti.PDE.hasCompactSupport_pow_of_ne_zero η.hasCompactSupport (by omega),
      (TauCeti.PDE.tsupport_pow_le (by omega)).trans η.tsupport_subset⟩
  have hL_neg : ∀ t : ℝ, ‖deriv (TauCeti.PDE.negPowTest 0 ε γ) t‖₊ ≤
      (⟨γ * ε ^ (-γ - 1), by positivity⟩ : ℝ≥0) := fun t ↦
    NNReal.coe_le_coe.mp (by
      rw [coe_nnNorm, Real.norm_eq_abs]; exact TauCeti.PDE.abs_deriv_negPowTest_le (a := 0) hε hγ t)
  let φ_test : W1p0Aniso U p :=
    W1p0Aniso.compMulBounded (TauCeti.PDE.contDiff_negPowTest (a := 0) hε) hL_neg
      u_cut (W1p0Aniso.ofTestFunction η_pow)
  have hG_bd : ∀ᵐ x ∂volume.restrict ΩU,
      |TauCeti.PDE.negPowTest 0 ε γ (W1p0Aniso.value u_cut x)| ≤ ε ^ (-γ) := by
    filter_upwards [huc_nn] with x huc0
    rw [TauCeti.PDE.negPowTest_eq_of_ge huc0, sub_zero,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)
  have hηp_bd : ∀ᵐ x ∂volume.restrict ΩU,
      |W1p0Aniso.value (W1p0Aniso.ofTestFunction (p := p) η_pow) x| ≤ 1 := by
    filter_upwards [W1p0Aniso.value_ofTestFunction_ae (p := p) η_pow] with x hx
    rw [hx]; change |η x ^ n| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (hη01 x).1 n)]; exact pow_le_one₀ (hη01 x).1 (hη01 x).2
  have hφ_val := W1p0Aniso.value_compMulBounded_ae
    (TauCeti.PDE.contDiff_negPowTest (a := 0) hε) hL_neg hG_bd hηp_bd
  have hφ_nn : ∀ᵐ x ∂volume.restrict ΩU, 0 ≤ W1p0Aniso.value φ_test x := by
    filter_upwards [hφ_val, W1p0Aniso.value_ofTestFunction_ae (p := p) η_pow] with x hv hηx
    rw [hv, hηx]; exact mul_nonneg (TauCeti.PDE.negPowTest_pos hε hγ _).le (pow_nonneg (hη01 x).1 n)
  have hφ_top : MemLp (W1p0Aniso.value φ_test) (∞ : ℝ≥0∞) (volume.restrict ΩU) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (ε ^ (-γ) * 1) ?_
    filter_upwards [hφ_val, hG_bd, hηp_bd] with x hv h1 h2
    rw [Real.norm_eq_abs, hv, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have htest := hu.test_w1p0Aniso ha_meas
    (ha_bounds.mono fun _ h ↦ ⟨hα.le.trans h.1, h.2⟩) integrableOn_zero hφ_nn hφ_top
  rw [show (∫ x in ΩU, (0 : EuclideanSpace ℝ (Fin N) → ℝ) x * W1p0Aniso.value φ_test x ∂volume) = 0
    by simp] at htest
  set c_abs : ℝ := α * γ / (Λ * (n : ℝ) / p₀)
  have hc_abs_pos : 0 < c_abs := by dsimp only [c_abs]; positivity
  set C_y : ℝ := (2 * (p₀ - 1) / c_abs) ^ (p₀ - 1) * (Λ * (n : ℝ) / p₀)
  have hCy_nn : 0 ≤ C_y := by dsimp only [C_y]; positivity
  have hC_eq : C_y = (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ * p₀)) ^ (p₀ - 1) *
      (Λ * (n : ℝ) / p₀) := by
    dsimp only [C_y, c_abs]; congr 2; field_simp [hα.ne', hγ.ne', hΛ.ne', hn_pos.ne', hp₀_pos.ne']
  have hd_ηpow : ∀ j x, partialDerivTestFun η_pow j x =
      (n : ℝ) * η x ^ (n - 1) * partialDerivTestFun η j x := fun j x ↦ by
    rw [partialDerivTestFun_apply, partialDerivTestFun_apply]
    have hd : HasFDerivAt (fun z ↦ η z ^ n)
        (((n : ℝ) * η x ^ (n - 1)) • fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) x) x := by
      simpa [Nat.cast_sub (by omega : 1 ≤ n)] using
        ((η.contDiff.differentiable (by decide) x).hasFDerivAt.pow n)
    have hgr : ∇ (η_pow : EuclideanSpace ℝ (Fin N) → ℝ) x =
        ((n : ℝ) * η x ^ (n - 1)) • ∇ (η : EuclideanSpace ℝ (Fin N) → ℝ) x := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ η z ^ n) x) = _
      rw [hd.fderiv, map_smul]; rfl
    rw [hgr, PiLp.smul_apply, smul_eq_mul]
  have h_all_j : ∀ j : Fin N,
      IntegrableOn (fun x ↦ η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
        |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀) ΩU volume ∧
      IntegrableOn (fun x ↦ (W1pAniso.value u x + ε) ^ (p₀ - 1 - γ) *
        |partialDerivTestFun η j x| ^ p₀) ΩU volume ∧
      α * γ * ∫ x in ΩU, η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
          |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀ ∂volume +
        ∫ x in ΩU, a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
          W1pAniso.partialDerivLp Fact.out u j x *
          W1p0Aniso.partialDerivLp φ_test j x ∂volume ≤
      (α * γ / 2) * ∫ x in ΩU, η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
          |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀ ∂volume +
        C_y * ∫ x in ΩU, (W1pAniso.value u x + ε) ^ (p₀ - 1 - γ) *
          |partialDerivTestFun η j x| ^ p₀ ∂volume := fun j ↦ by
    have _ := aniso_fact_one_le ((Fact.out (p := ∀ i, 1 ≤ p i)) j)
    have hdu_lp : MemLp (W1pAniso.partialDerivLp Fact.out u j) (ENNReal.ofReal p₀)
        (volume.restrict ΩU) := by
      simpa only [hp_iso j] using Lp.memLp (W1pAniso.partialDerivLp Fact.out u j)
    have hdu_int := integrableOn_abs_rpow_of_memLp hp₀_pos hdu_lp
    have hint1 : IntegrableOn (fun x ↦ η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
        |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀) ΩU volume := by
      refine (hdu_int.const_mul (ε ^ (-γ - 1))).mono'
        (((((η.contDiff.continuous.pow n).measurable.aemeasurable.mul
          (((Lp.aestronglyMeasurable (W1pAniso.value u)).aemeasurable.add_const ε).pow_const
            (-γ - 1))).aestronglyMeasurable).mul
          (hdu_lp.aestronglyMeasurable.norm.aemeasurable.pow_const p₀).aestronglyMeasurable)) ?_
      filter_upwards [hu_bounds] with x ⟨hu0, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))]
      have h1 := mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2 : η x ^ n ≤ 1)
        (Real.rpow_le_rpow_of_nonpos hε (y := W1pAniso.value u x + ε) (by linarith)
          (z := -γ - 1) (by linarith))
        (Real.rpow_nonneg (by linarith) _) zero_le_one
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
    have hdη_int : IntegrableOn (fun x ↦ |partialDerivTestFun η j x| ^ p₀) ΩU volume := by
      have hm0 : MemLp (W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) η) j)
          (ENNReal.ofReal p₀) (volume.restrict ΩU) := by
        simpa only [hp_iso j] using
          Lp.memLp (W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) η) j)
      exact integrableOn_abs_rpow_of_memLp hp₀_pos
        (hm0.ae_eq ((W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) η j).trans
          (Eventually.of_forall fun x ↦ (partialDerivTestFun_apply η j x).symm)))
    have hint2 : IntegrableOn (fun x ↦ (W1pAniso.value u x + ε) ^ (p₀ - 1 - γ) *
        |partialDerivTestFun η j x| ^ p₀) ΩU volume := by
      refine (hdη_int.const_mul (max (ε ^ (p₀ - 1 - γ)) ((M + ε) ^ (p₀ - 1 - γ)))).mono'
        (((((Lp.aestronglyMeasurable (W1pAniso.value u)).aemeasurable.add_const ε).pow_const
          (p₀ - 1 - γ)).aestronglyMeasurable).mul hdη_int.aestronglyMeasurable) ?_
      filter_upwards [hu_bounds] with x ⟨hu0, huM⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      rcases le_or_gt 0 (p₀ - 1 - γ) with he | he
      · exact (Real.rpow_le_rpow (by linarith) (by linarith) he).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hε (by linarith) he.le).trans (le_max_left _ _)
    have hint3 := flux_integrable_mul_memLp ha_meas
      (ha_bounds.mono fun _ h ↦ ⟨hα.le.trans h.1, h.2⟩) u j
      (Lp.memLp (W1p0Aniso.partialDerivLp φ_test j))
    refine ⟨hint1, hint2, ?_⟩
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint3, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    refine integral_mono_ae ((hint1.const_mul _).add hint3)
      ((hint1.const_mul _).add (hint2.const_mul _)) ?_
    filter_upwards [ha_bounds, hu_bounds, hu_eq,
      W1p0Aniso.partialDerivLp_compMulBounded_ae
        (TauCeti.PDE.contDiff_negPowTest (a := 0) hε) hL_neg hG_bd hηp_bd j,
      W1p0Aniso.value_ofTestFunction_ae (p := p) η_pow,
      W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) η_pow j]
      with x ⟨haα, haΛ⟩ ⟨hu0, _⟩ heq hdφ hηv hηd
    have hn_ne0 : n ≠ 0 := by omega
    have hn1_ne0 : n - 1 ≠ 0 := by omega
    by_cases hη0 : η x = 0
    · have hd0 : W1p0Aniso.partialDerivLp φ_test j x = 0 := by
        rw [hdφ, hηv, hηd, ← partialDerivTestFun_apply, hd_ηpow]
        change TauCeti.PDE.negPowTest 0 ε γ (W1p0Aniso.value u_cut x) *
            ((n : ℝ) * η x ^ (n - 1) * partialDerivTestFun η j x) +
          deriv (TauCeti.PDE.negPowTest 0 ε γ) (W1p0Aniso.value u_cut x) *
            W1p0Aniso.partialDerivLp u_cut j x * η x ^ n = 0
        rw [hη0, zero_pow hn_ne0, zero_pow hn1_ne0]; simp
      rw [hη0, zero_pow hn_ne0, hd0]; simp only [zero_mul, mul_zero, zero_add]
      exact mul_nonneg hCy_nn (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · obtain ⟨hucv, hucd⟩ := heq hη0
      have hd_eq : W1p0Aniso.partialDerivLp φ_test j x =
          (W1pAniso.value u x + ε) ^ (-γ) * ((n : ℝ) * η x ^ (n - 1) * partialDerivTestFun η j x) -
            γ * (W1pAniso.value u x + ε) ^ (-γ - 1) *
              W1pAniso.partialDerivLp Fact.out u j x * η x ^ n := by
        rw [hdφ, hηv, hηd, ← partialDerivTestFun_apply, hd_ηpow, hucv, hucd j,
          TauCeti.PDE.negPowTest_eq_of_ge hu0, TauCeti.PDE.deriv_negPowTest_eq_of_ge hε hu0,
          sub_zero]
        change (W1pAniso.value u x + ε) ^ (-γ) *
            ((n : ℝ) * η x ^ (n - 1) * partialDerivTestFun η j x) +
          -(γ * (W1pAniso.value u x + ε) ^ (-γ - 1)) *
            W1pAniso.partialDerivLp Fact.out u j x * η x ^ n = _
        ring
      rw [hd_eq, show p j - 2 = p₀ - 2 by rw [hp_iso j]]
      set du := W1pAniso.partialDerivLp Fact.out u j x
      set v := W1pAniso.value u x + ε
      have hv_pos : 0 < v := by dsimp only [v]; linarith
      have hsq_eq : |du| ^ (p₀ - 2) * (du * du) = |du| ^ p₀ := by
        rw [← sq, ← sq_abs]
        rcases eq_or_lt_of_le (abs_nonneg du) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp₀_pos.ne']; simp
        · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      have hflux : a x * |du| ^ (p₀ - 2) * du *
          (v ^ (-γ) * ((n : ℝ) * η x ^ (n - 1) * partialDerivTestFun η j x) -
            γ * v ^ (-γ - 1) * du * η x ^ n) =
          -(a x * |du| ^ p₀ * v ^ (-γ - 1) * η x ^ n * γ) +
            a x * |du| ^ (p₀ - 2) * du * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
              partialDerivTestFun η j x := by
        calc _ = -(a x * (|du| ^ (p₀ - 2) * (du * du)) * v ^ (-γ - 1) * η x ^ n * γ) +
              a x * |du| ^ (p₀ - 2) * du * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
                partialDerivTestFun η j x := by ring
          _ = _ := by rw [hsq_eq]
      rw [hflux]
      have h1_le : α * γ * (η x ^ n * v ^ (-γ - 1) * |du| ^ p₀) ≤
          a x * |du| ^ p₀ * v ^ (-γ - 1) * η x ^ n * γ := by
        have hpos_t : 0 ≤ γ * (η x ^ n * v ^ (-γ - 1) * |du| ^ p₀) :=
          mul_nonneg hγ.le (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
            (Real.rpow_nonneg hv_pos.le _)) (Real.rpow_nonneg (abs_nonneg _) _))
        nlinarith [mul_le_mul_of_nonneg_right haα hpos_t]
      have hη_pow_le := TauCeti.PDE.rpow_nat_pred_le_ceil_div hp₀1 (hη01 x).1 (hη01 x).2
      have h2_le : a x * |du| ^ (p₀ - 2) * du * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
          partialDerivTestFun η j x ≤
          (Λ * (n : ℝ) / p₀) * (p₀ *
            ((v ^ (-(γ + 1) / p₀) * |du| * η x ^ ((n : ℝ) / p₀)) ^ (p₀ - 1) *
              (v ^ ((p₀ - 1 - γ) / p₀) * |partialDerivTestFun η j x|))) := by
        have h_abs : a x * |du| ^ (p₀ - 2) * du * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
            partialDerivTestFun η j x ≤
            Λ * (n : ℝ) * (v ^ (-γ) * |du| ^ (p₀ - 1) * η x ^ (n - 1) *
              |partialDerivTestFun η j x|) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (hα.le.trans haα),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg hv_pos.le _), abs_of_nonneg hn_pos.le,
            abs_of_nonneg (pow_nonneg (hη01 x).1 _)]
          calc a x * |du| ^ (p₀ - 2) * |du| * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
                |partialDerivTestFun η j x|
              ≤ Λ * |du| ^ (p₀ - 1) * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
                  |partialDerivTestFun η j x| := by
                rw [mul_assoc (a x)]
                gcongr
                · exact pow_nonneg (hη01 x).1 _
                · exact rpow_sub_two_mul_self_le p₀ (abs_nonneg du)
            _ = _ := by ring
        have hrpow_id : (v ^ (-(γ + 1) / p₀) * |du| * η x ^ ((n : ℝ) / p₀)) ^ (p₀ - 1) *
            (v ^ ((p₀ - 1 - γ) / p₀) * |partialDerivTestFun η j x|) =
            v ^ (-γ) * |du| ^ (p₀ - 1) * (η x ^ ((n : ℝ) / p₀)) ^ (p₀ - 1) *
              |partialDerivTestFun η j x| := by
          rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _))
              (Real.rpow_nonneg (hη01 x).1 _),
            Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _),
            ← Real.rpow_mul hv_pos.le,
            show v ^ (-γ) = v ^ (-(γ + 1) / p₀ * (p₀ - 1)) * v ^ ((p₀ - 1 - γ) / p₀) by
              rw [← Real.rpow_add hv_pos]; congr 1; field_simp [hp₀_pos.ne']; ring]
          ring
        calc a x * |du| ^ (p₀ - 2) * du * v ^ (-γ) * (n : ℝ) * η x ^ (n - 1) *
              partialDerivTestFun η j x
            ≤ Λ * (n : ℝ) * (v ^ (-γ) * |du| ^ (p₀ - 1) * η x ^ (n - 1) *
                |partialDerivTestFun η j x|) := h_abs
          _ ≤ Λ * (n : ℝ) * (v ^ (-γ) * |du| ^ (p₀ - 1) *
                (η x ^ ((n : ℝ) / p₀)) ^ (p₀ - 1) * |partialDerivTestFun η j x|) := by gcongr
          _ = (Λ * (n : ℝ) / p₀) * (p₀ *
                ((v ^ (-(γ + 1) / p₀) * |du| * η x ^ ((n : ℝ) / p₀)) ^ (p₀ - 1) *
                  (v ^ ((p₀ - 1 - γ) / p₀) * |partialDerivTestFun η j x|))) := by
              rw [hrpow_id]; field_simp [hp₀_pos.ne']
      have hy := TauCeti.PDE.young_p_absorb hp₀1
        (A := v ^ (-(γ + 1) / p₀) * |du| * η x ^ ((n : ℝ) / p₀))
        (B := v ^ ((p₀ - 1 - γ) / p₀) * |partialDerivTestFun η j x|)
        (c := c_abs)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _))
          (Real.rpow_nonneg (hη01 x).1 _))
        (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _)) hc_abs_pos
      have hA_pow : (v ^ (-(γ + 1) / p₀) * |du| * η x ^ ((n : ℝ) / p₀)) ^ p₀ =
          η x ^ n * v ^ (-γ - 1) * |du| ^ p₀ := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _))
            (Real.rpow_nonneg (hη01 x).1 _),
          Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _),
          ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul (hη01 x).1,
          div_mul_cancel₀ _ hp₀_pos.ne', div_mul_cancel₀ _ hp₀_pos.ne', Real.rpow_natCast,
          show -(γ + 1) = -γ - 1 by ring]
        ring
      have hB_pow : (v ^ ((p₀ - 1 - γ) / p₀) * |partialDerivTestFun η j x|) ^ p₀ =
          v ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hv_pos.le _) (abs_nonneg _),
          ← Real.rpow_mul hv_pos.le, div_mul_cancel₀ _ hp₀_pos.ne']
      rw [hA_pow, hB_pow] at hy
      have hy_sc := mul_le_mul_of_nonneg_left hy (show 0 ≤ Λ * (n : ℝ) / p₀ by positivity)
      rw [show (Λ * (n : ℝ) / p₀) * (c_abs / 2 * (η x ^ n * v ^ (-γ - 1) * |du| ^ p₀) +
          (2 * (p₀ - 1) / c_abs) ^ (p₀ - 1) *
            (v ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀)) =
          (α * γ / 2) * (η x ^ n * v ^ (-γ - 1) * |du| ^ p₀) +
            C_y * (v ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀) by
          dsimp only [C_y, c_abs]; field_simp [hα.ne', hγ.ne', hΛ.ne', hn_pos.ne', hp₀_pos.ne']]
        at hy_sc
      linarith
  have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (h_all_j j).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum1
  set S1 := ∑ j : Fin N, ∫ x in ΩU,
    η x ^ n * (W1pAniso.value u x + ε) ^ (-γ - 1) *
      |W1pAniso.partialDerivLp Fact.out u j x| ^ p₀ ∂volume
  set S2 := ∑ j : Fin N, ∫ x in ΩU,
    (W1pAniso.value u x + ε) ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀ ∂volume
  have h1' : (α * γ / 2) * S1 +
      ∑ j : Fin N, ∫ x in ΩU, a x * |W1pAniso.partialDerivLp Fact.out u j x| ^ (p j - 2) *
        W1pAniso.partialDerivLp Fact.out u j x * W1p0Aniso.partialDerivLp φ_test j x ∂volume ≤
      C_y * S2 := by linear_combination hsum1
  have hhalf : (α * γ / 2) * S1 ≤ C_y * S2 := by linarith [htest]
  calc S1 ≤ (C_y * S2) / (α * γ / 2) := (le_div_iff₀' (by positivity)).mpr hhalf
    _ = ((2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ * p₀)) ^ (p₀ - 1) *
          (Λ * (n : ℝ) / p₀) / (α * γ / 2)) * S2 := by rw [hC_eq, mul_div_right_comm]

end IsoWeakHarnack

end AnisotropicSobolev

end
