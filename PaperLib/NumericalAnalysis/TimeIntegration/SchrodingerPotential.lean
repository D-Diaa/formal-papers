module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.Propagator
public import PaperLib.Analysis.PDE.SchrodingerSobolev.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Sobolev Potential Multiplication, Unitary Phase Propagators, and Laplacian Commutators

Develops bounded smooth potentials `HasBoundedDerivs`, unitary potential phase propagators
`exp(-i t V)` on `L²(E, ℂ)`, the distributional Laplacian `laplacianOp : H²(E, ℂ) →L[ℂ] L²(E, ℂ)`,
potential multiplication on `H²(E, ℂ)`, and commutators `[Δ, V]` and `[Δ, [Δ, V]]`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution InnerProductSpace
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Laplacian LineDeriv Gradient
  ComplexInnerProductSpace

namespace SchrodingerSplitting

/-! ### Part 1: Uniformly bounded smooth potentials `HasBoundedDerivs` -/

section HasBoundedDerivsNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `V : E → ℝ` has bounded derivatives up to order `k` with bound `M`. -/
def HasBoundedDerivs (k : ℕ) (V : E → ℝ) (M : ℝ) : Prop :=
  ContDiff ℝ k V ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ M

theorem hasBoundedDerivs_def (k : ℕ) (V : E → ℝ) (M : ℝ) :
    HasBoundedDerivs k V M = (ContDiff ℝ k V ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ M) := by
  rfl

@[simp, grind =]
theorem hasBoundedDerivs_iff {k : ℕ} {V : E → ℝ} {M : ℝ} :
    HasBoundedDerivs k V M ↔ ContDiff ℝ k V ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ M := by
  rfl

theorem HasBoundedDerivs.contDiff {k : ℕ} {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs k V M) :
    ContDiff ℝ k V := hV.1

theorem HasBoundedDerivs.norm_iteratedFDeriv_le {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs k V M) {j : ℕ} (hj : j ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ j V x‖ ≤ M := hV.2 j hj x

theorem HasBoundedDerivs.continuous {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs k V M) : Continuous V := hV.1.continuous

theorem HasBoundedDerivs.abs_apply_le {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs k V M) (x : E) : |V x| ≤ M := by
  simpa [Real.norm_eq_abs] using hV.2 0 (Nat.zero_le k) x

theorem HasBoundedDerivs.nonneg {k : ℕ} {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs k V M) :
    0 ≤ M := (abs_nonneg (V 0)).trans (hV.abs_apply_le 0)

theorem HasBoundedDerivs.mono_order {k₁ k₂ : ℕ} {V : E → ℝ} {M : ℝ}
    (hk : k₁ ≤ k₂) (hV : HasBoundedDerivs k₂ V M) : HasBoundedDerivs k₁ V M :=
  ⟨hV.1.of_le (by exact_mod_cast hk), fun j hj x ↦ hV.2 j (hj.trans hk) x⟩

theorem HasBoundedDerivs.of_le_zero {k : ℕ} {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs k V M) :
    HasBoundedDerivs 0 V M := hV.mono_order (Nat.zero_le k)

theorem HasBoundedDerivs.mono_bound {k : ℕ} {V : E → ℝ} {M₁ M₂ : ℝ}
    (hM : M₁ ≤ M₂) (hV : HasBoundedDerivs k V M₁) : HasBoundedDerivs k V M₂ :=
  ⟨hV.1, fun j hj x ↦ (hV.2 j hj x).trans hM⟩

private theorem HasBoundedDerivs.const_mul {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs k V M) (c : ℝ) : HasBoundedDerivs k (fun x ↦ c * V x) (|c| * M) := by
  refine ⟨contDiff_const.mul hV.1, fun j hj x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ j (c • V) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hV.1.of_le (by exact_mod_cast hj)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hV.2 j hj x) (abs_nonneg c)

/-- Directional differentiation maps `C_b^{k+1}(M)` to `C_b^k(M ‖v‖)`. -/
theorem HasBoundedDerivs.fderiv_apply {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs (k + 1) V M) (v : E) :
    HasBoundedDerivs k (fun x ↦ fderiv ℝ V x v) (M * ‖v‖) := by
  refine ⟨(hV.1.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const, fun j hj x ↦ ?_⟩
  have hmin : minSmoothness ℝ (j + 1) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    simp only [minSmoothness_of_isRCLikeNormedField, Nat.cast_add, Nat.cast_one]
    exact_mod_cast Nat.add_le_add_right hj 1
  exact (hV.1.norm_iteratedFDeriv_fderiv_apply_le hmin v x).trans
    (mul_le_mul_of_nonneg_right (hV.2 (j + 1) (Nat.add_le_add_right hj 1) x) (norm_nonneg v))
end HasBoundedDerivsNormed

section HasBoundedDerivsLaplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian maps `C_b^{k+2}(M)` to `C_b^k((dim E) M)`. -/
theorem HasBoundedDerivs.laplacian {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs (k + 2) V M) :
    HasBoundedDerivs k (Δ V) ((Module.finrank ℝ E : ℝ) * M) := by
  set b := stdOrthonormalBasis ℝ E
  have hsum : Δ V = ∑ i, fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b i) := by
    ext x; rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hV.1.fderiv_right (m := 1) (by norm_cast; omega)).differentiable one_ne_zero x)]; simp
  have hterm (i : Fin (Module.finrank ℝ E)) :
      HasBoundedDerivs k (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b i)) M := by
    simpa [b.norm_eq_one i] using (hV.fderiv_apply (b i)).fderiv_apply (b i)
  refine ⟨hV.1.laplacian (m := k) (by norm_cast), fun j hj x ↦ ?_⟩
  rw [hsum, iteratedFDeriv_sum_apply (f := fun i x ↦ fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b i))
    fun i _ ↦ ((hterm i).1.of_le (by exact_mod_cast hj)).contDiffAt]
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ (hterm i).2 j hj x).trans_eq (by simp)
end HasBoundedDerivsLaplacian

/-! ### Part 2: Bounded potential multiplication and unitary potential propagator on `L²(E, ℂ)` -/

section PotentialPropagator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem HasBoundedDerivs.memLp_ofReal {k : ℕ} {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs k V M) : MemLp (fun x : E ↦ (V x : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp hV.continuous).aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hV.abs_apply_le x)

private def mulBddCLM {g : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ C) : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let hm : MemLp g ∞ (volume : Measure E) :=
    memLp_top_of_bound hg.aestronglyMeasurable C (Eventually.of_forall hb)
  LinearMap.mkContinuous
    { toFun u := (hm.toLp g • u : Lp ℂ 2 (volume : Measure E))
      map_add' u v := Lp.add_smul _ u v
      map_smul' c u := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp g) (c • u),
          Lp.coeFn_smul c (hm.toLp g • u : Lp ℂ 2 (volume : Measure E)),
          Lp.coeFn_smul c u, Lp.coeFn_lpSMul (r := 2) (hm.toLp g) u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply', Pi.smul_apply, h3, h4, smul_eq_mul]
        ring }
    C fun u ↦ (Lp.norm_smul_le _ u).trans <| mul_le_mul_of_nonneg_right (by
      rw [Lp.norm_toLp _ hm, eLpNorm_exponent_top hm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hC
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hb))) (norm_nonneg u)

private theorem coeFn_mulBddCLM {g : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ C) (u : Lp ℂ 2 (volume : Measure E)) :
    (mulBddCLM hC hg hb u : E → ℂ) =ᵐ[volume] fun x ↦ g x * u x := by
  let hm : MemLp g ∞ (volume : Measure E) :=
    memLp_top_of_bound hg.aestronglyMeasurable C (Eventually.of_forall hb)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp g) u, hm.coeFn_toLp] with x h1 h2
  change ((hm.toLp g • u : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x = _
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

private theorem norm_mulBddCLM_apply_le {g : E → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ C) (u : Lp ℂ 2 (volume : Measure E)) : ‖mulBddCLM hC hg hb u‖ ≤ C * ‖u‖ := by
  have hdom : ∀ᵐ x ∂(volume : Measure E),
      ‖(mulBddCLM hC hg hb u : E → ℂ) x‖ ≤ ‖(C • u : Lp ℂ 2 (volume : Measure E)) x‖ := by
    filter_upwards [coeFn_mulBddCLM hC hg hb u, Lp.coeFn_smul C u] with x h1 h2
    rw [h1, h2, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact (Lp.norm_le_norm_of_ae_le hdom).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hC])

/-- Bounded multiplication operator `u ↦ V u` on `L²(E, ℂ)`. -/
def mulPotentialOp {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulBddCLM hV.nonneg (Complex.continuous_ofReal.comp hV.continuous) fun x ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hV.abs_apply_le x

theorem coeFn_mulPotentialOp {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (mulPotentialOp hV u : E → ℂ) =ᵐ[volume] fun x ↦ (V x : ℂ) * u x := coeFn_mulBddCLM _ _ _ u

theorem norm_mulPotentialOp_apply_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (u : Lp ℂ 2 (volume : Measure E)) : ‖mulPotentialOp hV u‖ ≤ M * ‖u‖ :=
  norm_mulBddCLM_apply_le _ _ _ u

theorem norm_mulPotentialOp_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) :
    ‖mulPotentialOp hV‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hV.nonneg (norm_mulPotentialOp_apply_le hV)

theorem inner_mulPotentialOp_right {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (u v : Lp ℂ 2 (volume : Measure E)) :
    ⟪u, mulPotentialOp hV v⟫_ℂ = ⟪mulPotentialOp hV u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPotentialOp hV u, coeFn_mulPotentialOp hV v] with x hu hv
  rw [hu, hv]; simp [Complex.conj_ofReal, mul_assoc, mul_left_comm]

theorem isSelfAdjoint_mulPotentialOp {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) :
    IsSelfAdjoint (mulPotentialOp hV) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u v ↦
    (inner_mulPotentialOp_right hV u v).symm

theorem re_inner_neg_I_mulPotentialOp_eq_zero {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (u : Lp ℂ 2 (volume : Measure E)) :
    RCLike.re ⟪u, (-Complex.I) • mulPotentialOp hV u⟫_ℂ = 0 := by
  have him : (⟪u, mulPotentialOp hV u⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im
      ((inner_conj_symm (mulPotentialOp hV u) u).trans (inner_mulPotentialOp_right hV u u).symm)
    simp only [Complex.conj_im] at h; linarith
  rw [inner_smul_right]; simp [RCLike.re_to_complex, him]

/-- Unitary potential multiplication group `u ↦ exp(-i t V) u` on `L²(E, ℂ)`. -/
def potentialPropagator {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (t : ℝ) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulBddCLM zero_le_one
    (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul (Complex.continuous_ofReal.comp hV.continuous)))
    fun x ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply]
      rw [show -(t : ℂ) * Complex.I * (V x : ℂ) = ((-(t * V x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem coeFn_potentialPropagator {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (t : ℝ)
    (u : Lp ℂ 2 (volume : Measure E)) :
    (potentialPropagator hV t u : E → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp (-(t : ℂ) * Complex.I * (V x : ℂ)) * u x := coeFn_mulBddCLM _ _ _ u

@[simp]
theorem potentialPropagator_zero {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) :
    potentialPropagator hV 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_potentialPropagator hV 0 u] with x hx; simp [hx]

theorem potentialPropagator_add {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (t₁ t₂ : ℝ) :
    potentialPropagator hV (t₁ + t₂) =
      (potentialPropagator hV t₁).comp (potentialPropagator hV t₂) := by
  ext1 u; apply Lp.ext
  filter_upwards [coeFn_potentialPropagator hV (t₁ + t₂) u,
    coeFn_potentialPropagator hV t₁ (potentialPropagator hV t₂ u),
    coeFn_potentialPropagator hV t₂ u] with x h12 h1 h2
  rw [ContinuousLinearMap.comp_apply, h12, h1, h2, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem potentialPropagator_add_apply {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (t₁ t₂ : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    potentialPropagator hV (t₁ + t₂) u =
      potentialPropagator hV t₁ (potentialPropagator hV t₂ u) := by
  rw [potentialPropagator_add, ContinuousLinearMap.comp_apply]

@[simp]
theorem norm_potentialPropagator_apply {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (t : ℝ) (u : Lp ℂ 2 (volume : Measure E)) : ‖potentialPropagator hV t u‖ = ‖u‖ := by
  have hle (s : ℝ) (v : Lp ℂ 2 (volume : Measure E)) : ‖potentialPropagator hV s v‖ ≤ ‖v‖ :=
    (norm_mulBddCLM_apply_le _ _ _ v).trans_eq (one_mul _)
  refine le_antisymm (hle t u) ?_
  have hinv : potentialPropagator hV (-t) (potentialPropagator hV t u) = u := by
    rw [← potentialPropagator_add_apply, neg_add_cancel, potentialPropagator_zero,
      ContinuousLinearMap.id_apply]
  simpa [hinv] using hle (-t) (potentialPropagator hV t u)

private theorem norm_of_hasDerivAt_zero_le_pow {f f' : ℝ → ℂ} {n : ℕ} {C : ℝ}
    (h0 : f 0 = 0) (hf' : Continuous f') (hd : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s, ‖f' s‖ ≤ C * |s| ^ n) (θ : ℝ) : ‖f θ‖ ≤ C * |θ| ^ (n + 1) / (n + 1 : ℝ) := by
  have hnonneg {g g' : ℝ → ℂ} (hg0 : g 0 = 0) (hg' : Continuous g')
      (hgd : ∀ s, HasDerivAt g (g' s) s) (hgb : ∀ s, ‖g' s‖ ≤ C * |s| ^ n) {t : ℝ} (ht : 0 ≤ t) :
      ‖g t‖ ≤ C * t ^ (n + 1) / (n + 1 : ℝ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hgd s) (hg'.intervalIntegrable 0 t)
    rw [hg0, sub_zero] at hftc; rw [← hftc]
    have hp (s : ℝ) : HasDerivAt (fun r : ℝ ↦ C * r ^ (n + 1) / (n + 1 : ℝ)) (C * s ^ n) s := by
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      convert ((hasDerivAt_pow (n + 1) s).const_mul C).div_const (n + 1 : ℝ) using 1
      push_cast; field_simp [hn1]
    have hbd : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioc 0 t → ‖g' s‖ ≤ C * s ^ n :=
      Eventually.of_forall fun s hs ↦ (hgb s).trans_eq (by rw [abs_of_nonneg hs.1.le])
    have hint := intervalIntegral.norm_integral_le_of_norm_le ht hbd
      ((by fun_prop : Continuous fun s : ℝ ↦ C * s ^ n).intervalIntegrable 0 t)
    rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hp s)
      ((by fun_prop : Continuous _).intervalIntegrable 0 t), zero_pow (Nat.succ_ne_zero n),
      mul_zero, zero_div, sub_zero] at hint
  rcases le_total 0 θ with hθ | hθ
  · simpa [abs_of_nonneg hθ] using hnonneg h0 hf' hd hb hθ
  · simpa [abs_of_nonpos hθ] using hnonneg (g := fun r ↦ f (-r)) (g' := fun r ↦ -(f' (-r)))
      (by simpa using h0) (hf'.comp continuous_neg).neg
      (fun s ↦ ((hd (-s)).scomp s (hasDerivAt_id' s).fun_neg).congr_deriv (by simp))
      (fun s ↦ by simpa [abs_neg] using hb (-s)) (neg_nonneg.2 hθ)

private theorem norm_cexp_neg_I_taylor_two_le (θ : ℝ) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I) -
        (1 + (-(θ : ℂ) * Complex.I) + (-((θ : ℂ) ^ 2) / 2))‖ ≤ |θ| ^ 3 / 6 := by
  have hdR (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
  have hdL (s : ℝ) : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * Complex.I) (-Complex.I) s := by
    simpa using (hdR s).neg.mul_const Complex.I
  have h1 (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I) - 1‖ ≤ |r| := by
    simpa using norm_of_hasDerivAt_zero_le_pow (n := 0) (C := 1)
      (f := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I) - 1) (by simp)
      (f' := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I) * (-Complex.I)) (by fun_prop)
      (fun s ↦ (hdL s).cexp.sub_const 1) (fun s ↦ by
        rw [norm_mul, show -(s : ℂ) * Complex.I = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_I, pow_zero, mul_one]) r
  have h2 (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I) - 1 - (-(r : ℂ) * Complex.I)‖ ≤ r ^ 2 / 2 :=
    (norm_of_hasDerivAt_zero_le_pow (n := 1) (C := 1)
      (f := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I) - 1 - (-(s : ℂ) * Complex.I)) (by simp)
      (f' := fun s : ℝ ↦ (-Complex.I) * (Complex.exp (-(s : ℂ) * Complex.I) - 1)) (by fun_prop)
      (fun s ↦ ((hdL s).cexp.sub_const 1).sub (hdL s) |>.congr_deriv (by ring))
      (fun s ↦ by rw [norm_mul, norm_neg, Complex.norm_I, one_mul, pow_one, one_mul]; exact h1 s)
      r).trans_eq (by rw [sq_abs]; norm_num)
  exact (norm_of_hasDerivAt_zero_le_pow (n := 2) (C := 1 / 2)
    (f := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I) -
      (1 + (-(s : ℂ) * Complex.I) + (-((s : ℂ) ^ 2) / 2))) (by simp)
    (f' := fun s : ℝ ↦ (-Complex.I) *
      (Complex.exp (-(s : ℂ) * Complex.I) - 1 - (-(s : ℂ) * Complex.I))) (by fun_prop)
    (fun s ↦ by
      have hq : HasDerivAt (fun r : ℝ ↦ (-((r : ℂ) ^ 2) / 2)) (-(s : ℂ)) s :=
        (((((hdR s).mul (hdR s)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ sq _)).neg.div_const 2)).congr_deriv (by ring)
      exact ((hdL s).cexp.sub (((hasDerivAt_const s (1 : ℂ)).add (hdL s)).add hq)).congr_deriv
        (by ring_nf; simp [Complex.I_sq]))
    (fun s ↦ by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, sq_abs]
      exact (h2 s).trans_eq (by ring)) θ).trans_eq (by ring)

/-- Second-order Taylor remainder bound for `potentialPropagator` in `L²(E, ℂ)`. -/
theorem norm_potentialPropagator_taylor_two_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 0 V M) (h : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    ‖potentialPropagator hV h u -
        (u + (-Complex.I * (h : ℂ)) • mulPotentialOp hV u +
          (-((h : ℂ) ^ 2) / 2) • mulPotentialOp hV (mulPotentialOp hV u))‖ ≤
      (|h| ^ 3 * M ^ 3 / 6) * ‖u‖ := by
  have hC : 0 ≤ |h| ^ 3 * M ^ 3 / 6 := by have := hV.nonneg; positivity
  let T := u + (-Complex.I * (h : ℂ)) • mulPotentialOp hV u +
    (-((h : ℂ) ^ 2) / 2) • mulPotentialOp hV (mulPotentialOp hV u)
  have hdom : ∀ᵐ x ∂(volume : Measure E),
      ‖((potentialPropagator hV h u - T : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x‖ ≤
        ‖((|h| ^ 3 * M ^ 3 / 6) • u : Lp ℂ 2 (volume : Measure E)) x‖ := by
    filter_upwards [Lp.coeFn_sub (potentialPropagator hV h u) T, coeFn_potentialPropagator hV h u,
      Lp.coeFn_add (u + (-Complex.I * (h : ℂ)) • mulPotentialOp hV u) _,
      Lp.coeFn_add u _, Lp.coeFn_smul (-Complex.I * (h : ℂ)) (mulPotentialOp hV u),
      Lp.coeFn_smul (-((h : ℂ) ^ 2) / 2) (mulPotentialOp hV (mulPotentialOp hV u)),
      coeFn_mulPotentialOp hV u, coeFn_mulPotentialOp hV (mulPotentialOp hV u),
      Lp.coeFn_smul (|h| ^ 3 * M ^ 3 / 6) u] with x h1 h2 h3 h4 h5 h6 h7 h8 hsm
    rw [show ((potentialPropagator hV h u - T : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x =
        (Complex.exp (-((h * V x : ℝ) : ℂ) * Complex.I) - (1 + (-((h * V x : ℝ) : ℂ) * Complex.I) +
          (-(((h * V x : ℝ) : ℂ) ^ 2) / 2))) * u x by
      rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, h4, Pi.add_apply, h5, Pi.smul_apply, h6,
        Pi.smul_apply, h8, h7, smul_eq_mul, smul_eq_mul,
        show Complex.exp (-(h : ℂ) * Complex.I * (V x : ℂ)) =
          Complex.exp (-((h * V x : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring]
      push_cast; ring, hsm, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC]
    refine mul_le_mul_of_nonneg_right ((norm_cexp_neg_I_taylor_two_le (h * V x)).trans ?_)
      (norm_nonneg _)
    rw [abs_mul, mul_pow]
    have hVp : |V x| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hV.abs_apply_le x) 3
    gcongr
  exact (Lp.norm_le_norm_of_ae_le hdom).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hC])

/-- Generator identity `(d/dt) (exp(-i t V) u) = -i V (exp(-i t V) u)` in `L²(E, ℂ)`. -/
theorem hasDerivAt_potentialPropagator_apply {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M)
    (t : ℝ) (u : Lp ℂ 2 (volume : Measure E)) :
    HasDerivAt (fun r : ℝ ↦ potentialPropagator hV r u)
      ((-Complex.I) • mulPotentialOp hV (potentialPropagator hV t u)) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  set w := potentialPropagator hV t u; have hM : 0 ≤ M := hV.nonneg
  set K := (M ^ 3 / 6 + M ^ 2 / 2) * ‖u‖ + 1; have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hc hK))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhc : |h| < c / K := lt_of_lt_of_le hh (min_le_right _ _)
  have hrem : ‖potentialPropagator hV (t + h) u - w - h • ((-Complex.I) • mulPotentialOp hV w)‖ ≤
      (|h| * M ^ 3 / 6 + M ^ 2 / 2) * ‖u‖ * |h| ^ 2 := by
    rw [show potentialPropagator hV (t + h) u = potentialPropagator hV h w by
      rw [add_comm, potentialPropagator_add_apply]]
    have hsm : h • ((-Complex.I) • mulPotentialOp hV w) =
        (-Complex.I * (h : ℂ)) • mulPotentialOp hV w := by
      rw [← algebraMap_smul ℂ h, smul_smul, Complex.coe_algebraMap, mul_comm]
    rw [show potentialPropagator hV h w - w - h • ((-Complex.I) • mulPotentialOp hV w) =
      (potentialPropagator hV h w - (w + (-Complex.I * (h : ℂ)) • mulPotentialOp hV w +
        (-((h : ℂ) ^ 2) / 2) • mulPotentialOp hV (mulPotentialOp hV w))) +
      (-((h : ℂ) ^ 2) / 2) • mulPotentialOp hV (mulPotentialOp hV w) by rw [hsm]; abel]
    have hquad : ‖(-((h : ℂ) ^ 2) / 2) • mulPotentialOp hV (mulPotentialOp hV w)‖ ≤
        (M ^ 2 / 2 * ‖u‖) * |h| ^ 2 := by
      rw [norm_smul, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left ((norm_mulPotentialOp_apply_le hV _).trans
        (mul_le_mul_of_nonneg_left (norm_mulPotentialOp_apply_le hV w) hM)) (by positivity))
        |>.trans_eq (by rw [norm_potentialPropagator_apply]; ring)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_potentialPropagator_taylor_two_le hV h w)
      |>.trans_eq (by rw [norm_potentialPropagator_apply])) hquad).trans_eq (by ring))
  have h1 : |h| * M ^ 3 / 6 + M ^ 2 / 2 ≤ M ^ 3 / 6 + M ^ 2 / 2 := by
    nlinarith [pow_nonneg hM 3]
  calc _ ≤ (|h| * M ^ 3 / 6 + M ^ 2 / 2) * ‖u‖ * |h| ^ 2 := hrem
    _ ≤ (K * |h|) * |h| := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h1
        (norm_nonneg u)).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)).trans_eq
        (by ring)
    _ ≤ c * ‖h‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).1 hhc).le (abs_nonneg h)

/-- Identification of `potentialPropagator` with `NormedSpace.exp`. -/
theorem potentialPropagator_eq_exp {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 0 V M) (t : ℝ) :
    potentialPropagator hV t = NormedSpace.exp (t • ((-Complex.I) • mulPotentialOp hV)) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  let A : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (-Complex.I) • mulPotentialOp hV
  let R := (ContinuousLinearMap.restrictScalarsIsometry ℂ
    (Lp ℂ 2 (volume : Measure E)) (Lp ℂ 2 (volume : Measure E)) ℝ ℝ).toContinuousLinearMap
  let g : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun r ↦ R (NormedSpace.exp ((t - r) • A)) (potentialPropagator hV r u)
  have hg_deriv (r : ℝ) : HasDerivAt g 0 r := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) r :=
      ((hasDerivAt_const r t).sub (hasDerivAt_id r)).congr_deriv (by ring)
    have h1 := R.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - r)).scomp r hsub).congr_deriv
        (by rw [neg_one_smul]))
    refine (h1.clm_apply (hasDerivAt_potentialPropagator_apply hV r u)).congr_deriv ?_
    change R (-(NormedSpace.exp ((t - r) • A) * A)) (potentialPropagator hV r u) +
      R (NormedSpace.exp ((t - r) • A)) (A (potentialPropagator hV r u)) = 0
    rw [map_neg, neg_apply]; exact neg_add_cancel _
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r ↦ (hg_deriv r).deriv) t 0
  have ht : g t = potentialPropagator hV t u := by
    change R (NormedSpace.exp ((t - t) • A)) (potentialPropagator hV t u) = _
    rw [sub_self, zero_smul, NormedSpace.exp_zero]; rfl
  have h0 : g 0 = NormedSpace.exp (t • A) u := by
    change R (NormedSpace.exp ((t - 0) • A)) (potentialPropagator hV 0 u) = _
    rw [sub_zero, potentialPropagator_zero, ContinuousLinearMap.id_apply]; rfl
  rwa [ht, h0] at hconst
end PotentialPropagator

/-! ### Part 3: Distributional Laplacian `laplacianOp : H²(E, ℂ) →L[ℂ] L²(E, ℂ)` -/

section LaplacianOp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lp2_eq_of_toDistr_eq {u v : Lp ℂ 2 (volume : Measure E)}
    (h : (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ))) : u = v :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) (by simpa [Lp.toTemperedDistributionCLM_apply] using h)

private theorem sobolevToLp2_toSchwartz (φ : 𝓢(E, ℂ)) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
      (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = φ.toLp 2 := by
  rw [sobolevToLp2_def, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

private def copyCLM {s s' : ℝ} (hs : s = s') : H^{s}(E, ℂ) →L[ℂ] H^{s'}(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun u := u.copy s' hs
      map_add' u v := by apply BesselPotentialSpace.ext; simp [hs]
      map_smul' c u := by apply BesselPotentialSpace.ext; simp [hs] }
    1 fun u ↦ by
      rw [← BesselPotentialSpace.norm_toLp_eq]; change ‖(u.copy s' hs).toLp‖ ≤ 1 * ‖u‖
      rw [BesselPotentialSpace.toLp_copy u hs, BesselPotentialSpace.norm_toLp_eq, one_mul]

private theorem toDistr_copyCLM {s s' : ℝ} (hs : s = s') (u : H^{s}(E, ℂ)) :
    (copyCLM hs u).toDistr = u.toDistr := BesselPotentialSpace.toDistr_copy u hs

private theorem norm_copyCLM {s s' : ℝ} (hs : s = s') (u : H^{s}(E, ℂ)) :
    ‖copyCLM hs u‖ = ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq]; change ‖(u.copy s' hs).toLp‖ = ‖u‖
  rw [BesselPotentialSpace.toLp_copy u hs, BesselPotentialSpace.norm_toLp_eq]

private def toLp0 : H^{0}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv

private theorem toLp0_apply (w : H^{0}(E, ℂ)) : toLp0 w = w.toLp := by
  simp [toLp0]

/-- Distributional Laplacian `Δ : H^{2}(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def laplacianOp : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  toLp0 ∘L laplacianH ℂ 0 ∘L copyCLM (zero_add (2 : ℝ)).symm

theorem laplacianOp_def (u : H^{2}(E, ℂ)) :
    laplacianOp u = (laplacianH ℂ 0 (u.copy (0 + 2) (zero_add (2 : ℝ)).symm)).toLp := by
  simp only [laplacianOp, copyCLM, ContinuousLinearMap.comp_apply, toLp0_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem toDistr_laplacianOp (u : H^{2}(E, ℂ)) :
    ((laplacianOp u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = Δ u.toDistr := by
  have hs : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
  rw [laplacianOp_def, ← (laplacianH ℂ 0 (u.copy (0 + 2) hs)).bessel_toDistr_eq_toLp,
    besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_laplacianH,
    BesselPotentialSpace.toDistr_copy u hs]

theorem norm_laplacianOp_apply_le (u : H^{2}(E, ℂ)) :
    ‖laplacianOp u‖ ≤ 4 * Real.pi ^ 2 * ‖u‖ := by
  have hs : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
  rw [laplacianOp_def, BesselPotentialSpace.norm_toLp_eq]
  exact (norm_laplacianH_apply_le 0 (u.copy (0 + 2) hs)).trans_eq (by
    rw [← BesselPotentialSpace.norm_toLp_eq (u.copy (0 + 2) hs),
      BesselPotentialSpace.toLp_copy u hs, BesselPotentialSpace.norm_toLp_eq])

theorem laplacianOp_toBesselPotentialSpaceCLM (φ : 𝓢(E, ℂ)) :
    laplacianOp (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = (Δ φ).toLp 2 :=
  lp2_eq_of_toDistr_eq <| by
    rw [toDistr_laplacianOp, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.laplacian_toTemperedDistributionCLM_eq,
      Lp.toTemperedDistribution_toLp_eq]

theorem coeFn_laplacianOp_toBesselPotentialSpaceCLM (φ : 𝓢(E, ℂ)) :
    (laplacianOp (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) : E → ℂ) =ᵐ[volume]
      Δ (φ : E → ℂ) := by
  rw [laplacianOp_toBesselPotentialSpaceCLM]
  filter_upwards [(Δ φ).coeFn_toLp 2] with x hx; rw [hx, SchwartzMap.laplacian_apply]

/-- Symmetry of `laplacianOp` on `H²(E, ℂ)` with respect to the `L²(E, ℂ)` inner product. -/
theorem inner_laplacianOp_eq (u v : H^{2}(E, ℂ)) :
    ⟪sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, laplacianOp v⟫_ℂ =
      ⟪laplacianOp u, sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v⟫_ℂ := by
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hdense : DenseRange (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) 2 2) :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM 2 ENNReal.ofNat_ne_top
  refine hdense.induction_on u
    (isClosed_eq ((sobolevToLp2 h02).continuous.inner continuous_const)
      (laplacianOp.continuous.inner continuous_const)) fun φ ↦ hdense.induction_on v
    (isClosed_eq (continuous_const.inner laplacianOp.continuous)
      (continuous_const.inner (sobolevToLp2 h02).continuous)) fun ψ ↦ ?_
  rw [sobolevToLp2_toSchwartz, sobolevToLp2_toSchwartz, laplacianOp_toBesselPotentialSpaceCLM,
    laplacianOp_toBesselPotentialSpaceCLM, L2.inner_def, L2.inner_def]
  set φc : 𝓢(E, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  trans ∫ x : E, φc x • Δ ψ x
  · refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2, (Δ ψ).coeFn_toLp 2] with x h1 h2
    rw [h1, h2]; simp [φc, SchwartzMap.postcompCLM_apply, mul_comm]
  · rw [SchwartzMap.integral_smul_laplacian_right_eq_left φc ψ]
    refine integral_congr_ae ?_
    filter_upwards [(Δ φ).coeFn_toLp 2, ψ.coeFn_toLp 2] with x h1 h2
    rw [h1, h2, TauCeti.laplacian_postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ]
    simp [SchwartzMap.postcompCLM_apply, mul_comm]

theorem re_inner_I_laplacianOp_eq_zero (u : H^{2}(E, ℂ)) :
    RCLike.re ⟪sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u,
      Complex.I • laplacianOp u⟫_ℂ = 0 := by
  have him : (⟪sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u, laplacianOp u⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im
      ((inner_conj_symm (laplacianOp u) (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u)).trans
        (inner_laplacianOp_eq u u).symm)
    simp only [Complex.conj_im] at h; linarith
  rw [inner_smul_right]; simp [RCLike.re_to_complex, him]

/-- Exact Bessel-potential norm identity `‖u‖_{H²} = ‖sobolevToLp2 u - (4π²)⁻¹ Δ u‖_{L²}`. -/
theorem norm_h2_eq_norm_sub_laplacian (u : H^{2}(E, ℂ)) :
    ‖u‖ = ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u -
      (((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) • laplacianOp u)‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq u]; congr 1
  exact lp2_eq_of_toDistr_eq <| by
    rw [← u.bessel_toDistr_eq_toLp, besselPotential_two_eq_sub_laplacian,
      show (((2 * Real.pi) ^ 2)⁻¹ : ℝ) = 1 / (4 * Real.pi ^ 2) by ring,
      Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul,
      toDistr_sobolevToLp2, toDistr_laplacianOp, ← Complex.coe_smul]

theorem schrodingerPropagator_comp_sobolevToLp2 (t : ℝ) (u : H^{2}(E, ℂ)) :
    TauCeti.schrodingerPropagator ℂ t
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) =
      sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (schrodingerPropagatorH ℂ 2 t u) := by
  rw [sobolevToLp2_def, sobolevToLp2_def,
    schrodingerPropagatorH_comp_inclusion, toLp_schrodingerPropagatorH]

/-- Infinitesimal generator identity `(d/dt) (sobolevToLp2 (S(t) u)) = i Δ (S(t) u)`. -/
theorem hasDerivAt_sobolevToLp2_schrodingerPropagatorH (t : ℝ) (u : H^{2}(E, ℂ)) :
    HasDerivAt
      (fun r : ℝ ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (schrodingerPropagatorH ℂ 2 r u))
      (Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 t u)) t := by
  have hs : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
  have hcopy (r : ℝ) :
      schrodingerPropagatorH ℂ (0 + 2) r (u.copy (0 + 2) hs) =
        (schrodingerPropagatorH ℂ 2 r u).copy (0 + 2) hs := by
    apply BesselPotentialSpace.injective_toLp E ℂ (0 + 2) 2
    rw [toLp_schrodingerPropagatorH, BesselPotentialSpace.toLp_copy _ hs,
      BesselPotentialSpace.toLp_copy _ hs, toLp_schrodingerPropagatorH]
  have hgen := ((toLp0 (E := E)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_inclusion_schrodingerPropagatorH 0 t (u.copy (0 + 2) hs))
  refine (hgen.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  · change toLp0 (E := E) (Complex.I • laplacianH ℂ 0 _) = _
    rw [hcopy t, toLp0_apply, BesselPotentialSpace.toLp_smul, laplacianOp_def]
  · change _ = toLp0 (E := E) _; dsimp only; rw [toLp0_apply, sobolevToLp2_def]; congr 1
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion, hcopy r,
      BesselPotentialSpace.toDistr_copy _ hs]

theorem schrodingerPropagator_laplacianOp (t : ℝ) (u : H^{2}(E, ℂ)) :
    TauCeti.schrodingerPropagator ℂ t (laplacianOp u) =
      laplacianOp (schrodingerPropagatorH ℂ 2 t u) := by
  have hd0 := ((TauCeti.schrodingerPropagator (E := E) ℂ t).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt (t - t) (hasDerivAt_sobolevToLp2_schrodingerPropagatorH (t - t) u)
  have hshift : HasDerivAt
      (fun r : ℝ ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
        (schrodingerPropagatorH ℂ 2 r u))
      (TauCeti.schrodingerPropagator (E := E) ℂ t
        (Complex.I • laplacianOp (schrodingerPropagatorH ℂ 2 (t - t) u))) t := by
    refine ((HasDerivAt.scomp (h := fun r : ℝ ↦ r - t) t hd0
      ((hasDerivAt_id' t).sub_const t)).congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [schrodingerPropagator_comp_sobolevToLp2, ← schrodingerPropagatorH_add_apply,
      add_sub_cancel]
  have heq := (hasDerivAt_sobolevToLp2_schrodingerPropagatorH t u).unique hshift
  rw [sub_self, schrodingerPropagatorH_zero, ContinuousLinearMap.id_apply, map_smul] at heq
  exact smul_right_injective _ Complex.I_ne_zero heq.symm
end LaplacianOp

/-! ### Part 4: `H²` potential multiplication and first/second Laplacian commutators -/

section Commutators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_lineDerivH_apply_le (s : ℝ) (v : E) (u : H^{s}(E, ℂ)) :
    ‖lineDerivH ℂ s v u‖ ≤ 2 * Real.pi * ‖v‖ * ‖u‖ := by
  let m : E → ℂ := fun ξ ↦ (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)
  let c : ℂ := 2 * Real.pi * Complex.I
  have hw : m.HasTemperateGrowth := by fun_prop
  have h2 : (c • m).HasTemperateGrowth := by fun_prop
  have hbd (ξ : E) : ‖(c • m) ξ‖ ≤ 2 * Real.pi * ‖v‖ := by
    simp only [c, m, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
    have hnr : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := le_of_sq_le_sq (by
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, one_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; linarith)
      zero_le_one
    calc 2 * Real.pi * (|inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))
        ≤ 2 * Real.pi * ((‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by
          gcongr; exact abs_real_inner_le_norm ξ v
      _ = 2 * Real.pi * ‖v‖ * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ 2 * Real.pi * ‖v‖ * 1 := by gcongr
      _ = 2 * Real.pi * ‖v‖ := mul_one _
  have hmem : MemLp (c • m) ∞ volume :=
    memLp_top_of_bound h2.1.continuous.aestronglyMeasurable (2 * Real.pi * ‖v‖)
      (Eventually.of_forall hbd)
  have heq : (lineDerivH ℂ s v u).toLp =
      Lp.fourierMultiplierCLM ℂ (hmem.toLp _) u.toLp := lp2_eq_of_toDistr_eq <| by
    rw [← (lineDerivH ℂ s v u).bessel_toDistr_eq_toLp, toDistr_lineDerivH,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp h2 hmem,
      ← u.bessel_toDistr_eq_toLp, show s - 1 = -1 + s by ring,
      ← besselPotential_besselPotential_apply, besselPotential_neg_one_lineDerivOp_eq,
      ContinuousLinearMap.map_smul_of_tower, besselPotential,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hw (by fun_prop),
      TemperedDistribution.fourierMultiplierCLM_smul hw, smul_apply,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hw]
    exact congrArg (fun f ↦ c • TemperedDistribution.fourierMultiplierCLM ℂ f u.toDistr)
      (funext fun x ↦ mul_comm _ _)
  rw [← BesselPotentialSpace.norm_toLp_eq, heq, ← BesselPotentialSpace.norm_toLp_eq u]
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Lp.norm_toLp _ hmem, eLpNorm_exponent_top hmem.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbd))

/-- First directional derivative `∂_v : H²(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def lineDeriv1Op (v : E) : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) ∘L lineDerivH ℂ 2 v

@[simp]
theorem toDistr_lineDeriv1Op (v : E) (u : H^{2}(E, ℂ)) :
    ((lineDeriv1Op v u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = ∂_{v} u.toDistr := by
  rw [lineDeriv1Op, ContinuousLinearMap.comp_apply, toDistr_sobolevToLp2,
    toDistr_lineDerivH]

theorem norm_lineDeriv1Op_apply_le (v : E) (u : H^{2}(E, ℂ)) :
    ‖lineDeriv1Op v u‖ ≤ 2 * Real.pi * ‖v‖ * ‖u‖ :=
  (norm_sobolevToLp2_le (by norm_num : (0 : ℝ) ≤ 2 - 1) _).trans
    (norm_lineDerivH_apply_le 2 v u)

/-- Second directional derivative `∂_w ∂_v : H²(E, ℂ) →L[ℂ] L²(E, ℂ)`. -/
def lineDeriv2Op (v w : E) : H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  toLp0 ∘L copyCLM (sub_self (1 : ℝ)) ∘L lineDerivH ℂ 1 w ∘L
    copyCLM (show (2 : ℝ) - 1 = 1 by ring) ∘L lineDerivH ℂ 2 v

private theorem lineDeriv2Op_def (v w : E) (u : H^{2}(E, ℂ)) :
    lineDeriv2Op v w u = (copyCLM (sub_self (1 : ℝ)) (lineDerivH ℂ 1 w
      (copyCLM (show (2 : ℝ) - 1 = 1 by ring) (lineDerivH ℂ 2 v u)))).toLp := by
  simp only [lineDeriv2Op, ContinuousLinearMap.comp_apply, toLp0_apply]

@[simp]
theorem toDistr_lineDeriv2Op (v w : E) (u : H^{2}(E, ℂ)) :
    ((lineDeriv2Op v w u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ∂_{w} (∂_{v} u.toDistr) := by
  rw [lineDeriv2Op_def, ← (copyCLM (sub_self (1 : ℝ)) _).bessel_toDistr_eq_toLp,
    besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_copyCLM, toDistr_lineDerivH,
    toDistr_copyCLM, toDistr_lineDerivH]

theorem norm_lineDeriv2Op_apply_le (v w : E) (u : H^{2}(E, ℂ)) :
    ‖lineDeriv2Op v w u‖ ≤ 4 * Real.pi ^ 2 * ‖v‖ * ‖w‖ * ‖u‖ := by
  rw [lineDeriv2Op_def, BesselPotentialSpace.norm_toLp_eq, norm_copyCLM]
  exact ((norm_lineDerivH_apply_le 1 w _).trans_eq (by rw [norm_copyCLM])).trans
    ((mul_le_mul_of_nonneg_left (norm_lineDerivH_apply_le 2 v u) (by positivity)).trans_eq
      (by ring))

private theorem lineDeriv1Op_toSchwartz (v : E) (φ : 𝓢(E, ℂ)) :
    lineDeriv1Op v (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = (∂_{v} φ).toLp 2 :=
  lp2_eq_of_toDistr_eq <| by
    rw [toDistr_lineDeriv1Op, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
      Lp.toTemperedDistribution_toLp_eq]

private theorem lineDeriv2Op_toSchwartz (v w : E) (φ : 𝓢(E, ℂ)) :
    lineDeriv2Op v w (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) = (∂_{w} (∂_{v} φ)).toLp 2 :=
  lp2_eq_of_toDistr_eq <| by
    rw [toDistr_lineDeriv2Op, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
      Lp.toTemperedDistribution_toLp_eq]

private theorem coeFn_mulPotentialOp_toLp {W : E → ℝ} {MW : ℝ} (hW : HasBoundedDerivs 0 W MW)
    (ξ : 𝓢(E, ℂ)) :
    (mulPotentialOp hW (ξ.toLp 2) : E → ℂ) =ᵐ[volume] fun x ↦ (W x : ℂ) * ξ x := by
  filter_upwards [coeFn_mulPotentialOp hW (ξ.toLp 2), ξ.coeFn_toLp 2] with x h1 h2; rw [h1, h2]

private theorem norm_mul_lineDeriv1_unit_le {W : E → ℝ} {MW : ℝ} (hW : HasBoundedDerivs 1 W MW)
    {v : E} (hv : ‖v‖ = 1) (u : H^{2}(E, ℂ)) :
    ‖mulPotentialOp (hW.fderiv_apply v) (lineDeriv1Op v u)‖ ≤ (2 * Real.pi * MW) * ‖u‖ := by
  have hM := hW.nonneg
  refine (norm_mulPotentialOp_apply_le _ _).trans ?_; rw [hv, mul_one]
  exact (mul_le_mul_of_nonneg_left (by simpa [hv] using norm_lineDeriv1Op_apply_le v u) hM).trans_eq
    (by ring)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    have hfun : (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := rfl
    rw [hfun, (hf a (Finset.mem_cons_self a s)).laplacian_add
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_real_smul_schwartz
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {W : E → ℝ} {MW : ℝ}
    (hW : HasBoundedDerivs 2 W MW) (ξ : 𝓢(E, ℂ)) (x : E) :
    Δ (fun y ↦ W y • ξ y) x =
      W x • Δ ξ x + Δ W x • ξ x +
        (2 : ℂ) * ∑ i, (fderiv ℝ W x (b i) : ℂ) * ∂_{b i} ξ x := by
  rw [hW.contDiff.contDiffAt.laplacian_fun_smul ((ξ.smooth 2).contDiffAt),
    ← SchwartzMap.laplacian_apply ξ x]
  have hg : fderiv ℝ (ξ : E → ℂ) x (∇ W x) = ∑ i, fderiv ℝ W x (b i) • ∂_{b i} ξ x := by
    conv_lhs => rw [← b.sum_repr (∇ W x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, inner_gradient_right, starRingEnd_apply, star_trivial,
      ContinuousLinearMap.map_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hg]; simp only [Complex.real_smul, Finset.mul_sum]; push_cast; ring

/-- First commutator `[Δ, V] : H²(E, ℂ) →L[ℂ] L²(E, ℂ)` for `V ∈ C_b²(E, ℝ)`. -/
def commLaplacianPotential {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M) :
    H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulPotentialOp hV.laplacian (E := E) ∘L sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) +
    (2 : ℂ) • ∑ i : Fin (Module.finrank ℝ E),
      mulPotentialOp ((hV.mono_order (by decide : 1 ≤ 2)).fderiv_apply
        (stdOrthonormalBasis ℝ E i)) ∘L lineDeriv1Op (stdOrthonormalBasis ℝ E i)

theorem coeFn_commLaplacianPotential_toBesselPotentialSpaceCLM {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 2 V M) (φ : 𝓢(E, ℂ)) :
    (commLaplacianPotential hV (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) : E → ℂ) =ᵐ[volume]
      fun x ↦ Δ (fun y ↦ V y • φ y) x - V x • Δ (φ : E → ℂ) x := by
  simp only [commLaplacianPotential, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply, sobolevToLp2_toSchwartz]
  set b := stdOrthonormalBasis ℝ E
  set f : Fin (Module.finrank ℝ E) → Lp ℂ 2 (volume : Measure E) := fun i ↦
    mulPotentialOp ((hV.mono_order (by decide : 1 ≤ 2)).fderiv_apply (b i))
      (lineDeriv1Op (b i) (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ))
  have hterm (i : Fin (Module.finrank ℝ E)) : (f i : E → ℂ) =ᵐ[volume]
      fun x ↦ (fderiv ℝ V x (b i) : ℂ) * ∂_{b i} φ x := by
    dsimp [f]; rw [lineDeriv1Op_toSchwartz]; exact coeFn_mulPotentialOp_toLp _ _
  filter_upwards [Lp.coeFn_add (mulPotentialOp hV.laplacian (φ.toLp 2)) ((2 : ℂ) • ∑ i, f i),
    coeFn_mulPotentialOp_toLp hV.laplacian φ, Lp.coeFn_smul (2 : ℂ) (∑ i, f i),
    Lp.coeFn_fun_finsetSum Finset.univ f, eventually_all.2 hterm] with x hadd hm0 hsm hsum ht
  rw [hadd, Pi.add_apply, hm0, hsm, Pi.smul_apply, hsum,
    laplacian_real_smul_schwartz b hV φ x, SchwartzMap.laplacian_apply]
  simp only [ht, Complex.real_smul, smul_eq_mul]; ring

theorem norm_commLaplacianPotential_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (u : H^{2}(E, ℂ)) :
    ‖commLaplacianPotential hV u‖ ≤
      ((Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi)) * M * ‖u‖ := by
  simp only [commLaplacianPotential, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply]
  have hM : 0 ≤ M := hV.nonneg
  have h0 : ‖mulPotentialOp hV.laplacian (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u)‖ ≤
      (Module.finrank ℝ E : ℝ) * M * ‖u‖ :=
    (norm_mulPotentialOp_apply_le hV.laplacian _).trans <|
      mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ u) (by positivity)
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, Complex.norm_ofNat]
  exact (add_le_add h0 (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ ↦ norm_mul_lineDeriv1_unit_le (hV.mono_order (by decide : 1 ≤ 2))
      ((stdOrthonormalBasis ℝ E).norm_eq_one i) u)) zero_le_two)).trans_eq (by simp; ring)

private theorem integrable_real_smul_schwartz {W : E → ℝ} {MW : ℝ} (hW : HasBoundedDerivs 0 W MW)
    (ξ : 𝓢(E, ℂ)) : Integrable (fun x : E ↦ W x • ξ x) (volume : Measure E) :=
  (ξ.integrable.smul_of_top_right hW.memLp_ofReal).congr
    (Eventually.of_forall fun x ↦ by simp [Complex.real_smul])

private theorem integrable_and_integral_laplacian_smul_schwartz {W : E → ℝ} {MW : ℝ}
    (hW : HasBoundedDerivs 2 W MW) (χ ξ : 𝓢(E, ℂ)) :
    (Integrable (fun x : E ↦ χ x • (W x • ξ x)) (volume : Measure E) ∧
      Integrable (fun x : E ↦ χ x • Δ (fun y ↦ W y • ξ y) x) (volume : Measure E)) ∧
      ∫ x : E, Δ χ x • (W x • ξ x) = ∫ x : E, χ x • Δ (fun y ↦ W y • ξ y) x := by
  set b := stdOrthonormalBasis ℝ E; set g : E → ℂ := fun y ↦ W y • ξ y
  have hg2 : ContDiff ℝ 2 g := hW.contDiff.smul (ξ.smooth 2)
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg2.fderiv_right (m := 1) (by norm_num)
  have hg_int : Integrable g (volume : Measure E) := integrable_real_smul_schwartz hW.of_le_zero ξ
  have hdg_eq (i : Fin (Module.finrank ℝ E)) : (fun x ↦ fderiv ℝ g x (b i)) = fun x ↦
      fderiv ℝ W x (b i) • ξ x + W x • ∂_{b i} ξ x := by
    ext x; rw [fderiv_fun_smul ((hW.1.of_le (by norm_num)).differentiable one_ne_zero x)
      ξ.differentiableAt]; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_comm]
  have hdg_int (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ fderiv ℝ g x (b i)) (volume : Measure E) := by
    rw [hdg_eq i]
    exact (integrable_real_smul_schwartz
      ((hW.mono_order (by decide : 1 ≤ 2)).fderiv_apply (b i)) ξ).add
      (integrable_real_smul_schwartz hW.of_le_zero (∂_{b i} ξ))
  have hddg_int (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) (volume : Measure E) := by
    have hW1 := hW.fderiv_apply (b i)
    have hfun : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i)) = fun x ↦
        (fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i) : ℂ) • ξ x +
        (2 : ℂ) • ((fderiv ℝ W x (b i) : ℂ) • ∂_{b i} ξ x) +
        (W x : ℂ) • ∂_{b i} (∂_{b i} ξ) x := by
      ext x
      have hfd' : fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x = _ :=
        (congrArg (fderiv ℝ · x) (hdg_eq i)).trans
          (((hW1.1.differentiable one_ne_zero x).hasFDerivAt.smul
            ξ.differentiableAt.hasFDerivAt).add
            (((hW.1.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.smul
              (∂_{b i} ξ).differentiableAt.hasFDerivAt)).fderiv
      rw [hfd']; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Complex.real_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]; ring
    rw [hfun]
    exact ((ξ.integrable.smul_of_top_right (hW1.fderiv_apply (b i)).memLp_ofReal).add
      (((∂_{b i} ξ).integrable.smul_of_top_right hW1.memLp_ofReal).smul (2 : ℂ))).add
      ((∂_{b i} (∂_{b i} ξ)).integrable.smul_of_top_right hW.memLp_ofReal)
  have hΔg (x : E) : Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hg1.differentiable one_ne_zero x)
  have hΔg_int : Integrable (Δ g) (volume : Measure E) := by
    rw [show Δ g = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) from funext hΔg]
    exact integrable_finsetSum _ fun i _ ↦ hddg_int i
  refine ⟨⟨hg_int.smul_of_top_right χ.memLp_top, hΔg_int.smul_of_top_right χ.memLp_top⟩, ?_⟩
  have hχ1 : ContDiff ℝ 1 (fderiv ℝ (χ : E → ℂ)) := (χ.smooth 2).fderiv_right (m := 1) (by norm_num)
  have hχ_b (i : Fin (Module.finrank ℝ E)) (y : E) : fderiv ℝ (χ : E → ℂ) y (b i) = ∂_{b i} χ y :=
    (SchwartzMap.lineDerivOp_apply_eq_fderiv (b i) χ y).symm
  have hχ_bb (i : Fin (Module.finrank ℝ E)) (x : E) :
      fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) x (b i) = ∂_{b i} (∂_{b i} χ) x := by
    rw [show (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) = ∂_{b i} χ from funext (hχ_b i)]
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (b i) _ x).symm
  have hintL (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x : E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) x (b i) • g x)
        (volume : Measure E) :=
    (hg_int.smul_of_top_right (∂_{b i} (∂_{b i} χ)).memLp_top).congr
      (Eventually.of_forall fun x ↦ congrArg (· • g x) (hχ_bb i x).symm)
  have hibp (i : Fin (Module.finrank ℝ E)) :
      ∫ x : E, fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) x (b i) • g x =
        ∫ x : E, χ x • fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) := by
    have h2 : Integrable (fun x : E ↦ fderiv ℝ (χ : E → ℂ) x (b i) • fderiv ℝ g x (b i))
        (volume : Measure E) :=
      ((hdg_int i).smul_of_top_right (∂_{b i} χ).memLp_top).congr
        (Eventually.of_forall fun x ↦ congrArg (· • fderiv ℝ g x (b i)) (hχ_b i x).symm)
    have h3 : Integrable (fun x : E ↦ fderiv ℝ (χ : E → ℂ) x (b i) • g x) (volume : Measure E) :=
      (hg_int.smul_of_top_right (∂_{b i} χ).memLp_top).congr
        (Eventually.of_forall fun x ↦ congrArg (· • g x) (hχ_b i x).symm)
    have s1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := fun y : E ↦ fderiv ℝ (χ : E → ℂ) y (b i)) (g := g) (v := b i) (μ := volume)
      (hintL i) h2 h3
      (fun x _ ↦ hχ1.differentiable one_ne_zero x |>.clm_apply (differentiableAt_const _))
      (fun x _ ↦ (hg2.of_le (by norm_num)).differentiable one_ne_zero x)
    have s2 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := (χ : E → ℂ)) (g := fun y ↦ fderiv ℝ g y (b i)) (v := b i) (μ := volume)
      h2 ((hddg_int i).smul_of_top_right χ.memLp_top) ((hdg_int i).smul_of_top_right χ.memLp_top)
      (fun x _ ↦ χ.differentiableAt)
      (fun x _ ↦ hg1.differentiable one_ne_zero x |>.clm_apply (differentiableAt_const _))
    rw [s2, s1, neg_neg]
  have hΔχ (x : E) : Δ χ x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) x (b i) := by
    rw [SchwartzMap.laplacian_apply,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hχ1.differentiable one_ne_zero x)]
  calc ∫ x : E, Δ χ x • g x
      = ∑ i, ∫ x : E, fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℂ) y (b i)) x (b i) • g x := by
        simp_rw [hΔχ, Finset.sum_smul]; exact integral_finsetSum _ fun i _ ↦ hintL i
    _ = ∑ i, ∫ x : E, χ x • fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
        Finset.sum_congr rfl fun i _ ↦ hibp i
    _ = ∫ x : E, χ x • Δ g x := by
        simp_rw [hΔg, Finset.smul_sum]
        exact (integral_finsetSum _ fun i _ ↦ (hddg_int i).smul_of_top_right χ.memLp_top).symm

private theorem laplacian_toDistr_mulPotentialOp_eq {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 2 V M) (u : H^{2}(E, ℂ)) :
    Δ ((mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      ((mulPotentialOp hV.of_le_zero (laplacianOp u) + commLaplacianPotential hV u :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  let L : H^{2}(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) := LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ) ∘L
    Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2 ∘L
    mulPotentialOp hV.of_le_zero ∘L sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2)
  let R : H^{2}(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2 ∘L
    (mulPotentialOp hV.of_le_zero ∘L laplacianOp + commLaplacianPotential hV)
  suffices hLR : L = R by
    simpa only [L, R, ContinuousLinearMap.comp_apply, add_apply,
      TemperedDistribution.laplacianCLM_apply, Lp.toTemperedDistributionCLM_apply] using
      DFunLike.congr_fun hLR u
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_; ext ψ
  simp only [L, R, ContinuousLinearMap.comp_apply, add_apply,
    TemperedDistribution.laplacianCLM_apply, Lp.toTemperedDistributionCLM_apply]
  rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply, sobolevToLp2_toSchwartz]
  trans ∫ x : E, Δ ψ x • (V x • φ x)
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_mulPotentialOp_toLp hV.of_le_zero φ] with x hx
    rw [hx, Complex.real_smul]
  · rw [(integrable_and_integral_laplacian_smul_schwartz hV ψ φ).2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (mulPotentialOp hV.of_le_zero (laplacianOp _))
        (commLaplacianPotential hV _),
      coeFn_mulPotentialOp hV.of_le_zero (laplacianOp _),
      coeFn_laplacianOp_toBesselPotentialSpaceCLM φ,
      coeFn_commLaplacianPotential_toBesselPotentialSpaceCLM hV φ] with x hadd hm hΔ hc
    rw [hadd, Pi.add_apply, hm, hΔ, hc, Complex.real_smul, add_sub_cancel]

/-- Potential multiplication `M_V : H²(E, ℂ) →L[ℂ] H²(E, ℂ)` for `V ∈ C_b²(E, ℝ)`. -/
def mulPotentialH2 {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M) :
    H^{2}(E, ℂ) →L[ℂ] H^{2}(E, ℂ) :=
  ((BesselPotentialSpace.toLpₗᵢ E ℂ 2 2).symm.toContinuousLinearEquiv :
      Lp ℂ 2 (volume : Measure E) →L[ℂ] H^{2}(E, ℂ)) ∘L
    (mulPotentialOp hV.of_le_zero ∘L sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) -
      (((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) •
        (mulPotentialOp hV.of_le_zero ∘L laplacianOp + commLaplacianPotential hV)))

@[simp]
private theorem toDistr_mulPotentialH2 {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (u : H^{2}(E, ℂ)) :
    (mulPotentialH2 hV u).toDistr =
      ((mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  have hb : besselPotential E ℂ 2 (mulPotentialH2 hV u).toDistr =
      besselPotential E ℂ 2
        ((mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) :
          Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [(mulPotentialH2 hV u).bessel_toDistr_eq_toLp]
    change (((BesselPotentialSpace.toLpₗᵢ E ℂ 2 2).symm _).toLp : 𝓢'(E, ℂ)) = _
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
      besselPotential_two_eq_sub_laplacian, laplacian_toDistr_mulPotentialOp_eq hV u,
      show (((2 * Real.pi) ^ 2)⁻¹ : ℝ) = 1 / (4 * Real.pi ^ 2) by ring]
    change ((mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) -
        ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) •
          (mulPotentialOp hV.of_le_zero (laplacianOp u) + commLaplacianPotential hV u) :
        Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = _
    rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul, ← Complex.coe_smul]
  simpa using congrArg (besselPotential E ℂ (-2)) hb

@[simp]
theorem sobolevToLp2_mulPotentialH2 {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (u : H^{2}(E, ℂ)) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (mulPotentialH2 hV u) =
      mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) :=
  lp2_eq_of_toDistr_eq <| by rw [toDistr_sobolevToLp2, toDistr_mulPotentialH2]

theorem commLaplacianPotential_eq_sub {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (u : H^{2}(E, ℂ)) :
    commLaplacianPotential hV u =
      laplacianOp (mulPotentialH2 hV u) - mulPotentialOp hV.of_le_zero (laplacianOp u) :=
  lp2_eq_of_toDistr_eq <| by
    rw [Lp.toTemperedDistribution_sub, toDistr_laplacianOp, toDistr_mulPotentialH2,
      laplacian_toDistr_mulPotentialOp_eq hV u, Lp.toTemperedDistribution_add, add_sub_cancel_left]

theorem norm_mulPotentialH2_apply_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 2 V M)
    (u : H^{2}(E, ℂ)) :
    ‖mulPotentialH2 hV u‖ ≤
      (2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) * M * ‖u‖ := by
  have hM : 0 ≤ M := hV.nonneg; have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [norm_h2_eq_norm_sub_laplacian, sobolevToLp2_mulPotentialH2,
    show laplacianOp (mulPotentialH2 hV u) =
      mulPotentialOp hV.of_le_zero (laplacianOp u) + commLaplacianPotential hV u by
      rw [commLaplacianPotential_eq_sub, add_sub_cancel], smul_add]
  have h1 : ‖mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u)‖ ≤
      M * ‖u‖ := (norm_mulPotentialOp_apply_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ u) hM)
  have h2 : ‖((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) • mulPotentialOp hV.of_le_zero (laplacianOp u)‖ ≤
      M * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_mulPotentialOp_apply_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_laplacianOp_apply_le u) hM)) (by positivity)).trans_eq
      (by field_simp [h4pi.ne'])
  have h3 : ‖((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) • commLaplacianPotential hV u‖ ≤
      ((Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) * M * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_commLaplacianPotential_le hV u) (by positivity)).trans_eq
      (by ring)
  exact ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
    ((add_le_add h1 (add_le_add h2 h3)).trans_eq (by ring))

/-- Distributional Laplacian `Δ : H⁴(E, ℂ) →L[ℂ] H²(E, ℂ)`. -/
def laplacian4To2 : H^{4}(E, ℂ) →L[ℂ] H^{2}(E, ℂ) :=
  laplacianH ℂ 2 ∘L copyCLM (show (4 : ℝ) = 2 + 2 by norm_num)

@[simp]
theorem toDistr_laplacian4To2 (u : H^{4}(E, ℂ)) : (laplacian4To2 u).toDistr = Δ u.toDistr := by
  change (laplacianH ℂ 2 (copyCLM (show (4 : ℝ) = 2 + 2 by norm_num) u)).toDistr = _
  rw [toDistr_laplacianH, toDistr_copyCLM]

@[simp]
theorem sobolevToLp2_laplacian4To2 (u : H^{4}(E, ℂ)) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (laplacian4To2 u) =
      laplacianOp (BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) u) :=
  lp2_eq_of_toDistr_eq <| by simp [toDistr_sobolevToLp2, toDistr_laplacianOp]

theorem norm_laplacian4To2_apply_le (u : H^{4}(E, ℂ)) :
    ‖laplacian4To2 u‖ ≤ 4 * Real.pi ^ 2 * ‖u‖ :=
  (norm_laplacianH_apply_le 2 (copyCLM _ u)).trans_eq (by rw [norm_copyCLM])

/-- Lift of the first commutator `[Δ, V]` to `H⁴(E, ℂ) →L[ℂ] H²(E, ℂ)` for `V ∈ C_b⁴(E, ℝ)`. -/
def commLaplacianPotentialH2 {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 4 V M) :
    H^{4}(E, ℂ) →L[ℂ] H^{2}(E, ℂ) :=
  mulPotentialH2 hV.laplacian ∘L BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) +
    (2 : ℂ) • ∑ i : Fin (Module.finrank ℝ E),
      mulPotentialH2 ((hV.mono_order (by decide : 3 ≤ 4)).fderiv_apply
        (stdOrthonormalBasis ℝ E i)) ∘L
        BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4 - 1) ∘L
        lineDerivH ℂ 4 (stdOrthonormalBasis ℝ E i)

@[simp]
theorem sobolevToLp2_commLaplacianPotentialH2 {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (u : H^{4}(E, ℂ)) :
    sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (commLaplacianPotentialH2 hV u) =
      commLaplacianPotential (hV.mono_order (by decide : 2 ≤ 4))
        (BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) u) := by
  have hmul_ext {W : E → ℝ} {M₁ M₂ : ℝ} (h1 : HasBoundedDerivs 0 W M₁)
      (h2 : HasBoundedDerivs 0 W M₂) (f : Lp ℂ 2 (volume : Measure E)) :
      mulPotentialOp h1 f = mulPotentialOp h2 f := by
    apply Lp.ext
    filter_upwards [coeFn_mulPotentialOp h1 f, coeFn_mulPotentialOp h2 f] with x hx1 hx2
    rw [hx1, hx2]
  simp only [commLaplacianPotentialH2, commLaplacianPotential, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sum_apply, map_add, map_smul, map_sum,
    sobolevToLp2_mulPotentialH2]
  refine congrArg₂ (· + ·) (hmul_ext _ _ _) (congrArg ((2 : ℂ) • ·) (Finset.sum_congr rfl ?_))
  intro i _
  exact congrArg _ (lp2_eq_of_toDistr_eq <| by simp [toDistr_sobolevToLp2])

theorem norm_commLaplacianPotentialH2_le {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 4 V M)
    (u : H^{4}(E, ℂ)) :
    ‖commLaplacianPotentialH2 hV u‖ ≤
      ((2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)) *
        ((Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi))) * M * ‖u‖ := by
  simp only [commLaplacianPotentialH2, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply]
  set C₂ : ℝ := 2 + (Module.finrank ℝ E : ℝ) * (1 + 4 * Real.pi) / (4 * Real.pi ^ 2)
  have hC₂ : 0 ≤ C₂ := by positivity
  have hM : 0 ≤ M := hV.nonneg
  have h0 : ‖mulPotentialH2 hV.laplacian
      (BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) u)‖ ≤
      C₂ * ((Module.finrank ℝ E : ℝ) * M) * ‖u‖ :=
    (norm_mulPotentialH2_apply_le hV.laplacian _).trans <|
      mul_le_mul_of_nonneg_left (BesselPotentialSpace.norm_inclusion_apply_le _ u) (by positivity)
  have hi (i : Fin (Module.finrank ℝ E)) :
      ‖mulPotentialH2 ((hV.mono_order (by decide : 3 ≤ 4)).fderiv_apply
          (stdOrthonormalBasis ℝ E i))
        (BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4 - 1)
          (lineDerivH ℂ 4 (stdOrthonormalBasis ℝ E i) u))‖ ≤
        C₂ * M * (2 * Real.pi * ‖u‖) := by
    have hb1 : ‖stdOrthonormalBasis ℝ E i‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
    refine (norm_mulPotentialH2_apply_le _ _).trans ?_; rw [hb1, mul_one]
    exact (mul_le_mul_of_nonneg_left ((BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
      (by simpa [hb1] using norm_lineDerivH_apply_le 4 (stdOrthonormalBasis ℝ E i) u))
      (by positivity)).trans_eq (by ring)
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, Complex.norm_ofNat]
  exact (add_le_add h0 (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hi i)) zero_le_two)).trans_eq
    (by simp [C₂]; ring)

/-- Second commutator `[Δ, [Δ, V]] : H²(E, ℂ) →L[ℂ] L²(E, ℂ)` for `V ∈ C_b⁴(E, ℝ)`. -/
def doubleCommLaplacianPotential {V : E → ℝ} {M : ℝ} (hV : HasBoundedDerivs 4 V M) :
    H^{2}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  mulPotentialOp hV.laplacian.laplacian ∘L sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) +
    (4 : ℂ) • ∑ i : Fin (Module.finrank ℝ E),
      mulPotentialOp ((hV.laplacian.mono_order (by decide : 1 ≤ 2)).fderiv_apply
        (stdOrthonormalBasis ℝ E i)) ∘L lineDeriv1Op (stdOrthonormalBasis ℝ E i) +
    (4 : ℂ) • ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      mulPotentialOp (((hV.mono_order (by decide : 2 ≤ 4)).fderiv_apply
        (stdOrthonormalBasis ℝ E i)).fderiv_apply (stdOrthonormalBasis ℝ E j)) ∘L
        lineDeriv2Op (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)

theorem norm_doubleCommLaplacianPotential_le {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (u : H^{2}(E, ℂ)) :
    ‖doubleCommLaplacianPotential hV u‖ ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * (1 + 8 * Real.pi + 16 * Real.pi ^ 2)) * M * ‖u‖ := by
  simp only [doubleCommLaplacianPotential, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply]
  set b := stdOrthonormalBasis ℝ E; set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hM : 0 ≤ M := hV.nonneg
  have h0 : ‖mulPotentialOp hV.laplacian.laplacian
      (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u)‖ ≤ (d * (d * M)) * ‖u‖ :=
    (norm_mulPotentialOp_apply_le _ _).trans <|
      mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ u) (by positivity)
  have h2 (i j : Fin (Module.finrank ℝ E)) :
      ‖mulPotentialOp (((hV.mono_order (by decide : 2 ≤ 4)).fderiv_apply (b i)).fderiv_apply (b j))
        (lineDeriv2Op (b i) (b j) u)‖ ≤ (4 * Real.pi ^ 2 * M) * ‖u‖ := by
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i; have hbj : ‖b j‖ = 1 := b.norm_eq_one j
    refine (norm_mulPotentialOp_apply_le _ _).trans ?_; rw [hbi, hbj, mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_left
      (by simpa [hbi, hbj] using norm_lineDeriv2Op_apply_le (b i) (b j) u) hM).trans_eq (by ring)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_ofNat]
  exact (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ norm_mul_lineDeriv1_unit_le
      (hV.laplacian.mono_order (by decide : 1 ≤ 2)) (b.norm_eq_one i) u)) (by positivity)))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h2 i j))) (by positivity))).trans_eq
    (by simp [d]; ring)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem comm1_expand_schwartz
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 2 V M) (φ : 𝓢(E, ℂ)) :
    (fun y : E ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) =
      fun y ↦ Δ V y • φ y + ∑ i, (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y := by
  ext y; rw [laplacian_real_smul_schwartz b hV φ y, SchwartzMap.laplacian_apply]
  simp only [Complex.real_smul, Finset.mul_sum]; push_cast
  have hs : ∑ i, (2 : ℂ) * ((fderiv ℝ V y (b i) : ℂ) * ∂_{b i} φ y) =
      ∑ i, (2 : ℂ) * (fderiv ℝ V y (b i) : ℂ) * ∂_{b i} φ y :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_comm1_expand_schwartz
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (φ : 𝓢(E, ℂ)) (x : E) :
    Δ (fun y ↦ Δ V y • φ y + ∑ i, (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) x =
      Δ (fun y ↦ Δ V y • φ y) x +
        ∑ i, Δ (fun y ↦ (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) x := by
  have hcd0 : ContDiffAt ℝ 2 (fun y : E ↦ Δ V y • φ y) x :=
    hV.laplacian.contDiff.contDiffAt.smul ((φ.smooth 2).contDiffAt)
  have hcdi (i : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ 2 (fun y : E ↦ (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) x :=
    (((hV.mono_order (by decide : 3 ≤ 4)).fderiv_apply (b i)).const_mul 2).contDiff.contDiffAt.smul
      (((∂_{b i} φ).smooth 2).contDiffAt)
  have hsum : (fun y ↦ Δ V y • φ y + ∑ i, (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) =
      (fun y ↦ Δ V y • φ y) + fun y ↦ ∑ i, (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y := rfl
  rw [hsum, hcd0.laplacian_add (ContDiffAt.sum fun i _ ↦ hcdi i),
    laplacian_finset_sum Finset.univ fun i _ ↦ hcdi i]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem pointwise_doubleComm_schwartz {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (φ : 𝓢(E, ℂ)) (x : E) :
    Δ (fun y ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) x -
        (Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x) =
      (Δ (Δ V) x : ℂ) * φ x +
        (4 : ℂ) * ∑ i, (fderiv ℝ (Δ V) x (stdOrthonormalBasis ℝ E i) : ℂ) *
          ∂_{stdOrthonormalBasis ℝ E i} φ x +
        (4 : ℂ) * ∑ i, ∑ j,
          (fderiv ℝ (fun y ↦ fderiv ℝ V y (stdOrthonormalBasis ℝ E i)) x
            (stdOrthonormalBasis ℝ E j) : ℂ) *
            ∂_{stdOrthonormalBasis ℝ E j} (∂_{stdOrthonormalBasis ℝ E i} φ) x := by
  set b := stdOrthonormalBasis ℝ E
  have hV2 := hV.mono_order (by decide : 2 ≤ 4)
  have hV3 := hV.mono_order (by decide : 3 ≤ 4)
  have hΔφ_coe : Δ (φ : E → ℂ) = (Δ φ : 𝓢(E, ℂ)) :=
    funext fun y ↦ (SchwartzMap.laplacian_apply φ y).symm
  have hcomm2 : Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x =
      Δ V x • Δ φ x + (2 : ℂ) * ∑ i, (fderiv ℝ V x (b i) : ℂ) * ∂_{b i} (Δ φ) x := by
    rw [hΔφ_coe, laplacian_real_smul_schwartz b hV2 (Δ φ) x, SchwartzMap.laplacian_apply]; ring
  rw [comm1_expand_schwartz b hV2 φ, hcomm2, laplacian_comm1_expand_schwartz b hV φ x,
    laplacian_real_smul_schwartz b hV.laplacian φ x]
  have hterm_Δ (i : Fin (Module.finrank ℝ E)) :
      Δ (fun y ↦ (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) x =
        (2 : ℂ) * ((fderiv ℝ V x (b i) : ℂ) * ∂_{b i} (Δ φ) x) +
        (4 : ℂ) * ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) *
          ∂_{b j} (∂_{b i} φ) x +
        (2 : ℂ) * ((Δ (fun y ↦ fderiv ℝ V y (b i)) x : ℂ) * ∂_{b i} φ x) := by
    rw [laplacian_real_smul_schwartz b ((hV3.fderiv_apply (b i)).const_mul 2) (∂_{b i} φ) x]
    have hcomm_Δ : Δ (∂_{b i} φ) = ∂_{b i} (Δ φ) := by
      rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b, LineDeriv.lineDerivOp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SchwartzMap.lineDerivOp_comm φ (b j) (b i),
        SchwartzMap.lineDerivOp_comm (∂_{b j} φ) (b j) (b i)]
    have hΔ2 : Δ (fun y ↦ 2 * fderiv ℝ V y (b i)) x = 2 * Δ (fun y ↦ fderiv ℝ V y (b i)) x :=
      InnerProductSpace.laplacian_smul (2 : ℝ) (hV3.fderiv_apply (b i)).contDiff.contDiffAt
    have hfd2 (j : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (fun y ↦ 2 * fderiv ℝ V y (b i)) x (b j) =
        2 * fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) := by
      rw [fderiv_const_mul ((hV3.fderiv_apply (b i)).1.differentiable (by norm_num) x)]; rfl
    rw [hcomm_Δ, hΔ2]; simp_rw [hfd2]
    simp only [Complex.real_smul, Finset.mul_sum]; push_cast
    have hs : ∑ j, (2 : ℂ) * (2 * (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) *
        ∂_{b j} (∂_{b i} φ) x) =
        ∑ j, (4 : ℂ) * ((fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) *
          ∂_{b j} (∂_{b i} φ) x) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  have hclairaut (i : Fin (Module.finrank ℝ E)) :
      Δ (fun y ↦ fderiv ℝ V y (b i)) x = fderiv ℝ (Δ V) x (b i) := by
    have hsymm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (u v y : E) :
        fderiv ℝ (fun z ↦ fderiv ℝ f z u) y v = fderiv ℝ (fun z ↦ fderiv ℝ f z v) y u := by
      have hf1 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
      rw [fderiv_clm_apply hf1 (differentiableAt_const u),
        fderiv_clm_apply hf1 (differentiableAt_const v)]
      simpa using (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) |>.eq u v |>.symm
    have hsumV : Δ V = fun y ↦ ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ V z (b j)) y (b j) := by
      ext y; exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hV3.1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        (((hV3.fderiv_apply (b i)).1.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero x),
      hsumV, fderiv_fun_sum fun j _ ↦
        ((hV3.fderiv_apply (b j)).fderiv_apply (b j)).1.differentiable one_ne_zero x, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hsymm hV2.1 (b i) (b j)]
    exact (hsymm (hV3.fderiv_apply (b j)).1 (b j) (b i) x).symm
  have hsum_Δ : ∑ i, Δ (fun y ↦ (2 * fderiv ℝ V y (b i)) • ∂_{b i} φ y) x =
      (2 : ℂ) * ∑ i, (fderiv ℝ V x (b i) : ℂ) * ∂_{b i} (Δ φ) x +
      (4 : ℂ) * ∑ i, ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) *
        ∂_{b j} (∂_{b i} φ) x +
      (2 : ℂ) * ∑ i, (fderiv ℝ (Δ V) x (b i) : ℂ) * ∂_{b i} φ x := by
    simp_rw [hterm_Δ, hclairaut, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_Δ]; simp only [Complex.real_smul]; ring

theorem coeFn_doubleCommLaplacianPotential_toBesselPotentialSpaceCLM {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (φ : 𝓢(E, ℂ)) :
    (doubleCommLaplacianPotential hV (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) : E → ℂ)
      =ᵐ[volume]
      fun x ↦ Δ (fun y ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) x -
        (Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x) := by
  simp only [doubleCommLaplacianPotential, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sum_apply, sobolevToLp2_toSchwartz]
  set b := stdOrthonormalBasis ℝ E; set u2 := SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ
  set f1 : Fin (Module.finrank ℝ E) → Lp ℂ 2 (volume : Measure E) := fun i ↦
    mulPotentialOp ((hV.laplacian.mono_order (by decide : 1 ≤ 2)).fderiv_apply (b i))
      (lineDeriv1Op (b i) u2)
  set f2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℂ 2 (volume : Measure E) :=
    fun i j ↦ mulPotentialOp
      (((hV.mono_order (by decide : 2 ≤ 4)).fderiv_apply (b i)).fderiv_apply (b j))
      (lineDeriv2Op (b i) (b j) u2)
  have ht1 (i : Fin (Module.finrank ℝ E)) : (f1 i : E → ℂ) =ᵐ[volume]
      fun x ↦ (fderiv ℝ (Δ V) x (b i) : ℂ) * ∂_{b i} φ x := by
    dsimp [f1]; rw [lineDeriv1Op_toSchwartz]; exact coeFn_mulPotentialOp_toLp _ _
  have hinner (i : Fin (Module.finrank ℝ E)) : ((∑ j, f2 i j : Lp ℂ 2 (volume : Measure E)) :
      E → ℂ) =ᵐ[volume] fun x ↦ ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) *
        ∂_{b j} (∂_{b i} φ) x := by
    have ht2 (j : Fin (Module.finrank ℝ E)) : (f2 i j : E → ℂ) =ᵐ[volume]
        fun x ↦ (fderiv ℝ (fun y ↦ fderiv ℝ V y (b i)) x (b j) : ℂ) * ∂_{b j} (∂_{b i} φ) x := by
      dsimp [f2]; rw [lineDeriv2Op_toSchwartz]; exact coeFn_mulPotentialOp_toLp _ _
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (f2 i), eventually_all.2 ht2] with x hs ht
    rw [hs]; simp [ht]
  filter_upwards [Lp.coeFn_add _ ((4 : ℂ) • ∑ i, ∑ j, f2 i j),
    Lp.coeFn_add (mulPotentialOp hV.laplacian.laplacian (φ.toLp 2)) ((4 : ℂ) • ∑ i, f1 i),
    coeFn_mulPotentialOp_toLp hV.laplacian.laplacian φ,
    Lp.coeFn_smul (4 : ℂ) (∑ i, f1 i), Lp.coeFn_smul (4 : ℂ) (∑ i, ∑ j, f2 i j),
    Lp.coeFn_fun_finsetSum Finset.univ f1, eventually_all.2 ht1,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ ∑ j, f2 i j), eventually_all.2 hinner]
    with x ha1 ha2 hm0 hsm1 hsm2 hs1 ht1x hs2 ht2x
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hm0, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply,
    hs1, hs2, pointwise_doubleComm_schwartz hV φ x]
  simp only [ht1x, ht2x, smul_eq_mul, b]

/-- Exact operator-algebraic double-commutator identity on `H⁴(E, ℂ)`. -/
theorem laplacianOp_commLaplacianPotentialH2_sub_eq {V : E → ℝ} {M : ℝ}
    (hV : HasBoundedDerivs 4 V M) (u : H^{4}(E, ℂ)) :
    laplacianOp (commLaplacianPotentialH2 hV u) -
        commLaplacianPotential (hV.mono_order (by decide : 2 ≤ 4)) (laplacian4To2 u) =
      doubleCommLaplacianPotential hV
        (BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4) u) := by
  have hV2 := hV.mono_order (by decide : 2 ≤ 4)
  let L : H^{4}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    laplacianOp ∘L commLaplacianPotentialH2 hV - commLaplacianPotential hV2 ∘L laplacian4To2
  let R : H^{4}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    doubleCommLaplacianPotential hV ∘L BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 4)
  suffices hLR : L = R from DFunLike.congr_fun hLR u
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
  simp only [L, R, sub_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  have hlap4 : laplacian4To2 (SchwartzMap.toBesselPotentialSpaceCLM 4 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Δ φ) := by apply BesselPotentialSpace.ext; simp
  rw [hlap4]; refine lp2_eq_of_toDistr_eq ?_; ext ψ
  rw [Lp.toTemperedDistribution_sub, sub_apply, toDistr_laplacianOp,
    TemperedDistribution.laplacian_apply_apply,
    ← toDistr_sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (commLaplacianPotentialH2 hV _),
    sobolevToLp2_commLaplacianPotentialH2, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  set b := stdOrthonormalBasis ℝ E
  have h2dV (i : Fin (Module.finrank ℝ E)) :=
    ((hV.mono_order (by decide : 3 ≤ 4)).fderiv_apply (b i)).const_mul 2
  have hΔφ : ((Δ φ : 𝓢(E, ℂ)) : E → ℂ) = Δ (φ : E → ℂ) := funext (SchwartzMap.laplacian_apply φ)
  have h1 : ∫ x : E, Δ ψ x • (commLaplacianPotential hV2
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) : E → ℂ) x =
      ∫ x : E, ψ x • Δ (fun y ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) x := by
    rw [integral_congr_ae (by
        filter_upwards [coeFn_commLaplacianPotential_toBesselPotentialSpaceCLM hV2 φ] with x hx
        rw [hx]), comm1_expand_schwartz b hV2 φ]
    have hL_pt (x : E) : Δ ψ x • (Δ (fun z ↦ V z • φ z) x - V x • Δ (φ : E → ℂ) x) =
        Δ ψ x • (Δ V x • φ x) + ∑ i, Δ ψ x • ((2 * fderiv ℝ V x (b i)) • ∂_{b i} φ x) := by
      rw [congrFun (comm1_expand_schwartz b hV2 φ) x, smul_add, Finset.smul_sum]
    simp_rw [hL_pt, laplacian_comm1_expand_schwartz b hV φ, smul_add, Finset.smul_sum]
    rw [integral_add (integrable_and_integral_laplacian_smul_schwartz hV.laplacian (Δ ψ) φ).1.1
        (integrable_finsetSum _ fun i _ ↦
          (integrable_and_integral_laplacian_smul_schwartz (h2dV i) (Δ ψ) (∂_{b i} φ)).1.1),
      integral_finsetSum _ fun i _ ↦
        (integrable_and_integral_laplacian_smul_schwartz (h2dV i) (Δ ψ) (∂_{b i} φ)).1.1,
      integral_add (integrable_and_integral_laplacian_smul_schwartz hV.laplacian ψ φ).1.2
        (integrable_finsetSum _ fun i _ ↦
          (integrable_and_integral_laplacian_smul_schwartz (h2dV i) ψ (∂_{b i} φ)).1.2),
      integral_finsetSum _ fun i _ ↦
        (integrable_and_integral_laplacian_smul_schwartz (h2dV i) ψ (∂_{b i} φ)).1.2,
      (integrable_and_integral_laplacian_smul_schwartz hV.laplacian ψ φ).2]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      (integrable_and_integral_laplacian_smul_schwartz (h2dV i) ψ (∂_{b i} φ)).2
  have h2 : ∫ x : E, ψ x • (commLaplacianPotential hV2
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 (Δ φ)) : E → ℂ) x =
      ∫ x : E, ψ x • (Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_commLaplacianPotential_toBesselPotentialSpaceCLM hV2 (Δ φ)] with x hx
    rw [hx, hΔφ]
  have h3 : ∫ x : E, ψ x • (doubleCommLaplacianPotential hV
        (SchwartzMap.toBesselPotentialSpaceCLM 2 2 φ) : E → ℂ) x =
      ∫ x : E, ψ x • (Δ (fun y ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) x -
        (Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x)) :=
    integral_congr_ae (by
      filter_upwards [coeFn_doubleCommLaplacianPotential_toBesselPotentialSpaceCLM hV φ] with x hx
      rw [hx])
  have hintC' : Integrable (fun x : E ↦ ψ x •
      Δ (fun y ↦ Δ (fun z ↦ V z • φ z) y - V y • Δ (φ : E → ℂ) y) x) (volume : Measure E) := by
    rw [comm1_expand_schwartz b hV2 φ]
    simp_rw [laplacian_comm1_expand_schwartz b hV φ, smul_add, Finset.smul_sum]
    exact (integrable_and_integral_laplacian_smul_schwartz hV.laplacian ψ φ).1.2.add
      (integrable_finsetSum _ fun i _ ↦
        (integrable_and_integral_laplacian_smul_schwartz (h2dV i) ψ (∂_{b i} φ)).1.2)
  have hintB' : Integrable (fun x : E ↦ ψ x •
      (Δ (fun y ↦ V y • Δ (φ : E → ℂ) y) x - V x • Δ (Δ (φ : E → ℂ)) x)) (volume : Measure E) := by
    simp_rw [← hΔφ, smul_sub, ← SchwartzMap.laplacian_apply (Δ φ)]
    exact (integrable_and_integral_laplacian_smul_schwartz hV2 ψ (Δ φ)).1.2.sub
      (integrable_and_integral_laplacian_smul_schwartz hV2 ψ (Δ (Δ φ))).1.1
  rw [h1, h2, h3, ← integral_sub hintC' hintB']
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [← smul_sub])
end Commutators

/-! ### Part 5: Concrete non-vacuity witnesses -/

section Witnesses

/-- Plane-wave potential witness `V(x) = cos ⟪v, x⟫_ℝ` satisfying `HasBoundedDerivs k V 1`. -/
theorem hasBoundedDerivs_cos_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    HasBoundedDerivs k (fun x : E ↦ Real.cos ⟪v, x⟫_ℝ) 1 := by
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦
    (Real.norm_eq_abs _ ▸ abs_real_inner_le_norm v x).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg x))
  refine ⟨Real.contDiff_cos.comp L.contDiff, fun j hj x ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ j (Real.cos ∘ L) x‖
      ≤ ‖iteratedFDeriv ℝ j Real.cos (L x)‖ * ‖L‖ ^ j :=
        L.norm_iteratedFDeriv_comp_right_le (Real.contDiff_cos (n := k)) x (by exact_mod_cast hj)
    _ ≤ 1 * 1 ^ j := mul_le_mul
        (by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact Real.abs_iteratedDeriv_cos_le_one j (L x))
        ((pow_le_one₀ (norm_nonneg L) hL).trans_eq (one_pow j).symm) (by positivity) zero_le_one
    _ = 1 := by simp

/-- Non-degenerate Gaussian witness showing `mulPotentialOp ≠ 0` and `laplacianOp ≠ 0`. -/
theorem exists_ne_zero_laplacianOp_and_mulPotentialOp_gaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ (u : H^{2}(E, ℂ)) (hV : HasBoundedDerivs 4 (fun _ : E ↦ (1 : ℝ)) 1),
      mulPotentialOp hV.of_le_zero (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u) ≠ 0 ∧
        laplacianOp u ≠ 0 := by
  have hV : HasBoundedDerivs 4 (fun _ : E ↦ (1 : ℝ)) 1 := by
    simpa using hasBoundedDerivs_cos_inner (0 : E) (by simp) 4
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hπ
  refine ⟨SchwartzMap.toBesselPotentialSpaceCLM 2 2 g, hV, ?_, ?_⟩
  · intro h0
    have hmul : mulPotentialOp hV.of_le_zero (g.toLp 2) = g.toLp 2 := by
      apply Lp.ext
      filter_upwards [coeFn_mulPotentialOp hV.of_le_zero (g.toLp 2)] with x hx; simp [hx]
    rw [sobolevToLp2_toSchwartz, hmul] at h0
    have hg0 : g 0 = 0 := congrFun ((g.continuous.ae_eq_iff_eq volume continuous_const).1
      ((g.coeFn_toLp 2).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume))) 0
    simp [g, SchwartzMap.gaussian_apply] at hg0
  · intro hlap0
    have h1 := (Δ g).coeFn_toLp 2 (μ := volume)
    rw [← laplacianOp_toBesselPotentialSpaceCLM g, hlap0] at h1
    have hzero0 : Δ (g : E → ℂ) 0 = 0 := by
      rw [← SchwartzMap.laplacian_apply]
      exact congrFun (((Δ g).continuous.ae_eq_iff_eq volume continuous_const).1
        (h1.symm.trans (Lp.coeFn_zero ℂ 2 volume))) 0
    have hg_eq : (g : E → ℂ) = Complex.ofRealCLM ∘ fun x : E ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) := by
      ext x; simp only [g, SchwartzMap.gaussian_apply, Function.comp_apply,
        Complex.ofRealCLM_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hρ : ContDiff ℝ 2 (fun r : ℝ ↦ Real.exp (-Real.pi * r)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hΔ_real : Δ (fun x : E ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) 0 =
        2 * (Module.finrank ℝ E : ℝ) * (-Real.pi) := by
      have hd1 : deriv (fun r : ℝ ↦ Real.exp (-Real.pi * r)) 0 = -Real.pi := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-Real.pi)).exp).deriv
      rw [hρ.laplacian_comp_norm_sq (0 : E), norm_zero, zero_pow two_ne_zero, hd1]; simp
    have hcd : ContDiffAt ℝ 2 (fun x : E ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)) (0 : E) :=
      (hρ.comp (contDiff_norm_sq ℝ)).contDiffAt
    rw [hg_eq, hcd.laplacian_CLM_comp_left (l := Complex.ofRealCLM), Function.comp_apply,
      hΔ_real, Complex.ofRealCLM_apply, Complex.ofReal_eq_zero] at hzero0
    have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    nlinarith [Real.pi_pos]

end Witnesses

end SchrodingerSplitting
