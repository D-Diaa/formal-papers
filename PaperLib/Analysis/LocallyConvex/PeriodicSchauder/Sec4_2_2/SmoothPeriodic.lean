/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.ExpSchwartz
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Smooth Periodic Space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and Exponential Basis

For $\gamma > 1$, this module constructs the smooth periodic Fréchet space
`SmoothPosRealQuot γ hγ` ($\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$), its exponential
basis `expBasis` and Fourier coefficient functionals `fourierCoeffCLM`, proves biorthogonality and
the absolute Schauder basis property, establishes the topological linear isomorphism
`smoothPosRealQuotEquivRapidlyDecreasing` with the rapidly decreasing $\ell^1$-Köthe Fréchet
space, deduces nuclearity (`isNuclearSpace_smoothPosRealQuot`), and proves that the biorthogonal
Fourier functionals form an unconditional Schauder basis of the strong dual
(`isUnconditionalSchauderBasis_strongDual_smoothPosRealQuot`).

## Main declarations

- `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.seminorm`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.withSeminorms`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.expBasis`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.fourierCoeffCLM`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.isBiorthogonalSystem_expBasis`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.isAbsoluteSchauderBasis_expBasis`,
  `PeriodicSchauder.Sec4_2_2.SmoothPosRealQuot.evalExpBasisDualCLM`,
  `PeriodicSchauder.Sec4_2_2.smoothPosRealQuotEquivRapidlyDecreasing`,
  `PeriodicSchauder.Sec4_2_2.isNuclearSpace_smoothPosRealQuot`,
  `PeriodicSchauder.Sec4_2_2.isUnconditionalSchauderBasis_strongDual_smoothPosRealQuot`
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal NNReal

namespace PeriodicSchauder.Sec4_2_2

section SmoothPosRealQuotSection

/-- The smooth periodic space $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ for `γ > 1`,
represented in logarithmic coordinates by smooth `(Real.log γ)`-periodic functions `ℝ → ℂ`. -/
@[ext, nolint defsWithUnderscore]
structure SmoothPosRealQuot (γ : ℝ) (hγ : 1 < γ) where
  /-- The logarithmic pullback $\Phi(u) = \phi(e^u)$. -/
  logFun : ℝ → ℂ
  /-- Infinite smoothness of `logFun` on `ℝ`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) logFun
  /-- `(Real.log γ)`-periodicity of `logFun`. -/
  periodic' : Function.Periodic logFun (Real.log γ)

attribute [nolint defsWithUnderscore] SmoothPosRealQuot.logFun

namespace SmoothPosRealQuot

variable {γ : ℝ} {hγ : 1 < γ}

lemma smooth (φ : SmoothPosRealQuot γ hγ) (k : ℕ) : ContDiff ℝ k φ.logFun :=
  φ.smooth'.of_le (mod_cast le_top)

lemma periodic_iteratedDeriv (φ : SmoothPosRealQuot γ hγ) (k : ℕ) :
    Function.Periodic (iteratedDeriv k φ.logFun) (Real.log γ) := fun u ↦ by
  have h1 := congrFun (iteratedDeriv_comp_add_const k φ.logFun (Real.log γ)) u
  rw [← h1, show (fun v ↦ φ.logFun (v + Real.log γ)) = φ.logFun from funext φ.periodic']

/-- Every continuous periodic function on `ℝ` with positive period is globally bounded. -/
theorem exists_bound_periodic {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic f T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖f u‖ ≤ C := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) hf.norm.continuousOn
  refine ⟨‖f x₀‖, norm_nonneg _, fun u ↦ ?_⟩
  let m : ℤ := ⌊u / T⌋
  have hm : u - (m : ℝ) * T ∈ Icc (0 : ℝ) T :=
    ⟨by linarith [(le_div_iff₀ hT).1 (Int.floor_le (u / T))],
     by linarith [(div_lt_iff₀ hT).1 (Int.lt_floor_add_one (u / T))]⟩
  have hsh := hper.zsmul m (u - (m : ℝ) * T)
  rw [zsmul_eq_mul, sub_add_cancel] at hsh
  rw [hsh]
  exact hx₀ hm

/-- The `k`-th derivative of `φ : SmoothPosRealQuot γ hγ` as a bounded continuous function. -/
@[nolint defsWithUnderscore]
noncomputable def derivBCF (k : ℕ) (φ : SmoothPosRealQuot γ hγ) : ℝ →ᵇ ℂ :=
  let hbd := exists_bound_periodic ((φ.smooth k).continuous_iteratedDeriv k le_rfl)
    (Real.log_pos hγ) (φ.periodic_iteratedDeriv k)
  BoundedContinuousFunction.mkOfBound
    ⟨iteratedDeriv k φ.logFun, (φ.smooth k).continuous_iteratedDeriv k le_rfl⟩
    (2 * hbd.choose) fun u v ↦ by
      rw [dist_eq_norm]
      calc ‖iteratedDeriv k φ.logFun u - iteratedDeriv k φ.logFun v‖
          ≤ ‖iteratedDeriv k φ.logFun u‖ + ‖iteratedDeriv k φ.logFun v‖ := norm_sub_le _ _
        _ ≤ hbd.choose + hbd.choose := add_le_add (hbd.choose_spec.2 u) (hbd.choose_spec.2 v)
        _ = 2 * hbd.choose := by ring

@[simp]
lemma derivBCF_apply (k : ℕ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    derivBCF k φ u = iteratedDeriv k φ.logFun u := rfl

@[nolint defsWithUnderscore]
instance : Zero (SmoothPosRealQuot γ hγ) where zero := ⟨0, contDiff_const, fun _ ↦ rfl⟩

@[nolint defsWithUnderscore]
instance : Add (SmoothPosRealQuot γ hγ) where
  add φ ψ := ⟨φ.logFun + ψ.logFun, φ.smooth'.add ψ.smooth', fun u ↦ by
    simp [φ.periodic' u, ψ.periodic' u]⟩

@[nolint defsWithUnderscore]
instance : Neg (SmoothPosRealQuot γ hγ) where
  neg φ := ⟨-φ.logFun, φ.smooth'.neg, fun u ↦ by simp [φ.periodic' u]⟩

@[nolint defsWithUnderscore]
instance : Sub (SmoothPosRealQuot γ hγ) where sub φ ψ := φ + (-ψ)

@[nolint defsWithUnderscore]
instance : SMul ℂ (SmoothPosRealQuot γ hγ) where
  smul c φ := ⟨c • φ.logFun, φ.smooth'.const_smul c, fun u ↦ by simp [φ.periodic' u]⟩

@[nolint defsWithUnderscore]
instance : SMul ℝ (SmoothPosRealQuot γ hγ) where smul r φ := (r : ℂ) • φ

@[simp] lemma logFun_zero : (0 : SmoothPosRealQuot γ hγ).logFun = 0 := rfl

@[simp] lemma logFun_add (φ ψ : SmoothPosRealQuot γ hγ) :
    (φ + ψ).logFun = φ.logFun + ψ.logFun := rfl

@[simp] lemma logFun_neg (φ : SmoothPosRealQuot γ hγ) : (-φ).logFun = -φ.logFun := rfl

@[simp] lemma logFun_sub (φ ψ : SmoothPosRealQuot γ hγ) :
    (φ - ψ).logFun = φ.logFun - ψ.logFun := by
  change φ.logFun + -ψ.logFun = φ.logFun - ψ.logFun; rw [sub_eq_add_neg]

@[simp] lemma logFun_smul (c : ℂ) (φ : SmoothPosRealQuot γ hγ) :
    (c • φ).logFun = c • φ.logFun := rfl

@[simp] lemma logFun_real_smul (r : ℝ) (φ : SmoothPosRealQuot γ hγ) :
    (r • φ).logFun = r • φ.logFun := by
  ext u; change (r : ℂ) * φ.logFun u = r • φ.logFun u; rw [Complex.real_smul]

@[nolint defsWithUnderscore]
instance : AddCommGroup (SmoothPosRealQuot γ hγ) where
  add_assoc _ _ _ := by ext u; simp [add_assoc]
  zero_add _ := by ext u; simp
  add_zero _ := by ext u; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext u; simp
  add_comm _ _ := by ext u; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

@[nolint defsWithUnderscore]
instance : Module ℂ (SmoothPosRealQuot γ hγ) where
  one_smul _ := by ext u; simp
  mul_smul _ _ _ := by ext u; simp [mul_assoc]
  smul_zero _ := by ext u; simp
  smul_add _ _ _ := by ext u; simp [mul_add]
  add_smul _ _ _ := by ext u; simp [add_mul]
  zero_smul _ := by ext u; simp

@[nolint defsWithUnderscore]
instance : Module ℝ (SmoothPosRealQuot γ hγ) where
  one_smul _ := by ext u; simp
  mul_smul _ _ _ := by ext u; simp [mul_assoc]
  smul_zero _ := by ext u; simp
  smul_add _ _ _ := by ext u; simp [smul_add]
  add_smul _ _ _ := by ext u; simp [add_mul, Complex.real_smul]
  zero_smul _ := by ext u; simp

@[nolint defsWithUnderscore]
instance : IsScalarTower ℝ ℂ (SmoothPosRealQuot γ hγ) where
  smul_assoc _ _ _ := by ext u; simp [Complex.real_smul, mul_assoc]

@[nolint defsWithUnderscore]
instance : SMulCommClass ℝ ℂ (SmoothPosRealQuot γ hγ) where
  smul_comm _ _ _ := by ext u; simp [Complex.real_smul]; ring

/-- Linear map sending `φ` to its `k`-th derivative in `ℝ →ᵇ ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def derivLM (k : ℕ) : SmoothPosRealQuot γ hγ →ₗ[ℂ] (ℝ →ᵇ ℂ) where
  toFun := derivBCF k
  map_add' φ ψ := by
    ext u
    exact iteratedDeriv_add (𝕜 := ℝ) (n := k) (φ.smooth k).contDiffAt (ψ.smooth k).contDiffAt
  map_smul' c φ := by
    ext u
    exact iteratedDeriv_const_smul_field (𝕜 := ℝ) (n := k) c (f := φ.logFun) (x := u)

/-- Generating `k`-th `ℂ`-seminorm on `SmoothPosRealQuot γ hγ`:
`seminorm k φ = sup_{u ∈ ℝ} ‖iteratedDeriv k φ.logFun u‖`. -/
@[nolint defsWithUnderscore]
noncomputable def seminorm (k : ℕ) : Seminorm ℂ (SmoothPosRealQuot γ hγ) :=
  (normSeminorm ℂ (ℝ →ᵇ ℂ)).comp (derivLM k)

lemma seminorm_apply (k : ℕ) (φ : SmoothPosRealQuot γ hγ) : seminorm k φ = ‖derivBCF k φ‖ := rfl

lemma le_seminorm (k : ℕ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    ‖iteratedDeriv k φ.logFun u‖ ≤ seminorm k φ := (derivBCF k φ).norm_coe_le_norm u

lemma seminorm_le_bound (k : ℕ) (φ : SmoothPosRealQuot γ hγ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, ‖iteratedDeriv k φ.logFun u‖ ≤ C) : seminorm k φ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 h

/-- Product linear embedding `SmoothPosRealQuot γ hγ →ₗ[ℂ] (ℕ → (ℝ →ᵇ ℂ))`. -/
@[nolint defsWithUnderscore]
noncomputable def derivPiLM : SmoothPosRealQuot γ hγ →ₗ[ℂ] (ℕ → (ℝ →ᵇ ℂ)) where
  toFun φ k := derivBCF k φ
  map_add' φ ψ := funext fun k ↦ (derivLM k).map_add φ ψ
  map_smul' c φ := funext fun k ↦ (derivLM k).map_smul c φ

@[nolint defsWithUnderscore]
noncomputable instance : UniformSpace (SmoothPosRealQuot γ hγ) :=
  UniformSpace.comap derivPiLM inferInstance

@[nolint defsWithUnderscore]
instance : IsUniformAddGroup (SmoothPosRealQuot γ hγ) :=
  IsUniformAddGroup.comap derivPiLM.toAddMonoidHom

/-- The topology of `SmoothPosRealQuot γ hγ` is generated by `SmoothPosRealQuot.seminorm`. -/
theorem withSeminorms : WithSeminorms (seminorm (γ := γ) (hγ := hγ)) := by
  have hpi := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℝ →ᵇ ℂ) fun _ ↦ norm_withSeminorms ℂ _
  have hind := (derivPiLM (γ := γ) (hγ := hγ)).withSeminorms_induced
    (hpi.congr_equiv (Equiv.sigmaPUnit ℕ).symm)
  convert hind using 1; ext k φ; rfl

@[nolint defsWithUnderscore]
instance : ContinuousSMul ℂ (SmoothPosRealQuot γ hγ) :=
  withSeminorms.continuousSMul

@[nolint defsWithUnderscore]
instance : ContinuousSMul ℝ (SmoothPosRealQuot γ hγ) :=
  IsScalarTower.continuousSMul ℂ

@[nolint defsWithUnderscore]
instance : LocallyConvexSpace ℝ (SmoothPosRealQuot γ hγ) :=
  withSeminorms.toLocallyConvexSpace

@[nolint defsWithUnderscore]
instance : T2Space (SmoothPosRealQuot γ hγ) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h ↦ by
    ext u; simpa [derivPiLM] using congrArg (fun F : ℝ →ᵇ ℂ ↦ F u) (congrFun h 0)⟩

@[nolint defsWithUnderscore]
instance : CompleteSpace (SmoothPosRealQuot γ hγ) := by
  have hclosed : IsClosed (Set.range (derivPiLM (γ := γ) (hγ := hγ))) := by
    refine IsSeqClosed.isClosed fun seq g hmem hlim ↦ ?_
    choose u hu using hmem
    have hlim' : ∀ k : ℕ, Tendsto (fun n ↦ derivBCF k (u n)) atTop (𝓝 (g k)) := fun k ↦
      ((continuous_apply k).continuousAt.tendsto.comp hlim).congr fun n ↦ by
        simp [← hu n, derivPiLM]
    have hunif : ∀ k : ℕ, TendstoUniformlyOn (fun n x ↦ iteratedDeriv k (u n).logFun x)
        (g k) atTop Set.univ := fun k ↦ tendstoUniformlyOn_of_tendsto_bcf (hlim' k)
    obtain ⟨hsmooth, hiter⟩ := contDiff_of_tendsto_iteratedDeriv (fun n ↦ (u n).smooth') hunif
    have hper : Function.Periodic (g 0) (Real.log γ) := fun x ↦
      tendsto_nhds_unique
        (((hunif 0).tendsto_at (mem_univ (x + Real.log γ))).congr fun n ↦ by
          simpa using (u n).periodic' x)
        (by simpa using (hunif 0).tendsto_at (mem_univ x))
    exact ⟨⟨g 0, hsmooth, hper⟩, funext fun k ↦ by ext x; simp [derivPiLM, hiter k]⟩
  exact (completeSpace_iff_isComplete_range (IsUniformInducing.mk (f := derivPiLM) rfl)).2
    hclosed.isComplete

@[nolint defsWithUnderscore]
instance : IsFrechetSpace ℂ (SmoothPosRealQuot γ hγ) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

@[nolint defsWithUnderscore]
instance : BarrelledSpace ℂ (SmoothPosRealQuot γ hγ) :=
  IsFrechetSpace.barrelledSpace

/-- Euler differential operator `φ ↦ (u ↦ φ'(u))` on `SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerDeriv (φ : SmoothPosRealQuot γ hγ) : SmoothPosRealQuot γ hγ where
  logFun := deriv φ.logFun
  smooth' := (contDiff_infty_iff_deriv.1 φ.smooth').2
  periodic' := by simpa [iteratedDeriv_one] using φ.periodic_iteratedDeriv 1

@[simp]
lemma logFun_eulerDeriv (φ : SmoothPosRealQuot γ hγ) : (eulerDeriv φ).logFun = deriv φ.logFun := rfl

lemma logFun_iterate_eulerDeriv (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    (eulerDeriv^[k] φ).logFun = iteratedDeriv k φ.logFun := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', logFun_eulerDeriv, ih, iteratedDeriv_succ]

/-- Frequency `2π i m / log γ` of the `m`-th exponential mode. -/
@[nolint defsWithUnderscore]
noncomputable def expFreq (γ : ℝ) (m : ℤ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Real.log γ : ℂ)

variable (γ : ℝ) (hγ : 1 < γ)

lemma norm_expFreq (γ : ℝ) (hγ : 1 < γ) (m : ℤ) :
    ‖expFreq γ m‖ = 2 * Real.pi * |(m : ℝ)| / Real.log γ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  simp only [expFreq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    Real.norm_of_nonneg hT.le]

/-- The `m`-th exponential basis function `u ↦ exp(2π i m u / log γ)` in
`SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def expBasis (m : ℤ) : SmoothPosRealQuot γ hγ where
  logFun u := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ) / (Real.log γ : ℂ))
  smooth' := by
    rw [show (fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ) / (Real.log γ : ℂ))) =
        fun u : ℝ ↦ Complex.exp (expFreq γ m * (u : ℂ)) by
      ext u; congr 1; simp only [expFreq]; ring]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  periodic' u := by
    have hT : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hγ).ne'
    have harg :
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((u + Real.log γ : ℝ) : ℂ) /
          (Real.log γ : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) / (Real.log γ : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Complex.ofReal_add]; field_simp [hT]
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((u + Real.log γ : ℝ) : ℂ) /
        (Real.log γ : ℂ)) = _
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
lemma logFun_expBasis (m : ℤ) (u : ℝ) :
    (expBasis γ hγ m).logFun u = Complex.exp (expFreq γ m * (u : ℂ)) := by
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) / (Real.log γ : ℂ)) = _
  congr 1; simp only [expFreq]; ring

lemma logFun_expBasis_eq_fourier (m : ℤ) (u : ℝ) :
    (expBasis γ hγ m).logFun u = fourier (T := Real.log γ) m (u : AddCircle (Real.log γ)) := by
  rw [logFun_expBasis, fourier_coe_apply]; congr 1; simp only [expFreq]; ring

lemma norm_logFun_expBasis (m : ℤ) (u : ℝ) : ‖(expBasis γ hγ m).logFun u‖ = 1 := by
  rw [logFun_expBasis, Complex.norm_exp]
  have hre : (expFreq γ m * (u : ℂ)).re = 0 := by
    rw [show expFreq γ m * (u : ℂ) =
      ((2 * Real.pi * (m : ℝ) * u / Real.log γ : ℝ) : ℂ) * Complex.I by
      simp only [expFreq]; push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

lemma hasDerivAt_expBasis (m : ℤ) (u : ℝ) :
    HasDerivAt (expBasis γ hγ m).logFun (expFreq γ m * (expBasis γ hγ m).logFun u) u := by
  have hfun : (expBasis γ hγ m).logFun = fun v : ℝ ↦ Complex.exp (expFreq γ m * (v : ℂ)) :=
    funext (logFun_expBasis γ hγ m)
  rw [hfun]
  have h1 : HasDerivAt (fun v : ℝ ↦ expFreq γ m * (v : ℂ)) (expFreq γ m) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (expFreq γ m)
  simpa [logFun_expBasis, mul_comm] using h1.cexp

lemma iteratedDeriv_expBasis (m : ℤ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (expBasis γ hγ m).logFun u =
      (expFreq γ m) ^ k * (expBasis γ hγ m).logFun u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (expBasis γ hγ m).logFun =
      fun v ↦ (expFreq γ m) ^ k * (expBasis γ hγ m).logFun v from funext ih]
    rw [((hasDerivAt_expBasis γ hγ m u).const_mul _).deriv, pow_succ, mul_assoc]

theorem seminorm_expBasis (k : ℕ) (m : ℤ) :
    seminorm k (expBasis γ hγ m) = (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hval : ∀ u, ‖iteratedDeriv k (expBasis γ hγ m).logFun u‖ =
      (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k := fun u ↦ by
    rw [iteratedDeriv_expBasis, norm_mul, norm_pow, norm_expFreq γ hγ m, norm_logFun_expBasis,
      mul_one]
  refine le_antisymm (seminorm_le_bound k _ (by positivity) fun u ↦ (hval u).le) ?_
  rw [← hval 0]; exact le_seminorm k _ 0

/-- Continuous `m`-th Fourier coefficient functional on `SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierCoeffCLM (m : ℤ) : StrongDual ℂ (SmoothPosRealQuot γ hγ) :=
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hle : ∀ φ : SmoothPosRealQuot γ hγ, ‖fourierCoeffOn hT φ.logFun m‖ ≤ seminorm 0 φ :=
    fun φ ↦ by
      rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hint : ‖∫ u in (0 : ℝ)..Real.log γ,
          fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) • φ.logFun u‖ ≤
          seminorm 0 φ * |Real.log γ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
        rw [smul_eq_mul, norm_mul, ← logFun_expBasis_eq_fourier γ hγ (-m) u,
          norm_logFun_expBasis, one_mul]
        simpa using le_seminorm 0 φ u
      calc (1 / Real.log γ) * _ ≤ (1 / Real.log γ) * (seminorm 0 φ * |Real.log γ - 0|) := by gcongr
        _ = seminorm 0 φ := by rw [sub_zero, abs_of_pos hT]; field_simp [hT.ne']
  let L : SmoothPosRealQuot γ hγ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ fourierCoeffOn hT φ.logFun m
      map_add' := fun φ ψ ↦ by
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
          sub_zero]
        have hf : Continuous fun u : ℝ ↦
            fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) • φ.logFun u :=
          ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul (φ.smooth 0).continuous
        have hg : Continuous fun u : ℝ ↦
            fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) • ψ.logFun u :=
          ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul (ψ.smooth 0).continuous
        have hsum : (fun x : ℝ ↦ fourier (T := Real.log γ) (-m) (x : AddCircle (Real.log γ)) •
            (φ + ψ).logFun x) = fun x : ℝ ↦
            fourier (T := Real.log γ) (-m) (x : AddCircle (Real.log γ)) • φ.logFun x +
            fourier (T := Real.log γ) (-m) (x : AddCircle (Real.log γ)) • ψ.logFun x :=
          funext fun x ↦ smul_add _ _ _
        rw [hsum, intervalIntegral.integral_add (hf.intervalIntegrable 0 (Real.log γ))
          (hg.intervalIntegrable 0 (Real.log γ)), smul_add]
      map_smul' := fun c φ ↦ by simpa using fourierCoeffOn.const_smul φ.logFun c m hT }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℂ withSeminorms L
      ⟨{0}, 1, fun φ ↦ by
        change ‖fourierCoeffOn hT φ.logFun m‖ ≤ (1 : ℝ≥0) • ({0} : Finset ℕ).sup seminorm φ
        simpa using hle φ⟩ }

@[simp]
lemma fourierCoeffCLM_apply (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m φ = fourierCoeffOn (Real.log_pos hγ) φ.logFun m := rfl

lemma norm_fourierCoeffCLM_le (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    ‖fourierCoeffCLM γ hγ m φ‖ ≤ seminorm 0 φ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  rw [fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ u in (0 : ℝ)..Real.log γ,
      fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) • φ.logFun u‖ ≤
      seminorm 0 φ * |Real.log γ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ ?_
    rw [smul_eq_mul, norm_mul, ← logFun_expBasis_eq_fourier γ hγ (-m) u,
      norm_logFun_expBasis, one_mul]
    simpa using le_seminorm 0 φ u
  calc (1 / Real.log γ) * _ ≤ (1 / Real.log γ) * (seminorm 0 φ * |Real.log γ - 0|) := by gcongr
    _ = seminorm 0 φ := by rw [sub_zero, abs_of_pos hT]; field_simp [hT.ne']

/-- Lift `φ : SmoothPosRealQuot γ hγ` to a continuous map on `AddCircle (Real.log γ)`. -/
@[nolint defsWithUnderscore]
noncomputable def toAddCircle (φ : SmoothPosRealQuot γ hγ) : C(AddCircle (Real.log γ), ℂ) where
  toFun := φ.periodic'.lift
  continuous_toFun := continuous_quot_lift _ (φ.smooth 0).continuous

lemma fourierCoeff_toAddCircle (φ : SmoothPosRealQuot γ hγ) (m : ℤ) :
    have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
    fourierCoeff (T := Real.log γ) (toAddCircle γ hγ φ) m = fourierCoeffCLM γ hγ m φ := by
  dsimp only; have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  rw [fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero,
    fourierCoeff_eq_intervalIntegral (toAddCircle γ hγ φ) m 0, zero_add]
  congr 1

/-- Biorthogonality of `(expBasis γ hγ, fourierCoeffCLM γ hγ)`. -/
theorem isBiorthogonalSystem_expBasis :
    IsBiorthogonalSystem (expBasis γ hγ) (fourierCoeffCLM γ hγ) := by
  rw [isBiorthogonalSystem_iff]; intro m n
  have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  rw [← fourierCoeff_toAddCircle]
  have hfun : toAddCircle γ hγ (expBasis γ hγ n) = fourier (T := Real.log γ) n := by
    ext z; induction z using QuotientAddGroup.induction_on with
    | H u =>
      change (expBasis γ hγ n).periodic'.lift u = _
      rw [(expBasis γ hγ n).periodic'.lift_coe u, logFun_expBasis_eq_fourier γ hγ n u]
  rw [hfun]; simpa [Pi.single_apply] using congrFun (fourierCoeff_fourier (T := Real.log γ) n) m

lemma fourierCoeffCLM_eulerDeriv (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m (eulerDeriv φ) = expFreq γ m * fourierCoeffCLM γ hγ m φ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  by_cases hm : m = 0
  · subst hm
    simp only [expFreq, Int.cast_zero, mul_zero, zero_div, zero_mul]
    have hint := intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (φ.smooth 1).differentiable one_ne_zero x)
      (((φ.smooth 1).continuous_deriv le_rfl).intervalIntegrable 0 (Real.log γ))
    have hper : φ.logFun (Real.log γ) = φ.logFun 0 := by simpa using φ.periodic' 0
    rw [fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero]
    simp only [neg_zero, fourier_zero, one_smul, logFun_eulerDeriv]
    rw [hint, hper, sub_self, smul_zero]
  · have hTC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hibp := fourierCoeffOn_of_hasDerivAt hT hm (f := φ.logFun) (f' := deriv φ.logFun)
      (fun x _ ↦ ((φ.smooth 1).differentiable one_ne_zero x).hasDerivAt)
      (((φ.smooth 1).continuous_deriv le_rfl).intervalIntegrable 0 (Real.log γ))
    have hper : φ.logFun (Real.log γ) - φ.logFun 0 = 0 := by
      have hp := φ.periodic' 0; rw [zero_add] at hp; rw [hp, sub_self]
    rw [hper, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      simp [hpi, Complex.I_ne_zero, hmC]
    change fourierCoeffOn hT (deriv φ.logFun) m = expFreq γ m * fourierCoeffOn hT φ.logFun m
    rw [hibp]; simp only [expFreq]; field_simp [hTC, hden]

lemma fourierCoeffCLM_iterate_eulerDeriv (k : ℕ) (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m (eulerDeriv^[k] φ) =
      (expFreq γ m) ^ k * fourierCoeffCLM γ hγ m φ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', fourierCoeffCLM_eulerDeriv, ih, pow_succ]; ring

lemma pow_mul_norm_fourierCoeffCLM_le (k : ℕ) (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ k * ‖fourierCoeffCLM γ hγ m φ‖ ≤ seminorm k φ := by
  have h := norm_fourierCoeffCLM_le γ hγ m (eulerDeriv^[k] φ)
  rw [fourierCoeffCLM_iterate_eulerDeriv, norm_mul, norm_pow, norm_expFreq γ hγ m] at h
  refine h.trans (seminorm_le_bound 0 _ (apply_nonneg _ _) fun u ↦ ?_)
  rw [iteratedDeriv_zero, logFun_iterate_eulerDeriv]; exact le_seminorm k φ u

lemma norm_fourierCoeff_mul_seminorm_expBasis_le (k : ℕ) (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    ‖fourierCoeffCLM γ hγ m φ‖ * seminorm k (expBasis γ hγ m) ≤
      (seminorm k φ + (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (k + 2) φ) *
        ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  set c : ℝ := 2 * Real.pi / Real.log γ
  have hc : 0 < c := div_pos (by positivity) hT
  have hfac : 2 * Real.pi * |(m : ℝ)| / Real.log γ = c * |(m : ℝ)| := by simp only [c]; ring
  rw [seminorm_expBasis, hfac]
  have h0 : ‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k ≤ seminorm k φ := by
    rw [mul_comm, ← hfac]; exact pow_mul_norm_fourierCoeffCLM_le γ hγ k m φ
  have h2 : (m : ℝ) ^ 2 * (‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k) ≤
      (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (k + 2) φ := by
    have hp := pow_mul_norm_fourierCoeffCLM_le γ hγ (k + 2) m φ
    rw [hfac] at hp
    calc (m : ℝ) ^ 2 * (‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k)
        = (c⁻¹) ^ 2 * ((c * |(m : ℝ)|) ^ (k + 2) * ‖fourierCoeffCLM γ hγ m φ‖) := by
          rw [pow_add, mul_pow, mul_pow, sq_abs]; field_simp [hc.ne']
      _ ≤ (c⁻¹) ^ 2 * seminorm (k + 2) φ := by gcongr
      _ = (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (k + 2) φ := by simp only [c, inv_div]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (m : ℝ) ^ 2)]
  calc ‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k * (1 + (m : ℝ) ^ 2)
      = ‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k +
          (m : ℝ) ^ 2 * (‖fourierCoeffCLM γ hγ m φ‖ * (c * |(m : ℝ)|) ^ k) := by ring
    _ ≤ seminorm k φ + (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (k + 2) φ := add_le_add h0 h2

lemma summable_norm_fourierCoeff_mul_seminorm (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffCLM γ hγ m φ‖ * seminorm k (expBasis γ hγ m)) :=
  (summable_inv_one_add_sq_int.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ norm_fourierCoeff_mul_seminorm_expBasis_le γ hγ k m φ)

lemma hasSum_iteratedDeriv_fourier (k : ℕ) (φ : SmoothPosRealQuot γ hγ) (u : ℝ) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM γ hγ m φ * iteratedDeriv k (expBasis γ hγ m).logFun u)
      (iteratedDeriv k φ.logFun u) := by
  have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  let ψ := eulerDeriv^[k] φ
  have hsum : Summable (fourierCoeff (T := Real.log γ) (toAddCircle γ hγ ψ)) := by
    rw [show fourierCoeff (T := Real.log γ) (toAddCircle γ hγ ψ) =
        fun m ↦ fourierCoeffCLM γ hγ m ψ from funext (fourierCoeff_toAddCircle γ hγ ψ)]
    exact Summable.of_norm (by simpa [seminorm_expBasis] using
      summable_norm_fourierCoeff_mul_seminorm γ hγ 0 ψ)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (u : AddCircle (Real.log γ))
  have hval : toAddCircle γ hγ ψ (u : AddCircle (Real.log γ)) = iteratedDeriv k φ.logFun u := by
    change ψ.periodic'.lift (u : AddCircle (Real.log γ)) = _
    rw [ψ.periodic'.lift_coe, logFun_iterate_eulerDeriv]
  rw [hval] at hpt
  refine hpt.congr_fun fun m ↦ ?_
  rw [fourierCoeff_toAddCircle, fourierCoeffCLM_iterate_eulerDeriv, smul_eq_mul,
    iteratedDeriv_expBasis, logFun_expBasis_eq_fourier]; ring

/-- `(expBasis γ hγ, fourierCoeffCLM γ hγ)` is an absolute Schauder basis of
`SmoothPosRealQuot γ hγ`. -/
theorem isAbsoluteSchauderBasis_expBasis :
    IsAbsoluteSchauderBasis (expBasis γ hγ) (fourierCoeffCLM γ hγ) := by
  have hlog_sum : ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      (∑ m ∈ s, c m • expBasis γ hγ m).logFun = ∑ m ∈ s, c m • (expBasis γ hγ m).logFun := by
    intro s c; induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s' _ ih => rw [Finset.sum_cons, Finset.sum_cons, logFun_add, logFun_smul, ih]
  have hhas : ∀ φ : SmoothPosRealQuot γ hγ,
      HasSum (fun m : ℤ ↦ fourierCoeffCLM γ hγ m φ • expBasis γ hγ m) φ := fun φ ↦ by
    rw [HasSum, withSeminorms.tendsto_nhds _ _]; intro k ε hε
    have hsumm := summable_norm_fourierCoeff_mul_seminorm γ hγ k φ
    filter_upwards [(tendsto_tail_compl hsumm).eventually (Iio_mem_nhds hε)] with s hs
    refine lt_of_le_of_lt (seminorm_le_bound k _ (tsum_nonneg fun _ ↦ by positivity) fun u ↦ ?_) hs
    have hsum_u := hasSum_iteratedDeriv_fourier γ hγ k φ u
    have hfin : iteratedDeriv k (∑ m ∈ s, fourierCoeffCLM γ hγ m φ • expBasis γ hγ m).logFun u =
        ∑ m ∈ s, fourierCoeffCLM γ hγ m φ * iteratedDeriv k (expBasis γ hγ m).logFun u := by
      rw [hlog_sum]
      have hfn : (∑ m ∈ s, fourierCoeffCLM γ hγ m φ • (expBasis γ hγ m).logFun) =
          ∑ m ∈ s, fun v ↦ fourierCoeffCLM γ hγ m φ • (expBasis γ hγ m).logFun v := by
        ext v; simp
      rw [hfn, iteratedDeriv_sum (𝕜 := ℝ) (n := k) fun m _ ↦
        (((expBasis γ hγ m).smooth k).const_smul _).contDiffAt]
      exact Finset.sum_congr rfl fun m _ ↦ by
        change iteratedDeriv k ((fourierCoeffCLM γ hγ m φ) • (expBasis γ hγ m).logFun) u = _
        rw [iteratedDeriv_const_smul_field (𝕜 := ℝ) (n := k) (fourierCoeffCLM γ hγ m φ)
          (f := (expBasis γ hγ m).logFun) (x := u), smul_eq_mul]
    have hsub_d : iteratedDeriv k
        ((∑ m ∈ s, fourierCoeffCLM γ hγ m φ • expBasis γ hγ m) - φ).logFun u =
        -(∑' m : ↑((s : Set ℤ)ᶜ),
          fourierCoeffCLM γ hγ m.1 φ * iteratedDeriv k (expBasis γ hγ m.1).logFun u) := by
      rw [logFun_sub, iteratedDeriv_sub (𝕜 := ℝ) (n := k)
        ((∑ m ∈ s, fourierCoeffCLM γ hγ m φ • expBasis γ hγ m).smooth k).contDiffAt
        (φ.smooth k).contDiffAt, hfin]
      have hsp := hsum_u.summable.sum_add_tsum_compl (s := s)
      rw [hsum_u.tsum_eq] at hsp
      exact eq_neg_of_add_eq_zero_left (by linear_combination hsp)
    rw [hsub_d, norm_neg]
    have hdom : ∀ m : ↑((s : Set ℤ)ᶜ),
        ‖fourierCoeffCLM γ hγ m.1 φ * iteratedDeriv k (expBasis γ hγ m.1).logFun u‖ ≤
          ‖fourierCoeffCLM γ hγ m.1 φ‖ * seminorm k (expBasis γ hγ m.1) := fun m ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (le_seminorm k _ u) (norm_nonneg _)
    have hsn := (hsumm.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hdom (hsumm.subtype _))
  refine ⟨⟨isBiorthogonalSystem_expBasis γ hγ, hhas⟩, fun p hp φ ↦ ?_⟩
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous withSeminorms p hp
  have hsum_s : Summable fun m : ℤ ↦
      ∑ k ∈ s, (C : ℝ) * (‖fourierCoeffCLM γ hγ m φ‖ * seminorm k (expBasis γ hγ m)) :=
    summable_sum fun k _ ↦ (summable_norm_fourierCoeff_mul_seminorm γ hγ k φ).mul_left _
  refine hsum_s.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun m ↦ ?_
  have hsup : (s.sup seminorm) (expBasis γ hγ m) ≤ ∑ k ∈ s, seminorm k (expBasis γ hγ m) :=
    Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) fun k hk ↦
      Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hk
  calc ‖fourierCoeffCLM γ hγ m φ‖ * p (expBasis γ hγ m)
      ≤ ‖fourierCoeffCLM γ hγ m φ‖ * ((C : ℝ) * (s.sup seminorm) (expBasis γ hγ m)) :=
        mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ ≤ ‖fourierCoeffCLM γ hγ m φ‖ * ((C : ℝ) * ∑ k ∈ s, seminorm k (expBasis γ hγ m)) := by gcongr
    _ = ∑ k ∈ s, (C : ℝ) * (‖fourierCoeffCLM γ hγ m φ‖ * seminorm k (expBasis γ hγ m)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous evaluation functional `T ↦ T (expBasis γ hγ m)` on the strong dual of
`SmoothPosRealQuot γ hγ`. -/
@[nolint defsWithUnderscore]
noncomputable def evalExpBasisDualCLM (m : ℤ) :
    StrongDual ℂ (SmoothPosRealQuot γ hγ) →L[ℂ] ℂ where
  toFun T := T (expBasis γ hγ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const (expBasis γ hγ m)

@[simp]
lemma evalExpBasisDualCLM_apply (m : ℤ) (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    evalExpBasisDualCLM γ hγ m T = T (expBasis γ hγ m) := rfl

end SmoothPosRealQuot

/-! ### Rapidly decreasing Köthe isomorphism, nuclearity, and strong-dual basis -/

lemma summable_one_div_nat_add_one_sq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Explicit bijection `ℕ ≃ ℤ` enumerating integers for the Köthe-sequence isomorphism. -/
@[nolint defsWithUnderscore]
def natEquivInt : ℕ ≃ ℤ where
  toFun n := if Even n then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
  invFun m := if 0 ≤ m then 2 * m.natAbs else 2 * m.natAbs - 1
  left_inv n := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : Even (k + k) := ⟨k, rfl⟩
      have h2 : (k + k) / 2 = k := by omega
      simp [h1, h2]; omega
    · have h1 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
      have h4 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      simp only [h1, ↓reduceIte, h2, h3, h4]; omega
  right_inv m := by
    by_cases hm : 0 ≤ m
    · have h1 : Even (2 * m.natAbs) := ⟨m.natAbs, by omega⟩
      have h2 : (2 * m.natAbs) / 2 = m.natAbs := by omega
      simp only [hm, ↓reduceIte, h1, h2]
      exact Int.natAbs_of_nonneg hm
    · have hpos : 1 ≤ m.natAbs := by omega
      have h1 : ¬ Even (2 * m.natAbs - 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨m.natAbs - 1, by omega⟩
      have h2 : (2 * m.natAbs - 1) / 2 + 1 = m.natAbs := by omega
      simp only [hm, ↓reduceIte, h1, h2]
      have hneg := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
      omega

private lemma natEquivInt_abs_le (n : ℕ) : |(natEquivInt n : ℝ)| ≤ (n : ℝ) + 1 := by
  have h : (natEquivInt n).natAbs ≤ n + 1 := by dsimp [natEquivInt]; split_ifs <;> omega
  have h1 : |(natEquivInt n : ℝ)| = ((natEquivInt n).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]; exact_mod_cast h

private lemma le_two_mul_natEquivInt_abs_add_one (n : ℕ) :
    (n : ℝ) + 1 ≤ 2 * (|(natEquivInt n : ℝ)| + 1) := by
  have h : n + 1 ≤ 2 * ((natEquivInt n).natAbs + 1) := by dsimp [natEquivInt]; split_ifs <;> omega
  have h1 : |(natEquivInt n : ℝ)| = ((natEquivInt n).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]; exact_mod_cast h

private lemma fourierCoeff_rapidlyDecreasing_bound (γ : ℝ) (hγ : 1 < γ) (k : ℕ)
    (φ : SmoothPosRealQuot γ hγ) (n : ℕ) :
    ‖(rapidlyDecreasingMatrix n k : ℂ) *
      SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖ ≤
      ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
        (SmoothPosRealQuot.seminorm 0 φ + SmoothPosRealQuot.seminorm (k + 2) φ)) *
        (1 / ((n : ℝ) + 1) ^ 2) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  set α : ℝ := Real.log γ / (2 * Real.pi)
  set r : ℝ := 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ
  have hr : 0 ≤ r := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hstep : (n : ℝ) + 1 ≤ 2 * max α 1 * (1 + r) := by
    have h1 := le_two_mul_natEquivInt_abs_add_one n
    have habs : |(natEquivInt n : ℝ)| = α * r := by simp only [α, r]; field_simp [hT.ne']
    have hle1 : |(natEquivInt n : ℝ)| + 1 ≤ max α 1 * (1 + r) := by
      rw [habs]; nlinarith [le_max_left α 1, le_max_right α 1]
    nlinarith
  have hbin : (1 + r) ^ (k + 2) ≤ 2 ^ (k + 2) * (1 + r ^ (k + 2)) := by
    have hp : (1 + r) ^ (k + 2) ≤ 2 ^ (k + 2) * (max 1 r) ^ (k + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 r, le_max_right 1 r]) _
    have hm : (max 1 r) ^ (k + 2) ≤ 1 + r ^ (k + 2) := by
      rcases le_total 1 r with h1r | hr1
      · rw [max_eq_right h1r]; linarith
      · rw [max_eq_left hr1, one_pow]; linarith [pow_nonneg hr (k + 2)]
    exact hp.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hpow : ((n : ℝ) + 1) ^ (k + 2) ≤ (4 * max α 1) ^ (k + 2) * (1 + r ^ (k + 2)) := by
    have h1 : ((n : ℝ) + 1) ^ (k + 2) ≤ (2 * max α 1) ^ (k + 2) * (1 + r) ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hn1.le hstep _
    calc ((n : ℝ) + 1) ^ (k + 2)
        ≤ (2 * max α 1) ^ (k + 2) * (2 ^ (k + 2) * (1 + r ^ (k + 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left hbin (by positivity))
      _ = (4 * max α 1) ^ (k + 2) * (1 + r ^ (k + 2)) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring
  have hfc : (1 + r ^ (k + 2)) * ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖ ≤
      SmoothPosRealQuot.seminorm 0 φ + SmoothPosRealQuot.seminorm (k + 2) φ := by
    rw [add_mul, one_mul]
    exact add_le_add (SmoothPosRealQuot.norm_fourierCoeffCLM_le γ hγ _ φ)
      (SmoothPosRealQuot.pow_mul_norm_fourierCoeffCLM_le γ hγ (k + 2) _ φ)
  rw [rapidlyDecreasingMatrix_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    show ((n : ℝ) + 1) ^ k * ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖ =
      (((n : ℝ) + 1) ^ (k + 2) * ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖) *
        (1 / ((n : ℝ) + 1) ^ 2) by rw [pow_add]; field_simp [hn1.ne']]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ((n : ℝ) + 1) ^ (k + 2) * ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖
      ≤ ((4 * max α 1) ^ (k + 2) * (1 + r ^ (k + 2))) *
          ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖ := by gcongr
    _ = (4 * max α 1) ^ (k + 2) *
          ((1 + r ^ (k + 2)) * ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ‖) := by
        ring
    _ ≤ (4 * max α 1) ^ (k + 2) *
          (SmoothPosRealQuot.seminorm 0 φ + SmoothPosRealQuot.seminorm (k + 2) φ) := by gcongr

private lemma lp_one_norm_eq_tsum (y : lp (fun _ : ℕ ↦ ℂ) 1) : ‖y‖ = ∑' n : ℕ, ‖y n‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) y

private lemma koethe_rapidlyDecreasing_freq_le (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (N n : ℕ) :
    ‖x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N‖ ≤
      (2 * Real.pi / Real.log γ) ^ N *
        ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
          rapidlyDecreasingMatrix N x) n‖ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x) n = (rapidlyDecreasingMatrix n N : ℂ) * x n :=
    KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x n
  erw [hw]
  rw [rapidlyDecreasingMatrix_apply, norm_mul, norm_pow,
    SmoothPosRealQuot.norm_expFreq γ hγ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h1 : 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ ≤
      (2 * Real.pi / Real.log γ) * ((n : ℝ) + 1) := by
    rw [show 2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ =
      (2 * Real.pi / Real.log γ) * |(natEquivInt n : ℝ)| by ring]
    exact mul_le_mul_of_nonneg_left (natEquivInt_abs_le n) (by positivity)
  have hpow : (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N ≤
      (2 * Real.pi / Real.log γ) ^ N * ((n : ℝ) + 1) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
  calc ‖x n‖ * (2 * Real.pi * |(natEquivInt n : ℝ)| / Real.log γ) ^ N
      ≤ ‖x n‖ * ((2 * Real.pi / Real.log γ) ^ N * ((n : ℝ) + 1) ^ N) := by gcongr
    _ = (2 * Real.pi / Real.log γ) ^ N * (((n : ℝ) + 1) ^ N * ‖x n‖) := by ring

lemma koethe_rapidlyDecreasing_lp_summable
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (N : ℕ) :
    Summable fun n : ℕ ↦ ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      rapidlyDecreasingMatrix N x) n‖ := by
  have hm := lp.memℓp (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
    rapidlyDecreasingMatrix N x)
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)] at hm
  simpa using hm

private lemma koethe_rapidlyDecreasing_deriv_summable (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (N : ℕ) :
    Summable fun n : ℕ ↦ ‖x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N‖ :=
  ((koethe_rapidlyDecreasing_lp_summable x N).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (koethe_rapidlyDecreasing_freq_le γ hγ x N)

private lemma koethe_rapidlyDecreasing_hasDerivAt (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (N : ℕ) (u : ℝ) :
    HasDerivAt (fun v ↦ ∑' n : ℕ, x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
        (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v)
      (∑' n : ℕ, x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ (N + 1) *
        (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) u := by
  have hb_sum :
      Summable (fun n : ℕ ↦ ‖x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ (N + 1)‖) :=
    koethe_rapidlyDecreasing_deriv_summable γ hγ x (N + 1)
  have ha_sum : Summable (fun n : ℕ ↦ x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
      (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) :=
    Summable.of_norm_bounded (koethe_rapidlyDecreasing_deriv_summable γ hγ x N) fun n ↦ by
      rw [norm_mul, SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
  refine hasDerivAt_tsum
    (g := fun n v ↦ x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
      (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v)
    (g' := fun n v ↦ x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ (N + 1) *
      (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v)
    hb_sum (fun n v ↦ ?_) (fun n v ↦ ?_) ha_sum u
  · have hder := (SmoothPosRealQuot.hasDerivAt_expBasis γ hγ (natEquivInt n) v).const_mul
      (x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N)
    convert hder using 1; rw [pow_succ]; ring
  · rw [norm_mul, SmoothPosRealQuot.norm_logFun_expBasis, mul_one]

private lemma koethe_rapidlyDecreasing_iteratedDeriv (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (N : ℕ) (u : ℝ) :
    iteratedDeriv N (fun v ↦ ∑' n : ℕ, x n *
        (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v) u =
      ∑' n : ℕ, x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
        (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u := by
  induction N generalizing u with
  | zero => simp
  | succ N ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv N _ = _ from funext ih]
    exact (koethe_rapidlyDecreasing_hasDerivAt γ hγ x N u).deriv

private lemma koethe_rapidlyDecreasing_contDiff (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ ∑' n : ℕ, x n *
      (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v) := by
  have hstep : ∀ k N : ℕ, ContDiff ℝ k (fun v ↦ ∑' n : ℕ, x n *
      (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
      (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v) := fun k ↦ by
    induction k with
    | zero =>
      intro N
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u ↦
        (koethe_rapidlyDecreasing_hasDerivAt γ hγ x N u).continuousAt)
    | succ k ih =>
      intro N
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun u ↦ (koethe_rapidlyDecreasing_hasDerivAt γ hγ x N u).differentiableAt,
        by simp, ?_⟩
      rw [show deriv _ = _ from funext fun u ↦
        (koethe_rapidlyDecreasing_hasDerivAt γ hγ x N u).deriv]
      exact ih (N + 1)
  exact contDiff_infty.2 fun k ↦ by simpa using hstep k 0

/-- Canonical topological linear equivalence between `SmoothPosRealQuot γ hγ` and the rapidly
decreasing $\ell^1$-Köthe Fréchet space
`KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothPosRealQuotEquivRapidlyDecreasing (γ : ℝ) (hγ : 1 < γ) :
    SmoothPosRealQuot γ hγ ≃L[ℂ]
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
  let toLM : SmoothPosRealQuot γ hγ →ₗ[ℂ]
      KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { toFun := fun φ ↦
        ⟨fun n ↦ SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ, fun k ↦
          ⟨⟨fun n ↦ (rapidlyDecreasingMatrix n k : ℂ) *
              SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ,
            (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by
              simpa using
                ((summable_one_div_nat_add_one_sq.mul_left
                  ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
                    (SmoothPosRealQuot.seminorm 0 φ +
                      SmoothPosRealQuot.seminorm (k + 2) φ))).of_nonneg_of_le
                  (fun _ ↦ norm_nonneg _)
                  (fourierCoeff_rapidlyDecreasing_bound γ hγ k φ)))⟩,
            fun _ ↦ rfl⟩⟩
      map_add' := fun φ ψ ↦ KoetheSpace.ext_of_forall fun _ ↦ map_add _ φ ψ
      map_smul' := fun c φ ↦ KoetheSpace.ext_of_forall fun _ ↦ map_smul _ c φ }
  let invLM : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →ₗ[ℂ]
      SmoothPosRealQuot γ hγ :=
    { toFun := fun x ↦
        ⟨fun v ↦ ∑' n : ℕ, x n * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v,
          by exact koethe_rapidlyDecreasing_contDiff γ hγ x, fun v ↦ tsum_congr fun n ↦ by
            rw [(SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).periodic' v]⟩
      map_add' := fun x y ↦ by
        ext u
        have hx : Summable fun n : ℕ ↦ x n *
            (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u :=
          Summable.of_norm_bounded (koethe_rapidlyDecreasing_deriv_summable γ hγ x 0) fun n ↦ by
            rw [pow_zero, mul_one, norm_mul, SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
        have hy : Summable fun n : ℕ ↦ y n *
            (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u :=
          Summable.of_norm_bounded (koethe_rapidlyDecreasing_deriv_summable γ hγ y 0) fun n ↦ by
            rw [pow_zero, mul_one, norm_mul, SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
        change (∑' n : ℕ, (x n + y n) *
            (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) =
          (∑' n : ℕ, x n * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) +
          (∑' n : ℕ, y n * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u)
        simp_rw [add_mul]; exact hx.tsum_add hy
      map_smul' := fun c x ↦ by
        ext u
        change (∑' n : ℕ, (c * x n) *
            (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) =
          c * ∑' n : ℕ, x n * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u
        simp_rw [mul_assoc]; exact tsum_mul_left }
  have hcont_to : Continuous toLM :=
    WithSeminorms.continuous_of_isBounded SmoothPosRealQuot.withSeminorms
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
      toLM fun k ↦ by
      set S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
      have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      let C : ℝ := 2 * (4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) * S
      refine ⟨{0, k + 2}, ⟨C, by positivity⟩, fun φ ↦ ?_⟩
      change KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
          (toLM φ) ≤
        C * ({0, k + 2} : Finset ℕ).sup SmoothPosRealQuot.seminorm φ
      rw [KoetheSpace.seminorm_apply, lp_one_norm_eq_tsum]
      have hterm : ∀ n : ℕ,
          ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
            (toLM φ)) n‖ ≤
          ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
            (2 * ({0, k + 2} : Finset ℕ).sup SmoothPosRealQuot.seminorm φ)) *
            (1 / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
        have hw : (KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k (toLM φ)) n =
            (rapidlyDecreasingMatrix n k : ℂ) * (toLM φ) n :=
          KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k (toLM φ) n
        erw [hw]
        refine (fourierCoeff_rapidlyDecreasing_bound γ hγ k φ n).trans ?_
        have h0 := Seminorm.le_def.1 (Finset.le_sup (f := SmoothPosRealQuot.seminorm)
          (by simp : 0 ∈ ({0, k + 2} : Finset ℕ))) φ
        have hk2 := Seminorm.le_def.1 (Finset.le_sup (f := SmoothPosRealQuot.seminorm)
          (by simp : k + 2 ∈ ({0, k + 2} : Finset ℕ))) φ
        gcongr; linarith
      have hsum_l := (summable_one_div_nat_add_one_sq.mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hterm
      calc ∑' n : ℕ, _ ≤ ∑' n : ℕ, ((4 * max (Real.log γ / (2 * Real.pi)) 1) ^ (k + 2) *
              (2 * ({0, k + 2} : Finset ℕ).sup SmoothPosRealQuot.seminorm φ)) *
              (1 / ((n : ℝ) + 1) ^ 2) :=
            hsum_l.tsum_le_tsum hterm (summable_one_div_nat_add_one_sq.mul_left _)
        _ = C * ({0, k + 2} : Finset ℕ).sup SmoothPosRealQuot.seminorm φ := by
            rw [tsum_mul_left]; dsimp only [C, S]; ring
  have hcont_inv : Continuous invLM :=
    WithSeminorms.continuous_of_isBounded
      (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
      SmoothPosRealQuot.withSeminorms invLM fun N ↦ by
      have hT : 0 < Real.log γ := Real.log_pos hγ
      refine ⟨{N}, ⟨(2 * Real.pi / Real.log γ) ^ N, by positivity⟩, fun x ↦ ?_⟩
      rw [Seminorm.comp_apply, Finset.sup_singleton]
      change SmoothPosRealQuot.seminorm N (invLM x) ≤
        (2 * Real.pi / Real.log γ) ^ N *
          KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix N x
      rw [KoetheSpace.seminorm_apply, lp_one_norm_eq_tsum]
      refine SmoothPosRealQuot.seminorm_le_bound N _ (by positivity) fun u ↦ ?_
      change ‖iteratedDeriv N (fun v ↦ ∑' n : ℕ, x n *
          (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun v) u‖ ≤ _
      rw [koethe_rapidlyDecreasing_iteratedDeriv γ hγ x N u]
      have hst : Summable fun n : ℕ ↦ ‖x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
          (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u‖ :=
        (koethe_rapidlyDecreasing_deriv_summable γ hγ x N).congr fun n ↦ by
          rw [norm_mul _ ((SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u),
            SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
      have hle_n : ∀ n, ‖x n * (SmoothPosRealQuot.expFreq γ (natEquivInt n)) ^ N *
          (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u‖ ≤
          (2 * Real.pi / Real.log γ) ^ N * ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix N x) n‖ := fun n ↦ by
        rw [norm_mul, SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
        exact koethe_rapidlyDecreasing_freq_le γ hγ x N n
      calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, _ := norm_tsum_le_tsum_norm hst
        _ ≤ ∑' n : ℕ, (2 * Real.pi / Real.log γ) ^ N *
              ‖(KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
                rapidlyDecreasingMatrix N x) n‖ :=
            hst.tsum_le_tsum hle_n ((koethe_rapidlyDecreasing_lp_summable x N).mul_left _)
        _ = (2 * Real.pi / Real.log γ) ^ N * ∑' n : ℕ, _ := tsum_mul_left
  { toFun := toLM
    map_add' := toLM.map_add'
    map_smul' := toLM.map_smul'
    invFun := invLM
    left_inv := fun φ ↦ by
      ext u
      have hpt := SmoothPosRealQuot.hasSum_iteratedDeriv_fourier γ hγ 0 φ u
      simp only [iteratedDeriv_zero] at hpt
      change (∑' n : ℕ, SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ *
        (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u) = φ.logFun u
      rw [natEquivInt.tsum_eq (fun m : ℤ ↦ SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ *
        (SmoothPosRealQuot.expBasis γ hγ m).logFun u)]
      exact hpt.tsum_eq
    right_inv := fun x ↦ KoetheSpace.ext_of_forall fun n ↦ by
      have hT : 0 < Real.log γ := Real.log_pos hγ
      change SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) (invLM x) = x n
      rw [SmoothPosRealQuot.fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero]
      have hint_tsum : ∫ u in (0 : ℝ)..Real.log γ,
          fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) •
            (invLM x).logFun u =
          ∑' j : ℕ, ∫ u in (0 : ℝ)..Real.log γ,
            fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) •
              (x j * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)).logFun u) := by
        simp only [intervalIntegral.integral_of_le hT.le, smul_eq_mul]
        rw [show (fun u : ℝ ↦
            fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) *
              (invLM x).logFun u) =
            fun u : ℝ ↦ ∑' j : ℕ,
              fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) *
                (x j * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)).logFun u) from
          funext fun u ↦ tsum_mul_left.symm]
        refine (integral_tsum_of_summable_integral_norm (fun j ↦ ?_) ?_).symm
        · exact (((fourier _).continuous.comp (AddCircle.continuous_mk' _)).mul
            (continuous_const.mul ((SmoothPosRealQuot.expBasis γ hγ _).smooth 0).continuous)
            ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · refine ((koethe_rapidlyDecreasing_deriv_summable γ hγ x 0).mul_left (Real.log γ)
            ).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
          have hconst : ∀ u : ℝ,
              ‖fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) *
                (x j * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)).logFun u)‖ =
                ‖x j‖ :=
            fun u ↦ by
              rw [norm_mul, ← SmoothPosRealQuot.logFun_expBasis_eq_fourier γ hγ (-natEquivInt n) u,
                SmoothPosRealQuot.norm_logFun_expBasis, one_mul, norm_mul,
                SmoothPosRealQuot.norm_logFun_expBasis, mul_one]
          simp_rw [hconst]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT.le, sub_zero,
            pow_zero, mul_one]
      rw [hint_tsum, Complex.real_smul, ← tsum_mul_left]
      have hterm : ∀ j : ℕ, ((1 / Real.log γ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..Real.log γ,
          fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) •
            (x j * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)).logFun u) =
          if j = n then x n else 0 := fun j ↦ by
        have h1 : ((1 / Real.log γ : ℝ) : ℂ) * ∫ u in (0 : ℝ)..Real.log γ,
            fourier (T := Real.log γ) (-natEquivInt n) (u : AddCircle (Real.log γ)) •
              (x j * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)).logFun u) =
            x j * SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n)
              (SmoothPosRealQuot.expBasis γ hγ (natEquivInt j)) := by
          rw [SmoothPosRealQuot.fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero,
            Complex.real_smul, mul_left_comm, ← intervalIntegral.integral_const_mul (x j)]
          congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
          simp only [smul_eq_mul]; ring
        rw [h1, (isBiorthogonalSystem_iff.1 (SmoothPosRealQuot.isBiorthogonalSystem_expBasis γ hγ))]
        by_cases hjn : j = n
        · subst hjn; simp
        · have hne : natEquivInt n ≠ natEquivInt j := fun h ↦ hjn (natEquivInt.injective h).symm
          simp [hjn, hne]
      simp_rw [hterm]; exact tsum_ite_eq n (fun _ ↦ x n)
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }

@[simp]
theorem smoothPosRealQuotEquivRapidlyDecreasing_apply (γ : ℝ) (hγ : 1 < γ)
    (φ : SmoothPosRealQuot γ hγ) (n : ℕ) :
    smoothPosRealQuotEquivRapidlyDecreasing γ hγ φ n =
      SmoothPosRealQuot.fourierCoeffCLM γ hγ (natEquivInt n) φ :=
  rfl

@[simp]
theorem smoothPosRealQuotEquivRapidlyDecreasing_symm_apply (γ : ℝ) (hγ : 1 < γ)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (u : ℝ) :
    ((smoothPosRealQuotEquivRapidlyDecreasing γ hγ).symm x).logFun u =
      ∑' n : ℕ, x n * (SmoothPosRealQuot.expBasis γ hγ (natEquivInt n)).logFun u :=
  rfl

/-- `SmoothPosRealQuot γ hγ` is a nuclear Fréchet space over `ℂ`. -/
theorem isNuclearSpace_smoothPosRealQuot (γ : ℝ) (hγ : 1 < γ) :
    IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) := by
  have : IsNuclearSpace ℂ (KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :=
    (KoetheSpace.isNuclearSpace_rapidlyDecreasing ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).2.1
  exact IsNuclearSpace.of_continuousLinearEquiv (smoothPosRealQuotEquivRapidlyDecreasing γ hγ)

private lemma strongDual_smoothPosRealQuot_tail_le (γ : ℝ) (hγ : 1 < γ)
    (u : StrongDual ℂ (SmoothPosRealQuot γ hγ))
    {s_u : Finset ℕ} {C_u : ℝ≥0} {N₀ : ℕ} (hN₀ : ∀ j ∈ s_u, j ≤ N₀)
    (hC_u : ∀ φ : SmoothPosRealQuot γ hγ,
      ‖u φ‖ ≤ (C_u : ℝ) * (s_u.sup SmoothPosRealQuot.seminorm) φ)
    {B : Set (SmoothPosRealQuot γ hγ)}
    {M00 M02 M₀ M₂ : ℝ}
    (hM00 : ∀ φ ∈ B, SmoothPosRealQuot.seminorm 0 φ < M00)
    (hM02 : ∀ φ ∈ B, SmoothPosRealQuot.seminorm 2 φ < M02)
    (hM₀ : ∀ φ ∈ B, SmoothPosRealQuot.seminorm N₀ φ < M₀)
    (hM₂ : ∀ φ ∈ B, SmoothPosRealQuot.seminorm (N₀ + 2) φ < M₂)
    {φ : SmoothPosRealQuot γ hγ} (hφB : φ ∈ B) (m : ℤ) :
    ‖u (SmoothPosRealQuot.expBasis γ hγ m) * SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ ≤
      ((C_u : ℝ) * ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) +
        (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂))) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hsem_exp : (s_u.sup SmoothPosRealQuot.seminorm) (SmoothPosRealQuot.expBasis γ hγ m) ≤
      1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ :=
    Seminorm.finset_sup_apply_le (by positivity) fun j hj ↦ by
      rw [SmoothPosRealQuot.seminorm_expBasis]
      set r : ℝ := 2 * Real.pi * |(m : ℝ)| / Real.log γ
      rcases le_total r 1 with hr1 | h1r
      · linarith [pow_le_one₀ (n := j) (by positivity : 0 ≤ r) hr1,
          pow_nonneg (by positivity : 0 ≤ r) N₀]
      · have hpow : r ^ j ≤ r ^ N₀ := pow_le_pow_right₀ h1r (hN₀ j hj)
        linarith
  rw [norm_mul]
  have hu_m : ‖u (SmoothPosRealQuot.expBasis γ hγ m)‖ ≤
      (C_u : ℝ) * (1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀) :=
    (hC_u _).trans (mul_le_mul_of_nonneg_left hsem_exp C_u.coe_nonneg)
  have hfc0 : ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * 1 ≤
      (M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
    have h0 := SmoothPosRealQuot.norm_fourierCoeff_mul_seminorm_expBasis_le γ hγ 0 m φ
    rw [SmoothPosRealQuot.seminorm_expBasis, pow_zero] at h0
    exact h0.trans (by have := (hM00 φ hφB).le; have := (hM02 φ hφB).le; gcongr)
  have hfcN : ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ *
      (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀ ≤
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
    have hN := SmoothPosRealQuot.norm_fourierCoeff_mul_seminorm_expBasis_le γ hγ N₀ m φ
    rw [SmoothPosRealQuot.seminorm_expBasis] at hN
    exact hN.trans (by have := (hM₀ φ hφB).le; have := (hM₂ φ hφB).le; gcongr)
  calc ‖u (SmoothPosRealQuot.expBasis γ hγ m)‖ *
        ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖
      ≤ ((C_u : ℝ) * (1 + (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀)) *
          ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ := by gcongr
    _ = (C_u : ℝ) * (‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ * 1 +
          ‖SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ‖ *
            (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N₀) := by ring
    _ ≤ (C_u : ℝ) * ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) *
            ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ +
          (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂) *
            ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hfc0 hfcN) C_u.coe_nonneg
    _ = _ := by ring

private lemma norm_sub_sum_compl_lt {s : Finset ℤ} {c f : ℤ → ℂ} {sum_val : ℂ}
    {K ε : ℝ} (hhas : HasSum (fun m ↦ c m * f m) sum_val)
    (hsumm : Summable fun m : ℤ ↦ K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹)
    (hterm : ∀ m : ℤ, ‖c m * f m‖ ≤ K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹)
    (hs : ∑' m : ↑((s : Set ℤ)ᶜ), K * ((1 : ℝ) + (m.1 : ℝ) ^ 2)⁻¹ < ε) :
    ‖(∑ m ∈ s, c m * f m) - sum_val‖ < ε := by
  have hdiff : (∑ m ∈ s, c m * f m) - sum_val =
      -(∑' m : ↑((s : Set ℤ)ᶜ), c m.1 * f m.1) := by
    have hsp := hhas.summable.sum_add_tsum_compl (s := s)
    rw [hhas.tsum_eq] at hsp
    apply eq_neg_of_add_eq_zero_left
    rw [sub_add_eq_add_sub, hsp, sub_self]
  rw [hdiff, norm_neg]
  have hsn : Summable fun m : ↑((s : Set ℤ)ᶜ) ↦ ‖c m.1 * f m.1‖ :=
    (hsumm.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ hterm m.1
  have hle1 : ‖∑' m : ↑((s : Set ℤ)ᶜ), c m.1 * f m.1‖ ≤
      ∑' m : ↑((s : Set ℤ)ᶜ), ‖c m.1 * f m.1‖ := norm_tsum_le_tsum_norm hsn
  have hle2 : ∑' m : ↑((s : Set ℤ)ᶜ), ‖c m.1 * f m.1‖ ≤
      ∑' m : ↑((s : Set ℤ)ᶜ), K * ((1 : ℝ) + (m.1 : ℝ) ^ 2)⁻¹ :=
    hsn.tsum_le_tsum (fun m ↦ hterm m.1) (hsumm.subtype _)
  exact (hle1.trans hle2).trans_lt hs

private lemma strongDual_smoothPosRealQuot_tsum_tail_lt (γ : ℝ) (hγ : 1 < γ)
    (u : StrongDual ℂ (SmoothPosRealQuot γ hγ))
    {s_u : Finset ℕ} {C_u : ℝ≥0} {N₀ : ℕ} (hN₀ : ∀ j ∈ s_u, j ≤ N₀)
    (hC_u : ∀ φ : SmoothPosRealQuot γ hγ,
      ‖u φ‖ ≤ (C_u : ℝ) * (s_u.sup SmoothPosRealQuot.seminorm) φ)
    {B : Set (SmoothPosRealQuot γ hγ)}
    {M00 M02 M₀ M₂ K : ℝ}
    (hM00 : ∀ φ ∈ B, SmoothPosRealQuot.seminorm 0 φ < M00)
    (hM02 : ∀ φ ∈ B, SmoothPosRealQuot.seminorm 2 φ < M02)
    (hM₀ : ∀ φ ∈ B, SmoothPosRealQuot.seminorm N₀ φ < M₀)
    (hM₂ : ∀ φ ∈ B, SmoothPosRealQuot.seminorm (N₀ + 2) φ < M₂)
    (hK : K = (C_u : ℝ) * ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) +
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂)))
    {ε : ℝ} {s : Finset ℤ}
    (hs : ∑' m : ↑((s : Set ℤ)ᶜ), K * ((1 : ℝ) + (m.1 : ℝ) ^ 2)⁻¹ < ε)
    {φ : SmoothPosRealQuot γ hγ} (hφB : φ ∈ B) :
    ‖((∑ m ∈ s, SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m u •
        SmoothPosRealQuot.fourierCoeffCLM γ hγ m) - u) φ‖ < ε := by
  have hsumm : Summable fun m : ℤ ↦ K * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
    summable_inv_one_add_sq_int.mul_left K
  have hu_has : HasSum (fun m : ℤ ↦ u (SmoothPosRealQuot.expBasis γ hγ m) *
      SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ) (u φ) :=
    (u.hasSum ((SmoothPosRealQuot.isAbsoluteSchauderBasis_expBasis γ hγ).1.2 φ)).congr_fun
      fun m ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hsum_eval : ∀ t : Finset ℤ,
      (∑ m ∈ t, SmoothPosRealQuot.evalExpBasisDualCLM γ hγ m u •
        SmoothPosRealQuot.fourierCoeffCLM γ hγ m) φ =
        ∑ m ∈ t, u (SmoothPosRealQuot.expBasis γ hγ m) *
          SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons m s' _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, smul_eq_mul,
        SmoothPosRealQuot.evalExpBasisDualCLM_apply, ih]
  rw [sub_apply, hsum_eval s]
  refine norm_sub_sum_compl_lt hu_has hsumm (fun m ↦ ?_) hs
  rw [hK]
  exact strongDual_smoothPosRealQuot_tail_le γ hγ u hN₀ hC_u hM00 hM02 hM₀ hM₂ hφB m

/-- The biorthogonal system `(fourierCoeffCLM γ hγ, evalExpBasisDualCLM γ hγ)` is an unconditional
Schauder basis of `StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
theorem isUnconditionalSchauderBasis_strongDual_smoothPosRealQuot (γ : ℝ) (hγ : 1 < γ) :
    IsUnconditionalSchauderBasis
      (SmoothPosRealQuot.fourierCoeffCLM γ hγ)
      (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ) := by
  refine ⟨isBiorthogonalSystem_iff.2 fun m n ↦ ?_, fun u ↦ ?_⟩
  · simp only [SmoothPosRealQuot.evalExpBasisDualCLM_apply]
    have h := (isBiorthogonalSystem_iff.1
      (SmoothPosRealQuot.isBiorthogonalSystem_expBasis γ hγ)) n m
    by_cases hmn : m = n
    · subst hmn; simpa using h
    · simp only [hmn, ↓reduceIte, h, Ne.symm hmn]
  · obtain ⟨s_u, C_u, -, hC_u⟩ := Seminorm.bound_of_continuous SmoothPosRealQuot.withSeminorms
      ((normSeminorm ℂ ℂ).comp u.toLinearMap) (continuous_norm.comp u.continuous)
    let N₀ : ℕ := s_u.sup id
    have hN₀ : ∀ j ∈ s_u, j ≤ N₀ := fun j hj ↦ Finset.le_sup (f := id) hj
    rw [HasSum, ← tendsto_sub_nhds_zero_iff,
      (ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).tendsto_right_iff]
    rintro ⟨B, ε⟩ ⟨hB_bdd, hε⟩
    obtain ⟨M₀, -, hM₀⟩ :=
      (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) N₀
    obtain ⟨M₂, -, hM₂⟩ :=
      (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) (N₀ + 2)
    obtain ⟨M00, -, hM00⟩ :=
      (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 0
    obtain ⟨M02, -, hM02⟩ :=
      (SmoothPosRealQuot.withSeminorms.isVonNBounded_iff_seminorm_bounded.1 hB_bdd) 2
    let K : ℝ := (C_u : ℝ) * ((M00 + (Real.log γ / (2 * Real.pi)) ^ 2 * M02) +
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ 2 * M₂))
    have hsumm := summable_inv_one_add_sq_int.mul_left K
    filter_upwards [(tendsto_tail_compl hsumm).eventually (Iio_mem_nhds hε)] with s hs
    intro φ hφB
    rw [Metric.mem_ball, dist_zero_right]
    exact strongDual_smoothPosRealQuot_tsum_tail_lt γ hγ u hN₀ hC_u hM00 hM02 hM₀ hM₂ rfl hs hφB

end SmoothPosRealQuotSection

end PeriodicSchauder.Sec4_2_2
