module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.BesselPotential
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Dynamics.Torus.Automorphism
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Reproducing Kernel Structure and Composition Operators for Periodic Bessel Sobolev Spaces

RKHS realization and continuous Koopman composition operators on `PeriodicBesselSobolev d L s`
and `PeriodicBesselSobolevRKHS d L s`: Fourier inversion and `toContinuousMap_injective` for
`s > d / 2`, continuous evaluation `evalCLM`, `PeriodicBesselSobolev.rkhs`,
`ofPeriodicBesselSobolevₗᵢ`, Koopman pullbacks for translations, unimodular integer matrices,
and affine toral diffeomorphisms, and feature-map adjoints.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

namespace PeriodicBesselSobolev

/-! ### 1. Fourier Inversion and Injectivity of `toContinuousMap` -/
section FourierInversion

variable {d : ℕ} {L s : ℝ}

private def singleCosMode (k₀ : Fin d → ℤ) (a : ℝ) : PeriodicBesselSobolev d L s where
  cosCoeff k := if k = k₀ ∨ k = -k₀ then a else 0
  sinCoeff _ := 0
  mem := (memPeriodicBesselSobolev_iff L s _ _).2
    ⟨fun k ↦ by simp only [neg_eq_iff_eq_neg, neg_neg, or_comm], fun _ ↦ neg_zero.symm,
     summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
       simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2]⟩

@[simp] private theorem singleCosMode_cosCoeff (k₀ : Fin d → ℤ) (a : ℝ) (k : Fin d → ℤ) :
    (singleCosMode (L := L) (s := s) k₀ a).cosCoeff k =
      if k = k₀ ∨ k = -k₀ then a else 0 := by rfl

/-- `PeriodicBesselSobolev d L s` is nontrivial for every `d`, `L`, and `s`. -/
instance instNontrivial : Nontrivial (PeriodicBesselSobolev d L s) :=
  ⟨⟨0, singleCosMode 0 1, fun h ↦ by
    have hc := congrArg (fun v : PeriodicBesselSobolev d L s ↦ v.cosCoeff 0) h
    simp [singleCosMode_cosCoeff] at hc⟩⟩

private theorem one_add_periodicFreqSq_rpow_pos' (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

private theorem mFourier_re_sq_add_im_sq {ι : Type*} [Fintype ι] (k : ι → ℤ)
    (v : UnitAddTorus ι) : (mFourier k v).re ^ 2 + (mFourier k v).im ^ 2 = 1 := by
  have hn : ‖mFourier k v‖ ^ 2 = 1 := by rw [norm_mFourier_apply]; norm_num
  rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hn

private theorem summable_sqrt_coeff_sq [hL : Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦ Real.sqrt (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt ((1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
  let b : (Fin d → ℤ) → ℝ := fun k ↦ Real.sqrt ((1 + periodicFreqSq L k) ^ (-s))
  have ha2 : Summable fun k ↦ a k ^ 2 := u.summable_weighted_sq.congr fun k ↦
    (Real.sq_sqrt (mul_nonneg (one_add_periodicFreqSq_rpow_pos' L s k).le (by positivity))).symm
  have hb2 : Summable fun k ↦ b k ^ 2 :=
    (summable_inv_one_add_periodicFreqSq_rpow hL.out hs).congr fun k ↦
      (Real.sq_sqrt (one_add_periodicFreqSq_rpow_pos' L (-s) k).le).symm
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
    ((ha2.add hb2).div_const 2)
  have hinv : (1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ (-s) = 1 := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)),
      add_neg_cancel, Real.rpow_zero]
  rw [show Real.sqrt (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) = a k * b k by
    rw [← Real.sqrt_mul (mul_nonneg (one_add_periodicFreqSq_rpow_pos' L s k).le (by positivity)),
      mul_right_comm, hinv, one_mul]]
  nlinarith [sq_nonneg (a k - b k)]

private theorem abs_trigMode_le (c sCoeff : ℝ) (z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    |c * z.re - sCoeff * z.im| ≤ Real.sqrt (c ^ 2 + sCoeff ^ 2) :=
  Real.le_sqrt_of_sq_le <| by rw [sq_abs]; nlinarith [sq_nonneg (c * z.im + sCoeff * z.re), hz]

private theorem torusCoeff_toContinuousMap_pair [hL : Fact (0 < L)] {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : PeriodicBesselSobolev d L s) (k₀ : Fin d → ℤ) :
    ((torusCosCoeff (⇑(toContinuousMap hs u)) k₀ : ℝ) : ℂ) +
        ((torusSinCoeff (⇑(toContinuousMap hs u)) k₀ : ℝ) : ℂ) * I =
      (u.cosCoeff k₀ : ℂ) + (u.sinCoeff k₀ : ℂ) * I := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ := fun k x ↦
    mFourier (-k₀) x *
      ((u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im : ℝ) : ℂ)
  have hF_int (k : Fin d → ℤ) : Integrable (F k) volume :=
    Continuous.integrable_of_hasCompactSupport (by dsimp [F]; fun_prop) (.of_compactSpace _)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (integral_mono (hF_int k).norm (integrable_const _) fun x ↦ by
        dsimp [F]; rw [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_trigMode_le _ _ _ (mFourier_re_sq_add_im_sq k x)).trans_eq (by simp))
      (summable_sqrt_coeff_sq hs u)
  have hpt_sum (x : UnitAddTorus (Fin d)) :
      ∑' k : Fin d → ℤ, F k x = mFourier (-k₀) x * ((toContinuousMap hs u x : ℝ) : ℂ) := by
    have hg : Summable fun k : Fin d → ℤ ↦
        u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im :=
      Summable.of_abs <| Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ abs_trigMode_le _ _ _ (mFourier_re_sq_add_im_sq k x))
        (summable_sqrt_coeff_sq hs u)
    let Lmul : ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℂ ℂ (mFourier (-k₀) x)).restrictScalars ℝ ∘L Complex.ofRealCLM
    simpa only [F, Function.comp_def, show ∀ r : ℝ, Lmul r = mFourier (-k₀) x * (r : ℂ) from
      fun _ ↦ rfl, toContinuousMap_apply] using (hg.hasSum.map Lmul Lmul.continuous).tsum_eq
  have hint_k (k : Fin d → ℤ) : ∫ x : UnitAddTorus (Fin d), F k x =
      (if k = k₀ then ((u.cosCoeff k : ℂ) + (u.sinCoeff k : ℂ) * I) / 2 else 0) +
        (if k = -k₀ then ((u.cosCoeff k : ℂ) - (u.sinCoeff k : ℂ) * I) / 2 else 0) := by
    simp_rw [show ∀ x, F k x =
        (((u.cosCoeff k : ℂ) + (u.sinCoeff k : ℂ) * I) / 2) * mFourier (k - k₀) x +
          (((u.cosCoeff k : ℂ) - (u.sinCoeff k : ℂ) * I) / 2) * mFourier (-k - k₀) x from
      fun x ↦ by dsimp [F]; rw [sub_eq_add_neg k k₀, sub_eq_add_neg (-k) k₀, mFourier_add,
        mFourier_add]; apply Complex.ext <;> simp [mFourier_neg] <;> ring]
    rw [integral_add
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
      integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier]
    simp only [sub_eq_zero, neg_eq_iff_eq_neg]; split_ifs <;> ring
  have hint_c (g : UnitAddTorus (Fin d) → ℝ) (hg : Continuous g) :
      Integrable (fun x ↦ g x * toContinuousMap hs u x) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [torusCosCoeff_def, torusSinCoeff_def]; simp only [smul_eq_mul]
  change (Complex.ofRealCLM (∫ x, (mFourier (-k₀) x).re * toContinuousMap hs u x) : ℂ) +
    (Complex.ofRealCLM (∫ x, (mFourier (-k₀) x).im * toContinuousMap hs u x) : ℂ) * I = _
  rw [← Complex.ofRealCLM.integral_comp_comm (hint_c _ (by fun_prop)),
    ← Complex.ofRealCLM.integral_comp_comm (hint_c _ (by fun_prop)), ← integral_mul_const,
    ← integral_add (Complex.ofRealCLM.integrable_comp (hint_c _ (by fun_prop)))
      ((Complex.ofRealCLM.integrable_comp (hint_c _ (by fun_prop))).mul_const I),
    show (∫ x : UnitAddTorus (Fin d),
        (Complex.ofRealCLM ((mFourier (-k₀) x).re * toContinuousMap hs u x) : ℂ) +
          (Complex.ofRealCLM ((mFourier (-k₀) x).im * toContinuousMap hs u x) : ℂ) * I) =
      ∑' k : Fin d → ℤ, ∫ x : UnitAddTorus (Fin d), F k x from by
        rw [hswap]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [hpt_sum x]; apply Complex.ext <;> simp)]
  simp_rw [hint_k]
  rw [(summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp_all).tsum_add
      (summable_of_ne_finset_zero (s := {-k₀}) fun k hk ↦ by simp_all),
    tsum_ite_eq, tsum_ite_eq, u.cosCoeff_neg k₀, u.sinCoeff_neg k₀]
  apply Complex.ext <;> simp

/-- Integrating `toContinuousMap hs u` against the cosine character recovers `u.cosCoeff k₀`. -/
theorem torusCosCoeff_toContinuousMap [hL : Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) (k₀ : Fin d → ℤ) :
    torusCosCoeff (⇑(toContinuousMap hs u)) k₀ = u.cosCoeff k₀ := by
  simpa using congrArg Complex.re (torusCoeff_toContinuousMap_pair hs u k₀)

/-- Integrating `toContinuousMap hs u` against the sine character recovers `u.sinCoeff k₀`. -/
theorem torusSinCoeff_toContinuousMap [hL : Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) (k₀ : Fin d → ℤ) :
    torusSinCoeff (⇑(toContinuousMap hs u)) k₀ = u.sinCoeff k₀ := by
  simpa using congrArg Complex.im (torusCoeff_toContinuousMap_pair hs u k₀)

/-- **Injectivity of the supercritical Sobolev embedding** `toContinuousMap hs` for `s > d / 2`. -/
theorem toContinuousMap_injective [hL : Fact (0 < L)] {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Function.Injective (toContinuousMap (d := d) (L := L) hs) := fun u v huv ↦ by
  ext k <;> simp only [← torusCosCoeff_toContinuousMap hs u k,
    ← torusCosCoeff_toContinuousMap hs v k,
    ← torusSinCoeff_toContinuousMap hs u k, ← torusSinCoeff_toContinuousMap hs v k, huv]

end FourierInversion

/-! ### 2. Continuous Evaluation Functional and RKHS Structure -/
section EvaluationAndRKHS

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Continuous point evaluation functional `u ↦ toContinuousMap hs u x` for `s > d / 2`. -/
def evalCLM (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolev d L s →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).comp (toContinuousMap hs)

/-- Definitional unfolding of `PeriodicBesselSobolev.evalCLM`. -/
theorem evalCLM_def (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d)) :
    evalCLM (d := d) (L := L) hs x =
      (ContinuousMap.evalCLM ℝ x).comp (toContinuousMap hs) := by rfl

/-- Pointwise evaluation of `PeriodicBesselSobolev.evalCLM`. -/
@[simp, grind =]
theorem evalCLM_apply (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) : evalCLM hs x u = toContinuousMap hs u x := by rfl

/-- Pointwise evaluation bound in `PeriodicBesselSobolev d L s` for `s > d / 2`. -/
theorem abs_evalCLM_le (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) :
    |evalCLM hs x u| ≤ (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) * ‖u‖ := by
  rw [evalCLM_apply, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (toContinuousMap hs u) x).trans
    (norm_toContinuousMap_le hs u)

/-- Operator norm bound for the point evaluation functional `evalCLM hs x`. -/
theorem norm_evalCLM_le (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d)) :
    ‖evalCLM (d := d) (L := L) hs x‖ ≤ (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
    rw [Real.norm_eq_abs]; exact abs_evalCLM_le hs x u

/-- Explicit `RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ` structure. -/
@[instance_reducible] def rkhs (hs : (d : ℝ) / 2 < s) :
    RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ :=
  ⟨ContinuousLinearMap.pi (evalCLM hs),
    fun _ _ huv ↦ toContinuousMap_injective hs (DFunLike.ext' huv)⟩

/-- Definitional formula for `RKHS.coeCLM` under `PeriodicBesselSobolev.rkhs`. -/
theorem rkhs_coeCLM_def (hs : (d : ℝ) / 2 < s) :
    let : RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ := rkhs hs
    RKHS.coeCLM ℝ (H := PeriodicBesselSobolev d L s) =
      ContinuousLinearMap.pi (evalCLM hs) := by rfl

/-- Pointwise evaluation under `PeriodicBesselSobolev.rkhs` agrees with `toContinuousMap`. -/
theorem rkhs_apply (hs : (d : ℝ) / 2 < s) (u : PeriodicBesselSobolev d L s)
    (x : UnitAddTorus (Fin d)) :
    let : RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ := rkhs hs
    u x = toContinuousMap hs u x := by rfl

private theorem norm_featureMap_le_of_bound {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (u : H) (x : X), |u x| ≤ C * ‖u‖) (x : X) : ‖RKHS.featureMap H x‖ ≤ C := by
  set φ : H := RKHS.featureMap H x
  refine (eq_or_lt_of_le (norm_nonneg φ)).elim (· ▸ hC) fun hpos ↦
    le_of_mul_le_mul_right ?_ hpos
  rw [← sq, ← real_inner_self_eq_norm_sq, RKHS.featureMap_inner]
  exact (le_abs_self (φ x)).trans (hbound φ x)

/-- Explicit Hilbert norm bound on `RKHS.featureMap` in `PeriodicBesselSobolev d L s`. -/
theorem norm_featureMap_le (hs : (d : ℝ) / 2 < s) (x : UnitAddTorus (Fin d)) :
    let : RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ := rkhs hs
    ‖RKHS.featureMap (PeriodicBesselSobolev d L s) x‖ ≤ (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) :=
  let : RKHS ℝ (PeriodicBesselSobolev d L s) (UnitAddTorus (Fin d)) ℝ := rkhs hs
  norm_featureMap_le_of_bound (by positivity) (fun u y ↦ abs_evalCLM_le hs y u) x

end EvaluationAndRKHS

end PeriodicBesselSobolev

/-- Reproducing-kernel realization of `PeriodicBesselSobolev d L s` with `FunLike` coercion. -/
@[ext]
structure PeriodicBesselSobolevRKHS (d : ℕ) (L s : ℝ) where
  /-- The underlying `PeriodicBesselSobolev d L s` element. -/
  toBessel : PeriodicBesselSobolev d L s

namespace PeriodicBesselSobolevRKHS

section AlgebraicInstances

variable {d : ℕ} {L s : ℝ}

instance instZero : Zero (PeriodicBesselSobolevRKHS d L s) := ⟨⟨0⟩⟩

instance instAdd : Add (PeriodicBesselSobolevRKHS d L s) := ⟨fun u v ↦ ⟨u.toBessel + v.toBessel⟩⟩

instance instNeg : Neg (PeriodicBesselSobolevRKHS d L s) := ⟨fun u ↦ ⟨-u.toBessel⟩⟩

instance instSub : Sub (PeriodicBesselSobolevRKHS d L s) := ⟨fun u v ↦ ⟨u.toBessel - v.toBessel⟩⟩

instance instSMulNat : SMul ℕ (PeriodicBesselSobolevRKHS d L s) := ⟨fun n u ↦ ⟨n • u.toBessel⟩⟩

instance instSMulInt : SMul ℤ (PeriodicBesselSobolevRKHS d L s) := ⟨fun n u ↦ ⟨n • u.toBessel⟩⟩

instance instSMulReal : SMul ℝ (PeriodicBesselSobolevRKHS d L s) := ⟨fun c u ↦ ⟨c • u.toBessel⟩⟩

/-- Underlying Bessel Sobolev element of `0`. -/
@[simp] theorem toBessel_zero : (0 : PeriodicBesselSobolevRKHS d L s).toBessel = 0 := rfl

/-- Underlying Bessel Sobolev element of `u + v`. -/
@[simp] theorem toBessel_add (u v : PeriodicBesselSobolevRKHS d L s) :
    (u + v).toBessel = u.toBessel + v.toBessel := rfl

/-- Underlying Bessel Sobolev element of `-u`. -/
@[simp] theorem toBessel_neg (u : PeriodicBesselSobolevRKHS d L s) :
    (-u).toBessel = -u.toBessel := rfl

/-- Underlying Bessel Sobolev element of `u - v`. -/
@[simp] theorem toBessel_sub (u v : PeriodicBesselSobolevRKHS d L s) :
    (u - v).toBessel = u.toBessel - v.toBessel := rfl

/-- Underlying Bessel Sobolev element of `c • u`. -/
@[simp] theorem toBessel_smul (c : ℝ) (u : PeriodicBesselSobolevRKHS d L s) :
    (c • u).toBessel = c • u.toBessel := rfl

/-- Injectivity of `PeriodicBesselSobolevRKHS.toBessel`. -/
theorem toBessel_injective : Function.Injective (toBessel (d := d) (L := L) (s := s)) :=
  fun _ _ h ↦ PeriodicBesselSobolevRKHS.ext h

instance instAddCommGroup : AddCommGroup (PeriodicBesselSobolevRKHS d L s) :=
  fast_instance% toBessel_injective.addCommGroup _ toBessel_zero toBessel_add toBessel_neg
    toBessel_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (PeriodicBesselSobolevRKHS d L s) :=
  fast_instance% toBessel_injective.module ℝ
    { toFun := toBessel, map_zero' := toBessel_zero, map_add' := toBessel_add } toBessel_smul

instance instNontrivial : Nontrivial (PeriodicBesselSobolevRKHS d L s) :=
  let ⟨a, b, hab⟩ := (inferInstance : Nontrivial (PeriodicBesselSobolev d L s))
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg toBessel h)⟩⟩

end AlgebraicInstances

section HilbertAndRKHS

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Inner product core transferred isometrically from `PeriodicBesselSobolev d L s`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (PeriodicBesselSobolevRKHS d L s) where
  inner u v := ⟪u.toBessel, v.toBessel⟫_ℝ; conj_inner_symm _ _ := by simp [real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite _ hu := toBessel_injective (inner_self_eq_zero.mp hu)
  add_left _ _ _ := inner_add_left _ _ _; smul_left _ _ _ := inner_smul_left _ _ _

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicBesselSobolevRKHS d L s) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicBesselSobolevRKHS d L s) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Norm on `PeriodicBesselSobolevRKHS d L s` equals `‖u.toBessel‖`. -/
@[simp] theorem norm_toBessel (u : PeriodicBesselSobolevRKHS d L s) : ‖u.toBessel‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl

/-- Inner product on `PeriodicBesselSobolevRKHS d L s` equals `⟪u.toBessel, v.toBessel⟫_ℝ`. -/
@[simp] theorem inner_toBessel (u v : PeriodicBesselSobolevRKHS d L s) :
    ⟪u.toBessel, v.toBessel⟫_ℝ = ⟪u, v⟫_ℝ := rfl

variable (d L s) in
/-- Canonical linear isometric equivalence
`PeriodicBesselSobolev d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolevRKHS d L s`. -/
def ofPeriodicBesselSobolevₗᵢ :
    PeriodicBesselSobolev d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolevRKHS d L s where
  toFun u := ⟨u⟩; invFun u := u.toBessel; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' u := (norm_toBessel ⟨u⟩).symm

/-- `toBessel` of `ofPeriodicBesselSobolevₗᵢ` is the identity. -/
@[simp] theorem toBessel_ofPeriodicBesselSobolevₗᵢ (u : PeriodicBesselSobolev d L s) :
    (ofPeriodicBesselSobolevₗᵢ d L s u).toBessel = u := by rfl

/-- `ofPeriodicBesselSobolevₗᵢ` of `u.toBessel` is `u`. -/
@[simp] theorem ofPeriodicBesselSobolevₗᵢ_toBessel (u : PeriodicBesselSobolevRKHS d L s) :
    ofPeriodicBesselSobolevₗᵢ d L s u.toBessel = u := by rfl

instance instCompleteSpace : CompleteSpace (PeriodicBesselSobolevRKHS d L s) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    let ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
      ((ofPeriodicBesselSobolevₗᵢ d L s).symm.isometry.uniformContinuous.comp_cauchySeq hu)
    ⟨(ofPeriodicBesselSobolevₗᵢ d L s) v, by
      convert ((ofPeriodicBesselSobolevₗᵢ d L s).continuous.tendsto v).comp hv; ext1 n; rfl⟩

variable (d L s) in
/-- Continuous point evaluation functional on `PeriodicBesselSobolevRKHS d L s` for `s > d / 2`. -/
def evalCLM [hs : Fact ((d : ℝ) / 2 < s)] (x : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolevRKHS d L s →L[ℝ] ℝ :=
  (PeriodicBesselSobolev.evalCLM hs.out x).comp
    (ofPeriodicBesselSobolevₗᵢ d L s).symm.toLinearIsometry.toContinuousLinearMap

variable (d L s) in
/-- Pointwise evaluation of `PeriodicBesselSobolevRKHS.evalCLM`. -/
@[simp, grind =] theorem evalCLM_apply [hs : Fact ((d : ℝ) / 2 < s)]
    (x : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolevRKHS d L s) :
    evalCLM d L s x u = PeriodicBesselSobolev.toContinuousMap Fact.out u.toBessel x := by rfl

variable (d L s) in
/-- Canonical `RKHS` instance on `PeriodicBesselSobolevRKHS d L s` for `s > d / 2`. -/
instance instRKHS [hs : Fact ((d : ℝ) / 2 < s)] :
    RKHS ℝ (PeriodicBesselSobolevRKHS d L s) (UnitAddTorus (Fin d)) ℝ :=
  ⟨ContinuousLinearMap.pi (evalCLM d L s), fun _ _ huv ↦ toBessel_injective
    (PeriodicBesselSobolev.toContinuousMap_injective hs.out (by ext x; exact congrFun huv x))⟩

variable (d L s) in
/-- Pointwise evaluation of `u : PeriodicBesselSobolevRKHS d L s` agrees with `toContinuousMap`. -/
@[grind =] theorem coe_apply [hs : Fact ((d : ℝ) / 2 < s)]
    (u : PeriodicBesselSobolevRKHS d L s) (x : UnitAddTorus (Fin d)) :
    u x = PeriodicBesselSobolev.toContinuousMap Fact.out u.toBessel x := evalCLM_apply d L s x u

variable (d L s) in
/-- `RKHS.eval (PeriodicBesselSobolevRKHS d L s) x` coincides with `evalCLM x`. -/
@[simp] theorem rkhs_eval_eq_evalCLM [hs : Fact ((d : ℝ) / 2 < s)] (x : UnitAddTorus (Fin d)) :
    RKHS.eval (PeriodicBesselSobolevRKHS d L s) x = evalCLM d L s x := by
  ext u; simp [coe_apply d L s]

variable (d L s) in
/-- Every element of `PeriodicBesselSobolevRKHS d L s` (`s > d / 2`) is continuous. -/
theorem continuous [hs : Fact ((d : ℝ) / 2 < s)]
    (u : PeriodicBesselSobolevRKHS d L s) : Continuous (u : UnitAddTorus (Fin d) → ℝ) := by
  convert (PeriodicBesselSobolev.toContinuousMap Fact.out u.toBessel).continuous
  ext x; exact coe_apply d L s u x

variable (d L s) in
/-- Pointwise Sobolev evaluation bound in `PeriodicBesselSobolevRKHS d L s` for `s > d / 2`. -/
theorem abs_apply_le [hs : Fact ((d : ℝ) / 2 < s)]
    (u : PeriodicBesselSobolevRKHS d L s) (x : UnitAddTorus (Fin d)) :
    |u x| ≤ (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) * ‖u‖ :=
  (coe_apply d L s u x).symm ▸ (norm_toBessel u).symm ▸
    PeriodicBesselSobolev.abs_evalCLM_le Fact.out x u.toBessel

variable (d L s) in
/-- Explicit Hilbert norm bound on `RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x`. -/
theorem norm_featureMap_le [hs : Fact ((d : ℝ) / 2 < s)] (x : UnitAddTorus (Fin d)) :
    ‖RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x‖ ≤ (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) :=
  PeriodicBesselSobolev.norm_featureMap_le_of_bound (by positivity)
    (fun u y ↦ abs_apply_le d L s u y) x

end HilbertAndRKHS

end PeriodicBesselSobolevRKHS

/-! ### 3. Composition (Koopman Pullback) Operators on `PeriodicBesselSobolev` -/
namespace PeriodicBesselSobolev

section Translations

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private def translateRaw (v : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolev d L s) :
    PeriodicBesselSobolev d L s where
  cosCoeff k := u.cosCoeff k * (mFourier k v).re - u.sinCoeff k * (mFourier k v).im
  sinCoeff k := u.cosCoeff k * (mFourier k v).im + u.sinCoeff k * (mFourier k v).re
  mem := (memPeriodicBesselSobolev_iff L s _ _).2
    ⟨fun k ↦ by rw [mFourier_neg, conj_re, conj_im, u.cosCoeff_neg, u.sinCoeff_neg]; ring,
     fun k ↦ by rw [mFourier_neg, conj_re, conj_im, u.cosCoeff_neg, u.sinCoeff_neg]; ring,
     u.summable_weighted_sq.congr fun k ↦ by
      linear_combination -((1 + periodicFreqSq L k) ^ s *
        (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) * (mFourier_re_sq_add_im_sq k v)⟩

omit hL in
private theorem translateRaw_add_arg (v₁ v₂ : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) :
    translateRaw (v₁ + v₂) u = translateRaw v₁ (translateRaw v₂ u) := by
  ext k <;> simp [translateRaw, mFourier_apply_add] <;> ring

omit hL in
private theorem translateRaw_zero_arg (u : PeriodicBesselSobolev d L s) :
    translateRaw (0 : UnitAddTorus (Fin d)) u = u := by
  ext k <;> simp [translateRaw, show mFourier k (0 : UnitAddTorus (Fin d)) = 1 by simp [mFourier]]

/-- **Torus translation Koopman pullback** `u ↦ u (· + v)` as a linear isometric equivalence. -/
def compTranslate (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolev d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolev d L s where
  toFun := translateRaw v; invFun := translateRaw (-v)
  left_inv u := by rw [← translateRaw_add_arg, neg_add_cancel, translateRaw_zero_arg]
  right_inv u := by rw [← translateRaw_add_arg, add_neg_cancel, translateRaw_zero_arg]
  map_add' _ _ := by ext k <;> dsimp [translateRaw] <;> ring
  map_smul' _ _ := by ext k <;> dsimp [translateRaw] <;> ring
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
    (hasSum_norm_sq (translateRaw v u)).unique ((hasSum_norm_sq u).congr_fun fun k ↦ by
      dsimp [translateRaw]; linear_combination (L ^ d * (1 + periodicFreqSq L k) ^ s *
        (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) * (mFourier_re_sq_add_im_sq k v))

/-- Cosine Fourier coefficients of `compTranslate v u`. -/
@[simp] theorem compTranslate_cosCoeff (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (compTranslate v u).cosCoeff k =
      u.cosCoeff k * (mFourier k v).re - u.sinCoeff k * (mFourier k v).im := by rfl

/-- Sine Fourier coefficients of `compTranslate v u`. -/
@[simp] theorem compTranslate_sinCoeff (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (compTranslate v u).sinCoeff k =
      u.cosCoeff k * (mFourier k v).im + u.sinCoeff k * (mFourier k v).re := by rfl

/-- Inverse of `compTranslate v` is `compTranslate (-v)`. -/
@[simp] theorem compTranslate_symm (v : UnitAddTorus (Fin d)) :
    (compTranslate (d := d) (L := L) (s := s) v).symm = compTranslate (-v) := by ext u k <;> rfl

/-- Translation by `0` acts as the identity. -/
@[simp] theorem compTranslate_zero (u : PeriodicBesselSobolev d L s) :
    compTranslate (0 : UnitAddTorus (Fin d)) u = u := translateRaw_zero_arg u

/-- Group composition law for `compTranslate`. -/
theorem compTranslate_add (v₁ v₂ : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolev d L s) :
    compTranslate (v₁ + v₂) u = compTranslate v₁ (compTranslate v₂ u) :=
  translateRaw_add_arg v₁ v₂ u

/-- Torus translation preserves the `PeriodicBesselSobolev d L s` norm. -/
theorem norm_compTranslate (v : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolev d L s) :
    ‖compTranslate v u‖ = ‖u‖ := (compTranslate v).norm_map u

/-- Torus translation preserves the `PeriodicBesselSobolev d L s` inner product. -/
theorem inner_compTranslate (v : UnitAddTorus (Fin d)) (u₁ u₂ : PeriodicBesselSobolev d L s) :
    ⟪compTranslate v u₁, compTranslate v u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ :=
  (compTranslate v).inner_map_map u₁ u₂

/-- Compatibility of `compTranslate` with continuous evaluation `toContinuousMap hs`. -/
theorem toContinuousMap_compTranslate (hs : (d : ℝ) / 2 < s) (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) (x : UnitAddTorus (Fin d)) :
    toContinuousMap hs (compTranslate v u) x = toContinuousMap hs u (x + v) := by
  rw [toContinuousMap_apply, toContinuousMap_apply]
  refine tsum_congr fun k ↦ ?_; simp [mFourier_apply_add]; ring

end Translations

section MatrixAndAffineAutomorphisms

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private def matFrobSqPlusOne {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : ℝ :=
  1 + ∑ i : Fin d, ∑ j : Fin d, (M i j : ℝ) ^ 2

private theorem one_add_periodicFreqSq_mulVec_le {d : ℕ} (L : ℝ)
    (M : Matrix (Fin d) (Fin d) ℤ) (m : Fin d → ℤ) :
    1 + periodicFreqSq L (M *ᵥ m) ≤ matFrobSqPlusOne M * (1 + periodicFreqSq L m) := by
  rw [periodicFreqSq_def, periodicFreqSq_def]
  have hsum : ∑ i : Fin d, (2 * Real.pi * ((M *ᵥ m) i : ℝ) / L) ^ 2 ≤
      (matFrobSqPlusOne M - 1) * ∑ j : Fin d, (2 * Real.pi * (m j : ℝ) / L) ^ 2 := by
    calc ∑ i : Fin d, (2 * Real.pi * ((M *ᵥ m) i : ℝ) / L) ^ 2
        = ∑ i : Fin d, (∑ j : Fin d, (M i j : ℝ) * (2 * Real.pi * (m j : ℝ) / L)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
            Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, (M i j : ℝ) ^ 2) *
            ∑ j : Fin d, (2 * Real.pi * (m j : ℝ) / L) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (matFrobSqPlusOne M - 1) * ∑ j : Fin d, (2 * Real.pi * (m j : ℝ) / L) ^ 2 := by
          simp [matFrobSqPlusOne, Finset.sum_mul]
  have h1 : 1 ≤ matFrobSqPlusOne M := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (2 * Real.pi * (m j : ℝ) / L)]

private def dualMatrixEquiv {d : ℕ} (A : GL (Fin d) ℤ) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun := (A.valᵀ *ᵥ ·)
  invFun := ((A⁻¹ : GL (Fin d) ℤ).valᵀ *ᵥ ·)
  left_inv m := by simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  right_inv k := by simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]

private def matrixAutoWeightBound {d : ℕ} (A : GL (Fin d) ℤ) (s : ℝ) : ℝ :=
  max (matFrobSqPlusOne A.valᵀ ^ s) (matFrobSqPlusOne (A⁻¹ : GL (Fin d) ℤ).valᵀ ^ (-s))

private theorem one_add_periodicFreqSq_rpow_le_symm {d : ℕ} (L s : ℝ) (A : GL (Fin d) ℤ)
    (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s ≤
      matrixAutoWeightBound A s * (1 + periodicFreqSq L ((dualMatrixEquiv A).symm k)) ^ s := by
  set m : Fin d → ℤ := (dualMatrixEquiv A).symm k
  have hm_pos : 0 < 1 + periodicFreqSq L m := by rw [periodicFreqSq_def]; positivity
  have hk_pos : 0 < 1 + periodicFreqSq L k := by rw [periodicFreqSq_def]; positivity
  rcases le_or_gt 0 s with hs | hs
  · have hk : k = A.valᵀ *ᵥ m := ((dualMatrixEquiv A).apply_symm_apply k).symm
    have h2 := Real.rpow_le_rpow hk_pos.le (hk ▸ one_add_periodicFreqSq_mulVec_le L A.valᵀ m) hs
    rw [Real.mul_rpow (by dsimp [matFrobSqPlusOne]; positivity) hm_pos.le] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _))
  · have hCB_pos : 0 < matFrobSqPlusOne (A⁻¹ : GL (Fin d) ℤ).valᵀ := by
      dsimp [matFrobSqPlusOne]; positivity
    have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hCB_pos) hm_pos)
      ((inv_mul_le_iff₀ hCB_pos).2 (one_add_periodicFreqSq_mulVec_le L _ k)) hs.le
    rw [Real.mul_rpow (inv_nonneg.2 hCB_pos.le) hm_pos.le, Real.inv_rpow hCB_pos.le,
      ← Real.rpow_neg hCB_pos.le] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm_pos.le _))

private def matrixAutoRaw (A : GL (Fin d) ℤ) (u : PeriodicBesselSobolev d L s) :
    PeriodicBesselSobolev d L s where
  cosCoeff k := u.cosCoeff ((dualMatrixEquiv A).symm k)
  sinCoeff k := u.sinCoeff ((dualMatrixEquiv A).symm k)
  mem := (memPeriodicBesselSobolev_iff L s _ _).2
    ⟨fun k ↦ by rw [show (dualMatrixEquiv A).symm (-k) = -(dualMatrixEquiv A).symm k from
        Matrix.mulVec_neg k _, u.cosCoeff_neg],
     fun k ↦ by rw [show (dualMatrixEquiv A).symm (-k) = -(dualMatrixEquiv A).symm k from
        Matrix.mulVec_neg k _, u.sinCoeff_neg],
     Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos' L s k).le (by positivity))
      (fun k ↦ by
        dsimp only [Function.comp_def]
        nlinarith [one_add_periodicFreqSq_rpow_le_symm L s A k,
          sq_nonneg (u.cosCoeff ((dualMatrixEquiv A).symm k)),
          sq_nonneg (u.sinCoeff ((dualMatrixEquiv A).symm k))])
      (((dualMatrixEquiv A).symm.summable_iff.2 u.summable_weighted_sq).mul_left
        (matrixAutoWeightBound A s))⟩

private theorem norm_matrixAutoRaw_le (A : GL (Fin d) ℤ) (u : PeriodicBesselSobolev d L s) :
    ‖matrixAutoRaw A u‖ ≤ Real.sqrt (matrixAutoWeightBound A s) * ‖u‖ := by
  have hwb : 0 < matrixAutoWeightBound A s :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by dsimp [matFrobSqPlusOne]; positivity) s)
      (le_max_left _ _)
  have hsq : ‖matrixAutoRaw A u‖ ^ 2 ≤ (Real.sqrt (matrixAutoWeightBound A s) * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hwb.le]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (matrixAutoRaw A u))
      (((dualMatrixEquiv A).symm.hasSum_iff.2 (hasSum_norm_sq u)).mul_left
        (matrixAutoWeightBound A s))
    dsimp [matrixAutoRaw, Function.comp_def]
    have hw := mul_le_mul_of_nonneg_left
      (one_add_periodicFreqSq_rpow_le_symm L s A k) (pow_nonneg hL.out.le d)
    nlinarith [sq_nonneg (u.cosCoeff ((dualMatrixEquiv A).symm k)),
      sq_nonneg (u.sinCoeff ((dualMatrixEquiv A).symm k))]
  nlinarith [norm_nonneg (matrixAutoRaw A u),
    mul_nonneg (Real.sqrt_nonneg (matrixAutoWeightBound A s)) (norm_nonneg u)]

/-- **Unimodular toral automorphism Koopman pullback** `u ↦ u ∘ matrixAutomorphism A`. -/
def compMatrixAuto (A : GL (Fin d) ℤ) :
    PeriodicBesselSobolev d L s →L[ℝ] PeriodicBesselSobolev d L s :=
  LinearMap.mkContinuous ⟨⟨matrixAutoRaw A, fun _ _ ↦ PeriodicBesselSobolev.ext rfl rfl⟩,
    fun _ _ ↦ PeriodicBesselSobolev.ext rfl rfl⟩
    (Real.sqrt (matrixAutoWeightBound A s)) (norm_matrixAutoRaw_le A)

/-- Cosine Fourier coefficients of `compMatrixAuto A u`. -/
@[simp] theorem compMatrixAuto_cosCoeff (A : GL (Fin d) ℤ)
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (compMatrixAuto A u).cosCoeff k = u.cosCoeff ((A⁻¹ : GL (Fin d) ℤ).valᵀ *ᵥ k) := by rfl

/-- Sine Fourier coefficients of `compMatrixAuto A u`. -/
@[simp] theorem compMatrixAuto_sinCoeff (A : GL (Fin d) ℤ)
    (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (compMatrixAuto A u).sinCoeff k = u.sinCoeff ((A⁻¹ : GL (Fin d) ℤ).valᵀ *ᵥ k) := by rfl

/-- Unimodular toral automorphism Koopman pullback as a continuous linear equivalence. -/
def compMatrixAutoCLE (A : GL (Fin d) ℤ) :
    PeriodicBesselSobolev d L s ≃L[ℝ] PeriodicBesselSobolev d L s :=
  ContinuousLinearEquiv.equivOfInverse (compMatrixAuto A) (compMatrixAuto A⁻¹)
    (fun _ ↦ by ext <;> simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul])
    (fun _ ↦ by ext <;> simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul])

/-- The underlying CLM of `compMatrixAutoCLE A` is `compMatrixAuto A`. -/
@[simp] theorem compMatrixAutoCLE_toContinuousLinearMap (A : GL (Fin d) ℤ) :
    (compMatrixAutoCLE (d := d) (L := L) (s := s) A).toContinuousLinearMap =
      compMatrixAuto A := by rfl

/-- The inverse of `compMatrixAutoCLE A` is `compMatrixAutoCLE A⁻¹`. -/
@[simp] theorem compMatrixAutoCLE_symm (A : GL (Fin d) ℤ) :
    (compMatrixAutoCLE (d := d) (L := L) (s := s) A).symm = compMatrixAutoCLE A⁻¹ := by
  ext u k <;> rfl

/-- Identity matrix acts as the identity operator. -/
@[simp] theorem compMatrixAuto_one (u : PeriodicBesselSobolev d L s) :
    compMatrixAuto (1 : GL (Fin d) ℤ) u = u := by ext k <;> simp

/-- Contravariant composition law for `compMatrixAuto`. -/
theorem compMatrixAuto_mul (A B : GL (Fin d) ℤ) (u : PeriodicBesselSobolev d L s) :
    compMatrixAuto (A * B) u = compMatrixAuto B (compMatrixAuto A u) := by
  ext k <;> simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Compatibility of `compMatrixAuto` with continuous evaluation `toContinuousMap hs`. -/
theorem toContinuousMap_compMatrixAuto (hs : (d : ℝ) / 2 < s) (A : GL (Fin d) ℤ)
    (u : PeriodicBesselSobolev d L s) (x : UnitAddTorus (Fin d)) :
    toContinuousMap hs (compMatrixAuto A u) x =
      toContinuousMap hs u (matrixAutomorphism A x) := by
  rw [toContinuousMap_apply, toContinuousMap_apply, ← (dualMatrixEquiv A).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  change u.cosCoeff ((dualMatrixEquiv A).symm (dualMatrixEquiv A m)) * _ -
    u.sinCoeff ((dualMatrixEquiv A).symm (dualMatrixEquiv A m)) * _ = _
  have hm : mFourier (dualMatrixEquiv A m) x = mFourier m (matrixAutomorphism A x) := by
    rw [matrixAutomorphism_apply, mFourier_matrixEndomorphism]; rfl
  rw [(dualMatrixEquiv A).symm_apply_apply m, hm]

/-- **Affine toral diffeomorphism Koopman pullback** `u ↦ u (matrixAutomorphism A · + v)`. -/
def compAffineAuto (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolev d L s →L[ℝ] PeriodicBesselSobolev d L s :=
  (compMatrixAuto A).comp (compTranslate v).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `compAffineAuto`. -/
theorem compAffineAuto_def (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) :
    compAffineAuto (d := d) (L := L) (s := s) A v =
      (compMatrixAuto A).comp (compTranslate v).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Pointwise action of `compAffineAuto` in `PeriodicBesselSobolev d L s`. -/
theorem compAffineAuto_apply (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolev d L s) :
    compAffineAuto A v u = compMatrixAuto A (compTranslate v u) := by rfl

/-- Affine toral diffeomorphism Koopman pullback as a continuous linear equivalence. -/
def compAffineAutoCLE (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolev d L s ≃L[ℝ] PeriodicBesselSobolev d L s :=
  (compTranslate v).toContinuousLinearEquiv.trans (compMatrixAutoCLE A)

/-- The underlying CLM of `compAffineAutoCLE A v` is `compAffineAuto A v`. -/
@[simp] theorem compAffineAutoCLE_toContinuousLinearMap (A : GL (Fin d) ℤ)
    (v : UnitAddTorus (Fin d)) :
    (compAffineAutoCLE (d := d) (L := L) (s := s) A v).toContinuousLinearMap =
      compAffineAuto A v := by rfl

/-- Compatibility of `compAffineAuto` with continuous evaluation `toContinuousMap hs`. -/
theorem toContinuousMap_compAffineAuto (hs : (d : ℝ) / 2 < s) (A : GL (Fin d) ℤ)
    (v : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolev d L s) (x : UnitAddTorus (Fin d)) :
    toContinuousMap hs (compAffineAuto A v u) x =
      toContinuousMap hs u (matrixAutomorphism A x + v) := by
  rw [compAffineAuto_apply, toContinuousMap_compMatrixAuto, toContinuousMap_compTranslate]

end MatrixAndAffineAutomorphisms

end PeriodicBesselSobolev

/-! ### 4. RKHS Composition Pullbacks and Feature Map Adjoints -/
namespace PeriodicBesselSobolevRKHS

section RKHSComposition

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Torus translation Koopman pullback lifted isometrically to `PeriodicBesselSobolevRKHS d L s`. -/
def compTranslateRKHS (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolevRKHS d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolevRKHS d L s :=
  (ofPeriodicBesselSobolevₗᵢ d L s).symm.trans
    ((PeriodicBesselSobolev.compTranslate v).trans (ofPeriodicBesselSobolevₗᵢ d L s))

/-- Underlying Bessel Sobolev element of `compTranslateRKHS v u`. -/
@[simp] theorem toBessel_compTranslateRKHS (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolevRKHS d L s) :
    (compTranslateRKHS v u).toBessel = PeriodicBesselSobolev.compTranslate v u.toBessel := by rfl

variable (d L s) in
/-- Pointwise action of `compTranslateRKHS v` for `s > d / 2`. -/
@[simp, grind =] theorem compTranslateRKHS_apply [hs : Fact ((d : ℝ) / 2 < s)]
    (v : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolevRKHS d L s)
    (x : UnitAddTorus (Fin d)) :
    compTranslateRKHS v u x = u (x + v) := by
  rw [coe_apply d L s, toBessel_compTranslateRKHS,
    PeriodicBesselSobolev.toContinuousMap_compTranslate hs.out, coe_apply d L s]

/-- Unimodular matrix automorphism Koopman pullback lifted as a continuous linear equivalence. -/
def compMatrixAutoRKHSCLE (A : GL (Fin d) ℤ) :
    PeriodicBesselSobolevRKHS d L s ≃L[ℝ] PeriodicBesselSobolevRKHS d L s :=
  (ofPeriodicBesselSobolevₗᵢ d L s).symm.toContinuousLinearEquiv.trans
    ((PeriodicBesselSobolev.compMatrixAutoCLE A).trans
      (ofPeriodicBesselSobolevₗᵢ d L s).toContinuousLinearEquiv)

/-- Unimodular matrix automorphism Koopman pullback lifted as a continuous linear operator. -/
def compMatrixAutoRKHS (A : GL (Fin d) ℤ) :
    PeriodicBesselSobolevRKHS d L s →L[ℝ] PeriodicBesselSobolevRKHS d L s :=
  (compMatrixAutoRKHSCLE A).toContinuousLinearMap

/-- Underlying Bessel Sobolev element of `compMatrixAutoRKHS A u`. -/
@[simp] theorem toBessel_compMatrixAutoRKHS (A : GL (Fin d) ℤ)
    (u : PeriodicBesselSobolevRKHS d L s) :
    (compMatrixAutoRKHS A u).toBessel =
      PeriodicBesselSobolev.compMatrixAuto A u.toBessel := by rfl

variable (d L s) in
/-- Pointwise action of `compMatrixAutoRKHS A` for `s > d / 2`. -/
@[simp, grind =] theorem compMatrixAutoRKHS_apply [hs : Fact ((d : ℝ) / 2 < s)]
    (A : GL (Fin d) ℤ) (u : PeriodicBesselSobolevRKHS d L s) (x : UnitAddTorus (Fin d)) :
    compMatrixAutoRKHS A u x = u (matrixAutomorphism A x) := by
  rw [coe_apply d L s, toBessel_compMatrixAutoRKHS,
    PeriodicBesselSobolev.toContinuousMap_compMatrixAuto hs.out, coe_apply d L s]

/-- Affine toral diffeomorphism Koopman pullback lifted as a continuous linear equivalence. -/
def compAffineAutoRKHSCLE (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolevRKHS d L s ≃L[ℝ] PeriodicBesselSobolevRKHS d L s :=
  (ofPeriodicBesselSobolevₗᵢ d L s).symm.toContinuousLinearEquiv.trans
    ((PeriodicBesselSobolev.compAffineAutoCLE A v).trans
      (ofPeriodicBesselSobolevₗᵢ d L s).toContinuousLinearEquiv)

/-- Affine toral diffeomorphism Koopman pullback lifted as a continuous linear operator. -/
def compAffineAutoRKHS (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) :
    PeriodicBesselSobolevRKHS d L s →L[ℝ] PeriodicBesselSobolevRKHS d L s :=
  (compAffineAutoRKHSCLE A v).toContinuousLinearMap

/-- Underlying Bessel Sobolev element of `compAffineAutoRKHS A v u`. -/
@[simp] theorem toBessel_compAffineAutoRKHS (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d))
    (u : PeriodicBesselSobolevRKHS d L s) :
    (compAffineAutoRKHS A v u).toBessel =
      PeriodicBesselSobolev.compAffineAuto A v u.toBessel := by rfl

variable (d L s) in
/-- Pointwise action of `compAffineAutoRKHS A v` for `s > d / 2`. -/
@[simp, grind =] theorem compAffineAutoRKHS_apply [hs : Fact ((d : ℝ) / 2 < s)]
    (A : GL (Fin d) ℤ) (v : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolevRKHS d L s)
    (x : UnitAddTorus (Fin d)) :
    compAffineAutoRKHS A v u x = u (matrixAutomorphism A x + v) := by
  rw [coe_apply d L s, toBessel_compAffineAutoRKHS,
    PeriodicBesselSobolev.toContinuousMap_compAffineAuto hs.out, coe_apply d L s]

variable (d L s) in
/-- Adjoint of `compTranslateRKHS v` maps `RKHS.featureMap H x` to `RKHS.featureMap H (x + v)`. -/
theorem adjoint_compTranslateRKHS_featureMap [hs : Fact ((d : ℝ) / 2 < s)]
    (v x : UnitAddTorus (Fin d)) :
    ((compTranslateRKHS (d := d) (L := L) (s := s)
        v).toLinearIsometry.toContinuousLinearMap).adjoint
        (RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x) =
      RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) (x + v) :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, RKHS.featureMap_inner, RKHS.featureMap_inner]
    exact compTranslateRKHS_apply d L s v u x

variable (d L s) in
/-- Direct action of `compTranslateRKHS v` on `RKHS.featureMap H x`. -/
theorem compTranslateRKHS_featureMap [hs : Fact ((d : ℝ) / 2 < s)]
    (v x : UnitAddTorus (Fin d)) :
    compTranslateRKHS (d := d) (L := L) (s := s) v
        (RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x) =
      RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) (x - v) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  conv_lhs => rw [← show compTranslateRKHS v (compTranslateRKHS (-v) u) = u from
    toBessel_injective (by simp [← PeriodicBesselSobolev.compTranslate_add])]
  rw [(compTranslateRKHS v).inner_map_map, RKHS.featureMap_inner, compTranslateRKHS_apply d L s,
    RKHS.featureMap_inner, sub_eq_add_neg]

variable (d L s) in
/-- Adjoint of `compMatrixAutoRKHS A` maps `RKHS.featureMap H x` to
`RKHS.featureMap H (matrixAutomorphism A x)`. -/
theorem adjoint_compMatrixAutoRKHS_featureMap [hs : Fact ((d : ℝ) / 2 < s)]
    (A : GL (Fin d) ℤ) (x : UnitAddTorus (Fin d)) :
    (compMatrixAutoRKHS (d := d) (L := L) (s := s) A).adjoint
        (RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x) =
      RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) (matrixAutomorphism A x) :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, RKHS.featureMap_inner, RKHS.featureMap_inner,
      compMatrixAutoRKHS_apply d L s]

variable (d L s) in
/-- Adjoint of `compAffineAutoRKHS A v` maps `RKHS.featureMap H x` to
`RKHS.featureMap H (matrixAutomorphism A x + v)`. -/
theorem adjoint_compAffineAutoRKHS_featureMap [hs : Fact ((d : ℝ) / 2 < s)]
    (A : GL (Fin d) ℤ) (v x : UnitAddTorus (Fin d)) :
    (compAffineAutoRKHS (d := d) (L := L) (s := s) A v).adjoint
        (RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x) =
      RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) (matrixAutomorphism A x + v) :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, RKHS.featureMap_inner, RKHS.featureMap_inner,
      compAffineAutoRKHS_apply d L s]

variable (d L s) in
/-- Reproducing inner-product identity for `compAffineAutoRKHS A v`. -/
theorem inner_featureMap_compAffineAutoRKHS [hs : Fact ((d : ℝ) / 2 < s)]
    (A : GL (Fin d) ℤ) (v x : UnitAddTorus (Fin d)) (u : PeriodicBesselSobolevRKHS d L s) :
    ⟪RKHS.featureMap (PeriodicBesselSobolevRKHS d L s) x, compAffineAutoRKHS A v u⟫_ℝ =
      u (matrixAutomorphism A x + v) := by
  rw [RKHS.featureMap_inner, compAffineAutoRKHS_apply d L s]

end RKHSComposition

end PeriodicBesselSobolevRKHS

end UnitAddTorus
