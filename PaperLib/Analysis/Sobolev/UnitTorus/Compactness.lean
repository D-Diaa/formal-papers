module

public import PaperLib.Analysis.Sobolev.UnitTorus.Duality
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Toroidal Smooth Functions, Distributions, and Rellich–Kondrachov Compactness

Real smooth periodic functions, supercritical `C^m` embeddings, real toroidal distributions, and
Rellich–Kondrachov compact inclusions on `UnitAddTorus (Fin n)`.
-/

public section
noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. Real Smooth Periodic Functions, Density, and Supercritical Embeddings -/

section SmoothAndSupercritical
variable {n : ℕ} {s : ℝ}
/-- Real smooth periodic functions on `UnitAddTorus (Fin n)` with `C^∞` lift to `Fin n → ℝ`. -/
def smoothPeriodicSubmodule (n : ℕ) : Submodule ℝ (UnitAddTorus (Fin n) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle)}
  zero_mem' := by simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Fin n → ℝ ↦ (0 : ℝ))
  add_mem' hφ hψ := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; exact hφ.add hψ
  smul_mem' r _ hφ := by simp only [Set.mem_ofPred_eq, Pi.smul_apply] at *; exact hφ.const_smul r

theorem smoothPeriodicSubmodule_def (n : ℕ) :
    (smoothPeriodicSubmodule n : Set (UnitAddTorus (Fin n) → ℝ)) =
      {φ | ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle)} := by rfl

@[simp, grind =] theorem mem_smoothPeriodicSubmodule {φ : UnitAddTorus (Fin n) → ℝ} :
    φ ∈ smoothPeriodicSubmodule n ↔
      ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ φ fun i ↦ (x i : UnitAddCircle) := Iff.rfl

/-- Type of real-valued smooth periodic functions `C^∞_#(𝕋ⁿ)` on `UnitAddTorus (Fin n)`. -/
abbrev SmoothPeriodicFun (n : ℕ) : Type := ↥(smoothPeriodicSubmodule n)

instance (n : ℕ) : CoeFun (SmoothPeriodicFun n) fun _ ↦ UnitAddTorus (Fin n) → ℝ := ⟨Subtype.val⟩

/-- `φ` lies in `smoothPeriodicSubmodule n` iff its complexification lies in `smoothFunctions`. -/
theorem mem_smoothPeriodicSubmodule_iff {φ : UnitAddTorus (Fin n) → ℝ} :
    φ ∈ smoothPeriodicSubmodule n ↔
      (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [mem_smoothPeriodicSubmodule, TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact ⟨fun hφ ↦ Complex.ofRealCLM.contDiff.comp hφ, fun hφ ↦ by
    simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hφ⟩

/-- Every `φ : SmoothPeriodicFun n` is continuous on `UnitAddTorus (Fin n)`. -/
theorem SmoothPeriodicFun.continuous (φ : SmoothPeriodicFun n) : Continuous ⇑φ := by
  simpa [Function.comp_def] using Complex.continuous_re.comp <|
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (mem_smoothPeriodicSubmodule_iff.1 φ.2)

/-- Every `φ : SmoothPeriodicFun n` is Haar-integrable on `UnitAddTorus (Fin n)`. -/
theorem SmoothPeriodicFun.integrable (φ : SmoothPeriodicFun n) : Integrable ⇑φ :=
  φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Zero-mean real smooth periodic functions `{φ ∈ C^∞_#(𝕋ⁿ) : ∫ z, φ z = 0}`. -/
def smoothZeroMeanSubmodule (n : ℕ) : Submodule ℝ (SmoothPeriodicFun n) where
  carrier := {φ | ∫ z : UnitAddTorus (Fin n), φ z = 0}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := by
    change ∫ z, (φ z + ψ z) = 0; rw [integral_add φ.integrable ψ.integrable, hφ, hψ, add_zero]
  smul_mem' r _ hφ := by change ∫ z, r * _ = 0; rw [integral_const_mul, hφ, mul_zero]

theorem smoothZeroMeanSubmodule_def (n : ℕ) :
    (smoothZeroMeanSubmodule n : Set (SmoothPeriodicFun n)) = {φ | ∫ z, φ z = 0} := by rfl

@[simp, grind =] theorem mem_smoothZeroMeanSubmodule {φ : SmoothPeriodicFun n} :
    φ ∈ smoothZeroMeanSubmodule n ↔ ∫ z : UnitAddTorus (Fin n), φ z = 0 := Iff.rfl

/-- Zero Haar mean of `φ : SmoothPeriodicFun n` is equivalent to `mFourierCoeff φ 0 = 0`. -/
theorem mem_smoothZeroMeanSubmodule_iff_mFourierCoeff_zero {φ : SmoothPeriodicFun n} :
    φ ∈ smoothZeroMeanSubmodule n ↔ mFourierCoeff (fun z ↦ (φ z : ℂ)) 0 = 0 := by
  rw [mem_smoothZeroMeanSubmodule, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
  change _ ↔ ∫ z : UnitAddTorus (Fin n), Complex.ofRealCLM (φ z) = 0
  rw [Complex.ofRealCLM.integral_comp_comm φ.integrable, Complex.ofRealCLM_apply,
    Complex.ofReal_eq_zero]

/-- Type of zero-mean real smooth periodic functions on `UnitAddTorus (Fin n)`. -/
abbrev SmoothZeroMeanFun (n : ℕ) : Type := ↥(smoothZeroMeanSubmodule n)

private def invLatticeRef (n : ℕ) : ToroidalSobolev n 0 where
  coeff ξ := (((1 + ‖ξ‖) ^ (n + 1))⁻¹ : ℝ)
  hermitian ξ := by simp only [norm_neg, Complex.conj_ofReal]
  memℓp := by
    have hs := Fintype.card_fin n ▸ TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_) hs)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, besselWeight_zero_left, one_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ((1 + ‖ξ‖) ^ (n + 1))⁻¹), sq]
    exact mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ])))

private theorem besselWeight_mFourierCoeff_le_invLatticeRef (r : ℝ) (φ : SmoothPeriodicFun n)
    {M : ℝ} (hM : TauCeti.UnitAddTorus.DerivBound (2 * Nat.ceil (max r 0) + n + 1) M
      (fun z ↦ (φ z : ℂ))) (ξ : Fin n → ℤ) :
    besselWeight r ξ * ‖mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖ ≤
      ((1 + (n : ℝ)) ^ Nat.ceil (max r 0) * (2 : ℝ) ^ (2 * Nat.ceil (max r 0) + n + 2) * M) *
        (besselWeight 0 ξ * ‖(invLatticeRef n).coeff ξ‖) := by
  let K₀ : ℕ := Nat.ceil (max r 0); let K : ℕ := 2 * K₀
  have hcd : ContDiff ℝ (K + Fintype.card (Fin n) + 1) _ :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (mem_smoothPeriodicSubmodule_iff.1 φ.2)).of_le (mod_cast le_top)
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv hcd
    (by simpa [K, K₀, Fintype.card_fin] using hM) ξ; rw [Fintype.card_fin] at hdec
  have hsum : waveNormSq ξ ≤ (n : ℝ) * ‖ξ‖ ^ 2 := by
    rw [waveNormSq_def]; refine (Finset.sum_le_sum (g := fun _ ↦ ‖ξ‖ ^ 2) fun j _ ↦ ?_).trans_eq
      (by simp)
    have hj : |(ξ j : ℝ)| ≤ ‖ξ‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ j
    exact sq_le_sq.2 (by simpa [abs_of_nonneg (norm_nonneg ξ)] using hj)
  have hbw : besselWeight r ξ ≤ (1 + (n : ℝ)) ^ K₀ * (1 + ‖ξ‖) ^ K := by
    refine (besselWeight_le_of_le (s := 2 * (K₀ : ℝ)) (by
      linarith [(le_max_left r 0).trans (Nat.le_ceil _), (Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)])
      ξ).trans ?_
    rw [besselWeight_def, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast,
      show K = 2 * K₀ from rfl, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (waveNormSq_nonneg ξ))
      (by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) K₀
  have hinv : ‖(invLatticeRef n).coeff ξ‖ = ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
    dsimp [invLatticeRef]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [besselWeight_zero_left, one_mul, hinv]
  refine (mul_le_mul_of_nonneg_right hbw (norm_nonneg _)).trans ?_
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hdec (by positivity)).trans_eq (by ring)

/-- Canonical real-linear injection `C^∞_#(𝕋ⁿ) →ₗ[ℝ] H^s_#(𝕋ⁿ)` via Haar Fourier coefficients. -/
def ofSmooth (n : ℕ) (s : ℝ) : SmoothPeriodicFun n →ₗ[ℝ] ToroidalSobolev n s where
  toFun φ :=
    { coeff := fun ξ ↦ mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ
      hermitian := fun ξ ↦ by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
        exact congrArg (integral volume) (funext fun z ↦ by simp [smul_eq_mul, mFourier_neg])
      memℓp := by
        obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound
          (mem_smoothPeriodicSubmodule_iff.1 φ.2) (2 * Nat.ceil (max s 0) + n + 1)
        exact memℓp_of_forall_le (u := invLatticeRef n) (by have := hM.nonneg; positivity)
          (besselWeight_mFourierCoeff_le_invLatticeRef s φ hM) }
  map_add' φ ψ := ToroidalSobolev.ext <| funext fun ξ ↦
    (congrArg (mFourierCoeff · ξ) (funext fun z ↦ by simp [Submodule.coe_add])).trans
      (mFourierCoeff_add (Complex.ofRealCLM.integrable_comp φ.integrable)
        (Complex.ofRealCLM.integrable_comp ψ.integrable) ξ)
  map_smul' r φ := ToroidalSobolev.ext <| funext fun ξ ↦
    (congrArg (mFourierCoeff · ξ) (funext fun z ↦ by simp [SetLike.val_smul])).trans
      ((mFourierCoeff_smul (r : ℂ) (fun z ↦ (φ z : ℂ)) ξ).trans (smul_eq_mul _ _))

theorem ofSmooth_def (φ : SmoothPeriodicFun n) :
    (ofSmooth n s φ).coeff = fun ξ ↦ mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ := by rfl

@[simp, grind =] theorem ofSmooth_coeff (φ : SmoothPeriodicFun n) (ξ : Fin n → ℤ) :
    (ofSmooth n s φ).coeff ξ = mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ := by rfl

/-- `ofSmooth n s` is injective. -/
theorem ofSmooth_injective (n : ℕ) (s : ℝ) : Function.Injective (ofSmooth n s) := fun φ ψ h ↦ by
  ext z; exact Complex.ofReal_injective <| congrFun (TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (mem_smoothPeriodicSubmodule_iff.1 φ.2) (mem_smoothPeriodicSubmodule_iff.1 ψ.2)
    fun ξ ↦ congrArg (ToroidalSobolev.coeff · ξ) h) z

/-- Canonical real-linear injection `SmoothZeroMeanFun n →ₗ[ℝ] ToroidalZeroMean n s`. -/
def ofSmoothZeroMean (n : ℕ) (s : ℝ) : SmoothZeroMeanFun n →ₗ[ℝ] ToroidalZeroMean n s where
  toFun φ := ⟨ofSmooth n s φ.1,
    mem_toroidalZeroMeanSubmodule.2 (mem_smoothZeroMeanSubmodule_iff_mFourierCoeff_zero.1 φ.2)⟩
  map_add' φ ψ := Subtype.ext (map_add (ofSmooth n s) φ.1 ψ.1)
  map_smul' r φ := Subtype.ext (map_smul (ofSmooth n s) r φ.1)

theorem ofSmoothZeroMean_def (φ : SmoothZeroMeanFun n) :
    (ofSmoothZeroMean n s φ : ToroidalSobolev n s) = ofSmooth n s φ.1 := by rfl

@[simp, grind =] theorem ofSmoothZeroMean_coe (φ : SmoothZeroMeanFun n) :
    (ofSmoothZeroMean n s φ : ToroidalSobolev n s) = ofSmooth n s φ.1 := by rfl

/-- `ofSmoothZeroMean n s` is injective. -/
theorem ofSmoothZeroMean_injective (n : ℕ) (s : ℝ) : Function.Injective (ofSmoothZeroMean n s) :=
  fun _ _ h ↦ Subtype.ext (ofSmooth_injective n s (congrArg Subtype.val h))

private theorem toL2_ae_eq_of_continuous (u : ToroidalSobolev n 0)
    (c : C(UnitAddTorus (Fin n), ℝ)) (hc : ∀ ξ, mFourierCoeff (fun z ↦ (c z : ℂ)) ξ = u.coeff ξ) :
    (toL2 n u : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] c := by
  let g := ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin n))) ℝ c
  have hg : (g : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] c := ContinuousMap.coeFn_toLp volume c
  have hsymm : (toL2 n).symm g = u := ToroidalSobolev.ext <| funext fun ξ ↦ by
    rw [toL2_symm_coeff, ← hc ξ, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hg.mono fun _ hz ↦ by simp [hz])
  exact (show toL2 n u = g by rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]) ▸ hg

/-- Under Plancherel `toL2`, `ofSmooth n 0 φ` agrees almost everywhere with `φ`. -/
theorem toL2_ofSmooth_zero (φ : SmoothPeriodicFun n) :
    (toL2 n (ofSmooth n 0 φ) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] φ :=
  toL2_ae_eq_of_continuous (ofSmooth n 0 φ) ⟨φ, φ.continuous⟩ fun _ ↦ rfl

/-- Finite integer wavevector ball `{ξ : Fin n → ℤ | waveNormSq ξ ≤ (m : ℝ) ^ 2}`. -/
def freqBallFinset (n m : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    fun ξ ↦ ∑ j : Fin n, ξ j ^ 2 ≤ (m : ℤ) ^ 2

@[simp, grind =] theorem mem_freqBallFinset {m : ℕ} {ξ : Fin n → ℤ} :
    ξ ∈ freqBallFinset n m ↔ waveNormSq ξ ≤ (m : ℝ) ^ 2 := by
  have hcast : (∑ j : Fin n, ξ j ^ 2 ≤ (m : ℤ) ^ 2) ↔ waveNormSq ξ ≤ (m : ℝ) ^ 2 := by
    rw [waveNormSq_def]; exact_mod_cast Iff.rfl
  rw [freqBallFinset, Finset.mem_filter, Fintype.mem_piFinset, hcast]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_Icc.2 ?_, h⟩⟩; rw [waveNormSq_def] at h
  have habs : |(ξ j : ℝ)| ≤ (m : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] using sq_le_sq.1 <|
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)).trans h
  exact ⟨by exact_mod_cast (abs_le.1 habs).1, by exact_mod_cast (abs_le.1 habs).2⟩

private theorem ofReal_re_sum_freqBallFinset {m : ℕ} (u : ToroidalSobolev n s)
    (z : UnitAddTorus (Fin n)) :
    (((∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z).re : ℝ) : ℂ) =
      ∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z := by
  let S : ℂ := ∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z
  have hconj : starRingEnd ℂ S = S := (map_sum (starRingEnd ℂ) _ _).trans <|
    Finset.sum_equiv (Equiv.neg _) (fun _ ↦ by simp [mem_freqBallFinset, waveNormSq_neg])
      fun ξ _ ↦ by simp [smul_eq_mul, u.hermitian ξ, mFourier_neg]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm

/-- Finite trigonometric polynomial realization of the spectral ball truncation of `u`. -/
def evalSmoothTrunc (n : ℕ) (s : ℝ) (m : ℕ) (u : ToroidalSobolev n s) : SmoothPeriodicFun n :=
  ⟨fun z ↦ (∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z).re, by
    rw [mem_smoothPeriodicSubmodule_iff]
    convert Submodule.sum_mem (TauCeti.UnitAddTorus.smoothFunctions (Fin n))
      (t := freqBallFinset n m) (fun ξ _ ↦ Submodule.smul_mem _ (u.coeff ξ)
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ)) using 1
    ext z; rw [ofReal_re_sum_freqBallFinset]; simp⟩

theorem evalSmoothTrunc_def (m : ℕ) (u : ToroidalSobolev n s) :
    (evalSmoothTrunc n s m u : UnitAddTorus (Fin n) → ℝ) =
      fun z ↦ (∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z).re := by rfl

@[simp, grind =] theorem evalSmoothTrunc_apply (m : ℕ) (u : ToroidalSobolev n s)
    (z : UnitAddTorus (Fin n)) :
    evalSmoothTrunc n s m u z = (∑ ξ ∈ freqBallFinset n m, u.coeff ξ • mFourier ξ z).re := by rfl

/-- Injecting `evalSmoothTrunc` into `ToroidalSobolev` recovers `freqTrunc`. -/
@[simp] theorem ofSmooth_evalSmoothTrunc (m : ℕ) (u : ToroidalSobolev n s) :
    ofSmooth n s (evalSmoothTrunc n s m u) = freqTrunc n s m u := by
  classical
  ext η; rw [ofSmooth_coeff, freqTrunc_coeff]
  let F : TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    ∑ ξ ∈ freqBallFinset n m, u.coeff ξ • TauCeti.UnitAddTorus.mFourierSmooth ξ
  rw [show (fun z ↦ (evalSmoothTrunc n s m u z : ℂ)) = F from funext fun z ↦ by
      rw [evalSmoothTrunc_apply, ofReal_re_sum_freqBallFinset]; simp [F],
    ← TauCeti.UnitAddTorus.mFourierCoeffₗ_apply]
  simp [F, TauCeti.UnitAddTorus.mFourierCoeffₗ_apply, TauCeti.UnitAddTorus.coe_mFourierSmooth,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]

/-- `Set.range (ofSmooth n s)` is norm-dense in `ToroidalSobolev n s`. -/
theorem dense_range_ofSmooth (n : ℕ) (s : ℝ) : Dense (Set.range (ofSmooth n s)) := fun u ↦
  mem_closure_of_tendsto (tendsto_freqTrunc u) <| Eventually.of_forall fun m ↦
    ⟨evalSmoothTrunc n s m u, ofSmooth_evalSmoothTrunc m u⟩

/-- `Set.range (ofSmoothZeroMean n s)` is norm-dense in `ToroidalZeroMean n s`. -/
theorem dense_range_ofSmoothZeroMean (n : ℕ) (s : ℝ) :
    Dense (Set.range (ofSmoothZeroMean n s)) := fun u ↦ by
  have hmem (m : ℕ) : evalSmoothTrunc n s m u.1 ∈ smoothZeroMeanSubmodule n := by
    rw [mem_smoothZeroMeanSubmodule_iff_mFourierCoeff_zero, ← ofSmooth_coeff (s := s),
      ofSmooth_evalSmoothTrunc, freqTrunc_coeff]; simp [coeff_zero_eq_zero u]
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun m ↦ ofSmoothZeroMean n s ⟨evalSmoothTrunc n s m u.1, hmem m⟩)
    (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
  simpa only [← ToroidalZeroMean.norm_subtype, Submodule.coe_sub, ofSmoothZeroMean_coe,
    ofSmooth_evalSmoothTrunc] using tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_freqTrunc u.1)

private theorem norm_sq_le_waveNormSq (ξ : Fin n → ℤ) : ‖ξ‖ ^ 2 ≤ waveNormSq ξ := by
  refine (pow_le_pow_left₀ (norm_nonneg ξ) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun j ↦ ?_) 2).trans_eq (Real.sq_sqrt (waveNormSq_nonneg ξ))
  rw [Int.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs, waveNormSq_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j))

/-- `(1 + waveNormSq ξ) ^ (-r / 2)` is summable over `Fin n → ℤ` whenever `(n : ℝ) < r`. -/
theorem summable_besselWeight_neg {r : ℝ} (hr : (n : ℝ) < r) :
    Summable fun ξ : Fin n → ℤ ↦ (1 + waveNormSq ξ) ^ (-r / 2) := by
  have hr0 : 0 ≤ r / 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hzero : Summable fun ξ : Fin n → ℤ ↦ if ξ = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun ξ hξ ↦ ite_eq_right_iff.2 fun h0 ↦
      (hξ (Finset.mem_singleton.2 h0)).elim
  refine Summable.of_nonneg_of_le
    (fun ξ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (waveNormSq_nonneg ξ)) _) (fun ξ ↦ ?_)
    (hzero.add (TauCeti.summable_pi_int_norm_rpow (-r) (by simp [hr])))
  by_cases hξ : ξ = 0; · subst hξ; simp [Real.rpow_nonneg le_rfl]
  simp only [hξ, ↓reduceIte, zero_add]; have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  refine (?_ : (1 + waveNormSq ξ) ^ (-r / 2) ≤ (‖ξ‖ ^ 2) ^ (-r / 2)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; ring)
  rw [neg_div, Real.rpow_neg (add_nonneg zero_le_one (waveNormSq_nonneg ξ)),
    Real.rpow_neg (sq_nonneg ‖ξ‖)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hpos) _) (Real.rpow_le_rpow (sq_nonneg _)
    ((norm_sq_le_waveNormSq ξ).trans (le_add_of_nonneg_left zero_le_one)) hr0)

/-- When `(m : ℝ) + (n : ℝ) / 2 < s`, `ξ ↦ ‖ξ‖ ^ m * ‖u.coeff ξ‖` is summable. -/
theorem summable_pow_norm_coeff {m : ℕ} (hs : (m : ℝ) + (n : ℝ) / 2 < s)
    (u : ToroidalSobolev n s) : Summable fun ξ : Fin n → ℤ ↦ ‖ξ‖ ^ m * ‖u.coeff ξ‖ := by
  have hw : Memℓp (fun ξ : Fin n → ℤ ↦ (besselWeight (m - s) ξ : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    convert summable_besselWeight_neg (n := n) (show _ < 2 * (s - m) by linarith) using 2 with ξ
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, norm_besselWeight,
      besselWeight_sq]; congr 1; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_)
    (lp.summable_mul (by rw [ENNReal.toReal_ofNat, Real.holderConjugate_iff]; norm_num)
      (⟨_, hw⟩ : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (toℓ2 u))
  have h1 : ‖ξ‖ ^ m ≤ besselWeight (m : ℝ) ξ := by
    rw [besselWeight_eq_rhoWeight_rpow, Real.rpow_natCast, rhoWeight_def]
    exact pow_le_pow_left₀ (norm_nonneg ξ) ((Real.sqrt_sq (norm_nonneg ξ)).symm.trans_le
      (Real.sqrt_le_sqrt ((norm_sq_le_waveNormSq ξ).trans (le_add_of_nonneg_left zero_le_one)))) m
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq ?_
  rw [show besselWeight (m : ℝ) ξ = besselWeight (m - s) ξ * besselWeight s ξ by
    rw [← besselWeight_add]; ring_nf, mul_assoc]
  simp [toℓ2_apply, abs_of_nonneg (besselWeight_nonneg _ _)]

private theorem norm_mFourier_apply (ξ : Fin n → ℤ) (z : UnitAddTorus (Fin n)) :
    ‖mFourier ξ z‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm (mFourier ξ) z).trans_eq (mFourier_norm (n := ξ))

private theorem ofReal_re_tsum_mFourier {c : (Fin n → ℤ) → ℂ}
    (hc : ∀ ξ, c (-ξ) = starRingEnd ℂ (c ξ)) (hsum : Summable fun ξ ↦ ‖c ξ‖)
    (z : UnitAddTorus (Fin n)) :
    (((∑' ξ, (c ξ * mFourier ξ z).re) : ℝ) : ℂ) = ∑' ξ, c ξ • mFourier ξ z ∧
      ∑' ξ, (c ξ * mFourier ξ z).re = (∑' ξ, c ξ • mFourier ξ z).re := by
  have hs : Summable fun ξ : Fin n → ℤ ↦ c ξ * mFourier ξ z := Summable.of_norm_bounded hsum
    fun ξ ↦ by simpa using mul_le_mul_of_nonneg_left (norm_mFourier_apply ξ z) (norm_nonneg (c ξ))
  let S : ℂ := ∑' ξ : Fin n → ℤ, c ξ * mFourier ξ z
  have hre : (∑' ξ, (c ξ * mFourier ξ z).re) = S.re := (Complex.reCLM.hasSum hs.hasSum).tsum_eq
  have hconj : starRingEnd ℂ S = S :=
    ((Complex.conjLIE.toContinuousLinearMap.hasSum hs.hasSum).tsum_eq.symm).trans <| by
      rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq]; congr 1; ext ξ; simp [hc ξ, mFourier_neg]
  exact ⟨by simpa only [S, smul_eq_mul, hre] using
      (Complex.ext rfl (Complex.conj_eq_iff_im.1 hconj).symm : (S.re : ℂ) = S),
    by simpa only [S, smul_eq_mul] using hre⟩

/-- Continuous supercritical Fourier synthesis on `ToroidalSobolev n s` for `(n : ℝ) / 2 < s`. -/
def evalSupercritical (hs : (n : ℝ) / 2 < s) (u : ToroidalSobolev n s) :
    C(UnitAddTorus (Fin n), ℝ) where
  toFun z := ∑' ξ : Fin n → ℤ, (u.coeff ξ * mFourier ξ z).re
  continuous_toFun := continuous_tsum
    (fun ξ ↦ Complex.continuous_re.comp (continuous_const.mul (mFourier ξ).continuous))
    (by simpa using summable_pow_norm_coeff (m := 0) (by simpa using hs) u) fun ξ z ↦ by
      rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
      simpa using mul_le_mul_of_nonneg_left (norm_mFourier_apply ξ z) (norm_nonneg (u.coeff ξ))

theorem evalSupercritical_def (hs : (n : ℝ) / 2 < s) (u : ToroidalSobolev n s) :
    (evalSupercritical hs u : UnitAddTorus (Fin n) → ℝ) =
      fun z ↦ ∑' ξ : Fin n → ℤ, (u.coeff ξ * mFourier ξ z).re := by rfl

@[simp, grind =] theorem evalSupercritical_apply (hs : (n : ℝ) / 2 < s)
    (u : ToroidalSobolev n s) (z : UnitAddTorus (Fin n)) :
    evalSupercritical hs u z = ∑' ξ : Fin n → ℤ, (u.coeff ξ * mFourier ξ z).re := by rfl

/-- For `(n : ℝ) / 2 < s`, `toL2 n (inclusion _ u)` agrees a.e. with `evalSupercritical hs u`. -/
theorem toL2_inclusion_ae_eq_evalSupercritical (hs : (n : ℝ) / 2 < s) (u : ToroidalSobolev n s)
    (h0s : 0 ≤ s := (div_nonneg (Nat.cast_nonneg n) zero_le_two).trans hs.le) :
    (toL2 n (inclusion h0s u) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] evalSupercritical hs u := by
  have hsum : Summable fun ξ : Fin n → ℤ ↦ ‖u.coeff ξ‖ := by
    simpa using summable_pow_norm_coeff (m := 0) (by simpa using hs) u
  refine toL2_ae_eq_of_continuous (inclusion h0s u) (evalSupercritical hs u) fun ξ ↦ ?_
  rw [show (fun z ↦ (evalSupercritical hs u z : ℂ)) = fun z ↦ ∑' η, u.coeff η • mFourier η z from
    funext fun z ↦ (ofReal_re_tsum_mFourier u.hermitian hsum z).1,
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum ξ, inclusion_coeff]

/-- When `(m : ℝ) + (n : ℝ) / 2 < s`, the lift of `evalSupercritical hs u` to `ℝⁿ` is `C^m`. -/
theorem contDiff_evalSupercritical {m : ℕ} (hs : (n : ℝ) / 2 < s)
    (hms : (m : ℝ) + (n : ℝ) / 2 < s) (u : ToroidalSobolev n s) :
    ContDiff ℝ m fun x : Fin n → ℝ ↦ evalSupercritical hs u (fun i ↦ (x i : UnitAddCircle)) := by
  have hsum : Summable fun ξ : Fin n → ℤ ↦ ‖u.coeff ξ‖ := by
    simpa using summable_pow_norm_coeff (m := 0) (by simpa using hs) u
  have hcd (ξ : Fin n → ℤ) := TauCeti.UnitAddTorus.mem_smoothFunctions.1
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ)
  have hℂ : ContDiff ℝ m fun x : Fin n → ℝ ↦
      ∑' ξ : Fin n → ℤ, u.coeff ξ • mFourier ξ (fun i ↦ (x i : UnitAddCircle)) :=
    contDiff_tsum (N := (m : ℕ∞))
      (fun ξ ↦ ((hcd ξ).const_smul (u.coeff ξ)).of_le (mod_cast le_top))
      (v := fun k ξ ↦ ‖u.coeff ξ‖ * (2 * Real.pi * n * ‖ξ‖) ^ k)
      (fun k hk ↦ by
        have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by exact_mod_cast hk)
        exact ((summable_pow_norm_coeff (m := k) (by linarith) u).mul_left
          ((2 * Real.pi * n) ^ k)).congr fun _ ↦ by ring)
      fun k ξ x _ ↦ by
        rw [iteratedFDeriv_const_smul_apply' (((hcd ξ).of_le (mod_cast le_top)).contDiffAt),
          norm_smul]
        have hb := TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_le ξ k x
        rw [Fintype.card_fin] at hb; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have heq : (fun x : Fin n → ℝ ↦ evalSupercritical hs u (fun i ↦ (x i : UnitAddCircle))) =
      fun x ↦ (∑' ξ : Fin n → ℤ, u.coeff ξ • mFourier ξ (fun i ↦ (x i : UnitAddCircle))).re :=
    funext fun x ↦ (ofReal_re_tsum_mFourier u.hermitian hsum (fun i ↦ (x i : UnitAddCircle))).2
  exact heq ▸ Complex.reCLM.contDiff.comp hℂ

/-- Exact `⋂_{s : ℝ} H^s_#(𝕋ⁿ) = C^∞_#(𝕋ⁿ)` characterization for Hermitian Fourier sequences. -/
theorem forall_exists_toroidalSobolev_iff_exists_smoothPeriodicFun
    {c : (Fin n → ℤ) → ℂ} (hc : ∀ ξ, c (-ξ) = starRingEnd ℂ (c ξ)) :
    (∀ s : ℝ, ∃ u : ToroidalSobolev n s, u.coeff = c) ↔
      ∃ φ : SmoothPeriodicFun n, ∀ ξ, mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ = c ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ s ↦ ⟨ofSmooth n s φ, funext hφ⟩⟩
  have hrapid (k : ℕ) : Summable fun ξ : Fin n → ℤ ↦ ‖c ξ‖ * ‖ξ‖ ^ k := by
    obtain ⟨u, rfl⟩ := h ((k : ℝ) + (n : ℝ) / 2 + 1)
    exact (summable_pow_norm_coeff (m := k) (by linarith) u).congr fun _ ↦ mul_comm _ _
  have hsum0 : Summable fun ξ : Fin n → ℤ ↦ ‖c ξ‖ := by simpa using hrapid 0
  have hre (z : UnitAddTorus (Fin n)) :
      (((∑' ξ, c ξ • mFourier ξ z).re : ℝ) : ℂ) = ∑' ξ, c ξ • mFourier ξ z := by
    have ⟨h1, h2⟩ := ofReal_re_tsum_mFourier hc hsum0 z; exact h2 ▸ h1
  refine ⟨⟨fun z ↦ (∑' ξ, c ξ • mFourier ξ z).re, mem_smoothPeriodicSubmodule_iff.2 (by
    convert TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hrapid using 1
    ext z; exact hre z)⟩, fun ξ ↦ ?_⟩
  rw [show (fun z : UnitAddTorus (Fin n) ↦ (((∑' η, c η • mFourier η z).re : ℝ) : ℂ)) =
    fun z ↦ ∑' η, c η • mFourier η z from funext hre,
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum0 ξ]

/-- Zero-mean `⋂_{s : ℝ} Ḣ^s_#(𝕋ⁿ)` characterization via `SmoothZeroMeanFun n`. -/
theorem forall_exists_toroidalZeroMean_iff_exists_smoothZeroMeanFun
    {c : (Fin n → ℤ) → ℂ} (hc : ∀ ξ, c (-ξ) = starRingEnd ℂ (c ξ)) :
    (∀ s : ℝ, ∃ u : ToroidalZeroMean n s, (u : ToroidalSobolev n s).coeff = c) ↔
      ∃ φ : SmoothZeroMeanFun n,
        ∀ ξ, mFourierCoeff (fun z ↦ ((φ : SmoothPeriodicFun n) z : ℂ)) ξ = c ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ s ↦ ⟨ofSmoothZeroMean n s φ, funext hφ⟩⟩
  obtain ⟨u₀, hu₀⟩ := h 0
  obtain ⟨φ, hφ⟩ := (forall_exists_toroidalSobolev_iff_exists_smoothPeriodicFun hc).1
    fun s ↦ let ⟨u, hu⟩ := h s; ⟨u.1, hu⟩
  exact ⟨⟨φ, mem_smoothZeroMeanSubmodule_iff_mFourierCoeff_zero.2
    ((hφ 0).trans (hu₀ ▸ coeff_zero_eq_zero u₀))⟩, hφ⟩
end SmoothAndSupercritical

/-! ### 2. Real Toroidal Distributions `ToroidalDistribution n` -/

/-- Real toroidal distribution on `UnitAddTorus (Fin n)`, bounded with respect to `DerivBound`. -/
@[ext] structure ToroidalDistribution (n : ℕ) where
  /-- Underlying real-linear functional on smooth periodic test functions. -/
  toLinearMap : SmoothPeriodicFun n →ₗ[ℝ] ℝ
  /-- Continuity with respect to some finite derivative order `N`. -/
  isBounded : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (φ : SmoothPeriodicFun n) (M : ℝ),
    TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ (φ z : ℂ)) → |toLinearMap φ| ≤ C * M

section Distributions
variable {n : ℕ} {s : ℝ}
instance : CoeFun (ToroidalDistribution n) fun _ ↦ SmoothPeriodicFun n → ℝ := ⟨(·.toLinearMap)⟩

private theorem dist_ext {T₁ T₂ : ToroidalDistribution n} (h : ∀ φ, T₁ φ = T₂ φ) : T₁ = T₂ :=
  ToroidalDistribution.ext (LinearMap.ext h)

instance : SMul ℝ (ToroidalDistribution n) := ⟨fun r T ↦ ⟨r • T.toLinearMap, by
  obtain ⟨C, N, hC, hT⟩ := T.isBounded
  exact ⟨|r| * C, N, mul_nonneg (abs_nonneg r) hC, fun φ M hM ↦ by
    simpa [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hT φ M hM) (abs_nonneg r)⟩⟩⟩

instance : AddCommGroup (ToroidalDistribution n) :=
  let zeroD : Zero (ToroidalDistribution n) := ⟨⟨0, 0, 0, le_rfl, fun _ _ _ ↦ by simp⟩⟩
  let negD : Neg (ToroidalDistribution n) := ⟨fun T ↦ ⟨-T.toLinearMap, by
    obtain ⟨C, N, hC, hT⟩ := T.isBounded
    exact ⟨C, N, hC, fun φ M hM ↦ by simpa using hT φ M hM⟩⟩⟩
  let addD : Add (ToroidalDistribution n) := ⟨fun T₁ T₂ ↦ ⟨T₁.toLinearMap + T₂.toLinearMap, by
    obtain ⟨C₁, N₁, hC₁, hT₁⟩ := T₁.isBounded; obtain ⟨C₂, N₂, hC₂, hT₂⟩ := T₂.isBounded
    refine ⟨C₁ + C₂, max N₁ N₂, add_nonneg hC₁ hC₂, fun φ M hM ↦ (abs_add_le _ _).trans ?_⟩
    linarith [hT₁ φ M (hM.of_le (le_max_left _ _)), hT₂ φ M (hM.of_le (le_max_right _ _))]⟩⟩
  let subD : Sub (ToroidalDistribution n) := ⟨fun T₁ T₂ ↦ addD.add T₁ (negD.neg T₂)⟩
  let nsmulD : SMul ℕ (ToroidalDistribution n) := ⟨fun k T ↦ (k : ℝ) • T⟩
  let zsmulD : SMul ℤ (ToroidalDistribution n) := ⟨fun k T ↦ (k : ℝ) • T⟩
  @Function.Injective.addCommGroup (ToroidalDistribution n) _ addD zeroD nsmulD negD subD zsmulD _
    ToroidalDistribution.toLinearMap (fun _ _ ↦ ToroidalDistribution.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ (sub_eq_add_neg _ _).symm)
    (fun T k ↦ Nat.cast_smul_eq_nsmul ℝ k T.toLinearMap)
    (fun T k ↦ Int.cast_smul_eq_zsmul ℝ k T.toLinearMap)

instance : Module ℝ (ToroidalDistribution n) :=
  Function.Injective.module ℝ
    { toFun := ToroidalDistribution.toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ToroidalDistribution.ext) (fun _ _ ↦ rfl)
namespace ToroidalDistribution
@[simp, grind =] theorem zero_apply (φ) : (0 : ToroidalDistribution n) φ = 0 := by rfl

@[simp, grind =] theorem neg_apply (T : ToroidalDistribution n) (φ) : (-T) φ = -T φ := by rfl

@[simp, grind =] theorem add_apply (T₁ T₂ : ToroidalDistribution n) (φ) :
    (T₁ + T₂) φ = T₁ φ + T₂ φ := by rfl

@[simp, grind =] theorem sub_apply (T₁ T₂ : ToroidalDistribution n) (φ) :
    (T₁ - T₂) φ = T₁ φ - T₂ φ := by simp [sub_eq_add_neg]

@[simp, grind =] theorem smul_apply (r : ℝ) (T : ToroidalDistribution n) (φ) :
    (r • T) φ = r * T φ := by rfl
end ToroidalDistribution

/-- Smooth periodic cosine mode `z ↦ (mFourier ξ z).re`. -/
def smoothCos (n : ℕ) (ξ : Fin n → ℤ) : SmoothPeriodicFun n := ⟨fun z ↦ (mFourier ξ z).re,
  Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ))⟩

theorem smoothCos_def (ξ : Fin n → ℤ) : ⇑(smoothCos n ξ) = fun z ↦ (mFourier ξ z).re := by rfl

@[simp, grind =] theorem smoothCos_apply (ξ : Fin n → ℤ) (z : UnitAddTorus (Fin n)) :
    smoothCos n ξ z = (mFourier ξ z).re := by rfl

@[simp] theorem smoothCos_neg (ξ : Fin n → ℤ) : smoothCos n (-ξ) = smoothCos n ξ := by
  ext z; simp [mFourier_neg]

/-- Smooth periodic sine mode `z ↦ (mFourier ξ z).im`. -/
def smoothSin (n : ℕ) (ξ : Fin n → ℤ) : SmoothPeriodicFun n := ⟨fun z ↦ (mFourier ξ z).im,
  Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ))⟩

theorem smoothSin_def (ξ : Fin n → ℤ) : ⇑(smoothSin n ξ) = fun z ↦ (mFourier ξ z).im := by rfl

@[simp, grind =] theorem smoothSin_apply (ξ : Fin n → ℤ) (z : UnitAddTorus (Fin n)) :
    smoothSin n ξ z = (mFourier ξ z).im := by rfl

@[simp] theorem smoothSin_neg (ξ : Fin n → ℤ) : smoothSin n (-ξ) = -smoothSin n ξ := by
  ext z; simp [mFourier_neg]

@[simp] private theorem ofSmooth_smoothCos (ξ : Fin n → ℤ) :
    ofSmooth n s (smoothCos n ξ) = singleCos n s ξ := by
  have h0 := (toL2 n).injective <| Lp.ext_iff.2 <|
    (toL2_ofSmooth_zero (smoothCos n ξ)).trans (toL2_singleCos n ξ).symm
  ext η; simpa [ofSmooth_coeff, singleCos_coeff] using congrArg (ToroidalSobolev.coeff · η) h0

@[simp] private theorem ofSmooth_smoothSin (ξ : Fin n → ℤ) :
    ofSmooth n s (smoothSin n ξ) = singleSin n s ξ := by
  have h0 := (toL2 n).injective <| Lp.ext_iff.2 <|
    (toL2_ofSmooth_zero (smoothSin n ξ)).trans (toL2_singleSin n ξ).symm
  ext η; simpa [ofSmooth_coeff, singleSin_coeff] using congrArg (ToroidalSobolev.coeff · η) h0

/-- The `ξ`-th distributional Fourier coefficient `T(cos(2π ξ·x)) - i T(sin(2π ξ·x))`. -/
def distCoeff (T : ToroidalDistribution n) (ξ : Fin n → ℤ) : ℂ :=
  (T (smoothCos n ξ) : ℂ) - Complex.I * (T (smoothSin n ξ) : ℂ)

theorem distCoeff_def (T : ToroidalDistribution n) (ξ : Fin n → ℤ) :
    distCoeff T ξ = (T (smoothCos n ξ) : ℂ) - Complex.I * (T (smoothSin n ξ) : ℂ) := by rfl

/-- Hermitian symmetry of distributional Fourier coefficients of a real distribution. -/
theorem distCoeff_neg (T : ToroidalDistribution n) (ξ : Fin n → ℤ) :
    distCoeff T (-ξ) = starRingEnd ℂ (distCoeff T ξ) := by
  rw [distCoeff_def, distCoeff_def, smoothCos_neg, smoothSin_neg, T.toLinearMap.map_neg]
  apply Complex.ext <;> simp

/-- Real-linear map sending a distribution `T` to its `ξ`-th Fourier coefficient. -/
def distCoeffₗ (n : ℕ) (ξ : Fin n → ℤ) : ToroidalDistribution n →ₗ[ℝ] ℂ where
  toFun T := distCoeff T ξ
  map_add' _ _ := by simp [distCoeff_def, Complex.ofReal_add]; ring
  map_smul' _ _ := by simp [distCoeff_def, Complex.real_smul, Complex.ofReal_mul]; ring

theorem distCoeffₗ_def (ξ : Fin n → ℤ) : ⇑(distCoeffₗ n ξ) = (distCoeff · ξ) := by rfl

@[simp, grind =] theorem distCoeffₗ_apply (ξ : Fin n → ℤ) (T : ToroidalDistribution n) :
    distCoeffₗ n ξ T = distCoeff T ξ := by rfl

private theorem derivBound_ofReal_re {N : ℕ} {M : ℝ} {g : UnitAddTorus (Fin n) → ℂ}
    (hg : ContDiff ℝ N fun x : Fin n → ℝ ↦ g fun i ↦ (x i : UnitAddCircle))
    (hM : TauCeti.UnitAddTorus.DerivBound N M g) :
    TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ ((g z).re : ℂ)) := by
  let P : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one fun w ↦ by
    simpa [P, Complex.norm_real] using Complex.abs_re_le_norm w
  rw [TauCeti.UnitAddTorus.derivBound_iff]; intro j hj x
  change ‖iteratedFDeriv ℝ j (P ∘ fun y : Fin n → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) x‖ ≤ M
  rw [P.iteratedFDeriv_comp_left ((hg.of_le (mod_cast hj) : ContDiff ℝ j _).contDiffAt) le_rfl]
  exact (P.norm_compContinuousMultilinearMap_le _).trans ((mul_le_mul hP
    (hM.norm_iteratedFDeriv_le hj x) (norm_nonneg _) zero_le_one).trans_eq (one_mul M))

/-- **Fourier uniqueness of distributions**: equal Fourier coefficients imply `T₁ = T₂`. -/
theorem ToroidalDistribution.ext_distCoeff {T₁ T₂ : ToroidalDistribution n}
    (h : ∀ ξ, distCoeff T₁ ξ = distCoeff T₂ ξ) : T₁ = T₂ := by
  suffices h0 : ∀ D : ToroidalDistribution n, (∀ ξ, distCoeff D ξ = 0) → D = 0 from
    sub_eq_zero.1 <| h0 (T₁ - T₂) fun ξ ↦ by
      rw [← distCoeffₗ_apply, map_sub, distCoeffₗ_apply, distCoeffₗ_apply, h ξ, sub_self]
  intro D hD; refine dist_ext fun φ ↦ ?_; change D.toLinearMap φ = 0
  have hcos (ξ) : D.toLinearMap (smoothCos n ξ) = 0 := by
    simpa [distCoeff_def] using congrArg Complex.re (hD ξ)
  have hsin (ξ) : D.toLinearMap (smoothSin n ξ) = 0 := by
    simpa [distCoeff_def, neg_eq_zero] using congrArg Complex.im (hD ξ)
  obtain ⟨C, N, hC, hbound⟩ := D.isBounded
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_); rw [zero_add]
  let f : UnitAddTorus (Fin n) → ℂ := fun z ↦ (φ z : ℂ)
  have hf := mem_smoothPeriodicSubmodule_iff.1 φ.2
  obtain ⟨s, hs⟩ := (TauCeti.UnitAddTorus.eventually_derivBound_sub_sum hf N
    (show 0 < δ / (C + 1) by positivity)).exists
  let ψ : SmoothPeriodicFun n := ∑ ξ ∈ s,
    ((mFourierCoeff f ξ).re • smoothCos n ξ - (mFourierCoeff f ξ).im • smoothSin n ξ)
  have hrem : (fun z : UnitAddTorus (Fin n) ↦ (((φ - ψ) z : ℝ) : ℂ)) =
      fun z ↦ (((f - ∑ ξ ∈ s, mFourierCoeff f ξ • ⇑(mFourier ξ)) z).re : ℂ) := by
    ext z; congr 1; simp [f, ψ, Complex.mul_re]
  have hcd : ContDiff ℝ N _ := (TauCeti.UnitAddTorus.mem_smoothFunctions.1 (Submodule.sub_mem _ hf
    (Submodule.sum_mem _ (t := s) fun ξ _ ↦ Submodule.smul_mem _ (mFourierCoeff f ξ)
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ)))).of_le (mod_cast le_top)
  have hle := hbound (φ - ψ) (δ / (C + 1)) (hrem ▸ derivBound_ofReal_re hcd hs)
  rw [map_sub, show D.toLinearMap ψ = 0 by simp [ψ, hcos, hsin], sub_zero] at hle
  exact hle.trans (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)

private theorem ofReal_smoothPartDeriv_aux (φ : SmoothPeriodicFun n) (w : Fin n → ℝ)
    (z : UnitAddTorus (Fin n)) :
    (((lineDeriv (fun y ↦ (φ y : ℂ)) w z).re : ℝ) : ℂ) = lineDeriv (fun y ↦ (φ y : ℂ)) w z := by
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 φ.2) w (z := z))
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] at him
  exact Complex.ext rfl (him.unique (hasDerivAt_const 0 (0 : ℝ))).symm

/-- Smooth coordinate partial derivative along `Pi.single j 1`. -/
def smoothPartDeriv (n : ℕ) (j : Fin n) : SmoothPeriodicFun n →ₗ[ℝ] SmoothPeriodicFun n where
  toFun φ := ⟨fun z ↦ (lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single j 1) z).re,
    Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (lineDeriv_mem_smoothFunctions (mem_smoothPeriodicSubmodule_iff.1 φ.2) (Pi.single j 1)))⟩
  map_add' φ ψ := by
    ext z; let e : Fin n → ℝ := Pi.single j 1
    have hφ := hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 φ.2) e (z := z)
    have hψ := hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 ψ.2) e (z := z)
    have hadd := hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 (φ + ψ).2) e (z := z)
    exact congrArg Complex.re (hadd.unique (by convert hφ.add hψ using 1; ext; simp))
  map_smul' r φ := by
    ext z; let e : Fin n → ℝ := Pi.single j 1
    have hφ := hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 φ.2) e (z := z)
    have hsm := hasDerivAt_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 (r • φ).2) e (z := z)
    exact (congrArg Complex.re (hsm.unique (by
      convert hφ.const_mul (r : ℂ) using 1; ext; simp [SetLike.val_smul]))).trans
      (by simp [e, Complex.mul_re])

theorem smoothPartDeriv_def (j : Fin n) (φ : SmoothPeriodicFun n) :
    ⇑(smoothPartDeriv n j φ) = fun z ↦ (lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single j 1) z).re := by
  rfl

@[simp, grind =] theorem smoothPartDeriv_apply (j : Fin n) (φ : SmoothPeriodicFun n)
    (z : UnitAddTorus (Fin n)) :
    smoothPartDeriv n j φ z = (lineDeriv (fun y ↦ (φ y : ℂ)) (Pi.single j 1) z).re := by rfl

private theorem ofSmooth_smoothPartDeriv_coeff (j : Fin n) (φ : SmoothPeriodicFun n)
    (ξ : Fin n → ℤ) : (ofSmooth n 0 (smoothPartDeriv n j φ)).coeff ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * (ofSmooth n 0 φ).coeff ξ := by
  let e : Fin n → ℝ := Pi.single j 1
  rw [ofSmooth_coeff, ofSmooth_coeff,
    show (fun z ↦ (smoothPartDeriv n j φ z : ℂ)) = lineDeriv (fun y ↦ (φ y : ℂ)) e from
      funext (ofReal_smoothPartDeriv_aux φ e),
    mFourierCoeff_lineDeriv (mem_smoothPeriodicSubmodule_iff.1 φ.2)]
  congr 2; rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [e, hij])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [e]

private theorem derivBound_smoothPartDeriv (j : Fin n) (φ : SmoothPeriodicFun n) {N : ℕ} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound (N + 1) M (fun z ↦ (φ z : ℂ))) :
    TauCeti.UnitAddTorus.DerivBound N M (fun z ↦ (smoothPartDeriv n j φ z : ℂ)) := by
  let e : Fin n → ℝ := Pi.single j 1
  rw [TauCeti.UnitAddTorus.derivBound_iff]; intro k hk x
  have hF := TauCeti.UnitAddTorus.mem_smoothFunctions.1 (mem_smoothPeriodicSubmodule_iff.1 φ.2)
  have hv : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    by_cases hij : i = j <;> simp [e, hij]
  rw [show (fun y : Fin n → ℝ ↦ (smoothPartDeriv n j φ (fun i ↦ (y i : UnitAddCircle)) : ℂ)) =
      fun y ↦ fderiv ℝ (fun z : Fin n → ℝ ↦ (φ (fun i ↦ (z i : UnitAddCircle)) : ℂ)) y e from
    funext fun y ↦ (ofReal_smoothPartDeriv_aux φ e _).trans
      (lineDeriv_coe y e (hF.differentiable (by simp) y))]
  exact (hF.norm_iteratedFDeriv_fderiv_apply_le (by simp) e x).trans
    ((mul_le_mul (hM.norm_iteratedFDeriv_le (Nat.succ_le_succ hk) x) hv (norm_nonneg _)
      hM.nonneg).trans_eq (mul_one M))

/-- Distributional coordinate partial derivative `(∂_{x_j} T)(φ) = -T(∂_{x_j} φ)`. -/
def distPartDeriv (n : ℕ) (j : Fin n) : ToroidalDistribution n →ₗ[ℝ] ToroidalDistribution n where
  toFun T :=
    { toLinearMap := -T.toLinearMap.comp (smoothPartDeriv n j)
      isBounded := let ⟨C, N, hC, hT⟩ := T.isBounded; ⟨C, N + 1, hC, fun φ M hM ↦ by
        simpa using hT (smoothPartDeriv n j φ) M (derivBound_smoothPartDeriv j φ hM)⟩ }
  map_add' _ _ := dist_ext fun _ ↦ neg_add _ _
  map_smul' _ _ := dist_ext fun _ ↦ (mul_neg _ _).symm

theorem distPartDeriv_def (j : Fin n) (T : ToroidalDistribution n) :
    ⇑(distPartDeriv n j T) = fun φ ↦ -T (smoothPartDeriv n j φ) := by rfl

@[simp, grind =] theorem distPartDeriv_apply (j : Fin n) (T : ToroidalDistribution n)
    (φ : SmoothPeriodicFun n) : distPartDeriv n j T φ = -T (smoothPartDeriv n j φ) := by rfl

/-- Distributional differentiation multiplies the `ξ`-th Fourier coefficient by `2πi ξ_j`. -/
@[simp, grind =] theorem distCoeff_distPartDeriv (j : Fin n) (T : ToroidalDistribution n)
    (ξ : Fin n → ℤ) :
    distCoeff (distPartDeriv n j T) ξ = 2 * Real.pi * Complex.I * (ξ j : ℂ) * distCoeff T ξ := by
  have hite (a c : ℂ) (ξ₀ η : Fin n → ℤ) : (a * (η j : ℂ)) * (c * if η = ξ₀ then 1 else 0) =
      (a * (ξ₀ j : ℂ) * c) * if η = ξ₀ then 1 else 0 := by by_cases h : η = ξ₀ <;> simp [h]
  have hcs (φ ψ : SmoothPeriodicFun n) (c : ℝ)
      (h : ∀ η, (2 * Real.pi * Complex.I * (η j : ℂ)) * (ofSmooth n 0 φ).coeff η =
        (c : ℂ) * (ofSmooth n 0 ψ).coeff η) : smoothPartDeriv n j φ = c • ψ :=
    ofSmooth_injective n 0 <| ToroidalSobolev.ext <| funext fun η ↦ by
      rw [ofSmooth_smoothPartDeriv_coeff, (ofSmooth n 0).map_smul, smul_coeff, h η]
  have hcos := hcs (smoothCos n ξ) (smoothSin n ξ) (-(2 * Real.pi * (ξ j : ℝ))) fun η ↦ by
    rw [ofSmooth_smoothCos, ofSmooth_smoothSin, singleCos_coeff, singleSin_coeff, mul_add, hite,
      hite]; simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_intCast]; ring
  have hsin := hcs (smoothSin n ξ) (smoothCos n ξ) (2 * Real.pi * (ξ j : ℝ)) fun η ↦ by
    rw [ofSmooth_smoothSin, ofSmooth_smoothCos, singleSin_coeff, singleCos_coeff, mul_sub, hite,
      hite]; simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]; ring_nf; simp only [Complex.I_sq]; ring
  rw [distCoeff_def, distCoeff_def, distPartDeriv_apply, distPartDeriv_apply, hcos, hsin,
    T.toLinearMap.map_smul, T.toLinearMap.map_smul]; apply Complex.ext <;> simp

/-- Canonical real-linear embedding `ToroidalSobolev n s →ₗ[ℝ] ToroidalDistribution n`. -/
def sobolevToDist (n : ℕ) (s : ℝ) : ToroidalSobolev n s →ₗ[ℝ] ToroidalDistribution n where
  toFun u :=
    { toLinearMap := (dualPairingCLM n s u).toLinearMap.comp (ofSmooth n (-s))
      isBounded := by
        let K₀ := Nat.ceil (max (-s) 0); let A : ℝ := (1 + (n : ℝ)) ^ K₀ * 2 ^ (2 * K₀ + n + 2)
        refine ⟨‖u‖ * (A * ‖invLatticeRef n‖), 2 * K₀ + n + 1, by positivity, fun φ M hM ↦ ?_⟩
        have hM0 := hM.nonneg
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, dualPairingCLM_apply]
        exact (abs_dualPairing_le u _).trans ((mul_le_mul_of_nonneg_left
          (norm_le_of_forall_le (u := invLatticeRef n) (C := A * M) (by positivity)
            (besselWeight_mFourierCoeff_le_invLatticeRef (-s) φ hM))
          (norm_nonneg u)).trans_eq (by ring)) }
  map_add' _ _ := dist_ext fun _ ↦ by
    change (dualPairingCLM n s _) _ = (dualPairingCLM n s _) _ + (dualPairingCLM n s _) _; simp
  map_smul' _ _ := dist_ext fun _ ↦ by
    change (dualPairingCLM n s _) _ = _ * (dualPairingCLM n s _) _; simp

theorem sobolevToDist_def (u : ToroidalSobolev n s) :
    ⇑(sobolevToDist n s u) = fun φ ↦ dualPairing u (ofSmooth n (-s) φ) :=
  funext fun φ ↦ by change ((dualPairingCLM n s u).toLinearMap.comp (ofSmooth n (-s))) φ = _; simp

@[simp, grind =] theorem sobolevToDist_apply (u : ToroidalSobolev n s) (φ : SmoothPeriodicFun n) :
    sobolevToDist n s u φ = dualPairing u (ofSmooth n (-s) φ) := congrFun (sobolevToDist_def u) φ

/-- The distributional Fourier coefficients of `sobolevToDist n s u` equal `u.coeff`. -/
@[simp, grind =] theorem distCoeff_sobolevToDist (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    distCoeff (sobolevToDist n s u) ξ = u.coeff ξ := by
  rw [distCoeff_def, sobolevToDist_apply, sobolevToDist_apply, ofSmooth_smoothCos,
    ofSmooth_smoothSin, ofReal_dualPairing, ofReal_dualPairing, ← tsum_mul_left,
    ← (summable_dualPairing u (singleCos n (-s) ξ)).tsum_sub
      ((summable_dualPairing u (singleSin n (-s) ξ)).mul_left Complex.I)]
  have hterm (η : Fin n → ℤ) : u.coeff η * (singleCos n (-s) ξ).coeff (-η) -
      Complex.I * (u.coeff η * (singleSin n (-s) ξ).coeff (-η)) =
        if η = ξ then u.coeff ξ else 0 := by
    rw [singleCos_coeff, singleSin_coeff]; ring_nf; simp only [Complex.I_sq, neg_inj]; ring_nf
    split_ifs with h <;> simp [h]
  simp only [hterm, tsum_ite_eq]

/-- `sobolevToDist n s` is injective. -/
theorem sobolevToDist_injective (n : ℕ) (s : ℝ) : Function.Injective (sobolevToDist n s) :=
  fun u v h ↦ ToroidalSobolev.ext <| funext fun ξ ↦ by
    rw [← distCoeff_sobolevToDist u ξ, ← distCoeff_sobolevToDist v ξ, h]

private theorem norm_smooth_le_of_derivBound {φ : SmoothPeriodicFun n} {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound 0 M (fun z ↦ (φ z : ℂ))) (z : UnitAddTorus (Fin n)) :
    ‖φ z‖ ≤ M := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  simpa [norm_iteratedFDeriv_zero, Complex.norm_real] using hM.norm_iteratedFDeriv_le le_rfl x

private theorem integrable_lp_mul_smooth {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) (φ : SmoothPeriodicFun n) :
    Integrable (fun z ↦ f z * φ z) volume := by
  have hf := memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ q))
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound
    (mem_smoothPeriodicSubmodule_iff.1 φ.2) 0
  exact (hf.bdd_mul φ.continuous.aestronglyMeasurable
    (Eventually.of_forall (norm_smooth_le_of_derivBound hM))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private theorem norm_integral_lp_mul_smooth_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) (φ : SmoothPeriodicFun n) {M : ℝ}
    (hM : TauCeti.UnitAddTorus.DerivBound 0 M (fun z ↦ (φ z : ℂ))) :
    |∫ z : UnitAddTorus (Fin n), f z * φ z| ≤ (∫ z : UnitAddTorus (Fin n), ‖f z‖) * M := by
  have hf := memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ q))
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_lp_mul_smooth f φ).norm (hf.norm.mul_const M) fun z ↦ by
      simpa [norm_mul] using mul_le_mul_of_nonneg_left (norm_smooth_le_of_derivBound hM z)
        (norm_nonneg (f z))).trans_eq (integral_mul_const M _))

/-- Canonical real-linear embedding `Lp ℝ q volume →ₗ[ℝ] ToroidalDistribution n` (`1 ≤ q`). -/
def lpToDist (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (volume : Measure (UnitAddTorus (Fin n))) →ₗ[ℝ] ToroidalDistribution n where
  toFun f :=
    { toLinearMap :=
        { toFun := fun φ ↦ ∫ z : UnitAddTorus (Fin n), f z * φ z
          map_add' := fun φ ψ ↦ by
            rw [← integral_add (integrable_lp_mul_smooth f φ) (integrable_lp_mul_smooth f ψ)]
            exact congrArg (integral volume) (funext fun z ↦ mul_add (f z) (φ z) (ψ z))
          map_smul' := fun r φ ↦ by
            rw [show (fun z : UnitAddTorus (Fin n) ↦ f z * (r • φ) z) = fun z ↦ r * (f z * φ z)
              from funext fun z ↦ by simp [SetLike.val_smul, mul_left_comm]]
            simp [integral_const_mul] }
      isBounded := ⟨∫ z, ‖f z‖, 0, integral_nonneg fun _ ↦ norm_nonneg _,
        fun φ _ hM ↦ norm_integral_lp_mul_smooth_le f φ hM⟩ }
  map_add' f g := dist_ext fun φ ↦ by
    change (∫ z, (f + g) z * φ z) = (∫ z, f z * φ z) + ∫ z, g z * φ z
    rw [← integral_add (integrable_lp_mul_smooth f φ) (integrable_lp_mul_smooth g φ)]
    exact integral_congr_ae ((Lp.coeFn_add f g).mono fun z hz ↦ by
      dsimp only; rw [hz]; simp [add_mul])
  map_smul' r f := dist_ext fun φ ↦ by
    change (∫ z, (r • f) z * φ z) = r * ∫ z, f z * φ z; rw [← integral_const_mul]
    exact integral_congr_ae ((Lp.coeFn_smul r f).mono fun z hz ↦ by
      dsimp only; rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc])

theorem lpToDist_def {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) :
    ⇑(lpToDist n q f) = fun φ ↦ ∫ z, f z * φ z := by rfl

@[simp, grind =] theorem lpToDist_apply {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) (φ : SmoothPeriodicFun n) :
    lpToDist n q f φ = ∫ z, f z * φ z := by rfl

/-- Distributional Fourier coefficients of `lpToDist n q f` agree with `mFourierCoeff`. -/
@[simp, grind =] theorem distCoeff_lpToDist {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) (ξ : Fin n → ℤ) :
    distCoeff (lpToDist n q f) ξ = mFourierCoeff (fun z ↦ (f z : ℂ)) ξ := by
  rw [distCoeff_def, lpToDist_apply, lpToDist_apply]
  change Complex.ofRealCLM (∫ z, f z * smoothCos n ξ z) -
    Complex.I * Complex.ofRealCLM (∫ z, f z * smoothSin n ξ z) = _
  rw [← Complex.ofRealCLM.integral_comp_comm (integrable_lp_mul_smooth f (smoothCos n ξ)),
    ← Complex.ofRealCLM.integral_comp_comm (integrable_lp_mul_smooth f (smoothSin n ξ)),
    ← integral_const_mul, ← integral_sub (Complex.ofRealCLM.integrable_comp
      (integrable_lp_mul_smooth f _)) ((Complex.ofRealCLM.integrable_comp
        (integrable_lp_mul_smooth f _)).const_mul _),
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine congrArg (integral volume) (funext fun z ↦ ?_)
  simp only [Complex.ofRealCLM_apply, smoothCos_apply, smoothSin_apply, Complex.ofReal_mul,
    smul_eq_mul, mFourier_neg]; apply Complex.ext <;> (simp; ring)

/-- Compatibility between `sobolevToDist n 0`, `lpToDist n 2`, and Plancherel `toL2 n`. -/
theorem sobolevToDist_zero_eq_lpToDist_toL2 (u : ToroidalSobolev n 0) :
    sobolevToDist n 0 u = lpToDist n 2 (toL2 n u) :=
  ToroidalDistribution.ext_distCoeff fun ξ ↦ by simp

/-- `lpToDist n q` is injective for every `1 ≤ q`. -/
theorem lpToDist_injective (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Function.Injective (lpToDist n q) := by
  suffices h0 : ∀ f : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n))), lpToDist n q f = 0 → f = 0
    from fun f g h ↦ sub_eq_zero.1 (h0 (f - g) ((map_sub _ f g).trans (sub_eq_zero.2 h)))
  intro f hf0; let μ : Measure (UnitAddTorus (Fin n)) := volume
  have hf := memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ q))
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : (μ.withDensityᵥ f).variation.Regular :=
    (Measure.variation_withDensityᵥ_absolutelyContinuous μ f).regular
  have hzero := VectorMeasure.eq_zero_of_integral_eq_zero_on_continuousMap (μ.withDensityᵥ f)
    fun g ↦ by
      rw [VectorMeasure.integral_mul_withDensityᵥ hf, show (∫ z, g z * f z) = ∫ z, f z * g z from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
      let gℂ : C(UnitAddTorus (Fin n), ℂ) := ⟨(g ·), Complex.continuous_ofReal.comp g.continuous⟩
      refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_); rw [zero_add]
      let C := ∫ z, ‖f z‖; have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
      obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.1
        (show gℂ ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure by
          rw [span_mFourier_closure_eq_top]; trivial)
        (δ / (C + 1)) (by positivity)
      rw [dist_eq_norm] at hdist
      have hp_sm : ⇑p ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := Submodule.span_induction
        (fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions ξ)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hp
      let φ : SmoothPeriodicFun n := ⟨fun z ↦ (p z).re,
        Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hp_sm)⟩
      have hfg := (hf.bdd_mul g.continuous.aestronglyMeasurable
        (Eventually.of_forall g.norm_coe_le_norm)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hφ0 : ∫ z, f z * φ z = 0 := by
        rw [← lpToDist_apply f φ, hf0, ToroidalDistribution.zero_apply]
      rw [← sub_zero (∫ z, f z * g z), ← hφ0, ← integral_sub hfg (integrable_lp_mul_smooth f φ),
        ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans <|
        ((integral_mono (hfg.sub (integrable_lp_mul_smooth f φ)).norm (hf.norm.mul_const ‖gℂ - p‖)
          fun z ↦ ?_).trans_eq (integral_mul_const _ _)).trans <|
        (mul_le_mul_of_nonneg_left hdist.le hC).trans
          (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
      dsimp only [Pi.sub_apply]; rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (gℂ z - p z)).trans
        ((gℂ - p).norm_coe_le_norm z)) (norm_nonneg _)
  exact Lp.ext_iff.2 (((hf.withDensityᵥ_eq_iff (integrable_zero _ _ _)).1
    (hzero.trans withDensityᵥ_zero.symm)).trans (Lp.coeFn_zero ℝ q volume).symm)
end Distributions

/-! ### 3. Separability, Rellich–Kondrachov Compactness, and Subsequence Extraction -/

section Compactness
variable {n : ℕ} {t s M : ℝ}
instance (n : ℕ) (s : ℝ) : TopologicalSpace.SeparableSpace (ToroidalSobolev n s) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  exact (toℓ2ₗᵢ (n := n) (s := s)).isometry.isEmbedding.separableSpace

/-- `ToroidalZeroMean n s` is separable. -/
theorem separableSpace_toroidalZeroMean (n : ℕ) (s : ℝ) :
    TopologicalSpace.SeparableSpace (ToroidalZeroMean n s) := inferInstance

/-- `ToroidalVecZeroMean n s` is separable. -/
theorem separableSpace_toroidalVecZeroMean (n : ℕ) (s : ℝ) :
    TopologicalSpace.SeparableSpace (ToroidalVecZeroMean n s) := inferInstance

/-- Operator-norm tail bound for `inclusion hts` minus its finite-ball spectral truncation. -/
theorem norm_inclusion_sub_comp_freqTrunc_le (hts : t ≤ s) (m : ℕ) :
    ‖inclusion (n := n) hts - (inclusion hts).comp (freqTrunc n s m)‖ ≤
      (1 + (m : ℝ) ^ 2) ^ (-(s - t) / 2) := by
  classical
  let C : ℝ := (1 + (m : ℝ) ^ 2) ^ (-(s - t) / 2); have hC : 0 ≤ C := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ norm_le_of_forall_le hC fun ξ ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, sub_coeff,
    inclusion_coeff, freqTrunc_coeff]
  split_ifs with hξ
  · rw [sub_self, norm_zero, mul_zero]
    exact mul_nonneg hC (mul_nonneg (besselWeight_nonneg s ξ) (norm_nonneg _))
  · rw [sub_zero, show besselWeight t ξ = besselWeight (t - s) ξ * besselWeight s ξ by
      rw [← besselWeight_add]; ring_nf, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (besselWeight_nonneg s ξ) (norm_nonneg _))
    change besselWeight (t - s) ξ ≤ (1 + (m : ℝ) ^ 2) ^ (-(s - t) / 2)
    rw [besselWeight_def, show (t - s) / 2 = -((s - t) / 2) by ring,
      show -(s - t) / 2 = -((s - t) / 2) by ring,
      Real.rpow_neg (add_nonneg zero_le_one (waveNormSq_nonneg ξ)), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))

private theorem hasFiniteRange_inclusion_comp_freqTrunc (hts : t ≤ s) (m : ℕ) :
    LinearMap.HasFiniteRange (((inclusion (n := n) hts).comp (freqTrunc n s m)).toLinearMap) := by
  classical
  let T := ((inclusion (n := n) hts).comp (freqTrunc n s m)).toLinearMap
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  refine Module.Finite.of_injective
    ({ toFun := fun (v : LinearMap.range T) (ξ : ↥(freqBallFinset n m)) ↦ v.1.coeff ξ.1
       map_add' := fun _ _ ↦ rfl, map_smul' := fun r v ↦ by ext ξ; simp [Complex.real_smul] } :
      LinearMap.range T →ₗ[ℝ] (↥(freqBallFinset n m) → ℂ))
    fun v₁ v₂ hv ↦ Subtype.ext <| ToroidalSobolev.ext <| funext fun ξ ↦ ?_
  by_cases hξ : ξ ∈ freqBallFinset n m; · exact congrFun hv ⟨ξ, hξ⟩
  obtain ⟨u₁, hu₁⟩ := v₁.2; obtain ⟨u₂, hu₂⟩ := v₂.2
  rw [← hu₁, ← hu₂]; simp [mem_freqBallFinset.not.1 hξ]

/-- **Rellich–Kondrachov compactness on `ToroidalSobolev`**: `inclusion hts.le` is compact. -/
theorem isCompactOperator_inclusion (hts : t < s) :
    IsCompactOperator (inclusion (n := n) hts.le) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun m : ℕ ↦ (inclusion (n := n) hts.le).comp (freqTrunc n s m))
    (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    (Eventually.of_forall fun m ↦ LinearMap.HasFiniteRange.isCompactOperator
      (hasFiniteRange_inclusion_comp_freqTrunc hts.le m))
  exact squeeze_zero (g := fun m : ℕ ↦ (1 + (m : ℝ) ^ 2) ^ (-((s - t) / 2)))
    (fun _ ↦ norm_nonneg _)
    (fun m ↦ by rw [norm_sub_rev, ← neg_div]; exact norm_inclusion_sub_comp_freqTrunc_le hts.le m)
    ((tendsto_rpow_neg_atTop (show 0 < (s - t) / 2 by linarith)).comp
      (Filter.tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)))

/-- **Rellich–Kondrachov compactness on `ToroidalZeroMean`**: `zeroMeanInclusion` is compact. -/
theorem isCompactOperator_zeroMeanInclusion (hts : t < s) :
    IsCompactOperator (zeroMeanInclusion (n := n) hts.le) := by
  let f := (inclusion hts.le).comp (toroidalZeroMeanSubmodule n s).subtypeL
  have hmem (u : ToroidalZeroMean n s) : f u ∈ toroidalZeroMeanSubmodule n t := by
    simp [f, coeff_zero_eq_zero u]
  rw [show (zeroMeanInclusion (n := n) hts.le : ToroidalZeroMean n s → ToroidalZeroMean n t) =
      Set.codRestrict f (toroidalZeroMeanSubmodule n t) hmem by
    ext u : 1; apply Subtype.ext; simp [f, zeroMeanInclusion_coe]]
  exact ((isCompactOperator_inclusion hts).comp_clm _).codRestrict hmem
    (isClosed_toroidalZeroMeanSubmodule n t)

private theorem isCompactOperator_piLp_comp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T)
    (G : PiLp 2 (fun _ : Fin n ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ F))
    (hG : ∀ v j, G v j = T (v j)) : IsCompactOperator G := by
  let singleCLM (j : Fin n) : F →L[ℝ] PiLp 2 (fun _ : Fin n ↦ F) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ F) j)
  rw [show G = ∑ j : Fin n, (singleCLM j).comp (T.comp (PiLp.proj 2 (fun _ : Fin n ↦ E) j)) by
    ext v : 1; apply WithLp.ofLp_injective 2; ext i
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, PiLp.proj_apply, hG v i]
    rw [show (∑ j : Fin n, singleCLM j (T (v j))) i = ∑ j : Fin n, (singleCLM j (T (v j))) i by
      simp, Finset.sum_eq_single i (fun j _ hji ↦ by simp [singleCLM, hji.symm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [singleCLM]]
  exact Submodule.sum_mem (compactOperator (RingHom.id ℝ) _ _) fun j _ ↦
    (hT.comp_clm _).clm_comp (singleCLM j)

/-- **Rellich–Kondrachov compactness on `ToroidalVec`**: `vecInclusion hts.le` is compact. -/
theorem isCompactOperator_vecInclusion (hts : t < s) :
    IsCompactOperator (vecInclusion (n := n) hts.le) :=
  isCompactOperator_piLp_comp (isCompactOperator_inclusion hts) (vecInclusion hts.le)
    (vecInclusion_apply hts.le)

/-- **Rellich–Kondrachov compactness on `ToroidalVecZeroMean`**. -/
theorem isCompactOperator_vecZeroMeanInclusion (hts : t < s) :
    IsCompactOperator (vecZeroMeanInclusion (n := n) hts.le) :=
  isCompactOperator_piLp_comp (isCompactOperator_zeroMeanInclusion hts)
    (vecZeroMeanInclusion hts.le) (vecZeroMeanInclusion_apply hts.le)

private theorem riesz_eval_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ℓ : StrongDual ℝ H) (x : H) :
    ℓ x = ⟪x, (InnerProductSpace.toDual ℝ H).symm ℓ⟫_ℝ := by
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    LinearIsometryEquiv.apply_symm_apply]

private theorem exists_hilbert_subseq_weak_and_compact_tendsto {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {T : H →L[ℝ] F} (hT : IsCompactOperator T) {u : ℕ → H}
    (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ M ∧
      (∀ g : H, Tendsto (fun k ↦ ⟪u (φ k), g⟫_ℝ) atTop (𝓝 ⟪w, g⟫_ℝ)) ∧
      Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T w)) := by
  let Φ : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  obtain ⟨y, hy, φ₁, hφ₁, hy_tend⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 M) fun k ↦
    (by simpa [dist_zero_right] using hu k :
      StrongDual.toWeakDual (Φ (u k)) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M)
  let w : H := Φ.symm y.toStrongDual
  have hweak₁ (g : H) : Tendsto (fun k ↦ ⟪u (φ₁ k), g⟫_ℝ) atTop (𝓝 ⟪w, g⟫_ℝ) := by
    have hrhs : y g = ⟪w, g⟫_ℝ := by
      change y.toStrongDual g = _; rw [← Φ.apply_symm_apply y.toStrongDual]
      exact InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)
    simpa only [Function.comp_def, hrhs,
      show ∀ k, (StrongDual.toWeakDual (Φ (u (φ₁ k)))) g = ⟪u (φ₁ k), g⟫_ℝ from fun _ ↦
        InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)] using
          ((WeakDual.eval_continuous (𝕜 := ℝ) (E := H) g).tendsto y).comp hy_tend
  obtain ⟨z, _, ψ, hψ, hz_tend⟩ := (hT.isCompact_closure_image_closedBall M).tendsto_subseq
    fun k ↦ subset_closure ⟨u (φ₁ k), by simpa using hu (φ₁ k), rfl⟩
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hweak (g : H) : Tendsto (fun k ↦ ⟪u (φ k), g⟫_ℝ) atTop (𝓝 ⟪w, g⟫_ℝ) :=
    (hweak₁ g).comp hψ.tendsto_atTop
  have hz_eq : z = T w := sub_eq_zero.1 <| inner_self_eq_zero.1 <| by
    let h : F := z - T w; let ℓ : StrongDual ℝ H := (InnerProductSpace.toDual ℝ F h).comp T
    have hℓ (x : H) : ⟪T x, h⟫_ℝ = ⟪x, Φ.symm ℓ⟫_ℝ := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), ← riesz_eval_eq_inner]
      rfl
    have h1 : Tendsto (fun k ↦ ⟪T (u (φ k)), h⟫_ℝ) atTop (𝓝 ⟪T w, h⟫_ℝ) := by
      simpa only [hℓ] using hweak (Φ.symm ℓ)
    change ⟪z - T w, h⟫_ℝ = 0
    rw [inner_sub_left, tendsto_nhds_unique (hz_tend.inner (𝕜 := ℝ) tendsto_const_nhds) h1,
      sub_self]
  exact ⟨w, φ, hφ₁.comp hψ, by simpa [w, dist_zero_right] using hy, hweak, hz_eq ▸ hz_tend⟩

/-- **Sequential weak+strong compactness on `ToroidalSobolev`**: norm-bounded sequences have a
subsequence converging weakly in `ToroidalSobolev n s` and strongly in `ToroidalSobolev n t`. -/
theorem exists_subseq_weak_and_strong_tendsto (hts : t < s)
    {u : ℕ → ToroidalSobolev n s} (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (w : ToroidalSobolev n s) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ M ∧
      (∀ g : ToroidalSobolev n s, Tendsto (fun k ↦ ⟪u (φ k), g⟫_ℝ) atTop (𝓝 ⟪w, g⟫_ℝ)) ∧
      (∀ f : ToroidalSobolev n (-s),
        Tendsto (fun k ↦ dualPairing (u (φ k)) f) atTop (𝓝 (dualPairing w f))) ∧
      Tendsto (fun k ↦ inclusion hts.le (u (φ k))) atTop (𝓝 (inclusion hts.le w)) := by
  obtain ⟨w, φ, hφ, hwM, hweak, hstrong⟩ :=
    exists_hilbert_subseq_weak_and_compact_tendsto (isCompactOperator_inclusion hts) hu
  refine ⟨w, φ, hφ, hwM, hweak, fun f ↦ ?_, hstrong⟩
  simpa only [dualPairing_eq_inner_rieszEquiv_symm, real_inner_comm] using
    hweak ((rieszEquiv n s).symm f)

/-- **Sequential weak+strong compactness on `ToroidalVecZeroMean`**: norm-bounded sequences have a
subsequence converging weakly (inner product + `vecDualPairing`) and strongly at order `t < s`. -/
theorem exists_vecZeroMean_subseq_weak_and_strong_tendsto (hts : t < s)
    {u : ℕ → ToroidalVecZeroMean n s} (hu : ∀ k, ‖u k‖ ≤ M) :
    ∃ (w : ToroidalVecZeroMean n s) (φ : ℕ → ℕ), StrictMono φ ∧ ‖w‖ ≤ M ∧
      (∀ g : ToroidalVecZeroMean n s, Tendsto (fun k ↦ ⟪u (φ k), g⟫_ℝ) atTop (𝓝 ⟪w, g⟫_ℝ)) ∧
      (∀ v : ToroidalVec n (-s),
        Tendsto (fun k ↦ vecDualPairing (ToroidalVecZeroMean.toVecCLM n s (u (φ k))) v) atTop
          (𝓝 (vecDualPairing (ToroidalVecZeroMean.toVecCLM n s w) v))) ∧
      Tendsto (fun k ↦ vecZeroMeanInclusion hts.le (u (φ k))) atTop
        (𝓝 (vecZeroMeanInclusion hts.le w)) := by
  obtain ⟨w, φ, hφ, hwM, hweak, hstrong⟩ :=
    exists_hilbert_subseq_weak_and_compact_tendsto (isCompactOperator_vecZeroMeanInclusion hts) hu
  refine ⟨w, φ, hφ, hwM, hweak, fun v ↦ ?_, hstrong⟩
  let ℓ : StrongDual ℝ (ToroidalVecZeroMean n s) :=
    ((vecDualPairingCLM n s).flip v).comp (ToroidalVecZeroMean.toVecCLM n s)
  have hℓ (x : ToroidalVecZeroMean n s) : vecDualPairing (ToroidalVecZeroMean.toVecCLM n s x) v =
      ⟪x, (InnerProductSpace.toDual ℝ (ToroidalVecZeroMean n s)).symm ℓ⟫_ℝ := by
    simpa [ℓ, vecDualPairingCLM_apply] using riesz_eval_eq_inner ℓ x
  simpa only [hℓ] using hweak _
end Compactness

end UnitAddTorus
