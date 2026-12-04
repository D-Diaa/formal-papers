module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Complex Fractional-Order Periodic Sobolev Spaces on Scaled Tori

Constructs the complex fractional-order periodic Sobolev Hilbert spaces
`UnitAddTorus.ComplexPeriodicSobolev d L s` ($H^s_{\mathrm{per}}([0, L]^d; \mathbb{C})$) for
`d : ℕ`, `L > 0`, and `s : ℝ` via Fourier coefficient sequences on `UnitAddTorus (Fin d)`.

## Main declarations

* `UnitAddTorus.complexPeriodicBoxMeasure_one`, `UnitAddTorus.periodicCL2ToVolCLE`,
  `UnitAddTorus.hasSum_inner_periodicBoxMeasure_complex`,
  `UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure_complex`,
  `UnitAddTorus.eq_of_mFourierCoeff_eq_complexPeriodic`: complex $L^2([0, L]^d)$ Fourier bridge.
* `UnitAddTorus.MemComplexPeriodicSobolev`, `UnitAddTorus.ComplexPeriodicSobolev`,
  `UnitAddTorus.ComplexPeriodicSobolev.toSeq`, `UnitAddTorus.ComplexPeriodicSobolev.toSeqLIE`,
  `UnitAddTorus.ComplexPeriodicSobolev.instCompleteSpace`,
  `UnitAddTorus.ComplexPeriodicSobolev.hasSum_inner`,
  `UnitAddTorus.ComplexPeriodicSobolev.hasSum_norm_sq`,
  `UnitAddTorus.ComplexPeriodicSobolev.norm_sq_eq_tsum`: fractional Sobolev Hilbert spaces.
* `UnitAddTorus.ComplexPeriodicSobolev.single`, `UnitAddTorus.ComplexPeriodicSobolev.ofTrigSum`,
  `UnitAddTorus.ComplexPeriodicSobolev.freqTrunc`,
  `UnitAddTorus.ComplexPeriodicSobolev.tendsto_freqTrunc`: monomials and truncation density.
* `UnitAddTorus.ComplexPeriodicSobolev.toLower`, `UnitAddTorus.ComplexPeriodicSobolev.toL2CLE`,
  `UnitAddTorus.ComplexPeriodicSobolev.ofL2`, `UnitAddTorus.ComplexPeriodicSobolev.toL2CLM`,
  `UnitAddTorus.ComplexPeriodicSobolev.toL2`, `UnitAddTorus.ComplexPeriodicSobolev.toL2_injective`,
  `UnitAddTorus.ComplexPeriodicSobolev.denseRange_toL2CLM`: embeddings and $L^2$ bridge.
* `UnitAddTorus.ComplexPeriodicSobolev.freqTruncCLM`,
  `UnitAddTorus.ComplexPeriodicSobolev.isCompactOperator_toLower`,
  `UnitAddTorus.ComplexPeriodicSobolev.isCompactOperator_toL2CLM`: Rellich compactness.
* `UnitAddTorus.complexPeriodicMean`, `UnitAddTorus.IsComplexPeriodicZeroMean`,
  `UnitAddTorus.complexPeriodicMeanProj`, `UnitAddTorus.complexPeriodicFluctProj`,
  `UnitAddTorus.complexPeriodicMultiplierCLM`: mean projection and Fourier multipliers.
* `UnitAddTorus.ComplexPeriodicSobolev.exists_nontrivial_witness_three_quarters`:
  non-vacuity witness at `d = 1`, `L = 1`, `s = 3 / 4`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Complex $L^2$ Scaling and Fourier Bridge on `UnitAddTorus (Fin d)` -/

section ComplexL2Scaling

private def lpCastComplexMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastComplexMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastComplexMeasure h f) n = mFourierCoeff f n := by subst h; rfl

private theorem integral_conj_mul_lpCastComplexMeasure {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastComplexMeasure h f) t) * (lpCastComplexMeasure h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by subst h; rfl

/-- Canonical Fourier linear isometry `Lp ℂ 2 volume ≃ₗᵢ[ℂ] ℓ²(Fin d → ℤ, ℂ)`. -/
def unitTorusFourierLIE (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  ((TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d) ▸
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle))).trans mFourierBasis.repr

@[simp] theorem unitTorusFourierLIE_apply {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (n : Fin d → ℤ) :
    unitTorusFourierLIE d f n = mFourierCoeff f n := by
  change mFourierBasis.repr
    ((lpCastComplexMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))) f) n =
    mFourierCoeff f n
  exact (mFourierBasis_repr _ n).trans (mFourierCoeff_lpCastComplexMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) f n)

private theorem hasSum_prod_mFourierCoeff_vol_complex {d : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun n ↦ conj (mFourierCoeff f n) * mFourierCoeff g n) (∫ t, conj (f t) * g t) := by
  let e := lpCastComplexMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
  have hL : (fun n ↦ conj (mFourierCoeff (e f) n) * mFourierCoeff (e g) n) =
      fun n ↦ conj (mFourierCoeff f n) * mFourierCoeff g n := funext fun n ↦ by
    rw [mFourierCoeff_lpCastComplexMeasure, mFourierCoeff_lpCastComplexMeasure]
  exact hL ▸ (integral_conj_mul_lpCastComplexMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) f g) ▸
    hasSum_prod_mFourierCoeff (e f) (e g)

/-- For `L = 1`, `periodicBoxMeasure d 1` equals `volume`. -/
@[simp] theorem complexPeriodicBoxMeasure_one (d : ℕ) :
    periodicBoxMeasure d 1 = (volume : Measure (UnitAddTorus (Fin d))) := by
  simp [periodicBoxMeasure_def]

private theorem mFourierCoeff_congr_ae {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (n : d → ℤ) :
    mFourierCoeff f n = mFourierCoeff g n := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Canonical `ℂ`-continuous linear equivalence `Lp ℂ 2 (periodicBoxMeasure d L) ≃L[ℂ]
Lp ℂ 2 volume` for `0 < L`, preserving underlying functions almost everywhere. -/
def periodicCL2ToVolCLE (d : ℕ) {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (periodicBoxMeasure d L) ≃L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  have hpos : 0 < L ^ d := pow_pos hL d
  have hle₁ : (volume : Measure (UnitAddTorus (Fin d))) ≤
      ENNReal.ofReal (L ^ d)⁻¹ • periodicBoxMeasure d L := by
    rw [periodicBoxMeasure_def, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hpos).le,
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  have hle₂ : periodicBoxMeasure d L ≤
      ENNReal.ofReal (L ^ d) • (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [periodicBoxMeasure_def]
  let fwdR := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top hle₁
  let bwdR := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top hle₂
  let fwd : Lp ℂ 2 (periodicBoxMeasure d L) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    { toLinearMap :=
        { toFun := fwdR
          map_add' := fwdR.map_add'
          map_smul' := fun c f ↦ Lp.ext (by
            filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ (c • f),
              Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ f,
              (ae_periodicBoxMeasure_iff hL).1 (Lp.coeFn_smul c f),
              Lp.coeFn_smul c (fwdR f)] with x hx1 hx2 hs1 hs2
            change fwdR (c • f) x = (c • fwdR f) x
            rw [hx1, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hx2]) }
      cont := fwdR.continuous }
  let bwd : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ]
      Lp ℂ 2 (periodicBoxMeasure d L) :=
    { toLinearMap :=
        { toFun := bwdR
          map_add' := bwdR.map_add'
          map_smul' := fun c g ↦ Lp.ext (by
            filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ (c • g),
              Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ g,
              (ae_periodicBoxMeasure_iff hL).2 (Lp.coeFn_smul c g),
              Lp.coeFn_smul c (bwdR g)] with x hx1 hx2 hs1 hs2
            change bwdR (c • g) x = (c • bwdR g) x
            rw [hx1, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hx2]) }
      cont := bwdR.continuous }
  refine ContinuousLinearEquiv.equivOfInverse fwd bwd (fun f ↦ Lp.ext ?_) (fun g ↦ Lp.ext ?_)
  · exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ (fwdR f)).trans
      ((ae_periodicBoxMeasure_iff hL).2
        (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ f))
  · exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₁ (bwdR g)).trans
      ((ae_periodicBoxMeasure_iff hL).1
        (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle₂ g))

theorem coeFn_periodicCL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    (periodicCL2ToVolCLE d hL u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top _ u

theorem coeFn_periodicCL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ((periodicCL2ToVolCLE d hL).symm u : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top _ u

@[simp] theorem mFourierCoeff_periodicCL2ToVolCLE {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (periodicCL2ToVolCLE d hL u : UnitAddTorus (Fin d) → ℂ) k =
      mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k :=
  mFourierCoeff_congr_ae (coeFn_periodicCL2ToVolCLE hL u) k

@[simp] theorem mFourierCoeff_periodicCL2ToVolCLE_symm {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    mFourierCoeff ((periodicCL2ToVolCLE d hL).symm u : UnitAddTorus (Fin d) → ℂ) k =
      mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k :=
  mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (coeFn_periodicCL2ToVolCLE_symm hL u)) k

theorem inner_periodicBoxMeasure_complex {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ⟪u, v⟫_ℂ = ((L ^ d : ℝ) : ℂ) * ⟪periodicCL2ToVolCLE d hL u, periodicCL2ToVolCLE d hL v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, integral_periodicBoxMeasure hL.le, Complex.real_smul]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_periodicCL2ToVolCLE hL u, coeFn_periodicCL2ToVolCLE hL v] with x hu hv
  rw [hu, hv]

theorem norm_sq_periodicBoxMeasure_complex {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ‖u‖ ^ 2 = L ^ d * ‖periodicCL2ToVolCLE d hL u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_periodicBoxMeasure_complex hL u u)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  simpa only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner] using h

theorem hasSum_inner_periodicBoxMeasure_complex {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u v : Lp ℂ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦ ((L ^ d : ℝ) : ℂ) *
        ⟪mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k,
          mFourierCoeff (v : UnitAddTorus (Fin d) → ℂ) k⟫_ℂ) ⟪u, v⟫_ℂ := by
  rw [inner_periodicBoxMeasure_complex hL u v]
  have h := (hasSum_prod_mFourierCoeff_vol_complex
    (periodicCL2ToVolCLE d hL u) (periodicCL2ToVolCLE d hL v)).mul_left ((L ^ d : ℝ) : ℂ)
  have hinner : ∫ t, conj ((periodicCL2ToVolCLE d hL u) t) * (periodicCL2ToVolCLE d hL v) t =
      ⟪periodicCL2ToVolCLE d hL u, periodicCL2ToVolCLE d hL v⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [RCLike.inner_apply, mul_comm])
  rw [hinner] at h; refine h.congr_fun fun k ↦ ?_
  simp only [mFourierCoeff_periodicCL2ToVolCLE, RCLike.inner_apply]; ring

theorem hasSum_norm_sq_periodicBoxMeasure_complex {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    HasSum (fun k : Fin d → ℤ ↦ L ^ d * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2)
      (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner_periodicBoxMeasure_complex hL u u)
  have hL_eq : (fun k : Fin d → ℤ ↦ Complex.reCLM (((L ^ d : ℝ) : ℂ) *
        ⟪mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k,
          mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k⟫_ℂ)) =
      fun k : Fin d → ℤ ↦ L ^ d * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
    funext fun k ↦ by
      simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR_eq : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL_eq, hR_eq] at h

theorem eq_of_mFourierCoeff_eq_complexPeriodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    {u v : Lp ℂ 2 (periodicBoxMeasure d L)}
    (h : ∀ k : Fin d → ℤ,
      mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k =
        mFourierCoeff (v : UnitAddTorus (Fin d) → ℂ) k) : u = v := by
  apply (periodicCL2ToVolCLE d hL).injective; refine eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_periodicCL2ToVolCLE, mFourierCoeff_periodicCL2ToVolCLE, h k]

end ComplexL2Scaling

/-! ### 2. Complex Fractional-Order Periodic Sobolev Space `ComplexPeriodicSobolev d L s` -/

section SpaceDef

/-- Membership predicate for $H^s_{\mathrm{per}}([0, L]^d; \mathbb{C})$. -/
def MemComplexPeriodicSobolev {d : ℕ} (L s : ℝ) (c : (Fin d → ℤ) → ℂ) : Prop :=
  Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * ‖c k‖ ^ 2

theorem memComplexPeriodicSobolev_def {d : ℕ} (L s : ℝ) (c : (Fin d → ℤ) → ℂ) :
    MemComplexPeriodicSobolev L s c ↔
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * ‖c k‖ ^ 2 := Iff.rfl
@[simp] theorem memComplexPeriodicSobolev_iff {d : ℕ} (L s : ℝ) (c : (Fin d → ℤ) → ℂ) :
    MemComplexPeriodicSobolev L s c ↔
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * ‖c k‖ ^ 2 := Iff.rfl

private theorem one_add_periodicFreqSq_pos {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    0 < 1 + periodicFreqSq L k := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
private theorem one_add_periodicFreqSq_rpow_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s := Real.rpow_pos_of_pos (one_add_periodicFreqSq_pos L k) s
private theorem one_add_periodicFreqSq_rpow_nonneg {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 ≤ (1 + periodicFreqSq L k) ^ s := (one_add_periodicFreqSq_rpow_pos L s k).le

theorem memComplexPeriodicSobolev_zero (d : ℕ) (L s : ℝ) :
    MemComplexPeriodicSobolev (d := d) L s 0 := by simp [MemComplexPeriodicSobolev]

theorem MemComplexPeriodicSobolev.add {d : ℕ} {L s : ℝ} {c₁ c₂ : (Fin d → ℤ) → ℂ}
    (h₁ : MemComplexPeriodicSobolev L s c₁) (h₂ : MemComplexPeriodicSobolev L s c₂) :
    MemComplexPeriodicSobolev L s (c₁ + c₂) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_rpow_pos L s k])
    (fun k ↦ ?_) ((Summable.add h₁ h₂).mul_left 2)
  have hnorm : ‖(c₁ + c₂) k‖ ^ 2 ≤ 2 * (‖c₁ k‖ ^ 2 + ‖c₂ k‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c₁ k) (c₂ k)) 2
    rw [Pi.add_apply]; nlinarith [sq_nonneg (‖c₁ k‖ - ‖c₂ k‖)]
  calc (1 + periodicFreqSq L k) ^ s * ‖(c₁ + c₂) k‖ ^ 2
      ≤ (1 + periodicFreqSq L k) ^ s * (2 * (‖c₁ k‖ ^ 2 + ‖c₂ k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm (one_add_periodicFreqSq_rpow_nonneg L s k)
    _ = 2 * ((1 + periodicFreqSq L k) ^ s * ‖c₁ k‖ ^ 2 +
          (1 + periodicFreqSq L k) ^ s * ‖c₂ k‖ ^ 2) := by ring

theorem MemComplexPeriodicSobolev.smul {d : ℕ} {L s : ℝ} (a : ℂ) {c : (Fin d → ℤ) → ℂ}
    (h : MemComplexPeriodicSobolev L s c) : MemComplexPeriodicSobolev L s (a • c) :=
  (h.mul_left (‖a‖ ^ 2)).congr fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
theorem MemComplexPeriodicSobolev.neg {d : ℕ} {L s : ℝ} {c : (Fin d → ℤ) → ℂ}
    (h : MemComplexPeriodicSobolev L s c) : MemComplexPeriodicSobolev L s (-c) := by
  simpa only [neg_one_smul] using h.smul (-1)
theorem MemComplexPeriodicSobolev.sub {d : ℕ} {L s : ℝ} {c₁ c₂ : (Fin d → ℤ) → ℂ}
    (h₁ : MemComplexPeriodicSobolev L s c₁) (h₂ : MemComplexPeriodicSobolev L s c₂) :
    MemComplexPeriodicSobolev L s (c₁ - c₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem MemComplexPeriodicSobolev.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c : (Fin d → ℤ) → ℂ} (hc : MemComplexPeriodicSobolev L s₂ c) :
    MemComplexPeriodicSobolev L s₁ c :=
  Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_rpow_pos L s₁ k])
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h) (sq_nonneg _)) hc

/-- **Complex fractional-order periodic Sobolev Hilbert space**
$H^s_{\mathrm{per}}([0, L]^d; \mathbb{C})$ on the $d$-torus of period `L : ℝ`. -/
@[ext] structure ComplexPeriodicSobolev (d : ℕ) (L s : ℝ) where
  /-- Fourier coefficient sequence indexed by `ℤ^d`. -/
  coeff : (Fin d → ℤ) → ℂ
  mem : MemComplexPeriodicSobolev L s coeff

end SpaceDef

namespace ComplexPeriodicSobolev

section BasicAlgebra

variable {d : ℕ} {L s : ℝ}

theorem coeff_injective : Function.Injective (coeff : ComplexPeriodicSobolev d L s → _) :=
  fun _ _ ↦ ComplexPeriodicSobolev.ext

/-- Mode-wise weight `Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)`. -/
def modeScale (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)
theorem modeScale_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s) := rfl
theorem modeScale_nonneg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : 0 ≤ modeScale d L s k :=
  Real.sqrt_nonneg _
theorem modeScale_pos {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) : 0 < modeScale d L s k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_rpow_pos L s k))
theorem modeScale_sq {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ s :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_rpow_nonneg L s k))

instance instZero : Zero (ComplexPeriodicSobolev d L s) :=
  ⟨⟨0, by exact memComplexPeriodicSobolev_zero d L s⟩⟩
instance instAdd : Add (ComplexPeriodicSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, by exact u.mem.add v.mem⟩⟩
instance instNeg : Neg (ComplexPeriodicSobolev d L s) :=
  ⟨fun u ↦ ⟨-u.coeff, by exact u.mem.neg⟩⟩
instance instSub : Sub (ComplexPeriodicSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, by exact u.mem.sub v.mem⟩⟩
instance instSMulComplex : SMul ℂ (ComplexPeriodicSobolev d L s) :=
  ⟨fun c u ↦ ⟨c • u.coeff, by exact u.mem.smul c⟩⟩
instance instSMulNat : SMul ℕ (ComplexPeriodicSobolev d L s) := ⟨fun n u ↦ (n : ℂ) • u⟩
instance instSMulInt : SMul ℤ (ComplexPeriodicSobolev d L s) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp] theorem zero_coeff (k : Fin d → ℤ) : (0 : ComplexPeriodicSobolev d L s).coeff k = 0 := rfl
@[simp] theorem add_coeff (u v : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl
@[simp] theorem neg_coeff (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (-u).coeff k = -u.coeff k := rfl
@[simp] theorem sub_coeff (u v : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl
@[simp] theorem smul_coeff (c : ℂ) (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (c • u).coeff k = c * u.coeff k := rfl

instance instAddCommGroup : AddCommGroup (ComplexPeriodicSobolev d L s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)
instance instModuleComplex : Module ℂ (ComplexPeriodicSobolev d L s) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- The Fourier coefficient map as a `ℂ`-linear map. -/
def coeffₗ : ComplexPeriodicSobolev d L s →ₗ[ℂ] (Fin d → ℤ) → ℂ where
  toFun := coeff; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem coeffₗ_apply (u : ComplexPeriodicSobolev d L s) : coeffₗ u = u.coeff := rfl
@[simp] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → ComplexPeriodicSobolev d L s)
    (k : Fin d → ℤ) : (∑ i ∈ S, u i).coeff k = ∑ i ∈ S, (u i).coeff k := by
  simpa only [coeffₗ_apply, Finset.sum_apply] using
    congrFun (map_sum (coeffₗ (d := d) (L := L) (s := s)) u S) k

end BasicAlgebra

section HilbertInstances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem memℓp_weightedCoeffs (u : ComplexPeriodicSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦ (modeScale d L s k : ℝ) • u.coeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.mem.mul_left (L ^ d)).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (modeScale_nonneg _ _ _ _), mul_pow, modeScale_sq hL.out.le]; ring

private theorem memℓp_inv_weightedCoeffs (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    MemComplexPeriodicSobolev L s (fun k ↦ ((modeScale d L s k)⁻¹ : ℝ) • a k) := by
  have ha := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 a.2
  refine (ha.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (modeScale_nonneg _ _ _ _)), mul_pow, inv_pow,
    modeScale_sq hL.out.le]
  field_simp [(pow_pos hL.out d).ne', (one_add_periodicFreqSq_rpow_pos L s k).ne']

/-- Construct `ComplexPeriodicSobolev d L s` from `ℓ²(Fin d → ℤ, ℂ)`. -/
def ofSeq (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) : ComplexPeriodicSobolev d L s where
  coeff k := ((modeScale d L s k)⁻¹ : ℝ) • a k
  mem := by exact memℓp_inv_weightedCoeffs a
@[simp] theorem coeff_ofSeq (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (k : Fin d → ℤ) :
    (ofSeq (d := d) (L := L) (s := s) a).coeff k = ((modeScale d L s k)⁻¹ : ℂ) * a k := by
  simp [ofSeq, Complex.real_smul]

/-- Linear equivalence `ComplexPeriodicSobolev d L s ≃ₗ[ℂ] ℓ²(Fin d → ℤ, ℂ)`. -/
def toSeq : ComplexPeriodicSobolev d L s ≃ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (modeScale d L s k : ℝ) • u.coeff k, by exact memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; change (modeScale d L s k : ℝ) • (u + v).coeff k =
      (modeScale d L s k : ℝ) • u.coeff k + (modeScale d L s k : ℝ) • v.coeff k
    rw [add_coeff, smul_add]
  map_smul' c u := by
    ext k
    change (modeScale d L s k : ℝ) • (c • u).coeff k =
      c * ((modeScale d L s k : ℝ) • u.coeff k)
    rw [smul_coeff, Complex.real_smul, Complex.real_smul]; ring
  invFun := ofSeq
  left_inv u := by
    ext k; change ((modeScale d L s k)⁻¹ : ℝ) • (modeScale d L s k : ℝ) • u.coeff k = u.coeff k
    rw [smul_smul, inv_mul_cancel₀ (modeScale_pos hL.out s k).ne', one_smul]
  right_inv a := by
    ext k; change (modeScale d L s k : ℝ) • ((modeScale d L s k)⁻¹ : ℝ) • a k = a k
    rw [smul_smul, mul_inv_cancel₀ (modeScale_pos hL.out s k).ne', one_smul]

@[simp] theorem toSeq_apply (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    toSeq u k = (modeScale d L s k : ℂ) * u.coeff k := by
  change (modeScale d L s k : ℝ) • u.coeff k = _; rw [Complex.real_smul]
@[simp] theorem toSeq_symm_apply (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (toSeq (d := d) (L := L) (s := s)).symm a = ofSeq a := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (ComplexPeriodicSobolev d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _
    (toSeq (d := d) (L := L) (s := s) : ComplexPeriodicSobolev d L s ≃ₗ[ℂ] _)
    (toSeq (d := d) (L := L) (s := s)).injective
instance instNormedSpace : NormedSpace ℂ (ComplexPeriodicSobolev d L s) :=
  fast_instance% NormedSpace.induced ℂ _ _
    (toSeq (d := d) (L := L) (s := s) : ComplexPeriodicSobolev d L s ≃ₗ[ℂ] _)
instance instInnerProductSpace : InnerProductSpace ℂ (ComplexPeriodicSobolev d L s) :=
  fast_instance% InnerProductSpace.induced
    (toSeq (d := d) (L := L) (s := s) : ComplexPeriodicSobolev d L s ≃ₗ[ℂ] _)

@[simp] theorem norm_toSeq (u : ComplexPeriodicSobolev d L s) : ‖toSeq u‖ = ‖u‖ := rfl
@[simp] theorem real_smul_coeff (r : ℝ) (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (r • u).coeff k = (r : ℂ) * u.coeff k := by rw [← Complex.coe_smul, smul_coeff]

/-- Linear isometric equivalence `ComplexPeriodicSobolev d L s ≃ₗᵢ[ℂ] ℓ²(Fin d → ℤ, ℂ)`. -/
def toSeqLIE : ComplexPeriodicSobolev d L s ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toSeq (d := d) (L := L) (s := s) with norm_map' := fun _ ↦ rfl }

@[simp] theorem coe_toSeqLIE :
    ⇑(toSeqLIE (d := d) (L := L) (s := s)) = toSeq (d := d) (L := L) (s := s) := rfl
@[simp] theorem coe_toSeqLIE_symm :
    ⇑(toSeqLIE (d := d) (L := L) (s := s)).symm = ofSeq (d := d) (L := L) (s := s) := rfl

instance instCompleteSpace : CompleteSpace (ComplexPeriodicSobolev d L s) :=
  (toSeqLIE (d := d) (L := L) (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Parseval identity for `⟪u, v⟫_ℂ`. -/
theorem hasSum_inner (u v : ComplexPeriodicSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦ ((L ^ d : ℝ) : ℂ) *
        (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ) ⟪u, v⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  rw [toSeq_apply, toSeq_apply]
  change ((L ^ d : ℝ) : ℂ) * (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ =
    ⟪(modeScale d L s k : ℂ) * u.coeff k, (modeScale d L s k : ℂ) * v.coeff k⟫_ℂ
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((modeScale d L s k : ℂ) * (modeScale d L s k : ℂ)) =
      ((L ^ d : ℝ) : ℂ) * (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, modeScale_sq hL.out.le, Complex.ofReal_mul]
  rw [← hsq]; ring

theorem inner_eq_tsum (u v : ComplexPeriodicSobolev d L s) :
    ⟪u, v⟫_ℂ = ((L ^ d : ℝ) : ℂ) * ∑' k : Fin d → ℤ,
      (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ := by
  rw [← (hasSum_inner u v).tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

/-- Plancherel identity for `‖u‖²` on `ComplexPeriodicSobolev d L s`. -/
theorem hasSum_norm_sq (u : ComplexPeriodicSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦ L ^ d * (1 + periodicFreqSq L k) ^ s * ‖u.coeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner u u)
  have hL_eq : (fun k : Fin d → ℤ ↦ Complex.reCLM (((L ^ d : ℝ) : ℂ) *
        (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * ⟪u.coeff k, u.coeff k⟫_ℂ)) =
      fun k : Fin d → ℤ ↦ L ^ d * (1 + periodicFreqSq L k) ^ s * ‖u.coeff k‖ ^ 2 :=
    funext fun k ↦ by
      simp only [Complex.reCLM_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR_eq : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL_eq, hR_eq] at h

theorem norm_sq_eq_tsum (u : ComplexPeriodicSobolev d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ s * ‖u.coeff k‖ ^ 2 := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun k ↦ by ring

theorem norm_coeff_le (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    ‖u.coeff k‖ ≤ (modeScale d L s k)⁻¹ * ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toSeq u) k
  rw [toSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeScale_nonneg _ _ _ _),
    norm_toSeq] at h
  exact (le_inv_mul_iff₀ (modeScale_pos hL.out s k)).2 h

/-- Continuous `k`-th Fourier coefficient functional. -/
def coeffCLM (k : Fin d → ℤ) : ComplexPeriodicSobolev d L s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.coeff k, map_add' := fun u v ↦ add_coeff u v k,
      map_smul' := fun c u ↦ smul_coeff c u k } (modeScale d L s k)⁻¹ (fun u ↦ norm_coeff_le u k)

@[simp] theorem coeffCLM_apply (k : Fin d → ℤ) (u : ComplexPeriodicSobolev d L s) :
    coeffCLM k u = u.coeff k := rfl

theorem opNorm_coeffCLM_le (k : Fin d → ℤ) :
    ‖(coeffCLM (d := d) (L := L) (s := s) k : ComplexPeriodicSobolev d L s →L[ℂ] ℂ)‖ ≤
      (modeScale d L s k)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (modeScale_nonneg _ _ _ _))
    (fun u ↦ norm_coeff_le u k)

end HilbertInstances

/-! ### 3. Fourier Monomials, Trigonometric Polynomials, and Frequency Truncation -/

section TrigAndTruncation

private theorem mem_single_coeff {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) (c : ℂ) :
    MemComplexPeriodicSobolev L s (Pi.single k c) := by
  classical
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj; simp [Pi.single_eq_of_ne hj]

section Construction

variable {d : ℕ} {L s : ℝ}

/-- Construct `ComplexPeriodicSobolev d L s` from a finite set `S` and `c`. -/
def ofFinsetCoeffs (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ComplexPeriodicSobolev d L s where
  coeff k := if k ∈ S then c k else 0
  mem := by exact summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]
@[simp] theorem coeff_ofFinsetCoeffs (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    (ofFinsetCoeffs (d := d) (L := L) (s := s) S c).coeff k = if k ∈ S then c k else 0 := rfl

/-- Construct `ComplexPeriodicSobolev d L s` for `∑ k ∈ S, c k • mFourier k`. -/
def ofTrigSum (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : ComplexPeriodicSobolev d L s :=
  ofFinsetCoeffs S c
@[simp] theorem coeff_ofTrigSum (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    (ofTrigSum (d := d) (L := L) (s := s) S c).coeff k = if k ∈ S then c k else 0 := rfl

/-- Finite-frequency truncation of `u : ComplexPeriodicSobolev d L s` to `S`. -/
def freqTrunc (S : Finset (Fin d → ℤ)) (u : ComplexPeriodicSobolev d L s) :
    ComplexPeriodicSobolev d L s := ofFinsetCoeffs S u.coeff
@[simp] theorem coeff_freqTrunc (S : Finset (Fin d → ℤ)) (u : ComplexPeriodicSobolev d L s)
    (k : Fin d → ℤ) : (freqTrunc S u).coeff k = if k ∈ S then u.coeff k else 0 := rfl

end Construction

section SingleAndDensity

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

omit hL in
private theorem modeScale_smul_piSingle (k j : Fin d → ℤ) (c : ℂ) :
    (modeScale d L s j : ℝ) • Pi.single (M := fun _ : Fin d → ℤ ↦ ℂ) k c j =
      lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k ((modeScale d L s k : ℝ) • c) j := by
  classical
  by_cases hj : j = k <;> simp [hj]

/-- The `k`-th Fourier monomial `c ↦ c • mFourier k` in `ComplexPeriodicSobolev d L s`. -/
def single (k : Fin d → ℤ) : ℂ →L[ℂ] ComplexPeriodicSobolev d L s :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨Pi.single k c, by exact mem_single_coeff L s k c⟩
      map_add' := fun x y ↦ ComplexPeriodicSobolev.ext
        (Pi.single_add (f := fun _ : Fin d → ℤ ↦ ℂ) k x y)
      map_smul' := fun a x ↦ ComplexPeriodicSobolev.ext (Pi.single_smul' k a x) }
    (modeScale d L s k) fun c ↦ by
      have h : toSeq (⟨Pi.single k c, mem_single_coeff L s k c⟩ : ComplexPeriodicSobolev d L s) =
          lp.single 2 k ((modeScale d L s k : ℝ) • c) :=
        lp.ext (funext fun j ↦ modeScale_smul_piSingle k j c)
      change ‖toSeq (⟨Pi.single k c, mem_single_coeff L s k c⟩ : ComplexPeriodicSobolev d L s)‖ ≤ _
      rw [h, lp.norm_single (by norm_num), norm_smul,
        Real.norm_of_nonneg (modeScale_nonneg d L s k)]

@[simp] theorem coeff_single (k : Fin d → ℤ) (c : ℂ) :
    (single (d := d) (L := L) (s := s) k c).coeff = Pi.single k c := rfl
@[simp] theorem toSeq_single (k : Fin d → ℤ) (c : ℂ) :
    toSeq (single (d := d) (L := L) (s := s) k c) =
      lp.single 2 k ((modeScale d L s k : ℝ) • c) :=
  lp.ext (funext fun j ↦ modeScale_smul_piSingle k j c)
@[simp] theorem norm_single (k : Fin d → ℤ) (c : ℂ) :
    ‖single (d := d) (L := L) (s := s) k c‖ = modeScale d L s k * ‖c‖ := by
  rw [← norm_toSeq, toSeq_single, lp.norm_single (by norm_num), norm_smul,
    Real.norm_of_nonneg (modeScale_nonneg d L s k)]
theorem ofTrigSum_eq_sum_single (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ofTrigSum (d := d) (L := L) (s := s) S c = ∑ k ∈ S, single k (c k) := by
  classical
  ext n; rw [coeff_ofTrigSum, sum_coeff]; by_cases hn : n ∈ S <;> simp [hn]

theorem hasSum_single (u : ComplexPeriodicSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦ single k (u.coeff k)) u := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toSeq u)).mapL
    ((toSeqLIE (d := d) (L := L) (s := s)).symm.toContinuousLinearEquiv :
      _ →L[ℂ] ComplexPeriodicSobolev d L s)
  convert h using 1
  · funext k; apply (toSeq (d := d) (L := L) (s := s)).injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      coe_toSeqLIE_symm, toSeq_single]
    change lp.single 2 k ((modeScale d L s k : ℝ) • u.coeff k) =
      toSeq ((toSeq (d := d) (L := L) (s := s)).symm (lp.single 2 k (toSeq u k)))
    rw [toSeq.apply_symm_apply]; ext j; by_cases hj : j = k
    · subst hj; simp [Complex.real_smul]
    · simp [hj]
  · exact ((toSeq (d := d) (L := L) (s := s)).symm_apply_apply u).symm

theorem continuousLinearMap_ext_single {F : Type*} [AddCommMonoid F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {f g : ComplexPeriodicSobolev d L s →L[ℂ] F}
    (h : ∀ k : Fin d → ℤ, f (single k 1) = g (single k 1)) : f = g := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h1 : ∀ k : Fin d → ℤ, f (single k (u.coeff k)) = g (single k (u.coeff k)) := fun k ↦ by
    have hk : single (d := d) (L := L) (s := s) k (u.coeff k) =
        u.coeff k • single (d := d) (L := L) (s := s) k 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hk, map_smul, map_smul, h k]
  exact ((hasSum_single u).mapL f).unique (by simpa only [h1] using (hasSum_single u).mapL g)

theorem tendsto_freqTrunc (u : ComplexPeriodicSobolev d L s) :
    Tendsto (fun S : Finset (Fin d → ℤ) ↦ freqTrunc S u) atTop (𝓝 u) := by
  have h := hasSum_single u; rw [HasSum] at h
  refine h.congr' (Eventually.of_forall fun S ↦ (ofTrigSum_eq_sum_single S u.coeff).symm)

theorem dense_finite_support_coeff :
    Dense {u : ComplexPeriodicSobolev d L s | (Function.support u.coeff).Finite} := by
  refine fun u ↦ mem_closure_of_tendsto (tendsto_freqTrunc u) (Eventually.of_forall fun S ↦ ?_)
  refine S.finite_toSet.subset fun k hk ↦ ?_
  by_contra hkS; exact hk (by simp [Finset.mem_coe.not.1 hkS])

end SingleAndDensity

end TrigAndTruncation

/-! ### 4. Continuous Inclusions `toLower` and $L^2$ Bridges -/

section InclusionsAndL2

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Continuous `ℂ`-linear inclusion `H^{s₂} →L[ℂ] H^{s₁}` for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    ComplexPeriodicSobolev d L s₂ →L[ℂ] ComplexPeriodicSobolev d L s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, by exact u.mem.of_le h⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]; let u' : ComplexPeriodicSobolev d L s₁ := ⟨u.coeff, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
          (pow_nonneg hL.out.le d)) (sq_nonneg _)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

@[simp] theorem coeff_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : ComplexPeriodicSobolev d L s₂)
    (k : Fin d → ℤ) : (toLower h u).coeff k = u.coeff k := rfl

theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) (L := L) h) := fun _ _ huv ↦
  ComplexPeriodicSobolev.ext (funext fun k ↦ by
    simpa only [coeff_toLower] using
      congrArg (fun w : ComplexPeriodicSobolev d L s₁ ↦ w.coeff k) huv)

theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : ComplexPeriodicSobolev d L s₂) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
      (pow_nonneg hL.out.le d)) (sq_nonneg _)) (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

theorem opNorm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    ‖(toLower (d := d) (L := L) h :
      ComplexPeriodicSobolev d L s₂ →L[ℂ] ComplexPeriodicSobolev d L s₁)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u ↦ (norm_toLower_le h u).trans_eq (one_mul _).symm)
@[simp] theorem toLower_refl {s : ℝ} (u : ComplexPeriodicSobolev d L s) : toLower le_rfl u = u := by
  ext k; rfl
@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : ComplexPeriodicSobolev d L s₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by ext k; rfl
theorem denseRange_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    DenseRange (toLower (d := d) (L := L) h) := fun v ↦
  mem_closure_of_tendsto (tendsto_freqTrunc v)
    (Eventually.of_forall fun S ↦ ⟨ofFinsetCoeffs S v.coeff, by ext k; rfl⟩)

omit hL in
private theorem memℓp_of_memComplexZero (u : ComplexPeriodicSobolev d L 0) : Memℓp u.coeff 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa [MemComplexPeriodicSobolev, ENNReal.toReal_ofNat, Real.rpow_two] using u.mem

private theorem memComplexZero_of_lp (f : Lp ℂ 2 (periodicBoxMeasure d L)) :
    MemComplexPeriodicSobolev L 0 (fun k ↦ mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k) := by
  refine ((hasSum_norm_sq_periodicBoxMeasure_complex hL.out f).summable.mul_left (L ^ d)⁻¹).congr
    fun k ↦ ?_
  rw [Real.rpow_zero, one_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hL.out d).ne', one_mul]

/-- Canonical `ℂ`-linear isometric equivalence `ComplexPeriodicSobolev d L 0 ≃ₗᵢ[ℂ]
Lp ℂ 2 (periodicBoxMeasure d L)`. -/
def toL2CLE : ComplexPeriodicSobolev d L 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (periodicBoxMeasure d L) where
  toFun u := (periodicCL2ToVolCLE d hL.out).symm
    ((unitTorusFourierLIE d).symm ⟨u.coeff, by exact memℓp_of_memComplexZero u⟩)
  invFun f := ⟨fun k ↦ mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k,
    by exact memComplexZero_of_lp f⟩
  map_add' u v := by rw [← map_add, ← map_add]; exact congrArg _ (congrArg _ (lp.ext rfl))
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul, ← map_smul]; exact congrArg _ (congrArg _ (lp.ext rfl))
  left_inv u := by
    ext k; dsimp only
    rw [mFourierCoeff_periodicCL2ToVolCLE_symm, ← unitTorusFourierLIE_apply,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv f := by
    apply (periodicCL2ToVolCLE d hL.out).injective; apply (unitTorusFourierLIE d).injective
    dsimp only; rw [ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    ext k; rw [unitTorusFourierLIE_apply, mFourierCoeff_periodicCL2ToVolCLE]
  norm_map' u := by
    let y := (periodicCL2ToVolCLE d hL.out).symm
      ((unitTorusFourierLIE d).symm ⟨u.coeff, memℓp_of_memComplexZero u⟩)
    change ‖y‖ = ‖u‖
    have hsq : ‖y‖ ^ 2 = ‖u‖ ^ 2 := by
      dsimp only [y]
      rw [norm_sq_periodicBoxMeasure_complex hL.out, ContinuousLinearEquiv.apply_symm_apply,
        LinearIsometryEquiv.norm_map]
      have hlp := lp.hasSum_norm (p := 2) (by norm_num)
        (⟨u.coeff, memℓp_of_memComplexZero u⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      have hu := hasSum_norm_sq u; simp only [Real.rpow_zero, mul_one] at hu
      rw [← (hlp.mul_left (L ^ d)).tsum_eq, ← hu.tsum_eq]
    nlinarith [norm_nonneg y, norm_nonneg u]

/-- Inverse `Lp ℂ 2 (periodicBoxMeasure d L) ≃ₗᵢ[ℂ] ComplexPeriodicSobolev d L 0`. -/
def ofL2 : Lp ℂ 2 (periodicBoxMeasure d L) ≃ₗᵢ[ℂ] ComplexPeriodicSobolev d L 0 :=
  (toL2CLE (d := d) (L := L)).symm
@[simp] theorem toL2CLE_ofL2 (f : Lp ℂ 2 (periodicBoxMeasure d L)) :
    toL2CLE (ofL2 (d := d) (L := L) f) = f := (toL2CLE (d := d) (L := L)).apply_symm_apply f
@[simp] theorem ofL2_toL2CLE (u : ComplexPeriodicSobolev d L 0) :
    ofL2 (toL2CLE (d := d) (L := L) u) = u := (toL2CLE (d := d) (L := L)).symm_apply_apply u
@[simp] theorem mFourierCoeff_toL2CLE (u : ComplexPeriodicSobolev d L 0) (k : Fin d → ℤ) :
    mFourierCoeff (toL2CLE (d := d) (L := L) u : UnitAddTorus (Fin d) → ℂ) k = u.coeff k := by
  change mFourierCoeff (((periodicCL2ToVolCLE d hL.out).symm
    ((unitTorusFourierLIE d).symm ⟨u.coeff, memℓp_of_memComplexZero u⟩)) :
      UnitAddTorus (Fin d) → ℂ) k = u.coeff k
  rw [mFourierCoeff_periodicCL2ToVolCLE_symm, ← unitTorusFourierLIE_apply,
    LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem coeff_ofL2 (f : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    (ofL2 (d := d) (L := L) f).coeff k = mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k := by
  have h := mFourierCoeff_toL2CLE (ofL2 (d := d) (L := L) f) k; rw [toL2CLE_ofL2] at h; exact h.symm

/-- Continuous `ℂ`-linear inclusion `ComplexPeriodicSobolev d L s →L[ℂ] Lp ℂ 2` (`0 ≤ s`). -/
def toL2CLM {s : ℝ} (hs : 0 ≤ s) :
    ComplexPeriodicSobolev d L s →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L) :=
  ((toL2CLE (d := d) (L := L)).toLinearIsometry.toContinuousLinearMap).comp (toLower hs)
/-- Underlying $L^2$ function associated with `u : ComplexPeriodicSobolev d L s` (`0 ≤ s`). -/
def toL2 {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s) :
    Lp ℂ 2 (periodicBoxMeasure d L) := toL2CLM hs u
theorem toL2_def {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s) :
    toL2 hs u = toL2CLM hs u := rfl
theorem toL2CLM_apply {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s) :
    toL2CLM hs u = toL2 hs u := rfl
@[simp] theorem toL2CLM_zero (u : ComplexPeriodicSobolev d L 0) :
    toL2CLM (d := d) (L := L) le_rfl u = toL2CLE u := by simp [toL2CLM]
@[simp] theorem toL2CLM_toLower {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : ComplexPeriodicSobolev d L s₂) :
    toL2CLM hs₁ (toLower h u) = toL2CLM (hs₁.trans h) u := by simp [toL2CLM]
theorem toL2CLM_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2CLM (d := d) (L := L) hs) :=
  (toL2CLE (d := d) (L := L)).injective.comp (toLower_injective hs)
theorem toL2_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2 (d := d) (L := L) hs) := toL2CLM_injective hs
theorem denseRange_toL2CLM {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (toL2CLM (d := d) (L := L) hs) :=
  (toL2CLE (d := d) (L := L)).surjective.denseRange.comp (denseRange_toLower hs)
    (toL2CLE (d := d) (L := L)).continuous
theorem norm_toL2CLM_le {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s) :
    ‖toL2CLM hs u‖ ≤ ‖u‖ := by
  change ‖toL2CLE (toLower hs u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_toLower_le hs u
theorem opNorm_toL2CLM_le {s : ℝ} (hs : 0 ≤ s) :
    ‖(toL2CLM (d := d) (L := L) hs :
      ComplexPeriodicSobolev d L s →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u ↦ (norm_toL2CLM_le hs u).trans_eq (one_mul _).symm)
@[simp] theorem mFourierCoeff_toL2CLM {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s)
    (k : Fin d → ℤ) :
    mFourierCoeff (toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) k = u.coeff k := by simp [toL2CLM]
@[simp] theorem mFourierCoeff_toL2 {s : ℝ} (hs : 0 ≤ s) (u : ComplexPeriodicSobolev d L s)
    (k : Fin d → ℤ) :
    mFourierCoeff (toL2 hs u : UnitAddTorus (Fin d) → ℂ) k = u.coeff k :=
  mFourierCoeff_toL2CLM hs u k
theorem mFourierCoeff_periodicCL2ToVolCLE_toL2 {s : ℝ} (hs : 0 ≤ s)
    (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    mFourierCoeff (periodicCL2ToVolCLE d hL.out (toL2 hs u) : UnitAddTorus (Fin d) → ℂ) k =
      u.coeff k := by rw [mFourierCoeff_periodicCL2ToVolCLE, mFourierCoeff_toL2 hs u k]

/-- Construct `ComplexPeriodicSobolev d L s` from `Lp ℂ 2` with `MemComplexPeriodicSobolev`. -/
def ofL2Mem {s : ℝ} (f : Lp ℂ 2 (periodicBoxMeasure d L))
    (hf : MemComplexPeriodicSobolev L s (fun k ↦ mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k)) :
    ComplexPeriodicSobolev d L s where
  coeff k := mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k; mem := by exact hf
@[simp] theorem toL2CLM_ofL2Mem {s : ℝ} (hs : 0 ≤ s) (f : Lp ℂ 2 (periodicBoxMeasure d L))
    (hf : MemComplexPeriodicSobolev L s (fun k ↦ mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k)) :
    toL2CLM hs (ofL2Mem f hf) = f := by
  apply eq_of_mFourierCoeff_eq_complexPeriodic hL.out; intro k; rw [mFourierCoeff_toL2CLM]; rfl

theorem toL2CLM_single {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) (c : ℂ) :
    toL2CLM (d := d) (L := L) hs (single k c) =
      ContinuousMap.toLp 2 (periodicBoxMeasure d L) ℂ (c • mFourier k) := by
  refine eq_of_mFourierCoeff_eq_complexPeriodic hL.out fun n ↦ ?_
  rw [mFourierCoeff_toL2CLM, coeff_single]
  let f : C(UnitAddTorus (Fin d), ℂ) := c • mFourier k
  have hae : ((ContinuousMap.toLp 2 (periodicBoxMeasure d L) ℂ f :
      Lp ℂ 2 (periodicBoxMeasure d L)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ c * mFourier k x :=
    (ae_periodicBoxMeasure_iff hL.out).1 (ContinuousMap.coeFn_toLp (periodicBoxMeasure d L) f)
  rw [mFourierCoeff_congr_ae hae n, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x • (c * mFourier k x)) =
      fun x ↦ c * mFourier (-n + k) x := funext fun x ↦ by rw [smul_eq_mul, mFourier_add]; ring
  rw [hfun, integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
  by_cases hnk : n = k
  · subst hnk; simp [Pi.single_eq_same]
  · have hne : -n + k ≠ 0 := fun h ↦ hnk (neg_add_eq_zero.1 h); simp [hne, Pi.single_eq_of_ne hnk]

theorem toL2CLM_ofTrigSum {s : ℝ} (hs : 0 ≤ s) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    toL2CLM (d := d) (L := L) hs (ofTrigSum S c) =
      ContinuousMap.toLp 2 (periodicBoxMeasure d L) ℂ (∑ k ∈ S, c k • mFourier k) := by
  rw [ofTrigSum_eq_sum_single, map_sum]; simp_rw [toL2CLM_single hs]
  symm; exact map_sum (ContinuousMap.toLp 2 (periodicBoxMeasure d L) ℂ) (fun k ↦ c k • mFourier k) S

theorem coeFn_toL2CLM_ofTrigSum {s : ℝ} (hs : 0 ≤ s) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    (toL2CLM (d := d) (L := L) hs (ofTrigSum S c) : UnitAddTorus (Fin d) → ℂ) =ᵐ[
        periodicBoxMeasure d L] fun x ↦ ∑ k ∈ S, c k * mFourier k x := by
  rw [toL2CLM_ofTrigSum hs S c]
  let g : C(UnitAddTorus (Fin d), ℂ) := ∑ k ∈ S, c k • mFourier k
  refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) g).mono fun x hx ↦ ?_
  simpa only [g, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using hx

theorem hasSum_inner_toL2CLM {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (u : ComplexPeriodicSobolev d L s₁) (v : ComplexPeriodicSobolev d L s₂) :
    HasSum (fun k : Fin d → ℤ ↦ ((L ^ d : ℝ) : ℂ) * ⟪u.coeff k, v.coeff k⟫_ℂ)
      ⟪toL2CLM hs₁ u, toL2CLM hs₂ v⟫_ℂ := by
  refine (hasSum_inner_periodicBoxMeasure_complex hL.out (toL2CLM hs₁ u)
    (toL2CLM hs₂ v)).congr_fun fun k ↦ ?_
  rw [mFourierCoeff_toL2CLM, mFourierCoeff_toL2CLM]

theorem inner_toL2CLM_eq_tsum {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (u : ComplexPeriodicSobolev d L s₁) (v : ComplexPeriodicSobolev d L s₂) :
    ⟪toL2CLM hs₁ u, toL2CLM hs₂ v⟫_ℂ =
      ((L ^ d : ℝ) : ℂ) * ∑' k : Fin d → ℤ, ⟪u.coeff k, v.coeff k⟫_ℂ := by
  rw [← (hasSum_inner_toL2CLM hs₁ hs₂ u v).tsum_eq, ← tsum_mul_left]

end InclusionsAndL2

/-! ### 5. Rellich--Kondrachov Compactness -/

section Compactness

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Symmetric wavevector box `[-R, R]^d ⊂ ℤ^d`. -/
def freqBox (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
theorem mem_freqBox_iff (d R : ℕ) (k : Fin d → ℤ) :
    k ∈ freqBox d R ↔ ∀ i : Fin d, -(R : ℤ) ≤ k i ∧ k i ≤ (R : ℤ) := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Continuous finite-frequency truncation operator `freqTruncCLM s₁ s₂ S`. -/
def freqTruncCLM (s₁ s₂ : ℝ) (S : Finset (Fin d → ℤ)) :
    ComplexPeriodicSobolev d L s₂ →L[ℂ] ComplexPeriodicSobolev d L s₁ :=
  ∑ k ∈ S, (ComplexPeriodicSobolev.single (d := d) (L := L) (s := s₁) k).comp
    (ComplexPeriodicSobolev.coeffCLM (d := d) (L := L) (s := s₂) k)
@[simp] theorem coeff_freqTruncCLM (s₁ s₂ : ℝ) (S : Finset (Fin d → ℤ))
    (u : ComplexPeriodicSobolev d L s₂) (k : Fin d → ℤ) :
    (freqTruncCLM (d := d) (L := L) s₁ s₂ S u).coeff k = if k ∈ S then u.coeff k else 0 := by
  classical
  simp only [freqTruncCLM, FunLike.coe_sum, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Finset.sum_apply, ComplexPeriodicSobolev.sum_coeff, ComplexPeriodicSobolev.coeff_single,
    ComplexPeriodicSobolev.coeffCLM_apply]
  by_cases hk : k ∈ S <;> simp [hk]
theorem freqTruncCLM_apply {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (S : Finset (Fin d → ℤ))
    (u : ComplexPeriodicSobolev d L s₂) :
    freqTruncCLM (d := d) (L := L) s₁ s₂ S u = toLower h (freqTrunc S u) := by ext k; simp
theorem isCompactOperator_freqTruncCLM (s₁ s₂ : ℝ) (S : Finset (Fin d → ℤ)) :
    IsCompactOperator (freqTruncCLM (d := d) (L := L) s₁ s₂ S) := by
  refine Finset.sum_induction _ (fun G : ComplexPeriodicSobolev d L s₂ →L[ℂ]
      ComplexPeriodicSobolev d L s₁ ↦ IsCompactOperator G)
    (fun _ _ hG hG' ↦ hG.add hG') isCompactOperator_zero fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (ComplexPeriodicSobolev.coeffCLM (d := d) (L := L) (s := s₂) k)).clm_comp
    (ComplexPeriodicSobolev.single (d := d) (L := L) (s := s₁) k)

/-- Tail operator-norm bound for `toLower h - freqTruncCLM s₁ s₂ (freqBox d R)` (`s₁ < s₂`). -/
theorem norm_toLower_sub_freqTruncCLM_le {s₁ s₂ : ℝ} (h : s₁ < s₂) (R : ℕ) :
    ‖toLower (d := d) (L := L) h.le - freqTruncCLM (d := d) (L := L) s₁ s₂ (freqBox d R)‖ ≤
      (1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ ((s₁ - s₂) / 2) := by
  let α : ℝ := 1 + (2 * Real.pi * (R : ℝ) / L) ^ 2
  have hα_pos : 0 < α := by positivity
  have hbound_nn : 0 ≤ α ^ ((s₁ - s₂) / 2) := Real.rpow_nonneg hα_pos.le _
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun u ↦ ?_
  let g : ComplexPeriodicSobolev d L s₁ :=
    (toLower (d := d) (L := L) h.le - freqTruncCLM (d := d) (L := L) s₁ s₂ (freqBox d R)) u
  have hg_coeff (k : Fin d → ℤ) : g.coeff k = if k ∈ freqBox d R then 0 else u.coeff k := by
    by_cases hk : k ∈ freqBox d R <;> simp [g, hk]
  have hsq : ‖g‖ ^ 2 ≤ α ^ (s₁ - s₂) * ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq g) ((hasSum_norm_sq u).mul_left (α ^ (s₁ - s₂)))
    rw [hg_coeff k]; by_cases hk : k ∈ freqBox d R
    · simp only [hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hα_pos.le _)
        (by positivity [one_add_periodicFreqSq_rpow_pos L s₂ k, hL.out])
    · simp only [hk, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, (R : ℝ) ≤ |(k i : ℝ)| := by
        by_contra hall; push Not at hall; apply hk; rw [mem_freqBox_iff]; intro i
        have hi := abs_le.1 (hall i).le; exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      have hfreq : (2 * Real.pi * (R : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
        have hsq_k : (R : ℝ) ^ 2 ≤ (k i : ℝ) ^ 2 := by
          rw [← sq_abs (k i : ℝ)]; exact pow_le_pow_left₀ (Nat.cast_nonneg R) hi 2
        have hterm : (2 * Real.pi * (R : ℝ) / L) ^ 2 ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
          rw [show (2 * Real.pi * (R : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (R : ℝ) ^ 2 by ring,
            show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (k i : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hsq_k (sq_nonneg _)
        rw [periodicFreqSq_def]
        exact hterm.trans (Finset.single_le_sum (f := fun j : Fin d ↦
          (2 * Real.pi * (k j : ℝ) / L) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have hrpow_le : (1 + periodicFreqSq L k) ^ (s₁ - s₂) ≤ α ^ (s₁ - s₂) :=
        Real.rpow_le_rpow_of_nonpos hα_pos (by dsimp [α]; linarith) (by linarith)
      have hsplit : (1 + periodicFreqSq L k) ^ s₁ =
          (1 + periodicFreqSq L k) ^ (s₁ - s₂) * (1 + periodicFreqSq L k) ^ s₂ := by
        rw [← Real.rpow_add (one_add_periodicFreqSq_pos L k), sub_add_cancel]
      calc L ^ d * (1 + periodicFreqSq L k) ^ s₁ * ‖u.coeff k‖ ^ 2
          = (1 + periodicFreqSq L k) ^ (s₁ - s₂) *
              (L ^ d * (1 + periodicFreqSq L k) ^ s₂ * ‖u.coeff k‖ ^ 2) := by rw [hsplit]; ring
        _ ≤ α ^ (s₁ - s₂) * (L ^ d * (1 + periodicFreqSq L k) ^ s₂ * ‖u.coeff k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hrpow_le
              (by positivity [one_add_periodicFreqSq_rpow_pos L s₂ k, hL.out])
  have hrpow_sq : (α ^ ((s₁ - s₂) / 2)) ^ 2 = α ^ (s₁ - s₂) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; congr 1; norm_num
  have hsq' : ‖g‖ ^ 2 ≤ (α ^ ((s₁ - s₂) / 2) * ‖u‖) ^ 2 := by rw [mul_pow, hrpow_sq]; exact hsq
  change ‖g‖ ≤ α ^ ((s₁ - s₂) / 2) * ‖u‖
  nlinarith [norm_nonneg g, mul_nonneg hbound_nn (norm_nonneg u)]

/-- **Rellich--Kondrachov compactness** on `ComplexPeriodicSobolev`:
for `s₁ < s₂`, `toLower h.le` is a compact operator. -/
theorem isCompactOperator_toLower {s₁ s₂ : ℝ} (h : s₁ < s₂) :
    IsCompactOperator (toLower (d := d) (L := L) h.le) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun R : ℕ ↦ freqTruncCLM (d := d) (L := L) s₁ s₂ (freqBox d R)) ?_
    (Eventually.of_forall fun R ↦ isCompactOperator_freqTruncCLM s₁ s₂ (freqBox d R))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmul : Tendsto (fun R : ℕ ↦ 2 * Real.pi / L * (R : ℝ)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (div_pos (by positivity) hL.out) tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun R : ℕ ↦ (2 * Real.pi * (R : ℝ) / L) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hmul).congr fun R ↦ by
      simp only [Function.comp_apply]; ring
  have hlim : Tendsto (fun R : ℕ ↦ (1 + (2 * Real.pi * (R : ℝ) / L) ^ 2) ^ ((s₁ - s₂) / 2))
      atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -((s₁ - s₂) / 2))).comp
      (tendsto_const_nhds.add_atTop hsq)).congr fun R ↦ by
        simp only [Function.comp_apply]; congr 1; ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hlim
  rw [norm_sub_rev]; exact norm_toLower_sub_freqTruncCLM_le h R

/-- **Rellich--Kondrachov compactness** into $L^2$: for `0 < s`, `toL2CLM hs.le` is compact. -/
theorem isCompactOperator_toL2CLM {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (toL2CLM (d := d) (L := L) hs.le) := by
  change IsCompactOperator (((toL2CLE (d := d) (L := L)).toLinearIsometry.toContinuousLinearMap) ∘
    (toLower (d := d) (L := L) hs.le))
  exact (isCompactOperator_toLower (d := d) (L := L) hs).clm_comp _

end Compactness

end ComplexPeriodicSobolev

/-! ### 6. Mean, Zero-Mean Subspace, Orthogonal Mean Projection, and Fourier Multipliers -/

section MeanAndProjection

variable {d : ℕ} {L s : ℝ}

/-- Spatial mean of `u : ComplexPeriodicSobolev d L s`, defined by `u.coeff 0`. -/
def complexPeriodicMean (u : ComplexPeriodicSobolev d L s) : ℂ := u.coeff 0
theorem complexPeriodicMean_def (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMean u = u.coeff 0 := rfl

/-- Zero-mean predicate on `ComplexPeriodicSobolev d L s`: `complexPeriodicMean u = 0`. -/
def IsComplexPeriodicZeroMean (u : ComplexPeriodicSobolev d L s) : Prop :=
  complexPeriodicMean u = 0
theorem isComplexPeriodicZeroMean_def (u : ComplexPeriodicSobolev d L s) :
    IsComplexPeriodicZeroMean u ↔ complexPeriodicMean u = 0 := Iff.rfl
@[simp] theorem isComplexPeriodicZeroMean_iff (u : ComplexPeriodicSobolev d L s) :
    IsComplexPeriodicZeroMean u ↔ u.coeff 0 = 0 := Iff.rfl

theorem complexPeriodicMean_eq_mFourierCoeff_zero [Fact (0 < L)] (hs : 0 ≤ s)
    (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMean u =
      mFourierCoeff (ComplexPeriodicSobolev.toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) 0 := by
  rw [complexPeriodicMean_def, ComplexPeriodicSobolev.mFourierCoeff_toL2CLM]

theorem complexPeriodicMean_eq_inv_mul_integral [hL : Fact (0 < L)] (hs : 0 ≤ s)
    (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMean u = ((L ^ d : ℝ) : ℂ)⁻¹ *
      ∫ x, (ComplexPeriodicSobolev.toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) x
        ∂(periodicBoxMeasure d L) := by
  rw [complexPeriodicMean_eq_mFourierCoeff_zero hs u,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_periodicBoxMeasure hL.out.le, Complex.real_smul]
  have hzero : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-(0 : Fin d → ℤ)) x •
      (ComplexPeriodicSobolev.toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) x) =
      (ComplexPeriodicSobolev.toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) :=
    funext fun x ↦ by simp [mFourier_zero]
  rw [hzero, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (pow_pos hL.out d).ne'),
    one_mul]

theorem isComplexPeriodicZeroMean_iff_integral_eq_zero [hL : Fact (0 < L)] (hs : 0 ≤ s)
    (u : ComplexPeriodicSobolev d L s) :
    IsComplexPeriodicZeroMean u ↔
      ∫ x, (ComplexPeriodicSobolev.toL2CLM hs u : UnitAddTorus (Fin d) → ℂ) x
        ∂(periodicBoxMeasure d L) = 0 := by
  have hne : (((L ^ d : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hL.out d).ne')
  rw [isComplexPeriodicZeroMean_def, complexPeriodicMean_eq_inv_mul_integral hs u,
    mul_eq_zero, or_iff_right hne]

/-- Constant function `1` in `ComplexPeriodicSobolev d L s`. -/
def complexPeriodicOne (d : ℕ) (L s : ℝ) [Fact (0 < L)] : ComplexPeriodicSobolev d L s :=
  ComplexPeriodicSobolev.single 0 1
/-- Spatial mean functional on `ComplexPeriodicSobolev d L s`. -/
def complexPeriodicMeanCLM (d : ℕ) (L s : ℝ) [Fact (0 < L)] :
    ComplexPeriodicSobolev d L s →L[ℂ] ℂ := ComplexPeriodicSobolev.coeffCLM 0

/-- Closed zero-mean subspace $\dot{H}^s_{\mathrm{per}}([0, L]^d; \mathbb{C})$. -/
def complexPeriodicZeroMeanSubspace (d : ℕ) (L s : ℝ) :
    Submodule ℂ (ComplexPeriodicSobolev d L s) where
  carrier := {u | IsComplexPeriodicZeroMean u}
  zero_mem' := by simp [IsComplexPeriodicZeroMean, complexPeriodicMean_def]
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, isComplexPeriodicZeroMean_iff] at hu hv ⊢; simp [hu, hv]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, isComplexPeriodicZeroMean_iff] at hu ⊢; simp [hu]

@[simp] theorem mem_complexPeriodicZeroMeanSubspace_iff (u : ComplexPeriodicSobolev d L s) :
    u ∈ complexPeriodicZeroMeanSubspace d L s ↔ IsComplexPeriodicZeroMean u := Iff.rfl

theorem isClosed_complexPeriodicZeroMeanSubspace (d : ℕ) (L s : ℝ) [Fact (0 < L)] :
    IsClosed (complexPeriodicZeroMeanSubspace d L s : Set (ComplexPeriodicSobolev d L s)) := by
  have heq : (complexPeriodicZeroMeanSubspace d L s : Set (ComplexPeriodicSobolev d L s)) =
      (complexPeriodicMeanCLM d L s) ⁻¹' {0} := by
    ext u; simp [complexPeriodicZeroMeanSubspace, complexPeriodicMeanCLM]
  rw [heq]; exact isClosed_singleton.preimage (complexPeriodicMeanCLM d L s).continuous

instance instCompleteSpaceComplexPeriodicZeroMeanSubspace (d : ℕ) (L s : ℝ) [Fact (0 < L)] :
    CompleteSpace (complexPeriodicZeroMeanSubspace d L s) :=
  (isClosed_complexPeriodicZeroMeanSubspace d L s).completeSpace_coe

/-- **Orthogonal spatial mean projection** `P u = complexPeriodicMean u • complexPeriodicOne`. -/
def complexPeriodicMeanProj (d : ℕ) (L s : ℝ) [Fact (0 < L)] :
    ComplexPeriodicSobolev d L s →L[ℂ] ComplexPeriodicSobolev d L s :=
  (complexPeriodicMeanCLM d L s).smulRight (complexPeriodicOne d L s)
/-- **Orthogonal fluctuation projection** `Q = id - complexPeriodicMeanProj`. -/
def complexPeriodicFluctProj (d : ℕ) (L s : ℝ) [Fact (0 < L)] :
    ComplexPeriodicSobolev d L s →L[ℂ] ComplexPeriodicSobolev d L s :=
  ContinuousLinearMap.id ℂ _ - complexPeriodicMeanProj d L s

section HilbertProjections

variable [hL : Fact (0 < L)]

@[simp] theorem coeff_complexPeriodicOne (k : Fin d → ℤ) :
    (complexPeriodicOne d L s).coeff k = if k = 0 then 1 else 0 := by
  simp [complexPeriodicOne, Pi.single_apply]
@[simp] theorem complexPeriodicMean_complexPeriodicOne :
    complexPeriodicMean (complexPeriodicOne d L s) = 1 := by simp [complexPeriodicMean_def]
@[simp] theorem toL2CLM_complexPeriodicOne (hs : 0 ≤ s) :
    ComplexPeriodicSobolev.toL2CLM hs (complexPeriodicOne d L s) =
      Lp.const 2 (periodicBoxMeasure d L) (1 : ℂ) := by
  rw [complexPeriodicOne, ComplexPeriodicSobolev.toL2CLM_single hs]; refine Lp.ext ?_
  filter_upwards
    [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ((1 : ℂ) • mFourier 0),
     Lp.coeFn_const (α := UnitAddTorus (Fin d)) 2 (periodicBoxMeasure d L) (1 : ℂ)] with
    x hx1 hx2
  rw [hx1, hx2]; simp [mFourier_zero]
@[simp] theorem norm_complexPeriodicOne : ‖complexPeriodicOne d L s‖ = Real.sqrt (L ^ d) := by
  rw [complexPeriodicOne, ComplexPeriodicSobolev.norm_single, norm_one, mul_one,
    ComplexPeriodicSobolev.modeScale_def, periodicFreqSq_zero, add_zero, Real.one_rpow, mul_one]
@[simp] theorem complexPeriodicMeanCLM_apply (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMeanCLM d L s u = complexPeriodicMean u := rfl
@[simp] theorem complexPeriodicMeanProj_apply (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMeanProj d L s u = complexPeriodicMean u • complexPeriodicOne d L s := rfl
theorem coeff_complexPeriodicMeanProj (u : ComplexPeriodicSobolev d L s) (k : Fin d → ℤ) :
    (complexPeriodicMeanProj d L s u).coeff k = if k = 0 then u.coeff 0 else 0 := by
  rw [complexPeriodicMeanProj_apply, ComplexPeriodicSobolev.smul_coeff, coeff_complexPeriodicOne,
    complexPeriodicMean_def]; split_ifs <;> simp
@[simp] theorem coeff_complexPeriodicFluctProj (u : ComplexPeriodicSobolev d L s)
    (k : Fin d → ℤ) :
    (complexPeriodicFluctProj d L s u).coeff k = if k = 0 then 0 else u.coeff k := by
  change (u - complexPeriodicMeanProj d L s u).coeff k = _
  rw [ComplexPeriodicSobolev.sub_coeff, coeff_complexPeriodicMeanProj]
  by_cases hk : k = 0 <;> simp [hk]
theorem complexPeriodicMean_complexPeriodicMeanProj (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMean (complexPeriodicMeanProj d L s u) = complexPeriodicMean u := by
  simp [complexPeriodicMean_def]
theorem isComplexPeriodicZeroMean_complexPeriodicFluctProj
    (u : ComplexPeriodicSobolev d L s) :
    IsComplexPeriodicZeroMean (complexPeriodicFluctProj d L s u) := by
  simp [isComplexPeriodicZeroMean_iff]
theorem complexPeriodicMeanProj_add_fluctProj (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMeanProj d L s u + complexPeriodicFluctProj d L s u = u :=
  add_sub_cancel (complexPeriodicMeanProj d L s u) u
theorem complexPeriodicMeanProj_idem_apply (u : ComplexPeriodicSobolev d L s) :
    complexPeriodicMeanProj d L s (complexPeriodicMeanProj d L s u) =
      complexPeriodicMeanProj d L s u := by ext k; simp [complexPeriodicMean_def]
@[simp] theorem complexPeriodicMeanProj_comp_self :
    (complexPeriodicMeanProj d L s).comp (complexPeriodicMeanProj d L s) =
      complexPeriodicMeanProj d L s :=
  ContinuousLinearMap.ext fun u ↦ complexPeriodicMeanProj_idem_apply u
theorem isIdempotentElem_complexPeriodicMeanProj :
    IsIdempotentElem (complexPeriodicMeanProj d L s) := complexPeriodicMeanProj_comp_self

theorem inner_complexPeriodicMeanProj_left (u v : ComplexPeriodicSobolev d L s) :
    ⟪complexPeriodicMeanProj d L s u, v⟫_ℂ =
      ((L ^ d : ℝ) : ℂ) * conj (u.coeff 0) * v.coeff 0 := by
  refine (ComplexPeriodicSobolev.hasSum_inner (complexPeriodicMeanProj d L s u) v).unique ?_
  have hsingle : (fun k : Fin d → ℤ ↦ ((L ^ d : ℝ) : ℂ) *
        (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) *
        ⟪(complexPeriodicMeanProj d L s u).coeff k, v.coeff k⟫_ℂ) =
      fun k ↦ if k = (0 : Fin d → ℤ) then
        ((L ^ d : ℝ) : ℂ) * conj (u.coeff 0) * v.coeff 0 else 0 := funext fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [RCLike.inner_apply, complexPeriodicMean_def]; ring
    · simp [hk]
  rw [hsingle]; exact hasSum_ite_eq (0 : Fin d → ℤ) _

theorem inner_complexPeriodicMeanProj_eq_right (u v : ComplexPeriodicSobolev d L s) :
    ⟪complexPeriodicMeanProj d L s u, v⟫_ℂ = ⟪u, complexPeriodicMeanProj d L s v⟫_ℂ := by
  rw [← inner_conj_symm (y := complexPeriodicMeanProj d L s v) u,
    inner_complexPeriodicMeanProj_left u v, inner_complexPeriodicMeanProj_left v u]
  simp [Complex.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]
@[simp] theorem adjoint_complexPeriodicMeanProj :
    ContinuousLinearMap.adjoint (complexPeriodicMeanProj d L s) =
      complexPeriodicMeanProj d L s := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; exact inner_complexPeriodicMeanProj_eq_right
theorem isSelfAdjoint_complexPeriodicMeanProj :
    IsSelfAdjoint (complexPeriodicMeanProj d L s) := adjoint_complexPeriodicMeanProj
theorem range_complexPeriodicMeanProj :
    LinearMap.range (complexPeriodicMeanProj d L s).toLinearMap =
      Submodule.span ℂ {complexPeriodicOne d L s} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    change complexPeriodicMeanProj d L s u ∈ Submodule.span ℂ {complexPeriodicOne d L s}
    rw [complexPeriodicMeanProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine Submodule.span_le.2 ?_; rintro _ rfl; refine ⟨complexPeriodicOne d L s, ?_⟩
    change complexPeriodicMeanProj d L s (complexPeriodicOne d L s) = complexPeriodicOne d L s
    ext k; simp
theorem ker_complexPeriodicMeanProj :
    LinearMap.ker (complexPeriodicMeanProj d L s).toLinearMap =
      complexPeriodicZeroMeanSubspace d L s := by
  ext u; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mem_complexPeriodicZeroMeanSubspace_iff, isComplexPeriodicZeroMean_iff]
  constructor
  · intro h
    simpa only [coeff_complexPeriodicMeanProj, ↓reduceIte, ComplexPeriodicSobolev.zero_coeff] using
      congrArg (fun w : ComplexPeriodicSobolev d L s ↦ w.coeff 0) h
  · intro hu; ext k; by_cases hk : k = 0 <;> simp [hk, hu, complexPeriodicMean_def]

/-- `complexPeriodicMeanProj d L s` coincides with `Submodule.starProjection` onto
`Submodule.span ℂ {complexPeriodicOne d L s}`. -/
theorem complexPeriodicMeanProj_eq_starProjection :
    complexPeriodicMeanProj d L s =
      (Submodule.span ℂ {complexPeriodicOne d L s}).starProjection := by
  refine ContinuousLinearMap.ext fun u ↦ ?_; symm
  have hmem : complexPeriodicMeanProj d L s u ∈ Submodule.span ℂ {complexPeriodicOne d L s} := by
    rw [complexPeriodicMeanProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [Submodule.mem_span_singleton] at hw; obtain ⟨c, rfl⟩ := hw
  have h1 : complexPeriodicMeanProj d L s (complexPeriodicOne d L s) =
      complexPeriodicOne d L s := by ext k; simp
  rw [inner_smul_right, inner_sub_left]
  conv_lhs => rhs; lhs; rw [← h1, ← inner_complexPeriodicMeanProj_eq_right]
  rw [sub_self, mul_zero]
theorem norm_complexPeriodicMeanProj (u : ComplexPeriodicSobolev d L s) :
    ‖complexPeriodicMeanProj d L s u‖ = Real.sqrt (L ^ d) * ‖complexPeriodicMean u‖ := by
  rw [complexPeriodicMeanProj_apply, norm_smul, norm_complexPeriodicOne, mul_comm]
theorem inner_complexPeriodicMeanProj_fluctProj (u v : ComplexPeriodicSobolev d L s) :
    ⟪complexPeriodicMeanProj d L s u, complexPeriodicFluctProj d L s v⟫_ℂ = 0 := by
  rw [complexPeriodicFluctProj, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
    ← inner_complexPeriodicMeanProj_eq_right, complexPeriodicMeanProj_idem_apply, sub_self]
theorem norm_sq_eq_norm_sq_meanProj_add_fluctProj (u : ComplexPeriodicSobolev d L s) :
    ‖u‖ ^ 2 = ‖complexPeriodicMeanProj d L s u‖ ^ 2 +
      ‖complexPeriodicFluctProj d L s u‖ ^ 2 := by
  conv_lhs => rw [← complexPeriodicMeanProj_add_fluctProj u]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (complexPeriodicMeanProj d L s u) (complexPeriodicFluctProj d L s u)
    (inner_complexPeriodicMeanProj_fluctProj u u)
theorem norm_complexPeriodicMeanProj_le (u : ComplexPeriodicSobolev d L s) :
    ‖complexPeriodicMeanProj d L s u‖ ≤ ‖u‖ := by
  have hsq : ‖complexPeriodicMeanProj d L s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_norm_sq_meanProj_add_fluctProj u]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (complexPeriodicMeanProj d L s u), norm_nonneg u]
theorem complexPeriodicFluctProj_eq_self_of_zeroMean {u : ComplexPeriodicSobolev d L s}
    (hu : IsComplexPeriodicZeroMean u) : complexPeriodicFluctProj d L s u = u := by
  rw [isComplexPeriodicZeroMean_def] at hu; change u - complexPeriodicMeanProj d L s u = u
  rw [complexPeriodicMeanProj_apply, hu, zero_smul, sub_zero]

end HilbertProjections

end MeanAndProjection

/-! ### 7. Complex Periodic Fourier Multipliers -/

section ComplexMultipliers

private theorem mem_multiplier {d : ℕ} {L s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) (u : ComplexPeriodicSobolev d L s₁) :
    MemComplexPeriodicSobolev L s₂ (fun k ↦ σ k * u.coeff k) := by
  obtain ⟨C, hC⟩ := hBound
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity [one_add_periodicFreqSq_rpow_pos L s₂ k])
    (fun k ↦ ?_) (u.mem.mul_left (C ^ 2))
  calc (1 + periodicFreqSq L k) ^ s₂ * ‖σ k * u.coeff k‖ ^ 2
      = ((1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2) * ‖u.coeff k‖ ^ 2 := by
        rw [norm_mul, mul_pow]; ring
    _ ≤ (C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) * ‖u.coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hC k) (sq_nonneg _)
    _ = C ^ 2 * ((1 + periodicFreqSq L k) ^ s₁ * ‖u.coeff k‖ ^ 2) := by ring

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- **Complex periodic Fourier multiplier**
`T_σ : ComplexPeriodicSobolev d L s₁ →L[ℂ] ComplexPeriodicSobolev d L s₂` acting by `σ k`. -/
def complexPeriodicMultiplierCLM {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    ComplexPeriodicSobolev d L s₁ →L[ℂ] ComplexPeriodicSobolev d L s₂ :=
  let F : ComplexPeriodicSobolev d L s₁ →ₗ[ℂ] ComplexPeriodicSobolev d L s₂ :=
    { toFun := fun u ↦ ⟨fun k ↦ σ k * u.coeff k, by exact mem_multiplier σ hBound u⟩
      map_add' := fun u v ↦ ComplexPeriodicSobolev.ext <| funext fun k ↦ by
        change σ k * (u + v).coeff k = σ k * u.coeff k + σ k * v.coeff k
        rw [ComplexPeriodicSobolev.add_coeff, mul_add]
      map_smul' := fun c u ↦ ComplexPeriodicSobolev.ext <| funext fun k ↦ by
        change σ k * (c • u).coeff k = c * (σ k * u.coeff k)
        rw [ComplexPeriodicSobolev.smul_coeff]; ring }
  F.mkContinuous (|hBound.choose|) fun u ↦ by
    have hC := hBound.choose_spec
    have hsq : ‖F u‖ ^ 2 ≤ (|hBound.choose| * ‖u‖) ^ 2 := by
      rw [mul_pow, sq_abs]; refine hasSum_le (fun k ↦ ?_) (ComplexPeriodicSobolev.hasSum_norm_sq _)
        ((ComplexPeriodicSobolev.hasSum_norm_sq u).mul_left (hBound.choose ^ 2))
      change L ^ d * (1 + periodicFreqSq L k) ^ s₂ * ‖σ k * u.coeff k‖ ^ 2 ≤
        hBound.choose ^ 2 * (L ^ d * (1 + periodicFreqSq L k) ^ s₁ * ‖u.coeff k‖ ^ 2)
      rw [norm_mul, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k)
        (pow_nonneg hL.out.le d)) (sq_nonneg ‖u.coeff k‖)]
    nlinarith [norm_nonneg (F u), mul_nonneg (abs_nonneg hBound.choose) (norm_nonneg u)]

@[simp] theorem coeff_complexPeriodicMultiplierCLM {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) (u : ComplexPeriodicSobolev d L s₁) (k : Fin d → ℤ) :
    (complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound u).coeff k = σ k * u.coeff k := rfl

@[simp] theorem complexPeriodicMultiplierCLM_single {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) (k : Fin d → ℤ) (c : ℂ) :
    complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound (ComplexPeriodicSobolev.single k c) =
      ComplexPeriodicSobolev.single k (σ k * c) := by
  classical
  ext n; by_cases hn : n = k <;> simp [hn]

theorem norm_complexPeriodicMultiplierCLM_apply_le {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k,
      (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (u : ComplexPeriodicSobolev d L s₁) :
    ‖complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound u‖ ≤ C * ‖u‖ := by
  have hsq : ‖complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound u‖ ^ 2 ≤
      (C * ‖u‖) ^ 2 := by
    rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (ComplexPeriodicSobolev.hasSum_norm_sq _)
      ((ComplexPeriodicSobolev.hasSum_norm_sq u).mul_left (C ^ 2))
    rw [coeff_complexPeriodicMultiplierCLM, norm_mul, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k)
      (pow_nonneg hL.out.le d)) (sq_nonneg ‖u.coeff k‖)]
  nlinarith [norm_nonneg (complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound u),
    mul_nonneg hC0 (norm_nonneg u)]
theorem norm_complexPeriodicMultiplierCLM_le {s₁ s₂ : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hBound : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k,
      (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤ C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    ‖complexPeriodicMultiplierCLM (d := d) (L := L) σ hBound‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0
    (fun u ↦ norm_complexPeriodicMultiplierCLM_apply_le σ hBound hC0 hC u)
theorem complexPeriodicMultiplierCLM_add {s₁ s₂ : ℝ} {σ₁ σ₂ : (Fin d → ℤ) → ℂ}
    (hB₁ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ₁ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (hB₂ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ₂ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (hB₁₂ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ₁ k + σ₂ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ σ₁ k + σ₂ k) hB₁₂ =
      complexPeriodicMultiplierCLM σ₁ hB₁ + complexPeriodicMultiplierCLM σ₂ hB₂ := by
  ext u k; simp [add_mul]
theorem complexPeriodicMultiplierCLM_smul {s₁ s₂ : ℝ} (c : ℂ) {σ : (Fin d → ℤ) → ℂ}
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (hBc : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖c * σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ c * σ k) hBc =
      c • complexPeriodicMultiplierCLM σ hB := by ext u k; simp [mul_assoc]
theorem complexPeriodicMultiplierCLM_comp {s₁ s₂ s₃ : ℝ} {σ₁ σ₂ : (Fin d → ℤ) → ℂ}
    (hB₁ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₃ * ‖σ₁ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₂)
    (hB₂ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₂ * ‖σ₂ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁)
    (hB₁₂ : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s₃ * ‖σ₁ k * σ₂ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s₁) :
    complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ σ₁ k * σ₂ k) hB₁₂ =
      (complexPeriodicMultiplierCLM σ₁ hB₁).comp (complexPeriodicMultiplierCLM σ₂ hB₂) := by
  ext u k; simp [mul_assoc]
theorem complexPeriodicMultiplierCLM_const {s : ℝ} (c : ℂ) :
    complexPeriodicMultiplierCLM (d := d) (L := L) (s₁ := s) (s₂ := s) (fun _ ↦ c)
        ⟨‖c‖, fun k ↦ by rw [mul_comm]⟩ = c • ContinuousLinearMap.id ℂ _ := by ext u k; simp
theorem inner_complexPeriodicMultiplierCLM {s : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s)
    (hBConj : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖conj (σ k)‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s) (u v : ComplexPeriodicSobolev d L s) :
    ⟪complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u, v⟫_ℂ =
      ⟪u, complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ conj (σ k)) hBConj v⟫_ℂ := by
  refine (ComplexPeriodicSobolev.hasSum_inner _ v).unique
    ((ComplexPeriodicSobolev.hasSum_inner u _).congr_fun fun k ↦ ?_)
  simp only [coeff_complexPeriodicMultiplierCLM, RCLike.inner_apply, map_mul]; ring
theorem adjoint_complexPeriodicMultiplierCLM {s : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s)
    (hBConj : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖conj (σ k)‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s) :
    ContinuousLinearMap.adjoint (complexPeriodicMultiplierCLM (d := d) (L := L) σ hB) =
      complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ conj (σ k)) hBConj := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  calc ⟪complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ conj (σ k)) hBConj u, v⟫_ℂ
      = conj ⟪v, complexPeriodicMultiplierCLM (d := d) (L := L)
          (fun k ↦ conj (σ k)) hBConj u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = conj ⟪complexPeriodicMultiplierCLM (d := d) (L := L) σ hB v, u⟫_ℂ :=
          congrArg conj (inner_complexPeriodicMultiplierCLM σ hB hBConj v u).symm
    _ = ⟪u, complexPeriodicMultiplierCLM (d := d) (L := L) σ hB v⟫_ℂ := inner_conj_symm _ _
theorem isSelfAdjoint_complexPeriodicMultiplierCLM {s : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hReal : ∀ k : Fin d → ℤ, (σ k).im = 0)
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s) :
    IsSelfAdjoint (complexPeriodicMultiplierCLM (d := d) (L := L) σ hB) := by
  have hBConj : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖conj (σ k)‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s := by simpa only [Complex.norm_conj] using hB
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_complexPeriodicMultiplierCLM σ hB hBConj]
  ext u k; have hconj : conj (σ k) = σ k := Complex.ext rfl (by simp [hReal k]); simp [hconj]
theorem inner_complexPeriodicMultiplierCLM_nonneg {s : ℝ} (σ : (Fin d → ℤ) → ℂ)
    (hNonneg : ∀ k : Fin d → ℤ, (σ k).im = 0 ∧ 0 ≤ (σ k).re)
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s) (u : ComplexPeriodicSobolev d L s) :
    0 ≤ (⟪complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u, u⟫_ℂ).re ∧
      (⟪complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u, u⟫_ℂ).im = 0 := by
  have hsum := ComplexPeriodicSobolev.hasSum_inner
    (complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u) u
  have hterm : ∀ k : Fin d → ℤ,
      ((L ^ d : ℝ) : ℂ) * (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) *
          ⟪(complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u).coeff k, u.coeff k⟫_ℂ =
        ((L ^ d * (1 + periodicFreqSq L k) ^ s * (σ k).re * ‖u.coeff k‖ ^ 2 : ℝ) : ℂ) := by
    intro k; have hσ : σ k = ((σ k).re : ℂ) := Complex.ext rfl (hNonneg k).1
    have hnorm : u.coeff k * conj (u.coeff k) = ((‖u.coeff k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    conv_lhs =>
      rw [coeff_complexPeriodicMultiplierCLM, hσ, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    calc ((L ^ d : ℝ) : ℂ) * (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) *
          (u.coeff k * (((σ k).re : ℂ) * conj (u.coeff k)))
        = ((L ^ d : ℝ) : ℂ) * (((1 + periodicFreqSq L k) ^ s : ℝ) : ℂ) * ((σ k).re : ℂ) *
            ((‖u.coeff k‖ ^ 2 : ℝ) : ℂ) := by rw [← hnorm]; ring
      _ = _ := by rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hre := Complex.reCLM.hasSum (hsum.congr_fun fun k ↦ (hterm k).symm)
  have him := Complex.imCLM.hasSum (hsum.congr_fun fun k ↦ (hterm k).symm)
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.imCLM_apply, Complex.ofReal_im]
    at hre him
  refine ⟨?_, him.unique hasSum_zero⟩; rw [← hre.tsum_eq]
  exact tsum_nonneg fun k ↦
    by positivity [one_add_periodicFreqSq_rpow_pos L s k, hL.out, (hNonneg k).2]
theorem inner_toL2CLM_complexPeriodicMultiplierCLM {s : ℝ} (hs : 0 ≤ s) (σ : (Fin d → ℤ) → ℂ)
    (hB : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s)
    (hBConj : ∃ C : ℝ, ∀ k, (1 + periodicFreqSq L k) ^ s * ‖conj (σ k)‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq L k) ^ s) (u v : ComplexPeriodicSobolev d L s) :
    ⟪ComplexPeriodicSobolev.toL2CLM hs
        (complexPeriodicMultiplierCLM (d := d) (L := L) σ hB u),
      ComplexPeriodicSobolev.toL2CLM hs v⟫_ℂ =
      ⟪ComplexPeriodicSobolev.toL2CLM hs u,
        ComplexPeriodicSobolev.toL2CLM hs
          (complexPeriodicMultiplierCLM (d := d) (L := L) (fun k ↦ conj (σ k)) hBConj v)⟫_ℂ := by
  refine (ComplexPeriodicSobolev.hasSum_inner_toL2CLM hs hs _ v).unique
    ((ComplexPeriodicSobolev.hasSum_inner_toL2CLM hs hs u _).congr_fun fun k ↦ ?_)
  simp only [coeff_complexPeriodicMultiplierCLM, RCLike.inner_apply, map_mul]; ring
end ComplexMultipliers

/-! ### 8. Concrete Non-Vacuity Witness at `d = 1`, `L = 1`, `s = 3 / 4` -/

section Witnesses

namespace ComplexPeriodicSobolev

/-- Concrete non-vacuity witness on `ComplexPeriodicSobolev 1 1 (3 / 4)`. -/
theorem exists_nontrivial_witness_three_quarters :
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    ∃ (uConst uMode : ComplexPeriodicSobolev 1 1 (3 / 4 : ℝ))
      (T : ComplexPeriodicSobolev 1 1 (3 / 4 : ℝ) →L[ℂ] ComplexPeriodicSobolev 1 1 (3 / 4 : ℝ)),
      uConst ≠ 0 ∧ uMode ≠ 0 ∧
      ¬ IsComplexPeriodicZeroMean uConst ∧ IsComplexPeriodicZeroMean uMode ∧
      ‖uConst‖ = 1 ∧ ‖uMode‖ ^ 2 = (1 + (2 * Real.pi) ^ 2) ^ (3 / 4 : ℝ) ∧ 1 < ‖uMode‖ ∧
      ⟪uConst, uMode⟫_ℂ = 0 ∧
      complexPeriodicMeanProj 1 1 (3 / 4 : ℝ) uConst = uConst ∧
      complexPeriodicMeanProj 1 1 (3 / 4 : ℝ) uMode = 0 ∧
      toL2CLM (d := 1) (L := 1) (s := (3 / 4 : ℝ)) (by norm_num) uConst =
        Lp.const 2 (periodicBoxMeasure 1 1) (1 : ℂ) ∧
      toL2CLM (d := 1) (L := 1) (s := (3 / 4 : ℝ)) (by norm_num) uMode =
        ContinuousMap.toLp 2 (periodicBoxMeasure 1 1) ℂ (mFourier (fun _ ↦ 1)) ∧
      IsSelfAdjoint T ∧ T uConst = uConst ∧
      T uMode = (((1 + (2 * Real.pi) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) • uMode := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hk₁ : k₁ ≠ 0 := fun h ↦ by simpa [k₁] using congrFun h 0
  let uConst : ComplexPeriodicSobolev 1 1 (3 / 4 : ℝ) := complexPeriodicOne 1 1 (3 / 4 : ℝ)
  let uMode : ComplexPeriodicSobolev 1 1 (3 / 4 : ℝ) := single k₁ 1
  let σ : (Fin 1 → ℤ) → ℂ := fun k ↦ (((1 + periodicFreqSq 1 k) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
  have hσ_bd : ∃ C : ℝ, ∀ k : Fin 1 → ℤ, (1 + periodicFreqSq 1 k) ^ (3 / 4 : ℝ) * ‖σ k‖ ^ 2 ≤
      C ^ 2 * (1 + periodicFreqSq 1 k) ^ (3 / 4 : ℝ) := by
    refine ⟨1, fun k ↦ ?_⟩; rw [one_pow, one_mul]
    refine mul_le_of_le_one_right (one_add_periodicFreqSq_rpow_nonneg 1 (3 / 4) k) ?_
    simp only [σ, Complex.norm_real,
      Real.norm_of_nonneg (one_add_periodicFreqSq_rpow_nonneg 1 (-1 / 2) k)]
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (one_add_periodicFreqSq_rpow_nonneg 1 (-1 / 2) k)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_periodicFreqSq 1 k) (by norm_num)
  let T := complexPeriodicMultiplierCLM (d := 1) (L := 1) (s₁ := 3 / 4) (s₂ := 3 / 4) σ hσ_bd
  have huConst_norm : ‖uConst‖ = 1 := by simp [uConst]
  have hfreq_k1 : periodicFreqSq (d := 1) 1 k₁ = (2 * Real.pi) ^ 2 := by
    simp [periodicFreqSq_def, k₁]
  have huMode_sq : ‖uMode‖ ^ 2 = (1 + (2 * Real.pi) ^ 2) ^ (3 / 4 : ℝ) := by
    dsimp only [uMode]; rw [norm_single, norm_one, mul_one, modeScale_def, one_pow, one_mul,
      hfreq_k1, Real.sq_sqrt (by positivity)]
  have huMode_gt_one : 1 < ‖uMode‖ := by
    have hpi_gt : 1 < (1 + (2 * Real.pi) ^ 2) ^ (3 / 4 : ℝ) :=
      Real.one_lt_rpow (by linarith [sq_pos_of_pos Real.two_pi_pos]) (by norm_num)
    nlinarith [norm_nonneg uMode, huMode_sq, hpi_gt]
  have huConst_ne : uConst ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at huConst_norm; norm_num at huConst_norm
  have huMode_ne : uMode ≠ 0 := fun h ↦ by rw [h, norm_zero] at huMode_gt_one; linarith
  have hinner0 : ⟪uConst, uMode⟫_ℂ = 0 := by
    refine (hasSum_inner uConst uMode).unique ?_
    have hzero : (fun k : Fin 1 → ℤ ↦ ((1 ^ 1 : ℝ) : ℂ) *
          (((1 + periodicFreqSq 1 k) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          ⟪uConst.coeff k, uMode.coeff k⟫_ℂ) = fun _ ↦ 0 := funext fun k ↦ by
      by_cases hk : k = 0 <;> simp [uConst, uMode, hk, hk₁.symm]
    rw [hzero]; exact hasSum_zero
  refine ⟨uConst, uMode, T, huConst_ne, huMode_ne, ?_, ?_, huConst_norm, huMode_sq,
    huMode_gt_one, hinner0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [uConst, IsComplexPeriodicZeroMean, complexPeriodicMean_def]
  · simp [uMode, IsComplexPeriodicZeroMean, complexPeriodicMean_def, hk₁.symm]
  · simp [uConst]
  · simp [uMode, complexPeriodicMean_def, hk₁.symm]
  · simp [uConst]
  · simp [uMode, toL2CLM_single, k₁]
  · exact isSelfAdjoint_complexPeriodicMultiplierCLM σ (fun _ ↦ by simp [σ]) hσ_bd
  · ext k; by_cases hk : k = 0 <;> simp [T, uConst, σ, hk]
  · ext k; by_cases hk : k = k₁ <;> simp [T, uMode, σ, hfreq_k1, hk]

end ComplexPeriodicSobolev

end Witnesses

end UnitAddTorus
