module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Fourier.StripDecay
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Fourier.Monomial

/-!
# Real-Order Periodic Bessel Sobolev Spaces on Scaled Tori

Full-spectrum real-order periodic Bessel Sobolev Hilbert spaces `PeriodicBesselSobolev d L s`
($H^s_{\mathrm{per}}([0, L]^d)$) for arbitrary dimension `d : ℕ`, period `L > 0`, and real
regularity order `s : ℝ` on `UnitAddTorus (Fin d)`.

## Main declarations

* `UnitAddTorus.MemPeriodicBesselSobolev`, `UnitAddTorus.PeriodicBesselSobolev`,
  `UnitAddTorus.PeriodicBesselSobolev.hasSum_inner`,
  `UnitAddTorus.PeriodicBesselSobolev.hasSum_norm_sq`,
  `UnitAddTorus.PeriodicBesselSobolev.norm_sq_eq_tsum`,
  `UnitAddTorus.PeriodicBesselSobolev.cosCoeffCLM`,
  `UnitAddTorus.PeriodicBesselSobolev.sinCoeffCLM`,
  `UnitAddTorus.PeriodicBesselSobolev.toLower`: real-order periodic Bessel Sobolev Hilbert spaces
  and contractive order-lowering inclusions.
* `UnitAddTorus.PeriodicBesselSobolev.besselOp`,
  `UnitAddTorus.PeriodicBesselSobolev.besselOp_zero`,
  `UnitAddTorus.PeriodicBesselSobolev.besselOp_trans`,
  `UnitAddTorus.PeriodicBesselSobolev.inner_besselOp_eq_inner_besselOp_shift`: Bessel potential
  isometries $\Lambda^r = (I - \Delta)^{r/2}$ and frequency-shift inner-product identity.
* `UnitAddTorus.PeriodicBesselSobolev.ballTrunc`,
  `UnitAddTorus.PeriodicBesselSobolev.ballTail`,
  `UnitAddTorus.PeriodicBesselSobolev.inner_ballTrunc_ballTail_eq_zero`,
  `UnitAddTorus.PeriodicBesselSobolev.ballTrunc_comm_besselOp`,
  `UnitAddTorus.PeriodicBesselSobolev.exists_norm_ballTail_le_exp_neg`: Euclidean spectral ball
  projections, orthogonal tails, commutation with $\Lambda^r$, and exponential tail decay.
* `UnitAddTorus.PeriodicBesselSobolev.equivPeriodicSobolev`,
  `UnitAddTorus.PeriodicBesselSobolev.toContinuousMap`,
  `UnitAddTorus.PeriodicBesselSobolev.norm_toContinuousMap_le`: isometric identification with
  integer-order `PeriodicSobolev d L m` and continuous embedding into `C(UnitAddTorus (Fin d), ℝ)`
  for `s > d / 2`.
* `UnitAddTorus.PeriodicBesselSobolev.singleCos`,
  `UnitAddTorus.PeriodicBesselSobolev.singleSin`: single-mode trigonometric witnesses.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Real-Order Periodic Bessel Sobolev Space `PeriodicBesselSobolev d L s` -/

section BesselSobolevSpace

/-- Membership predicate characterizing real cosine/sine Fourier coefficient sequences in
$H^s_{\mathrm{per}}([0, L]^d)$: even cosine coefficients, odd sine coefficients, and
`Summable (fun k ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2))`. -/
def MemPeriodicBesselSobolev {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
  Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)

/-- Definitional unfolding of `MemPeriodicBesselSobolev`. -/
theorem memPeriodicBesselSobolev_def {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicBesselSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

/-- Characterization of `MemPeriodicBesselSobolev`. -/
@[simp] theorem memPeriodicBesselSobolev_iff {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicBesselSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

private theorem one_add_periodicFreqSq_rpow_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

/-- The zero coefficient sequence belongs to `MemPeriodicBesselSobolev L s`. -/
theorem memPeriodicBesselSobolev_zero (d : ℕ) (L s : ℝ) :
    MemPeriodicBesselSobolev (d := d) L s 0 0 :=
  ⟨fun _ ↦ rfl, fun _ ↦ neg_zero.symm, by simp⟩

/-- `MemPeriodicBesselSobolev` is closed under pointwise addition. -/
theorem MemPeriodicBesselSobolev.add {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicBesselSobolev L s c₁ s₁) (h₂ : MemPeriodicBesselSobolev L s c₂ s₂) :
    MemPeriodicBesselSobolev L s (c₁ + c₂) (s₁ + s₂) := by
  rcases h₁ with ⟨hc₁, hs₁, hsum₁⟩; rcases h₂ with ⟨hc₂, hs₂, hsum₂⟩
  refine ⟨fun k ↦ by simp [hc₁ k, hc₂ k], fun k ↦ by simp [hs₁ k, hs₂ k]; ring,
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s k).le (by positivity))
      (fun k ↦ ?_) ((hsum₁.add hsum₂).mul_left 2)⟩
  have hw := (one_add_periodicFreqSq_rpow_pos L s k).le
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (c₁ k - c₂ k), sq_nonneg (s₁ k - s₂ k)]

/-- `MemPeriodicBesselSobolev` is closed under scalar multiplication. -/
theorem MemPeriodicBesselSobolev.smul {d : ℕ} {L s : ℝ} (r : ℝ) {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicBesselSobolev L s c sCoeff) :
    MemPeriodicBesselSobolev L s (r • c) (r • sCoeff) := by
  rcases h with ⟨hc, hs, hsum⟩
  exact ⟨fun k ↦ by simp [hc k], fun k ↦ by simp [hs k],
    (hsum.mul_left (r ^ 2)).congr fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- `MemPeriodicBesselSobolev` is closed under negation. -/
theorem MemPeriodicBesselSobolev.neg {d : ℕ} {L s : ℝ} {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicBesselSobolev L s c sCoeff) :
    MemPeriodicBesselSobolev L s (-c) (-sCoeff) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- `MemPeriodicBesselSobolev` is closed under subtraction. -/
theorem MemPeriodicBesselSobolev.sub {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicBesselSobolev L s c₁ s₁) (h₂ : MemPeriodicBesselSobolev L s c₂ s₂) :
    MemPeriodicBesselSobolev L s (c₁ - c₂) (s₁ - s₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Regularity monotonicity for real-order Sobolev sequences (`s₁ ≤ s₂`). -/
theorem MemPeriodicBesselSobolev.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c sCoeff : (Fin d → ℤ) → ℝ} (hu : MemPeriodicBesselSobolev L s₂ c sCoeff) :
    MemPeriodicBesselSobolev L s₁ c sCoeff :=
  ⟨hu.1, hu.2.1, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s₁ k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h) (by positivity))
    hu.2.2⟩

/-- **Real-order periodic Bessel Sobolev Hilbert space** $H^s_{\mathrm{per}}([0, L]^d)$ of real
periodic distributions/functions on the $d$-torus of period `L : ℝ`, represented by even cosine and
odd sine Fourier coefficients with finite Bessel-weighted $\ell^2$ energy. -/
@[ext]
structure PeriodicBesselSobolev (d : ℕ) (L s : ℝ) where
  /-- Real cosine Fourier coefficients. -/
  cosCoeff : (Fin d → ℤ) → ℝ
  /-- Real sine Fourier coefficients. -/
  sinCoeff : (Fin d → ℤ) → ℝ
  /-- Parity and Bessel-weighted $\ell^2$ summability. -/
  mem : MemPeriodicBesselSobolev L s cosCoeff sinCoeff

namespace PeriodicBesselSobolev

section BasicAccess

variable {d : ℕ} {L s : ℝ}

/-- Cosine Fourier coefficients of `u : PeriodicBesselSobolev d L s` are even. -/
theorem cosCoeff_neg (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    u.cosCoeff (-k) = u.cosCoeff k := u.mem.1 k

/-- Sine Fourier coefficients of `u : PeriodicBesselSobolev d L s` are odd. -/
theorem sinCoeff_neg (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    u.sinCoeff (-k) = -u.sinCoeff k := u.mem.2.1 k

/-- Zero-frequency sine coefficient vanishes in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem sinCoeff_zero (u : PeriodicBesselSobolev d L s) : u.sinCoeff 0 = 0 := by
  have h := u.sinCoeff_neg 0; rw [neg_zero] at h; linarith

/-- Bessel-weighted $\ell^2$ summability of Fourier coefficients in
`PeriodicBesselSobolev d L s`. -/
theorem summable_weighted_sq (u : PeriodicBesselSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := u.mem.2.2

/-- Bessel Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ s) ^ (1/2)`. -/
def modeScaleBessel (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)

/-- Definitional unfolding of `modeScaleBessel`. -/
theorem modeScaleBessel_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScaleBessel d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s) := by rfl

/-- `modeScaleBessel` is nonnegative. -/
theorem modeScaleBessel_nonneg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    0 ≤ modeScaleBessel d L s k := Real.sqrt_nonneg _

/-- `modeScaleBessel` is strictly positive when `0 < L`. -/
theorem modeScaleBessel_pos {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) :
    0 < modeScaleBessel d L s k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_rpow_pos L s k))

/-- Squared `modeScaleBessel` equals `L ^ d * (1 + periodicFreqSq L k) ^ s` when `0 ≤ L`. -/
theorem modeScaleBessel_sq {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScaleBessel d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ s :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_rpow_pos L s k).le)

instance instZero : Zero (PeriodicBesselSobolev d L s) :=
  ⟨⟨0, 0, memPeriodicBesselSobolev_zero d L s⟩⟩

instance instAdd : Add (PeriodicBesselSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff + v.cosCoeff, u.sinCoeff + v.sinCoeff, u.mem.add v.mem⟩⟩

instance instNeg : Neg (PeriodicBesselSobolev d L s) :=
  ⟨fun u ↦ ⟨-u.cosCoeff, -u.sinCoeff, u.mem.neg⟩⟩

instance instSub : Sub (PeriodicBesselSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff - v.cosCoeff, u.sinCoeff - v.sinCoeff, u.mem.sub v.mem⟩⟩

instance instSMulReal : SMul ℝ (PeriodicBesselSobolev d L s) :=
  ⟨fun c u ↦ ⟨c • u.cosCoeff, c • u.sinCoeff, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicBesselSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicBesselSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Cosine coefficients of `0` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem zero_cosCoeff (k : Fin d → ℤ) :
    (0 : PeriodicBesselSobolev d L s).cosCoeff k = 0 := rfl

/-- Sine coefficients of `0` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem zero_sinCoeff (k : Fin d → ℤ) :
    (0 : PeriodicBesselSobolev d L s).sinCoeff k = 0 := rfl

/-- Cosine coefficients of `u + v` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem add_cosCoeff (u v : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (u + v).cosCoeff k = u.cosCoeff k + v.cosCoeff k := rfl

/-- Sine coefficients of `u + v` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem add_sinCoeff (u v : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (u + v).sinCoeff k = u.sinCoeff k + v.sinCoeff k := rfl

/-- Cosine coefficients of `-u` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem neg_cosCoeff (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (-u).cosCoeff k = -u.cosCoeff k := rfl

/-- Sine coefficients of `-u` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem neg_sinCoeff (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (-u).sinCoeff k = -u.sinCoeff k := rfl

/-- Cosine coefficients of `u - v` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem sub_cosCoeff (u v : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (u - v).cosCoeff k = u.cosCoeff k - v.cosCoeff k := rfl

/-- Sine coefficients of `u - v` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem sub_sinCoeff (u v : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (u - v).sinCoeff k = u.sinCoeff k - v.sinCoeff k := rfl

/-- Cosine coefficients of `c • u` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem smul_cosCoeff (c : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (c • u).cosCoeff k = c * u.cosCoeff k := rfl

/-- Sine coefficients of `c • u` in `PeriodicBesselSobolev d L s`. -/
@[simp] theorem smul_sinCoeff (c : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (c • u).sinCoeff k = c * u.sinCoeff k := rfl

instance instAddCommGroup : AddCommGroup (PeriodicBesselSobolev d L s) :=
  Function.Injective.addCommGroup
    (fun u : PeriodicBesselSobolev d L s ↦ (u.cosCoeff, u.sinCoeff))
    (fun _ _ h ↦ PeriodicBesselSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ Prod.ext (funext fun k ↦ (nsmul_eq_mul n (u.cosCoeff k)).symm)
      (funext fun k ↦ (nsmul_eq_mul n (u.sinCoeff k)).symm))
    (fun u n ↦ Prod.ext (funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (u.cosCoeff k))
      (funext fun k ↦ Int.cast_smul_eq_zsmul ℝ n (u.sinCoeff k)))

instance instModuleReal : Module ℝ (PeriodicBesselSobolev d L s) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : PeriodicBesselSobolev d L s ↦ (u.cosCoeff, u.sinCoeff), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ PeriodicBesselSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    fun _ _ ↦ rfl

end BasicAccess

/-! ### 2. Hilbert Space Structure and Order-Lowering Embeddings -/

section HilbertInstances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem term_weight_nonneg (L s : ℝ) (hL0 : 0 ≤ L) (c sCoeff : ℝ) (k : Fin d → ℤ) :
    0 ≤ L ^ d * (1 + periodicFreqSq L k) ^ s * (c ^ 2 + sCoeff ^ 2) :=
  mul_nonneg (mul_nonneg (pow_nonneg hL0 d) (one_add_periodicFreqSq_rpow_pos L s k).le)
    (by positivity)

private theorem memℓp_weightedCoeffs (u : PeriodicBesselSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScaleBessel d L s k * u.cosCoeff k,
        modeScaleBessel d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.summable_weighted_sq.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScaleBessel d L s k * u.cosCoeff k,
      modeScaleBessel d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScaleBessel_sq hL.out.le]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicBesselSobolev d L s` into the real `ℓ²` sequence space
of weighted cosine/sine Fourier coefficient pairs. -/
def toSeq : PeriodicBesselSobolev d L s →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScaleBessel d L s k * u.cosCoeff k, modeScaleBessel d L s k * u.sinCoeff k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScaleBessel d L s k * (u + v).cosCoeff k =
        modeScaleBessel d L s k * u.cosCoeff k + modeScaleBessel d L s k * v.cosCoeff k
      rw [add_cosCoeff, mul_add]
    · change modeScaleBessel d L s k * (u + v).sinCoeff k =
        modeScaleBessel d L s k * u.sinCoeff k + modeScaleBessel d L s k * v.sinCoeff k
      rw [add_sinCoeff, mul_add]
  map_smul' c u := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScaleBessel d L s k * (c • u).cosCoeff k =
        c * (modeScaleBessel d L s k * u.cosCoeff k)
      rw [smul_cosCoeff]; ring
    · change modeScaleBessel d L s k * (c • u).sinCoeff k =
        c * (modeScaleBessel d L s k * u.sinCoeff k)
      rw [smul_sinCoeff]; ring

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective :
    Function.Injective (toSeq (d := d) (L := L) (s := s)) := fun u v huv ↦ by
  apply PeriodicBesselSobolev.ext <;> funext k <;>
    refine mul_left_cancel₀ (modeScaleBessel_pos hL.out s k).ne' ?_
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).1) huv
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).2) huv

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicBesselSobolev d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicBesselSobolev d L s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicBesselSobolev d L s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (s := s))

/-- Real Fourier Parseval formula for the inner product on `PeriodicBesselSobolev d L s`. -/
theorem hasSum_inner (u v : PeriodicBesselSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_; symm
  change ⟪(WithLp.toLp 2 (modeScaleBessel d L s k * u.cosCoeff k,
      modeScaleBessel d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScaleBessel d L s k * v.cosCoeff k,
      modeScaleBessel d L s k * v.sinCoeff k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  calc modeScaleBessel d L s k * v.cosCoeff k * (modeScaleBessel d L s k * u.cosCoeff k) +
        modeScaleBessel d L s k * v.sinCoeff k * (modeScaleBessel d L s k * u.sinCoeff k)
      = modeScaleBessel d L s k ^ 2 *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by
        rw [modeScaleBessel_sq hL.out.le s k]

/-- Inner product on `PeriodicBesselSobolev d L s` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicBesselSobolev d L s) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      L ^ d * (1 + periodicFreqSq L k) ^ s *
        (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicBesselSobolev d L s`. -/
theorem hasSum_norm_sq (u : PeriodicBesselSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicBesselSobolev d L s`. -/
theorem norm_sq_eq_tsum (u : PeriodicBesselSobolev d L s) :
    ‖u‖ ^ 2 = L ^ d * ∑' k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [← tsum_mul_left, ← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun k ↦ by ring

private theorem isClosed_range_toSeq :
    IsClosed (Set.range (toSeq (d := d) (L := L) (s := s))) := by
  refine IsSeqClosed.isClosed fun f y hf hfy ↦ ?_
  choose u hu using hf
  have heval (k : Fin d → ℤ) :
      Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ z k) := by
    rw [Metric.continuous_iff]
    exact fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ by
      rw [dist_eq_norm] at hw ⊢; exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
  have hcoord (k : Fin d → ℤ) : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
    simpa only [Function.comp_def, hu] using ((heval k).tendsto y).comp hfy
  let c : (Fin d → ℤ) → ℝ := fun k ↦ (modeScaleBessel d L s k)⁻¹ * (WithLp.ofLp (y k)).1
  let sCoeff : (Fin d → ℤ) → ℝ := fun k ↦ (modeScaleBessel d L s k)⁻¹ * (WithLp.ofLp (y k)).2
  have hL2 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hcos_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).cosCoeff k) atTop (𝓝 (c k)) := by
    refine (((continuous_fst.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScaleBessel d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScaleBessel d L s k)⁻¹ * (modeScaleBessel d L s k * (u n).cosCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScaleBessel_pos hL.out s k).ne', one_mul]
  have hsin_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).sinCoeff k) atTop (𝓝 (sCoeff k)) := by
    refine (((continuous_snd.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScaleBessel d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScaleBessel d L s k)⁻¹ * (modeScaleBessel d L s k * (u n).sinCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScaleBessel_pos hL.out s k).ne', one_mul]
  have hmem : MemPeriodicBesselSobolev L s c sCoeff := by
    refine ⟨fun k ↦ tendsto_nhds_unique ((hcos_tend (-k)).congr fun n ↦ (u n).cosCoeff_neg k)
      (hcos_tend k), fun k ↦ tendsto_nhds_unique ((hsin_tend (-k)).congr fun n ↦
      (u n).sinCoeff_neg k) (hsin_tend k).neg, ?_⟩
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    have hms_ne (k : Fin d → ℤ) : modeScaleBessel d L s k ≠ 0 :=
      (modeScaleBessel_pos hL.out s k).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [c, sCoeff]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hms2 := modeScaleBessel_sq hL.out.le s k
    have hw : (1 + periodicFreqSq L k) ^ s ≠ 0 := (one_add_periodicFreqSq_rpow_pos L s k).ne'
    calc (L ^ d)⁻¹ * ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)
        = (1 + periodicFreqSq L k) ^ s * ((L ^ d * (1 + periodicFreqSq L k) ^ s)⁻¹ *
            ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)) := by field_simp [hpos, hw]
      _ = (1 + periodicFreqSq L k) ^ s *
            (((modeScaleBessel d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).1 ^ 2 +
              ((modeScaleBessel d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).2 ^ 2) := by
          rw [← hms2]; field_simp [hms_ne k]
  refine ⟨⟨c, sCoeff, hmem⟩, ?_⟩
  ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change modeScaleBessel d L s k * c k = (WithLp.ofLp (y k)).1
    dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ (modeScaleBessel_pos hL.out s k).ne', one_mul]
  · change modeScaleBessel d L s k * sCoeff k = (WithLp.ofLp (y k)).2
    dsimp only [sCoeff]
    rw [← mul_assoc, mul_inv_cancel₀ (modeScaleBessel_pos hL.out s k).ne', one_mul]

/-- `PeriodicBesselSobolev d L s` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (PeriodicBesselSobolev d L s) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm (toSeq (d := d) (L := L) (s := s))
      fun _ ↦ rfl).isUniformInducing).2 isClosed_range_toSeq.isComplete

private theorem abs_coeff_le_norm_div (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    |u.cosCoeff k| ≤ (modeScaleBessel d L s k)⁻¹ * ‖u‖ ∧
      |u.sinCoeff k| ≤ (modeScaleBessel d L s k)⁻¹ * ‖u‖ := by
  have hpos := modeScaleBessel_pos hL.out s k
  have hts := hasSum_norm_sq u
  have hle : modeScaleBessel d L s k ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [modeScaleBessel_sq hL.out.le]
    have h1 := hts.summable.le_tsum k fun j _ ↦ term_weight_nonneg L s hL.out.le _ _ j
    rwa [hts.tsum_eq] at h1
  have hstep : ∀ x : ℝ, x ^ 2 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 →
      |x| ≤ (modeScaleBessel d L s k)⁻¹ * ‖u‖ := fun x hx ↦ by
    have hsq' : (modeScaleBessel d L s k * |x|) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hle
    exact (le_inv_mul_iff₀ hpos).2 (by nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg x)])
  exact ⟨hstep _ (le_add_of_nonneg_right (sq_nonneg _)),
    hstep _ (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The `k`-th cosine Fourier coefficient as a continuous linear functional. -/
def cosCoeffCLM (k : Fin d → ℤ) : PeriodicBesselSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.cosCoeff k, fun u v ↦ add_cosCoeff u v k⟩, fun c u ↦ smul_cosCoeff c u k⟩
    (modeScaleBessel d L s k)⁻¹ fun u ↦ by
      rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).1

/-- The `k`-th sine Fourier coefficient as a continuous linear functional. -/
def sinCoeffCLM (k : Fin d → ℤ) : PeriodicBesselSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.sinCoeff k, fun u v ↦ add_sinCoeff u v k⟩, fun c u ↦ smul_sinCoeff c u k⟩
    (modeScaleBessel d L s k)⁻¹ fun u ↦ by
      rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).2

/-- Evaluation of `cosCoeffCLM`. -/
@[simp] theorem cosCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicBesselSobolev d L s) :
    cosCoeffCLM k u = u.cosCoeff k := by rfl

/-- Evaluation of `sinCoeffCLM`. -/
@[simp] theorem sinCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicBesselSobolev d L s) :
    sinCoeffCLM k u = u.sinCoeff k := by rfl

/-- Continuous linear inclusion `PeriodicBesselSobolev d L s₂ →L[ℝ] PeriodicBesselSobolev d L s₁`
for `s₁ ≤ s₂`, preserving Fourier coefficients and contracting norm. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicBesselSobolev d L s₂ →L[ℝ] PeriodicBesselSobolev d L s₁ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩,
      fun _ _ ↦ PeriodicBesselSobolev.ext rfl rfl⟩, fun _ _ ↦ PeriodicBesselSobolev.ext rfl rfl⟩
    1 fun u ↦ by
      rw [one_mul]
      let u' : PeriodicBesselSobolev d L s₁ := ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
        (by positivity)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves `cosCoeff`. -/
@[simp] theorem toLower_cosCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicBesselSobolev d L s₂)
    (k : Fin d → ℤ) : (toLower h u).cosCoeff k = u.cosCoeff k := by rfl

/-- `toLower` preserves `sinCoeff`. -/
@[simp] theorem toLower_sinCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicBesselSobolev d L s₂)
    (k : Fin d → ℤ) : (toLower h u).sinCoeff k = u.sinCoeff k := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) (L := L) h) := fun _ _ huv ↦
  PeriodicBesselSobolev.ext
    (funext fun k ↦ by simpa only [toLower_cosCoeff] using congrArg (fun w ↦ w.cosCoeff k) huv)
    (funext fun k ↦ by simpa only [toLower_sinCoeff] using congrArg (fun w ↦ w.sinCoeff k) huv)

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicBesselSobolev d L s₂) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ by
    simpa only [toLower_cosCoeff, toLower_sinCoeff] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
      (add_nonneg (sq_nonneg (u.cosCoeff k)) (sq_nonneg (u.sinCoeff k))))
    (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- `toLower` at `le_rfl` is the identity. -/
@[simp] theorem toLower_refl (u : PeriodicBesselSobolev d L s) : toLower le_rfl u = u := by
  ext k <;> rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : PeriodicBesselSobolev d L s₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by ext k <;> rfl

end HilbertInstances

/-! ### 3. Bessel Potential Operators $\Lambda^r = (I - \Delta)^{r/2}$ -/

section BesselOperator

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem bessel_weight_identity (L s r : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ (s - r) * ((1 + periodicFreqSq L k) ^ (r / 2)) ^ 2 =
      (1 + periodicFreqSq L k) ^ s := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [sq, ← mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring

private theorem bessel_rpow_half_mul_neg_half (L r : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ (-(r / 2)) * (1 + periodicFreqSq L k) ^ (r / 2) = 1 := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]

private def scaleBesselMap (t s₁ s₂ : ℝ)
    (h : ∀ k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s₂ * ((1 + periodicFreqSq L k) ^ t) ^ 2 =
        (1 + periodicFreqSq L k) ^ s₁) :
    PeriodicBesselSobolev d L s₁ →ₗ[ℝ] PeriodicBesselSobolev d L s₂ where
  toFun u :=
    ⟨fun k ↦ (1 + periodicFreqSq L k) ^ t * u.cosCoeff k,
     fun k ↦ (1 + periodicFreqSq L k) ^ t * u.sinCoeff k,
     ⟨fun k ↦ by dsimp only; rw [periodicFreqSq_neg, u.cosCoeff_neg],
      fun k ↦ by dsimp only; rw [periodicFreqSq_neg, u.sinCoeff_neg, mul_neg],
      u.summable_weighted_sq.congr fun k ↦ by
        have hw : (1 + periodicFreqSq L k) ^ s₂ *
            (((1 + periodicFreqSq L k) ^ t * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ t * u.sinCoeff k) ^ 2) =
            ((1 + periodicFreqSq L k) ^ s₂ * ((1 + periodicFreqSq L k) ^ t) ^ 2) *
              (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
        rw [hw, h k]⟩⟩
  map_add' u v := PeriodicBesselSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).cosCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.cosCoeff k + (1 + periodicFreqSq L k) ^ t * v.cosCoeff k
      rw [add_cosCoeff, mul_add])
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).sinCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.sinCoeff k + (1 + periodicFreqSq L k) ^ t * v.sinCoeff k
      rw [add_sinCoeff, mul_add])
  map_smul' r u := PeriodicBesselSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).cosCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.cosCoeff k)
      rw [smul_cosCoeff]; ring)
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).sinCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.sinCoeff k)
      rw [smul_sinCoeff]; ring)

/-- **Bessel potential operator** $\Lambda^r = (I - \Delta)^{r/2}$ as a linear isometric
equivalence `PeriodicBesselSobolev d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolev d L (s - r)`, multiplying
cosine and sine Fourier coefficients by `(1 + periodicFreqSq L k) ^ (r / 2)`. -/
def besselOp (r s : ℝ) :
    PeriodicBesselSobolev d L s ≃ₗᵢ[ℝ] PeriodicBesselSobolev d L (s - r) :=
  let fwd := scaleBesselMap (r / 2) s (s - r) (bessel_weight_identity L s r)
  let inv := scaleBesselMap (-(r / 2)) (s - r) s fun k ↦ by
    have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    rw [sq, ← mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ PeriodicBesselSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (r / 2) *
            ((1 + periodicFreqSq L k) ^ (-(r / 2)) * v.cosCoeff k) = v.cosCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ (r / 2)),
            bessel_rpow_half_mul_neg_half, one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (r / 2) *
            ((1 + periodicFreqSq L k) ^ (-(r / 2)) * v.sinCoeff k) = v.sinCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ (r / 2)),
            bessel_rpow_half_mul_neg_half, one_mul]))
      (LinearMap.ext fun u ↦ PeriodicBesselSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-(r / 2)) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k) = u.cosCoeff k
          rw [← mul_assoc, bessel_rpow_half_mul_neg_half, one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-(r / 2)) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k) = u.sinCoeff k
          rw [← mul_assoc, bessel_rpow_half_mul_neg_half, one_mul]))
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (hasSum_norm_sq (fwd u)).unique ((hasSum_norm_sq u).congr_fun fun k ↦ ?_)
        change L ^ d * (1 + periodicFreqSq L k) ^ (s - r) *
            (((1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k) ^ 2) = _
        calc L ^ d * (1 + periodicFreqSq L k) ^ (s - r) *
              (((1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k) ^ 2 +
                ((1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k) ^ 2)
            = L ^ d * ((1 + periodicFreqSq L k) ^ (s - r) *
                ((1 + periodicFreqSq L k) ^ (r / 2)) ^ 2) *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
          _ = L ^ d * (1 + periodicFreqSq L k) ^ s *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by rw [bessel_weight_identity]
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

/-- Cosine Fourier coefficients of `besselOp r s u`. -/
@[simp] theorem besselOp_cosCoeff (r s : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (besselOp r s u).cosCoeff k = (1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k := by rfl

/-- Sine Fourier coefficients of `besselOp r s u`. -/
@[simp] theorem besselOp_sinCoeff (r s : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (besselOp r s u).sinCoeff k = (1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k := by rfl

/-- Cosine Fourier coefficients of `(besselOp r s).symm v`. -/
@[simp] theorem besselOp_symm_cosCoeff (r s : ℝ) (v : PeriodicBesselSobolev d L (s - r))
    (k : Fin d → ℤ) :
    ((besselOp r s).symm v).cosCoeff k =
      (1 + periodicFreqSq L k) ^ (-(r / 2)) * v.cosCoeff k := by rfl

/-- Sine Fourier coefficients of `(besselOp r s).symm v`. -/
@[simp] theorem besselOp_symm_sinCoeff (r s : ℝ) (v : PeriodicBesselSobolev d L (s - r))
    (k : Fin d → ℤ) :
    ((besselOp r s).symm v).sinCoeff k =
      (1 + periodicFreqSq L k) ^ (-(r / 2)) * v.sinCoeff k := by rfl

/-- At order `r = 0`, `besselOp 0 s` acts as the identity up to `toLower`. -/
theorem besselOp_zero (s : ℝ) (u : PeriodicBesselSobolev d L s) :
    toLower (by linarith : s ≤ s - 0) (besselOp 0 s u) = u := by
  ext k <;> simp

/-- Semigroup composition law $\Lambda^{r_2} \circ \Lambda^{r_1} = \Lambda^{r_1 + r_2}$ (up to
order identification `s - (r₁ + r₂) ≤ s - r₁ - r₂`). -/
theorem besselOp_trans (r₁ r₂ s : ℝ) (u : PeriodicBesselSobolev d L s) :
    toLower (by linarith : s - (r₁ + r₂) ≤ s - r₁ - r₂)
      (besselOp r₂ (s - r₁) (besselOp r₁ s u)) = besselOp (r₁ + r₂) s u := by
  have hpos (k : Fin d → ℤ) := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  ext k
  · simp only [toLower_cosCoeff, besselOp_cosCoeff, ← mul_assoc, ← Real.rpow_add (hpos k)]
    congr 2; ring
  · simp only [toLower_sinCoeff, besselOp_sinCoeff, ← mul_assoc, ← Real.rpow_add (hpos k)]
    congr 2; ring

private theorem bessel_shift_term_eq (L r t : ℝ) {s₁ s₂ : ℝ}
    (u : PeriodicBesselSobolev d L s₁) (v : PeriodicBesselSobolev d L s₂) (k : Fin d → ℤ) :
    L ^ d * (1 + periodicFreqSq L k) ^ t *
        (((1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * v.cosCoeff k) +
          ((1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * v.sinCoeff k)) =
      L ^ d * (1 + periodicFreqSq L k) ^ t *
        (((1 + periodicFreqSq L k) ^ ((r - 1) / 2) * u.cosCoeff k) *
            ((1 + periodicFreqSq L k) ^ ((r + 1) / 2) * v.cosCoeff k) +
          ((1 + periodicFreqSq L k) ^ ((r - 1) / 2) * u.sinCoeff k) *
            ((1 + periodicFreqSq L k) ^ ((r + 1) / 2) * v.sinCoeff k)) := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hw_eq : (1 + periodicFreqSq L k) ^ (r / 2) * (1 + periodicFreqSq L k) ^ (r / 2) =
      (1 + periodicFreqSq L k) ^ ((r - 1) / 2) * (1 + periodicFreqSq L k) ^ ((r + 1) / 2) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 1; ring
  calc L ^ d * (1 + periodicFreqSq L k) ^ t *
        (((1 + periodicFreqSq L k) ^ (r / 2) * u.cosCoeff k) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * v.cosCoeff k) +
          ((1 + periodicFreqSq L k) ^ (r / 2) * u.sinCoeff k) *
            ((1 + periodicFreqSq L k) ^ (r / 2) * v.sinCoeff k))
      = L ^ d * (1 + periodicFreqSq L k) ^ t *
          ((1 + periodicFreqSq L k) ^ (r / 2) * (1 + periodicFreqSq L k) ^ (r / 2)) *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ t *
          ((1 + periodicFreqSq L k) ^ ((r - 1) / 2) * (1 + periodicFreqSq L k) ^ ((r + 1) / 2)) *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by rw [hw_eq]
    _ = _ := by ring

/-- **Bessel frequency-shift inner-product identity**: in any ambient order `t : ℝ`,
$\langle \Lambda^r u, \Lambda^r v \rangle_{H^t} =
\langle \Lambda^{r-1} u, \Lambda^{r+1} v \rangle_{H^t}$. -/
theorem inner_besselOp_eq_inner_besselOp_shift (r t : ℝ)
    (u : PeriodicBesselSobolev d L (t + r)) (v : PeriodicBesselSobolev d L (t + r + 1)) :
    ⟪toLower (by linarith : t ≤ t + r - r) (besselOp r (t + r) u),
        toLower (by linarith : t ≤ t + r + 1 - r) (besselOp r (t + r + 1) v)⟫_ℝ =
      ⟪toLower (by linarith : t ≤ t + r - (r - 1)) (besselOp (r - 1) (t + r) u),
        toLower (by linarith : t ≤ t + r + 1 - (r + 1)) (besselOp (r + 1) (t + r + 1) v)⟫_ℝ := by
  rw [inner_eq_tsum, inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
  simp only [toLower_cosCoeff, toLower_sinCoeff, besselOp_cosCoeff, besselOp_sinCoeff]
  exact bessel_shift_term_eq L r t u v k

/-- $L^2$ specialization (`t = 0`) of `inner_besselOp_eq_inner_besselOp_shift`. -/
theorem inner_besselOp_zero_eq_inner_besselOp_shift (r : ℝ)
    (u : PeriodicBesselSobolev d L r) (v : PeriodicBesselSobolev d L (r + 1)) :
    ⟪toLower (by linarith : (0 : ℝ) ≤ r - r) (besselOp r r u),
        toLower (by linarith : (0 : ℝ) ≤ r + 1 - r) (besselOp r (r + 1) v)⟫_ℝ =
      ⟪toLower (by linarith : (0 : ℝ) ≤ r - (r - 1)) (besselOp (r - 1) r u),
        toLower (by linarith : (0 : ℝ) ≤ r + 1 - (r + 1)) (besselOp (r + 1) (r + 1) v)⟫_ℝ := by
  rw [inner_eq_tsum, inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
  simp only [toLower_cosCoeff, toLower_sinCoeff, besselOp_cosCoeff, besselOp_sinCoeff]
  exact bessel_shift_term_eq L r 0 u v k

end BesselOperator

/-! ### 4. Euclidean Spectral Ball Truncation and Exponential Tail Decay -/

section BallTruncation

open PaperLib

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private def ballTruncRaw (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    PeriodicBesselSobolev d L s where
  cosCoeff k := if Fourier.euclidFreqNorm k ≤ K then u.cosCoeff k else 0
  sinCoeff k := if Fourier.euclidFreqNorm k ≤ K then u.sinCoeff k else 0
  mem :=
    ⟨fun k ↦ by dsimp only; simp only [Fourier.euclidFreqNorm_neg, u.cosCoeff_neg],
     fun k ↦ by
       dsimp only; simp only [Fourier.euclidFreqNorm_neg]
       split_ifs <;> simp [u.sinCoeff_neg],
     Summable.of_nonneg_of_le
       (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s k).le (by positivity))
       (fun k ↦ by
         dsimp only; split_ifs
         · exact le_rfl
         · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
           exact mul_nonneg (one_add_periodicFreqSq_rpow_pos L s k).le (by positivity))
       u.summable_weighted_sq⟩

private theorem norm_ballTruncRaw_le (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ‖ballTruncRaw K u‖ ≤ ‖u‖ := by
  have hsq : ‖ballTruncRaw K u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      simp only [ballTruncRaw]; split_ifs
      · exact le_rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        exact term_weight_nonneg L s hL.out.le _ _ k)
      (hasSum_norm_sq (ballTruncRaw K u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (ballTruncRaw K u), norm_nonneg u]

/-- **Euclidean spectral ball truncation** `ballTrunc K` retaining modes with
`Fourier.euclidFreqNorm k ≤ K` and zeroing higher-frequency modes. -/
def ballTrunc (K : ℝ) : PeriodicBesselSobolev d L s →L[ℝ] PeriodicBesselSobolev d L s :=
  LinearMap.mkContinuous
    ⟨⟨ballTruncRaw K,
      fun u v ↦ PeriodicBesselSobolev.ext
        (funext fun k ↦ by simp only [ballTruncRaw, add_cosCoeff]; split_ifs <;> simp)
        (funext fun k ↦ by simp only [ballTruncRaw, add_sinCoeff]; split_ifs <;> simp)⟩,
     fun c u ↦ PeriodicBesselSobolev.ext
       (funext fun k ↦ by simp only [ballTruncRaw, smul_cosCoeff]; split_ifs <;> simp)
       (funext fun k ↦ by simp only [ballTruncRaw, smul_sinCoeff]; split_ifs <;> simp)⟩
    1 fun u ↦ by rw [one_mul]; exact norm_ballTruncRaw_le K u

/-- Cosine Fourier coefficients of `ballTrunc K u`. -/
@[simp] theorem ballTrunc_cosCoeff (K : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (ballTrunc K u).cosCoeff k = if Fourier.euclidFreqNorm k ≤ K then u.cosCoeff k else 0 := by rfl

/-- Sine Fourier coefficients of `ballTrunc K u`. -/
@[simp] theorem ballTrunc_sinCoeff (K : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (ballTrunc K u).sinCoeff k = if Fourier.euclidFreqNorm k ≤ K then u.sinCoeff k else 0 := by rfl

/-- **High-frequency spectral tail projection** `ballTail K = id - ballTrunc K` supported on
`K < Fourier.euclidFreqNorm k`. -/
def ballTail (K : ℝ) : PeriodicBesselSobolev d L s →L[ℝ] PeriodicBesselSobolev d L s :=
  ContinuousLinearMap.id ℝ (PeriodicBesselSobolev d L s) - ballTrunc K

/-- Evaluation of `ballTail K u`. -/
theorem ballTail_apply (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ballTail K u = u - ballTrunc K u := by rfl

/-- Cosine Fourier coefficients of `ballTail K u`. -/
@[simp] theorem ballTail_cosCoeff (K : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (ballTail K u).cosCoeff k = if K < Fourier.euclidFreqNorm k then u.cosCoeff k else 0 := by
  rw [ballTail_apply, sub_cosCoeff, ballTrunc_cosCoeff]
  by_cases hk : Fourier.euclidFreqNorm k ≤ K
  · simp [hk, not_lt.mpr hk]
  · simp [hk, lt_of_not_ge hk]

/-- Sine Fourier coefficients of `ballTail K u`. -/
@[simp] theorem ballTail_sinCoeff (K : ℝ) (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    (ballTail K u).sinCoeff k = if K < Fourier.euclidFreqNorm k then u.sinCoeff k else 0 := by
  rw [ballTail_apply, sub_sinCoeff, ballTrunc_sinCoeff]
  by_cases hk : Fourier.euclidFreqNorm k ≤ K
  · simp [hk, not_lt.mpr hk]
  · simp [hk, lt_of_not_ge hk]

/-- Orthogonal decomposition `ballTrunc K u + ballTail K u = u`. -/
theorem ballTrunc_add_ballTail (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ballTrunc K u + ballTail K u = u := add_sub_cancel (ballTrunc K u) u

/-- `ballTrunc K` is idempotent: `ballTrunc K (ballTrunc K u) = ballTrunc K u`. -/
theorem ballTrunc_idempotent (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ballTrunc K (ballTrunc K u) = ballTrunc K u := by
  ext k <;> simp only [ballTrunc_cosCoeff, ballTrunc_sinCoeff] <;> split_ifs <;> rfl

/-- `ballTrunc K u` and `ballTail K v` are orthogonal in `PeriodicBesselSobolev d L s`. -/
theorem inner_ballTrunc_ballTail_eq_zero (K : ℝ) (u v : PeriodicBesselSobolev d L s) :
    ⟪ballTrunc K u, ballTail K v⟫_ℝ = 0 := by
  rw [inner_eq_tsum]; convert tsum_zero with k
  simp only [ballTrunc_cosCoeff, ballTrunc_sinCoeff, ballTail_cosCoeff, ballTail_sinCoeff]
  by_cases hk : Fourier.euclidFreqNorm k ≤ K <;> simp [hk, not_lt.mpr]

/-- `ballTrunc K` is contractive: `‖ballTrunc K u‖ ≤ ‖u‖`. -/
theorem norm_ballTrunc_le (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ‖ballTrunc K u‖ ≤ ‖u‖ := norm_ballTruncRaw_le K u

/-- `ballTail K` is contractive: `‖ballTail K u‖ ≤ ‖u‖`. -/
theorem norm_ballTail_le (K : ℝ) (u : PeriodicBesselSobolev d L s) :
    ‖ballTail K u‖ ≤ ‖u‖ := by
  have hsq : ‖ballTail K u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      simp only [ballTail_cosCoeff, ballTail_sinCoeff]; split_ifs
      · exact le_rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        exact term_weight_nonneg L s hL.out.le _ _ k)
      (hasSum_norm_sq (ballTail K u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (ballTail K u), norm_nonneg u]

/-- `ballTrunc K` commutes with the Bessel potential operator `besselOp r s`. -/
theorem ballTrunc_comm_besselOp (K r s : ℝ) (u : PeriodicBesselSobolev d L s) :
    ballTrunc K (besselOp r s u) = besselOp r s (ballTrunc K u) := by
  ext k <;> simp only [ballTrunc_cosCoeff, ballTrunc_sinCoeff, besselOp_cosCoeff,
    besselOp_sinCoeff] <;> split_ifs <;> ring

private theorem one_add_periodicFreqSq_rpow_le_euclid (L s : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s ≤
      max 1 ((max 1 ((2 * Real.pi / L) ^ 2)) ^ s) *
        (1 + Fourier.euclidFreqNorm k ^ 2) ^ max 0 s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_left hs, Real.rpow_zero, mul_one]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_periodicFreqSq L k) hs).trans
      (le_max_left _ _)
  · rw [max_eq_right hs.le]
    let α : ℝ := max 1 ((2 * Real.pi / L) ^ 2)
    have hα1 : 1 ≤ α := le_max_left _ _
    have hbase : 1 + periodicFreqSq L k ≤ α * (1 + Fourier.euclidFreqNorm k ^ 2) := by
      rw [Fourier.periodicFreqSq_eq_mul_euclidFreqNorm_sq L k]
      have h1 : 1 ≤ α * 1 := by linarith
      have h2 : (2 * Real.pi / L) ^ 2 * Fourier.euclidFreqNorm k ^ 2 ≤
          α * Fourier.euclidFreqNorm k ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith
    have hnonneg : 0 ≤ 1 + periodicFreqSq L k :=
      zero_le_one.trans (one_le_one_add_periodicFreqSq L k)
    have hrpow : (1 + periodicFreqSq L k) ^ s ≤
        α ^ s * (1 + Fourier.euclidFreqNorm k ^ 2) ^ s := by
      rw [← Real.mul_rpow (zero_le_one.trans hα1) (by positivity)]
      exact Real.rpow_le_rpow hnonneg hbase hs.le
    exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Exponential spectral tail decay**: if `u : PeriodicBesselSobolev d L s` has exponentially
decaying Fourier modes `u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 ≤ M ^ 2 * Real.exp (-2 * δ * |k|_2)`,
then for every `0 < c < δ` there exists `C > 0` (depending only on `d, L, s, δ, c`) such that
`‖ballTail K u‖ ≤ C * M * Real.exp (-c * K)` for all `K ≥ 0`. -/
theorem exists_norm_ballTail_le_exp_neg {δ c : ℝ} (hc : 0 < c) (hcδ : c < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} (_hM : 0 ≤ M) (u : PeriodicBesselSobolev d L s),
      (∀ k : Fin d → ℤ,
        u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 ≤
          M ^ 2 * Real.exp (-2 * δ * Fourier.euclidFreqNorm k)) →
      ∀ K : ℝ, 0 ≤ K → ‖ballTail K u‖ ≤ C * M * Real.exp (-c * K) := by
  obtain ⟨C₀, hC₀_pos, htail⟩ :=
    Fourier.exists_tsum_rpow_mul_exp_neg_euclidFreqNorm_gt_le (d := d) (max 0 s)
      (by linarith : 0 < 2 * c) (by linarith : 2 * c < 2 * δ)
  let A : ℝ := max 1 ((max 1 ((2 * Real.pi / L) ^ 2)) ^ s)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := Real.sqrt (L ^ d * A * C₀)
  refine ⟨C, Real.sqrt_pos.2 (mul_pos (mul_pos (pow_pos hL.out d) hA_pos) hC₀_pos),
    fun {M} hM u hdecay K hK ↦ ?_⟩
  let g : (Fin d → ℤ) → ℝ := fun k ↦
    if K < Fourier.euclidFreqNorm k then
      (1 + Fourier.euclidFreqNorm k ^ 2) ^ max 0 s * Real.exp (-(2 * δ) * Fourier.euclidFreqNorm k)
    else 0
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity)
    (fun k ↦ by
      dsimp [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (Fourier.summable_rpow_mul_exp_neg_euclidFreqNorm (d := d) (max 0 s)
      (by linarith : 0 < 2 * δ))
  have hpref_nonneg : 0 ≤ L ^ d * A * M ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) hA_pos.le) (sq_nonneg M)
  have hterm (k : Fin d → ℤ) :
      L ^ d * (1 + periodicFreqSq L k) ^ s *
          ((ballTail K u).cosCoeff k ^ 2 + (ballTail K u).sinCoeff k ^ 2) ≤
        (L ^ d * A * M ^ 2) * g k := by
    simp only [ballTail_cosCoeff, ballTail_sinCoeff]; dsimp [g]
    split_ifs with hk
    · have hw := one_add_periodicFreqSq_rpow_le_euclid L s k
      have hd : u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 ≤
          M ^ 2 * Real.exp (-(2 * δ) * Fourier.euclidFreqNorm k) := by
        simpa [neg_mul] using hdecay k
      have hrhs : 0 ≤ L ^ d * (A * (1 + Fourier.euclidFreqNorm k ^ 2) ^ max 0 s) :=
        mul_nonneg (pow_nonneg hL.out.le d) (mul_nonneg hA_pos.le (by positivity))
      calc L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)
          ≤ L ^ d * (A * (1 + Fourier.euclidFreqNorm k ^ 2) ^ max 0 s) *
              (M ^ 2 * Real.exp (-(2 * δ) * Fourier.euclidFreqNorm k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw (pow_nonneg hL.out.le d)) hd
              (by positivity) hrhs
        _ = (L ^ d * A * M ^ 2) *
              ((1 + Fourier.euclidFreqNorm k ^ 2) ^ max 0 s *
                Real.exp (-(2 * δ) * Fourier.euclidFreqNorm k)) := by ring
    · simp
  have hsq : ‖ballTail K u‖ ^ 2 ≤ (C * M * Real.exp (-c * K)) ^ 2 := by
    calc ‖ballTail K u‖ ^ 2
        ≤ (L ^ d * A * M ^ 2) * ∑' k : Fin d → ℤ, g k :=
          hasSum_le hterm (hasSum_norm_sq (ballTail K u)) (hg_sum.hasSum.mul_left _)
      _ ≤ (L ^ d * A * M ^ 2) * (C₀ * Real.exp (-(2 * c) * K)) :=
          mul_le_mul_of_nonneg_left (htail K hK) hpref_nonneg
      _ = (C * M * Real.exp (-c * K)) ^ 2 := by
          have hCsq : C ^ 2 = L ^ d * A * C₀ :=
            Real.sq_sqrt (mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) hA_pos.le) hC₀_pos.le)
          have hexp : Real.exp (-(2 * c) * K) = Real.exp (-c * K) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [mul_pow, mul_pow, hCsq, hexp]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end BallTruncation

/-! ### 5. Equivalence with Integer-Order `PeriodicSobolev` and Continuous Embedding -/

section EmbeddingAndEquiv

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private def toPeriodicSobolevLM (m : ℕ) :
    PeriodicBesselSobolev d L (m : ℝ) →ₗ[ℝ] PeriodicSobolev d L m where
  toFun u :=
    PeriodicSobolev.ofRealFourierCoeffs u.cosCoeff u.sinCoeff u.cosCoeff_neg u.sinCoeff_neg
      (u.summable_weighted_sq.congr fun k ↦ by simp only [Real.rpow_natCast])
  map_add' u v := PeriodicSobolev.ext
    (eq_of_torusCoeff_eq_periodic hL.out
      (fun k ↦ by
        rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, add_cosCoeff])
      (fun k ↦ by
        rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, add_sinCoeff]))
  map_smul' c u := PeriodicSobolev.ext
    (eq_of_torusCoeff_eq_periodic hL.out
      (fun k ↦ by
        rw [RingHom.id_apply, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, smul_cosCoeff])
      (fun k ↦ by
        rw [RingHom.id_apply, PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, smul_sinCoeff]))

private def ofPeriodicSobolevLM (m : ℕ) :
    PeriodicSobolev d L m →ₗ[ℝ] PeriodicBesselSobolev d L (m : ℝ) where
  toFun v :=
    ⟨fun k ↦ torusCosCoeff v.val k, fun k ↦ torusSinCoeff v.val k,
     ⟨fun k ↦ torusCosCoeff_neg _ k, fun k ↦ torusSinCoeff_neg _ k,
      ((memPeriodicSobolev_iff L m v.val).1 v.mem).congr fun k ↦ by
        simp only [Real.rpow_natCast]⟩⟩
  map_add' v₁ v₂ := PeriodicBesselSobolev.ext
    (funext fun k ↦ by
      change torusCosCoeff (v₁ + v₂).val k = torusCosCoeff v₁.val k + torusCosCoeff v₂.val k
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out])
    (funext fun k ↦ by
      change torusSinCoeff (v₁ + v₂).val k = torusSinCoeff v₁.val k + torusSinCoeff v₂.val k
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out])
  map_smul' c v := PeriodicBesselSobolev.ext
    (funext fun k ↦ by
      change torusCosCoeff (c • v).val k = c * torusCosCoeff v.val k
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out])
    (funext fun k ↦ by
      change torusSinCoeff (c • v).val k = c * torusSinCoeff v.val k
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out])

/-- **Isometric equivalence** identifying `PeriodicBesselSobolev d L (m : ℝ)` with the integer-order
periodic Sobolev space `PeriodicSobolev d L m` (`m : ℕ`). -/
def equivPeriodicSobolev (m : ℕ) :
    PeriodicBesselSobolev d L (m : ℝ) ≃ₗᵢ[ℝ] PeriodicSobolev d L m where
  toLinearEquiv := LinearEquiv.ofLinearMap (toPeriodicSobolevLM m) (ofPeriodicSobolevLM m)
    (LinearMap.ext fun v ↦ PeriodicSobolev.ext
      (eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
        (fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k)))
    (LinearMap.ext fun u ↦ PeriodicBesselSobolev.ext
      (funext fun k ↦ PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k)
      (funext fun k ↦ PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k))
  norm_map' u := by
    change ‖toPeriodicSobolevLM m u‖ = ‖u‖
    have hsq : ‖toPeriodicSobolevLM m u‖ ^ 2 = ‖u‖ ^ 2 := by
      refine (PeriodicSobolev.hasSum_norm_sq (toPeriodicSobolevLM m u)).unique
        ((hasSum_norm_sq u).congr_fun fun k ↦ ?_)
      dsimp only [toPeriodicSobolevLM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Real.rpow_natCast]
    nlinarith [norm_nonneg (toPeriodicSobolevLM m u), norm_nonneg u]

/-- Cosine Fourier coefficients of `equivPeriodicSobolev m u`. -/
@[simp] theorem equivPeriodicSobolev_cosCoeff (m : ℕ) (u : PeriodicBesselSobolev d L (m : ℝ))
    (k : Fin d → ℤ) :
    torusCosCoeff (equivPeriodicSobolev m u).val k = u.cosCoeff k :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `equivPeriodicSobolev m u`. -/
@[simp] theorem equivPeriodicSobolev_sinCoeff (m : ℕ) (u : PeriodicBesselSobolev d L (m : ℝ))
    (k : Fin d → ℤ) :
    torusSinCoeff (equivPeriodicSobolev m u).val k = u.sinCoeff k :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Cosine Fourier coefficients of `(equivPeriodicSobolev m).symm v`. -/
@[simp] theorem equivPeriodicSobolev_symm_cosCoeff (m : ℕ) (v : PeriodicSobolev d L m)
    (k : Fin d → ℤ) :
    ((equivPeriodicSobolev m).symm v).cosCoeff k = torusCosCoeff v.val k := by
  change (ofPeriodicSobolevLM m v).cosCoeff k = torusCosCoeff v.val k; rfl

/-- Sine Fourier coefficients of `(equivPeriodicSobolev m).symm v`. -/
@[simp] theorem equivPeriodicSobolev_symm_sinCoeff (m : ℕ) (v : PeriodicSobolev d L m)
    (k : Fin d → ℤ) :
    ((equivPeriodicSobolev m).symm v).sinCoeff k = torusSinCoeff v.val k := by
  change (ofPeriodicSobolevLM m v).sinCoeff k = torusSinCoeff v.val k; rfl

private def fourierModeCMap {s : ℝ} (u : PeriodicBesselSobolev d L s) (k : Fin d → ℤ) :
    C(UnitAddTorus (Fin d), ℝ) :=
  ⟨fun x ↦ u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im, by fun_prop⟩

omit hL in
private theorem norm_fourierModeCMap_le {s : ℝ} (u : PeriodicBesselSobolev d L s)
    (k : Fin d → ℤ) :
    ‖fourierModeCMap u k‖ ≤ Real.sqrt (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
  rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]; intro x
  have hunit : (mFourier k x).re ^ 2 + (mFourier k x).im ^ 2 = 1 := by
    have hn : ‖mFourier k x‖ ^ 2 = 1 := by rw [norm_mFourier_apply]; norm_num
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hn
  have hsq : |u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im| ^ 2 ≤
      u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (u.cosCoeff k * (mFourier k x).im + u.sinCoeff k * (mFourier k x).re),
      hunit]
  exact Real.le_sqrt_of_sq_le hsq

private theorem sqrt_Ld_mul_norm_fourierModeCMap_le {s : ℝ} (u : PeriodicBesselSobolev d L s)
    (k : Fin d → ℤ) :
    Real.sqrt (L ^ d) * ‖fourierModeCMap u k‖ ≤
      Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) *
        Real.sqrt ((1 + periodicFreqSq L k) ^ (-s)) := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hw1 := term_weight_nonneg L s hL.out.le (u.cosCoeff k) (u.sinCoeff k) k
  have hprod : Real.sqrt (L ^ d) * Real.sqrt (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) =
      Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) *
        Real.sqrt ((1 + periodicFreqSq L k) ^ (-s)) := by
    rw [← Real.sqrt_mul (pow_nonneg hL.out.le d), ← Real.sqrt_mul hw1]; congr 1
    have hcancel : (1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ (-s) = 1 := by
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    calc L ^ d * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)
        = L ^ d * ((1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ (-s)) *
            (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by rw [hcancel, mul_one]
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (norm_fourierModeCMap_le u k) (Real.sqrt_nonneg _)).trans_eq
    hprod

private theorem summable_norm_fourierModeCMap {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦ ‖fourierModeCMap u k‖ := by
  have hLd_pos : 0 < Real.sqrt (L ^ d) := Real.sqrt_pos.2 (pow_pos hL.out d)
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
  let b : (Fin d → ℤ) → ℝ := fun k ↦ Real.sqrt ((1 + periodicFreqSq L k) ^ (-s))
  have ha2 : Summable (fun k ↦ a k ^ 2) := (hasSum_norm_sq u).summable.congr fun k ↦ by
    dsimp [a]; rw [Real.sq_sqrt (term_weight_nonneg L s hL.out.le _ _ k)]
  have hb2 : Summable (fun k ↦ b k ^ 2) :=
    (summable_inv_one_add_periodicFreqSq_rpow hL.out hs).congr fun k ↦ by
      dsimp [b]; rw [Real.sq_sqrt (one_add_periodicFreqSq_rpow_pos L (-s) k).le]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((ha2.add hb2).div_const 2).mul_left (Real.sqrt (L ^ d))⁻¹)
  have hamgm : a k * b k ≤ (a k ^ 2 + b k ^ 2) / 2 := by nlinarith [sq_nonneg (a k - b k)]
  calc ‖fourierModeCMap u k‖
      = (Real.sqrt (L ^ d))⁻¹ * (Real.sqrt (L ^ d) * ‖fourierModeCMap u k‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLd_pos.ne', one_mul]
    _ ≤ (Real.sqrt (L ^ d))⁻¹ * (a k * b k) :=
          mul_le_mul_of_nonneg_left (sqrt_Ld_mul_norm_fourierModeCMap_le u k)
            (inv_nonneg.2 hLd_pos.le)
    _ ≤ (Real.sqrt (L ^ d))⁻¹ * ((a k ^ 2 + b k ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (inv_nonneg.2 hLd_pos.le)

private theorem norm_toContinuousMap_bound {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) :
    ‖∑' k : Fin d → ℤ, fourierModeCMap u k‖ ≤
      (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) * ‖u‖ := by
  have hLd_pos : 0 < Real.sqrt (L ^ d) := Real.sqrt_pos.2 (pow_pos hL.out d)
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
  let b : (Fin d → ℤ) → ℝ := fun k ↦ Real.sqrt ((1 + periodicFreqSq L k) ^ (-s))
  have ha2 : Summable (fun k ↦ a k ^ 2) := (hasSum_norm_sq u).summable.congr fun k ↦ by
    dsimp [a]; rw [Real.sq_sqrt (term_weight_nonneg L s hL.out.le _ _ k)]
  have hb2 : Summable (fun k ↦ b k ^ 2) :=
    (summable_inv_one_add_periodicFreqSq_rpow hL.out hs).congr fun k ↦ by
      dsimp [b]; rw [Real.sq_sqrt (one_add_periodicFreqSq_rpow_pos L (-s) k).le]
  have hsum_norm := summable_norm_fourierModeCMap hs u
  let R : ℝ := Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s))
  have hcs_tsum : Real.sqrt (L ^ d) * ∑' k : Fin d → ℤ, ‖fourierModeCMap u k‖ ≤ ‖u‖ * R := by
    rw [← tsum_mul_left]
    refine (hsum_norm.mul_left _).tsum_le_of_sum_le fun S ↦ ?_
    have hfin : ∑ k ∈ S, Real.sqrt (L ^ d) * ‖fourierModeCMap u k‖ ≤ ∑ k ∈ S, a k * b k :=
      Finset.sum_le_sum fun k _ ↦ sqrt_Ld_mul_norm_fourierModeCMap_le u k
    have hcs_fin : (∑ k ∈ S, a k * b k) ^ 2 ≤ (‖u‖ * R) ^ 2 := by
      have ha_le : ∑ k ∈ S, a k ^ 2 ≤ ‖u‖ ^ 2 :=
        (ha2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (by
          rw [← (hasSum_norm_sq u).tsum_eq]; exact tsum_congr fun k ↦ by
            dsimp [a]; rw [Real.sq_sqrt (term_weight_nonneg L s hL.out.le _ _ k)])
      have hb_le : ∑ k ∈ S, b k ^ 2 ≤ ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s) :=
        (hb2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq (tsum_congr fun k ↦ by
          dsimp [b]; rw [Real.sq_sqrt (one_add_periodicFreqSq_rpow_pos L (-s) k).le])
      calc (∑ k ∈ S, a k * b k) ^ 2
          ≤ (∑ k ∈ S, a k ^ 2) * (∑ k ∈ S, b k ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq S a b
        _ ≤ ‖u‖ ^ 2 * ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s) :=
            mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (‖u‖ * R) ^ 2 := by
            dsimp [R]; rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun k ↦
              (one_add_periodicFreqSq_rpow_pos L (-s) k).le)]
    exact hfin.trans (abs_le_of_sq_le_sq' hcs_fin
      (mul_nonneg (norm_nonneg u) (Real.sqrt_nonneg _))).2
  calc ‖∑' k : Fin d → ℤ, fourierModeCMap u k‖
      ≤ ∑' k : Fin d → ℤ, ‖fourierModeCMap u k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = (Real.sqrt (L ^ d))⁻¹ * (Real.sqrt (L ^ d) * ∑' k : Fin d → ℤ, ‖fourierModeCMap u k‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hLd_pos.ne', one_mul]
    _ ≤ (Real.sqrt (L ^ d))⁻¹ * (‖u‖ * R) :=
        mul_le_mul_of_nonneg_left hcs_tsum (inv_nonneg.2 hLd_pos.le)
    _ = (Real.sqrt (L ^ d))⁻¹ * R * ‖u‖ := by ring

/-- **Sobolev embedding into continuous periodic functions**: for `s > d / 2`, every element of
`PeriodicBesselSobolev d L s` has a uniformly convergent Fourier series defining a continuous
linear map into `C(UnitAddTorus (Fin d), ℝ)`. -/
def toContinuousMap {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    PeriodicBesselSobolev d L s →L[ℝ] C(UnitAddTorus (Fin d), ℝ) :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ∑' k : Fin d → ℤ, fourierModeCMap u k,
      fun u v ↦ by
        rw [← ((Summable.of_norm (summable_norm_fourierModeCMap hs u)).hasSum.add
          (Summable.of_norm (summable_norm_fourierModeCMap hs v)).hasSum).tsum_eq]
        refine tsum_congr fun k ↦ ?_
        ext x; rw [ContinuousMap.add_apply]
        change (u.cosCoeff k + v.cosCoeff k) * (mFourier k x).re -
            (u.sinCoeff k + v.sinCoeff k) * (mFourier k x).im =
          (u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im) +
            (v.cosCoeff k * (mFourier k x).re - v.sinCoeff k * (mFourier k x).im)
        rw [add_mul, add_mul, sub_add_sub_comm]⟩,
     fun c u ↦ by
       rw [RingHom.id_apply,
         ← ((Summable.of_norm (summable_norm_fourierModeCMap hs u)).hasSum.const_smul c).tsum_eq]
       refine tsum_congr fun k ↦ ?_
       ext x; rw [ContinuousMap.smul_apply, smul_eq_mul]
       change (c * u.cosCoeff k) * (mFourier k x).re -
           (c * u.sinCoeff k) * (mFourier k x).im =
         c * (u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im)
       rw [mul_sub, mul_assoc, mul_assoc]⟩
    ((Real.sqrt (L ^ d))⁻¹ * Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)))
    (norm_toContinuousMap_bound hs)

/-- Pointwise Fourier series evaluation of `toContinuousMap hs u`. -/
@[simp] theorem toContinuousMap_apply {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) (x : UnitAddTorus (Fin d)) :
    toContinuousMap hs u x =
      ∑' k : Fin d → ℤ,
        (u.cosCoeff k * (mFourier k x).re - u.sinCoeff k * (mFourier k x).im) := by
  change (ContinuousMap.evalCLM ℝ x) (∑' k : Fin d → ℤ, fourierModeCMap u k) = _
  exact ((Summable.of_norm (summable_norm_fourierModeCMap hs u)).hasSum.map
    (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq.symm

/-- Explicit sup-norm Sobolev embedding bound for `s > d / 2`. -/
theorem norm_toContinuousMap_le {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : PeriodicBesselSobolev d L s) :
    ‖toContinuousMap hs u‖ ≤
      (Real.sqrt (L ^ d))⁻¹ *
        Real.sqrt (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ (-s)) * ‖u‖ :=
  norm_toContinuousMap_bound hs u

end EmbeddingAndEquiv

/-! ### 6. Single-Mode Non-Vacuity Witnesses -/

section Witnesses

variable {d : ℕ} {L s : ℝ}

/-- Pure cosine wavevector witness supported on `{k₀, -k₀}` in `PeriodicBesselSobolev d L s`. -/
def singleCos (k₀ : Fin d → ℤ) (a : ℝ) : PeriodicBesselSobolev d L s where
  cosCoeff k := if k = k₀ ∨ k = -k₀ then a else 0
  sinCoeff _ := 0
  mem :=
    ⟨fun k ↦ by
      have hiff : (-k = k₀ ∨ -k = -k₀) ↔ (k = k₀ ∨ k = -k₀) := by
        constructor
        · rintro (h | h)
          · exact Or.inr (neg_eq_iff_eq_neg.mp h)
          · exact Or.inl (neg_inj.mp h)
        · rintro (h | h)
          · exact Or.inr (congrArg Neg.neg h)
          · exact Or.inl (neg_eq_iff_eq_neg.mpr h)
      simp only [hiff],
     fun _ ↦ neg_zero.symm,
     summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
       simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
       simp [hk.1, hk.2]⟩

/-- Pure sine wavevector witness supported on `{k₀, -k₀}` in `PeriodicBesselSobolev d L s`. -/
def singleSin (k₀ : Fin d → ℤ) (a : ℝ) : PeriodicBesselSobolev d L s where
  cosCoeff _ := 0
  sinCoeff k := if k = k₀ ∧ k ≠ -k₀ then a else if k = -k₀ ∧ k ≠ k₀ then -a else 0
  mem :=
    ⟨fun _ ↦ rfl,
     fun k ↦ by
       have h1 : (-k = k₀ ∧ -k ≠ -k₀) ↔ (k = -k₀ ∧ k ≠ k₀) := by
         constructor
         · rintro ⟨h1, h2⟩; exact ⟨neg_eq_iff_eq_neg.mp h1, fun h ↦ h2 (congrArg Neg.neg h)⟩
         · rintro ⟨h1, h2⟩; exact ⟨neg_eq_iff_eq_neg.mpr h1, fun h ↦ h2 (neg_inj.mp h)⟩
       have h2 : (-k = -k₀ ∧ -k ≠ k₀) ↔ (k = k₀ ∧ k ≠ -k₀) := by
         constructor
         · rintro ⟨h1, h2⟩; exact ⟨neg_inj.mp h1, fun h ↦ h2 (neg_eq_iff_eq_neg.mpr h)⟩
         · rintro ⟨h1, h2⟩; exact ⟨congrArg Neg.neg h1, fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)⟩
       simp only [h1, h2]
       split_ifs with hA hB
       · exact absurd hB.1 hA.2
       · ring
       · ring
       · ring,
     summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
       simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
       simp [hk.1, hk.2]⟩

/-- `singleCos k₀ a` has cosine coefficient `a` at `k₀`. -/
@[simp] theorem singleCos_cosCoeff_self (k₀ : Fin d → ℤ) (a : ℝ) :
    (singleCos (L := L) (s := s) k₀ a).cosCoeff k₀ = a := by simp [singleCos]

/-- `singleSin k₀ a` has sine coefficient `a` at every nonzero wavevector `k₀ ≠ 0`. -/
@[simp] theorem singleSin_sinCoeff_self {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) (a : ℝ) :
    (singleSin (L := L) (s := s) k₀ a).sinCoeff k₀ = a := by
  have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ (funext fun i ↦ by
    have hi := congrFun h i; simp only [Pi.neg_apply] at hi; exact (by linarith : k₀ i = 0))
  simp [singleSin, hne]

/-- Every wavevector `k₀` with `a ≠ 0` yields a strictly positive norm for `singleCos k₀ a`. -/
theorem norm_singleCos_pos [hL : Fact (0 < L)] (k₀ : Fin d → ℤ) {a : ℝ} (ha : a ≠ 0) :
    0 < ‖singleCos (L := L) (s := s) k₀ a‖ :=
  norm_pos_iff.2 fun h ↦ ha <| by
    have hc := congrArg (fun v ↦ v.cosCoeff k₀) h
    simpa using hc

/-- Every nonzero wavevector `k₀ ≠ 0` with `a ≠ 0` yields a strictly positive norm for
`singleSin k₀ a`. -/
theorem norm_singleSin_pos [hL : Fact (0 < L)] {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0)
    {a : ℝ} (ha : a ≠ 0) :
    0 < ‖singleSin (L := L) (s := s) k₀ a‖ :=
  norm_pos_iff.2 fun h ↦ ha <| by
    have hs := congrArg (fun v ↦ v.sinCoeff k₀) h
    simpa [hk₀] using hs

end Witnesses

end PeriodicBesselSobolev

end BesselSobolevSpace

end UnitAddTorus
