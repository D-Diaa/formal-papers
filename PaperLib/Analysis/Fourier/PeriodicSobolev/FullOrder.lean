module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.PDE.CoulombEigenfunction.Resolvent

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Full-Mean Real Periodic Sobolev Spaces and 3D Yukawa Plane-Wave Multiplier

This module develops the full-mean real periodic Sobolev Hilbert spaces
`UnitAddTorus.PeriodicFracSobolev d L s` ($H_{\mathrm{per}}^s([0, L]^d)$) for arbitrary dimension
`d : ℕ`, period `L > 0`, and real regularity index `s : ℝ` (including the zero mode `k = 0`),
together with the Riesz isometric duality isomorphism
$H_{\mathrm{per}}^s \simeq H_{\mathrm{per}}^{-s}$, the canonical bilinear duality pairing, the
isometric embedding of the zero-mean subspace
$\dot{H}_{\mathrm{per}}^{-s} \hookrightarrow H_{\mathrm{per}}^{-s}$, and the exact 3D Yukawa
kernel identities and plane-wave Fourier multiplier action $(-\Delta + I)^{-1} e^{i G \cdot r} =
(1 + \|G\|^2)^{-1} e^{i G \cdot r}$.

## Main declarations

* `UnitAddTorus.MemPeriodicFracSobolev`, `UnitAddTorus.PeriodicFracSobolev`,
  `UnitAddTorus.PeriodicFracSobolev.hasSum_inner`,
  `UnitAddTorus.PeriodicFracSobolev.hasSum_norm_sq`,
  `UnitAddTorus.PeriodicFracSobolev.norm_sq_eq_tsum`,
  `UnitAddTorus.PeriodicFracSobolev.cosCoeffCLM`, `UnitAddTorus.PeriodicFracSobolev.sinCoeffCLM`,
  `UnitAddTorus.PeriodicFracSobolev.toLower`:
  full-mean real periodic Sobolev Hilbert spaces $H_{\mathrm{per}}^s([0, L]^d)$ and continuous
  regularity inclusions.
* `UnitAddTorus.PeriodicFracSobolev.rieszIso`, `UnitAddTorus.PeriodicFracSobolev.dualPairing`,
  `UnitAddTorus.PeriodicFracSobolev.hasSum_dualPairing`,
  `UnitAddTorus.PeriodicFracSobolev.dualPairing_rieszIso_right`,
  `UnitAddTorus.PeriodicFracSobolev.dualPairing_rieszIso_left`,
  `UnitAddTorus.PeriodicFracSobolev.dualPairing_rieszIso_self`,
  `UnitAddTorus.PeriodicFracSobolev.abs_dualPairing_le`:
  Riesz isometric duality isomorphism $H_{\mathrm{per}}^s \simeq H_{\mathrm{per}}^{-s}$ and
  bilinear duality pairing.
* `UnitAddTorus.PeriodicNegSobolev.toPeriodicFracSobolev`,
  `UnitAddTorus.PeriodicNegSobolev.range_toPeriodicFracSobolev`,
  `UnitAddTorus.PeriodicNegSobolev.toPeriodicFracSobolev_rieszNegToPos`:
  isometric embedding of the zero-mean space $\dot{H}_{\mathrm{per}}^{-s}$ onto the codimension-one
  zero-mean hyperplane $\{u \in H_{\mathrm{per}}^{-s} \mid c_0(u) = 0\}$, commuting with the
  Riesz isomorphisms.
* `UnitAddTorus.yukawaKernel3D_formula`, `UnitAddTorus.integral_yukawaKernel3D`,
  `UnitAddTorus.yukawaConv3D_planeWave`:
  explicit 3D Yukawa kernel formula $G_1(r) = e^{-\|r\|} / (4\pi \|r\|)$, unit mass
  $\int_{\mathbb{R}^3} G_1 = 1$, and exact plane-wave resolvent identity
  $(G_1 \star e^{i \langle G, \cdot \rangle})(r) = (1 + \|G\|^2)^{-1} e^{i \langle G, r \rangle}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Full-Mean Real Periodic Sobolev Space `PeriodicFracSobolev d L s` -/

section FracSobolevSpace

/-- Membership predicate characterizing real cosine/sine Fourier coefficient sequences in
$H^s_{\mathrm{per}}([0, L]^d)$: even cosine coefficients, odd sine coefficients, and
`Summable (fun k ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2))`. -/
def MemPeriodicFracSobolev {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
  Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2)

/-- Definitional unfolding of `MemPeriodicFracSobolev`. -/
theorem memPeriodicFracSobolev_def {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicFracSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

/-- Characterization of `MemPeriodicFracSobolev`. -/
@[simp] theorem memPeriodicFracSobolev_iff {d : ℕ} (L s : ℝ) (c sCoeff : (Fin d → ℤ) → ℝ) :
    MemPeriodicFracSobolev L s c sCoeff ↔
      (∀ k, c (-k) = c k) ∧ (∀ k, sCoeff (-k) = -sCoeff k) ∧
      Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * (c k ^ 2 + sCoeff k ^ 2) :=
  by rfl

private theorem one_add_periodicFreqSq_rpow_pos {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

/-- The zero coefficient sequence belongs to `MemPeriodicFracSobolev L s`. -/
theorem memPeriodicFracSobolev_zero (d : ℕ) (L s : ℝ) :
    MemPeriodicFracSobolev (d := d) L s 0 0 :=
  ⟨fun _ ↦ rfl, fun _ ↦ neg_zero.symm, by simp⟩

/-- `MemPeriodicFracSobolev` is closed under pointwise addition. -/
theorem MemPeriodicFracSobolev.add {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicFracSobolev L s c₁ s₁) (h₂ : MemPeriodicFracSobolev L s c₂ s₂) :
    MemPeriodicFracSobolev L s (c₁ + c₂) (s₁ + s₂) := by
  rcases h₁ with ⟨hc₁, hs₁, hsum₁⟩; rcases h₂ with ⟨hc₂, hs₂, hsum₂⟩
  refine ⟨fun k ↦ by simp [hc₁ k, hc₂ k], fun k ↦ by simp [hs₁ k, hs₂ k]; ring,
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s k).le (by positivity))
      (fun k ↦ ?_) ((hsum₁.add hsum₂).mul_left 2)⟩
  have hw := (one_add_periodicFreqSq_rpow_pos L s k).le
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (c₁ k - c₂ k), sq_nonneg (s₁ k - s₂ k)]

/-- `MemPeriodicFracSobolev` is closed under scalar multiplication. -/
theorem MemPeriodicFracSobolev.smul {d : ℕ} {L s : ℝ} (r : ℝ) {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicFracSobolev L s c sCoeff) :
    MemPeriodicFracSobolev L s (r • c) (r • sCoeff) := by
  rcases h with ⟨hc, hs, hsum⟩
  exact ⟨fun k ↦ by simp [hc k], fun k ↦ by simp [hs k],
    (hsum.mul_left (r ^ 2)).congr fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

/-- `MemPeriodicFracSobolev` is closed under negation. -/
theorem MemPeriodicFracSobolev.neg {d : ℕ} {L s : ℝ} {c sCoeff : (Fin d → ℤ) → ℝ}
    (h : MemPeriodicFracSobolev L s c sCoeff) : MemPeriodicFracSobolev L s (-c) (-sCoeff) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- `MemPeriodicFracSobolev` is closed under subtraction. -/
theorem MemPeriodicFracSobolev.sub {d : ℕ} {L s : ℝ} {c₁ s₁ c₂ s₂ : (Fin d → ℤ) → ℝ}
    (h₁ : MemPeriodicFracSobolev L s c₁ s₁) (h₂ : MemPeriodicFracSobolev L s c₂ s₂) :
    MemPeriodicFracSobolev L s (c₁ - c₂) (s₁ - s₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Regularity monotonicity for periodic Sobolev sequences (`s₁ ≤ s₂`): higher-regularity
coefficient sequences belong to lower-regularity spaces. -/
theorem MemPeriodicFracSobolev.of_le {d : ℕ} {L s₁ s₂ : ℝ} (h : s₁ ≤ s₂)
    {c sCoeff : (Fin d → ℤ) → ℝ} (hu : MemPeriodicFracSobolev L s₂ c sCoeff) :
    MemPeriodicFracSobolev L s₁ c sCoeff :=
  ⟨hu.1, hu.2.1, Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_rpow_pos L s₁ k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_periodicFreqSq L k) h)
      (by positivity)) hu.2.2⟩

/-- **Full-mean real periodic Sobolev Hilbert space** $H^s_{\mathrm{per}}([0, L]^d)$ of real
periodic distributions on the $d$-torus of period `L : ℝ`, represented by even cosine and odd
sine Fourier coefficients (including the mean mode `k = 0`) with finite weighted energy. -/
@[ext]
structure PeriodicFracSobolev (d : ℕ) (L s : ℝ) where
  /-- Real cosine Fourier coefficients. -/
  cosCoeff : (Fin d → ℤ) → ℝ
  /-- Real sine Fourier coefficients. -/
  sinCoeff : (Fin d → ℤ) → ℝ
  /-- Parity and weighted $\ell^2$ summability. -/
  mem : MemPeriodicFracSobolev L s cosCoeff sinCoeff

namespace PeriodicFracSobolev

section BasicAccess

variable {d : ℕ} {L s : ℝ}

/-- Cosine Fourier coefficients of `u : PeriodicFracSobolev d L s` are even. -/
theorem cosCoeff_neg (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    u.cosCoeff (-k) = u.cosCoeff k := u.mem.1 k

/-- Sine Fourier coefficients of `u : PeriodicFracSobolev d L s` are odd. -/
theorem sinCoeff_neg (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    u.sinCoeff (-k) = -u.sinCoeff k := u.mem.2.1 k

/-- Zero-frequency sine coefficient vanishes in `PeriodicFracSobolev d L s`. -/
@[simp] theorem sinCoeff_zero (u : PeriodicFracSobolev d L s) : u.sinCoeff 0 = 0 := by
  have h := u.sinCoeff_neg 0; rw [neg_zero] at h; linarith

/-- Weighted $\ell^2$ summability of Fourier coefficients in `PeriodicFracSobolev d L s`. -/
theorem summable_weighted_sq (u : PeriodicFracSobolev d L s) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := u.mem.2.2

/-- Fourier weight scalar `(L ^ d * (1 + periodicFreqSq L k) ^ s) ^ (1/2)`. -/
def modeScale (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s)

/-- Definitional unfolding of `modeScale`. -/
theorem modeScale_def (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k = Real.sqrt (L ^ d * (1 + periodicFreqSq L k) ^ s) := by rfl

/-- `modeScale` is nonnegative. -/
theorem modeScale_nonneg (d : ℕ) (L s : ℝ) (k : Fin d → ℤ) : 0 ≤ modeScale d L s k :=
  Real.sqrt_nonneg _

/-- `modeScale` is strictly positive when `0 < L`. -/
theorem modeScale_pos {L : ℝ} (hL : 0 < L) (s : ℝ) (k : Fin d → ℤ) :
    0 < modeScale d L s k :=
  Real.sqrt_pos.2 (mul_pos (pow_pos hL d) (one_add_periodicFreqSq_rpow_pos L s k))

/-- Squared `modeScale` equals `L ^ d * (1 + periodicFreqSq L k) ^ s` when `0 ≤ L`. -/
theorem modeScale_sq {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (k : Fin d → ℤ) :
    modeScale d L s k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ s :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hL d) (one_add_periodicFreqSq_rpow_pos L s k).le)

instance instZero : Zero (PeriodicFracSobolev d L s) := ⟨⟨0, 0, memPeriodicFracSobolev_zero d L s⟩⟩

instance instAdd : Add (PeriodicFracSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff + v.cosCoeff, u.sinCoeff + v.sinCoeff, u.mem.add v.mem⟩⟩

instance instNeg : Neg (PeriodicFracSobolev d L s) :=
  ⟨fun u ↦ ⟨-u.cosCoeff, -u.sinCoeff, u.mem.neg⟩⟩

instance instSub : Sub (PeriodicFracSobolev d L s) :=
  ⟨fun u v ↦ ⟨u.cosCoeff - v.cosCoeff, u.sinCoeff - v.sinCoeff, u.mem.sub v.mem⟩⟩

instance instSMulReal : SMul ℝ (PeriodicFracSobolev d L s) :=
  ⟨fun c u ↦ ⟨c • u.cosCoeff, c • u.sinCoeff, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicFracSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicFracSobolev d L s) := ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Cosine coefficients of `0` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem zero_cosCoeff (k : Fin d → ℤ) :
    (0 : PeriodicFracSobolev d L s).cosCoeff k = 0 := rfl

/-- Sine coefficients of `0` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem zero_sinCoeff (k : Fin d → ℤ) :
    (0 : PeriodicFracSobolev d L s).sinCoeff k = 0 := rfl

/-- Cosine coefficients of `u + v` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem add_cosCoeff (u v : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (u + v).cosCoeff k = u.cosCoeff k + v.cosCoeff k := rfl

/-- Sine coefficients of `u + v` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem add_sinCoeff (u v : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (u + v).sinCoeff k = u.sinCoeff k + v.sinCoeff k := rfl

/-- Cosine coefficients of `-u` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem neg_cosCoeff (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (-u).cosCoeff k = -u.cosCoeff k := rfl

/-- Sine coefficients of `-u` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem neg_sinCoeff (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (-u).sinCoeff k = -u.sinCoeff k := rfl

/-- Cosine coefficients of `u - v` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem sub_cosCoeff (u v : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (u - v).cosCoeff k = u.cosCoeff k - v.cosCoeff k := rfl

/-- Sine coefficients of `u - v` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem sub_sinCoeff (u v : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (u - v).sinCoeff k = u.sinCoeff k - v.sinCoeff k := rfl

/-- Cosine coefficients of `c • u` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem smul_cosCoeff (c : ℝ) (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (c • u).cosCoeff k = c * u.cosCoeff k := rfl

/-- Sine coefficients of `c • u` in `PeriodicFracSobolev d L s`. -/
@[simp] theorem smul_sinCoeff (c : ℝ) (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (c • u).sinCoeff k = c * u.sinCoeff k := rfl

instance instAddCommGroup : AddCommGroup (PeriodicFracSobolev d L s) :=
  Function.Injective.addCommGroup
    (fun u : PeriodicFracSobolev d L s ↦ (u.cosCoeff, u.sinCoeff))
    (fun _ _ h ↦ PeriodicFracSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ Prod.ext (funext fun k ↦ (nsmul_eq_mul n (u.cosCoeff k)).symm)
      (funext fun k ↦ (nsmul_eq_mul n (u.sinCoeff k)).symm))
    (fun u n ↦ Prod.ext (funext fun k ↦ (Int.cast_smul_eq_zsmul ℝ n (u.cosCoeff k)))
      (funext fun k ↦ (Int.cast_smul_eq_zsmul ℝ n (u.sinCoeff k))))

instance instModuleReal : Module ℝ (PeriodicFracSobolev d L s) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : PeriodicFracSobolev d L s ↦ (u.cosCoeff, u.sinCoeff), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ PeriodicFracSobolev.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    fun _ _ ↦ rfl

end BasicAccess

section HilbertInstances

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem memℓp_weightedCoeffs (u : PeriodicFracSobolev d L s) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
        modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (u.summable_weighted_sq.mul_left (L ^ d)).congr fun k ↦ ?_
  have hsq : ‖(WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
      modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ))‖ ^ 2 =
      L ^ d * ((1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      modeScale_sq hL.out.le]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear isometric embedding of `PeriodicFracSobolev d L s` into the real `ℓ²` sequence space of
weighted cosine/sine Fourier coefficient pairs. -/
def toSeq : PeriodicFracSobolev d L s →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (modeScale d L s k * u.cosCoeff k, modeScale d L s k * u.sinCoeff k),
    memℓp_weightedCoeffs u⟩
  map_add' u v := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * (u + v).cosCoeff k =
        modeScale d L s k * u.cosCoeff k + modeScale d L s k * v.cosCoeff k
      rw [add_cosCoeff, mul_add]
    · change modeScale d L s k * (u + v).sinCoeff k =
        modeScale d L s k * u.sinCoeff k + modeScale d L s k * v.sinCoeff k
      rw [add_sinCoeff, mul_add]
  map_smul' c u := by
    ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change modeScale d L s k * (c • u).cosCoeff k =
        c * (modeScale d L s k * u.cosCoeff k)
      rw [smul_cosCoeff]; ring
    · change modeScale d L s k * (c • u).sinCoeff k =
        c * (modeScale d L s k * u.sinCoeff k)
      rw [smul_sinCoeff]; ring

/-- Injectivity of `toSeq`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (L := L) (s := s)) := fun u v huv ↦ by
  apply PeriodicFracSobolev.ext <;> funext k <;>
    refine mul_left_cancel₀ (modeScale_pos hL.out s k).ne' ?_
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).1) huv
  · exact congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 ↦ (WithLp.ofLp (x k)).2) huv

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicFracSobolev d L s) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicFracSobolev d L s) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicFracSobolev d L s) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (L := L) (s := s))

/-- Real Fourier Parseval formula for the inner product on `PeriodicFracSobolev d L s`. -/
theorem hasSum_inner (u v : PeriodicFracSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k))
      ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_; symm
  change ⟪(WithLp.toLp 2 (modeScale d L s k * u.cosCoeff k,
      modeScale d L s k * u.sinCoeff k) : WithLp 2 (ℝ × ℝ)),
    (WithLp.toLp 2 (modeScale d L s k * v.cosCoeff k,
      modeScale d L s k * v.sinCoeff k) : WithLp 2 (ℝ × ℝ))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  calc modeScale d L s k * v.cosCoeff k * (modeScale d L s k * u.cosCoeff k) +
        modeScale d L s k * v.sinCoeff k * (modeScale d L s k * u.sinCoeff k)
      = modeScale d L s k ^ 2 *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by ring
    _ = L ^ d * (1 + periodicFreqSq L k) ^ s *
          (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) := by
        rw [modeScale_sq hL.out.le s k]

/-- Inner product on `PeriodicFracSobolev d L s` as an infinite series over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicFracSobolev d L s) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      L ^ d * (1 + periodicFreqSq L k) ^ s *
        (u.cosCoeff k * v.cosCoeff k + u.sinCoeff k * v.sinCoeff k) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Real Fourier Plancherel formula for `‖u‖²` on `PeriodicFracSobolev d L s`. -/
theorem hasSum_norm_sq (u : PeriodicFracSobolev d L s) :
    HasSum (fun k : Fin d → ℤ ↦
        L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, sq] using hasSum_inner u u

/-- Squared-norm series formula on `PeriodicFracSobolev d L s`. -/
theorem norm_sq_eq_tsum (u : PeriodicFracSobolev d L s) :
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
  let c : (Fin d → ℤ) → ℝ := fun k ↦ (modeScale d L s k)⁻¹ * (WithLp.ofLp (y k)).1
  let sCoeff : (Fin d → ℤ) → ℝ := fun k ↦ (modeScale d L s k)⁻¹ * (WithLp.ofLp (y k)).2
  have hL2 := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  have hcos_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).cosCoeff k) atTop (𝓝 (c k)) := by
    refine (((continuous_fst.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScale d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScale d L s k)⁻¹ * (modeScale d L s k * (u n).cosCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  have hsin_tend (k : Fin d → ℤ) : Tendsto (fun n ↦ (u n).sinCoeff k) atTop (𝓝 (sCoeff k)) := by
    refine (((continuous_snd.comp hL2).tendsto _).comp (hcoord k)).const_mul
      (modeScale d L s k)⁻¹ |>.congr fun n ↦ ?_
    change (modeScale d L s k)⁻¹ * (modeScale d L s k * (u n).sinCoeff k) = _
    rw [← mul_assoc, inv_mul_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  have hmem : MemPeriodicFracSobolev L s c sCoeff := by
    refine ⟨fun k ↦ tendsto_nhds_unique ((hcos_tend (-k)).congr fun n ↦ (u n).cosCoeff_neg k)
      (hcos_tend k), fun k ↦ tendsto_nhds_unique ((hsin_tend (-k)).congr fun n ↦
      (u n).sinCoeff_neg k) (hsin_tend k).neg, ?_⟩
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    have hpos : L ^ d ≠ 0 := (pow_pos hL.out d).ne'
    have hms_ne (k : Fin d → ℤ) : modeScale d L s k ≠ 0 := (modeScale_pos hL.out s k).ne'
    refine (hy_sum.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [c, sCoeff]; simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    have hms2 := modeScale_sq hL.out.le s k
    have hw : (1 + periodicFreqSq L k) ^ s ≠ 0 := (one_add_periodicFreqSq_rpow_pos L s k).ne'
    calc (L ^ d)⁻¹ * ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)
        = (1 + periodicFreqSq L k) ^ s * ((L ^ d * (1 + periodicFreqSq L k) ^ s)⁻¹ *
            ((WithLp.ofLp (y k)).1 ^ 2 + (WithLp.ofLp (y k)).2 ^ 2)) := by field_simp [hpos, hw]
      _ = (1 + periodicFreqSq L k) ^ s *
            (((modeScale d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).1 ^ 2 +
              ((modeScale d L s k)⁻¹) ^ 2 * (WithLp.ofLp (y k)).2 ^ 2) := by
          rw [← hms2]; field_simp [hms_ne k]
  refine ⟨⟨c, sCoeff, hmem⟩, ?_⟩
  ext k; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change modeScale d L s k * c k = (WithLp.ofLp (y k)).1
    dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]
  · change modeScale d L s k * sCoeff k = (WithLp.ofLp (y k)).2
    dsimp only [sCoeff]
    rw [← mul_assoc, mul_inv_cancel₀ (modeScale_pos hL.out s k).ne', one_mul]

/-- `PeriodicFracSobolev d L s` is a complete real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (PeriodicFracSobolev d L s) :=
  (completeSpace_iff_isComplete_range
    (AddMonoidHomClass.isometry_of_norm (toSeq (d := d) (L := L) (s := s))
      fun _ ↦ rfl).isUniformInducing).2 isClosed_range_toSeq.isComplete

private theorem abs_coeff_le_norm_div (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    |u.cosCoeff k| ≤ (modeScale d L s k)⁻¹ * ‖u‖ ∧
      |u.sinCoeff k| ≤ (modeScale d L s k)⁻¹ * ‖u‖ := by
  have hpos := modeScale_pos hL.out s k
  have hts := hasSum_norm_sq u
  have hle : modeScale d L s k ^ 2 * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [modeScale_sq hL.out.le]
    have h1 := hts.summable.le_tsum k fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d)
      (one_add_periodicFreqSq_rpow_pos L s j).le) (by positivity)
    rwa [hts.tsum_eq] at h1
  have hstep : ∀ x : ℝ, x ^ 2 ≤ u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2 →
      |x| ≤ (modeScale d L s k)⁻¹ * ‖u‖ := fun x hx ↦ by
    have hsq' : (modeScale d L s k * |x|) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, sq_abs]; exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hle
    exact (le_inv_mul_iff₀ hpos).2 (by nlinarith [norm_nonneg u, mul_nonneg hpos.le (abs_nonneg x)])
  exact ⟨hstep _ (le_add_of_nonneg_right (sq_nonneg _)),
    hstep _ (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The `k`-th cosine Fourier coefficient as a continuous linear functional. -/
def cosCoeffCLM (k : Fin d → ℤ) : PeriodicFracSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.cosCoeff k, fun u v ↦ add_cosCoeff u v k⟩, fun c u ↦ smul_cosCoeff c u k⟩
    (modeScale d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).1

/-- The `k`-th sine Fourier coefficient as a continuous linear functional. -/
def sinCoeffCLM (k : Fin d → ℤ) : PeriodicFracSobolev d L s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ u.sinCoeff k, fun u v ↦ add_sinCoeff u v k⟩, fun c u ↦ smul_sinCoeff c u k⟩
    (modeScale d L s k)⁻¹ fun u ↦ by rw [Real.norm_eq_abs]; exact (abs_coeff_le_norm_div u k).2

/-- Evaluation of `cosCoeffCLM`. -/
@[simp] theorem cosCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicFracSobolev d L s) :
    cosCoeffCLM k u = u.cosCoeff k := by rfl

/-- Evaluation of `sinCoeffCLM`. -/
@[simp] theorem sinCoeffCLM_apply (k : Fin d → ℤ) (u : PeriodicFracSobolev d L s) :
    sinCoeffCLM k u = u.sinCoeff k := by rfl

/-- Continuous linear inclusion `PeriodicFracSobolev d L s₂ →L[ℝ] PeriodicFracSobolev d L s₁`
for `s₁ ≤ s₂`, preserving Fourier coefficients and contracting norm. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicFracSobolev d L s₂ →L[ℝ] PeriodicFracSobolev d L s₁ :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩,
      fun _ _ ↦ PeriodicFracSobolev.ext rfl rfl⟩, fun _ _ ↦ PeriodicFracSobolev.ext rfl rfl⟩
    1 fun u ↦ by
      rw [one_mul]
      let u' : PeriodicFracSobolev d L s₁ := ⟨u.cosCoeff, u.sinCoeff, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
          (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
        (by positivity)) (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖; nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves `cosCoeff`. -/
@[simp] theorem toLower_cosCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicFracSobolev d L s₂)
    (k : Fin d → ℤ) : (toLower h u).cosCoeff k = u.cosCoeff k := by rfl

/-- `toLower` preserves `sinCoeff`. -/
@[simp] theorem toLower_sinCoeff {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicFracSobolev d L s₂)
    (k : Fin d → ℤ) : (toLower h u).sinCoeff k = u.sinCoeff k := by rfl

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) (L := L) h) := fun _ _ huv ↦
  PeriodicFracSobolev.ext
    (funext fun k ↦ by simpa only [toLower_cosCoeff] using congrArg (fun w ↦ w.cosCoeff k) huv)
    (funext fun k ↦ by simpa only [toLower_sinCoeff] using congrArg (fun w ↦ w.sinCoeff k) huv)

/-- `toLower` is contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicFracSobolev d L s₂) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ by
    simpa only [toLower_cosCoeff, toLower_sinCoeff] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_one_add_periodicFreqSq L k) h) (pow_nonneg hL.out.le d))
      (add_nonneg (sq_nonneg (u.cosCoeff k)) (sq_nonneg (u.sinCoeff k))))
    (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- `toLower` at `le_rfl` is the identity. -/
@[simp] theorem toLower_refl (u : PeriodicFracSobolev d L s) : toLower le_rfl u = u := by
  ext k <;> rfl

/-- Composition of `toLower` inclusions is transitive. -/
@[simp] theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : PeriodicFracSobolev d L s₃) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by ext k <;> rfl

end HilbertInstances

end PeriodicFracSobolev

end FracSobolevSpace

/-! ### 2. Isometric Riesz Duality Mapping and Bilinear Duality Pairing -/

section RieszDuality

namespace PeriodicFracSobolev

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

private theorem rpow_neg_mul_sq_rpow {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s) ^ 2 =
      (1 + periodicFreqSq L k) ^ s := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [sq, ← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]

private theorem rpow_self_mul_rpow_neg {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ (-s) = 1 := by
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]

private def scaleRpowMap (t s₁ s₂ : ℝ)
    (h : ∀ k : Fin d → ℤ,
      (1 + periodicFreqSq L k) ^ s₂ * ((1 + periodicFreqSq L k) ^ t) ^ 2 =
        (1 + periodicFreqSq L k) ^ s₁) :
    PeriodicFracSobolev d L s₁ →ₗ[ℝ] PeriodicFracSobolev d L s₂ where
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
  map_add' u v := PeriodicFracSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).cosCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.cosCoeff k + (1 + periodicFreqSq L k) ^ t * v.cosCoeff k
      rw [add_cosCoeff, mul_add])
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (u + v).sinCoeff k =
        (1 + periodicFreqSq L k) ^ t * u.sinCoeff k + (1 + periodicFreqSq L k) ^ t * v.sinCoeff k
      rw [add_sinCoeff, mul_add])
  map_smul' r u := PeriodicFracSobolev.ext
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).cosCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.cosCoeff k)
      rw [smul_cosCoeff]; ring)
    (funext fun k ↦ by
      change (1 + periodicFreqSq L k) ^ t * (r • u).sinCoeff k =
        r * ((1 + periodicFreqSq L k) ^ t * u.sinCoeff k)
      rw [smul_sinCoeff]; ring)

/-- **Riesz isometric duality isomorphism** identifying `PeriodicFracSobolev d L s`
($H^s_{\mathrm{per}}$) with `PeriodicFracSobolev d L (-s)` ($H^{-s}_{\mathrm{per}}$) by
multiplying Fourier coefficients by `(1 + periodicFreqSq L k) ^ s` (for `s = -1`, this maps
$H^{-1}_{\mathrm{per}} \simeq H^1_{\mathrm{per}}$ via `(1 + periodicFreqSq L k)⁻¹`). -/
def rieszIso : PeriodicFracSobolev d L s ≃ₗᵢ[ℝ] PeriodicFracSobolev d L (-s) :=
  let fwd := scaleRpowMap s s (-s) (rpow_neg_mul_sq_rpow L s)
  let inv := scaleRpowMap (-s) (-s) s fun k ↦ by
    simpa only [neg_neg] using rpow_neg_mul_sq_rpow L (-s) k
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv
      (LinearMap.ext fun v ↦ PeriodicFracSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k) =
            v.cosCoeff k
          rw [← mul_assoc, rpow_self_mul_rpow_neg, one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ s * ((1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k) =
            v.sinCoeff k
          rw [← mul_assoc, rpow_self_mul_rpow_neg, one_mul]))
      (LinearMap.ext fun u ↦ PeriodicFracSobolev.ext
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s * u.cosCoeff k) =
            u.cosCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ (-s)), rpow_self_mul_rpow_neg,
            one_mul])
        (funext fun k ↦ by
          change (1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s * u.sinCoeff k) =
            u.sinCoeff k
          rw [← mul_assoc, mul_comm ((1 + periodicFreqSq L k) ^ (-s)), rpow_self_mul_rpow_neg,
            one_mul]))
    norm_map' := fun u ↦ by
      change ‖fwd u‖ = ‖u‖
      have hsq : ‖fwd u‖ ^ 2 = ‖u‖ ^ 2 := by
        refine (hasSum_norm_sq (fwd u)).unique ((hasSum_norm_sq u).congr_fun fun k ↦ ?_)
        change L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
            (((1 + periodicFreqSq L k) ^ s * u.cosCoeff k) ^ 2 +
              ((1 + periodicFreqSq L k) ^ s * u.sinCoeff k) ^ 2) = _
        calc L ^ d * (1 + periodicFreqSq L k) ^ (-s) *
              (((1 + periodicFreqSq L k) ^ s * u.cosCoeff k) ^ 2 +
                ((1 + periodicFreqSq L k) ^ s * u.sinCoeff k) ^ 2)
            = L ^ d * ((1 + periodicFreqSq L k) ^ (-s) * ((1 + periodicFreqSq L k) ^ s) ^ 2) *
                (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by ring
          _ = L ^ d * (1 + periodicFreqSq L k) ^ s * (u.cosCoeff k ^ 2 + u.sinCoeff k ^ 2) := by
              rw [rpow_neg_mul_sq_rpow]
      nlinarith [norm_nonneg (fwd u), norm_nonneg u] }

/-- Cosine coefficients of `rieszIso u`. -/
@[simp] theorem rieszIso_cosCoeff (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (rieszIso u).cosCoeff k = (1 + periodicFreqSq L k) ^ s * u.cosCoeff k := by rfl

/-- Sine coefficients of `rieszIso u`. -/
@[simp] theorem rieszIso_sinCoeff (u : PeriodicFracSobolev d L s) (k : Fin d → ℤ) :
    (rieszIso u).sinCoeff k = (1 + periodicFreqSq L k) ^ s * u.sinCoeff k := by rfl

/-- Cosine coefficients of `rieszIso.symm v`. -/
@[simp] theorem rieszIso_symm_cosCoeff (v : PeriodicFracSobolev d L (-s)) (k : Fin d → ℤ) :
    (rieszIso.symm v).cosCoeff k = (1 + periodicFreqSq L k) ^ (-s) * v.cosCoeff k := by rfl

/-- Sine coefficients of `rieszIso.symm v`. -/
@[simp] theorem rieszIso_symm_sinCoeff (v : PeriodicFracSobolev d L (-s)) (k : Fin d → ℤ) :
    (rieszIso.symm v).sinCoeff k = (1 + periodicFreqSq L k) ^ (-s) * v.sinCoeff k := by rfl

/-- **Bilinear duality pairing** between `φ : PeriodicFracSobolev d L s` ($H^s_{\mathrm{per}}$)
and `u : PeriodicFracSobolev d L (-s)` ($H^{-s}_{\mathrm{per}}$), defined by
`dualPairing φ u = ⟪φ, rieszIso.symm u⟫_ℝ`. -/
def dualPairing : PeriodicFracSobolev d L s →ₗ[ℝ] PeriodicFracSobolev d L (-s) →ₗ[ℝ] ℝ where
  toFun φ :=
    { toFun := fun u ↦ ⟪φ, rieszIso.symm u⟫_ℝ
      map_add' := fun u v ↦ by rw [map_add, inner_add_right]
      map_smul' := fun c u ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' φ ψ := LinearMap.ext fun u ↦ by
    change ⟪φ + ψ, rieszIso.symm u⟫_ℝ = ⟪φ, rieszIso.symm u⟫_ℝ + ⟪ψ, rieszIso.symm u⟫_ℝ
    rw [inner_add_left]
  map_smul' c φ := LinearMap.ext fun u ↦ by
    change ⟪c • φ, rieszIso.symm u⟫_ℝ = c * ⟪φ, rieszIso.symm u⟫_ℝ
    rw [inner_smul_left, conj_trivial]

/-- Evaluation formula for `dualPairing`. -/
theorem dualPairing_apply (φ : PeriodicFracSobolev d L s) (u : PeriodicFracSobolev d L (-s)) :
    dualPairing φ u = ⟪φ, rieszIso.symm u⟫_ℝ := by rfl

/-- Unconditional Fourier series expansion of `dualPairing φ u`. -/
theorem hasSum_dualPairing (φ : PeriodicFracSobolev d L s) (u : PeriodicFracSobolev d L (-s)) :
    HasSum (fun k : Fin d → ℤ ↦ L ^ d * (φ.cosCoeff k * u.cosCoeff k + φ.sinCoeff k * u.sinCoeff k))
      (dualPairing φ u) := by
  refine (hasSum_inner φ (rieszIso.symm u)).congr_fun fun k ↦ ?_
  rw [rieszIso_symm_cosCoeff, rieszIso_symm_sinCoeff]; symm
  calc L ^ d * (1 + periodicFreqSq L k) ^ s *
        (φ.cosCoeff k * ((1 + periodicFreqSq L k) ^ (-s) * u.cosCoeff k) +
          φ.sinCoeff k * ((1 + periodicFreqSq L k) ^ (-s) * u.sinCoeff k))
      = L ^ d * ((1 + periodicFreqSq L k) ^ s * (1 + periodicFreqSq L k) ^ (-s)) *
          (φ.cosCoeff k * u.cosCoeff k + φ.sinCoeff k * u.sinCoeff k) := by ring
    _ = L ^ d * (φ.cosCoeff k * u.cosCoeff k + φ.sinCoeff k * u.sinCoeff k) := by
        rw [rpow_self_mul_rpow_neg, mul_one]

/-- Infinite series formula for `dualPairing φ u`. -/
theorem dualPairing_eq_tsum (φ : PeriodicFracSobolev d L s) (u : PeriodicFracSobolev d L (-s)) :
    dualPairing φ u =
      ∑' k : Fin d → ℤ, L ^ d * (φ.cosCoeff k * u.cosCoeff k + φ.sinCoeff k * u.sinCoeff k) :=
  (hasSum_dualPairing φ u).tsum_eq.symm

/-- Pairing `v : PeriodicFracSobolev d L s` with `rieszIso u` recovers the $H^s$ inner product
`⟪u, v⟫_ℝ`. -/
theorem dualPairing_rieszIso_right (v u : PeriodicFracSobolev d L s) :
    dualPairing v (rieszIso u) = ⟪u, v⟫_ℝ := by
  rw [dualPairing_apply, rieszIso.symm_apply_apply, real_inner_comm]

/-- Pairing `rieszIso u` with `rieszIso (rieszIso v)` recovers the $H^s$ inner product
`⟪u, v⟫_ℝ`. -/
theorem dualPairing_rieszIso_left (u v : PeriodicFracSobolev d L s) :
    dualPairing (rieszIso u) (rieszIso (rieszIso v)) = ⟪u, v⟫_ℝ := by
  rw [dualPairing_apply, rieszIso.symm_apply_apply, rieszIso.inner_map_map]

/-- Diagonal Riesz duality identity: `dualPairing u (rieszIso u) = ‖u‖ ^ 2`. -/
theorem dualPairing_rieszIso_self (u : PeriodicFracSobolev d L s) :
    dualPairing u (rieszIso u) = ‖u‖ ^ 2 := by
  rw [dualPairing_rieszIso_right, real_inner_self_eq_norm_sq]

/-- Pairing `rieszIso.symm u` with `v : PeriodicFracSobolev d L (-s)` recovers the $H^{-s}$ inner
product `⟪u, v⟫_ℝ`. -/
theorem dualPairing_rieszIso_symm_left (u v : PeriodicFracSobolev d L (-s)) :
    dualPairing (rieszIso.symm u) v = ⟪u, v⟫_ℝ := by
  rw [dualPairing_apply, rieszIso.symm.inner_map_map]

/-- Diagonal inverse Riesz duality identity: `dualPairing (rieszIso.symm u) u = ‖u‖ ^ 2`. -/
theorem dualPairing_rieszIso_symm_self (u : PeriodicFracSobolev d L (-s)) :
    dualPairing (rieszIso.symm u) u = ‖u‖ ^ 2 := by
  rw [dualPairing_rieszIso_symm_left, real_inner_self_eq_norm_sq]

/-- Cauchy–Schwarz inequality for `dualPairing`: `|dualPairing φ u| ≤ ‖φ‖ * ‖u‖`. -/
theorem abs_dualPairing_le (φ : PeriodicFracSobolev d L s) (u : PeriodicFracSobolev d L (-s)) :
    |dualPairing φ u| ≤ ‖φ‖ * ‖u‖ := by
  rw [dualPairing_apply, ← Real.norm_eq_abs]
  exact (abs_real_inner_le_norm φ (rieszIso.symm u)).trans_eq
    (by rw [rieszIso.symm.norm_map])

end PeriodicFracSobolev

end RieszDuality

/-! ### 3. Zero-Mean Subspace Bridge to `PeriodicNegSobolev` -/

section ZeroMeanBridge

namespace PeriodicNegSobolev

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {s : ℝ}

/-- Isometric linear embedding of the zero-mean periodic Sobolev space
`PeriodicNegSobolev d L s` ($\dot{H}^{-s}_{\mathrm{per}}$) into the full-mean space
`PeriodicFracSobolev d L (-s)` ($H^{-s}_{\mathrm{per}}$). -/
def toPeriodicFracSobolev : PeriodicNegSobolev d L s →ₗᵢ[ℝ] PeriodicFracSobolev d L (-s) where
  toFun u := ⟨u.cosCoeff, u.sinCoeff, ⟨u.cosCoeff_neg, u.sinCoeff_neg, u.summable_weighted_sq⟩⟩
  map_add' _ _ := PeriodicFracSobolev.ext rfl rfl
  map_smul' _ _ := PeriodicFracSobolev.ext rfl rfl
  norm_map' u := by
    let u' : PeriodicFracSobolev d L (-s) :=
      ⟨u.cosCoeff, u.sinCoeff, ⟨u.cosCoeff_neg, u.sinCoeff_neg, u.summable_weighted_sq⟩⟩
    change ‖u'‖ = ‖u‖
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 :=
      (PeriodicFracSobolev.hasSum_norm_sq u').unique (hasSum_norm_sq u)
    nlinarith [norm_nonneg u', norm_nonneg u]

/-- Cosine coefficients of `toPeriodicFracSobolev u`. -/
@[simp] theorem toPeriodicFracSobolev_cosCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (toPeriodicFracSobolev u).cosCoeff k = u.cosCoeff k := by rfl

/-- Sine coefficients of `toPeriodicFracSobolev u`. -/
@[simp] theorem toPeriodicFracSobolev_sinCoeff (u : PeriodicNegSobolev d L s) (k : Fin d → ℤ) :
    (toPeriodicFracSobolev u).sinCoeff k = u.sinCoeff k := by rfl

/-- The range of `toPeriodicFracSobolev` is the zero-mean hyperplane `{u | u.cosCoeff 0 = 0}`. -/
theorem range_toPeriodicFracSobolev :
    Set.range (toPeriodicFracSobolev (d := d) (L := L) (s := s)) =
      {u : PeriodicFracSobolev d L (-s) | u.cosCoeff 0 = 0} := by
  ext u; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨v, rfl⟩; exact v.cosCoeff_zero
  · intro hu0
    exact ⟨⟨u.cosCoeff, u.sinCoeff,
        (memPeriodicNegSobolev_iff L s u.cosCoeff u.sinCoeff).2
          ⟨u.cosCoeff_neg, u.sinCoeff_neg, hu0, u.summable_weighted_sq⟩⟩,
      PeriodicFracSobolev.ext rfl rfl⟩

/-- `toPeriodicFracSobolev` commutes with the Riesz isomorphisms `rieszNegToPos` and
`PeriodicFracSobolev.rieszIso`. -/
theorem toPeriodicFracSobolev_rieszNegToPos (u : PeriodicNegSobolev d L s) :
    toPeriodicFracSobolev (rieszNegToPos u) =
      PeriodicFracSobolev.rieszIso (toPeriodicFracSobolev u) := by
  ext k <;> simp

/-- Compatibility between `PeriodicFracSobolev.dualPairing` and `PeriodicNegSobolev.dualPairing`
under `toPeriodicFracSobolev`. -/
theorem dualPairing_toPeriodicFracSobolev (u : PeriodicNegSobolev d L s)
    (v : PeriodicNegSobolev d L (-s)) :
    PeriodicFracSobolev.dualPairing (toPeriodicFracSobolev u) (toPeriodicFracSobolev v) =
      dualPairing u v :=
  (PeriodicFracSobolev.hasSum_dualPairing (toPeriodicFracSobolev u)
    (toPeriodicFracSobolev v)).unique ((hasSum_dualPairing u v).congr_fun fun k ↦ by
      simp only [toPeriodicFracSobolev_cosCoeff, toPeriodicFracSobolev_sinCoeff])

end PeriodicNegSobolev

/-- Constant unit mode $1 \in H^s_{\mathrm{per}}([0, L]^d)$ (`cosCoeff 0 = 1`, all other
coefficients `0`), witnessing that `PeriodicFracSobolev d L s` contains nonzero mean modes for
all `d : ℕ`, `L : ℝ`, and `s : ℝ`. -/
def PeriodicFracSobolev.constOne (d : ℕ) (L s : ℝ) : PeriodicFracSobolev d L s where
  cosCoeff k := if k = 0 then 1 else 0
  sinCoeff := 0
  mem := by
    refine ⟨fun k ↦ by by_cases hk : k = 0 <;> simp [hk], fun _ ↦ neg_zero.symm, ?_⟩
    exact (hasSum_single (0 : Fin d → ℤ)
      (f := fun k : Fin d → ℤ ↦
        (1 + periodicFreqSq L k) ^ s * ((if k = 0 then (1 : ℝ) else 0) ^ 2 + (0 : ℝ) ^ 2))
      fun k hk ↦ by simp [hk]).summable

/-- Squared norm of `PeriodicFracSobolev.constOne d L s` equals `L ^ d` when `0 < L`. -/
theorem PeriodicFracSobolev.norm_constOne_sq {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (s : ℝ) :
    ‖PeriodicFracSobolev.constOne d L s‖ ^ 2 = L ^ d := by
  refine (PeriodicFracSobolev.hasSum_norm_sq (PeriodicFracSobolev.constOne d L s)).unique ?_
  have h0 : L ^ d * (1 + periodicFreqSq L (0 : Fin d → ℤ)) ^ s *
      ((PeriodicFracSobolev.constOne d L s).cosCoeff 0 ^ 2 +
        (PeriodicFracSobolev.constOne d L s).sinCoeff 0 ^ 2) = L ^ d := by
    simp [PeriodicFracSobolev.constOne, periodicFreqSq_zero]
  have h1 := hasSum_single (0 : Fin d → ℤ)
    (f := fun k : Fin d → ℤ ↦ L ^ d * (1 + periodicFreqSq L k) ^ s *
      ((PeriodicFracSobolev.constOne d L s).cosCoeff k ^ 2 +
        (PeriodicFracSobolev.constOne d L s).sinCoeff k ^ 2))
    fun k hk ↦ by simp [PeriodicFracSobolev.constOne, hk]
  rwa [h0] at h1

end ZeroMeanBridge

/-! ### 4. 3D Yukawa Kernel and Plane-Wave Fourier Multiplier Identity -/

section Yukawa3D

/-- **Explicit 3D Yukawa potential kernel** for screening parameter `λ = 1`:
`G_1(r) = e^{-‖r‖} / (4 π ‖r‖)` for `r ≠ 0` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem yukawaKernel3D_formula {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    CoulombEigenfunction.yukawaKernel 1 r = Real.exp (-‖r‖) / (4 * Real.pi * ‖r‖) := by
  simpa using CoulombEigenfunction.yukawaKernel_three zero_lt_one hr

/-- **Unit mass of the 3D Yukawa kernel**: `∫ r : EuclideanSpace ℝ (Fin 3), G_1(r) = 1`. -/
theorem integral_yukawaKernel3D :
    ∫ r : EuclideanSpace ℝ (Fin 3), CoulombEigenfunction.yukawaKernel 1 r = 1 := by
  simpa using CoulombEigenfunction.integral_yukawaKernel (E := EuclideanSpace ℝ (Fin 3)) zero_lt_one

private lemma integral_exp_neg_one_add_norm_sq_Ioi {E : Type*} [NormedAddCommGroup E] (G : E) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(1 + ‖G‖ ^ 2) * t) = (1 + ‖G‖ ^ 2)⁻¹ := by
  set c : ℝ := 1 + ‖G‖ ^ 2
  have hc : 0 < c := by positivity
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-c)).exp.const_mul c⁻¹).neg.congr_deriv ?_
    simp only [id_eq]; field_simp [hc.ne']
  have hinf : Tendsto (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) hinf

private lemma heatKernel_conv_planeWave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht : 0 < t) (G r : E) :
    (TauCeti.heatKernel t ⋆ fun y : E ↦ Complex.exp (Complex.I * ↑⟪G, y⟫_ℝ)) r =
      (Real.exp (-t * ‖G‖ ^ 2) : ℂ) * Complex.exp (Complex.I * ↑⟪G, r⟫_ℝ) := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2πC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2π
  rw [convolution_def]
  have hint : (∫ z : E, (ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel t z))
        (Complex.exp (Complex.I * ↑⟪G, r - z⟫_ℝ))) =
      (∫ z : E, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪z, (2 * Real.pi)⁻¹ • G⟫_ℝ) *
        (TauCeti.heatKernel t z : ℂ)) * Complex.exp (Complex.I * ↑⟪G, r⟫_ℝ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.lsmul_apply, Complex.real_smul, inner_sub_right,
      real_inner_smul_right]
    have hexp : Complex.exp (Complex.I * ↑(⟪G, r⟫_ℝ - ⟪G, z⟫_ℝ)) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑((2 * Real.pi)⁻¹ * ⟪z, G⟫_ℝ)) *
          Complex.exp (Complex.I * ↑⟪G, r⟫_ℝ) := by
      rw [← Complex.exp_add, real_inner_comm z G]
      congr 1
      push_cast
      field_simp [h2πC]
      ring
    rw [hexp]
    ring
  rw [hint]
  have hf : (∫ z : E, Complex.exp (-2 * ↑Real.pi * Complex.I * ↑⟪z, (2 * Real.pi)⁻¹ • G⟫_ℝ) *
        (TauCeti.heatKernel t z : ℂ)) =
      𝓕 (fun z : E ↦ (TauCeti.heatKernel t z : ℂ)) ((2 * Real.pi)⁻¹ • G) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 1
    push_cast
    ring_nf
  rw [hf, TauCeti.fourier_heatKernel ht ((2 * Real.pi)⁻¹ • G)]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  field_simp [h2π]
  ring_nf

/-- **3D Yukawa plane-wave Fourier multiplier identity**: for any wavevector
`G : EuclideanSpace ℝ (Fin 3)` and position `r : EuclideanSpace ℝ (Fin 3)`,
`(G_1 ⋆ e^{i ⟪G, ·⟫})(r) = (1 + ‖G‖²)⁻¹ e^{i ⟪G, r⟫}`. -/
theorem yukawaConv3D_planeWave (G r : EuclideanSpace ℝ (Fin 3)) :
    CoulombEigenfunction.yukawaConv 1
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (Complex.I * ↑⟪G, y⟫_ℝ)) r =
      ((1 + ‖G‖ ^ 2)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑⟪G, r⟫_ℝ) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ Complex.exp (Complex.I * ↑⟪G, y⟫_ℝ)
  have hg_meas : AEStronglyMeasurable g volume :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable
  have hg_bdd : ∀ᵐ y : EuclideanSpace ℝ (Fin 3), ‖g y‖ ≤ 1 := .of_forall fun y ↦ by
    simp [g, Complex.norm_exp]
  rw [CoulombEigenfunction.yukawaConv_eq_integral_heatKernel_convolution
    zero_lt_one hg_meas hg_bdd r]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-1 ^ 2 * t) • (TauCeti.heatKernel t ⋆ g) r) =
      (∫ t in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-(1 + ‖G‖ ^ 2) * t))) *
        Complex.exp (Complex.I * ↑⟪G, r⟫_ℝ) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [heatKernel_conv_planeWave ht G r, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    simp only [Complex.ofRealCLM_apply]
    congr 3
    ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 + ‖G‖ ^ 2) * t)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0
  rw [hcongr, Complex.ofRealCLM.integral_comp_comm hint_exp, Complex.ofRealCLM_apply,
    integral_exp_neg_one_add_norm_sq_Ioi G]
  push_cast
  rfl

end Yukawa3D

end UnitAddTorus
