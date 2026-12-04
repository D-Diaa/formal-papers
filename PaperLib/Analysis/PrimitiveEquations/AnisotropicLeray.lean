module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicPE

/-!
# 3D $\varepsilon$-Anisotropic Leray Projection, Pressure, and $H^1$/Commutator Estimates

This module defines the $\varepsilon$-weighted 3D Leray projection, anisotropic pressure recovery,
3D vertical Coriolis coupling, and anisotropic Navier–Stokes spectral vector field on `Mode3`, and
proves their exact algebraic, symmetry, orthogonality, contraction, pressure, baroclinic, and
$H^1$/commutator Fourier convolution estimates needed for local well-posedness, parabolic
smoothing, and the $\varepsilon$-independent Li–Titi hydrostatic difference energy inequality.

## Main declarations

* `TauCeti.PDE.epsCompWeight`, `TauCeti.PDE.epsInvCompWeight`, `TauCeti.PDE.anisoLapDenom`:
  $\varepsilon$-rescaled component weights $(1, 1, \varepsilon^2)$, their inverses, and the
  anisotropic elliptic symbol $\xi_0^2 + \xi_1^2 + \varepsilon^{-2} \xi_2^2$.
* `TauCeti.PDE.anisoPressureCoeff`, `TauCeti.PDE.leray3DEps`: 3D $\varepsilon$-weighted pressure
  and Leray projector enforcing $\xi \cdot \mathbf{v} = 0$, with exact $\varepsilon$-orthogonality,
  $\varepsilon$-norm contraction, Hermitian/parity preservation, and pressure bounds.
* `TauCeti.PDE.coriolis3DCoeff`, `TauCeti.PDE.anisoHoriz`, `TauCeti.PDE.anisoRawTerm`,
  `TauCeti.PDE.anisoModalRHS`, `TauCeti.PDE.anisoPressureMode`: spectral anisotropic Navier–Stokes
  operators on `Fin 3 → Mode3 → ℂ`.
* `TauCeti.PDE.eq_baroclinicCoeff_of_div3D_odd`,
  `TauCeti.PDE.convect3DCoeff_zero_eq_zero_of_div3D`: automatic baroclinic vertical velocity
  identity and zero-mean preservation for 3D divergence-free parity-symmetric fields.
* `TauCeti.PDE.fourierConv_h1_bound_h1_h2`, `TauCeti.PDE.fourierConv_h1_bound_l2_h3`,
  `TauCeti.PDE.convect3DCoeff_h1_bound_h1_h2`, `TauCeti.PDE.convect3DCoeff_h1_bound_l2_h3`,
  `TauCeti.PDE.convect3DCoeff_w2_inner_sq_le`, `TauCeti.PDE.convect3DCoeff_w3_inner_sq_le`,
  `TauCeti.PDE.convect3DCoeff_w1_comm_sq_le`: sharp spectral $H^1$ convolution and commutator
  estimates used for local well-posedness, $s E_3^\varepsilon$ smoothing, and the Li–Titi
  $H^2$ difference estimate.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

section AnisotropicLerayOps

/-- Component weight $(1, 1, \varepsilon^2)$ for the $\varepsilon$-rescaled 3D velocity energy. -/
def epsCompWeight (ε : ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then ε ^ 2 else 1

/-- Inverse component weight $(1, 1, \varepsilon^{-2})$ appearing in the vertical pressure
gradient of the $\varepsilon$-rescaled 3D Navier–Stokes system. -/
def epsInvCompWeight (ε : ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then (ε ^ 2)⁻¹ else 1

@[simp] theorem epsCompWeight_zero (ε : ℝ) : epsCompWeight ε 0 = 1 := rfl
@[simp] theorem epsCompWeight_one (ε : ℝ) : epsCompWeight ε 1 = 1 := rfl
@[simp] theorem epsCompWeight_two (ε : ℝ) : epsCompWeight ε 2 = ε ^ 2 := rfl

@[simp] theorem epsInvCompWeight_zero (ε : ℝ) : epsInvCompWeight ε 0 = 1 := rfl
@[simp] theorem epsInvCompWeight_one (ε : ℝ) : epsInvCompWeight ε 1 = 1 := rfl
@[simp] theorem epsInvCompWeight_two (ε : ℝ) : epsInvCompWeight ε 2 = (ε ^ 2)⁻¹ := rfl

theorem epsCompWeight_nonneg (ε : ℝ) (i : Fin 3) : 0 ≤ epsCompWeight ε i := by
  fin_cases i <;> simp [sq_nonneg]
theorem epsCompWeight_pos {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : 0 < epsCompWeight ε i := by
  fin_cases i <;> simp [sq_pos_of_pos hε]
theorem epsCompWeight_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin 3) :
    epsCompWeight ε i ≤ 1 := by
  fin_cases i <;> simp [sq_le_one_iff_abs_le_one, abs_of_nonneg hε0, hε1]
theorem epsInvCompWeight_nonneg (ε : ℝ) (i : Fin 3) : 0 ≤ epsInvCompWeight ε i := by
  fin_cases i <;> simp [inv_nonneg, sq_nonneg]
theorem epsInvCompWeight_pos {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : 0 < epsInvCompWeight ε i := by
  fin_cases i <;> simp [inv_pos, sq_pos_of_pos hε]
theorem epsCompWeight_mul_inv {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) :
    epsCompWeight ε i * epsInvCompWeight ε i = 1 := by
  fin_cases i <;> simp [mul_inv_cancel₀ (pow_ne_zero 2 hε)]
theorem epsInvCompWeight_mul {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) :
    epsInvCompWeight ε i * epsCompWeight ε i = 1 := by
  rw [mul_comm, epsCompWeight_mul_inv hε]

/-- Elliptic symbol $\xi_0^2 + \xi_1^2 + \varepsilon^{-2} \xi_2^2$ of the $\varepsilon$-rescaled
pressure Poisson operator. -/
def anisoLapDenom (L₁ L₂ h ε : ℝ) (k : Mode3) : ℝ :=
  modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 + (ε ^ 2)⁻¹ * modeFreq L₁ L₂ h k 2 ^ 2

theorem anisoLapDenom_def (L₁ L₂ h ε : ℝ) (k : Mode3) :
    anisoLapDenom L₁ L₂ h ε k =
      modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 +
        (ε ^ 2)⁻¹ * modeFreq L₁ L₂ h k 2 ^ 2 := rfl
@[simp] theorem anisoLapDenom_zero (L₁ L₂ h ε : ℝ) : anisoLapDenom L₁ L₂ h ε 0 = 0 := by
  rw [anisoLapDenom_def]; simp [modeFreq_def]
theorem anisoLapDenom_nonneg (L₁ L₂ h ε : ℝ) (k : Mode3) : 0 ≤ anisoLapDenom L₁ L₂ h ε k := by
  rw [anisoLapDenom_def]; positivity

theorem anisoLapDenom_neg (L₁ L₂ h ε : ℝ) (k : Mode3) :
    anisoLapDenom L₁ L₂ h ε (-k) = anisoLapDenom L₁ L₂ h ε k := by
  simp only [anisoLapDenom_def, modeFreq_neg, neg_sq]

theorem anisoLapDenom_vertReflect (L₁ L₂ h ε : ℝ) (k : Mode3) :
    anisoLapDenom L₁ L₂ h ε (modeVertReflect k) = anisoLapDenom L₁ L₂ h ε k := by
  simp only [anisoLapDenom_def, modeFreq_vertReflect_zero, modeFreq_vertReflect_one,
    modeFreq_vertReflect_two, neg_sq]

theorem modeFreqSq_le_anisoLapDenom {L₁ L₂ h ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : Mode3) :
    modeFreqSq L₁ L₂ h k ≤ anisoLapDenom L₁ L₂ h ε k := by
  rw [modeFreqSq_def, Fin.sum_univ_three, anisoLapDenom_def]
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  have hinv : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hε0)).mpr hsq
  nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 2)]

theorem anisoLapDenom_pos {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) {k : Mode3} (hk : k ≠ 0) : 0 < anisoLapDenom L₁ L₂ h ε k := by
  rw [anisoLapDenom_def]
  have hmf : 0 < modeFreqSq L₁ L₂ h k :=
    (poincareFreqSq_pos hL₁ hL₂ hh).trans_le (poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk)
  rw [modeFreqSq_def, Fin.sum_univ_three] at hmf
  have hinv_pos : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  by_cases h2 : modeFreq L₁ L₂ h k 2 = 0
  · rw [h2] at hmf ⊢; nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0),
      sq_nonneg (modeFreq L₁ L₂ h k 1)]
  · have h2pos : 0 < modeFreq L₁ L₂ h k 2 ^ 2 := sq_pos_of_ne_zero h2
    have hmul : 0 < (ε ^ 2)⁻¹ * modeFreq L₁ L₂ h k 2 ^ 2 := mul_pos hinv_pos h2pos
    nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)]

theorem anisoLapDenom_eq_zero_iff {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) (k : Mode3) : anisoLapDenom L₁ L₂ h ε k = 0 ↔ k = 0 := by
  constructor
  · intro h0; by_contra hk
    exact (anisoLapDenom_pos hL₁ hL₂ hh hε hk).ne' h0
  · rintro rfl; exact anisoLapDenom_zero L₁ L₂ h ε

/-- Physical pressure Fourier coefficient
$p_k = -\frac{i}{\xi_0^2 + \xi_1^2 + \varepsilon^{-2}\xi_2^2}
(\xi_0 v_0 + \xi_1 v_1 + \xi_2 v_2)$ enforcing 3D incompressibility of
`v - epsInvCompWeight ε · i ξ p_k`. -/
def anisoPressureCoeff (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) : ℂ :=
  if anisoLapDenom L₁ L₂ h ε k = 0 then 0
  else -(Complex.I / (anisoLapDenom L₁ L₂ h ε k : ℂ)) *
    ((modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * v 2)

@[simp] theorem anisoPressureCoeff_zero (L₁ L₂ h ε : ℝ) (v : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε 0 v = 0 := by unfold anisoPressureCoeff; simp
theorem anisoPressureCoeff_add (L₁ L₂ h ε : ℝ) (k : Mode3) (v w : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε k (v + w) =
      anisoPressureCoeff L₁ L₂ h ε k v + anisoPressureCoeff L₁ L₂ h ε k w := by
  unfold anisoPressureCoeff; simp only [Pi.add_apply]; split_ifs <;> ring
theorem anisoPressureCoeff_smul (L₁ L₂ h ε : ℝ) (k : Mode3) (c : ℂ) (v : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε k (c • v) = c * anisoPressureCoeff L₁ L₂ h ε k v := by
  unfold anisoPressureCoeff; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem anisoPressureCoeff_neg (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε k (-v) = -anisoPressureCoeff L₁ L₂ h ε k v := by
  unfold anisoPressureCoeff; simp only [Pi.neg_apply]; split_ifs <;> ring
theorem anisoPressureCoeff_sub (L₁ L₂ h ε : ℝ) (k : Mode3) (v w : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε k (v - w) =
      anisoPressureCoeff L₁ L₂ h ε k v - anisoPressureCoeff L₁ L₂ h ε k w := by
  unfold anisoPressureCoeff; simp only [Pi.sub_apply]; split_ifs <;> ring
theorem anisoPressureCoeff_of_div3D_zero (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ)
    (hdiv : (modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * v 2 = 0) :
    anisoPressureCoeff L₁ L₂ h ε k v = 0 := by
  unfold anisoPressureCoeff; rw [hdiv, mul_zero, ite_self]

theorem anisoPressureCoeff_conj (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε (-k) (fun j ↦ starRingEnd ℂ (v j)) =
      starRingEnd ℂ (anisoPressureCoeff L₁ L₂ h ε k v) := by
  unfold anisoPressureCoeff
  rw [anisoLapDenom_neg]
  split_ifs with h0
  · simp
  · simp only [modeFreq_neg, Complex.ofReal_neg, map_mul, map_neg, map_div₀, map_add,
      Complex.conj_I, Complex.conj_ofReal]
    ring

theorem anisoPressureCoeff_vertReflect (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) :
    anisoPressureCoeff L₁ L₂ h ε (modeVertReflect k)
      (fun j ↦ if j = 2 then -v 2 else v j) =
      anisoPressureCoeff L₁ L₂ h ε k v := by
  unfold anisoPressureCoeff
  rw [anisoLapDenom_vertReflect]
  split_ifs with h0
  · rfl
  · simp only [modeFreq_vertReflect_zero, modeFreq_vertReflect_one, modeFreq_vertReflect_two,
      Complex.ofReal_neg, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte]
    ring

theorem anisoPressureCoeff_herm (L₁ L₂ h ε : ℝ) {v : Mode3 → Fin 3 → ℂ}
    (hv : ∀ k i, v (-k) i = starRingEnd ℂ (v k i)) (k : Mode3) :
    anisoPressureCoeff L₁ L₂ h ε (-k) (v (-k)) =
      starRingEnd ℂ (anisoPressureCoeff L₁ L₂ h ε k (v k)) := by
  have heq : v (-k) = fun j ↦ starRingEnd ℂ (v k j) := funext (hv k)
  rw [heq, anisoPressureCoeff_conj]

theorem anisoPressureCoeff_even (L₁ L₂ h ε : ℝ) {v : Mode3 → Fin 3 → ℂ}
    (h0 : ∀ k, v (modeVertReflect k) 0 = v k 0)
    (h1 : ∀ k, v (modeVertReflect k) 1 = v k 1)
    (h2 : ∀ k, v (modeVertReflect k) 2 = -v k 2) (k : Mode3) :
    anisoPressureCoeff L₁ L₂ h ε (modeVertReflect k) (v (modeVertReflect k)) =
      anisoPressureCoeff L₁ L₂ h ε k (v k) := by
  have heq : v (modeVertReflect k) = fun j ↦ if j = 2 then -v k 2 else v k j := by
    ext j; fin_cases j <;> simp [h0, h1, h2]
  rw [heq, anisoPressureCoeff_vertReflect]

theorem anisoLapDenom_mul_norm_anisoPressureCoeff_sq_le {L₁ L₂ h ε : ℝ} (hε : 0 < ε)
    (k : Mode3) (v : Fin 3 → ℂ) :
    anisoLapDenom L₁ L₂ h ε k * ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2 ≤
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2 := by
  unfold anisoPressureCoeff
  split_ifs with h0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · set ξ₀ := modeFreq L₁ L₂ h k 0
    set ξ₁ := modeFreq L₁ L₂ h k 1
    set ξ₂ := modeFreq L₁ L₂ h k 2
    set D := anisoLapDenom L₁ L₂ h ε k
    have hD_pos : 0 < D := lt_of_le_of_ne (anisoLapDenom_nonneg L₁ L₂ h ε k) (Ne.symm h0)
    have htri : ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1 + (ξ₂ : ℂ) * v 2‖ ≤
        |ξ₀| * ‖v 0‖ + |ξ₁| * ‖v 1‖ + (|ξ₂| / ε) * (ε * ‖v 2‖) := by
      have h1 : ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1 + (ξ₂ : ℂ) * v 2‖ ≤
          ‖(ξ₀ : ℂ) * v 0‖ + ‖(ξ₁ : ℂ) * v 1‖ + ‖(ξ₂ : ℂ) * v 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : (|ξ₂| / ε) * (ε * ‖v 2‖) = |ξ₂| * ‖v 2‖ := by field_simp [hε.ne']
      rw [h2]
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using h1
    have hcs : (|ξ₀| * ‖v 0‖ + |ξ₁| * ‖v 1‖ + (|ξ₂| / ε) * (ε * ‖v 2‖)) ^ 2 ≤
        D * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2) := by
      have hD_eq : D = |ξ₀| ^ 2 + |ξ₁| ^ 2 + (|ξ₂| / ε) ^ 2 := by
        dsimp only [D]; rw [anisoLapDenom_def, sq_abs, sq_abs, div_pow, sq_abs]; ring
      rw [hD_eq]
      nlinarith [sq_nonneg (|ξ₀| * ‖v 1‖ - |ξ₁| * ‖v 0‖),
        sq_nonneg (|ξ₀| * (ε * ‖v 2‖) - (|ξ₂| / ε) * ‖v 0‖),
        sq_nonneg (|ξ₁| * (ε * ‖v 2‖) - (|ξ₂| / ε) * ‖v 1‖)]
    have hnum := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hD_pos.le, mul_pow, div_pow, one_pow]
    calc D * (1 / D ^ 2 * ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1 + (ξ₂ : ℂ) * v 2‖ ^ 2)
        = ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1 + (ξ₂ : ℂ) * v 2‖ ^ 2 / D := by
          field_simp [hD_pos.ne']
      _ ≤ D * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2) / D :=
          div_le_div_of_nonneg_right hnum hD_pos.le
      _ = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2 := mul_div_cancel_left₀ _ hD_pos.ne'

theorem modeFreqSq_mul_norm_anisoPressureCoeff_sq_le {L₁ L₂ h ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (k : Mode3) (v : Fin 3 → ℂ) :
    modeFreqSq L₁ L₂ h k * ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2 ≤
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2 :=
  (mul_le_mul_of_nonneg_right (modeFreqSq_le_anisoLapDenom hε0 hε1 k) (sq_nonneg _)).trans
    (anisoLapDenom_mul_norm_anisoPressureCoeff_sq_le hε0 k v)

theorem norm_anisoPressureCoeff_sq_le {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : Mode3) (v : Fin 3 → ℂ) :
    ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2 ≤
      (poincareFreqSq L₁ L₂ h)⁻¹ * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2) := by
  by_cases hk : k = 0
  · subst hk; simp only [anisoPressureCoeff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (inv_nonneg.mpr (poincareFreqSq_pos hL₁ hL₂ hh).le) (by positivity)
  · have hp_pos := poincareFreqSq_pos hL₁ hL₂ hh
    have hmul : poincareFreqSq L₁ L₂ h * ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2 ≤
        ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk)
        (sq_nonneg _)).trans (modeFreqSq_mul_norm_anisoPressureCoeff_sq_le hε0 hε1 k v)
    calc ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2
        = (poincareFreqSq L₁ L₂ h)⁻¹ *
            (poincareFreqSq L₁ L₂ h * ‖anisoPressureCoeff L₁ L₂ h ε k v‖ ^ 2) := by
          field_simp [hp_pos.ne']
      _ ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ε ^ 2 * ‖v 2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hp_pos.le)

/-- 3D $\varepsilon$-weighted Leray projection on Fourier mode `k`: projects onto the
3D divergence-free subspace $\xi \cdot \mathbf{v} = 0$ orthogonally in the
$(1, 1, \varepsilon^2)$-weighted inner product. -/
def leray3DEps (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  v i - (epsInvCompWeight ε i : ℂ) * Complex.I * (modeFreq L₁ L₂ h k i : ℂ) *
    anisoPressureCoeff L₁ L₂ h ε k v

@[simp] theorem leray3DEps_apply (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k v i =
      v i - (epsInvCompWeight ε i : ℂ) * Complex.I * (modeFreq L₁ L₂ h k i : ℂ) *
        anisoPressureCoeff L₁ L₂ h ε k v := rfl

theorem leray3DEps_zero_mode (L₁ L₂ h ε : ℝ) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε 0 v i = v i := by
  simp [leray3DEps_apply]

theorem leray3DEps_add (L₁ L₂ h ε : ℝ) (k : Mode3) (v w : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k (v + w) i =
      leray3DEps L₁ L₂ h ε k v i + leray3DEps L₁ L₂ h ε k w i := by
  simp only [leray3DEps_apply, Pi.add_apply, anisoPressureCoeff_add]; ring

theorem leray3DEps_smul (L₁ L₂ h ε : ℝ) (k : Mode3) (c : ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k (c • v) i = c * leray3DEps L₁ L₂ h ε k v i := by
  simp only [leray3DEps_apply, Pi.smul_apply, smul_eq_mul, anisoPressureCoeff_smul]; ring

theorem leray3DEps_neg (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k (-v) i = -leray3DEps L₁ L₂ h ε k v i := by
  simp only [leray3DEps_apply, Pi.neg_apply, anisoPressureCoeff_neg]; ring

theorem leray3DEps_sub (L₁ L₂ h ε : ℝ) (k : Mode3) (v w : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k (v - w) i =
      leray3DEps L₁ L₂ h ε k v i - leray3DEps L₁ L₂ h ε k w i := by
  simp only [leray3DEps_apply, Pi.sub_apply, anisoPressureCoeff_sub]; ring

theorem leray3DEps_of_div3D_zero (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ)
    (hdiv : (modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * v 2 = 0) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε k v i = v i := by
  rw [leray3DEps_apply, anisoPressureCoeff_of_div3D_zero L₁ L₂ h ε k v hdiv]; ring

theorem leray3DEps_div3D_zero {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) (k : Mode3) (v : Fin 3 → ℂ) :
    (modeFreq L₁ L₂ h k 0 : ℂ) * leray3DEps L₁ L₂ h ε k v 0 +
      (modeFreq L₁ L₂ h k 1 : ℂ) * leray3DEps L₁ L₂ h ε k v 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * leray3DEps L₁ L₂ h ε k v 2 = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [modeFreq_def]
  · have hD_ne : anisoLapDenom L₁ L₂ h ε k ≠ 0 :=
      (anisoLapDenom_pos hL₁ hL₂ hh hε hk).ne'
    have hD_c : (anisoLapDenom L₁ L₂ h ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
    simp only [leray3DEps_apply, epsInvCompWeight_zero, epsInvCompWeight_one,
      epsInvCompWeight_two, anisoPressureCoeff, hD_ne, ↓reduceIte, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_pow]
    set D : ℂ := (anisoLapDenom L₁ L₂ h ε k : ℂ)
    set s : ℂ := (modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * v 2
    have hD_eq : D = (modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 + (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2 +
        ((ε : ℂ) ^ 2)⁻¹ * (modeFreq L₁ L₂ h k 2 : ℂ) ^ 2 := by
      dsimp only [D]; rw [anisoLapDenom_def]; push_cast; rfl
    have hfac : (modeFreq L₁ L₂ h k 0 : ℂ) * (v 0 - 1 * Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ) *
          (-(Complex.I / D) * s)) +
        (modeFreq L₁ L₂ h k 1 : ℂ) * (v 1 - 1 * Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ) *
          (-(Complex.I / D) * s)) +
        (modeFreq L₁ L₂ h k 2 : ℂ) * (v 2 - ((ε : ℂ) ^ 2)⁻¹ * Complex.I *
          (modeFreq L₁ L₂ h k 2 : ℂ) * (-(Complex.I / D) * s)) =
        s * (1 + Complex.I ^ 2 * (((modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 + (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2 +
          ((ε : ℂ) ^ 2)⁻¹ * (modeFreq L₁ L₂ h k 2 : ℂ) ^ 2) / D)) := by dsimp only [s]; ring
    rw [hfac, ← hD_eq, div_self hD_c, mul_one, Complex.I_sq]; ring

theorem leray3DEps_conj (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε (-k) (fun j ↦ starRingEnd ℂ (v j)) i =
      starRingEnd ℂ (leray3DEps L₁ L₂ h ε k v i) := by
  simp only [leray3DEps_apply, modeFreq_neg, Complex.ofReal_neg, anisoPressureCoeff_conj,
    map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem leray3DEps_vertReflect (L₁ L₂ h ε : ℝ) (k : Mode3) (v : Fin 3 → ℂ) (i : Fin 3) :
    leray3DEps L₁ L₂ h ε (modeVertReflect k) (fun j ↦ if j = 2 then -v 2 else v j) i =
      if i = 2 then -leray3DEps L₁ L₂ h ε k v 2 else leray3DEps L₁ L₂ h ε k v i := by
  simp only [leray3DEps_apply, anisoPressureCoeff_vertReflect]
  fin_cases i
  · simp [modeFreq_vertReflect_zero]
  · simp [modeFreq_vertReflect_one]
  · change -v 2 - (epsInvCompWeight ε 2 : ℂ) * Complex.I *
        (modeFreq L₁ L₂ h (modeVertReflect k) 2 : ℂ) * anisoPressureCoeff L₁ L₂ h ε k v =
      -(v 2 - (epsInvCompWeight ε 2 : ℂ) * Complex.I *
        (modeFreq L₁ L₂ h k 2 : ℂ) * anisoPressureCoeff L₁ L₂ h ε k v)
    rw [modeFreq_vertReflect_two, Complex.ofReal_neg]; ring

theorem leray3DEps_epsInner_eq {L₁ L₂ h ε : ℝ} (hε : ε ≠ 0) (k : Mode3) (v w : Fin 3 → ℂ)
    (hw : (modeFreq L₁ L₂ h k 0 : ℂ) * w 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * w 1 +
      (modeFreq L₁ L₂ h k 2 : ℂ) * w 2 = 0) :
    (∑ i : Fin 3, (epsCompWeight ε i : ℂ) * leray3DEps L₁ L₂ h ε k v i * starRingEnd ℂ (w i)) =
      ∑ i : Fin 3, (epsCompWeight ε i : ℂ) * v i * starRingEnd ℂ (w i) := by
  have hw_conj : (modeFreq L₁ L₂ h k 0 : ℂ) * starRingEnd ℂ (w 0) +
      (modeFreq L₁ L₂ h k 1 : ℂ) * starRingEnd ℂ (w 1) +
      (modeFreq L₁ L₂ h k 2 : ℂ) * starRingEnd ℂ (w 2) = 0 := by
    have h := congrArg (starRingEnd ℂ) hw
    simpa only [map_add, map_mul, Complex.conj_ofReal, map_zero] using h
  have hmul : ∀ i : Fin 3, (epsCompWeight ε i : ℂ) * (epsInvCompWeight ε i : ℂ) = 1 := fun i ↦ by
    exact_mod_cast epsCompWeight_mul_inv hε i
  simp only [Fin.sum_univ_three, leray3DEps_apply]
  have h0 := hmul 0; have h1 := hmul 1; have h2 := hmul 2
  linear_combination
    -Complex.I * anisoPressureCoeff L₁ L₂ h ε k v * hw_conj -
    Complex.I * (modeFreq L₁ L₂ h k 0 : ℂ) * anisoPressureCoeff L₁ L₂ h ε k v *
      starRingEnd ℂ (w 0) * h0 -
    Complex.I * (modeFreq L₁ L₂ h k 1 : ℂ) * anisoPressureCoeff L₁ L₂ h ε k v *
      starRingEnd ℂ (w 1) * h1 -
    Complex.I * (modeFreq L₁ L₂ h k 2 : ℂ) * anisoPressureCoeff L₁ L₂ h ε k v *
      starRingEnd ℂ (w 2) * h2

theorem leray3DEps_epsNorm_sq_le {L₁ L₂ h ε : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (hε : 0 < ε) (k : Mode3) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, epsCompWeight ε i * ‖leray3DEps L₁ L₂ h ε k v i‖ ^ 2) ≤
      ∑ i : Fin 3, epsCompWeight ε i * ‖v i‖ ^ 2 := by
  set u : Fin 3 → ℂ := leray3DEps L₁ L₂ h ε k v
  have hu_div := leray3DEps_div3D_zero hL₁ hL₂ hh hε k v
  have horth := leray3DEps_epsInner_eq hε.ne' k v u hu_div
  have hre : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsub_nn : 0 ≤ ∑ i : Fin 3, epsCompWeight ε i * ‖v i - u i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i) (sq_nonneg _)
  have hpyth : (∑ i : Fin 3, epsCompWeight ε i * ‖v i - u i‖ ^ 2) =
      (∑ i : Fin 3, epsCompWeight ε i * ‖v i‖ ^ 2) -
        ∑ i : Fin 3, epsCompWeight ε i * ‖u i‖ ^ 2 := by
    have hinner_re := congrArg Complex.re horth
    have hreal_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
      simp [Complex.mul_re]
    have hpt : ∀ i : Fin 3, ‖v i - u i‖ ^ 2 =
        ‖v i‖ ^ 2 + ‖u i‖ ^ 2 - 2 * (v i * starRingEnd ℂ (u i)).re := fun i ↦ by
      rw [← hre (v i - u i), ← hre (v i), ← hre (u i)]
      have hconj : (u i * starRingEnd ℂ (v i)).re = (v i * starRingEnd ℂ (u i)).re := by
        rw [← Complex.conj_re (u i * starRingEnd ℂ (v i)), map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_comm]
      have hexp : (v i - u i) * starRingEnd ℂ (v i - u i) =
          v i * starRingEnd ℂ (v i) + u i * starRingEnd ℂ (u i) -
            v i * starRingEnd ℂ (u i) - u i * starRingEnd ℂ (v i) := by
        rw [map_sub]; ring
      rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, hconj]; ring
    have hL : (∑ i : Fin 3, (epsCompWeight ε i : ℂ) * u i * starRingEnd ℂ (u i)).re =
        ∑ i : Fin 3, epsCompWeight ε i * ‖u i‖ ^ 2 := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hreal_re, hre]
    have hR : (∑ i : Fin 3, (epsCompWeight ε i : ℂ) * v i * starRingEnd ℂ (u i)).re =
        ∑ i : Fin 3, epsCompWeight ε i * (v i * starRingEnd ℂ (u i)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, hreal_re]
    rw [hL, hR] at hinner_re
    simp only [hpt, Fin.sum_univ_three] at hinner_re ⊢
    linarith only [hinner_re]
  linarith only [hsub_nn, hpyth]

/-- Purely vertical 3D Coriolis Fourier coupling $(-γ a_1, γ a_0, 0)$ (corresponding to
$\alpha = \beta = 0$). -/
def coriolis3DCoeff (γ : ℝ) (a : Fin 3 → Mode3 → ℂ) (i : Fin 3) (k : Mode3) : ℂ :=
  if i = 0 then -(γ : ℂ) * a 1 k else if i = 1 then (γ : ℂ) * a 0 k else 0

@[simp] theorem coriolis3DCoeff_zero (γ : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) :
    coriolis3DCoeff γ a 0 k = -(γ : ℂ) * a 1 k := rfl

@[simp] theorem coriolis3DCoeff_one (γ : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) :
    coriolis3DCoeff γ a 1 k = (γ : ℂ) * a 0 k := rfl

@[simp] theorem coriolis3DCoeff_two (γ : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) :
    coriolis3DCoeff γ a 2 k = 0 := rfl

theorem coriolis3DCoeff_herm (γ : ℝ) {a : Fin 3 → Mode3 → ℂ}
    (ha : ∀ i k, a i (-k) = starRingEnd ℂ (a i k)) (i : Fin 3) (k : Mode3) :
    coriolis3DCoeff γ a i (-k) = starRingEnd ℂ (coriolis3DCoeff γ a i k) := by
  fin_cases i <;> simp [ha]

theorem coriolis3DCoeff_parity (γ : ℝ) {a : Fin 3 → Mode3 → ℂ}
    (h0 : ∀ k, a 0 (modeVertReflect k) = a 0 k)
    (h1 : ∀ k, a 1 (modeVertReflect k) = a 1 k) (i : Fin 3) (k : Mode3) :
    coriolis3DCoeff γ a i (modeVertReflect k) =
      if i = 2 then -coriolis3DCoeff γ a 2 k else coriolis3DCoeff γ a i k := by
  fin_cases i <;> simp [h0, h1]

theorem coriolis3DCoeff_epsInner_re_eq_zero (γ ε : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) :
    (∑ i : Fin 3,
      epsCompWeight ε i * (coriolis3DCoeff γ a i k * starRingEnd ℂ (a i k)).re) = 0 := by
  simp only [Fin.sum_univ_three, epsCompWeight_zero, epsCompWeight_one, epsCompWeight_two,
    coriolis3DCoeff_zero, coriolis3DCoeff_one, coriolis3DCoeff_two, one_mul, zero_mul,
    Complex.zero_re, mul_zero, add_zero]
  have hconj : (a 0 k * starRingEnd ℂ (a 1 k)).re = (a 1 k * starRingEnd ℂ (a 0 k)).re := by
    rw [← Complex.conj_re (a 0 k * starRingEnd ℂ (a 1 k)), map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have h1 : (-(γ : ℂ) * a 1 k * starRingEnd ℂ (a 0 k)).re =
      -γ * (a 1 k * starRingEnd ℂ (a 0 k)).re := by
    rw [mul_assoc, neg_mul, Complex.neg_re]; simp [Complex.mul_re]
  have h2 : ((γ : ℂ) * a 0 k * starRingEnd ℂ (a 1 k)).re =
      γ * (a 0 k * starRingEnd ℂ (a 1 k)).re := by
    rw [mul_assoc]; simp [Complex.mul_re]
  rw [h1, h2, hconj]; ring

/-- Horizontal components `(a 0, a 1)` of a 3D spectral velocity field `a : Fin 3 → Mode3 → ℂ`. -/
def anisoHoriz (a : Fin 3 → Mode3 → ℂ) : Fin 2 → Mode3 → ℂ :=
  fun i ↦ a i.castSucc

@[simp] theorem anisoHoriz_zero (a : Fin 3 → Mode3 → ℂ) : anisoHoriz a 0 = a 0 := rfl
@[simp] theorem anisoHoriz_one (a : Fin 3 → Mode3 → ℂ) : anisoHoriz a 1 = a 1 := rfl

/-- Unprojected spectral momentum right-hand side
$-\Delta_\nu^{\mathrm{sym}} a_i - (\mathrm{Cor}\,a)_i - (a \cdot \nabla) a_i$ for the
$\varepsilon$-anisotropic 3D Navier–Stokes system at $\alpha = \beta = 0$. -/
def anisoRawTerm (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (a : Fin 3 → Mode3 → ℂ) (i : Fin 3) (k : Mode3) : ℂ :=
  -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a i k - coriolis3DCoeff γ a i k -
    convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k

theorem anisoRawTerm_apply (ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ) (a : Fin 3 → Mode3 → ℂ) (i : Fin 3)
    (k : Mode3) :
    anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k =
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a i k - coriolis3DCoeff γ a i k -
        convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k := rfl

/-- Pressure Fourier mode recovered from `anisoRawTerm`. -/
def anisoPressureMode (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) : ℂ :=
  anisoPressureCoeff L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k)

@[simp] theorem anisoPressureMode_zero (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (a : Fin 3 → Mode3 → ℂ) :
    anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a 0 = 0 :=
  anisoPressureCoeff_zero L₁ L₂ h ε _

theorem anisoPressureMode_apply (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (a : Fin 3 → Mode3 → ℂ) (k : Mode3) :
    anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k =
      anisoPressureCoeff L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k) := rfl

/-- Projected spectral right-hand side of the $\varepsilon$-rescaled 3D anisotropic
Navier–Stokes system on `Fin 3 → Mode3 → ℂ`. -/
def anisoModalRHS (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (a : Fin 3 → Mode3 → ℂ) (i : Fin 3)
    (k : Mode3) : ℂ :=
  leray3DEps L₁ L₂ h ε k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a j k) i

theorem anisoModalRHS_apply (ν₁ ν₂ ν₃ γ L₁ L₂ h ε : ℝ) (a : Fin 3 → Mode3 → ℂ) (i : Fin 3)
    (k : Mode3) :
    anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε a i k =
      anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h a i k -
        (epsInvCompWeight ε i : ℂ) * Complex.I * (modeFreq L₁ L₂ h k i : ℂ) *
          anisoPressureMode ν₁ ν₂ ν₃ γ L₁ L₂ h ε a k := rfl

/-- Automatic baroclinic vertical velocity identity and barotropic horizontal incompressibility
for any 3D divergence-free Fourier velocity field whose vertical component is odd in $z$. -/
theorem eq_baroclinicCoeff_of_div3D_odd {L₁ L₂ h : ℝ} (hh : 0 < h) {a : Fin 3 → Mode3 → ℂ}
    (hdiv : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (hodd : ∀ k : Mode3, a 2 (modeVertReflect k) = -a 2 k) :
    (∀ k : Mode3, k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k = 0) ∧
    ∀ k : Mode3, a 2 k = baroclinicCoeff L₁ L₂ h (anisoHoriz a) k := by
  have hk2_zero : ∀ k : Mode3, k 2 = 0 → a 2 k = 0 := by
    intro k hk2
    have href : modeVertReflect k = k := by
      ext j; fin_cases j <;>
        simp [modeVertReflect_zero, modeVertReflect_one, modeVertReflect_two, hk2]
    have hneg := hodd k
    rw [href] at hneg
    have h2 : (2 : ℂ) * a 2 k = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨fun k hk2 ↦ ?_, fun k ↦ ?_⟩
  · have h := hdiv k
    rw [hk2_zero k hk2, mul_zero, add_zero] at h
    exact h
  · rw [baroclinicCoeff_def]
    split_ifs with hk2
    · exact hk2_zero k hk2
    · have hξ2_ne : (modeFreq L₁ L₂ h k 2 : ℂ) ≠ 0 := by
        rw [modeFreq_two, Complex.ofReal_ne_zero]
        exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk2)) hh.ne'
      have h := hdiv k
      rw [anisoHoriz_zero, anisoHoriz_one]
      exact eq_div_of_mul_eq hξ2_ne (by linear_combination h)

private lemma modeFreq_sq_le_modeFreqSq {L₁ L₂ h : ℝ} (j : Fin 3) (k : Mode3) :
    modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
  rw [modeFreqSq_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Zero-mean preservation: for any 3D divergence-free velocity `(uh, u3) ∈ L²` and any `g ∈ H¹`,
the zero Fourier mode of `(u · ∇) g` vanishes identically. -/
theorem convect3DCoeff_zero_eq_zero_of_div3D {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ}
    {u3 g : Mode3 → ℂ}
    (hdiv : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_l2 : ∀ i : Fin 2, Summable fun k ↦ ‖uh i k‖ ^ 2)
    (hu3_l2 : Summable fun k ↦ ‖u3 k‖ ^ 2)
    (hg_f1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2) :
    convect3DCoeff L₁ L₂ h uh u3 g 0 = 0 := by
  have hd_l2 : ∀ j : Fin 3, Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hg_f1
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (modeFreq_sq_le_modeFreqSq j k) (sq_nonneg _)
  have hs0 := summable_mul_sub_of_l2 (huh_l2 0) (hd_l2 0) 0
  have hs1 := summable_mul_sub_of_l2 (huh_l2 1) (hd_l2 1) 0
  have hs2 := summable_mul_sub_of_l2 hu3_l2 (hd_l2 2) 0
  rw [convect3DCoeff_def, fourierConv_def, fourierConv_def, fourierConv_def,
    ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  simp only [zero_sub, fourierDerivCoeff_def, modeFreq_neg, Complex.ofReal_neg]
  linear_combination -Complex.I * g (-m) * hdiv m

end AnisotropicLerayOps

section AnisotropicConvectBounds

/-- Elementary Cauchy–Schwarz inequality for square-summable real series on `Mode3`. -/
theorem sq_tsum_mul_le_tsum_sq_mul_tsum_sq {u v : Mode3 → ℝ}
    (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    Summable (fun k ↦ u k * v k) ∧
    (∑' k : Mode3, u k * v k) ^ 2 ≤ (∑' k : Mode3, u k ^ 2) * ∑' k : Mode3, v k ^ 2 := by
  have huv : Summable fun k ↦ u k * v k := by
    refine Summable.of_norm_bounded ((hu.add hv).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|u k| - |v k|), sq_abs (u k), sq_abs (v k)]
  refine ⟨huv, le_of_tendsto ((tendsto_sum_modeBox huv).pow 2) (Eventually.of_forall fun M ↦ ?_)⟩
  calc (∑ k ∈ modeBox M, u k * v k) ^ 2
      ≤ (∑ k ∈ modeBox M, u k ^ 2) * ∑ k ∈ modeBox M, v k ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq (modeBox M) u v
    _ ≤ (∑' k : Mode3, u k ^ 2) * ∑' k : Mode3, v k ^ 2 :=
        mul_le_mul (hu.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
          (hv.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Algebraic weight inequality $(W_2(k) - 1)^2 \le 4 W_1(k) |\xi_k|^2 W_2(k)$. -/
theorem modeWeight_two_sub_one_sq_le (L₁ L₂ h : ℝ) (k : Mode3) :
    (modeWeight L₁ L₂ h 2 k - 1) ^ 2 ≤
      4 * modeWeight L₁ L₂ h 1 k * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k) := by
  simp only [modeWeight_def, pow_one]
  set x := modeFreqSq L₁ L₂ h k
  have hx : 0 ≤ x := modeFreqSq_nonneg k
  have h1 : (1 + x) ^ 2 - 1 = x * (2 + x) := by ring
  have h2 : 0 ≤ x ^ 2 * (1 + x) * (4 * (1 + x) ^ 2 - (2 + x) ^ 2) := by
    have h3 : 4 * (1 + x) ^ 2 - (2 + x) ^ 2 = x * (4 + 3 * x) := by ring
    rw [h3]; positivity
  nlinarith [h1, h2]

/-- Algebraic weight inequality $(W_3(k) - 1)^2 \le 9 W_2(k) |\xi_k|^2 W_3(k)$. -/
theorem modeWeight_three_sub_one_sq_le (L₁ L₂ h : ℝ) (k : Mode3) :
    (modeWeight L₁ L₂ h 3 k - 1) ^ 2 ≤
      9 * modeWeight L₁ L₂ h 2 k * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k) := by
  simp only [modeWeight_def]
  set x := modeFreqSq L₁ L₂ h k
  have hx : 0 ≤ x := modeFreqSq_nonneg k
  have h1 : (1 + x) ^ 3 - 1 = x * (3 + 3 * x + x ^ 2) := by ring
  have h2 : 9 * (1 + x) ^ 2 * (x * (1 + x) ^ 3) - (x * (3 + 3 * x + x ^ 2)) ^ 2 =
      x * (9 * (1 + x) ^ 5 - x * (3 + 3 * x + x ^ 2) ^ 2) := by ring
  have h3 : 9 * (1 + x) ^ 5 - x * (3 + 3 * x + x ^ 2) ^ 2 =
      9 + 36 * x + 72 * x ^ 2 + 75 * x ^ 3 + 39 * x ^ 4 + 8 * x ^ 5 := by ring
  have h4 : 0 ≤ 9 * (1 + x) ^ 2 * (x * (1 + x) ^ 3) - (x * (3 + 3 * x + x ^ 2)) ^ 2 := by
    rw [h2, h3]; positivity
  rw [h1]; linarith only [h4]

private lemma norm_add3_sq_le (z₀ z₁ z₂ : ℂ) :
    ‖z₀ + z₁ + z₂‖ ^ 2 ≤ 3 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  have h1 : ‖z₀ + z₁ + z₂‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖z₀‖ - ‖z₁‖), sq_nonneg (‖z₀‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₂‖)]

private lemma fourierDerivCoeff_modeWeight_le {L₁ L₂ h : ℝ} (s : ℕ) (j : Fin 3)
    {g : Mode3 → ℂ}
    (hg : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h s k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
      ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖g k‖ ^ 2 := by
  have hpt : ∀ k, modeWeight L₁ L₂ h s k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 ≤
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖g k‖ ^ 2 := fun k ↦ by
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hle := modeFreq_sq_le_modeFreqSq (L₁ := L₁) (L₂ := L₂) (h := h) j k
    have hm := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s k).le (sq_nonneg ‖g k‖))
    ring_nf at hm ⊢; linarith only [hm]
  have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
    hpt hg
  exact ⟨hs, hs.tsum_le_tsum hpt hg⟩

private lemma fourierConv_h1_pt_bound {L₁ L₂ h : ℝ} {f g : Mode3 → ℂ} (k : Mode3)
    (hf0 : Summable fun m ↦ ‖f m‖ ^ 2) (hg0 : Summable fun m ↦ ‖g m‖ ^ 2)
    (h1 : Summable fun m ↦ Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖)
    (h2 : Summable fun m ↦ ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) :
    modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2 ≤
      4 * (∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖) ^ 2 +
        4 * (∑' m : Mode3,
          ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) ^ 2 := by
  have hconv_s : Summable fun m : Mode3 ↦ f m * g (k - m) := summable_mul_sub_of_l2 hf0 hg0 k
  have hsqrt_le : ∀ m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 k) ≤
      Real.sqrt 2 * (Real.sqrt (modeWeight L₁ L₂ h 1 m) +
        Real.sqrt (modeWeight L₁ L₂ h 1 (k - m))) := fun m ↦ by
    have hpeet : modeWeight L₁ L₂ h 1 k ≤
        2 * (modeWeight L₁ L₂ h 1 m + modeWeight L₁ L₂ h 1 (k - m)) := by
      simpa only [add_sub_cancel] using
        modeWeight_one_add_le (L₁ := L₁) (L₂ := L₂) (h := h) m (k - m)
    have hsq : modeWeight L₁ L₂ h 1 k ≤
        (Real.sqrt 2 * (Real.sqrt (modeWeight L₁ L₂ h 1 m) +
          Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), add_sq,
        Real.sq_sqrt (modeWeight_pos 1 m).le, Real.sq_sqrt (modeWeight_pos 1 (k - m)).le]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (modeWeight L₁ L₂ h 1 m))
        (Real.sqrt_nonneg (modeWeight L₁ L₂ h 1 (k - m)))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hnorm : Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖fourierConv f g k‖ ≤
      Real.sqrt 2 * ((∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖) +
        ∑' m : Mode3, ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) := by
    have ha : ‖fourierConv f g k‖ ≤ ∑' m : Mode3, ‖f m‖ * ‖g (k - m)‖ := by
      rw [fourierConv_def]
      exact (norm_tsum_le_tsum_norm hconv_s.norm).trans_eq (tsum_congr fun m ↦ norm_mul _ _)
    have hb : Real.sqrt (modeWeight L₁ L₂ h 1 k) * (∑' m : Mode3, ‖f m‖ * ‖g (k - m)‖) =
        ∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 k) * (‖f m‖ * ‖g (k - m)‖) :=
      tsum_mul_left.symm
    have hdom := (h1.add h2).mul_left (Real.sqrt 2)
    have hc : (∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 k) * (‖f m‖ * ‖g (k - m)‖)) ≤
        ∑' m : Mode3, Real.sqrt 2 * (Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖ +
          ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) := by
      refine ((hconv_s.norm.congr (fun m ↦ norm_mul _ _)).mul_left _).tsum_le_tsum (fun m ↦ ?_)
        hdom
      have hm := mul_le_mul_of_nonneg_right (hsqrt_le m)
        (mul_nonneg (norm_nonneg (f m)) (norm_nonneg (g (k - m))))
      linarith only [hm]
    have hrhs : (∑' m : Mode3, Real.sqrt 2 *
          (Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖ +
            ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖))) =
        Real.sqrt 2 * ((∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖) +
          ∑' m : Mode3, ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) := by
      rw [tsum_mul_left, h1.tsum_add h2]
    exact (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans (hb ▸ (hc.trans_eq hrhs))
  have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
  rw [mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  set A := ∑' m : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 m) * ‖f m‖ * ‖g (k - m)‖
  set B := ∑' m : Mode3, ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)
  nlinarith [sq_nonneg (A - B)]

private lemma subLeft_swap_mul (k : Mode3) (a b : Mode3 → ℝ)
    (hs : Summable fun m : Mode3 ↦ b m * a (k - m)) :
    Summable (fun m : Mode3 ↦ a m * b (k - m)) ∧
      (∑' m : Mode3, a m * b (k - m)) = ∑' m : Mode3, b m * a (k - m) := by
  have heq : (fun m : Mode3 ↦ a m * b (k - m)) =
      fun m ↦ (fun n ↦ b n * a (k - n)) (Equiv.subLeft k m) :=
    funext fun m ↦ by simp [Equiv.subLeft_apply, mul_comm]
  rw [heq]
  exact ⟨(Equiv.subLeft k).summable_iff.mpr hs,
    (Equiv.subLeft k).tsum_eq (fun n ↦ b n * a (k - n))⟩

/-- Symmetric $H^1$ product bound for Fourier convolution:
$\|f * g\|_{H^1}^2 \le 4 S (\|f\|_{H^1}^2 \|g\|_{H^2}^2 + \|f\|_{H^2}^2 \|g\|_{H^1}^2)$. -/
theorem fourierConv_h1_bound_h1_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : Mode3 → ℂ}
    (hf : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) ≤
      4 * sobolevConst L₁ L₂ h *
        ((∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2)) := by
  have hf1 := summable_modeWeight_mono (by decide : 1 ≤ 2) hf
  have hg1 := summable_modeWeight_mono (by decide : 1 ≤ 2) hg
  have hf0 : Summable fun k ↦ ‖f k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) hf
  have hg0 : Summable fun k ↦ ‖g k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) hg
  let vf : Mode3 → ℝ := fun k ↦ Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖f k‖
  let vg : Mode3 → ℝ := fun k ↦ Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖g k‖
  have hvf_sq : (fun k ↦ vf k ^ 2) = fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
    funext fun k ↦ by dsimp only [vf]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le]
  have hvg_sq : (fun k ↦ vg k ^ 2) = fun k ↦ modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 :=
    funext fun k ↦ by dsimp only [vg]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le]
  obtain ⟨hc1_s, hc1_sum, hc1_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp only [vf]; positivity)
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hg) (hvf_sq ▸ hf1)
  obtain ⟨hc2_s, hc2_sum, hc2_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp only [vg]; positivity)
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hf) (hvg_sq ▸ hg1)
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2 ≤
      4 * (∑' m : Mode3, ‖g m‖ * vf (k - m)) ^ 2 +
        4 * (∑' m : Mode3, ‖f m‖ * vg (k - m)) ^ 2 := fun k ↦ by
    obtain ⟨hsum1, hswap1⟩ := subLeft_swap_mul k vf (fun m ↦ ‖g m‖) (hc1_s k)
    simpa only [vf, vg, hswap1] using fourierConv_h1_pt_bound (L₁ := L₁) (L₂ := L₂) (h := h)
      k hf0 hg0 hsum1 (hc2_s k)
  have hdom := (hc1_sum.mul_left 4).add (hc2_sum.mul_left 4)
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hsum, ?_⟩
  have h1 := hsum.tsum_le_tsum hpt hdom
  rw [(hc1_sum.mul_left 4).tsum_add (hc2_sum.mul_left 4), tsum_mul_left, tsum_mul_left] at h1
  rw [hvf_sq] at hc1_le; rw [hvg_sq] at hc2_le
  have hA : (∑' k : Mode3, (∑' m : Mode3, ‖g m‖ * vf (k - m)) ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
    have hnn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    calc _ ≤ (∑' m : Mode3, ‖g m‖) ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 := hc1_le
      _ ≤ (sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) *
            ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hg) hnn
      _ = _ := by ring
  have hB : (∑' k : Mode3, (∑' m : Mode3, ‖f m‖ * vg (k - m)) ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2) := by
    have hnn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    calc _ ≤ (∑' m : Mode3, ‖f m‖) ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 := hc2_le
      _ ≤ (sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
            ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hf) hnn
      _ = _ := by ring
  linarith only [h1, hA, hB]

/-- Asymmetric $H^1$ product bound requiring only $f \in H^1$ and $g \in H^3$:
$\|f * g\|_{H^1}^2 \le 4 S (\|f\|_{H^1}^2 \|g\|_{H^2}^2 + \|f\|_{L^2}^2 \|g\|_{H^3}^2)$. -/
theorem fourierConv_h1_bound_l2_h3 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f g : Mode3 → ℂ}
    (hf : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2) ≤
      4 * sobolevConst L₁ L₂ h *
        ((∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        (∑' k : Mode3, ‖f k‖ ^ 2) *
          (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2)) := by
  have hf0 : Summable fun k ↦ ‖f k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 1) hf
  have hg0 : Summable fun k ↦ ‖g k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) hg
  have hg2 := summable_modeWeight_mono (by decide : 2 ≤ 3) hg
  let g1 : Mode3 → ℂ := fun k ↦ (Real.sqrt (modeWeight L₁ L₂ h 1 k) : ℂ) * g k
  have hg1_h2_eq : (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖g1 k‖ ^ 2) =
      fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2 := funext fun k ↦ by
    dsimp only [g1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (modeWeight_pos 1 k).le]
    simp only [modeWeight_def]; ring
  have hg1_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖g1 k‖ ^ 2 := hg1_h2_eq ▸ hg
  let vf : Mode3 → ℝ := fun k ↦ Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖f k‖
  have hvf_sq : (fun k ↦ vf k ^ 2) = fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
    funext fun k ↦ by dsimp only [vf]; rw [mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le]
  have hg1_norm : ∀ k, ‖g1 k‖ = Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖g k‖ := fun k ↦ by
    dsimp only [g1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨hc1_s, hc1_sum, hc1_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp only [vf]; positivity)
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hg2) (hvf_sq ▸ hf)
  obtain ⟨hc2_s, hc2_sum, hc2_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hg1_h2) hf0
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierConv f g k‖ ^ 2 ≤
      4 * (∑' m : Mode3, ‖g m‖ * vf (k - m)) ^ 2 +
        4 * (∑' m : Mode3, ‖g1 m‖ * ‖f (k - m)‖) ^ 2 := fun k ↦ by
    obtain ⟨hsum1, hswap1⟩ := subLeft_swap_mul k vf (fun m ↦ ‖g m‖) (hc1_s k)
    obtain ⟨hsum2, hswap2⟩ := subLeft_swap_mul k (fun m ↦ ‖f m‖) (fun m ↦ ‖g1 m‖) (hc2_s k)
    have hsum2' : Summable fun m ↦
        ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖) :=
      hsum2.congr fun m ↦ by rw [hg1_norm]
    have hpb := fourierConv_h1_pt_bound (L₁ := L₁) (L₂ := L₂) (h := h) k hf0 hg0 hsum1 hsum2'
    have h2eq : (∑' m : Mode3, ‖f m‖ * (Real.sqrt (modeWeight L₁ L₂ h 1 (k - m)) * ‖g (k - m)‖)) =
        ∑' m : Mode3, ‖g1 m‖ * ‖f (k - m)‖ := by
      rw [← hswap2]; exact tsum_congr fun m ↦ by rw [hg1_norm]
    simpa only [vf, hswap1, h2eq] using hpb
  have hdom := (hc1_sum.mul_left 4).add (hc2_sum.mul_left 4)
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hsum, ?_⟩
  have h1 := hsum.tsum_le_tsum hpt hdom
  rw [(hc1_sum.mul_left 4).tsum_add (hc2_sum.mul_left 4), tsum_mul_left, tsum_mul_left] at h1
  rw [hvf_sq] at hc1_le
  have hg1l1_sq := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hg1_h2
  rw [hg1_h2_eq] at hg1l1_sq
  have hA : (∑' k : Mode3, (∑' m : Mode3, ‖g m‖ * vf (k - m)) ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
    have hnn : 0 ≤ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    calc _ ≤ (∑' m : Mode3, ‖g m‖) ^ 2 * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 := hc1_le
      _ ≤ (sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) *
            ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hg2) hnn
      _ = _ := by ring
  have hB : (∑' k : Mode3, (∑' m : Mode3, ‖g1 m‖ * ‖f (k - m)‖) ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k : Mode3, ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) := by
    have hnn : 0 ≤ ∑' k : Mode3, ‖f k‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    calc _ ≤ (∑' m : Mode3, ‖g1 m‖) ^ 2 * ∑' k : Mode3, ‖f k‖ ^ 2 := hc2_le
      _ ≤ (sobolevConst L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) *
            ∑' k : Mode3, ‖f k‖ ^ 2 := mul_le_mul_of_nonneg_right hg1l1_sq hnn
      _ = _ := by ring
  linarith only [h1, hA, hB]

private lemma convect3DCoeff_h1_of_comp {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    {B0 B1 B2 : ℝ}
    (hb0 : Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
        ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 1 k *
        ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) ≤ B0)
    (hb1 : Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
        ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 1 k *
        ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) ≤ B1)
    (hb2 : Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
        ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 1 k *
        ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) ≤ B2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * (B0 + B1 + B2) := by
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k *
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := fun k ↦ by
    rw [convect3DCoeff_def]
    have h3 := norm_add3_sq_le
      (fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k)
      (fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k)
      (fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k)
    linarith only [mul_le_mul_of_nonneg_left h3
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le]
  have hdom := ((hb0.1.add hb1.1).add hb2.1).mul_left 3
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, (hb0.1.add hb1.1).tsum_add hb2.1, hb0.1.tsum_add hb1.1] at hle
  linarith only [hle, hb0.2, hb1.2, hb2.2]

/-- Symmetric $H^1$ convection bound: for $(u_h, u_3) \in H^2$ and $\nabla g \in H^2$,
$\|(u \cdot \nabla) g\|_{H^1}^2 \le 12 S (\|u\|_{H^1}^2 \|\nabla g\|_{H^2}^2 +
\|u\|_{H^2}^2 \|\nabla g\|_{H^1}^2)$. -/
theorem convect3DCoeff_h1_bound_h1_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      12 * sobolevConst L₁ L₂ h *
        (((∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖uh 0 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖uh 1 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u3 k‖ ^ 2)) *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2)) := by
  have hdg2 := fun j : Fin 3 ↦ fourierDerivCoeff_modeWeight_le 2 j hg
  have hg1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 1 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 1 ≤ 2) k)
          (modeFreqSq_nonneg k)) (sq_nonneg _)) hg
  have hdg1 := fun j : Fin 3 ↦ (fourierDerivCoeff_modeWeight_le 1 j hg1).2
  have hS := sobolevConst_nonneg L₁ L₂ h
  have hcomp : ∀ (f : Mode3 → ℂ) (j : Fin 3),
      (Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ∧
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ≤
          4 * sobolevConst L₁ L₂ h *
            ((∑' k, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
            (∑' k, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 1 k * ‖g k‖ ^ 2)) := fun f j hf ↦ by
    obtain ⟨hs, hle⟩ := fourierConv_h1_bound_h1_h2 hL₁ hL₂ hh hf (hdg2 j).1
    exact ⟨hs, hle.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hdg2 j).2
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hdg1 j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))) (by positivity))⟩
  obtain ⟨hs, hle⟩ := convect3DCoeff_h1_of_comp (hcomp (uh 0) 0 (huh 0))
    (hcomp (uh 1) 1 (huh 1)) (hcomp u3 2 hu3)
  exact ⟨hs, hle.trans_eq (by ring)⟩

/-- Asymmetric $H^1$ convection bound requiring only $(u_h, u_3) \in H^1$ and $\nabla g \in H^3$:
$\|(u \cdot \nabla) g\|_{H^1}^2 \le 12 S (\|u\|_{H^1}^2 \|\nabla g\|_{H^2}^2 +
\|u\|_{L^2}^2 \|\nabla g\|_{H^3}^2)$. -/
theorem convect3DCoeff_h1_bound_l2_h3 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i : Fin 2, Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      12 * sobolevConst L₁ L₂ h *
        (((∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖uh 0 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖uh 1 k‖ ^ 2) +
            (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖u3 k‖ ^ 2)) *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
        ((∑' k : Mode3, ‖uh 0 k‖ ^ 2) + (∑' k : Mode3, ‖uh 1 k‖ ^ 2) + (∑' k : Mode3, ‖u3 k‖ ^ 2)) *
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2)) := by
  have hdg3 := fun j : Fin 3 ↦ fourierDerivCoeff_modeWeight_le 3 j hg
  have hg2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (modeWeight_mono_order (by decide : 2 ≤ 3) k)
          (modeFreqSq_nonneg k)) (sq_nonneg _)) hg
  have hdg2 := fun j : Fin 3 ↦ (fourierDerivCoeff_modeWeight_le 2 j hg2).2
  have hS := sobolevConst_nonneg L₁ L₂ h
  have hcomp : ∀ (f : Mode3 → ℂ) (j : Fin 3),
      (Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ∧
        (∑' k, modeWeight L₁ L₂ h 1 k * ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ≤
          4 * sobolevConst L₁ L₂ h *
            ((∑' k, modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) *
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) +
            (∑' k, ‖f k‖ ^ 2) *
              (∑' k, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2)) := fun f j hf ↦ by
    obtain ⟨hs, hle⟩ := fourierConv_h1_bound_l2_h3 hL₁ hL₂ hh hf (hdg3 j).1
    exact ⟨hs, hle.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hdg2 j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (hdg3 j).2 (tsum_nonneg fun _ ↦ sq_nonneg _))) (by positivity))⟩
  obtain ⟨hs, hle⟩ := convect3DCoeff_h1_of_comp (hcomp (uh 0) 0 (huh 0))
    (hcomp (uh 1) 1 (huh 1)) (hcomp u3 2 hu3)
  exact ⟨hs, hle.trans_eq (by ring)⟩

private lemma convect3DCoeff_ws_inner_sq_le {L₁ L₂ h C : ℝ} (hC : 0 ≤ C) (s : ℕ)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (hwt : ∀ k, (modeWeight L₁ L₂ h (s + 1) k - 1) ^ 2 ≤
      C ^ 2 * modeWeight L₁ L₂ h s k * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k))
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hdiv : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_l1 : ∀ i, Summable fun k ↦ ‖uh i k‖)
    (hu3_l1 : Summable fun k ↦ ‖u3 k‖)
    (hc_hs : Summable fun k ↦ modeWeight L₁ L₂ h s k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2)
    (hg_l2 : Summable fun k ↦ ‖g k‖ ^ 2)
    (hg_gs : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h (s + 1) k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h (s + 1) k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ^ 2 ≤
      C ^ 2 * (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k * ‖g k‖ ^ 2) := by
  set c := convect3DCoeff L₁ L₂ h uh u3 g
  have hc_l2 : Summable fun k ↦ ‖c k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le s) hc_hs
  have hg_f1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ ?_) hg_gs
    have hge : 1 ≤ modeWeight L₁ L₂ h (s + 1) k := by
      simpa only [modeWeight_def, pow_zero] using
        modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (Nat.zero_le (s + 1)) k
    have hfn : 0 ≤ modeFreqSq L₁ L₂ h k := modeFreqSq_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hge hfn, sq_nonneg ‖g k‖]
  have hl2_zero := tsum_convect3DCoeff_re_mul_conj_eq_zero huh_herm hu3_herm hdiv huh_l1 hu3_l1
    hg_l2 hg_f1
  have hl2_s : Summable fun k ↦ (c k * starRingEnd ℂ (g k)).re := by
    refine Summable.of_norm_bounded ((hc_l2.add hg_l2).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(c k * starRingEnd ℂ (g k)).re| ≤ ‖c k‖ * ‖g k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    nlinarith [sq_nonneg (‖c k‖ - ‖g k‖)]
  let u : Mode3 → ℝ := fun k ↦ C * Real.sqrt (modeWeight L₁ L₂ h s k) * ‖c k‖
  let v : Mode3 → ℝ :=
    fun k ↦ Real.sqrt (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k) * ‖g k‖
  have hu_sq : (fun k ↦ u k ^ 2) = fun k ↦ C ^ 2 * (modeWeight L₁ L₂ h s k * ‖c k‖ ^ 2) :=
    funext fun k ↦ by
      dsimp only [u]; rw [mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos s k).le]; ring
  have hv_sq : (fun k ↦ v k ^ 2) =
      fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k * ‖g k‖ ^ 2 := funext fun k ↦ by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos (s + 1) k).le)]
  obtain ⟨huv_s, huv_sq⟩ := sq_tsum_mul_le_tsum_sq_mul_tsum_sq (hu_sq ▸ hc_hs.mul_left (C ^ 2))
    (hv_sq ▸ hg_gs)
  have hsub_pt : ∀ k, ‖(modeWeight L₁ L₂ h (s + 1) k - 1) * (c k * starRingEnd ℂ (g k)).re‖ ≤
      u k * v k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hre : |(c k * starRingEnd ℂ (g k)).re| ≤ ‖c k‖ * ‖g k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    have hw_nn : 0 ≤ modeWeight L₁ L₂ h (s + 1) k - 1 := by
      have hge : 1 ≤ modeWeight L₁ L₂ h (s + 1) k := by
        simpa only [modeWeight_def, pow_zero] using
          modeWeight_mono_order (L₁ := L₁) (L₂ := L₂) (h := h) (Nat.zero_le (s + 1)) k
      linarith
    have hw_le : |modeWeight L₁ L₂ h (s + 1) k - 1| ≤
        C * Real.sqrt (modeWeight L₁ L₂ h s k) *
          Real.sqrt (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k) := by
      rw [abs_of_nonneg hw_nn]
      have hrhs : (C * Real.sqrt (modeWeight L₁ L₂ h s k) *
          Real.sqrt (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k)) ^ 2 =
          C ^ 2 * modeWeight L₁ L₂ h s k *
            (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos s k).le,
          Real.sq_sqrt (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos (s + 1) k).le)]
      exact (Real.sqrt_sq hw_nn ▸ Real.sqrt_le_sqrt (hrhs ▸ hwt k)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hmul := mul_le_mul hw_le hre (abs_nonneg _) (by positivity)
    dsimp only [u, v]; linarith only [hmul]
  have hsub_s := Summable.of_norm_bounded huv_s hsub_pt
  have hsplit : (fun k ↦ modeWeight L₁ L₂ h (s + 1) k * (c k * starRingEnd ℂ (g k)).re) =
      fun k ↦ (modeWeight L₁ L₂ h (s + 1) k - 1) * (c k * starRingEnd ℂ (g k)).re +
        (c k * starRingEnd ℂ (g k)).re := funext fun k ↦ by ring
  have hws := hsplit ▸ hsub_s.add hl2_s
  refine ⟨hws, ?_⟩
  have heq : (∑' k : Mode3, modeWeight L₁ L₂ h (s + 1) k * (c k * starRingEnd ℂ (g k)).re) =
      ∑' k : Mode3, (modeWeight L₁ L₂ h (s + 1) k - 1) * (c k * starRingEnd ℂ (g k)).re := by
    rw [hsplit, hsub_s.tsum_add hl2_s, hl2_zero, add_zero]
  rw [heq]
  have habs : |∑' k : Mode3, (modeWeight L₁ L₂ h (s + 1) k - 1) * (c k * starRingEnd ℂ (g k)).re| ≤
      ∑' k : Mode3, u k * v k := by
    have h1 := norm_tsum_le_tsum_norm hsub_s.norm
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hsub_s.norm.tsum_le_tsum hsub_pt huv_s)
  have hsq1 : (∑' k : Mode3, (modeWeight L₁ L₂ h (s + 1) k - 1) *
        (c k * starRingEnd ℂ (g k)).re) ^ 2 ≤ (∑' k : Mode3, u k * v k) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hu_sq, hv_sq, tsum_mul_left] at huv_sq
  exact hsq1.trans huv_sq

/-- Weighted $H^2$ convection inner-product bound via $W_2 = 1 + (W_2 - 1)$ and $L^2$
skew-symmetry:
$\bigl(\sum_k W_2(k)\,\mathrm{Re}((u \cdot \nabla g)_k \overline{g_k})\bigr)^2 \le
4 \|(u \cdot \nabla) g\|_{H^1}^2 \|\nabla g\|_{H^2}^2$. -/
theorem convect3DCoeff_w2_inner_sq_le {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hdiv : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_l1 : ∀ i, Summable fun k ↦ ‖uh i k‖)
    (hu3_l1 : Summable fun k ↦ ‖u3 k‖)
    (hc_h1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2)
    (hg_l2 : Summable fun k ↦ ‖g k‖ ^ 2)
    (hg_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ^ 2 ≤
      4 * (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    convect3DCoeff_ws_inner_sq_le (C := 2) (by norm_num) 1
      (fun k ↦ by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        modeWeight_two_sub_one_sq_le L₁ L₂ h k)
      huh_herm hu3_herm hdiv huh_l1 hu3_l1 hc_h1 hg_l2 hg_g2

/-- Weighted $H^3$ convection inner-product bound via $W_3 = 1 + (W_3 - 1)$ and $L^2$
skew-symmetry:
$\bigl(\sum_k W_3(k)\,\mathrm{Re}((u \cdot \nabla g)_k \overline{g_k})\bigr)^2 \le
9 \|(u \cdot \nabla) g\|_{H^2}^2 \|\nabla g\|_{H^3}^2$. -/
theorem convect3DCoeff_w3_inner_sq_le {L₁ L₂ h : ℝ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hdiv : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_l1 : ∀ i, Summable fun k ↦ ‖uh i k‖)
    (hu3_l1 : Summable fun k ↦ ‖u3 k‖)
    (hc_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2)
    (hg_l2 : Summable fun k ↦ ‖g k‖ ^ 2)
    (hg_g3 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 3 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 3 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ^ 2 ≤
      9 * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) := by
  simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
    convect3DCoeff_ws_inner_sq_le (C := 3) (by norm_num) 2
      (fun k ↦ by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
        modeWeight_three_sub_one_sq_le L₁ L₂ h k)
      huh_herm hu3_herm hdiv huh_l1 hu3_l1 hc_h2 hg_l2 hg_g3

private lemma abs_modeWeight_one_sub_le (L₁ L₂ h : ℝ) (k m : Mode3) :
    |modeWeight L₁ L₂ h 1 k - modeWeight L₁ L₂ h 1 (k - m)| ≤
      modeFreqSq L₁ L₂ h m +
        2 * Real.sqrt (modeFreqSq L₁ L₂ h m) * Real.sqrt (modeFreqSq L₁ L₂ h (k - m)) := by
  have hcoord : ∀ r : Fin 3,
      modeFreq L₁ L₂ h k r = modeFreq L₁ L₂ h m r + modeFreq L₁ L₂ h (k - m) r := fun r ↦ by
    have hk : k = m + (k - m) := (add_sub_cancel m k).symm
    conv_lhs => rw [hk]
    simp only [modeFreq_def, Pi.add_apply, Int.cast_add]; ring
  have hdiff : modeWeight L₁ L₂ h 1 k - modeWeight L₁ L₂ h 1 (k - m) =
      modeFreqSq L₁ L₂ h m +
        2 * ∑ r : Fin 3, modeFreq L₁ L₂ h m r * modeFreq L₁ L₂ h (k - m) r := by
    simp only [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three, hcoord]; ring
  have hcs_sq : (∑ r : Fin 3, modeFreq L₁ L₂ h m r * modeFreq L₁ L₂ h (k - m) r) ^ 2 ≤
      modeFreqSq L₁ L₂ h m * modeFreqSq L₁ L₂ h (k - m) := by
    simpa only [modeFreqSq_def] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (modeFreq L₁ L₂ h m) (modeFreq L₁ L₂ h (k - m))
  have hcs : |∑ r : Fin 3, modeFreq L₁ L₂ h m r * modeFreq L₁ L₂ h (k - m) r| ≤
      Real.sqrt (modeFreqSq L₁ L₂ h m) * Real.sqrt (modeFreqSq L₁ L₂ h (k - m)) := by
    rw [← Real.sqrt_mul (modeFreqSq_nonneg m), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs_sq
  rw [hdiff]
  have htri := abs_add_le (modeFreqSq L₁ L₂ h m)
    (2 * ∑ r : Fin 3, modeFreq L₁ L₂ h m r * modeFreq L₁ L₂ h (k - m) r)
  rw [abs_of_nonneg (modeFreqSq_nonneg m), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  linarith only [htri, hcs]

private lemma fourierConv_w1_comm_l2_bound {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) {f g : Mode3 → ℂ} (j : Fin 3)
    (hf_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2)
    (hf_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2)
    (hg_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    let w1h : Mode3 → ℂ := fun k ↦ (modeWeight L₁ L₂ h 1 k : ℂ) * fourierDerivCoeff L₁ L₂ h j g k
    let comm : Mode3 → ℂ := fun k ↦
      (modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k -
        fourierConv f w1h k
    Summable (fun k ↦ ‖comm k‖ ^ 2) ∧
    (∑' k : Mode3, ‖comm k‖ ^ 2) ≤
      10 * sobolevConst L₁ L₂ h *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
  intro w1h comm
  set dh := fourierDerivCoeff L₁ L₂ h j g
  obtain ⟨hdh_h2, hdh_h2_le⟩ := fourierDerivCoeff_modeWeight_le 2 j hg_g2
  have hdh_l1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hdh_h2
  have hdh_l2 : Summable fun k ↦ ‖dh k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) hdh_h2
  have hw1h_l2 : Summable fun k ↦ ‖w1h k‖ ^ 2 := hdh_h2.congr fun k ↦ by
    dsimp only [w1h, dh]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeWeight_pos 1 k).le, mul_pow]
    simp only [modeWeight_def, pow_one]
  have hfl1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hf_h2
  have hfq_le_w2 : ∀ m : Mode3, modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 2 m := fun m ↦
    (show modeFreqSq L₁ L₂ h m ≤ modeWeight L₁ L₂ h 1 m by
      simp only [modeWeight_def, pow_one]; linarith).trans
      (modeWeight_mono_order (by decide : 1 ≤ 2) m)
  let uf1 : Mode3 → ℝ := fun m ↦ modeFreqSq L₁ L₂ h m * ‖f m‖
  have huf1_l2_pt : ∀ m, uf1 m ^ 2 ≤ modeFreqSq L₁ L₂ h m * modeWeight L₁ L₂ h 2 m * ‖f m‖ ^ 2 := by
    intro m; dsimp only [uf1]; rw [mul_pow]
    have hfn : 0 ≤ modeFreqSq L₁ L₂ h m := modeFreqSq_nonneg m
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfq_le_w2 m) hfn)
      (sq_nonneg ‖f m‖)
    ring_nf at hm ⊢; linarith only [hm]
  have huf1_l2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) huf1_l2_pt hf_g2
  let ff2 : Mode3 → ℂ := fun m ↦ (Real.sqrt (modeFreqSq L₁ L₂ h m) : ℂ) * f m
  have hff2_h2_eq : (fun m ↦ modeWeight L₁ L₂ h 2 m * ‖ff2 m‖ ^ 2) =
      fun m ↦ modeFreqSq L₁ L₂ h m * modeWeight L₁ L₂ h 2 m * ‖f m‖ ^ 2 := funext fun m ↦ by
    dsimp only [ff2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (modeFreqSq_nonneg m)]; ring
  have hff2_h2 : Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖ff2 m‖ ^ 2 := hff2_h2_eq ▸ hf_g2
  have hff2_l1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hff2_h2
  have hff2_norm : ∀ m, ‖ff2 m‖ = Real.sqrt (modeFreqSq L₁ L₂ h m) * ‖f m‖ := fun m ↦ by
    dsimp only [ff2]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  let vd2 : Mode3 → ℝ := fun n ↦ Real.sqrt (modeFreqSq L₁ L₂ h n) * ‖dh n‖
  have hvd2_l2_pt : ∀ n, vd2 n ^ 2 ≤ modeFreqSq L₁ L₂ h n * modeWeight L₁ L₂ h 2 n * ‖g n‖ ^ 2 := by
    intro n; dsimp only [vd2, dh]
    rw [mul_pow, Real.sq_sqrt (modeFreqSq_nonneg n), norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hfn : 0 ≤ modeFreqSq L₁ L₂ h n := modeFreqSq_nonneg n
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((modeFreq_sq_le_modeFreqSq (L₁ := L₁) (L₂ := L₂) (h := h) j n).trans (hfq_le_w2 n)) hfn)
      (sq_nonneg ‖g n‖)
    ring_nf at hmul ⊢; linarith only [hmul]
  have hvd2_l2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hvd2_l2_pt hg_g2
  obtain ⟨hc1_s, hc1_sum, hc1_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun m ↦ mul_nonneg (modeFreqSq_nonneg m) (norm_nonneg _))
    hdh_l1 huf1_l2
  obtain ⟨hc2_s, hc2_sum, hc2_le⟩ := summable_and_tsum_sq_conv_nonneg_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hff2_l1 hvd2_l2
  have hpt : ∀ k : Mode3, ‖comm k‖ ^ 2 ≤
      2 * (∑' m : Mode3, ‖dh m‖ * uf1 (k - m)) ^ 2 +
        8 * (∑' m : Mode3, ‖ff2 m‖ * vd2 (k - m)) ^ 2 := fun k ↦ by
    have hsA := (summable_and_tsum_sq_fourierConv_l1_l2 hfl1 hdh_l2).1 k
    have hsB := (summable_and_tsum_sq_fourierConv_l1_l2 hfl1 hw1h_l2).1 k
    have hcomm_eq : comm k = ∑' m : Mode3,
        (((modeWeight L₁ L₂ h 1 k - modeWeight L₁ L₂ h 1 (k - m) : ℝ) : ℂ) *
          (f m * dh (k - m))) := by
      dsimp only [comm, w1h]; rw [fourierConv_def, fourierConv_def, ← tsum_mul_left,
        ← (hsA.mul_left _).tsum_sub hsB]
      exact tsum_congr fun m ↦ by push_cast; ring
    have hcomm_s : Summable fun m : Mode3 ↦
        ((modeWeight L₁ L₂ h 1 k - modeWeight L₁ L₂ h 1 (k - m) : ℝ) : ℂ) * (f m * dh (k - m)) := by
      refine ((hsA.mul_left (modeWeight L₁ L₂ h 1 k : ℂ)).sub hsB).congr fun m ↦ ?_
      dsimp only [w1h]; push_cast; ring
    obtain ⟨hsum1, hswap1⟩ := subLeft_swap_mul k uf1 (fun m ↦ ‖dh m‖) (hc1_s k)
    have hnorm_le : ‖comm k‖ ≤ (∑' m : Mode3, ‖dh m‖ * uf1 (k - m)) +
        2 * ∑' m : Mode3, ‖ff2 m‖ * vd2 (k - m) := by
      rw [hcomm_eq]
      have h1 := norm_tsum_le_tsum_norm hcomm_s.norm
      have hdom := hsum1.add ((hc2_s k).mul_left 2)
      have h2 := hcomm_s.norm.tsum_le_tsum (fun m ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hab := abs_modeWeight_one_sub_le L₁ L₂ h k m
        have hm := mul_le_mul_of_nonneg_right hab
          (mul_nonneg (norm_nonneg (f m)) (norm_nonneg (dh (k - m))))
        rw [hff2_norm m]; dsimp only [uf1, vd2]; ring_nf at hm ⊢; linarith only [hm]) hdom
      rw [hsum1.tsum_add ((hc2_s k).mul_left 2), tsum_mul_left, hswap1] at h2
      exact h1.trans h2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    set A := ∑' m : Mode3, ‖dh m‖ * uf1 (k - m)
    set B := ∑' m : Mode3, ‖ff2 m‖ * vd2 (k - m)
    nlinarith [sq_nonneg (A - 2 * B)]
  have hdom := (hc1_sum.mul_left 2).add (hc2_sum.mul_left 8)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpt hdom
  rw [(hc1_sum.mul_left 2).tsum_add (hc2_sum.mul_left 8), tsum_mul_left, tsum_mul_left] at hle
  set FG := ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2
  set GG := ∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2
  have hFG_nn : 0 ≤ FG :=
    tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
      (sq_nonneg _)
  have hGG_nn : 0 ≤ GG :=
    tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos 2 k).le)
      (sq_nonneg _)
  have h1a : (∑' m : Mode3, ‖dh m‖) ^ 2 ≤ sobolevConst L₁ L₂ h * GG :=
    (tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hdh_h2).trans
      (mul_le_mul_of_nonneg_left hdh_h2_le (sobolevConst_nonneg L₁ L₂ h))
  have h1 : (∑' k : Mode3, (∑' m : Mode3, ‖dh m‖ * uf1 (k - m)) ^ 2) ≤
      sobolevConst L₁ L₂ h * FG * GG := by
    calc _ ≤ (∑' m : Mode3, ‖dh m‖) ^ 2 * ∑' m : Mode3, uf1 m ^ 2 := hc1_le
      _ ≤ (sobolevConst L₁ L₂ h * GG) * FG :=
          mul_le_mul h1a (huf1_l2.tsum_le_tsum huf1_l2_pt hf_g2) (tsum_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg (sobolevConst_nonneg L₁ L₂ h) hGG_nn)
      _ = _ := by ring
  have h2a : (∑' m : Mode3, ‖ff2 m‖) ^ 2 ≤ sobolevConst L₁ L₂ h * FG := by
    have := tsum_norm_sq_le_sobolevConst_mul hL₁ hL₂ hh hff2_h2; rwa [hff2_h2_eq] at this
  have h2 : (∑' k : Mode3, (∑' m : Mode3, ‖ff2 m‖ * vd2 (k - m)) ^ 2) ≤
      sobolevConst L₁ L₂ h * FG * GG := by
    calc _ ≤ (∑' m : Mode3, ‖ff2 m‖) ^ 2 * ∑' n : Mode3, vd2 n ^ 2 := hc2_le
      _ ≤ (sobolevConst L₁ L₂ h * FG) * GG :=
          mul_le_mul h2a (hvd2_l2.tsum_le_tsum hvd2_l2_pt hg_g2) (tsum_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg (sobolevConst_nonneg L₁ L₂ h) hFG_nn)
      _ = _ := by ring
  linarith only [hle, h1, h2]

/-- $W_1$-commutator estimate for the linear cross-term $\langle W_2 (u \cdot \nabla g), g\rangle$:
for any Hermitian 3D divergence-free velocity $(u_h, u_3) \in H^2$ with $\nabla (u_h, u_3) \in H^2$
and any $g \in H^2$ with $\nabla g \in H^2$,
$\bigl(\sum_k W_2(k)\,\mathrm{Re}((u \cdot \nabla g)_k \overline{g_k})\bigr)^2 \le
30 S \|\nabla u\|_{H^2}^2 \|\nabla g\|_{H^2}^2 \|g\|_{H^2}^2$. -/
theorem convect3DCoeff_w1_comm_sq_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hdiv : ∀ k, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k + (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k +
      (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_h2 : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (huh_g2 : ∀ i, Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg_h2 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2)
    (hg_g2 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
      (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) ^ 2 ≤
      30 * sobolevConst L₁ L₂ h *
        ((∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
  let G : Mode3 → ℂ := fun k ↦ (modeWeight L₁ L₂ h 1 k : ℂ) * g k
  have hG_l2_eq : (fun k ↦ ‖G k‖ ^ 2) = fun k ↦ modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 :=
    funext fun k ↦ by
      dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (modeWeight_pos 1 k).le, mul_pow]
      simp only [modeWeight_def, pow_one]
  have hG_f1_eq : (fun k ↦ modeFreqSq L₁ L₂ h k * ‖G k‖ ^ 2) =
      fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 :=
    funext fun k ↦ by rw [show ‖G k‖ ^ 2 = modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 from
      congrFun hG_l2_eq k]; ring
  have hG_l2 : Summable fun k ↦ ‖G k‖ ^ 2 := hG_l2_eq ▸ hg_h2
  have hG_f1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖G k‖ ^ 2 := hG_f1_eq ▸ hg_g2
  have hcG_l2 := (convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh huh_h2 hu3_h2 hG_f1).1
  have hcG_zero : (∑' k : Mode3, (convect3DCoeff L₁ L₂ h uh u3 G k * starRingEnd ℂ (G k)).re) = 0 :=
    tsum_convect3DCoeff_re_mul_conj_eq_zero huh_herm hu3_herm hdiv
      (fun i ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (huh_h2 i))
      (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hu3_h2) hG_l2 hG_f1
  have hcG_s : Summable fun k ↦ (convect3DCoeff L₁ L₂ h uh u3 G k * starRingEnd ℂ (G k)).re := by
    refine Summable.of_norm_bounded ((hcG_l2.add hG_l2).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(convect3DCoeff L₁ L₂ h uh u3 G k * starRingEnd ℂ (G k)).re| ≤
        ‖convect3DCoeff L₁ L₂ h uh u3 G k‖ * ‖G k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    nlinarith [sq_nonneg (‖convect3DCoeff L₁ L₂ h uh u3 G k‖ - ‖G k‖)]
  have hb0 := fourierConv_w1_comm_l2_bound hL₁ hL₂ hh 0 (huh_h2 0) (huh_g2 0) hg_g2
  have hb1 := fourierConv_w1_comm_l2_bound hL₁ hL₂ hh 1 (huh_h2 1) (huh_g2 1) hg_g2
  have hb2 := fourierConv_w1_comm_l2_bound hL₁ hL₂ hh 2 hu3_h2 hu3_g2 hg_g2
  let C : Mode3 → ℂ := fun k ↦
    (modeWeight L₁ L₂ h 1 k : ℂ) * convect3DCoeff L₁ L₂ h uh u3 g k -
      convect3DCoeff L₁ L₂ h uh u3 G k
  have hC_eq : ∀ k, C k =
      ((modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k -
        fourierConv (uh 0) (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
          fourierDerivCoeff L₁ L₂ h 0 g m) k) +
      ((modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k -
        fourierConv (uh 1) (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
          fourierDerivCoeff L₁ L₂ h 1 g m) k) +
      ((modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k -
        fourierConv u3 (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
          fourierDerivCoeff L₁ L₂ h 2 g m) k) := fun k ↦ by
    have hdG : ∀ j : Fin 3, fourierDerivCoeff L₁ L₂ h j G =
        fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) * fourierDerivCoeff L₁ L₂ h j g m := fun j ↦
      funext fun m ↦ by dsimp only [G]; simp only [fourierDerivCoeff_def]; ring
    dsimp only [C]; rw [convect3DCoeff_def, convect3DCoeff_def, hdG 0, hdG 1, hdG 2]; ring
  have hC_pt : ∀ k, ‖C k‖ ^ 2 ≤
      3 * (‖(modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k -
            fourierConv (uh 0) (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
              fourierDerivCoeff L₁ L₂ h 0 g m) k‖ ^ 2 +
          ‖(modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k -
            fourierConv (uh 1) (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
              fourierDerivCoeff L₁ L₂ h 1 g m) k‖ ^ 2 +
          ‖(modeWeight L₁ L₂ h 1 k : ℂ) * fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k -
            fourierConv u3 (fun m ↦ (modeWeight L₁ L₂ h 1 m : ℂ) *
              fourierDerivCoeff L₁ L₂ h 2 g m) k‖ ^ 2) := fun k ↦ by
    rw [hC_eq k]; exact norm_add3_sq_le _ _ _
  have hC_dom := ((hb0.1.add hb1.1).add hb2.1).mul_left 3
  have hC_l2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hC_pt hC_dom
  have hC_le : (∑' k : Mode3, ‖C k‖ ^ 2) ≤
      30 * sobolevConst L₁ L₂ h *
        ((∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
    have hle := hC_l2.tsum_le_tsum hC_pt hC_dom
    rw [tsum_mul_left, (hb0.1.add hb1.1).tsum_add hb2.1, hb0.1.tsum_add hb1.1] at hle
    linarith only [hle, hb0.2, hb1.2, hb2.2]
  obtain ⟨hCG_norm_s, hCG_cs⟩ := sq_tsum_mul_le_tsum_sq_mul_tsum_sq hC_l2 hG_l2
  have hCG_s : Summable fun k ↦ (C k * starRingEnd ℂ (G k)).re := by
    refine Summable.of_norm_bounded hCG_norm_s fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
  have hident : (fun k ↦ modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) =
      fun k ↦ (C k * starRingEnd ℂ (G k)).re +
        (convect3DCoeff L₁ L₂ h uh u3 G k * starRingEnd ℂ (G k)).re := funext fun k ↦ by
    have h1 : C k * starRingEnd ℂ (G k) + convect3DCoeff L₁ L₂ h uh u3 G k * starRingEnd ℂ (G k) =
        ((modeWeight L₁ L₂ h 2 k : ℝ) : ℂ) *
          (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)) := by
      dsimp only [C, G]; rw [map_mul, Complex.conj_ofReal]
      have hw : (modeWeight L₁ L₂ h 2 k : ℂ) =
          (modeWeight L₁ L₂ h 1 k : ℂ) * (modeWeight L₁ L₂ h 1 k : ℂ) := by
        simp only [modeWeight_def, pow_one]; push_cast; ring
      rw [hw]; ring
    have hre := congrArg Complex.re h1
    rw [Complex.add_re, Complex.re_ofReal_mul] at hre
    exact hre.symm
  have hw2_s := hident ▸ hCG_s.add hcG_s
  refine ⟨hw2_s, ?_⟩
  have heq : (∑' k : Mode3, modeWeight L₁ L₂ h 2 k *
        (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) =
      ∑' k : Mode3, (C k * starRingEnd ℂ (G k)).re := by
    rw [hident, hCG_s.tsum_add hcG_s, hcG_zero, add_zero]
  rw [heq]
  have habs : |∑' k : Mode3, (C k * starRingEnd ℂ (G k)).re| ≤ ∑' k : Mode3, ‖C k‖ * ‖G k‖ := by
    have h1 := norm_tsum_le_tsum_norm hCG_s.norm
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hCG_s.norm.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])) hCG_norm_s)
  have hsq1 : (∑' k : Mode3, (C k * starRingEnd ℂ (G k)).re) ^ 2 ≤
      (∑' k : Mode3, ‖C k‖ * ‖G k‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hG_l2_eq] at hCG_cs
  exact (hsq1.trans hCG_cs).trans (mul_le_mul_of_nonneg_right hC_le
    (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))

/-- Spectral baroclinic $H^s$ gradient estimate: for any order `s : ℕ`,
$\|\mathrm{baroclinic}(u)\|_{H^s}^2 \le h^2 \|\nabla u\|_{H^s}^2$. -/
theorem baroclinic_modeWeight_le_grad {L₁ L₂ h : ℝ} (hh : 0 < h) (s : ℕ)
    {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i : Fin 2,
      Summable fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖u i k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h s k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ∧
    (∑' k : Mode3, modeWeight L₁ L₂ h s k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ≤
      h ^ 2 * ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖u i k‖ ^ 2 := by
  have hpt : ∀ k : Mode3, modeWeight L₁ L₂ h s k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 ≤
      h ^ 2 * (modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖u 0 k‖ ^ 2 +
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k * ‖u 1 k‖ ^ 2) := fun k ↦ by
    have hm := mul_le_mul_of_nonneg_left
      (baroclinicCoeff_norm_sq_le (L₁ := L₁) (L₂ := L₂) hh u k)
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) s k).le
    linarith only [hm]
  have hdom := ((hu 0).add (hu 1)).mul_left (h ^ 2)
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _)) hpt hdom
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, (hu 0).tsum_add (hu 1)] at hle
  rw [Fin.sum_univ_two]; exact hle

/-- Spectral baroclinic gradient estimate:
$\|\nabla \mathrm{baroclinic}(u)\|_{H^s}^2 \le h^2 \|\nabla u\|_{H^{s+1}}^2$. -/
theorem baroclinic_grad_modeWeight_le {L₁ L₂ h : ℝ} (hh : 0 < h) (s : ℕ)
    {u : Fin 2 → Mode3 → ℂ}
    (hu : ∀ i : Fin 2, Summable fun k ↦
      modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k * ‖u i k‖ ^ 2) :
    Summable (fun k ↦ modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
      ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ∧
    (∑' k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
      ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2) ≤
      h ^ 2 * ∑ i : Fin 2, ∑' k : Mode3,
        modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h (s + 1) k * ‖u i k‖ ^ 2 := by
  obtain ⟨hs1, hle1⟩ := baroclinic_modeWeight_le_grad hh (s + 1) hu
  have hpt : ∀ k : Mode3, modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k *
        ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 ≤
      modeWeight L₁ L₂ h (s + 1) k * ‖baroclinicCoeff L₁ L₂ h u k‖ ^ 2 := fun k ↦ by
    have hms : modeFreqSq L₁ L₂ h k * modeWeight L₁ L₂ h s k ≤ modeWeight L₁ L₂ h (s + 1) k := by
      rw [modeWeight_def, modeWeight_def, pow_succ]
      have hfq := modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k
      have hm := mul_le_mul_of_nonneg_left (show modeFreqSq L₁ L₂ h k ≤ 1 + modeFreqSq L₁ L₂ h k
        by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + modeFreqSq L₁ L₂ h k) s)
      linarith only [hm]
    exact mul_le_mul_of_nonneg_right hms (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (modeFreqSq_nonneg k) (modeWeight_pos s k).le) (sq_nonneg _))
    hpt hs1
  exact ⟨hs, (hs.tsum_le_tsum hpt hs1).trans hle1⟩

end AnisotropicConvectBounds

end TauCeti.PDE

end

end
