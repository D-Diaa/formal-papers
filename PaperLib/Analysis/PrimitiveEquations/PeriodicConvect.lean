module

public import PaperLib.Analysis.PDE.PrimitiveEquations.PeriodicGalerkin
public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicSobolev

/-!
# Spectral Viscous, Coriolis, Barotropic Leray, and 3D Convection Operators

This module defines the shared spectral PDE building blocks on periodic boxes
$\Omega = (0, L_1) \times (0, L_2) \times (-h, h)$ used across the 3D viscous primitive equations,
the $\varepsilon$-anisotropic 3D Navier–Stokes system, and the shifted advection-diffusion equation:

* `anisoViscCoeff`: anisotropic viscous multiplier $\nu_1 \xi_0^2 + \nu_2 \xi_1^2 + \nu_3 \xi_2^2$.
* `coriolisCoeff`: horizontal Coriolis coupling $(-\gamma a_1, \gamma a_0)$ and exact energy
  cancellation `coriolisCoeff_inner_re_eq_zero`.
* `pePressureCoeff` and `leray2D`: barotropic surface-pressure multiplier and 2D orthogonal Leray
  projector on $k_2 = 0$ modes.
* `convect3DCoeff`: spectral 3D directional convection $((\mathbf{u}_h, u_3) \cdot \nabla) g$,
  symmetry transformations under conjugation and vertical reflection, $H^2$ and $L^2$ bounds,
  exact $L^2$ skew-symmetry `tsum_convect3DCoeff_re_mul_conj_eq_zero` for divergence-free velocity,
  and Fourier-coefficient bridges to physical-space `weakConvect3D` and `weakAnisotropicLaplacian`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Frequency symmetries and anisotropic viscous multiplier -/

section ViscousAndCoriolis

/-- Anisotropic viscous multiplier `ν₁ ξ₀² + ν₂ ξ₁² + ν₃ ξ₂²` on Fourier mode `k`. -/
def anisoViscCoeff (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) (k : Mode3) : ℝ :=
  ν₁ * modeFreq L₁ L₂ h k 0 ^ 2 + ν₂ * modeFreq L₁ L₂ h k 1 ^ 2 +
    ν₃ * modeFreq L₁ L₂ h k 2 ^ 2

@[simp] theorem anisoViscCoeff_def (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) (k : Mode3) :
    anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k =
      ν₁ * modeFreq L₁ L₂ h k 0 ^ 2 + ν₂ * modeFreq L₁ L₂ h k 1 ^ 2 +
        ν₃ * modeFreq L₁ L₂ h k 2 ^ 2 := rfl

theorem modeFreq_vertReflect_zero (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreq L₁ L₂ h (modeVertReflect k) 0 = modeFreq L₁ L₂ h k 0 := by
  rw [modeFreq_def, modeFreq_def, modeVertReflect_zero]

theorem modeFreq_vertReflect_one (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreq L₁ L₂ h (modeVertReflect k) 1 = modeFreq L₁ L₂ h k 1 := by
  rw [modeFreq_def, modeFreq_def, modeVertReflect_one]

theorem modeFreq_vertReflect_two (L₁ L₂ h : ℝ) (k : Mode3) :
    modeFreq L₁ L₂ h (modeVertReflect k) 2 = -modeFreq L₁ L₂ h k 2 := by
  rw [modeFreq_def, modeFreq_def, modeVertReflect_two, Int.cast_neg]; ring

theorem anisoViscCoeff_neg (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) (k : Mode3) :
    anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (-k) = anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k := by
  simp only [anisoViscCoeff_def, modeFreq_neg, neg_sq]

theorem anisoViscCoeff_vertReflect (ν₁ ν₂ ν₃ L₁ L₂ h : ℝ) (k : Mode3) :
    anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h (modeVertReflect k) = anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k := by
  simp only [anisoViscCoeff_def, modeFreq_vertReflect_zero, modeFreq_vertReflect_one,
    modeFreq_vertReflect_two, neg_sq]

theorem anisoViscCoeff_nonneg {ν₁ ν₂ ν₃ : ℝ} (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hν₃ : 0 ≤ ν₃)
    (L₁ L₂ h : ℝ) (k : Mode3) : 0 ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k := by
  rw [anisoViscCoeff_def]; positivity

theorem min_mul_modeFreqSq_le_anisoViscCoeff {ν₁ ν₂ ν₃ : ℝ} (L₁ L₂ h : ℝ) (k : Mode3) :
    min ν₁ (min ν₂ ν₃) * modeFreqSq L₁ L₂ h k ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k := by
  rw [anisoViscCoeff_def, modeFreqSq_def, Fin.sum_univ_three]
  have h1 : min ν₁ (min ν₂ ν₃) ≤ ν₁ := min_le_left _ _
  have h2 : min ν₁ (min ν₂ ν₃) ≤ ν₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min ν₁ (min ν₂ ν₃) ≤ ν₃ := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
    sq_nonneg (modeFreq L₁ L₂ h k 2)]

theorem anisoViscCoeff_le_max_mul_modeFreqSq {ν₁ ν₂ ν₃ : ℝ} (L₁ L₂ h : ℝ) (k : Mode3) :
    anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k ≤ max ν₁ (max ν₂ ν₃) * modeFreqSq L₁ L₂ h k := by
  rw [anisoViscCoeff_def, modeFreqSq_def, Fin.sum_univ_three]
  have h1 : ν₁ ≤ max ν₁ (max ν₂ ν₃) := le_max_left _ _
  have h2 : ν₂ ≤ max ν₁ (max ν₂ ν₃) := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ν₃ ≤ max ν₁ (max ν₂ ν₃) := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1),
    sq_nonneg (modeFreq L₁ L₂ h k 2)]

/-- Spectral horizontal Coriolis operator `(-γ a₁, γ a₀)`. -/
def coriolisCoeff (γ : ℝ) (a : Fin 2 → Mode3 → ℂ) (i : Fin 2) (k : Mode3) : ℂ :=
  if i = 0 then -(γ : ℂ) * a 1 k else (γ : ℂ) * a 0 k

@[simp] theorem coriolisCoeff_zero (γ : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    coriolisCoeff γ a 0 k = -(γ : ℂ) * a 1 k := rfl

@[simp] theorem coriolisCoeff_one (γ : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    coriolisCoeff γ a 1 k = (γ : ℂ) * a 0 k := rfl

theorem coriolisCoeff_herm (γ : ℝ) {a : Fin 2 → Mode3 → ℂ}
    (ha : ∀ i k, a i (-k) = starRingEnd ℂ (a i k)) (i : Fin 2) (k : Mode3) :
    coriolisCoeff γ a i (-k) = starRingEnd ℂ (coriolisCoeff γ a i k) := by
  fin_cases i <;> simp [ha]

theorem coriolisCoeff_even (γ : ℝ) {a : Fin 2 → Mode3 → ℂ}
    (ha : ∀ i k, a i (modeVertReflect k) = a i k) (i : Fin 2) (k : Mode3) :
    coriolisCoeff γ a i (modeVertReflect k) = coriolisCoeff γ a i k := by
  fin_cases i <;> simp [ha]

theorem coriolisCoeff_inner_re_eq_zero (γ : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    ∑ i : Fin 2, (coriolisCoeff γ a i k * starRingEnd ℂ (a i k)).re = 0 := by
  rw [Fin.sum_univ_two]
  simp only [coriolisCoeff_zero, coriolisCoeff_one, neg_mul, Complex.neg_re, mul_assoc]
  have hconj : ((γ : ℂ) * (a 0 k * starRingEnd ℂ (a 1 k))).re =
      ((γ : ℂ) * (a 1 k * starRingEnd ℂ (a 0 k))).re := by
    have h1 := Complex.conj_re ((γ : ℂ) * (a 1 k * starRingEnd ℂ (a 0 k)))
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply] at h1
    rw [← h1]
    congr 1; ring
  linarith

theorem coriolisCoeff_norm_sq (γ : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    ∑ i : Fin 2, ‖coriolisCoeff γ a i k‖ ^ 2 = γ ^ 2 * (‖a 0 k‖ ^ 2 + ‖a 1 k‖ ^ 2) := by
  rw [Fin.sum_univ_two]
  simp only [coriolisCoeff_zero, coriolisCoeff_one, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end ViscousAndCoriolis

/-! ### 2. Barotropic surface pressure and 2D Leray projector -/

section BarotropicLeray

/-- Barotropic surface pressure Fourier coefficient enforcing `ξ₀ v₀ + ξ₁ v₁ = 0` on `k 2 = 0`. -/
def pePressureCoeff (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) : ℂ :=
  if k 2 = 0 ∧ modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 ≠ 0 then
    (Complex.I / ((modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 : ℝ) : ℂ)) *
      ((modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1)
  else 0

@[simp] theorem pePressureCoeff_of_ne_zero (L₁ L₂ h : ℝ) {k : Mode3} (hk : k 2 ≠ 0)
    (v : Fin 2 → ℂ) : pePressureCoeff L₁ L₂ h k v = 0 := by
  unfold pePressureCoeff; simp [hk]

@[simp] theorem pePressureCoeff_zero (L₁ L₂ h : ℝ) (v : Fin 2 → ℂ) :
    pePressureCoeff L₁ L₂ h 0 v = 0 := by
  unfold pePressureCoeff
  have h0 : modeFreq L₁ L₂ h 0 0 = 0 := by rw [modeFreq_def]; simp
  have h1 : modeFreq L₁ L₂ h 0 1 = 0 := by rw [modeFreq_def]; simp
  simp [h0, h1]

theorem pePressureCoeff_conj (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) :
    pePressureCoeff L₁ L₂ h (-k) (fun j ↦ starRingEnd ℂ (v j)) =
      starRingEnd ℂ (pePressureCoeff L₁ L₂ h k v) := by
  unfold pePressureCoeff
  have hcond : ((-k) 2 = 0 ∧ modeFreq L₁ L₂ h (-k) 0 ^ 2 + modeFreq L₁ L₂ h (-k) 1 ^ 2 ≠ 0) ↔
      (k 2 = 0 ∧ modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 ≠ 0) := by
    simp [modeFreq_neg]
  split_ifs with h1 h2 h2
  · simp only [modeFreq_neg, neg_sq, Complex.ofReal_neg, map_mul, map_div₀, map_add,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · simp

theorem pePressureCoeff_vertReflect (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) :
    pePressureCoeff L₁ L₂ h (modeVertReflect k) v = pePressureCoeff L₁ L₂ h k v := by
  unfold pePressureCoeff
  have hcond : ((modeVertReflect k) 2 = 0 ∧
      modeFreq L₁ L₂ h (modeVertReflect k) 0 ^ 2 +
        modeFreq L₁ L₂ h (modeVertReflect k) 1 ^ 2 ≠ 0) ↔
      (k 2 = 0 ∧ modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 ≠ 0) := by
    simp [modeVertReflect_two, modeFreq_vertReflect_zero, modeFreq_vertReflect_one]
  split_ifs with h1 h2 h2
  · simp only [modeFreq_vertReflect_zero, modeFreq_vertReflect_one]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

theorem pePressureCoeff_herm (L₁ L₂ h : ℝ) {v : Mode3 → Fin 2 → ℂ}
    (hv : ∀ k i, v (-k) i = starRingEnd ℂ (v k i)) (k : Mode3) :
    pePressureCoeff L₁ L₂ h (-k) (v (-k)) = starRingEnd ℂ (pePressureCoeff L₁ L₂ h k (v k)) := by
  have heq : v (-k) = fun j ↦ starRingEnd ℂ (v k j) := funext (hv k)
  rw [heq, pePressureCoeff_conj]

theorem pePressureCoeff_even (L₁ L₂ h : ℝ) {v : Mode3 → Fin 2 → ℂ}
    (hv : ∀ k i, v (modeVertReflect k) i = v k i) (k : Mode3) :
    pePressureCoeff L₁ L₂ h (modeVertReflect k) (v (modeVertReflect k)) =
      pePressureCoeff L₁ L₂ h k (v k) := by
  have heq : v (modeVertReflect k) = v k := funext (hv k)
  rw [heq, pePressureCoeff_vertReflect]

theorem modeFreqSq_mul_norm_pePressureCoeff_sq_le (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) :
    modeFreqSq L₁ L₂ h k * ‖pePressureCoeff L₁ L₂ h k v‖ ^ 2 ≤
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  unfold pePressureCoeff
  split_ifs with hc
  · obtain ⟨hk2, hrne⟩ := hc
    set ξ₀ := modeFreq L₁ L₂ h k 0
    set ξ₁ := modeFreq L₁ L₂ h k 1
    set r : ℝ := ξ₀ ^ 2 + ξ₁ ^ 2
    have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hrne)
    have hξ₂ : modeFreq L₁ L₂ h k 2 = 0 := by rw [modeFreq_def, hk2]; simp
    have hmf : modeFreqSq L₁ L₂ h k = r := by
      rw [modeFreqSq_def, Fin.sum_univ_three, hξ₂]; ring
    have hcs : ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1‖ ^ 2 ≤ r * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      have htri : ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1‖ ≤ |ξ₀| * ‖v 0‖ + |ξ₁| * ‖v 1‖ := by
        calc ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1‖
            ≤ ‖(ξ₀ : ℂ) * v 0‖ + ‖(ξ₁ : ℂ) * v 1‖ := norm_add_le _ _
          _ = |ξ₀| * ‖v 0‖ + |ξ₁| * ‖v 1‖ := by
              simp [Complex.norm_real, Real.norm_eq_abs]
      have hsq : (|ξ₀| * ‖v 0‖ + |ξ₁| * ‖v 1‖) ^ 2 ≤ r * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        nlinarith [sq_nonneg (|ξ₀| * ‖v 1‖ - |ξ₁| * ‖v 0‖), sq_abs ξ₀, sq_abs ξ₁]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    rw [hmf, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, mul_pow, div_pow, one_pow]
    calc r * (1 / r ^ 2 * ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1‖ ^ 2)
        = ‖(ξ₀ : ℂ) * v 0 + (ξ₁ : ℂ) * v 1‖ ^ 2 / r := by field_simp [hr_pos.ne']
      _ ≤ r * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) / r := div_le_div_of_nonneg_right hcs hr_pos.le
      _ = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := mul_div_cancel_left₀ _ hr_pos.ne'
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

theorem norm_pePressureCoeff_sq_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (k : Mode3) (v : Fin 2 → ℂ) :
    ‖pePressureCoeff L₁ L₂ h k v‖ ^ 2 ≤
      (poincareFreqSq L₁ L₂ h)⁻¹ * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  by_cases hk : k = 0
  · subst hk
    simp only [pePressureCoeff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact mul_nonneg (inv_nonneg.mpr (poincareFreqSq_pos hL₁ hL₂ hh).le) (by positivity)
  · have hpoinc := poincareFreqSq_le_modeFreqSq hL₁ hL₂ hh hk
    have hp_pos := poincareFreqSq_pos hL₁ hL₂ hh
    have hmul : poincareFreqSq L₁ L₂ h * ‖pePressureCoeff L₁ L₂ h k v‖ ^ 2 ≤
        ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hpoinc (sq_nonneg _)).trans
        (modeFreqSq_mul_norm_pePressureCoeff_sq_le L₁ L₂ h k v)
    calc ‖pePressureCoeff L₁ L₂ h k v‖ ^ 2
        = (poincareFreqSq L₁ L₂ h)⁻¹ *
            (poincareFreqSq L₁ L₂ h * ‖pePressureCoeff L₁ L₂ h k v‖ ^ 2) := by
          field_simp [hp_pos.ne']
      _ ≤ (poincareFreqSq L₁ L₂ h)⁻¹ * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hp_pos.le)

/-- 2D barotropic Leray projection on Fourier mode `k`: projects `k 2 = 0` modes onto the
horizontal divergence-free subspace and leaves `k 2 ≠ 0` modes unchanged. -/
def leray2D (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  v i + Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * pePressureCoeff L₁ L₂ h k v

@[simp] theorem leray2D_apply (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h k v i =
      v i + Complex.I * (modeFreq L₁ L₂ h k i.castSucc : ℂ) * pePressureCoeff L₁ L₂ h k v := rfl

theorem leray2D_add (L₁ L₂ h : ℝ) (k : Mode3) (v w : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h k (v + w) i = leray2D L₁ L₂ h k v i + leray2D L₁ L₂ h k w i := by
  simp only [leray2D_apply, Pi.add_apply, pePressureCoeff]; split_ifs <;> ring

theorem leray2D_smul (L₁ L₂ h : ℝ) (k : Mode3) (c : ℂ) (v : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h k (c • v) i = c * leray2D L₁ L₂ h k v i := by
  simp only [leray2D_apply, Pi.smul_apply, smul_eq_mul, pePressureCoeff]; split_ifs <;> ring

theorem leray2D_neg (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h k (-v) i = -leray2D L₁ L₂ h k v i := by
  simpa using leray2D_smul L₁ L₂ h k (-1) v i

theorem leray2D_sub (L₁ L₂ h : ℝ) (k : Mode3) (v w : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h k (v - w) i = leray2D L₁ L₂ h k v i - leray2D L₁ L₂ h k w i := by
  rw [sub_eq_add_neg, leray2D_add, leray2D_neg, sub_eq_add_neg]

theorem leray2D_of_div_zero (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ)
    (hv : k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1 = 0)
    (i : Fin 2) : leray2D L₁ L₂ h k v i = v i := by
  simp only [leray2D_apply, pePressureCoeff]
  split_ifs with hc
  · rw [hv hc.1]; ring
  · ring

theorem leray2D_barotropic_div_zero (L₁ L₂ h : ℝ) {k : Mode3} (hk : k 2 = 0) (v : Fin 2 → ℂ) :
    (modeFreq L₁ L₂ h k 0 : ℂ) * leray2D L₁ L₂ h k v 0 +
      (modeFreq L₁ L₂ h k 1 : ℂ) * leray2D L₁ L₂ h k v 1 = 0 := by
  simp only [leray2D_apply, Fin.castSucc_zero, Fin.castSucc_one, pePressureCoeff]
  split_ifs with hc
  · have hrC : ((modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hc.2
    field_simp [hrC]
    push_cast
    linear_combination
      ((modeFreq L₁ L₂ h k 0 : ℂ) * v 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * v 1) *
        ((modeFreq L₁ L₂ h k 0 : ℂ) ^ 2 + (modeFreq L₁ L₂ h k 1 : ℂ) ^ 2) * Complex.I_sq
  · have hr : modeFreq L₁ L₂ h k 0 ^ 2 + modeFreq L₁ L₂ h k 1 ^ 2 = 0 := by
      by_contra hne; exact hc ⟨hk, hne⟩
    have h0 : modeFreq L₁ L₂ h k 0 = 0 := by
      nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)]
    have h1 : modeFreq L₁ L₂ h k 1 = 0 := by
      nlinarith [sq_nonneg (modeFreq L₁ L₂ h k 0), sq_nonneg (modeFreq L₁ L₂ h k 1)]
    simp [h0, h1]

theorem leray2D_conj (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h (-k) (fun j ↦ starRingEnd ℂ (v j)) i =
      starRingEnd ℂ (leray2D L₁ L₂ h k v i) := by
  simp only [leray2D_apply, modeFreq_neg, pePressureCoeff_conj, Complex.ofReal_neg,
    map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem leray2D_vertReflect (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) (i : Fin 2) :
    leray2D L₁ L₂ h (modeVertReflect k) v i = leray2D L₁ L₂ h k v i := by
  simp only [leray2D_apply, pePressureCoeff_vertReflect]
  fin_cases i
  · simp [modeFreq_vertReflect_zero]
  · simp [modeFreq_vertReflect_one]

theorem leray2D_inner_eq (L₁ L₂ h : ℝ) (k : Mode3) (v w : Fin 2 → ℂ)
    (hw : k 2 = 0 → (modeFreq L₁ L₂ h k 0 : ℂ) * w 0 + (modeFreq L₁ L₂ h k 1 : ℂ) * w 1 = 0) :
    ∑ i : Fin 2, leray2D L₁ L₂ h k v i * starRingEnd ℂ (w i) =
      ∑ i : Fin 2, v i * starRingEnd ℂ (w i) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [leray2D_apply, Fin.castSucc_zero, Fin.castSucc_one]
  by_cases hk : k 2 = 0
  · have hw' : (modeFreq L₁ L₂ h k 0 : ℂ) * starRingEnd ℂ (w 0) +
        (modeFreq L₁ L₂ h k 1 : ℂ) * starRingEnd ℂ (w 1) = 0 := by
      simpa [map_add, map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) (hw hk)
    linear_combination Complex.I * pePressureCoeff L₁ L₂ h k v * hw'
  · simp [pePressureCoeff_of_ne_zero L₁ L₂ h hk]

theorem leray2D_norm_sq_le (L₁ L₂ h : ℝ) (k : Mode3) (v : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖leray2D L₁ L₂ h k v i‖ ^ 2 ≤ ∑ i : Fin 2, ‖v i‖ ^ 2 := by
  have horth : ∑ i : Fin 2, leray2D L₁ L₂ h k v i * starRingEnd ℂ (leray2D L₁ L₂ h k v i) =
      ∑ i : Fin 2, v i * starRingEnd ℂ (leray2D L₁ L₂ h k v i) :=
    leray2D_inner_eq L₁ L₂ h k v (leray2D L₁ L₂ h k v)
      (fun hk ↦ leray2D_barotropic_div_zero L₁ L₂ h hk v)
  have hmul : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre : ∑ i : Fin 2, ‖leray2D L₁ L₂ h k v i‖ ^ 2 =
      ∑ i : Fin 2, (v i * starRingEnd ℂ (leray2D L₁ L₂ h k v i)).re := by
    simpa only [Complex.re_sum, hmul] using congrArg Complex.re horth
  have hle : ∑ i : Fin 2, (v i * starRingEnd ℂ (leray2D L₁ L₂ h k v i)).re ≤
      (∑ i : Fin 2, ‖v i‖ ^ 2) / 2 + (∑ i : Fin 2, ‖leray2D L₁ L₂ h k v i‖ ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (v i * starRingEnd ℂ (leray2D L₁ L₂ h k v i)).re ≤
        ‖v i‖ * ‖leray2D L₁ L₂ h k v i‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    nlinarith [sq_nonneg (‖v i‖ - ‖leray2D L₁ L₂ h k v i‖)]
  linarith

end BarotropicLeray

/-! ### 3. Spectral 3D directional convection: symmetries, bounds, and skew-symmetry -/

section SpectralConvection

/-- Spectral 3D directional convection `((uh, u3) · ∇) g` on Fourier mode `k`. -/
def convect3DCoeff (L₁ L₂ h : ℝ) (uh : Fin 2 → Mode3 → ℂ) (u3 g : Mode3 → ℂ) (k : Mode3) : ℂ :=
  fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k +
    fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k +
    fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k

@[simp] theorem convect3DCoeff_def (L₁ L₂ h : ℝ) (uh : Fin 2 → Mode3 → ℂ) (u3 g : Mode3 → ℂ)
    (k : Mode3) :
    convect3DCoeff L₁ L₂ h uh u3 g k =
      fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k +
        fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k +
        fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k := rfl

theorem fourierConv_conj_neg (a b : Mode3 → ℂ) (k : Mode3) :
    fourierConv (fun m ↦ starRingEnd ℂ (a (-m))) (fun m ↦ starRingEnd ℂ (b (-m))) k =
      starRingEnd ℂ (fourierConv a b (-k)) := by
  rw [fourierConv_def, fourierConv_def]
  have h1 : (∑' m : Mode3, starRingEnd ℂ (a (-m)) * starRingEnd ℂ (b (-(k - m)))) =
      ∑' m : Mode3, starRingEnd ℂ (a m * b (-k - m)) := by
    rw [← (Equiv.neg Mode3).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply, neg_neg, map_mul]
    congr 2; abel_nf
  rw [h1]
  simpa only [Complex.conjCLE_apply] using
    (Complex.conjCLE.map_tsum (f := fun m : Mode3 ↦ a m * b (-k - m))).symm

theorem fourierConv_vertReflect_eq (a b : Mode3 → ℂ) (k : Mode3) :
    fourierConv (fun m ↦ a (modeVertReflect m)) (fun m ↦ b (modeVertReflect m)) k =
      fourierConv a b (modeVertReflect k) := by
  rw [fourierConv_def, fourierConv_def]
  let e : Mode3 ≃ Mode3 :=
    ⟨modeVertReflect, modeVertReflect, modeVertReflect_invol, modeVertReflect_invol⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hsub : modeVertReflect (k - modeVertReflect m) = modeVertReflect k - m := by
    ext j; fin_cases j <;> simp [modeVertReflect_zero, modeVertReflect_one, modeVertReflect_two]
    ring
  simp only [e, Equiv.coe_fn_mk, modeVertReflect_invol, hsub]

theorem fourierConv_neg_both (a b : Mode3 → ℂ) (k : Mode3) :
    fourierConv (fun m ↦ -a m) (fun m ↦ -b m) k = fourierConv a b k := by
  simp only [fourierConv_def, neg_mul_neg]

theorem fourierDerivCoeff_conj_neg (L₁ L₂ h : ℝ) (j : Fin 3) (g : Mode3 → ℂ) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j (fun m ↦ starRingEnd ℂ (g (-m))) k =
      starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h j g (-k)) := by
  simp only [fourierDerivCoeff_def, modeFreq_neg, Complex.ofReal_neg, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  ring

theorem fourierDerivCoeff_vertReflect_horiz (L₁ L₂ h : ℝ) (j : Fin 2) (g : Mode3 → ℂ) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j.castSucc (fun m ↦ g (modeVertReflect m)) k =
      fourierDerivCoeff L₁ L₂ h j.castSucc g (modeVertReflect k) := by
  rw [fourierDerivCoeff_def, fourierDerivCoeff_def]
  fin_cases j
  · simp [modeFreq_vertReflect_zero]
  · simp [modeFreq_vertReflect_one]

theorem fourierDerivCoeff_vertReflect_two (L₁ L₂ h : ℝ) (g : Mode3 → ℂ) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h 2 (fun m ↦ g (modeVertReflect m)) k =
      -fourierDerivCoeff L₁ L₂ h 2 g (modeVertReflect k) := by
  rw [fourierDerivCoeff_def, fourierDerivCoeff_def, modeFreq_vertReflect_two,
    Complex.ofReal_neg]; ring

theorem convect3DCoeff_conj_neg (L₁ L₂ h : ℝ) (uh : Fin 2 → Mode3 → ℂ) (u3 g : Mode3 → ℂ)
    (k : Mode3) :
    convect3DCoeff L₁ L₂ h (fun i m ↦ starRingEnd ℂ (uh i (-m)))
      (fun m ↦ starRingEnd ℂ (u3 (-m))) (fun m ↦ starRingEnd ℂ (g (-m))) k =
      starRingEnd ℂ (convect3DCoeff L₁ L₂ h uh u3 g (-k)) := by
  simp only [convect3DCoeff_def, map_add]
  have h0 : fourierDerivCoeff L₁ L₂ h 0 (fun m ↦ starRingEnd ℂ (g (-m))) =
      fun m ↦ starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h 0 g (-m)) :=
    funext (fourierDerivCoeff_conj_neg L₁ L₂ h 0 g)
  have h1 : fourierDerivCoeff L₁ L₂ h 1 (fun m ↦ starRingEnd ℂ (g (-m))) =
      fun m ↦ starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h 1 g (-m)) :=
    funext (fourierDerivCoeff_conj_neg L₁ L₂ h 1 g)
  have h2 : fourierDerivCoeff L₁ L₂ h 2 (fun m ↦ starRingEnd ℂ (g (-m))) =
      fun m ↦ starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h 2 g (-m)) :=
    funext (fourierDerivCoeff_conj_neg L₁ L₂ h 2 g)
  rw [h0, h1, h2, fourierConv_conj_neg, fourierConv_conj_neg, fourierConv_conj_neg]

theorem convect3DCoeff_vertReflect_even (L₁ L₂ h : ℝ) (uh : Fin 2 → Mode3 → ℂ) (u3 g : Mode3 → ℂ)
    (k : Mode3) :
    convect3DCoeff L₁ L₂ h (fun i m ↦ uh i (modeVertReflect m))
      (fun m ↦ -u3 (modeVertReflect m)) (fun m ↦ g (modeVertReflect m)) k =
      convect3DCoeff L₁ L₂ h uh u3 g (modeVertReflect k) := by
  simp only [convect3DCoeff_def]
  have h0 : fourierDerivCoeff L₁ L₂ h 0 (fun m ↦ g (modeVertReflect m)) =
      fun m ↦ fourierDerivCoeff L₁ L₂ h 0 g (modeVertReflect m) :=
    funext (fourierDerivCoeff_vertReflect_horiz L₁ L₂ h 0 g)
  have h1 : fourierDerivCoeff L₁ L₂ h 1 (fun m ↦ g (modeVertReflect m)) =
      fun m ↦ fourierDerivCoeff L₁ L₂ h 1 g (modeVertReflect m) :=
    funext (fourierDerivCoeff_vertReflect_horiz L₁ L₂ h 1 g)
  have h2 : fourierDerivCoeff L₁ L₂ h 2 (fun m ↦ g (modeVertReflect m)) =
      fun m ↦ -fourierDerivCoeff L₁ L₂ h 2 g (modeVertReflect m) :=
    funext (fourierDerivCoeff_vertReflect_two L₁ L₂ h g)
  rw [h0, h1, h2, fourierConv_vertReflect_eq, fourierConv_vertReflect_eq,
    fourierConv_neg_both, fourierConv_vertReflect_eq]

theorem convect3DCoeff_vertReflect_odd (L₁ L₂ h : ℝ) (uh : Fin 2 → Mode3 → ℂ) (u3 g : Mode3 → ℂ)
    (k : Mode3) :
    convect3DCoeff L₁ L₂ h (fun i m ↦ uh i (modeVertReflect m))
      (fun m ↦ -u3 (modeVertReflect m)) (fun m ↦ -g (modeVertReflect m)) k =
      -convect3DCoeff L₁ L₂ h uh u3 g (modeVertReflect k) := by
  have hneg : ∀ (a b : Mode3 → ℂ), fourierConv a (fun m ↦ -b m) k = -fourierConv a b k :=
    fun a b ↦ by simp only [fourierConv_def, mul_neg, tsum_neg]
  have hneg_l : ∀ (a b : Mode3 → ℂ), fourierConv (fun m ↦ -a m) b k = -fourierConv a b k :=
    fun a b ↦ by simp only [fourierConv_def, neg_mul, tsum_neg]
  simp only [convect3DCoeff_def]
  have h0 : fourierDerivCoeff L₁ L₂ h 0 (fun m ↦ -g (modeVertReflect m)) =
      fun m ↦ -fourierDerivCoeff L₁ L₂ h 0 g (modeVertReflect m) := funext fun m ↦ by
    simp only [fourierDerivCoeff_def, modeFreq_vertReflect_zero]; ring
  have h1 : fourierDerivCoeff L₁ L₂ h 1 (fun m ↦ -g (modeVertReflect m)) =
      fun m ↦ -fourierDerivCoeff L₁ L₂ h 1 g (modeVertReflect m) := funext fun m ↦ by
    simp only [fourierDerivCoeff_def, modeFreq_vertReflect_one]; ring
  have h2 : fourierDerivCoeff L₁ L₂ h 2 (fun m ↦ -g (modeVertReflect m)) =
      fun m ↦ fourierDerivCoeff L₁ L₂ h 2 g (modeVertReflect m) := funext fun m ↦ by
    simp only [fourierDerivCoeff_def, modeFreq_vertReflect_two, Complex.ofReal_neg]; ring
  rw [h0, h1, h2, hneg, hneg, hneg_l, fourierConv_vertReflect_eq,
    fourierConv_vertReflect_eq, fourierConv_vertReflect_eq]
  ring

theorem convect3DCoeff_herm (L₁ L₂ h : ℝ) {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3 : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hg : ∀ k, g (-k) = starRingEnd ℂ (g k)) (k : Mode3) :
    convect3DCoeff L₁ L₂ h uh u3 g (-k) =
      starRingEnd ℂ (convect3DCoeff L₁ L₂ h uh u3 g k) := by
  have h1 : (fun i m ↦ starRingEnd ℂ (uh i (-m))) = uh := by
    ext i m; rw [huh, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h2 : (fun m ↦ starRingEnd ℂ (u3 (-m))) = u3 := by
    ext m; rw [hu3, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h3 : (fun m ↦ starRingEnd ℂ (g (-m))) = g := by
    ext m; rw [hg, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hc := convect3DCoeff_conj_neg L₁ L₂ h uh u3 g (-k)
  rw [h1, h2, h3, neg_neg] at hc
  exact hc

theorem convect3DCoeff_even (L₁ L₂ h : ℝ) {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i k, uh i (modeVertReflect k) = uh i k)
    (hu3 : ∀ k, u3 (modeVertReflect k) = -u3 k)
    (hg : ∀ k, g (modeVertReflect k) = g k) (k : Mode3) :
    convect3DCoeff L₁ L₂ h uh u3 g (modeVertReflect k) =
      convect3DCoeff L₁ L₂ h uh u3 g k := by
  have h1 : (fun i m ↦ uh i (modeVertReflect m)) = uh := by ext i m; exact huh i m
  have h2 : (fun m ↦ -u3 (modeVertReflect m)) = u3 := by ext m; rw [hu3, neg_neg]
  have h3 : (fun m ↦ g (modeVertReflect m)) = g := by ext m; exact hg m
  have hc := convect3DCoeff_vertReflect_even L₁ L₂ h uh u3 g k
  rw [h1, h2, h3] at hc
  exact hc.symm

theorem convect3DCoeff_odd (L₁ L₂ h : ℝ) {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i k, uh i (modeVertReflect k) = uh i k)
    (hu3 : ∀ k, u3 (modeVertReflect k) = -u3 k)
    (hg : ∀ k, g (modeVertReflect k) = -g k) (k : Mode3) :
    convect3DCoeff L₁ L₂ h uh u3 g (modeVertReflect k) =
      -convect3DCoeff L₁ L₂ h uh u3 g k := by
  have h1 : (fun i m ↦ uh i (modeVertReflect m)) = uh := by ext i m; exact huh i m
  have h2 : (fun m ↦ -u3 (modeVertReflect m)) = u3 := by ext m; rw [hu3, neg_neg]
  have h3 : (fun m ↦ -g (modeVertReflect m)) = g := by ext m; rw [hg, neg_neg]
  have hc := convect3DCoeff_vertReflect_odd L₁ L₂ h uh u3 g k
  rw [h1, h2, h3] at hc
  have := congrArg Neg.neg hc
  simpa using this.symm

theorem baroclinicCoeff_conj_neg (L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h (fun i m ↦ starRingEnd ℂ (a i (-m))) k =
      starRingEnd ℂ (baroclinicCoeff L₁ L₂ h a (-k)) := by
  rw [baroclinicCoeff_def, baroclinicCoeff_def]
  by_cases hk2 : k 2 = 0
  · have hk2' : (-k) 2 = 0 := by simp [hk2]
    simp [hk2, hk2']
  · have hk2' : (-k) 2 ≠ 0 := by simp [hk2]
    simp only [hk2, hk2', ↓reduceIte, modeFreq_neg, map_div₀, map_neg, map_add, map_mul,
      Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem baroclinicCoeff_vertReflect_neg (L₁ L₂ h : ℝ) (a : Fin 2 → Mode3 → ℂ) (k : Mode3) :
    baroclinicCoeff L₁ L₂ h (fun i m ↦ a i (modeVertReflect m)) k =
      -baroclinicCoeff L₁ L₂ h a (modeVertReflect k) := by
  rw [baroclinicCoeff_def, baroclinicCoeff_def]
  by_cases hk2 : k 2 = 0
  · have hk2' : modeVertReflect k 2 = 0 := by simp [hk2]
    simp [hk2, hk2']
  · have hk2' : modeVertReflect k 2 ≠ 0 := by simp [hk2]
    simp only [hk2, hk2', ↓reduceIte, modeFreq_vertReflect_zero, modeFreq_vertReflect_one,
      modeFreq_vertReflect_two, Complex.ofReal_neg]
    ring

private lemma norm_add_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

theorem convect3DCoeff_h2_bound {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      192 * sobolevConst L₁ L₂ h *
        ((∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) := by
  have hd : ∀ j : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2 := fun j ↦ by
    have hs := summable_modeWeight_fourierDerivCoeff (L₁ := L₁) (L₂ := L₂) (h := h) (s := 2) j hg
    refine ⟨hs, hs.tsum_le_tsum (fun k ↦ ?_) hg⟩
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hmf : modeFreq L₁ L₂ h k j ^ 2 ≤ 1 + modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]
      linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (modeFreq L₁ L₂ h k i))
        (Finset.mem_univ j)]
    have hmw : modeWeight L₁ L₂ h 3 k = modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
      rw [modeWeight_def, modeWeight_def, pow_succ]
    rw [hmw]
    have h1 := mul_le_mul_of_nonneg_left hmf (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g k‖)
    linarith
  obtain ⟨hs0, hb0⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh 0) (hd 0).1
  obtain ⟨hs1, hb1⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (huh 1) (hd 1).1
  obtain ⟨hs2, hb2⟩ := summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh hu3 (hd 2).1
  have hpt : ∀ k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 2 k *
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := fun k ↦ by
    have hsq := norm_add_three_sq_le
      (fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k)
      (fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k)
      (fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k)
    have hmw := (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    rw [convect3DCoeff_def]
    nlinarith [mul_le_mul_of_nonneg_left hsq hmw]
  have hdom := ((hs0.add hs1).add hs2).mul_left 3
  have hs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)) hpt hdom
  refine ⟨hs, ?_⟩
  have hsc := sobolevConst_nonneg L₁ L₂ h
  have hu0_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu1_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu3_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have h0' := hb0.trans (mul_le_mul_of_nonneg_left (hd 0).2 (by positivity))
  have h1' := hb1.trans (mul_le_mul_of_nonneg_left (hd 1).2 (by positivity))
  have h2' := hb2.trans (mul_le_mul_of_nonneg_left (hd 2).2 (by positivity))
  have hsum_le : (∑' k, modeWeight L₁ L₂ h 2 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * ((∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) +
        (∑' k, modeWeight L₁ L₂ h 2 k *
          ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2)) := by
    calc _ ≤ _ := hs.tsum_le_tsum hpt hdom
      _ = _ := by rw [tsum_mul_left, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  linarith

theorem convect3DCoeff_l2_bound_vel_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * sobolevConst L₁ L₂ h *
        ((∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k, modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2) := by
  have hd : ∀ j : Fin 3,
      Summable (fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ∧
      (∑' k, ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k, modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2 := fun j ↦ by
    have hpt : ∀ k, ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 ≤ modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2 := by
      intro k
      rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeFreqSq_def]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hg
    exact ⟨hs, hs.tsum_le_tsum hpt hg⟩
  obtain ⟨hs0, hb0⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (huh 0) (hd 0).1
  obtain ⟨hs1, hb1⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (huh 1) (hd 1).1
  obtain ⟨hs2, hb2⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh hu3 (hd 2).1
  have hpt : ∀ k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := fun k ↦
    norm_add_three_sq_le _ _ _
  have hdom := ((hs0.add hs1).add hs2).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
  refine ⟨hs, ?_⟩
  have hsc := sobolevConst_nonneg L₁ L₂ h
  have hu0_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu1_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have hu3_nn : 0 ≤ ∑' k, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)
  have h0' := hb0.trans (mul_le_mul_of_nonneg_left (hd 0).2 (by positivity))
  have h1' := hb1.trans (mul_le_mul_of_nonneg_left (hd 1).2 (by positivity))
  have h2' := hb2.trans (mul_le_mul_of_nonneg_left (hd 2).2 (by positivity))
  have hsum_le : (∑' k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * ((∑' k, ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) +
        (∑' k, ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) +
        (∑' k, ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2)) := by
    calc _ ≤ _ := hs.tsum_le_tsum hpt hdom
      _ = _ := by rw [tsum_mul_left, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  linarith

theorem convect3DCoeff_l2_bound_grad_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh : ∀ i, Summable fun k ↦ ‖uh i k‖ ^ 2)
    (hu3 : Summable fun k ↦ ‖u3 k‖ ^ 2)
    (hg : Summable fun k ↦ modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) :
    Summable (fun k ↦ ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ∧
    (∑' k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * sobolevConst L₁ L₂ h *
        ((∑' k, ‖uh 0 k‖ ^ 2) + (∑' k, ‖uh 1 k‖ ^ 2) + (∑' k, ‖u3 k‖ ^ 2)) *
        (∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) := by
  have hd : ∀ j : Fin 3,
      Summable (fun k ↦ modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ∧
      (∑' k, modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2 := fun j ↦ by
    have hs := summable_modeWeight_fourierDerivCoeff (L₁ := L₁) (L₂ := L₂) (h := h) (s := 2) j hg
    refine ⟨hs, hs.tsum_le_tsum (fun k ↦ ?_) hg⟩
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hmf : modeFreq L₁ L₂ h k j ^ 2 ≤ 1 + modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]
      linarith [Finset.single_le_sum (fun i _ ↦ sq_nonneg (modeFreq L₁ L₂ h k i))
        (Finset.mem_univ j)]
    have hmw : modeWeight L₁ L₂ h 3 k = modeWeight L₁ L₂ h 2 k * (1 + modeFreqSq L₁ L₂ h k) := by
      rw [modeWeight_def, modeWeight_def, pow_succ]
    rw [hmw]
    have h1 := mul_le_mul_of_nonneg_left hmf (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 2 k).le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g k‖)
    linarith
  obtain ⟨hs0', hb0'⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (hd 0).1 (huh 0)
  obtain ⟨hs1', hb1'⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (hd 1).1 (huh 1)
  obtain ⟨hs2', hb2'⟩ := summable_and_tsum_sq_fourierConv_h2_l2 hL₁ hL₂ hh (hd 2).1 hu3
  have hs0 : Summable fun k ↦ ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 := by
    simpa only [fourierConv_comm (uh 0)] using hs0'
  have hs1 : Summable fun k ↦ ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 := by
    simpa only [fourierConv_comm (uh 1)] using hs1'
  have hs2 : Summable fun k ↦ ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2 := by
    simpa only [fourierConv_comm u3] using hs2'
  have hpt : ∀ k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := fun k ↦
    norm_add_three_sq_le _ _ _
  have hdom := ((hs0.add hs1).add hs2).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hdom
  refine ⟨hs, ?_⟩
  have hsc := sobolevConst_nonneg L₁ L₂ h
  have h0' : (∑' k, ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) *
        (∑' k, ‖uh 0 k‖ ^ 2) := by
    simp_rw [fourierConv_comm (uh 0)]
    exact hb0'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd 0).2 hsc) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have h1' : (∑' k, ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) *
        (∑' k, ‖uh 1 k‖ ^ 2) := by
    simp_rw [fourierConv_comm (uh 1)]
    exact hb1'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd 1).2 hsc) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have h2' : (∑' k, ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) ≤
      sobolevConst L₁ L₂ h * (∑' k, modeWeight L₁ L₂ h 3 k * ‖g k‖ ^ 2) *
        (∑' k, ‖u3 k‖ ^ 2) := by
    simp_rw [fourierConv_comm u3]
    exact hb2'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd 2).2 hsc) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hsum_le : (∑' k, ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * ((∑' k, ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2) +
        (∑' k, ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2) +
        (∑' k, ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2)) := by
    calc _ ≤ _ := hs.tsum_le_tsum hpt hdom
      _ = _ := by rw [tsum_mul_left, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  linarith

/-- Exact $L^2$ skew-symmetry of 3D spectral convection for any Hermitian, 3D divergence-free
velocity `(uh, u3) ∈ ℓ¹` and any `g ∈ H¹`. -/
theorem tsum_convect3DCoeff_re_mul_conj_eq_zero {L₁ L₂ h : ℝ}
    {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hdiv : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * uh 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * uh 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * u3 k = 0)
    (huh_l1 : ∀ i, Summable fun k ↦ ‖uh i k‖)
    (hu3_l1 : Summable fun k ↦ ‖u3 k‖)
    (hg_l2 : Summable fun k ↦ ‖g k‖ ^ 2)
    (hg_h1 : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖g k‖ ^ 2) :
    ∑' k : Mode3, (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re = 0 := by
  let vel : Fin 3 → Mode3 → ℂ := fun j ↦ match j with | 0 => uh 0 | 1 => uh 1 | 2 => u3
  have hvel_herm : ∀ j k, vel j (-k) = starRingEnd ℂ (vel j k) := fun j k ↦ by
    fin_cases j <;> simp [vel, huh_herm, hu3_herm]
  have hvel_l1 : ∀ j, Summable fun k ↦ ‖vel j k‖ := fun j ↦ by
    fin_cases j <;> simp [vel, huh_l1, hu3_l1]
  have hdiv' : ∀ m : Mode3, ∑ j : Fin 3, (modeFreq L₁ L₂ h m j : ℂ) * vel j m = 0 := fun m ↦ by
    rw [Fin.sum_univ_three]; exact hdiv m
  have hdg_l2 : ∀ j : Fin 3, Summable fun n ↦ ‖fourierDerivCoeff L₁ L₂ h j g n‖ ^ 2 := fun j ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hg_h1
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs, modeFreqSq_def]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
  have hprod_sum : ∀ j : Fin 3, Summable fun p : Mode3 × Mode3 ↦
      ‖vel j p.1 * fourierDerivCoeff L₁ L₂ h j g (p.2 - p.1) * starRingEnd ℂ (g p.2)‖ := by
    intro j
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hinner : ∀ m : Mode3,
        Summable (fun k ↦ ‖vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) *
          starRingEnd ℂ (g k)‖) ∧
        (∑' k, ‖vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) * starRingEnd ℂ (g k)‖) ≤
          ‖vel j m‖ * ((∑' n, ‖fourierDerivCoeff L₁ L₂ h j g n‖ ^ 2) + ∑' n, ‖g n‖ ^ 2) := by
      intro m
      have hshift : Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ ^ 2 :=
        (Equiv.subRight m).summable_iff.mpr (hdg_l2 j)
      have hle : ∀ k, ‖vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) * starRingEnd ℂ (g k)‖ ≤
          ‖vel j m‖ * (‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ ^ 2 + ‖g k‖ ^ 2) := fun k ↦ by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hab : ‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ * ‖g k‖ ≤
            ‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ ^ 2 + ‖g k‖ ^ 2 := by
          nlinarith [sq_nonneg (‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ - ‖g k‖)]
        nlinarith [norm_nonneg (vel j m)]
      have hdom := (hshift.add hg_l2).mul_left ‖vel j m‖
      have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
      refine ⟨hs, (hs.tsum_le_tsum hle hdom).trans_eq ?_⟩
      have htr : (∑' k : Mode3, ‖fourierDerivCoeff L₁ L₂ h j g (k - m)‖ ^ 2) =
          ∑' n : Mode3, ‖fourierDerivCoeff L₁ L₂ h j g n‖ ^ 2 :=
        (Equiv.subRight m).tsum_eq (fun n ↦ ‖fourierDerivCoeff L₁ L₂ h j g n‖ ^ 2)
      rw [tsum_mul_left, hshift.tsum_add hg_l2, htr]
    refine ⟨fun m ↦ (hinner m).1, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ (hinner m).2)
      ((hvel_l1 j).mul_right _)⟩
  have hterm_sum : ∀ j : Fin 3, Summable fun p : Mode3 × Mode3 ↦
      vel j p.1 * fourierDerivCoeff L₁ L₂ h j g (p.2 - p.1) * starRingEnd ℂ (g p.2) :=
    fun j ↦ (hprod_sum j).of_norm
  have hconv_sum : ∀ j : Fin 3, Summable fun k : Mode3 ↦
      fourierConv (vel j) (fourierDerivCoeff L₁ L₂ h j g) k * starRingEnd ℂ (g k) := fun j ↦ by
    obtain ⟨_, hs_conv, _⟩ := summable_and_tsum_sq_fourierConv_l1_l2 (hvel_l1 j) (hdg_l2 j)
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hs_conv.add hg_l2))
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖fourierConv (vel j) (fourierDerivCoeff L₁ L₂ h j g) k‖ - ‖g k‖)]
  let S : ℂ := ∑' k : Mode3, convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)
  have hS_re : (∑' k : Mode3, (convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)).re) =
      S.re := by
    have hS_sum : Summable fun k ↦ convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k) := by
      have hrew : (fun k ↦ convect3DCoeff L₁ L₂ h uh u3 g k * starRingEnd ℂ (g k)) =
          fun k ↦ (fourierConv (vel 0) (fourierDerivCoeff L₁ L₂ h 0 g) k * starRingEnd ℂ (g k) +
            fourierConv (vel 1) (fourierDerivCoeff L₁ L₂ h 1 g) k * starRingEnd ℂ (g k)) +
            fourierConv (vel 2) (fourierDerivCoeff L₁ L₂ h 2 g) k * starRingEnd ℂ (g k) := by
        ext k; simp only [convect3DCoeff_def, vel]; ring
      rw [hrew]; exact ((hconv_sum 0).add (hconv_sum 1)).add (hconv_sum 2)
    simpa only [S, Complex.reCLM_apply] using (Complex.reCLM.map_tsum hS_sum).symm
  have hS_double : S = ∑ j : Fin 3, ∑' m : Mode3, ∑' n : Mode3,
      vel j m * (Complex.I * (modeFreq L₁ L₂ h n j : ℂ) * g n) * starRingEnd ℂ (g (n + m)) := by
    have hrew : S = ∑ j : Fin 3, ∑' k : Mode3,
        fourierConv (vel j) (fourierDerivCoeff L₁ L₂ h j g) k * starRingEnd ℂ (g k) := by
      rw [Fin.sum_univ_three, ← (hconv_sum 0).tsum_add (hconv_sum 1),
        ← ((hconv_sum 0).add (hconv_sum 1)).tsum_add (hconv_sum 2)]
      refine tsum_congr fun k ↦ ?_
      simp only [convect3DCoeff_def, vel]; ring
    rw [hrew]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (∑' k, fourierConv (vel j) (fourierDerivCoeff L₁ L₂ h j g) k * starRingEnd ℂ (g k)) =
        ∑' k, ∑' m, vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) * starRingEnd ℂ (g k) := by
      refine tsum_congr fun k ↦ ?_
      rw [fourierConv_def, ← tsum_mul_right]
    have h1_s : ∀ m, Summable fun k ↦
        vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) * starRingEnd ℂ (g k) :=
      fun m ↦ (hterm_sum j).comp_injective (i := fun k ↦ (m, k)) fun _ _ h ↦ (Prod.mk.inj h).2
    have h2_s : ∀ k, Summable fun m ↦
        vel j m * fourierDerivCoeff L₁ L₂ h j g (k - m) * starRingEnd ℂ (g k) :=
      fun k ↦ (hterm_sum j).comp_injective (i := fun m ↦ (m, k)) fun _ _ h ↦ (Prod.mk.inj h).1
    rw [h1, (hterm_sum j).tsum_comm' h1_s h2_s]
    refine tsum_congr fun m ↦ ?_
    rw [← (Equiv.addRight m).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change vel j m * fourierDerivCoeff L₁ L₂ h j g (n + m - m) * starRingEnd ℂ (g (n + m)) = _
    simp only [add_sub_cancel_right, fourierDerivCoeff_def]
  have hsumm_mn : ∀ j : Fin 3, Summable fun p : Mode3 × Mode3 ↦
      vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.2 j : ℂ) * g p.2) *
        starRingEnd ℂ (g (p.2 + p.1)) := fun j ↦ by
    let e : Mode3 × Mode3 ≃ Mode3 × Mode3 :=
      ⟨fun p ↦ (p.1, p.2 + p.1), fun p ↦ (p.1, p.2 - p.1),
        fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
    exact (e.summable_iff.mpr (hterm_sum j)).congr fun p ↦ by simp [e, fourierDerivCoeff_def]
  have hmf_add : ∀ (m n : Mode3) (j : Fin 3),
      modeFreq L₁ L₂ h (n + m) j = modeFreq L₁ L₂ h n j + modeFreq L₁ L₂ h m j := fun m n j ↦ by
    rw [modeFreq_def, modeFreq_def, modeFreq_def, Pi.add_apply, Int.cast_add]; ring
  have hsumm_d : ∀ j : Fin 3, Summable fun p : Mode3 × Mode3 ↦
      vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 j : ℂ) * g p.2) *
        starRingEnd ℂ (g (p.2 + p.1)) := fun j ↦ by
    have hconj_s := Complex.conjCLE.summable.mpr (hsumm_mn j)
    let e' : Mode3 × Mode3 ≃ Mode3 × Mode3 :=
      ⟨fun p ↦ (-p.1, p.2 + p.1), fun p ↦ (-p.1, p.2 + p.1),
        fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
    have h1 : Summable fun p : Mode3 × Mode3 ↦
        vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h (p.2 + p.1) j : ℂ) * g p.2) *
          starRingEnd ℂ (g (p.2 + p.1)) :=
      ((e'.summable_iff.mpr hconj_s).neg).congr fun p ↦ by
        simp only [Function.comp_apply, e', Equiv.coe_fn_mk, Complex.conjCLE_apply,
          map_mul, Complex.conj_I, Complex.conj_ofReal, hvel_herm j p.1,
          RingHomCompTriple.comp_apply, RingHom.id_apply, add_neg_cancel_right]
        ring
    exact (h1.sub (hsumm_mn j)).congr fun p ↦ by rw [hmf_add, Complex.ofReal_add]; ring
  have hS_pair : S = ∑ j : Fin 3, ∑' p : Mode3 × Mode3,
      vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.2 j : ℂ) * g p.2) *
        starRingEnd ℂ (g (p.2 + p.1)) := by
    rw [hS_double]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ((hsumm_mn j).tsum_prod' fun m ↦
      (hsumm_mn j).comp_injective (Prod.mk_right_injective m)).symm
  have hconj : starRingEnd ℂ S = -S := by
    have hconj_step : starRingEnd ℂ S = ∑ j : Fin 3, ∑' p : Mode3 × Mode3,
        -(vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h (p.2 + p.1) j : ℂ) * g p.2) *
          starRingEnd ℂ (g (p.2 + p.1))) := by
      rw [hS_pair, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Complex.conjCLE _ = _
      rw [Complex.conjCLE.map_tsum]
      let e' : Mode3 × Mode3 ≃ Mode3 × Mode3 :=
        ⟨fun p ↦ (-p.1, p.2 + p.1), fun p ↦ (-p.1, p.2 + p.1),
          fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
      rw [← e'.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      simp only [e', Equiv.coe_fn_mk, Complex.conjCLE_apply, map_mul, Complex.conj_I,
        Complex.conj_ofReal, hvel_herm j p.1, RingHomCompTriple.comp_apply, RingHom.id_apply,
        add_neg_cancel_right]
      ring
    have hdiv_zero : ∑ j : Fin 3, ∑' p : Mode3 × Mode3,
        vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 j : ℂ) * g p.2) *
          starRingEnd ℂ (g (p.2 + p.1)) = 0 := by
      rw [Fin.sum_univ_three, ← (hsumm_d 0).tsum_add (hsumm_d 1),
        ← ((hsumm_d 0).add (hsumm_d 1)).tsum_add (hsumm_d 2)]
      refine (tsum_congr fun p ↦ ?_).trans tsum_zero
      have hfac : vel 0 p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 0 : ℂ) * g p.2) *
            starRingEnd ℂ (g (p.2 + p.1)) +
          vel 1 p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 1 : ℂ) * g p.2) *
            starRingEnd ℂ (g (p.2 + p.1)) +
          vel 2 p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 2 : ℂ) * g p.2) *
            starRingEnd ℂ (g (p.2 + p.1)) =
          (∑ j : Fin 3, (modeFreq L₁ L₂ h p.1 j : ℂ) * vel j p.1) *
            (Complex.I * g p.2 * starRingEnd ℂ (g (p.2 + p.1))) := by
        rw [Fin.sum_univ_three]; ring
      rw [hfac, hdiv' p.1, zero_mul]
    have hsplit : ∑ j : Fin 3, ∑' p : Mode3 × Mode3,
        -(vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h (p.2 + p.1) j : ℂ) * g p.2) *
          starRingEnd ℂ (g (p.2 + p.1))) =
        -(∑ j : Fin 3, ∑' p : Mode3 × Mode3,
          vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.2 j : ℂ) * g p.2) *
            starRingEnd ℂ (g (p.2 + p.1))) -
        (∑ j : Fin 3, ∑' p : Mode3 × Mode3,
          vel j p.1 * (Complex.I * (modeFreq L₁ L₂ h p.1 j : ℂ) * g p.2) *
            starRingEnd ℂ (g (p.2 + p.1))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← tsum_neg, ← (hsumm_mn j).neg.tsum_sub (hsumm_d j)]
      refine tsum_congr fun p ↦ ?_
      rw [hmf_add, Complex.ofReal_add]; ring
    rw [hconj_step, hsplit, ← hS_pair, hdiv_zero, sub_zero]
  rw [hS_re]
  have h1 := congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at h1
  linarith

end SpectralConvection

/-! ### 4. Physical-space Fourier bridges for weak PDE operators -/

section PhysicalSpaceBridges

/-- Linearity of `perFourierCoeff` under real scalar multiplication. -/
theorem perFourierCoeff_const_mul {L₁ L₂ h : ℝ} (c : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (k : Mode3) :
    perFourierCoeff L₁ L₂ h (fun x ↦ c * f x) k = (c : ℂ) * perFourierCoeff L₁ L₂ h f k :=
  perFourierCoeff_smul c f k

/-- Fourier coefficient of `weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) w` for
periodic `w ∈ H²`. -/
theorem perFourierCoeff_weakAnisotropicLaplacian {L₁ L₂ h ν₁ ν₂ ν₃ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : MemPeriodicDomainHk L₁ L₂ h 2 w) (hw_per : IsBoxPeriodic L₁ L₂ h w) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) w) k =
      -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * perFourierCoeff L₁ L₂ h w k := by
  have h2 : ∀ j : Fin 3,
      MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j
        (weakPartialDeriv (periodicBox L₁ L₂ h) j w)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) ∧
      perFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) j
          (weakPartialDeriv (periodicBox L₁ L₂ h) j w)) k =
        -((modeFreq L₁ L₂ h k j ^ 2 : ℝ) : ℂ) * perFourierCoeff L₁ L₂ h w k := fun j ↦ by
    have hdj_ext : MemDomainHk (extPeriodicBox L₁ L₂ h) 1
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j w) :=
      hw.2.weakPartialDeriv_mem j
    have hdj_per : IsBoxPeriodicAE L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j w) :=
      hw_per.isBoxPeriodicAE.weakPartialDeriv_ext (hw.2.mono (by decide : 1 ≤ 2)) j
    have hae_dj :
        weakPartialDeriv (periodicBox L₁ L₂ h) j w =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          weakPartialDeriv (extPeriodicBox L₁ L₂ h) j w :=
      (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox (hw.2.mono (by decide)) j).symm
    have hdj_mem0 : MemDomainHk (periodicBox L₁ L₂ h) 1
        (weakPartialDeriv (periodicBox L₁ L₂ h) j w) :=
      hw.1.weakPartialDeriv_mem j
    have h2_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j
        (weakPartialDeriv (periodicBox L₁ L₂ h) j w)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hdj_mem0.weakPartialDeriv_mem j)
    have h2_eq : weakPartialDeriv (periodicBox L₁ L₂ h) j
        (weakPartialDeriv (periodicBox L₁ L₂ h) j w) =
        weakPartialDeriv (periodicBox L₁ L₂ h) j
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j w) :=
      weakPartialDeriv_congr_ae j hae_dj
    refine ⟨h2_lp, ?_⟩
    rw [h2_eq, perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hdj_ext hdj_per j k,
      perFourierCoeff_congr_ae (weakPartialDeriv_extPeriodicBox_ae_eq_periodicBox
        (hw.2.mono (by decide : 1 ≤ 2)) j),
      perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh (hw.2.mono (by decide : 1 ≤ 2))
        hw_per.isBoxPeriodicAE j k]
    push_cast
    linear_combination (modeFreq L₁ L₂ h k j : ℂ) ^ 2 * perFourierCoeff L₁ L₂ h w k * Complex.I_sq
  have hm0 : MemLp (fun x ↦ ν₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
      (weakPartialDeriv (periodicBox L₁ L₂ h) 0 w) x) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (h2 0).1.const_mul ν₁
  have hm1 : MemLp (fun x ↦ ν₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
      (weakPartialDeriv (periodicBox L₁ L₂ h) 1 w) x) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (h2 1).1.const_mul ν₂
  have hm2 : MemLp (fun x ↦ ν₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
      (weakPartialDeriv (periodicBox L₁ L₂ h) 2 w) x) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (h2 2).1.const_mul ν₃
  have hdef : weakAnisotropicLaplacian ν₁ ν₂ ν₃ (periodicBox L₁ L₂ h) w =
      ((fun x ↦ ν₁ * weakPartialDeriv (periodicBox L₁ L₂ h) 0
          (weakPartialDeriv (periodicBox L₁ L₂ h) 0 w) x) +
        (fun x ↦ ν₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 w) x)) +
        (fun x ↦ ν₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 w) x) := rfl
  rw [hdef, perFourierCoeff_add (hm0.add hm1) hm2, perFourierCoeff_add hm0 hm1,
    perFourierCoeff_const_mul ν₁, perFourierCoeff_const_mul ν₂, perFourierCoeff_const_mul ν₃,
    (h2 0).2, (h2 1).2, (h2 2).2, anisoViscCoeff_def]
  push_cast; ring

/-- Fourier coefficient of `weakConvect3D (periodicBox L₁ L₂ h) uh u3 w` for periodic
`(uh, u3) ∈ H²` and `w ∈ H¹` (so `∂_j w ∈ L²`). -/
theorem perFourierCoeff_weakConvect3D {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {uh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (huh : MemPeriodicHorizHk L₁ L₂ h 2 uh) (huh_per : IsBoxPeriodic L₁ L₂ h uh)
    (hu3 : MemPeriodicDomainHk L₁ L₂ h 2 u3) (hu3_per : IsBoxPeriodic L₁ L₂ h u3)
    (hw : MemPeriodicDomainHk L₁ L₂ h 1 w) (hw_per : IsBoxPeriodic L₁ L₂ h w) (k : Mode3) :
    perFourierCoeff L₁ L₂ h (weakConvect3D (periodicBox L₁ L₂ h) uh u3 w) k =
      convect3DCoeff L₁ L₂ h
        (fun i ↦ perFourierCoeff L₁ L₂ h (fun x ↦ uh x i))
        (perFourierCoeff L₁ L₂ h u3) (perFourierCoeff L₁ L₂ h w) k := by
  have hd_lp : ∀ j : Fin 3,
      MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j w) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := fun j ↦
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hw.1.weakPartialDeriv_mem j)
  have hd_fc : ∀ j : Fin 3,
      perFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) j w) =
        fourierDerivCoeff L₁ L₂ h j (perFourierCoeff L₁ L₂ h w) := fun j ↦ funext fun m ↦ by
    rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hw.2 hw_per.isBoxPeriodicAE j m,
      fourierDerivCoeff_def]
  have hcomp_mem : ∀ i : Fin 2, MemPeriodicDomainHk L₁ L₂ h 2 (fun x ↦ uh x i) := fun i ↦
    ⟨huh.1 i, huh.2 i⟩
  have hcomp_per : ∀ i : Fin 2, IsBoxPeriodic L₁ L₂ h (fun x ↦ uh x i) := fun i ↦
    ⟨fun x ↦ congrArg (fun v ↦ v i) (huh_per.1 x),
     fun x ↦ congrArg (fun v ↦ v i) (huh_per.2.1 x),
     fun x ↦ congrArg (fun v ↦ v i) (huh_per.2.2 x)⟩
  have hterm_lp : ∀ {f g : EuclideanSpace ℝ (Fin 3) → ℝ},
      MemPeriodicDomainHk L₁ L₂ h 2 f → IsBoxPeriodic L₁ L₂ h f →
      MemLp g 2 (volume.restrict (periodicBox L₁ L₂ h)) →
      MemLp (fun x ↦ f x * g x) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
    intro f g hf hfp hg
    have hf2 : Summable fun m ↦ modeWeight L₁ L₂ h 2 m * ‖perFourierCoeff L₁ L₂ h f m‖ ^ 2 :=
      summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hf hfp.isBoxPeriodicAE
    have hf_herm : ∀ m, perFourierCoeff L₁ L₂ h f (-m) =
        starRingEnd ℂ (perFourierCoeff L₁ L₂ h f m) := perFourierCoeff_neg f
    obtain ⟨_, hfe_cont, _, hfe_fc⟩ := fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hf_herm hf2
    have hfe_lp : MemLp (fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memLp_two_iff_integrable_sq hfe_cont.aestronglyMeasurable).mpr
        (integrableOn_periodicBox_of_continuous (hfe_cont.pow 2))
    have hf_lp : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hf.1.mono (by decide))
    have hae : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f) :=
      ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hf_lp hfe_lp (fun m ↦ (hfe_fc m).symm)
    let C : ℝ := ∑' m, ‖perFourierCoeff L₁ L₂ h f m‖
    have hC : ∀ x, ‖fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f) x‖ ≤ C := fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_fourierEval_le_tsum_norm (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hf2) x
    have hmul_fe : MemLp (fun x ↦ fourierEval L₁ L₂ h (perFourierCoeff L₁ L₂ h f) x * g x) 2
        (volume.restrict (periodicBox L₁ L₂ h)) := by
      refine MemLp.mono' (hg.norm.const_mul C)
        (hfe_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    exact hmul_fe.ae_eq (hae.symm.mono fun x hx ↦ by simp [hx])
  have hm0 := hterm_lp (hcomp_mem 0) (hcomp_per 0) (hd_lp 0)
  have hm1 := hterm_lp (hcomp_mem 1) (hcomp_per 1) (hd_lp 1)
  have hm2 := hterm_lp hu3 hu3_per (hd_lp 2)
  have hdef : weakConvect3D (periodicBox L₁ L₂ h) uh u3 w =
      ((fun x ↦ uh x 0 * weakPartialDeriv (periodicBox L₁ L₂ h) 0 w x) +
        (fun x ↦ uh x 1 * weakPartialDeriv (periodicBox L₁ L₂ h) 1 w x)) +
        (fun x ↦ u3 x * weakPartialDeriv (periodicBox L₁ L₂ h) 2 w x) := rfl
  rw [hdef, perFourierCoeff_add (hm0.add hm1) hm2, perFourierCoeff_add hm0 hm1]
  have hcomm_mul : ∀ (f g : EuclideanSpace ℝ (Fin 3) → ℝ),
      (fun x ↦ f x * g x) = fun x ↦ g x * f x := fun f g ↦ funext fun x ↦ mul_comm _ _
  have h0 : perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0 * weakPartialDeriv (periodicBox L₁ L₂ h) 0 w x)
      k = fourierConv (perFourierCoeff L₁ L₂ h (fun x ↦ uh x 0))
        (fourierDerivCoeff L₁ L₂ h 0 (perFourierCoeff L₁ L₂ h w)) k := by
    rw [hcomm_mul, perFourierCoeff_mul_of_h2 hL₁ hL₂ hh (hd_lp 0) (hcomp_mem 0) (hcomp_per 0) k,
      fourierConv_comm, hd_fc 0]
  have h1 : perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1 * weakPartialDeriv (periodicBox L₁ L₂ h) 1 w x)
      k = fourierConv (perFourierCoeff L₁ L₂ h (fun x ↦ uh x 1))
        (fourierDerivCoeff L₁ L₂ h 1 (perFourierCoeff L₁ L₂ h w)) k := by
    rw [hcomm_mul, perFourierCoeff_mul_of_h2 hL₁ hL₂ hh (hd_lp 1) (hcomp_mem 1) (hcomp_per 1) k,
      fourierConv_comm, hd_fc 1]
  have h2 : perFourierCoeff L₁ L₂ h (fun x ↦ u3 x * weakPartialDeriv (periodicBox L₁ L₂ h) 2 w x)
      k = fourierConv (perFourierCoeff L₁ L₂ h u3)
        (fourierDerivCoeff L₁ L₂ h 2 (perFourierCoeff L₁ L₂ h w)) k := by
    rw [hcomm_mul, perFourierCoeff_mul_of_h2 hL₁ hL₂ hh (hd_lp 2) hu3 hu3_per k,
      fourierConv_comm, hd_fc 2]
  rw [h0, h1, h2, convect3DCoeff_def]

end PhysicalSpaceBridges

end TauCeti.PDE
