module

public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Borwein--Erdélyi Subarc Lower Bounds

This module develops symmetric unit-circle arcs `Complex.unitArc`, the Parseval full-circle base
case for `0 < L ≤ 1`, and an integral-free maximum-modulus proof of the Borwein--Erdélyi (1997)
subarc lower bound for univariate complex polynomials whose lowest nonzero coefficient has norm
bounded below and all of whose coefficients are uniformly bounded, together with specializations to
`{-1, 0, 1}` integer polynomials and non-vacuity and sharpness witnesses.

## Main declarations

- `Complex.unitArc`, `Complex.unitArc_def`, `Complex.mem_unitArc_iff`,
  `Complex.norm_eq_one_of_mem_unitArc`, `Complex.unitArc_subset_sphere`,
  `Complex.one_mem_unitArc`, `Complex.unitArc_nonempty`, `Complex.unitArc_anti`,
  `Complex.unitArc_eq_sphere_of_le_one`, `Complex.unitArc_eq_image_Icc`,
  `Complex.isCompact_unitArc`, `Complex.infinite_unitArc`.
- `Polynomial.bddAbove_norm_eval_image_unitArc`,
  `Polynomial.isGreatest_norm_eval_image_unitArc`,
  `Polynomial.exists_mem_unitArc_norm_eval_eq_sSup`, `Polynomial.parseval_unitArc_ge_one`.
- `Polynomial.borweinErdelyiConst`, `Polynomial.borweinErdelyiConst_def`,
  `Polynomial.borweinErdelyiConst_pos`,
  `Polynomial.borwein_erdelyi_subarc_lower_bound_scaled`,
  `Polynomial.borwein_erdelyi_sSup_unitArc_lower_bound_scaled`,
  `Polynomial.borwein_erdelyi_subarc_lower_bound_coeff`,
  `Polynomial.borwein_erdelyi_sSup_unitArc_lower_bound_coeff`,
  `Polynomial.borwein_erdelyi_subarc_lower_bound_int`,
  `Polynomial.borwein_erdelyi_sSup_unitArc_lower_bound_int`.
- `Polynomial.borwein_erdelyi_witness_one_add_X`,
  `Polynomial.borwein_erdelyi_witness_X_sub_X_sq`,
  `Polynomial.not_borwein_erdelyi_without_coeff_lower_bound`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

namespace Complex

/-- The symmetric unit-circle arc
$\{e^{i\varphi} : |\varphi| \le \pi / L\} \subseteq \mathbb{C}$. -/
def unitArc (L : ℝ) : Set ℂ :=
  {w : ℂ | ∃ φ : ℝ, |φ| ≤ π / L ∧ w = exp ((φ : ℂ) * I)}

/-- Unfolding equation for `Complex.unitArc`. -/
theorem unitArc_def (L : ℝ) :
    unitArc L = {w : ℂ | ∃ φ : ℝ, |φ| ≤ π / L ∧ w = exp ((φ : ℂ) * I)} := rfl

/-- Membership characterization for `Complex.unitArc`. -/
@[simp, grind =]
theorem mem_unitArc_iff {L : ℝ} {w : ℂ} :
    w ∈ unitArc L ↔ ∃ φ : ℝ, |φ| ≤ π / L ∧ w = exp ((φ : ℂ) * I) := Iff.rfl

/-- Every point on `Complex.unitArc L` lies on the unit circle. -/
theorem norm_eq_one_of_mem_unitArc {L : ℝ} {w : ℂ} (hw : w ∈ unitArc L) : ‖w‖ = 1 := by
  obtain ⟨φ, _, rfl⟩ := hw
  exact norm_exp_ofReal_mul_I φ

/-- The symmetric arc `Complex.unitArc L` is contained in the unit circle `Metric.sphere 0 1`. -/
theorem unitArc_subset_sphere (L : ℝ) : unitArc L ⊆ Metric.sphere (0 : ℂ) 1 := fun _ hw ↦
  mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mem_unitArc hw)

/-- For `0 < L`, the point `1` lies on `Complex.unitArc L`. -/
theorem one_mem_unitArc {L : ℝ} (hL : 0 < L) : (1 : ℂ) ∈ unitArc L :=
  ⟨0, by simp [div_nonneg Real.pi_pos.le hL.le], by simp⟩

/-- For `0 < L`, `Complex.unitArc L` is nonempty. -/
theorem unitArc_nonempty {L : ℝ} (hL : 0 < L) : (unitArc L).Nonempty := ⟨1, one_mem_unitArc hL⟩

/-- Antitonicity of `Complex.unitArc`: shrinking the aperture by `0 < L₁ ≤ L₂` shrinks the arc. -/
theorem unitArc_anti {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) :
    unitArc L₂ ⊆ unitArc L₁ := by
  rintro w ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ.trans (div_le_div_of_nonneg_left Real.pi_pos.le hL₁ hL), rfl⟩

/-- When `0 < L ≤ 1`, `Complex.unitArc L` covers the entire unit circle `Metric.sphere 0 1`. -/
theorem unitArc_eq_sphere_of_le_one {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    unitArc L = Metric.sphere (0 : ℂ) 1 := by
  refine (unitArc_subset_sphere L).antisymm fun w hw ↦ ?_
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hexp : w = exp ((w.arg : ℂ) * I) := by
    simpa [hnorm] using (norm_mul_exp_arg_mul_I w).symm
  exact ⟨w.arg, (abs_arg_le_pi w).trans (le_div_self Real.pi_pos.le hL0 hL1), hexp⟩

/-- Parametric representation of `Complex.unitArc L` as the image of `[-π / L, π / L]`. -/
theorem unitArc_eq_image_Icc (L : ℝ) :
    unitArc L = (fun φ : ℝ ↦ exp ((φ : ℂ) * I)) '' Set.Icc (-(π / L)) (π / L) := by
  ext w
  simp only [mem_unitArc_iff, Set.mem_image, Set.mem_Icc, abs_le]
  exact ⟨fun ⟨φ, hφ, hw⟩ ↦ ⟨φ, hφ, hw.symm⟩, fun ⟨φ, hφ, hw⟩ ↦ ⟨φ, hφ, hw.symm⟩⟩

/-- For every `L : ℝ`, `Complex.unitArc L` is compact. -/
theorem isCompact_unitArc (L : ℝ) : IsCompact (unitArc L) := by
  rw [unitArc_eq_image_Icc]
  exact isCompact_Icc.image (by fun_prop)

private theorem exp_ofReal_mul_I_injOn_Icc {a : ℝ} (ha : a < π) :
    Set.InjOn (fun φ : ℝ ↦ exp ((φ : ℂ) * I)) (Set.Icc (-a) a) := by
  intro φ₁ hφ₁ φ₂ hφ₂ heq
  have hexp : ∀ {φ : ℝ}, φ ∈ Set.Icc (-a) a → arg (exp ((φ : ℂ) * I)) = φ := fun {φ} hφ ↦ by
    rw [exp_mul_I]
    exact arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, ha], by linarith [hφ.2, ha]⟩
  calc
    φ₁ = arg (exp ((φ₁ : ℂ) * I)) := (hexp hφ₁).symm
    _ = arg (exp ((φ₂ : ℂ) * I)) := congrArg arg heq
    _ = φ₂ := hexp hφ₂

/-- For every `L > 0`, `Complex.unitArc L` is infinite. -/
theorem infinite_unitArc {L : ℝ} (hL : 0 < L) : (unitArc L).Infinite := by
  set M : ℝ := max L 2
  have hM_pos : 0 < M := by positivity
  have hlt : π / M < π := div_lt_self Real.pi_pos (by linarith [le_max_right L 2])
  have hpos : 0 < π / M := div_pos Real.pi_pos hM_pos
  have hM_inf : (unitArc M).Infinite := by
    rw [unitArc_eq_image_Icc]
    exact (Set.Icc_infinite (by linarith)).image (exp_ofReal_mul_I_injOn_Icc hlt)
  exact hM_inf.mono (unitArc_anti hL (le_max_left L 2))

end Complex

namespace Polynomial

section UnitArcAPI

/-- The image of `Complex.unitArc L` under `‖p.eval ·‖` is bounded above. -/
theorem bddAbove_norm_eval_image_unitArc (p : ℂ[X]) (L : ℝ) :
    BddAbove ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L) :=
  ((Complex.isCompact_unitArc L).image p.continuous.norm).bddAbove

/-- For `L > 0`, `‖p.eval ·‖` attains its supremum on `Complex.unitArc L` as a greatest value. -/
theorem isGreatest_norm_eval_image_unitArc (p : ℂ[X]) {L : ℝ} (hL : 0 < L) :
    IsGreatest ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L)
      (sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L)) := by
  have hcomp : IsCompact ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L) :=
    (Complex.isCompact_unitArc L).image p.continuous.norm
  exact ⟨hcomp.sSup_mem ((Complex.unitArc_nonempty hL).image _),
    fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩

/-- Every complex polynomial attains its supremum modulus on `Complex.unitArc L` when `L > 0`. -/
theorem exists_mem_unitArc_norm_eval_eq_sSup (p : ℂ[X]) {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Complex.unitArc L,
      ‖p.eval w‖ = sSup ((fun z : ℂ ↦ ‖p.eval z‖) '' Complex.unitArc L) :=
  (p.isGreatest_norm_eval_image_unitArc hL).1

/-- **Parseval full-circle base case**: if a polynomial $p \in \mathbb{C}[X]$ has some coefficient
with $|p_k| \ge 1$ and $0 < L \le 1$, then there exists $w \in \mathrm{unitArc}(L)$ with
$|p(w)| \ge 1$. -/
theorem parseval_unitArc_ge_one {p : ℂ[X]} {L : ℝ} {k : ℕ} (hk : 1 ≤ ‖p.coeff k‖)
    (hL0 : 0 < L) (hL1 : L ≤ 1) :
    ∃ w ∈ Complex.unitArc L, 1 ≤ ‖p.eval w‖ := by
  obtain ⟨w, hw_norm, hw_eq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  refine ⟨w, ?_, ?_⟩
  · rw [Complex.unitArc_eq_sphere_of_le_one hL0 hL1]
    exact mem_sphere_zero_iff_norm.mpr hw_norm
  · exact hk.trans
      ((p.norm_coeff_le_l2Norm k).trans (p.l2Norm_le_circleSupNorm.trans_eq hw_eq.symm))

end UnitArcAPI

section MaximumModulusProof

private def gammaParam (α : ℝ) : ℝ := 1 - α / (2 * π)

private def thetaMid (α : ℝ) : ℝ := (π + α / 2) / 2

private def auxWMap (α : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (Complex.I * (thetaMid α : ℂ)) * s ^ (gammaParam α : ℂ)

private def auxZMap (α : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (α : ℂ)) * (auxWMap α s - Complex.exp (Complex.I * (α : ℂ))) /
    (auxWMap α s - Complex.exp (-Complex.I * (α : ℂ)))

private def auxH (α : ℝ) (s : ℂ) : ℂ :=
  100 * (1 + (s + Complex.I) / (α : ℂ)) ^ 2 * ((s + 1) ^ 2 / s)

private def auxWeight (s : ℂ) : ℂ :=
  1 / 2 - (Complex.I / (π : ℂ)) * Complex.log s

private def auxAnchor (α : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-π / 2 + α / (2 * gammaParam α) : ℝ) : ℂ))

private def auxG (q : ℂ[X]) (α A M : ℝ) (s : ℂ) : ℂ :=
  (q.eval (auxZMap α s) / ((A : ℂ) * auxH α s)) *
    Complex.exp ((Real.log (A / M) : ℂ) * auxWeight s)

private lemma gammaParam_ge_three_fourths {α : ℝ} (hα1 : α ≤ π / 2) :
    3 / 4 ≤ gammaParam α := by
  rw [gammaParam]
  have hle : α / (2 * π) ≤ (π / 2) / (2 * π) :=
    div_le_div_of_nonneg_right hα1 (by positivity)
  have hpi : (π / 2) / (2 * π) = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
  linarith

private lemma gammaParam_lt_one {α : ℝ} (hα0 : 0 < α) : gammaParam α < 1 := by
  rw [gammaParam]; linarith [div_pos hα0 Real.two_pi_pos]

private lemma mem_slitPlane_of_re_nonneg_ne_zero {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.eq_or_lt with heq | hlt
  · exact Or.inr fun him ↦ hne (Complex.ext heq.symm him)
  · exact Or.inl hlt

private lemma auxWMap_polar {α : ℝ} {s : ℂ} (hs : s ≠ 0) :
    auxWMap α s = ((‖s‖ ^ gammaParam α : ℝ) : ℂ) *
      Complex.exp (((thetaMid α + gammaParam α * s.arg : ℝ) : ℂ) * Complex.I) := by
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hlog : Complex.log s = (Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hpow : s ^ (gammaParam α : ℂ) =
      ((‖s‖ ^ gammaParam α : ℝ) : ℂ) *
        Complex.exp (((gammaParam α * s.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hs, hlog, add_mul]
    rw [show (Real.log ‖s‖ : ℂ) * (gammaParam α : ℂ) =
        ((Real.log ‖s‖ * gammaParam α : ℝ) : ℂ) by push_cast; ring,
      show (s.arg : ℂ) * Complex.I * (gammaParam α : ℂ) =
        ((gammaParam α * s.arg : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hnorm_pos]
  rw [auxWMap, hpow]
  calc
    Complex.exp (Complex.I * (thetaMid α : ℂ)) *
        (((‖s‖ ^ gammaParam α : ℝ) : ℂ) *
          Complex.exp (((gammaParam α * s.arg : ℝ) : ℂ) * Complex.I))
      = ((‖s‖ ^ gammaParam α : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (thetaMid α : ℂ)) *
            Complex.exp (((gammaParam α * s.arg : ℝ) : ℂ) * Complex.I)) := by ring
    _ = ((‖s‖ ^ gammaParam α : ℝ) : ℂ) *
          Complex.exp (((thetaMid α + gammaParam α * s.arg : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma psi_bounds {α : ℝ} (hα1 : α ≤ π / 2) {s : ℂ} (hre : 0 ≤ s.re) :
    α / 2 ≤ thetaMid α + gammaParam α * s.arg ∧ thetaMid α + gammaParam α * s.arg ≤ π := by
  have harg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)
  have hγ_pos : 0 < gammaParam α := by linarith [gammaParam_ge_three_fourths hα1]
  have hlow_eq : thetaMid α + gammaParam α * (-(π / 2)) = α / 2 := by
    rw [thetaMid, gammaParam]; field_simp [Real.pi_ne_zero]; ring
  have hhi_eq : thetaMid α + gammaParam α * (π / 2) = π := by
    rw [thetaMid, gammaParam]; field_simp [Real.pi_ne_zero]; ring
  exact ⟨by linarith [mul_le_mul_of_nonneg_left harg.1 hγ_pos.le],
    by linarith [mul_le_mul_of_nonneg_left harg.2 hγ_pos.le]⟩

private lemma psi_lt_pi {α : ℝ} (hα1 : α ≤ π / 2) {s : ℂ} (hre : 0 < s.re ∨ s.im < 0) :
    thetaMid α + gammaParam α * s.arg < π := by
  have hγ_pos : 0 < gammaParam α := by linarith [gammaParam_ge_three_fourths hα1]
  have harg_lt : s.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (hre.imp_right Or.inl)
  have hhi_eq : thetaMid α + gammaParam α * (π / 2) = π := by
    rw [thetaMid, gammaParam]; field_simp [Real.pi_ne_zero]; ring
  linarith [mul_lt_mul_of_pos_left harg_lt hγ_pos]

private lemma norm_sq_r_mul_exp_sub_exp (r ψ φ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      r ^ 2 - 2 * r * Real.cos (ψ - φ) + 1 := by
  set z : ℂ := (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)
  have hre : z.re = r * Real.cos ψ - Real.cos φ := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = r * Real.sin ψ - Real.sin φ := by simp [z, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  linear_combination
    r ^ 2 * Real.cos_sq_add_sin_sq ψ + Real.cos_sq_add_sin_sq φ + 2 * r * Real.cos_sub ψ φ

private lemma norm_sq_r_mul_exp_sub_exp_sin (r ψ φ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      (r - 1) ^ 2 + 4 * r * Real.sin ((ψ - φ) / 2) ^ 2 := by
  rw [norm_sq_r_mul_exp_sub_exp]
  have hhalf : 1 - Real.cos (ψ - φ) = 2 * Real.sin ((ψ - φ) / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub ((ψ - φ) / 2)
    rw [show 2 * ((ψ - φ) / 2) = ψ - φ by ring] at h
    linarith
  linear_combination 2 * r * hhalf

private lemma norm_auxWMap_sub_exp_neg_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    0 < ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ := by
  rw [auxWMap_polar hne,
    show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  set r : ℝ := ‖s‖ ^ gammaParam α
  set ψ : ℝ := thetaMid α + gammaParam α * s.arg
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hψ := psi_bounds hα1 hre
  have hsin_pos : 0 < Real.sin ((ψ - -α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq_pos :
      0 < ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) -
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sq_r_mul_exp_sub_exp_sin]; positivity
  by_contra! hle
  have hsq0 :
      ‖(r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) -
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) -
      Complex.exp (((-α : ℝ) : ℂ) * Complex.I))]
  linarith

private lemma auxWMap_sub_exp_neg_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    auxWMap α s - Complex.exp (-Complex.I * (α : ℂ)) ≠ 0 :=
  norm_ne_zero_iff.mp (norm_auxWMap_sub_exp_neg_pos hα0 hα1 hre hne).ne'

private lemma one_sub_sq_norm_auxZMap {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    1 - ‖auxZMap α s‖ ^ 2 =
      4 * ‖s‖ ^ gammaParam α * Real.sin (thetaMid α + gammaParam α * s.arg) * Real.sin α /
        ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ ^ 2 := by
  set r : ℝ := ‖s‖ ^ gammaParam α
  have hdenom_pos : 0 < ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ ^ 2 :=
    pow_pos (norm_auxWMap_sub_exp_neg_pos hα0 hα1 hre hne) 2
  have hden_eq : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hnorm_exp : ‖Complex.exp (-Complex.I * (α : ℂ))‖ = 1 := by
    rw [hden_eq, Complex.norm_exp_ofReal_mul_I]
  have hz_norm : ‖auxZMap α s‖ =
      ‖auxWMap α s - Complex.exp (Complex.I * (α : ℂ))‖ /
        ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ := by
    rw [auxZMap, norm_div, norm_mul, hnorm_exp, one_mul]
  rw [hz_norm, div_pow, one_sub_div hdenom_pos.ne']
  congr 1
  rw [auxWMap_polar hne, mul_comm Complex.I (α : ℂ), hden_eq,
    norm_sq_r_mul_exp_sub_exp, norm_sq_r_mul_exp_sub_exp, sub_neg_eq_add]
  have hdiff : ∀ a b : ℝ, Real.cos (a - b) - Real.cos (a + b) = 2 * Real.sin a * Real.sin b :=
    fun a b ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  linear_combination 2 * r * hdiff (thetaMid α + gammaParam α * s.arg) α

private lemma norm_auxZMap_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) : ‖auxZMap α s‖ ≤ 1 := by
  have hψ := psi_bounds hα1 hre
  have hsinψ : 0 ≤ Real.sin (thetaMid α + gammaParam α * s.arg) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hψ.2
  have hsinα : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos])
  have h1 : 0 ≤ 1 - ‖auxZMap α s‖ ^ 2 := by
    rw [one_sub_sq_norm_auxZMap hα0 hα1 hre hne]; positivity
  nlinarith [norm_nonneg (auxZMap α s)]

private lemma norm_auxZMap_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) (hstrict : 0 < s.re ∨ s.im < 0) :
    ‖auxZMap α s‖ < 1 := by
  have hψ := psi_bounds hα1 hre
  have hsinψ : 0 < Real.sin (thetaMid α + gammaParam α * s.arg) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (psi_lt_pi hα1 hstrict)
  have hsinα : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hr_pos : 0 < ‖s‖ ^ gammaParam α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hden_pos : 0 < ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ ^ 2 :=
    pow_pos (norm_auxWMap_sub_exp_neg_pos hα0 hα1 hre hne) 2
  have h1 : 0 < 1 - ‖auxZMap α s‖ ^ 2 := by
    rw [one_sub_sq_norm_auxZMap hα0 hα1 hre hne]; positivity
  nlinarith [norm_nonneg (auxZMap α s)]

private lemma auxZMap_mem_unitArc_of_im_pos {L : ℝ} (hL2 : 2 ≤ L)
    {s : ℂ} (hre : s.re = 0) (him : 0 < s.im) :
    auxZMap (π / L) s ∈ Complex.unitArc L := by
  set α : ℝ := π / L
  have hL_pos : 0 < L := by linarith
  have hα0 : 0 < α := div_pos Real.pi_pos hL_pos
  have hα1 : α ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hL2
  have hne : s ≠ 0 := by intro hs; rw [hs] at him; simp at him
  have hψ_eq : thetaMid α + gammaParam α * s.arg = π := by
    rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩, thetaMid, gammaParam]
    field_simp [Real.pi_ne_zero]; ring
  set r : ℝ := ‖s‖ ^ gammaParam α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hw_eq : auxWMap α s = -(r : ℂ) := by
    rw [auxWMap_polar hne, hψ_eq, Complex.exp_pi_mul_I]; ring
  set u : ℂ := (r : ℂ) + Complex.exp ((α : ℂ) * Complex.I)
  have hu_re : 0 < u.re := by
    have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα1⟩
    rw [show u.re = r + Real.cos α by simp [u, Complex.exp_ofReal_mul_I_re]]
    linarith
  have hu_im : 0 < u.im := by
    rw [show u.im = Real.sin α by simp [u, Complex.exp_ofReal_mul_I_im]]
    exact Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hu_ne : u ≠ 0 := by intro hu; rw [hu] at hu_re; simp at hu_re
  have hu_arg_pos : 0 < u.arg := by
    have hnn := Complex.arg_nonneg_iff.mpr hu_im.le
    refine lt_of_le_of_ne hnn fun h ↦ ?_
    have := Complex.arg_eq_zero_iff.mp h.symm
    linarith
  have hu_arg_lt : u.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  have hu_norm_gt : 1 < ‖u‖ := by
    have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα1⟩
    have hsq : 1 < ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hure : u.re = r + Real.cos α := by simp [u, Complex.exp_ofReal_mul_I_re]
      have huim : u.im = Real.sin α := by simp [u, Complex.exp_ofReal_mul_I_im]
      rw [hure, huim]
      nlinarith [Real.cos_sq_add_sin_sq α]
    nlinarith [norm_nonneg u]
  have hsin_lt : Real.sin u.arg < Real.sin α := by
    have him_eq : u.im = ‖u‖ * Real.sin u.arg := by
      have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I u)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im] at h
      exact h.symm
    have hsin_eq : Real.sin α = ‖u‖ * Real.sin u.arg := by
      rw [← him_eq]; simp [u, Complex.exp_ofReal_mul_I_im]
    have hsin_u_pos : 0 < Real.sin u.arg :=
      Real.sin_pos_of_pos_of_lt_pi hu_arg_pos (by linarith [Real.pi_pos])
    nlinarith
  have hu_arg_lt_α : u.arg < α := by
    by_contra! hle
    have hle_sin := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hα1⟩ ⟨by linarith [Real.pi_pos], hu_arg_lt.le⟩ hle
    linarith
  have hu_conj : (r : ℂ) + Complex.exp (-Complex.I * (α : ℂ)) = (starRingEnd ℂ) u := by
    simp only [u, map_add, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
    ring_nf
  have hu_polar : u = (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have hconj_polar :
      (starRingEnd ℂ) u = (‖u‖ : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [hu_polar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have hz_eq : auxZMap α s = Complex.exp (((2 * u.arg - α : ℝ) : ℂ) * Complex.I) := by
    have hu_norm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
    rw [auxZMap, hw_eq]
    have hnum : -(r : ℂ) - Complex.exp (Complex.I * (α : ℂ)) = -u := by
      simp [u, mul_comm]; ring
    have hden : -(r : ℂ) - Complex.exp (-Complex.I * (α : ℂ)) = -(starRingEnd ℂ) u := by
      rw [← hu_conj]; ring
    have hdiv : u / (starRingEnd ℂ) u =
        Complex.exp (((2 * u.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => arg 2; rw [hconj_polar]
      conv_lhs => arg 1; rw [hu_polar]
      rw [mul_div_mul_left _ _ hu_norm_ne, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [hnum, hden, mul_neg, neg_div_neg_eq, mul_div_assoc, hdiv, ← Complex.exp_add]
    congr 1; push_cast; ring
  exact ⟨2 * u.arg - α, abs_le.mpr ⟨by linarith, by linarith⟩, hz_eq⟩

private lemma auxAnchor_props {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2) :
    let s₀ := auxAnchor α
    ‖s₀‖ = 1 ∧ 0 < s₀.re ∧ auxZMap α s₀ = 0 ∧ ‖auxH α s₀‖ ≤ 1600 ∧
      α / (2 * π) ≤ (auxWeight s₀).re := by
  set γ : ℝ := gammaParam α
  have hγ_ge : 3 / 4 ≤ γ := gammaParam_ge_three_fourths hα1
  have hγ_lt : γ < 1 := gammaParam_lt_one hα0
  have hγ_pos : 0 < γ := by linarith
  let φ₀ : ℝ := -π / 2 + α / (2 * γ)
  let s₀ : ℂ := auxAnchor α
  have hs₀_eq : s₀ = Complex.exp ((φ₀ : ℂ) * Complex.I) := by
    dsimp only [s₀, auxAnchor, φ₀]; congr 1; push_cast; ring
  have hφ₀_low : -(π / 2) < φ₀ := by
    have : 0 < α / (2 * γ) := by positivity
    dsimp only [φ₀]; linarith
  have hφ₀_hi : φ₀ ≤ -(π / 6) := by
    have h1 : α / (2 * γ) ≤ π / 3 := by
      calc
        α / (2 * γ) ≤ (π / 2) / (2 * (3 / 4)) := by gcongr
        _ = π / 3 := by ring
    dsimp only [φ₀]; linarith
  have hφ₀_lt_pi2 : φ₀ < π / 2 := by linarith [Real.pi_pos]
  have hs₀_norm : ‖s₀‖ = 1 := by rw [hs₀_eq]; exact Complex.norm_exp_ofReal_mul_I φ₀
  have hs₀_re : 0 < s₀.re := by
    rw [hs₀_eq, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨hφ₀_low, hφ₀_lt_pi2⟩
  have hs₀_ne : s₀ ≠ 0 := norm_ne_zero_iff.mp (hs₀_norm.symm ▸ one_ne_zero)
  have hs₀_arg : s₀.arg = φ₀ := by
    rw [hs₀_eq, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [Real.pi_pos, hφ₀_low], by linarith [Real.pi_pos, hφ₀_lt_pi2]⟩
  have hz_eq : auxZMap α s₀ = 0 := by
    have hψ : thetaMid α + γ * s₀.arg = α := by
      rw [hs₀_arg]
      dsimp only [φ₀]
      rw [mul_add, show γ * (α / (2 * γ)) = α / 2 by field_simp [hγ_pos.ne']]
      have hγ_eq : γ = 1 - α / (2 * π) := rfl
      rw [hγ_eq, thetaMid]
      field_simp [Real.pi_ne_zero]
      ring
    have hw_eq : auxWMap α s₀ = Complex.exp (Complex.I * (α : ℂ)) := by
      rw [auxWMap_polar hs₀_ne, hs₀_norm, Real.one_rpow, Complex.ofReal_one, one_mul]
      change Complex.exp (((thetaMid α + γ * s₀.arg : ℝ) : ℂ) * Complex.I) = _
      rw [hψ, mul_comm]
    rw [auxZMap, hw_eq, sub_self, mul_zero, zero_div]
  have hshift_norm : ‖s₀ + Complex.I‖ ≤ α / (2 * γ) := by
    have hmI : -Complex.I = Complex.exp (Complex.I * ((-π / 2 : ℝ) : ℂ)) := by
      rw [mul_comm, Complex.exp_mul_I,
        show ((-π / 2 : ℝ) : ℂ) = -((π : ℂ) / 2) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hfac : s₀ = Complex.exp (Complex.I * ((-π / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((α / (2 * γ) : ℝ) : ℂ)) := by
      dsimp only [s₀]; rw [auxAnchor, ← Complex.exp_add]; congr 1; push_cast; ring
    have hid : s₀ + Complex.I = Complex.exp (Complex.I * ((-π / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((α / (2 * γ) : ℝ) : ℂ)) - 1) := by
      rw [hfac, mul_sub, mul_one, ← hmI, sub_neg_eq_add]
    have hrot : ‖Complex.exp (Complex.I * ((-π / 2 : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hid, norm_mul, hrot, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_of_nonneg (by positivity))
  have h1_bound : ‖1 + (s₀ + Complex.I) / (α : ℂ)‖ ≤ 2 := by
    calc
      ‖1 + (s₀ + Complex.I) / (α : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(s₀ + Complex.I) / (α : ℂ)‖ :=
        norm_add_le _ _
      _ = 1 + ‖s₀ + Complex.I‖ / α := by
        rw [norm_one, norm_div, Complex.norm_of_nonneg hα0.le]
      _ ≤ 1 + (α / (2 * γ)) / α := by gcongr
      _ = 1 + 1 / (2 * γ) := by congr 1; field_simp [hα0.ne', hγ_pos.ne']
      _ ≤ 2 := by linarith [(div_le_one (by positivity)).mpr (by linarith : 1 ≤ 2 * γ)]
  have h2_bound : ‖(s₀ + 1) ^ 2 / s₀‖ ≤ 4 := by
    rw [norm_div, hs₀_norm, div_one, norm_pow]
    have hs1 : ‖s₀ + 1‖ ≤ 2 :=
      (norm_add_le s₀ 1).trans_eq (by rw [hs₀_norm, norm_one]; norm_num)
    nlinarith [norm_nonneg (s₀ + 1)]
  have hH_bound : ‖auxH α s₀‖ ≤ 1600 := by
    rw [auxH, norm_mul, norm_mul, show (100 : ℂ) = ((100 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num), norm_pow]
    have hsq : ‖1 + (s₀ + Complex.I) / (α : ℂ)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (1 + (s₀ + Complex.I) / (α : ℂ))]
    calc
      100 * ‖1 + (s₀ + Complex.I) / (α : ℂ)‖ ^ 2 * ‖(s₀ + 1) ^ 2 / s₀‖
        ≤ 100 * 4 * 4 := by gcongr
      _ = 1600 := by norm_num
  have hW_re : α / (2 * π) ≤ (auxWeight s₀).re := by
    have hlog : Complex.log s₀ = (φ₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hs₀_norm, hs₀_arg]
    have hre : (auxWeight s₀).re = α / (2 * π * γ) := by
      rw [auxWeight, hlog]; simp [Complex.div_re, Complex.mul_re, φ₀]
      field_simp [Real.pi_ne_zero, hγ_pos.ne']; ring
    rw [hre, show α / (2 * π * γ) = (α / (2 * π)) * γ⁻¹ by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hγ_pos).mpr hγ_lt.le)
  exact ⟨hs₀_norm, hs₀_re, hz_eq, hH_bound, hW_re⟩

private lemma auxWeight_re {s : ℂ} (_hs : s ≠ 0) :
    (auxWeight s).re = 1 / 2 + s.arg / π := by
  have hlog : Complex.log s = (Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [auxWeight, hlog]; simp [Complex.div_re, Complex.mul_re]; ring

private lemma auxWeight_re_mem_Icc {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    0 ≤ (auxWeight s).re ∧ (auxWeight s).re ≤ 1 := by
  rw [auxWeight_re hne]
  have harg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)
  constructor <;> linarith [div_le_div_of_nonneg_right harg.1 Real.pi_pos.le,
    div_le_div_of_nonneg_right harg.2 Real.pi_pos.le,
    show (-(π / 2)) / π = -(1 / 2) by field_simp [Real.pi_ne_zero],
    show (π / 2) / π = 1 / 2 by field_simp [Real.pi_ne_zero]]

private lemma auxWeight_re_eq_one_of_im_pos {s : ℂ} (hre : s.re = 0) (him : 0 < s.im) :
    (auxWeight s).re = 1 := by
  have hne : s ≠ 0 := by intro hs; rw [hs] at him; simp at him
  rw [auxWeight_re hne, Complex.arg_eq_pi_div_two_iff.mpr ⟨hre, him⟩]
  field_simp [Real.pi_ne_zero]; norm_num

private lemma auxWeight_re_eq_zero_of_im_neg {s : ℂ} (hre : s.re = 0) (him : s.im < 0) :
    (auxWeight s).re = 0 := by
  have hne : s ≠ 0 := by intro hs; rw [hs] at him; simp at him
  rw [auxWeight_re hne, Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, him⟩]
  field_simp [Real.pi_ne_zero]; ring

private lemma norm_one_add_shift_ge_one {α : ℝ} (hα0 : 0 < α) {s : ℂ} (hre : 0 ≤ s.re) :
    1 ≤ ‖1 + (s + Complex.I) / (α : ℂ)‖ := by
  have hre_ge : 1 ≤ (1 + (s + Complex.I) / (α : ℂ)).re := by
    have hdiv : ((s + Complex.I) / (α : ℂ)).re = s.re / α := by
      simp [Complex.div_re]; field_simp [hα0.ne']
    rw [Complex.add_re, Complex.one_re, hdiv]
    linarith [div_nonneg hre hα0.le]
  exact hre_ge.trans (Complex.re_le_norm _)

private lemma norm_auxH_eq {α : ℝ} (_hα0 : 0 < α) {s : ℂ} (_hne : s ≠ 0) :
    ‖auxH α s‖ = 100 * ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 * (‖s + 1‖ ^ 2 / ‖s‖) := by
  rw [auxH, norm_mul, norm_mul, show (100 : ℂ) = ((100 : ℝ) : ℂ) by norm_num,
    Complex.norm_of_nonneg (by norm_num), norm_pow, norm_div, norm_pow]

private lemma auxH_ne_zero {α : ℝ} (hα0 : 0 < α) {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    auxH α s ≠ 0 := by
  have h1 : 1 ≤ ‖1 + (s + Complex.I) / (α : ℂ)‖ := norm_one_add_shift_ge_one hα0 hre
  have h2 : 1 ≤ ‖s + 1‖ := (by simp; linarith : 1 ≤ (s + 1).re).trans (Complex.re_le_norm _)
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hne
  have hnorm_pos : 0 < ‖auxH α s‖ := by rw [norm_auxH_eq hα0 hne]; positivity
  exact norm_ne_zero_iff.mp hnorm_pos.ne'

private lemma norm_auxH_ge_two_hundred_of_im_pos {α : ℝ} (hα0 : 0 < α)
    {s : ℂ} (hre : s.re = 0) (him : 0 < s.im) : 200 ≤ ‖auxH α s‖ := by
  have hne : s ≠ 0 := by intro hs; rw [hs] at him; simp at him
  rw [norm_auxH_eq hα0 hne]
  have h1 : 1 ≤ ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 := by
    nlinarith [norm_one_add_shift_ge_one hα0 hre.ge]
  have h2 : 2 ≤ ‖s + 1‖ ^ 2 / ‖s‖ := by
    have hs_eq : s = (s.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    have hnorm_s : ‖s‖ = s.im := by
      conv_lhs => rw [hs_eq]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg him.le]
    have hnorm_s1 : ‖s + 1‖ ^ 2 = s.im ^ 2 + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hre]; ring
    rw [hnorm_s, hnorm_s1, le_div_iff₀ him]
    nlinarith [sq_nonneg (s.im - 1)]
  calc
    200 = 100 * 1 * 2 := by norm_num
    _ ≤ 100 * ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 * (‖s + 1‖ ^ 2 / ‖s‖) := by gcongr

private lemma norm_auxH_ge_of_norm_eq_eps {α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {s : ℂ} (hre : 0 ≤ s.re) (hnorm : ‖s‖ = ε) :
    25 / ε ≤ ‖auxH α s‖ := by
  have hne : s ≠ 0 := norm_ne_zero_iff.mp (hnorm.symm ▸ hε0.ne')
  rw [norm_auxH_eq hα0 hne, hnorm]
  have h1 : 1 ≤ ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 := by
    nlinarith [norm_one_add_shift_ge_one hα0 hre]
  have hs1 : 1 / 2 ≤ ‖s + 1‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-s)
    simp only [sub_neg_eq_add, add_comm (1 : ℂ) s, norm_one, norm_neg, hnorm] at htri
    linarith
  have hs1_sq : 1 / 4 ≤ ‖s + 1‖ ^ 2 := by nlinarith
  calc
    25 / ε = 100 * 1 * ((1 / 4) / ε) := by ring
    _ ≤ 100 * ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 * (‖s + 1‖ ^ 2 / ε) := by gcongr

private lemma norm_auxH_ge_of_norm_eq_R {α R : ℝ} (hα0 : 0 < α) (hR2 : 2 ≤ R)
    {s : ℂ} (hre : 0 ≤ s.re) (hnorm : ‖s‖ = R) :
    25 * R ≤ ‖auxH α s‖ := by
  have hR0 : 0 < R := by linarith
  have hne : s ≠ 0 := norm_ne_zero_iff.mp (hnorm.symm ▸ hR0.ne')
  rw [norm_auxH_eq hα0 hne, hnorm]
  have h1 : 1 ≤ ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 := by
    nlinarith [norm_one_add_shift_ge_one hα0 hre]
  have hs1 : R / 2 ≤ ‖s + 1‖ := by
    have htri := norm_sub_norm_le s (-1 : ℂ)
    simp only [sub_neg_eq_add, norm_neg, norm_one, hnorm] at htri
    linarith
  have hs1_sq : (R / 2) ^ 2 ≤ ‖s + 1‖ ^ 2 := by nlinarith
  calc
    25 * R = 100 * 1 * ((R / 2) ^ 2 / R) := by field_simp [hR0.ne']; ring
    _ ≤ 100 * ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 * (‖s + 1‖ ^ 2 / R) := by gcongr

private lemma norm_eval_le_div_one_sub_norm (q : ℂ[X]) {A : ℝ} (hA : 0 ≤ A)
    (hup : ∀ j, ‖q.coeff j‖ ≤ A) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖q.eval z‖ ≤ A / (1 - ‖z‖) := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  calc
    ‖q.eval z‖ = ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * z ^ i‖ := by
      rw [eval_eq_sum_range]
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * ‖z‖ ^ i := by simp [norm_pow]
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), A * ‖z‖ ^ i := by gcongr with i; exact hup i
    _ = A * ∑ i ∈ Finset.range (q.natDegree + 1), ‖z‖ ^ i := by rw [← Finset.mul_sum]
    _ = A * ((‖z‖ ^ (q.natDegree + 1) - 1) / (‖z‖ - 1)) := by rw [geom_sum_eq hz.ne]
    _ = A * ((1 - ‖z‖ ^ (q.natDegree + 1)) / (1 - ‖z‖)) := by
      congr 1; field_simp [h1z.ne', sub_ne_zero.mpr hz.ne]; ring
    _ ≤ A * (1 / (1 - ‖z‖)) := by
      gcongr; linarith [pow_nonneg (norm_nonneg z) (q.natDegree + 1)]
    _ = A / (1 - ‖z‖) := by ring

private lemma rpow_sq_sub_one_div_bound {γ t : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : 0 < t) :
    let r := t ^ γ
    ((1 / 2 ≤ t ∧ t ≤ 2) → (r - 1) ^ 2 / r ≤ 2 * (t - 1) ^ 2) ∧
      (2 < t → (r - 1) ^ 2 / r ≤ t) ∧ (t < 1 / 2 → (r - 1) ^ 2 / r ≤ 1 / t) := by
  set r : ℝ := t ^ γ
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht γ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ht1, ht2⟩
    rcases le_or_gt 1 t with h1t | ht1'
    · have hr_ge1 : 1 ≤ r := Real.one_le_rpow h1t hγ0
      have hr_le_t : r ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_le h1t hγ1
      have hsq : (r - 1) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
      calc
        (r - 1) ^ 2 / r ≤ (r - 1) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hr_ge1
        _ ≤ 2 * (t - 1) ^ 2 := by linarith [sq_nonneg (t - 1)]
    · have hr_le1 : r ≤ 1 := Real.rpow_le_one ht.le ht1'.le hγ0
      have ht_le_r : t ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1'.le hγ1
      have hsq : (r - 1) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
      calc
        (r - 1) ^ 2 / r ≤ (t - 1) ^ 2 / (1 / 2) :=
          (div_le_div_of_nonneg_right hsq (by positivity)).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (ht1.trans ht_le_r))
        _ = 2 * (t - 1) ^ 2 := by ring
  · intro ht2
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow (by linarith) hγ0
    have hr_le_t : r ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1
    calc
      (r - 1) ^ 2 / r ≤ r ^ 2 / r := div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
      _ = r := by field_simp [hr_pos.ne']
      _ ≤ t := hr_le_t
  · intro ht12
    have hr_le1 : r ≤ 1 := Real.rpow_le_one ht.le (by linarith) hγ0
    have ht_le_r : t ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_ge ht (by linarith) hγ1
    exact (div_le_div_of_nonneg_right (by nlinarith) hr_pos.le).trans
      (div_le_div_of_nonneg_left zero_le_one ht ht_le_r)

private lemma real_subarc_comparison {α t qr : ℝ} (ht : 0 < t)
    (hmid : (1 / 2 ≤ t ∧ t ≤ 2) → qr ≤ 2 * (t - 1) ^ 2)
    (hhi : 2 < t → qr ≤ t) (hlo : t < 1 / 2 → qr ≤ 1 / t) :
    4 * qr / α ^ 2 + 9 ≤ 100 * (1 + (t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by
  have ht_sum_ge2 : 2 ≤ (t ^ 2 + 1) / t := (le_div_iff₀ ht).mpr (by nlinarith [sq_nonneg (t - 1)])
  have hterm_a : 200 ≤ 100 * ((t ^ 2 + 1) / t) := by nlinarith
  have hsplit : 100 * (1 + (t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) =
      100 * ((t ^ 2 + 1) / t) + 100 * ((t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by ring
  rw [hsplit]
  suffices h : 4 * qr / α ^ 2 ≤ 100 * ((t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) by linarith
  by_cases ht12 : t < 1 / 2
  · have hqr : qr ≤ 1 / t := hlo ht12
    have h1 : 4 * qr / α ^ 2 ≤ 4 * (1 / t) / α ^ 2 := by gcongr
    have h2 : 4 * (1 / t) / α ^ 2 ≤ 25 * (1 / t) / α ^ 2 := by gcongr; norm_num
    have h3 : 25 * (1 / t) / α ^ 2 = 100 * ((1 / 4) / α ^ 2) * (1 / t) := by ring
    have h4 : 1 / 4 ≤ (t - 1) ^ 2 := by nlinarith
    have h5 : 1 / t ≤ (t ^ 2 + 1) / t := div_le_div_of_nonneg_right (by nlinarith) ht.le
    have h6 : 100 * ((1 / 4) / α ^ 2) * (1 / t) ≤
        100 * ((t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by gcongr
    linarith
  · by_cases ht2 : 2 < t
    · have hqr : qr ≤ t := hhi ht2
      have h1 : 4 * qr / α ^ 2 ≤ 100 * (1 / α ^ 2) * t := by
        calc
          4 * qr / α ^ 2 ≤ 4 * t / α ^ 2 := by gcongr
          _ ≤ 100 * t / α ^ 2 := by gcongr; norm_num
          _ = 100 * (1 / α ^ 2) * t := by ring
      have h2 : 1 ≤ (t - 1) ^ 2 := by nlinarith
      have h3 : t ≤ (t ^ 2 + 1) / t := (le_div_iff₀ ht).mpr (by nlinarith)
      have h4 : 100 * (1 / α ^ 2) * t ≤ 100 * ((t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by
        gcongr
      linarith
    · have hqr : qr ≤ 2 * (t - 1) ^ 2 := hmid ⟨by linarith, by linarith⟩
      have h1 : 4 * qr / α ^ 2 ≤ 100 * ((t - 1) ^ 2 / α ^ 2) * 2 := by
        calc
          4 * qr / α ^ 2 ≤ 4 * (2 * (t - 1) ^ 2) / α ^ 2 := by gcongr
          _ = 8 * (t - 1) ^ 2 / α ^ 2 := by ring
          _ ≤ 200 * (t - 1) ^ 2 / α ^ 2 := by gcongr; norm_num
          _ = 100 * ((t - 1) ^ 2 / α ^ 2) * 2 := by ring
      have h2 : 100 * ((t - 1) ^ 2 / α ^ 2) * 2 ≤
          100 * ((t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by gcongr
      linarith

private lemma inv_one_sub_norm_auxZMap_le_norm_auxH {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {s : ℂ} (hre : s.re = 0) (him : s.im < 0) : (1 - ‖auxZMap α s‖)⁻¹ ≤ ‖auxH α s‖ := by
  set t : ℝ := -s.im
  have ht : 0 < t := neg_pos.mpr him
  have hs_eq : s = -((t : ℂ) * Complex.I) := Complex.ext (by simp [hre]) (by simp [t])
  have hne : s ≠ 0 := by intro hs; rw [hs] at him; simp at him
  have hnorm_s : ‖s‖ = t := by
    rw [hs_eq, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht.le]
  have hψ_eq : thetaMid α + gammaParam α * s.arg = α / 2 := by
    rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hre, him⟩, thetaMid, gammaParam]
    field_simp [Real.pi_ne_zero]; ring
  set r : ℝ := ‖s‖ ^ gammaParam α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
  have hden_eq : ‖auxWMap α s - Complex.exp (-Complex.I * (α : ℂ))‖ ^ 2 =
      (r - 1) ^ 2 + 4 * r * Real.sin (3 * α / 4) ^ 2 := by
    rw [auxWMap_polar hne,
      show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_sq_r_mul_exp_sub_exp_sin]
    change (r - 1) ^ 2 + 4 * r * Real.sin ((thetaMid α + gammaParam α * s.arg - -α) / 2) ^ 2 = _
    rw [hψ_eq, show (α / 2 - -α) / 2 = 3 * α / 4 by ring]
  have hsin_half : α / π ≤ Real.sin (α / 2) :=
    (by ring : α / π = 2 / π * (α / 2)) ▸
      Real.mul_le_sin (by linarith : 0 ≤ α / 2) (by linarith : α / 2 ≤ π / 2)
  have hsin_α : 2 / π * α ≤ Real.sin α := Real.mul_le_sin hα0.le hα1
  have hsin_34 : Real.sin (3 * α / 4) ≤ 3 * α / 4 := Real.sin_le (by linarith)
  have hsin_34_nn : 0 ≤ Real.sin (3 * α / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_half_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_half_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsin_prod_ge : 2 * α ^ 2 / π ^ 2 ≤ Real.sin (α / 2) * Real.sin α := by
    calc
      2 * α ^ 2 / π ^ 2 = (α / π) * (2 / π * α) := by ring
      _ ≤ Real.sin (α / 2) * Real.sin α :=
        mul_le_mul hsin_half hsin_α (by positivity) hsin_half_nn
  have hsin_prod_pos : 0 < Real.sin (α / 2) * Real.sin α := mul_pos hsin_half_pos hsin_α_pos
  have hz_lt1 : ‖auxZMap α s‖ < 1 := norm_auxZMap_lt_one hα0 hα1 hre.ge hne (Or.inr him)
  have h1_sub : 1 - ‖auxZMap α s‖ ^ 2 =
      4 * r * Real.sin (α / 2) * Real.sin α /
        ((r - 1) ^ 2 + 4 * r * Real.sin (3 * α / 4) ^ 2) := by
    rw [one_sub_sq_norm_auxZMap hα0 hα1 hre.ge hne, hden_eq]
    change 4 * r * Real.sin (thetaMid α + gammaParam α * s.arg) * Real.sin α / _ = _
    rw [hψ_eq]
  have hinv_le : (1 - ‖auxZMap α s‖)⁻¹ ≤ 4 * ((r - 1) ^ 2 / r) / α ^ 2 + 9 := by
    have h1z_pos : 0 < 1 - ‖auxZMap α s‖ := sub_pos.mpr hz_lt1
    have hstep1 : (1 - ‖auxZMap α s‖)⁻¹ ≤ 2 / (1 - ‖auxZMap α s‖ ^ 2) := by
      have hfac : 1 - ‖auxZMap α s‖ ^ 2 = (1 - ‖auxZMap α s‖) * (1 + ‖auxZMap α s‖) := by ring
      rw [inv_eq_one_div, div_le_div_iff₀ h1z_pos (by rw [hfac]; positivity)]
      nlinarith [norm_nonneg (auxZMap α s)]
    have hstep2 : 2 / (1 - ‖auxZMap α s‖ ^ 2) =
        ((r - 1) ^ 2 / r) / (2 * (Real.sin (α / 2) * Real.sin α)) +
          2 * Real.sin (3 * α / 4) ^ 2 / (Real.sin (α / 2) * Real.sin α) := by
      rw [h1_sub]; field_simp [hr_pos.ne', hsin_prod_pos.ne']; ring
    have hpi2 : π ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hterm1 : ((r - 1) ^ 2 / r) / (2 * (Real.sin (α / 2) * Real.sin α)) ≤
        4 * ((r - 1) ^ 2 / r) / α ^ 2 := by
      calc
        ((r - 1) ^ 2 / r) / (2 * (Real.sin (α / 2) * Real.sin α))
          ≤ ((r - 1) ^ 2 / r) / (2 * (2 * α ^ 2 / π ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        _ = (π ^ 2 / 4) * ((r - 1) ^ 2 / r) / α ^ 2 := by
          field_simp [Real.pi_ne_zero, hα0.ne']; norm_num
        _ ≤ 4 * ((r - 1) ^ 2 / r) / α ^ 2 := by gcongr; linarith
    have hterm2 : 2 * Real.sin (3 * α / 4) ^ 2 / (Real.sin (α / 2) * Real.sin α) ≤ 9 := by
      calc
        2 * Real.sin (3 * α / 4) ^ 2 / (Real.sin (α / 2) * Real.sin α)
          ≤ 2 * (3 * α / 4) ^ 2 / (2 * α ^ 2 / π ^ 2) := by gcongr
        _ = (9 / 16) * π ^ 2 := by field_simp [Real.pi_ne_zero, hα0.ne']; norm_num
        _ ≤ 9 := by linarith
    linarith
  have hH_eq : ‖auxH α s‖ = 100 * (1 + (t - 1) ^ 2 / α ^ 2) * ((t ^ 2 + 1) / t) := by
    rw [norm_auxH_eq hα0 hne, hnorm_s]
    have h1 : ‖1 + (s + Complex.I) / (α : ℂ)‖ ^ 2 = 1 + (t - 1) ^ 2 / α ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs_eq, Complex.div_re, Complex.div_im]; field_simp [hα0.ne']; ring
    have h2 : ‖s + 1‖ ^ 2 = t ^ 2 + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hs_eq]; ring
    rw [h1, h2]
  obtain ⟨hmid, hhi, hlo⟩ := rpow_sq_sub_one_div_bound
    (by linarith [gammaParam_ge_three_fourths hα1]) (gammaParam_lt_one hα0).le ht
  have hr_eq : r = t ^ gammaParam α := by rw [← hnorm_s]
  rw [hH_eq]
  refine hinv_le.trans ?_
  rw [hr_eq]
  exact real_subarc_comparison ht hmid hhi hlo

private lemma differentiableAt_auxG (q : ℂ[X]) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    {A : ℝ} (hA : A ≠ 0) (M : ℝ) {s : ℂ} (hre : 0 ≤ s.re) (hne : s ≠ 0) :
    DifferentiableAt ℂ (auxG q α A M) s := by
  have hslit : s ∈ Complex.slitPlane := mem_slitPlane_of_re_nonneg_ne_zero hre hne
  have hlog : DifferentiableAt ℂ Complex.log s := DifferentiableAt.clog differentiableAt_id hslit
  have hcpow : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ (gammaParam α : ℂ)) s :=
    DifferentiableAt.cpow_const differentiableAt_id hslit
  have hw : DifferentiableAt ℂ (auxWMap α) s := hcpow.const_mul _
  have hz : DifferentiableAt ℂ (auxZMap α) s :=
    ((hw.sub_const _).const_mul _).div (hw.sub_const _)
      (auxWMap_sub_exp_neg_ne_zero hα0 hα1 hre hne)
  have hq : DifferentiableAt ℂ (fun x : ℂ ↦ q.eval (auxZMap α x)) s :=
    q.differentiableAt.comp s hz
  have hH : DifferentiableAt ℂ (auxH α) s := by
    have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (x + Complex.I) / (α : ℂ)) s :=
      ((differentiableAt_id.add (differentiableAt_const _)).div_const _).const_add _
    have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ (x + 1) ^ 2 / x) s :=
      ((differentiableAt_id.add (differentiableAt_const _)).pow 2).div differentiableAt_id hne
    exact ((h1.pow 2).const_mul _).mul h2
  have hW : DifferentiableAt ℂ auxWeight s := (hlog.const_mul _).const_sub _
  have hAH_ne : (A : ℂ) * auxH α s ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hA) (auxH_ne_zero hα0 hre hne)
  exact (hq.div (hH.const_mul _) hAH_ne).mul ((hW.const_mul _).cexp)

private lemma norm_auxG_eq {q : ℂ[X]} {α A M : ℝ} (hA : 0 < A) (s : ℂ) :
    ‖auxG q α A M s‖ =
      (‖q.eval (auxZMap α s)‖ / (A * ‖auxH α s‖)) *
        Real.exp (Real.log (A / M) * (auxWeight s).re) := by
  rw [auxG, norm_mul, norm_div, norm_mul, Complex.norm_of_nonneg hA.le, Complex.norm_exp]
  simp [Complex.mul_re]

private lemma norm_auxG_le_one_on_frontier {q : ℂ[X]} {A M L ε R : ℝ}
    (hA : 1 ≤ A) (hM0 : 0 < M) (hM1 : M < 1) (hup : ∀ j, ‖q.coeff j‖ ≤ A)
    (hL2 : 2 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεM : ε ≤ M / q.l1Norm)
    (hR2 : 2 ≤ R) (hRM : q.l1Norm / M ≤ R) (hB0 : 0 < q.l1Norm)
    {s : ℂ} (hsK : 0 ≤ s.re ∧ ε ≤ ‖s‖ ∧ ‖s‖ ≤ R)
    (hs_notU : ¬ (0 < s.re ∧ ε < ‖s‖ ∧ ‖s‖ < R))
    (hM_eq : M = sSup ((fun w : ℂ ↦ ‖q.eval w‖) '' Complex.unitArc L)) :
    ‖auxG q (π / L) A M s‖ ≤ 1 := by
  set α : ℝ := π / L
  have hA0 : 0 < A := by linarith
  have hL0 : 0 < L := by linarith
  have hα0 : 0 < α := div_pos Real.pi_pos hL0
  have hα1 : α ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hL2
  have hre : 0 ≤ s.re := hsK.1
  have hnorm_lo : ε ≤ ‖s‖ := hsK.2.1
  have hnorm_hi : ‖s‖ ≤ R := hsK.2.2
  have hne : s ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hε0 hnorm_lo).ne'
  have hH_pos : 0 < ‖auxH α s‖ := norm_pos_iff.mpr (auxH_ne_zero hα0 hre hne)
  have hlogAM_pos : 0 < Real.log (A / M) := Real.log_pos ((one_lt_div hM0).mpr (by linarith))
  rw [norm_auxG_eq hA0 s]
  by_cases hre0 : s.re = 0
  · have him_ne : s.im ≠ 0 := fun him0 ↦ hne (Complex.ext hre0 him0)
    rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
    · have hz_lt : ‖auxZMap α s‖ < 1 := norm_auxZMap_lt_one hα0 hα1 hre hne (Or.inr him_neg)
      have hq_le : ‖q.eval (auxZMap α s)‖ ≤ A * ‖auxH α s‖ :=
        (norm_eval_le_div_one_sub_norm q hA0.le hup hz_lt).trans <| by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_one_sub_norm_auxZMap_le_norm_auxH hα0 hα1 hre0 him_neg) hA0.le
      rw [auxWeight_re_eq_zero_of_im_neg hre0 him_neg, mul_zero, Real.exp_zero, mul_one]
      exact (div_le_one (mul_pos hA0 hH_pos)).mpr hq_le
    · have hz_mem : auxZMap α s ∈ Complex.unitArc L :=
        auxZMap_mem_unitArc_of_im_pos hL2 hre0 him_pos
      have hq_le : ‖q.eval (auxZMap α s)‖ ≤ M :=
        hM_eq ▸ le_csSup (q.bddAbove_norm_eval_image_unitArc L) ⟨auxZMap α s, hz_mem, rfl⟩
      have hH_ge : 200 ≤ ‖auxH α s‖ := norm_auxH_ge_two_hundred_of_im_pos hα0 hre0 him_pos
      rw [auxWeight_re_eq_one_of_im_pos hre0 him_pos, mul_one, Real.exp_log (div_pos hA0 hM0)]
      calc
        ‖q.eval (auxZMap α s)‖ / (A * ‖auxH α s‖) * (A / M)
          ≤ M / (A * 200) * (A / M) := by gcongr
        _ = 1 / 200 := by field_simp [hA0.ne', hM0.ne']
        _ ≤ 1 := by norm_num
  · have hre_pos : 0 < s.re := lt_of_le_of_ne hre (Ne.symm hre0)
    have hq_le_B : ‖q.eval (auxZMap α s)‖ ≤ q.l1Norm := by
      have hz1 : ‖auxZMap α s‖ ≤ 1 := norm_auxZMap_le_one hα0 hα1 hre hne
      simpa [max_eq_left hz1] using q.norm_eval_le_l1Norm_mul (auxZMap α s)
    have hW_bounds := auxWeight_re_mem_Icc hre hne
    have hexp_le : Real.exp (Real.log (A / M) * (auxWeight s).re) ≤ A / M := by
      calc
        Real.exp (Real.log (A / M) * (auxWeight s).re)
          ≤ Real.exp (Real.log (A / M) * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_bounds.2 hlogAM_pos.le)
        _ = A / M := by rw [mul_one, Real.exp_log (div_pos hA0 hM0)]
    have hbd_or : ‖s‖ = ε ∨ ‖s‖ = R := by
      by_contra hneither
      push Not at hneither
      exact hs_notU ⟨hre_pos, lt_of_le_of_ne hnorm_lo (Ne.symm hneither.1),
        lt_of_le_of_ne hnorm_hi hneither.2⟩
    rcases hbd_or with hnorm_eps | hnorm_R
    · have hH_ge : 25 / ε ≤ ‖auxH α s‖ :=
        norm_auxH_ge_of_norm_eq_eps hα0 hε0 hε1 hre hnorm_eps
      have hBε : q.l1Norm * ε ≤ M := (le_div_iff₀' hB0).mp hεM
      calc
        ‖q.eval (auxZMap α s)‖ / (A * ‖auxH α s‖) *
            Real.exp (Real.log (A / M) * (auxWeight s).re)
          ≤ q.l1Norm / (A * (25 / ε)) * (A / M) := by gcongr
        _ = (q.l1Norm * ε) / (25 * M) := by field_simp [hA0.ne', hM0.ne', hε0.ne']
        _ ≤ M / (25 * M) := by gcongr
        _ = 1 / 25 := by field_simp [hM0.ne']
        _ ≤ 1 := by norm_num
    · have hH_ge : 25 * R ≤ ‖auxH α s‖ := norm_auxH_ge_of_norm_eq_R hα0 hR2 hre hnorm_R
      have hBM : q.l1Norm ≤ M * R := (div_le_iff₀' hM0).mp hRM
      have hR0 : 0 < R := by linarith
      calc
        ‖q.eval (auxZMap α s)‖ / (A * ‖auxH α s‖) *
            Real.exp (Real.log (A / M) * (auxWeight s).re)
          ≤ q.l1Norm / (A * (25 * R)) * (A / M) := by gcongr
        _ = q.l1Norm / (25 * (M * R)) := by field_simp [hA0.ne', hM0.ne', hR0.ne']
        _ ≤ q.l1Norm / (25 * q.l1Norm) := by gcongr
        _ = 1 / 25 := by field_simp [hB0.ne']
        _ ≤ 1 := by norm_num

private lemma borwein_erdelyi_core_ge_two {q : ℂ[X]} {A : ℝ} (hA : 1 ≤ A)
    (hlow : 1 ≤ ‖q.coeff 0‖) (hup : ∀ j, ‖q.coeff j‖ ≤ A) {L : ℝ} (hL2 : 2 ≤ L) :
    ∃ w ∈ Complex.unitArc L, (1600 * A) ^ (-2 * L) ≤ ‖q.eval w‖ := by
  have hA0 : 0 < A := by linarith
  have hL0 : 0 < L := by linarith
  set M : ℝ := sSup ((fun w : ℂ ↦ ‖q.eval w‖) '' Complex.unitArc L)
  obtain ⟨w_max, hw_max_mem, hw_max_eq⟩ := q.exists_mem_unitArc_norm_eval_eq_sSup hL0
  have h1600A : 1 ≤ 1600 * A := by linarith
  rcases le_or_gt 1 M with hM1 | hM1
  · exact ⟨w_max, hw_max_mem,
      (Real.rpow_le_one_of_one_le_of_nonpos h1600A (by linarith)).trans (by linarith)⟩
  have hq0 : q ≠ 0 := fun hq ↦ by rw [hq, coeff_zero, norm_zero] at hlow; linarith
  have hM0 : 0 < M := by
    obtain ⟨w₁, hw₁, hw₁_not⟩ :=
      ((Complex.infinite_unitArc hL0).sdiff q.roots.toFinset.finite_toSet).nonempty
    have hev_ne : q.eval w₁ ≠ 0 := fun h0 ↦
      hw₁_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hq0).mpr h0)))
    exact lt_of_lt_of_le (norm_pos_iff.mpr hev_ne)
      (le_csSup (q.bddAbove_norm_eval_image_unitArc L) ⟨w₁, hw₁, rfl⟩)
  set α : ℝ := π / L
  have hα0 : 0 < α := div_pos Real.pi_pos hL0
  have hα1 : α ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hL2
  have hB0 : 0 < q.l1Norm := lt_of_lt_of_le (by positivity) (hlow.trans (q.norm_coeff_le_l1Norm 0))
  set ε : ℝ := min (1 / 2) (M / q.l1Norm)
  set R : ℝ := max 2 (q.l1Norm / M)
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hM0 hB0)
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ ε < ‖s‖ ∧ ‖s‖ < R}
  let K : Set ℂ := {s : ℂ | 0 ≤ s.re ∧ ε ≤ ‖s‖ ∧ ‖s‖ ≤ R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hU_bdd : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset fun _ hs ↦ mem_ball_zero_iff.mpr hs.2.2
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hcl_sub : closure U ⊆ K :=
    hK_closed.closure_subset_iff.mpr fun _ hs ↦ ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩
  have hdiff_K : ∀ s ∈ K, DifferentiableAt ℂ (auxG q α A M) s := fun s hs ↦
    differentiableAt_auxG q hα0 hα1 hA0.ne' M hs.1
      (norm_ne_zero_iff.mp (lt_of_lt_of_le hε0 hs.2.1).ne')
  have hdiff : DiffContOnCl ℂ (auxG q α A M) U :=
    ⟨fun s hs ↦ (hdiff_K s ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩).differentiableWithinAt,
      fun s hs ↦ (hdiff_K s (hcl_sub hs)).continuousAt.continuousWithinAt⟩
  have hfrontier : ∀ s ∈ frontier U, ‖auxG q α A M s‖ ≤ 1 := fun s hs ↦ by
    have hs_notU : s ∉ U := by rw [hU_open.frontier_eq] at hs; exact hs.2
    exact norm_auxG_le_one_on_frontier hA hM0 hM1 hup hL2 hε0 (min_le_left _ _)
      (min_le_right _ _) (le_max_left _ _) (le_max_right _ _) hB0
      (hcl_sub (frontier_subset_closure hs)) hs_notU rfl
  set s₀ : ℂ := auxAnchor α
  obtain ⟨hs₀_norm, hs₀_re, hz_s₀, hH_s₀, hW_s₀⟩ := auxAnchor_props hα0 hα1
  have hs₀_mem_U : s₀ ∈ U :=
    ⟨hs₀_re, by linarith [min_le_left (1 / 2) (M / q.l1Norm)],
      by linarith [le_max_left 2 (q.l1Norm / M)]⟩
  have hmax : ‖auxG q α A M s₀‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfrontier (subset_closure hs₀_mem_U)
  rw [norm_auxG_eq hA0 s₀, hz_s₀, ← coeff_zero_eq_eval_zero] at hmax
  have hs₀_ne : s₀ ≠ 0 := norm_ne_zero_iff.mp (hs₀_norm.symm ▸ one_ne_zero)
  have hH_s₀_pos : 0 < ‖auxH α s₀‖ := norm_pos_iff.mpr (auxH_ne_zero hα0 hs₀_re.le hs₀_ne)
  have hlogAM_pos : 0 < Real.log (A / M) := Real.log_pos ((one_lt_div hM0).mpr (by linarith))
  have hW_ge_L : (2 * L)⁻¹ ≤ (auxWeight s₀).re := by
    have hα_div : α / (2 * π) = (2 * L)⁻¹ := by
      dsimp only [α]; field_simp [Real.pi_ne_zero, hL0.ne']
    linarith
  have hpow_le : Real.exp (Real.log (A / M) * (2 * L)⁻¹) ≤ 1600 * A := by
    have h1 : Real.exp (Real.log (A / M) * (2 * L)⁻¹) / (1600 * A) ≤
        ‖q.coeff 0‖ / (A * ‖auxH α s₀‖) * Real.exp (Real.log (A / M) * (auxWeight s₀).re) := by
      calc
        Real.exp (Real.log (A / M) * (2 * L)⁻¹) / (1600 * A)
          = (1 / (A * 1600)) * Real.exp (Real.log (A / M) * (2 * L)⁻¹) := by ring
        _ ≤ (‖q.coeff 0‖ / (A * ‖auxH α s₀‖)) *
              Real.exp (Real.log (A / M) * (auxWeight s₀).re) := by gcongr
    exact (div_le_one (by positivity)).mp (h1.trans hmax)
  have hlog_le : Real.log (A / M) ≤ 2 * L * Real.log (1600 * A) := by
    have hlog1 : Real.log (A / M) * (2 * L)⁻¹ ≤ Real.log (1600 * A) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr hpow_le
    calc
      Real.log (A / M) = Real.log (A / M) * (2 * L)⁻¹ * (2 * L) := by field_simp [hL0.ne']
      _ ≤ Real.log (1600 * A) * (2 * L) := by gcongr
      _ = 2 * L * Real.log (1600 * A) := by ring
  have hAM_le : A / M ≤ (1600 * A) ^ (2 * L) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log (1600 * A)) (2 * L)]
    exact (Real.log_le_iff_le_exp (div_pos hA0 hM0)).mp hlog_le
  have hM_ge : (1600 * A) ^ (-2 * L) ≤ M := by
    have hpow_pos : 0 < (1600 * A) ^ (2 * L) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : A / (1600 * A) ^ (2 * L) ≤ M := by
      rw [div_le_iff₀ hpow_pos]; have h2 := (div_le_iff₀ hM0).mp hAM_le; linarith
    have hinv : (1600 * A) ^ (-2 * L) = ((1600 * A) ^ (2 * L))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    calc
      (1600 * A) ^ (-2 * L) = 1 * ((1600 * A) ^ (2 * L))⁻¹ := by rw [hinv, one_mul]
      _ ≤ A / (1600 * A) ^ (2 * L) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hpow_pos.le)
      _ ≤ M := h1
  exact ⟨w_max, hw_max_mem, hw_max_eq.symm ▸ hM_ge⟩

end MaximumModulusProof

section MainTheorems

/-- Explicit universal constant in the Borwein--Erdélyi subarc lower bound. -/
def borweinErdelyiConst : ℝ := 32

/-- Unfolding equation for `Polynomial.borweinErdelyiConst`. -/
theorem borweinErdelyiConst_def : borweinErdelyiConst = 32 := rfl

/-- Positivity of `Polynomial.borweinErdelyiConst`. -/
theorem borweinErdelyiConst_pos : 0 < borweinErdelyiConst := by
  rw [borweinErdelyiConst_def]; norm_num

private lemma log_1600_lt_eight : Real.log 1600 < 8 := by
  have h1 : (1600 : ℝ) < (2.7 : ℝ) ^ 8 := by norm_num
  have h2 : (2.7 : ℝ) ^ 8 < Real.exp 8 := by
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp : Real.exp 8 = Real.exp 1 ^ 8 := by simp [← Real.exp_nat_mul]
    rw [hexp]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (h1.trans h2)

private lemma borwein_erdelyi_core {q : ℂ[X]} {A : ℝ} (hA : 1 ≤ A)
    (hlow : 1 ≤ ‖q.coeff 0‖) (hup : ∀ j, ‖q.coeff j‖ ≤ A) {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Complex.unitArc L,
      Real.exp (-borweinErdelyiConst * (1 + Real.log A) * L) ≤ ‖q.eval w‖ := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog1600 : Real.log 1600 < 8 := log_1600_lt_eight
  rcases le_or_gt L 1 with hL1 | h1L
  · obtain ⟨w, hw, hw_ge⟩ := parseval_unitArc_ge_one hlow hL hL1
    have hnonneg : 0 ≤ borweinErdelyiConst * (1 + Real.log A) * L :=
      mul_nonneg (mul_nonneg borweinErdelyiConst_pos.le (by linarith)) hL.le
    exact ⟨w, hw, (Real.exp_le_one_iff.mpr (by linarith)).trans hw_ge⟩
  · rcases lt_or_ge L 2 with hL2 | h2L
    · obtain ⟨w, hw2, hw_ge⟩ := borwein_erdelyi_core_ge_two hA hlow hup (L := 2) le_rfl
      refine ⟨w, Complex.unitArc_anti hL hL2.le hw2, ?_⟩
      have hexp_eq : (1600 * A) ^ (-2 * (2 : ℝ)) =
          Real.exp (-4 * (Real.log 1600 + Real.log A)) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) (by linarith)]; ring_nf
      have harg_le : -borweinErdelyiConst * (1 + Real.log A) * L ≤
          -4 * (Real.log 1600 + Real.log A) := by
        rw [borweinErdelyiConst_def]
        have h1 : 4 * (Real.log 1600 + Real.log A) ≤ 32 * (1 + Real.log A) := by linarith
        have h2 : 32 * (1 + Real.log A) ≤ 32 * (1 + Real.log A) * L :=
          le_mul_of_one_le_right (by positivity) h1L.le
        linarith
      exact (Real.exp_le_exp.mpr harg_le).trans (hexp_eq ▸ hw_ge)
    · obtain ⟨w, hw, hw_ge⟩ := borwein_erdelyi_core_ge_two hA hlow hup h2L
      refine ⟨w, hw, ?_⟩
      have hexp_eq : (1600 * A) ^ (-2 * L) =
          Real.exp (-2 * (Real.log 1600 + Real.log A) * L) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) (by linarith)]; ring_nf
      have harg_le : -borweinErdelyiConst * (1 + Real.log A) * L ≤
          -2 * (Real.log 1600 + Real.log A) * L := by
        rw [borweinErdelyiConst_def]
        have h1 : 2 * (Real.log 1600 + Real.log A) ≤ 32 * (1 + Real.log A) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hL.le
        linarith
      exact (Real.exp_le_exp.mpr harg_le).trans (hexp_eq ▸ hw_ge)

private lemma exists_trailing_factor (p : ℂ[X]) :
    ∃ q : ℂ[X], p = X ^ p.natTrailingDegree * q ∧
      q.coeff 0 = p.coeff p.natTrailingDegree ∧
      (∀ j, q.coeff j = p.coeff (p.natTrailingDegree + j)) := by
  obtain ⟨q, hq⟩ := (X_pow_dvd_iff (R := ℂ)).2 fun j hj ↦ coeff_eq_zero_of_lt_natTrailingDegree hj
  refine ⟨q, hq, ?_, fun j ↦ ?_⟩
  · have h := congrArg (fun r : ℂ[X] ↦ r.coeff p.natTrailingDegree) hq
    simpa [coeff_X_pow_mul'] using h.symm
  · have h := congrArg (fun r : ℂ[X] ↦ r.coeff (p.natTrailingDegree + j)) hq
    simpa [coeff_X_pow_mul'] using h.symm

/-- **Borwein--Erdélyi subarc lower bound** (scaled coefficient form): if $p \in \mathbb{C}[X]$ has
lowest nonzero coefficient of modulus at least $c_0 > 0$ and all coefficients of modulus at most
$M_0 \in \mathbb{R}$, then for every $L > 0$ there exists $w \in \mathrm{unitArc}(L)$ with
$|p(w)| \ge c_0 \exp\bigl(-c \bigl(1 + \ln(M_0 / c_0)\bigr) L\bigr)$, where
$c = \mathrm{borweinErdelyiConst}$. -/
theorem borwein_erdelyi_subarc_lower_bound_scaled {p : ℂ[X]} {c₀ M₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : c₀ ≤ ‖p.coeff p.natTrailingDegree‖)
    (hup : ∀ j, ‖p.coeff j‖ ≤ M₀) {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Complex.unitArc L,
      c₀ * Real.exp (-borweinErdelyiConst * (1 + Real.log (M₀ / c₀)) * L) ≤ ‖p.eval w‖ := by
  obtain ⟨q, hpq, hq0, hqj⟩ := exists_trailing_factor p
  let q₀ : ℂ[X] := C ((c₀⁻¹ : ℝ) : ℂ) * q
  have hA : 1 ≤ M₀ / c₀ := (one_le_div hc₀).mpr (hlow.trans (hup p.natTrailingDegree))
  have hq₀_low : 1 ≤ ‖q₀.coeff 0‖ := by
    simp only [q₀, coeff_C_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hc₀.le), hq0]
    exact ((one_le_div hc₀).mpr hlow).trans_eq (by ring)
  have hq₀_up : ∀ j, ‖q₀.coeff j‖ ≤ M₀ / c₀ := fun j ↦ by
    simp only [q₀, coeff_C_mul, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hc₀.le), hqj]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hup _) hc₀.le
  obtain ⟨w, hw, hw_ge⟩ := borwein_erdelyi_core hA hq₀_low hq₀_up hL
  refine ⟨w, hw, ?_⟩
  have hw_norm : ‖w‖ = 1 := Complex.norm_eq_one_of_mem_unitArc hw
  have hev : ‖p.eval w‖ = c₀ * ‖q₀.eval w‖ := by
    have hq_eq : ‖p.eval w‖ = ‖q.eval w‖ := by
      conv_lhs => rw [hpq]
      rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hw_norm, one_pow, one_mul]
    rw [hq_eq]
    simp only [q₀, eval_mul, eval_C, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hc₀.le)]
    field_simp [hc₀.ne']
  rw [hev]
  exact mul_le_mul_of_nonneg_left hw_ge hc₀.le

/-- Supremum form of `Polynomial.borwein_erdelyi_subarc_lower_bound_scaled`. -/
theorem borwein_erdelyi_sSup_unitArc_lower_bound_scaled {p : ℂ[X]} {c₀ M₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : c₀ ≤ ‖p.coeff p.natTrailingDegree‖)
    (hup : ∀ j, ‖p.coeff j‖ ≤ M₀) {L : ℝ} (hL : 0 < L) :
    c₀ * Real.exp (-borweinErdelyiConst * (1 + Real.log (M₀ / c₀)) * L) ≤
      sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L) := by
  obtain ⟨w, hw, hw_ge⟩ := borwein_erdelyi_subarc_lower_bound_scaled hc₀ hlow hup hL
  exact hw_ge.trans (le_csSup (p.bddAbove_norm_eval_image_unitArc L) ⟨w, hw, rfl⟩)

/-- **Borwein--Erdélyi subarc lower bound**: if $p \in \mathbb{C}[X]$ satisfies
$|p_{\mathrm{ord}_0(p)}| \ge 1$ and $|p_j| \le 1$ for all $j$, then for every $L > 0$ there
exists $w \in \mathrm{unitArc}(L)$ with $|p(w)| \ge \exp(-c L)$, where
$c = \mathrm{borweinErdelyiConst}$. -/
theorem borwein_erdelyi_subarc_lower_bound_coeff {p : ℂ[X]}
    (hlow : 1 ≤ ‖p.coeff p.natTrailingDegree‖) (hup : ∀ j, ‖p.coeff j‖ ≤ 1)
    {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Complex.unitArc L, Real.exp (-borweinErdelyiConst * L) ≤ ‖p.eval w‖ := by
  simpa using borwein_erdelyi_subarc_lower_bound_scaled zero_lt_one hlow hup hL

/-- Supremum form of `Polynomial.borwein_erdelyi_subarc_lower_bound_coeff`. -/
theorem borwein_erdelyi_sSup_unitArc_lower_bound_coeff {p : ℂ[X]}
    (hlow : 1 ≤ ‖p.coeff p.natTrailingDegree‖) (hup : ∀ j, ‖p.coeff j‖ ≤ 1)
    {L : ℝ} (hL : 0 < L) :
    Real.exp (-borweinErdelyiConst * L) ≤
      sSup ((fun w : ℂ ↦ ‖p.eval w‖) '' Complex.unitArc L) := by
  obtain ⟨w, hw, hw_ge⟩ := borwein_erdelyi_subarc_lower_bound_coeff hlow hup hL
  exact hw_ge.trans (le_csSup (p.bddAbove_norm_eval_image_unitArc L) ⟨w, hw, rfl⟩)

/-- **Borwein--Erdélyi subarc lower bound for `{-1, 0, 1}` polynomials**: for any nonzero tuple
$a : \mathrm{Fin}\,\ell \to \{-1, 0, 1\}$, $A(X) = \sum_{j=0}^{\ell-1} a_j X^j$, and $L > 0$,
there exists $w \in \mathrm{unitArc}(L)$ with $|A(w)| \ge \exp(-c L)$. -/
theorem borwein_erdelyi_subarc_lower_bound_int {ℓ : ℕ} {a : Fin ℓ → ℤ}
    (ha_ne : ∃ j, a j ≠ 0) (ha_mem : ∀ j, a j ∈ ({-1, 0, 1} : Set ℤ))
    {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Complex.unitArc L,
      Real.exp (-borweinErdelyiConst * L) ≤
        ‖(∑ j : Fin ℓ, monomial (j : ℕ) (a j : ℂ)).eval w‖ := by
  classical
  let A : ℂ[X] := ∑ j : Fin ℓ, monomial (j : ℕ) (a j : ℂ)
  have hcoeff_lt : ∀ k (hk : k < ℓ), A.coeff k = (a ⟨k, hk⟩ : ℂ) := fun k hk ↦ by
    simp only [A, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjne
      simp [show (j : ℕ) ≠ k from fun h ↦ hjne (Fin.ext h)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hcoeff_ge : ∀ k, ℓ ≤ k → A.coeff k = 0 := fun k hk ↦ by
    simp only [A, finsetSum_coeff, coeff_monomial]
    exact Finset.sum_eq_zero fun j _ ↦ by have := j.isLt; simp [show (j : ℕ) ≠ k by omega]
  have hA_ne : A ≠ 0 := by
    obtain ⟨j, hj⟩ := ha_ne
    intro hA0
    have h0 := congrArg (fun r : ℂ[X] ↦ r.coeff (j : ℕ)) hA0
    rw [hcoeff_lt j j.isLt, coeff_zero] at h0
    exact hj (Int.cast_eq_zero.mp h0)
  have hlow : 1 ≤ ‖A.coeff A.natTrailingDegree‖ := by
    have hne0 := coeff_natTrailingDegree_ne_zero.mpr hA_ne
    have hlt : A.natTrailingDegree < ℓ := by by_contra! hge; exact hne0 (hcoeff_ge _ hge)
    rw [hcoeff_lt _ hlt] at hne0 ⊢
    have hint_ne : a ⟨A.natTrailingDegree, hlt⟩ ≠ 0 := fun h ↦ hne0 (by simp [h])
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hint_ne
  have hup : ∀ k, ‖A.coeff k‖ ≤ 1 := fun k ↦ by
    by_cases hk : k < ℓ
    · rw [hcoeff_lt k hk, Complex.norm_intCast]
      have hm := ha_mem ⟨k, hk⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h | h <;> simp [h]
    · rw [hcoeff_ge k (not_lt.mp hk), norm_zero]; norm_num
  exact borwein_erdelyi_subarc_lower_bound_coeff hlow hup hL

/-- Supremum form of `Polynomial.borwein_erdelyi_subarc_lower_bound_int`. -/
theorem borwein_erdelyi_sSup_unitArc_lower_bound_int {ℓ : ℕ} {a : Fin ℓ → ℤ}
    (ha_ne : ∃ j, a j ≠ 0) (ha_mem : ∀ j, a j ∈ ({-1, 0, 1} : Set ℤ))
    {L : ℝ} (hL : 0 < L) :
    Real.exp (-borweinErdelyiConst * L) ≤
      sSup ((fun w : ℂ ↦
        ‖(∑ j : Fin ℓ, monomial (j : ℕ) (a j : ℂ)).eval w‖) '' Complex.unitArc L) := by
  obtain ⟨w, hw, hw_ge⟩ := borwein_erdelyi_subarc_lower_bound_int ha_ne ha_mem hL
  exact hw_ge.trans (le_csSup
    ((∑ j : Fin ℓ, monomial (j : ℕ) (a j : ℂ)).bddAbove_norm_eval_image_unitArc L) ⟨w, hw, rfl⟩)

end MainTheorems

section Witnesses

/-- Positive non-vacuity witness for `Polynomial.borwein_erdelyi_subarc_lower_bound_coeff`:
`p = 1 + X` is nonzero, satisfies `1 ≤ ‖p.coeff p.natTrailingDegree‖` and `∀ j, ‖p.coeff j‖ ≤ 1`,
and satisfies `Real.exp (-borweinErdelyiConst * L) ≤ ‖p.eval 1‖` with `1 ∈ Complex.unitArc L`
for every `L > 0`. -/
theorem borwein_erdelyi_witness_one_add_X {L : ℝ} (hL : 0 < L) :
    (1 + X : ℂ[X]) ≠ 0 ∧
      1 ≤ ‖(1 + X : ℂ[X]).coeff (1 + X : ℂ[X]).natTrailingDegree‖ ∧
      (∀ j, ‖(1 + X : ℂ[X]).coeff j‖ ≤ 1) ∧
      (1 : ℂ) ∈ Complex.unitArc L ∧
      Real.exp (-borweinErdelyiConst * L) ≤ ‖(1 + X : ℂ[X]).eval 1‖ := by
  have hne : (1 + X : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (fun r : ℂ[X] ↦ r.coeff 0) h; simp at this
  have htd : (1 + X : ℂ[X]).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by simp))
  refine ⟨hne, by simp [htd], fun j ↦ ?_, Complex.one_mem_unitArc hL, ?_⟩
  · rcases j with _ | _ | k <;> simp [coeff_one, coeff_X]
  · have hpos : 0 < borweinErdelyiConst := borweinErdelyiConst_pos
    have hexp : Real.exp (-borweinErdelyiConst * L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hev : ‖(1 + X : ℂ[X]).eval 1‖ = 2 := by
      simp [eval_add, eval_one, eval_X]; norm_num
    linarith

/-- Non-vacuity witness with positive trailing degree and a zero at `w = 1`:
`p = X - X ^ 2` satisfies `p.natTrailingDegree = 1`, `p.eval 1 = 0`, all coefficient bounds of
`Polynomial.borwein_erdelyi_subarc_lower_bound_coeff`, and achieves a point in `Complex.unitArc L`
above `Real.exp (-borweinErdelyiConst * L)` for every `L > 0`. -/
theorem borwein_erdelyi_witness_X_sub_X_sq {L : ℝ} (hL : 0 < L) :
    (X - X ^ 2 : ℂ[X]).natTrailingDegree = 1 ∧
      (X - X ^ 2 : ℂ[X]).eval 1 = 0 ∧
      1 ≤ ‖(X - X ^ 2 : ℂ[X]).coeff (X - X ^ 2 : ℂ[X]).natTrailingDegree‖ ∧
      (∀ j, ‖(X - X ^ 2 : ℂ[X]).coeff j‖ ≤ 1) ∧
      ∃ w ∈ Complex.unitArc L,
        Real.exp (-borweinErdelyiConst * L) ≤ ‖(X - X ^ 2 : ℂ[X]).eval w‖ := by
  have hne : (X - X ^ 2 : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (fun r : ℂ[X] ↦ r.coeff 1) h; simp [coeff_X_pow] at this
  have htd : (X - X ^ 2 : ℂ[X]).natTrailingDegree = 1 := by
    refine le_antisymm (natTrailingDegree_le_of_ne_zero (by simp)) ?_
    by_contra! hlt
    have h0 : (X - X ^ 2 : ℂ[X]).natTrailingDegree = 0 := by omega
    exact coeff_natTrailingDegree_ne_zero.mpr hne (by simp [h0])
  have hlow : 1 ≤ ‖(X - X ^ 2 : ℂ[X]).coeff (X - X ^ 2 : ℂ[X]).natTrailingDegree‖ := by
    simp [htd]
  have hup : ∀ j, ‖(X - X ^ 2 : ℂ[X]).coeff j‖ ≤ 1 := fun j ↦ by
    rcases j with _ | _ | _ | k <;> simp [coeff_X_pow, coeff_X]
  refine ⟨htd, by simp, hlow, hup, borwein_erdelyi_subarc_lower_bound_coeff hlow hup hL⟩

/-- Hypothesis-sharpness counterexample showing the lower bound on the trailing coefficient cannot
be dropped: for any `L > 0` and any `c > 0`, the nonzero constant polynomial
`p = C (Real.exp (-((c + 1) * L)) : ℂ)` has all coefficients of norm at most `1`, yet
`‖p.eval w‖ < Real.exp (-c * L)` for every `w ∈ Complex.unitArc L`. -/
theorem not_borwein_erdelyi_without_coeff_lower_bound {L : ℝ} (hL : 0 < L) {c : ℝ} (hc : 0 < c) :
    let p : ℂ[X] := C (Real.exp (-((c + 1) * L)) : ℂ)
    p ≠ 0 ∧ (∀ j, ‖p.coeff j‖ ≤ 1) ∧
      ∀ w ∈ Complex.unitArc L, ‖p.eval w‖ < Real.exp (-c * L) := by
  intro p
  have hc1 : 0 ≤ c + 1 := add_nonneg hc.le zero_le_one
  have hne : p ≠ 0 := by
    simp only [p, ne_eq, C_eq_zero, Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne'
  refine ⟨hne, fun j ↦ ?_, fun w _ ↦ ?_⟩
  · rcases j with _ | k
    · simp only [p, coeff_C_zero, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc1 hL.le))
    · simp [p, coeff_C_succ]
  · simp only [p, eval_C, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_exp.mpr (by nlinarith)

end Witnesses

end Polynomial

end
