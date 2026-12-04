/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.LiebThirring.ThomasFermiHydrogen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.PotentialTheory.NewtonShell
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Thomas–Fermi Scaling, Near-Minimizers, and Mass-Deficit Stability

This module establishes the scaling and quantitative stability properties of the three-dimensional
atomic Thomas–Fermi energy functional needed for the proof of Siedentop's theorem comparing the
Müller and Hartree–Fock ground state energies.

## Main Results

- `PaperLib.Variational.thomasFermi_scaling_eq`: exact $Z^{7/3}$ scaling reduction of the spin-$q$
  neutral atomic Thomas–Fermi functional to the spin-$1/2$ hydrogen functional.
- `PaperLib.Variational.exists_bounded_compactSupport_thomasFermi_near_minimizer`: existence of
  bounded, compactly supported near-minimizers of the hydrogen Thomas–Fermi functional.
- `PaperLib.Variational.thomasFermiEnergy_mass_deficit_lower_bound`: quantitative cubic
  mass-deficit stability $e_{\mathrm{TF}} + c_{\mathrm{def}}\,\delta^3 \le
  \mathcal{E}_1^{\mathrm{TF}}(\rho)$ for every $\rho \in \mathcal{D}_{1 - \delta}$.
- `PaperLib.Variational.thomasFermi_tail_mass_bound`: uniform exterior tail-mass control for
  near-minimizers of the hydrogen Thomas–Fermi functional.

## References

- E. H. Lieb and B. Simon, *The Thomas–Fermi theory of atoms, molecules and solids*,
  Adv. Math. **23** (1977), 22–116. DOI: 10.1016/0001-8708(77)90108-6.
- E. H. Lieb, *Thomas–Fermi and related theories of atoms and molecules*,
  Rev. Mod. Phys. **53** (1981), 603–641, Section II. DOI: 10.1103/RevModPhys.53.603.
-/

open MeasureTheory Measure Metric Set Filter Topology
open scoped Real ENNReal

public section

namespace PaperLib.Variational

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### Elementary Pointwise and Scaling Helpers -/

private lemma integral_comp_inv_smul {α : ℝ} (hα : 0 < α) (f : R3 → ℝ) :
    ∫ x : R3, f (α⁻¹ • x) = α ^ 3 * ∫ x : R3, f x := by
  rw [Measure.integral_comp_smul volume f α⁻¹, smul_eq_mul]
  have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos hα 3)]

private lemma integrable_comp_inv_smul {α : ℝ} (hα : 0 < α) {f : R3 → ℝ}
    (hf : Integrable f volume) : Integrable (fun x : R3 ↦ f (α⁻¹ • x)) volume := by
  have hne : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  exact hf.comp_smul hne

private lemma div_le_young_five_thirds {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    t / r ≤ (3 / 5 : ℝ) * t ^ (5 / 3 : ℝ) + (2 / 5 : ℝ) * r ^ (-(5 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [div_zero]
    have h1 := Real.rpow_nonneg ht (5 / 3 : ℝ)
    have h2 := Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (-(5 / 2 : ℝ))
    positivity
  · have hb : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
    have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 / 5 : ℝ)) (w₂ := (2 / 5 : ℝ))
      (p₁ := t ^ (5 / 3 : ℝ)) (p₂ := r⁻¹ ^ (5 / 2 : ℝ))
      (by norm_num) (by norm_num) (Real.rpow_nonneg ht _) (Real.rpow_nonneg hb _) (by norm_num)
    rw [← Real.rpow_mul ht, ← Real.rpow_mul hb, show (5 / 3 : ℝ) * (3 / 5 : ℝ) = 1 by norm_num,
      show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      ← div_eq_mul_inv, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le] at hw
    exact hw

private lemma rpow_two_thirds_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (2 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · have h1 : a / (a + b) ≤ (a / (a + b)) ^ (2 / 3 : ℝ) := by
      have hle : a / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) hab.le
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hab.le) hle
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ (2 / 3 : ℝ) := by
      have hle : b / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) hab.le
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hab.le) hle
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
    have hsum : 1 ≤ (a / (a + b)) ^ (2 / 3 : ℝ) + (b / (a + b)) ^ (2 / 3 : ℝ) := by
      have hadd : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
      linarith
    rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hab _)] at hsum
    exact hsum

private lemma rpow_five_thirds_add_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (5 / 3 : ℝ) - a ^ (5 / 3 : ℝ) ≤
      (5 / 3 : ℝ) * (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ)) * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hlt : a < a + b := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (5 / 3 : ℝ)) (Icc a (a + b)) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).continuousOn
    have hderiv : ∀ x ∈ Ioo a (a + b),
        HasDerivAt (fun t : ℝ ↦ t ^ (5 / 3 : ℝ)) ((5 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_le_of_lt ha hx.1
      have hd := Real.hasDerivAt_rpow_const (p := (5 / 3 : ℝ)) (Or.inl hx_pos.ne')
      simpa [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] using hd
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (5 / 3 : ℝ))
      (fun x ↦ (5 / 3 : ℝ) * x ^ (2 / 3 : ℝ)) hlt hcont hderiv
    have hsub : (a + b) ^ (5 / 3 : ℝ) - a ^ (5 / 3 : ℝ) =
        (5 / 3 : ℝ) * c ^ (2 / 3 : ℝ) * b := by
      have hb_ne : (a + b) - a ≠ 0 := by linarith
      rw [eq_div_iff hb_ne] at hc_eq
      linarith
    have hc_le : c ^ (2 / 3 : ℝ) ≤ (a + b) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (le_trans ha hc.1.le) hc.2.le (by norm_num)
    have h23 : c ^ (2 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) :=
      hc_le.trans (rpow_two_thirds_add_le ha hb)
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h23 (by norm_num : (0 : ℝ) ≤ 5 / 3)) hb
    exact hmul

private lemma rpow_two_thirds_le_weighted {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    t ^ (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ) * t + (1 / 3 : ℝ) * u ^ (-(2 / 3 : ℝ)) := by
  have ha : 0 ≤ u ^ (1 / 3 : ℝ) * t := mul_nonneg (Real.rpow_nonneg hu.le _) ht
  have hb : 0 ≤ u ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hu.le _
  have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := (2 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ))
    (p₁ := u ^ (1 / 3 : ℝ) * t) (p₂ := u ^ (-(2 / 3 : ℝ)))
    (by norm_num) (by norm_num) ha hb (by norm_num)
  rw [Real.mul_rpow (Real.rpow_nonneg hu.le _) ht, ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le]
    at hw
  have hcancel : u ^ ((1 / 3 : ℝ) * (2 / 3 : ℝ)) * u ^ (-(2 / 3 : ℝ) * (1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hu]
    norm_num
  have hlhs : u ^ ((1 / 3 : ℝ) * (2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ) *
      u ^ (-(2 / 3 : ℝ) * (1 / 3 : ℝ)) = t ^ (2 / 3 : ℝ) := by
    calc u ^ ((1 / 3 : ℝ) * (2 / 3 : ℝ)) * t ^ (2 / 3 : ℝ) * u ^ (-(2 / 3 : ℝ) * (1 / 3 : ℝ))
        = (u ^ ((1 / 3 : ℝ) * (2 / 3 : ℝ)) * u ^ (-(2 / 3 : ℝ) * (1 / 3 : ℝ))) *
            t ^ (2 / 3 : ℝ) := by ring
      _ = t ^ (2 / 3 : ℝ) := by rw [hcancel, one_mul]
  rw [hlhs, ← mul_assoc] at hw
  exact hw

/-! ### Spin-$q$ Thomas–Fermi Scaling -/

/-- **Spin-$q$ Thomas–Fermi scaling**: for every integer $q \ge 1$, real $Z > 0$, and admissible
density $\rho \in \mathcal{D}_Z$, setting $\alpha = (q/2)^{2/3} Z^{1/3}$ and
$\tilde{\rho}(x) = Z^{-1} \alpha^{-3} \rho(\alpha^{-1} x)$ yields $\tilde{\rho} \in \mathcal{D}_1$
and
$$\Bigl(\frac{2}{q}\Bigr)^{2/3} c_{\mathrm{TF}} \int_{\mathbb{R}^3} \rho(x)^{5/3}\,dx
  - Z \int_{\mathbb{R}^3} \frac{\rho(x)}{\|x\|}\,dx
  + \frac{1}{2} \int_{\mathbb{R}^3}\int_{\mathbb{R}^3} \frac{\rho(x)\rho(y)}{\|x - y\|}\,dy\,dx
  = \Bigl(\frac{q}{2}\Bigr)^{2/3} Z^{7/3}\, \mathcal{E}_1^{\mathrm{TF}}(\tilde{\rho}).$$ -/
theorem thomasFermi_scaling_eq {q : ℕ} (hq : 1 ≤ q) {Z : ℝ} (hZ : 0 < Z)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : LiebThirring.IsThomasFermiDensity Z ρ) :
    let α : ℝ := ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (1 / 3 : ℝ)
    let ρt : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Z⁻¹ * α ^ (-3 : ℝ) * ρ (α⁻¹ • x)
    LiebThirring.IsThomasFermiDensity 1 ρt ∧
    (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
        (∫ x, ρ x ^ (5 / 3 : ℝ)) -
      Z * (∫ x, ρ x / ‖x‖) +
      (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ =
    ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * LiebThirring.thomasFermiEnergy 1 ρt := by
  intro α ρt
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have hα_pos : 0 < α := mul_pos (Real.rpow_pos_of_pos hq2_pos _) (Real.rpow_pos_of_pos hZ _)
  rcases (LiebThirring.isThomasFermiDensity_iff Z ρ).mp hρ with
    ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
  have hα_neg3 : α ^ (-3 : ℝ) = (α ^ 3)⁻¹ := by
    rw [Real.rpow_neg hα_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hρt_nn : ∀ x : R3, 0 ≤ ρt x := fun x ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ.le) (Real.rpow_nonneg hα_pos.le _)) (hρ_nn _)
  have hρt_int : Integrable ρt volume :=
    (integrable_comp_inv_smul hα_pos hρ_int).const_mul (Z⁻¹ * α ^ (-3 : ℝ))
  have hρt_mass : ∫ x, ρt x ≤ 1 := by
    have hcalc : ∫ x, ρt x = Z⁻¹ * ∫ x, ρ x := by
      dsimp only [ρt]
      rw [integral_const_mul, integral_comp_inv_smul hα_pos, hα_neg3]
      field_simp [hZ.ne', hα_pos.ne']
    rw [hcalc]
    calc Z⁻¹ * ∫ x, ρ x ≤ Z⁻¹ * Z := mul_le_mul_of_nonneg_left hρ_mass (inv_nonneg.mpr hZ.le)
      _ = 1 := inv_mul_cancel₀ hZ.ne'
  have hρt53_eq : (fun x : R3 ↦ ρt x ^ (5 / 3 : ℝ)) =
      fun x ↦ (Z⁻¹ * α ^ (-3 : ℝ)) ^ (5 / 3 : ℝ) * ρ (α⁻¹ • x) ^ (5 / 3 : ℝ) := by
    ext x
    dsimp only [ρt]
    exact Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hZ.le) (Real.rpow_nonneg hα_pos.le _))
      (hρ_nn _)
  have hρt53_int : Integrable (fun x : R3 ↦ ρt x ^ (5 / 3 : ℝ)) volume := by
    rw [hρt53_eq]
    exact (integrable_comp_inv_smul hα_pos hρ53_int).const_mul _
  have hρt_adm : LiebThirring.IsThomasFermiDensity 1 ρt :=
    (LiebThirring.isThomasFermiDensity_iff 1 ρt).mpr ⟨hρt_nn, hρt_int, hρt53_int, hρt_mass⟩
  refine ⟨hρt_adm, ?_⟩
  have hscale_kin : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
      (∫ x, ρt x ^ (5 / 3 : ℝ)) = (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (5 / 3 : ℝ) := by
    rw [hρt53_eq, integral_const_mul,
      integral_comp_inv_smul (f := fun x : R3 ↦ ρ x ^ (5 / 3 : ℝ)) hα_pos]
    have hcoef : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
        ((Z⁻¹ * α ^ (-3 : ℝ)) ^ (5 / 3 : ℝ) * α ^ 3) = (2 / (q : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.rpow_nonneg hα_pos.le _),
        Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, ← Real.rpow_mul hα_pos.le,
        show (-3 : ℝ) * (5 / 3 : ℝ) = -5 by norm_num,
        show α ^ (3 : ℕ) = α ^ (3 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
        mul_assoc (Z ^ (-(5 / 3 : ℝ))), ← Real.rpow_add hα_pos,
        show (-5 : ℝ) + 3 = -2 by norm_num]
      have hα_neg2 : α ^ (-2 : ℝ) = ((q : ℝ) / 2) ^ (-(4 / 3 : ℝ)) * Z ^ (-(2 / 3 : ℝ)) := by
        dsimp only [α]
        rw [Real.mul_rpow (Real.rpow_nonneg hq2_pos.le _) (Real.rpow_nonneg hZ.le _),
          ← Real.rpow_mul hq2_pos.le, ← Real.rpow_mul hZ.le]
        norm_num
      rw [hα_neg2]
      calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            (Z ^ (-(5 / 3 : ℝ)) * (((q : ℝ) / 2) ^ (-(4 / 3 : ℝ)) * Z ^ (-(2 / 3 : ℝ))))
          = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * ((q : ℝ) / 2) ^ (-(4 / 3 : ℝ))) *
              (Z ^ (7 / 3 : ℝ) * Z ^ (-(5 / 3 : ℝ)) * Z ^ (-(2 / 3 : ℝ))) := by ring
        _ = ((q : ℝ) / 2) ^ (-(2 / 3 : ℝ)) * Z ^ (0 : ℝ) := by
            rw [← Real.rpow_add hq2_pos, ← Real.rpow_add hZ, ← Real.rpow_add hZ]
            norm_num
        _ = (2 / (q : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [Real.rpow_zero, mul_one, Real.rpow_neg hq2_pos.le,
              ← Real.inv_rpow hq2_pos.le, inv_div]
    calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
          ((Z⁻¹ * α ^ (-3 : ℝ)) ^ (5 / 3 : ℝ) * (α ^ 3 * ∫ x, ρ x ^ (5 / 3 : ℝ)))
        = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            ((Z⁻¹ * α ^ (-3 : ℝ)) ^ (5 / 3 : ℝ) * α ^ 3)) * ∫ x, ρ x ^ (5 / 3 : ℝ) := by ring
      _ = (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (5 / 3 : ℝ) := by rw [hcoef]
  have hscale_nuc : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
      (∫ x, ρt x / ‖x‖) = Z * ∫ x, ρ x / ‖x‖ := by
    have hfun : (fun x : R3 ↦ ρt x / ‖x‖) =
        fun x ↦ (Z⁻¹ * α ^ (-3 : ℝ) * α⁻¹) * (ρ (α⁻¹ • x) / ‖α⁻¹ • x‖) := by
      ext x
      dsimp only [ρt]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      field_simp [hα_pos.ne']
    rw [hfun, integral_const_mul, integral_comp_inv_smul hα_pos (fun y : R3 ↦ ρ y / ‖y‖)]
    have hcoef : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
        (Z⁻¹ * α ^ (-3 : ℝ) * α⁻¹ * α ^ 3) = Z := by
      rw [hα_neg3]
      have hα_cancel : (α ^ 3)⁻¹ * α⁻¹ * α ^ 3 = α⁻¹ := by field_simp [hα_pos.ne']
      calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            (Z⁻¹ * (α ^ 3)⁻¹ * α⁻¹ * α ^ 3)
          = ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * Z⁻¹ *
              ((α ^ 3)⁻¹ * α⁻¹ * α ^ 3) := by ring
        _ = ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * Z⁻¹ * α⁻¹ := by rw [hα_cancel]
        _ = Z := by
            dsimp only [α]
            rw [mul_inv, show Z⁻¹ = Z ^ (-1 : ℝ) by simp [Real.rpow_neg_one],
              ← Real.rpow_neg hq2_pos.le, ← Real.rpow_neg hZ.le]
            calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * Z ^ (-1 : ℝ) *
                  (((q : ℝ) / 2) ^ (-(2 / 3 : ℝ)) * Z ^ (-(1 / 3 : ℝ)))
                = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * ((q : ℝ) / 2) ^ (-(2 / 3 : ℝ))) *
                    (Z ^ (7 / 3 : ℝ) * Z ^ (-1 : ℝ) * Z ^ (-(1 / 3 : ℝ))) := by ring
              _ = ((q : ℝ) / 2) ^ (0 : ℝ) * Z ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hq2_pos, ← Real.rpow_add hZ, ← Real.rpow_add hZ]
                  norm_num
              _ = Z := by rw [Real.rpow_zero, Real.rpow_one, one_mul]
    calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
          (Z⁻¹ * α ^ (-3 : ℝ) * α⁻¹ * (α ^ 3 * ∫ x, ρ x / ‖x‖))
        = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            (Z⁻¹ * α ^ (-3 : ℝ) * α⁻¹ * α ^ 3)) * ∫ x, ρ x / ‖x‖ := by ring
      _ = Z * ∫ x, ρ x / ‖x‖ := by rw [hcoef]
  have hscale_coul : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
      (∫ x, ∫ y, ρt x * ρt y / ‖x - y‖) = ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ := by
    have hinner (x : R3) : ∫ y, ρt x * ρt y / ‖x - y‖ =
        (Z⁻¹ * α ^ (-3 : ℝ)) ^ 2 * α⁻¹ * α ^ 3 *
          ∫ y, ρ (α⁻¹ • x) * ρ y / ‖α⁻¹ • x - y‖ := by
      have hfy : (fun y : R3 ↦ ρt x * ρt y / ‖x - y‖) =
          fun y ↦ ((Z⁻¹ * α ^ (-3 : ℝ)) ^ 2 * α⁻¹) *
            (ρ (α⁻¹ • x) * ρ (α⁻¹ • y) / ‖α⁻¹ • x - α⁻¹ • y‖) := by
        ext y
        dsimp only [ρt]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
        field_simp [hα_pos.ne']
      rw [hfy, integral_const_mul,
        integral_comp_inv_smul hα_pos (fun y : R3 ↦ ρ (α⁻¹ • x) * ρ y / ‖α⁻¹ • x - y‖)]
      ring
    simp_rw [hinner]
    rw [integral_const_mul,
      integral_comp_inv_smul hα_pos (fun x : R3 ↦ ∫ y, ρ x * ρ y / ‖x - y‖)]
    have hcoef : ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
        ((Z⁻¹ * α ^ (-3 : ℝ)) ^ 2 * α⁻¹ * α ^ 3 * α ^ 3) = 1 := by
      rw [hα_neg3]
      have hα_simp : (Z⁻¹ * (α ^ 3)⁻¹) ^ 2 * α⁻¹ * α ^ 3 * α ^ 3 = Z⁻¹ ^ 2 * α⁻¹ := by
        field_simp [hZ.ne', hα_pos.ne']
      rw [hα_simp]
      dsimp only [α]
      rw [mul_inv, show Z⁻¹ ^ 2 = Z ^ (-2 : ℝ) by
        rw [Real.rpow_neg hZ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_pow],
        ← Real.rpow_neg hq2_pos.le, ← Real.rpow_neg hZ.le]
      calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            (Z ^ (-2 : ℝ) * (((q : ℝ) / 2) ^ (-(2 / 3 : ℝ)) * Z ^ (-(1 / 3 : ℝ))))
          = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * ((q : ℝ) / 2) ^ (-(2 / 3 : ℝ))) *
              (Z ^ (7 / 3 : ℝ) * Z ^ (-2 : ℝ) * Z ^ (-(1 / 3 : ℝ))) := by ring
        _ = ((q : ℝ) / 2) ^ (0 : ℝ) * Z ^ (0 : ℝ) := by
            rw [← Real.rpow_add hq2_pos, ← Real.rpow_add hZ, ← Real.rpow_add hZ]
            norm_num
        _ = 1 := by rw [Real.rpow_zero, Real.rpow_zero, mul_one]
    calc ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
          ((Z⁻¹ * α ^ (-3 : ℝ)) ^ 2 * α⁻¹ * α ^ 3 *
            (α ^ 3 * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖))
        = (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
            ((Z⁻¹ * α ^ (-3 : ℝ)) ^ 2 * α⁻¹ * α ^ 3 * α ^ 3)) *
            ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ := by ring
      _ = ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ := by rw [hcoef, one_mul]
  rw [LiebThirring.thomasFermiEnergy_def, one_mul]
  calc (2 / (q : ℝ)) ^ (2 / 3 : ℝ) * LiebThirring.thomasFermiKineticConst *
          (∫ x, ρ x ^ (5 / 3 : ℝ)) -
        Z * (∫ x, ρ x / ‖x‖) + (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖
      = LiebThirring.thomasFermiKineticConst *
          ((2 / (q : ℝ)) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (5 / 3 : ℝ)) -
        Z * (∫ x, ρ x / ‖x‖) + (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ := by ring
    _ = LiebThirring.thomasFermiKineticConst *
          (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * ∫ x, ρt x ^ (5 / 3 : ℝ)) -
        ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) * (∫ x, ρt x / ‖x‖) +
        (1 / 2 : ℝ) * (((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
          ∫ x, ∫ y, ρt x * ρt y / ‖x - y‖) := by
        rw [← hscale_kin, ← hscale_nuc, ← hscale_coul]
    _ = ((q : ℝ) / 2) ^ (2 / 3 : ℝ) * Z ^ (7 / 3 : ℝ) *
        (LiebThirring.thomasFermiKineticConst * (∫ x, ρt x ^ (5 / 3 : ℝ)) -
          (∫ x, ρt x / ‖x‖) + (1 / 2 : ℝ) * ∫ x, ∫ y, ρt x * ρt y / ‖x - y‖) := by ring

/-! ### Uniform Coulomb Potential Bound for Admissible Densities -/

private lemma integrable_div_norm_sub_of_adm {N : ℝ} {ρ : R3 → ℝ}
    (hρ : LiebThirring.IsThomasFermiDensity N ρ) (x : R3) :
    Integrable (fun y : R3 ↦ ρ y / ‖x - y‖) volume := by
  have hρ_tr : LiebThirring.IsThomasFermiDensity N (fun u : R3 ↦ ρ (x - u)) := by
    rcases (LiebThirring.isThomasFermiDensity_iff N ρ).mp hρ with
      ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
    refine (LiebThirring.isThomasFermiDensity_iff N _).mpr ⟨fun u ↦ hρ_nn _, ?_, ?_, ?_⟩
    · exact hρ_int.comp_sub_left x
    · exact hρ53_int.comp_sub_left x
    · rwa [integral_sub_left_eq_self ρ volume x]
  have h1 := hρ_tr.integrable_div_norm
  have h2 := h1.comp_sub_left x
  simpa [sub_sub_cancel] using h2

private lemma integral_div_norm_sub_le_of_adm {N : ℝ} {ρ : R3 → ℝ}
    (hρ : LiebThirring.IsThomasFermiDensity N ρ) (x : R3) :
    ∫ y : R3, ρ y / ‖x - y‖ ≤
      (3 / 5 : ℝ) * (∫ y, ρ y ^ (5 / 3 : ℝ)) +
      (2 / 5 : ℝ) * (∫ u in ball (0 : R3) 1, ‖u‖ ^ (-(5 / 2 : ℝ))) +
      ∫ y, ρ y := by
  rcases (LiebThirring.isThomasFermiDensity_iff N ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, -⟩
  have htr : ∫ y : R3, ρ y / ‖x - y‖ = ∫ u : R3, ρ (x - u) / ‖u‖ := by
    have h := integral_sub_left_eq_self (fun y : R3 ↦ ρ y / ‖x - y‖) volume x
    simpa [sub_sub_cancel] using h.symm
  rw [htr]
  let g : R3 → ℝ := fun u ↦ ρ (x - u)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ hρ_nn _
  have hg_int : Integrable g volume := hρ_int.comp_sub_left x
  have hg53_int : Integrable (fun u ↦ g u ^ (5 / 3 : ℝ)) volume := hρ53_int.comp_sub_left x
  have hg_div : Integrable (fun u ↦ g u / ‖u‖) volume := by
    have h1 := integrable_div_norm_sub_of_adm hρ x
    simpa [g, sub_sub_cancel] using h1.comp_sub_left x
  have hB_rpow : IntegrableOn (fun u : R3 ↦ ‖u‖ ^ (-(5 / 2 : ℝ))) (ball (0 : R3) 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  rw [← integral_add_compl (s := ball (0 : R3) 1) measurableSet_ball hg_div]
  have h_on_B : ∫ u in ball (0 : R3) 1, g u / ‖u‖ ≤
      (3 / 5 : ℝ) * (∫ u, g u ^ (5 / 3 : ℝ)) +
      (2 / 5 : ℝ) * (∫ u in ball (0 : R3) 1, ‖u‖ ^ (-(5 / 2 : ℝ))) := by
    have h1 : ∫ u in ball (0 : R3) 1, g u / ‖u‖ ≤
        ∫ u in ball (0 : R3) 1,
          ((3 / 5 : ℝ) * g u ^ (5 / 3 : ℝ) + (2 / 5 : ℝ) * ‖u‖ ^ (-(5 / 2 : ℝ))) :=
      setIntegral_mono_on hg_div.integrableOn
        ((hg53_int.integrableOn.const_mul _).add (hB_rpow.const_mul _))
        measurableSet_ball fun u _ ↦ div_le_young_five_thirds (hg_nn u) (norm_nonneg u)
    rw [integral_add (hg53_int.integrableOn.const_mul _) (hB_rpow.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have h2 : ∫ u in ball (0 : R3) 1, g u ^ (5 / 3 : ℝ) ≤ ∫ u, g u ^ (5 / 3 : ℝ) :=
      setIntegral_le_integral hg53_int (ae_of_all _ fun u ↦ Real.rpow_nonneg (hg_nn u) _)
    linarith
  have h_on_Bc : ∫ u in (ball (0 : R3) 1)ᶜ, g u / ‖u‖ ≤ ∫ u, g u := by
    have h1 : ∫ u in (ball (0 : R3) 1)ᶜ, g u / ‖u‖ ≤ ∫ u in (ball (0 : R3) 1)ᶜ, g u :=
      setIntegral_mono_on hg_div.integrableOn hg_int.integrableOn measurableSet_ball.compl
        fun u hu ↦ div_le_self (hg_nn u) (not_lt.mp (mem_ball_zero_iff.not.mp hu))
    exact h1.trans (setIntegral_le_integral hg_int (ae_of_all _ hg_nn))
  have hg_int_eq : ∫ u, g u = ∫ y, ρ y := integral_sub_left_eq_self ρ volume x
  have hg53_int_eq : ∫ u, g u ^ (5 / 3 : ℝ) = ∫ y, ρ y ^ (5 / 3 : ℝ) :=
    integral_sub_left_eq_self (fun y ↦ ρ y ^ (5 / 3 : ℝ)) volume x
  linarith

private lemma integrable_coulomb_pair {N₁ N₂ : ℝ} {ρ₁ ρ₂ : R3 → ℝ}
    (hρ₁ : LiebThirring.IsThomasFermiDensity N₁ ρ₁)
    (hρ₂ : LiebThirring.IsThomasFermiDensity N₂ ρ₂) :
    Integrable (fun z : R3 × R3 ↦ ρ₁ z.1 * ρ₂ z.2 / ‖z.1 - z.2‖) (volume.prod volume) := by
  rcases (LiebThirring.isThomasFermiDensity_iff N₁ ρ₁).mp hρ₁ with ⟨h1_nn, h1_int, -, -⟩
  rcases (LiebThirring.isThomasFermiDensity_iff N₂ ρ₂).mp hρ₂ with ⟨h2_nn, h2_int, -, -⟩
  have hmeas : AEStronglyMeasurable (fun z : R3 × R3 ↦ ρ₁ z.1 * ρ₂ z.2 / ‖z.1 - z.2‖)
      (volume.prod volume) := by
    have h1m : AEStronglyMeasurable (fun z : R3 × R3 ↦ ρ₁ z.1) (volume.prod volume) :=
      h1_int.aestronglyMeasurable.comp_fst
    have h2m : AEStronglyMeasurable (fun z : R3 × R3 ↦ ρ₂ z.2) (volume.prod volume) :=
      h2_int.aestronglyMeasurable.comp_snd
    have hnm : AEStronglyMeasurable (fun z : R3 × R3 ↦ ‖z.1 - z.2‖⁻¹) (volume.prod volume) :=
      (continuous_fst.sub continuous_snd).norm.measurable.inv.aestronglyMeasurable
    simp only [div_eq_mul_inv]
    exact (h1m.mul h2m).mul hnm
  let M : ℝ := (3 / 5 : ℝ) * (∫ y, ρ₂ y ^ (5 / 3 : ℝ)) +
    (2 / 5 : ℝ) * (∫ u in ball (0 : R3) 1, ‖u‖ ^ (-(5 / 2 : ℝ))) + ∫ y, ρ₂ y
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ ∫ y, ρ₂ y ^ (5 / 3 : ℝ) := integral_nonneg fun y ↦ Real.rpow_nonneg (h2_nn y) _
    have h2 : 0 ≤ ∫ u in ball (0 : R3) 1, ‖u‖ ^ (-(5 / 2 : ℝ)) :=
      setIntegral_nonneg measurableSet_ball fun u _ ↦ Real.rpow_nonneg (norm_nonneg u) _
    have h3 : 0 ≤ ∫ y, ρ₂ y := integral_nonneg h2_nn
    dsimp only [M]; positivity
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · have h := (integrable_div_norm_sub_of_adm hρ₂ x).const_mul (ρ₁ x)
    simpa [mul_div_assoc] using h
  · refine (h1_int.const_mul M).mono' ?_ ?_
    · exact (hmeas.norm).integral_prod_right'
    · refine ae_of_all _ fun x ↦ ?_
      have hnn : ∀ y, 0 ≤ ρ₁ x * ρ₂ y / ‖x - y‖ := fun y ↦
        div_nonneg (mul_nonneg (h1_nn x) (h2_nn y)) (norm_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
      have hrew : (∫ y : R3, ‖ρ₁ x * ρ₂ y / ‖x - y‖‖) = ρ₁ x * ∫ y, ρ₂ y / ‖x - y‖ := by
        have h1 : (fun y : R3 ↦ ‖ρ₁ x * ρ₂ y / ‖x - y‖‖) =
            fun y ↦ ρ₁ x * (ρ₂ y / ‖x - y‖) := by
          ext y; rw [Real.norm_of_nonneg (hnn y), mul_div_assoc]
        rw [h1, integral_const_mul]
      rw [hrew, mul_comm M (ρ₁ x)]
      exact mul_le_mul_of_nonneg_left (integral_div_norm_sub_le_of_adm hρ₂ x) (h1_nn x)

private lemma integrable_coulomb_outer {N₁ N₂ : ℝ} {ρ₁ ρ₂ : R3 → ℝ}
    (hρ₁ : LiebThirring.IsThomasFermiDensity N₁ ρ₁)
    (hρ₂ : LiebThirring.IsThomasFermiDensity N₂ ρ₂) :
    Integrable (fun x : R3 ↦ ∫ y : R3, ρ₁ x * ρ₂ y / ‖x - y‖) volume :=
  (integrable_coulomb_pair hρ₁ hρ₂).integral_prod_left

private lemma integral_coulomb_symm {N₁ N₂ : ℝ} {ρ₁ ρ₂ : R3 → ℝ}
    (hρ₁ : LiebThirring.IsThomasFermiDensity N₁ ρ₁)
    (hρ₂ : LiebThirring.IsThomasFermiDensity N₂ ρ₂) :
    ∫ x : R3, ∫ y : R3, ρ₁ x * ρ₂ y / ‖x - y‖ =
      ∫ y : R3, ∫ x : R3, ρ₂ y * ρ₁ x / ‖y - x‖ := by
  rw [integral_integral_swap (integrable_coulomb_pair hρ₁ hρ₂)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [mul_comm (ρ₁ x) (ρ₂ y), norm_sub_rev]

private lemma directCoulomb_mono {N₁ N₂ : ℝ} {ρ₁ ρ₂ : R3 → ℝ}
    (hρ₁ : LiebThirring.IsThomasFermiDensity N₁ ρ₁)
    (hρ₂ : LiebThirring.IsThomasFermiDensity N₂ ρ₂)
    (hle : ∀ x, ρ₁ x ≤ ρ₂ x) :
    ∫ x : R3, ∫ y : R3, ρ₁ x * ρ₁ y / ‖x - y‖ ≤
      ∫ x : R3, ∫ y : R3, ρ₂ x * ρ₂ y / ‖x - y‖ := by
  rcases (LiebThirring.isThomasFermiDensity_iff N₁ ρ₁).mp hρ₁ with ⟨h1_nn, -, -, -⟩
  rcases (LiebThirring.isThomasFermiDensity_iff N₂ ρ₂).mp hρ₂ with ⟨h2_nn, -, -, -⟩
  refine integral_mono (integrable_coulomb_outer hρ₁ hρ₁) (integrable_coulomb_outer hρ₂ hρ₂)
    fun x ↦ ?_
  have hint1 : Integrable (fun y : R3 ↦ ρ₁ x * ρ₁ y / ‖x - y‖) volume := by
    simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hρ₁ x).const_mul (ρ₁ x)
  have hint2 : Integrable (fun y : R3 ↦ ρ₂ x * ρ₂ y / ‖x - y‖) volume := by
    simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hρ₂ x).const_mul (ρ₂ x)
  refine integral_mono hint1 hint2 fun y ↦ ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul (hle x) (hle y) (h1_nn y) (h2_nn x)) (norm_nonneg _)

/-! ### Bounded Compactly Supported Near-Minimizers -/

/-- **Bounded compactly supported Thomas–Fermi near-minimizers**: for every $\varepsilon > 0$,
there exist $M > 0$, $R > 0$, and an admissible density $\rho \in \mathcal{D}_1$ such that
$0 \le \rho(x) \le M$ for all $x$, $\rho(x) = 0$ for $\|x\| \ge R$, and
$\mathcal{E}_1^{\mathrm{TF}}(\rho) \le e_{\mathrm{TF}} + \varepsilon$. -/
theorem exists_bounded_compactSupport_thomasFermi_near_minimizer {ε : ℝ} (hε : 0 < ε) :
    ∃ (M R : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < M ∧ 0 < R ∧ LiebThirring.IsThomasFermiDensity 1 ρ ∧
      (∀ x, ρ x ≤ M) ∧ (∀ x, R ≤ ‖x‖ → ρ x = 0) ∧
      LiebThirring.thomasFermiEnergy 1 ρ ≤ LiebThirring.thomasFermiHydrogenEnergy + ε := by
  have hne : (LiebThirring.thomasFermiEnergy 1 ''
      {ρ | LiebThirring.IsThomasFermiDensity 1 ρ}).Nonempty :=
    ⟨LiebThirring.thomasFermiEnergy 1 0, 0, LiebThirring.isThomasFermiDensity_zero zero_le_one, rfl⟩
  have hlt0 : sInf (LiebThirring.thomasFermiEnergy 1 ''
      {ρ | LiebThirring.IsThomasFermiDensity 1 ρ}) <
      LiebThirring.thomasFermiHydrogenEnergy + ε / 2 := by
    rw [← LiebThirring.thomasFermiHydrogenEnergy_def]; linarith
  obtain ⟨_, ⟨ρ₀, hρ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hlt0
  rcases (LiebThirring.isThomasFermiDensity_iff 1 ρ₀).mp hρ₀ with
    ⟨hρ₀_nn, hρ₀_int, hρ₀53_int, hρ₀_mass⟩
  have hρ₀_div : Integrable (fun x : R3 ↦ ρ₀ x / ‖x‖) volume := hρ₀.integrable_div_norm
  let ρn : ℕ → R3 → ℝ := fun n ↦
    (ball (0 : R3) ((n : ℝ) + 1)).indicator (fun x ↦ min (ρ₀ x) ((n : ℝ) + 1))
  have hρn_nn (n : ℕ) (x : R3) : 0 ≤ ρn n x := by
    dsimp only [ρn]
    by_cases hx : x ∈ ball (0 : R3) ((n : ℝ) + 1)
    · rw [indicator_of_mem hx]; exact le_min (hρ₀_nn x) (by positivity)
    · rw [indicator_of_notMem hx]
  have hρn_le (n : ℕ) (x : R3) : ρn n x ≤ ρ₀ x := by
    dsimp only [ρn]
    by_cases hx : x ∈ ball (0 : R3) ((n : ℝ) + 1)
    · rw [indicator_of_mem hx]; exact min_le_left _ _
    · rw [indicator_of_notMem hx]; exact hρ₀_nn x
  have hρn_meas (n : ℕ) : AEStronglyMeasurable (ρn n) volume :=
    (hρ₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const).indicator measurableSet_ball
  have hρn_int (n : ℕ) : Integrable (ρn n) volume :=
    hρ₀_int.mono' (hρn_meas n) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hρn_nn n x)]; exact hρn_le n x)
  have hρn53_int (n : ℕ) : Integrable (fun x ↦ ρn n x ^ (5 / 3 : ℝ)) volume := by
    refine hρ₀53_int.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).comp_aestronglyMeasurable
        (hρn_meas n)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρn_nn n x) _)]
    exact Real.rpow_le_rpow (hρn_nn n x) (hρn_le n x) (by norm_num)
  have hρn_adm (n : ℕ) : LiebThirring.IsThomasFermiDensity 1 (ρn n) := by
    refine (LiebThirring.isThomasFermiDensity_iff 1 (ρn n)).mpr
      ⟨hρn_nn n, hρn_int n, hρn53_int n, ?_⟩
    exact (integral_mono (hρn_int n) hρ₀_int (hρn_le n)).trans hρ₀_mass
  have hρn_tendsto (x : R3) : Tendsto (fun n : ℕ ↦ ρn n x) atTop (𝓝 (ρ₀ x)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ (ρ₀ x))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hxn : ‖x‖ < (n : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_left ‖x‖ (ρ₀ x)]
    have hρx : ρ₀ x ≤ (n : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_right ‖x‖ (ρ₀ x)]
    dsimp only [ρn]
    rw [indicator_of_mem (by simpa [mem_ball_zero_iff] using hxn), min_eq_left hρx]
  have hkin_lim : Tendsto (fun n : ℕ ↦ ∫ x, ρn n x ^ (5 / 3 : ℝ)) atTop
      (𝓝 (∫ x, ρ₀ x ^ (5 / 3 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ρ₀ x ^ (5 / 3 : ℝ))
      (fun n ↦ (Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 5 / 3)).comp_aestronglyMeasurable (hρn_meas n))
      hρ₀53_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρn_nn n x) _)]
      exact Real.rpow_le_rpow (hρn_nn n x) (hρn_le n x) (by norm_num)
    · exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).tendsto _).comp
        (hρn_tendsto x)
  have hnuc_lim : Tendsto (fun n : ℕ ↦ ∫ x, ρn n x / ‖x‖) atTop
      (𝓝 (∫ x, ρ₀ x / ‖x‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ρ₀ x / ‖x‖)
      (fun n ↦ by
        simp only [div_eq_mul_inv]
        exact (hρn_meas n).mul continuous_norm.measurable.inv.aestronglyMeasurable)
      hρ₀_div (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (div_nonneg (hρn_nn n x) (norm_nonneg x))]
      exact div_le_div_of_nonneg_right (hρn_le n x) (norm_nonneg x)
    · exact (hρn_tendsto x).div_const ‖x‖
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      LiebThirring.thomasFermiKineticConst * (∫ x, ρn n x ^ (5 / 3 : ℝ)) -
        ∫ x, ρn n x / ‖x‖) atTop
      (𝓝 (LiebThirring.thomasFermiKineticConst * (∫ x, ρ₀ x ^ (5 / 3 : ℝ)) -
        ∫ x, ρ₀ x / ‖x‖)) :=
    (hkin_lim.const_mul _).sub hnuc_lim
  have hev : ∀ᶠ n : ℕ in atTop,
      (LiebThirring.thomasFermiKineticConst * (∫ x, ρn n x ^ (5 / 3 : ℝ)) -
        ∫ x, ρn n x / ‖x‖) <
      (LiebThirring.thomasFermiKineticConst * (∫ x, ρ₀ x ^ (5 / 3 : ℝ)) -
        ∫ x, ρ₀ x / ‖x‖) + ε / 2 :=
    hdiff_lim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ) + 1, (n : ℝ) + 1, ρn n, by positivity, by positivity, hρn_adm n,
    fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · dsimp only [ρn]
    by_cases hx : x ∈ ball (0 : R3) ((n : ℝ) + 1)
    · rw [indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx]; positivity
  · dsimp only [ρn]
    rw [indicator_of_notMem (by simp [not_lt.mpr hx])]
  · have hcoul : ∫ x, ∫ y, ρn n x * ρn n y / ‖x - y‖ ≤
        ∫ x, ∫ y, ρ₀ x * ρ₀ y / ‖x - y‖ :=
      directCoulomb_mono (hρn_adm n) hρ₀ (hρn_le n)
    rw [LiebThirring.thomasFermiEnergy_def, one_mul]
    rw [LiebThirring.thomasFermiEnergy_def, one_mul] at hlt
    linarith

/-! ### Quantitative Mass-Deficit and Tail-Mass Stability -/

/-- Explicit positive constant in the cubic mass-deficit stability inequality
$e_{\mathrm{TF}} + c_{\mathrm{def}}\,\delta^3 \le \mathcal{E}_1^{\mathrm{TF}}(\rho)$. -/
noncomputable def tfMassDeficitConst : ℝ :=
  81 / (3136 * (LiebThirring.thomasFermiKineticConst * (10 / 3 : ℝ) *
    ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ))))

/-- Definitional unfolding of `PaperLib.Variational.tfMassDeficitConst`. -/
theorem tfMassDeficitConst_def :
    tfMassDeficitConst =
      81 / (3136 * (LiebThirring.thomasFermiKineticConst * (10 / 3 : ℝ) *
        ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)))) := by
  rw [tfMassDeficitConst]

/-- Positivity of `PaperLib.Variational.tfMassDeficitConst`. -/
theorem tfMassDeficitConst_pos : 0 < tfMassDeficitConst := by
  rw [tfMassDeficitConst_def]
  have h1 := LiebThirring.thomasFermiKineticConst_pos
  have h2 : 0 < ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

private lemma volume_real_shell {S : ℝ} (hS : 0 < S) :
    volume.real (ball (0 : R3) (2 * S) \ ball (0 : R3) S) = (28 / 3 : ℝ) * Real.pi * S ^ 3 := by
  have hsub : ball (0 : R3) S ⊆ ball (0 : R3) (2 * S) := Metric.ball_subset_ball (by linarith)
  have hvol (R : ℝ) (hR : 0 < R) : volume (ball (0 : R3) R) =
      ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * R ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le 3)]
    congr 1; ring
  have hsub_nn : 0 ≤ (4 / 3 : ℝ) * Real.pi * (2 * S) ^ 3 - (4 / 3 : ℝ) * Real.pi * S ^ 3 := by
    have hcalc : (4 / 3 : ℝ) * Real.pi * (2 * S) ^ 3 - (4 / 3 : ℝ) * Real.pi * S ^ 3 =
        (28 / 3 : ℝ) * Real.pi * S ^ 3 := by ring
    rw [hcalc]; positivity
  rw [Measure.real_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
    (by rw [hvol S hS]; exact ENNReal.ofReal_ne_top), hvol (2 * S) (by linarith), hvol S hS,
    ← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal hsub_nn]
  ring

private lemma integral_inv_norm_shell_zero {S : ℝ} (hS : 0 < S) :
    ∫ x in ball (0 : R3) (2 * S) \ ball (0 : R3) S, ‖x‖⁻¹ = 6 * Real.pi * S ^ 2 := by
  have hsub : ball (0 : R3) S ⊆ ball (0 : R3) (2 * S) := Metric.ball_subset_ball (by linarith)
  have hint2 := PotentialTheory.integrable_inv_norm_sub_ball (2 * S) 0
  have hint1 := PotentialTheory.integrable_inv_norm_sub_ball S 0
  have hdiff : ∫ x in ball (0 : R3) (2 * S) \ ball (0 : R3) S, ‖x - (0 : R3)‖⁻¹ =
      (∫ x in ball (0 : R3) (2 * S), ‖x - (0 : R3)‖⁻¹) -
      ∫ x in ball (0 : R3) S, ‖x - (0 : R3)‖⁻¹ := by
    have hu : ball (0 : R3) (2 * S) =
        (ball (0 : R3) (2 * S) \ ball (0 : R3) S) ∪ ball (0 : R3) S :=
      (Set.sdiff_union_of_subset hsub).symm
    have hdisj : Disjoint (ball (0 : R3) (2 * S) \ ball (0 : R3) S) (ball (0 : R3) S) :=
      disjoint_sdiff_self_left
    have hsum : ∫ x in ball (0 : R3) (2 * S), ‖x - (0 : R3)‖⁻¹ =
        (∫ x in ball (0 : R3) (2 * S) \ ball (0 : R3) S, ‖x - (0 : R3)‖⁻¹) +
        ∫ x in ball (0 : R3) S, ‖x - (0 : R3)‖⁻¹ := by
      conv_lhs => rw [hu]
      exact setIntegral_union hdisj measurableSet_ball
        (hint2.mono_set Set.sdiff_subset) hint1
    linarith
  have h2 := PotentialTheory.integral_inv_norm_sub_ball_eq (R := 2 * S) (by linarith) 0
  have h1 := PotentialTheory.integral_inv_norm_sub_ball_eq (R := S) hS 0
  have h2S_nn : (0 : ℝ) ≤ 2 * S := by linarith
  simp only [sub_zero, norm_zero, h2S_nn, hS.le, ↓reduceIte] at hdiff h2 h1
  rw [hdiff, h2, h1]
  ring

/-- **Quantitative cubic mass-deficit stability**: for every $\delta \in [0, 1]$ and every
sub-neutral Thomas–Fermi density $\rho \in \mathcal{D}_{1 - \delta}$,
$$e_{\mathrm{TF}} + c_{\mathrm{def}}\,\delta^3 \le \mathcal{E}_1^{\mathrm{TF}}(\rho).$$ -/
theorem thomasFermiEnergy_mass_deficit_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : LiebThirring.IsThomasFermiDensity (1 - δ) ρ) :
    LiebThirring.thomasFermiHydrogenEnergy + tfMassDeficitConst * δ ^ 3 ≤
      LiebThirring.thomasFermiEnergy 1 ρ := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp only [sub_zero] at hρ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [LiebThirring.thomasFermiHydrogenEnergy_def]
    exact csInf_le LiebThirring.bddBelow_thomasFermiHydrogenEnergy ⟨ρ, hρ, rfl⟩
  · rcases (LiebThirring.isThomasFermiDensity_iff (1 - δ) ρ).mp hρ with
      ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
    let K₀ : ℝ := LiebThirring.thomasFermiKineticConst * (10 / 3 : ℝ) *
      ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ))
    have hK₀_pos : 0 < K₀ := by
      have h1 := LiebThirring.thomasFermiKineticConst_pos
      have h2 : 0 < ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_pos_of_pos (by positivity) _
      dsimp only [K₀]; positivity
    let S : ℝ := (56 * K₀) / (9 * δ)
    have hS_pos : 0 < S := by dsimp only [S]; positivity
    let A : Set R3 := ball (0 : R3) (2 * S) \ ball (0 : R3) S
    have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hA_vol : volume.real A = (28 / 3 : ℝ) * Real.pi * S ^ 3 := volume_real_shell hS_pos
    have hA_vol_pos : 0 < volume.real A := by rw [hA_vol]; positivity
    have hA_fin : volume A ≠ ∞ := by
      rw [Measure.real_def] at hA_vol_pos
      exact ENNReal.toReal_pos_iff.mp hA_vol_pos |>.2.ne
    let c : ℝ := δ / volume.real A
    have hc_pos : 0 < c := div_pos hδ_pos hA_vol_pos
    let σ : R3 → ℝ := A.indicator (fun _ ↦ c)
    have hσ_nn : ∀ x, 0 ≤ σ x := fun x ↦ by
      dsimp only [σ]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]; exact hc_pos.le
      · rw [indicator_of_notMem hx]
    have hσ_int : Integrable σ volume :=
      (integrableOn_const hA_fin).integrable_indicator hA_meas
    have hσ_mass : ∫ x, σ x = δ := by
      dsimp only [σ]
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul,
        mul_div_cancel₀ _ hA_vol_pos.ne']
    have hσ53_eq : (fun x : R3 ↦ σ x ^ (5 / 3 : ℝ)) =
        A.indicator (fun _ ↦ c ^ (5 / 3 : ℝ)) := by
      ext x
      dsimp only [σ]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx,
          Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
    have hσ53_int : Integrable (fun x : R3 ↦ σ x ^ (5 / 3 : ℝ)) volume := by
      rw [hσ53_eq]
      exact (integrableOn_const hA_fin).integrable_indicator hA_meas
    have hσ_adm : LiebThirring.IsThomasFermiDensity δ σ :=
      (LiebThirring.isThomasFermiDensity_iff δ σ).mpr ⟨hσ_nn, hσ_int, hσ53_int, hσ_mass.le⟩
    let ρ' : R3 → ℝ := fun x ↦ ρ x + σ x
    have hρ'_nn : ∀ x, 0 ≤ ρ' x := fun x ↦ add_nonneg (hρ_nn x) (hσ_nn x)
    have hρ'_int : Integrable ρ' volume := hρ_int.add hσ_int
    have hρ'_mass : ∫ x, ρ' x ≤ 1 := by
      dsimp only [ρ']
      rw [integral_add hρ_int hσ_int, hσ_mass]
      linarith
    have hρ'_53_int : Integrable (fun x : R3 ↦ ρ' x ^ (5 / 3 : ℝ)) volume := by
      have hmeas : AEStronglyMeasurable (fun x : R3 ↦ ρ' x ^ (5 / 3 : ℝ)) volume :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).comp_aestronglyMeasurable
          hρ'_int.aestronglyMeasurable
      have hdom : Integrable (fun x : R3 ↦ (2 : ℝ) ^ (5 / 3 : ℝ) * ρ x ^ (5 / 3 : ℝ) +
          (2 : ℝ) ^ (5 / 3 : ℝ) * σ x ^ (5 / 3 : ℝ)) volume :=
        (hρ53_int.const_mul _).add (hσ53_int.const_mul _)
      refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρ'_nn x) _)]
      have hle_max : ρ x + σ x ≤ 2 * max (ρ x) (σ x) := by
        linarith [le_max_left (ρ x) (σ x), le_max_right (ρ x) (σ x)]
      calc (ρ x + σ x) ^ (5 / 3 : ℝ)
          ≤ (2 * max (ρ x) (σ x)) ^ (5 / 3 : ℝ) :=
            Real.rpow_le_rpow (hρ'_nn x) hle_max (by norm_num)
        _ = (2 : ℝ) ^ (5 / 3 : ℝ) * (max (ρ x) (σ x)) ^ (5 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) (le_max_of_le_left (hρ_nn x))
        _ ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * ρ x ^ (5 / 3 : ℝ) +
              (2 : ℝ) ^ (5 / 3 : ℝ) * σ x ^ (5 / 3 : ℝ) := by
            rcases le_total (ρ x) (σ x) with h | h
            · rw [max_eq_right h]
              have h0 : 0 ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * ρ x ^ (5 / 3 : ℝ) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (hρ_nn x) _)
              linarith
            · rw [max_eq_left h]
              have h0 : 0 ≤ (2 : ℝ) ^ (5 / 3 : ℝ) * σ x ^ (5 / 3 : ℝ) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (hσ_nn x) _)
              linarith
    have hρ'_adm : LiebThirring.IsThomasFermiDensity 1 ρ' :=
      (LiebThirring.isThomasFermiDensity_iff 1 ρ').mpr ⟨hρ'_nn, hρ'_int, hρ'_53_int, hρ'_mass⟩
    let V : ℝ := (9 / 14 : ℝ) * δ / S
    have hV_eq : c * (6 * Real.pi * S ^ 2) = V := by
      dsimp only [c, V]
      rw [hA_vol]
      field_simp [Real.pi_ne_zero, hS_pos.ne']
      ring
    have hσ_nuc : ∫ x, σ x / ‖x‖ = V := by
      have hfun : (fun x : R3 ↦ σ x / ‖x‖) = A.indicator (fun x ↦ c * ‖x‖⁻¹) := by
        ext x
        dsimp only [σ]
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, indicator_of_mem hx, div_eq_mul_inv]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]
      rw [hfun, integral_indicator hA_meas, integral_const_mul,
        integral_inv_norm_shell_zero hS_pos, hV_eq]
    have hσ_pot (y : R3) : ∫ x, σ x / ‖y - x‖ ≤ V := by
      have hfun : (fun x : R3 ↦ σ x / ‖y - x‖) = A.indicator (fun x ↦ c * ‖x - y‖⁻¹) := by
        ext x
        dsimp only [σ]
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, indicator_of_mem hx, div_eq_mul_inv, norm_sub_rev]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]
      rw [hfun, integral_indicator hA_meas, integral_const_mul, ← hV_eq]
      exact mul_le_mul_of_nonneg_left
        (PotentialTheory.integral_inv_norm_sub_shell_le hS_pos y) hc_pos.le
    have hcross1 : ∫ x, ∫ y, ρ x * σ y / ‖x - y‖ ≤ (1 - δ) * V := by
      have h1 : ∀ x : R3, ∫ y, ρ x * σ y / ‖x - y‖ ≤ ρ x * V := by
        intro x
        have hrew : (fun y : R3 ↦ ρ x * σ y / ‖x - y‖) = fun y ↦ ρ x * (σ y / ‖x - y‖) := by
          ext y; ring
        rw [hrew, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hσ_pot x) (hρ_nn x)
      have h2 := integral_mono (integrable_coulomb_outer hρ hσ_adm) (hρ_int.mul_const V) h1
      rw [integral_mul_const] at h2
      have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
      exact h2.trans (mul_le_mul_of_nonneg_right hρ_mass hV_nn)
    have hcross2 : ∫ x, ∫ y, σ x * ρ y / ‖x - y‖ ≤ (1 - δ) * V := by
      rw [integral_coulomb_symm hσ_adm hρ]
      exact hcross1
    have hself : ∫ x, ∫ y, σ x * σ y / ‖x - y‖ ≤ δ * V := by
      have h1 : ∀ x : R3, ∫ y, σ x * σ y / ‖x - y‖ ≤ σ x * V := by
        intro x
        have hrew : (fun y : R3 ↦ σ x * σ y / ‖x - y‖) = fun y ↦ σ x * (σ y / ‖x - y‖) := by
          ext y; ring
        rw [hrew, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hσ_pot x) (hσ_nn x)
      have h2 := integral_mono (integrable_coulomb_outer hσ_adm hσ_adm) (hσ_int.mul_const V) h1
      rw [integral_mul_const, hσ_mass] at h2
      exact h2
    have hcoul_exp : ∫ x, ∫ y, ρ' x * ρ' y / ‖x - y‖ =
        (∫ x, ∫ y, ρ x * ρ y / ‖x - y‖) + (∫ x, ∫ y, ρ x * σ y / ‖x - y‖) +
        (∫ x, ∫ y, σ x * ρ y / ‖x - y‖) + (∫ x, ∫ y, σ x * σ y / ‖x - y‖) := by
      have hinner (x : R3) : ∫ y, ρ' x * ρ' y / ‖x - y‖ =
          (∫ y, ρ x * ρ y / ‖x - y‖) + (∫ y, ρ x * σ y / ‖x - y‖) +
          (∫ y, σ x * ρ y / ‖x - y‖) + (∫ y, σ x * σ y / ‖x - y‖) := by
        have h1 : Integrable (fun y : R3 ↦ ρ x * ρ y / ‖x - y‖) volume := by
          simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hρ x).const_mul (ρ x)
        have h2 : Integrable (fun y : R3 ↦ ρ x * σ y / ‖x - y‖) volume := by
          simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hσ_adm x).const_mul (ρ x)
        have h3 : Integrable (fun y : R3 ↦ σ x * ρ y / ‖x - y‖) volume := by
          simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hρ x).const_mul (σ x)
        have h4 : Integrable (fun y : R3 ↦ σ x * σ y / ‖x - y‖) volume := by
          simpa [mul_div_assoc] using (integrable_div_norm_sub_of_adm hσ_adm x).const_mul (σ x)
        have hpt : (fun y : R3 ↦ ρ' x * ρ' y / ‖x - y‖) =
            fun y ↦ (ρ x * ρ y / ‖x - y‖ + ρ x * σ y / ‖x - y‖) +
              (σ x * ρ y / ‖x - y‖ + σ x * σ y / ‖x - y‖) := by
          ext y; dsimp only [ρ']; ring
        have h12 : Integrable (fun y : R3 ↦ ρ x * ρ y / ‖x - y‖ + ρ x * σ y / ‖x - y‖) volume :=
          h1.add h2
        have h34 : Integrable (fun y : R3 ↦ σ x * ρ y / ‖x - y‖ + σ x * σ y / ‖x - y‖) volume :=
          h3.add h4
        rw [hpt, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
        ring
      simp_rw [hinner]
      have ho1 := integrable_coulomb_outer hρ hρ
      have ho2 := integrable_coulomb_outer hρ hσ_adm
      have ho3 := integrable_coulomb_outer hσ_adm hρ
      have ho4 := integrable_coulomb_outer hσ_adm hσ_adm
      have ho12 : Integrable (fun x : R3 ↦ (∫ y : R3, ρ x * ρ y / ‖x - y‖) +
          ∫ y : R3, ρ x * σ y / ‖x - y‖) volume := ho1.add ho2
      have ho123 : Integrable (fun x : R3 ↦ ((∫ y : R3, ρ x * ρ y / ‖x - y‖) +
          ∫ y : R3, ρ x * σ y / ‖x - y‖) + ∫ y : R3, σ x * ρ y / ‖x - y‖) volume := ho12.add ho3
      rw [integral_add ho123 ho4, integral_add ho12 ho3, integral_add ho1 ho2]
    have hnuc_exp : ∫ x, ρ' x / ‖x‖ = (∫ x, ρ x / ‖x‖) + V := by
      have hpt : (fun x : R3 ↦ ρ' x / ‖x‖) = fun x ↦ ρ x / ‖x‖ + σ x / ‖x‖ := by
        ext x; dsimp only [ρ']; ring
      rw [hpt, integral_add hρ.integrable_div_norm hσ_adm.integrable_div_norm, hσ_nuc]
    have hkin_inc : LiebThirring.thomasFermiKineticConst *
        ((∫ x, ρ' x ^ (5 / 3 : ℝ)) - ∫ x, ρ x ^ (5 / 3 : ℝ)) ≤ K₀ * δ / S ^ 2 := by
      have hsub_eq : (∫ x, ρ' x ^ (5 / 3 : ℝ)) - ∫ x, ρ x ^ (5 / 3 : ℝ) =
          ∫ x in A, ((ρ x + c) ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ)) := by
        rw [← integral_sub hρ'_53_int hρ53_int]
        have hpt : (fun x : R3 ↦ ρ' x ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ)) =
            A.indicator (fun x ↦ (ρ x + c) ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ)) := by
          ext x
          dsimp only [ρ', σ]
          by_cases hx : x ∈ A
          · rw [indicator_of_mem hx, indicator_of_mem hx]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero, sub_self]
        rw [hpt, integral_indicator hA_meas]
      rw [hsub_eq]
      have hdom_A : IntegrableOn (fun x : R3 ↦ (5 / 3 : ℝ) * c *
          ((2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ))) A volume := by
        have h1 : IntegrableOn (fun x : R3 ↦ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x)
            A volume := hρ_int.integrableOn.const_mul _
        have h2 : IntegrableOn (fun _ : R3 ↦
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ))) A volume :=
          integrableOn_const hA_fin
        have h3 : IntegrableOn (fun _ : R3 ↦ c ^ (2 / 3 : ℝ)) A volume :=
          integrableOn_const hA_fin
        exact ((h1.add h2).add h3).const_mul ((5 / 3 : ℝ) * c)
      have hpt_bound : ∀ x ∈ A, (ρ x + c) ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ) ≤
          (5 / 3 : ℝ) * c * ((2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) := by
        intro x _
        have h1 := rpow_five_thirds_add_sub_le (hρ_nn x) hc_pos.le
        have h2 := rpow_two_thirds_le_weighted (hρ_nn x) hA_vol_pos
        have hmul := mul_le_mul_of_nonneg_left (add_le_add_right h2 (c ^ (2 / 3 : ℝ)))
          (show 0 ≤ (5 / 3 : ℝ) * c by positivity)
        linarith
      have hdiff_intA : IntegrableOn (fun x : R3 ↦ (ρ x + c) ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ))
          A volume := by
        have h1 : IntegrableOn (fun x : R3 ↦ ρ' x ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ)) A volume :=
          (hρ'_53_int.sub hρ53_int).integrableOn
        refine h1.congr_fun (fun x hx ↦ ?_) hA_meas
        simp only [ρ', σ, indicator_of_mem hx]
      have hint_le := setIntegral_mono_on hdiff_intA hdom_A hA_meas hpt_bound
      have heval_dom : ∫ x in A, (5 / 3 : ℝ) * c *
          ((2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) ≤
          (10 / 3 : ℝ) * δ * (volume.real A) ^ (-(2 / 3 : ℝ)) := by
        rw [integral_const_mul]
        have h1 : IntegrableOn (fun x : R3 ↦ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x)
            A volume := hρ_int.integrableOn.const_mul _
        have h2 : IntegrableOn (fun _ : R3 ↦
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) A volume :=
          integrableOn_const hA_fin
        have hrew : ∫ x in A, ((2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
            (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) =
            (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * (∫ x in A, ρ x) +
            volume.real A * ((1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) := by
          have hassoc : (fun x : R3 ↦ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
              (1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) =
              fun x ↦ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * ρ x +
                ((1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) := by
            ext x; ring
          rw [hassoc, integral_add h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul]
        rw [hrew]
        have hρA_le : ∫ x in A, ρ x ≤ 1 :=
          (setIntegral_le_integral hρ_int (ae_of_all _ hρ_nn)).trans (by linarith)
        have hvol_pow : volume.real A * (volume.real A) ^ (-(2 / 3 : ℝ)) =
            (volume.real A) ^ (1 / 3 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (volume.real A)]
          rw [← Real.rpow_add hA_vol_pos]
          norm_num
        have hc_pow : volume.real A * c ^ (2 / 3 : ℝ) ≤ (volume.real A) ^ (1 / 3 : ℝ) := by
          dsimp only [c]
          rw [Real.div_rpow hδ_pos.le hA_vol_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hA_vol_pos.le]
          have hδ_pow : δ ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ1 (by norm_num)
          calc volume.real A * (δ ^ (2 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)))
              = δ ^ (2 / 3 : ℝ) * (volume.real A * (volume.real A) ^ (-(2 / 3 : ℝ))) := by ring
            _ = δ ^ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) := by rw [hvol_pow]
            _ ≤ 1 * (volume.real A) ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right hδ_pow (Real.rpow_nonneg hA_vol_pos.le _)
            _ = (volume.real A) ^ (1 / 3 : ℝ) := one_mul _
        have hterm1 : (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * (∫ x in A, ρ x) ≤
            (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hρA_le
            (show 0 ≤ (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) by positivity)
          linarith
        have hinner_le : (2 / 3 : ℝ) * (volume.real A) ^ (1 / 3 : ℝ) * (∫ x in A, ρ x) +
            volume.real A * ((1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) + c ^ (2 / 3 : ℝ)) ≤
            2 * (volume.real A) ^ (1 / 3 : ℝ) := by
          have hexp : volume.real A * ((1 / 3 : ℝ) * (volume.real A) ^ (-(2 / 3 : ℝ)) +
              c ^ (2 / 3 : ℝ)) =
              (1 / 3 : ℝ) * (volume.real A * (volume.real A) ^ (-(2 / 3 : ℝ))) +
              volume.real A * c ^ (2 / 3 : ℝ) := by ring
          rw [hexp, hvol_pow]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinner_le (show 0 ≤ (5 / 3 : ℝ) * c by positivity)
        refine hmul.trans_eq ?_
        dsimp only [c]
        have hvol_comb : (volume.real A)⁻¹ * (volume.real A) ^ (1 / 3 : ℝ) =
            (volume.real A) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one (volume.real A), ← Real.rpow_add hA_vol_pos]
          norm_num
        calc (5 / 3 : ℝ) * (δ / volume.real A) * (2 * (volume.real A) ^ (1 / 3 : ℝ))
            = (10 / 3 : ℝ) * δ * ((volume.real A)⁻¹ * (volume.real A) ^ (1 / 3 : ℝ)) := by ring
          _ = (10 / 3 : ℝ) * δ * (volume.real A) ^ (-(2 / 3 : ℝ)) := by rw [hvol_comb]
      have hvol_rpow : (volume.real A) ^ (-(2 / 3 : ℝ)) =
          ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)) / S ^ 2 := by
        rw [hA_vol, Real.mul_rpow (by positivity) (pow_nonneg hS_pos.le 3),
          show (S ^ 3) ^ (-(2 / 3 : ℝ)) = (S ^ 2)⁻¹ by
            rw [← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le,
              show ((3 : ℕ) : ℝ) * (-(2 / 3 : ℝ)) = -(2 : ℝ) by norm_num,
              Real.rpow_neg hS_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast], ← div_eq_mul_inv]
      have hfin_bound : ∫ x in A, ((ρ x + c) ^ (5 / 3 : ℝ) - ρ x ^ (5 / 3 : ℝ)) ≤
          (10 / 3 : ℝ) * δ * (((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)) / S ^ 2) :=
        (hint_le.trans heval_dom).trans_eq (by rw [hvol_rpow])
      have hmul := mul_le_mul_of_nonneg_left hfin_bound
        LiebThirring.thomasFermiKineticConst_pos.le
      refine hmul.trans_eq ?_
      dsimp only [K₀]
      ring
    have hinf_le : LiebThirring.thomasFermiHydrogenEnergy ≤
        LiebThirring.thomasFermiEnergy 1 ρ' := by
      rw [LiebThirring.thomasFermiHydrogenEnergy_def]
      exact csInf_le LiebThirring.bddBelow_thomasFermiHydrogenEnergy ⟨ρ', hρ'_adm, rfl⟩
    have henergy_diff : LiebThirring.thomasFermiEnergy 1 ρ' -
        LiebThirring.thomasFermiEnergy 1 ρ ≤
        K₀ * δ / S ^ 2 - (9 / 28 : ℝ) * δ ^ 2 / S := by
      rw [LiebThirring.thomasFermiEnergy_def, LiebThirring.thomasFermiEnergy_def,
        one_mul, one_mul, hnuc_exp, hcoul_exp]
      have hV_val : (1 / 2 : ℝ) * δ * V = (9 / 28 : ℝ) * δ ^ 2 / S := by
        dsimp only [V]; ring
      linarith [hkin_inc, hcross1, hcross2, hself, hV_val]
    have hopt : K₀ * δ / S ^ 2 - (9 / 28 : ℝ) * δ ^ 2 / S = -(tfMassDeficitConst * δ ^ 3) := by
      rw [tfMassDeficitConst_def]
      dsimp only [S, K₀]
      have hK_ne : LiebThirring.thomasFermiKineticConst * (10 / 3 : ℝ) *
          ((28 / 3 : ℝ) * Real.pi) ^ (-(2 / 3 : ℝ)) ≠ 0 := hK₀_pos.ne'
      field_simp [hK_ne, hδ_pos.ne']
      ring
    linarith

/-- **Uniform exterior tail-mass control**: for every $\rho \in \mathcal{D}_1$ and every $R > 0$,
$$c_{\mathrm{def}} \left(\int_{\|x\| \ge R} \rho(x)\,dx\right)^3
  \le \bigl(\mathcal{E}_1^{\mathrm{TF}}(\rho) - e_{\mathrm{TF}}\bigr) + \frac{1}{R}.$$ -/
theorem thomasFermi_tail_mass_bound {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : LiebThirring.IsThomasFermiDensity 1 ρ) {R : ℝ} (hR : 0 < R) :
    tfMassDeficitConst * (∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ρ x) ^ 3 ≤
      (LiebThirring.thomasFermiEnergy 1 ρ - LiebThirring.thomasFermiHydrogenEnergy) + 1 / R := by
  rcases (LiebThirring.isThomasFermiDensity_iff 1 ρ).mp hρ with
    ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
  let B : Set R3 := ball (0 : R3) R
  let δ : ℝ := ∫ x in Bᶜ, ρ x
  have hδ0 : 0 ≤ δ := setIntegral_nonneg measurableSet_ball.compl fun x _ ↦ hρ_nn x
  have hδ1 : δ ≤ 1 := (setIntegral_le_integral hρ_int (ae_of_all _ hρ_nn)).trans hρ_mass
  let ρR : R3 → ℝ := B.indicator ρ
  have hρR_nn (x : R3) : 0 ≤ ρR x := by
    dsimp only [ρR]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]; exact hρ_nn x
    · rw [indicator_of_notMem hx]
  have hρR_le (x : R3) : ρR x ≤ ρ x := by
    dsimp only [ρR]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; exact hρ_nn x
  have hρR_int : Integrable ρR volume := hρ_int.indicator measurableSet_ball
  have hρR53_int : Integrable (fun x : R3 ↦ ρR x ^ (5 / 3 : ℝ)) volume := by
    have hpt : (fun x : R3 ↦ ρR x ^ (5 / 3 : ℝ)) =
        B.indicator (fun x ↦ ρ x ^ (5 / 3 : ℝ)) := by
      ext x
      dsimp only [ρR]
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx,
          Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
    rw [hpt]
    exact hρ53_int.indicator measurableSet_ball
  have hρR_mass : ∫ x, ρR x ≤ 1 - δ := by
    dsimp only [ρR, δ]
    rw [integral_indicator measurableSet_ball]
    have hsplit := integral_add_compl (s := B) measurableSet_ball hρ_int
    linarith
  have hρR_adm : LiebThirring.IsThomasFermiDensity (1 - δ) ρR :=
    (LiebThirring.isThomasFermiDensity_iff (1 - δ) ρR).mpr
      ⟨hρR_nn, hρR_int, hρR53_int, hρR_mass⟩
  have hdef := thomasFermiEnergy_mass_deficit_lower_bound hδ0 hδ1 hρR_adm
  have hkin_le : ∫ x, ρR x ^ (5 / 3 : ℝ) ≤ ∫ x, ρ x ^ (5 / 3 : ℝ) :=
    integral_mono hρR53_int hρ53_int fun x ↦
      Real.rpow_le_rpow (hρR_nn x) (hρR_le x) (by norm_num)
  have hcoul_le : ∫ x, ∫ y, ρR x * ρR y / ‖x - y‖ ≤ ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ :=
    directCoulomb_mono hρR_adm hρ hρR_le
  have hnuc_diff : (∫ x, ρ x / ‖x‖) - ∫ x, ρR x / ‖x‖ ≤ 1 / R := by
    have hsplit := integral_add_compl (s := B) measurableSet_ball hρ.integrable_div_norm
    have hρR_div : ∫ x, ρR x / ‖x‖ = ∫ x in B, ρ x / ‖x‖ := by
      have hpt : (fun x : R3 ↦ ρR x / ‖x‖) = B.indicator (fun x ↦ ρ x / ‖x‖) := by
        ext x
        dsimp only [ρR]
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hx]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_div]
      rw [hpt, integral_indicator measurableSet_ball]
    rw [hρR_div, show (∫ x, ρ x / ‖x‖) - ∫ x in B, ρ x / ‖x‖ =
      ∫ x in Bᶜ, ρ x / ‖x‖ by linarith]
    have hbound : ∫ x in Bᶜ, ρ x / ‖x‖ ≤ ∫ x in Bᶜ, (1 / R) * ρ x := by
      refine setIntegral_mono_on hρ.integrable_div_norm.integrableOn
        (hρ_int.integrableOn.const_mul (1 / R)) measurableSet_ball.compl fun x hx ↦ ?_
      have hRx : R ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx)
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (hρ_nn x) hR hRx
    rw [integral_const_mul] at hbound
    calc ∫ x in Bᶜ, ρ x / ‖x‖ ≤ (1 / R) * δ := hbound
      _ ≤ (1 / R) * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = 1 / R := mul_one _
  have hE_le : LiebThirring.thomasFermiEnergy 1 ρR ≤
      LiebThirring.thomasFermiEnergy 1 ρ + 1 / R := by
    rw [LiebThirring.thomasFermiEnergy_def, LiebThirring.thomasFermiEnergy_def, one_mul, one_mul]
    have hkin_mul := mul_le_mul_of_nonneg_left hkin_le LiebThirring.thomasFermiKineticConst_pos.le
    linarith
  linarith

end PaperLib.Variational
