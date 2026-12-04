module

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Binomial

/-!
# Prabhakar Fractional Integral and Derivative Operators, Semigroup Law, and Laplace Transforms

Left-sided real Banach-space valued and complex Prabhakar fractional integral and derivative
operators $\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma$, $\mathbf{D}_{\rho, \mu, \omega, a+}^\gamma$
on $(a, x)$ built on `Real.prabhakarKernel`, `Complex.prabhakarKernel`, and
`riemannLiouvilleIntegral`: algebraic APIs, continuity and `IntervalIntegrable` preservation,
kernel action and semigroup law, complex/real unilateral Laplace transforms, and a witness.

## Main declarations

- `MeasureTheory.prabhakarIntegral`, `MeasureTheory.prabhakarDeriv`,
  `MeasureTheory.complexPrabhakarIntegral`, `MeasureTheory.complexPrabhakarDeriv`,
  `Complex.ofReal_prabhakarIntegral`: real Banach-space valued and complex left-sided Prabhakar
  fractional integral and derivative operators and their coercion bridge.
- `MeasureTheory.integrableOn_prabhakarKernel_smul`,
  `MeasureTheory.integrableOn_prabhakarKernel_smul_of_continuousOn`,
  `MeasureTheory.continuousOn_prabhakarIntegral`,
  `MeasureTheory.continuousOn_prabhakarIntegral_Ioo`,
  `MeasureTheory.intervalIntegrable_prabhakarIntegral_of_intervalIntegrable`: integrability and
  continuity preservation on compact and open intervals.
- `MeasureTheory.prabhakarIntegral_prabhakarKernel_sub`,
  `MeasureTheory.prabhakarIntegral_prabhakarIntegral`,
  `MeasureTheory.prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable`,
  `MeasureTheory.prabhakarIntegral_prabhakarIntegral_neg_gamma`,
  `MeasureTheory.prabhakarIntegral_prabhakarIntegral_neg_gamma_of_intervalIntegrable`:
  kernel action and Prabhakar fractional semigroup law.
- `MeasureTheory.integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero`,
  `PaleyWiener.oneSidedLaplace_complexPrabhakarIntegral`,
  `PaleyWiener.oneSidedLaplace_complexPrabhakarIntegral_of_pos_real`,
  `LaplaceTransform.realLaplaceTransform_prabhakarIntegral`,
  `PaleyWiener.oneSidedLaplace_complexPrabhakarDeriv_of_re_mem_Ioo`,
  `PaleyWiener.oneSidedLaplace_complexPrabhakarDeriv_of_tendsto_zero`: unilateral complex and
  real Laplace transforms of Prabhakar integrals and derivatives.
- `MeasureTheory.prabhakarIntegral_one_two_one_one_const_one`: non-vacuity evaluation witness.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

/-! ### Definitions and Basic Algebraic API -/

namespace MeasureTheory

private lemma nat_floor_add_one_eq_of_mem_Ioo {r : ℝ} {m : ℕ}
    (hr : 0 < r) (hm_lo : (m : ℝ) - 1 < r) (hm_hi : r < m) : Nat.floor r + 1 = m := by
  have hm : 1 ≤ m := by by_contra h; rw [show m = 0 by omega, Nat.cast_zero] at hm_hi; linarith
  have hfl : Nat.floor r = m - 1 := (Nat.floor_eq_iff hr.le).mpr
    ⟨by rw [Nat.cast_sub hm, Nat.cast_one]; exact hm_lo.le,
     by rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]; exact hm_hi⟩
  omega

private lemma ae_eq_Ioo_union_Ioo {a c x : ℝ} (hac : a < c) (hcx : c < x) :
    (Ioo a x : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c x := by
  refine (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hcx.le)
    (Ioo_subset_Ioo_left hac.le)), measure_empty], measure_mono_null (fun u ⟨hu, hnot⟩ ↦ ?_)
    (measure_singleton c)⟩).symm
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact hnot.1.elim (not_lt_of_ge · hu.1) (not_lt_of_ge · h)
  · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hu.2)

private lemma integral_Ioo_indicator_lt_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b x : ℝ} (hx : x ∈ Ioo a b) (G : ℝ × ℝ → F) :
    (∫ u in Ioo a b, ({p : ℝ × ℝ | p.2 < p.1}.indicator G) (x, u)) = ∫ u in Ioo a x, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
    ← integral_indicator (s := Ioo a x) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by by_cases h : u < x <;> simp [h, hu.1]

private lemma integral_Ioo_indicator_lt_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b u : ℝ} (hu : u ∈ Ioo a b) (G : ℝ × ℝ → F) :
    (∫ x in Ioo a b, ({p : ℝ × ℝ | p.2 < p.1}.indicator G) (x, u)) = ∫ x in Ioo u b, G (x, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    ← integral_indicator (s := Ioo u b) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by by_cases h : u < x <;> simp [h, hx.2]

private lemma integrable_Ioo_indicator_lt {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    {G : ℝ × ℝ → F} {bound : ℝ → ℝ}
    (hG : AEStronglyMeasurable ({p : ℝ × ℝ | p.2 < p.1}.indicator G)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (hslice : ∀ u ∈ Ioo a b, IntegrableOn (fun x ↦ G (x, u)) (Ioo u b))
    (hbound_int : IntegrableOn bound (Ioo a b))
    (hbound_le : ∀ u ∈ Ioo a b, (∫ x in Ioo u b, ‖G (x, u)‖) ≤ bound u) :
    Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator G)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  rw [integrable_prod_iff' hG]
  refine ⟨?_, hbound_int.mono' hG.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
      exact hslice u hu)).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        by_cases h : u < x <;> simp [h, hx.2])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ x in Ioo a b, ‖({p : ℝ × ℝ | p.2 < p.1}.indicator G) (x, u)‖) =
        ∫ x in Ioo u b, ‖G (x, u)‖ by simpa only [norm_indicator_eq_indicator_norm] using
          integral_Ioo_indicator_lt_left hu (fun p ↦ ‖G p‖)]
    exact hbound_le u hu

section RealOperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided real Prabhakar fractional integral
$\int_{(a, x)} e_{\rho, \mu}^\gamma(\omega; x - u)\,f(u)\,\mathrm{d}u$. -/
noncomputable def prabhakarIntegral (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ u in Ioo a x, Real.prabhakarKernel ρ μ ω γ (x - u) • f u

/-- Definitional unfolding of `MeasureTheory.prabhakarIntegral`. -/
lemma prabhakarIntegral_def (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarIntegral ρ μ ω γ a f x =
      ∫ u in Ioo a x, Real.prabhakarKernel ρ μ ω γ (x - u) • f u := rfl

/-- When $a \le x$, `prabhakarIntegral` equals the interval integral over $[a, x]$. -/
theorem prabhakarIntegral_eq_intervalIntegral {ρ μ ω γ a x : ℝ} (hax : a ≤ x) (f : ℝ → E) :
    prabhakarIntegral ρ μ ω γ a f x =
      ∫ u in a..x, Real.prabhakarKernel ρ μ ω γ (x - u) • f u := by
  rw [prabhakarIntegral_def, intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo]

/-- Whenever $x \le a$, `prabhakarIntegral ρ μ ω γ a f x = 0`. -/
@[grind =] theorem prabhakarIntegral_of_le {ρ μ ω γ a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    prabhakarIntegral ρ μ ω γ a f x = 0 := by
  rw [prabhakarIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At $x = a$, `prabhakarIntegral ρ μ ω γ a f a = 0`. -/
@[simp, grind =] theorem prabhakarIntegral_same (ρ μ ω γ a : ℝ) (f : ℝ → E) :
    prabhakarIntegral ρ μ ω γ a f a = 0 := prabhakarIntegral_of_le le_rfl f

/-- `prabhakarIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem prabhakarIntegral_zero (ρ μ ω γ a x : ℝ) :
    prabhakarIntegral ρ μ ω γ a (0 : ℝ → E) x = 0 := by simp [prabhakarIntegral_def]

/-- `prabhakarIntegral` commutes with negation. -/
@[simp, grind =] theorem prabhakarIntegral_neg (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarIntegral ρ μ ω γ a (-f) x = -prabhakarIntegral ρ μ ω γ a f x := by
  simp [prabhakarIntegral_def, integral_neg]

/-- `prabhakarIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem prabhakarIntegral_const_smul (ρ μ ω γ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarIntegral ρ μ ω γ a (c • f) x = c • prabhakarIntegral ρ μ ω γ a f x := by
  rw [prabhakarIntegral_def, prabhakarIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_comm _ c _

/-- `prabhakarIntegral ρ μ ω γ a f x` depends only on `f` on `Set.Ioo a x`. -/
theorem prabhakarIntegral_congr {ρ μ ω γ a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    prabhakarIntegral ρ μ ω γ a f x = prabhakarIntegral ρ μ ω γ a g x :=
  setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ by rw [h hu]

/-- Additivity of `prabhakarIntegral`. -/
theorem prabhakarIntegral_add {ρ μ ω γ a x : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • f u) (Ioo a x))
    (hg : IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • g u) (Ioo a x)) :
    prabhakarIntegral ρ μ ω γ a (f + g) x =
      prabhakarIntegral ρ μ ω γ a f x + prabhakarIntegral ρ μ ω γ a g x := by
  simp only [prabhakarIntegral_def, Pi.add_apply, smul_add]; exact integral_add hf hg

/-- Subtractivity of `prabhakarIntegral`. -/
theorem prabhakarIntegral_sub {ρ μ ω γ a x : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • f u) (Ioo a x))
    (hg : IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • g u) (Ioo a x)) :
    prabhakarIntegral ρ μ ω γ a (f - g) x =
      prabhakarIntegral ρ μ ω γ a f x - prabhakarIntegral ρ μ ω γ a g x := by
  simp only [prabhakarIntegral_def, Pi.sub_apply, smul_sub]; exact integral_sub hf hg

/-- At $\gamma = 0$, `prabhakarIntegral` equals `riemannLiouvilleIntegral`. -/
@[simp, grind =] theorem prabhakarIntegral_zero_gamma (ρ μ ω a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarIntegral ρ μ ω 0 a f x = riemannLiouvilleIntegral μ a f x := by
  simp only [prabhakarIntegral_def, Real.prabhakarKernel_zero_gamma, riemannLiouvilleIntegral_def]

/-- At $\omega = 0$, `prabhakarIntegral` equals `riemannLiouvilleIntegral`. -/
@[simp, grind =] theorem prabhakarIntegral_zero_omega (ρ μ γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarIntegral ρ μ 0 γ a f x = riemannLiouvilleIntegral μ a f x := by
  simp only [prabhakarIntegral_def, Real.prabhakarKernel_zero_omega, riemannLiouvilleIntegral_def]

/-- Left-sided real Prabhakar fractional derivative of order $\mu$, $m = \lfloor \mu \rfloor_+ + 1$.
-/
noncomputable def prabhakarDeriv (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv (Nat.floor μ + 1) (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) x

/-- Definitional unfolding of `MeasureTheory.prabhakarDeriv`. -/
lemma prabhakarDeriv_def (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarDeriv ρ μ ω γ a f x = iteratedDeriv (Nat.floor μ + 1)
      (prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f) x := rfl

/-- For $\mu \in (m - 1, m)$ ($\mu > 0$), `prabhakarDeriv` is the $m$-th derivative of
$\mathbf{E}_{\rho, m - \mu, \omega, a+}^{-\gamma} f$. -/
theorem prabhakarDeriv_eq_iteratedDeriv_of_mem_Ioo {ρ μ ω γ : ℝ} {m : ℕ}
    (hμ : 0 < μ) (hm_lo : (m : ℝ) - 1 < μ) (hm_hi : μ < m) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarDeriv ρ μ ω γ a f x =
      iteratedDeriv m (prabhakarIntegral ρ ((m : ℝ) - μ) ω (-γ) a f) x := by
  rw [prabhakarDeriv_def, nat_floor_add_one_eq_of_mem_Ioo hμ hm_lo hm_hi]

/-- At $\gamma = 0$, `prabhakarDeriv` reduces to the iterated derivative of
`riemannLiouvilleIntegral`. -/
theorem prabhakarDeriv_zero_gamma (ρ μ ω a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarDeriv ρ μ ω 0 a f x = iteratedDeriv (Nat.floor μ + 1)
      (riemannLiouvilleIntegral ((Nat.floor μ + 1 : ℕ) - μ) a f) x := by
  rw [prabhakarDeriv_def, neg_zero]; congr 1; ext y; exact prabhakarIntegral_zero_gamma ρ _ ω a f y

/-- `prabhakarDeriv` commutes with real scalar multiplication. -/
theorem prabhakarDeriv_const_smul (ρ μ ω γ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarDeriv ρ μ ω γ a (c • f) x = c • prabhakarDeriv ρ μ ω γ a f x := by
  rw [prabhakarDeriv_def, prabhakarDeriv_def,
    show prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a (c • f) =
      c • prabhakarIntegral ρ ((Nat.floor μ + 1 : ℕ) - μ) ω (-γ) a f from
        funext fun y ↦ prabhakarIntegral_const_smul _ _ _ _ _ c f y,
    iteratedDeriv_const_smul_field]

/-- `prabhakarDeriv` maps `0` to `0`. -/
@[simp, grind =] theorem prabhakarDeriv_zero_fun (ρ μ ω γ a x : ℝ) :
    prabhakarDeriv ρ μ ω γ a (0 : ℝ → E) x = 0 := by
  simpa using prabhakarDeriv_const_smul ρ μ ω γ a (0 : ℝ) (0 : ℝ → E) x

/-- `prabhakarDeriv` commutes with negation. -/
theorem prabhakarDeriv_neg (ρ μ ω γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    prabhakarDeriv ρ μ ω γ a (-f) x = -prabhakarDeriv ρ μ ω γ a f x := by
  simpa using prabhakarDeriv_const_smul ρ μ ω γ a (-1 : ℝ) f x

end RealOperatorAPI

/-- Left-sided complex Prabhakar fractional integral
$\int_{(a, x)} e_{\rho, \mu}^\gamma(\omega; x - u)\,f(u)\,\mathrm{d}u$. -/
noncomputable def complexPrabhakarIntegral (ρ μ ω γ : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioo a x, Complex.prabhakarKernel ρ μ ω γ (x - u) * f u

/-- Definitional unfolding of `MeasureTheory.complexPrabhakarIntegral`. -/
lemma complexPrabhakarIntegral_def (ρ μ ω γ : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    complexPrabhakarIntegral ρ μ ω γ a f x =
      ∫ u in Ioo a x, Complex.prabhakarKernel ρ μ ω γ (x - u) * f u := rfl

/-- When $a \le x$, `complexPrabhakarIntegral` equals the interval integral over $[a, x]$. -/
theorem complexPrabhakarIntegral_eq_intervalIntegral {ρ μ ω γ : ℂ} {a x : ℝ} (hax : a ≤ x)
    (f : ℝ → ℂ) : complexPrabhakarIntegral ρ μ ω γ a f x =
      ∫ u in a..x, Complex.prabhakarKernel ρ μ ω γ (x - u) * f u := by
  rw [complexPrabhakarIntegral_def, intervalIntegral.integral_of_le hax,
    integral_Ioc_eq_integral_Ioo]

/-- Whenever $x \le a$, `complexPrabhakarIntegral ρ μ ω γ a f x = 0`. -/
@[grind =] theorem complexPrabhakarIntegral_of_le {ρ μ ω γ : ℂ} {a x : ℝ} (h : x ≤ a)
    (f : ℝ → ℂ) : complexPrabhakarIntegral ρ μ ω γ a f x = 0 := by
  rw [complexPrabhakarIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At $x = a$, `complexPrabhakarIntegral ρ μ ω γ a f a = 0`. -/
@[simp, grind =] theorem complexPrabhakarIntegral_same (ρ μ ω γ : ℂ) (a : ℝ) (f : ℝ → ℂ) :
    complexPrabhakarIntegral ρ μ ω γ a f a = 0 := complexPrabhakarIntegral_of_le le_rfl f

/-- `complexPrabhakarIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem complexPrabhakarIntegral_zero (ρ μ ω γ : ℂ) (a x : ℝ) :
    complexPrabhakarIntegral ρ μ ω γ a 0 x = 0 := by simp [complexPrabhakarIntegral_def]

/-- At $\gamma = 0$, `complexPrabhakarIntegral` is the complex Riemann–Liouville integral. -/
theorem complexPrabhakarIntegral_zero_gamma (ρ μ ω : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    complexPrabhakarIntegral ρ μ ω 0 a f x =
      (Complex.Gamma μ)⁻¹ * ∫ u in Ioo a x, ((x - u : ℝ) : ℂ) ^ (μ - 1) * f u := by
  rw [complexPrabhakarIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    rw [Complex.prabhakarKernel_zero_gamma, div_eq_mul_inv]; ring

/-- Left-sided complex Prabhakar fractional derivative of order $\mu$,
$m = \lfloor \mathrm{Re}(\mu) \rfloor_+ + 1$. -/
noncomputable def complexPrabhakarDeriv (ρ μ ω γ : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDeriv (Nat.floor μ.re + 1)
    (complexPrabhakarIntegral ρ ((Nat.floor μ.re + 1 : ℕ) - μ) ω (-γ) a f) x

/-- Definitional unfolding of `MeasureTheory.complexPrabhakarDeriv`. -/
lemma complexPrabhakarDeriv_def (ρ μ ω γ : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    complexPrabhakarDeriv ρ μ ω γ a f x = iteratedDeriv (Nat.floor μ.re + 1)
      (complexPrabhakarIntegral ρ ((Nat.floor μ.re + 1 : ℕ) - μ) ω (-γ) a f) x := rfl

/-- For $\mathrm{Re}(\mu) \in (m - 1, m)$ ($\mathrm{Re}(\mu) > 0$), `complexPrabhakarDeriv` is the
$m$-th derivative of $\mathbf{E}_{\rho, m - \mu, \omega, a+}^{-\gamma} f$. -/
theorem complexPrabhakarDeriv_eq_iteratedDeriv_of_re_mem_Ioo {ρ μ ω γ : ℂ} {m : ℕ}
    (hμ : 0 < μ.re) (hm_lo : (m : ℝ) - 1 < μ.re) (hm_hi : μ.re < m) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    complexPrabhakarDeriv ρ μ ω γ a f x =
      iteratedDeriv m (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) a f) x := by
  rw [complexPrabhakarDeriv_def, nat_floor_add_one_eq_of_mem_Ioo hμ hm_lo hm_hi]

/-- At $\gamma = 0$ with $0 < \mathrm{Re}(\mu) \in (m - 1, m)$, `complexPrabhakarDeriv` reduces
to the $m$-th derivative of the complex Riemann–Liouville integral of order $m - \mu$. -/
theorem complexPrabhakarDeriv_zero_gamma_eq_of_re_mem_Ioo {ρ μ ω : ℂ} {m : ℕ}
    (hμ : 0 < μ.re) (hm_lo : (m : ℝ) - 1 < μ.re) (hm_hi : μ.re < m) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    complexPrabhakarDeriv ρ μ ω 0 a f x = iteratedDeriv m (fun y ↦ (Complex.Gamma ((m : ℂ) - μ))⁻¹
      * ∫ u in Ioo a y, ((y - u : ℝ) : ℂ) ^ ((m : ℂ) - μ - 1) * f u) x := by
  rw [complexPrabhakarDeriv_eq_iteratedDeriv_of_re_mem_Ioo hμ hm_lo hm_hi]
  congr 1; ext y; rw [neg_zero, complexPrabhakarIntegral_zero_gamma]

end MeasureTheory

/-- Coercion bridge between `prabhakarIntegral` and `complexPrabhakarIntegral`. -/
theorem Complex.ofReal_prabhakarIntegral (ρ μ ω γ a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((MeasureTheory.prabhakarIntegral ρ μ ω γ a f x : ℝ) : ℂ) =
      MeasureTheory.complexPrabhakarIntegral ρ μ ω γ a (fun u ↦ (f u : ℂ)) x := by
  rw [MeasureTheory.prabhakarIntegral_def, MeasureTheory.complexPrabhakarIntegral_def,
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_prabhakarKernel (sub_pos.mpr hu.2).le]

/-! ### Integrability, Continuity, Kernel Action, and Semigroup Law -/

namespace MeasureTheory

section ContinuityAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_prabhakar_rpow {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) :
    Continuous fun t : ℝ ↦ Real.prabhakar ρ μ γ (ω * t ^ ρ) :=
  (Real.contDiff_prabhakar hρ μ γ).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hρ.le))

private lemma measurable_real_prabhakarKernel {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) :
    Measurable (Real.prabhakarKernel ρ μ ω γ) :=
  (measurable_id.pow_const (μ - 1)).mul (continuous_prabhakar_rpow hρ μ ω γ).measurable

private lemma exists_bound_prabhakarKernel {ρ : ℝ} (hρ : 0 < ρ) (μ ω γ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) L, |Real.prabhakarKernel ρ μ ω γ t| ≤ C * t ^ (μ - 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_prabhakar_rpow hρ μ ω γ).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, hL⟩), fun t ht ↦ ?_⟩
  rw [Real.prabhakarKernel_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1 _), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC t ht)
    (Real.rpow_nonneg ht.1 _)

private lemma integrableOn_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (x - u) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) (r := α - 1)
      (by linarith)).comp_sub_left x).symm)

private lemma integrableOn_rpow_sub_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (u - a) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) (r := α - 1)
      (by linarith)).comp_sub_right a))

private lemma integrableOn_smul_of_continuousOn_Icc {a c : ℝ} {k : ℝ → ℝ} {f : ℝ → E}
    (hk : ContinuousOn k (Icc a c)) (hf : IntegrableOn f (Ioo a c)) :
    IntegrableOn (fun u ↦ k u • f u) (Ioo a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine (hf.norm.const_mul C).mono'
    (((hk.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul hf.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC u (Ioo_subset_Icc_self hu)) (norm_nonneg _)

/-- For $\rho > 0$, $\mu \ge 1$, $a \le x$, $u \mapsto e_{\rho, \mu}^\gamma(\omega; x - u) \cdot
f(u)$ is integrable on $(a, x)$ for `IntervalIntegrable` $f$ on $[a, x]$. -/
theorem integrableOn_prabhakarKernel_smul {ρ μ ω γ a x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 1 ≤ μ) (hax : a ≤ x) (hf : IntervalIntegrable f volume a x) :
    IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • f u) (Ioo a x) :=
  integrableOn_smul_of_continuousOn_Icc
    ((Real.continuousOn_prabhakarKernel_Ici hρ hμ ω γ).comp
      (continuousOn_const.sub continuousOn_id) fun _ hu ↦ sub_nonneg.mpr hu.2)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp hf)

/-- For $\rho, \mu > 0$, $u \mapsto e_{\rho, \mu}^\gamma(\omega; x - u) \cdot f(u)$ is
integrable on $(a, x)$ whenever $f$ is continuous on $[a, x]$. -/
theorem integrableOn_prabhakarKernel_smul_of_continuousOn {ρ μ ω γ a x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hf : ContinuousOn f (Icc a x)) :
    IntegrableOn (fun u ↦ Real.prabhakarKernel ρ μ ω γ (x - u) • f u) (Ioo a x) := by
  refine (integrableOn_smul_of_continuousOn_Icc
    (k := fun u ↦ Real.Gamma μ * Real.prabhakar ρ μ γ (ω * (x - u) ^ ρ))
    ((continuous_const.mul ((continuous_prabhakar_rpow hρ μ ω γ).comp
      (continuous_const.sub continuous_id))).continuousOn)
    (hf.riemannLiouvilleIntegrable hμ)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  dsimp only; rw [smul_smul, Real.prabhakarKernel_def]; congr 1
  field_simp [(Real.Gamma_pos_of_pos hμ).ne']

/-- For $\rho, \mu > 0$, $a \le b$, and $f$ continuous on $[a, b]$,
$\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f$ is continuous on $[a, b]$. -/
theorem continuousOn_prabhakarIntegral {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (prabhakarIntegral ρ μ ω γ a f) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [continuousOn_singleton]
  let k := Real.prabhakarKernel ρ μ ω γ; let fext : ℝ → E := fun t ↦ f (max a (min b t))
  have hfext : Continuous fext := hf.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_prabhakarKernel hρ μ ω γ (sub_pos.mpr hlt).le
  let F : ℝ → ℝ → E := fun x u ↦ (Ioo 0 (x - a)).indicator (fun u ↦ k u • fext (x - u)) u
  have hcont : Continuous fun x ↦ ∫ u in Ioo 0 (b - a), F x u :=
    continuous_iff_continuousAt.mpr fun x₀ ↦ continuousAt_of_dominated
      (Eventually.of_forall fun _ ↦
        (((measurable_real_prabhakarKernel hρ μ ω γ).aestronglyMeasurable).smul
          (hfext.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).indicator
          measurableSet_Ioo)
      (Eventually.of_forall fun x ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hux : u ∈ Ioo 0 (x - a)
        · simp only [F, indicator_of_mem hux, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hC u (Ioo_subset_Icc_self hu))
            (hM _ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩) (norm_nonneg _)
            (mul_nonneg hC_nn (Real.rpow_nonneg hu.1.le _))).trans_eq (by ring)
        · simp only [F, indicator_of_notMem hux, norm_zero]
          exact mul_nonneg (mul_nonneg hC_nn ((norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩)))
            (Real.rpow_nonneg hu.1.le _))
      (((integrableOn_rpow_sub_Ioo (a := 0) hμ (sub_pos.mpr hlt).le).congr_fun
        (g := fun u ↦ u ^ (μ - 1)) (fun _ _ ↦ by simp) measurableSet_Ioo).const_mul (C * M))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (show ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x₀ - a by rw [ae_iff]; simp)]
          with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · refine ((continuousAt_const (y := k u)).smul (hfext.continuousAt.comp
            (f := fun x ↦ x - u) (continuousAt_id.sub continuousAt_const))).congr ?_
          filter_upwards [Ioi_mem_nhds (by linarith : u + a < x₀)] with x hx
          exact (indicator_of_mem (s := Ioo 0 (x - a)) ⟨hu.1, by linarith [mem_Ioi.mp hx]⟩
            (fun v ↦ k v • fext (x - v))).symm
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds (by linarith : x₀ < u + a)] with x hx
          exact (indicator_of_notMem (fun h : u ∈ Ioo 0 (x - a) ↦ by
            linarith [h.2, mem_Iio.mp hx]) _).symm)
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (sub_le_sub_right hx.2 a))]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  rw [prabhakarIntegral_def, setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      change k (x - t) • f t = k (x - t) • fext (x - (x - t))
      rw [sub_sub_cancel]; simp [fext, min_eq_right (ht.2.le.trans hx.2), max_eq_right ht.1.le],
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_pos.mpr hax).le,
    ← intervalIntegral.integral_of_le hax.le, ← sub_self x,
    ← intervalIntegral.integral_comp_sub_left (fun u ↦ k u • fext (x - u)) x]

/-- For $\rho, \mu > 0$, $f$ continuous on $(a, b)$ and `IntervalIntegrable` on $[a, b]$,
$\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma f$ is continuous on $(a, b)$. -/
theorem continuousOn_prabhakarIntegral_Ioo {ρ μ ω γ a b : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : IntervalIntegrable f volume a b) :
    ContinuousOn (prabhakarIntegral ρ μ ω γ a f) (Ioo a b) := fun x₀ hx₀ ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  let k := Real.prabhakarKernel ρ μ ω γ
  let c := (a + x₀) / 2; let d := (x₀ + b) / 2; let δ := (x₀ - c) / 2
  have hac : a < c := by dsimp [c]; linarith [hx₀.1]
  have hcx₀ : c < x₀ := by dsimp [c]; linarith [hx₀.1]
  have hx₀d : x₀ < d := by dsimp [d]; linarith [hx₀.2]
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcd : Icc c d ⊆ Ioo a b := fun _ hu ↦
    ⟨by linarith [hu.1], by dsimp [d] at hu; linarith [hu.2, hx₀.2]⟩
  have hf_ac : IntegrableOn f (Ioo a c) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₀.1.trans hx₀.2).le).mp hf_int).mono_set
      (Ioo_subset_Ioo_right (hcx₀.trans hx₀.2).le)
  have hk_Ioi := Real.continuousOn_prabhakarKernel_Ioi hρ μ ω γ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hk_Ioi.mono fun _ ht ↦ lt_of_lt_of_le hδ ht.1 : ContinuousOn k (Icc δ (d - a)))
  have hnhds : Ioo (c + δ) d ∈ 𝓝 x₀ := Ioo_mem_nhds (by dsimp [δ]; linarith) hx₀d
  have htail : ContinuousAt (fun x ↦ ∫ u in Ioo a c, k (x - u) • f u) x₀ :=
    continuousAt_of_dominated (bound := fun u ↦ K * ‖f u‖)
      (by filter_upwards [hnhds] with x hx
          exact ((hk_Ioi.comp (continuousOn_const.sub continuousOn_id)
            fun u hu ↦ show 0 < x - u by linarith [hu.2, hx.1, hδ]).aestronglyMeasurable
            measurableSet_Ioo).smul hf_ac.1)
      (by filter_upwards [hnhds] with x hx
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right
            (hK (x - u) ⟨by linarith [hu.2, hx.1], by linarith [hu.1, hx.2]⟩) (norm_nonneg _))
      (hf_ac.norm.const_mul K)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact ((hk_Ioi.continuousAt (Ioi_mem_nhds (by linarith [hu.2, hcx₀] : 0 < x₀ - u))).comp
            (f := fun x ↦ x - u) (continuousAt_id.sub continuousAt_const)).smul continuousAt_const)
  refine (htail.add ((continuousOn_prabhakarIntegral (ω := ω) (γ := γ) hρ hμ (hcx₀.trans hx₀d).le
    (hf_cont.mono hcd)).continuousAt (Icc_mem_nhds hcx₀ hx₀d))).congr ?_
  filter_upwards [Ioo_mem_nhds hcx₀ hx₀d] with x hx
  simp only [Pi.add_apply, prabhakarIntegral_def]
  rw [setIntegral_congr_set (ae_eq_Ioo_union_Ioo hac hx.1),
    setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false) measurableSet_Ioo
      (integrableOn_smul_of_continuousOn_Icc (k := fun u ↦ k (x - u))
        (hk_Ioi.comp (continuousOn_const.sub continuousOn_id)
          fun u hu ↦ show 0 < x - u by linarith [hu.2, hx.1]) hf_ac)
      (integrableOn_prabhakarKernel_smul_of_continuousOn hρ hμ
        (hf_cont.mono ((Icc_subset_Icc_right hx.2.le).trans hcd)))]

/-- For $\rho, \mu > 0$ and $a \le b$, `prabhakarIntegral` preserves `IntervalIntegrable` on
$[a, b]$. -/
theorem intervalIntegrable_prabhakarIntegral_of_intervalIntegrable
    {ρ μ ω γ a b : ℝ} {f : ℝ → E} (hρ : 0 < ρ) (hμ : 0 < μ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (prabhakarIntegral ρ μ ω γ a f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hf_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf
  obtain ⟨C, _, hC⟩ := exists_bound_prabhakarKernel hρ μ ω γ (sub_nonneg.mpr hab)
  let G : ℝ × ℝ → E := fun p ↦ Real.prabhakarKernel ρ μ ω γ (p.1 - p.2) • f p.2
  have hpt : ∀ u ∈ Ioo a b, ∀ x ∈ Ioo u b, ‖G (x, u)‖ ≤ (C * ‖f u‖) * (x - u) ^ (μ - 1) :=
    fun u hu x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right
        (hC (x - u) ⟨(sub_pos.mpr hx.1).le, by linarith [hu.1, hx.2]⟩) (norm_nonneg _)).trans_eq
        (by ring)
  have hslice : ∀ u ∈ Ioo a b, IntegrableOn (fun x ↦ G (x, u)) (Ioo u b) := fun u hu ↦
    ((integrableOn_rpow_sub_Ioo hμ hu.2.le).const_mul (C * ‖f u‖)).mono'
      (((measurable_real_prabhakarKernel hρ μ ω γ).comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable.smul
        (aestronglyMeasurable_const (b := f u)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hpt u hu x hx)
  exact (integrable_Ioo_indicator_lt (a := a) (b := b) (G := G)
    ((((measurable_real_prabhakarKernel hρ μ ω γ).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.smul hf_int.1.comp_snd).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet)
    hslice (hf_int.norm.const_mul (C * (b - a) ^ μ / μ)) fun u hu ↦ by
      refine (setIntegral_mono_on (hslice u hu).norm
        ((integrableOn_rpow_sub_Ioo hμ hu.2.le).const_mul (C * ‖f u‖))
        measurableSet_Ioo (hpt u hu)).trans ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        hu.2.le, intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (μ - 1)) u, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hμ.ne', sub_zero]
      have : (b - u) ^ μ ≤ (b - a) ^ μ :=
        Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) hμ.le
      calc C * ‖f u‖ * ((b - u) ^ μ / μ) ≤ C * ‖f u‖ * ((b - a) ^ μ / μ) := by gcongr
        _ = C * (b - a) ^ μ / μ * ‖f u‖ := by ring).integral_prod_left.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [G, prabhakarIntegral_def] using integral_Ioo_indicator_lt_right hx G)

end ContinuityAndIntegrability

section SemigroupLaw

private lemma ascPochhammer_nonneg_local {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval γ
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_eval]; exact mul_nonneg (ascPochhammer_nonneg_local hγ n) (by positivity)

private lemma multichoose_real_eq (γ : ℝ) (n : ℕ) :
    Ring.multichoose γ n = (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [← h]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma abs_multichoose_real_le (γ : ℝ) (n : ℕ) :
    |Ring.multichoose γ n| ≤ Ring.multichoose |γ| n := by
  rw [multichoose_real_eq, multichoose_real_eq, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    exact mul_le_mul ih (by simpa [Nat.abs_cast] using abs_add_le γ (n : ℝ)) (abs_nonneg _)
      (ascPochhammer_nonneg_local (abs_nonneg γ) n)

private lemma multichoose_real_add (γ σ : ℝ) (k : ℕ) :
    Ring.multichoose (γ + σ) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose γ ij.1 * Ring.multichoose σ ij.2 := by
  have h1 := Ring.add_choose_eq (r := -γ) (s := -σ) k (Commute.all _ _)
  rw [show -γ + -σ = -(γ + σ) by ring, Ring.choose_neg',
    show ∑ ij ∈ Finset.antidiagonal k, Ring.choose (-γ) ij.1 * Ring.choose (-σ) ij.2 =
      Int.negOnePow k •
        ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose γ ij.1 * Ring.multichoose σ ij.2 by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun ij hij ↦ by
        rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, ← Int.negOnePow_add,
          ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]] at h1
  simpa only [smul_smul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, one_smul] using
    congrArg (fun z : ℝ ↦ Int.negOnePow k • z) h1

private lemma rpow_mul_rpow_pow_local {t ρ α : ℝ} (ht : 0 < t) (n : ℕ) :
    t ^ (α - 1) * (t ^ ρ) ^ n = t ^ (ρ * n + α - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1; ring

private lemma integral_sub_rpow_mul_rpow_sub_Ioo {α β a x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    (∫ u in Ioo a x, (x - u) ^ (α - 1) * (u - a) ^ (β - 1)) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (x - a) ^ (α + β - 1) := by
  have h := riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < β - 1) hax
  rw [riemannLiouvilleIntegral_def,
    show (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • (t - a) ^ (β - 1)) =
      (Real.Gamma α)⁻¹ * ∫ t in Ioo a x, (x - t) ^ (α - 1) * (t - a) ^ (β - 1) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [smul_eq_mul]; ring,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
    show α + (β - 1) = α + β - 1 by ring] at h
  have h' := congrArg (Real.Gamma α * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hα).ne', one_mul] at h'; rw [h']; ring

private lemma integrableOn_sub_rpow_mul_rpow_sub_Ioo {α β a x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    IntegrableOn (fun u : ℝ ↦ (x - u) ^ (α - 1) * (u - a) ^ (β - 1)) (Ioo a x) := by
  let m : ℝ := (a + x) / 2
  have ⟨ham, hmx⟩ : a < m ∧ m < x := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rw [IntegrableOn, Measure.restrict_congr_set (ae_eq_Ioo_union_Ioo ham hmx)]
  exact (integrableOn_smul_of_continuousOn_Icc ((continuousOn_const.sub continuousOn_id).rpow_const
    fun u hu ↦ Or.inl (show x - u ≠ 0 by linarith [hu.2, hmx]))
    (integrableOn_rpow_sub_Ioo hβ ham.le)).union
    ((integrableOn_smul_of_continuousOn_Icc ((continuousOn_id.sub continuousOn_const).rpow_const
      fun u hu ↦ Or.inl (show u - a ≠ 0 by linarith [hu.1, ham]))
      (integrableOn_sub_rpow_Ioo hα hmx.le)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo)

/-- Action of `prabhakarIntegral` on a shifted Prabhakar kernel: for $\rho, \mu, \nu > 0$ and
$a < x$, $(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma e_{\rho, \nu}^\sigma(\omega; \cdot - a))(x)
= e_{\rho, \mu + \nu}^{\gamma + \sigma}(\omega; x - a)$. -/
theorem prabhakarIntegral_prabhakarKernel_sub {ρ μ ν ω γ σ a x : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hax : a < x) :
    prabhakarIntegral ρ μ ω γ a (fun u ↦ Real.prabhakarKernel ρ ν ω σ (u - a)) x =
      Real.prabhakarKernel ρ (μ + ν) ω (γ + σ) (x - a) := by
  have hxa : 0 < x - a := sub_pos.mpr hax
  let c : ℝ → ℕ → ℝ := Ring.multichoose; let Γ := Real.Gamma
  let term : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ → ℝ := fun ω' γ' σ' i j u ↦
    (c γ' i / Γ (ρ * i + μ) * ω' ^ i) * (c σ' j / Γ (ρ * j + ν) * ω' ^ j) *
      ((x - u) ^ (ρ * i + μ - 1) * (u - a) ^ (ρ * j + ν - 1))
  let F : ℝ → ℝ → ℝ → ℕ → ℝ → ℝ := fun ω' γ' σ' k u ↦
    ∑ ij ∈ Finset.antidiagonal k, term ω' γ' σ' ij.1 ij.2 u
  have hF_int : ∀ ω' γ' σ' k, IntegrableOn (F ω' γ' σ' k) (Ioo a x) := fun _ _ _ _ ↦
    integrable_finsetSum _ fun _ _ ↦
      (integrableOn_sub_rpow_mul_rpow_sub_Ioo (by positivity) (by positivity) hax).const_mul _
  have hFk_eval : ∀ ω' γ' σ' k, (∫ u in Ioo a x, F ω' γ' σ' k u) = (x - a) ^ (μ + ν - 1) *
      ((ascPochhammer ℝ k).eval (γ' + σ') /
        ((k.factorial : ℝ) * Γ (ρ * k + (μ + ν))) * (ω' * (x - a) ^ ρ) ^ k) := fun ω' γ' σ' k ↦ by
    change (∫ u in Ioo a x, ∑ ij ∈ Finset.antidiagonal k, term ω' γ' σ' ij.1 ij.2 u) = _
    rw [integral_finsetSum _ fun _ _ ↦
        (integrableOn_sub_rpow_mul_rpow_sub_Ioo (by positivity) (by positivity) hax).const_mul _,
      show ∑ ij ∈ Finset.antidiagonal k, ∫ u in Ioo a x, term ω' γ' σ' ij.1 ij.2 u =
          ∑ ij ∈ Finset.antidiagonal k, c γ' ij.1 * c σ' ij.2 /
            Γ (ρ * k + (μ + ν)) * (ω' * (x - a) ^ ρ) ^ k * (x - a) ^ (μ + ν - 1) from
        Finset.sum_congr rfl fun ij hij ↦ by
          have hk := Finset.mem_antidiagonal.mp hij
          have hG1 := (Real.Gamma_pos_of_pos (by positivity : 0 < ρ * (ij.1 : ℝ) + μ)).ne'
          have hG2 := (Real.Gamma_pos_of_pos (by positivity : 0 < ρ * (ij.2 : ℝ) + ν)).ne'
          dsimp only [term, Γ]
          rw [integral_const_mul, integral_sub_rpow_mul_rpow_sub_Ioo (by positivity)
            (by positivity) hax, show ρ * (ij.1 : ℝ) + μ + (ρ * (ij.2 : ℝ) + ν) =
              ρ * (k : ℝ) + (μ + ν) by rw [← hk]; push_cast; ring,
            ← rpow_mul_rpow_pow_local hxa k, mul_pow, ← hk, pow_add]
          field_simp [hG1, hG2]; ring,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← multichoose_real_add,
      multichoose_real_eq, div_div]; ring
  have hnorm_le : ∀ k : ℕ, (∫ u in Ioo a x, ‖F ω γ σ k u‖) ≤ (x - a) ^ (μ + ν - 1) *
      ‖(ascPochhammer ℝ k).eval (|γ| + |σ|) /
        ((k.factorial : ℝ) * Γ (ρ * k + (μ + ν))) * (|ω| * (x - a) ^ ρ) ^ k‖ := fun k ↦ by
    refine (setIntegral_mono_on (hF_int ω γ σ k).norm (hF_int |ω| |γ| |σ| k) measurableSet_Ioo
      fun u hu ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ by
        have h1 := abs_multichoose_real_le γ ij.1; have h2 := abs_multichoose_real_le σ ij.2
        have h1_nn : 0 ≤ c |γ| ij.1 := (abs_nonneg _).trans h1
        have hp1 := Real.rpow_nonneg (sub_pos.mpr hu.2).le (ρ * (ij.1 : ℝ) + μ - 1)
        have hp2 := Real.rpow_nonneg (sub_pos.mpr hu.1).le (ρ * (ij.2 : ℝ) + ν - 1)
        dsimp only [term, c, Γ]
        simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hp1,
          abs_of_nonneg hp2,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < ρ * (ij.1 : ℝ) + μ)),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity : 0 < ρ * (ij.2 : ℝ) + ν))]
        have hpow_nn := mul_nonneg hp1 hp2; gcongr)).trans_eq ?_
    rw [hFk_eval |ω| |γ| |σ| k, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (div_nonneg (ascPochhammer_nonneg_local (by positivity) k)
        (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le))
      (pow_nonneg (by positivity) _))]
  have htsum := hasSum_integral_of_summable_integral_norm (hF_int ω γ σ)
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      ((Real.summable_norm_prabhakar_term hρ (μ + ν) (|γ| + |σ|) (|ω| * (x - a) ^ ρ)).mul_left _))
  rw [prabhakarIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ ∑' k, F ω γ σ k u) fun u hu ↦ by
      rw [smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakarKernel_def]
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (Real.summable_norm_prabhakar_term hρ μ γ (ω * (x - u) ^ ρ))
        (Real.summable_norm_prabhakar_term hρ ν σ (ω * (u - a) ^ ρ))
      rw [(Real.hasSum_prabhakar hρ μ γ _).tsum_eq,
        (Real.hasSum_prabhakar hρ ν σ _).tsum_eq] at hprod
      rw [show (x - u) ^ (μ - 1) * Real.prabhakar ρ μ γ (ω * (x - u) ^ ρ) *
          ((u - a) ^ (ν - 1) * Real.prabhakar ρ ν σ (ω * (u - a) ^ ρ)) =
          ((x - u) ^ (μ - 1) * (u - a) ^ (ν - 1)) *
            (Real.prabhakar ρ μ γ (ω * (x - u) ^ ρ) * Real.prabhakar ρ ν σ (ω * (u - a) ^ ρ)) by
          ring, hprod, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        dsimp only [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ij _ ↦ by
          dsimp only [term, c, Γ]
          rw [multichoose_real_eq, multichoose_real_eq, div_div, div_div, mul_pow, mul_pow,
            ← rpow_mul_rpow_pow_local (sub_pos.mpr hu.2),
            ← rpow_mul_rpow_pow_local (sub_pos.mpr hu.1)]; ring,
    Real.prabhakarKernel_def]
  rw [funext (hFk_eval ω γ σ)] at htsum
  exact htsum.unique ((Real.hasSum_prabhakar hρ (μ + ν) (γ + σ) (ω * (x - a) ^ ρ)).mul_left _)

section BanachSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma prabhakarIntegral_prabhakarIntegral_of_integrableOn_rpow
    {ρ μ ν ω γ σ a x : ℝ} {f : ℝ → E} (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hax : a < x)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hf_dom : IntegrableOn (fun u ↦ (x - u) ^ (μ + ν - 1) * ‖f u‖) (Ioo a x)) :
    prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω σ a f) x =
      prabhakarIntegral ρ (μ + ν) ω (γ + σ) a f x := by
  let k₁ := Real.prabhakarKernel ρ μ ω γ; let k₂ := Real.prabhakarKernel ρ ν ω σ
  have hm₁ := measurable_real_prabhakarKernel hρ μ ω γ
  have hm₂ := measurable_real_prabhakarKernel hρ ν ω σ
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_bound_prabhakarKernel hρ μ ω γ (sub_pos.mpr hax).le
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_prabhakarKernel hρ ν ω σ (sub_pos.mpr hax).le
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let G : ℝ × ℝ → E := fun p ↦ (k₁ (x - p.1) * k₂ (p.1 - p.2)) • f p.2
  have hpt : ∀ u ∈ Ioo a x, ∀ t ∈ Ioo u x,
      ‖G (t, u)‖ ≤ (C₁ * C₂ * ‖f u‖) * ((x - t) ^ (μ - 1) * (t - u) ^ (ν - 1)) := fun u hu t ht ↦ by
    have hm1 : x - t ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.2).le, by linarith [hu.1, ht.1]⟩
    have hm2 : t - u ∈ Icc (0 : ℝ) (x - a) := ⟨(sub_pos.mpr ht.1).le, by linarith [hu.1, ht.2]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hC₁ _ hm1) (hC₂ _ hm2) (abs_nonneg _)
      (mul_nonneg hC₁_nn (Real.rpow_nonneg hm1.1 _))) (norm_nonneg _)).trans_eq (by ring)
  have hslice : ∀ u ∈ Ioo a x, IntegrableOn (fun t ↦ G (t, u)) (Ioo u x) := fun u hu ↦
    ((integrableOn_sub_rpow_mul_rpow_sub_Ioo hμ hν hu.2).const_mul _).mono'
      (((hm₁.comp (measurable_const.sub measurable_id)).mul
        (hm₂.comp (measurable_id.sub measurable_const))).aestronglyMeasurable.smul
        (aestronglyMeasurable_const (b := f u)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hpt u hu t ht)
  have hK_int : IntegrableOn (S.indicator G) (Ioo a x ×ˢ Ioo a x) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact integrable_Ioo_indicator_lt (a := a) (b := x) (G := G)
      (AEStronglyMeasurable.indicator (((hm₁.comp (measurable_const.sub measurable_fst)).mul
        (hm₂.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.smul hf_meas.comp_snd)
        (isOpen_lt continuous_snd continuous_fst).measurableSet)
      hslice (hf_dom.const_mul (C₁ * C₂ * (Real.Gamma μ * Real.Gamma ν / Real.Gamma (μ + ν))))
      fun u hu ↦ (setIntegral_mono_on (hslice u hu).norm
        ((integrableOn_sub_rpow_mul_rpow_sub_Ioo hμ hν hu.2).const_mul _)
        measurableSet_Ioo (hpt u hu)).trans_eq (by
          rw [integral_const_mul, integral_sub_rpow_mul_rpow_sub_Ioo hμ hν hu.2]; ring)
  rw [show prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω σ a f) x =
      ∫ t in Ioo a x, ∫ u in Ioo a x, S.indicator G (t, u) from
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [prabhakarIntegral_def, ← integral_smul]
        simpa only [S, G, k₁, k₂, smul_smul] using (integral_Ioo_indicator_lt_right ht G).symm,
    ← setIntegral_prod _ hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ S.indicator G p.swap) hK_int.swap, prabhakarIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    simp only [Prod.swap_prod_mk]
    rw [integral_Ioo_indicator_lt_left hu G]; dsimp only [G]; rw [integral_smul_const]; congr 1
    simpa only [prabhakarIntegral_def, smul_eq_mul, k₁, k₂] using
      prabhakarIntegral_prabhakarKernel_sub (ρ := ρ) (μ := μ) (ν := ν) (ω := ω) (γ := γ) (σ := σ)
        hρ hμ hν hu.2

/-- **Prabhakar fractional semigroup theorem (continuous functions)**:
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{E}_{\rho, \nu, \omega, a+}^\sigma f)(x) =
(\mathbf{E}_{\rho, \mu + \nu, \omega, a+}^{\gamma + \sigma} f)(x)$ for continuous $f$ on $[a, b]$.
-/
theorem prabhakarIntegral_prabhakarIntegral {ρ μ ν ω γ σ a b x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω σ a f) x =
      prabhakarIntegral ρ (μ + ν) ω (γ + σ) a f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hf_ax := hf.mono (Icc_subset_Icc_right hx.2)
    have hdom : IntegrableOn
        (fun u ↦ Real.Gamma (μ + ν) * (((x - u) ^ (μ + ν - 1) / Real.Gamma (μ + ν)) • ‖f u‖))
        (Ioo a x) := (hf_ax.norm.riemannLiouvilleIntegrable (add_pos hμ hν)).const_mul _
    refine prabhakarIntegral_prabhakarIntegral_of_integrableOn_rpow hρ hμ hν hax
      ((hf_ax.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (hdom.congr_fun (fun u _ ↦ by
        dsimp only; rw [smul_eq_mul]; field_simp [(Real.Gamma_pos_of_pos (add_pos hμ hν)).ne'])
        measurableSet_Ioo)

/-- **Prabhakar fractional semigroup theorem (`IntervalIntegrable`, $\mu + \nu \ge 1$)**:
$(\mathbf{E}_{\rho, \mu, \omega, a+}^\gamma \mathbf{E}_{\rho, \nu, \omega, a+}^\sigma f)(x) =
(\mathbf{E}_{\rho, \mu + \nu, \omega, a+}^{\gamma + \sigma} f)(x)$. -/
theorem prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable {ρ μ ν ω γ σ a b x : ℝ}
    {f : ℝ → E} (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hμν : 1 ≤ μ + ν)
    (hf : IntervalIntegrable f volume a b) (hx : x ∈ Icc a b) :
    prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω σ a f) x =
      prabhakarIntegral ρ (μ + ν) ω (γ + σ) a f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hf_int : IntegrableOn f (Ioo a x) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hx.1.trans hx.2)).mp hf).mono_set
        (Ioo_subset_Ioo_right hx.2)
    exact prabhakarIntegral_prabhakarIntegral_of_integrableOn_rpow hρ hμ hν hax hf_int.1
      (integrableOn_smul_of_continuousOn_Icc ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (sub_nonneg.mpr hμν)) hf_int.norm)

/-- Cancellation at $\sigma = -\gamma$ into `riemannLiouvilleIntegral` for continuous $f$. -/
theorem prabhakarIntegral_prabhakarIntegral_neg_gamma {ρ μ ν ω γ a b x : ℝ} {f : ℝ → E}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω (-γ) a f) x =
      riemannLiouvilleIntegral (μ + ν) a f x := by
  rw [prabhakarIntegral_prabhakarIntegral hρ hμ hν hf hx, add_neg_cancel,
    prabhakarIntegral_zero_gamma]

/-- Cancellation at $\sigma = -\gamma$ into `riemannLiouvilleIntegral` for `IntervalIntegrable`
$f$ when $1 \le \mu + \nu$. -/
theorem prabhakarIntegral_prabhakarIntegral_neg_gamma_of_intervalIntegrable {ρ μ ν ω γ a b x : ℝ}
    {f : ℝ → E} (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (hμν : 1 ≤ μ + ν)
    (hf : IntervalIntegrable f volume a b) (hx : x ∈ Icc a b) :
    prabhakarIntegral ρ μ ω γ a (prabhakarIntegral ρ ν ω (-γ) a f) x =
      riemannLiouvilleIntegral (μ + ν) a f x := by
  rw [prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable hρ hμ hν hμν hf hx,
    add_neg_cancel, prabhakarIntegral_zero_gamma]

end BanachSemigroup

end SemigroupLaw

end MeasureTheory

/-! ### Unilateral Laplace Transforms of Prabhakar Integral and Derivative -/

namespace MeasureTheory

private noncomputable def laplaceProdIntegrand (ρ μ ω γ s : ℂ) (f : ℝ → ℂ) : ℝ × ℝ → ℂ :=
  {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    Complex.exp (-s * (p.1 : ℂ)) * (Complex.prabhakarKernel ρ μ ω γ (p.1 - p.2) * f p.2)

private lemma indicator_Ioi_comp_sub {F : Type*} [Zero F] (g : ℝ → F) (u : ℝ) :
    (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator g (x + -u)) = (Ioi u).indicator (fun x ↦ g (x - u)) := by
  ext x; by_cases h : u < x
  · rw [indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < x + -u)),
      indicator_of_mem (mem_Ioi.mpr h), sub_eq_add_neg]
  · rw [indicator_of_notMem (fun hm ↦ h (by linarith [mem_Ioi.mp hm])), indicator_of_notMem h]

private lemma integral_Ioi_indicator_comp_sub_mul {𝕜 : Type*} [RCLike 𝕜]
    (g : ℝ → 𝕜) (c : 𝕜) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi (0 : ℝ), (Ioi u).indicator (fun t ↦ g (t - u) * c) x) =
      (∫ v in Ioi (0 : ℝ), g v) * c := by
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le), integral_mul_const,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_comp_sub, integral_add_right_eq_self]

private lemma laplaceProdIntegrand_slice_u (ρ μ ω γ s : ℂ) (f : ℝ → ℂ) (u x : ℝ) :
    laplaceProdIntegrand ρ μ ω γ s f (x, u) = (Ioi u).indicator (fun t ↦
      (Complex.exp (-s * ((t - u : ℝ) : ℂ)) * Complex.prabhakarKernel ρ μ ω γ (t - u)) *
        (Complex.exp (-s * (u : ℂ)) * f u)) x := by
  dsimp only [laplaceProdIntegrand]; by_cases h : u < x
  · rw [indicator_of_mem (show (x, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_mem (mem_Ioi.mpr h),
      show -s * (x : ℂ) = -s * ((x - u : ℝ) : ℂ) + -s * (u : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  · rw [indicator_of_notMem (show (x, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from h),
      indicator_of_notMem (show x ∉ Ioi u from h)]

private lemma integral_laplaceProdIntegrand_x (ρ μ ω γ s : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    (∫ u in Ioi (0 : ℝ), laplaceProdIntegrand ρ μ ω γ s f (x, u)) =
      Complex.exp (-s * (x : ℂ)) * complexPrabhakarIntegral ρ μ ω γ 0 f x := by
  have hsub : Ioo (0 : ℝ) x ⊆ Ioi (0 : ℝ) := fun _ hu ↦ hu.1
  rw [complexPrabhakarIntegral_def, ← integral_const_mul,
    ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    dsimp only [laplaceProdIntegrand]; by_cases h : u < x <;> simp [h, mem_Ioi.mp hu]

private lemma integrable_laplaceProdIntegrand {ρ μ ω γ s : ℂ} {f : ℝ → ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * f x) (Ioi 0)) :
    Integrable (laplaceProdIntegrand ρ μ ω γ s f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ)); let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-s * (x : ℂ))
  let g₁ : ℝ → ℂ := fun v ↦ e v * Complex.prabhakarKernel ρ μ ω γ v
  have hg₁ : Integrable g₁ ν := Complex.integrableOn_cexp_neg_mul_prabhakarKernel hρ hμ hs hdom
  have hf_meas : AEStronglyMeasurable f ν := ((by fun_prop :
    Continuous fun u : ℝ ↦ Complex.exp (s * (u : ℂ))).aestronglyMeasurable.mul hf.1).congr
    (Eventually.of_forall fun u ↦ by simp [← mul_assoc, ← Complex.exp_add])
  have hH_meas : AEStronglyMeasurable (laplaceProdIntegrand ρ μ ω γ s f) (ν.prod ν) := by
    rw [show laplaceProdIntegrand ρ μ ω γ s f = fun p : ℝ × ℝ ↦ e p.1 *
        ((S.indicator fun q : ℝ × ℝ ↦ Complex.prabhakarKernel ρ μ ω γ (q.1 - q.2)) p * f p.2) by
        ext p; by_cases hp : p ∈ S <;> simp [laplaceProdIntegrand, S, e, hp]]
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ e p.1).aestronglyMeasurable).mul
      (((aestronglyMeasurable_indicator_iff hS).mpr (((Complex.contDiffOn_prabhakarKernel_Ioi
        hρ μ ω γ).continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn
        fun _ hp ↦ sub_pos.mpr hp).aestronglyMeasurable hS)).mul hf_meas.comp_snd)
  rw [integrable_prod_iff' hH_meas]
  refine ⟨?_, (hf.norm.const_mul (∫ v, ‖g₁ v‖ ∂ν)).mono'
      hH_meas.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hg₁).comp_add_right (-u)
    rw [indicator_Ioi_comp_sub, integrable_indicator_iff measurableSet_Ioi] at h1
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (mem_Ioi.mp hu).le)]
      exact h1.mul_const (e u * f u))).congr
      (Eventually.of_forall fun x ↦ (laplaceProdIntegrand_slice_u ρ μ ω γ s f u x).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact le_of_eq (by
      dsimp only [ν]
      rw [integral_congr_ae (g := (Ioi u).indicator fun t ↦ ‖g₁ (t - u)‖ * ‖e u * f u‖)
          (Eventually.of_forall fun x ↦ by
            rw [laplaceProdIntegrand_slice_u, norm_indicator_eq_indicator_norm]; simp [g₁, e]),
        integral_Ioi_indicator_comp_sub_mul (fun v ↦ ‖g₁ v‖) ‖e u * f u‖ hu])

/-- Half-line exponential integrability of $x \mapsto \mathrm{e}^{-sx}
(\mathbf{E}_{\rho, \mu, \omega, 0+}^\gamma f)(x)$ on $(0, \infty)$. -/
theorem integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero {ρ μ ω γ s : ℂ} {f : ℝ → ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * f x) (Ioi 0)) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * complexPrabhakarIntegral ρ μ ω γ 0 f x) (Ioi 0) :=
  (integrable_laplaceProdIntegrand hρ hμ hs hdom hf).integral_prod_left.congr
    (Eventually.of_forall (integral_laplaceProdIntegrand_x ρ μ ω γ s f))

end MeasureTheory

namespace PaleyWiener

/-- **Unilateral complex Laplace transform of the Prabhakar fractional integral**:
$(\mathcal{L} \mathbf{E}_{\rho, \mu, \omega, 0+}^\gamma f)(s) =
s^{-\mu} (1 - \omega s^{-\rho})^{-\gamma} (\mathcal{L} f)(s)$. -/
theorem oneSidedLaplace_complexPrabhakarIntegral {ρ μ ω γ s : ℂ} {f : ℝ → ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hs : 0 < s.re)
    (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * f x) (Ioi 0)) :
    oneSidedLaplace (complexPrabhakarIntegral ρ μ ω γ 0 f) s =
      s ^ (-μ) * (1 - ω * s ^ (-ρ)) ^ (-γ) * oneSidedLaplace f s := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-s * (x : ℂ))
  let H := MeasureTheory.laplaceProdIntegrand ρ μ ω γ s f
  have hH : Integrable H (ν.prod ν) :=
    MeasureTheory.integrable_laplaceProdIntegrand hρ hμ hs hdom hf
  rw [show oneSidedLaplace (complexPrabhakarIntegral ρ μ ω γ 0 f) s = ∫ x, ∫ u, H (x, u) ∂ν ∂ν from
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
        (MeasureTheory.integral_laplaceProdIntegrand_x ρ μ ω γ s f x).symm,
    ← integral_prod H hH, integral_prod_symm H hH,
    show (∫ u, ∫ x, H (x, u) ∂ν ∂ν) = ∫ u in Ioi (0 : ℝ),
        (∫ v in Ioi (0 : ℝ), e v * Complex.prabhakarKernel ρ μ ω γ v) * (e u * f u) from
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        dsimp only [ν, e]
        rw [integral_congr_ae (Eventually.of_forall
          (MeasureTheory.laplaceProdIntegrand_slice_u ρ μ ω γ s f u)),
          MeasureTheory.integral_Ioi_indicator_comp_sub_mul
            (fun v ↦ Complex.exp (-s * (v : ℂ)) * Complex.prabhakarKernel ρ μ ω γ v)
            (Complex.exp (-s * (u : ℂ)) * f u) hu],
    integral_const_mul, ← oneSidedLaplace_def, ← oneSidedLaplace_def,
    oneSidedLaplace_prabhakarKernel hρ hμ hs hdom]

/-- Unilateral Laplace transform of `complexPrabhakarIntegral` for positive real $\rho, s > 0$. -/
theorem oneSidedLaplace_complexPrabhakarIntegral_of_pos_real {ρ s : ℝ} {μ ω γ : ℂ} {f : ℝ → ℂ}
    (hρ : 0 < ρ) (hμ : 0 < μ.re) (hs : 0 < s) (hdom : ‖ω * (s : ℂ) ^ (-(ρ : ℂ))‖ < 1)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(s : ℂ) * (x : ℂ)) * f x) (Ioi 0)) :
    oneSidedLaplace (complexPrabhakarIntegral (ρ : ℂ) μ ω γ 0 f) (s : ℂ) =
      (s : ℂ) ^ (-μ) * (1 - ω * (s : ℂ) ^ (-(ρ : ℂ))) ^ (-γ) * oneSidedLaplace f (s : ℂ) :=
  oneSidedLaplace_complexPrabhakarIntegral (by simpa using hρ) hμ (by simpa using hs) (by
    rw [Complex.ofReal_im, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one,
      Complex.ofReal_re, Complex.ofReal_re]
    rwa [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg hs.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hs ρ)] at hdom) hf

end PaleyWiener

namespace LaplaceTransform

/-- **Unilateral real Laplace transform of the Prabhakar fractional integral**:
$\mathcal{L}_{\mathbb{R}}\{\mathbf{E}_{\rho, \mu, \omega, 0+}^\gamma f\}(s) =
s^{-\mu} (1 - \omega s^{-\rho})^{-\gamma} \mathcal{L}_{\mathbb{R}}\{f\}(s)$. -/
theorem realLaplaceTransform_prabhakarIntegral {ρ μ ω γ s : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hs : 0 < s) (hω : |ω| < s ^ ρ)
    (hf : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * f x) (Ioi 0)) :
    realLaplaceTransform (prabhakarIntegral ρ μ ω γ 0 f) s =
      s ^ (-μ) * (1 - ω * s ^ (-ρ)) ^ (-γ) * realLaplaceTransform f s := by
  have hsub_pos : 0 < 1 - ω * s ^ (-ρ) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, sub_pos, div_lt_one (Real.rpow_pos_of_pos hs ρ)]
    exact (le_abs_self ω).trans_lt hω
  have hco : ∀ g : ℝ → ℝ, (realLaplaceTransform g s : ℂ) =
      PaleyWiener.oneSidedLaplace (fun u ↦ (g u : ℂ)) (s : ℂ) := fun g ↦ by
    rw [realLaplaceTransform_def, PaleyWiener.oneSidedLaplace_def, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [Complex.ofReal_exp]
  apply Complex.ofReal_injective
  rw [hco, show (fun u ↦ ((prabhakarIntegral ρ μ ω γ 0 f u : ℝ) : ℂ)) =
      complexPrabhakarIntegral ρ μ ω γ 0 (fun u ↦ (f u : ℂ)) from
        funext fun _ ↦ Complex.ofReal_prabhakarIntegral _ _ _ _ _ _ _,
    PaleyWiener.oneSidedLaplace_complexPrabhakarIntegral (by simpa using hρ) (by simpa using hμ)
      (by simpa using hs) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hω)
      (hf.ofReal.congr_fun (fun _ _ ↦ by simp [Complex.ofReal_exp]) measurableSet_Ioi), ← hco]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow hs.le, Complex.ofReal_cpow hsub_pos.le]

end LaplaceTransform

namespace PaleyWiener

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioi ε, g x) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun ε x ↦ (Ioi ε).indicator g x)
    (fun x ↦ ‖g x‖) (Eventually.of_forall fun _ ↦ hg.1.indicator measurableSet_Ioi)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ by
      by_cases h : x ∈ Ioi ε <;> simp [h]) hg.norm ?_).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hε.le)])
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  exact tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε using (indicator_of_mem (hε.2 : x ∈ Ioi ε) g).symm)

private lemma oneSidedLaplace_deriv_of_tendsto {h : ℝ → ℂ} {s c₀ : ℂ}
    (hdiff : DifferentiableOn ℝ h (Ioi (0 : ℝ)))
    (hint_h : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * h x) (Ioi 0))
    (hint_dh : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * deriv h x) (Ioi 0))
    (htop : Tendsto (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * h x) atTop (𝓝 0))
    (hc : Tendsto h (𝓝[>] 0) (𝓝 c₀)) :
    oneSidedLaplace (deriv h) s = s * oneSidedLaplace h s - c₀ := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-s * (x : ℂ))
  have hε_eq : ∀ ε > 0, (∫ x in Ioi ε, e x * deriv h x) =
      s * (∫ x in Ioi ε, e x * h x) - e ε * h ε := fun ε hε ↦ by
    have hR : ∀ R, ε ≤ R → (∫ x in ε..R, e x * deriv h x) =
        s * (∫ x in ε..R, e x * h x) + e R * h R - e ε * h ε := fun R hεR ↦ by
      have hI : ∀ {k : ℝ → ℂ}, IntegrableOn k (Ioi 0) → IntervalIntegrable k volume ε R := fun hk ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mpr
          (hk.mono_set fun _ hx ↦ hε.trans hx.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ e t * h t)
        (fun x hx ↦ by
          rw [uIcc_of_le hεR] at hx
          have hd1 : HasDerivAt e (-s * e x) x := ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp x
            (Complex.ofRealCLM.hasDerivAt.const_mul (-s))).congr_deriv
            (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
          exact (hd1.mul ((hdiff.differentiableAt
            (Ioi_mem_nhds (lt_of_lt_of_le hε hx.1))).hasDerivAt)).congr_deriv (by ring))
        (((hI hint_h).const_mul (-s)).add (hI hint_dh))
      rw [intervalIntegral.integral_add ((hI hint_h).const_mul (-s)) (hI hint_dh),
        intervalIntegral.integral_const_mul] at hftc
      linear_combination hftc
    simpa only [add_zero] using tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi ε (hint_dh.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).congr' (by filter_upwards [eventually_ge_atTop ε] with R hεR using hR R hεR))
      ((((intervalIntegral_tendsto_integral_Ioi ε (hint_h.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).const_mul s).add htop).sub (tendsto_const_nhds (x := e ε * h ε)))
  rw [oneSidedLaplace_def, oneSidedLaplace_def]
  simpa only [one_mul] using tendsto_nhds_unique
    ((tendsto_setIntegral_Ioi_nhdsGT_zero hint_dh).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hε_eq ε hε))
    (((tendsto_setIntegral_Ioi_nhdsGT_zero hint_h).const_mul s).sub
      ((by simpa [e] using ((by fun_prop : Continuous e).continuousAt (x := (0 : ℝ))).tendsto
        |>.mono_left nhdsWithin_le_nhds : Tendsto e (𝓝[>] 0) (𝓝 1)).mul hc))

private lemma oneSidedLaplace_iteratedDeriv_of_tendsto {g : ℝ → ℂ} {s : ℂ} :
    ∀ {m : ℕ} {c : Fin m → ℂ}, (∀ k < m, DifferentiableOn ℝ (iteratedDeriv k g) (Ioi 0)) →
      (∀ k ≤ m, IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * iteratedDeriv k g x)
        (Ioi 0)) →
      (∀ k < m, Tendsto (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * iteratedDeriv k g x)
        atTop (𝓝 0)) →
      (∀ k : Fin m, Tendsto (iteratedDeriv k g) (𝓝[>] 0) (𝓝 (c k))) →
      oneSidedLaplace (iteratedDeriv m g) s =
        s ^ m * oneSidedLaplace g s - ∑ k : Fin m, s ^ (m - 1 - (k : ℕ)) * c k
  | 0, _, _, _, _, _ => by simp
  | m + 1, c, hdiff, hint, htop, hc => by
    rw [iteratedDeriv_succ,
      oneSidedLaplace_deriv_of_tendsto (h := iteratedDeriv m g) (c₀ := c (Fin.last m))
        (hdiff m (Nat.lt_succ_self m)) (hint m (Nat.le_succ m))
        (by simpa only [iteratedDeriv_succ] using hint (m + 1) le_rfl)
        (htop m (Nat.lt_succ_self m)) (by simpa only [Fin.val_last] using hc (Fin.last m)),
      oneSidedLaplace_iteratedDeriv_of_tendsto (c := fun k : Fin m ↦ c k.castSucc)
        (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
        (fun k hk ↦ htop k (Nat.lt_succ_of_lt hk))
        (fun k ↦ by simpa only [Fin.val_castSucc] using hc k.castSucc),
      Fin.sum_univ_castSucc, mul_sub,
      show s * ∑ k : Fin m, s ^ (m - 1 - (k : ℕ)) * c k.castSucc =
          ∑ k : Fin m, s ^ (m - (k : ℕ)) * c k.castSucc by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show m - (k : ℕ) = (m - 1 - (k : ℕ)) + 1 by omega, pow_succ]; ring]
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    ring

/-- **Unilateral complex Laplace transform of the Prabhakar fractional derivative**:
$(\mathcal{L} \mathbf{D}_{\rho, \mu, \omega, 0+}^\gamma f)(s) =
s^\mu (1 - \omega s^{-\rho})^\gamma (\mathcal{L} f)(s) - \sum_{k=0}^{m-1} s^{m - 1 - k} c(k)$. -/
theorem oneSidedLaplace_complexPrabhakarDeriv_of_re_mem_Ioo
    {ρ μ ω γ s : ℂ} {m : ℕ} {f : ℝ → ℂ} {c : Fin m → ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hm_lo : (m : ℝ) - 1 < μ.re) (hm_hi : μ.re < m)
    (hs : 0 < s.re) (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * f x) (Ioi 0))
    (hdiff : ∀ k < m, DifferentiableOn ℝ
      (iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f)) (Ioi 0))
    (hint : ∀ k ≤ m, IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) *
      iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f) x) (Ioi 0))
    (htop : ∀ k < m, Tendsto (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) *
      iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f) x) atTop (𝓝 0))
    (hc : ∀ k : Fin m, Tendsto
      (iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f)) (𝓝[>] 0) (𝓝 (c k))) :
    oneSidedLaplace (complexPrabhakarDeriv ρ μ ω γ 0 f) s =
      s ^ μ * (1 - ω * s ^ (-ρ)) ^ γ * oneSidedLaplace f s -
        ∑ k : Fin m, s ^ (m - 1 - (k : ℕ)) * c k := by
  have hmμ : 0 < ((m : ℂ) - μ).re := by simp only [Complex.sub_re, Complex.natCast_re]; linarith
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [show complexPrabhakarDeriv ρ μ ω γ 0 f =
      iteratedDeriv m (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f) from
      funext fun x ↦ complexPrabhakarDeriv_eq_iteratedDeriv_of_re_mem_Ioo hμ hm_lo hm_hi 0 f x,
    oneSidedLaplace_iteratedDeriv_of_tendsto hdiff hint htop hc,
    oneSidedLaplace_complexPrabhakarIntegral hρ hmμ hs hdom hf, neg_neg, ← mul_assoc, ← mul_assoc,
    show s ^ m * s ^ (-((m : ℂ) - μ)) = s ^ μ by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hs_ne]; congr 1; ring]

/-- Zero-initial-trace specialization of the unilateral complex Laplace transform of
`complexPrabhakarDeriv`. -/
theorem oneSidedLaplace_complexPrabhakarDeriv_of_tendsto_zero
    {ρ μ ω γ s : ℂ} {m : ℕ} {f : ℝ → ℂ}
    (hρ : 0 < ρ.re) (hμ : 0 < μ.re) (hm_lo : (m : ℝ) - 1 < μ.re) (hm_hi : μ.re < m)
    (hs : 0 < s.re) (hdom : ‖ω‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re)
    (hf : IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * f x) (Ioi 0))
    (hdiff : ∀ k < m, DifferentiableOn ℝ
      (iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f)) (Ioi 0))
    (hint : ∀ k ≤ m, IntegrableOn (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) *
      iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f) x) (Ioi 0))
    (htop : ∀ k < m, Tendsto (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) *
      iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f) x) atTop (𝓝 0))
    (hc : ∀ k < m, Tendsto
      (iteratedDeriv k (complexPrabhakarIntegral ρ ((m : ℂ) - μ) ω (-γ) 0 f)) (𝓝[>] 0) (𝓝 0)) :
    oneSidedLaplace (complexPrabhakarDeriv ρ μ ω γ 0 f) s =
      s ^ μ * (1 - ω * s ^ (-ρ)) ^ γ * oneSidedLaplace f s := by
  simpa only [mul_zero, Finset.sum_const_zero, sub_zero] using
    oneSidedLaplace_complexPrabhakarDeriv_of_re_mem_Ioo (c := fun _ ↦ 0)
      hρ hμ hm_lo hm_hi hs hdom hf hdiff hint htop (fun k ↦ hc k k.isLt)

end PaleyWiener

/-! ### Non-Vacuity Evaluation Witness -/

namespace MeasureTheory

/-- Evaluation witness: $(\mathbf{E}_{1, 2, 1, 0+}^1 1)(s) = \mathrm{e}^s - 1 - s$ ($s \ge 0$). -/
theorem prabhakarIntegral_one_two_one_one_const_one {s : ℝ} (hs : 0 ≤ s) :
    prabhakarIntegral 1 2 1 1 0 (fun _ : ℝ ↦ (1 : ℝ)) s = Real.exp s - 1 - s := by
  rw [prabhakarIntegral_eq_intervalIntegral hs,
    intervalIntegral.integral_congr (g := fun u ↦ Real.exp (s - u) - 1) fun _ _ ↦ by
      rw [smul_eq_mul, mul_one, Real.prabhakarKernel_one_two_one_eq one_ne_zero, one_mul, div_one],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -Real.exp (s - t) - t)
      (fun u _ ↦ (((by simpa using (hasDerivAt_id u).const_sub s :
        HasDerivAt (fun t : ℝ ↦ s - t) (-1) u).exp.neg).sub (hasDerivAt_id' u)).congr_deriv
          (by ring))
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
  simp only [sub_self, Real.exp_zero, sub_zero]; ring

end MeasureTheory
