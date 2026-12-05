module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.LFunctions.DirichletZeroFree
public import PaperLib.NumberTheory.LFunctions.Product
public import PaperLib.NumberTheory.LFunctions.QuadraticConvexity
public import PaperLib.NumberTheory.LFunctions.SimplePole
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import PaperLib.NumberTheory.ModularForms.DeligneRamanujan
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.ModularForms.SymmetricPower
public import PaperLib.NumberTheory.SelbergClass.Basic
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.LFunctions.Data.AnalyticConductor.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.SelfDual

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.VerticalStrip.Growth
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Rankin–Selberg Convolutions, Smooth AFEs, Convexity, Zero-Free Regions, and $\delta$-Symbols

Analytic $L$-function theory across four interfaces: Rankin–Selberg convolutions of holomorphic
newforms (`HeckeRing.GL2.Newform`), archimedean AFE weights and vertical-strip convexity on
`TauCeti.LFunctions.AnalyticLFunctionData`, symmetric Mellin contour shifts, critical-line growth
and subconvexity families, and zero-free regions (`AnalyticLFunction`), and smooth
Ramanujan–Kloosterman $\delta$-symbol identities (`CircleMethod`). All unmarked declarations are
proved under standard Lean axioms, while the `@[megatheorem_corollary]` Rankin–Selberg Satake and
divisor-bound theorems derive from `HeckeRing.GL2.Newform.hasPureSatakeParameters`.

## Main declarations

- `HeckeRing.GL2.Newform.unitaryCoeff`, `HeckeRing.GL2.Newform.rankinSelbergEulerPoly`,
  `HeckeRing.GL2.Newform.naiveRankinSelbergCoeff`,
  `HeckeRing.GL2.Newform.LSeriesSummable_naiveRankinSelbergCoeff`
- `TauCeti.LFunctions.AnalyticLFunctionData.afeWeight`,
  `TauCeti.LFunctions.AnalyticLFunctionData.lFunction_eq_afe`,
  `TauCeti.LFunctions.AnalyticLFunctionData.norm_lFunction_half_add_mul_I_le_convexity`
- `AnalyticLFunction.symmetric_mellin_contour_shift`, `AnalyticLFunction.HasCriticalLineExponent`,
  `AnalyticLFunction.IsSubconvexFamily`, `AnalyticLFunction.phragmen_lindelof_convexity_strip`,
  `AnalyticLFunction.hasCriticalLineExponent_even_dirichlet_one_fourth`
- `CircleMethod.smoothDeltaWeight`, `CircleMethod.tsum_ramanujanSum_mul_smoothDeltaWeight`,
  `CircleMethod.tsum_kloostermanSum_mul_smoothDeltaWeight`
-/
@[expose] public section
open Complex ComplexConjugate Filter MeasureTheory Polynomial Real Set Topology
open PaperLib.LSeries (lFunction)
namespace HeckeRing.GL2.Newform
open UpperHalfPlane
section RankinSelberg
variable {N N₁ N₂ : ℕ} [NeZero N] [NeZero N₁] [NeZero N₂] {k k₁ k₂ : ℤ}
/-- Analytically normalized Fourier coefficient $\lambda_f(n) = a_n(f)\,n^{-(k-1)/2}$. -/
noncomputable def unitaryCoeff (f : Newform N k) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (qExpansion 1 f.toCuspForm).coeff n * ((((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ))

theorem unitaryCoeff_def (f : Newform N k) (n : ℕ) : f.unitaryCoeff n = if n = 0 then 0 else
    (qExpansion 1 f.toCuspForm).coeff n * ((((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem unitaryCoeff_zero (f : Newform N k) :
    f.unitaryCoeff 0 = 0 := by rw [unitaryCoeff_def, ite_eq_left rfl]

@[simp, grind =] theorem unitaryCoeff_one (f : Newform N k) :
    f.unitaryCoeff 1 = 1 := by simp [unitaryCoeff_def]

@[simp, grind =] theorem unitaryCoeff_conj (f : Newform N k) (n : ℕ) :
    f.conj.unitaryCoeff n = conj (f.unitaryCoeff n) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · simp only [unitaryCoeff_def, ite_eq_right hn, qExpansion_conj, PowerSeries.coeff_map,
      map_mul, Complex.conj_ofReal]

/-- Local degree-$4$ Rankin–Selberg Euler polynomial $P_{p, f \times g}(X)$. -/
noncomputable def rankinSelbergEulerPoly (f : Newform N₁ k₁) (g : Newform N₂ k₂) (p : ℕ) :
    Polynomial ℂ :=
  ((f.unitarySatakeParameters p).bind fun α ↦
    (g.unitarySatakeParameters p).map fun β ↦ 1 - Polynomial.C (α * β) * Polynomial.X).prod

theorem rankinSelbergEulerPoly_def (f : Newform N₁ k₁) (g : Newform N₂ k₂) (p : ℕ) :
    rankinSelbergEulerPoly f g p = ((f.unitarySatakeParameters p).bind fun α ↦
      (g.unitarySatakeParameters p).map fun β ↦ 1 - Polynomial.C (α * β) * Polynomial.X).prod := rfl

/-- Every root of $P_{p, f \times g}(X)$ at an unramified prime $p \nmid N_1 N_2$ has norm $1$. -/
@[megatheorem_corollary] theorem norm_root_rankinSelbergEulerPoly_eq_one (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (f : Newform N₁ k₁) (g : Newform N₂ k₂) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N₁ * N₂) {z : ℂ} (hz : (rankinSelbergEulerPoly f g p).IsRoot z) : ‖z‖ = 1 := by
  lift k₁ to ℕ using (by omega); lift k₂ to ℕ using (by omega)
  have hunit : ∀ {N : ℕ} [NeZero N] {k : ℕ}, 2 ≤ k → ∀ (h : Newform N k), ¬ p ∣ N →
      ∀ {w : ℂ}, w ∈ h.unitarySatakeParameters p → ‖w‖ = 1 := fun {N} _ {k} hk h hpNh {w} hw ↦ by
    rw [unitarySatakeParameters_def, Multiset.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hk_cast : (((k : ℤ) : ℝ) - 1) / 2 = ((k : ℝ) - 1) / 2 := by norm_cast
    rw [norm_div, h.norm_satakeParameters_eq hk hp hpNh hu, Complex.norm_real, Real.norm_eq_abs,
      hk_cast, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    exact div_self (Real.rpow_pos_of_pos hp_pos _).ne'
  obtain ⟨α₁, α₂, hfp⟩ := Multiset.card_eq_two.mp (f.card_unitarySatakeParameters p)
  obtain ⟨β₁, β₂, hgp⟩ := Multiset.card_eq_two.mp (g.card_unitarySatakeParameters p)
  have hnorm : ∀ {α β : ℂ}, α ∈ f.unitarySatakeParameters p → β ∈ g.unitarySatakeParameters p →
      ‖α * β‖ = 1 := fun hα hβ ↦ by rw [norm_mul, hunit (by omega) f (fun h ↦ hpN
    (dvd_mul_of_dvd_left h N₂)) hα, hunit (by omega) g (fun h ↦ hpN (dvd_mul_of_dvd_right h N₁)) hβ,
    mul_one]
  rw [Polynomial.IsRoot, rankinSelbergEulerPoly_def, hfp, hgp, Multiset.insert_eq_cons,
    Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_add,
    Multiset.prod_cons, Multiset.prod_singleton, Multiset.prod_cons, Multiset.prod_singleton] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, mul_eq_zero] at hz
  rcases hz with (hz | hz) | (hz | hz) <;> exact (by
    rw [eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hz).symm, norm_inv,
      hnorm (by rw [hfp]; simp) (by rw [hgp]; simp), inv_one])

/-- Unramified Rankin–Selberg Euler factors are nonvanishing for $\mathrm{Re}(s) > 0$. -/
@[megatheorem_corollary] theorem eval_rankinSelbergEulerPoly_cpow_neg_ne_zero (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (f : Newform N₁ k₁) (g : Newform N₂ k₂) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N₁ * N₂) {s : ℂ} (hs : 0 < s.re) :
    (rankinSelbergEulerPoly f g p).eval ((p : ℂ) ^ (-s)) ≠ 0 := by
  intro hroot; have hnorm := norm_root_rankinSelbergEulerPoly_eq_one hk₁ hk₂ f g hp hpN hroot
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
    Real.rpow_neg hp_pos.le] at hnorm
  linarith [Real.one_lt_rpow (by exact_mod_cast hp.one_lt : (1 : ℝ) < p) hs, inv_eq_one.mp hnorm]

/-- Naive normalized Rankin–Selberg Dirichlet coefficient $\lambda_f(n)\,\lambda_g(n)$. -/
noncomputable def naiveRankinSelbergCoeff (f : Newform N₁ k₁) (g : Newform N₂ k₂) (n : ℕ) : ℂ :=
  f.unitaryCoeff n * g.unitaryCoeff n

theorem naiveRankinSelbergCoeff_def (f : Newform N₁ k₁) (g : Newform N₂ k₂) (n : ℕ) :
    naiveRankinSelbergCoeff f g n = f.unitaryCoeff n * g.unitaryCoeff n := rfl

@[simp, grind =] theorem naiveRankinSelbergCoeff_one (f : Newform N₁ k₁) (g : Newform N₂ k₂) :
    naiveRankinSelbergCoeff f g 1 = 1 := by simp [naiveRankinSelbergCoeff_def]

@[simp, grind =] theorem naiveRankinSelbergCoeff_conj_self (f : Newform N k) (n : ℕ) :
    naiveRankinSelbergCoeff f f.conj n = ((‖f.unitaryCoeff n‖ ^ 2 : ℝ) : ℂ) := by
  rw [naiveRankinSelbergCoeff_def, unitaryCoeff_conj, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Deligne divisor-square bound $\|\lambda_f(n)\,\lambda_g(n)\| \le \tau(n)^2$. -/
@[megatheorem_corollary] theorem norm_naiveRankinSelbergCoeff_le (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (f : Newform N₁ k₁) (g : Newform N₂ k₂) (n : ℕ) :
    ‖naiveRankinSelbergCoeff f g n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
  have hunit : ∀ {N : ℕ} [NeZero N] {k : ℤ}, 2 ≤ k → ∀ (h : Newform N k),
      ‖h.unitaryCoeff n‖ ≤ (n.divisors.card : ℝ) := fun {N} _ {k} hk h ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    · lift k to ℕ using (by omega); have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hcoeff : ‖(qExpansion 1 h.toCuspForm).coeff n‖ ≤ (n.divisors.card : ℝ) *
          (n : ℝ) ^ ((((k : ℤ) : ℝ) - 1) / 2) := by simpa using
        (ModularForm.hasDeligneDivisorBound_iff _ _).mp (h.hasDeligneDivisorBound (by omega)) n hn1
      rw [unitaryCoeff_def, ite_eq_right hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
      exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by
        rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one])
  rw [naiveRankinSelbergCoeff_def, norm_mul, sq]
  exact mul_le_mul (hunit hk₁ f) (hunit hk₂ g) (norm_nonneg _) (by positivity)

/-- Absolute convergence of the naive Rankin–Selberg $L$-series on $\mathrm{Re}(s) > 1$. -/
@[megatheorem_corollary] theorem LSeriesSummable_naiveRankinSelbergCoeff (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (f : Newform N₁ k₁) (g : Newform N₂ k₂) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (naiveRankinSelbergCoeff f g) s := by
  let δ : ℝ := (s.re - 1) / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, _, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C ^ 2 * ((n : ℝ) ^ (1 + (s.re - 1) / 2))⁻¹)
    ((Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (C ^ 2)) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn; · simp only [LSeries.term_zero, norm_zero]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiv_sq : (n.divisors.card : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (2 * δ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n) 2
      rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le,
        Nat.cast_ofNat, mul_comm δ 2] at h1
    rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv]
    calc _ ≤ (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg hn_pos.le]
            exact mul_le_mul_of_nonneg_right (norm_naiveRankinSelbergCoeff_le hk₁ hk₂ f g n)
              (by positivity)
      _ ≤ (C ^ 2 * (n : ℝ) ^ (2 * δ)) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hdiv_sq (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 2
                  dsimp [δ]; ring

/-- Holomorphicity of the naive Rankin–Selberg $L$-series on $\mathrm{Re}(s) > 1$. -/
@[megatheorem_corollary] theorem analyticOnNhd_LSeries_naiveRankinSelbergCoeff (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (f : Newform N₁ k₁) (g : Newform N₂ k₂) :
    AnalyticOnNhd ℂ (LSeries (naiveRankinSelbergCoeff f g)) {s : ℂ | 1 < s.re} :=
  (LSeries_analyticOnNhd _).mono fun _ hs ↦
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hx ↦
      LSeriesSummable_naiveRankinSelbergCoeff hk₁ hk₂ f g (by simpa using hx)).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by simpa using hs))

/-- Self-dual discriminant $\Delta$ witness under standard Lean axioms. -/
theorem naiveRankinSelbergCoeff_discriminantNewform_self_nonneg (n : ℕ) :
    0 ≤ (naiveRankinSelbergCoeff TauCeti.discriminantNewform TauCeti.discriminantNewform n).re ∧
      (naiveRankinSelbergCoeff TauCeti.discriminantNewform TauCeti.discriminantNewform n).im = 0 ∧
      naiveRankinSelbergCoeff TauCeti.discriminantNewform TauCeti.discriminantNewform 1 = 1 := by
  have hsd := (isSelfDual_iff_conj_eq TauCeti.discriminantNewform).mp
    (isSelfDual_of_χ_eq_one _ TauCeti.discriminantNewform_χ)
  have heq : naiveRankinSelbergCoeff TauCeti.discriminantNewform TauCeti.discriminantNewform n =
      ((‖TauCeti.discriminantNewform.unitaryCoeff n‖ ^ 2 : ℝ) : ℂ) := by
    calc _ = naiveRankinSelbergCoeff TauCeti.discriminantNewform
              TauCeti.discriminantNewform.conj n := by conv_lhs => arg 2; rw [← hsd]
      _ = _ := naiveRankinSelbergCoeff_conj_self _ n
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl, naiveRankinSelbergCoeff_one _ _⟩
end RankinSelberg
end HeckeRing.GL2.Newform
namespace TauCeti.LFunctions.AnalyticLFunctionData
/-- Archimedean approximate functional equation Mellin weight kernel $V_{d, G, s}(y)$. -/
noncomputable def afeWeight (d : AnalyticLFunctionData) (G : ℂ → ℂ) (s : ℂ) (c y : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I)) /
    d.gammaFactor s) * (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
    (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))

theorem afeWeight_def (d : AnalyticLFunctionData) (G : ℂ → ℂ) (s : ℂ) (c y : ℝ) :
    d.afeWeight G s c y = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I)) / d.gammaFactor s) *
        (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) := rfl

/-- Identification of `afeWeight` with the inverse Mellin transform `mellinInv`. -/
theorem afeWeight_eq_mellinInv (d : AnalyticLFunctionData) (G : ℂ → ℂ) (s : ℂ) (c y : ℝ) :
    d.afeWeight G s c y =
      mellinInv c (fun u ↦ (d.gammaFactor (s + u) / d.gammaFactor s) * (G u / u)) y := by
  rw [afeWeight_def, mellinInv, Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul]; ring)
end TauCeti.LFunctions.AnalyticLFunctionData

namespace AnalyticLFunction
open TauCeti.LFunctions
private lemma norm_natCast_cpow {N : ℕ} (hN : 0 < N) (z : ℂ) :
    ‖((N : ℕ) : ℂ) ^ z‖ = (N : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hN)]

private lemma integral_boundary_rect_inv_zero {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    (∫ x : ℝ in (-c)..c, ((x : ℂ) + (-T : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-c)..c, ((x : ℂ) + (T : ℂ) * I)⁻¹) +
      I * (∫ t : ℝ in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) -
      I * (∫ t : ℝ in (-T)..T, ((-c : ℂ) + (t : ℂ) * I)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  set z : ℂ := (-c : ℂ) + (-T : ℂ) * I; set w : ℂ := (c : ℂ) + (T : ℂ) * I
  have hp : (0 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im :=
    ⟨⟨by simp [z]; linarith, by simp [w]; linarith⟩, ⟨by simp [z]; linarith, by simp [w]; linarith⟩⟩
  have hfr : (0 : ℂ) ∉ frontier (Complex.Rectangle z w) :=
    disjoint_left.1 disjoint_interior_frontier (by rw [Complex.interior_rectangle
      (by linarith [hp.1.1, hp.1.2]) (by linarith [hp.2.1, hp.2.2])]; exact hp)
  have hpc1 := Complex.isPiecewiseC1On_rectBoundary z w
  have hav : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ≠ 0 :=
    fun t _ h ↦ hfr (h ▸ Complex.rectBoundary_mem_frontier t)
  have hw := TauCeti.Contour.windingNumber_rectBoundary_eq_one hp
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpc1.continuousOn hav
    (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpc1.continuousOn hav
      hpc1.intervalIntegrable_deriv)] at hw
  have hi : ∫ t in (0 : ℝ)..4, (Complex.rectBoundary z w t)⁻¹ * deriv (Complex.rectBoundary z w) t =
      2 * (Real.pi : ℂ) * I := by
    have hm := congrArg (fun a : ℂ ↦ (2 * (Real.pi : ℂ) * I) * a) hw; simp only [sub_zero] at hm
    rwa [← mul_assoc, mul_inv_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
      one_mul, mul_one] at hm
  have hrect := Complex.integral_rectBoundary (f := fun u : ℂ ↦ u⁻¹) (z := z) (w := w)
    (continuousOn_id.inv₀ fun u hu h0 ↦ hfr (h0 ▸ hu))
  rw [show (∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) t •
      (Complex.rectBoundary z w t)⁻¹) = ∫ t in (0 : ℝ)..4,
      (Complex.rectBoundary z w t)⁻¹ * deriv (Complex.rectBoundary z w) t from by
    congr 1; ext t; simp [smul_eq_mul, mul_comm], hi] at hrect
  simpa [z, w, smul_eq_mul] using hrect.symm

private lemma integral_segment_dslope_zero {φ : ℂ → ℂ} {γ : ℝ → ℂ} {a b c : ℝ}
    (hγ_c : Continuous γ) (hγ_re : ∀ t ∈ uIcc a b, |(γ t).re| ≤ c) (hγ_ne : ∀ t ∈ uIcc a b, γ t ≠ 0)
    (hdiff : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ φ u) :
    (∫ t : ℝ in a..b, dslope φ 0 (γ t)) =
      (∫ t : ℝ in a..b, φ (γ t) / γ t) - φ 0 * (∫ t : ℝ in a..b, (γ t)⁻¹) := by
  have h1 : ContinuousOn (fun t ↦ φ (γ t) / γ t) (uIcc a b) := fun t ht ↦
    ((ContinuousAt.comp (g := φ) (f := γ) (hdiff _ (hγ_re t ht)).continuousAt
      hγ_c.continuousAt).div hγ_c.continuousAt (hγ_ne t ht)).continuousWithinAt
  have h2 : ContinuousOn (fun t ↦ φ 0 * (γ t)⁻¹) (uIcc a b) := fun t ht ↦
    (continuousAt_const.mul (hγ_c.continuousAt.inv₀ (hγ_ne t ht))).continuousWithinAt
  rw [intervalIntegral.integral_congr (g := fun t ↦ φ (γ t) / γ t - φ 0 * (γ t)⁻¹) fun t ht ↦ by
      have hne := hγ_ne t ht; rw [dslope_of_ne _ hne, slope_def_field, sub_zero]; field_simp [hne],
    intervalIntegral.integral_sub h1.intervalIntegrable h2.intervalIntegrable,
    intervalIntegral.integral_const_mul]

private noncomputable def mellinHorizInt (G H : ℂ → ℂ) (c y v : ℝ) : ℂ :=
  ∫ x : ℝ in (-c)..c, (H ((x : ℂ) + (v : ℂ) * I) * (y : ℂ) ^ (-((x : ℂ) + (v : ℂ) * I)) *
    G ((x : ℂ) + (v : ℂ) * I)) / ((x : ℂ) + (v : ℂ) * I)

private noncomputable def mellinVertPos (G H : ℂ → ℂ) (c y t : ℝ) : ℂ :=
  H ((c : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
    (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))

private noncomputable def mellinVertNeg (G H : ℂ → ℂ) (c y t : ℝ) : ℂ :=
  H (-((c : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
    (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))

private lemma symmetric_mellin_rect {G H : ℂ → ℂ} {c y T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hG_even : ∀ u : ℂ, G (-u) = G u) (hG_zero : G 0 = 1)
    (hφ : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ (fun z ↦ H z * (y : ℂ) ^ (-z) * G z) u) :
    mellinHorizInt G H c y (-T) - mellinHorizInt G H c y T +
      I * (∫ t : ℝ in (-T)..T, mellinVertPos G H c y t) +
      I * (∫ t : ℝ in (-T)..T, mellinVertNeg G H c y t) = 2 * (Real.pi : ℂ) * I * H 0 := by
  let φ : ℂ → ℂ := fun z ↦ H z * (y : ℂ) ^ (-z) * G z
  set z : ℂ := (-c : ℂ) + (-T : ℂ) * I; set w : ℂ := (c : ℂ) + (T : ℂ) * I
  have hu1 : uIcc (-c) c = Icc (-c) c := uIcc_of_le (by linarith)
  have hu2 : uIcc (-T) T = Icc (-T) T := uIcc_of_le (by linarith)
  have hg_c : ContinuousOn (dslope φ 0) (Complex.Rectangle z w) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; exact (continuousAt_dslope_same.mpr (hφ 0 (by simp [hc.le]))).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hu0).mpr (hφ u (abs_le.mpr <| by
        simpa [z, w, hu1] using hu.1)).continuousAt).continuousWithinAt
  have hg_d : DifferentiableOn ℂ (dslope φ 0) (Ioo z.re w.re ×ℂ Ioo z.im w.im) := fun u hu ↦
    ((Complex.differentiableOn_dslope ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      ⟨⟨by simp [z]; linarith, by simp [w]; linarith⟩,
        ⟨by simp [z]; linarith, by simp [w]; linarith⟩⟩)).mpr fun v hv ↦
      (hφ v (abs_le.mpr ⟨(by simpa [z, w] using hv.1.1.le : -c ≤ v.re),
        (by simpa [z, w] using hv.1.2.le : v.re ≤ c)⟩)).differentiableWithinAt) u hu
  have hrz := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (dslope φ 0) z w (by simpa [Complex.Rectangle, z, w, hu1, hu2] using hg_c)
    (by simpa [z, w, min_eq_left (by linarith : -c ≤ c), max_eq_right (by linarith : -c ≤ c),
      min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] using hg_d)
  have h0h : ∀ y₀, y₀ = -T ∨ y₀ = T → ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I ≠ 0 := by
    rintro y₀ (rfl | rfl) x h0 <;> have := congrArg Complex.im h0 <;> simp at this <;> linarith
  have h0v : ∀ x₀, x₀ = -c ∨ x₀ = c → ∀ t : ℝ, (x₀ : ℂ) + (t : ℂ) * I ≠ 0 := by
    rintro x₀ (rfl | rfl) t h0 <;> have := congrArg Complex.re h0 <;> simp at this <;> linarith
  rw [show z.re = -c by simp [z], show z.im = -T by simp [z], show w.re = c by simp [w],
    show w.im = T by simp [w], smul_eq_mul, smul_eq_mul,
    integral_segment_dslope_zero (by fun_prop) (fun x hx ↦ by
      rw [hu1] at hx; simpa using abs_le.mpr hx) (fun x _ ↦ h0h (-T) (Or.inl rfl) x) hφ,
    integral_segment_dslope_zero (by fun_prop) (fun x hx ↦ by
      rw [hu1] at hx; simpa using abs_le.mpr hx) (fun x _ ↦ h0h T (Or.inr rfl) x) hφ,
    integral_segment_dslope_zero (by fun_prop) (fun _ _ ↦ by simp [abs_of_pos hc])
      (fun t _ ↦ h0v c (Or.inr rfl) t) hφ,
    integral_segment_dslope_zero (by fun_prop) (fun _ _ ↦ by simp [abs_of_pos hc])
      (fun t _ ↦ h0v (-c) (Or.inl rfl) t) hφ] at hrz; simp only [Complex.ofReal_neg] at hrz
  have hneg_eq' : -(∫ t : ℝ in (-T)..T, H ((-c : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ (-((-c : ℂ) +
      (t : ℂ) * I)) * G ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T, mellinVertNeg G H c y t := by
    have hswap := (intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t ↦ φ ((-c : ℂ) + (t : ℂ) * I) / ((-c : ℂ) + (t : ℂ) * I))).symm
    simp only [neg_neg] at hswap; dsimp only [φ] at hswap
    rw [hswap, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; have hne := h0v c (Or.inr rfl) t
    dsimp [mellinVertNeg]
    rw [show (-c : ℂ) + ((-t : ℝ) : ℂ) * I = -((c : ℂ) + (t : ℂ) * I) by push_cast; ring,
      neg_neg, hG_even]; field_simp [hne]
  have hpos_eq : (∫ t : ℝ in (-T)..T, H ((c : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ (-((c : ℂ) +
      (t : ℂ) * I)) * G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T, mellinVertPos G H c y t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [mellinVertPos]; ring
  rw [show H 0 * (y : ℂ) ^ (-(0 : ℂ)) * G 0 = H 0 by simp [hG_zero], hpos_eq,
    neg_eq_iff_eq_neg.mp hneg_eq'] at hrz
  have hrz' : ((mellinHorizInt G H c y (-T) - H 0 * ∫ x in (-c)..c, ((x : ℂ) + (-T : ℂ) * I)⁻¹) -
      (mellinHorizInt G H c y T - H 0 * ∫ x in (-c)..c, ((x : ℂ) + (T : ℂ) * I)⁻¹)) +
      I * ((∫ t in (-T)..T, mellinVertPos G H c y t) -
        H 0 * ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) -
      I * (-(∫ t in (-T)..T, mellinVertNeg G H c y t) -
        H 0 * ∫ t in (-T)..T, ((-c : ℂ) + (t : ℂ) * I)⁻¹) = 0 := by
    simpa only [mellinHorizInt, Complex.ofReal_neg] using hrz
  have hcomb : ∀ a b c' d' e f g h' : ℂ, a - c' + I * e + I * g =
      ((a - H 0 * b) - (c' - H 0 * d') + I * (e - H 0 * f) - I * (-g - H 0 * h')) +
        H 0 * (b - d' + I * f - I * h') := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hcomb _ (∫ x in (-c)..c, ((x : ℂ) + (-T : ℂ) * I)⁻¹) _ (∫ x in (-c)..c,
    ((x : ℂ) + (T : ℂ) * I)⁻¹) _ (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) _
    (∫ t in (-T)..T, ((-c : ℂ) + (t : ℂ) * I)⁻¹), hrz', integral_boundary_rect_inv_zero hc hT]; ring

private lemma symmetric_mellin_horiz {G H : ℂ → ℂ} {c y sgn : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hsgn : |sgn| = 1) (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc (-c) c, ∀ t : ℝ, T₀ ≤ |t| →
      ‖H ((x : ℂ) + (t : ℂ) * I) * G ((x : ℂ) + (t : ℂ) * I)‖ ≤ ε) :
    Tendsto (fun T : ℝ ↦ mellinHorizInt G H c y (sgn * T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let M_y : ℝ := max (y ^ (-c)) (y ^ c)
  have hMy : 0 < M_y := lt_of_lt_of_le (Real.rpow_pos_of_pos hy c) (le_max_right _ _)
  obtain ⟨T₀, hT₀⟩ := hdecay (ε / (2 * c * M_y + 1)) (div_pos hε (by positivity))
  refine ⟨max 1 T₀, fun T hT ↦ ?_⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -c) (b := c)
    (f := fun x ↦ (H ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I) * (y : ℂ) ^ (-((x : ℂ) +
      ((sgn * T : ℝ) : ℂ) * I)) * G ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) /
      ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)) fun x hx ↦ by
      rw [uIoc_of_le (by linarith : (-c : ℝ) ≤ c)] at hx
      have hHG := hT₀ x ⟨hx.1.le, hx.2⟩ (sgn * T) (by rw [abs_mul, hsgn, one_mul, abs_of_pos
        (by linarith [(le_max_left 1 T₀).trans hT])]; exact (le_max_right 1 T₀).trans hT)
      have hden : 1 ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
        have h1T : 1 ≤ T := (le_max_left 1 T₀).trans hT
        have him : |((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im| = T := by
          simp [abs_mul, hsgn, abs_of_pos (by linarith : 0 < T)]
        exact (h1T.trans_eq him.symm).trans (Complex.abs_im_le_norm _)
      let w : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hyb : ‖(y : ℂ) ^ (-w)‖ ≤ M_y := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, show (-w).re = -x by simp [w]]
        rcases le_or_gt 1 y with hy1 | hy1
        · exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hx.1])).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le
            (by linarith [hx.2])).trans (le_max_left _ _)
      rw [norm_div, show H w * (y : ℂ) ^ (-w) * G w = (y : ℂ) ^ (-w) * (H w * G w) by ring,
        norm_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul hyb hHG (norm_nonneg _) hMy.le) zero_lt_one
        hden).trans_eq (div_one _)
  rw [show |c - -c| = 2 * c by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hnorm
  rw [dist_zero_right]; dsimp only [mellinHorizInt]
  calc _ ≤ M_y * (ε / (2 * c * M_y + 1)) * (2 * c) := hnorm
    _ < ε := by rw [mul_right_comm, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- **Symmetric Mellin contour-shift identity** on $|\mathrm{Re}(u)| \le c$ ($c > 0$, $y > 0$). -/
theorem symmetric_mellin_contour_shift {G H : ℂ → ℂ} {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hG_diff : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ G u)
    (hH_diff : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ H u)
    (hG_even : ∀ u : ℂ, G (-u) = G u) (hG_zero : G 0 = 1)
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc (-c) c, ∀ t : ℝ, T₀ ≤ |t| →
      ‖H ((x : ℂ) + (t : ℂ) * I) * G ((x : ℂ) + (t : ℂ) * I)‖ ≤ ε)
    (hint_pos : Integrable (fun t : ℝ ↦
      H ((c : ℂ) + (t : ℂ) * I) * G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) volume)
    (hint_neg : Integrable (fun t : ℝ ↦ H (-((c : ℂ) + (t : ℂ) * I)) *
      G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) volume) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ, H ((c : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) +
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ, H (-((c : ℂ) + (t : ℂ) * I)) * (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) = H 0 := by
  have hφ : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ (fun z ↦ H z * (y : ℂ) ^ (-z) * G z) u :=
    fun u hu ↦ ((hH_diff u hu).mul ((differentiableAt_id.neg).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))).mul (hG_diff u hu)
  have hscale : ∀ (σ sgn : ℝ) {g : ℝ → ℂ}, Integrable g volume →
      Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I) * g t) volume :=
    fun σ sgn g hg ↦ Integrable.mono' (hg.norm.const_mul (y ^ σ))
      (((by fun_prop : Continuous (fun t : ℝ ↦ (σ : ℂ) + ((sgn * t : ℝ) : ℂ) * I)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (Eventually.of_forall fun t : ℝ ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp)
  have hfpos : Integrable (mellinVertPos G H c y) volume := (hscale (-c) (-1) hint_pos).congr
    (Eventually.of_forall fun t ↦ by dsimp [mellinVertPos]; rw [show (((-c : ℝ) : ℂ) +
      (((-1 * t : ℝ) : ℂ) * I)) = -((c : ℂ) + (t : ℂ) * I) by push_cast; ring]; ring)
  have hfneg : Integrable (mellinVertNeg G H c y) volume := (hscale c 1 hint_neg).congr
    (Eventually.of_forall fun t ↦ by dsimp [mellinVertNeg]; rw [one_mul]; ring)
  have hb1 : Tendsto (fun T : ℝ ↦ mellinHorizInt G H c y (-T)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using symmetric_mellin_horiz (sgn := -1) hc hy (by norm_num) hdecay
  have hb2 : Tendsto (fun T : ℝ ↦ mellinHorizInt G H c y T) atTop (𝓝 0) := by
    simpa only [one_mul] using symmetric_mellin_horiz (sgn := 1) hc hy (by norm_num) hdecay
  have hlim : Tendsto (fun T : ℝ ↦ mellinHorizInt G H c y (-T) - mellinHorizInt G H c y T +
        I * (∫ t : ℝ in (-T)..T, mellinVertPos G H c y t) +
        I * (∫ t : ℝ in (-T)..T, mellinVertNeg G H c y t)) atTop
      (𝓝 (I * (∫ t : ℝ, mellinVertPos G H c y t) + I * (∫ t : ℝ, mellinVertNeg G H c y t))) := by
    simpa only [sub_zero, zero_add, id_eq] using ((hb1.sub hb2).add
      ((intervalIntegral_tendsto_integral hfpos tendsto_neg_atTop_atBot tendsto_id).const_mul
        I)).add ((intervalIntegral_tendsto_integral hfneg
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have hlimC : Tendsto (fun _ : ℝ ↦ 2 * (Real.pi : ℂ) * I * H 0) atTop
      (𝓝 (I * (∫ t : ℝ, mellinVertPos G H c y t) + I * (∫ t : ℝ, mellinVertNeg G H c y t))) :=
    hlim.congr' (eventually_gt_atTop 0 |>.mono fun T hT ↦
      symmetric_mellin_rect hc hT hG_even hG_zero hφ)
  have hmul := congrArg (fun a : ℂ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * a)
    (tendsto_nhds_unique hlimC tendsto_const_nhds)
  have hcI : (2 * (Real.pi : ℂ) * I)⁻¹ * I = (2 * (Real.pi : ℂ))⁻¹ := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hcI, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul] at hmul
  unfold mellinVertPos mellinVertNeg at hmul; exact hmul

private lemma rpow_mul_exp_neg_sq_le {A B : ℝ} (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, (1 + |t|) ^ A * Real.exp (-B * t ^ 2) ≤ K := by
  let k : ℕ := Nat.ceil (A / 2)
  refine ⟨2 ^ k * (k.factorial : ℝ) * B⁻¹ ^ k * Real.exp B, by positivity, fun t ↦ ?_⟩
  have h1a : (1 + |t|) ^ A ≤ (1 + |t|) ^ (2 * k) := by
    rw [← Real.rpow_natCast (1 + |t|) (2 * k), Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
      (by have := Nat.le_ceil (A / 2); dsimp [k]; linarith)
  have h1 : (1 + |t|) ^ A ≤ 2 ^ k * (1 + t ^ 2) ^ k := h1a.trans <| by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (1 - |t|), sq_abs t]) k
  have h3 : (1 + t ^ 2) ^ k ≤ (k.factorial : ℝ) * B⁻¹ ^ k * Real.exp (B * (1 + t ^ 2)) := by
    have hfk : (0 : ℝ) ≤ (k.factorial : ℝ) * B⁻¹ ^ k := by positivity
    have hm := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp (B * (1 + t ^ 2)) (by positivity) k) hfk
    have hmul : B⁻¹ ^ k * (B * (1 + t ^ 2)) ^ k = (1 + t ^ 2) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hB.ne']
    calc _ = (k.factorial : ℝ) * B⁻¹ ^ k * ((B * (1 + t ^ 2)) ^ k / (k.factorial : ℝ)) := by
            rw [← hmul]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      _ ≤ _ := hm
  calc _ ≤ (2 ^ k * ((k.factorial : ℝ) * B⁻¹ ^ k * Real.exp (B * (1 + t ^ 2)))) *
          Real.exp (-B * t ^ 2) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by rw [mul_assoc, mul_assoc, ← Real.exp_add,
                    show B * (1 + t ^ 2) + -B * t ^ 2 = B by ring]; ring

private lemma gammaFactor_ne_zero_of_shifts_re_pos {d : AnalyticLFunctionData} {z : ℂ}
    (hR : ∀ μ ∈ d.gammaR, 0 < z.re + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < z.re + ν.re) :
    d.gammaFactor z ≠ 0 := by
  rw [AnalyticLFunctionData.gammaFactor_def, mul_ne_zero_iff]
  refine ⟨Multiset.prod_ne_zero fun hx ↦ ?_, Multiset.prod_ne_zero fun hx ↦ ?_⟩
  · rcases Multiset.mem_map.mp hx with ⟨μ, _, h0⟩
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa [add_re] using hR μ ‹_›) h0
  · rcases Multiset.mem_map.mp hx with ⟨ν, _, h0⟩
    obtain ⟨n, hn⟩ := (Complex.Gammaℂ_eq_zero_iff (z + ν)).mp h0
    have hre := congrArg Complex.re hn; simp only [add_re, neg_re, natCast_re] at hre
    linarith [hC ν ‹_›, Nat.cast_nonneg (α := ℝ) n]

private lemma exists_vertical_strip_completed_poly_bound {d : AnalyticLFunctionData}
    (hG : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hp : d.polarOrder = 0) {a₀ a₁ : ℝ} (ha : a₀ ≤ a₁) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, w.re ∈ Icc a₀ a₁ → ‖d.completed w‖ ≤ C * (1 + |w.im|) ^ B := by
  have hsingle : ∀ μ : ℂ, ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ w : ℂ, w.re ∈ Icc a₀ a₁ →
      T ≤ |w.im| → Complex.Gammaℝ (w + μ) ≠ 0 ∧ ‖Complex.Gammaℝ (w + μ)‖ ≤ C := fun μ ↦ by
    let lo : ℝ := (a₀ + μ.re) / 2; let hi : ℝ := (a₁ + μ.re) / 2; let n : ℕ := Nat.ceil (1 - lo)
    obtain ⟨M_Γ, hM_Γ⟩ := isCompact_Icc.bddAbove_image (fun x hx ↦
      (Real.differentiableAt_Gamma fun m ↦ by
        have := Nat.cast_nonneg (α := ℝ) m; linarith [hx.1]).continuousAt.continuousWithinAt :
      ContinuousOn Real.Gamma (Icc 1 (hi + n)))
    refine ⟨Real.pi ^ (-lo) * max M_Γ 1, 2 * (1 + |μ.im|), by positivity,
      by linarith [abs_nonneg μ.im], fun w hw hwt ↦ ?_⟩
    set z : ℂ := (w + μ) / 2; have hz_re : z.re = (w.re + μ.re) / 2 := by simp [z]
    have hzn1 : 1 ≤ z.re + n := by
      have := Nat.le_ceil (1 - lo); dsimp [lo] at *; rw [hz_re]; linarith [hw.1]
    have hzim : 1 ≤ |z.im| := by
      rw [show z.im = (w.im + μ.im) / 2 by simp [z], abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (w.im + μ.im) (-μ.im)
      simp only [add_neg_cancel_right, abs_neg] at htri; linarith [abs_nonneg μ.im]
    have hprod : 1 ≤ ∏ j ∈ Finset.range n, ‖z + (j : ℂ)‖ := by
      induction Finset.range n using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj]; exact one_le_mul_of_one_le_of_one_le
          (hzim.trans ((show |(z + (j : ℂ)).im| = |z.im| by simp) ▸ Complex.abs_im_le_norm _)) ih
    have hΓ_bd : ‖Complex.Gamma z‖ ≤ max M_Γ 1 :=
      (le_mul_of_one_le_right (norm_nonneg _) hprod).trans
        ((Complex.norm_Gamma_mul_prod_norm_le (s := z) (n := n) (by linarith)).trans
          ((hM_Γ ⟨z.re + n, ⟨hzn1, by rw [hz_re]; dsimp [hi]; linarith [hw.2]⟩, rfl⟩).trans
            (le_max_left _ _)))
    have hπ : ‖(Real.pi : ℂ) ^ (-(w + μ) / 2)‖ ≤ Real.pi ^ (-lo) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_div, neg_re,
        show ((w + μ) / 2).re = z.re from rfl]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
        (by rw [hz_re]; dsimp [lo]; linarith [hw.1])
    refine ⟨?_, by rw [Complex.Gammaℝ_def, norm_mul]
                   exact mul_le_mul hπ hΓ_bd (norm_nonneg _) (by positivity)⟩
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Complex.Gamma_ne_zero fun m h ↦ by
        have him := congrArg Complex.im h; simp only [add_im, div_ofNat_im, neg_im, natCast_im,
          neg_zero] at him; have hweq : w.im = -μ.im := by linarith
        rw [hweq, abs_neg] at hwt; linarith [abs_nonneg μ.im])
  have hmult : ∀ m : Multiset ℂ, ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ w : ℂ, w.re ∈ Icc a₀ a₁ →
      T ≤ |w.im| → (m.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod ≠ 0 ∧
      ‖(m.map fun μ ↦ Complex.Gammaℝ (w + μ)).prod‖ ≤ C := fun m ↦ by
    induction m using Multiset.induction with
    | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ ↦ by simp⟩
    | cons μ s ih =>
      obtain ⟨C₁, T₁, hC₁, hT₁, h1⟩ := hsingle μ; obtain ⟨C₂, T₂, hC₂, hT₂, h2⟩ := ih
      refine ⟨C₁ * C₂, max T₁ T₂, mul_pos hC₁ hC₂, le_max_of_le_left hT₁, fun w hw hwt ↦ ?_⟩
      have ha := h1 w hw ((le_max_left T₁ T₂).trans hwt)
      have hb := h2 w hw ((le_max_right T₁ T₂).trans hwt)
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact ⟨mul_ne_zero ha.1 hb.1, mul_le_mul ha.2 hb.2 (norm_nonneg _) hC₁.le⟩
  obtain ⟨C_γ, T_γ, _, _, hbd_γ⟩ := hmult d.legendreSplit.gammaR
  obtain ⟨C_L, _, A_L, hA_L, T_L, _, hbd_L⟩ :=
    ((hM.hasAtMostSimplePoleAtOne_of_polarOrder_eq_zero hp).hasVerticalStripGrowth_lFunction
      hG hD hM hF hFO).exists_bound ha
  let T₀ : ℝ := max T_γ T_L
  obtain ⟨M_cpt, hM_cpt⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image
    (ContinuousOn.norm (fun w _ ↦
      (hM.analyticAt w (by simp [hp])).continuousAt.continuousWithinAt) :
      ContinuousOn (fun w : ℂ ↦ ‖d.completed w‖) (Icc a₀ a₁ ×ℂ Icc (-T₀) T₀))
  let C_N : ℝ := max ((d.conductor : ℝ) ^ (a₀ / 2)) ((d.conductor : ℝ) ^ (a₁ / 2))
  have hN1 : (1 : ℝ) ≤ (d.conductor : ℝ) := by exact_mod_cast d.conductor.pos
  refine ⟨max (max M_cpt 1) (C_N * C_γ * C_L), A_L, by positivity, hA_L, fun w hw ↦ ?_⟩
  by_cases ht : |w.im| ≤ T₀
  · calc _ ≤ M_cpt := hM_cpt ⟨w, ⟨hw, abs_le.mp ht⟩, rfl⟩
      _ ≤ max (max M_cpt 1) (C_N * C_γ * C_L) * 1 := by
          rw [mul_one]; exact (le_max_left M_cpt 1).trans (le_max_left _ _)
      _ ≤ _ := by gcongr; exact Real.one_le_rpow (by linarith [abs_nonneg w.im]) hA_L
  · push Not at ht
    have hγ' : d.gammaFactor w ≠ 0 ∧ ‖d.gammaFactor w‖ ≤ C_γ := by
      rw [← d.gammaFactor_legendreSplit w, AnalyticLFunctionData.gammaFactor_def]
      simpa [AnalyticLFunctionData.legendreSplit_gammaC] using
        hbd_γ w hw ((le_max_left T_γ T_L).trans ht.le)
    have hL := hbd_L w hw ((le_max_right T_γ T_L).trans ht.le)
    rw [PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction hM
        (by simp [hp]) hγ'.1,
      norm_mul, norm_mul]
    have hN_w : ‖((d.conductor : ℕ) : ℂ) ^ (w / 2)‖ ≤ C_N := by
      rw [norm_natCast_cpow d.conductor.pos, show (w / 2).re = w.re / 2 by simp]
      exact (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hw.2])).trans (le_max_right _ _)
    calc _ ≤ C_N * C_γ * (C_L * (1 + |w.im|) ^ A_L) := by gcongr; exact hγ'.2
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

private lemma gammaFactor_vert_bound {d : AnalyticLFunctionData} {s : ℂ} {c : ℝ}
    (hR : ∀ μ ∈ d.gammaR, 0 < s.re + c + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < s.re + c + ν.re) :
    ∃ C_γ : ℝ, 0 ≤ C_γ ∧ ∀ t : ℝ, ‖d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I))‖ ≤ C_γ := by
  have hnp : ∀ (m : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ), (∀ x ∈ m, ‖f x‖ ≤ g x) →
      ‖(m.map f).prod‖ ≤ (m.map g).prod := fun m f g hfg ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons x m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (hfg x (Multiset.mem_cons_self _ _))
        (ih fun y hy ↦ hfg y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _)
        ((norm_nonneg _).trans (hfg x (Multiset.mem_cons_self _ _)))
  let C_γ : ℝ := (d.gammaR.map fun μ ↦ Real.pi ^ (-(s.re + c + μ.re) / 2) *
      Real.Gamma ((s.re + c + μ.re) / 2)).prod * (d.gammaC.map fun ν ↦
      2 * (2 * Real.pi) ^ (-(s.re + c + ν.re)) * Real.Gamma (s.re + c + ν.re)).prod
  have hbd : ∀ t : ℝ, ‖d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I))‖ ≤ C_γ := fun t ↦ by
    rw [AnalyticLFunctionData.gammaFactor_def, norm_mul]
    refine mul_le_mul (hnp d.gammaR _ _ fun μ hμ ↦ ?_) (hnp d.gammaC _ _ fun ν hν ↦ ?_)
      (norm_nonneg _) (Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
        exact mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
          (Real.Gamma_pos_of_pos (half_pos (hR μ hμ))).le)
    · rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        show (-(s + ((c : ℂ) + (t : ℂ) * I) + μ) / 2).re = -(s.re + c + μ.re) / 2 by simp]
      exact mul_le_mul_of_nonneg_left ((Complex.norm_Gamma_le_Gamma_re
        (by simpa [add_re, add_assoc] using half_pos (hR μ hμ))).trans_eq <| by congr 1; simp)
        (Real.rpow_nonneg Real.pi_pos.le _)
    · rw [Complex.Gammaℂ_def, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_cpow_eq_rpow_re_of_pos
        (by positivity), show (-(s + ((c : ℂ) + (t : ℂ) * I) + ν)).re = -(s.re + c + ν.re) by simp]
      exact mul_le_mul_of_nonneg_left ((Complex.norm_Gamma_le_Gamma_re
        (by simpa [add_re, add_assoc] using hC ν hν)).trans_eq <| by congr 1; simp) (by positivity)
  exact ⟨C_γ, (norm_nonneg _).trans (hbd 0), hbd⟩

private lemma poly_mul_gauss_decay {C₁ B₁ C₂ B₂ : ℝ} (hC₁ : 0 ≤ C₁) (hB₁ : 0 ≤ B₁) (hC₂ : 0 ≤ C₂)
    (hB₂ : 0 < B₂) {K : ℂ} {f G : ℂ → ℂ} {s : ℂ} {c : ℝ}
    (hf : ∀ w : ℂ, w.re ∈ Icc (s.re - c) (s.re + c) → ‖f w‖ ≤ C₁ * (1 + |w.im|) ^ B₁)
    (hg : ∀ u : ℂ, |u.re| ≤ c → ‖G u‖ ≤ C₂ * Real.exp (-B₂ * u.im ^ 2)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Icc (-c) c, ∀ t : ℝ, T₀ ≤ |t| →
      ‖(f (s + ((x : ℂ) + (t : ℂ) * I)) / K) * G ((x : ℂ) + (t : ℂ) * I)‖ ≤ ε := fun ε hε ↦ by
  obtain ⟨K_r, _, hK_r⟩ := rpow_mul_exp_neg_sq_le (half_pos hB₂)
  let K₀ : ℝ := C₁ * ‖K‖⁻¹ * (1 + |s.im|) ^ B₁ * C₂ * K_r
  refine ⟨Real.sqrt (max 0 (Real.log ((K₀ + 1) / ε) / (B₂ / 2))), fun x hx t ht ↦ ?_⟩
  have hre : (s + ((x : ℂ) + (t : ℂ) * I)).re ∈ Icc (s.re - c) (s.re + c) := by
    rw [mem_Icc, show (s + ((x : ℂ) + (t : ℂ) * I)).re = s.re + x by simp]
    constructor <;> linarith [hx.1, hx.2]
  have hpow : (1 + |(s + ((x : ℂ) + (t : ℂ) * I)).im|) ^ B₁ ≤
      (1 + |s.im|) ^ B₁ * (1 + |t|) ^ B₁ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hB₁
    rw [show (s + ((x : ℂ) + (t : ℂ) * I)).im = s.im + t by simp]
    nlinarith [abs_add_le s.im t, abs_nonneg s.im, abs_nonneg t]
  have hsq : Real.log ((K₀ + 1) / ε) / (B₂ / 2) ≤ t ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) ht
    rw [← Real.sqrt_mul (le_max_left _ _), Real.sqrt_mul_self (le_max_left _ _), ← sq,
      sq_abs t] at h; exact (le_max_right _ _).trans h
  have hexp : K₀ * Real.exp (-(B₂ / 2) * t ^ 2) ≤ ε := by
    have hge : (K₀ + 1) / ε ≤ Real.exp ((B₂ / 2) * t ^ 2) :=
      (Real.exp_log (div_pos (by positivity) hε)).symm.le.trans
        (Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ (half_pos hB₂)).mp hsq))
    calc _ = K₀ * (Real.exp ((B₂ / 2) * t ^ 2))⁻¹ := by
            rw [show -(B₂ / 2) * t ^ 2 = -((B₂ / 2) * t ^ 2) by ring, Real.exp_neg]
      _ ≤ K₀ * ((K₀ + 1) / ε)⁻¹ := by gcongr
      _ ≤ (K₀ + 1) * (ε / (K₀ + 1)) := by rw [inv_div]; gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  calc ‖(f (s + ((x : ℂ) + (t : ℂ) * I)) / K) * G ((x : ℂ) + (t : ℂ) * I)‖
      = ‖f (s + ((x : ℂ) + (t : ℂ) * I))‖ * ‖K‖⁻¹ * ‖G ((x : ℂ) + (t : ℂ) * I)‖ := by
          rw [norm_mul, norm_div, div_eq_mul_inv]
    _ ≤ (C₁ * ((1 + |s.im|) ^ B₁ * (1 + |t|) ^ B₁)) * ‖K‖⁻¹ * (C₂ * Real.exp (-B₂ * t ^ 2)) := by
        gcongr; · exact (hf _ hre).trans (by gcongr)
        · simpa using hg ((x : ℂ) + (t : ℂ) * I) (by simpa using abs_le.mpr hx)
    _ = (C₁ * ‖K‖⁻¹ * (1 + |s.im|) ^ B₁ * C₂ * ((1 + |t|) ^ B₁ * Real.exp (-(B₂ / 2) * t ^ 2))) *
          Real.exp (-(B₂ / 2) * t ^ 2) := by
        rw [show Real.exp (-B₂ * t ^ 2) = Real.exp (-(B₂ / 2) * t ^ 2) *
          Real.exp (-(B₂ / 2) * t ^ 2) by rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ K₀ * Real.exp (-(B₂ / 2) * t ^ 2) := by dsimp [K₀]; gcongr; exact hK_r t
    _ ≤ ε := hexp

private lemma afe_half_boundary_integrable_and_tsum {d : AnalyticLFunctionData}
    (hG_avg : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hp : d.polarOrder = 0)
    {G : ℂ → ℂ} {c X Y : ℝ} {s : ℂ} (hc : 0 < c) (hX : 0 < X) (hY : 0 < Y)
    (hXY : X * Y = (d.conductor : ℝ)) (hs_re : 1 < s.re + c)
    (hR : ∀ μ ∈ d.gammaR, 0 < s.re + c + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < s.re + c + ν.re)
    (hG_cont : Continuous (fun t : ℝ ↦ G ((c : ℂ) + (t : ℂ) * I)))
    (hG_bd : ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧
      ∀ u : ℂ, |u.re| ≤ c → ‖G u‖ ≤ C * Real.exp (-B * u.im ^ 2)) :
    Integrable (fun t : ℝ ↦ (d.completed (s + ((c : ℂ) + (t : ℂ) * I)) /
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)) *
        G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) volume ∧
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, (d.completed (s + ((c : ℂ) + (t : ℂ) * I)) /
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)) *
        ((Real.sqrt (Y / X) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) *
        (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (d.coeff n / (n : ℂ) ^ s) * d.afeWeight G s c ((n : ℝ) / X) := by
  let W : ℝ → ℂ := fun t ↦ (d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I)) / d.gammaFactor s) *
    (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))
  have hgam_ne : ∀ t : ℝ, d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I)) ≠ 0 := fun t ↦
    gammaFactor_ne_zero_of_shifts_re_pos (fun μ hμ ↦ by simpa [add_re, add_assoc] using hR μ hμ)
      (fun ν hν ↦ by simpa [add_re, add_assoc] using hC ν hν)
  have hcont_gam : Continuous (fun t : ℝ ↦ d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I))) := by
    rw [show (fun t : ℝ ↦ d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I))) =
        fun t : ℝ ↦ (d.invGammaFactor (s + ((c : ℂ) + (t : ℂ) * I)))⁻¹ from funext fun _ ↦ by simp]
    exact Continuous.inv₀ (d.differentiable_invGammaFactor.continuous.comp (by fun_prop)) fun t h0 ↦
      hgam_ne t (by simpa [AnalyticLFunctionData.invGammaFactor_def, inv_eq_zero] using h0)
  have hden_ne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hW_cont : Continuous W := (hcont_gam.div_const _).mul (hG_cont.div (by fun_prop) hden_ne)
  obtain ⟨C_γ, hCγ0, hγ_bd⟩ := gammaFactor_vert_bound hR hC
  obtain ⟨C_G, B_G, _, hB_G, hbd_G⟩ := hG_bd
  let K_den : ℝ := if d.gammaFactor s = 0 then 1 else ‖d.gammaFactor s‖⁻¹
  have hK_den : ‖(d.gammaFactor s)⁻¹‖ ≤ K_den := by
    by_cases hs0 : d.gammaFactor s = 0 <;> simp [K_den, hs0]
  have hK0 : 0 ≤ K_den := (norm_nonneg _).trans hK_den
  have hW_int : Integrable W volume := Integrable.mono'
    ((integrable_exp_neg_mul_sq hB_G).const_mul (C_γ * K_den * C_G * c⁻¹))
    hW_cont.aestronglyMeasurable <| Eventually.of_forall fun t ↦ by
      have hG_t : ‖G ((c : ℂ) + (t : ℂ) * I)‖ ≤ C_G * Real.exp (-B_G * t ^ 2) := by
        simpa using hbd_G ((c : ℂ) + (t : ℂ) * I) (by simp [abs_of_pos hc])
      have hden_inv : ‖((c : ℂ) + (t : ℂ) * I)‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc <| by
        simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
      dsimp [W]; rw [norm_mul, norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv]
      calc (‖d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I))‖ * ‖d.gammaFactor s‖⁻¹) *
            (‖G ((c : ℂ) + (t : ℂ) * I)‖ * ‖(c : ℂ) + (t : ℂ) * I‖⁻¹) ≤
            (C_γ * K_den) * (C_G * Real.exp (-B_G * t ^ 2) * c⁻¹) :=
          mul_le_mul (mul_le_mul (hγ_bd t) (by simpa only [norm_inv] using hK_den)
            (inv_nonneg.mpr (norm_nonneg _)) hCγ0) (mul_le_mul hG_t hden_inv
            (inv_nonneg.mpr (norm_nonneg _)) (by positivity)) (by positivity) (mul_nonneg hCγ0 hK0)
        _ = _ := by ring
  have hN_ne : ((d.conductor : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.conductor.ne_zero
  have hN_split : ∀ u : ℂ, ((d.conductor : ℕ) : ℂ) ^ ((s + u) / 2) / ((d.conductor : ℕ) : ℂ) ^
      (s / 2) = ((d.conductor : ℕ) : ℂ) ^ (u / 2) := fun u ↦ by
    rw [div_eq_iff (cpow_ne_zero_iff.mpr (Or.inl hN_ne)), ← cpow_add _ _ hN_ne]; congr 1; ring
  have hint_bnd : Integrable (fun t : ℝ ↦ (d.completed (s + ((c : ℂ) + (t : ℂ) * I)) /
      (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)) *
      G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) volume := by
    let M_L : ℝ :=
      (d.conductor : ℝ) ^ (c / 2) * ∑' n : ℕ, ‖LSeries.term d.coeff ((s.re + c : ℝ) : ℂ) n‖
    have hsum := hG_avg.LSeriesSummable (s := ((s.re + c : ℝ) : ℂ)) (by simpa using hs_re)
    have hcont_c : Continuous (fun t : ℝ ↦ d.completed (s + ((c : ℂ) + (t : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        (hM.analyticAt _ (by simp [hp])).continuousAt.comp (by fun_prop)
    refine Integrable.mono' (hW_int.norm.const_mul M_L)
      (((hcont_c.div_const _).mul hG_cont).div (by fun_prop) hden_ne).aestronglyMeasurable
      (Eventually.of_forall fun t : ℝ ↦ ?_)
    let u : ℂ := (c : ℂ) + (t : ℂ) * I; have hsu : 1 < (s + u).re := by simpa [u] using hs_re
    have hL_bd :
        ‖LSeries d.coeff (s + u)‖ ≤ ∑' n : ℕ, ‖LSeries.term d.coeff ((s.re + c : ℝ) : ℂ) n‖ := by
      have hLS := hG_avg.LSeriesSummable hsu
      refine (norm_tsum_le_tsum_norm hLS.norm).trans (hLS.norm.tsum_le_tsum (fun n ↦ ?_) hsum.norm)
      rcases eq_or_ne n 0 with rfl | hn; · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
          norm_natCast_cpow (Nat.pos_of_ne_zero hn),
          norm_natCast_cpow (Nat.pos_of_ne_zero hn)]; simp [u]
    rw [show (d.completed (s + u) /
          (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)) * G u / u =
        (((d.conductor : ℕ) : ℂ) ^ (u / 2) * LSeries d.coeff (s + u)) * W t from by
      rw [hD.completed_eq (s + u) hsu]; dsimp [W]; rw [← hN_split u]; ring, norm_mul, norm_mul,
      norm_natCast_cpow d.conductor.pos, show (u / 2).re = c / 2 by simp [u]]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_bd (by positivity)) (norm_nonneg _)
  let F : ℕ → ℝ → ℂ := fun n t ↦ if n = 0 then 0
    else (d.coeff n / (n : ℂ) ^ s) * (((n : ℝ) / X : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) * W t
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    by_cases hn : n = 0; · subst hn; simp [F]
    · have hnx : 0 < (n : ℝ) / X := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hX
      rw [show F n = fun t : ℝ ↦ (((n : ℝ) / X : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
          ((d.coeff n / (n : ℂ) ^ s) * W t) from funext fun t ↦ by
        dsimp [F]; rw [ite_eq_right hn]; ring]
      exact Integrable.mono'
        ((hW_int.const_mul (d.coeff n / (n : ℂ) ^ s)).norm.const_mul (((n : ℝ) / X) ^ (-c)))
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).neg.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hnx.ne'))).aestronglyMeasurable.mul
          (hW_int.const_mul _).aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnx]; simp)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hnorm : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ =
        ‖LSeries.term d.coeff ((s.re + c : ℝ) : ℂ) n‖ * (X ^ c * ∫ t : ℝ, ‖W t‖) := fun n ↦ by
      by_cases hn : n = 0; · subst hn; simp [F]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hnx : 0 < (n : ℝ) / X := div_pos hn_pos hX
        rw [show (fun t : ℝ ↦ ‖F n t‖) = fun t : ℝ ↦ (‖d.coeff n‖ / (n : ℝ) ^ (s.re + c) * X ^ c) *
            ‖W t‖ from funext fun t ↦ by
          dsimp [F]; rw [ite_eq_right hn, norm_mul, norm_mul, norm_div,
            norm_natCast_cpow (Nat.pos_of_ne_zero hn), Complex.norm_cpow_eq_rpow_re_of_pos hnx]
          simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]
          rw [Real.div_rpow hn_pos.le hX.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hX.le,
            Real.rpow_add hn_pos]; field_simp [hn_pos.ne', hX.ne'],
          integral_const_mul, LSeries.term_of_ne_zero hn, norm_div,
          norm_natCast_cpow (Nat.pos_of_ne_zero hn), Complex.ofReal_re]; ring
    simp_rw [hnorm]
    exact (hG_avg.LSeriesSummable (s := ((s.re + c : ℝ) : ℂ))
      (by simpa using hs_re)).norm.mul_right _
  have hpt : ∀ t : ℝ, ∑' n : ℕ, F n t = (d.completed (s + ((c : ℂ) + (t : ℂ) * I)) /
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)) *
        ((Real.sqrt (Y / X) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) *
        (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) := fun t ↦ by
    let u : ℂ := (c : ℂ) + (t : ℂ) * I
    have hF_term : ∀ n : ℕ, F n t = (((d.conductor : ℕ) : ℂ) ^ (u / 2) *
        ((Real.sqrt (Y / X) : ℂ) ^ (-u)) * W t) * LSeries.term d.coeff (s + u) n := fun n ↦ by
      by_cases hn : n = 0; · subst hn; simp [F]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hy_pos : 0 < Real.sqrt (Y / X) := Real.sqrt_pos.mpr (div_pos hY hX)
        have hcp : ((d.conductor : ℕ) : ℂ) ^ (u / 2) * ((Real.sqrt (Y / X) : ℂ) ^ (-u)) *
            ((n : ℂ) ^ (-u)) = (((n : ℝ) / X : ℝ) : ℂ) ^ (-u) := by
          rw [Complex.cpow_def_of_ne_zero hN_ne,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), Complex.cpow_def_of_ne_zero
              (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hX).ne'),
            ← Complex.exp_add, ← Complex.exp_add]
          congr 1; rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log (Nat.cast_pos.mpr d.conductor.pos).le,
            ← Complex.ofReal_log hy_pos.le, ← Complex.ofReal_log hn_pos.le,
            ← Complex.ofReal_log (div_pos hn_pos hX).le]
          have hlc := congrArg (fun r : ℝ ↦ (r : ℂ) * u) (by
            rw [← hXY, Real.log_mul hX.ne' hY.ne', Real.log_sqrt (div_pos hY hX).le,
              Real.log_div hY.ne' hX.ne', Real.log_div hn_pos.ne' hX.ne']; ring :
            Real.log (d.conductor : ℝ) / 2 - Real.log (Real.sqrt (Y / X)) - Real.log (n : ℝ) =
              -Real.log ((n : ℝ) / X))
          simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.ofReal_neg] at hlc
          linear_combination hlc
        have hn_split : (n : ℂ) ^ (-(s + u)) = (n : ℂ) ^ (-s) * (n : ℂ) ^ (-u) := by
          rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]; congr 1; ring
        dsimp [F]; rw [ite_eq_right hn, LSeries.term_of_ne_zero hn,
          show d.coeff n / (n : ℂ) ^ s = d.coeff n * (n : ℂ) ^ (-s) by
            rw [Complex.cpow_neg, div_eq_mul_inv],
          show d.coeff n / (n : ℂ) ^ (s + u) = d.coeff n * (n : ℂ) ^ (-(s + u)) by
            rw [Complex.cpow_neg, div_eq_mul_inv], hn_split]
        calc _ = d.coeff n * (n : ℂ) ^ (-s) * (((d.conductor : ℕ) : ℂ) ^ (u / 2) *
                ((Real.sqrt (Y / X) : ℂ) ^ (-u)) * (n : ℂ) ^ (-u)) * W t :=
              (congrArg (fun z : ℂ ↦ d.coeff n * (n : ℂ) ^ (-s) * z * W t) hcp).symm
          _ = _ := by ring
    simp_rw [hF_term]
    rw [tsum_mul_left, ← LSeries, hD.completed_eq (s + u) (by simpa [u] using hs_re)]
    dsimp [W]; rw [← hN_split u]; ring
  refine ⟨hint_bnd, ?_⟩
  calc _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, ∑' n : ℕ, F n t := by
        congr 1; exact integral_congr_ae (Eventually.of_forall fun t ↦ (hpt t).symm)
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∑' n : ℕ, ∫ t : ℝ, F n t := by
        rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
    _ = ∑' n : ℕ, (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F n t := by rw [← tsum_mul_left]
    _ = _ := tsum_congr fun n ↦ by
        by_cases hn : n = 0; · subst hn; simp [F]
        · simp only [F, ite_eq_right hn, AnalyticLFunctionData.afeWeight_def]
          rw [show (fun t : ℝ ↦ (d.coeff n / (n : ℂ) ^ s) *
              (((n : ℝ) / X : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) * W t) = fun t : ℝ ↦
              (d.coeff n / (n : ℂ) ^ s) * ((d.gammaFactor (s + ((c : ℂ) + (t : ℂ) * I)) /
              d.gammaFactor s) * (((n : ℝ) / X : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
              (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) from funext fun _ ↦ by
            dsimp [W]; ring, integral_const_mul]; ring

end AnalyticLFunction
namespace TauCeti.LFunctions.AnalyticLFunctionData
open AnalyticLFunction
/-- **Smooth approximate functional equation** for an entire completed $L$-function card `d`. -/
theorem lFunction_eq_afe (d : AnalyticLFunctionData)
    (hG_avg : d.HasAverageCoefficientGrowth) (hD : d.HasDirichletAgreement)
    (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hp : d.polarOrder = 0) {G : ℂ → ℂ} {c X Y : ℝ} {s : ℂ}
    (hc1 : 1 < s.re + c) (hc2 : 1 < (1 - s).re + c)
    (hR : ∀ μ ∈ d.gammaR, 0 < s.re + c + μ.re) (hC : ∀ ν ∈ d.gammaC, 0 < s.re + c + ν.re)
    (hR_dual : ∀ μ ∈ d.gammaR, 0 < (1 - s).re + c + μ.re)
    (hC_dual : ∀ ν ∈ d.gammaC, 0 < (1 - s).re + c + ν.re)
    (hG_diff : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ G u)
    (hG_even : ∀ u : ℂ, G (-u) = G u) (hG_zero : G 0 = 1)
    (hG_bd : ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ u : ℂ, |u.re| ≤ c → ‖G u‖ ≤ C * Real.exp (-B * u.im ^ 2))
    (hX : 0 < X) (hY : 0 < Y) (hXY : X * Y = (d.conductor : ℝ))
    (hγs : d.gammaFactor s ≠ 0) (hγ1s : d.dual.gammaFactor (1 - s) ≠ 0) :
    lFunction d s =
      (∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (d.coeff n / (n : ℂ) ^ s) * d.afeWeight G s c ((n : ℝ) / X)) +
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
        (d.dual.gammaFactor (1 - s) / d.gammaFactor s) *
        (∑' n : ℕ, if n = 0 then (0 : ℂ) else (conj (d.coeff n) / (n : ℂ) ^ (1 - s)) *
          d.dual.afeWeight G (1 - s) c ((n : ℝ) / Y)) := by
  have hc_pos : 0 < c := by linarith [show (1 - s).re = 1 - s.re by simp]
  have hy_pos : 0 < Real.sqrt (Y / X) := Real.sqrt_pos.mpr (div_pos hY hX)
  have hN_ne : ((d.conductor : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.conductor.ne_zero
  let H : ℂ → ℂ := fun u ↦
    d.completed (s + u) / (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s)
  have hH_diff : ∀ u : ℂ, |u.re| ≤ c → DifferentiableAt ℂ H u := fun u _ ↦
    ((hM.analyticAt (s + u) (by simp [hp])).differentiableAt.comp u
      (differentiableAt_id.const_add s)).div_const _
  obtain ⟨C_dec, B_dec, hC_dec, hB_dec, hbd_dec⟩ := exists_vertical_strip_completed_poly_bound
    hG_avg hD hM hF hFO hp (a₀ := s.re - c) (a₁ := s.re + c) (by linarith)
  obtain ⟨C_G, B_G, hC_G, hB_G, hbd_G⟩ := hG_bd
  have hG_cont : Continuous (fun t : ℝ ↦ G ((c : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (hG_diff _ (by simp [abs_of_pos hc_pos])).continuousAt.comp (by fun_prop)
  have hdecay := poly_mul_gauss_decay hC_dec.le hB_dec hC_G hB_G
    (K := ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s) hbd_dec hbd_G
  have hpos := afe_half_boundary_integrable_and_tsum
    hG_avg hD hM hp hc_pos hX hY hXY hc1 hR hC hG_cont ⟨C_G, B_G, hC_G, hB_G, hbd_G⟩
  have hneg := afe_half_boundary_integrable_and_tsum hG_avg.dual hD.dual hM.dual
    (by ext z; simp [dual_polarOrder_apply, hp]) hc_pos hY hX (by rw [dual_conductor]; linarith) hc2
    (fun μ hμ ↦ by rw [dual_gammaR, Multiset.mem_map] at hμ
                   rcases hμ with ⟨μ₀, hμ₀, rfl⟩; simpa using hR_dual μ₀ hμ₀)
    (fun ν hν ↦ by rw [dual_gammaC, Multiset.mem_map] at hν
                   rcases hν with ⟨ν₀, hν₀, rfl⟩; simpa using hC_dual ν₀ hν₀)
    hG_cont ⟨C_G, B_G, hC_G, hB_G, hbd_G⟩
  let K_dual : ℂ := d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) *
    (d.dual.gammaFactor (1 - s) / d.gammaFactor s)
  have hneg_fac : ∀ t : ℝ, H (-((c : ℂ) + (t : ℂ) * I)) *
      (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      K_dual * (d.dual.completed ((1 - s) + ((c : ℂ) + (t : ℂ) * I)) /
        (((d.dual.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) * d.dual.gammaFactor (1 - s)) *
        (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) := fun t ↦ by
    let u : ℂ := (c : ℂ) + (t : ℂ) * I
    have hN_split : ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) / ((d.conductor : ℕ) : ℂ) ^
        ((1 - s) / 2) = (((d.conductor : ℕ) : ℂ) ^ (s / 2))⁻¹ := by
      rw [div_eq_iff (cpow_ne_zero_iff.mpr (Or.inl hN_ne)), eq_inv_mul_iff_mul_eq₀
        (cpow_ne_zero_iff.mpr (Or.inl hN_ne)), ← cpow_add _ _ hN_ne]; congr 1; ring
    dsimp [H, K_dual]; rw [show s + -u = s - u by ring,
      hF.completed_eq (s - u) (by simp [hp]) (by simp [hp]),
      show 1 - (s - u) = (1 - s) + u by ring]; simp only [dual_conductor]
    calc d.rootNumber * d.dual.completed (1 - s + u) /
          (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s) * (G u / u) =
        d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ (s / 2))⁻¹ *
          (d.dual.gammaFactor (1 - s) / d.gammaFactor s) * (d.dual.completed (1 - s + u) /
          d.dual.gammaFactor (1 - s)) * (G u / u) := by field_simp [hγs, hγ1s]
      _ = _ := by rw [← hN_split]; ring
  have hint_neg : Integrable (fun t : ℝ ↦ H (-((c : ℂ) + (t : ℂ) * I)) * G ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)) volume := by
    rw [show (fun t : ℝ ↦ H (-((c : ℂ) + (t : ℂ) * I)) * G ((c : ℂ) + (t : ℂ) * I) /
        ((c : ℂ) + (t : ℂ) * I)) = fun t : ℝ ↦ K_dual *
          (d.dual.completed ((1 - s) + ((c : ℂ) + (t : ℂ) * I)) / (((d.dual.conductor : ℕ) : ℂ) ^
            ((1 - s) / 2) * d.dual.gammaFactor (1 - s)) *
          G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) from
      funext fun t ↦ by rw [mul_div_assoc, hneg_fac t]; ring]; exact hneg.1.const_mul K_dual
  have hshift := symmetric_mellin_contour_shift
    hc_pos hy_pos hG_diff hH_diff hG_even hG_zero hdecay hpos.1 hint_neg
  have hH0 : H 0 = lFunction d s := by
    dsimp [H]; rw [add_zero,
      PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM
        (by simp [hp]),
      show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, invGammaFactor_def,
      div_eq_mul_inv, mul_inv]; ring
  have hsqrt_inv : ∀ u : ℂ, (Real.sqrt (Y / X) : ℂ) ^ u =
      (Real.sqrt (X / Y) : ℂ) ^ (-u) := fun u ↦ by
    have hy2 : 0 < Real.sqrt (X / Y) := Real.sqrt_pos.mpr (div_pos hX hY)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy2.ne'),
      ← Complex.ofReal_log hy_pos.le, ← Complex.ofReal_log hy2.le]
    congr 1; rw [show Real.log (Real.sqrt (Y / X)) = -Real.log (Real.sqrt (X / Y)) by
      rw [Real.log_sqrt (div_pos hY hX).le, Real.log_sqrt (div_pos hX hY).le,
        Real.log_div hY.ne' hX.ne', Real.log_div hX.ne' hY.ne']; ring, Complex.ofReal_neg]; ring
  have hneg_rew : (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, H (-((c : ℂ) + (t : ℂ) * I)) *
      (Real.sqrt (Y / X) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) =
      K_dual * (∑' n : ℕ, if n = 0 then (0 : ℂ) else (conj (d.coeff n) / (n : ℂ) ^ (1 - s)) *
        d.dual.afeWeight G (1 - s) c ((n : ℝ) / Y)) := by
    have hint_eq : (∫ t : ℝ, H (-((c : ℂ) + (t : ℂ) * I)) *
        (Real.sqrt (Y / X) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
        (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) =
        K_dual * (∫ t : ℝ, (d.dual.completed ((1 - s) + ((c : ℂ) + (t : ℂ) * I)) /
          (((d.dual.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) * d.dual.gammaFactor (1 - s))) *
          ((Real.sqrt (X / Y) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) *
          (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [show H (-((c : ℂ) + (t : ℂ) * I)) *
          (Real.sqrt (Y / X) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
          (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) = (H (-((c : ℂ) + (t : ℂ) * I)) *
          (G ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))) *
          (Real.sqrt (X / Y) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) by
        rw [hsqrt_inv]; ring, hneg_fac t]; ring
    rw [hint_eq, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ K_dual, mul_assoc, hneg.2]
    simp only [dual_coeff]
  rw [hH0, hpos.2, hneg_rew] at hshift; exact hshift.symm
end TauCeti.LFunctions.AnalyticLFunctionData

namespace AnalyticLFunction
open TauCeti.LFunctions
/-- Nontrivial Gaussian-smoothed AFE witness for any even nonprincipal primitive Dirichlet
character $\chi$ modulo $q$ with $G(u) = e^{u^2}$ at $s = 1 / 2$, $c = 1$, $X = Y = \sqrt{q}$. -/
theorem dirichletData_lFunction_half_eq_afe_exp_sq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (heven : χ.Even)
    (hFO : (dirichletData χ hχ).IsFiniteOrder) :
    lFunction (dirichletData χ hχ) (1 / 2) =
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else (χ n / (n : ℂ) ^ (1 / 2 : ℂ)) *
        (dirichletData χ hχ).afeWeight (fun u ↦ Complex.exp (u ^ 2)) (1 / 2) 1
          ((n : ℝ) / Real.sqrt q)) +
      χ.rootNumber * (∑' n : ℕ, if n = 0 then (0 : ℂ) else (conj (χ n) / (n : ℂ) ^ (1 / 2 : ℂ)) *
        (dirichletData χ hχ).dual.afeWeight (fun u ↦ Complex.exp (u ^ 2))
          (1 / 2) 1 ((n : ℝ) / Real.sqrt q)) := by
  set d := dirichletData χ hχ; have h12 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  have hμ0 : d.gammaR = {0} := by rw [dirichletData_gammaR, ite_eq_left heven]
  have hR : ∀ μ ∈ d.gammaR, 0 < (1 / 2 : ℂ).re + 1 + μ.re := fun μ hμ ↦ by
    rw [hμ0, Multiset.mem_singleton] at hμ; subst hμ; norm_num
  have hC : ∀ ν ∈ d.gammaC, 0 < (1 / 2 : ℂ).re + 1 + ν.re := fun ν hν ↦ by
    simp [d, dirichletData_gammaC] at hν
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hX := Real.sqrt_pos.mpr hq_pos
  have hγs : d.gammaFactor (1 / 2) ≠ 0 := gammaFactor_ne_zero_of_shifts_re_pos
    (fun μ hμ ↦ by rw [hμ0, Multiset.mem_singleton] at hμ; subst hμ; norm_num)
    (fun ν hν ↦ by simp [d, dirichletData_gammaC] at hν)
  have hgam_eq : d.dual.gammaFactor (1 - 1 / 2) = d.gammaFactor (1 / 2) := by
    rw [h12, AnalyticLFunctionData.gammaFactor_def, AnalyticLFunctionData.gammaFactor_def,
      AnalyticLFunctionData.dual_gammaR, AnalyticLFunctionData.dual_gammaC, hμ0]
    simp [d, dirichletData_gammaC]
  have hafe := d.lFunction_eq_afe (dirichletData_hasAverageCoefficientGrowth χ hχ)
    (dirichletData_hasDirichletAgreement χ hχ) (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_hasFunctionalEquation χ hχ) hFO (dirichletData_polarOrder_eq_zero χ hχ hne)
    (G := fun u ↦ Complex.exp (u ^ 2)) (c := 1) (X := Real.sqrt q) (Y := Real.sqrt q)
    (s := 1 / 2) (by norm_num) (by norm_num) hR hC
    (fun μ hμ ↦ by have := hR μ hμ; norm_num at this ⊢; exact this)
    (fun ν hν ↦ by have := hC ν hν; norm_num at this ⊢; exact this)
    (fun u _ ↦ (differentiableAt_id.pow 2).cexp) (fun u ↦ by simp) (by simp)
    ⟨Real.exp 1, 1, (Real.exp_pos 1).le, zero_lt_one, fun u hu ↦ by
      rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; have h := abs_le.mp hu
      rw [show (u ^ 2).re = u.re ^ 2 - u.im ^ 2 by rw [sq, Complex.mul_re]; ring]; nlinarith⟩
    hX hX (by rw [Real.mul_self_sqrt hq_pos.le, dirichletData_conductor]; rfl) hγs (hgam_eq ▸ hγs)
  rw [show ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - 1 / 2) = 1 by simp, hgam_eq, div_self hγs,
    mul_one, mul_one, h12, dirichletData_rootNumber] at hafe
  rw [hafe]; congr 1
  · exact tsum_congr fun n ↦ by rcases eq_or_ne n 0 with rfl | hn <;>
      simp [d, dirichletData_coeff_of_ne_zero, *]
  · congr 1; exact tsum_congr fun n ↦ by rcases eq_or_ne n 0 with rfl | hn <;>
      simp [d, dirichletData_coeff_of_ne_zero, *]

/-- Critical-line growth exponent `θ ≥ 0` relative to `d.analyticConductorAt (1 / 2 + t * I)`. -/
def HasCriticalLineExponent (ℱ : Set AnalyticLFunctionData) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ d ∈ ℱ, d.polarOrder = 0 → ∀ t : ℝ,
    ‖lFunction d ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      C * (d.analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (θ + ε)

theorem hasCriticalLineExponent_def (ℱ : Set AnalyticLFunctionData) (θ : ℝ) :
    HasCriticalLineExponent ℱ θ ↔ 0 ≤ θ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ d ∈ ℱ, d.polarOrder = 0 → ∀ t : ℝ, ‖lFunction d ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        C * (d.analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (θ + ε) := Iff.rfl

/-- Monotonicity of critical-line growth exponents. -/
theorem HasCriticalLineExponent.mono {ℱ : Set AnalyticLFunctionData}
    {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) (h : HasCriticalLineExponent ℱ θ₁) :
    HasCriticalLineExponent ℱ θ₂ := by
  refine ⟨h.1.trans h12, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbd⟩ := h.2 ε hε
  exact ⟨C, hC, fun d hd hp t ↦ (hbd d hd hp t).trans <| by
    have hq1 := d.one_le_analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I); gcongr⟩

/-- Product inheritance for `HasCriticalLineExponent`. -/
theorem HasCriticalLineExponent.mul {ℱ₁ ℱ₂ : Set AnalyticLFunctionData} {θ₁ θ₂ : ℝ}
    (hM₁ : ∀ d ∈ ℱ₁, d.HasMeromorphicContinuation) (hM₂ : ∀ d ∈ ℱ₂, d.HasMeromorphicContinuation)
    (h₁ : HasCriticalLineExponent ℱ₁ θ₁) (h₂ : HasCriticalLineExponent ℱ₂ θ₂) :
    HasCriticalLineExponent
      {d | ∃ d₁ ∈ ℱ₁, ∃ d₂ ∈ ℱ₂, d = d₁ * d₂ ∧ d₁.polarOrder = 0 ∧ d₂.polarOrder = 0}
      (max θ₁ θ₂) := by
  refine ⟨le_max_of_le_left h₁.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, hbd₁⟩ := h₁.2 ε hε; obtain ⟨C₂, hC₂, hbd₂⟩ := h₂.2 ε hε
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun d ⟨d₁, hd₁, d₂, hd₂, heq, hp₁, hp₂⟩ _ t ↦ ?_⟩
  subst heq; let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  rw [AnalyticLFunctionData.lFunction_mul_apply_of_analyticAt (hM₁ d₁ hd₁) (hM₂ d₂ hd₂)
      (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
        (hM₁ d₁ hd₁) (by simp [hp₁]))
      (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
        (hM₂ d₂ hd₂) (by simp [hp₂])),
    norm_mul, AnalyticLFunctionData.analyticConductorAt_mul,
    Real.mul_rpow (d₁.analyticConductorAt_pos s).le (d₂.analyticConductorAt_pos s).le]
  have hq₁ := d₁.one_le_analyticConductorAt s; have hq₂ := d₂.one_le_analyticConductorAt s
  calc _ ≤ (C₁ * (d₁.analyticConductorAt s) ^ (θ₁ + ε)) *
          (C₂ * (d₂.analyticConductorAt s) ^ (θ₂ + ε)) :=
        mul_le_mul (hbd₁ d₁ hd₁ hp₁ t) (hbd₂ d₂ hd₂ hp₂ t) (norm_nonneg _) (by positivity)
    _ ≤ _ := by rw [mul_mul_mul_comm]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- A family `ℱ` is subconvex if it admits a critical-line growth exponent `θ < 1 / 4`. -/
def IsSubconvexFamily (ℱ : Set AnalyticLFunctionData) : Prop :=
  ∃ θ : ℝ, θ < 1 / 4 ∧ HasCriticalLineExponent ℱ θ

/-- Product inheritance for `IsSubconvexFamily`. -/
theorem IsSubconvexFamily.mul {ℱ₁ ℱ₂ : Set AnalyticLFunctionData}
    (hM₁ : ∀ d ∈ ℱ₁, d.HasMeromorphicContinuation) (hM₂ : ∀ d ∈ ℱ₂, d.HasMeromorphicContinuation)
    (h₁ : IsSubconvexFamily ℱ₁) (h₂ : IsSubconvexFamily ℱ₂) :
    IsSubconvexFamily
      {d | ∃ d₁ ∈ ℱ₁, ∃ d₂ ∈ ℱ₂, d = d₁ * d₂ ∧ d₁.polarOrder = 0 ∧ d₂.polarOrder = 0} := by
  obtain ⟨θ₁, hθ₁, hc₁⟩ := h₁; obtain ⟨θ₂, hθ₂, hc₂⟩ := h₂
  exact ⟨max θ₁ θ₂, max_lt hθ₁ hθ₂, hc₁.mul hM₁ hM₂ hc₂⟩

private lemma isFiniteOrder_lFunction_of_polarOrder_eq_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (hFO : d.IsFiniteOrder) (hp : d.polarOrder = 0) :
    TauCeti.IsFiniteOrder (lFunction d) := by
  have hN : TauCeti.IsFiniteOrder (fun s : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) := by
    have hpos : (0 : ℝ) < d.conductor := Nat.cast_pos.mpr d.conductor.pos
    rw [show (fun s : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) = fun s : ℂ ↦
        Complex.exp ((-((Real.log d.conductor : ℝ) : ℂ) / 2) * s) from funext fun s ↦ by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
        Complex.ofReal_log hpos.le]; congr 1; ring]
    exact (TauCeti.orderLE_cexp_mul _).isFiniteOrder
  have hm : ∀ (m : Multiset ℂ) (f : ℂ → ℂ), (∀ μ ∈ m, TauCeti.IsFiniteOrder (fun s ↦ f (s + μ))) →
      TauCeti.IsFiniteOrder (fun s ↦ (m.map fun μ ↦ f (s + μ)).prod) := fun m f hf ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons μ m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (hf μ (Multiset.mem_cons_self _ _)).mul
        (ih fun ν hν ↦ hf ν (Multiset.mem_cons_of_mem hν))
  have hR := (TauCeti.orderLE_one_of_norm_le_exp_mul_log
    Complex.norm_inv_Gammaℝ_le_exp_mul_log).isFiniteOrder
  have hC := (TauCeti.orderLE_one_of_norm_le_exp_mul_log
    Complex.norm_inv_Gammaℂ_le_exp_mul_log).isFiniteOrder
  have hinvG : TauCeti.IsFiniteOrder d.invGammaFactor := by
    rw [funext d.invGammaFactor_eq_prod]
    exact (hm d.gammaR (fun z ↦ (Complex.Gammaℝ z)⁻¹) fun μ _ ↦ by
        simpa using hR.comp_mul_add 1 μ).mul
      (hm d.gammaC (fun z ↦ (Complex.Gammaℂ z)⁻¹) fun ν _ ↦ by simpa using hC.comp_mul_add 1 ν)
  rw [show lFunction d = fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
      d.entireCompletion s from funext fun s ↦ by
    rw [PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM
        (by simp [hp]),
      hM.entireCompletion_eq (by simp [hp]), AnalyticLFunctionData.polarPolynomial_eval, hp]; simp]
  exact (hN.mul hinvG).mul hFO

/-- General vertical-strip Phragmén–Lindelöf interpolation for entire finite-order functions. -/
theorem phragmen_lindelof_convexity_strip {σ₁ σ₂ M₁ M₂ α : ℝ}
    (hσ : σ₁ < σ₂) (hα : 0 ≤ α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C > 0, ∀ {L : ℂ → ℂ} {Q : ℝ}, 1 ≤ Q → Differentiable ℂ L → TauCeti.IsFiniteOrder L →
      (∀ t : ℝ, ‖L ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (Q * (1 + |t|)) ^ α) →
      (∀ t : ℝ, ‖L ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂) → ∀ s : ℂ, s.re ∈ Icc σ₁ σ₂ →
        ‖L s‖ ≤ C * (Q * (1 + |s.im|)) ^ (α * (σ₂ - s.re) / (σ₂ - σ₁)) := by
  obtain ⟨Kα, _, hgauss⟩ := rpow_mul_exp_neg_sq_le zero_lt_one
  let B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2); let C : ℝ := max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) + 1
  refine ⟨C, by positivity, fun {L Q} hQ1 hL hord h₁ h₂ s hs ↦ ?_⟩
  let t₀ : ℝ := s.im; let R₁ : ℝ := 1 + |t₀|; have hR₁0 : 0 < R₁ := by dsimp [R₁]; positivity
  have hR₀ : 0 < Q * R₁ := mul_pos (by linarith) hR₁0
  let q_exp : ℂ → ℂ := fun w ↦ -(α : ℂ) * ((σ₂ : ℂ) - w) / ((σ₂ : ℂ) - (σ₁ : ℂ))
  let F : ℂ → ℂ := fun w ↦
    L w * Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * ((Q * R₁ : ℝ) : ℂ) ^ (q_exp w)
  have hF_diff : Differentiable ℂ F := (hL.mul ((differentiable_id.sub_const _).pow 2).cexp).mul
    (Differentiable.const_cpow (((differentiable_const (-(α : ℂ))).mul ((differentiable_const
      (σ₂ : ℂ)).sub differentiable_id)).div_const _) (Or.inl (ofReal_ne_zero.mpr hR₀.ne')))
  have hnorm_Rpow : ∀ w : ℂ, ‖((Q * R₁ : ℝ) : ℂ) ^ (q_exp w)‖ =
      (Q * R₁) ^ (-α * (σ₂ - w.re) / (σ₂ - σ₁)) := fun w ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR₀]; dsimp [q_exp]
    rw [show ((σ₂ : ℂ) - (σ₁ : ℂ)) = ((σ₂ - σ₁ : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul, sub_zero]
  have hnorm_exp : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w ↦ by
    rw [Complex.norm_exp]; congr 1
    simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hF_ord : ∃ A B₀ : ℝ, F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A)) := by
    obtain ⟨A, hA⟩ := TauCeti.isFiniteOrder_def.mp hord
    refine ⟨A + 1, 1, (Asymptotics.IsBigO.of_bound (Real.exp B) ?_).trans
      (by simpa only [one_mul] using (hA.isBigO (by linarith : A < A + 1)).mono inf_le_left)⟩
    rw [Filter.eventually_inf_principal]; refine Eventually.of_forall fun w hw ↦ ?_
    have hre_sq : w.re ^ 2 ≤ B := by
      rcases le_total w.re 0 with _ | _
      · exact (by nlinarith [hw.1] : w.re ^ 2 ≤ σ₁ ^ 2).trans (le_max_left _ _)
      · exact (by nlinarith [hw.2] : w.re ^ 2 ≤ σ₂ ^ 2).trans (le_max_right _ _)
    have hR_bd : ‖((Q * R₁ : ℝ) : ℂ) ^ (q_exp w)‖ ≤ 1 := by
      rw [hnorm_Rpow]; refine Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le
        hQ1 (by dsimp [R₁]; linarith [abs_nonneg t₀])) ?_
      have : 0 ≤ α * (σ₂ - w.re) / (σ₂ - σ₁) :=
        div_nonneg (mul_nonneg hα (by linarith [hw.2])) (sub_pos.mpr hσ).le
      linarith [show -α * (σ₂ - w.re) / (σ₂ - σ₁) = -(α * (σ₂ - w.re) / (σ₂ - σ₁)) by ring]
    dsimp [F]; rw [norm_mul, norm_mul, mul_comm (Real.exp B)]
    calc _ ≤ ‖L w‖ * Real.exp B * 1 := by
          gcongr; rw [hnorm_exp]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
      _ = _ := mul_one _
  have hleft : ∀ w : ℂ, w.re = σ₁ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hLw : ‖L w‖ ≤ M₁ * (Q * (1 + |w.im|)) ^ α := by
      simpa [show (σ₁ : ℂ) + (w.im : ℂ) * I = w from Complex.ext (by simp [hw]) (by simp)]
        using h₁ w.im
    have hpow_ratio : (1 + |w.im|) ^ α * R₁ ^ (-α) ≤ (1 + |w.im - t₀|) ^ α := by
      rw [Real.rpow_neg hR₁0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR₁0 α),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      refine Real.rpow_le_rpow (by positivity) ?_ hα
      have htri : |w.im| ≤ |t₀| + |w.im - t₀| := by simpa using abs_add_le t₀ (w.im - t₀)
      dsimp [R₁]; nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]
    dsimp [F]; rw [norm_mul, norm_mul, hnorm_Rpow, hw,
      show -α * (σ₂ - σ₁) / (σ₂ - σ₁) = -α by field_simp [(sub_pos.mpr hσ).ne'],
      Real.mul_rpow (by linarith) hR₁0.le, hnorm_exp, hw]
    calc _ ≤ (M₁ * (Q * (1 + |w.im|)) ^ α) * (Real.exp B * Real.exp (-1 * (w.im - t₀) ^ 2)) *
            (Q ^ (-α) * R₁ ^ (-α)) := by
          gcongr; rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [le_max_left (σ₁ ^ 2) (σ₂ ^ 2)])
      _ = M₁ * Real.exp B * (Q ^ α * Q ^ (-α)) * (((1 + |w.im|) ^ α * R₁ ^ (-α)) *
            Real.exp (-1 * (w.im - t₀) ^ 2)) := by
          rw [Real.mul_rpow (by linarith) (by positivity)]; ring
      _ ≤ M₁ * Real.exp B * Kα := by
          rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow_ratio
            (Real.exp_pos _).le).trans (hgauss (w.im - t₀))) (by positivity)
      _ ≤ C := by dsimp [C]; linarith [le_max_left (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hLw : ‖L w‖ ≤ M₂ := by
      simpa [show (σ₂ : ℂ) + (w.im : ℂ) * I = w from Complex.ext (by simp [hw]) (by simp)]
        using h₂ w.im
    have hexp_b : Real.exp (σ₂ ^ 2 - (w.im - t₀) ^ 2) ≤ Real.exp B := Real.exp_le_exp.mpr
      (by linarith [le_max_right (σ₁ ^ 2) (σ₂ ^ 2), sq_nonneg (w.im - t₀)])
    dsimp [F]; rw [norm_mul, norm_mul, hnorm_Rpow, hw, sub_self, mul_zero, zero_div,
      Real.rpow_zero, mul_one, hnorm_exp, hw]
    exact (mul_le_mul hLw hexp_b (Real.exp_pos _).le hM₂).trans
      (by dsimp [C]; linarith [le_max_right (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)])
  have hstrip := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    hσ hF_diff.diffContOnCl hF_ord hleft hright hs
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * I) ^ 2)‖ := by
    rw [hnorm_exp]; dsimp [t₀]; rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]
    exact sq_nonneg s.re
  dsimp [F] at hstrip; rw [norm_mul, norm_mul, hnorm_Rpow] at hstrip
  have hL_mul : ‖L s‖ * (Q * R₁) ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) ≤ C :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hexp_s)
      (Real.rpow_nonneg hR₀.le _)).trans (by
      simpa only [show -α * (σ₂ - s.re) / (σ₂ - σ₁) = -(α * (σ₂ - s.re) / (σ₂ - σ₁)) by ring]
        using hstrip)
  dsimp [R₁, t₀] at hL_mul
  rwa [Real.rpow_neg hR₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR₀ _)] at hL_mul
end AnalyticLFunction

namespace TauCeti.LFunctions.AnalyticLFunctionData
open AnalyticLFunction
/-- **General vertical-strip Phragmén–Lindelöf convexity bound** for entire completed $L$-function
cards `d` (`d.polarOrder = 0`). -/
theorem norm_lFunction_half_add_mul_I_le_convexity
    (d : AnalyticLFunctionData) (hM : d.HasMeromorphicContinuation) (hF : d.HasFunctionalEquation)
    (hFO : d.IsFiniteOrder) (hp : d.polarOrder = 0) {η M_R C_γ M_sh : ℝ}
    (hη0 : 0 < η) (hM_R : 0 ≤ M_R) (hC_γ : 0 ≤ C_γ) (hM_sh : 0 ≤ M_sh)
    (hR_sh : ∀ μ ∈ d.gammaR, ‖μ‖ ≤ M_sh) (hC_sh : ∀ ν ∈ d.gammaC, ‖ν‖ ≤ M_sh)
    (hbd_right : ∀ y : ℝ, ‖lFunction d (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_R)
    (hbd_dual : ∀ y : ℝ, ‖lFunction d.dual (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_R)
    (hγ_ne : ∀ y : ℝ, d.dual.gammaFactor (1 - (((-η : ℝ) : ℂ) + (y : ℂ) * I)) ≠ 0)
    (hγ_ratio : ∀ y : ℝ, ‖d.invGammaFactor (((-η : ℝ) : ℂ) + (y : ℂ) * I) *
        d.dual.gammaFactor (1 - (((-η : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      C_γ * (1 + |y|) ^ ((d.degree : ℝ) * (1 / 2 + η))) :
    ∃ C > 0, ∀ t : ℝ, ‖lFunction d ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      C * (d.analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (1 / 4 + η / 2) := by
  have hN1 : (1 : ℝ) ≤ (d.conductor : ℝ) := by exact_mod_cast d.conductor.pos
  obtain ⟨C₀, hC₀, hPL⟩ := phragmen_lindelof_convexity_strip (σ₁ := -η) (σ₂ := 1 + η)
    (M₁ := C_γ * M_R * (d.conductor : ℝ) ^ (1 / 2 + η)) (M₂ := M_R)
    (α := (d.degree : ℝ) * (1 / 2 + η)) (by linarith) (by positivity) (by positivity) hM_R
  have hleft : ∀ y : ℝ, ‖lFunction d ((-η : ℂ) + (y : ℂ) * I)‖ ≤
      (C_γ * M_R * (d.conductor : ℝ) ^ (1 / 2 + η)) *
        (1 * (1 + |y|)) ^ ((d.degree : ℝ) * (1 / 2 + η)) := fun y ↦ by
    set w : ℂ := (-η : ℂ) + (y : ℂ) * I
    rw [PaperLib.LSeries.HasFunctionalEquation.lFunction_eq_mul_dual_lFunction_one_sub
        hF hM (by simp [hp]) (by simpa only [Complex.ofReal_neg] using hγ_ne y),
      show d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - w) *
        d.invGammaFactor w * d.dual.gammaFactor (1 - w) * lFunction d.dual (1 - w) =
        d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - w) *
          (d.invGammaFactor w * d.dual.gammaFactor (1 - w)) * lFunction d.dual (1 - w) by ring,
      norm_mul, norm_mul, norm_mul, hF.norm_rootNumber, one_mul, one_mul,
      norm_natCast_cpow d.conductor.pos, show ((1 : ℂ) / 2 - w).re = 1 / 2 + η by simp [w]]
    calc _ ≤ (d.conductor : ℝ) ^ (1 / 2 + η) * (C_γ * (1 + |y|) ^ ((d.degree : ℝ) *
            (1 / 2 + η))) * M_R := by
          gcongr; · simpa only [Complex.ofReal_neg] using hγ_ratio y
          · rw [show 1 - w = (((1 + η : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) by
              apply Complex.ext <;> simp [w]]
            simpa only [abs_neg] using hbd_dual (-y)
      _ = _ := by ring
  let K_cond : ℝ := (M_sh + 2) ^ d.degree; have hK_pos : 0 < K_cond := pow_pos (by linarith) _
  refine ⟨C₀ * K_cond ^ (1 / 4 + η / 2), mul_pos hC₀ (Real.rpow_pos_of_pos hK_pos _), fun t ↦ ?_⟩
  have hmid := hPL le_rfl
    (fun z ↦ (PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
      hM (by simp [hp])).differentiableAt)
    (isFiniteOrder_lFunction_of_polarOrder_eq_zero hM hFO hp)
    (fun y ↦ by simpa using hleft y) hbd_right ((1 / 2 : ℂ) + (t : ℂ) * I)
    ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hmid_exp : ((d.degree : ℝ) * (1 / 2 + η)) * (1 + η - ((1 / 2 : ℂ) + (t : ℂ) * I).re) /
      (1 + η - -η) = (d.degree : ℝ) * (1 / 4 + η / 2) := by
    rw [show ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 by simp]
    have hden0 : (1 + η - -η : ℝ) ≠ 0 := by linarith
    field_simp [hden0]; ring
  rw [hmid_exp, show |((1 / 2 : ℂ) + (t : ℂ) * I).im| = |t| by simp, one_mul,
    Real.rpow_mul (by positivity)] at hmid
  have hcm := d.conductor_mul_height_pow_le hM_sh hR_sh hC_sh ((1 / 2 : ℂ) + (t : ℂ) * I)
  rw [show |((1 / 2 : ℂ) + (t : ℂ) * I).im| = |t| by simp] at hcm
  have hpow_le : (1 + |t|) ^ (d.degree : ℝ) ≤
      K_cond * d.analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    rw [Real.rpow_natCast]
    exact ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (le_mul_of_one_le_left (by positivity) hN1)).trans hcm
  calc _ ≤ C₀ * ((1 + |t|) ^ (d.degree : ℝ)) ^ (1 / 4 + η / 2) := hmid
    _ ≤ C₀ * (K_cond * d.analyticConductorAt
          ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (1 / 4 + η / 2) := by gcongr
    _ = _ := by rw [Real.mul_rpow hK_pos.le (d.analyticConductorAt_pos _).le]; ring
end TauCeti.LFunctions.AnalyticLFunctionData

namespace AnalyticLFunction
open TauCeti.LFunctions
/-- **Even primitive Dirichlet convexity family**: $\theta = 1 / 4$ under standard Lean axioms. -/
theorem hasCriticalLineExponent_even_dirichlet_one_fourth :
    HasCriticalLineExponent
      {d | ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive),
        χ ≠ 1 ∧ χ.Even ∧ d = dirichletData χ hχ} (1 / 4) := by
  refine ⟨by norm_num, fun ε hε ↦ ?_⟩; let η : ℝ := min ε 1
  obtain ⟨C, hC, hbd⟩ := DirichletCharacter.exists_norm_LFunction_half_add_mul_I_le_of_even
    (lt_min hε zero_lt_one) (min_le_right ε 1)
  refine ⟨2 * C, by positivity, fun d ⟨q, _, χ, hχ, hne, he, hd⟩ _ t ↦ ?_⟩; subst hd
  have h1 := hbd χ hχ hne he t; rw [← PaperLib.LSeries.dirichletData_lFunction_eq χ hχ hne] at h1
  have hcond := (dirichletData χ hχ).conductor_mul_height_pow_le (M := 0) le_rfl
    (fun μ hμ ↦ by
      rw [dirichletData_gammaR, ite_eq_left he, Multiset.mem_singleton] at hμ; simp [hμ])
    (fun ν hν ↦ by simp [dirichletData_gammaC] at hν) ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hdeg1 : (dirichletData χ hχ).degree = 1 := by
    simp [AnalyticLFunctionData.degree_def, dirichletData_gammaR, ite_eq_left he,
      dirichletData_gammaC]
  rw [hdeg1, pow_one, pow_one, dirichletData_conductor, PNat.mk_coe, zero_add,
    show |((1 / 2 : ℂ) + (t : ℂ) * I).im| = |t| by simp] at hcond
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h2 : (q : ℝ) * (1 + |t|) ≤
      2 * (dirichletData χ hχ).analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le).trans hcond
  have hcond1 := (dirichletData χ hχ).one_le_analyticConductorAt ((1 / 2 : ℂ) + (t : ℂ) * I)
  have h2pow : (2 : ℝ) ^ (1 / 4 + η / 2) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith [min_le_right ε 1] : 1 / 4 + η / 2 ≤ 1)
  calc _ ≤ C * (q : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2) := h1
    _ = C * ((q : ℝ) * (1 + |t|)) ^ (1 / 4 + η / 2) := by
        rw [Real.mul_rpow hq_pos.le (by positivity)]; ring
    _ ≤ C * (2 * (dirichletData χ hχ).analyticConductorAt
          ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (1 / 4 + η / 2) := by gcongr
    _ = (2 ^ (1 / 4 + η / 2) * C) * ((dirichletData χ hχ).analyticConductorAt
          ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ (1 / 4 + η / 2) := by
        rw [Real.mul_rpow zero_le_two (by linarith)]; ring
    _ ≤ _ := by gcongr; linarith [min_le_left ε 1]

/-- Classical logarithmic zero-free region for `riemannZeta`. -/
theorem exists_classical_zeta_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨c, α, hc, _, hα1, hzf⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  refine ⟨c, hc, fun s hs ↦ hzf s ?_⟩
  have hlog1 : 1 ≤ Real.log (|s.im| + 3) := (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg s.im]))
  have hpow : (Real.log (|s.im| + 3)) ^ α ≤ Real.log (|s.im| + 3) :=
    (Real.rpow_le_rpow_of_exponent_le hlog1 hα1.le).trans_eq (Real.rpow_one _)
  linarith [div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (by linarith) α) hpow]

/-- Nonvanishing of Selberg-class $L$-functions on $\mathrm{Re}(s) > 1$. -/
theorem selbergClass_ne_zero_of_one_lt_re {F : SelbergClass.SelbergLFunction}
    (hF : F.IsSelbergClass) {s : ℂ} (hs : 1 < s.re) : F.funVal s ≠ 0 :=
  hF.funVal_ne_zero_of_one_lt_re hs

/-- Zero-free region for prime-power Dirichlet $L$-functions without exceptional zeros. -/
theorem dirichlet_primePow_zero_free_region {p : ℕ} (hp : p.Prime) :
    ∃ γ₀ : ℕ, 1 ≤ γ₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ A₀ ≤ 1 ∧ ∀ (γ : ℕ), γ₀ ≤ γ →
      let q : ℕ := p ^ γ
      let η_q : ℝ := A₀ / ((Real.log (q : ℝ)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (q : ℝ))) ^ (1 / 3 : ℝ))
      let T_q : ℝ := Real.exp ((Real.log (q : ℝ)) ^ (7 / 8 : ℝ))
      ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ s : ℂ, 1 - η_q < s.re → |s.im| ≤ T_q → χ.LFunction s ≠ 0 :=
  DirichletCharacter.exists_primePow_zero_free_region hp
end AnalyticLFunction

namespace CircleMethod
open Finset
/-- Divisor-averaged smooth $\delta$-symbol weight $W_\beta(q)$. -/
noncomputable def smoothDeltaWeight (β : ℕ → ℂ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else ∑' m : ℕ, if q ∣ m ∧ 0 < m then β m / (m : ℂ) else 0

theorem smoothDeltaWeight_def (β : ℕ → ℂ) (q : ℕ) : smoothDeltaWeight β q =
    if q = 0 then 0 else ∑' m : ℕ, if q ∣ m ∧ 0 < m then β m / (m : ℂ) else 0 := rfl

@[simp, grind =] theorem smoothDeltaWeight_zero (β : ℕ → ℂ) :
    smoothDeltaWeight β 0 = 0 := by rw [smoothDeltaWeight_def, ite_eq_left rfl]

/-- Finite-sum evaluation of `smoothDeltaWeight` on a finite support superset `S`. -/
theorem smoothDeltaWeight_eq_sum_of_supp_subset {β : ℕ → ℂ} {S : Finset ℕ} (hS0 : 0 ∉ S)
    (hsupp : ∀ m : ℕ, m ∉ S → β m = 0) {q : ℕ} (hq : q ≠ 0) :
    smoothDeltaWeight β q = ∑ m ∈ S.filter (q ∣ ·), β m / (m : ℂ) := by
  rw [smoothDeltaWeight_def, ite_eq_right hq, tsum_eq_sum (s := S.filter (q ∣ ·))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_filter] at hm
    rw [ite_eq_left ⟨hm.2, Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ hm.1)⟩]
  · intro m hm; by_cases hqm : q ∣ m ∧ 0 < m
    · simp [hqm, hsupp m fun hmem ↦ hm (Finset.mem_filter.mpr ⟨hmem, hqm.1⟩)]
    · simp [hqm]

/-- **Smooth Ramanujan $\delta$-symbol identity**: $\sum_{q = 1}^{\infty} c_q(n)\,W_\beta(q) =
\delta_{n, 0}$ for $|n| < Q$. -/
theorem tsum_ramanujanSum_mul_smoothDeltaWeight {Q : ℕ} {β : ℕ → ℂ}
    (hfin : (Function.support β).Finite) (hsupp : ∀ m : ℕ, m < Q → β m = 0)
    (hnorm : ∑' m : ℕ, β m = 1) {n : ℤ} (hn : |n| < (Q : ℤ)) :
    (∑' q : ℕ, if q = 0 then (0 : ℂ) else (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) *
      smoothDeltaWeight β q) = if n = 0 then 1 else 0 := by
  classical
  have hQ : 1 ≤ Q := by have := abs_nonneg n; omega
  let S : Finset ℕ := hfin.toFinset
  have hS_ge : ∀ m ∈ S, Q ≤ m := fun m hm ↦ by
    by_contra hlt; exact absurd (hsupp m (Nat.lt_of_not_le hlt)) (by simpa [S] using hm)
  have hS0 : 0 ∉ S := fun h0 ↦ by linarith [hS_ge 0 h0]
  have hsuppS : ∀ m : ℕ, m ∉ S → β m = 0 := fun m hm ↦ by simpa [S] using hm
  let M : ℕ := S.sup id + 1
  have hm_le_M : ∀ m ∈ S, m ≤ M := fun m hm ↦ (Finset.le_sup (f := id) hm).trans (Nat.le_succ _)
  have hW_zero : ∀ q : ℕ, M < q → smoothDeltaWeight β q = 0 := fun q hq ↦ by
    rw [smoothDeltaWeight_eq_sum_of_supp_subset hS0 hsuppS (by omega)]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_filter] at hm
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ hm.1)) hm.2
      have := hm_le_M m hm.1; omega
  have hsplit : (∑' q : ℕ, if q = 0 then (0 : ℂ) else (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) *
      smoothDeltaWeight β q) = ∑ m ∈ S, ∑ q ∈ Finset.Icc 1 M,
        if q ∣ m then (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) * (β m / (m : ℂ)) else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 M) fun q hq ↦ by
        rcases eq_or_ne q 0 with rfl | hq0; · simp
        · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq; rcases hq with h0 | hM
          · omega
          · rw [ite_eq_right hq0, hW_zero q hM, mul_zero], ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.mem_Icc] at hq
    rw [ite_eq_right (by omega), smoothDeltaWeight_eq_sum_of_supp_subset hS0 hsuppS (by omega),
      Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  have hinner : ∀ m ∈ S, (∑ q ∈ Finset.Icc 1 M, if q ∣ m then
      (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) * (β m / (m : ℂ)) else 0) =
      if n = 0 then β m else 0 := fun m hm ↦ by
    have hm_pos : 0 < m := by linarith [hS_ge m hm]
    have hset : (Finset.Icc 1 M).filter (· ∣ m) = m.divisors := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2, hm_pos.ne'⟩, fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm_pos,
        (Nat.le_of_dvd hm_pos h.1).trans (hm_le_M m hm)⟩, h.1⟩⟩
    have hkl : (∑ q ∈ m.divisors, (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ)) =
        if m ∣ n.natAbs then (m : ℂ) else 0 := by
      exact_mod_cast PaperLib.Nat.sum_divisors_ramanujanSum hm_pos.ne' n.natAbs
    rw [← Finset.sum_filter, hset, ← Finset.sum_mul, hkl]; rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Int.natAbs_zero, dvd_zero, ↓reduceIte]
      field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
    · have hndvd : ¬ m ∣ n.natAbs := Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hn0)
        (lt_of_lt_of_le (by exact_mod_cast (by rwa [Int.natCast_natAbs] : (n.natAbs : ℤ) < Q))
          (hS_ge m hm)); simp [hn0, hndvd]
  rw [hsplit, Finset.sum_congr rfl hinner]; rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte]; rw [← hnorm]; exact (tsum_eq_sum (s := S) hsuppS).symm
  · simp [hn0]

/-- **Smooth Kloosterman $\delta$-symbol identity**: $\sum_{q = 1}^{\infty} S(n, 0; q)\,W_\beta(q) =
\delta_{n, 0}$ for $|n| < Q$. -/
theorem tsum_kloostermanSum_mul_smoothDeltaWeight {Q : ℕ} {β : ℕ → ℂ}
    (hfin : (Function.support β).Finite) (hsupp : ∀ m : ℕ, m < Q → β m = 0)
    (hnorm : ∑' m : ℕ, β m = 1) {n : ℤ} (hn : |n| < (Q : ℤ)) :
    (∑' q : ℕ, if q = 0 then (0 : ℂ) else Int.kloostermanSum n 0 q * smoothDeltaWeight β q) =
      if n = 0 then 1 else 0 := by
  rw [show (fun q : ℕ ↦ if q = 0 then (0 : ℂ) else Int.kloostermanSum n 0 q *
      smoothDeltaWeight β q) = fun q : ℕ ↦ if q = 0 then (0 : ℂ) else
      (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) * smoothDeltaWeight β q from funext fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq; · simp
    · have : NeZero q := ⟨hq⟩
      rw [ite_eq_right hq, ite_eq_right hq, Int.kloostermanSum_zero_right_eq_ramanujanSum]]
  exact tsum_ramanujanSum_mul_smoothDeltaWeight hfin hsupp hnorm hn

/-- Composite-modulus witness at $Q = 6$ and cutoff failure at $n = Q = 6$. -/
theorem smoothDeltaWeight_composite_witness_and_cutoff :
    let β : ℕ → ℂ := fun m ↦ if m = 6 then 1 / 3 else if m = 10 then 2 / 3 else 0
    (∀ n : ℤ, |n| < 6 → (∑' q : ℕ, if q = 0 then (0 : ℂ)
        else (PaperLib.Nat.ramanujanSum q n.natAbs : ℂ) * smoothDeltaWeight β q) =
        if n = 0 then 1 else 0) ∧ smoothDeltaWeight β 2 = 11 / 90 ∧
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else (PaperLib.Nat.ramanujanSum q 6 : ℂ) *
        smoothDeltaWeight (fun m ↦ if m = 6 then 1 else 0) q) ≠ 0 := by
  intro β
  have hsuppS : ∀ m : ℕ, m ∉ ({6, 10} : Finset ℕ) → β m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [β, hm.1, hm.2]
  have hfin : (Function.support β).Finite := Set.Finite.subset (({6, 10} : Finset ℕ).finite_toSet)
    fun m hm ↦ by by_contra hnot; exact hm (hsuppS m hnot)
  have hnorm : ∑' m : ℕ, β m = 1 := by
    rw [tsum_eq_sum (s := {6, 10}) hsuppS, Finset.sum_pair (by decide : (6 : ℕ) ≠ 10)]
    simp only [β, ↓reduceIte, (by decide : (10 : ℕ) ≠ 6)]; norm_num
  refine ⟨fun n hn ↦ tsum_ramanujanSum_mul_smoothDeltaWeight (Q := 6) hfin
      (fun m hm ↦ by dsimp [β]; split_ifs <;> first | rfl | omega) hnorm hn, ?_, ?_⟩
  · rw [smoothDeltaWeight_eq_sum_of_supp_subset (S := {6, 10}) (by decide) hsuppS (by omega),
      show ({6, 10} : Finset ℕ).filter (2 ∣ ·) = {6, 10} by decide,
      Finset.sum_pair (by decide : (6 : ℕ) ≠ 10)]
    simp only [β, ↓reduceIte, (by decide : (10 : ℕ) ≠ 6)]; norm_num
  · let β₆ : ℕ → ℂ := fun m ↦ if m = 6 then 1 else 0
    have hW6 : ∀ q : ℕ, smoothDeltaWeight β₆ q =
        if q = 0 then 0 else if q ∣ 6 then (1 / 6 : ℂ) else 0 := fun q ↦ by
      rcases eq_or_ne q 0 with rfl | hq; · simp
      · rw [ite_eq_right hq, smoothDeltaWeight_eq_sum_of_supp_subset (S := {6}) (by decide)
          (fun m hm ↦ by simp only [Finset.mem_singleton] at hm; simp [β₆, hm]) hq]
        by_cases hdvd : q ∣ 6
        · rw [Finset.filter_true_of_mem (fun m hm ↦ by simpa [Finset.mem_singleton.mp hm]
            using hdvd), Finset.sum_singleton, ite_eq_left hdvd]; simp [β₆]
        · rw [Finset.filter_false_of_mem (s := ({6} : Finset ℕ)) fun m hm h ↦
              hdvd (Finset.mem_singleton.mp hm ▸ h), Finset.sum_empty, ite_eq_right hdvd]
    rw [tsum_eq_sum (s := (6 : ℕ).divisors) fun q hq ↦ by
        rcases eq_or_ne q 0 with rfl | hq0; · simp
        · rw [ite_eq_right hq0, hW6 q, ite_eq_right hq0]; split_ifs with hd
          · exact absurd (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hq
          · simp,
      show (∑ q ∈ (6 : ℕ).divisors, _) = (∑ q ∈ (6 : ℕ).divisors,
          (PaperLib.Nat.ramanujanSum q 6 : ℂ)) * (1 / 6 : ℂ) from by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp := Nat.pos_of_mem_divisors hq; rw [ite_eq_right hqp.ne', hW6 q,
          ite_eq_right hqp.ne', ite_eq_left (Nat.dvd_of_mem_divisors hq)],
      show (∑ q ∈ (6 : ℕ).divisors, (PaperLib.Nat.ramanujanSum q 6 : ℂ)) = 6 from by
        exact_mod_cast PaperLib.Nat.sum_divisors_ramanujanSum (by omega : (6 : ℕ) ≠ 0) 6]; norm_num
end CircleMethod
