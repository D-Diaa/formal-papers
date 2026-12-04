module

public import PaperLib.NumberTheory.ModularForms.PuncturedSiegelDistribution.BernoulliCartanRegulator
public import PaperLib.NumberTheory.ModularForms.PuncturedSiegelDistribution.PuncturedKubertDistrib
public import PaperLib.NumberTheory.ModularForms.PuncturedSiegelDistribution.UniversalKubertRank
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Congruence
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Siegel Function Multiplication Laws, Klein Forms, and Kubert–Lang Cusp Rank Comparisons

This primary entry module integrates the analytic theory of Siegel functions and Klein forms on
the upper half-plane with the algebraic theory of punctured Kubert distributions, universal
Kubert modules, and nonsplit Cartan Bernoulli regulators developed in
`PuncturedKubertDistrib`, `UniversalKubertRank`, and `BernoulliCartanRegulator`.

## Main definitions

* `PaperLib.PuncturedSiegelDistribution.kleinForm`: the Klein form `k_r(τ) = g_r(τ) / η(τ)²`.
* `PaperLib.PuncturedSiegelDistribution.siegelMulPhase`: the explicit unit-modulus complex phase in
  the exact `d`-division multiplication identity for Siegel functions and Klein forms.
* `PaperLib.PuncturedSiegelDistribution.siegelAtTorsion`: evaluation of the Siegel function at a
  punctured `N`-torsion point `a ∈ (ℤ / Nℤ)² \ {0}`.
* `PaperLib.PuncturedSiegelDistribution.siegelLogNormDistrib`: the even ordinary punctured
  distribution `a ↦ log ‖g_{a/N}(τ)‖`.
* `PaperLib.PuncturedSiegelDistribution.siegelCuspOrderRat` and
  `PaperLib.PuncturedSiegelDistribution.siegelCuspOrder`: the rational and real cusp-order
  distributions `a ↦ (1 / 2) B₂(a₀ / N)`.
* `PaperLib.PuncturedSiegelDistribution.sl2ToGLMod`: reduction homomorphism
  `SL(2, ℤ) →* GL₂(ℤ / Nℤ)`.
* `PaperLib.PuncturedSiegelDistribution.modularCuspCount`,
  `PaperLib.PuncturedSiegelDistribution.modularUnitRank`,
  `PaperLib.PuncturedSiegelDistribution.cuspCountGamma`,
  `PaperLib.PuncturedSiegelDistribution.cuspCountGamma1`,
  `PaperLib.PuncturedSiegelDistribution.cuspCountGamma0`, and corresponding `unitRankGamma*`:
  geometric modular-curve cusp counts and modular unit ranks defined via `CuspOrbit`.

## Main results

* `PaperLib.PuncturedSiegelDistribution.prod_siegelFunction_mul` and
  `PaperLib.PuncturedSiegelDistribution.prod_kleinForm_mul`: exact complex `d`-division
  multiplication laws for Siegel functions and Klein forms on the upper half-plane.
* `PaperLib.PuncturedSiegelDistribution.prod_norm_siegelAtTorsion_levelFiber`,
  `PaperLib.PuncturedSiegelDistribution.prod_norm_siegelAtTorsion_primePow_succ`, and
  `PaperLib.PuncturedSiegelDistribution.prod_norm_siegelAtTorsion_coprime`: exact cross-level norm
  laws across `X(M) → X(N)`, prime-power towers `X(p^{n+1}) → X(p^n)`, and coprime covers
  `X(N * M) → X(N)`.
* `PaperLib.PuncturedSiegelDistribution.tendsto_log_norm_siegelAtTorsion_div_log_norm_q` and
  `PaperLib.PuncturedSiegelDistribution.tendsto_log_norm_siegelAtTorsion_smul_div_log_norm_q`:
  exact logarithmic cusp-order limits at `i∞` and at `γ(i∞)` for `γ ∈ SL(2, ℤ)`.
* `PaperLib.PuncturedSiegelDistribution.gammaCuspOrbitEquivHalfPrimitive`: exact geometric
  bijection between the cusp orbits of `Γ(p^n)` and `HalfPrimitive p n` for every odd prime `p`
  and `n ≥ 1`.
* `PaperLib.PuncturedSiegelDistribution.unitRank_strict_hierarchy`: strict quadratic Kubert–Lang
  unit-rank separation `rank Γ₀(p^n) < rank Γ₁(p^n) < rank Γ(p^n)` for every prime `p ≥ 5` and
  `n ≥ 1`.

All definitions and theorems are proved unconditionally from standard Lean axioms.
-/

public section

noncomputable section

namespace PaperLib.PuncturedSiegelDistribution

open Complex UpperHalfPlane
open scoped BigOperators Matrix Real ModularForm

/-! ### Section 1: Klein Forms on the Upper Half-Plane -/

section KleinForm

private theorem siegelFunction_neg_aux (r : Fin 2 → ℝ) (τ : ℂ) :
    TauCeti.ModularForm.siegelFunction (-r) τ = -TauCeti.ModularForm.siegelFunction r τ := by
  rw [TauCeti.ModularForm.siegelFunction_def, TauCeti.ModularForm.siegelFunction_def]
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((r 0 : ℝ) * τ + (r 1 : ℝ)))
  set winv : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ((r 0 : ℝ) * τ + (r 1 : ℝ))))
  have hb : bernoulliFun 2 ((-r) 0) = bernoulliFun 2 (r 0) + 2 * r 0 := by
    simp only [Pi.neg_apply, bernoulliFun_two]; ring
  have hw_neg : Complex.exp (2 * Real.pi * Complex.I * (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ))) =
      winv := by simp only [winv]; congr 1; simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
  have hw_pos : Complex.exp (-(2 * Real.pi * Complex.I * (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ)))) =
      w := by simp only [w]; congr 1; simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
  have htprod :
      ∏' n : ℕ, (1 - q ^ (n + 1) * Complex.exp (2 * Real.pi * Complex.I *
          (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ)))) *
        (1 - q ^ (n + 1) * Complex.exp (-(2 * Real.pi * Complex.I *
          (((-r) 0 : ℝ) * τ + ((-r) 1 : ℝ))))) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * winv) :=
    tprod_congr fun n => by rw [hw_neg, hw_pos, mul_comm]
  have hpre : Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((-r) 0) * τ) *
      Complex.exp (Real.pi * Complex.I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1)) =
      Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (r 0) * τ) *
        Complex.exp (Real.pi * Complex.I * (r 1 : ℝ) * ((r 0 : ℝ) - 1)) * w := by
    simp only [w]; rw [hb, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; ring
  have hfac : w * (1 - winv) = -(1 - w) := by
    simp only [w, winv, mul_sub, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]; ring
  set P : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * winv)
  rw [htprod, hw_neg]
  calc -Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((-r) 0) * τ) *
        Complex.exp (Real.pi * Complex.I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1)) * (1 - winv) * P
      = -(Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((-r) 0) * τ) *
          Complex.exp (Real.pi * Complex.I * ((-r) 1 : ℝ) * (((-r) 0 : ℝ) - 1))) *
        (1 - winv) * P := by ring
    _ = -(Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (r 0) * τ) *
          Complex.exp (Real.pi * Complex.I * (r 1 : ℝ) * ((r 0 : ℝ) - 1))) *
        (w * (1 - winv)) * P := by rw [hpre]; ring
    _ = -(-Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (r 0) * τ) *
          Complex.exp (Real.pi * Complex.I * (r 1 : ℝ) * ((r 0 : ℝ) - 1)) *
          (1 - w) * P) := by rw [hfac]; ring

/-- The Klein form `k_r(τ) = g_r(τ) / η(τ)²` attached to `r ∈ ℝ²`, where `g_r` is the Siegel
function and `η` is the Dedekind eta function. -/
def kleinForm (r : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  TauCeti.ModularForm.siegelFunction r τ / (ModularForm.eta τ) ^ 2
/-- Definitional expansion of `kleinForm`. -/
theorem kleinForm_def (r : Fin 2 → ℝ) (τ : ℂ) :
    kleinForm r τ = TauCeti.ModularForm.siegelFunction r τ / (ModularForm.eta τ) ^ 2 := by rfl
/-- The Dedekind eta function does not vanish on the upper half-plane. -/
theorem eta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ≠ 0 := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩))
/-- Recovering the Siegel function from the Klein form: `k_r(τ) * η(τ)² = g_r(τ)` on `ℍ`. -/
theorem kleinForm_mul_eta_sq (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    kleinForm r τ * (ModularForm.eta τ) ^ 2 = TauCeti.ModularForm.siegelFunction r τ :=
  div_mul_cancel₀ _ (pow_ne_zero 2 (eta_ne_zero_of_im_pos hτ))
/-- Nonvanishing of the Klein form on the upper half-plane for non-integral `r ∉ ℤ²`. -/
theorem kleinForm_ne_zero {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i => (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) : kleinForm r τ ≠ 0 :=
  div_ne_zero (TauCeti.ModularForm.siegelFunction_ne_zero hr hτ)
    (pow_ne_zero 2 (eta_ne_zero_of_im_pos hτ))
/-- Oddness of the Klein form in the characteristic: `k_{-r}(τ) = -k_r(τ)`. -/
@[simp, grind =]
theorem kleinForm_neg (r : Fin 2 → ℝ) (τ : ℂ) : kleinForm (-r) τ = -kleinForm r τ := by
  rw [kleinForm_def, kleinForm_def, siegelFunction_neg_aux, neg_div]
/-- Integer-translation transformation law of the Klein form on `ℍ`. -/
theorem kleinForm_add_intCast (r : Fin 2 → ℝ) (s : Fin 2 → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    kleinForm (r + fun i => (s i : ℝ)) τ =
      (-1 : ℂ) ^ (s 0 * s 1 + s 0 + s 1) *
        Complex.exp (-(Real.pi * Complex.I * (s 0 * r 1 - s 1 * r 0))) * kleinForm r τ := by
  rw [kleinForm_def, kleinForm_def, TauCeti.ModularForm.siegelFunction_add_intCast r s hτ]; ring

end KleinForm

/-! ### Section 2: Exact Siegel-Function and Klein-Form Multiplication Laws on `ℍ` -/

section MultiplicationLaw

private theorem sum_fin_cast_real (d : ℕ) :
    ∑ j : Fin d, (j : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ)) d]
  induction d with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_fin_sq_cast_real (d : ℕ) :
    ∑ j : Fin d, ((j : ℝ) ^ 2) = (d : ℝ) * ((d : ℝ) - 1) * (2 * (d : ℝ) - 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ) ^ 2) d]
  induction d with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Elementary quadratic Raabe identity for the second Bernoulli polynomial `B₂(x) = x² - x + 1/6`,
valid unconditionally for all `x : ℝ` and `d > 0`. -/
theorem sum_bernoulliFun_two_div {d : ℕ} (hd : 0 < d) (x : ℝ) :
    ∑ j : Fin d, bernoulliFun 2 ((x + (j : ℝ)) / d) = (d : ℝ)⁻¹ * bernoulliFun 2 x := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [bernoulliFun_two]
  have hexp : ∀ j : Fin d, ((x + (j : ℝ)) / d) ^ 2 - (x + (j : ℝ)) / d + (6 : ℝ)⁻¹ =
      (x ^ 2 / (d : ℝ) ^ 2 - x / d + (6 : ℝ)⁻¹) +
        (2 * x / (d : ℝ) ^ 2 - 1 / d) * (j : ℝ) + (1 / (d : ℝ) ^ 2) * (j : ℝ) ^ 2 := fun j => by
    field_simp [hdR]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_fin_cast_real, sum_fin_sq_cast_real]
  field_simp [hdR]; ring

private theorem sum_phase_exponent {d : ℕ} (hd : 0 < d) (r : Fin 2 → ℝ) :
    ∑ j₀ : Fin d, ∑ j₁ : Fin d, ((r 1 + (j₁ : ℝ)) / d) * ((r 0 + (j₀ : ℝ)) / d - 1) =
      r 1 * (r 0 - 1) + (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show ∑ j₀ : Fin d, ∑ j₁ : Fin d, ((r 1 + (j₁ : ℝ)) / d) * ((r 0 + (j₀ : ℝ)) / d - 1) =
      (∑ j₁ : Fin d, (r 1 + (j₁ : ℝ)) / d) * (∑ j₀ : Fin d, ((r 0 + (j₀ : ℝ)) / d - 1)) by
    rw [Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm]
  have hs1 : ∑ j : Fin d, (r 1 + (j : ℝ)) / d = r 1 + ((d : ℝ) - 1) / 2 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_fin_cast_real]; field_simp [hdR]
  have hs0 : ∑ j : Fin d, ((r 0 + (j : ℝ)) / d - 1) = r 0 - ((d : ℝ) + 1) / 2 := by
    simp_rw [Finset.sum_sub_distrib, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_fin_cast_real]
    field_simp [hdR]; ring
  rw [hs1, hs0]; ring

private theorem prod_fin_one_sub_mul_primRoot {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (z : ℂ) : ∏ j : Fin d, (1 - z * ζ ^ (j : ℕ)) = 1 - z ^ d := by
  have hsub : Finset.image (fun j : Fin d => ζ ^ (j : ℕ)) Finset.univ ⊆
      Polynomial.nthRootsFinset d (1 : ℂ) := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Polynomial.mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hinj : Function.Injective (fun j : Fin d => ζ ^ (j : ℕ)) := fun j₁ j₂ h =>
    Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr j₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr j₂.isLt)) h)
  have hcard : (Polynomial.nthRootsFinset d (1 : ℂ)).card ≤
      (Finset.image (fun j : Fin d => ζ ^ (j : ℕ)) Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d (1 : ℂ))
  have hpoly : Polynomial.X ^ d - 1 = ∏ j : Fin d, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ))) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hd hζ, ← Finset.eq_of_subset_of_card_le hsub hcard,
      Finset.prod_image (fun _ _ _ _ h => hinj h)]
  by_cases hz : z = 0
  · subst hz; simp [zero_pow hd.ne']
  · have heval := congrArg (Polynomial.eval z⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul : z ^ d * (z⁻¹ ^ d - 1) = 1 - z ^ d := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    rw [← hmul, heval, show z ^ d = ∏ _j : Fin d, z by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_sub, mul_inv_cancel₀ hz]

private theorem prod_fin_one_sub_mul_exp {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ∏ j : Fin d, (1 - z * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / d)) = 1 - z ^ d := by
  have hpow : ∀ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / d) =
      Complex.exp (2 * Real.pi * Complex.I / d) ^ (j : ℕ) := fun j => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]; exact prod_fin_one_sub_mul_primRoot hd (Complex.isPrimitiveRoot_exp d hd.ne') z

private theorem prod_fin_one_sub_mul_exp_neg {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ∏ j : Fin d, (1 - z * Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / d))) = 1 - z ^ d := by
  have hpow : ∀ j : Fin d, Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / d)) =
      (Complex.exp (2 * Real.pi * Complex.I / d))⁻¹ ^ (j : ℕ) := fun j => by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  exact prod_fin_one_sub_mul_primRoot hd (Complex.isPrimitiveRoot_exp d hd.ne').inv z

private theorem prod_range_mul_eq_prod_range_fin {d : ℕ} (g : ℕ → ℂ) (N : ℕ) :
    ∏ m ∈ Finset.range (d * N), g m = ∏ n ∈ Finset.range N, ∏ j : Fin d, g (d * n + j) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, Finset.prod_range_succ,
      Fin.prod_univ_eq_prod_range (fun j => g (d * k + j)) d]

private theorem tprod_eq_prod_fin_tprod {d : ℕ} (hd : 0 < d) {g : ℕ → ℂ} (hg : Multipliable g)
    (hrow : ∀ j : Fin d, Multipliable fun n : ℕ => g (d * n + j)) :
    ∏' m : ℕ, g m = ∏ j : Fin d, ∏' n : ℕ, g (d * n + j) := by
  have hblk_aux : ∀ s : Finset (Fin d), Multipliable fun n : ℕ => ∏ j ∈ s, g (d * n + j) :=
    fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp_rw [Finset.prod_cons]; exact (hrow a).mul ih
  have h1 : Filter.Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (d * N), g m)
      Filter.atTop (nhds (∏' m : ℕ, g m)) := hg.hasProd.comp <| Filter.tendsto_atTop_atTop.mpr
    fun s => ⟨s.sup id + 1, fun N hN m hm => Finset.mem_range.mpr <| by
      have : m ≤ s.sup id := Finset.le_sup (f := id) hm
      have : N ≤ d * N := Nat.le_mul_of_pos_left N hd; omega⟩
  have h2 : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, ∏ j : Fin d, g (d * n + j))
      Filter.atTop (nhds (∏' n : ℕ, ∏ j : Fin d, g (d * n + j))) :=
    (hblk_aux Finset.univ).hasProd.comp Filter.tendsto_finset_range
  rw [tendsto_nhds_unique h1 (by simpa only [prod_range_mul_eq_prod_range_fin] using h2),
    Multipliable.tprod_finsetProd (fun j _ => hrow j)]
private theorem tprod_pos_split {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (w : ℂ) :
    ∏ j₀ : Fin d, ((1 - q ^ (j₀ : ℕ) * w) * ∏' n : ℕ, (1 - q ^ (d * (n + 1) + j₀) * w)) =
      (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) := by
  have hqd : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hqd0 : q ^ d ≠ 0 := pow_ne_zero d hq0
  have hrow_eq : ∀ j₀ : Fin d,
      (1 - q ^ (j₀ : ℕ) * w) * ∏' n : ℕ, (1 - q ^ (d * (n + 1) + j₀) * w) =
        ∏' n : ℕ, (1 - q ^ (d * n + j₀) * w) := fun j₀ => by
    have hstep := TauCeti.tprod_one_sub_pow_mul_eq hqd ((q ^ d)⁻¹ * (q ^ (j₀ : ℕ) * w))
    have hs1 : ∀ n : ℕ, (q ^ d) ^ (n + 1) * ((q ^ d)⁻¹ * (q ^ (j₀ : ℕ) * w)) =
        q ^ (d * n + j₀) * w := fun n => by
      rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hqd0, ← pow_mul, ← mul_assoc, ← pow_add]
    have hs3 : ∀ n : ℕ, (q ^ d) ^ (n + 1) * (q ^ (j₀ : ℕ) * w) =
        q ^ (d * (n + 1) + j₀) * w := fun n => by rw [← pow_mul, ← mul_assoc, ← pow_add]
    simp_rw [hs1, mul_inv_cancel_left₀ hqd0, hs3] at hstep; exact hstep.symm
  simp_rw [hrow_eq]
  have hm0 : Multipliable fun m : ℕ => 1 - q ^ m * w :=
    (TauCeti.multipliable_one_sub_pow_mul hq (q⁻¹ * w)).congr fun m => by
      rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hq0]
  have hrow_m : ∀ j₀ : Fin d, Multipliable fun n : ℕ => 1 - q ^ (d * n + j₀) * w := fun j₀ =>
    (TauCeti.multipliable_one_sub_pow_mul hqd ((q ^ d)⁻¹ * (q ^ (j₀ : ℕ) * w))).congr fun n => by
      rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hqd0, ← pow_mul, ← mul_assoc, ← pow_add]
  rw [← tprod_eq_prod_fin_tprod hd hm0 hrow_m]
  have hhead := TauCeti.tprod_one_sub_pow_mul_eq hq (q⁻¹ * w)
  have h1 : ∀ m : ℕ, q ^ (m + 1) * (q⁻¹ * w) = q ^ m * w := fun m => by
    rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hq0]
  simp_rw [h1, mul_inv_cancel_left₀ hq0] at hhead; exact hhead
private theorem tprod_neg_split {d : ℕ} (hd : 0 < d) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (w : ℂ) :
    ∏ j₀ : Fin d, ∏' n : ℕ, (1 - q ^ (d * (n + 1) - (j₀ : ℕ)) * w) =
      ∏' m : ℕ, (1 - q ^ (m + 1) * w) := by
  have hqd : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hqd0 : q ^ d ≠ 0 := pow_ne_zero d hq0
  have hrow_m : ∀ k : Fin d, Multipliable fun n : ℕ => 1 - q ^ (d * n + (k : ℕ) + 1) * w := fun k =>
    (TauCeti.multipliable_one_sub_pow_mul hqd ((q ^ d)⁻¹ * (q ^ ((k : ℕ) + 1) * w))).congr fun n =>
      by rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hqd0, ← pow_mul, ← mul_assoc, ← pow_add,
        add_assoc]
  have hrev : ∏ j₀ : Fin d, ∏' n : ℕ, (1 - q ^ (d * (n + 1) - (j₀ : ℕ)) * w) =
      ∏ k : Fin d, ∏' n : ℕ, (1 - q ^ (d * n + (k : ℕ) + 1) * w) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun k _ => tprod_congr fun n => ?_
    have hk : (k : ℕ) < d := k.isLt
    rw [show d * (n + 1) - (Fin.revPerm k : ℕ) = d * n + (k : ℕ) + 1 by
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.mul_succ]; omega]
  rw [hrev, ← tprod_eq_prod_fin_tprod hd (TauCeti.multipliable_one_sub_pow_mul hq w) hrow_m]
/-- Explicit unit-modulus phase appearing in the exact `d`-division multiplication identity
for Siegel functions and Klein forms. -/
def siegelMulPhase (d : ℕ) (r : Fin 2 → ℝ) : ℂ :=
  (-1 : ℂ) ^ (d - 1) *
    Complex.exp (Real.pi * Complex.I * (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4))
/-- Definitional formula for `siegelMulPhase`. -/
theorem siegelMulPhase_def (d : ℕ) (r : Fin 2 → ℝ) :
    siegelMulPhase d r = (-1 : ℂ) ^ (d - 1) *
      Complex.exp (Real.pi * Complex.I *
        (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4)) := by rfl
/-- The multiplication phase `siegelMulPhase d r` has unit modulus for all `d` and `r`. -/
@[simp, grind =]
theorem norm_siegelMulPhase (d : ℕ) (r : Fin 2 → ℝ) : ‖siegelMulPhase d r‖ = 1 := by
  rw [siegelMulPhase_def, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [show Real.pi * Complex.I * (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4) =
      (((Real.pi * (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4) : ℝ) : ℂ)) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
/-- **Exact Siegel-Function Multiplication Law on `ℍ`**: for every integer `d > 0`, every
characteristic `r ∈ ℝ²`, and every `τ` with `0 < τ.im`,
`∏_{j₀, j₁ ∈ Fin d} g_{((r₀ + j₀)/d, (r₁ + j₁)/d)}(τ) = siegelMulPhase d r * g_r(τ)`. -/
theorem prod_siegelFunction_mul {d : ℕ} (hd : 0 < d) (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ j₀ : Fin d, ∏ j₁ : Fin d,
        TauCeti.ModularForm.siegelFunction ![(r 0 + (j₀ : ℝ)) / d, (r 1 + (j₁ : ℝ)) / d] τ =
      siegelMulPhase d r * TauCeti.ModularForm.siegelFunction r τ := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r 0 * τ + r 1))
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  let u : Fin d → ℂ := fun j₀ =>
    Complex.exp (2 * Real.pi * Complex.I * (((r 0 + (j₀ : ℝ)) / d : ℝ) * τ + ((r 1 / d : ℝ) : ℂ)))
  have hu_pow : ∀ j₀ : Fin d, u j₀ ^ d = q ^ (j₀ : ℕ) * w := fun j₀ => by
    simp only [u, q, w, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast
    field_simp [hdC]; ring
  have hw_fac : ∀ j₀ j₁ : Fin d, Complex.exp (2 * Real.pi * Complex.I *
      (((r 0 + (j₀ : ℝ)) / d : ℝ) * τ + ((r 1 + (j₁ : ℝ)) / d : ℝ))) =
      u j₀ * Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / d) := fun j₀ j₁ => by
    simp only [u, ← Complex.exp_add]; congr 1; push_cast; field_simp [hdC]; ring
  have hwinv_fac : ∀ j₀ j₁ : Fin d, Complex.exp (-(2 * Real.pi * Complex.I *
      (((r 0 + (j₀ : ℝ)) / d : ℝ) * τ + ((r 1 + (j₁ : ℝ)) / d : ℝ)))) =
      (u j₀)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (j₁ : ℂ) / d)) := fun j₀ j₁ => by
    simp only [u, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; field_simp [hdC]; ring
  simp_rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ hτ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hw_fac, hwinv_fac, Finset.prod_mul_distrib]
  have hA : ∏ j₀ : Fin d, ∏ _j₁ : Fin d,
        (-Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) * τ)) =
      (-1 : ℂ) ^ (d - 1) * (-Complex.exp (Real.pi * Complex.I * bernoulliFun 2 (r 0) * τ)) := by
    have hsplit : ∀ j₀ : Fin d, ∏ _j₁ : Fin d,
        (-Complex.exp (Real.pi * Complex.I * bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) * τ)) =
        (-1 : ℂ) ^ d * Complex.exp ((d : ℂ) * (Real.pi * Complex.I *
          bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) * τ)) := fun j₀ => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_eq_neg_one_mul, mul_pow,
        ← Complex.exp_nat_mul]
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum]
    have hsign : ((-1 : ℂ) ^ d) ^ d = (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hd]
      have heven : Even (d * d - d) := by
        rw [show d * d - d = d * (d - 1) by
          cases d with | zero => omega | succ k => simp [Nat.mul_succ]]
        exact Nat.even_mul_pred_self d
      have hdd : d * d = d + (d * d - d) := by have := Nat.le_mul_self d; omega
      rw [hdd, pow_add, heven.neg_one_pow, mul_one]
    have hexp : ∑ j₀ : Fin d, (d : ℂ) *
        (Real.pi * Complex.I * bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) * τ) =
        Real.pi * Complex.I * bernoulliFun 2 (r 0) * τ := by
      have hpull : ∑ j₀ : Fin d, (d : ℂ) *
          (Real.pi * Complex.I * bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) * τ) =
          (d : ℂ) * Real.pi * Complex.I *
            (((∑ j₀ : Fin d, bernoulliFun 2 ((r 0 + (j₀ : ℝ)) / d) : ℝ) : ℂ)) * τ := by
        push_cast; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j₀ _ => by ring
      rw [hpull, sum_bernoulliFun_two_div hd (r 0)]; push_cast; field_simp [hdC]
    rw [hsign, hexp]; ring
  have hB : ∏ j₀ : Fin d, ∏ j₁ : Fin d, Complex.exp (Real.pi * Complex.I *
      (((r 1 + (j₁ : ℝ)) / d : ℝ) : ℂ) * ((((r 0 + (j₀ : ℝ)) / d : ℝ) : ℂ) - 1)) =
      Complex.exp (Real.pi * Complex.I *
        (((d : ℝ) - 1) / 2 * (r 0 - r 1) - ((d : ℝ) ^ 2 - 1) / 4)) *
        Complex.exp (Real.pi * Complex.I * r 1 * (r 0 - 1)) := by
    simp_rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    have hsum : ∑ j₀ : Fin d, ∑ j₁ : Fin d, Real.pi * Complex.I *
        (((r 1 + (j₁ : ℝ)) / d : ℝ) : ℂ) * ((((r 0 + (j₀ : ℝ)) / d : ℝ) : ℂ) - 1) =
        Real.pi * Complex.I * (((∑ j₀ : Fin d, ∑ j₁ : Fin d,
          ((r 1 + (j₁ : ℝ)) / d) * ((r 0 + (j₀ : ℝ)) / d - 1) : ℝ) : ℂ)) := by
      push_cast; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun j₁ _ => by ring
    rw [hsum, sum_phase_exponent hd r]; push_cast; ring
  have hCD : (∏ j₀ : Fin d, ∏ j₁ : Fin d,
        (1 - u j₀ * Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / d))) *
      (∏ j₀ : Fin d, ∏ j₁ : Fin d, ∏' n : ℕ,
        (1 - q ^ (n + 1) * (u j₀ * Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / d)))) =
      (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) := by
    rw [← Finset.prod_mul_distrib]
    have hrow : ∀ j₀ : Fin d, (∏ j₁ : Fin d, (1 - u j₀ *
        Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / d))) *
        (∏ j₁ : Fin d, ∏' n : ℕ, (1 - q ^ (n + 1) *
          (u j₀ * Complex.exp (2 * Real.pi * Complex.I * (j₁ : ℂ) / d)))) =
        (1 - q ^ (j₀ : ℕ) * w) * ∏' n : ℕ, (1 - q ^ (d * (n + 1) + j₀) * w) := fun j₀ => by
      rw [prod_fin_one_sub_mul_exp hd (u j₀), hu_pow j₀]; congr 1
      rw [← Multipliable.tprod_finsetProd (fun j₁ _ => TauCeti.multipliable_one_sub_pow_mul hq _)]
      refine tprod_congr fun n => ?_; simp_rw [← mul_assoc]
      rw [prod_fin_one_sub_mul_exp hd (q ^ (n + 1) * u j₀), mul_pow, hu_pow j₀, ← pow_mul,
        mul_comm (n + 1) d, ← mul_assoc, ← pow_add]
    simp_rw [hrow]; exact tprod_pos_split hd hq hq0 w
  have hE : ∏ j₀ : Fin d, ∏ j₁ : Fin d, ∏' n : ℕ, (1 - q ^ (n + 1) *
      ((u j₀)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (j₁ : ℂ) / d)))) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) := by
    have hrow : ∀ j₀ : Fin d, ∏ j₁ : Fin d, ∏' n : ℕ, (1 - q ^ (n + 1) *
        ((u j₀)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (j₁ : ℂ) / d)))) =
        ∏' n : ℕ, (1 - q ^ (d * (n + 1) - (j₀ : ℕ)) * w⁻¹) := fun j₀ => by
      rw [← Multipliable.tprod_finsetProd (fun j₁ _ => TauCeti.multipliable_one_sub_pow_mul hq _)]
      refine tprod_congr fun n => ?_; simp_rw [← mul_assoc]
      rw [prod_fin_one_sub_mul_exp_neg hd (q ^ (n + 1) * (u j₀)⁻¹), mul_pow, inv_pow, hu_pow j₀,
        mul_inv, ← pow_mul, mul_comm (n + 1) d, ← mul_assoc]
      have hle : (j₀ : ℕ) ≤ d * (n + 1) := by
        have := j₀.isLt; have : d ≤ d * (n + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos n); omega
      rw [show q ^ (d * (n + 1)) * (q ^ (j₀ : ℕ))⁻¹ = q ^ (d * (n + 1) - (j₀ : ℕ)) by
        rw [← Nat.sub_add_cancel hle, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hq0),
          Nat.sub_add_cancel hle]]
    simp_rw [hrow]; exact tprod_neg_split hd hq hq0 w⁻¹
  have hrearr : ∀ a b c d e : ℂ, ((a * b) * c) * (d * e) = a * b * (c * d) * e :=
    fun _ _ _ _ _ => by ring
  rw [hrearr, hA, hB, hCD, hE, siegelMulPhase_def]; simp only [q, w, Complex.exp_neg]; ring

/-- **Exact Klein-Form Multiplication Law on `ℍ`**: for `0 < d`, `r ∈ ℝ²`, and `0 < τ.im`,
`∏_{j₀, j₁ ∈ Fin d} k_{((r₀+j₀)/d, (r₁+j₁)/d)}(τ) =
  siegelMulPhase d r * (η(τ)² )⁻¹ ^ (d² - 1) * k_r(τ)`. -/
theorem prod_kleinForm_mul {d : ℕ} (hd : 0 < d) (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ j₀ : Fin d, ∏ j₁ : Fin d,
        kleinForm ![(r 0 + (j₀ : ℝ)) / d, (r 1 + (j₁ : ℝ)) / d] τ =
      siegelMulPhase d r * ((ModularForm.eta τ ^ 2)⁻¹) ^ (d ^ 2 - 1) * kleinForm r τ := by
  have heta : (ModularForm.eta τ) ^ 2 ≠ 0 := pow_ne_zero 2 (eta_ne_zero_of_im_pos hτ)
  simp_rw [kleinForm_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  rw [prod_siegelFunction_mul hd r hτ]
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hpow : (ModularForm.eta τ) ^ (2 * d * d) =
      ((ModularForm.eta τ) ^ 2) ^ (d ^ 2 - 1) * (ModularForm.eta τ) ^ 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hd2, ← pow_mul, sq, mul_assoc]
  rw [hpow, inv_pow]; field_simp [heta]

/-- **Phase-Free Siegel Norm Multiplication Law on `ℍ`**:
`∏_{j₀, j₁ ∈ Fin d} ‖g_{((r₀+j₀)/d, (r₁+j₁)/d)}(τ)‖ = ‖g_r(τ)‖`. -/
theorem prod_norm_siegelFunction_mul {d : ℕ} (hd : 0 < d) (r : Fin 2 → ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ∏ j₀ : Fin d, ∏ j₁ : Fin d,
        ‖TauCeti.ModularForm.siegelFunction ![(r 0 + (j₀ : ℝ)) / d, (r 1 + (j₁ : ℝ)) / d] τ‖ =
      ‖TauCeti.ModularForm.siegelFunction r τ‖ := by
  simp_rw [← norm_prod]
  rw [prod_siegelFunction_mul hd r hτ, norm_mul, norm_siegelMulPhase, one_mul]

/-- **Logarithmic Siegel Distribution Law on `ℍ`**: for non-integral `r ∉ ℤ²`, `0 < d`, and
`0 < τ.im`, `∑_{j₀, j₁ ∈ Fin d} log ‖g_{((r₀+j₀)/d, (r₁+j₁)/d)}(τ)‖ = log ‖g_r(τ)‖`. -/
theorem sum_log_norm_siegelFunction_mul {d : ℕ} (hd : 0 < d) {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i => (s i : ℝ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ j₀ : Fin d, ∑ j₁ : Fin d,
        Real.log ‖TauCeti.ModularForm.siegelFunction
          ![(r 0 + (j₀ : ℝ)) / d, (r 1 + (j₁ : ℝ)) / d] τ‖ =
      Real.log ‖TauCeti.ModularForm.siegelFunction r τ‖ := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnz : ∀ j₀ j₁ : Fin d, ‖TauCeti.ModularForm.siegelFunction
      ![(r 0 + (j₀ : ℝ)) / d, (r 1 + (j₁ : ℝ)) / d] τ‖ ≠ 0 := fun j₀ j₁ => by
    refine norm_ne_zero_iff.mpr (TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs => ?_) hτ)
    apply hr (fun i => d * s i - if i = 0 then (j₀ : ℤ) else (j₁ : ℤ))
    ext i; fin_cases i
    · have h0 := congrFun hs 0; simp only [Matrix.cons_val_zero] at h0
      have h0' : r 0 + (j₀ : ℝ) = (d : ℝ) * (s 0 : ℝ) := by
        rw [← div_mul_cancel₀ (r 0 + (j₀ : ℝ)) hdR, h0, mul_comm]
      simp only [Fin.zero_eta, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; linarith
    · have h1 := congrFun hs 1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have h1' : r 1 + (j₁ : ℝ) = (d : ℝ) * (s 1 : ℝ) := by
        rw [← div_mul_cancel₀ (r 1 + (j₁ : ℝ)) hdR, h1, mul_comm]
      change r 1 = ((d * s 1 - if (1 : Fin 2) = 0 then (j₀ : ℤ) else (j₁ : ℤ) : ℤ) : ℝ)
      rw [ite_eq_right_iff.mpr fun h => absurd h h10]; push_cast; linarith
  rw [← prod_norm_siegelFunction_mul hd r hτ,
    Real.log_prod (fun j₀ _ => Finset.prod_ne_zero_iff.mpr fun j₁ _ => hnz j₀ j₁)]
  exact Finset.sum_congr rfl fun j₀ _ => (Real.log_prod (fun j₁ _ => hnz j₀ j₁)).symm

end MultiplicationLaw

/-! ### Section 3: Cross-Level Siegel Norm Law and Log-Norm Punctured Distribution -/

section CrossLevelNormLaw

private theorem norm_siegelFunction_of_sub_int {r r' : Fin 2 → ℝ}
    (h : ∀ i : Fin 2, ∃ s : ℤ, r' i - r i = (s : ℝ)) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖TauCeti.ModularForm.siegelFunction r' τ‖ = ‖TauCeti.ModularForm.siegelFunction r τ‖ := by
  choose s hs using h
  rw [show r' = r + fun i => (s i : ℝ) by ext i; simp only [Pi.add_apply]; linarith [hs i],
    TauCeti.ModularForm.siegelFunction_add_intCast r s hτ, norm_mul, norm_mul, norm_zpow,
    norm_neg, norm_one, one_zpow, one_mul,
    show -(Real.pi * Complex.I * (s 0 * r 1 - s 1 * r 0)) =
      ((-(Real.pi * ((s 0 : ℝ) * r 1 - (s 1 : ℝ) * r 0)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem torsionVec_not_intCast {N : ℕ} [NeZero N] (a : PuncturedTorsion N) :
    ∀ s : Fin 2 → ℤ, (fun i => ((a.val i).val : ℝ) / N) ≠ fun i => (s i : ℝ) := fun s hs => by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  apply a.ne_zero; ext i
  have hi := congrFun hs i
  have h0 : (0 : ℝ) ≤ ((a.val i).val : ℝ) / N := by positivity
  have h1 : ((a.val i).val : ℝ) / N < 1 := by rw [div_lt_one hN]; exact_mod_cast ZMod.val_lt _
  have hs0 : s i = 0 := by
    have : (0 : ℤ) ≤ s i := by exact_mod_cast (hi ▸ h0 : (0 : ℝ) ≤ (s i : ℝ))
    have : s i < 1 := by exact_mod_cast (by simpa using hi ▸ h1 : (s i : ℝ) < (1 : ℤ))
    omega
  rw [hs0, Int.cast_zero, div_eq_zero_iff] at hi
  have hval : (a.val i).val = 0 := hi.elim (by exact_mod_cast ·) (fun h => absurd h hN.ne')
  rw [← ZMod.natCast_zmod_val (a.val i), hval, Nat.cast_zero]; rfl

/-- Evaluation of the Siegel function at a punctured `N`-torsion point `a ∈ (ℤ / Nℤ)² \ {0}`:
`g_{a/N}(τ)` where coordinates are represented in `[0, 1)`. -/
def siegelAtTorsion (N : ℕ) (a : PuncturedTorsion N) (τ : ℂ) : ℂ :=
  TauCeti.ModularForm.siegelFunction (fun i => ((a.val i).val : ℝ) / N) τ

/-- Definitional expansion of `siegelAtTorsion`. -/
theorem siegelAtTorsion_def (N : ℕ) (a : PuncturedTorsion N) (τ : ℂ) :
    siegelAtTorsion N a τ =
      TauCeti.ModularForm.siegelFunction (fun i => ((a.val i).val : ℝ) / N) τ := by rfl

/-- `siegelAtTorsion N a τ` never vanishes on the upper half-plane. -/
theorem siegelAtTorsion_ne_zero {N : ℕ} [NeZero N] (a : PuncturedTorsion N) {τ : ℂ}
    (hτ : 0 < τ.im) : siegelAtTorsion N a τ ≠ 0 :=
  TauCeti.ModularForm.siegelFunction_ne_zero (torsionVec_not_intCast a) hτ

/-- Evenness of the Siegel norm on punctured torsion: `‖g_{-a/N}(τ)‖ = ‖g_{a/N}(τ)‖`. -/
@[simp, grind =]
theorem norm_siegelAtTorsion_neg {N : ℕ} [NeZero N] (a : PuncturedTorsion N) {τ : ℂ}
    (hτ : 0 < τ.im) : ‖siegelAtTorsion N (-a) τ‖ = ‖siegelAtTorsion N a τ‖ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsub : ∀ i : Fin 2, ∃ s : ℤ,
      ((((-a).val i).val : ℝ) / N) - (-(((a.val i).val : ℝ) / N)) = (s : ℝ) := fun i => by
    change ∃ s : ℤ, (((-(a.val i)).val : ℝ) / N) - (-(((a.val i).val : ℝ) / N)) = (s : ℝ)
    by_cases hx : a.val i = 0
    · exact ⟨0, by simp [hx]⟩
    · refine ⟨1, ?_⟩; have : NeZero (a.val i) := ⟨hx⟩
      rw [show (((-(a.val i)).val : ℕ) : ℝ) = (N : ℝ) - ((a.val i).val : ℝ) by
        rw [ZMod.val_neg_of_ne_zero (a.val i), Nat.cast_sub (ZMod.val_lt (a.val i)).le]]
      field_simp [hN]; ring
  rw [siegelAtTorsion_def, siegelAtTorsion_def,
    norm_siegelFunction_of_sub_int (r := -(fun i => ((a.val i).val : ℝ) / N)) hsub hτ,
    siegelFunction_neg_aux, norm_neg]

private theorem levelFiber_fin_bijection {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) :
    ∃ e : Fin (M / N) × Fin (M / N) ≃ { b : PuncturedTorsion M // b ∈ levelFiber h a },
      ∀ p : Fin (M / N) × Fin (M / N), ∀ i : Fin 2,
        (((e p).1.val i).val : ℝ) / M =
          (((a.val i).val : ℝ) / N + (if i = 0 then (p.1 : ℝ) else (p.2 : ℝ))) / (M / N : ℕ) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set d := M / N; have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hM0 h) hN0
  have hMN : N * d = M := Nat.mul_div_cancel' h; have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hval_lt : ∀ (i : Fin 2) (j : Fin d), (a.val i).val + N * j.val < M := fun i j => by
    have ha := ZMod.val_lt (a.val i); have hj := j.isLt
    calc (a.val i).val + N * j.val < N + N * j.val := by omega
      _ = N * (j.val + 1) := by ring
      _ ≤ N * d := Nat.mul_le_mul_left N hj
      _ = M := hMN
  let mkVal : Fin d × Fin d → Fin 2 → ZMod M := fun p i =>
    (((a.val i).val + N * (if i = 0 then p.1.val else p.2.val) : ℕ) : ZMod M)
  have hmk_val : ∀ p i, (mkVal p i).val =
      (a.val i).val + N * (if i = 0 then p.1.val else p.2.val) := fun p i => by
    refine ZMod.val_natCast_of_lt ?_; split_ifs <;> exact hval_lt i _
  have hmk_proj : ∀ p, levelProj h (mkVal p) = a.val := fun p => by
    ext i; rw [levelProj_apply, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
  let toFun : Fin d × Fin d → { b : PuncturedTorsion M // b ∈ levelFiber h a } := fun p =>
    ⟨⟨mkVal p, fun h0 => a.ne_zero (by rw [← hmk_proj p, h0, map_zero])⟩,
      mem_levelFiber.mpr (hmk_proj p)⟩
  let invFun : { b : PuncturedTorsion M // b ∈ levelFiber h a } → Fin d × Fin d := fun b =>
    (⟨(b.1.val 0).val / N, by rw [Nat.div_lt_iff_lt_mul hN0, mul_comm, hMN]; exact ZMod.val_lt _⟩,
     ⟨(b.1.val 1).val / N, by rw [Nat.div_lt_iff_lt_mul hN0, mul_comm, hMN]; exact ZMod.val_lt _⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro ⟨j₀, j₁⟩; ext
    · change (mkVal (j₀, j₁) 0).val / N = j₀.val
      rw [hmk_val, ite_eq_left_iff.mpr fun h => absurd rfl h, Nat.add_mul_div_left _ _ hN0,
        Nat.div_eq_of_lt (ZMod.val_lt (a.val 0)), zero_add]
    · change (mkVal (j₀, j₁) 1).val / N = j₁.val
      rw [hmk_val, ite_eq_right_iff.mpr fun h => absurd h h10, Nat.add_mul_div_left _ _ hN0,
        Nat.div_eq_of_lt (ZMod.val_lt (a.val 1)), zero_add]
  · intro ⟨b, hb⟩
    have hdiv : ∀ i : Fin 2, (b.val i).val = (a.val i).val + N * ((b.val i).val / N) := fun i => by
      have hproj : ZMod.castHom h (ZMod N) (b.val i) = a.val i := by
        simpa only [levelProj_apply] using congrFun (mem_levelFiber.mp hb) i
      have hmod : (b.val i).val % N = (a.val i).val := by
        rw [← show (((b.val i).val : ℕ) : ZMod N) = a.val i by
          rw [← map_natCast (ZMod.castHom h (ZMod N)), ZMod.natCast_zmod_val, hproj],
          ZMod.val_natCast]
      rw [← hmod, add_comm]; exact (Nat.div_add_mod (b.val i).val N).symm
    ext i; fin_cases i
    · change (((a.val 0).val + N * ((b.val 0).val / N) : ℕ) : ZMod M) = b.val 0
      rw [← hdiv 0, ZMod.natCast_zmod_val]
    · change (((a.val 1).val + N * ((b.val 1).val / N) : ℕ) : ZMod M) = b.val 1
      rw [← hdiv 1, ZMod.natCast_zmod_val]
  · intro p i; change ((mkVal p i).val : ℝ) / M = _; rw [hmk_val]
    have hMN_R : (M : ℝ) = (N : ℝ) * (d : ℝ) := by exact_mod_cast hMN.symm
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    rw [hMN_R]; split_ifs <;> push_cast <;> field_simp [hNR, hdR]

/-- **Exact Cross-Level Complex Siegel Product Law across `X(M) → X(N)`**:
for any `N ∣ M`, `a ∈ PuncturedTorsion N`, and `0 < τ.im`, there exists a unit-modulus
complex scalar `c` with `∏ b ∈ levelFiber h a, g_{b/M}(τ) = c * g_{a/N}(τ)`. -/
theorem exists_unitNorm_prod_siegelAtTorsion_levelFiber {N M : ℕ} [NeZero N] [NeZero M]
    (h : N ∣ M) (a : PuncturedTorsion N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∏ b ∈ levelFiber h a, siegelAtTorsion M b τ = c * siegelAtTorsion N a τ := by
  have hd0 : 0 < M / N := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h)
    (Nat.pos_of_ne_zero (NeZero.ne N))
  rcases levelFiber_fin_bijection h a with ⟨e, he⟩
  refine ⟨siegelMulPhase (M / N) (fun i => ((a.val i).val : ℝ) / N), norm_siegelMulPhase _ _, ?_⟩
  rw [← Finset.prod_coe_sort (levelFiber h a), ← Equiv.prod_comp e, Fintype.prod_prod_type]
  have hcongr : ∀ j₀ j₁ : Fin (M / N), siegelAtTorsion M (e (j₀, j₁)).1 τ =
      TauCeti.ModularForm.siegelFunction ![( ((a.val 0).val : ℝ) / N + (j₀ : ℝ)) / (M / N : ℕ),
        (((a.val 1).val : ℝ) / N + (j₁ : ℝ)) / (M / N : ℕ)] τ := fun j₀ j₁ => by
    rw [siegelAtTorsion_def]; congr 1; ext i; fin_cases i
    · simpa using he (j₀, j₁) 0
    · simpa using he (j₀, j₁) 1
  simp_rw [hcongr]
  simpa [siegelAtTorsion_def] using
    prod_siegelFunction_mul hd0 (fun i => ((a.val i).val : ℝ) / N) hτ

/-- **Exact Cross-Level Siegel Norm-Product Law across `X(M) → X(N)`**:
`∏ b ∈ levelFiber h a, ‖g_{b/M}(τ)‖ = ‖g_{a/N}(τ)‖`. -/
theorem prod_norm_siegelAtTorsion_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ b ∈ levelFiber h a, ‖siegelAtTorsion M b τ‖ = ‖siegelAtTorsion N a τ‖ := by
  rcases exists_unitNorm_prod_siegelAtTorsion_levelFiber h a hτ with ⟨c, hc, hprod⟩
  rw [← norm_prod, hprod, norm_mul, hc, one_mul]

/-- **Prime-Power Tower Specialization (`X(p^{n+1}) → X(p^n)`)**: exact Siegel norm-product
law across consecutive steps of the `p`-power modular curve tower. -/
theorem prod_norm_siegelAtTorsion_primePow_succ {p n : ℕ} [NeZero p]
    (a : PuncturedTorsion (p ^ n)) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ b ∈ levelFiber (pow_dvd_pow p (Nat.le_succ n)) a, ‖siegelAtTorsion (p ^ (n + 1)) b τ‖ =
      ‖siegelAtTorsion (p ^ n) a τ‖ :=
  prod_norm_siegelAtTorsion_levelFiber (pow_dvd_pow p (Nat.le_succ n)) a hτ

/-- Chinese Remainder Theorem lift of `a ∈ PuncturedTorsion N` with `M`-torsion coordinate
`c : Fin 2 → ZMod M` to `PuncturedTorsion (N * M)` when `Nat.Coprime N M`. -/
def crtTorsionLift {N M : ℕ} (hcop : Nat.Coprime N M) (a : PuncturedTorsion N)
    (c : Fin 2 → ZMod M) : PuncturedTorsion (N * M) :=
  ⟨fun i => (ZMod.chineseRemainder hcop).symm (a.val i, c i), fun h0 => by
    apply a.ne_zero; ext i
    have hi := congrArg (ZMod.chineseRemainder hcop) (congrFun h0 i)
    simp only [RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at hi
    exact congrArg Prod.fst hi⟩

@[simp, grind =]
theorem crtTorsionLift_levelProj_left {N M : ℕ} (hcop : Nat.Coprime N M)
    (a : PuncturedTorsion N) (c : Fin 2 → ZMod M) :
    levelProj (dvd_mul_right N M) (crtTorsionLift hcop a c).val = a.val := by
  ext i; simpa [crtTorsionLift, levelProj_apply, ZMod.chineseRemainder] using
    congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (a.val i, c i))

@[simp, grind =]
theorem crtTorsionLift_levelProj_right {N M : ℕ} (hcop : Nat.Coprime N M)
    (a : PuncturedTorsion N) (c : Fin 2 → ZMod M) :
    levelProj (dvd_mul_left M N) (crtTorsionLift hcop a c).val = c := by
  ext i; simpa [crtTorsionLift, levelProj_apply, ZMod.chineseRemainder] using
    congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (a.val i, c i))

/-- **Coprime-Level Specialization (`X(N * M) → X(N)`)**: for coprime levels `N, M`, the
Chinese Remainder Theorem parametrizes the fiber of `a ∈ PuncturedTorsion N` by `Fin 2 → ZMod M`,
and the product of Siegel norms over this fiber equals `‖siegelAtTorsion N a τ‖`. -/
theorem prod_norm_siegelAtTorsion_coprime {N M : ℕ} [NeZero N] [NeZero M]
    (hcop : Nat.Coprime N M) (a : PuncturedTorsion N) {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ c : Fin 2 → ZMod M, ‖siegelAtTorsion (N * M) (crtTorsionLift hcop a c) τ‖ =
      ‖siegelAtTorsion N a τ‖ := by
  let e : (Fin 2 → ZMod M) ≃
      { b : PuncturedTorsion (N * M) // b ∈ levelFiber (dvd_mul_right N M) a } :=
    { toFun := fun c =>
        ⟨crtTorsionLift hcop a c, mem_levelFiber.mpr (crtTorsionLift_levelProj_left hcop a c)⟩
      invFun := fun b => levelProj (dvd_mul_left M N) b.1.val
      left_inv := fun c => crtTorsionLift_levelProj_right hcop a c
      right_inv := fun ⟨b, hb⟩ => by
        ext i
        have hl : ZMod.castHom (dvd_mul_right N M) (ZMod N) (b.val i) = a.val i := by
          simpa only [levelProj_apply] using congrFun (mem_levelFiber.mp hb) i
        have hpair : ZMod.chineseRemainder hcop (b.val i) =
            (a.val i, levelProj (dvd_mul_left M N) b.val i) := by
          ext; · simpa [ZMod.chineseRemainder] using hl
          · simp [ZMod.chineseRemainder, levelProj_apply]
        change (ZMod.chineseRemainder hcop).symm (a.val i, levelProj (dvd_mul_left M N) b.val i) =
          b.val i
        rw [← hpair, RingEquiv.symm_apply_apply] }
  rw [← prod_norm_siegelAtTorsion_levelFiber (dvd_mul_right N M) a hτ,
    ← Finset.prod_coe_sort (levelFiber (dvd_mul_right N M) a), ← Equiv.prod_comp e]; rfl

private theorem mulFiber_fin_bijection {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d)
    (a : PuncturedTorsion N) (ha : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = a.val) :
    ∃ e : Fin d × Fin d ≃ { b : PuncturedTorsion N // b ∈ mulFiber N d a },
      ∀ p : Fin d × Fin d, ∀ i : Fin 2,
        (((e p).1.val i).val : ℝ) / N =
          (((a.val i).val : ℝ) / N + (if i = 0 then (p.1 : ℝ) else (p.2 : ℝ))) / d := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set q := N / d; have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hN0 hd) hd0
  have hdq : d * q = N := Nat.mul_div_cancel' hd; have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases ha with ⟨c, hc⟩
  have hd_dvd_a : ∀ i : Fin 2, d ∣ (a.val i).val := fun i => by
    have hci : (d : ZMod N) * c i = a.val i := by simpa using congrFun hc i
    have hmod : (d * (c i).val) % N = (a.val i).val := by
      rw [← show ((d * (c i).val : ℕ) : ZMod N) = a.val i by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, hci], ZMod.val_natCast]
    rw [← hmod]; exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_right d _)
  have hka_lt : ∀ i : Fin 2, (a.val i).val / d < q := fun i => by
    rw [Nat.div_lt_iff_lt_mul hd0, mul_comm, hdq]; exact ZMod.val_lt (a.val i)
  have hval_lt : ∀ (i : Fin 2) (j : Fin d), (a.val i).val / d + q * j.val < N := fun i j => by
    have hk := hka_lt i; have hj := j.isLt
    calc (a.val i).val / d + q * j.val < q + q * j.val := by omega
      _ = q * (j.val + 1) := by ring
      _ ≤ q * d := Nat.mul_le_mul_left q hj
      _ = N := by rw [mul_comm, hdq]
  let mkVal : Fin d × Fin d → Fin 2 → ZMod N := fun p i =>
    (((a.val i).val / d + q * (if i = 0 then p.1.val else p.2.val) : ℕ) : ZMod N)
  have hmk_val : ∀ p i, (mkVal p i).val =
      (a.val i).val / d + q * (if i = 0 then p.1.val else p.2.val) := fun p i => by
    refine ZMod.val_natCast_of_lt ?_; split_ifs <;> exact hval_lt i _
  have hmk_mul : ∀ p, (d : ZMod N) • mkVal p = a.val := fun p => by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, mkVal]
    rw [← Nat.cast_mul, mul_add, Nat.mul_div_cancel' (hd_dvd_a i), ← mul_assoc, hdq,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  let toFun : Fin d × Fin d → { b : PuncturedTorsion N // b ∈ mulFiber N d a } := fun p =>
    ⟨⟨mkVal p, fun h0 => a.ne_zero (by rw [← hmk_mul p, h0, smul_zero])⟩,
      mem_mulFiber.mpr (hmk_mul p)⟩
  let invFun : { b : PuncturedTorsion N // b ∈ mulFiber N d a } → Fin d × Fin d := fun b =>
    (⟨(b.1.val 0).val / q, by rw [Nat.div_lt_iff_lt_mul hq0, hdq]; exact ZMod.val_lt _⟩,
     ⟨(b.1.val 1).val / q, by rw [Nat.div_lt_iff_lt_mul hq0, hdq]; exact ZMod.val_lt _⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro ⟨j₀, j₁⟩; ext
    · change (mkVal (j₀, j₁) 0).val / q = j₀.val
      rw [hmk_val, ite_eq_left_iff.mpr fun h => absurd rfl h, Nat.add_mul_div_left _ _ hq0,
        Nat.div_eq_of_lt (hka_lt 0), zero_add]
    · change (mkVal (j₀, j₁) 1).val / q = j₁.val
      rw [hmk_val, ite_eq_right_iff.mpr fun h => absurd h h10, Nat.add_mul_div_left _ _ hq0,
        Nat.div_eq_of_lt (hka_lt 1), zero_add]
  · intro ⟨b, hb⟩
    have hdiv : ∀ i : Fin 2, (b.val i).val = (a.val i).val / d + q * ((b.val i).val / q) :=
      fun i => by
      have hbi : (d : ZMod N) * b.val i = a.val i := by simpa using congrFun (mem_mulFiber.mp hb) i
      have hmod_d : (d * (b.val i).val) % N = (a.val i).val := by
        rw [← show ((d * (b.val i).val : ℕ) : ZMod N) = a.val i by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, hbi], ZMod.val_natCast]
      have hmod_q : (b.val i).val % q = (a.val i).val / d := by
        rw [← show (d * (b.val i).val) % (d * q) / d = (b.val i).val % q by
          rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hd0], hdq, hmod_d]
      rw [← hmod_q, add_comm]; exact (Nat.div_add_mod (b.val i).val q).symm
    ext i; fin_cases i
    · change (((a.val 0).val / d + q * ((b.val 0).val / q) : ℕ) : ZMod N) = b.val 0
      rw [← hdiv 0, ZMod.natCast_zmod_val]
    · change (((a.val 1).val / d + q * ((b.val 1).val / q) : ℕ) : ZMod N) = b.val 1
      rw [← hdiv 1, ZMod.natCast_zmod_val]
  · intro p i; change ((mkVal p i).val : ℝ) / N = _; rw [hmk_val]
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    have hqR : (q : ℝ) = (N : ℝ) / (d : ℝ) := by
      have : (d : ℝ) * (q : ℝ) = (N : ℝ) := by exact_mod_cast hdq
      field_simp [hdR]; linarith
    have hkaR : (((a.val i).val / d : ℕ) : ℝ) = ((a.val i).val : ℝ) / (d : ℝ) := by
      have : (d : ℝ) * (((a.val i).val / d : ℕ) : ℝ) = ((a.val i).val : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (hd_dvd_a i)
      field_simp [hdR]; linarith
    split_ifs <;> push_cast <;> rw [hkaR, hqR] <;> field_simp [hNR, hdR]

/-- **Within-Level Siegel Norm Multiplication Law**: for `d ∣ N`, `0 < d`, and `d`-divisible `a`,
`∏ b ∈ mulFiber N d a, ‖siegelAtTorsion N b τ‖ = ‖siegelAtTorsion N a τ‖`. -/
theorem prod_norm_siegelAtTorsion_mulFiber {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : 0 < d)
    (a : PuncturedTorsion N) (ha : ∃ c : Fin 2 → ZMod N, (d : ZMod N) • c = a.val)
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∏ b ∈ mulFiber N d a, ‖siegelAtTorsion N b τ‖ = ‖siegelAtTorsion N a τ‖ := by
  rcases mulFiber_fin_bijection hd hd0 a ha with ⟨e, he⟩
  rw [← Finset.prod_coe_sort (mulFiber N d a), ← Equiv.prod_comp e, Fintype.prod_prod_type]
  have hcongr : ∀ j₀ j₁ : Fin d,
      ‖siegelAtTorsion N (e (j₀, j₁)).1 τ‖ =
        ‖TauCeti.ModularForm.siegelFunction
          ![(((a.val 0).val : ℝ) / N + (j₀ : ℝ)) / d,
            (((a.val 1).val : ℝ) / N + (j₁ : ℝ)) / d] τ‖ := fun j₀ j₁ => by
    rw [siegelAtTorsion_def]; congr 2; ext i; fin_cases i
    · simpa using he (j₀, j₁) 0
    · simpa using he (j₀, j₁) 1
  simp_rw [hcongr]
  simpa [siegelAtTorsion_def] using
    prod_norm_siegelFunction_mul hd0 (fun i => ((a.val i).val : ℝ) / N) hτ

/-- The even ordinary (`w = 0`, two-dimensional weight-2) punctured Siegel log-norm distribution
`a ↦ log ‖g_{a/N}(τ)‖` on `(ℤ / Nℤ)² \ {0}` for `τ ∈ ℍ`. -/
def siegelLogNormDistrib (N : ℕ) [NeZero N] (τ : UpperHalfPlane) : PuncturedDistribution N 0 ℝ where
  toFun a := Real.log ‖siegelAtTorsion N a τ‖
  map_mulFiber' {d} hd hd0 a ha := by
    rw [pow_zero, one_smul, ← prod_norm_siegelAtTorsion_mulFiber hd hd0 a ha τ.im_pos]
    exact Real.log_prod fun (b : PuncturedTorsion N) _ =>
      norm_ne_zero_iff.mpr (siegelAtTorsion_ne_zero b τ.im_pos)
@[simp, grind =]
theorem siegelLogNormDistrib_apply (N : ℕ) [NeZero N] (τ : UpperHalfPlane)
    (a : PuncturedTorsion N) :
    siegelLogNormDistrib N τ a = Real.log ‖siegelAtTorsion N a τ‖ := by rfl
/-- The Siegel log-norm distribution is even under negation `a ↦ -a`. -/
theorem siegelLogNormDistrib_isEven (N : ℕ) [NeZero N] (τ : UpperHalfPlane) :
    (siegelLogNormDistrib N τ).IsEven :=
  (PuncturedDistribution.isEven_def _).mpr fun a => by
    rw [siegelLogNormDistrib_apply, siegelLogNormDistrib_apply,
      norm_siegelAtTorsion_neg a τ.im_pos]
/-- Cross-level additivity of `siegelLogNormDistrib` across `levelFiber h a` for `N ∣ M`. -/
theorem siegelLogNormDistrib_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (τ : UpperHalfPlane) (a : PuncturedTorsion N) :
    ∑ b ∈ levelFiber h a, siegelLogNormDistrib M τ b = siegelLogNormDistrib N τ a := by
  simp_rw [siegelLogNormDistrib_apply]
  rw [← Real.log_prod fun (b : PuncturedTorsion M) _ =>
      norm_ne_zero_iff.mpr (siegelAtTorsion_ne_zero b τ.im_pos),
    prod_norm_siegelAtTorsion_levelFiber h a τ.im_pos]

end CrossLevelNormLaw

/-! ### Section 4: Logarithmic Cusp-Order Distribution and `SL(2, ℤ)` Cusp Compatibility -/

section CuspOrderAndSL2

/-- Rational cusp-order punctured distribution `a ↦ (1 / 2) B₂(a₀ / N)` on `(ℤ / Nℤ)² \ {0}`. -/
def siegelCuspOrderRat (N : ℕ) [NeZero N] : PuncturedDistribution N 0 ℚ :=
  (1 / 2 : ℚ) • bernoulliTwoDistrib N
@[simp, grind =]
theorem siegelCuspOrderRat_apply (N : ℕ) [NeZero N] (a : PuncturedTorsion N) :
    siegelCuspOrderRat N a = (1 / 2 : ℚ) * bernoulliTwoDistrib N a := by rfl
/-- Real-valued cusp-order punctured distribution `a ↦ (1 / 2) B₂(a₀ / N)`. -/
def siegelCuspOrder (N : ℕ) [NeZero N] : PuncturedDistribution N 0 ℝ :=
  (siegelCuspOrderRat N).map (Rat.castHom ℝ).toAddMonoidHom
@[simp, grind =]
theorem siegelCuspOrder_apply (N : ℕ) [NeZero N] (a : PuncturedTorsion N) :
    siegelCuspOrder N a = (siegelCuspOrderRat N a : ℝ) := by
  rw [siegelCuspOrder, PuncturedDistribution.map_apply]; rfl
/-- Explicit quadratic evaluation of `siegelCuspOrder N a` in terms of `bernoulliFun 2`. -/
theorem siegelCuspOrder_eq_bernoulliFun (N : ℕ) [NeZero N] (a : PuncturedTorsion N) :
    siegelCuspOrder N a = bernoulliFun 2 (((a.val 0).val : ℝ) / N) / 2 := by
  rw [siegelCuspOrder_apply, siegelCuspOrderRat_apply, bernoulliTwoDistrib_eq_quad,
    bernoulliFun_two]; push_cast; ring
/-- The cusp-order distribution `siegelCuspOrder N` is even. -/
theorem siegelCuspOrder_isEven (N : ℕ) [NeZero N] : (siegelCuspOrder N).IsEven :=
  (PuncturedDistribution.isEven_def _).mpr fun a => by
    simp only [siegelCuspOrder_apply, siegelCuspOrderRat_apply]
    rw [(PuncturedDistribution.isEven_def _).mp (bernoulliTwoDistrib_isEven N) a]
/-- The cusp-order distribution `siegelCuspOrder N` satisfies the Kubert zero-sum condition. -/
theorem siegelCuspOrder_isZeroSum (N : ℕ) [NeZero N] : (siegelCuspOrder N).IsZeroSum :=
  (PuncturedDistribution.isZeroSum_def _).mpr fun {d} hd hd1 => by
    simp_rw [siegelCuspOrder_apply, siegelCuspOrderRat_apply]
    have hq : ∑ b ∈ Finset.univ.filter (fun b : PuncturedTorsion N => (d : ZMod N) • b.val = 0),
        ((1 / 2 : ℚ) * bernoulliTwoDistrib N b) = 0 := by
      rw [← Finset.mul_sum,
        (PuncturedDistribution.isZeroSum_def _).mp (bernoulliTwoDistrib_isZeroSum N) hd hd1,
        mul_zero]
    exact_mod_cast hq
/-- Cross-level sum compatibility of `siegelCuspOrder` across `levelFiber h a` for `N ∣ M`. -/
theorem siegelCuspOrder_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) :
    ∑ b ∈ levelFiber h a, siegelCuspOrder M b = siegelCuspOrder N a := by
  simp_rw [siegelCuspOrder_apply, siegelCuspOrderRat_apply]
  have hq : ∑ b ∈ levelFiber h a, ((1 / 2 : ℚ) * bernoulliTwoDistrib M b) =
      (1 / 2 : ℚ) * bernoulliTwoDistrib N a := by
    rw [← Finset.mul_sum, bernoulliTwoDistrib_levelFiber h a]
  exact_mod_cast hq
/-- Exact weight-2 (`d ^ (2 - 1)`) cross-level distribution law for the normalized cusp-order
map `N⁻¹ * siegelCuspOrder N`. -/
theorem siegelCuspOrderNormalized_levelFiber {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (a : PuncturedTorsion N) :
    (N : ℝ)⁻¹ * siegelCuspOrder N a =
      ((M / N : ℕ) : ℝ) ^ (2 - 1) * ∑ b ∈ levelFiber h a, (M : ℝ)⁻¹ * siegelCuspOrder M b := by
  have hR : ((N : ℚ)⁻¹ * bernoulliTwoDistrib N a : ℝ) =
      (((M / N : ℕ) : ℚ) ^ (2 - 1) *
        ∑ b ∈ levelFiber h a, (M : ℚ)⁻¹ * bernoulliTwoDistrib M b : ℝ) := by
    exact_mod_cast bernoulliTwoNormalized_levelFiber h a
  simp_rw [siegelCuspOrder_apply, siegelCuspOrderRat_apply]; push_cast at hR ⊢
  calc (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * (bernoulliTwoDistrib N a : ℝ))
      = (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * (bernoulliTwoDistrib N a : ℝ)) := by ring
    _ = (1 / 2 : ℝ) * (((M / N : ℕ) : ℝ) *
          ∑ b ∈ levelFiber h a, (M : ℝ)⁻¹ * (bernoulliTwoDistrib M b : ℝ)) := by
        simpa using congrArg ((1 / 2 : ℝ) * ·) hR
    _ = ((M / N : ℕ) : ℝ) ^ (2 - 1) *
          ∑ b ∈ levelFiber h a, (M : ℝ)⁻¹ * ((1 / 2 : ℝ) * (bernoulliTwoDistrib M b : ℝ)) := by
        simp only [Nat.reduceSub, pow_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
/-- **Analytic Cusp-Order Limit Theorem at `i∞`**: for every `N ≠ 0` and `a ∈ PuncturedTorsion N`,
`log ‖g_{a/N}(τ)‖ / log ‖q‖ → (1 / 2) B₂(a₀ / N) = siegelCuspOrder N a` as `Im(τ) → +∞`. -/
theorem tendsto_log_norm_siegelAtTorsion_div_log_norm_q (N : ℕ) [NeZero N]
    (a : PuncturedTorsion N) :
    Filter.Tendsto (fun τ : UpperHalfPlane => Real.log ‖siegelAtTorsion N a τ‖ /
        Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖)
      UpperHalfPlane.atImInfty (nhds (siegelCuspOrder N a)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [siegelCuspOrder_eq_bernoulliFun]
  exact TauCeti.ModularForm.tendsto_log_norm_siegelFunction_div_log_norm_q (by positivity)
    (by rw [div_lt_one hN]; exact_mod_cast ZMod.val_lt (a.val 0)) (torsionVec_not_intCast a)
/-- Reduction homomorphism `SL(2, ℤ) →* GL (Fin 2) (ZMod N)` reducing matrix entries mod `N`. -/
def sl2ToGLMod (N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) (ZMod N) :=
  Matrix.SpecialLinearGroup.mapGL (ZMod N)
@[simp, grind =]
theorem sl2ToGLMod_coe_matrix (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((sl2ToGLMod N γ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) :=
  Matrix.SpecialLinearGroup.mapGL_coe_matrix γ
/-- **`SL(2, ℤ)` Norm-Equivariance of `siegelAtTorsion`**:
`‖g_{a/N}(γ • τ)‖ = ‖g_{(a · γ)/N}(τ)‖` for every `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`. -/
theorem norm_siegelAtTorsion_smul {N : ℕ} [NeZero N] (a : PuncturedTorsion N)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    ‖siegelAtTorsion N a ↑(γ • τ)‖ = ‖siegelAtTorsion N (a.actMat (sl2ToGLMod N γ)) τ‖ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ with ⟨ε, hε12, hε⟩
  have hε_norm : ‖ε‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (by decide : 12 ≠ 0)).mp
    (by rw [← norm_pow, hε12, norm_one])
  rw [siegelAtTorsion_def, hε (fun i => ((a.val i).val : ℝ) / N) τ, norm_mul, hε_norm, one_mul,
    siegelAtTorsion_def]
  refine norm_siegelFunction_of_sub_int (fun j => ?_) τ.im_pos
  let numL : ℤ := ∑ i : Fin 2, ((a.val i).val : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) i j
  let numR : ℤ := (((a.actMat (sl2ToGLMod N γ)).val j).val : ℤ)
  have hmod : ((numL - numR : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    simp only [numL, numR, PuncturedTorsion.val_actMat, sl2ToGLMod_coe_matrix, Matrix.vecMul,
      dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    push_cast; simp only [ZMod.natCast_zmod_val]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (numL - numR) N).mp hmod with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [show ((fun i => ((a.val i).val : ℝ) / N) ᵥ*
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) j = (numL : ℝ) / N by
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Int.coe_castRingHom, numL]
    push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring]
  have hsubR : (numL : ℝ) - (numR : ℝ) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
  change (numL : ℝ) / N - (numR : ℝ) / N = (k : ℝ); rw [← sub_div, hsubR, mul_div_cancel_left₀ _ hN]

/-- **`SL(2, ℤ)`-Equivariance of `siegelLogNormDistrib`**:
`(sl2ToGLMod N γ • siegelLogNormDistrib N τ) a = log ‖g_{a/N}(γ • τ)‖`. -/
theorem sl2_smul_siegelLogNormDistrib {N : ℕ} [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (a : PuncturedTorsion N) :
    (sl2ToGLMod N γ • siegelLogNormDistrib N τ) a = Real.log ‖siegelAtTorsion N a ↑(γ • τ)‖ := by
  rw [PuncturedDistribution.gl_smul_apply, siegelLogNormDistrib_apply,
    norm_siegelAtTorsion_smul a γ τ]

/-- **Cusp-Order Limit at Arbitrary Cusps `γ(i∞)`**: for any `γ ∈ SL(2, ℤ)`,
`log ‖g_{a/N}(γ • τ)‖ / log ‖q‖ → (sl2ToGLMod N γ • siegelCuspOrder N) a` as `Im(τ) → +∞`. -/
theorem tendsto_log_norm_siegelAtTorsion_smul_div_log_norm_q (N : ℕ) [NeZero N]
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : PuncturedTorsion N) :
    Filter.Tendsto (fun τ : UpperHalfPlane => Real.log ‖siegelAtTorsion N a ↑(γ • τ)‖ /
        Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖)
      UpperHalfPlane.atImInfty (nhds ((sl2ToGLMod N γ • siegelCuspOrder N) a)) := by
  simp_rw [norm_siegelAtTorsion_smul a γ, PuncturedDistribution.gl_smul_apply]
  exact tendsto_log_norm_siegelAtTorsion_div_log_norm_q N (a.actMat (sl2ToGLMod N γ))

end CuspOrderAndSL2

/-! ### Section 5: Geometric Cusp Orbits, Quadratic Rank Hierarchy, and Pack Witnesses -/

section CongruenceSubgroupRanks

open scoped MatrixGroups

/-- Geometric number of cusps `|H \ ℙ¹(ℚ)|` of a subgroup `H ≤ SL(2, ℤ)`, defined via the
canonical Fuchsian cusp-orbit space `(H.map sl2zToPSL2R).CuspOrbit`. -/
def modularCuspCount (H : Subgroup SL(2, ℤ)) : ℕ := Nat.card (H.map sl2zToPSL2R).CuspOrbit
/-- Definitional expansion of `modularCuspCount`. -/
theorem modularCuspCount_def (H : Subgroup SL(2, ℤ)) :
    modularCuspCount H = Nat.card (H.map sl2zToPSL2R).CuspOrbit := by rfl
/-- Geometric modular unit rank `|H \ ℙ¹(ℚ)| - 1` of a subgroup `H ≤ SL(2, ℤ)`. -/
def modularUnitRank (H : Subgroup SL(2, ℤ)) : ℕ := modularCuspCount H - 1
/-- Definitional expansion of `modularUnitRank`. -/
theorem modularUnitRank_def (H : Subgroup SL(2, ℤ)) :
    modularUnitRank H = modularCuspCount H - 1 := by rfl
/-- Geometric cusp count of the principal congruence subgroup `Γ(N)`. -/
abbrev cuspCountGamma (N : ℕ) : ℕ := modularCuspCount (CongruenceSubgroup.Gamma N)
/-- Geometric cusp count of the congruence subgroup `Γ₁(N)`. -/
abbrev cuspCountGamma1 (N : ℕ) : ℕ := modularCuspCount (CongruenceSubgroup.Gamma1 N)
/-- Geometric cusp count of the congruence subgroup `Γ₀(N)`. -/
abbrev cuspCountGamma0 (N : ℕ) : ℕ := modularCuspCount (CongruenceSubgroup.Gamma0 N)
/-- Geometric modular unit rank of the principal congruence subgroup `Γ(N)`. -/
abbrev unitRankGamma (N : ℕ) : ℕ := modularUnitRank (CongruenceSubgroup.Gamma N)
/-- Geometric modular unit rank of the congruence subgroup `Γ₁(N)`. -/
abbrev unitRankGamma1 (N : ℕ) : ℕ := modularUnitRank (CongruenceSubgroup.Gamma1 N)
/-- Geometric modular unit rank of the congruence subgroup `Γ₀(N)`. -/
abbrev unitRankGamma0 (N : ℕ) : ℕ := modularUnitRank (CongruenceSubgroup.Gamma0 N)

private theorem sl2_det_eq_one (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact γ.prop
private theorem isPrimitive_primePow_neg {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {a : PuncturedTorsion (p ^ n)} (ha : a.IsPrimitive) : (-a).IsPrimitive := by
  rw [PuncturedTorsion.isPrimitive_primePow_iff hp hn] at ha ⊢
  simpa [PuncturedTorsion.val_neg, dvd_neg] using ha

private def sl2FirstColMod {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (γ : SL(2, ℤ)) :
    PrimitiveTorsion p n := by
  have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have hdet : ((γ 0 0 : ℤ) : ZMod (p ^ n)) * ((γ 1 1 : ℤ) : ZMod (p ^ n)) -
      ((γ 0 1 : ℤ) : ZMod (p ^ n)) * ((γ 1 0 : ℤ) : ZMod (p ^ n)) = 1 := by
    simpa using congrArg (Int.cast (R := ZMod (p ^ n))) (sl2_det_eq_one γ)
  let v : Fin 2 → ZMod (p ^ n) := ![(γ 0 0 : ZMod (p ^ n)), (γ 1 0 : ZMod (p ^ n))]
  have hv0 : v ≠ 0 := fun h0 => by
    have h00 : ((γ 0 0 : ℤ) : ZMod (p ^ n)) = 0 := congrFun h0 0
    have h10 : ((γ 1 0 : ℤ) : ZMod (p ^ n)) = 0 := congrFun h0 1
    rw [h00, h10, zero_mul, mul_zero, sub_self] at hdet; exact zero_ne_one hdet
  refine ⟨⟨v, hv0⟩, (PuncturedTorsion.isPrimitive_primePow_iff hp hn _).mpr ?_⟩
  rintro ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩⟩
  have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)) hdet
  have : Fact p.Prime := ⟨hp⟩
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hu0 hu1
  rw [hu0, hu1] at hcast
  simp only [map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero, sub_self,
    map_one] at hcast
  exact zero_ne_one hcast
private def sl2HalfPrim {p n : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n)
    (γ : SL(2, ℤ)) : HalfPrimitive p n :=
  let b := sl2FirstColMod hp hn γ
  if h : IsHalfPos b.1 then ⟨b, h⟩
  else ⟨⟨-b.1, isPrimitive_primePow_neg hp hn b.2⟩, (isHalfPos_neg_iff hodd.pow b.1).mpr h⟩
private theorem sl2HalfPrim_eq_iff {p n : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) (γ γ' : SL(2, ℤ)) :
    sl2HalfPrim hp hodd hn γ = sl2HalfPrim hp hodd hn γ' ↔
      (sl2FirstColMod hp hn γ).1 = (sl2FirstColMod hp hn γ').1 ∨
        (sl2FirstColMod hp hn γ).1 = -(sl2FirstColMod hp hn γ').1 := by
  constructor
  · intro h
    have hv := congrArg (fun x : HalfPrimitive p n => x.1.1) h; dsimp only [sl2HalfPrim] at hv
    by_cases h1 : IsHalfPos (sl2FirstColMod hp hn γ).1 <;>
      by_cases h2 : IsHalfPos (sl2FirstColMod hp hn γ').1 <;>
      simp only [h1, h2, ↓reduceDIte] at hv
    · exact Or.inl hv
    · exact Or.inr hv
    · exact Or.inr (neg_eq_iff_eq_neg.mp hv)
    · exact Or.inl (neg_inj.mp hv)
  · rintro (h | h)
    · simp only [sl2HalfPrim, show sl2FirstColMod hp hn γ = sl2FirstColMod hp hn γ' from
        Subtype.ext h]
    · have hiff : IsHalfPos (sl2FirstColMod hp hn γ).1 ↔ ¬ IsHalfPos (sl2FirstColMod hp hn γ').1 :=
        by rw [h]; exact isHalfPos_neg_iff hodd.pow _
      by_cases h2 : IsHalfPos (sl2FirstColMod hp hn γ').1
      · have h1 : ¬ IsHalfPos (sl2FirstColMod hp hn γ).1 := fun hc => hiff.mp hc h2
        apply Subtype.ext; apply Subtype.ext; simp only [sl2HalfPrim, h1, h2, ↓reduceDIte]; simp [h]
      · have h1 : IsHalfPos (sl2FirstColMod hp hn γ).1 := hiff.mpr h2
        apply Subtype.ext; apply Subtype.ext; simp only [sl2HalfPrim, h1, h2, ↓reduceDIte]; simp [h]
private theorem cuspOrbit_gamma_eq_iff_firstCol {p n : ℕ} [NeZero p] (hp : p.Prime) (hn : 1 ≤ n)
    (γ γ' : SL(2, ℤ)) :
    (CongruenceSubgroup.Gamma (p ^ n)).cuspOrbitOfSL2Z γ =
        (CongruenceSubgroup.Gamma (p ^ n)).cuspOrbitOfSL2Z γ' ↔
      (sl2FirstColMod hp hn γ).1 = (sl2FirstColMod hp hn γ').1 ∨
        (sl2FirstColMod hp hn γ).1 = -(sl2FirstColMod hp hn γ').1 := by
  set N := p ^ n
  let φ : SL(2, ℤ) →* SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  have hφ_ent : ∀ (A : SL(2, ℤ)) (i j : Fin 2), (φ A) i j = (A i j : ZMod N) := fun _ _ _ => rfl
  rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
  constructor
  · rintro ⟨h, hh, h10⟩
    set M : SL(2, ℤ) := γ⁻¹ * h * γ'
    have hMdet : M 0 0 * M 1 1 = 1 := by
      have hd := sl2_det_eq_one M; rw [h10, mul_zero, sub_zero] at hd; exact hd
    have hM00 : M 0 0 = 1 ∨ M 0 0 = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hMdet with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hφeq : φ γ' = φ γ * φ M := by
      have hm : φ (h * γ') = φ (γ * M) := congrArg φ (by simp [M, mul_assoc])
      rwa [map_mul, CongruenceSubgroup.Gamma_mem'.mp hh, one_mul, map_mul] at hm
    have hent : ∀ i : Fin 2, (γ' i 0 : ZMod N) = (γ i 0 : ZMod N) * (M 0 0 : ZMod N) := fun i => by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hφ_ent, h10] using
        congrFun (congrFun (congrArg Subtype.val hφeq) i) 0
    rcases hM00 with h1 | h1
    · left; ext i; fin_cases i <;> simp [sl2FirstColMod, hent, h1]
    · right; ext i; fin_cases i <;> simp [sl2FirstColMod, PuncturedTorsion.val_neg, hent, h1]
  · have hpos : ∀ σ σ' : SL(2, ℤ),
        (σ' 0 0 : ZMod N) = (σ 0 0 : ZMod N) → (σ' 1 0 : ZMod N) = (σ 1 0 : ZMod N) →
        ∃ h ∈ CongruenceSubgroup.Gamma N, (σ⁻¹ * h * σ') 1 0 = 0 := by
      intro σ σ' h00 h10
      set M : SL(2, ℤ) := σ⁻¹ * σ'
      set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
      have hdet : a * d - b * c = 1 := sl2_det_eq_one M
      have hcol : ∀ k : Fin 2, (φ σ') k 0 = (φ σ) k 0 := fun k => by
        fin_cases k <;> simp [hφ_ent, h00, h10]
      have hM_col : ∀ i : Fin 2, (φ M) i 0 = (1 : SL(2, ZMod N)) i 0 := fun i => by
        have h1 : (φ M) i 0 = ((φ σ)⁻¹ * φ σ') i 0 := by simp [M]
        rw [h1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]; simp_rw [hcol]
        rw [← Matrix.mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      have ha : (a : ZMod N) = 1 := by simpa [a, hφ_ent] using hM_col 0
      have hc : (c : ZMod N) = 0 := by simpa [c, hφ_ent] using hM_col 1
      have hd : (d : ZMod N) = 1 := by
        have := congrArg (Int.cast (R := ZMod N)) hdet
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, ha, hc, one_mul, mul_zero,
          sub_zero] at this; exact this
      let h' : SL(2, ℤ) := ⟨!![d - b * c, b * (a - 1); -c, a], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith⟩
      have hh' : h' ∈ CongruenceSubgroup.Gamma N := by
        rw [CongruenceSubgroup.Gamma_mem]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h', ha, hc, hd]
      refine ⟨σ * h' * σ⁻¹, (CongruenceSubgroup.Gamma_normal N).conj_mem h' hh' σ, ?_⟩
      rw [show σ⁻¹ * (σ * h' * σ⁻¹) * σ' = h' * M by simp [M, mul_assoc]]
      change ((h' : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h', a, c]; ring
    rintro (h | h)
    · exact hpos γ γ'
        (by simpa [sl2FirstColMod] using (congrFun (congrArg PuncturedTorsion.val h) 0).symm)
        (by simpa [sl2FirstColMod] using (congrFun (congrArg PuncturedTorsion.val h) 1).symm)
    · rcases hpos γ (-γ')
        (by simpa [sl2FirstColMod, PuncturedTorsion.val_neg] using
          (congrFun (congrArg PuncturedTorsion.val h) 0).symm)
        (by simpa [sl2FirstColMod, PuncturedTorsion.val_neg] using
          (congrFun (congrArg PuncturedTorsion.val h) 1).symm) with ⟨g, hg, hzero⟩
      exact ⟨g, hg, by simpa using hzero⟩
private theorem prime_dvd_finset_prod {r : ℕ} (hr : r.Prime) :
    ∀ {s : Finset ℕ}, r ∣ ∏ q ∈ s, q → ∃ q ∈ s, r ∣ q := by
  classical
  intro s; induction s using Finset.induction with
  | empty => intro h; exact absurd h (by simpa using hr.not_dvd_one)
  | insert a s ha ih =>
    intro h; rw [Finset.prod_insert ha] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hq, hrq⟩; exact ⟨q, Finset.mem_insert_of_mem hq, hrq⟩
private theorem exists_coprime_add_mul_pow {p n : ℕ} (hp : p.Prime) (a b : ℕ) (ha : ¬ p ∣ a) :
    ∃ k : ℕ, Nat.Coprime a (b + k * p ^ n) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero p)
  set k := ∏ r ∈ a.primeFactors.filter (fun r => ¬ r ∣ b), r
  refine ⟨k, Nat.coprime_of_dvd fun r hr hra hrm => ?_⟩
  have hrp : ¬ r ∣ p ^ n := fun hdvd =>
    ha (((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd)) ▸ hra)
  by_cases hrb : r ∣ b
  · rcases prime_dvd_finset_prod hr
      ((hr.dvd_mul.mp ((Nat.dvd_add_right hrb).mp hrm)).resolve_right hrp) with ⟨q, hq, hrq⟩
    have hq' := Finset.mem_filter.mp hq
    exact hq'.2 (((Nat.prime_dvd_prime_iff_eq hr (Nat.mem_primeFactors.mp hq'.1).1).mp hrq) ▸ hrb)
  · exact hrb ((Nat.dvd_add_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hra, ha0⟩, hrb⟩)) _)).mp hrm)
private theorem sl2HalfPrim_surjective {p n : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) : Function.Surjective (sl2HalfPrim hp hodd hn) := by
  intro b
  have hnot : ¬ (p ∣ (b.1.1.val 0).val ∧ p ∣ (b.1.1.val 1).val) := by
    rintro ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
    apply (PuncturedTorsion.isPrimitive_primePow_iff hp hn b.1.1).mp b.1.2
    exact ⟨⟨k0, by rw [← ZMod.natCast_zmod_val (b.1.1.val 0), hk0, Nat.cast_mul]⟩,
      ⟨k1, by rw [← ZMod.natCast_zmod_val (b.1.1.val 1), hk1, Nat.cast_mul]⟩⟩
  have hlift : ∃ a c : ℕ, Nat.Coprime a c ∧
      (a : ZMod (p ^ n)) = b.1.1.val 0 ∧ (c : ZMod (p ^ n)) = b.1.1.val 1 := by
    by_cases h0 : p ∣ (b.1.1.val 0).val
    · rcases exists_coprime_add_mul_pow (n := n) hp (b.1.1.val 1).val (b.1.1.val 0).val
        (fun h1 => hnot ⟨h0, h1⟩) with ⟨k, hk⟩
      exact ⟨(b.1.1.val 0).val + k * p ^ n, (b.1.1.val 1).val, hk.symm, by simp, by simp⟩
    · rcases exists_coprime_add_mul_pow (n := n) hp (b.1.1.val 0).val (b.1.1.val 1).val h0 with
        ⟨k, hk⟩
      exact ⟨(b.1.1.val 0).val, (b.1.1.val 1).val + k * p ^ n, hk, by simp, by simp⟩
  rcases hlift with ⟨a, c, hcop, ha, hc⟩
  rcases Nat.isCoprime_iff_coprime.mpr hcop with ⟨u, v, huv⟩
  let γ : SL(2, ℤ) := ⟨!![(a : ℤ), -v; (c : ℤ), u], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith⟩
  refine ⟨γ, Subtype.ext ?_⟩
  have hcol : sl2FirstColMod hp hn γ = b.1 := by
    apply Subtype.ext; ext i; fin_cases i
    · simpa [sl2FirstColMod, γ] using ha
    · simpa [sl2FirstColMod, γ] using hc
  simp [sl2HalfPrim, hcol, b.2]
/-- **Exact Geometric Cusp-Orbit Bijection for `Γ(p ^ n)`**: for every odd prime `p` and `n ≥ 1`,
the Fuchsian cusp orbits of `Γ(p ^ n)` are in canonical bijection with `HalfPrimitive p n`. -/
def gammaCuspOrbitEquivHalfPrimitive {p n : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) :
    ((CongruenceSubgroup.Gamma (p ^ n)).map sl2zToPSL2R).CuspOrbit ≃ HalfPrimitive p n :=
  let f := (CongruenceSubgroup.Gamma (p ^ n)).cuspOrbitOfSL2Z
  let g := sl2HalfPrim hp hodd hn
  have hf : Function.Surjective f := Subgroup.cuspOrbitOfSL2Z_surjective _
  have hg : Function.Surjective g := sl2HalfPrim_surjective hp hodd hn
  have heq : ∀ γ γ', f γ = f γ' ↔ g γ = g γ' := fun γ γ' =>
    (cuspOrbit_gamma_eq_iff_firstCol hp hn γ γ').trans (sl2HalfPrim_eq_iff hp hodd hn γ γ').symm
  { toFun := fun C => g (Function.surjInv hf C)
    invFun := fun b => f (Function.surjInv hg b)
    left_inv := fun C => ((heq _ _).mpr (Function.surjInv_eq hg _)).trans (Function.surjInv_eq hf C)
    right_inv := fun b =>
      ((heq _ _).mp (Function.surjInv_eq hf _)).trans (Function.surjInv_eq hg b) }
/-- Exact prime-power cusp count of `Γ(p ^ n)` for an odd prime `p` and `n ≥ 1`:
`cuspCountGamma (p ^ n) = (p^{2n} - p^{2(n-1)}) / 2`. -/
theorem cuspCountGamma_primePow {p n : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hn : 1 ≤ n) :
    cuspCountGamma (p ^ n) = (p ^ (2 * n) - p ^ (2 * (n - 1))) / 2 := by
  rw [cuspCountGamma, modularCuspCount_def,
    Nat.card_congr (gammaCuspOrbitEquivHalfPrimitive hp hodd hn),
    Nat.card_eq_fintype_card, card_halfPrimitive hp hodd hn]

/-- Exact prime-power cusp count of `Γ₁(p ^ n)` for an odd prime `p` and `n ≥ 1`:
`cuspCountGamma1 (p ^ n) = (∑_{k=0}^n φ(p^k) φ(p^{n-k})) / 2`. -/
theorem cuspCountGamma1_primePow {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n) :
    cuspCountGamma1 (p ^ n) =
      (∑ k ∈ Finset.range (n + 1), Nat.totient (p ^ k) * Nat.totient (p ^ (n - k))) / 2 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hp3 : 3 ≤ p := by rcases hodd with ⟨m, rfl⟩; have := hp.two_le; omega
  have h2lt : 2 < p ^ n := lt_of_lt_of_le (by omega) (le_trans hp3 (Nat.le_self_pow (by omega) p))
  have hne4 : p ^ n ≠ 4 := fun h => by
    have hodd' : Odd (p ^ n) := hodd.pow; rw [h] at hodd'; exact absurd hodd' (by decide)
  have h := TauCeti.card_cuspOrbit_Gamma1 (p ^ n) h2lt hne4
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.totient (p ^ k) * Nat.totient (p ^ n / p ^ k) =
      ∑ k ∈ Finset.range (n + 1), Nat.totient (p ^ k) * Nat.totient (p ^ (n - k)) :=
    Finset.sum_congr rfl fun k hk => by
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp.pos]
  rw [cuspCountGamma1, modularCuspCount_def]; simp only [Function.Embedding.coeFn_mk] at h
  rw [hsum] at h; omega
/-- Exact prime-power cusp count of `Γ₀(p ^ n)` for any prime `p`:
`cuspCountGamma0 (p ^ n) = ∑_{k=0}^n φ(gcd(p^k, p^{n-k}))`. -/
theorem cuspCountGamma0_primePow {p n : ℕ} (hp : p.Prime) :
    cuspCountGamma0 (p ^ n) =
      ∑ k ∈ Finset.range (n + 1), Nat.totient (Nat.gcd (p ^ k) (p ^ (n - k))) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [cuspCountGamma0, modularCuspCount_def, TauCeti.card_cuspOrbit_Gamma0,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_congr rfl fun k hk => by
    simp only [Function.Embedding.coeFn_mk,
      Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp.pos]
/-- The geometric cusp count of `X(p ^ n)` equals the `ℤ`-rank of the universal even Kubert
module. -/
theorem cuspCountGamma_eq_finrank_evenKubert {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hodd : Odd p) (hn : 1 ≤ n) :
    cuspCountGamma (p ^ n) = Module.finrank ℤ (UniversalEvenKubertModule (p ^ n) 0) := by
  rw [cuspCountGamma_primePow hp hodd hn, finrank_universalEvenKubert hp hodd hn 0]
/-- The geometric modular unit rank of `X(p ^ n)` equals the dimension of the nonsplit Cartan
augmentation hyperplane `I_{C_n / {±1}}`. -/
theorem unitRankGamma_eq_finrank_cartanAug {p n : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    (hn : 1 ≤ n) {t d : ℤ} (hns : IsNonsplitQuad p t d) :
    unitRankGamma (p ^ n) = Module.finrank ℂ (augmentationSubmodule (EvenCartanQuot p n t d)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; change cuspCountGamma (p ^ n) - 1 = _
  rw [cuspCountGamma_primePow hp.out (hp.out.odd_of_ne_two hodd) hn,
    finrank_evenCartanQuot_augmentation hodd hn hns]

private theorem two_dvd_primePow_sq_sub {p n : ℕ} (hodd : Odd p) :
    2 ∣ p ^ (2 * n) - p ^ (2 * (n - 1)) := by
  have hp0 : 0 < p := by rcases hodd with ⟨k, rfl⟩; omega
  have hle : p ^ (2 * (n - 1)) ≤ p ^ (2 * n) := Nat.pow_le_pow_right hp0 (by omega)
  rcases hodd.pow (n := 2 * n) with ⟨a, ha⟩; rcases hodd.pow (n := 2 * (n - 1)) with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- Factorization `2 * cuspCountGamma (p ^ n) = φ(p^n) * |ℙ¹(ℤ / p^n ℤ)|` for odd prime `p`,
`n ≥ 1`. -/
theorem two_mul_cuspCountGamma_eq_totient_mul_projLine {p n : ℕ} [NeZero p] (hp : p.Prime)
    (hodd : Odd p) (hn : 1 ≤ n) :
    2 * cuspCountGamma (p ^ n) = Nat.totient (p ^ n) * Fintype.card (ProjLine p n) := by
  rw [cuspCountGamma_primePow hp hodd hn, Nat.mul_div_cancel' (two_dvd_primePow_sq_sub hodd),
    Nat.totient_prime_pow hp hn, card_projLine]
  have hpn : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h2n : p ^ (2 * n) = p ^ (2 * (n - 1)) * p ^ 2 := by rw [← pow_add]; congr 1; omega
  have hmul : p ^ (n - 1) * (p - 1) * (p ^ (n - 1) * p + p ^ (n - 1)) =
      p ^ (2 * (n - 1)) * (p ^ 2 - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
    rw [show (p : ℤ) ^ (2 * (n - 1)) = (p : ℤ) ^ (n - 1) * (p : ℤ) ^ (n - 1) by
      rw [← pow_add, two_mul]]; ring
  rw [hpn, hmul, h2n, Nat.mul_sub (p ^ (2 * (n - 1))) (p ^ 2) 1, mul_one]
/-- Exact prime-level cusp count for `Γ₀(p)`: `cuspCountGamma0 p = 2` for every prime `p`. -/
theorem cuspCountGamma0_prime_one {p : ℕ} (hp : p.Prime) : cuspCountGamma0 p = 2 := by
  have : Fact p.Prime := ⟨hp⟩; exact TauCeti.card_cuspOrbit_Gamma0_of_prime
/-- Exact prime-level cusp count for `Γ₁(p)`: `cuspCountGamma1 p = p - 1` for every odd prime
`p`. -/
theorem cuspCountGamma1_prime_one {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    cuspCountGamma1 p = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact TauCeti.card_cuspOrbit_Gamma1_of_prime (by rintro rfl; exact absurd hodd (by decide))
/-- Exact prime-level cusp count for `Γ(p)`: `cuspCountGamma p = (p² - 1) / 2` for every odd
prime `p`. -/
theorem cuspCountGamma_prime_one {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    cuspCountGamma p = (p ^ 2 - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa using cuspCountGamma_primePow (n := 1) hp hodd le_rfl
/-- Exact prime-square cusp count for `Γ₀(p²)`: `cuspCountGamma0 (p ^ 2) = p + 1` for every
prime `p`. -/
theorem cuspCountGamma0_prime_two {p : ℕ} (hp : p.Prime) : cuspCountGamma0 (p ^ 2) = p + 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [cuspCountGamma0_primePow hp]; simp [Finset.sum_range_succ, Nat.totient_prime hp]; omega
private theorem two_dvd_sum_totient_prod {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n) :
    2 ∣ ∑ k ∈ Finset.range (n + 1), Nat.totient (p ^ k) * Nat.totient (p ^ (n - k)) := by
  refine Finset.dvd_sum fun k _ => ?_
  have hp2 : 2 ∣ p - 1 := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.sub_zero, Nat.totient_prime_pow hp hn]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp2 _) _
  · rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk0)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
private theorem nat_add_one_lt_pow {p n : ℕ} (hp : 5 ≤ p) (hn : 1 ≤ n) : n + 1 < p ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have := Nat.mul_lt_mul_of_pos_left (ih hk) (by decide : 0 < 2)
      have := Nat.mul_le_mul_right (p ^ k) (show 2 ≤ p by omega); rw [pow_succ']; omega
/-- **Strict Quadratic Kubert–Lang Congruence Subgroup Rank Hierarchy**: for every prime `p ≥ 5`
and every `n ≥ 1`,
`unitRankGamma0 (p ^ n) < unitRankGamma1 (p ^ n) ∧ unitRankGamma1 (p ^ n) < unitRankGamma (p ^ n)`.
-/
theorem unitRank_strict_hierarchy {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    unitRankGamma0 (p ^ n) < unitRankGamma1 (p ^ n) ∧
      unitRankGamma1 (p ^ n) < unitRankGamma (p ^ n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega); have hp4 : 4 ≤ p - 1 := by omega
  have hc0_ge : 2 ≤ cuspCountGamma0 (p ^ n) := by
    rw [cuspCountGamma0_primePow hp]
    have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_singleton.mp hx' with rfl; exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset
      (f := fun k : ℕ => Nat.totient (Nat.gcd (p ^ k) (p ^ (n - k)))) hsub
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)] at hle; simpa using hle
  have h2g1 : 2 * cuspCountGamma1 (p ^ n) =
      ∑ k ∈ Finset.range (n + 1), Nat.totient (p ^ k) * Nat.totient (p ^ (n - k)) := by
    rw [cuspCountGamma1_primePow hp hodd hn,
      Nat.mul_div_cancel' (two_dvd_sum_totient_prod hp hodd hn)]
  have h2g : 2 * cuspCountGamma (p ^ n) = p ^ (2 * n) - p ^ (2 * (n - 1)) := by
    rw [cuspCountGamma_primePow hp hodd hn, Nat.mul_div_cancel' (two_dvd_primePow_sq_sub hodd)]
  have hlt01 : cuspCountGamma0 (p ^ n) < cuspCountGamma1 (p ^ n) := by
    suffices h2 : 2 * cuspCountGamma0 (p ^ n) < 2 * cuspCountGamma1 (p ^ n) by omega
    rw [cuspCountGamma0_primePow hp, Finset.mul_sum, h2g1]
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases le_total k (n - k) with hle | hle
      · rw [Nat.gcd_eq_left (pow_dvd_pow p hle)]
        have : 4 ≤ Nat.totient (p ^ (n - k)) := by
          rw [Nat.totient_prime_pow hp (by omega)]
          have : 1 ≤ p ^ (n - k - 1) := Nat.one_le_pow _ _ hp.pos; nlinarith
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      · rw [Nat.gcd_eq_right (pow_dvd_pow p hle)]
        have : 4 ≤ Nat.totient (p ^ k) := by
          rw [Nat.totient_prime_pow hp (by omega)]
          have : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos; nlinarith
        exact Nat.mul_le_mul_right _ (by omega)
    · simp only [pow_zero, Nat.gcd_one_left, Nat.totient_one, mul_one, Nat.sub_zero, one_mul]
      rw [Nat.totient_prime_pow hp hn]
      have : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ hp.pos; nlinarith
  have hlt1g : cuspCountGamma1 (p ^ n) < cuspCountGamma (p ^ n) := by
    suffices h2 : 2 * cuspCountGamma1 (p ^ n) < 2 * cuspCountGamma (p ^ n) by omega
    rw [h2g1, h2g]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.sub_zero, pow_one, Nat.totient_one, one_mul, mul_one, Nat.sub_self,
        Nat.totient_prime hp, mul_zero]
      zify [hp.one_le, show 1 ≤ p ^ 2 by nlinarith]; nlinarith
    · have hterm : ∀ k ∈ Finset.range (n + 1),
          Nat.totient (p ^ k) * Nat.totient (p ^ (n - k)) ≤ p ^ (n - 1) * (p - 1) := fun k hk => by
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0; simp [Nat.totient_prime_pow hp hn]
        · by_cases hkn : k = n
          · subst hkn; simp [Nat.totient_prime_pow hp hn]
          · rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
            have hpow : p ^ (k - 1) * p ^ (n - k - 1) = p ^ (n - 2) := by
              rw [← pow_add]; congr 1; omega
            have hpn : p ^ (n - 1) = p ^ (n - 2) * p := by rw [← pow_succ]; congr 1; omega
            rw [show p ^ (k - 1) * (p - 1) * (p ^ (n - k - 1) * (p - 1)) =
              p ^ (n - 2) * (p - 1) * (p - 1) by rw [← hpow]; ring, hpn]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le p 1))
      have hsum_le : ∑ k ∈ Finset.range (n + 1),
            Nat.totient (p ^ k) * Nat.totient (p ^ (n - k)) ≤ (n + 1) * (p ^ (n - 1) * (p - 1)) :=
        (Finset.sum_le_sum hterm).trans (by simp)
      have hstrict : (n + 1) * (p ^ (n - 1) * (p - 1)) < p ^ n * (p ^ (n - 1) * (p - 1)) :=
        Nat.mul_lt_mul_of_pos_right (nat_add_one_lt_pow hp5 hn)
          (Nat.mul_pos (pow_pos hp.pos _) (by omega))
      have hrhs : p ^ n * (p ^ (n - 1) * (p - 1)) ≤ p ^ (2 * n) - p ^ (2 * (n - 1)) := by
        have h2n : p ^ (2 * n) = p ^ (2 * (n - 1)) * p ^ 2 := by rw [← pow_add]; congr 1; omega
        have hcomb : p ^ n * p ^ (n - 1) = p ^ (2 * (n - 1)) * p := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        have hle1 : p * (p - 1) ≤ p ^ 2 - 1 := by
          zify [hp.one_le, show 1 ≤ p ^ 2 by nlinarith]; nlinarith
        calc p ^ n * (p ^ (n - 1) * (p - 1))
            = p ^ (2 * (n - 1)) * (p * (p - 1)) := by rw [← mul_assoc, hcomb, mul_assoc]
          _ ≤ p ^ (2 * (n - 1)) * (p ^ 2 - 1) := Nat.mul_le_mul_left _ hle1
          _ = p ^ (2 * n) - p ^ (2 * (n - 1)) := by rw [h2n, Nat.mul_sub_left_distrib, mul_one]
      exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hstrict hrhs)
  change cuspCountGamma0 (p ^ n) - 1 < cuspCountGamma1 (p ^ n) - 1 ∧
    cuspCountGamma1 (p ^ n) - 1 < cuspCountGamma (p ^ n) - 1; omega

end CongruenceSubgroupRanks

/-! ### Section 6: Unified Pack Sanity Witnesses (`N = 5, 7, 25, 35`) -/

section PackWitnesses

private theorem siegelCuspOrderRat_five_witness :
    siegelCuspOrderRat 5 ⟨![1, 0], by decide⟩ = 1 / 300 := by
  rw [siegelCuspOrderRat_apply, bernoulliTwoDistrib_eq_quad]
  have h1 : (1 : ZMod 5).val = 1 := by decide
  simp only [Matrix.cons_val_zero, h1]; norm_num
private theorem siegelCuspOrderRat_seven_witness :
    siegelCuspOrderRat 7 ⟨![1, 0], by decide⟩ = 13 / 588 := by
  rw [siegelCuspOrderRat_apply, bernoulliTwoDistrib_eq_quad]
  have h1 : (1 : ZMod 7).val = 1 := by decide
  simp only [Matrix.cons_val_zero, h1]; norm_num
private theorem witness_pack_level5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    cuspCountGamma 5 = 12 ∧ cuspCountGamma1 5 = 4 ∧ cuspCountGamma0 5 = 2 ∧
    unitRankGamma 5 = 11 ∧ unitRankGamma1 5 = 3 ∧ unitRankGamma0 5 = 1 ∧
    siegelCuspOrderRat 5 ⟨![1, 0], by decide +revert⟩ = 1 / 300 ∧
    (bernoulliRegulator1D 5).det = -2 / 375 ∧
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 5 1 0 (-2) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  have hp : Nat.Prime 5 := by decide
  have hodd : Odd 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hg : cuspCountGamma 5 = 12 := by rw [cuspCountGamma_prime_one hp hodd]; norm_num
  have hg1 : cuspCountGamma1 5 = 4 := by rw [cuspCountGamma1_prime_one hp hodd]
  have hg0 : cuspCountGamma0 5 = 2 := cuspCountGamma0_prime_one hp
  exact ⟨hg, hg1, hg0, by change cuspCountGamma 5 - 1 = 11; omega,
    by change cuspCountGamma1 5 - 1 = 3; omega, by change cuspCountGamma0 5 - 1 = 1; omega,
    siegelCuspOrderRat_five_witness, det_bernoulliRegulator1D_five,
    det_bernoulliRegulator2D_aug_five_ne_zero⟩
private theorem witness_pack_level7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    cuspCountGamma 7 = 24 ∧ cuspCountGamma1 7 = 6 ∧ cuspCountGamma0 7 = 2 ∧
    unitRankGamma 7 = 23 ∧ unitRankGamma1 7 = 5 ∧ unitRankGamma0 7 = 1 ∧
    siegelCuspOrderRat 7 ⟨![1, 0], by decide +revert⟩ = 13 / 588 ∧
    (bernoulliRegulator1D 7).det = -2 / 2401 ∧
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 7 1 0 (-3) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  have hp : Nat.Prime 7 := by decide
  have hodd : Odd 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  have hg : cuspCountGamma 7 = 24 := by rw [cuspCountGamma_prime_one hp hodd]; norm_num
  have hg1 : cuspCountGamma1 7 = 6 := by rw [cuspCountGamma1_prime_one hp hodd]
  have hg0 : cuspCountGamma0 7 = 2 := cuspCountGamma0_prime_one hp
  exact ⟨hg, hg1, hg0, by change cuspCountGamma 7 - 1 = 23; omega,
    by change cuspCountGamma1 7 - 1 = 5; omega, by change cuspCountGamma0 7 - 1 = 1; omega,
    siegelCuspOrderRat_seven_witness, det_bernoulliRegulator1D_seven,
    det_bernoulliRegulator2D_aug_seven_ne_zero⟩
private theorem witness_pack_level25 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    cuspCountGamma 25 = 300 ∧ cuspCountGamma1 25 = 28 ∧ cuspCountGamma0 25 = 6 ∧
    unitRankGamma 25 = 299 ∧ unitRankGamma1 25 = 27 ∧ unitRankGamma0 25 = 5 ∧
    (bernoulliRegulator1D 25).det = -23301632 / 7152557373046875 ∧
    LinearMap.det (groupMatrixAugLin
      (fun u : EvenCartanQuot 5 2 0 (-2) => (bernoulliTwoEvenCartan u : ℂ))) ≠ 0 := by
  have hp : Nat.Prime 5 := by decide
  have hodd : Odd 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hg : cuspCountGamma 25 = 300 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, cuspCountGamma_primePow hp hodd (by decide)]; norm_num
  have hg1 : cuspCountGamma1 25 = 28 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, cuspCountGamma1_primePow hp hodd (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_self,
      Nat.sub_zero, pow_zero, pow_one, Nat.totient_one, Nat.totient_prime hp,
      Nat.totient_prime_pow hp (by decide : 0 < 2), show 2 - 1 = 1 from rfl]; norm_num
  have hg0 : cuspCountGamma0 25 = 6 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, cuspCountGamma0_prime_two hp]
  exact ⟨hg, hg1, hg0, by change cuspCountGamma 25 - 1 = 299; omega,
    by change cuspCountGamma1 25 - 1 = 27; omega, by change cuspCountGamma0 25 - 1 = 5; omega,
    det_bernoulliRegulator1D_twentyFive, det_bernoulliRegulator2D_aug_twentyFive_ne_zero⟩
private theorem witness_pack_level35 (a₅ : PuncturedTorsion 5) (a₇ : PuncturedTorsion 7)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let τ₃₅ : UniversalOddKubertModule (5 * 7) 0 :=
      compositeTwoTorsionElem (p := 5) (q := 7) (by decide) (by decide) (by decide)
    (∏ b ∈ levelFiber (by decide : 5 ∣ 35) a₅, ‖siegelAtTorsion 35 b τ‖ =
      ‖siegelAtTorsion 5 a₅ τ‖) ∧
    (∏ b ∈ levelFiber (by decide : 7 ∣ 35) a₇, ‖siegelAtTorsion 35 b τ‖ =
      ‖siegelAtTorsion 7 a₇ τ‖) ∧
    2 • τ₃₅ = 0 ∧ τ₃₅ ≠ 0 ∧
    ¬ Module.Free ℤ (UniversalOddKubertModule 35 0) :=
  ⟨prod_norm_siegelAtTorsion_levelFiber (by decide : 5 ∣ 35) a₅ hτ,
   prod_norm_siegelAtTorsion_levelFiber (by decide : 7 ∣ 35) a₇ hτ,
   two_nsmul_compositeTwoTorsionElem (p := 5) (q := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide),
   compositeTwoTorsionElem_ne_zero (p := 5) (q := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide),
   not_free_universalOddKubert_composite (p := 5) (q := 7) (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

end PackWitnesses

end PaperLib.PuncturedSiegelDistribution
