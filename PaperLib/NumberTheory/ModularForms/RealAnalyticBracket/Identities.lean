module

public import PaperLib.NumberTheory.Automorphic.RankinCohen.Bracket
public import PaperLib.NumberTheory.ModularForms.RealAnalyticBracket.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre

import TauCeti.Algebra.Polynomial.Derivative

/-!
# Maass-Raising Sums, Slash Equivariance, Legendre Formula, and Lowering Identities

Structural identities for `ModularForm.bivarRankinCohen` and `ModularForm.realAnalyticRankinCohen`
under standard Lean axioms: Chu–Vandermonde equivalence with iterated Maass-raising sums, bridge to
classical holomorphic Rankin–Cohen brackets, $\mathrm{GL}_2^+(\mathbb{R})$,
$\mathrm{SL}_2(\mathbb{R})$, and $\mathrm{SL}_2(\mathbb{Z})$ slash equivariance, weight-$(1, 1)$
Legendre exponential formula, and general and harmonic-holomorphic Maass lowering identities.

## Main declarations (in `PaperLib.NumberTheory.ModularForms.RealAnalyticBracket`)

- `bivarRankinCohen_eq_sum_iterNormMaassRaising`,
  `realAnalyticRankinCohen_eq_sum_iterNormMaassRaising`: Chu–Vandermonde equivalence with
  alternating sums of iterated normalized Maass raising operators.
- `realAnalyticRankinCohen_eq_rankinCohenBracket`,
  `IsHolomorphicOnUpperHalfPlane.realAnalyticRankinCohen`: $(-1)^r$ bridge to
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket` and preservation of
  holomorphy on $\mathbb{H}$.
- `bivarRankinCohen_slash`, `bivarRankinCohen_SL2R_slash`, `bivarRankinCohen_SL_slash`,
  `realAnalyticRankinCohen_slash`, `realAnalyticRankinCohen_SL2R_slash`,
  `realAnalyticRankinCohen_SL_slash`: slash equivariance.
- `bivarRankinCohen_one_one_exp`, `bivarRankinCohen_one_one_exp_eq_legendre`: weight-$(1, 1)$
  Legendre formula.
- `maassLowering_bivarRankinCohen`, `maassLowering_bivarRankinCohen_of_harmonic_left`,
  `maassLowering_bivarRankinCohen_eq_iterNormMaassRaising_diag`,
  `maassLowering_realAnalyticRankinCohen_of_harmonic_left`,
  `maassLowering_realAnalyticRankinCohen_eq_iterNormMaassRaising_mul`,
  `maassLowering_realAnalyticRankinCohen_of_weightLaplacian_eq_zero`: Maass lowering identities.

## References

- J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Springer, 2008, doi:10.1007/978-3-540-74119-0.
- H. Cohen, *Sums involving the values at negative integers of $L$-functions of quadratic
  characters*, Math. Ann. 217 (1975), 271–285, doi:10.1007/bf01436180.
- T. Kobayashi and M. Pevzner, *Differential symmetry breaking operators: II. Rankin–Cohen
  operators for symmetric pairs*, Sel. Math. 21 (2015), doi:10.1007/s00029-015-0208-8.
- D. Zagier, *Modular forms and differential operators*, Proc. Indian Acad. Sci. Math. Sci. 104
  (1994), 57–75, doi:10.1007/bf02830874.
-/

public noncomputable section

open Complex Filter Polynomial
open scoped Derivative MatrixGroups ModularForm Topology UpperHalfPlane

open PaperLib.Polynomial

namespace PaperLib.NumberTheory.ModularForms.RealAnalyticBracket

open ModularForm Derivative PaperLib.NumberTheory.Automorphic.RankinCohen

private abbrev bivarSwap (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ := F (p.2, p.1)

private lemma neg_one_pow_sub {r s : ℕ} (hs : s ≤ r) :
    (-1 : ℂ) ^ (r - s) = (-1 : ℂ) ^ r * (-1 : ℂ) ^ s := by
  have h1 : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - s) * (-1 : ℂ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have h2 : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by rw [← mul_pow]; norm_num
  rw [h1, mul_assoc, h2, mul_one]

private lemma mul_ringChoose_succ_ring {R : Type*} [CommRing R] [BinomialRing R] (x : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * Ring.choose x (n + 1) = (x - (n : R)) * Ring.choose x n := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h
  linear_combination h

private lemma iterate_dUpper_finset_sum (n : ℕ) {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, IsSmoothOnUpperHalfPlane (g i)) (τ : ℍ) :
    (dUpperHalfPlane^[n] (fun z ↦ ∑ i ∈ s, g i z)) τ = ∑ i ∈ s, (dUpperHalfPlane^[n] (g i)) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using congrFun (iterate_dUpperHalfPlane_zero n) τ
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, IsSmoothOnUpperHalfPlane (g i) := fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ ∑ i ∈ insert a t, g i z) = g a + fun z ↦ ∑ i ∈ t, g i z by
        ext z; simp [Finset.sum_insert ha],
      iterate_dUpperHalfPlane_add n (hg a (Finset.mem_insert_self a t))
        (IsSmoothOnUpperHalfPlane.finset_sum t g ht),
      Pi.add_apply, Finset.sum_insert ha, ih ht]

/-! ### 1. Equivalence with Iterated Maass-Raising Sums and Holomorphic Bridge -/

private lemma choose_factorial_absorption {r p q s : ℕ} (hp : p ≤ r - s) (hq : q ≤ s)
    (hs : s ≤ r) :
    ((r - p).choose s : ℂ) * ((r - q).choose (r - s) : ℂ) *
        (((r - s).factorial : ℂ) / (p.factorial : ℂ)) * ((s.factorial : ℂ) / (q.factorial : ℂ)) =
      (((r - p).factorial : ℂ) * ((r - q).factorial : ℂ) /
          ((p.factorial : ℂ) * (q.factorial : ℂ) * ((r - p - q).factorial : ℂ))) *
        ((r - p - q).choose (s - q) : ℂ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show s ≤ r - p by omega)
  have h2 : (r - q).choose (r - s) * (r - s).factorial * (s - q).factorial = (r - q).factorial := by
    simpa [show r - q - (r - s) = s - q by omega] using
      Nat.choose_mul_factorial_mul_factorial (show r - s ≤ r - q by omega)
  have h3 : (r - p - q).choose (s - q) * (s - q).factorial * (r - p - s).factorial =
      (r - p - q).factorial := by
    simpa [show r - p - q - (s - q) = r - p - s by omega] using
      Nat.choose_mul_factorial_mul_factorial (show s - q ≤ r - p - q by omega)
  have hcast : ((r - p).choose s : ℂ) * ((r - q).choose (r - s) : ℂ) * ((r - s).factorial : ℂ) *
      (s.factorial : ℂ) * ((r - p - q).factorial : ℂ) =
      ((r - p).factorial : ℂ) * ((r - q).factorial : ℂ) * ((r - p - q).choose (s - q) : ℂ) := by
    exact_mod_cast (calc (r - p).choose s * (r - q).choose (r - s) * (r - s).factorial *
          s.factorial * (r - p - q).factorial
      _ = ((r - p).choose s * s.factorial * (r - p - s).factorial) *
          ((r - q).choose (r - s) * (r - s).factorial * (s - q).factorial) *
          (r - p - q).choose (s - q) := by rw [← h3]; ring
      _ = (r - p).factorial * (r - q).factorial * (r - p - q).choose (s - q) := by rw [h1, h2])
  have hp0 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  have hrpq0 : ((r - p - q).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r - p - q).factorial_ne_zero
  field_simp [hp0, hq0, hrpq0]; linear_combination hcast

private lemma alternating_choose_interval_sum (r p q : ℕ) :
    (∑ s ∈ Finset.range (r + 1),
        if p ≤ r - s ∧ q ≤ s then (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ) else 0) =
      if p + q = r then (-1 : ℂ) ^ q else 0 := by
  by_cases hpq : p + q ≤ r
  · rw [← Finset.sum_filter]
    have hbij : (∑ s ∈ (Finset.range (r + 1)).filter (fun s ↦ p ≤ r - s ∧ q ≤ s),
          (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ)) =
        ∑ u ∈ Finset.range (r - p - q + 1), (-1 : ℂ) ^ (q + u) * ((r - p - q).choose u : ℂ) := by
      refine Finset.sum_bij' (fun s _ ↦ s - q) (fun u _ ↦ q + u) ?_ ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_filter, Finset.mem_range] at hs; rw [Finset.mem_range]; omega
      · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro s hs; rw [Finset.mem_filter] at hs; omega
      · intro u _; omega
      · intro s hs; rw [Finset.mem_filter] at hs; rw [show q + (s - q) = s by omega]
    have hpow : ∑ u ∈ Finset.range (r - p - q + 1),
          (-1 : ℂ) ^ (q + u) * ((r - p - q).choose u : ℂ) =
        (-1 : ℂ) ^ q * ((-1 : ℂ) + 1) ^ (r - p - q) := by
      rw [add_pow (-1 : ℂ) 1 (r - p - q), Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_add, one_pow]; ring
    rw [hbij, hpow, show (-1 : ℂ) + 1 = 0 by ring]
    by_cases heq : p + q = r
    · simp [heq, show r - p - q = 0 by omega]
    · simp [heq, zero_pow (show r - p - q ≠ 0 by omega)]
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (by have := Finset.mem_range.mp hs; omega)

private lemma bivarIterNormMaassRaising_expand_term (k₁ k₂ : ℚ) {r s : ℕ} (hsle : s ≤ r)
    {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    (-1 : ℂ) ^ (r - s) * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
      (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
      (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
        (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F)) (τ, τ) =
    ((2 * Real.pi * I) ^ r)⁻¹ *
      ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
        if p ≤ r - s ∧ q ≤ s then
          (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ) *
            ((((r - p).factorial : ℂ) * ((r - q).factorial : ℂ) /
                ((p.factorial : ℂ) * (q.factorial : ℂ) * ((r - p - q).factorial : ℂ))) *
              Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) (r - p) *
              Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - q) *
              (2 * I * (τ.im : ℂ)) ^ (-(r - p - q : ℤ)) * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ))
        else 0 := by
  set x₁ : ℂ := (k₁ : ℂ) + (r : ℂ) - 1; set x₂ : ℂ := (k₂ : ℂ) + (r : ℂ) - 1
  set w : ℂ := 2 * I * (τ.im : ℂ)
  have hw : w ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr τ.im_ne_zero)
  let G := bivarIterNormMaassRaising₂ (k₂ : ℂ) s F
  let c₂ (q : ℕ) : ℂ := ((s.factorial : ℂ) / (q.factorial : ℂ)) *
    Ring.choose ((k₂ : ℂ) + (s : ℂ) - 1) (s - q) * w ^ (-(s - q : ℤ))
  let c₁ (p : ℕ) : ℂ := (((r - s).factorial : ℂ) / (p.factorial : ℂ)) *
    Ring.choose ((k₁ : ℂ) + ((r - s : ℕ) : ℂ) - 1) (r - s - p) * w ^ (-((r - s : ℕ) - p : ℤ))
  have hd_slice : ∀ p : ℕ, (dUpperHalfPlane^[p] (fun τ₁ ↦ G (τ₁, τ))) τ =
      (-(2 * Real.pi * I)⁻¹) ^ s * ∑ q ∈ Finset.range (r + 1),
        if q ≤ s then c₂ q * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ) else 0 := fun p ↦ by
    have hG : (fun τ₁ : ℍ ↦ G (τ₁, τ)) = ((-(2 * Real.pi * I)⁻¹) ^ s) • fun τ₁ : ℍ ↦
        ∑ q ∈ Finset.range (s + 1), c₂ q * (bivarD₂^[q] F) (τ₁, τ) := by
      ext τ₁; simpa [G, c₂, bivarIterNormMaassRaising₂_def, iterate_bivarD₂_apply, w] using
        iterNormMaassRaising_eq_sum_dUpperHalfPlane (k₂ : ℂ) s (hF.curry_left τ₁) τ
    have hsm : ∀ q ∈ Finset.range (s + 1),
        IsSmoothOnUpperHalfPlane (fun τ₁ ↦ c₂ q * (bivarD₂^[q] F) (τ₁, τ)) := fun q _ ↦
      ((hF.iterate_bivarD₂ q).curry_right τ).smul (c₂ q)
    rw [hG, iterate_dUpperHalfPlane_smul p _ (IsSmoothOnUpperHalfPlane.finset_sum _ _ hsm),
      Pi.smul_apply, smul_eq_mul, iterate_dUpper_finset_sum p _ _ hsm τ, ← Finset.sum_filter,
      show (Finset.range (r + 1)).filter (· ≤ s) = Finset.range (s + 1) by
        ext q; simp [Finset.mem_range]; omega]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (fun τ₁ : ℍ ↦ c₂ q * (bivarD₂^[q] F) (τ₁, τ)) =
        c₂ q • fun τ₁ ↦ (bivarD₂^[q] F) (τ₁, τ) from rfl,
      iterate_dUpperHalfPlane_smul p (c₂ q) ((hF.iterate_bivarD₂ q).curry_right τ), Pi.smul_apply,
      smul_eq_mul, ← iterate_bivarD₁_apply p (bivarD₂^[q] F) (τ, τ)]
  have hsum_p : (∑ p ∈ Finset.range (r - s + 1),
      c₁ p * (dUpperHalfPlane^[p] (fun τ₁ ↦ G (τ₁, τ))) τ) =
      (-(2 * Real.pi * I)⁻¹) ^ s *
        ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
          if p ≤ r - s ∧ q ≤ s then c₁ p * c₂ q * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ) else 0 := by
    rw [show Finset.range (r - s + 1) = (Finset.range (r + 1)).filter (· ≤ r - s) by
      ext p; simp [Finset.mem_range]; omega, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ≤ r - s
    · rw [ite_eq_left hp, hd_slice p, mul_left_comm (c₁ p), Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ by
        by_cases hq : q ≤ s <;> simp [hp, hq, mul_assoc])
    · simp [hp]
  have hp_ext : (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s) G) (τ, τ) =
      (-(2 * Real.pi * I)⁻¹) ^ (r - s) * (-(2 * Real.pi * I)⁻¹) ^ s *
        ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
          if p ≤ r - s ∧ q ≤ s then c₁ p * c₂ q * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ) else 0 := by
    have hs' := hsum_p; dsimp only [c₁, w, G] at hs'
    rw [bivarIterNormMaassRaising₁_def, iterNormMaassRaising_eq_sum_dUpperHalfPlane (k₁ : ℂ)
      (r - s) ((hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s).curry_right τ) τ, hs', ← mul_assoc]
  have hpref : (-1 : ℂ) ^ (r - s) * (-(2 * Real.pi * I)⁻¹) ^ (r - s) *
      (-(2 * Real.pi * I)⁻¹) ^ s = ((2 * Real.pi * I) ^ r)⁻¹ * (-1 : ℂ) ^ s := by
    have hneg : (-(2 * Real.pi * I)⁻¹) ^ r = (-1 : ℂ) ^ r * ((2 * Real.pi * I) ^ r)⁻¹ := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
    have hrr : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hsle, hneg, neg_one_pow_sub hsle]
    linear_combination ((2 * Real.pi * I) ^ r)⁻¹ * (-1 : ℂ) ^ s * hrr
  simp only [Rat.cast_natCast]
  rw [show (k₁ : ℂ) + (r : ℂ) - 1 = x₁ from rfl, show (k₂ : ℂ) + (r : ℂ) - 1 = x₂ from rfl, hp_ext]
  let S := ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
    if p ≤ r - s ∧ q ≤ s then c₁ p * c₂ q * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ) else 0
  rw [show (-1 : ℂ) ^ (r - s) * Ring.choose x₁ s * Ring.choose x₂ (r - s) *
      ((-(2 * Real.pi * I)⁻¹) ^ (r - s) * (-(2 * Real.pi * I)⁻¹) ^ s * S) =
    ((-1 : ℂ) ^ (r - s) * (-(2 * Real.pi * I)⁻¹) ^ (r - s) * (-(2 * Real.pi * I)⁻¹) ^ s) *
      (Ring.choose x₁ s * Ring.choose x₂ (r - s) * S) by ring, hpref, mul_assoc]
  congr 1; dsimp only [S]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hpq
  · rcases hpq with ⟨hp, hq⟩
    have habs1 : Ring.choose x₁ s *
        Ring.choose ((k₁ : ℂ) + ((r - s : ℕ) : ℂ) - 1) (r - s - p) =
        ((r - p).choose s : ℂ) * Ring.choose x₁ (r - p) := by
      have h := Ring.choose_smul_choose x₁ (show s ≤ r - p by omega)
      rw [nsmul_eq_mul, show r - p - s = r - s - p by omega,
        show x₁ - (s : ℂ) = (k₁ : ℂ) + ((r - s : ℕ) : ℂ) - 1 by
          dsimp [x₁]; rw [Nat.cast_sub hsle]; ring] at h
      exact h.symm
    have habs2 : Ring.choose x₂ (r - s) * Ring.choose ((k₂ : ℂ) + (s : ℂ) - 1) (s - q) =
        ((r - q).choose (r - s) : ℂ) * Ring.choose x₂ (r - q) := by
      have h := Ring.choose_smul_choose x₂ (show r - s ≤ r - q by omega)
      rw [nsmul_eq_mul, show r - q - (r - s) = s - q by omega,
        show x₂ - ((r - s : ℕ) : ℂ) = (k₂ : ℂ) + (s : ℂ) - 1 by
          dsimp [x₂]; rw [Nat.cast_sub hsle]; ring] at h
      exact h.symm
    have hw_add : w ^ (-((r - s : ℕ) - p : ℤ)) * w ^ (-(s - q : ℤ)) =
        w ^ (-(r - p - q : ℤ)) := by rw [← zpow_add₀ hw]; congr 1; omega
    dsimp only [c₁, c₂]
    calc (-1 : ℂ) ^ s * (Ring.choose x₁ s * Ring.choose x₂ (r - s) *
          ((((r - s).factorial : ℂ) / (p.factorial : ℂ) *
              Ring.choose ((k₁ : ℂ) + ((r - s : ℕ) : ℂ) - 1) (r - s - p) *
              w ^ (-((r - s : ℕ) - p : ℤ))) *
            ((s.factorial : ℂ) / (q.factorial : ℂ) *
              Ring.choose ((k₂ : ℂ) + (s : ℂ) - 1) (s - q) * w ^ (-(s - q : ℤ))) *
            (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ)))
      _ = (-1 : ℂ) ^ s * ((((r - p).choose s : ℂ) * ((r - q).choose (r - s) : ℂ) *
            (((r - s).factorial : ℂ) / (p.factorial : ℂ)) *
            ((s.factorial : ℂ) / (q.factorial : ℂ))) *
          (Ring.choose x₁ (r - p) * Ring.choose x₂ (r - q))) *
          (w ^ (-(r - p - q : ℤ)) * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ)) := by
        linear_combination (-1 : ℂ) ^ s * (((r - s).factorial : ℂ) / (p.factorial : ℂ)) *
          ((s.factorial : ℂ) / (q.factorial : ℂ)) * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ) *
          (w ^ (-((r - s : ℕ) - p : ℤ)) * w ^ (-(s - q : ℤ)) *
            (Ring.choose x₂ (r - s) * Ring.choose ((k₂ : ℂ) + (s : ℂ) - 1) (s - q) * habs1 +
              ((r - p).choose s : ℂ) * Ring.choose x₁ (r - p) * habs2) +
            ((r - p).choose s : ℂ) * ((r - q).choose (r - s) : ℂ) *
              Ring.choose x₁ (r - p) * Ring.choose x₂ (r - q) * hw_add)
      _ = _ := by rw [choose_factorial_absorption hp hq hsle]; dsimp only [x₁, x₂, w]; ring
  · simp

/-- Equivalence of `bivarRankinCohen` with the weight-shifting Maass-raising sum on smooth
functions on `ℍ × ℍ`. -/
theorem bivarRankinCohen_eq_sum_iterNormMaassRaising (k₁ k₂ : ℚ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    bivarRankinCohen k₁ k₂ r F τ =
      ∑ s ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - s) * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
          (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
          (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
            (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F)) (τ, τ) := by
  let T (p q : ℕ) : ℂ :=
    (((r - p).factorial : ℂ) * ((r - q).factorial : ℂ) /
        ((p.factorial : ℂ) * (q.factorial : ℂ) * ((r - p - q).factorial : ℂ))) *
      Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) (r - p) *
      Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - q) *
      (2 * I * (τ.im : ℂ)) ^ (-(r - p - q : ℤ)) * (bivarD₁^[p] (bivarD₂^[q] F)) (τ, τ)
  symm
  rw [Finset.sum_congr rfl (fun s hs ↦ bivarIterNormMaassRaising_expand_term k₁ k₂
      (Finset.mem_range_succ_iff.mp hs) hF τ),
    ← Finset.mul_sum, bivarRankinCohen_apply]
  congr 1; rw [Finset.sum_comm]; conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q ≤ r := Finset.mem_range_succ_iff.mp hq
  have hp_collapse : ∀ p ∈ Finset.range (r + 1),
      (∑ s ∈ Finset.range (r + 1),
        if p ≤ r - s ∧ q ≤ s then (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ) * T p q
        else 0) =
      if r - q = p then (-1 : ℂ) ^ q * (Ring.choose (k₁ + (r : ℚ) - 1) q : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - q) : ℂ) * (bivarD₁^[r - q] (bivarD₂^[q] F)) (τ, τ)
      else 0 := by
    intro p _
    have hite : ∀ s ∈ Finset.range (r + 1),
        (if p ≤ r - s ∧ q ≤ s then (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ) * T p q
          else 0) =
        (if p ≤ r - s ∧ q ≤ s then (-1 : ℂ) ^ s * ((r - p - q).choose (s - q) : ℂ) else 0) *
          T p q := fun s _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_mul, alternating_choose_interval_sum]
    by_cases heq : r - q = p
    · subst heq
      have hpq : r - q + q = r := Nat.sub_add_cancel hqle
      have hfac : ((q.factorial : ℂ) * ((r - q).factorial : ℂ)) /
          (((r - q).factorial : ℂ) * (q.factorial : ℂ) * 1) = 1 := by
        have h1 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
        have h2 : ((r - q).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r - q).factorial_ne_zero
        field_simp [h1, h2]
      dsimp only [T]
      rw [ite_eq_left hpq, ite_eq_left rfl, Nat.sub_sub_self hqle, Nat.sub_self q,
        Nat.factorial_zero, Nat.cast_one, hfac, show (-(↑r - ↑(r - q) - ↑q) : ℤ) = 0 by omega,
        zpow_zero, Rat.cast_natCast]; ring
    · rw [ite_eq_right (by omega), ite_eq_right heq, zero_mul]
  rw [Finset.sum_congr rfl hp_collapse, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range_succ_iff.mpr (Nat.sub_le r q))]

private lemma bivarIterNormMaassRaising_mul_bivar (k₁ k₂ : ℂ) (m n : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) (p : ℍ × ℍ) :
    (bivarIterNormMaassRaising₁ k₁ m (bivarIterNormMaassRaising₂ k₂ n
      (fun q : ℍ × ℍ ↦ f₁ q.1 * f₂ q.2))) p =
      iterNormMaassRaising k₁ m f₁ p.1 * iterNormMaassRaising k₂ n f₂ p.2 := by
  have h2 : bivarIterNormMaassRaising₂ k₂ n (fun q : ℍ × ℍ ↦ f₁ q.1 * f₂ q.2) =
      fun q : ℍ × ℍ ↦ f₁ q.1 * iterNormMaassRaising k₂ n f₂ q.2 :=
    funext fun q ↦ (bivarIterNormMaassRaising₂_def _ _ _ q).trans
      (iterNormMaassRaising_smul k₂ (f₁ q.1) n hf₂ q.2)
  rw [h2, bivarIterNormMaassRaising₁_def, show (fun τ₁ ↦ f₁ τ₁ * iterNormMaassRaising k₂ n f₂ p.2) =
    (iterNormMaassRaising k₂ n f₂ p.2) • f₁ by ext z; simp [mul_comm],
    iterNormMaassRaising_smul k₁ _ m hf₁ p.1, mul_comm]

/-- Equivalence of `realAnalyticRankinCohen` with the binary Maass-raising sum on smooth functions
on `ℍ`. -/
theorem realAnalyticRankinCohen_eq_sum_iterNormMaassRaising (k₁ k₂ : ℚ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) (τ : ℍ) :
    realAnalyticRankinCohen k₁ k₂ r f₁ f₂ τ =
      ∑ s ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - s) * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
          (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
          iterNormMaassRaising (k₁ : ℂ) (r - s) f₁ τ *
          iterNormMaassRaising (k₂ : ℂ) s f₂ τ := by
  rw [← bivarRankinCohen_mul_bivar k₁ k₂ r hf₁ hf₂,
    bivarRankinCohen_eq_sum_iterNormMaassRaising k₁ k₂ r (hf₁.mul_bivar hf₂) τ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bivarIterNormMaassRaising_mul_bivar (k₁ : ℂ) (k₂ : ℂ) (r - s) s hf₁ hf₂ (τ, τ)]
  dsimp only; ring

private lemma realAnalyticRankinCohen_eq_sum_D_of_holomorphic (k₁ k₂ : ℚ) (r : ℕ)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : IsHolomorphicOnUpperHalfPlane f₁)
    (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) (τ : ℍ) :
    realAnalyticRankinCohen k₁ k₂ r f₁ f₂ τ =
      ∑ s ∈ Finset.range (r + 1), (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) * (D^[r - s] f₁) τ * (D^[s] f₂) τ := by
  have h2piI : (2 * Real.pi * I : ℂ) ^ r ≠ 0 := pow_ne_zero r <|
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [realAnalyticRankinCohen_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  rw [iterate_dUpperHalfPlane_eq_of_holomorphic hf₁ (r - s) τ,
    iterate_dUpperHalfPlane_eq_of_holomorphic hf₂ s τ]
  have hp : (2 * Real.pi * I : ℂ) ^ (r - s) * (2 * Real.pi * I : ℂ) ^ s =
      (2 * Real.pi * I : ℂ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hsle]
  let c := (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
    (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ)
  calc ((2 * Real.pi * I) ^ r)⁻¹ * (c * ((2 * Real.pi * I) ^ (r - s) * (D^[r - s] f₁) τ) *
          ((2 * Real.pi * I) ^ s * (D^[s] f₂) τ))
    _ = (((2 * Real.pi * I) ^ r)⁻¹ * ((2 * Real.pi * I) ^ (r - s) * (2 * Real.pi * I) ^ s)) *
        (c * (D^[r - s] f₁) τ * (D^[s] f₂) τ) := by ring
    _ = _ := by rw [hp, inv_mul_cancel₀ h2piI, one_mul]

private lemma isHolomorphic_iterate_D {f : ℍ → ℂ}
    (hf : IsHolomorphicOnUpperHalfPlane f) (m : ℕ) :
    IsHolomorphicOnUpperHalfPlane (D^[m] f) := by
  rw [isHolomorphicOnUpperHalfPlane_iff] at hf ⊢
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Derivative.normalizedDerivOfComplex_mdifferentiable ih

/-- Bridge to classical holomorphic Rankin–Cohen brackets: for `(k₁, k₂) ∈ ℤ²` and holomorphic
`f₁, f₂ : ℍ → ℂ`, `[f₁, f₂]_{(k₁, k₂), r} = (-1)^r • [f₁, f₂]^{(k₁, k₂)}_r`. -/
theorem realAnalyticRankinCohen_eq_rankinCohenBracket (k₁ k₂ : ℤ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsHolomorphicOnUpperHalfPlane f₁) (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    realAnalyticRankinCohen k₁ k₂ r f₁ f₂ =
      (-1 : ℂ) ^ r • rankinCohenBracket k₁ k₂ r f₁ f₂ := by
  ext τ
  conv_rhs =>
    rw [Pi.smul_apply, smul_eq_mul, rankinCohenBracket_apply,
      ← Finset.sum_range_reflect, Finset.mul_sum]
  rw [realAnalyticRankinCohen_eq_sum_D_of_holomorphic k₁ k₂ r hf₁ hf₂ τ]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  have hc₁ : (Ring.choose ((k₁ : ℚ) + (r : ℚ) - 1) s : ℂ) =
      Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) s := by simp
  have hc₂ : (Ring.choose ((k₂ : ℚ) + (r : ℚ) - 1) (r - s) : ℂ) =
      Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - s) := by simp
  rw [hc₁, hc₂, Nat.add_sub_cancel, Nat.sub_sub_self hsle,
    iteratedNormalizedDeriv_def, iteratedNormalizedDeriv_def, neg_one_pow_sub hsle]
  have hr2 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℂ) ^ s * Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) s *
        Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - s) *
        (D^[r - s] f₁) τ * (D^[s] f₂) τ
    _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((-1 : ℂ) ^ s *
        Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) s *
        Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - s) *
        (D^[r - s] f₁) τ * (D^[s] f₂) τ) := by rw [hr2, one_mul]
    _ = _ := by ring

/-- `realAnalyticRankinCohen` preserves holomorphy on `ℍ` for all rational weights `(k₁, k₂)`. -/
theorem IsHolomorphicOnUpperHalfPlane.realAnalyticRankinCohen (k₁ k₂ : ℚ) (r : ℕ)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : IsHolomorphicOnUpperHalfPlane f₁)
    (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    IsHolomorphicOnUpperHalfPlane (ModularForm.realAnalyticRankinCohen k₁ k₂ r f₁ f₂) := by
  have heq : ModularForm.realAnalyticRankinCohen k₁ k₂ r f₁ f₂ =
      ∑ s ∈ Finset.range (r + 1), ((-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ)) • (D^[r - s] f₁ * D^[s] f₂) := by
    ext τ; simpa [Finset.sum_apply, mul_assoc] using
      realAnalyticRankinCohen_eq_sum_D_of_holomorphic k₁ k₂ r hf₁ hf₂ τ
  rw [isHolomorphicOnUpperHalfPlane_iff, heq]; classical
  induction Finset.range (r + 1) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mdifferentiable_const
  | insert s t hs ih =>
    rw [Finset.sum_insert hs]
    exact ((((isHolomorphicOnUpperHalfPlane_iff _).mp
        (isHolomorphic_iterate_D hf₁ (r - s))).mul
      ((isHolomorphicOnUpperHalfPlane_iff _).mp
        (isHolomorphic_iterate_D hf₂ s))).const_smul _).add ih

/-! ### 2. Slash Equivariance and Weight-`(1, 1)` Legendre Formula -/

private lemma bivarIterNormMaassRaising₂_bivarSlash (k₁ k₂ : ℤ) (s : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < g₁.det.val) (hg₂ : 0 < g₂.det.val) :
    bivarIterNormMaassRaising₂ (k₂ : ℂ) s (bivarSlash k₁ k₂ F g₁ g₂) =
      ((g₂.det.val : ℂ) ^ (-(s : ℤ))) •
        bivarSlash k₁ (k₂ + 2 * (s : ℤ)) (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F) g₁ g₂ := by
  ext ⟨τ₁, τ₂⟩
  set c₁ : ℂ := (g₁.det.val : ℂ) ^ (k₁ - 1) * UpperHalfPlane.denom g₁ τ₁ ^ (-k₁)
  have hslice : (fun z₂ : ℍ ↦ bivarSlash k₁ k₂ F g₁ g₂ (τ₁, z₂)) =
      c₁ • ((fun w₂ : ℍ ↦ F (g₁ • τ₁, w₂)) ∣[k₂] g₂) := by
    ext z₂
    rw [bivarSlash_apply_of_det_pos k₁ k₂ F hg₁ hg₂ (τ₁, z₂), Pi.smul_apply, smul_eq_mul,
      ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg₂, ContinuousAlgEquiv.refl_apply,
      abs_of_pos hg₂]; dsimp only [c₁]; ring
  rw [bivarIterNormMaassRaising₂_def, hslice,
    iterNormMaassRaising_smul (k₂ : ℂ) c₁ s ((hF.curry_left (g₁ • τ₁)).slash k₂ hg₂) τ₂,
    congrFun (iterNormMaassRaising_slash k₂ s (hF.curry_left (g₁ • τ₁)) hg₂) τ₂,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    bivarSlash_apply_of_det_pos k₁ (k₂ + 2 * (s : ℤ)) _ hg₁ hg₂ (τ₁, τ₂),
    ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg₂, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hg₂, bivarIterNormMaassRaising₂_def]; dsimp only [c₁]; ring

private lemma bivarIterNormMaassRaising₁_bivarSlash (k₁ k₂ : ℤ) (m : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < g₁.det.val) (hg₂ : 0 < g₂.det.val) :
    bivarIterNormMaassRaising₁ (k₁ : ℂ) m (bivarSlash k₁ k₂ F g₁ g₂) =
      ((g₁.det.val : ℂ) ^ (-(m : ℤ))) •
        bivarSlash (k₁ + 2 * (m : ℤ)) k₂ (bivarIterNormMaassRaising₁ (k₁ : ℂ) m F) g₁ g₂ := by
  have h := bivarIterNormMaassRaising₂_bivarSlash k₂ k₁ m hF.swap hg₂ hg₁
  ext ⟨τ₁, τ₂⟩
  have hswap_slash : ∀ (a b : ℤ) (G : ℍ × ℍ → ℂ) (p : ℍ × ℍ),
      bivarSlash b a (bivarSwap G) g₂ g₁ p = bivarSlash a b G g₁ g₂ (p.2, p.1) := fun a b G p ↦ by
    rw [bivarSlash_apply_of_det_pos b a _ hg₂ hg₁ p,
      bivarSlash_apply_of_det_pos a b _ hg₁ hg₂ (p.2, p.1), bivarSwap]; ring
  have hlhs : bivarIterNormMaassRaising₁ (k₁ : ℂ) m (bivarSlash k₁ k₂ F g₁ g₂) (τ₁, τ₂) =
      bivarIterNormMaassRaising₂ (k₁ : ℂ) m (bivarSlash k₂ k₁ (bivarSwap F) g₂ g₁) (τ₂, τ₁) := by
    rw [bivarIterNormMaassRaising₁_def, bivarIterNormMaassRaising₂_def]
    exact congrArg (fun g ↦ iterNormMaassRaising (k₁ : ℂ) m g τ₁)
      (funext fun z₁ ↦ (hswap_slash k₁ k₂ F (τ₂, z₁)).symm)
  have hswap_iter : bivarIterNormMaassRaising₂ (k₁ : ℂ) m (bivarSwap F) =
      bivarSwap (bivarIterNormMaassRaising₁ (k₁ : ℂ) m F) :=
    funext fun p ↦ (bivarIterNormMaassRaising₂_def _ _ _ p).trans
      (bivarIterNormMaassRaising₁_def _ _ _ (p.2, p.1)).symm
  rw [hlhs, congrFun h (τ₂, τ₁), hswap_iter, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact congrArg _ (hswap_slash (k₁ + 2 * (m : ℤ)) k₂ (bivarIterNormMaassRaising₁ (k₁ : ℂ) m F)
    (τ₂, τ₁))

private lemma slash_finset_sum (k : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (g : GL (Fin 2) ℝ) (τ : ℍ) :
    ((fun z ↦ ∑ i ∈ s, f i z) ∣[k] g) τ = ∑ i ∈ s, (f i ∣[k] g) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congrFun (SlashAction.zero_slash k g) τ
  | insert a t ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = f a + fun z ↦ ∑ i ∈ t, f i z by
        ext z; simp [Finset.sum_insert ha],
      SlashAction.add_slash, Pi.add_apply, Finset.sum_insert ha, ih]

/-- `GL₂⁺(ℝ)` slash equivariance of `bivarRankinCohen` (`0 < det g`). -/
theorem bivarRankinCohen_slash (k₁ k₂ : ℤ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    bivarRankinCohen k₁ k₂ r (bivarSlash k₁ k₂ F g g) =
      ((g.det.val : ℂ) ^ (-((r + 1 : ℕ) : ℤ))) •
        (bivarRankinCohen k₁ k₂ r F ∣[k₁ + k₂ + 2 * (r : ℤ)] g) := by
  have hdet : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg)
  have hsmul_sl : ∀ (k : ℤ) (c : ℂ) (h : ℍ → ℂ) (z : ℍ),
      ((fun w ↦ c * h w) ∣[k] g) z = c * (h ∣[k] g) z := fun k c h z ↦ by
    simp only [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg,
      ContinuousAlgEquiv.refl_apply]; ring
  ext τ
  rw [bivarRankinCohen_eq_sum_iterNormMaassRaising k₁ k₂ r (hF.bivarSlash k₁ k₂ hg hg) τ,
    show bivarRankinCohen (k₁ : ℚ) (k₂ : ℚ) r F = fun z : ℍ ↦ ∑ s ∈ Finset.range (r + 1),
      ((-1 : ℂ) ^ (r - s) * (Ring.choose ((k₁ : ℚ) + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose ((k₂ : ℚ) + (r : ℚ) - 1) (r - s) : ℂ)) *
        bivarDiag (bivarIterNormMaassRaising₁ ((k₁ : ℚ) : ℂ) (r - s)
          (bivarIterNormMaassRaising₂ ((k₂ : ℚ) : ℂ) s F)) z from
      funext (bivarRankinCohen_eq_sum_iterNormMaassRaising k₁ k₂ r hF),
    Pi.smul_apply, smul_eq_mul, slash_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  simp only [Rat.cast_intCast, Rat.cast_natCast]
  rw [bivarIterNormMaassRaising₂_bivarSlash k₁ k₂ s hF hg hg]
  have hsmul1 : ∀ (c : ℂ) {G : ℍ × ℍ → ℂ}, IsSmoothOnBivarUpperHalfPlane G →
      bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s) (c • G) =
        c • bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s) G := fun c G hG ↦
    funext fun p ↦ (bivarIterNormMaassRaising₁_def _ _ _ p).trans <|
      (iterNormMaassRaising_smul (k₁ : ℂ) c (r - s) (hG.curry_right p.2) p.1).trans
        (congrArg (c * ·) (bivarIterNormMaassRaising₁_def _ _ _ p).symm)
  have hdiag_sl := congrFun (bivarDiag_bivarSlash (k₁ + 2 * ((r - s : ℕ) : ℤ))
    (k₂ + 2 * (s : ℤ)) (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
      (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F)) hg) τ
  simp only [bivarDiag_apply, Pi.smul_apply, smul_eq_mul] at hdiag_sl
  rw [hsmul1 _ ((hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s).bivarSlash _ _ hg hg),
    bivarIterNormMaassRaising₁_bivarSlash k₁ (k₂ + 2 * (s : ℤ)) (r - s)
      (hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s) hg hg,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hdiag_sl, hsmul_sl]
  have hw : k₁ + 2 * ((r - s : ℕ) : ℤ) + (k₂ + 2 * (s : ℤ)) = k₁ + k₂ + 2 * (r : ℤ) := by omega
  have hz : (g.det.val : ℂ) ^ (-(s : ℤ)) *
      ((g.det.val : ℂ) ^ (-((r - s : ℕ) : ℤ)) * (g.det.val : ℂ)⁻¹) =
      (g.det.val : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hdet, ← zpow_add₀ hdet]; congr 1; omega
  rw [hw]; linear_combination (-1 : ℂ) ^ (r - s) * Ring.choose ((k₁ : ℂ) + (r : ℂ) - 1) s *
    Ring.choose ((k₂ : ℂ) + (r : ℂ) - 1) (r - s) *
    (bivarDiag (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
      (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F)) ∣[k₁ + k₂ + 2 * (r : ℤ)] g) τ * hz

private lemma det_coe_SL2R (γ : SL(2, ℝ)) :
    0 < (γ : GL (Fin 2) ℝ).det.val ∧ ((γ : GL (Fin 2) ℝ).det.val : ℂ) = 1 :=
  ⟨by rw [Matrix.GeneralLinearGroup.val_det_apply]; simp,
   by rw [Matrix.GeneralLinearGroup.val_det_apply]; simp⟩

/-- `SL₂(ℝ)` slash equivariance of `bivarRankinCohen`. -/
theorem bivarRankinCohen_SL2R_slash (k₁ k₂ : ℤ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (γ : SL(2, ℝ)) :
    bivarRankinCohen k₁ k₂ r (bivarSlash k₁ k₂ F (γ : GL (Fin 2) ℝ) (γ : GL (Fin 2) ℝ)) =
      bivarRankinCohen k₁ k₂ r F ∣[k₁ + k₂ + 2 * (r : ℤ)] (γ : GL (Fin 2) ℝ) := by
  rw [bivarRankinCohen_slash k₁ k₂ r hF (det_coe_SL2R γ).1, (det_coe_SL2R γ).2, one_zpow, one_smul]

/-- `SL₂(ℤ)` slash equivariance of `bivarRankinCohen`. -/
theorem bivarRankinCohen_SL_slash (k₁ k₂ : ℤ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (γ : SL(2, ℤ)) :
    bivarRankinCohen k₁ k₂ r (bivarSlash k₁ k₂ F (γ : GL (Fin 2) ℝ) (γ : GL (Fin 2) ℝ)) =
      bivarRankinCohen k₁ k₂ r F ∣[k₁ + k₂ + 2 * (r : ℤ)] γ := by
  rw [ModularForm.SL_slash]; exact bivarRankinCohen_SL2R_slash k₁ k₂ r hF _

/-- `GL₂⁺(ℝ)` slash equivariance of `realAnalyticRankinCohen` (`0 < det g`). -/
theorem realAnalyticRankinCohen_slash (k₁ k₂ : ℤ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    realAnalyticRankinCohen k₁ k₂ r (f₁ ∣[k₁] g) (f₂ ∣[k₂] g) =
      ((g.det.val : ℂ) ^ (-((r + 1 : ℕ) : ℤ))) •
        (realAnalyticRankinCohen k₁ k₂ r f₁ f₂ ∣[k₁ + k₂ + 2 * (r : ℤ)] g) := by
  rw [← bivarRankinCohen_mul_bivar k₁ k₂ r (hf₁.slash k₁ hg) (hf₂.slash k₂ hg),
    ← funext (bivarSlash_mul_bivar k₁ k₂ f₁ f₂ hg hg),
    bivarRankinCohen_slash k₁ k₂ r (hf₁.mul_bivar hf₂) hg,
    bivarRankinCohen_mul_bivar k₁ k₂ r hf₁ hf₂]

/-- `SL₂(ℝ)` slash equivariance of `realAnalyticRankinCohen`. -/
theorem realAnalyticRankinCohen_SL2R_slash (k₁ k₂ : ℤ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) (γ : SL(2, ℝ)) :
    realAnalyticRankinCohen k₁ k₂ r (f₁ ∣[k₁] (γ : GL (Fin 2) ℝ))
        (f₂ ∣[k₂] (γ : GL (Fin 2) ℝ)) =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ ∣[k₁ + k₂ + 2 * (r : ℤ)] (γ : GL (Fin 2) ℝ) := by
  rw [realAnalyticRankinCohen_slash k₁ k₂ r hf₁ hf₂ (det_coe_SL2R γ).1, (det_coe_SL2R γ).2,
    one_zpow, one_smul]

/-- `SL₂(ℤ)` slash equivariance of `realAnalyticRankinCohen`. -/
theorem realAnalyticRankinCohen_SL_slash (k₁ k₂ : ℤ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) (γ : SL(2, ℤ)) :
    realAnalyticRankinCohen k₁ k₂ r (f₁ ∣[k₁] γ) (f₂ ∣[k₂] γ) =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ ∣[k₁ + k₂ + 2 * (r : ℤ)] γ := by
  simp only [ModularForm.SL_slash]; exact realAnalyticRankinCohen_SL2R_slash k₁ k₂ r hf₁ hf₂ _

private lemma isHolomorphic_exp_mul (c : ℂ) :
    IsHolomorphicOnUpperHalfPlane (fun z : ℍ ↦ Complex.exp (c * (z : ℂ))) :=
  (isHolomorphicOnUpperHalfPlane_iff_differentiableOn _).mpr <|
    ((differentiable_id.const_mul c).cexp).differentiableOn.congr fun _ hw ↦ by
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma iterate_dUpper_exp_mul (c : ℂ) (n : ℕ) :
    dUpperHalfPlane^[n] (fun z : ℍ ↦ Complex.exp (c * (z : ℂ))) =
      fun z : ℍ ↦ c ^ n * Complex.exp (c * (z : ℂ)) := by
  have h1 : dUpperHalfPlane (fun z : ℍ ↦ Complex.exp (c * (z : ℂ))) =
      c • fun z : ℍ ↦ Complex.exp (c * (z : ℂ)) := by
    ext τ; rw [dUpperHalfPlane_eq_deriv_of_holomorphic (isHolomorphic_exp_mul c) τ]
    have hev : ((fun z : ℍ ↦ Complex.exp (c * (z : ℂ))) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun w : ℂ ↦ Complex.exp (c * w) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w))
        (Complex.exp (c * (τ : ℂ)) * (c * 1)) τ := ((hasDerivAt_id (τ : ℂ)).const_mul c).cexp
    rw [hev.deriv_eq, hd.deriv]; simp [mul_comm]
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, h1,
      iterate_dUpperHalfPlane_smul n c (isHolomorphic_exp_mul c).isSmooth, ih]
    ext z; simp [pow_succ, mul_assoc, mul_left_comm]

/-- Weight-`(1, 1)` homogeneous evaluation of `bivarRankinCohen` on `e^{2πi (α₁ τ₁ + α₂ τ₂)}`. -/
theorem bivarRankinCohen_one_one_exp (α₁ α₂ : ℂ) (r : ℕ) (τ : ℍ) :
    bivarRankinCohen 1 1 r
        (fun p : ℍ × ℍ ↦ Complex.exp (2 * Real.pi * I * (α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)))) τ =
      (∑ s ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ s * (r.choose s : ℂ) ^ 2 * α₁ ^ (r - s) * α₂ ^ s) *
        Complex.exp (2 * Real.pi * I * (α₁ + α₂) * (τ : ℂ)) := by
  have hprod : (fun p : ℍ × ℍ ↦ Complex.exp (2 * Real.pi * I * (α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)))) =
      fun p : ℍ × ℍ ↦ Complex.exp ((2 * Real.pi * I * α₁) * (p.1 : ℂ)) *
        Complex.exp ((2 * Real.pi * I * α₂) * (p.2 : ℂ)) := by
    ext p; rw [← Complex.exp_add]; congr 1; ring
  have h2piI : (2 * Real.pi * I : ℂ) ^ r ≠ 0 := pow_ne_zero r <|
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hprod, congrFun (bivarRankinCohen_mul_bivar 1 1 r
      (isHolomorphic_exp_mul _).isSmooth (isHolomorphic_exp_mul _).isSmooth) τ,
    realAnalyticRankinCohen_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  rw [iterate_dUpper_exp_mul _ (r - s), iterate_dUpper_exp_mul _ s]; push_cast
  rw [show (1 : ℂ) + (r : ℂ) - 1 = ((r : ℕ) : ℂ) by ring, Ring.choose_natCast, Ring.choose_natCast,
    Nat.choose_symm hsle]
  have hexp : Complex.exp (2 * Real.pi * I * α₁ * (τ : ℂ)) *
      Complex.exp (2 * Real.pi * I * α₂ * (τ : ℂ)) =
      Complex.exp (2 * Real.pi * I * (α₁ + α₂) * (τ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpow : (2 * Real.pi * I * α₁) ^ (r - s) * (2 * Real.pi * I * α₂) ^ s =
      (2 * Real.pi * I) ^ r * (α₁ ^ (r - s) * α₂ ^ s) := by
    rw [mul_pow (2 * Real.pi * I) α₁ (r - s), mul_pow (2 * Real.pi * I) α₂ s,
      show (2 * Real.pi * I) ^ (r - s) * α₁ ^ (r - s) * ((2 * Real.pi * I) ^ s * α₂ ^ s) =
        ((2 * Real.pi * I) ^ (r - s) * (2 * Real.pi * I) ^ s) * (α₁ ^ (r - s) * α₂ ^ s) by ring,
      ← pow_add, Nat.sub_add_cancel hsle]
  calc ((2 * Real.pi * I) ^ r)⁻¹ *
        ((-1 : ℂ) ^ s * (r.choose s : ℂ) * (r.choose s : ℂ) *
          ((2 * Real.pi * I * α₁) ^ (r - s) * Complex.exp (2 * Real.pi * I * α₁ * (τ : ℂ))) *
          ((2 * Real.pi * I * α₂) ^ s * Complex.exp (2 * Real.pi * I * α₂ * (τ : ℂ))))
    _ = (((2 * Real.pi * I) ^ r)⁻¹ *
          ((2 * Real.pi * I * α₁) ^ (r - s) * (2 * Real.pi * I * α₂) ^ s)) *
        ((-1 : ℂ) ^ s * (r.choose s : ℂ) ^ 2 *
          (Complex.exp (2 * Real.pi * I * α₁ * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * I * α₂ * (τ : ℂ)))) := by ring
    _ = _ := by rw [hpow, hexp, inv_mul_cancel_left₀ h2piI]; ring

/-- Weight-`(1, 1)` Legendre polynomial formula for `bivarRankinCohen` on
`e^{2πi (α₁ τ₁ + α₂ τ₂)}` when `α₁ + α₂ ≠ 0`. -/
theorem bivarRankinCohen_one_one_exp_eq_legendre {α₁ α₂ : ℂ} (hα : α₁ + α₂ ≠ 0) (r : ℕ)
    (τ : ℍ) :
    bivarRankinCohen 1 1 r
        (fun p : ℍ × ℍ ↦ Complex.exp (2 * Real.pi * I * (α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)))) τ =
      Polynomial.aeval ((α₁ - α₂) / (α₁ + α₂)) (PaperLib.Polynomial.legendre r) *
        (α₁ + α₂) ^ r * Complex.exp (2 * Real.pi * I * (α₁ + α₂) * (τ : ℂ)) := by
  have hpoly : PaperLib.Polynomial.legendre r =
      ∑ s ∈ Finset.range (r + 1),
        C ((2 ^ r : ℚ)⁻¹ * (r.choose s : ℚ) ^ 2) * (X - 1) ^ s * (X + 1) ^ (r - s) := by
    have hfac_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hsq : ((X ^ 2 - 1 : ℚ[X]) ^ r) = (X + C (-1 : ℚ)) ^ r * (X + C (1 : ℚ)) ^ r := by
      rw [← mul_pow]; congr 1; simp [C_neg]; ring
    rw [legendre_eq_rodrigues r, hsq, Polynomial.iterate_derivative_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsle := Finset.mem_range_succ_iff.mp hs
    rw [Polynomial.iterate_derivative_X_add_pow, Polynomial.iterate_derivative_X_add_pow,
      Nat.sub_sub_self hsle, C_neg, C_1, ← sub_eq_add_neg, nsmul_eq_mul, nsmul_eq_mul,
      nsmul_eq_mul, ← C_eq_natCast, ← C_eq_natCast, ← C_eq_natCast]
    have hcomb : (r.choose s : ℚ) * (r.descFactorial (r - s) : ℚ) * (r.descFactorial s : ℚ) =
        (r.factorial : ℚ) * (r.choose s : ℚ) ^ 2 := by
      have hn : r.choose s * r.descFactorial (r - s) * r.descFactorial s =
          r.factorial * (r.choose s * r.choose s) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          Nat.choose_symm hsle,
          show r.choose s * ((r - s).factorial * r.choose s) * (s.factorial * r.choose s) =
            (r.choose s * s.factorial * (r - s).factorial) * (r.choose s * r.choose s) by ring,
          Nat.choose_mul_factorial_mul_factorial hsle]
      exact_mod_cast (by simpa [sq] using hn)
    rw [show C ((2 ^ r * (r.factorial : ℚ))⁻¹) *
        (C (r.choose s : ℚ) * ((C (r.descFactorial (r - s) : ℚ) * (X - 1) ^ s) *
          (C (r.descFactorial s : ℚ) * (X + 1) ^ (r - s)))) =
      C ((2 ^ r * (r.factorial : ℚ))⁻¹ *
        ((r.choose s : ℚ) * (r.descFactorial (r - s) : ℚ) * (r.descFactorial s : ℚ))) *
        (X - 1) ^ s * (X + 1) ^ (r - s) by simp only [C_mul]; ring, hcomb]
    congr 2; field_simp [hfac_ne]
  set w : ℂ := (α₁ - α₂) / (α₁ + α₂)
  let ev : ℚ[X] →ₐ[ℚ] ℂ := Polynomial.aeval w
  have hw_add : (w + 1) * (α₁ + α₂) = 2 * α₁ := by dsimp [w]; field_simp [hα]; ring
  have hw_sub : (w - 1) * (α₁ + α₂) = -2 * α₂ := by dsimp [w]; field_simp [hα]; ring
  have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
  rw [bivarRankinCohen_one_one_exp, hpoly, show Polynomial.aeval w = ev from rfl,
    map_sum ev, Finset.sum_mul _ _ ((α₁ + α₂) ^ r)]
  refine congrArg (· * Complex.exp (2 * Real.pi * I * (α₁ + α₂) * (τ : ℂ)))
    (Finset.sum_congr rfl fun s hs ↦ ?_)
  have hsle := Finset.mem_range_succ_iff.mp hs
  simp only [ev, map_mul, map_pow, map_sub, map_add, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]; push_cast
  have hsplit : (α₁ + α₂) ^ r = (α₁ + α₂) ^ s * (α₁ + α₂) ^ (r - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsle]
  rw [hsplit, show ((2 : ℂ) ^ r)⁻¹ * (r.choose s : ℂ) ^ 2 * (w - 1) ^ s * (w + 1) ^ (r - s) *
      ((α₁ + α₂) ^ s * (α₁ + α₂) ^ (r - s)) =
    ((2 : ℂ) ^ r)⁻¹ * (r.choose s : ℂ) ^ 2 * ((w - 1) * (α₁ + α₂)) ^ s *
      ((w + 1) * (α₁ + α₂)) ^ (r - s) by rw [mul_pow, mul_pow]; ring,
    hw_sub, hw_add, show (-2 * α₂) ^ s = (2 : ℂ) ^ s * (-1 : ℂ) ^ s * α₂ ^ s by
      rw [show -2 * α₂ = 2 * (-1) * α₂ by ring, mul_pow, mul_pow], mul_pow 2 α₁ (r - s)]
  have h2comb : (2 : ℂ) ^ s * (2 : ℂ) ^ (r - s) = (2 : ℂ) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hsle]
  calc (-1 : ℂ) ^ s * (r.choose s : ℂ) ^ 2 * α₁ ^ (r - s) * α₂ ^ s
    _ = (((2 : ℂ) ^ r)⁻¹ * ((2 : ℂ) ^ s * (2 : ℂ) ^ (r - s))) *
        ((-1 : ℂ) ^ s * (r.choose s : ℂ) ^ 2 * α₁ ^ (r - s) * α₂ ^ s) := by
      rw [h2comb, inv_mul_cancel₀ h2r, one_mul]
    _ = _ := by ring

/-! ### 3. Bivariate and Binary Maass Lowering Identities -/

private lemma maassLowering_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, IsSmoothOnUpperHalfPlane (f i)) (τ : ℍ) :
    maassLowering (fun z ↦ ∑ i ∈ s, f i z) τ = ∑ i ∈ s, maassLowering (f i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, IsSmoothOnUpperHalfPlane (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = f a + fun z ↦ ∑ i ∈ t, f i z by
        ext z; simp [Finset.sum_insert ha],
      maassLowering_add (hf a (Finset.mem_insert_self a t)).isC1
        (IsSmoothOnUpperHalfPlane.finset_sum t f ht).isC1 τ,
      Finset.sum_insert ha, ih ht]

/-- General smooth bivariate lowering cancellation for `bivarRankinCohen`. -/
theorem maassLowering_bivarRankinCohen (k₁ k₂ : ℚ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    maassLowering (bivarRankinCohen k₁ k₂ r F) τ =
      ∑ s ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - s) * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
          (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
          ((bivarIterNormMaassRaising₁ ((k₁ : ℂ) - 2) (r - s)
              (bivarIterNormMaassRaising₂ (k₂ : ℂ) s (bivarMaassLowering₁ F))) (τ, τ) +
            (bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
              (bivarIterNormMaassRaising₂ ((k₂ : ℂ) - 2) s (bivarMaassLowering₂ F))) (τ, τ)) := by
  let c (s : ℕ) : ℂ := (-1 : ℂ) ^ (r - s) * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
    (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ)
  let G (s : ℕ) : ℍ × ℍ → ℂ :=
    bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s) (bivarIterNormMaassRaising₂ (k₂ : ℂ) s F)
  have hG : ∀ s : ℕ, IsSmoothOnBivarUpperHalfPlane (G s) := fun s ↦
    (hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s).bivarIterNormMaassRaising₁ (k₁ : ℂ) (r - s)
  have hsm : ∀ s ∈ Finset.range (r + 1), IsSmoothOnUpperHalfPlane (c s • bivarDiag (G s)) :=
    fun s _ ↦ (hG s).diag.smul (c s)
  rw [show bivarRankinCohen k₁ k₂ r F = fun z ↦ ∑ s ∈ Finset.range (r + 1),
      (c s • bivarDiag (G s)) z from
        funext (bivarRankinCohen_eq_sum_iterNormMaassRaising k₁ k₂ r hF),
    maassLowering_finset_sum _ _ hsm τ,
    Finset.sum_congr rfl fun s _ ↦ by
      rw [maassLowering_smul _ (hG s).diag.isC1 τ, maassLowering_bivarDiag (hG s) τ]]
  rcases r with _ | m
  · simp [G, c]
  · let Q (u : ℕ) : ℂ :=
      (bivarIterNormMaassRaising₁ (k₁ : ℂ) (m - u) (bivarIterNormMaassRaising₂ (k₂ : ℂ) u F)) (τ, τ)
    let A (s : ℕ) : ℂ := (bivarIterNormMaassRaising₁ ((k₁ : ℂ) - 2) (m + 1 - s)
      (bivarIterNormMaassRaising₂ (k₂ : ℂ) s (bivarMaassLowering₁ F))) (τ, τ)
    let B (s : ℕ) : ℂ := (bivarIterNormMaassRaising₁ (k₁ : ℂ) (m + 1 - s)
      (bivarIterNormMaassRaising₂ ((k₂ : ℂ) - 2) s (bivarMaassLowering₂ F))) (τ, τ)
    let R₁ (s : ℕ) : ℂ := if s ≤ m then
      ((((m - s + 1 : ℕ) : ℂ) * ((k₁ : ℂ) + ((m - s : ℕ) : ℂ))) / (4 * Real.pi : ℂ)) * Q s else 0
    let R₂ (s : ℕ) : ℂ := if 1 ≤ s then
      (((s : ℂ) * ((k₂ : ℂ) + ((s - 1 : ℕ) : ℂ))) / (4 * Real.pi : ℂ)) * Q (s - 1) else 0
    have hL1 : ∀ s ∈ Finset.range (m + 2), bivarMaassLowering₁ (G s) (τ, τ) = A s - R₁ s := by
      intro s hs
      have hsle : s ≤ m + 1 := Finset.mem_range_succ_iff.mp hs
      by_cases hsm : s ≤ m
      · have hsub : m + 1 - s = m - s + 1 := by omega
        dsimp only [R₁]
        rw [ite_eq_left hsm, bivarMaassLowering₁_def,
          show (fun τ₁ ↦ G s (τ₁, τ)) = iterNormMaassRaising (k₁ : ℂ) (m - s + 1)
            (fun τ₁ ↦ bivarIterNormMaassRaising₂ (k₂ : ℂ) s F (τ₁, τ)) by
              ext τ₁; simp [G, hsub, bivarIterNormMaassRaising₁_def],
          maassLowering_iterNormMaassRaising_succ (k₁ : ℂ) (m - s)
            ((hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s).curry_right τ) τ]
        have hcomm : (fun τ₁ ↦ bivarIterNormMaassRaising₂ (k₂ : ℂ) s (bivarMaassLowering₁ F)
            (τ₁, τ)) = maassLowering (fun τ₁ ↦ bivarIterNormMaassRaising₂ (k₂ : ℂ) s F (τ₁, τ)) :=
          funext fun τ₁ ↦ ((congrFun (bivarMaassLowering₁_bivarIterNormMaassRaising₂
            (k₂ : ℂ) s hF) (τ₁, τ)).symm).trans (bivarMaassLowering₁_def _ (τ₁, τ))
        simp only [A, Q, hsub, bivarIterNormMaassRaising₁_def, hcomm]; push_cast; rfl
      · have hseq : s = m + 1 := by omega
        subst hseq; dsimp only [R₁, G, A]
        rw [ite_eq_right hsm, sub_zero, Nat.sub_self, bivarIterNormMaassRaising₁_zero,
          bivarIterNormMaassRaising₁_zero,
          bivarMaassLowering₁_bivarIterNormMaassRaising₂ (k₂ : ℂ) (m + 1) hF]
    have hL2 : ∀ s ∈ Finset.range (m + 2), bivarMaassLowering₂ (G s) (τ, τ) = B s - R₂ s := by
      intro s hs
      rw [bivarMaassLowering₂_bivarIterNormMaassRaising₁ (k₁ : ℂ) (m + 1 - s)
        (hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) s)]
      rcases s with _ | u
      · simp [B, R₂]
      · have hslice : (fun τ₁ ↦ bivarMaassLowering₂
            (bivarIterNormMaassRaising₂ (k₂ : ℂ) (u + 1) F) (τ₁, τ)) =
            (fun τ₁ ↦ bivarIterNormMaassRaising₂ ((k₂ : ℂ) - 2) (u + 1)
              (bivarMaassLowering₂ F) (τ₁, τ)) -
            ((((u + 1 : ℕ) : ℂ) * ((k₂ : ℂ) + (u : ℂ))) / (4 * Real.pi : ℂ)) •
              fun τ₁ ↦ bivarIterNormMaassRaising₂ (k₂ : ℂ) u F (τ₁, τ) :=
          funext fun τ₁ ↦ by
            simpa [bivarMaassLowering₂_def, bivarIterNormMaassRaising₂_def] using
              maassLowering_iterNormMaassRaising_succ (k₂ : ℂ) u (hF.curry_left τ₁) τ
        dsimp only [R₂]
        rw [ite_eq_left (Nat.le_add_left 1 u), Nat.add_sub_cancel, bivarIterNormMaassRaising₁_def,
          hslice, iterNormMaassRaising_sub _ _
            ((hF.bivarMaassLowering₂.bivarIterNormMaassRaising₂ _ (u + 1)).curry_right τ)
            (((hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) u).curry_right τ).smul _) τ,
          iterNormMaassRaising_smul _ _ _
            ((hF.bivarIterNormMaassRaising₂ (k₂ : ℂ) u).curry_right τ) τ]
        simp only [B, Q, bivarIterNormMaassRaising₁_def, show m + 1 - (u + 1) = m - u by omega]
    rw [Finset.sum_congr rfl fun s hs ↦ show c s * (bivarMaassLowering₁ (G s) (τ, τ) +
          bivarMaassLowering₂ (G s) (τ, τ)) = c s * (A s + B s) - (c s * R₁ s + c s * R₂ s) by
        rw [hL1 s hs, hL2 s hs]; ring,
      Finset.sum_sub_distrib]
    suffices hrem : ∑ s ∈ Finset.range (m + 2), (c s * R₁ s + c s * R₂ s) = 0 by
      rw [hrem, sub_zero]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ _ (m + 1),
      show R₁ (m + 1) = 0 from ite_eq_right (by omega), mul_zero, add_zero,
      Finset.sum_range_succ' _ (m + 1), show R₂ 0 = 0 from ite_eq_right (by omega),
      mul_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hule : u ≤ m := Finset.mem_range_succ_iff.mp hu
    dsimp only [R₁, R₂]
    rw [ite_eq_left hule, ite_eq_left (Nat.le_add_left 1 u), Nat.add_sub_cancel]
    set x₁ : ℂ := (k₁ : ℂ) + ((m + 1 : ℕ) : ℂ) - 1
    set x₂ : ℂ := (k₂ : ℂ) + ((m + 1 : ℕ) : ℂ) - 1
    have hc1 := mul_ringChoose_succ_ring x₁ u
    have hc2 := mul_ringChoose_succ_ring x₂ (m - u)
    have hsign : (-1 : ℂ) ^ (m + 1 - u) = -((-1 : ℂ) ^ (m + 1 - (u + 1))) := by
      rw [show m + 1 - u = (m + 1 - (u + 1)) + 1 by omega, pow_succ]; ring
    dsimp only [c]
    rw [hsign, show m + 1 - (u + 1) = m - u by omega, show m + 1 - u = m - u + 1 by omega,
      show (k₁ : ℂ) + (((m + 1 : ℕ) : ℚ) : ℂ) - 1 = x₁ by dsimp [x₁]; push_cast; ring,
      show (k₂ : ℂ) + (((m + 1 : ℕ) : ℚ) : ℂ) - 1 = x₂ by dsimp [x₂]; push_cast; ring,
      show (k₁ : ℂ) + ((m - u : ℕ) : ℂ) = x₁ - (u : ℂ) by
        dsimp [x₁]; rw [Nat.cast_sub hule]; push_cast; ring,
      show (k₂ : ℂ) + (u : ℂ) = x₂ - ((m - u : ℕ) : ℂ) by
        dsimp [x₂]; rw [Nat.cast_sub hule]; push_cast; ring]
    linear_combination ((-1 : ℂ) ^ (m - u) * Q u / (4 * Real.pi : ℂ)) *
      (Ring.choose x₂ (m - u) * ((x₂ - ((m - u : ℕ) : ℂ)) * hc1) -
        ((x₁ - (u : ℂ)) * Ring.choose x₁ u) * hc2)

private lemma iterNormMaassRaising_succ_right (w : ℂ) (m : ℕ) (f : ℍ → ℂ) :
    iterNormMaassRaising w (m + 1) f = iterNormMaassRaising (w + 2) m (normMaassRaising w f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterNormMaassRaising_succ w (m + 1) f, ih,
      show w + 2 * ((m + 1 : ℕ) : ℂ) = (w + 2) + 2 * (m : ℂ) by push_cast; ring,
      ← iterNormMaassRaising_succ (w + 2) m (normMaassRaising w f)]

private lemma normMaassRaising_iter₂_eq_zero (w₁ w₂ : ℂ) (s : ℕ) {H : ℍ × ℍ → ℂ}
    (hH : IsSmoothOnBivarUpperHalfPlane H) (h0 : bivarMaassRaising₁ w₁ H = 0) (p : ℍ × ℍ) :
    normMaassRaising w₁ (fun z₁ ↦ bivarIterNormMaassRaising₂ w₂ s H (z₁, p.2)) p.1 = 0 := by
  have hc := congrFun (bivarMaassRaising₁_bivarIterNormMaassRaising₂ w₁ w₂ s hH) p
  rw [h0, bivarIterNormMaassRaising₂_def, show (fun τ₂ ↦ (0 : ℍ × ℍ → ℂ) (p.1, τ₂)) = 0 from rfl,
    iterNormMaassRaising_zero_right] at hc
  rw [normMaassRaising_def, ← bivarMaassRaising₁_def w₁ _ p, hc, mul_zero]

/-- Harmonic-left, holomorphic-right Maass lowering formula for `bivarRankinCohen` (first form). -/
theorem maassLowering_bivarRankinCohen_of_harmonic_left (k₁ k₂ : ℚ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F)
    (hL₁ : bivarMaassRaising₁ ((k₁ : ℂ) - 2) (bivarMaassLowering₁ F) = 0)
    (hhol₂ : ∀ τ₁ : ℍ, IsHolomorphicOnUpperHalfPlane (fun τ₂ ↦ F (τ₁, τ₂))) (τ : ℍ) :
    maassLowering (bivarRankinCohen k₁ k₂ r F) τ =
      (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) *
        (bivarIterNormMaassRaising₂ (k₂ : ℂ) r (bivarMaassLowering₁ F)) (τ, τ) := by
  have hL₂ : bivarMaassLowering₂ F = 0 :=
    funext fun p ↦ (bivarMaassLowering₂_def F p).trans
      (maassLowering_eq_zero_of_holomorphic (hhol₂ p.1) p.2)
  have h0₂ : ∀ s : ℕ, bivarIterNormMaassRaising₂ ((k₂ : ℂ) - 2) s (0 : ℍ × ℍ → ℂ) = 0 :=
    fun s ↦ funext fun p ↦ (bivarIterNormMaassRaising₂_def _ s 0 p).trans
      (iterNormMaassRaising_zero_right _ s p.2)
  have h0₁ : ∀ m : ℕ, bivarIterNormMaassRaising₁ (k₁ : ℂ) m (0 : ℍ × ℍ → ℂ) = 0 :=
    fun m ↦ funext fun p ↦ (bivarIterNormMaassRaising₁_def _ m 0 p).trans
      (iterNormMaassRaising_zero_right _ m p.1)
  rw [maassLowering_bivarRankinCohen k₁ k₂ r hF τ]
  simp only [hL₂, h0₂, h0₁, Pi.zero_apply, add_zero]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun s hs ↦ ?_, zero_add, Nat.sub_self, pow_zero,
    one_mul, Ring.choose_zero_right, mul_one, bivarIterNormMaassRaising₁_zero]
  have hslt : s < r := Finset.mem_range.mp hs
  have hnorm0 : (normMaassRaising ((k₁ : ℂ) - 2) fun z₁ ↦
      bivarIterNormMaassRaising₂ (k₂ : ℂ) s (bivarMaassLowering₁ F) (z₁, τ)) = 0 :=
    funext fun z₁ ↦ normMaassRaising_iter₂_eq_zero ((k₁ : ℂ) - 2) (k₂ : ℂ) s
      hF.bivarMaassLowering₁ hL₁ (z₁, τ)
  rw [bivarIterNormMaassRaising₁_def, show r - s = (r - 1 - s) + 1 by omega,
    iterNormMaassRaising_succ_right]; dsimp only
  rw [hnorm0, iterNormMaassRaising_zero_right, mul_zero]

/-- Harmonic-left, holomorphic-right Maass lowering formula for `bivarRankinCohen` (diagonal
form). -/
theorem maassLowering_bivarRankinCohen_eq_iterNormMaassRaising_diag (k₁ k₂ : ℚ) (r : ℕ)
    {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (hL₁ : bivarMaassRaising₁ ((k₁ : ℂ) - 2) (bivarMaassLowering₁ F) = 0)
    (hhol₂ : ∀ τ₁ : ℍ, IsHolomorphicOnUpperHalfPlane (fun τ₂ ↦ F (τ₁, τ₂))) (τ : ℍ) :
    maassLowering (bivarRankinCohen k₁ k₂ r F) τ =
      (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) *
        iterNormMaassRaising ((k₁ : ℂ) + (k₂ : ℂ) - 2) r (maassLowering (bivarDiag F)) τ := by
  rw [maassLowering_bivarRankinCohen_of_harmonic_left k₁ k₂ r hF hL₁ hhol₂ τ]; congr 1
  have hdiag_L : maassLowering (bivarDiag F) = bivarDiag (bivarMaassLowering₁ F) :=
    funext fun z ↦ by
      rw [maassLowering_bivarDiag hF z, bivarMaassLowering₂_def,
        maassLowering_eq_zero_of_holomorphic (hhol₂ z) z, add_zero, bivarDiag_apply]
  have hind : ∀ m : ℕ,
      iterNormMaassRaising ((k₁ : ℂ) + (k₂ : ℂ) - 2) m (bivarDiag (bivarMaassLowering₁ F)) =
        bivarDiag (bivarIterNormMaassRaising₂ (k₂ : ℂ) m (bivarMaassLowering₁ F)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      ext z
      have h10 : bivarMaassRaising₁ ((k₁ : ℂ) - 2)
          (bivarIterNormMaassRaising₂ (k₂ : ℂ) m (bivarMaassLowering₁ F)) (z, z) = 0 := by
        rw [bivarMaassRaising₁_bivarIterNormMaassRaising₂ _ _ m hF.bivarMaassLowering₁, hL₁,
          bivarIterNormMaassRaising₂_def]
        exact iterNormMaassRaising_zero_right _ m z
      rw [iterNormMaassRaising_succ, ih,
        show (k₁ : ℂ) + (k₂ : ℂ) - 2 + 2 * (m : ℂ) = ((k₁ : ℂ) - 2) + ((k₂ : ℂ) + 2 * (m : ℂ)) by
          ring,
        normMaassRaising_def,
        maassRaising_bivarDiag _ _ (hF.bivarMaassLowering₁.bivarIterNormMaassRaising₂ (k₂ : ℂ) m) z,
        h10, zero_add, bivarDiag_apply, bivarIterNormMaassRaising₂_succ, Pi.smul_apply, smul_eq_mul]
  rw [hdiag_L, hind r, bivarDiag_apply]

private lemma maassLowering_realAnalyticRankinCohen_both (k₁ k₂ : ℚ) (r : ℕ)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : IsSmoothOnUpperHalfPlane f₁)
    (hL₁ : maassRaising ((k₁ : ℂ) - 2) (maassLowering f₁) = 0)
    (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
        (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) •
          (maassLowering f₁ * iterNormMaassRaising (k₂ : ℂ) r f₂) ∧
      maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
        (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) •
          iterNormMaassRaising ((k₁ : ℂ) + (k₂ : ℂ) - 2) r (maassLowering (f₁ * f₂)) := by
  let F : ℍ × ℍ → ℂ := fun p ↦ f₁ p.1 * f₂ p.2
  have hLF : bivarMaassLowering₁ F = fun p ↦ maassLowering f₁ p.1 * f₂ p.2 := funext fun p ↦ by
    rw [bivarMaassLowering₁_def, show (fun τ₁ ↦ F (τ₁, p.2)) = (f₂ p.2) • f₁ by
      ext z; simp [F, mul_comm], maassLowering_smul _ hf₁.isC1 p.1, mul_comm]
  have hRLF : bivarMaassRaising₁ ((k₁ : ℂ) - 2) (bivarMaassLowering₁ F) = 0 := funext fun p ↦ by
    rw [bivarMaassRaising₁_def, hLF, show (fun τ₁ ↦ maassLowering f₁ τ₁ * f₂ p.2) =
      (f₂ p.2) • maassLowering f₁ by ext z; simp [mul_comm],
      maassRaising_smul _ _ hf₁.maassLowering.isC1 p.1, congrFun hL₁ p.1]; simp
  have hhol₂ : ∀ τ₁ : ℍ, IsHolomorphicOnUpperHalfPlane (fun τ₂ ↦ F (τ₁, τ₂)) := fun τ₁ ↦
    (isHolomorphicOnUpperHalfPlane_iff _).mpr
      (((isHolomorphicOnUpperHalfPlane_iff _).mp hf₂).const_smul (f₁ τ₁))
  refine ⟨funext fun τ ↦ ?_, funext fun τ ↦ ?_⟩
  · rw [← bivarRankinCohen_mul_bivar k₁ k₂ r hf₁ hf₂.isSmooth,
      maassLowering_bivarRankinCohen_of_harmonic_left k₁ k₂ r (hf₁.mul_bivar hf₂.isSmooth) hRLF
        hhol₂ τ, hLF, bivarIterNormMaassRaising₂_def]; dsimp only
    rw [show (fun τ₂ ↦ maassLowering f₁ τ * f₂ τ₂) = (maassLowering f₁ τ) • f₂ from rfl,
      iterNormMaassRaising_smul (k₂ : ℂ) (maassLowering f₁ τ) r hf₂.isSmooth τ]; simp
  · rw [← bivarRankinCohen_mul_bivar k₁ k₂ r hf₁ hf₂.isSmooth,
      maassLowering_bivarRankinCohen_eq_iterNormMaassRaising_diag k₁ k₂ r
        (hf₁.mul_bivar hf₂.isSmooth) hRLF hhol₂ τ]; rfl

/-- Harmonic-left, holomorphic-right Maass lowering formula for `realAnalyticRankinCohen` (product
form). -/
theorem maassLowering_realAnalyticRankinCohen_of_harmonic_left (k₁ k₂ : ℚ) (r : ℕ)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : IsSmoothOnUpperHalfPlane f₁)
    (hL₁ : maassRaising ((k₁ : ℂ) - 2) (maassLowering f₁) = 0)
    (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
      (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) •
        (maassLowering f₁ * iterNormMaassRaising (k₂ : ℂ) r f₂) :=
  (maassLowering_realAnalyticRankinCohen_both k₁ k₂ r hf₁ hL₁ hf₂).1

/-- Harmonic-left, holomorphic-right Maass lowering formula for `realAnalyticRankinCohen` (second
form). -/
theorem maassLowering_realAnalyticRankinCohen_eq_iterNormMaassRaising_mul (k₁ k₂ : ℚ) (r : ℕ)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : IsSmoothOnUpperHalfPlane f₁)
    (hL₁ : maassRaising ((k₁ : ℂ) - 2) (maassLowering f₁) = 0)
    (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
      (Ring.choose (k₁ + (r : ℚ) - 1) r : ℂ) •
        iterNormMaassRaising ((k₁ : ℂ) + (k₂ : ℂ) - 2) r (maassLowering (f₁ * f₂)) :=
  (maassLowering_realAnalyticRankinCohen_both k₁ k₂ r hf₁ hL₁ hf₂).2

/-- Specialization of the Maass lowering formulas to `weightLaplacian k₁ f₁ = 0` for `k₁ : ℤ`. -/
theorem maassLowering_realAnalyticRankinCohen_of_weightLaplacian_eq_zero (k₁ : ℤ) (k₂ : ℚ)
    (r : ℕ) {f₁ f₂ : ℍ → ℂ} (hf₁ : IsSmoothOnUpperHalfPlane f₁)
    (hΔ : weightLaplacian k₁ f₁ = 0) (hf₂ : IsHolomorphicOnUpperHalfPlane f₂) :
    maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
        (Ring.choose ((k₁ : ℚ) + (r : ℚ) - 1) r : ℂ) •
          (maassLowering f₁ * iterNormMaassRaising (k₂ : ℂ) r f₂) ∧
      maassLowering (realAnalyticRankinCohen k₁ k₂ r f₁ f₂) =
        (Ring.choose ((k₁ : ℚ) + (r : ℚ) - 1) r : ℂ) •
          iterNormMaassRaising ((k₁ : ℂ) + (k₂ : ℂ) - 2) r (maassLowering (f₁ * f₂)) := by
  have hL₁ : maassRaising (((k₁ : ℚ) : ℂ) - 2) (maassLowering f₁) = 0 := funext fun τ ↦ by
    have h := weightLaplacian_eq_neg_maassRaising_maassLowering k₁ hf₁.isC2 τ
    rw [congrFun hΔ τ, Pi.zero_apply] at h
    simp only [Rat.cast_intCast, Pi.zero_apply]; linear_combination h
  simpa using maassLowering_realAnalyticRankinCohen_both k₁ k₂ r hf₁ hL₁ hf₂

end PaperLib.NumberTheory.ModularForms.RealAnalyticBracket

end
