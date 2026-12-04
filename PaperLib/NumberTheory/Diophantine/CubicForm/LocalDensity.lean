/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.CubicForm.Hessian
public import PaperLib.NumberTheory.Diophantine.CubicForm.PadicZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Cubic Gauss Sums, Local Densities, and Euler Products

For an integral polynomial `C : MvPolynomial σ ℤ` over a finite index type `σ`, this module
develops complete exponential sums `PaperLib.CubicForm.gaussSum`, normalized modulus sums
`PaperLib.CubicForm.singularSeriesTerm`, absolute majorant
`PaperLib.CubicForm.singularSeriesAbsTerm`,
congruence counts `PaperLib.CubicForm.congruenceZeroCount`, `p`-adic local densities
`PaperLib.CubicForm.localDensity`, and the singular series `PaperLib.CubicForm.singularSeries`.

## Main definitions

- `PaperLib.CubicForm.gaussSum`, `PaperLib.CubicForm.congruenceZeroCount`: complete exponential
  sums `S(q, a)` and congruence zero counts `N(q)` modulo `q`.
- `PaperLib.CubicForm.singularSeriesTerm`, `PaperLib.CubicForm.singularSeriesTermReal`,
  `PaperLib.CubicForm.singularSeriesAbsTerm`: normalized modulus sums `A(q)`, real part, and
  absolute majorant `B(q)`.
- `PaperLib.CubicForm.localDensity`, `PaperLib.CubicForm.localDensityReal`,
  `PaperLib.CubicForm.singularSeries`, `PaperLib.CubicForm.singularSeriesReal`: `p`-adic local
  densities `χ_p`, singular series `𝔖(C)`, and their real parts.

## Main results

- `PaperLib.CubicForm.star_gaussSum_eq_self`, `PaperLib.CubicForm.im_localDensity_eq_zero`,
  `PaperLib.CubicForm.im_singularSeries_eq_zero`: reality for homogeneous cubic forms.
- `PaperLib.CubicForm.congruenceZeroCount_mul_eq_sum_gaussSum`,
  `PaperLib.CubicForm.congruenceZeroCount_div_eq_sum_divisors`: character orthogonality and
  divisor identity `N(q) / q ^ (card σ - 1) = ∑ d ∈ q.divisors, A(d)`.
- `PaperLib.CubicForm.exists_congruenceZeroCount_prime_pow_ge_of_nonsingular_zero`,
  `PaperLib.CubicForm.localDensityReal_pos_of_nonsingular_zero`,
  `PaperLib.CubicForm.localDensityReal_eq_zero_of_anisotropic`: Hensel positivity from a
  non-singular `ℚ_[p]`-zero and anisotropic vanishing in `≥ 4` variables.
- `PaperLib.CubicForm.localDensityReal_pos_of_ten_vars`,
  `PaperLib.CubicForm.singularSeriesReal_pos_of_ten_vars`: unconditional `≥ 10`-variable local and
  global positivity when the cubic Hessian determinant is nonzero.
- `PaperLib.CubicForm.gaussSum_mul_coprime`,
  `PaperLib.CubicForm.summable_singularSeriesAbsTerm_iff`,
  `PaperLib.CubicForm.hasProd_localDensity_singularSeries`,
  `PaperLib.CubicForm.singularSeriesReal_pos_iff`: twisted multiplicativity, prime-power
  absolute convergence criterion, Euler product, and `0 < 𝔖(C) ↔ ∀ p, p.Prime → 0 < χ_p`.
- `PaperLib.CubicForm.normFormF8_mod_two_evaluations`,
  `PaperLib.CubicForm.congruenceZeroCount_normFormF8_two_pow_three_mul`,
  `PaperLib.CubicForm.localDensityReal_lewisCounterexample9_two_eq_zero`,
  `PaperLib.CubicForm.exists_ten_var_cubicForm_nonsingular_padic_zero_all_primes`: concrete
  witnesses.

## References

- B. J. Birch, *Forms in many variables*, Proceedings of the Royal Society of London A
  Mathematical and Physical Sciences, 1962. DOI `10.1098/rspa.1962.0007`.
- H. Davenport, *Cubic forms in sixteen variables*, Proceedings of the Royal Society of London A
  Mathematical and Physical Sciences, 1963. DOI `10.1098/rspa.1963.0054`.
- H. Davenport and T. D. Browning, *Analytic Methods for Diophantine Equations and Diophantine
  Inequalities*, Cambridge University Press, 2005. DOI `10.1017/cbo9780511542893`.
- R. C. Vaughan, *The Hardy-Littlewood Method*, Cambridge University Press, 1997.
  DOI `10.1017/cbo9780511470929`.
-/

public section

namespace PaperLib.CubicForm

/-! ### Private Algebraic, Padic, and Exponential Helpers -/

section PrivateHelpers

private lemma eval_smul_vec_of_isHomogeneous {R σ : Type*} [CommSemiring R] {d : ℕ}
    {C : MvPolynomial σ R} (hC : C.IsHomogeneous d) (c : R) (v : σ → R) :
    MvPolynomial.eval (c • v) C = c ^ d * MvPolynomial.eval v C := by
  induction hC using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [map_add, hP, hQ, mul_add]
  | monomial m r hm =>
    have hmd : m.degree = d := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hm
    simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [Finsupp.prod_mul, ← mul_assoc, mul_comm r, mul_assoc]
    congr 1; rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hmd]

private lemma eval₂_smul_vec_of_isHomogeneous {R σ : Type*} [CommRing R] {d : ℕ}
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous d) (c : R) (v : σ → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) (c • v) C =
      c ^ d * MvPolynomial.eval₂ (Int.castRingHom R) v C := by
  rw [← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
  exact eval_smul_vec_of_isHomogeneous (hC.map (Int.castRingHom R)) c v

private lemma isHomogeneous_pderiv_of_isHomogeneous {R σ : Type*} [CommSemiring R] {d : ℕ}
    {C : MvPolynomial σ R} (hC : C.IsHomogeneous (d + 1)) (i : σ) :
    (MvPolynomial.pderiv i C).IsHomogeneous d := by
  intro m hm; rw [MvPolynomial.coeff_pderiv] at hm
  have hdeg : (m + Finsupp.single i 1).degree = d + 1 := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hC (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.degree_single] at hdeg
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]; omega

private lemma map_eval₂_intCast {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (C : MvPolynomial σ ℤ) (x : σ → R) :
    f (MvPolynomial.eval₂ (Int.castRingHom R) x C) =
      MvPolynomial.eval₂ (Int.castRingHom S) (fun i ↦ f (x i)) C := by
  rw [MvPolynomial.hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

private lemma eval₂_zmod_eq_intCast_eval {σ : Type*} (C : MvPolynomial σ ℤ)
    {q : ℕ} [NeZero q] (x : σ → ZMod q) :
    MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C =
      ((MvPolynomial.eval (fun i ↦ ((x i).val : ℤ)) C : ℤ) : ZMod q) := by
  change _ = Int.castRingHom (ZMod q) (MvPolynomial.eval₂ (Int.castRingHom ℤ) _ C)
  rw [map_eval₂_intCast]; congr 1; ext i; simp

private lemma det_cubicHessian_map_rat_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {C : MvPolynomial σ ℤ} {x₀ : σ → ℤ} (hdet : (PaperLib.MvPolynomial.cubicHessian C x₀).det ≠ 0) :
    (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ))
      ((Int.castRingHom ℚ) ∘ x₀)).det ≠ 0 := by
  rw [PaperLib.MvPolynomial.cubicHessian_map]
  change ((Int.castRingHom ℚ).mapMatrix (PaperLib.MvPolynomial.cubicHessian C x₀)).det ≠ 0
  rw [← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet

private lemma sum_stdAddChar_mul {q : ℕ} [NeZero q] (u : ZMod q) :
    ∑ b : ZMod q, ZMod.stdAddChar (b * u) = if u = 0 then (q : ℂ) else 0 := by
  classical
  let ψ : AddChar (ZMod q) ℂ :=
    ⟨fun b ↦ ZMod.stdAddChar (b * u), by simp, fun b₁ b₂ ↦ by rw [add_mul, AddChar.map_add_eq_mul]⟩
  have hiff : ψ = 0 ↔ u = 0 :=
    ⟨fun hψ ↦ ZMod.injective_stdAddChar (N := q) (by
      have h1 : ψ 1 = 1 := by rw [hψ]; rfl
      simpa [ψ] using h1.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))).symm),
     fun hu ↦ by ext b; simp [ψ, hu]⟩
  simpa [ψ, hiff, ZMod.card q] using AddChar.sum_eq_ite ψ

private lemma exists_unit_padicInt_smul {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    {v : σ → ℚ_[p]} (hv : v ≠ 0) :
    ∃ (c : ℚ_[p]) (w : σ → ℤ_[p]), c ≠ 0 ∧ (∃ i : σ, ‖w i‖ = 1) ∧
      v = c • fun j ↦ (w j : ℚ_[p]) := by
  let _ := Fintype.ofFinite σ
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) ⟨i₁, Finset.mem_univ _⟩
  have hvi₀ : v i₀ ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hi₁).trans_le (hi₀ _ (Finset.mem_univ _)))
  let w : σ → ℤ_[p] := fun j ↦ Padic.lift (v j / v i₀) <| by
    rw [norm_div]; exact div_le_one_of_le₀ (hi₀ j (Finset.mem_univ _)) (norm_nonneg _)
  exact ⟨v i₀, w, hvi₀, ⟨i₀, by rw [PadicInt.norm_lift, div_self hvi₀, norm_one]⟩,
    funext fun j ↦ by simp [w, mul_div_cancel₀ _ hvi₀]⟩

private lemma derivative_aeval_update_X {R σ : Type*} [CommRing R] [DecidableEq σ]
    (y₀ : σ → R) (i : σ) (F : MvPolynomial σ R) :
    (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X) F).derivative
      = MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X)
          (MvPolynomial.pderiv i F) := by
  let g : σ → Polynomial R := Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X
  change (MvPolynomial.aeval g F).derivative = MvPolynomial.aeval g (MvPolynomial.pderiv i F)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, MvPolynomial.pderiv_mul, map_add, map_mul,
      MvPolynomial.aeval_X]
    congr 2; by_cases hji : j = i <;> simp [g, hji]

private lemma aeval_aeval_update_X {R σ : Type*} [CommRing R] [DecidableEq σ]
    (y₀ : σ → R) (i : σ) (z : R) (F : MvPolynomial σ R) :
    Polynomial.aeval z
      (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X) F) =
      MvPolynomial.eval (Function.update y₀ i z) F := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  change ((Polynomial.aeval z).comp
    (MvPolynomial.aeval (Function.update (fun j ↦ Polynomial.C (y₀ j)) i Polynomial.X))) F =
    MvPolynomial.aeval (Function.update y₀ i z) F
  congr 1; apply MvPolynomial.algHom_ext; intro j; by_cases hji : j = i <;> simp [hji]

private lemma primePow_succ_injective :
    Function.Injective (fun pk : Nat.Primes × ℕ ↦ (pk.1 : ℕ) ^ (pk.2 + 1)) := by
  rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h; dsimp at h
  have hp : p₁ = p₂ := Subtype.ext <| (Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp
    (p₁.2.dvd_of_dvd_pow (h ▸ dvd_pow_self (p₁ : ℕ) (Nat.succ_ne_zero k₁)))
  subst hp; exact Prod.ext rfl (Nat.succ.inj (Nat.pow_right_injective p₁.2.two_le h))

private lemma sum_coprime_range_eq_units {α : Type*} [AddCommMonoid α]
    {q : ℕ} [NeZero q] (f : ℕ → α) :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), f a =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q).val := by
  symm; trans ∑ x : { x : ZMod q // Nat.Coprime x.val q }, f x.1.val
  · exact Fintype.sum_equiv ZMod.unitsEquivCoprime _ _ fun _ ↦ rfl
  · refine Finset.sum_bij (fun x _ ↦ x.1.val)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x.1), x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (ZMod.val_injective q h)) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    rcases Finset.mem_filter.mp ha with ⟨har, hacop⟩
    have hval : ((a : ZMod q)).val = a := ZMod.val_natCast_of_lt (Finset.mem_range.mp har)
    exact ⟨⟨(a : ZMod q), by rwa [hval]⟩, Finset.mem_univ _, hval⟩

private lemma sum_coprime_range_eq_Icc {α : Type*} [AddCommMonoid α]
    {q : ℕ} [NeZero q] (f : ℕ → α) (hper : f 0 = f q) :
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), f a =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), f a := by
  by_cases hq1 : q = 1
  · subst hq1; simp [hper]
  · refine Finset.sum_congr (Finset.ext fun a ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨hlt, hc⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h ↦
      hq1 ((Nat.coprime_zero_left q).mp (h ▸ hc)), hlt.le⟩, hc⟩,
      fun ⟨⟨_, hle⟩, hc⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ hq1 ((Nat.coprime_self q).mp (h ▸ hc)), hc⟩⟩

end PrivateHelpers

/-! ### Complete Cubic Gauss Sums, Normalized Sums, Congruence Counts, and Series -/

section Definitions

variable {σ : Type*}

/-- Complete exponential sum `S(q, a) = ∑ x : σ → ZMod q, e(a * C(x) / q)` for `q ≥ 1`
(totalized to `0` at `q = 0`). -/
noncomputable def gaussSum (C : MvPolynomial σ ℤ) (q : ℕ) (a : ℤ) : ℂ :=
  if hq : q = 0 then 0
  else have : NeZero q := ⟨hq⟩; ∑' x : σ → ZMod q,
    ZMod.stdAddChar ((a : ZMod q) * MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C)

/-- Definitional expansion of `PaperLib.CubicForm.gaussSum`. -/
theorem gaussSum_def (C : MvPolynomial σ ℤ) (q : ℕ) (a : ℤ) :
    gaussSum C q a = if hq : q = 0 then 0 else have : NeZero q := ⟨hq⟩; ∑' x : σ → ZMod q,
      ZMod.stdAddChar ((a : ZMod q) * MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C) := by rfl

@[simp, grind =]
theorem gaussSum_zero_mod (C : MvPolynomial σ ℤ) (a : ℤ) : gaussSum C 0 a = 0 := by
  rw [gaussSum_def]; simp

/-- Finite-sum form of `PaperLib.CubicForm.gaussSum` for nonzero modulus `q`. -/
theorem gaussSum_eq_sum [Fintype σ] [DecidableEq σ] (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q]
    (a : ℤ) : gaussSum C q a = ∑ x : σ → ZMod q,
      ZMod.stdAddChar ((a : ZMod q) * MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C) := by
  rw [gaussSum_def]; simp only [NeZero.ne q, ↓reduceDIte, tsum_fintype]

@[simp, grind =]
theorem gaussSum_one (C : MvPolynomial σ ℤ) (a : ℤ) : gaussSum C 1 a = 1 := by
  rw [gaussSum_def]; simp only [one_ne_zero, ↓reduceDIte]
  rw [tsum_eq_single (0 : σ → ZMod 1) (fun x hx ↦ absurd (Subsingleton.elim x 0) hx),
    show (a : ZMod 1) * MvPolynomial.eval₂ (Int.castRingHom (ZMod 1)) 0 C = 0 from
      Subsingleton.elim _ _, AddChar.map_zero_eq_one]

/-- At `a = 0`, `gaussSum C q 0 = q ^ card σ` for every nonzero modulus `q`. -/
theorem gaussSum_zero_coeff [Fintype σ] (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    gaussSum C q 0 = (q : ℂ) ^ Fintype.card σ := by
  classical rw [gaussSum_eq_sum]; simp [ZMod.card q]

/-- Explicit complex exponential formula for `PaperLib.CubicForm.gaussSum` using `ZMod q` values. -/
theorem gaussSum_eq_sum_exp [Fintype σ] [DecidableEq σ] (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q]
    (a : ℤ) : gaussSum C q a = ∑ x : σ → ZMod q, Complex.exp (2 * Real.pi * Complex.I *
      ((a : ℂ) * ((MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C).val : ℂ) / (q : ℂ))) := by
  rw [gaussSum_eq_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  set v : ZMod q := MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C
  rw [show (a : ZMod q) * v = ((a * (v.val : ℤ) : ℤ) : ZMod q) by simp, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- Explicit complex exponential formula for `PaperLib.CubicForm.gaussSum` via integer
evaluations. -/
theorem gaussSum_eq_sum_int_exp [Fintype σ] [DecidableEq σ] (C : MvPolynomial σ ℤ)
    {q : ℕ} [NeZero q] (a : ℤ) : gaussSum C q a = ∑ x : σ → ZMod q, Complex.exp (2 * Real.pi *
      Complex.I * (((a * MvPolynomial.eval (fun i ↦ ((x i).val : ℤ)) C : ℤ) : ℂ) / (q : ℂ))) := by
  rw [gaussSum_eq_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eval₂_zmod_eq_intCast_eval, ← Int.cast_mul, ZMod.stdAddChar_coe]; congr 1; ring

/-- `PaperLib.CubicForm.gaussSum C q a` depends only on the residue class of `a` in `ZMod q`. -/
theorem gaussSum_eq_of_zmod_eq (C : MvPolynomial σ ℤ) {q : ℕ} {a₁ a₂ : ℤ}
    (h : (a₁ : ZMod q) = (a₂ : ZMod q)) : gaussSum C q a₁ = gaussSum C q a₂ := by
  rw [gaussSum_def, gaussSum_def]; split_ifs <;> simp only [h]

/-- Periodicity of `PaperLib.CubicForm.gaussSum` modulo `q`. -/
theorem gaussSum_eq_of_modEq (C : MvPolynomial σ ℤ) {q : ℕ} {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (q : ℤ)]) : gaussSum C q a₁ = gaussSum C q a₂ :=
  gaussSum_eq_of_zmod_eq C ((ZMod.intCast_eq_intCast_iff a₁ a₂ q).mpr h)

@[simp]
theorem gaussSum_add_mod (C : MvPolynomial σ ℤ) (q : ℕ) (a : ℤ) :
    gaussSum C q (a + q) = gaussSum C q a := gaussSum_eq_of_zmod_eq C (by simp)

/-- Trivial triangle-inequality upper bound `‖gaussSum C q a‖ ≤ q ^ card σ`. -/
theorem norm_gaussSum_le [Fintype σ] (C : MvPolynomial σ ℤ) (q : ℕ) (a : ℤ) :
    ‖gaussSum C q a‖ ≤ (q : ℝ) ^ Fintype.card σ := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have : NeZero q := ⟨hq⟩; classical
    rw [gaussSum_eq_sum]; refine (norm_sum_le _ _).trans ?_
    simp [ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card q]

/-- Number of solutions `x : σ → ZMod q` to `C(x) = 0` in `ZMod q` (totalized to `0` at `q = 0`). -/
noncomputable def congruenceZeroCount (C : MvPolynomial σ ℤ) (q : ℕ) : ℕ :=
  if q = 0 then 0
  else Nat.card { x : σ → ZMod q // MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C = 0 }

/-- Definitional formula for `PaperLib.CubicForm.congruenceZeroCount`. -/
theorem congruenceZeroCount_def (C : MvPolynomial σ ℤ) (q : ℕ) :
    congruenceZeroCount C q = if q = 0 then 0 else
      Nat.card { x : σ → ZMod q // MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C = 0 } := by rfl

@[simp, grind =]
theorem congruenceZeroCount_zero (C : MvPolynomial σ ℤ) : congruenceZeroCount C 0 = 0 := by
  rw [congruenceZeroCount_def]; simp

/-- `Nat.card` form of `PaperLib.CubicForm.congruenceZeroCount` for nonzero modulus `q`. -/
theorem congruenceZeroCount_eq_natCard (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    congruenceZeroCount C q =
      Nat.card { x : σ → ZMod q // MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C = 0 } := by
  rw [congruenceZeroCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne q)]

/-- `Finset.filter` cardinality form of `PaperLib.CubicForm.congruenceZeroCount`. -/
theorem congruenceZeroCount_eq_card_filter [Fintype σ] [DecidableEq σ] (C : MvPolynomial σ ℤ)
    {q : ℕ} [NeZero q] : congruenceZeroCount C q = (Finset.univ.filter fun x : σ → ZMod q ↦
      MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C = 0).card := by
  rw [congruenceZeroCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

@[simp, grind =]
theorem congruenceZeroCount_one (C : MvPolynomial σ ℤ) : congruenceZeroCount C 1 = 1 := by
  rw [congruenceZeroCount_eq_natCard]
  have : Unique { x : σ → ZMod 1 // MvPolynomial.eval₂ (Int.castRingHom (ZMod 1)) x C = 0 } :=
    ⟨⟨⟨0, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

section FintypeSeries

variable [Fintype σ]

/-- Normalized modulus sum `A(q) = q ^ (-card σ) * ∑_{(a, q) = 1} S(q, a)` for `q ≥ 1`
(totalized to `0` at `q = 0`). -/
noncomputable def singularSeriesTerm (C : MvPolynomial σ ℤ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else ((q : ℂ) ^ Fintype.card σ)⁻¹ *
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), gaussSum C q (a : ℤ)

/-- Definitional formula for `PaperLib.CubicForm.singularSeriesTerm`. -/
theorem singularSeriesTerm_def (C : MvPolynomial σ ℤ) (q : ℕ) :
    singularSeriesTerm C q = if q = 0 then 0 else ((q : ℂ) ^ Fintype.card σ)⁻¹ *
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), gaussSum C q (a : ℤ) := by rfl

@[simp, grind =]
theorem singularSeriesTerm_zero (C : MvPolynomial σ ℤ) : singularSeriesTerm C 0 = 0 := by
  rw [singularSeriesTerm_def]; simp

@[simp, grind =]
theorem singularSeriesTerm_one (C : MvPolynomial σ ℤ) : singularSeriesTerm C 1 = 1 := by
  rw [singularSeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
    show (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} by decide, Finset.sum_singleton]
  simp

/-- Expression of `PaperLib.CubicForm.singularSeriesTerm` as a sum over `(ZMod q)ˣ`. -/
theorem singularSeriesTerm_eq_sum_units (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    singularSeriesTerm C q =
      ((q : ℂ) ^ Fintype.card σ)⁻¹ * ∑ u : (ZMod q)ˣ, gaussSum C q ((u : ZMod q).val : ℤ) := by
  rw [singularSeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne q),
    sum_coprime_range_eq_units (fun a ↦ gaussSum C q (a : ℤ))]

/-- Expression of `PaperLib.CubicForm.singularSeriesTerm` using `{1, ..., q}` coprime to `q`. -/
theorem singularSeriesTerm_eq_sum_Icc (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    singularSeriesTerm C q = ((q : ℂ) ^ Fintype.card σ)⁻¹ *
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), gaussSum C q (a : ℤ) := by
  rw [singularSeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne q)]
  congr 1; exact sum_coprime_range_eq_Icc (fun a ↦ gaussSum C q (a : ℤ))
    (by simpa using (gaussSum_add_mod C q 0).symm)

/-- Real part of the normalized modulus sum `A(q)`. -/
noncomputable def singularSeriesTermReal (C : MvPolynomial σ ℤ) (q : ℕ) : ℝ :=
  (singularSeriesTerm C q).re

/-- Definitional formula for `PaperLib.CubicForm.singularSeriesTermReal`. -/
theorem singularSeriesTermReal_def (C : MvPolynomial σ ℤ) (q : ℕ) :
    singularSeriesTermReal C q = (singularSeriesTerm C q).re := by rfl

@[simp, grind =]
theorem singularSeriesTermReal_zero (C : MvPolynomial σ ℤ) : singularSeriesTermReal C 0 = 0 := by
  rw [singularSeriesTermReal_def, singularSeriesTerm_zero, Complex.zero_re]

@[simp, grind =]
theorem singularSeriesTermReal_one (C : MvPolynomial σ ℤ) : singularSeriesTermReal C 1 = 1 := by
  rw [singularSeriesTermReal_def, singularSeriesTerm_one, Complex.one_re]

/-- Normalized absolute double-sum term
`B(q) = q ^ (-card σ) * ∑_{(a, q) = 1} ‖S(q, a)‖` for `q ≥ 1` (totalized to `0` at `q = 0`). -/
noncomputable def singularSeriesAbsTerm (C : MvPolynomial σ ℤ) (q : ℕ) : ℝ :=
  if q = 0 then 0 else ((q : ℝ) ^ Fintype.card σ)⁻¹ *
    ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), ‖gaussSum C q (a : ℤ)‖

/-- Definitional formula for `PaperLib.CubicForm.singularSeriesAbsTerm`. -/
theorem singularSeriesAbsTerm_def (C : MvPolynomial σ ℤ) (q : ℕ) :
    singularSeriesAbsTerm C q = if q = 0 then 0 else ((q : ℝ) ^ Fintype.card σ)⁻¹ *
      ∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), ‖gaussSum C q (a : ℤ)‖ := by rfl

@[simp, grind =]
theorem singularSeriesAbsTerm_zero (C : MvPolynomial σ ℤ) : singularSeriesAbsTerm C 0 = 0 := by
  rw [singularSeriesAbsTerm_def]; simp

@[simp, grind =]
theorem singularSeriesAbsTerm_one (C : MvPolynomial σ ℤ) : singularSeriesAbsTerm C 1 = 1 := by
  rw [singularSeriesAbsTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
    show (Finset.range 1).filter (fun a ↦ Nat.Coprime a 1) = {0} by decide, Finset.sum_singleton]
  simp

/-- Nonnegativity of `PaperLib.CubicForm.singularSeriesAbsTerm`. -/
theorem singularSeriesAbsTerm_nonneg (C : MvPolynomial σ ℤ) (q : ℕ) :
    0 ≤ singularSeriesAbsTerm C q := by
  rw [singularSeriesAbsTerm_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Expression of `PaperLib.CubicForm.singularSeriesAbsTerm` as a sum over `(ZMod q)ˣ`. -/
theorem singularSeriesAbsTerm_eq_sum_units (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    singularSeriesAbsTerm C q =
      ((q : ℝ) ^ Fintype.card σ)⁻¹ * ∑ u : (ZMod q)ˣ, ‖gaussSum C q ((u : ZMod q).val : ℤ)‖ := by
  rw [singularSeriesAbsTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne q),
    sum_coprime_range_eq_units (fun a ↦ ‖gaussSum C q (a : ℤ)‖)]

/-- Expression of `PaperLib.CubicForm.singularSeriesAbsTerm` using `{1, ..., q}` coprime to `q`. -/
theorem singularSeriesAbsTerm_eq_sum_Icc (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    singularSeriesAbsTerm C q = ((q : ℝ) ^ Fintype.card σ)⁻¹ *
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q), ‖gaussSum C q (a : ℤ)‖ := by
  rw [singularSeriesAbsTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (NeZero.ne q)]
  congr 1; exact sum_coprime_range_eq_Icc (fun a ↦ ‖gaussSum C q (a : ℤ)‖)
    (by simpa using congrArg norm (gaussSum_add_mod C q 0).symm)

/-- Triangle-inequality bound `‖A(q)‖ ≤ B(q)`. -/
theorem norm_singularSeriesTerm_le_singularSeriesAbsTerm (C : MvPolynomial σ ℤ) (q : ℕ) :
    ‖singularSeriesTerm C q‖ ≤ singularSeriesAbsTerm C q := by
  rw [singularSeriesTerm_def, singularSeriesAbsTerm_def]; split_ifs
  · simp
  · rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _))

/-- Absolute convergence of the double sum implies `Summable (fun q ↦ ‖singularSeriesTerm C q‖)`. -/
theorem summable_norm_singularSeriesTerm_of_summable_abs {C : MvPolynomial σ ℤ}
    (h : Summable (singularSeriesAbsTerm C)) :
    Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_singularSeriesTerm_le_singularSeriesAbsTerm C) h

/-- The `p`-adic local density `χ_p = ∑' m : ℕ, A(p ^ m)`. -/
noncomputable def localDensity (C : MvPolynomial σ ℤ) (p : ℕ) : ℂ :=
  ∑' m : ℕ, singularSeriesTerm C (p ^ m)

/-- Definitional expansion of `PaperLib.CubicForm.localDensity`. -/
theorem localDensity_def (C : MvPolynomial σ ℤ) (p : ℕ) :
    localDensity C p = ∑' m : ℕ, singularSeriesTerm C (p ^ m) := by rfl

/-- Real part of the `p`-adic local density `χ_p`. -/
noncomputable def localDensityReal (C : MvPolynomial σ ℤ) (p : ℕ) : ℝ := (localDensity C p).re

/-- Definitional expansion of `PaperLib.CubicForm.localDensityReal`. -/
theorem localDensityReal_def (C : MvPolynomial σ ℤ) (p : ℕ) :
    localDensityReal C p = (localDensity C p).re := by rfl

/-- The singular series `𝔖(C) = ∑' q : ℕ, A(q)` (note `A(0) = 0`). -/
noncomputable def singularSeries (C : MvPolynomial σ ℤ) : ℂ := ∑' q : ℕ, singularSeriesTerm C q

/-- Definitional expansion of `PaperLib.CubicForm.singularSeries`. -/
theorem singularSeries_def (C : MvPolynomial σ ℤ) :
    singularSeries C = ∑' q : ℕ, singularSeriesTerm C q := by rfl

/-- Real part of the singular series `𝔖(C)`. -/
noncomputable def singularSeriesReal (C : MvPolynomial σ ℤ) : ℝ := (singularSeries C).re

/-- Definitional expansion of `PaperLib.CubicForm.singularSeriesReal`. -/
theorem singularSeriesReal_def (C : MvPolynomial σ ℤ) :
    singularSeriesReal C = (singularSeries C).re := by rfl

end FintypeSeries

end Definitions

/-! ### Reality of Cubic Gauss Sums and Series -/

section Reality

/-- For a homogeneous cubic form `C`, the complete Gauss sum `S(q, a)` is self-conjugate. -/
theorem star_gaussSum_eq_self {σ : Type*} [Finite σ] {C : MvPolynomial σ ℤ}
    (hC : C.IsHomogeneous 3) (q : ℕ) (a : ℤ) : star (gaussSum C q a) = gaussSum C q a := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have : NeZero q := ⟨hq⟩; let _ := Fintype.ofFinite σ; classical
    rw [gaussSum_eq_sum, star_sum]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
      (Fintype.sum_equiv (Equiv.neg (σ → ZMod q)) _ _ fun _ ↦ rfl)
    simp only [Equiv.neg_apply, ZMod.stdAddChar_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, show (-x : σ → ZMod q) = (-1 : ZMod q) • x by ext i; simp,
      eval₂_smul_vec_of_isHomogeneous hC]; congr 2; ring

/-- For a homogeneous cubic form `C`, `gaussSum C q a` is real. -/
theorem im_gaussSum_eq_zero {σ : Type*} [Finite σ] {C : MvPolynomial σ ℤ}
    (hC : C.IsHomogeneous 3) (q : ℕ) (a : ℤ) : (gaussSum C q a).im = 0 := by
  have h := congrArg Complex.im (star_gaussSum_eq_self hC q a)
  rw [RCLike.star_def, Complex.conj_im] at h; linarith

variable {σ : Type*} [Fintype σ]

/-- For a homogeneous cubic form `C`, `singularSeriesTerm C q` is real. -/
theorem im_singularSeriesTerm_eq_zero {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (q : ℕ) :
    (singularSeriesTerm C q).im = 0 := by
  rw [singularSeriesTerm_def]; split_ifs
  · simp
  · rw [Complex.mul_im, show (((q : ℂ) ^ Fintype.card σ)⁻¹) =
        ((((q : ℝ) ^ Fintype.card σ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im, Complex.im_sum,
      Finset.sum_eq_zero fun (a : ℕ) _ ↦ im_gaussSum_eq_zero hC q (a : ℤ)]; ring

/-- Coercing `singularSeriesTermReal C q` to `ℂ` recovers `singularSeriesTerm C q`. -/
theorem ofReal_singularSeriesTermReal {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (q : ℕ) :
    (singularSeriesTermReal C q : ℂ) = singularSeriesTerm C q :=
  Complex.ext (by simp [singularSeriesTermReal_def]) (by simp [im_singularSeriesTerm_eq_zero hC q])

/-- For a homogeneous cubic form `C`, `|singularSeriesTermReal C q| = ‖singularSeriesTerm C q‖`. -/
theorem abs_singularSeriesTermReal_eq_norm {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    (q : ℕ) : |singularSeriesTermReal C q| = ‖singularSeriesTerm C q‖ := by
  rw [← ofReal_singularSeriesTermReal hC q, Complex.norm_real, Real.norm_eq_abs]

private lemma localDensity_eq_ofReal_tsum {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (p : ℕ) :
    localDensity C p = ((∑' m : ℕ, singularSeriesTermReal C (p ^ m) : ℝ) : ℂ) := by
  rw [localDensity_def, Complex.ofReal_tsum]
  exact tsum_congr fun m ↦ (ofReal_singularSeriesTermReal hC (p ^ m)).symm

/-- For a homogeneous cubic form `C`, `localDensity C p` is real. -/
theorem im_localDensity_eq_zero {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (p : ℕ) :
    (localDensity C p).im = 0 := by rw [localDensity_eq_ofReal_tsum hC p, Complex.ofReal_im]

/-- Coercing `localDensityReal C p` to `ℂ` recovers `localDensity C p`. -/
theorem ofReal_localDensityReal {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (p : ℕ) :
    (localDensityReal C p : ℂ) = localDensity C p :=
  Complex.ext (by simp [localDensityReal_def]) (by simp [im_localDensity_eq_zero hC p])

/-- For `C.IsHomogeneous 3`, `localDensityReal C p = ∑' m, singularSeriesTermReal C (p ^ m)`. -/
theorem localDensityReal_eq_tsum {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) (p : ℕ) :
    localDensityReal C p = ∑' m : ℕ, singularSeriesTermReal C (p ^ m) := by
  rw [localDensityReal_def, localDensity_eq_ofReal_tsum hC p, Complex.ofReal_re]

private lemma singularSeries_eq_ofReal_tsum {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) :
    singularSeries C = ((∑' q : ℕ, singularSeriesTermReal C q : ℝ) : ℂ) := by
  rw [singularSeries_def, Complex.ofReal_tsum]
  exact tsum_congr fun q ↦ (ofReal_singularSeriesTermReal hC q).symm

/-- For a homogeneous cubic form `C`, `singularSeries C` is real. -/
theorem im_singularSeries_eq_zero {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) :
    (singularSeries C).im = 0 := by rw [singularSeries_eq_ofReal_tsum hC, Complex.ofReal_im]

/-- Coercing `singularSeriesReal C` to `ℂ` recovers `singularSeries C`. -/
theorem ofReal_singularSeriesReal {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) :
    (singularSeriesReal C : ℂ) = singularSeries C :=
  Complex.ext (by simp [singularSeriesReal_def]) (by simp [im_singularSeries_eq_zero hC])

/-- For `C.IsHomogeneous 3`, `singularSeriesReal C = ∑' q, singularSeriesTermReal C q`. -/
theorem singularSeriesReal_eq_tsum {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) :
    singularSeriesReal C = ∑' q : ℕ, singularSeriesTermReal C q := by
  rw [singularSeriesReal_def, singularSeries_eq_ofReal_tsum hC, Complex.ofReal_re]

end Reality

/-! ### Character Orthogonality and Congruence-Count Divisor Identity -/

section Orthogonality

/-- Additive character orthogonality identity `N(q) * q = ∑ b : ZMod q, S(q, b)`. -/
theorem congruenceZeroCount_mul_eq_sum_gaussSum {σ : Type*} [Finite σ] (C : MvPolynomial σ ℤ)
    {q : ℕ} [NeZero q] :
    (congruenceZeroCount C q : ℂ) * (q : ℂ) = ∑ b : ZMod q, gaussSum C q (b.val : ℤ) := by
  let _ := Fintype.ofFinite σ
  classical
  rw [congruenceZeroCount_eq_card_filter, show ∑ b : ZMod q, gaussSum C q (b.val : ℤ) =
    ∑ x : σ → ZMod q, ∑ b : ZMod q,
      ZMod.stdAddChar (b * MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C) by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by rw [gaussSum_eq_sum]; simp]
  simp only [sum_stdAddChar_mul, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]

variable {σ : Type*} [Fintype σ]

/-- Reduction of a Gauss sum modulo `q` along a divisor `d ∣ q`:
`S(q, (q / d) * a) = (q / d) ^ card σ * S(d, a)`. -/
theorem gaussSum_mul_div_eq (C : MvPolynomial σ ℤ) {q d : ℕ} [NeZero q] (hd : d ∣ q) (a : ℤ) :
    gaussSum C q (((q / d : ℕ) : ℤ) * a) =
      (((q / d : ℕ) : ℂ) ^ Fintype.card σ) * gaussSum C d a := by
  classical
  have hd_ne : d ≠ 0 := fun h0 ↦ NeZero.ne q (zero_dvd_iff.mp (h0 ▸ hd))
  have : NeZero d := ⟨hd_ne⟩
  have hqd_mul : d * (q / d) = q := Nat.mul_div_cancel' hd
  have hqd_ne : q / d ≠ 0 := fun h0 ↦ NeZero.ne q (by rw [← hqd_mul, h0, mul_zero])
  let π : (σ → ZMod q) → (σ → ZMod d) := fun x i ↦ ZMod.castHom hd (ZMod d) (x i)
  have hterm : ∀ x : σ → ZMod q,
      ZMod.stdAddChar (((((q / d : ℕ) : ℤ) * a : ℤ) : ZMod q) *
        MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C) =
      ZMod.stdAddChar ((a : ZMod d) * MvPolynomial.eval₂ (Int.castRingHom (ZMod d)) (π x) C) := by
    intro x; set u : ℤ := MvPolynomial.eval (fun i ↦ ((x i).val : ℤ)) C
    have hu_q : MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) x C = (u : ZMod q) :=
      eval₂_zmod_eq_intCast_eval C x
    have hu_d : MvPolynomial.eval₂ (Int.castRingHom (ZMod d)) (π x) C = (u : ZMod d) := by
      rw [← map_eval₂_intCast (ZMod.castHom hd (ZMod d)), hu_q, map_intCast]
    rw [hu_q, hu_d, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1; rw [show (q : ℂ) = (d : ℂ) * ((q / d : ℕ) : ℂ) by exact_mod_cast hqd_mul.symm]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hqd_ne, Nat.cast_ne_zero.mpr hd_ne]
  have hfiber : ∀ y : σ → ZMod d,
      (Finset.univ.filter fun x : σ → ZMod q ↦ π x = y).card = (q / d) ^ Fintype.card σ :=
        fun y ↦ by
    rw [← Fintype.card_fin (q / d), ← Fintype.card_fun, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ i ↦ ⟨(x i).val / d, Nat.div_lt_of_lt_mul
      (hqd_mul.symm ▸ ZMod.val_lt (x i))⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hdiv; ext i; apply ZMod.val_injective q
      have hc : ∀ x, π x = y → (((x i).val : ℕ) : ZMod d) = y i := fun x hπ ↦ by
        rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]; exact congrFun hπ i
      have hmod : (x₁ i).val % d = (x₂ i).val % d := (ZMod.natCast_eq_natCast_iff' _ _ d).mp
        ((hc x₁ (Finset.mem_filter.mp hx₁).2).trans (hc x₂ (Finset.mem_filter.mp hx₂).2).symm)
      rw [← Nat.div_add_mod (x₁ i).val d, ← Nat.div_add_mod (x₂ i).val d,
        show (x₁ i).val / d = (x₂ i).val / d from congrArg Fin.val (congrFun hdiv i), hmod]
    · intro r _
      have hx_lt : ∀ i, (y i).val + d * (r i).val < q := fun i ↦ by
        have := ZMod.val_lt (y i); nlinarith [(r i).isLt]
      refine ⟨fun i ↦ (((y i).val + d * (r i).val : ℕ) : ZMod q),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by
          change ZMod.castHom hd (ZMod d) (((y i).val + d * (r i).val : ℕ) : ZMod q) = y i
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_self, zero_mul, add_zero]⟩,
        funext fun i ↦ Fin.ext <| by
          dsimp; rw [ZMod.val_natCast_of_lt (hx_lt i),
            Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hd_ne),
            Nat.div_eq_of_lt (ZMod.val_lt (y i)), zero_add]⟩
  rw [gaussSum_eq_sum, gaussSum_eq_sum, Finset.sum_congr rfl (fun x _ ↦ hterm x),
    ← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦
    by rw [(Finset.mem_filter.mp hx).2]]
  simp only [Finset.sum_const, nsmul_eq_mul, hfiber, Nat.cast_pow, Finset.mul_sum]

/-- Exact congruence-count divisor identity (valid for all finite `σ`):
`N(q) * q / q ^ card σ = ∑ d ∈ q.divisors, A(d)`. -/
theorem congruenceZeroCount_mul_div_eq_sum_divisors (C : MvPolynomial σ ℤ) {q : ℕ} [NeZero q] :
    ((congruenceZeroCount C q : ℂ) * (q : ℂ)) / (q : ℂ) ^ Fintype.card σ =
      ∑ d ∈ q.divisors, singularSeriesTerm C d := by
  have hq_ne : q ≠ 0 := NeZero.ne q
  rw [div_eq_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_ne)),
    congruenceZeroCount_mul_eq_sum_gaussSum, show ∑ b : ZMod q, gaussSum C q (b.val : ℤ) =
      ∑ b ∈ Finset.range q, gaussSum C q (b : ℤ) from
    Finset.sum_bij (fun b _ ↦ b.val) (fun b _ ↦ Finset.mem_range.mpr (ZMod.val_lt b))
      (fun _ _ _ _ h ↦ ZMod.val_injective q h) (fun b hb ↦ ⟨(b : ZMod q), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩) (fun _ _ ↦ rfl)]
  have hpart : ∑ b ∈ Finset.range q, gaussSum C q (b : ℤ) =
      ∑ d ∈ q.divisors, ∑ a ∈ (Finset.range d).filter (fun a ↦ Nat.Coprime a d),
        gaussSum C q ((((q / d) * a : ℕ) : ℤ)) := by
    have hgcd : ∀ {d a}, d ∈ q.divisors → a ∈ (Finset.range d).filter (Nat.Coprime · d) →
        Nat.gcd ((q / d) * a) q = q / d := fun {d a} hd ha ↦ by
      conv_lhs => arg 2; rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      rw [Nat.gcd_mul_left, (Finset.mem_filter.mp ha).2.gcd_eq_one, mul_one]
    symm; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (q / x.1) * x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨d, a⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hd, ha⟩
      exact Finset.mem_range.mpr ((Nat.mul_lt_mul_of_pos_left
        (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd))).trans_eq (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)))
    · intro ⟨d₁, a₁⟩ hx₁ ⟨d₂, a₂⟩ hx₂ hEq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hd₁, ha₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hd₂, ha₂⟩
      have hqd_eq := (hgcd hd₁ ha₁).symm.trans ((congrArg (Nat.gcd · q) hEq).trans (hgcd hd₂ ha₂))
      have hqd_pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne)
        (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
      have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hqd_pos <| by
        rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁), hqd_eq,
          Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)]
      subst hd_eq; exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hqd_pos hEq))
    · intro b hb; set g := b.gcd q; have hg_q := Nat.gcd_dvd_right b q
      have hg_b := Nat.gcd_dvd_left b q
      have ha_lt : b / g < q / g := Nat.lt_of_mul_lt_mul_left (a := g) <| by
        rw [Nat.mul_div_cancel' hg_b, Nat.mul_div_cancel' hg_q]; exact Finset.mem_range.mp hb
      have hcop : Nat.Coprime (b / g) (q / g) := Nat.eq_of_mul_eq_mul_left
        (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hq_ne)) <| by
          rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hg_b, Nat.mul_div_cancel' hg_q, mul_one]
      exact ⟨⟨q / g, b / g⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hg_q,
        hq_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hcop⟩⟩,
        by dsimp; rw [Nat.div_div_self hg_q hq_ne, Nat.mul_div_cancel' hg_b]⟩
  rw [hpart, Finset.sum_mul]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd := Nat.dvd_of_mem_divisors hd; have hd_ne := (Nat.pos_of_mem_divisors hd).ne'
  rw [singularSeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne,
    Finset.sum_congr rfl fun a _ ↦ by rw [Nat.cast_mul, gaussSum_mul_div_eq C hd_dvd],
    ← Finset.mul_sum, show ((q / d : ℕ) : ℂ) = (q : ℂ) / (d : ℂ) from
      (eq_div_iff (Nat.cast_ne_zero.mpr hd_ne)).mpr (by exact_mod_cast Nat.div_mul_cancel hd_dvd),
    div_pow]; ring

/-- Exact congruence-count divisor identity: `N(q) / q ^ (card σ - 1) = ∑ d ∈ q.divisors, A(d)`. -/
theorem congruenceZeroCount_div_eq_sum_divisors (C : MvPolynomial σ ℤ) (hσ : 1 ≤ Fintype.card σ)
    {q : ℕ} [NeZero q] :
    (congruenceZeroCount C q : ℂ) / (q : ℂ) ^ (Fintype.card σ - 1) =
      ∑ d ∈ q.divisors, singularSeriesTerm C d := by
  rw [← congruenceZeroCount_mul_div_eq_sum_divisors C,
    show (q : ℂ) ^ Fintype.card σ = (q : ℂ) ^ (Fintype.card σ - 1) * (q : ℂ) by
      rw [← pow_succ, Nat.sub_add_cancel hσ],
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

/-- Prime-power specialization of the congruence-count identity (in `ℂ`). -/
theorem congruenceZeroCount_prime_pow_div_eq_sum_range (C : MvPolynomial σ ℤ)
    (hσ : 1 ≤ Fintype.card σ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (congruenceZeroCount C (p ^ k) : ℂ) / (p : ℂ) ^ (k * (Fintype.card σ - 1)) =
      ∑ m ∈ Finset.range (k + 1), singularSeriesTerm C (p ^ m) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  simpa [Nat.cast_pow, ← pow_mul, Nat.divisors_prime_pow hp k] using
    congruenceZeroCount_div_eq_sum_divisors C hσ (q := p ^ k)

/-- Prime-power specialization of the congruence-count identity (in `ℝ`). -/
theorem congruenceZeroCount_prime_pow_div_eq_sum_range_real (C : MvPolynomial σ ℤ)
    (hσ : 1 ≤ Fintype.card σ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)) =
      ∑ m ∈ Finset.range (k + 1), singularSeriesTermReal C (p ^ m) := by
  have h := congrArg Complex.re (congruenceZeroCount_prime_pow_div_eq_sum_range C hσ hp k)
  rwa [show ((congruenceZeroCount C (p ^ k) : ℂ) / (p : ℂ) ^ (k * (Fintype.card σ - 1))) =
      (((congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re, Complex.re_sum] at h

/-- Partial-sum convergence equivalence for `p`-adic local densities. -/
theorem tendsto_congruenceZeroCount_prime_pow_div_iff (C : MvPolynomial σ ℤ)
    (hσ : 1 ≤ Fintype.card σ) {p : ℕ} (hp : p.Prime) (L : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range (k + 1), singularSeriesTermReal C (p ^ m))
        Filter.atTop (nhds L) ↔
      Filter.Tendsto
        (fun k : ℕ ↦ (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)))
        Filter.atTop (nhds L) := by
  simp_rw [congruenceZeroCount_prime_pow_div_eq_sum_range_real C hσ hp]

/-- Normalized prime-power congruence counts converge to `localDensityReal C p`. -/
theorem tendsto_congruenceZeroCount_prime_pow_div_localDensityReal (C : MvPolynomial σ ℤ)
    (hσ : 1 ≤ Fintype.card σ) {p : ℕ} (hp : p.Prime)
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    Filter.Tendsto
      (fun k : ℕ ↦ (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)))
      Filter.atTop (nhds (localDensityReal C p)) :=
  (tendsto_congruenceZeroCount_prime_pow_div_iff C hσ hp (localDensityReal C p)).mp
    ((Complex.reCLM.hasSum hsum.hasSum).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))

/-- Nonnegativity of `localDensityReal C p` whenever the local density series is summable. -/
theorem localDensityReal_nonneg (C : MvPolynomial σ ℤ) (hσ : 1 ≤ Fintype.card σ)
    {p : ℕ} (hp : p.Prime) (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    0 ≤ localDensityReal C p :=
  ge_of_tendsto' (tendsto_congruenceZeroCount_prime_pow_div_localDensityReal C hσ hp hsum)
    fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

end Orthogonality

/-! ### Positivity Criterion for the `p`-adic Local Density -/

section PadicDensityPositivity

variable {σ : Type*} [Fintype σ]

/-- **Uniform congruence lower bound from a non-singular `ℚ_[p]`-zero.** -/
theorem exists_congruenceZeroCount_prime_pow_ge_of_nonsingular_zero
    {p : ℕ} [Fact p.Prime] {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    {w : σ → ℚ_[p]} (hw_ne : w ≠ 0)
    (hw_zero : MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w C = 0)
    (hns : ∃ i : σ, MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w (MvPolynomial.pderiv i C) ≠ 0) :
    ∃ e : ℕ, ∀ k : ℕ, 2 * e + 1 ≤ k →
      (p : ℝ) ^ (-(((2 * e + 1) * (Fintype.card σ - 1) : ℕ) : ℤ)) ≤
        (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)) := by
  classical
  obtain ⟨i, hi_ns⟩ := hns; obtain ⟨c, u, hc_ne, -, hwu⟩ := exists_unit_padicInt_smul hw_ne
  let φ : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hu_zero : MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) u C = 0 := by
    rw [hwu, eval₂_smul_vec_of_isHomogeneous hC] at hw_zero
    exact PadicInt.coe_eq_zero.mp <| by
      change φ _ = 0; rw [map_eval₂_intCast]
      exact (mul_eq_zero.mp hw_zero).resolve_left (pow_ne_zero 3 hc_ne)
  set d : ℤ_[p] := MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) u (MvPolynomial.pderiv i C)
  have hd_ne : d ≠ 0 := fun hd0 ↦ hi_ns <| by
    rw [hwu, eval₂_smul_vec_of_isHomogeneous (isHomogeneous_pderiv_of_isHomogeneous hC i),
      show (fun j ↦ (u j : ℚ_[p])) = fun j ↦ φ (u j) from rfl, ← map_eval₂_intCast φ]
    change c ^ 2 * φ d = 0; rw [hd0, map_zero, mul_zero]
  set e : ℕ := d.valuation; have hd_norm := PadicInt.norm_eq_zpow_neg_valuation hd_ne
  refine ⟨e, fun k hk ↦ ?_⟩
  set k₀ : ℕ := 2 * e + 1; set m : ℕ := k - k₀; have hkm : k₀ + m = k := Nat.add_sub_of_le hk
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let τ := { j : σ // j ≠ i }
  have hcard_τ : Fintype.card τ = Fintype.card σ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let liftPoint : (τ → Fin (p ^ m)) → { x : σ → ZMod (p ^ k) //
      MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ k))) x C = 0 } := fun t ↦ by
    let w₀ : σ → ℤ_[p] := fun j ↦
      if hj : j = i then u i else u j + (p : ℤ_[p]) ^ k₀ * ((t ⟨j, hj⟩).val : ℤ_[p])
    have hw₀_mod : (fun j ↦ PadicInt.toZModPow k₀ (w₀ j)) = fun j ↦ PadicInt.toZModPow k₀ (u j) :=
      funext fun j ↦ by
        by_cases hj : j = i <;> simp only [w₀, hj, ↓reduceDIte]
        exact (PadicInt.toZModPow_eq_iff_dvd_sub k₀).mpr ⟨-((t ⟨j, hj⟩).val : ℤ_[p]), by ring⟩
    let f : Polynomial ℤ_[p] := MvPolynomial.aeval
      (Function.update (fun j ↦ Polynomial.C (w₀ j)) i Polynomial.X) (C.map (Int.castRingHom ℤ_[p]))
    have hf_norm : ‖Polynomial.aeval (w₀ i) f‖ ≤ (p : ℝ) ^ (-(k₀ : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ k₀).mpr <| Ideal.mem_span_singleton.mpr <| by
        rw [aeval_aeval_update_X, Function.update_eq_self, MvPolynomial.eval_map,
          ← PadicInt.toZModPow_eq_zero_iff_dvd, map_eval₂_intCast, hw₀_mod, ← map_eval₂_intCast,
          hu_zero, map_zero]
    have hdiff_lt : ‖Polynomial.aeval (w₀ i) f.derivative - d‖ < ‖d‖ := by
      refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ k₀).mpr <|
        Ideal.mem_span_singleton.mpr <| by
          rw [← PadicInt.toZModPow_eq_iff_dvd_sub, derivative_aeval_update_X, aeval_aeval_update_X,
            Function.update_eq_self, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
          change PadicInt.toZModPow k₀ (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) u _) =
            PadicInt.toZModPow k₀ (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) w₀ _)
          rw [map_eval₂_intCast, map_eval₂_intCast, hw₀_mod])
        (hd_norm ▸ (zpow_lt_zpow_iff_right₀ hp1).mpr (by omega))
    have hhensel : ‖Polynomial.aeval (w₀ i) f‖ < ‖Polynomial.aeval (w₀ i) f.derivative‖ ^ 2 := by
      have hderiv : ‖Polynomial.aeval (w₀ i) f.derivative‖ = (p : ℝ) ^ (-(e : ℤ)) := by
        rw [← sub_add_cancel (Polynomial.aeval (w₀ i) f.derivative) d,
          PadicInt.norm_add_eq_max_of_ne hdiff_lt.ne, max_eq_right hdiff_lt.le, hd_norm]
      refine hf_norm.trans_lt ?_
      rw [hderiv, ← zpow_natCast, ← zpow_mul]; exact (zpow_lt_zpow_iff_right₀ hp1).mpr (by omega)
    let wtilde : σ → ℤ_[p] := Function.update w₀ i (hensels_lemma hhensel).choose
    refine ⟨fun j ↦ PadicInt.toZModPow k (wtilde j), ?_⟩
    rw [← map_eval₂_intCast, show MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) wtilde C = 0 by
      rw [← MvPolynomial.eval_map, ← aeval_aeval_update_X]
      exact (hensels_lemma hhensel).choose_spec.1, map_zero]
  have hlift_inj : Function.Injective liftPoint := fun t₁ t₂ hEq ↦ funext fun ⟨j, hji⟩ ↦ by
    have hmod_j : PadicInt.toZModPow k (u j + (p : ℤ_[p]) ^ k₀ * ((t₁ ⟨j, hji⟩).val : ℤ_[p])) =
        PadicInt.toZModPow k (u j + (p : ℤ_[p]) ^ k₀ * ((t₂ ⟨j, hji⟩).val : ℤ_[p])) := by
      simpa only [liftPoint, Function.update_of_ne hji, hji, ↓reduceDIte] using
        congrFun (congrArg Subtype.val hEq) j
    rw [PadicInt.toZModPow_eq_iff_dvd_sub,
      show (u j + (p : ℤ_[p]) ^ k₀ * ((t₂ ⟨j, hji⟩).val : ℤ_[p])) -
          (u j + (p : ℤ_[p]) ^ k₀ * ((t₁ ⟨j, hji⟩).val : ℤ_[p])) =
          (p : ℤ_[p]) ^ k₀ * (((t₂ ⟨j, hji⟩).val : ℤ_[p]) - ((t₁ ⟨j, hji⟩).val : ℤ_[p])) by ring,
      ← hkm, pow_add] at hmod_j
    have hmod_m : ((t₁ ⟨j, hji⟩).val : ZMod (p ^ m)) = ((t₂ ⟨j, hji⟩).val : ZMod (p ^ m)) := by
      simpa only [map_natCast] using (PadicInt.toZModPow_eq_iff_dvd_sub m).mpr
        ((mul_dvd_mul_iff_left (pow_ne_zero k₀ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp hmod_j)
    exact Fin.ext <| by
      simpa [ZMod.val_natCast_of_lt (t₁ ⟨j, hji⟩).isLt,
        ZMod.val_natCast_of_lt (t₂ ⟨j, hji⟩).isLt] using congrArg ZMod.val hmod_m
  have hcount_r : (p : ℝ) ^ (m * (Fintype.card σ - 1)) ≤ (congruenceZeroCount C (p ^ k) : ℝ) := by
    exact_mod_cast (by
      rw [congruenceZeroCount_eq_natCard, Nat.card_eq_fintype_card]
      exact (by simp [hcard_τ, pow_mul] :
        p ^ (m * (Fintype.card σ - 1)) = Fintype.card (τ → Fin (p ^ m))).trans_le
        (Fintype.card_le_of_injective liftPoint hlift_inj))
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ (k * (Fintype.card σ - 1)) := pow_pos hp_pos _
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hcount_r hden_pos.le)
  rw [zpow_neg, zpow_natCast, eq_div_iff hden_pos.ne',
    show (p : ℝ) ^ (k * (Fintype.card σ - 1)) =
      (p : ℝ) ^ (k₀ * (Fintype.card σ - 1)) * (p : ℝ) ^ (m * (Fintype.card σ - 1)) by
        rw [← pow_add, ← add_mul, hkm],
    inv_mul_cancel_left₀ (pow_ne_zero _ hp_pos.ne')]

/-- Positivity of the `p`-adic local density from a non-singular `ℚ_[p]`-zero. -/
theorem localDensityReal_pos_of_nonsingular_zero
    {p : ℕ} [Fact p.Prime] {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    {w : σ → ℚ_[p]} (hw_ne : w ≠ 0)
    (hw_zero : MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w C = 0)
    (hns : ∃ i : σ, MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w (MvPolynomial.pderiv i C) ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    0 < localDensityReal C p := by
  have hp : p.Prime := Fact.out; obtain ⟨i, hi⟩ := hns
  obtain ⟨e, he⟩ :=
    exists_congruenceZeroCount_prime_pow_ge_of_nonsingular_zero hC hw_ne hw_zero ⟨i, hi⟩
  exact lt_of_lt_of_le (zpow_pos (Nat.cast_pos.mpr hp.pos) _) <|
    ge_of_tendsto (tendsto_congruenceZeroCount_prime_pow_div_localDensityReal C
      (Fintype.card_pos_iff.mpr ⟨i⟩) hp hsum) (Filter.eventually_atTop.mpr ⟨2 * e + 1, he⟩)

/-- **Vanishing of normalized congruence counts for anisotropic cubic forms in `≥ 4` variables.** -/
theorem tendsto_congruenceZeroCount_prime_pow_div_zero_of_anisotropic
    {p : ℕ} [Fact p.Prime] (hσ : 4 ≤ Fintype.card σ)
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    (haniso : ∀ v : σ → ℚ_[p], v ≠ 0 → MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) v C ≠ 0) :
    Filter.Tendsto
      (fun k : ℕ ↦ (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)))
      Filter.atTop (nhds 0) := by
  classical
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  let C_p : MvPolynomial σ ℤ_[p] := C.map (Int.castRingHom ℤ_[p])
  have haniso_int : ∀ v : σ → ℤ_[p], v ≠ 0 → MvPolynomial.eval v C_p ≠ 0 := by
    intro v hv h0; let φ : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    apply haniso (fun j ↦ φ (v j)) fun h ↦ hi (PadicInt.coe_eq_zero.mp (congrFun h i))
    rw [← map_eval₂_intCast φ]; rw [MvPolynomial.eval_map] at h0; rw [h0, map_zero]
  obtain ⟨M, hM⟩ := PaperLib.MvPolynomial.exists_padic_norm_eval_ge_of_forall_ne_zero
    (hC.map (Int.castRingHom ℤ_[p])) haniso_int
  have hbound : ∀ k : ℕ,
      (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * (Fintype.card σ - 1)) ≤
        (p : ℝ) ^ (M + 2) * ((p : ℝ)⁻¹) ^ ((k - M) / 3) := fun k ↦ by
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    set t : ℕ := (k - M) / 3; have ht_le : t ≤ k := by omega
    have hdiv_all : ∀ x : σ → ZMod (p ^ k),
        MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ k))) x C = 0 →
        ∀ j : σ, p ^ t ∣ (x j).val := fun x hx ↦ by
      let y : σ → ℤ_[p] := fun j ↦ ((x j).val : ℤ_[p])
      have hy_norm_k : ‖MvPolynomial.eval y C_p‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr <| Ideal.mem_span_singleton.mpr <| by
          rw [← PadicInt.toZModPow_eq_zero_iff_dvd, MvPolynomial.eval_map, map_eval₂_intCast,
            show (fun j ↦ PadicInt.toZModPow k (y j)) = x by ext j; simp [y], hx]
      have hdvd_val : ∀ (z : ℤ_[p]) (n : ℕ), z ≠ 0 → n ≤ z.valuation → (p : ℤ_[p]) ^ n ∣ z :=
        fun z n hz hle ↦ Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow z n).mp
          ((PadicInt.norm_le_pow_iff_le_valuation z hz n).mpr hle))
      have hy_dvd_t : ∀ j : σ, (p : ℤ_[p]) ^ t ∣ y j := by
        by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
        have hj₀_ne : y j₀ ≠ 0 := fun h0 ↦ hj₀ (by simp [h0])
        obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := Finset.exists_min_image
          (Finset.univ.filter fun j : σ ↦ y j ≠ 0) (fun j : σ ↦ (y j).valuation)
          ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ne⟩⟩
        have hj₁_ne := (Finset.mem_filter.mp hj₁_mem).2; set s : ℕ := (y j₁).valuation
        have hs_lt : s < t := by
          have := hj₁_min j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ne⟩)
          have ht_gt : (y j₀).valuation < t := not_le.mp fun hge ↦ hj₀ (hdvd_val _ t hj₀_ne hge)
          omega
        have hall_s : ∀ j : σ, (p : ℤ_[p]) ^ s ∣ y j := fun j ↦ by
          by_cases hj : y j = 0
          · simp [hj]
          · exact hdvd_val _ s hj (hj₁_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
        let u : σ → ℤ_[p] := fun j ↦ (hall_s j).choose
        have hu_j₁ : ‖u j₁‖ = 1 := by
          have hnm := congrArg norm (hall_s j₁).choose_spec.symm
          rw [norm_mul, PadicInt.norm_p_pow, PadicInt.norm_eq_zpow_neg_valuation hj₁_ne] at hnm
          exact mul_left_cancel₀ (zpow_ne_zero _ hp_pos.ne') (hnm.trans (mul_one _).symm)
        have hlow : (p : ℝ) ^ (-((3 * s + M : ℕ) : ℤ)) ≤ ‖MvPolynomial.eval y C_p‖ := by
          rw [show y = (p : ℤ_[p]) ^ s • u from funext fun j ↦ (hall_s j).choose_spec,
            eval_smul_vec_of_isHomogeneous (hC.map (Int.castRingHom ℤ_[p])), norm_mul, norm_pow,
            PadicInt.norm_p_pow, ← zpow_natCast, ← zpow_mul,
            show (-((3 * s + M : ℕ) : ℤ)) = (-(s : ℤ) * (3 : ℕ)) + (-(M : ℤ)) by push_cast; ring,
            zpow_add₀ hp_pos.ne']
          exact mul_le_mul_of_nonneg_left (hM u ⟨j₁, hu_j₁⟩) (zpow_nonneg hp_pos.le _)
        have := (zpow_le_zpow_iff_right₀ hp1).mp (hlow.trans hy_norm_k); omega
      intro j
      have hdvd := (PadicInt.toZModPow_eq_zero_iff_dvd t (y j)).mpr (hy_dvd_t j)
      dsimp [y] at hdvd; rwa [map_natCast, ZMod.natCast_eq_zero_iff] at hdvd
    let quotMap : { x : σ → ZMod (p ^ k) //
        MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ k))) x C = 0 } →
        (σ → Fin (p ^ (k - t))) := fun x j ↦
      ⟨(x.1 j).val / p ^ t, Nat.div_lt_of_lt_mul (by
        rw [← pow_add, Nat.add_sub_of_le ht_le]; exact ZMod.val_lt (x.1 j))⟩
    have hquot_inj : Function.Injective quotMap := fun x₁ x₂ hEq ↦ Subtype.ext <| funext fun j ↦
      ZMod.val_injective (p ^ k) <| by
        rw [← Nat.mul_div_cancel' (hdiv_all x₁.1 x₁.2 j),
          ← Nat.mul_div_cancel' (hdiv_all x₂.1 x₂.2 j),
          show (x₁.1 j).val / p ^ t = (x₂.1 j).val / p ^ t from congrArg Fin.val (congrFun hEq j)]
    have hcount_r : (congruenceZeroCount C (p ^ k) : ℝ) ≤ (p : ℝ) ^ ((k - t) * Fintype.card σ) := by
      exact_mod_cast (by
        rw [congruenceZeroCount_eq_natCard, Nat.card_eq_fintype_card]
        exact (Fintype.card_le_of_injective quotMap hquot_inj).trans_eq (by simp [← pow_mul]))
    have hexp_le : (((k - t) * Fintype.card σ : ℕ) : ℤ) -
        ((k * (Fintype.card σ - 1) : ℕ) : ℤ) ≤ ((M + 2 : ℕ) : ℤ) - (t : ℤ) := by
      have h4t : 4 * t ≤ t * Fintype.card σ := mul_comm t 4 ▸ Nat.mul_le_mul_left t hσ
      have hc1 : (k - t) * Fintype.card σ + t * Fintype.card σ = k * Fintype.card σ := by
        rw [← add_mul, Nat.sub_add_cancel ht_le]
      have hc2 : k * (Fintype.card σ - 1) + k = k * Fintype.card σ := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    refine (div_le_div_of_nonneg_right hcount_r (pow_nonneg hp_pos.le _)).trans ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp_pos.ne']
    refine ((zpow_le_zpow_iff_right₀ hp1).mpr hexp_le).trans_eq ?_
    rw [zpow_sub₀ hp_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have ht_tendsto : Filter.Tendsto (fun k : ℕ ↦ (k - M) / 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b + M, fun k hk ↦ by omega⟩
  exact squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)) hbound
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le)
      (inv_lt_one_of_one_lt₀ hp1)).comp ht_tendsto).const_mul ((p : ℝ) ^ (M + 2)))

/-- For an anisotropic cubic form in `≥ 4` variables, `localDensityReal C p = 0`. -/
theorem localDensityReal_eq_zero_of_anisotropic {p : ℕ} [Fact p.Prime] (hσ : 4 ≤ Fintype.card σ)
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    (haniso : ∀ v : σ → ℚ_[p], v ≠ 0 → MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) v C ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    localDensityReal C p = 0 :=
  tendsto_nhds_unique
    (tendsto_congruenceZeroCount_prime_pow_div_localDensityReal C (by omega) Fact.out hsum)
    (tendsto_congruenceZeroCount_prime_pow_div_zero_of_anisotropic hσ hC haniso)

/-- **Non-singular `ℚ_[p]`-zeros in `≥ 10` variables** from Lewis's theorem and Hessian slicing. -/
theorem exists_nonsingular_padic_zero_of_ten_vars [DecidableEq σ] {p : ℕ} [Fact p.Prime]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    {x₀ : σ → ℚ}
    (hdet : (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ)) x₀).det ≠ 0) :
    ∃ w : σ → ℚ_[p], w ≠ 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w C = 0 ∧
      ∃ i : σ, MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w (MvPolynomial.pderiv i C) ≠ 0 := by
  obtain ⟨v, hv_ne, hv_zero⟩ :=
    PaperLib.MvPolynomial.exists_ne_zero_eval₂_padic_eq_zero_of_isHomogeneous_three (p := p) hσ hC
  let ι : ℚ →+* ℚ_[p] := Rat.castHom ℚ_[p]
  have hdet_p :
      (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ_[p])) (ι ∘ x₀)).det ≠ 0 := by
    rw [show C.map (Int.castRingHom ℚ_[p]) = (C.map (Int.castRingHom ℚ)).map ι by
        rw [MvPolynomial.map_map, RingHom.ext_int (ι.comp (Int.castRingHom ℚ)) _],
      PaperLib.MvPolynomial.cubicHessian_map]
    change (ι.mapMatrix (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ)) x₀)).det ≠ 0
    rw [← RingHom.map_det]; exact fun h0 ↦ hdet ((map_eq_zero ι).mp h0)
  obtain ⟨w, hw_ne, hw_zero, i, hi_ns⟩ :=
    PaperLib.MvPolynomial.exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero
      (hC.map (Int.castRingHom ℚ_[p])) hdet_p hv_ne (by rwa [MvPolynomial.eval_map])
  refine ⟨w, hw_ne, by rwa [← MvPolynomial.eval_map], i, ?_⟩
  rwa [MvPolynomial.pderiv_map, MvPolynomial.eval_map] at hi_ns

/-- **Unconditional local positivity in `≥ 10` variables** (from a rational Hessian point). -/
theorem localDensityReal_pos_of_ten_vars [DecidableEq σ] {p : ℕ} [Fact p.Prime]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    {x₀ : σ → ℚ}
    (hdet : (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ)) x₀).det ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    0 < localDensityReal C p := by
  obtain ⟨w, hw_ne, hw_zero, hns⟩ := exists_nonsingular_padic_zero_of_ten_vars (p := p) hσ hC hdet
  exact localDensityReal_pos_of_nonsingular_zero hC hw_ne hw_zero hns hsum

/-- **Unconditional local positivity in `≥ 10` variables** (from an integral Hessian point). -/
theorem localDensityReal_pos_of_ten_vars_int [DecidableEq σ] {p : ℕ} [Fact p.Prime]
    (hσ : 10 ≤ Fintype.card σ) {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    {x₀ : σ → ℤ} (hdet : (PaperLib.MvPolynomial.cubicHessian C x₀).det ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm C (p ^ m))) :
    0 < localDensityReal C p :=
  localDensityReal_pos_of_ten_vars hσ hC (det_cubicHessian_map_rat_ne_zero hdet) hsum

end PadicDensityPositivity

/-! ### Multiplicativity, Prime-Power Summability, Euler Product, and Global Positivity -/

section MultiplicativityAndEulerProduct

/-- **Twisted Gauss-sum multiplicativity**: for coprime positive moduli `q₁, q₂` and any
`a₁, a₂ : ℤ`, `S(q₁ * q₂, a₁ * q₂ + a₂ * q₁) = S(q₁, a₁) * S(q₂, a₂)`. -/
theorem gaussSum_mul_coprime {σ : Type*} [Finite σ] (C : MvPolynomial σ ℤ)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) (a₁ a₂ : ℤ) :
    gaussSum C (q₁ * q₂) (a₁ * (q₂ : ℤ) + a₂ * (q₁ : ℤ)) =
      gaussSum C q₁ a₁ * gaussSum C q₂ a₂ := by
  let _ := Fintype.ofFinite σ
  classical
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let E : (σ → ZMod (q₁ * q₂)) ≃ (σ → ZMod q₁) × (σ → ZMod q₂) :=
    ⟨fun x ↦ (fun i ↦ (e (x i)).1, fun i ↦ (e (x i)).2), fun y i ↦ e.symm (y.1 i, y.2 i),
      fun _ ↦ by ext i; simp, fun _ ↦ by ext i <;> simp⟩
  rw [gaussSum_eq_sum, gaussSum_eq_sum, gaussSum_eq_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv E _ _ fun x ↦ ?_
  set u : ℤ := MvPolynomial.eval (fun i ↦ ((x i).val : ℤ)) C
  have hu : MvPolynomial.eval₂ (Int.castRingHom (ZMod (q₁ * q₂))) x C = (u : ZMod (q₁ * q₂)) :=
    eval₂_zmod_eq_intCast_eval C x
  have hu₁ : MvPolynomial.eval₂ (Int.castRingHom (ZMod q₁)) (E x).1 C = (u : ZMod q₁) := by
    simpa [E, hu] using (map_eval₂_intCast ((RingHom.fst _ _).comp e.toRingHom) C x).symm
  have hu₂ : MvPolynomial.eval₂ (Int.castRingHom (ZMod q₂)) (E x).2 C = (u : ZMod q₂) := by
    simpa [E, hu] using (map_eval₂_intCast ((RingHom.snd _ _).comp e.toRingHom) C x).symm
  rw [hu, hu₁, hu₂, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1; push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q₁), Nat.cast_ne_zero.mpr (NeZero.ne q₂)]

private noncomputable def crtCrossUnitsEquiv {q₁ q₂ : ℕ}
    (hcop : q₁.Coprime q₂) : (ZMod q₁)ˣ × (ZMod q₂)ˣ ≃ (ZMod (q₁ * q₂))ˣ :=
  ((Equiv.mulRight (ZMod.unitOfCoprime q₂ hcop.symm)).prodCongr
      (Equiv.mulRight (ZMod.unitOfCoprime q₁ hcop))).trans
    (MulEquiv.prodUnits.symm.toEquiv.trans
      (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).symm.toEquiv)

private lemma crtCrossUnitsEquiv_zmod_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : q₁.Coprime q₂) (u₁ : (ZMod q₁)ˣ) (u₂ : (ZMod q₂)ˣ) :
    ((crtCrossUnitsEquiv hcop (u₁, u₂) : ZMod (q₁ * q₂))) =
      ((((u₁ : ZMod q₁).val : ℤ) * (q₂ : ℤ) +
        ((u₂ : ZMod q₂).val : ℤ) * (q₁ : ℤ) : ℤ) : ZMod (q₁ * q₂)) := by
  let e : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  apply e.injective
  rw [show e ((crtCrossUnitsEquiv hcop (u₁, u₂) : ZMod (q₁ * q₂))) =
    ((u₁ : ZMod q₁) * (q₂ : ZMod q₁), (u₂ : ZMod q₂) * (q₁ : ZMod q₂)) from e.apply_symm_apply _]
  apply Prod.ext
  · change _ = ((RingHom.fst (ZMod q₁) (ZMod q₂)).comp e.toRingHom) _; rw [map_intCast]; simp
  · change _ = ((RingHom.snd (ZMod q₁) (ZMod q₂)).comp e.toRingHom) _; rw [map_intCast]; simp

private lemma sum_units_mul_coprime {α : Type*} [CommSemiring α] {σ : Type*} [Finite σ]
    (C : MvPolynomial σ ℤ) (Φ : ℂ → α) (hΦ_mul : ∀ z w, Φ (z * w) = Φ z * Φ w)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : q₁.Coprime q₂) :
    ∑ u : (ZMod (q₁ * q₂))ˣ, Φ (gaussSum C (q₁ * q₂) ((u : ZMod (q₁ * q₂)).val : ℤ)) =
      (∑ u₁ : (ZMod q₁)ˣ, Φ (gaussSum C q₁ ((u₁ : ZMod q₁).val : ℤ))) *
        (∑ u₂ : (ZMod q₂)ˣ, Φ (gaussSum C q₂ ((u₂ : ZMod q₂).val : ℤ))) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']; symm
  refine Fintype.sum_equiv (crtCrossUnitsEquiv hcop) _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  have hz : (((crtCrossUnitsEquiv hcop (u₁, u₂) : ZMod (q₁ * q₂)).val : ℤ) : ZMod (q₁ * q₂)) =
      ((((u₁ : ZMod q₁).val : ℤ) * (q₂ : ℤ) +
        ((u₂ : ZMod q₂).val : ℤ) * (q₁ : ℤ) : ℤ) : ZMod (q₁ * q₂)) := by
    rw [← crtCrossUnitsEquiv_zmod_eq hcop u₁ u₂]; simp
  rw [gaussSum_eq_of_zmod_eq C hz, gaussSum_mul_coprime C hcop, hΦ_mul]

variable {σ : Type*} [Fintype σ]

/-- Multiplicativity of `A(q₁ * q₂) = A(q₁) * A(q₂)` for coprime moduli `q₁, q₂`. -/
theorem singularSeriesTerm_mul_coprime (C : MvPolynomial σ ℤ) {q₁ q₂ : ℕ}
    (hcop : q₁.Coprime q₂) :
    singularSeriesTerm C (q₁ * q₂) = singularSeriesTerm C q₁ * singularSeriesTerm C q₂ := by
  rcases eq_or_ne q₁ 0 with rfl | h1; · simp
  rcases eq_or_ne q₂ 0 with rfl | h2; · simp
  have : NeZero q₁ := ⟨h1⟩; have : NeZero q₂ := ⟨h2⟩; have : NeZero (q₁ * q₂) := ⟨mul_ne_zero h1 h2⟩
  rw [singularSeriesTerm_eq_sum_units, singularSeriesTerm_eq_sum_units,
    singularSeriesTerm_eq_sum_units, sum_units_mul_coprime C (fun z ↦ z) (fun _ _ ↦ rfl) hcop,
    Nat.cast_mul, mul_pow, mul_inv]; ring

/-- Multiplicativity of `B(q₁ * q₂) = B(q₁) * B(q₂)` for coprime moduli `q₁, q₂`. -/
theorem singularSeriesAbsTerm_mul_coprime (C : MvPolynomial σ ℤ) {q₁ q₂ : ℕ}
    (hcop : q₁.Coprime q₂) :
    singularSeriesAbsTerm C (q₁ * q₂) =
      singularSeriesAbsTerm C q₁ * singularSeriesAbsTerm C q₂ := by
  rcases eq_or_ne q₁ 0 with rfl | h1; · simp
  rcases eq_or_ne q₂ 0 with rfl | h2; · simp
  have : NeZero q₁ := ⟨h1⟩; have : NeZero q₂ := ⟨h2⟩; have : NeZero (q₁ * q₂) := ⟨mul_ne_zero h1 h2⟩
  rw [singularSeriesAbsTerm_eq_sum_units, singularSeriesAbsTerm_eq_sum_units,
    singularSeriesAbsTerm_eq_sum_units, sum_units_mul_coprime C norm norm_mul hcop,
    Nat.cast_mul, mul_pow, mul_inv]; ring

/-- **Prime-power equivalence for absolute convergence of the double singular series.** -/
theorem summable_singularSeriesAbsTerm_iff (C : MvPolynomial σ ℤ) :
    Summable (singularSeriesAbsTerm C) ↔
      (∀ p : ℕ, p.Prime → Summable (fun k : ℕ ↦ singularSeriesAbsTerm C (p ^ k))) ∧
      Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, singularSeriesAbsTerm C ((p : ℕ) ^ (k + 1))) := by
  refine ⟨fun hsum ↦ ⟨fun p hp ↦ hsum.comp_injective (Nat.pow_right_injective hp.two_le),
      ((summable_prod_of_nonneg (fun _ ↦ singularSeriesAbsTerm_nonneg C _)).mp
        (hsum.comp_injective primePow_succ_injective)).2⟩, ?_⟩
  rintro ⟨hloc, hprime⟩; let g := singularSeriesAbsTerm C
  have hg_nn : ∀ q, 0 ≤ g q := singularSeriesAbsTerm_nonneg C
  have hg_loc : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ ↦ ‖g (p ^ k)‖) := fun hp ↦
    (hloc _ hp).congr fun _ ↦ (Real.norm_of_nonneg (hg_nn _)).symm
  set S : ℝ := ∑' p : Nat.Primes, ∑' k : ℕ, g ((p : ℕ) ^ (k + 1))
  refine summable_of_sum_le (c := Real.exp S) hg_nn fun F ↦ ?_
  set N : ℕ := F.sup id + 1
  obtain ⟨hs_sum, hs_has⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (singularSeriesAbsTerm_one C) (fun hcop ↦ singularSeriesAbsTerm_mul_coprime C hcop) hg_loc N
  have hs_ind : Summable (N.smoothNumbers.indicator g) := summable_subtype_iff_indicator.mp
    (hs_sum.congr fun _ ↦ Real.norm_of_nonneg (hg_nn _))
  have hF_le : ∑ n ∈ F, g n ≤ ∑' m : N.smoothNumbers, g m := by
    rw [tsum_subtype]; refine (Finset.sum_le_sum fun n hnF ↦ ?_).trans
      (hs_ind.sum_le_tsum F fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [g] using Set.indicator_nonneg (fun _ _ ↦ hg_nn _) 0
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_iff_forall_le.mpr ⟨hn0, fun _ hpn _ _ ↦
        lt_of_le_of_lt (hpn.trans (Finset.le_sup (f := id) hnF)) (Nat.lt_succ_self _)⟩)]
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' k : ℕ, g (p ^ k) ≤
      ∏ p ∈ N.primesBelow, Real.exp (∑' k : ℕ, g (p ^ (k + 1))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ hg_nn _) fun p hp ↦ by
      rw [(hloc p (Nat.prime_of_mem_primesBelow hp)).tsum_eq_zero_add, pow_zero,
        singularSeriesAbsTerm_one, add_comm]
      exact Real.add_one_le_exp _
  refine hF_le.trans (hs_has.tsum_eq.le.trans (hprod_le.trans ?_))
  rw [← Real.exp_sum, Real.exp_le_exp]
  let Pset : Set ℕ := {p : ℕ | p.Prime}; let φ : ℕ → ℝ := fun p ↦ ∑' k : ℕ, g (p ^ (k + 1))
  have hP_ind : Summable (Pset.indicator φ) := summable_subtype_iff_indicator.mp hprime
  rw [show S = ∑' p : ℕ, Pset.indicator φ p from tsum_subtype Pset φ]
  exact (Finset.sum_le_sum fun p hp ↦ by
    rw [Set.indicator_of_mem (Nat.prime_of_mem_primesBelow hp : p ∈ Pset)]).trans
    (hP_ind.sum_le_tsum N.primesBelow fun _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ hg_nn _) _)

/-- Absolute summability of the singular series implies absolute summability of every local
prime-power series. -/
theorem summable_norm_singularSeriesTerm_prime_pow {C : MvPolynomial σ ℤ}
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ ↦ ‖singularSeriesTerm C (p ^ k)‖) :=
  hsum.comp_injective (Nat.pow_right_injective hp.two_le)

/-- Absolute summability of the singular series implies `∑_p ‖χ_p - 1‖ < ∞`. -/
theorem summable_norm_localDensity_sub_one {C : MvPolynomial σ ℤ}
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    Summable (fun p : Nat.Primes ↦ ‖localDensity C (p : ℕ) - 1‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
      (hsum.comp_injective primePow_succ_injective)).2)
  have hloc := summable_norm_singularSeriesTerm_prime_pow hsum p.2
  rw [show localDensity C (p : ℕ) - 1 = ∑' k : ℕ, singularSeriesTerm C ((p : ℕ) ^ (k + 1)) by
    rw [localDensity_def, (Summable.of_norm hloc).tsum_eq_zero_add, pow_zero,
      singularSeriesTerm_one]; ring]
  exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hloc)

/-- **Absolute Euler product (`HasProd` form)**. -/
theorem hasProd_localDensity_singularSeries {C : MvPolynomial σ ℤ}
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    HasProd (fun p : Nat.Primes ↦ localDensity C (p : ℕ)) (singularSeries C) :=
  EulerProduct.eulerProduct_hasProd (singularSeriesTerm_one C)
    (fun hcop ↦ singularSeriesTerm_mul_coprime C hcop) hsum (singularSeriesTerm_zero C)

/-- **Absolute Euler product (`tprod` form)**. -/
theorem tprod_localDensity_eq_singularSeries {C : MvPolynomial σ ℤ}
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    ∏' p : Nat.Primes, localDensity C (p : ℕ) = singularSeries C :=
  (hasProd_localDensity_singularSeries hsum).tprod_eq

/-- **Absolute Euler product (limit over `N.primesBelow`)**. -/
theorem tendsto_prod_primesBelow_localDensity {C : MvPolynomial σ ℤ}
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, localDensity C p)
      Filter.atTop (nhds (singularSeries C)) :=
  EulerProduct.eulerProduct (singularSeriesTerm_one C)
    (fun hcop ↦ singularSeriesTerm_mul_coprime C hcop) hsum (singularSeriesTerm_zero C)

/-- Real-valued Euler product limit for homogeneous cubic forms. -/
theorem tendsto_prod_primesBelow_localDensityReal {C : MvPolynomial σ ℤ}
    (hC : C.IsHomogeneous 3) (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, localDensityReal C p)
      Filter.atTop (nhds (singularSeriesReal C)) := by
  refine ((Complex.continuous_re.tendsto (singularSeries C)).comp
    (tendsto_prod_primesBelow_localDensity hsum)).congr fun N ↦ ?_
  rw [Function.comp_apply, show ∏ p ∈ N.primesBelow, localDensity C p =
      ((∏ p ∈ N.primesBelow, localDensityReal C p : ℝ) : ℂ) by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ ↦ (ofReal_localDensityReal hC p).symm,
    Complex.ofReal_re]

/-- Nonnegativity of `singularSeriesReal C` for any homogeneous cubic form in `≥ 1` variables. -/
theorem singularSeriesReal_nonneg {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    (hσ : 1 ≤ Fintype.card σ) (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    0 ≤ singularSeriesReal C :=
  ge_of_tendsto' (tendsto_prod_primesBelow_localDensityReal hC hsum) fun _ ↦
    Finset.prod_nonneg fun _ hp ↦ localDensityReal_nonneg C hσ (Nat.prime_of_mem_primesBelow hp)
      (Summable.of_norm (summable_norm_singularSeriesTerm_prime_pow hsum
        (Nat.prime_of_mem_primesBelow hp)))

/-- **Global positivity criterion for the singular series**: `0 < 𝔖(C) ↔ ∀ p, p.Prime → 0 < χ_p`. -/
theorem singularSeriesReal_pos_iff {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3)
    (hσ : 1 ≤ Fintype.card σ) (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) :
    0 < singularSeriesReal C ↔ ∀ p : ℕ, p.Prime → 0 < localDensityReal C p := by
  have htend := tendsto_prod_primesBelow_localDensityReal hC hsum
  constructor
  · intro hpos p hp
    refine lt_of_le_of_ne (localDensityReal_nonneg C hσ hp
      (Summable.of_norm (summable_norm_singularSeriesTerm_prime_pow hsum hp))) fun h0 ↦ ?_
    exact hpos.ne' <| tendsto_nhds_unique htend <| tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop (p + 1)] with N hN
      exact (Finset.prod_eq_zero (Nat.mem_primesBelow.mpr ⟨by omega, hp⟩) h0.symm).symm
  · intro hloc_pos
    have hsub_sum : Summable (fun p : Nat.Primes ↦ |localDensityReal C (p : ℕ) - 1|) :=
      (summable_norm_localDensity_sub_one hsum).congr fun p ↦ by
        rw [show localDensity C (p : ℕ) - 1 = ((localDensityReal C (p : ℕ) - 1 : ℝ) : ℂ) by
          rw [← ofReal_localDensityReal hC (p : ℕ)]; push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
    let g : ℕ → ℝ := {p : ℕ | p.Prime}.indicator fun p ↦ |localDensityReal C p - 1|
    have hg_sum : Summable g := summable_subtype_iff_indicator.mp hsub_sum
    have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) n
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℕ, (∑' n : ℕ, g n) - (∑ n ∈ Finset.range B₀, g n) < 1 / 2 := by
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, g n)).sub hg_sum.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub
      exact (hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have htail_le : ∀ B : ℕ, B₀ ≤ B →
        ∑ p ∈ B.primesBelow \ B₀.primesBelow, |localDensityReal C p - 1| ≤ 1 / 2 := fun B hB ↦ by
      have hsub_fin : B.primesBelow \ B₀.primesBelow ⊆ Finset.range B \ Finset.range B₀ := by
        intro p hp; rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpB₀⟩
        rcases Nat.mem_primesBelow.mp hpB with ⟨hp_lt, hp_pr⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp_lt,
          fun h0 ↦ hpB₀ (Nat.mem_primesBelow.mpr ⟨Finset.mem_range.mp h0, hp_pr⟩)⟩
      calc ∑ p ∈ B.primesBelow \ B₀.primesBelow, |localDensityReal C p - 1|
          = ∑ p ∈ B.primesBelow \ B₀.primesBelow, g p := Finset.sum_congr rfl fun p hp ↦
            (Set.indicator_of_mem (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)
              (fun p ↦ |localDensityReal C p - 1|)).symm
        _ ≤ ∑ p ∈ Finset.range B \ Finset.range B₀, g p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ hg_nn _
        _ = (∑ p ∈ Finset.range B, g p) - (∑ p ∈ Finset.range B₀, g p) :=
            Finset.sum_sdiff_eq_sub (Finset.range_mono hB)
        _ ≤ 1 / 2 := by linarith [hg_sum.sum_le_tsum (Finset.range B) fun n _ ↦ hg_nn n]
    have hB₀_pos : 0 < ∏ p ∈ B₀.primesBelow, localDensityReal C p :=
      Finset.prod_pos fun p hp ↦ hloc_pos p (Nat.prime_of_mem_primesBelow hp)
    have hlow : ∀ B : ℕ, B₀ ≤ B →
        Real.exp (-1) * (∏ p ∈ B₀.primesBelow, localDensityReal C p) ≤
          ∏ p ∈ B.primesBelow, localDensityReal C p := by
      intro B hB; rw [← Finset.prod_sdiff (Nat.primesBelow_mono hB)]
      refine mul_le_mul_of_nonneg_right ?_ hB₀_pos.le
      have htail := htail_le B hB
      calc Real.exp (-1)
          ≤ Real.exp (-2 * ∑ p ∈ B.primesBelow \ B₀.primesBelow, |localDensityReal C p - 1|) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ∏ p ∈ B.primesBelow \ B₀.primesBelow, Real.exp (-2 * |localDensityReal C p - 1|) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ p ∈ B.primesBelow \ B₀.primesBelow, localDensityReal C p :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ by
              set u := |localDensityReal C p - 1|
              have hu1 := (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hp).trans htail
              have hu0 : 0 ≤ u := abs_nonneg _
              have h1 : 1 ≤ (1 - u) * Real.exp (2 * u) :=
                (by nlinarith : 1 ≤ (1 - u) * (1 + 2 * u)).trans
                  (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * u)])
                    (by linarith))
              have hexp : Real.exp (-2 * u) ≤ 1 - u := by
                rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
                exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
              exact hexp.trans (by linarith [neg_abs_le (localDensityReal C p - 1)])
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hB₀_pos)
      (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨B₀, hlow⟩))

/-- **Global positivity of the singular series in `≥ 10` variables** (rational Hessian point). -/
theorem singularSeriesReal_pos_of_ten_vars [DecidableEq σ] (hσ : 10 ≤ Fintype.card σ)
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) {x₀ : σ → ℚ}
    (hdet : (PaperLib.MvPolynomial.cubicHessian (C.map (Int.castRingHom ℚ)) x₀).det ≠ 0)
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) : 0 < singularSeriesReal C := by
  rw [singularSeriesReal_pos_iff hC (by omega) hsum]; intro p hp; have : Fact p.Prime := ⟨hp⟩
  exact localDensityReal_pos_of_ten_vars hσ hC hdet
    (Summable.of_norm (summable_norm_singularSeriesTerm_prime_pow hsum hp))

/-- **Global positivity of the singular series in `≥ 10` variables** (integral Hessian point). -/
theorem singularSeriesReal_pos_of_ten_vars_int [DecidableEq σ] (hσ : 10 ≤ Fintype.card σ)
    {C : MvPolynomial σ ℤ} (hC : C.IsHomogeneous 3) {x₀ : σ → ℤ}
    (hdet : (PaperLib.MvPolynomial.cubicHessian C x₀).det ≠ 0)
    (hsum : Summable (fun q : ℕ ↦ ‖singularSeriesTerm C q‖)) : 0 < singularSeriesReal C :=
  singularSeriesReal_pos_of_ten_vars hσ hC (det_cubicHessian_map_rat_ne_zero hdet) hsum

end MultiplicativityAndEulerProduct

/-! ### Concrete Witnesses and Sharpness Checks -/

section ConcreteWitnesses

/-- Explicit evaluation witness at `q = 2` for `PaperLib.CubicForm.normFormF8`:
`N(2) = 1`, `S(2, 1) = -6`, and `A(2) = -3 / 4`. -/
theorem normFormF8_mod_two_evaluations :
    congruenceZeroCount normFormF8 2 = 1 ∧ gaussSum normFormF8 2 1 = -6 ∧
      singularSeriesTerm normFormF8 2 = -(3 : ℂ) / 4 := by
  have hN : congruenceZeroCount normFormF8 2 = 1 := by
    rw [congruenceZeroCount_eq_card_filter, show (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
      MvPolynomial.eval₂ (Int.castRingHom (ZMod 2)) x normFormF8 = 0) = {0} by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        eval₂_zmod_two_normFormF8_eq_zero_iff], Finset.card_singleton]
  have hA : singularSeriesTerm normFormF8 2 = -(3 : ℂ) / 4 := by
    have hdiv := congruenceZeroCount_prime_pow_div_eq_sum_range normFormF8 (by simp) Nat.prime_two 1
    simp only [pow_one, hN, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      singularSeriesTerm_one, Fintype.card_fin] at hdiv
    norm_num at hdiv; linear_combination -hdiv
  have hS : gaussSum normFormF8 2 1 = -6 := by
    have hterm := hA
    rw [singularSeriesTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), Fintype.card_fin,
      show (Finset.range 2).filter (fun a ↦ Nat.Coprime a 2) = {1} by decide,
      Finset.sum_singleton] at hterm
    norm_num at hterm; linear_combination 8 * hterm
  exact ⟨hN, hS, hA⟩

private lemma normFormF8_zmod_two_pow_three_mul_iff (r : ℕ) (x : Fin 3 → ZMod (2 ^ (3 * r))) :
    MvPolynomial.eval₂ (Int.castRingHom (ZMod (2 ^ (3 * r)))) x normFormF8 = 0 ↔
      ∀ i : Fin 3, 2 ^ r ∣ (x i).val := by
  induction r with
  | zero => simp [Subsingleton.elim _ (0 : ZMod 1)]
  | succ r ih =>
    have : NeZero (2 ^ (3 * (r + 1))) := ⟨pow_ne_zero _ (by decide)⟩
    have : NeZero (2 ^ (3 * r)) := ⟨pow_ne_zero _ (by decide)⟩
    refine ⟨fun hx ↦ ?_, fun hdiv ↦ ?_⟩
    · have h2dvd : 2 ∣ 2 ^ (3 * (r + 1)) := dvd_pow_self 2 (by omega)
      have h2 : ∀ i : Fin 3, 2 ∣ (x i).val := fun i ↦ by
        have hz := (eval₂_zmod_two_normFormF8_eq_zero_iff _).mp <| by
          rw [← map_eval₂_intCast (ZMod.castHom h2dvd (ZMod 2)), hx, map_zero]
        have hi : ZMod.castHom h2dvd (ZMod 2) (x i) = 0 := congrFun hz i
        rwa [← ZMod.natCast_zmod_val (x i), map_natCast, ZMod.natCast_eq_zero_iff] at hi
      let y_int : Fin 3 → ℤ := fun i ↦ (((x i).val / 2 : ℕ) : ℤ)
      have hx_int : (fun i ↦ ((x i).val : ℤ)) = (2 : ℤ) • y_int := funext fun i ↦
        congrArg Int.ofNat (Nat.mul_div_cancel' (h2 i)).symm
      have hy_dvd : ((2 ^ (3 * r) : ℕ) : ℤ) ∣ MvPolynomial.eval y_int normFormF8 := by
        have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          ((eval₂_zmod_eq_intCast_eval normFormF8 x).symm.trans hx)
        rw [hx_int, eval_smul_vec_of_isHomogeneous isHomogeneous_normFormF8,
          show ((2 ^ (3 * (r + 1)) : ℕ) : ℤ) = (2 : ℤ) ^ 3 * ((2 ^ (3 * r) : ℕ) : ℤ) by
            rw [mul_add, pow_add]; push_cast; ring] at hx0
        exact (mul_dvd_mul_iff_left (by norm_num)).mp hx0
      let y : Fin 3 → ZMod (2 ^ (3 * r)) := fun i ↦ (((x i).val / 2 : ℕ) : ZMod (2 ^ (3 * r)))
      have hy0 : MvPolynomial.eval₂ (Int.castRingHom (ZMod (2 ^ (3 * r)))) y normFormF8 = 0 := by
        rw [show y = fun i ↦ Int.castRingHom (ZMod (2 ^ (3 * r))) (y_int i) from funext fun i ↦
          (Int.cast_natCast ((x i).val / 2)).symm, ← map_eval₂_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy_dvd
      intro i; have hmod : 2 ^ r ∣ ((x i).val / 2) % 2 ^ (3 * r) := by
        simpa only [y, ZMod.val_natCast] using (ih y).mp hy0 i
      rw [← Nat.mul_div_cancel' (h2 i), pow_succ', ← Nat.div_add_mod ((x i).val / 2) (2 ^ (3 * r))]
      exact Nat.mul_dvd_mul_left 2
        (dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _) hmod)
    · let y : Fin 3 → ℤ := fun i ↦ (((x i).val / 2 ^ (r + 1) : ℕ) : ℤ)
      have hx_int : (fun i ↦ ((x i).val : ℤ)) = ((2 ^ (r + 1) : ℕ) : ℤ) • y := funext fun i ↦
        congrArg Int.ofNat (Nat.mul_div_cancel' (hdiv i)).symm
      rw [eval₂_zmod_eq_intCast_eval, hx_int,
        eval_smul_vec_of_isHomogeneous isHomogeneous_normFormF8, ZMod.intCast_zmod_eq_zero_iff_dvd,
        show (((2 ^ (r + 1) : ℕ) : ℤ) ^ 3) = ((2 ^ (3 * (r + 1)) : ℕ) : ℤ) by
          push_cast; rw [← pow_mul, mul_comm]]
      exact dvd_mul_right _ _

/-- **`n = 3` sharpness witness**: for the anisotropic ternary norm form
`PaperLib.CubicForm.normFormF8`,
`N(2 ^ (3 * r)) = 2 ^ (6 * r)` and `N(2 ^ (3 * r)) / 2 ^ (3 * r * 2) = 1` for every `r : ℕ`. -/
theorem congruenceZeroCount_normFormF8_two_pow_three_mul (r : ℕ) :
    congruenceZeroCount normFormF8 (2 ^ (3 * r)) = 2 ^ (6 * r) ∧
      (congruenceZeroCount normFormF8 (2 ^ (3 * r)) : ℝ) / (2 : ℝ) ^ (3 * r * 2) = 1 := by
  have : NeZero (2 ^ (3 * r)) := ⟨pow_ne_zero _ (by decide)⟩
  have hlt_mul : ∀ u : Fin (2 ^ (2 * r)), 2 ^ r * u.val < 2 ^ (3 * r) := fun u ↦ by
    rw [show 3 * r = r + 2 * r by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left u.isLt (pow_pos (by decide : 0 < 2) r)
  have hcnt : congruenceZeroCount normFormF8 (2 ^ (3 * r)) = 2 ^ (6 * r) := by
    rw [congruenceZeroCount_eq_natCard, Nat.card_eq_fintype_card]
    let e : { x : Fin 3 → ZMod (2 ^ (3 * r)) //
        MvPolynomial.eval₂ (Int.castRingHom (ZMod (2 ^ (3 * r)))) x normFormF8 = 0 } ≃
        (Fin 3 → Fin (2 ^ (2 * r))) :=
      ⟨fun x i ↦ ⟨(x.1 i).val / 2 ^ r, Nat.div_lt_of_lt_mul <| by
          rw [← pow_add, show r + 2 * r = 3 * r by omega]; exact ZMod.val_lt (x.1 i)⟩,
       fun u ↦ ⟨fun i ↦ ((2 ^ r * (u i).val : ℕ) : ZMod (2 ^ (3 * r))),
          (normFormF8_zmod_two_pow_three_mul_iff r _).mpr fun i ↦ by
            rw [ZMod.val_natCast_of_lt (hlt_mul (u i))]; exact dvd_mul_right _ _⟩,
       fun x ↦ Subtype.ext <| funext fun i ↦ by
          dsimp; rw [Nat.mul_div_cancel' ((normFormF8_zmod_two_pow_three_mul_iff r x.1).mp x.2 i),
            ZMod.natCast_zmod_val],
       fun u ↦ funext fun i ↦ Fin.ext <| by
          dsimp; rw [ZMod.val_natCast_of_lt (hlt_mul (u i)),
            Nat.mul_div_right _ (pow_pos (by decide : 0 < 2) r)]⟩
    rw [Fintype.card_congr e, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, ← pow_mul]
    rw [show 2 * r * 3 = 6 * r by omega]
  exact ⟨hcnt, by rw [hcnt, show 3 * r * 2 = 6 * r by omega]; push_cast; simp⟩

/-- `2`-adic density vanishing witness on `PaperLib.CubicForm.lewisCounterexample9`. -/
theorem tendsto_congruenceZeroCount_lewisCounterexample9_two :
    Filter.Tendsto (fun k : ℕ ↦ (congruenceZeroCount lewisCounterexample9 (2 ^ k) : ℝ) /
      (2 : ℝ) ^ (k * 8)) Filter.atTop (nhds 0) := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  simpa using tendsto_congruenceZeroCount_prime_pow_div_zero_of_anisotropic (p := 2)
    (by simp) isHomogeneous_lewisCounterexample9 eval₂_padic_lewisCounterexample9_ne_zero

/-- Vanishing of the `2`-adic local density of `PaperLib.CubicForm.lewisCounterexample9`. -/
theorem localDensityReal_lewisCounterexample9_two_eq_zero
    (hsum : Summable (fun m : ℕ ↦ singularSeriesTerm lewisCounterexample9 (2 ^ m))) :
    localDensityReal lewisCounterexample9 2 = 0 := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  exact localDensityReal_eq_zero_of_anisotropic (by simp) isHomogeneous_lewisCounterexample9
    eval₂_padic_lewisCounterexample9_ne_zero hsum

private lemma diagCubic_cubicHessian_ones {σ : Type*} [Fintype σ] [DecidableEq σ] :
    PaperLib.MvPolynomial.cubicHessian (∑ k : σ, (MvPolynomial.X k : MvPolynomial σ ℤ) ^ 3)
      (fun _ ↦ 1) = Matrix.diagonal (fun _ : σ ↦ (6 : ℤ)) := by
  ext i j; rw [PaperLib.MvPolynomial.cubicHessian_apply, Matrix.diagonal_apply]
  simp only [map_sum, MvPolynomial.pderiv_pow, Nat.cast_ofNat]
  have hterm : ∀ k : σ, MvPolynomial.eval (fun _ : σ ↦ (1 : ℤ)) (MvPolynomial.pderiv i
      (3 * MvPolynomial.X k ^ 2 * MvPolynomial.pderiv j (MvPolynomial.X k))) =
      if k = j ∧ k = i then (6 : ℤ) else 0 := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; rw [MvPolynomial.pderiv_X_self, mul_one,
        show (3 : MvPolynomial σ ℤ) * MvPolynomial.X k ^ 2 =
          MvPolynomial.C 3 * MvPolynomial.X k ^ 2 by simp,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow]
      by_cases hki : k = i <;> simp [hki]
    · rw [MvPolynomial.pderiv_X_of_ne hkj]; simp [hkj]
  simp only [hterm]; by_cases hij : i = j
  · subst hij; simp [Finset.sum_ite_eq']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with h
      · exact absurd (h.2.symm.trans h.1) hij
      · rfl

/-- Concrete `10`-variable non-vacuity witness: `∑ i : Fin 10, X i ^ 3` has nonvanishing Hessian
determinant at `(1, ..., 1)`, a non-singular `ℚ_[p]`-zero, and a uniform positive congruence lower
bound at every prime `p`. -/
theorem exists_ten_var_cubicForm_nonsingular_padic_zero_all_primes :
    ∃ (C : MvPolynomial (Fin 10) ℤ) (x₀ : Fin 10 → ℤ),
      C.IsHomogeneous 3 ∧ (PaperLib.MvPolynomial.cubicHessian C x₀).det ≠ 0 ∧
      ∀ p : ℕ, [Fact p.Prime] →
        (∃ w : Fin 10 → ℚ_[p], w ≠ 0 ∧ MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w C = 0 ∧
          ∃ i : Fin 10,
            MvPolynomial.eval₂ (Int.castRingHom ℚ_[p]) w (MvPolynomial.pderiv i C) ≠ 0) ∧
        (∃ e : ℕ, ∀ k : ℕ, 2 * e + 1 ≤ k →
          (p : ℝ) ^ (-(((2 * e + 1) * 9 : ℕ) : ℤ)) ≤
            (congruenceZeroCount C (p ^ k) : ℝ) / (p : ℝ) ^ (k * 9)) := by
  let C : MvPolynomial (Fin 10) ℤ := ∑ i : Fin 10, MvPolynomial.X i ^ 3
  have hC : C.IsHomogeneous 3 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 3 fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i 3
  have hdet : (PaperLib.MvPolynomial.cubicHessian C (fun _ ↦ 1)).det ≠ 0 := by
    rw [diagCubic_cubicHessian_ones, Matrix.det_diagonal]; norm_num
  refine ⟨C, fun _ ↦ 1, hC, hdet, fun p _ ↦ ?_⟩
  obtain ⟨w, hw_ne, hw_zero, hns⟩ := exists_nonsingular_padic_zero_of_ten_vars (p := p)
    (by simp) hC (det_cubicHessian_map_rat_ne_zero hdet)
  obtain ⟨e, he⟩ := exists_congruenceZeroCount_prime_pow_ge_of_nonsingular_zero hC hw_ne hw_zero hns
  exact ⟨⟨w, hw_ne, hw_zero, hns⟩, ⟨e, by simpa using he⟩⟩

end ConcreteWitnesses

end PaperLib.CubicForm
