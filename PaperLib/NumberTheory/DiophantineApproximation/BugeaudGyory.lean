module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Units.Regulator

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Bugeaud–Győry Explicit Bound for Thue Equations

This module registers the explicit Bugeaud–Győry (1996, Theorem 3) upper bound for integer
solutions of irreducible Thue equations $F(x, y) = m$ over number fields as a canonical
`PaperLib` megatheorem, develops its structural-constant API, proves unconditional base cases under
standard Lean axioms ($m = 0$, bounded solutions $\max(|x|, |y|) \le 1$, and a universe-polymorphic
non-vacuity witness $X^3 - X^2 Y - 2 X Y^2 + Y^3 = -1$) as well as universe-polymorphic
hypothesis-sharpness refutations (Pell solutions of $X^2 - 2 Y^2 = 1$ at degree $2$, and
$(X - Y)^3 = 1$ for reducible degree-$3$ forms), and derives `@[megatheorem_corollary]`
consequences including exponential height bounds, finiteness, and an algebraic-integer norm-form
formulation $|N_{K/\mathbb{Q}}(x - y \theta)| = |m|$.

## Main definitions

- `PaperLib.NumberField.bugeaudGyoryConst`: explicit Bugeaud–Győry structural constant
  $c(r, n) = 3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}$.

## Main results

- `PaperLib.NumberField.bugeaudGyoryConst_def`,
  `PaperLib.NumberField.bugeaudGyoryConst_zero_right`,
  `PaperLib.NumberField.bugeaudGyoryConst_zero_left`,
  `PaperLib.NumberField.bugeaudGyoryConst_pos`,
  `PaperLib.NumberField.bugeaudGyoryConst_nonneg`,
  `PaperLib.NumberField.one_le_bugeaudGyoryConst`: positivity, boundary values, and lower bounds
  for $c(r, n)$.
- `PaperLib.NumberField.bugeaudGyory_thue_bound`: canonical `megatheorem` asserting
  $\log \max(|x|, |y|) \le c(r, n) R \max(\log R, 1) (R + \log(H B))$ for every integer solution
  $(x, y)$ of $Y^n f(X/Y) = m$ where $f \in \mathbb{Z}[X]$ is $\mathbb{Q}$-irreducible of degree
  $n \ge 3$ with root $\alpha$ generating $K = \mathbb{Q}(\alpha)$, unit rank $r$, and regulator
  $R$.
- `PaperLib.NumberField.bugeaudGyory_thue_bound_of_eq_zero`,
  `PaperLib.NumberField.bugeaudGyory_thue_bound_of_max_abs_le_one`: unconditional base cases under
  standard Lean axioms.
- `PaperLib.NumberField.not_bugeaudGyory_of_natDegree_two`,
  `PaperLib.NumberField.not_bugeaudGyory_of_not_irreducible`: universe-polymorphic
  hypothesis-sharpness refutations under standard Lean axioms showing necessity of $\deg f \ge 3$
  and $\mathbb{Q}$-irreducibility.
- `PaperLib.NumberField.bugeaudGyory_max_abs_le_exp`,
  `PaperLib.NumberField.bugeaudGyory_finite_solutions`,
  `PaperLib.NumberField.bugeaudGyory_thue_bound_of_abs_norm_eq`: `@[megatheorem_corollary]`
  consequences.

## References

- Y. Bugeaud and K. Győry, *Bounds for the solutions of Thue-Mahler equations and norm form
  equations*, Acta Arith. 74(3) (1996), 273–292, Theorem 3. DOI: `10.4064/aa-74-3-273-292`.
- A. Baker, *Contributions to the theory of diophantine equations I. On the representation of
  integers by binary forms*, Philos. Trans. Roy. Soc. London Ser. A 263 (1968), 173–191.
  DOI: `10.1098/rsta.1968.0010`.
- J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University
  Press, 2015. DOI: `10.1017/cbo9781316160749`.
- N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, Cambridge University Press,
  1998. DOI: `10.1017/cbo9781107359994`.

## Tags

Thue equation, Bugeaud-Gyory bound, Diophantine approximation, number field, regulator
-/

public section

open scoped NumberField Polynomial
open _root_.NumberField

namespace PaperLib.NumberField

/-! ### Structural Constant API -/

/-- The Bugeaud–Győry structural constant
$c(r, n) = 3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}$ for a Thue equation of degree $n$
over a number field of unit rank $r$. -/
noncomputable def bugeaudGyoryConst (r n : ℕ) : ℝ :=
  (3 : ℝ) ^ (r + 27) * (r + 1 : ℝ) ^ (7 * r + 19) * (n : ℝ) ^ (2 * n + 6 * r + 14)

/-- Defining formula for `PaperLib.NumberField.bugeaudGyoryConst`. -/
theorem bugeaudGyoryConst_def (r n : ℕ) :
    bugeaudGyoryConst r n =
      (3 : ℝ) ^ (r + 27) * (r + 1 : ℝ) ^ (7 * r + 19) * (n : ℝ) ^ (2 * n + 6 * r + 14) :=
  (rfl)

/-- At degree $n = 0$, `PaperLib.NumberField.bugeaudGyoryConst r 0` equals `0`. -/
@[simp]
theorem bugeaudGyoryConst_zero_right (r : ℕ) : bugeaudGyoryConst r 0 = 0 := by
  simp [bugeaudGyoryConst_def]

/-- At unit rank $r = 0$, `PaperLib.NumberField.bugeaudGyoryConst 0 n` simplifies to
$3^{27} n^{2 n + 14}$. -/
@[simp]
theorem bugeaudGyoryConst_zero_left (n : ℕ) :
    bugeaudGyoryConst 0 n = (3 : ℝ) ^ 27 * (n : ℝ) ^ (2 * n + 14) := by
  simp [bugeaudGyoryConst_def]

/-- Positivity of `PaperLib.NumberField.bugeaudGyoryConst r n` for every $n \ge 1$. -/
theorem bugeaudGyoryConst_pos (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < bugeaudGyoryConst r n := by
  rw [bugeaudGyoryConst_def]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- Nonnegativity of `PaperLib.NumberField.bugeaudGyoryConst r n` for all $r, n \in \mathbb{N}$. -/
theorem bugeaudGyoryConst_nonneg (r n : ℕ) : 0 ≤ bugeaudGyoryConst r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (bugeaudGyoryConst_pos r hn).le

/-- For $n \ge 1$, the Bugeaud–Győry structural constant satisfies
`1 ≤ bugeaudGyoryConst r n`. -/
theorem one_le_bugeaudGyoryConst (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ bugeaudGyoryConst r n := by
  rw [bugeaudGyoryConst_def]
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (r + 27) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (r + 1 : ℝ) ^ (7 * r + 19) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * n + 6 * r + 14) := one_le_pow₀ (by exact_mod_cast hn)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

/-! ### Private Helper Lemmas -/

private lemma bugeaudGyory_rhs_pos {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hn : 3 ≤ f.natDegree) {H B : ℝ}
    (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) {m : ℤ} (hB : max |(m : ℝ)| (Real.exp 1) ≤ B) :
    0 < bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
      max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  have hc : 0 < bugeaudGyoryConst (Units.rank K) f.natDegree :=
    bugeaudGyoryConst_pos _ (by omega)
  have hR : 0 < Units.regulator K := Units.regulator_pos K
  have : (1 : ℝ) ≤ max (Real.log (Units.regulator K)) 1 := le_max_right _ _
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hlead : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    have hnz : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    exact_mod_cast Int.one_le_abs hnz
  have hH1 : 1 ≤ H := hlead.trans (hH f.natDegree)
  have hBe : Real.exp 1 ≤ B := (le_max_right _ _).trans hB
  have hB_nonneg : 0 ≤ B := (Real.exp_pos 1).le.trans hBe
  have hHB : Real.exp 1 ≤ H * B := hBe.trans (le_mul_of_one_le_left hB_nonneg hH1)
  have hlogHB : 1 ≤ Real.log (H * B) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hHB
  positivity

private lemma eq_zero_of_homogenize_eq_zero {f : ℤ[X]}
    (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = 0) :
    x = 0 ∧ y = 0 := by
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hfQ_deg : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  rcases eq_or_ne y 0 with rfl | hy
  · have hval : f.coeff f.natDegree * x ^ f.natDegree = 0 := by
      have h0 := Polynomial.aeval_homogenize_of_eq_zero f f.natDegree ![(x : ℤ), 0] rfl
      have heq : MvPolynomial.aeval ![(x : ℤ), 0] (f.homogenize f.natDegree) =
          MvPolynomial.eval ![x, 0] (f.homogenize f.natDegree) := by
        rw [MvPolynomial.aeval_def]
        rfl
      rw [heq, hxy] at h0
      exact h0.symm
    have hxpow : x ^ f.natDegree = 0 :=
      (mul_eq_zero.mp hval).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
    exact ⟨eq_zero_of_pow_eq_zero hxpow, rfl⟩
  · exfalso
    have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
    have heval : MvPolynomial.aeval ![(x : ℚ), (y : ℚ)] (f.homogenize f.natDegree) =
        Polynomial.aeval ((x : ℚ) / (y : ℚ)) f * (y : ℚ) ^ f.natDegree :=
      Polynomial.aeval_homogenize le_rfl ![(x : ℚ), (y : ℚ)] hyQ
    have hzero : MvPolynomial.aeval ![(x : ℚ), (y : ℚ)] (f.homogenize f.natDegree) = 0 := by
      have hv : (fun i ↦ (algebraMap ℤ ℚ) (![x, y] i)) = ![(x : ℚ), (y : ℚ)] := by
        ext i
        fin_cases i <;> rfl
      have hmap := MvPolynomial.map_eval₂Hom (RingHom.id ℤ) ![x, y] (algebraMap ℤ ℚ)
        (f.homogenize f.natDegree)
      have hcomp : (algebraMap ℤ ℚ).comp (RingHom.id ℤ) = algebraMap ℤ ℚ := RingHom.comp_id _
      rw [hcomp, hv, ← MvPolynomial.aeval_eq_eval₂Hom] at hmap
      change (algebraMap ℤ ℚ) (MvPolynomial.eval ![x, y] (f.homogenize f.natDegree)) = _ at hmap
      rw [hxy, map_zero] at hmap
      exact hmap.symm
    rw [heval, mul_eq_zero, pow_eq_zero_iff (by omega)] at hzero
    have hroot : Polynomial.IsRoot (f.map (algebraMap ℤ ℚ)) ((x : ℚ) / (y : ℚ)) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hzero.resolve_right hyQ
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hf.isUnit_or_isUnit hq with hu | hu
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      exact one_ne_zero hdeg
    · have hq0 : q ≠ 0 := hu.ne_zero
      have hlin : (Polynomial.X - Polynomial.C ((x : ℚ) / (y : ℚ)) : ℚ[X]) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero _
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hlin hq0, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_eq_zero_of_isUnit hu, hfQ_deg] at hdeg
      omega

private noncomputable def cubicWitnessPoly : ℤ[X] :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - 2 * Polynomial.X + 1

private lemma cubicWitnessPoly_monic : cubicWitnessPoly.Monic := by
  rw [cubicWitnessPoly]
  monicity!

private lemma cubicWitnessPoly_natDegree : cubicWitnessPoly.natDegree = 3 := by
  rw [cubicWitnessPoly]
  compute_degree!

private lemma cubicWitnessPoly_irreducible_rat :
    Irreducible (cubicWitnessPoly.map (algebraMap ℤ ℚ)) := by
  refine cubicWitnessPoly_monic.irreducible_map_of_natDegree_eq_three
    cubicWitnessPoly_natDegree fun m hm ↦ ?_
  have hm' : m ^ 3 - m ^ 2 - 2 * m + 1 = 0 := by
    simpa [cubicWitnessPoly] using hm
  have hdvd : m ∣ 1 := ⟨-m ^ 2 + m + 2, by linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> omega

private lemma cubicWitnessPoly_coeff_abs_le (i : ℕ) :
    |(cubicWitnessPoly.coeff i : ℝ)| ≤ 2 := by
  have hc : |cubicWitnessPoly.coeff i| ≤ 2 := by
    rw [cubicWitnessPoly]
    rcases i with _ | _ | _ | _ | k <;>
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  exact_mod_cast hc

private def pellSeq : ℕ → ℤ × ℤ
  | 0 => (3, 2)
  | n + 1 => let p := pellSeq n; (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private lemma pellSeq_sq_sub (k : ℕ) :
    (pellSeq k).1 ^ 2 - 2 * (pellSeq k).2 ^ 2 = 1 := by
  induction k with
  | zero => norm_num [pellSeq]
  | succ k ih =>
    simp only [pellSeq]
    linear_combination ih

private lemma pellSeq_fst_ge (k : ℕ) : (2 : ℤ) ^ k ≤ (pellSeq k).1 ∧ 1 ≤ (pellSeq k).2 := by
  induction k with
  | zero => norm_num [pellSeq]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [pellSeq]
    constructor
    · rw [pow_succ']
      omega
    · omega

private lemma irreducible_X_sq_sub_two_rat :
    Irreducible (((Polynomial.X ^ 2 - 2 : ℤ[X])).map (algebraMap ℤ ℚ)) := by
  have hdeg :
      (((Polynomial.X ^ 2 - 2 : ℤ[X])).map (algebraMap ℤ ℚ)).natDegree ∈ Finset.Icc 1 3 := by
    have hmap : (((Polynomial.X ^ 2 - 2 : ℤ[X])).map (algebraMap ℤ ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
      rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl]
      compute_degree!
    rw [hmap]
    decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg fun q hq ↦ ?_
  have hq' : q ^ 2 = 2 := by
    simpa [sub_eq_zero] using hq
  have hnum : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have hq_mul : (q.num : ℚ) = q * (q.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp q.num_div_den
    have hq_sq : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      rw [hq_mul, mul_pow, hq']
    exact_mod_cast hq_sq
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h0 := congrArg Int.natAbs hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h0
  have h2dvd_sq : 2 ∣ q.num.natAbs ^ 2 := ⟨q.den ^ 2, hnat⟩
  have h2dvd_num : 2 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_sq
  rcases h2dvd_num with ⟨c, hc⟩
  have hnat' : 4 * c ^ 2 = 2 * q.den ^ 2 := by
    rw [hc, mul_pow] at hnat
    linarith
  have h2dvd_den_sq : 2 ∣ q.den ^ 2 := ⟨c ^ 2, by linarith⟩
  have h2dvd_den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_den_sq
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (hc ▸ dvd_mul_right 2 c) h2dvd_den
  rw [hcop] at hgcd
  omega

private lemma eval_homogenize_norm_eq
    {K : Type*} [Field K] [NumberField K]
    {θ : K} (hθ_int : IsIntegral ℤ θ)
    (hθ_top : IntermediateField.adjoin ℚ ({θ} : Set K) = ⊤) (x y : ℤ) :
    (MvPolynomial.eval ![x, y]
        ((minpoly ℤ (⟨θ, hθ_int⟩ : 𝓞 K)).homogenize (Module.finrank ℚ K)) : ℚ) =
      Algebra.norm ℚ ((x : K) - (y : K) * θ) := by
  let θ' : 𝓞 K := ⟨θ, hθ_int⟩
  set f : ℤ[X] := minpoly ℤ θ'
  have hrat : f.map (algebraMap ℤ ℚ) = minpoly ℚ θ :=
    (_root_.NumberField.RingOfIntegers.minpoly_rat_coe θ').symm
  have hfin : Module.finrank ℚ K = (minpoly ℚ θ).natDegree := by
    have h1 := IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ θ)
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set K)) =
        Module.finrank ℚ K :=
      ((IntermediateField.equivOfEq hθ_top).trans
        IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    rw [h2] at h1
    exact h1
  set p : ℂ[X] := (minpoly ℚ θ).map (algebraMap ℚ ℂ)
  have hp_mon : p.Monic := (minpoly.monic (IsIntegral.of_finite ℚ θ)).map _
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_nodup : p.roots.Nodup :=
    Polynomial.nodup_roots ((minpoly.irreducible (IsIntegral.of_finite ℚ θ)).separable.map)
  have hinj : Function.Injective (fun σ : K →+* ℂ ↦ σ θ) := by
    intro σ₁ σ₂ h12
    have htop_alg : Algebra.adjoin ℚ ({θ} : Set K) = ⊤ :=
      Algebra.adjoin_eq_top_of_primitive_element (IsIntegral.of_finite ℚ θ).isAlgebraic hθ_top
    have heq : RingHom.toRatAlgHom σ₁ = RingHom.toRatAlgHom σ₂ := by
      refine AlgHom.ext_of_adjoin_eq_top htop_alg fun z hz ↦ ?_
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact h12
    exact congrArg AlgHom.toRingHom heq
  have hroots_eq : p.roots = Finset.univ.val.map (fun σ : K →+* ℂ ↦ σ θ) := by
    have hset : p.roots.toFinset = Finset.univ.image (fun σ : K →+* ℂ ↦ σ θ) := by
      ext z
      rw [Multiset.mem_toFinset, _root_.NumberField.mem_roots_map_minpoly_iff, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, eq_comm]
    have hval := congrArg Finset.val hset
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp_nodup,
      Finset.image_val_of_injOn (fun σ₁ _ σ₂ _ h ↦ hinj h)] at hval
    exact hval
  have hdeg_p : p.natDegree = Module.finrank ℚ K := by
    rw [hfin, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hp_card : Multiset.card p.roots = Module.finrank ℚ K := by
    rw [hp_splits.natDegree_eq_card_roots.symm, hdeg_p]
  have hp_prod : p = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    hp_splits.eq_prod_roots_of_monic hp_mon
  have hhom_C : (f.homogenize (Module.finrank ℚ K)).map (Int.castRingHom ℂ) =
      (p.roots.map fun a ↦ MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1).prod := by
    have hmap : (Int.castRingHom ℂ) = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) :=
      RingHom.ext_int _ _
    rw [← Polynomial.homogenize_map, hmap, ← Polynomial.map_map, hrat]
    change p.homogenize (Module.finrank ℚ K) = _
    have hhom := Polynomial.homogenize_multiset_prod_X_sub_C p.roots
    rw [← hp_prod, hp_card] at hhom
    exact hhom
  have heval_C :
      ((MvPolynomial.eval ![x, y] (f.homogenize (Module.finrank ℚ K)) : ℤ) : ℂ) =
        (Algebra.norm ℚ ((x : K) - (y : K) * θ) : ℂ) := by
    have hv : (Int.castRingHom ℂ) ∘ ![x, y] = ![(x : ℂ), (y : ℂ)] := by
      ext i
      fin_cases i <;> simp
    have hlhs : ((MvPolynomial.eval ![x, y] (f.homogenize (Module.finrank ℚ K)) : ℤ) : ℂ) =
        MvPolynomial.eval ![(x : ℂ), (y : ℂ)]
          ((f.homogenize (Module.finrank ℚ K)).map (Int.castRingHom ℂ)) := by
      change (Int.castRingHom ℂ)
        (MvPolynomial.eval ![x, y] (f.homogenize (Module.finrank ℚ K))) = _
      rw [MvPolynomial.eval₂_comp, MvPolynomial.eval_map, hv]
    rw [hlhs, hhom_C, hroots_eq, Multiset.map_map, Function.comp_def,
      map_multiset_prod (MvPolynomial.eval ![(x : ℂ), (y : ℂ)])]
    have hprod_fin :
        (Multiset.map (MvPolynomial.eval ![(x : ℂ), (y : ℂ)])
            (Multiset.map (fun σ : K →+* ℂ ↦
              MvPolynomial.X 0 - MvPolynomial.C (σ θ) * MvPolynomial.X 1) Finset.univ.val)).prod =
          ∏ σ : K →+* ℂ, ((x : ℂ) - (y : ℂ) * σ θ) := by
      rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      simp [mul_comm]
    rw [hprod_fin, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ ((x : K) - (y : K) * θ)),
      Algebra.norm_eq_prod_embeddings ℚ ℂ ((x : K) - (y : K) * θ)]
    refine Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
      (fun σ : K →+* ℂ ↦ ((x : ℂ) - (y : ℂ) * σ θ))
      (fun φ : K →ₐ[ℚ] ℂ ↦ φ ((x : K) - (y : K) * θ)) fun σ ↦ ?_
    simp [RingHom.equivRatAlgHom_apply, map_sub, map_mul]
  exact_mod_cast heval_C

/-! ### Bugeaud–Győry Theorem (Canonical Megatheorem) -/

/-- **Bugeaud–Győry explicit bound for Thue equations**: for any number field $K$, any integer
polynomial $f \in \mathbb{Z}[X]$ irreducible over $\mathbb{Q}$ of degree $n \ge 3$ with a root
$\alpha \in K$ generating $K = \mathbb{Q}(\alpha)$, coefficient bound $H \ge \max_i |f_i|$,
right-hand side $m \in \mathbb{Z}$, parameter $B \ge \max(|m|, e)$, and any integer solution
$(x, y) \in \mathbb{Z}^2$ of the homogenized Thue equation $Y^n f(X/Y) = m$,
\[
  \log \max(|x|, |y|) \le c(r, n)\, R \max(\log R, 1)\bigl(R + \log(H B)\bigr),
\]
where $r = \mathrm{rank}(\mathcal{O}_K^\times)$ is the unit rank, $R$ is the regulator of $K$, and
$c(r, n) = 3^{r + 27} (r + 1)^{7 r + 19} n^{2 n + 6 r + 14}$.

Reference: Y. Bugeaud and K. Győry (1996), *Bounds for the solutions of Thue-Mahler equations and
norm form equations*, Acta Arith. 74(3), 273–292, Theorem 3 (DOI: `10.4064/aa-74-3-273-292`). -/
megatheorem bugeaudGyory_thue_bound
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    (α : K) (hα : Polynomial.aeval α f = 0)
    (hK : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    {H B : ℝ} (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H)
    (m : ℤ) (hB : max |(m : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m) :
    Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B))

/-! ### Unconditional Base Cases and Sharpness Counterexamples (Standard Axioms) -/

/-- **Unconditional $m = 0$ base case**: when the right-hand side vanishes, the unique integer
solution of an irreducible Thue equation of degree at least $3$ is $(0, 0)$, which trivially
satisfies the Bugeaud–Győry bound under standard Lean axioms. -/
theorem bugeaudGyory_thue_bound_of_eq_zero
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    {H B : ℝ} (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) (hB : max |(0 : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = 0) :
    Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  obtain ⟨rfl, rfl⟩ := eq_zero_of_homogenize_eq_zero hf hn hxy
  have hB' : max |((0 : ℤ) : ℝ)| (Real.exp 1) ≤ B := by simpa using hB
  simpa using (bugeaudGyory_rhs_pos (K := K) (m := 0) hn hH hB').le

/-- **Unconditional small-solution base case**: any integer solution with
$\max(|x|, |y|) \le 1$ has nonpositive $\log \max(|x|, |y|)$ and therefore satisfies the exact
Bugeaud–Győry upper bound under standard Lean axioms. -/
theorem bugeaudGyory_thue_bound_of_max_abs_le_one
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hn : 3 ≤ f.natDegree)
    {H B : ℝ} (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H)
    (m : ℤ) (hB : max |(m : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hsmall : max |(x : ℝ)| |(y : ℝ)| ≤ 1) :
    Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  have hlog : Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ 0 := by
    rcases le_or_gt (max |(x : ℝ)| |(y : ℝ)|) 0 with h0 | hpos
    · have heq0 : max |(x : ℝ)| |(y : ℝ)| = 0 :=
        le_antisymm h0 (le_max_of_le_left (abs_nonneg _))
      rw [heq0, Real.log_zero]
    · exact Real.log_nonpos hpos.le hsmall
  exact hlog.trans (bugeaudGyory_rhs_pos (K := K) hn hH hB).le

private def ULiftField.{u} (K₀ : Type) : Type u := ULift.{u} K₀

private lemma exists_ulift_numberField.{u}
    {K₀ : Type} [Field K₀] [NumberField K₀] {f : ℤ[X]}
    (α₀ : K₀) (hα₀ : Polynomial.aeval α₀ f = 0)
    (hK₀ : IntermediateField.adjoin ℚ ({α₀} : Set K₀) = ⊤) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (α : K),
      Polynomial.aeval α f = 0 ∧ IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ := by
  let e : ULiftField.{u} K₀ ≃ K₀ := Equiv.ulift
  let _ : Field (ULiftField.{u} K₀) := e.field
  let er : K₀ ≃+* ULiftField.{u} K₀ :=
    { toEquiv := e.symm
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : CharZero (ULiftField.{u} K₀) :=
    ⟨fun m n h ↦ Nat.cast_injective (R := K₀) (er.injective (by simpa [map_natCast] using h))⟩
  let ea : K₀ ≃ₐ[ℚ] ULiftField.{u} K₀ :=
    { er with
      commutes' := fun q ↦ by
        change er (algebraMap ℚ K₀ q) = algebraMap ℚ (ULiftField.{u} K₀) q
        exact map_ratCast er q }
  have : FiniteDimensional ℚ (ULiftField.{u} K₀) := ea.toLinearEquiv.finiteDimensional
  have : NumberField (ULiftField.{u} K₀) := ⟨⟩
  refine ⟨ULiftField.{u} K₀, inferInstance, inferInstance, ea α₀, ?_, ?_⟩
  · have hcomp : Polynomial.aeval (ea α₀) f = ea (Polynomial.aeval α₀ f) := by
      have hint : algebraMap ℤ (ULiftField.{u} K₀) = er.toRingHom.comp (algebraMap ℤ K₀) :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.aeval_def, hint]
      exact (Polynomial.hom_eval₂ f (algebraMap ℤ K₀) er.toRingHom α₀).symm
    rw [hcomp, hα₀, map_zero]
  · rw [eq_top_iff]
    intro z _
    have hz : ea.symm z ∈ IntermediateField.adjoin ℚ ({α₀} : Set K₀) := by
      rw [hK₀]
      trivial
    have hmem : ea (ea.symm z) ∈ IntermediateField.map ea.toAlgHom
        (IntermediateField.adjoin ℚ ({α₀} : Set K₀)) :=
      ⟨ea.symm z, hz, rfl⟩
    rw [ea.apply_symm_apply, IntermediateField.adjoin_map, Set.image_singleton] at hmem
    exact hmem

-- Non-vacuity witness under standard Lean axioms (universe-polymorphic in `u`): for
-- $f = X^3 - X^2 - 2 X + 1$, $K \cong \mathbb{Q}(\alpha)$, $H = 2$, $m = -1$, $B = e$, all
-- hypotheses of `bugeaudGyory_thue_bound` are jointly satisfied by the nontrivial solution
-- $(x, y) = (1, 1)$, which obeys the exact Bugeaud–Győry inequality unconditionally.
section
universe u
example :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (f : ℤ[X])
      (_ : Irreducible (f.map (algebraMap ℤ ℚ))) (_ : 3 ≤ f.natDegree)
      (α : K) (_ : Polynomial.aeval α f = 0)
      (_ : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
      (H B : ℝ) (_ : ∀ i, |(f.coeff i : ℝ)| ≤ H) (m : ℤ)
      (_ : max |(m : ℝ)| (Real.exp 1) ≤ B) (x y : ℤ),
      x ≠ 0 ∧ y ≠ 0 ∧ MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m ∧
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
          max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  have hirr : Irreducible (cubicWitnessPoly.map (algebraMap ℤ ℚ)) :=
    cubicWitnessPoly_irreducible_rat
  have : Fact (Irreducible (cubicWitnessPoly.map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K₀ := AdjoinRoot (cubicWitnessPoly.map (algebraMap ℤ ℚ))
  have hf_ne : cubicWitnessPoly.map (algebraMap ℤ ℚ) ≠ 0 := hirr.ne_zero
  have : FiniteDimensional ℚ K₀ := (AdjoinRoot.powerBasis hf_ne).finite
  have : NumberField K₀ := ⟨⟩
  let α₀ : K₀ := AdjoinRoot.root (cubicWitnessPoly.map (algebraMap ℤ ℚ))
  have hα₀ : Polynomial.aeval α₀ cubicWitnessPoly = 0 := by
    have halg : algebraMap ℤ K₀ =
        (AdjoinRoot.of (cubicWitnessPoly.map (algebraMap ℤ ℚ))).comp (algebraMap ℤ ℚ) :=
      RingHom.ext_int _ _
    rw [Polynomial.aeval_def, halg, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root (cubicWitnessPoly.map (algebraMap ℤ ℚ))
  have hK₀ : IntermediateField.adjoin ℚ ({α₀} : Set K₀) = ⊤ :=
    IntermediateField.adjoin_root_eq_top (cubicWitnessPoly.map (algebraMap ℤ ℚ))
  obtain ⟨K, _, _, α, hα, hK⟩ := exists_ulift_numberField.{u} α₀ hα₀ hK₀
  have hdeg : 3 ≤ cubicWitnessPoly.natDegree := by rw [cubicWitnessPoly_natDegree]
  have hB : max |((-1 : ℤ) : ℝ)| (Real.exp 1) ≤ Real.exp 1 := by
    rw [Int.cast_neg, Int.cast_one, abs_neg, abs_one]
    exact max_le (Real.one_le_exp zero_le_one) le_rfl
  have hsol : MvPolynomial.eval ![(1 : ℤ), 1]
      (cubicWitnessPoly.homogenize cubicWitnessPoly.natDegree) = -1 := by
    have h1 : ((1 : ℤ) : ℚ) ≠ 0 := one_ne_zero
    have hev := Polynomial.aeval_homogenize (S := ℤ) (K := ℚ)
      (le_rfl : cubicWitnessPoly.natDegree ≤ cubicWitnessPoly.natDegree)
      ![(1 : ℚ), 1] h1
    have hlhs : MvPolynomial.aeval ![(1 : ℚ), 1]
        (cubicWitnessPoly.homogenize cubicWitnessPoly.natDegree) =
        ((MvPolynomial.eval ![(1 : ℤ), 1]
          (cubicWitnessPoly.homogenize cubicWitnessPoly.natDegree) : ℤ) : ℚ) := by
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      have hv : (fun i ↦ (algebraMap ℤ ℚ) (![(1 : ℤ), 1] i)) = ![(1 : ℚ), 1] := by
        ext i
        fin_cases i <;> rfl
      have hmap := MvPolynomial.map_eval₂Hom (RingHom.id ℤ) ![(1 : ℤ), 1] (algebraMap ℤ ℚ)
        (cubicWitnessPoly.homogenize cubicWitnessPoly.natDegree)
      have hcomp : (algebraMap ℤ ℚ).comp (RingHom.id ℤ) = algebraMap ℤ ℚ := RingHom.comp_id _
      rw [hcomp, hv] at hmap
      exact hmap.symm
    rw [hlhs] at hev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_pow, mul_one] at hev
    have hval : Polynomial.aeval (1 : ℚ) cubicWitnessPoly = (-1 : ℚ) := by
      rw [cubicWitnessPoly]
      simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
      norm_num
    rw [hval] at hev
    exact_mod_cast hev
  refine ⟨K, inferInstance, inferInstance, cubicWitnessPoly, hirr, hdeg, α, hα, hK,
    2, Real.exp 1, cubicWitnessPoly_coeff_abs_le, -1, hB, 1, 1, one_ne_zero, one_ne_zero, hsol, ?_⟩
  exact bugeaudGyory_thue_bound_of_max_abs_le_one hdeg cubicWitnessPoly_coeff_abs_le (-1) hB
    (by simp)
end

private lemma eval_homogenize_rat_cast {f : ℤ[X]} {n : ℕ} (hn : f.natDegree ≤ n) {x y : ℤ}
    (hy : y ≠ 0) :
    ((MvPolynomial.eval ![x, y] (f.homogenize n) : ℤ) : ℚ) =
      Polynomial.aeval ((x : ℚ) / (y : ℚ)) f * (y : ℚ) ^ n := by
  have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hev := Polynomial.aeval_homogenize (S := ℤ) (K := ℚ) hn ![(x : ℚ), (y : ℚ)] hyQ
  have hv : (fun i ↦ (algebraMap ℤ ℚ) (![x, y] i)) = ![(x : ℚ), (y : ℚ)] := by
    ext i
    fin_cases i <;> rfl
  have hlhs : MvPolynomial.aeval ![(x : ℚ), (y : ℚ)] (f.homogenize n) =
      ((MvPolynomial.eval ![x, y] (f.homogenize n) : ℤ) : ℚ) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom]
    have hmap := MvPolynomial.map_eval₂Hom (RingHom.id ℤ) ![x, y] (algebraMap ℤ ℚ) (f.homogenize n)
    have hcomp : (algebraMap ℤ ℚ).comp (RingHom.id ℤ) = algebraMap ℤ ℚ := RingHom.comp_id _
    rw [hcomp, hv] at hmap
    exact hmap.symm
  exact hlhs.symm.trans hev

/-- **Sharpness counterexample (degree hypothesis $\deg f \ge 3$)**: the Bugeaud–Győry bound fails
at degree $n = 2$ in every universe, witnessed by the irreducible Pell equation
$X^2 - 2 Y^2 = 1$ over $K \cong \mathbb{Q}(\sqrt{2})$. -/
theorem not_bugeaudGyory_of_natDegree_two.{u} :
    ¬ ∀ {K : Type u} [Field K] [NumberField K]
      {f : ℤ[X]}, Irreducible (f.map (algebraMap ℤ ℚ)) → f.natDegree = 2 →
      ∀ (α : K), Polynomial.aeval α f = 0 →
      IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ →
      ∀ {H B : ℝ}, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      ∀ (m : ℤ), max |(m : ℝ)| (Real.exp 1) ≤ B →
      ∀ {x y : ℤ}, MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
          max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  intro hbound
  let f : ℤ[X] := Polynomial.X ^ 2 - 2
  have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) := irreducible_X_sq_sub_two_rat
  have : Fact (Irreducible (f.map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K₀ := AdjoinRoot (f.map (algebraMap ℤ ℚ))
  have hf_ne : f.map (algebraMap ℤ ℚ) ≠ 0 := hirr.ne_zero
  have : FiniteDimensional ℚ K₀ := (AdjoinRoot.powerBasis hf_ne).finite
  have : NumberField K₀ := ⟨⟩
  let α₀ : K₀ := AdjoinRoot.root (f.map (algebraMap ℤ ℚ))
  have hα₀ : Polynomial.aeval α₀ f = 0 := by
    have halg : algebraMap ℤ K₀ =
        (AdjoinRoot.of (f.map (algebraMap ℤ ℚ))).comp (algebraMap ℤ ℚ) :=
      RingHom.ext_int _ _
    rw [Polynomial.aeval_def, halg, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root (f.map (algebraMap ℤ ℚ))
  have hK₀ : IntermediateField.adjoin ℚ ({α₀} : Set K₀) = ⊤ :=
    IntermediateField.adjoin_root_eq_top (f.map (algebraMap ℤ ℚ))
  obtain ⟨K, _, _, α, hα, hK⟩ := exists_ulift_numberField.{u} α₀ hα₀ hK₀
  have hdeg : f.natDegree = 2 := by
    dsimp [f]
    rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl]
    compute_degree!
  have hH : ∀ i, |(f.coeff i : ℝ)| ≤ 2 := by
    intro i
    have hc : |f.coeff i| ≤ 2 := by
      rw [show f = Polynomial.X ^ 2 - Polynomial.C 2 from rfl, Polynomial.coeff_sub]
      rcases i with _ | _ | _ | k <;>
        simp [Polynomial.coeff_X_pow]
    exact_mod_cast hc
  have hB : max |((1 : ℤ) : ℝ)| (Real.exp 1) ≤ Real.exp 1 := by
    rw [Int.cast_one, abs_one]
    exact max_le (Real.one_le_exp zero_le_one) le_rfl
  let C : ℝ := bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
    max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (2 * Real.exp 1))
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp C)
  let x : ℤ := (pellSeq k).1
  let y : ℤ := (pellSeq k).2
  have hx_ge : (2 : ℤ) ^ k ≤ x := (pellSeq_fst_ge k).1
  have hy_ge : 1 ≤ y := (pellSeq_fst_ge k).2
  have hsol : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = 1 := by
    have hy0 : y ≠ 0 := by omega
    have hcast := eval_homogenize_rat_cast (x := x) (le_refl f.natDegree) hy0
    have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    have hval : Polynomial.aeval ((x : ℚ) / (y : ℚ)) f * (y : ℚ) ^ f.natDegree = (1 : ℚ) := by
      rw [hdeg]
      have hfval : Polynomial.aeval ((x : ℚ) / (y : ℚ)) f =
          ((x : ℚ) / (y : ℚ)) ^ 2 - 2 := by
        dsimp [f]
        rw [map_sub, map_pow, map_ofNat, Polynomial.aeval_X]
      rw [hfval, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hyQ)]
      exact_mod_cast pellSeq_sq_sub k
    exact_mod_cast hcast.trans hval
  have hlog : C < Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h2_x : (2 : ℝ) ^ k ≤ (x : ℝ) := by exact_mod_cast hx_ge
    have hmax : Real.exp C < max |(x : ℝ)| |(y : ℝ)| := by
      have hxmax : (x : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| :=
        (le_abs_self (x : ℝ)).trans (le_max_left _ _)
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos C) hmax
    rwa [Real.log_exp] at hlt
  exact not_le_of_gt hlog (hbound hirr hdeg α hα hK hH 1 hB hsol)

/-- **Sharpness counterexample (irreducibility hypothesis)**: dropping $\mathbb{Q}$-irreducibility
at degree $3$ fails Bugeaud–Győry's bound in every universe, witnessed by $f = (X - 1)^3$ over
$K \cong \mathbb{Q}$ and the family $(x, y) = (k + 1, k)$ solving $(X - Y)^3 = 1$. -/
theorem not_bugeaudGyory_of_not_irreducible.{u} :
    ¬ ∀ {K : Type u} [Field K] [NumberField K]
      {f : ℤ[X]}, ¬ Irreducible (f.map (algebraMap ℤ ℚ)) → 3 ≤ f.natDegree →
      ∀ (α : K), Polynomial.aeval α f = 0 →
      IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ →
      ∀ {H B : ℝ}, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      ∀ (m : ℤ), max |(m : ℝ)| (Real.exp 1) ≤ B →
      ∀ {x y : ℤ}, MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
          max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  intro hbound
  let f : ℤ[X] := (Polynomial.X - 1) ^ 3
  have hnotirr : ¬ Irreducible (f.map (algebraMap ℤ ℚ)) := by
    intro hirr
    have hfac : f.map (algebraMap ℤ ℚ) =
        (Polynomial.X - 1) * (Polynomial.X - 1) ^ 2 := by
      simp [f, pow_succ']
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (Polynomial.X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : ((Polynomial.X - 1 : ℚ[X]) ^ 2).natDegree = 2 := by compute_degree!
      omega
  have hdeg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree!
  have hH : ∀ i, |(f.coeff i : ℝ)| ≤ 3 := by
    intro i
    have hfexp : f = Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1 := by
      dsimp [f]
      ring
    have hc : |f.coeff i| ≤ 3 := by
      rw [hfexp]
      rcases i with _ | _ | _ | _ | k <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    exact_mod_cast hc
  have hB : max |((1 : ℤ) : ℝ)| (Real.exp 1) ≤ Real.exp 1 := by
    rw [Int.cast_one, abs_one]
    exact max_le (Real.one_le_exp zero_le_one) le_rfl
  have htop₀ : IntermediateField.adjoin ℚ ({(1 : ℚ)} : Set ℚ) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact IntermediateField.algebraMap_mem _ z
  obtain ⟨K, _, _, α, hα, hK⟩ :=
    exists_ulift_numberField.{u} (K₀ := ℚ) (f := f) (1 : ℚ) (by simp [f]) htop₀
  let C : ℝ := bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
    max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (3 * Real.exp 1))
  obtain ⟨k, hk⟩ := exists_nat_gt (max (Real.exp C) 1)
  have hk_gt1 : 1 < k := by
    have h1 : (1 : ℝ) < (k : ℝ) := (le_max_right (Real.exp C) 1).trans_lt hk
    exact_mod_cast h1
  let x : ℤ := (k : ℤ) + 1
  let y : ℤ := (k : ℤ)
  have hsol : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = 1 := by
    have hy0 : y ≠ 0 := by omega
    have hcast := eval_homogenize_rat_cast (x := x) (le_refl f.natDegree) hy0
    have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    have hval : Polynomial.aeval ((x : ℚ) / (y : ℚ)) f * (y : ℚ) ^ f.natDegree = (1 : ℚ) := by
      rw [hdeg]
      have hfval : Polynomial.aeval ((x : ℚ) / (y : ℚ)) f =
          ((x : ℚ) / (y : ℚ) - 1) ^ 3 := by
        simp [f]
      have hdiff : (x : ℚ) / (y : ℚ) - 1 = 1 / (y : ℚ) := by
        dsimp [x, y]
        field_simp [hyQ]
        push_cast
        ring
      rw [hfval, hdiff, div_pow, one_pow, one_div_mul_cancel (pow_ne_zero 3 hyQ)]
    exact_mod_cast hcast.trans hval
  have hlog : C < Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    have hmax : Real.exp C < max |(x : ℝ)| |(y : ℝ)| := by
      have hk_exp : Real.exp C < (k : ℝ) := (le_max_left (Real.exp C) 1).trans_lt hk
      have hxmax : (x : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| :=
        (le_abs_self (x : ℝ)).trans (le_max_left _ _)
      have hx_eq : (x : ℝ) = (k : ℝ) + 1 := by
        dsimp [x]
        push_cast
        rfl
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos C) hmax
    rwa [Real.log_exp] at hlt
  exact not_le_of_gt hlog (hbound hnotirr (by omega) α hα hK hH 1 hB hsol)

/-! ### `@[megatheorem_corollary]` Consequences -/

/-- **Exponential form of the Bugeaud–Győry bound**:
$\max(|x|, |y|) \le \exp\bigl(c(r, n)\, R \max(\log R, 1)(R + \log(H B))\bigr)$. -/
@[megatheorem_corollary]
theorem bugeaudGyory_max_abs_le_exp
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    (α : K) (hα : Polynomial.aeval α f = 0)
    (hK : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    {H B : ℝ} (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H)
    (m : ℤ) (hB : max |(m : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hxy : MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) = m) :
    max |(x : ℝ)| |(y : ℝ)| ≤
      Real.exp (bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B))) := by
  rcases eq_or_lt_of_le (le_max_of_le_left (abs_nonneg (x : ℝ))) with hx0 | hpos
  · rw [← hx0]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (bugeaudGyory_thue_bound hf hn α hα hK hH m hB hxy)

/-- **Effective finiteness of Thue equations** from Bugeaud–Győry's explicit bound. -/
@[megatheorem_corollary]
theorem bugeaudGyory_finite_solutions
    {K : Type*} [Field K] [NumberField K]
    {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hn : 3 ≤ f.natDegree)
    (α : K) (hα : Polynomial.aeval α f = 0)
    (hK : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤) (m : ℤ) :
    {p : ℤ × ℤ | MvPolynomial.eval ![p.1, p.2] (f.homogenize f.natDegree) = m}.Finite := by
  classical
  let H : ℝ := (Finset.range (f.natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun i ↦ |(f.coeff i : ℝ)|
  have hH : ∀ i, |(f.coeff i : ℝ)| ≤ H := by
    intro i
    by_cases hi : i < f.natDegree + 1
    · exact Finset.le_sup' (fun j ↦ |(f.coeff j : ℝ)|) (Finset.mem_range.mpr hi)
    · have h0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, Int.cast_zero, abs_zero]
      exact (abs_nonneg _).trans
        (Finset.le_sup' (fun j ↦ |(f.coeff j : ℝ)|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ f.natDegree)))
  let B : ℝ := max |(m : ℝ)| (Real.exp 1)
  let Rbound : ℝ := Real.exp (bugeaudGyoryConst (Units.rank K) f.natDegree * Units.regulator K *
    max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)))
  let N : ℤ := Int.ceil Rbound
  let box : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  refine box.finite_toSet.subset ?_
  rintro ⟨x, y⟩ hxy
  have hle := (bugeaudGyory_max_abs_le_exp hf hn α hα hK hH m le_rfl hxy).trans (Int.le_ceil Rbound)
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx : |x| ≤ N := by exact_mod_cast (le_max_left _ _).trans hle
  have hy : |y| ≤ N := by exact_mod_cast (le_max_right _ _).trans hle
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

/-- **Norm-form Bugeaud–Győry bound**: if $\theta \in K$ is an algebraic integer with
$\mathbb{Q}(\theta) = K$ and $[K : \mathbb{Q}] \ge 3$, then every integer solution $(x, y)$ of
$|N_{K/\mathbb{Q}}(x - \theta y)| = |m|$ satisfies Bugeaud–Győry's bound for the minimal
polynomial of $\theta$ over $\mathbb{Z}$. -/
@[megatheorem_corollary]
theorem bugeaudGyory_thue_bound_of_abs_norm_eq
    {K : Type*} [Field K] [NumberField K]
    (hd : 3 ≤ Module.finrank ℚ K)
    {θ : K} (hθ_int : IsIntegral ℤ θ)
    (hθ_top : IntermediateField.adjoin ℚ ({θ} : Set K) = ⊤)
    {H B : ℝ}
    (hH : ∀ i, |((minpoly ℤ (⟨θ, hθ_int⟩ : 𝓞 K)).coeff i : ℝ)| ≤ H)
    {m : ℤ} (hB : max |(m : ℝ)| (Real.exp 1) ≤ B)
    {x y : ℤ} (hnorm : |Algebra.norm ℚ ((x : K) - (y : K) * θ)| = |(m : ℚ)|) :
    Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      bugeaudGyoryConst (Units.rank K) (Module.finrank ℚ K) * Units.regulator K *
        max (Real.log (Units.regulator K)) 1 * (Units.regulator K + Real.log (H * B)) := by
  let θ' : 𝓞 K := ⟨θ, hθ_int⟩
  set f : ℤ[X] := minpoly ℤ θ'
  have hrat : f.map (algebraMap ℤ ℚ) = minpoly ℚ θ :=
    (_root_.NumberField.RingOfIntegers.minpoly_rat_coe θ').symm
  have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    rw [hrat]
    exact minpoly.irreducible (IsIntegral.of_finite ℚ θ)
  have hdeg : f.natDegree = Module.finrank ℚ K := by
    have hq_deg : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
    have h1 := IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ θ)
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({θ} : Set K)) =
        Module.finrank ℚ K :=
      ((IntermediateField.equivOfEq hθ_top).trans
        IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    rw [h2, ← hrat, hq_deg] at h1
    exact h1.symm
  have hθ_root : Polynomial.aeval θ f = 0 := by
    rw [← TauCeti.NumberField.aeval_minpoly_rat_eq_aeval_minpoly_int (θ := θ') θ]
    exact minpoly.aeval ℚ θ
  let m' : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree)
  have hm'_eq : (m' : ℚ) = Algebra.norm ℚ ((x : K) - (y : K) * θ) := by
    dsimp [m']
    rw [hdeg]
    exact eval_homogenize_norm_eq hθ_int hθ_top x y
  have hB' : max |(m' : ℝ)| (Real.exp 1) ≤ B := by
    have habs : |(m' : ℝ)| = |(m : ℝ)| := by
      have hq : |(m' : ℚ)| = |(m : ℚ)| := by rw [hm'_eq, hnorm]
      exact_mod_cast hq
    rwa [habs]
  have hres := bugeaudGyory_thue_bound hirr (hdeg.symm ▸ hd) θ hθ_root hθ_top hH m' hB' rfl
  rwa [hdeg] at hres

end PaperLib.NumberField
