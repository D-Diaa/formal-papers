module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.HeightLogForm
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.Evaluation
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Absolute Logarithmic Weil Height Inequalities and Placewise Liouville Bounds

This module develops textbook-suitable inequalities for the absolute logarithmic Weil height
`NumberField.absLogHeight₁` and placewise Liouville lower bounds over number fields and `ℚ`,
building on Mathlib, TauCeti, and `PaperLib.NumberField.BakerThueMahler` under standard Lean
axioms.

## Main results

* Division and product arithmetic for `NumberField.absLogHeight₁`: `absLogHeight₁_intCast`,
  `absLogHeight₁_div_le`, `absLogHeight₁_prod_zpow_le`, `absLogHeight₁_prod_zpow_div_le`,
  `absLogHeight₁_finprod_zpow_le`, `absLogHeight₁_finprod_zpow_div_le`, and
  `absLogHeight₁_pow_sub_pow_le`.
* Univariate and multivariate polynomial height upper bounds: `absLogHeight₁_eval_mvPolynomial_le`,
  `absLogHeight₁_eval_mvPolynomial_le_totalDegree`, `absLogHeight₁_eval_polynomial_le`, and
  `absLogHeight₁_aeval_intPoly_le`.
* Relative field-extension norm and trace inequalities: `absLogHeight₁_algebraNorm_le` and
  `absLogHeight₁_algebraTrace_le` (reusing `NumberField.absLogHeight₁_map` for embedding
  invariance).
* General finite-place and multi-place ultrametric Liouville inequalities:
  `neg_finrank_mul_absLogHeight₁_le_log_adicAbv`, `liouville_adicAbv_sub_ge`,
  `liouville_adicAbv_prod_zpow_sub_one_ge`,
  `neg_finrank_mul_absLogHeight₁_le_sum_log_normalizedAbsValue`,
  `liouville_sum_log_adicAbv_prod_zpow_sub_one_ge`,
  `liouville_sum_log_normalizedAbsValue_prod_zpow_sub_one_ge`, and
  `liouville_padicValRat_prod_zpow_sub_one_le`.
* Archimedean real and complex linear-form Liouville lower bounds:
  `liouville_abs_realLogForm_ge`, `liouville_log_abs_realLogForm_ge`, `liouville_norm_logForm_ge`,
  `liouville_log_norm_logForm_ge`, and `liouville_log_norm_logForm_add_two_pi_I_ge`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4,
  Cambridge University Press, 2006.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer-Verlag, 2000.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open scoped BigOperators _root_.NumberField
open PaperLib.NumberField.BakerThueMahler

private lemma finrank_pos_real (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

private lemma logHeight₁_eq_finrank_mul_absLogHeight₁ {K : Type*} [Field K] [NumberField K]
    (x : K) :
    Height.logHeight₁ x = (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ x := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos_real K).ne'
  rw [NumberField.absLogHeight₁_eq_div]
  field_simp [hd]

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (le_trans zero_le_one (hf i hi))
    (finset_one_le_prod (s.erase i) f fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))

private lemma nonarch_finset_sum_le {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hna : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K) {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using hB0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (hna (f a) (∑ i ∈ s, f i)) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section DivisionAndProducts

/-- Absolute logarithmic Weil height of an integer cast into a characteristic-zero field. -/
theorem absLogHeight₁_intCast {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    NumberField.absLogHeight₁ (n : K) = Real.log |(n : ℝ)| := by
  have hcast : (n : K) = ((n : ℚ) : K) := by norm_cast
  rw [hcast, NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max]
  have hden : (n : ℚ).den = 1 := Rat.den_intCast n
  have hnum : (n : ℚ).num = n := Rat.num_intCast n
  rw [hden, hnum]
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hge : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
    rw [max_eq_left hge, Nat.cast_natAbs, Int.cast_abs]

variable {K : Type*} [Field K] [NumberField K]

/-- Subadditivity of `NumberField.absLogHeight₁` under division. -/
theorem absLogHeight₁_div_le (x y : K) :
    NumberField.absLogHeight₁ (x / y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
  rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_div_le x y) hd.le

/-- Upper bound on the absolute logarithmic Weil height of a finite product of integer powers. -/
theorem absLogHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (x : ι → K) (b : ι → ℤ) :
    NumberField.absLogHeight₁ (∏ i ∈ s, x i ^ b i) ≤
      ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i) := by
  calc
    NumberField.absLogHeight₁ (∏ i ∈ s, x i ^ b i) ≤
        ∑ i ∈ s, NumberField.absLogHeight₁ (x i ^ b i) :=
      absLogHeight₁_prod_le s (fun i ↦ x i ^ b i)
    _ = ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact absLogHeight₁_zpow (x i) (b i)

/-- Upper bound on the absolute logarithmic Weil height of a quotient of finite integer-power
products. -/
theorem absLogHeight₁_prod_zpow_div_le {ι κ : Type*} (s : Finset ι) (x : ι → K) (a : ι → ℤ)
    (t : Finset κ) (y : κ → K) (b : κ → ℤ) :
    NumberField.absLogHeight₁ ((∏ i ∈ s, x i ^ a i) / (∏ j ∈ t, y j ^ b j)) ≤
      (∑ i ∈ s, ((a i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i)) +
        ∑ j ∈ t, ((b j).natAbs : ℝ) * NumberField.absLogHeight₁ (y j) := by
  refine le_trans (absLogHeight₁_div_le _ _) ?_
  exact add_le_add (absLogHeight₁_prod_zpow_le s x a) (absLogHeight₁_prod_zpow_le t y b)

/-- Upper bound on the absolute logarithmic Weil height of a `finprod` of integer powers with
finitely supported exponents. -/
theorem absLogHeight₁_finprod_zpow_le {ι : Type*} (x : ι → K) (b : ι → ℤ)
    (hb : b.support.Finite) :
    NumberField.absLogHeight₁ (∏ᶠ i, x i ^ b i) ≤
      ∑ᶠ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i) := by
  have hmul : (Function.mulSupport fun i ↦ x i ^ b i) ⊆ hb.toFinset := by
    intro i hi
    rw [Function.mem_mulSupport] at hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply hi
    rw [h0, zpow_zero]
  have hadd : (Function.support fun i ↦ ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i)) ⊆
      hb.toFinset := by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    apply hi
    simp [h0]
  rw [finprod_eq_prod_of_mulSupport_subset _ hmul,
    finsum_eq_sum_of_support_subset _ hadd]
  exact absLogHeight₁_prod_zpow_le hb.toFinset x b

/-- Upper bound on the absolute logarithmic Weil height of a quotient of `finprod`s of integer
powers with finitely supported exponents. -/
theorem absLogHeight₁_finprod_zpow_div_le {ι κ : Type*} (x : ι → K) (a : ι → ℤ)
    (ha : a.support.Finite) (y : κ → K) (b : κ → ℤ) (hb : b.support.Finite) :
    NumberField.absLogHeight₁ ((∏ᶠ i, x i ^ a i) / (∏ᶠ j, y j ^ b j)) ≤
      (∑ᶠ i, ((a i).natAbs : ℝ) * NumberField.absLogHeight₁ (x i)) +
        ∑ᶠ j, ((b j).natAbs : ℝ) * NumberField.absLogHeight₁ (y j) := by
  refine le_trans (absLogHeight₁_div_le _ _) ?_
  exact add_le_add (absLogHeight₁_finprod_zpow_le x a ha)
    (absLogHeight₁_finprod_zpow_le y b hb)

/-- Upper bound on the absolute logarithmic Weil height of `α ^ a - β ^ b` for `a, b : ℤ`. -/
theorem absLogHeight₁_pow_sub_pow_le (α β : K) (a b : ℤ) :
    NumberField.absLogHeight₁ (α ^ a - β ^ b) ≤
      (a.natAbs : ℝ) * NumberField.absLogHeight₁ α +
        (b.natAbs : ℝ) * NumberField.absLogHeight₁ β + Real.log 2 := by
  have h := absLogHeight₁_sub_le (α ^ a) (β ^ b)
  rw [absLogHeight₁_zpow α a, absLogHeight₁_zpow β b] at h
  linarith

end DivisionAndProducts

section PolynomialHeights

variable {K : Type*} [Field K] [NumberField K]

private lemma mulHeight₁_mvPolynomial_eval_le {σ : Type*} (s : Finset σ)
    (P : MvPolynomial σ K) (hs : P.vars ⊆ s) (α : σ → K) :
    Height.mulHeight₁ (MvPolynomial.eval α P) ≤
      ((max P.support.card 1 : ℕ) : ℝ) ^ Module.finrank ℚ K *
        (∏ m ∈ P.support, Height.mulHeight₁ (P.coeff m)) *
        ∏ i ∈ s, Height.mulHeight₁ (α i) ^ P.degreeOf i := by
  classical
  set C : ℝ := ((max P.support.card 1 : ℕ) : ℝ)
  have hC1 : (1 : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast le_max_right P.support.card 1
  have hcard_le_C : (P.support.card : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast le_max_left P.support.card 1
  have hdeg_le : ∀ m ∈ P.support, ∀ i : σ, m i ≤ P.degreeOf i := by
    intro m hm i
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m i) hm
  have hvar_zero : ∀ m ∈ P.support, ∀ i : σ, i ∉ s → m i = 0 := by
    intro m hm i hi
    by_contra hm0
    have him : i ∈ P.vars := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
      exact ⟨m, MvPolynomial.mem_support_iff.mp hm, Finsupp.mem_support_iff.mpr hm0⟩
    exact hi (hs him)
  have heval : MvPolynomial.eval α P =
      ∑ m ∈ P.support, P.coeff m * ∏ i ∈ s, α i ^ m i := by
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    refine Finsupp.prod_of_support_subset m ?_ _ (fun _ _ ↦ pow_zero _)
    intro i hi
    by_contra his
    exact Finsupp.mem_support_iff.mp hi (hvar_zero m hm i his)
  have harch_bound : ∀ v : NumberField.InfinitePlace K,
      max (v (MvPolynomial.eval α P)) 1 ≤
        C * (∏ m ∈ P.support, max (v (P.coeff m)) 1) *
          ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i := by
    intro v
    have hprod_c : 1 ≤ ∏ m ∈ P.support, max (v (P.coeff m)) 1 :=
      finset_one_le_prod _ _ fun m _ ↦ le_max_right _ _
    have hprod_a : 1 ≤ ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i :=
      finset_one_le_prod _ _ fun i _ ↦ one_le_pow₀ (le_max_right _ _)
    have hrhs_ge :
        1 ≤ C * (∏ m ∈ P.support, max (v (P.coeff m)) 1) *
          ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hprod_c) hprod_a
    refine max_le ?_ hrhs_ge
    rw [heval]
    have hterm : ∀ m ∈ P.support,
        v (P.coeff m * ∏ i ∈ s, α i ^ m i) ≤
          (∏ k ∈ P.support, max (v (P.coeff k)) 1) *
            ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i := by
      intro m hm
      rw [map_mul, map_prod]
      have hc : v (P.coeff m) ≤ ∏ k ∈ P.support, max (v (P.coeff k)) 1 :=
        le_trans (le_max_left _ _)
          (finset_single_le_prod P.support (fun k ↦ max (v (P.coeff k)) 1)
            (fun k _ ↦ le_max_right _ _) hm)
      have ha : (∏ i ∈ s, v (α i ^ m i)) ≤ ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg v _) fun i _ ↦ ?_
        rw [map_pow]
        exact le_trans (pow_le_pow_left₀ (apply_nonneg v _) (le_max_left _ _) (m i))
          (pow_le_pow_right₀ (le_max_right _ _) (hdeg_le m hm i))
      exact mul_le_mul hc ha (Finset.prod_nonneg fun i _ ↦ apply_nonneg v _)
        (le_trans zero_le_one hprod_c)
    calc
      v (∑ m ∈ P.support, P.coeff m * ∏ i ∈ s, α i ^ m i) ≤
          ∑ m ∈ P.support, v (P.coeff m * ∏ i ∈ s, α i ^ m i) :=
        v.1.sum_le _ _
      _ ≤ ∑ _m ∈ P.support,
            (∏ k ∈ P.support, max (v (P.coeff k)) 1) *
              ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i :=
        Finset.sum_le_sum hterm
      _ = (P.support.card : ℝ) * ((∏ k ∈ P.support, max (v (P.coeff k)) 1) *
            ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * ((∏ k ∈ P.support, max (v (P.coeff k)) 1) *
            ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i) :=
        mul_le_mul_of_nonneg_right hcard_le_C (mul_nonneg (le_trans zero_le_one hprod_c)
          (le_trans zero_le_one hprod_a))
      _ = C * (∏ k ∈ P.support, max (v (P.coeff k)) 1) *
            ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i := by ring
  have harch_prod :
      (∏ v : NumberField.InfinitePlace K, max (v (MvPolynomial.eval α P)) 1 ^ v.mult) ≤
        C ^ Module.finrank ℚ K *
          (∏ m ∈ P.support,
            ∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult) *
          ∏ i ∈ s,
            (∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) ^ P.degreeOf i := by
    calc
      (∏ v : NumberField.InfinitePlace K, max (v (MvPolynomial.eval α P)) 1 ^ v.mult) ≤
          ∏ v : NumberField.InfinitePlace K,
            (C * (∏ m ∈ P.support, max (v (P.coeff m)) 1) *
              ∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i) ^ v.mult := by
        refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
        exact pow_le_pow_left₀ (by positivity) (harch_bound v) v.mult
      _ = (∏ v : NumberField.InfinitePlace K, C ^ v.mult) *
            (∏ v : NumberField.InfinitePlace K,
              (∏ m ∈ P.support, max (v (P.coeff m)) 1) ^ v.mult) *
            (∏ v : NumberField.InfinitePlace K,
              (∏ i ∈ s, max (v (α i)) 1 ^ P.degreeOf i) ^ v.mult) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = C ^ Module.finrank ℚ K *
            (∏ m ∈ P.support,
              ∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult) *
            ∏ i ∈ s,
              (∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) ^ P.degreeOf i := by
        congr 1
        · congr 1
          · rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
              NumberField.totalWeight_eq_finrank]
          · simp_rw [← Finset.prod_pow]
            exact Finset.prod_comm
        · simp_rw [← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact Finset.prod_congr rfl fun v _ ↦ pow_right_comm _ _ _
  have hnonarch_bound : ∀ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      max (v.val (MvPolynomial.eval α P)) 1 ≤
        (∏ m ∈ P.support, max (v.val (P.coeff m)) 1) *
          ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i := by
    intro v
    have hna := Height.AdmissibleAbsValues.isNonarchimedean (K := K) v.val v.property
    have hprod_c : 1 ≤ ∏ m ∈ P.support, max (v.val (P.coeff m)) 1 :=
      finset_one_le_prod _ _ fun m _ ↦ le_max_right _ _
    have hprod_a : 1 ≤ ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i :=
      finset_one_le_prod _ _ fun i _ ↦ one_le_pow₀ (le_max_right _ _)
    have hrhs_ge :
        1 ≤ (∏ m ∈ P.support, max (v.val (P.coeff m)) 1) *
          ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i :=
      one_le_mul_of_one_le_of_one_le hprod_c hprod_a
    refine max_le ?_ hrhs_ge
    rw [heval]
    refine nonarch_finset_sum_le v.val hna P.support _ (le_trans zero_le_one hrhs_ge) fun m hm ↦ ?_
    rw [map_mul, map_prod]
    have hc : v.val (P.coeff m) ≤ ∏ k ∈ P.support, max (v.val (P.coeff k)) 1 :=
      le_trans (le_max_left _ _)
        (finset_single_le_prod P.support (fun k ↦ max (v.val (P.coeff k)) 1)
          (fun k _ ↦ le_max_right _ _) hm)
    have ha : (∏ i ∈ s, v.val (α i ^ m i)) ≤ ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ v.val.nonneg _) fun i _ ↦ ?_
      rw [map_pow]
      exact le_trans (pow_le_pow_left₀ (v.val.nonneg _) (le_max_left _ _) (m i))
        (pow_le_pow_right₀ (le_max_right _ _) (hdeg_le m hm i))
    exact mul_le_mul hc ha (Finset.prod_nonneg fun i _ ↦ v.val.nonneg _)
      (le_trans zero_le_one hprod_c)
  have hsupp_eval :
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val (MvPolynomial.eval α P)) 1).HasFiniteMulSupport := by
    simpa [ciSup_unique] using
      Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal (fun _ : Unit ↦ MvPolynomial.eval α P)
  have hsupp_c : ∀ m : σ →₀ ℕ,
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val (P.coeff m)) 1).HasFiniteMulSupport := by
    intro m
    simpa [ciSup_unique] using
      Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal (fun _ : Unit ↦ P.coeff m)
  have hsupp_a : ∀ i : σ,
      (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
        max (v.val (α i)) 1).HasFiniteMulSupport := by
    intro i
    simpa [ciSup_unique] using
      Height.hasFiniteMulSupport_max_iSup_nonarchAbsVal (fun _ : Unit ↦ α i)
  let F : Finset (Height.AdmissibleAbsValues.nonarchAbsVal (K := K)) :=
    hsupp_eval.toFinset ∪
      ((P.support.biUnion fun m ↦ (hsupp_c m).toFinset) ∪
        (s.biUnion fun i ↦ (hsupp_a i).toFinset))
  have hF_eval :
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
        max (v.val (MvPolynomial.eval α P)) 1) =
        ∏ v ∈ F, max (v.val (MvPolynomial.eval α P)) 1 :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦
      Finset.mem_union_left _ (hsupp_eval.mem_toFinset.mpr hv)
  have hF_c : ∀ m ∈ P.support,
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val (P.coeff m)) 1) =
        ∏ v ∈ F, max (v.val (P.coeff m)) 1 := by
    intro m hm
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨m, hm, (hsupp_c m).mem_toFinset.mpr hv⟩))
  have hF_a : ∀ i ∈ s,
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val (α i)) 1) =
        ∏ v ∈ F, max (v.val (α i)) 1 := by
    intro i hi
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, hi, (hsupp_a i).mem_toFinset.mpr hv⟩))
  have hnonarch_prod :
      (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
          max (v.val (MvPolynomial.eval α P)) 1) ≤
        (∏ m ∈ P.support,
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val (P.coeff m)) 1) *
        ∏ i ∈ s,
          (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
            max (v.val (α i)) 1) ^ P.degreeOf i := by
    rw [hF_eval]
    rw [Finset.prod_congr rfl fun m hm ↦ hF_c m hm]
    rw [Finset.prod_congr rfl fun i hi ↦ congrArg (· ^ P.degreeOf i) (hF_a i hi)]
    calc
      ∏ v ∈ F, max (v.val (MvPolynomial.eval α P)) 1 ≤
          ∏ v ∈ F, ((∏ m ∈ P.support, max (v.val (P.coeff m)) 1) *
            ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i) :=
        Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hnonarch_bound v
      _ = (∏ v ∈ F, ∏ m ∈ P.support, max (v.val (P.coeff m)) 1) *
            ∏ v ∈ F, ∏ i ∈ s, max (v.val (α i)) 1 ^ P.degreeOf i := Finset.prod_mul_distrib
      _ = (∏ m ∈ P.support, ∏ v ∈ F, max (v.val (P.coeff m)) 1) *
            ∏ i ∈ s, (∏ v ∈ F, max (v.val (α i)) 1) ^ P.degreeOf i := by
        congr 1
        · exact Finset.prod_comm
        · rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_pow]
  have hmul_eq : ∀ x : K,
      Height.mulHeight₁ x =
        (∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult) *
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val x) 1 := by
    intro x
    rw [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq]
    rfl
  rw [hmul_eq (MvPolynomial.eval α P)]
  rw [Finset.prod_congr rfl fun m _ ↦ hmul_eq (P.coeff m)]
  rw [Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ P.degreeOf i) (hmul_eq (α i))]
  have hna_nonneg :
      0 ≤ ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
        max (v.val (MvPolynomial.eval α P)) 1 := by
    rw [hF_eval]
    exact Finset.prod_nonneg fun v _ ↦ by positivity
  have harch_rhs_nonneg :
      0 ≤ C ^ Module.finrank ℚ K *
        (∏ m ∈ P.support, ∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult) *
        ∏ i ∈ s, (∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) ^ P.degreeOf i := by
    have h1 : 0 ≤ ∏ m ∈ P.support,
        ∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult :=
      Finset.prod_nonneg fun m _ ↦ Finset.prod_nonneg fun v _ ↦ by positivity
    have h2 : 0 ≤ ∏ i ∈ s,
        (∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) ^ P.degreeOf i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (Finset.prod_nonneg fun v _ ↦ by positivity) _
    positivity
  calc
    (∏ v : NumberField.InfinitePlace K, max (v (MvPolynomial.eval α P)) 1 ^ v.mult) *
        (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
          max (v.val (MvPolynomial.eval α P)) 1) ≤
      (C ^ Module.finrank ℚ K *
        (∏ m ∈ P.support, ∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult) *
        ∏ i ∈ s,
          (∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) ^ P.degreeOf i) *
      ((∏ m ∈ P.support,
          ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val (P.coeff m)) 1) *
        ∏ i ∈ s,
          (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
            max (v.val (α i)) 1) ^ P.degreeOf i) :=
      mul_le_mul harch_prod hnonarch_prod hna_nonneg harch_rhs_nonneg
    _ = C ^ Module.finrank ℚ K *
          (∏ m ∈ P.support,
            (∏ v : NumberField.InfinitePlace K, max (v (P.coeff m)) 1 ^ v.mult) *
              ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
                max (v.val (P.coeff m)) 1) *
          ∏ i ∈ s,
            ((∏ v : NumberField.InfinitePlace K, max (v (α i)) 1 ^ v.mult) *
              ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
                max (v.val (α i)) 1) ^ P.degreeOf i := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      ring

/-- Upper bound on the absolute logarithmic Weil height of a multivariate polynomial evaluation
`MvPolynomial.eval α P` over any finite variable set containing `P.vars`. -/
theorem absLogHeight₁_eval_mvPolynomial_le_of_vars_subset {σ : Type*}
    (s : Finset σ) (P : MvPolynomial σ K) (hs : P.vars ⊆ s) (α : σ → K) :
    NumberField.absLogHeight₁ (MvPolynomial.eval α P) ≤
      Real.log (P.support.card : ℝ) +
        (∑ m ∈ P.support, NumberField.absLogHeight₁ (P.coeff m)) +
        ∑ i ∈ s, (P.degreeOf i : ℝ) * NumberField.absLogHeight₁ (α i) := by
  classical
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, NumberField.absLogHeight₁_zero, MvPolynomial.support_zero,
      Finset.card_empty, Nat.cast_zero, Real.log_zero, Finset.sum_empty, add_zero,
      MvPolynomial.degreeOf_zero, zero_mul, Finset.sum_const_zero, le_refl]
  · have hcard : 1 ≤ P.support.card := Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hP)
    have hmax : ((max P.support.card 1 : ℕ) : ℝ) = (P.support.card : ℝ) := by
      exact_mod_cast max_eq_left hcard
    have hmul := mulHeight₁_mvPolynomial_eval_le s P hs α
    rw [hmax] at hmul
    have hpos_lhs : 0 < Height.mulHeight₁ (MvPolynomial.eval α P) := Height.mulHeight₁_pos _
    have _hpos_card : (0 : ℝ) < (P.support.card : ℝ) := by exact_mod_cast hcard
    have hpos_c : ∀ m ∈ P.support, 0 < Height.mulHeight₁ (P.coeff m) := fun m _ ↦
      Height.mulHeight₁_pos _
    have hpos_a : ∀ i ∈ s, 0 < Height.mulHeight₁ (α i) ^ P.degreeOf i := fun i _ ↦
      pow_pos (Height.mulHeight₁_pos _) _
    have hlog := Real.log_le_log hpos_lhs hmul
    rw [← Height.logHeight₁_eq_log_mulHeight₁,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow,
      Real.log_prod (fun m hm ↦ (hpos_c m hm).ne'),
      Real.log_prod (fun i hi ↦ (hpos_a i hi).ne')] at hlog
    have hlog_c :
        (∑ m ∈ P.support, Real.log (Height.mulHeight₁ (P.coeff m))) =
          ∑ m ∈ P.support, Height.logHeight₁ (P.coeff m) :=
      Finset.sum_congr rfl fun m _ ↦ (Height.logHeight₁_eq_log_mulHeight₁ _).symm
    have hlog_a :
        (∑ i ∈ s, Real.log (Height.mulHeight₁ (α i) ^ P.degreeOf i)) =
          ∑ i ∈ s, (P.degreeOf i : ℝ) * Height.logHeight₁ (α i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.log_pow, Height.logHeight₁_eq_log_mulHeight₁]
    rw [hlog_c, hlog_a] at hlog
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
    have hdiv := div_le_div_of_nonneg_right hlog hd.le
    rw [← NumberField.absLogHeight₁_eq_div] at hdiv
    simp_rw [logHeight₁_eq_finrank_mul_absLogHeight₁] at hdiv
    have hne : (Module.finrank ℚ K : ℝ) ≠ 0 := hd.ne'
    calc
      NumberField.absLogHeight₁ (MvPolynomial.eval α P) ≤
          ((Module.finrank ℚ K : ℝ) * Real.log (P.support.card : ℝ) +
            ∑ m ∈ P.support, (Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (P.coeff m) +
            ∑ i ∈ s, (P.degreeOf i : ℝ) *
              ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α i))) /
            (Module.finrank ℚ K : ℝ) := hdiv
      _ = Real.log (P.support.card : ℝ) +
            (∑ m ∈ P.support, NumberField.absLogHeight₁ (P.coeff m)) +
            ∑ i ∈ s, (P.degreeOf i : ℝ) * NumberField.absLogHeight₁ (α i) := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hne, Finset.sum_div, Finset.sum_div]
        have hc_eq :
            (∑ m ∈ P.support,
              ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (P.coeff m)) /
                (Module.finrank ℚ K : ℝ)) =
              ∑ m ∈ P.support, NumberField.absLogHeight₁ (P.coeff m) :=
          Finset.sum_congr rfl fun m _ ↦ mul_div_cancel_left₀ _ hne
        have ha_eq :
            (∑ i ∈ s,
              ((P.degreeOf i : ℝ) *
                ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α i))) /
                (Module.finrank ℚ K : ℝ)) =
              ∑ i ∈ s, (P.degreeOf i : ℝ) * NumberField.absLogHeight₁ (α i) :=
          Finset.sum_congr rfl fun i _ ↦ by field_simp [hne]
        rw [hc_eq, ha_eq]

/-- Upper bound on the absolute logarithmic Weil height of a multivariate polynomial evaluation
`MvPolynomial.eval α P` over a finite variable type `σ`. -/
theorem absLogHeight₁_eval_mvPolynomial_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) (α : σ → K) :
    NumberField.absLogHeight₁ (MvPolynomial.eval α P) ≤
      Real.log (P.support.card : ℝ) +
        (∑ m ∈ P.support, NumberField.absLogHeight₁ (P.coeff m)) +
        ∑ i : σ, (P.degreeOf i : ℝ) * NumberField.absLogHeight₁ (α i) :=
  absLogHeight₁_eval_mvPolynomial_le_of_vars_subset Finset.univ P (Finset.subset_univ _) α

/-- Total-degree form of the multivariate polynomial height upper bound. -/
theorem absLogHeight₁_eval_mvPolynomial_le_totalDegree {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) (α : σ → K) :
    NumberField.absLogHeight₁ (MvPolynomial.eval α P) ≤
      Real.log (P.support.card : ℝ) +
        (∑ m ∈ P.support, NumberField.absLogHeight₁ (P.coeff m)) +
        (P.totalDegree : ℝ) * ∑ i : σ, NumberField.absLogHeight₁ (α i) := by
  refine le_trans (absLogHeight₁_eval_mvPolynomial_le P α) ?_
  have hsum :
      (∑ i : σ, (P.degreeOf i : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
        (P.totalDegree : ℝ) * ∑ i : σ, NumberField.absLogHeight₁ (α i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (NumberField.zero_le_absLogHeight₁ (α i))
    have hdeg : P.degreeOf i ≤ P.totalDegree := by
      rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      refine le_trans ?_ (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    exact_mod_cast hdeg
  linarith

private lemma coeff_toMvPolynomial_unit {R : Type*} [CommSemiring R] (P : Polynomial R)
    (m : Unit →₀ ℕ) :
    (Polynomial.toMvPolynomial () P).coeff m = P.coeff (m ()) := by
  have hm : m = Finsupp.single () (m ()) := Finsupp.ext fun u ↦ by cases u; simp
  conv_lhs => rw [Polynomial.as_sum_support P, map_sum]
  rw [MvPolynomial.coeff_sum]
  simp_rw [Polynomial.toMvPolynomial_monomial, MvPolynomial.coeff_monomial]
  have hsingle : ∀ i : ℕ, (Finsupp.single () i = m) ↔ i = m () := by
    intro i
    rw [hm]
    exact ⟨fun h ↦ by simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) h, fun h ↦ by simp [h]⟩
  simp_rw [hsingle]
  by_cases hmem : m () ∈ P.support
  · rw [Finset.sum_ite_eq' P.support (m ()) (fun i ↦ P.coeff i)]
    split_ifs
    rfl
  · rw [Finset.sum_ite_eq' P.support (m ()) (fun i ↦ P.coeff i)]
    split_ifs
    exact (Polynomial.notMem_support_iff.mp hmem).symm

private lemma sum_toMvPolynomial_unit {R : Type*} [CommSemiring R] (P : Polynomial R)
    (f : R → ℝ) :
    (∑ m ∈ (Polynomial.toMvPolynomial () P).support,
        f ((Polynomial.toMvPolynomial () P).coeff m)) =
      ∑ n ∈ P.support, f (P.coeff n) := by
  refine Finset.sum_bij (fun m _ ↦ m ()) ?_ ?_ ?_ ?_
  · intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_toMvPolynomial_unit] at hm
    exact Polynomial.mem_support_iff.mpr hm
  · intro m₁ _ m₂ _ h12
    exact Finsupp.ext fun u ↦ by cases u; exact h12
  · intro n hn
    refine ⟨Finsupp.single () n, ?_, Finsupp.single_eq_same⟩
    rw [MvPolynomial.mem_support_iff, coeff_toMvPolynomial_unit, Finsupp.single_eq_same]
    exact Polynomial.mem_support_iff.mp hn
  · intro m _
    rw [coeff_toMvPolynomial_unit]

private lemma degreeOf_toMvPolynomial_unit_le {R : Type*} [CommSemiring R] (P : Polynomial R) :
    MvPolynomial.degreeOf () (Polynomial.toMvPolynomial () P) ≤ P.natDegree := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_toMvPolynomial_unit] at hm
  exact Polynomial.le_natDegree_of_ne_zero hm

/-- Upper bound on the absolute logarithmic Weil height of a univariate polynomial evaluation
`P.eval α` over a number field `K`. -/
theorem absLogHeight₁_eval_polynomial_le (P : Polynomial K) (α : K) :
    NumberField.absLogHeight₁ (P.eval α) ≤
      Real.log (P.support.card : ℝ) +
        (∑ n ∈ P.support, NumberField.absLogHeight₁ (P.coeff n)) +
        (P.natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  set Q : MvPolynomial Unit K := Polynomial.toMvPolynomial () P
  have hQ_eval : MvPolynomial.eval (fun _ : Unit ↦ α) Q = P.eval α :=
    MvPolynomial.eval_toMvPolynomial (fun _ : Unit ↦ α) () P
  have hle := absLogHeight₁_eval_mvPolynomial_le Q (fun _ ↦ α)
  rw [hQ_eval] at hle
  have hcard : Q.support.card = P.support.card := by
    have hs := sum_toMvPolynomial_unit P (fun _ ↦ (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] using hs
  have hcoeff :
      (∑ m ∈ Q.support, NumberField.absLogHeight₁ (Q.coeff m)) =
        ∑ n ∈ P.support, NumberField.absLogHeight₁ (P.coeff n) :=
    sum_toMvPolynomial_unit P NumberField.absLogHeight₁
  have hdeg : (Q.degreeOf () : ℝ) ≤ (P.natDegree : ℝ) := by
    exact_mod_cast degreeOf_toMvPolynomial_unit_le P
  rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hle
  rw [hcard, hcoeff] at hle
  have hmul : (Q.degreeOf () : ℝ) * NumberField.absLogHeight₁ α ≤
      (P.natDegree : ℝ) * NumberField.absLogHeight₁ α :=
    mul_le_mul_of_nonneg_right hdeg (NumberField.zero_le_absLogHeight₁ α)
  linarith

/-- Sharp `L¹`-norm upper bound on the absolute logarithmic Weil height of an integer polynomial
evaluation `Polynomial.aeval α P` over a number field `K`. -/
theorem absLogHeight₁_aeval_intPoly_le (P : Polynomial ℤ) (α : K) :
    NumberField.absLogHeight₁ (Polynomial.aeval α P) ≤
      Real.log (∑ n ∈ P.support, |(P.coeff n : ℝ)|) +
        (P.natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, NumberField.absLogHeight₁_zero, Polynomial.support_zero,
      Finset.sum_empty, Real.log_zero, Polynomial.natDegree_zero, Nat.cast_zero, zero_mul,
      add_zero, le_refl]
  · set Q : MvPolynomial Unit ℤ := Polynomial.toMvPolynomial () P
    have hQ_eval : MvPolynomial.aeval (fun _ : Unit ↦ α) Q = Polynomial.aeval α P :=
      MvPolynomial.aeval_toMvPolynomial (fun _ : Unit ↦ α) () P
    have hle := Height.logHeight₁_aeval_le (P := Q) (L := fun _ ↦ P.natDegree)
      (fun _ ↦ degreeOf_toMvPolynomial_unit_le P) (fun _ ↦ α)
    rw [hQ_eval, NumberField.totalWeight_eq_finrank] at hle
    have hsum_coeff :
        (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) = ∑ n ∈ P.support, |(P.coeff n : ℝ)| :=
      sum_toMvPolynomial_unit P (fun c : ℤ ↦ |(c : ℝ)|)
    rw [hsum_coeff] at hle
    rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hle
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_pos_real K
    have hdiv := div_le_div_of_nonneg_right hle hd.le
    rw [← NumberField.absLogHeight₁_eq_div, logHeight₁_eq_finrank_mul_absLogHeight₁] at hdiv
    have hne : (Module.finrank ℚ K : ℝ) ≠ 0 := hd.ne'
    calc
      NumberField.absLogHeight₁ (Polynomial.aeval α P) ≤
          ((Module.finrank ℚ K : ℝ) * Real.log (∑ n ∈ P.support, |(P.coeff n : ℝ)|) +
            (P.natDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α)) /
            (Module.finrank ℚ K : ℝ) := hdiv
      _ = Real.log (∑ n ∈ P.support, |(P.coeff n : ℝ)|) +
            (P.natDegree : ℝ) * NumberField.absLogHeight₁ α := by
        field_simp [hne]

end PolynomialHeights

section FieldExtensions

/-- Upper bound on the absolute logarithmic Weil height of `Algebra.norm K x` for any finite
extension of number fields `L / K`. -/
theorem absLogHeight₁_algebraNorm_le {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (x : L) :
    NumberField.absLogHeight₁ (Algebra.norm K x) ≤
      (Module.finrank K L : ℝ) * NumberField.absLogHeight₁ x := by
  let E := AlgebraicClosure K
  let M : IntermediateField K E := IntermediateField.normalClosure K L E
  have hfin_KM : FiniteDimensional K M := normalClosure.is_finiteDimensional K L E
  have hfin_QM : Module.Finite ℚ M := Module.Finite.trans K M
  have hNF_M : NumberField M := ⟨⟩
  have hnorm_E : (algebraMap K E) (Algebra.norm K x) = ∏ σ : L →ₐ[K] E, σ x :=
    Algebra.norm_eq_prod_embeddings K E x
  let liftHom : (L →ₐ[K] E) → (L →ₐ[K] M) := fun σ ↦
    σ.codRestrict M.toSubalgebra fun y ↦
      AlgHom.fieldRange_le_normalClosure σ ⟨y, rfl⟩
  have hnorm_M : (algebraMap K M) (Algebra.norm K x) = ∏ σ : L →ₐ[K] E, liftHom σ x := by
    apply M.val.injective
    change M.val ((algebraMap K M) (Algebra.norm K x)) = M.val (∏ σ : L →ₐ[K] E, liftHom σ x)
    have h1 : M.val ((algebraMap K M) (Algebra.norm K x)) = (algebraMap K E) (Algebra.norm K x) :=
      rfl
    rw [h1, hnorm_E, map_prod]
    rfl
  rw [← NumberField.absLogHeight₁_map (algebraMap K M), hnorm_M]
  calc
    NumberField.absLogHeight₁ (∏ σ : L →ₐ[K] E, liftHom σ x) ≤
        ∑ σ : L →ₐ[K] E, NumberField.absLogHeight₁ (liftHom σ x) :=
      absLogHeight₁_prod_le Finset.univ (fun σ ↦ liftHom σ x)
    _ = ∑ _σ : L →ₐ[K] E, NumberField.absLogHeight₁ x := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact NumberField.absLogHeight₁_map (liftHom σ).toRingHom x
    _ = (Module.finrank K L : ℝ) * NumberField.absLogHeight₁ x := by
      rw [Finset.sum_const, Finset.card_univ, AlgHom.card K L E, nsmul_eq_mul]

/-- Upper bound on the absolute logarithmic Weil height of `Algebra.trace K L x` for any finite
extension of number fields `L / K`. -/
theorem absLogHeight₁_algebraTrace_le {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (x : L) :
    NumberField.absLogHeight₁ (Algebra.trace K L x) ≤
      Real.log (Module.finrank K L : ℝ) +
        (Module.finrank K L : ℝ) * NumberField.absLogHeight₁ x := by
  let E := AlgebraicClosure K
  let M : IntermediateField K E := IntermediateField.normalClosure K L E
  have hfin_KM : FiniteDimensional K M := normalClosure.is_finiteDimensional K L E
  have hfin_QM : Module.Finite ℚ M := Module.Finite.trans K M
  have hNF_M : NumberField M := ⟨⟩
  have htr_E : (algebraMap K E) (Algebra.trace K L x) = ∑ σ : L →ₐ[K] E, σ x :=
    trace_eq_sum_embeddings E
  let liftHom : (L →ₐ[K] E) → (L →ₐ[K] M) := fun σ ↦
    σ.codRestrict M.toSubalgebra fun y ↦
      AlgHom.fieldRange_le_normalClosure σ ⟨y, rfl⟩
  have htr_M : (algebraMap K M) (Algebra.trace K L x) = ∑ σ : L →ₐ[K] E, liftHom σ x := by
    apply M.val.injective
    change M.val ((algebraMap K M) (Algebra.trace K L x)) = M.val (∑ σ : L →ₐ[K] E, liftHom σ x)
    have h1 : M.val ((algebraMap K M) (Algebra.trace K L x)) =
        (algebraMap K E) (Algebra.trace K L x) := rfl
    rw [h1, htr_E, map_sum]
    rfl
  rw [← NumberField.absLogHeight₁_map (algebraMap K M), htr_M]
  calc
    NumberField.absLogHeight₁ (∑ σ : L →ₐ[K] E, liftHom σ x) ≤
        Real.log ((Finset.univ : Finset (L →ₐ[K] E)).card : ℝ) +
          ∑ σ : L →ₐ[K] E, NumberField.absLogHeight₁ (liftHom σ x) :=
      absLogHeight₁_sum_le Finset.univ (fun σ ↦ liftHom σ x)
    _ = Real.log (Module.finrank K L : ℝ) +
          (Module.finrank K L : ℝ) * NumberField.absLogHeight₁ x := by
      have hcard : (Finset.univ : Finset (L →ₐ[K] E)).card = Module.finrank K L :=
        AlgHom.card K L E
      rw [hcard]
      congr 1
      have hsum : (∑ σ : L →ₐ[K] E, NumberField.absLogHeight₁ (liftHom σ x)) =
          ∑ _σ : L →ₐ[K] E, NumberField.absLogHeight₁ x := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact NumberField.absLogHeight₁_map (liftHom σ).toRingHom x
      rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]

end FieldExtensions

section UltrametricLiouville

variable {K : Type*} [Field K] [NumberField K]

/-- Single finite-place logarithmic Liouville lower bound in terms of
`NumberField.HeightOneSpectrum.adicAbv`. -/
theorem neg_finrank_mul_absLogHeight₁_le_log_adicAbv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {α : K} (_hα : α ≠ 0) :
    -(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α ≤
      Real.log (NumberField.HeightOneSpectrum.adicAbv K v α) := by
  have habs := TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ (Sum.inl v) α
  rw [TauCeti.GlobalNumberFields.normalizedAbsValue_inl,
    logHeight₁_eq_finrank_mul_absLogHeight₁] at habs
  have hneg := neg_le_of_abs_le habs
  simpa only [neg_mul] using hneg

/-- Multiplicative form of the single finite-place Liouville lower bound. -/
theorem exp_neg_finrank_mul_absLogHeight₁_le_adicAbv
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {α : K} (hα : α ≠ 0) :
    Real.exp (-(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α) ≤
      NumberField.HeightOneSpectrum.adicAbv K v α := by
  have hpos : 0 < NumberField.HeightOneSpectrum.adicAbv K v α :=
    AbsoluteValue.pos _ hα
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (neg_finrank_mul_absLogHeight₁_le_log_adicAbv v hα)

/-- Multiplicative finite-place Liouville lower bound for the difference `α - β` of distinct
elements. -/
theorem liouville_adicAbv_sub_ge (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {α β : K} (h : α ≠ β) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + NumberField.absLogHeight₁ α + NumberField.absLogHeight₁ β)) ≤
      NumberField.HeightOneSpectrum.adicAbv K v (α - β) := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr h
  have hliou := exp_neg_finrank_mul_absLogHeight₁_le_adicAbv v hne
  have hs := absLogHeight₁_sub_le α β
  have _hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_pos_real K).le
  refine le_trans (Real.exp_le_exp.mpr ?_) hliou
  nlinarith

/-- Finite-place Liouville lower bound on `Real.log (adicAbv K v (∏ α i ^ b i - 1))` when
nonzero. -/
theorem liouville_adicAbv_prod_zpow_sub_one_ge {ι : Type*}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : Finset ι) (α : ι → K) (b : ι → ℤ)
    (hne : ∏ i ∈ s, α i ^ b i ≠ 1) :
    -(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      Real.log (NumberField.HeightOneSpectrum.adicAbv K v ((∏ i ∈ s, α i ^ b i) - 1)) := by
  have hsub_ne : (∏ i ∈ s, α i ^ b i) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hliou := neg_finrank_mul_absLogHeight₁_le_log_adicAbv v hsub_ne
  have hs := absLogHeight₁_sub_le (∏ i ∈ s, α i ^ b i) (1 : K)
  rw [NumberField.absLogHeight₁_one, add_zero] at hs
  have hprod := absLogHeight₁_prod_zpow_le s α b
  have _hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_pos_real K).le
  nlinarith

/-- Multi-place product-formula Liouville lower bound over any finite set of global places `S`
(finite and infinite simultaneously). -/
theorem neg_finrank_mul_absLogHeight₁_le_sum_log_normalizedAbsValue
    (S : Finset (TauCeti.GlobalNumberFields.Place K)) {α : K} (_hα : α ≠ 0) :
    -(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α ≤
      ∑ v ∈ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) := by
  classical
  have hsupp_log := TauCeti.GlobalNumberFields.hasFiniteSupport_log_normalizedAbsValue α
  let F : Finset (TauCeti.GlobalNumberFields.Place K) := S ∪ hsupp_log.toFinset
  have hsum_zero : ∑ v ∈ F, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) = 0 := by
    rw [← finsum_eq_sum_of_support_subset _ fun v hv ↦
      Finset.mem_union_right _ (hsupp_log.mem_toFinset.mpr hv)]
    exact TauCeti.GlobalNumberFields.finsum_log_normalizedAbsValue α
  have hsplit := Finset.sum_sdiff (Finset.subset_union_left (s₁ := S) (s₂ := hsupp_log.toFinset))
    (f := fun v ↦ Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α))
  change (∑ v ∈ F \ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α)) +
      ∑ v ∈ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) =
    ∑ v ∈ F, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) at hsplit
  rw [hsum_zero] at hsplit
  have hS_eq : ∑ v ∈ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) =
      -∑ v ∈ F \ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) := by
    linarith
  have hsupp_pos :
      (Function.support fun v ↦
          (TauCeti.GlobalNumberFields.normalizedAbsValue v α).posLog) ⊆ F := by
    intro v hv
    rw [Function.mem_support] at hv
    refine Finset.mem_union_right _ (hsupp_log.mem_toFinset.mpr ?_)
    rw [Function.mem_support]
    intro hlog0
    apply hv
    rw [Real.posLog_def]
    simp [hlog0]
  have hpos_le :
      (∑ v ∈ F \ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α)) ≤
        Height.logHeight₁ α := by
    calc
      ∑ v ∈ F \ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v α) ≤
          ∑ v ∈ F \ S, (TauCeti.GlobalNumberFields.normalizedAbsValue v α).posLog := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [Real.posLog_def]
        exact le_sup_right
      _ ≤ ∑ v ∈ F, (TauCeti.GlobalNumberFields.normalizedAbsValue v α).posLog := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
        intro v _ _
        exact Real.posLog_nonneg
      _ = ∑ᶠ v, (TauCeti.GlobalNumberFields.normalizedAbsValue v α).posLog :=
        (finsum_eq_sum_of_support_subset _ hsupp_pos).symm
      _ = Height.logHeight₁ α :=
        (TauCeti.GlobalNumberFields.logHeight₁_eq_finsum_posLog_normalizedAbsValue α).symm
  rw [hS_eq, logHeight₁_eq_finrank_mul_absLogHeight₁] at *
  linarith

/-- Multi-place ultrametric Liouville lower bound over any finite set of finite places `S`. -/
theorem neg_finrank_mul_absLogHeight₁_le_sum_log_adicAbv
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {α : K} (hα : α ≠ 0) :
    -(Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ α ≤
      ∑ v ∈ S, Real.log (NumberField.HeightOneSpectrum.adicAbv K v α) := by
  classical
  have h := neg_finrank_mul_absLogHeight₁_le_sum_log_normalizedAbsValue
    (S.image Sum.inl) hα
  rw [Finset.sum_image (fun a _ b _ hab ↦ Sum.inl.inj hab)] at h
  simpa only [TauCeti.GlobalNumberFields.normalizedAbsValue_inl] using h

/-- Multi-place global Liouville lower bound for a nontrivial multiplicative form
`∏ i ∈ s, α i ^ b i - 1` over any finite set of global places `S`. -/
theorem liouville_sum_log_normalizedAbsValue_prod_zpow_sub_one_ge {ι : Type*}
    (S : Finset (TauCeti.GlobalNumberFields.Place K)) (s : Finset ι)
    (α : ι → K) (b : ι → ℤ) (hne : ∏ i ∈ s, α i ^ b i ≠ 1) :
    -(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      ∑ v ∈ S, Real.log (TauCeti.GlobalNumberFields.normalizedAbsValue v
        ((∏ i ∈ s, α i ^ b i) - 1)) := by
  have hsub_ne : (∏ i ∈ s, α i ^ b i) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hliou := neg_finrank_mul_absLogHeight₁_le_sum_log_normalizedAbsValue S hsub_ne
  have hs := absLogHeight₁_sub_le (∏ i ∈ s, α i ^ b i) (1 : K)
  rw [NumberField.absLogHeight₁_one, add_zero] at hs
  have hprod := absLogHeight₁_prod_zpow_le s α b
  have _hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_pos_real K).le
  nlinarith

/-- Multi-place ultrametric Liouville lower bound for a nontrivial multiplicative form
`∏ i ∈ s, α i ^ b i - 1` over any finite set of finite places `S`. -/
theorem liouville_sum_log_adicAbv_prod_zpow_sub_one_ge {ι : Type*}
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (s : Finset ι)
    (α : ι → K) (b : ι → ℤ) (hne : ∏ i ∈ s, α i ^ b i ≠ 1) :
    -(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      ∑ v ∈ S, Real.log (NumberField.HeightOneSpectrum.adicAbv K v ((∏ i ∈ s, α i ^ b i) - 1)) := by
  have hsub_ne : (∏ i ∈ s, α i ^ b i) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hliou := neg_finrank_mul_absLogHeight₁_le_sum_log_adicAbv S hsub_ne
  have hs := absLogHeight₁_sub_le (∏ i ∈ s, α i ^ b i) (1 : K)
  rw [NumberField.absLogHeight₁_one, add_zero] at hs
  have hprod := absLogHeight₁_prod_zpow_le s α b
  have _hd : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_pos_real K).le
  nlinarith

/-- Explicit `padicValRat p` bound (in `logHeight₁` / `absLogHeight₁` form) for nonzero rational
multiplicative combinations `∏ i ∈ s, α i ^ b i - 1`. -/
theorem liouville_padicValRat_prod_zpow_sub_one_mul_log_le {ι : Type*} (p : ℕ)
    (s : Finset ι) (α : ι → ℚ) (b : ι → ℤ) :
    |(padicValRat p ((∏ i ∈ s, α i ^ b i) - 1) : ℝ)| * Real.log (p : ℝ) ≤
      Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i) := by
  have hrat := Rat.abs_padicValRat_mul_log_le_logHeight₁ p ((∏ i ∈ s, α i ^ b i) - 1)
  have hq : Height.logHeight₁ ((∏ i ∈ s, α i ^ b i) - 1) =
      NumberField.absLogHeight₁ ((∏ i ∈ s, α i ^ b i) - 1) := by
    rw [NumberField.absLogHeight₁_eq_div]
    simp
  rw [hq] at hrat
  have hs := absLogHeight₁_sub_le (∏ i ∈ s, α i ^ b i) (1 : ℚ)
  rw [NumberField.absLogHeight₁_one, add_zero] at hs
  have hprod := absLogHeight₁_prod_zpow_le s α b
  linarith

/-- Explicit `padicValRat p` upper bound for rational multiplicative forms `∏ i ∈ s, α i ^ b i - 1`
over an arbitrary `Finset ι`, valid for every `p > 1` (in particular every prime `p`). -/
theorem liouville_padicValRat_prod_zpow_sub_one_le {ι : Type*} {p : ℕ} (hp : 1 < p)
    (s : Finset ι) (α : ι → ℚ) (b : ι → ℤ) :
    (padicValRat p ((∏ i ∈ s, α i ^ b i) - 1) : ℝ) ≤
      (Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) /
        Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  refine (le_div_iff₀ hp_pos).mpr ?_
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp_pos.le)
    (liouville_padicValRat_prod_zpow_sub_one_mul_log_le p s α b)

/-- Variant of `liouville_padicValRat_prod_zpow_sub_one_le` expressed via `Height.logHeight₁`. -/
theorem liouville_padicValRat_prod_zpow_sub_one_le_logHeight₁ {ι : Type*} {p : ℕ} (hp : 1 < p)
    (s : Finset ι) (α : ι → ℚ) (b : ι → ℤ) :
    (padicValRat p ((∏ i ∈ s, α i ^ b i) - 1) : ℝ) ≤
      (Real.log 2 + ∑ i ∈ s, ((b i).natAbs : ℝ) * Height.logHeight₁ (α i)) /
        Real.log (p : ℝ) := by
  have h := liouville_padicValRat_prod_zpow_sub_one_le hp s α b
  have hrat : ∀ i ∈ s, NumberField.absLogHeight₁ (α i) = Height.logHeight₁ (α i) := by
    intro i _
    rw [NumberField.absLogHeight₁_eq_div]
    simp
  rwa [Finset.sum_congr rfl fun i hi ↦ congrArg (((b i).natAbs : ℝ) * ·) (hrat i hi)] at h

end UltrametricLiouville

section LogFormLiouville

variable {K : Type*} [Field K] [NumberField K]

private lemma exp_neg_liouville_exponent_le_one {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) :
    Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) ≤ 1 := by
  have _hd : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hsum_nonneg :
      0 ≤ ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (NumberField.zero_le_absLogHeight₁ (α i))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.exp_le_one_iff]
  nlinarith

private lemma log_half_mul_exp_neg_le_log {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ) {x : ℝ}
    (hx : (1 / 2 : ℝ) * Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) ≤ x) :
    -Real.log 2 - (Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      Real.log x := by
  have hlhs_pos :
      0 < (1 / 2 : ℝ) * Real.exp (-(Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) := by
    positivity
  have hlog := Real.log_le_log hlhs_pos hx
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
  linarith

/-- Exponential-form Liouville lower bound for a nonzero real linear form in logarithms. -/
theorem liouville_abs_realLogForm_ge (σ : K →+* ℝ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ)
    (hα : ∀ i, 0 < σ (α i)) (hne : realLogForm σ α b ≠ 0) :
    (1 / 2 : ℝ) * Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) ≤
      |realLogForm σ α b| := by
  have hexp_le_one := exp_neg_liouville_exponent_le_one α b
  by_cases hle1 : |realLogForm σ α b| ≤ 1
  · have htrans := abs_exp_sub_one_le_two_mul_abs hle1
    rw [exp_realLogForm σ α b hα] at htrans
    have hprod_ne : ∏ i, α i ^ b i ≠ 1 := by
      intro heq
      have h1 : Real.exp (realLogForm σ α b) = 1 := by
        rw [exp_realLogForm σ α b hα]
        have hmap : (∏ i, σ (α i) ^ b i) = σ (∏ i, α i ^ b i) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (map_zpow₀ σ (α i) (b i)).symm
        rw [hmap, heq, map_one]
      exact hne ((Real.exp_eq_one_iff _).mp h1)
    have hliou := liouville_prod_zpow_sub_one_ge (Complex.ofRealHom.comp σ) α b
      (fun i h0 ↦ (hα i).ne' (by simp [h0])) hprod_ne
    have hnorm :
        ‖(∏ i, (Complex.ofRealHom.comp σ) (α i) ^ b i) - 1‖ =
          |(∏ i, σ (α i) ^ b i) - 1| := by
      have hcoe : (∏ i, (Complex.ofRealHom.comp σ) (α i) ^ b i) =
          ((∏ i, σ (α i) ^ b i : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcoe]
      have hsub : ((∏ i, σ (α i) ^ b i : ℝ) : ℂ) - 1 =
          (((∏ i, σ (α i) ^ b i) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hliou
    linarith
  · push Not at hle1
    linarith

/-- Explicit lower bound on `Real.log |realLogForm σ α b|` for a nonzero real linear form in
logarithms. -/
theorem liouville_log_abs_realLogForm_ge (σ : K →+* ℝ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ)
    (hα : ∀ i, 0 < σ (α i)) (hne : realLogForm σ α b ≠ 0) :
    -Real.log 2 - (Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      Real.log |realLogForm σ α b| :=
  log_half_mul_exp_neg_le_log α b (liouville_abs_realLogForm_ge σ α b hα hne)

/-- Exponential-form Liouville lower bound for a nonzero complex linear form in logarithms. -/
theorem liouville_norm_logForm_ge (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ)
    (hα : ∀ i, α i ≠ 0) (hne : logForm σ α b ≠ 0) :
    (1 / 2 : ℝ) * Real.exp (-(Module.finrank ℚ K : ℝ) *
      (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i))) ≤
      ‖logForm σ α b‖ := by
  have hexp_le_one := exp_neg_liouville_exponent_le_one α b
  by_cases hprod_ne : ∏ i, α i ^ b i ≠ 1
  · by_cases hle1 : ‖logForm σ α b‖ ≤ 1
    · have htrans := norm_cexp_sub_one_le_two_mul_norm hle1
      rw [exp_logForm σ α b hα] at htrans
      have hliou := liouville_prod_zpow_sub_one_ge σ α b hα hprod_ne
      linarith
    · push Not at hle1
      linarith
  · push Not at hprod_ne
    have hexp_eq : Complex.exp (logForm σ α b) = 1 := by
      rw [exp_logForm σ α b hα]
      have hmap : (∏ i, σ (α i) ^ b i) = σ (∏ i, α i ^ b i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (map_zpow₀ σ (α i) (b i)).symm
      rw [hmap, hprod_ne, map_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hk_ne : k ≠ 0 := by
      intro hk0
      apply hne
      rw [hk, hk0]
      simp
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      exact_mod_cast this
    have hnorm_ge : 1 ≤ ‖logForm σ α b‖ := by
      rw [hk, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    linarith

/-- Explicit lower bound on `Real.log ‖logForm σ α b‖` for a nonzero complex linear form in
logarithms. -/
theorem liouville_log_norm_logForm_ge (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K) (b : Fin n → ℤ)
    (hα : ∀ i, α i ≠ 0) (hne : logForm σ α b ≠ 0) :
    -Real.log 2 - (Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      Real.log ‖logForm σ α b‖ :=
  log_half_mul_exp_neg_le_log α b (liouville_norm_logForm_ge σ α b hα hne)

/-- Explicit lower bound on `Real.log ‖logForm σ α b + 2πik‖` for any `k : ℤ` when
`∏ i, α i ^ b i ≠ 1`. -/
theorem liouville_log_norm_logForm_add_two_pi_I_ge (σ : K →+* ℂ) {n : ℕ} (α : Fin n → K)
    (b : Fin n → ℤ) (k : ℤ) (hα : ∀ i, α i ≠ 0) (hne : ∏ i, α i ^ b i ≠ 1) :
    -Real.log 2 - (Module.finrank ℚ K : ℝ) *
        (Real.log 2 + ∑ i, ((b i).natAbs : ℝ) * NumberField.absLogHeight₁ (α i)) ≤
      Real.log ‖logForm σ α b + (2 * Real.pi * k : ℂ) * Complex.I‖ := by
  have hexp_le_one := exp_neg_liouville_exponent_le_one α b
  refine log_half_mul_exp_neg_le_log α b ?_
  by_cases hle1 : ‖logForm σ α b + (2 * Real.pi * k : ℂ) * Complex.I‖ ≤ 1
  · have htrans := norm_cexp_sub_one_le_two_mul_norm hle1
    have hexp_mul : Complex.exp ((2 * Real.pi * k : ℂ) * Complex.I) = 1 := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I k
    have hexp :
        Complex.exp (logForm σ α b + (2 * Real.pi * k : ℂ) * Complex.I) =
          ∏ i, σ (α i) ^ b i := by
      rw [Complex.exp_add, hexp_mul, mul_one, exp_logForm σ α b hα]
    rw [hexp] at htrans
    have hliou := liouville_prod_zpow_sub_one_ge σ α b hα hne
    linarith
  · push Not at hle1
    linarith

end LogFormLiouville

section NonDegenerateWitnesses

example :
    NumberField.absLogHeight₁
        (Polynomial.eval (1 / 2 : ℚ) (2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ))) ≤
      Real.log ((2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).support.card : ℝ) +
        (∑ n ∈ (2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).support,
          NumberField.absLogHeight₁ ((2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).coeff n)) +
        ((2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).natDegree : ℝ) *
          NumberField.absLogHeight₁ (1 / 2 : ℚ) :=
  absLogHeight₁_eval_polynomial_le (2 * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)) (1 / 2 : ℚ)

example :
    (padicValRat 2 ((∏ i : Fin 2, (![(3 : ℚ), 2] i) ^ (![2, -3] i : ℤ)) - 1) : ℝ) ≤
      (Real.log 2 + ∑ i : Fin 2,
        ((![(2 : ℤ), -3] i).natAbs : ℝ) * NumberField.absLogHeight₁ (![(3 : ℚ), 2] i)) /
        Real.log (2 : ℕ) :=
  liouville_padicValRat_prod_zpow_sub_one_le (by norm_num : 1 < 2) Finset.univ
    ![(3 : ℚ), 2] ![2, -3]

example :
    -Real.log 2 - (Module.finrank ℚ ℚ : ℝ) *
        (Real.log 2 + ∑ i : Fin 2,
          ((![(2 : ℤ), -3] i).natAbs : ℝ) * NumberField.absLogHeight₁ (![(3 : ℚ), 2] i)) ≤
      Real.log |realLogForm (Rat.castHom ℝ) ![(3 : ℚ), 2] ![2, -3]| := by
  refine liouville_log_abs_realLogForm_ge (Rat.castHom ℝ) ![(3 : ℚ), 2] ![2, -3] ?_ ?_
  · intro i
    fin_cases i <;> norm_num
  · rw [realLogForm_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.coe_castHom,
      Rat.cast_ofNat, Int.cast_ofNat, Int.cast_neg]
    have hlt : 3 * Real.log 2 < 2 * Real.log 3 := by
      have h9gt8 : (8 : ℝ) < 9 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) h9gt8
      have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
      have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [h8, h9, Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog
      linarith
    linarith

end NonDegenerateWitnesses

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
