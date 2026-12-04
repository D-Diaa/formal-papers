module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceBlockLaw
public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeResolventFlow

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Symbolic Resolvent Monomials and Differentiation Algebra

Symbolic monomial representation of products of linearized sample-covariance resolvent entries
`(Sum.inl / Sum.inr)` and their conjugates, exact product-rule differentiation along single-entry
updates, cross-class edge-count invariants, and continuity/integrability infrastructure for
multi-entry updates.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-- Exact 3rd-order integral Taylor identity on `[0, 1]` from explicit derivative functions. -/
theorem taylor_three_of_hasDerivAt {f₀ f₁ f₂ f₃ : ℝ → ℂ}
    (h01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₀ (f₁ t) t)
    (h12 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (h23 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hc3 : ContinuousOn f₃ (Set.Icc (0 : ℝ) 1)) :
    f₀ 1 = f₀ 0 + f₁ 0 + (2 : ℂ)⁻¹ * f₂ 0 +
      (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) * f₃ t := by
  have hc2 : ContinuousOn f₂ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (h23 t ht).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f₁ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (h12 t ht).continuousAt.continuousWithinAt
  have hiu : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, f₁ t = f₀ 1 - f₀ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [hiu])
      (hc1.intervalIntegrable_of_Icc zero_le_one)
  have hu1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -(((1 - s : ℝ) : ℂ))) (1 : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) t :=
      h1.ofReal_comp
    convert h2.neg using 1
    simp
  have hibp1 : ∫ t in (0 : ℝ)..1, (1 : ℂ) * f₁ t =
      (-(((1 - (1 : ℝ) : ℝ) : ℂ)) * f₁ 1 - (-(((1 - (0 : ℝ) : ℝ) : ℂ)) * f₁ 0)) -
      ∫ t in (0 : ℝ)..1, (-(((1 - t : ℝ) : ℂ))) * f₂ t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun s : ℝ ↦ -(((1 - s : ℝ) : ℂ))) (u' := fun _ ↦ (1 : ℂ))
      (v := f₁) (v' := f₂)
      (fun t _ ↦ hu1 t) (fun t ht ↦ h12 t (hiu ▸ ht))
      intervalIntegrable_const (hc2.intervalIntegrable_of_Icc zero_le_one)
    linear_combination h
  have hstep1 : ∫ t in (0 : ℝ)..1, f₁ t =
      f₁ 0 + ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * f₂ t := by
    simp only [one_mul, sub_self, Complex.ofReal_zero, neg_zero, zero_mul, sub_zero,
      Complex.ofReal_one, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hibp1
    linear_combination hibp1
  have hu2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -((2 : ℂ)⁻¹ * (((1 - s) ^ 2 : ℝ) : ℂ)))
      ((1 - t : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
      h1.pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ (((1 - s) ^ 2 : ℝ) : ℂ))
        ((2 * (1 - t) ^ 1 * (-1) : ℝ) : ℂ) t := h2.ofReal_comp
    have h4 := (h3.const_mul (2 : ℂ)⁻¹).neg
    convert h4 using 1
    push_cast; ring
  have hcont_u2' : ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
  have hibp2 : ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * f₂ t =
      (-((2 : ℂ)⁻¹ * (((1 - (1 : ℝ)) ^ 2 : ℝ) : ℂ)) * f₂ 1 -
        (-((2 : ℂ)⁻¹ * (((1 - (0 : ℝ)) ^ 2 : ℝ) : ℂ)) * f₂ 0)) -
      ∫ t in (0 : ℝ)..1, (-((2 : ℂ)⁻¹ * (((1 - t) ^ 2 : ℝ) : ℂ))) * f₃ t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun s : ℝ ↦ -((2 : ℂ)⁻¹ * (((1 - s) ^ 2 : ℝ) : ℂ)))
      (u' := fun s : ℝ ↦ ((1 - s : ℝ) : ℂ))
      (v := f₂) (v' := f₃)
      (fun t _ ↦ hu2 t) (fun t ht ↦ h23 t (hiu ▸ ht))
      (hcont_u2'.intervalIntegrable_of_Icc zero_le_one)
      (hc3.intervalIntegrable_of_Icc zero_le_one)
    linear_combination h
  have hstep2 : ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * f₂ t =
      (2 : ℂ)⁻¹ * f₂ 0 +
      (2 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 : ℝ) : ℂ) * f₃ t := by
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero, mul_zero, neg_zero,
      zero_mul, sub_zero, one_pow, Complex.ofReal_one, mul_one, neg_mul,
      intervalIntegral.integral_neg, sub_neg_eq_add, mul_assoc,
      intervalIntegral.integral_const_mul, zero_add] at hibp2
    exact hibp2
  linear_combination -hftc + hstep1 + hstep2

/-- A single resolvent factor `(isConj, row, col)` in a symbolic resolvent monomial. -/
abbrev BbpResFac (p n : ℕ) := Bool × (Fin p ⊕ Fin n) × (Fin p ⊕ Fin n)

/-- A symbolic monomial of resolvent factors. -/
abbrev ResMonomial (p n : ℕ) := List (BbpResFac p n)

/-- Evaluate a single resolvent factor on `X` at spectral parameter `w`. -/
def bbpEvFac {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) (f : BbpResFac p n) : ℂ :=
  if f.1 then star (linearizedResolvent X w f.2.1 f.2.2) else linearizedResolvent X w f.2.1 f.2.2

/-- Definitional expansion of `bbpEvFac`. -/
theorem bbp_evFac_def {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) (f : BbpResFac p n) :
    bbpEvFac X w f =
      if f.1 then star (linearizedResolvent X w f.2.1 f.2.2)
      else linearizedResolvent X w f.2.1 f.2.2 := by rfl

/-- Evaluate a symbolic resolvent monomial as the product of its factors. -/
def evalMonomial {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) (M : ResMonomial p n) : ℂ :=
  (M.map (bbpEvFac X w)).prod

/-- Definitional expansion of `evalMonomial`. -/
theorem evalMonomial_def {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) (M : ResMonomial p n) :
    evalMonomial X w M = (M.map (bbpEvFac X w)).prod := by rfl

/-- Evaluating the empty resolvent monomial gives `1`. -/
@[simp] theorem evalMonomial_nil {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    evalMonomial X w ([] : ResMonomial p n) = 1 := by rfl

/-- Evaluate a finite linear combination of symbolic resolvent monomials. -/
def evalLinComb {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (L : List (ℂ × ResMonomial p n)) : ℂ :=
  (L.map fun t ↦ t.1 * evalMonomial X w t.2).sum

/-- Definitional expansion of `evalLinComb`. -/
theorem evalLinComb_def {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (L : List (ℂ × ResMonomial p n)) :
    evalLinComb X w L = (L.map fun t ↦ t.1 * evalMonomial X w t.2).sum := by rfl

/-- Evaluating the empty linear combination of resolvent monomials gives `0`. -/
@[simp] theorem evalLinComb_nil {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    evalLinComb X w ([] : List (ℂ × ResMonomial p n)) = 0 := by rfl

/-- Symbolic derivative of a single factor `f` under `singleEntryUpdate X i μ u t`. -/
def derivFactor {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ) (f : BbpResFac p n) :
    List (ℂ × ResMonomial p n) :=
  let c₁ : ℂ := if f.1 then -star u else -u
  let c₂ : ℂ := if f.1 then -u else -star u
  [(c₁, [(f.1, f.2.1, Sum.inl i), (f.1, Sum.inr μ, f.2.2)]),
   (c₂, [(f.1, f.2.1, Sum.inr μ), (f.1, Sum.inl i, f.2.2)])]

/-- Symbolic product-rule derivative of a monomial `M` under `singleEntryUpdate X i μ u t`. -/
def derivMonomial {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ) :
    ResMonomial p n → List (ℂ × ResMonomial p n)
  | [] => []
  | f :: rest =>
    (derivFactor i μ u f).map (fun t ↦ (t.1, t.2 ++ rest)) ++
    (derivMonomial i μ u rest).map (fun t ↦ (t.1, f :: t.2))

/-- Symbolic derivative of a linear combination of monomials under `singleEntryUpdate X i μ u t`. -/
def derivLinComb {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ)
    (L : List (ℂ × ResMonomial p n)) : List (ℂ × ResMonomial p n) :=
  L.flatMap fun t ↦ (derivMonomial i μ u t.2).map fun s ↦ (t.1 * s.1, s.2)

/-- Three symbolic derivatives along `singleEntryUpdate X i μ u t`. -/
def deriv3LinComb {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ)
    (L : List (ℂ × ResMonomial p n)) : List (ℂ × ResMonomial p n) :=
  derivLinComb i μ u (derivLinComb i μ u (derivLinComb i μ u L))

/-- Definitional expansion of `deriv3LinComb`. -/
theorem deriv3LinComb_def {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ)
    (L : List (ℂ × ResMonomial p n)) :
    deriv3LinComb i μ u L = derivLinComb i μ u (derivLinComb i μ u (derivLinComb i μ u L)) := by
  rfl

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℂ) (c : ℂ) :
    (l.map fun x ↦ f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, add_mul]

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℂ) (f : α → ℂ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

/-- `evalMonomial` on `M₁ ++ M₂` is the product of evaluations. -/
theorem evalMonomial_append {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (M₁ M₂ : ResMonomial p n) :
    evalMonomial X w (M₁ ++ M₂) = evalMonomial X w M₁ * evalMonomial X w M₂ := by
  simp [evalMonomial_def]

/-- `evalLinComb` distributes over list append. -/
theorem evalLinComb_append {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (L₁ L₂ : List (ℂ × ResMonomial p n)) :
    evalLinComb X w (L₁ ++ L₂) = evalLinComb X w L₁ + evalLinComb X w L₂ := by
  simp [evalLinComb_def]

private lemma hasDerivAt_evalFactor_singleEntryUpdate {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im) (f : BbpResFac p n) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bbpEvFac (singleEntryUpdate X i μ u t) w f)
      (evalLinComb (singleEntryUpdate X i μ u s) w (derivFactor i μ u f)) s := by
  have hd := hasDerivAt_linearizedResolvent_apply_singleEntryUpdate X i μ u hw f.2.1 f.2.2 s
  rcases f with ⟨b, a, c⟩
  cases b
  · simp only [bbp_evFac_def, Bool.false_eq_true, ↓reduceIte, evalLinComb_def, derivFactor,
      evalMonomial_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    convert hd using 1
    simp only [Complex.star_def]; ring
  · simp only [bbp_evFac_def, ↓reduceIte, evalLinComb_def, derivFactor,
      evalMonomial_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    have hdc := hd.star
    convert hdc using 1
    simp only [Complex.star_def, map_neg, map_add, map_mul, Complex.conj_conj]; ring

private lemma hasDerivAt_evalMonomial_singleEntryUpdate {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im) (M : ResMonomial p n) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evalMonomial (singleEntryUpdate X i μ u t) w M)
      (evalLinComb (singleEntryUpdate X i μ u s) w (derivMonomial i μ u M)) s := by
  induction M with
  | nil =>
    simp only [evalMonomial_def, List.map_nil, List.prod_nil, derivMonomial, evalLinComb_def,
      List.sum_nil]
    exact hasDerivAt_const s (1 : ℂ)
  | cons f rest ih =>
    have hf := hasDerivAt_evalFactor_singleEntryUpdate X i μ u hw f s
    have hprod := hf.mul ih
    have heq_fn : (fun t : ℝ ↦ evalMonomial (singleEntryUpdate X i μ u t) w (f :: rest)) =
        fun t : ℝ ↦ bbpEvFac (singleEntryUpdate X i μ u t) w f *
          evalMonomial (singleEntryUpdate X i μ u t) w rest := by
      ext t; simp [evalMonomial_def]
    rw [heq_fn]
    convert hprod using 1
    simp only [derivMonomial, evalLinComb_append]
    have h1 : evalLinComb (singleEntryUpdate X i μ u s) w
        ((derivFactor i μ u f).map fun t ↦ (t.1, t.2 ++ rest)) =
        evalLinComb (singleEntryUpdate X i μ u s) w (derivFactor i μ u f) *
          evalMonomial (singleEntryUpdate X i μ u s) w rest := by
      simp only [evalLinComb_def, List.map_map, Function.comp_def, evalMonomial_append, ← mul_assoc]
      exact list_sum_map_mul_right _ _ _
    have h2 : evalLinComb (singleEntryUpdate X i μ u s) w
        ((derivMonomial i μ u rest).map fun t ↦ (t.1, f :: t.2)) =
        bbpEvFac (singleEntryUpdate X i μ u s) w f *
          evalLinComb (singleEntryUpdate X i μ u s) w (derivMonomial i μ u rest) := by
      simp only [evalLinComb_def, List.map_map, Function.comp_def, evalMonomial_def, List.map_cons,
        List.prod_cons]
      have hrw : (fun x : ℂ × ResMonomial p n ↦ x.1 *
          (bbpEvFac (singleEntryUpdate X i μ u s) w f *
            (x.2.map (bbpEvFac (singleEntryUpdate X i μ u s) w)).prod)) =
          fun x ↦ bbpEvFac (singleEntryUpdate X i μ u s) w f *
            (x.1 * (x.2.map (bbpEvFac (singleEntryUpdate X i μ u s) w)).prod) := by
        ext x; ring
      rw [hrw]; exact list_sum_map_mul_left _ _ _
    rw [h1, h2]

/-- Exact derivative of a linear combination of monomials under `singleEntryUpdate`. -/
theorem hasDerivAt_evalLinComb_singleEntryUpdate {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im)
    (L : List (ℂ × ResMonomial p n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evalLinComb (singleEntryUpdate X i μ u t) w L)
      (evalLinComb (singleEntryUpdate X i μ u s) w (derivLinComb i μ u L)) s := by
  induction L with
  | nil =>
    simp only [evalLinComb_def, List.map_nil, List.sum_nil, derivLinComb, List.flatMap_nil]
    exact hasDerivAt_const s (0 : ℂ)
  | cons hd tl ih =>
    have hhd := (hasDerivAt_evalMonomial_singleEntryUpdate X i μ u hw hd.2 s).const_mul hd.1
    have hsum := hhd.add ih
    have heq_fn : (fun t : ℝ ↦ evalLinComb (singleEntryUpdate X i μ u t) w (hd :: tl)) =
        fun t : ℝ ↦ hd.1 * evalMonomial (singleEntryUpdate X i μ u t) w hd.2 +
          evalLinComb (singleEntryUpdate X i μ u t) w tl := by
      ext t; simp [evalLinComb_def]
    rw [heq_fn]
    convert hsum using 1
    simp only [derivLinComb, List.flatMap_cons, evalLinComb_append]
    congr 1
    simp only [evalLinComb_def, List.map_map, Function.comp_def, mul_assoc]
    exact list_sum_map_mul_left _ _ _

/-- Continuity of `t ↦ evalLinComb (singleEntryUpdate X i μ u t) w L`. -/
theorem continuous_evalLinComb_singleEntryUpdate {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (u : ℂ) {w : ℂ} (hw : 0 < w.im)
    (L : List (ℂ × ResMonomial p n)) :
    Continuous (fun t : ℝ ↦ evalLinComb (singleEntryUpdate X i μ u t) w L) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_evalLinComb_singleEntryUpdate X i μ u hw L s).continuousAt

private lemma derivFactor_neg {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ) (f : BbpResFac p n) :
    derivFactor i μ (-u) f = (derivFactor i μ u f).map fun t ↦ (-t.1, t.2) := by
  cases hf : f.1 <;> simp [derivFactor, hf]

private lemma derivMonomial_neg {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ) (M : ResMonomial p n) :
    derivMonomial i μ (-u) M = (derivMonomial i μ u M).map fun t ↦ (-t.1, t.2) := by
  induction M with
  | nil => simp [derivMonomial]
  | cons f rest ih =>
    simp [derivMonomial, derivFactor_neg, ih, List.map_append, List.map_map, Function.comp_def]

/-- Negating the direction `u ↦ -u` negates every coefficient in `derivLinComb`. -/
theorem derivLinComb_neg {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ)
    (L : List (ℂ × ResMonomial p n)) :
    derivLinComb i μ (-u) L = (derivLinComb i μ u L).map fun t ↦ (-t.1, t.2) := by
  induction L with
  | nil => simp [derivLinComb]
  | cons hd tl ih =>
    simp only [derivLinComb, List.flatMap_cons, List.map_append] at ih ⊢
    rw [← ih]
    congr 1
    simp [derivMonomial_neg, List.map_map, Function.comp_def, mul_neg]

/-- Negating coefficients of `L` commutes with `derivLinComb`. -/
theorem derivLinComb_map_neg {p n : ℕ} (i : Fin p) (μ : Fin n) (u : ℂ)
    (L : List (ℂ × ResMonomial p n)) :
    derivLinComb i μ u (L.map fun t ↦ (-t.1, t.2)) =
      (derivLinComb i μ u L).map fun t ↦ (-t.1, t.2) := by
  induction L with
  | nil => simp [derivLinComb]
  | cons hd tl ih =>
    simp only [derivLinComb, List.map_cons, List.flatMap_cons, List.map_append, List.map_map,
      Function.comp_def, neg_mul]
    exact congrArg (_ ++ ·) ih

/-- Evaluating a negated-coefficient linear combination negates the value. -/
theorem evalLinComb_map_neg {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (L : List (ℂ × ResMonomial p n)) :
    evalLinComb X w (L.map fun t ↦ (-t.1, t.2)) = -evalLinComb X w L := by
  induction L with
  | nil => simp [evalLinComb_def]
  | cons hd tl ih => simp [evalLinComb_def] at ih ⊢; linear_combination ih

/-- `evalLinComb X w (derivLinComb i μ u L)` is `ℝ`-linear in `u`,
of the form `a * u + b * star u`. -/
theorem evalLinComb_derivLinComb_eq_lin {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (w : ℂ) (L : List (ℂ × ResMonomial p n)) :
    ∃ a b : ℂ, ∀ u : ℂ,
      evalLinComb X w (derivLinComb i μ u L) = a * u + b * star u := by
  have hfac (f : BbpResFac p n) :
      ∃ a b : ℂ, ∀ u : ℂ, evalLinComb X w (derivFactor i μ u f) = a * u + b * star u := by
    rcases f with ⟨fl, r, c⟩
    cases fl
    · refine ⟨-evalMonomial X w [(false, r, Sum.inl i), (false, Sum.inr μ, c)],
        -evalMonomial X w [(false, r, Sum.inr μ), (false, Sum.inl i, c)], fun u ↦ ?_⟩
      simp [evalLinComb_def, derivFactor]; ring
    · refine ⟨-evalMonomial X w [(true, r, Sum.inr μ), (true, Sum.inl i, c)],
        -evalMonomial X w [(true, r, Sum.inl i), (true, Sum.inr μ, c)], fun u ↦ ?_⟩
      simp [evalLinComb_def, derivFactor]; ring
  have hmon (M : ResMonomial p n) :
      ∃ a b : ℂ, ∀ u : ℂ, evalLinComb X w (derivMonomial i μ u M) = a * u + b * star u := by
    induction M with
    | nil => exact ⟨0, 0, fun _ ↦ by simp [derivMonomial, evalLinComb_def]⟩
    | cons f rest ih =>
      obtain ⟨a₁, b₁, h1⟩ := hfac f
      obtain ⟨a₂, b₂, h2⟩ := ih
      refine ⟨a₁ * evalMonomial X w rest + bbpEvFac X w f * a₂,
        b₁ * evalMonomial X w rest + bbpEvFac X w f * b₂, fun u ↦ ?_⟩
      simp only [derivMonomial, evalLinComb_append]
      have hl : evalLinComb X w ((derivFactor i μ u f).map fun t ↦ (t.1, t.2 ++ rest)) =
          evalLinComb X w (derivFactor i μ u f) * evalMonomial X w rest := by
        simp only [evalLinComb_def, List.map_map, Function.comp_def, evalMonomial_append,
          ← mul_assoc]
        exact list_sum_map_mul_right _ _ _
      have hr : evalLinComb X w ((derivMonomial i μ u rest).map fun t ↦ (t.1, f :: t.2)) =
          bbpEvFac X w f * evalLinComb X w (derivMonomial i μ u rest) := by
        simp only [evalLinComb_def, List.map_map, Function.comp_def, evalMonomial_def,
          List.map_cons, List.prod_cons]
        have hrw : (fun x : ℂ × ResMonomial p n ↦
            x.1 * (bbpEvFac X w f * (x.2.map (bbpEvFac X w)).prod)) =
            fun x ↦ bbpEvFac X w f * (x.1 * (x.2.map (bbpEvFac X w)).prod) := by ext x; ring
        rw [hrw]; exact list_sum_map_mul_left _ _ _
      rw [hl, hr, h1 u, h2 u]; ring
  induction L with
  | nil => exact ⟨0, 0, fun _ ↦ by simp [derivLinComb, evalLinComb_def]⟩
  | cons hd tl ih =>
    obtain ⟨a₁, b₁, h1⟩ := hmon hd.2
    obtain ⟨a₂, b₂, h2⟩ := ih
    refine ⟨hd.1 * a₁ + a₂, hd.1 * b₁ + b₂, fun u ↦ ?_⟩
    simp only [derivLinComb, List.flatMap_cons, evalLinComb_append]
    have hhd : evalLinComb X w ((derivMonomial i μ u hd.2).map fun s ↦ (hd.1 * s.1, s.2)) =
        hd.1 * evalLinComb X w (derivMonomial i μ u hd.2) := by
      simp only [evalLinComb_def, List.map_map, Function.comp_def, mul_assoc]
      exact list_sum_map_mul_left _ _ _
    have htl : evalLinComb X w (tl.flatMap fun t ↦ (derivMonomial i μ u t.2).map
        fun s ↦ (t.1 * s.1, s.2)) = a₂ * u + b₂ * star u := h2 u
    rw [hhd, h1 u, htl]; ring

/-- Number of cross-class edges (`rep a ≠ rep b`) in a resolvent monomial `M`. -/
def crossCount {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n) (M : ResMonomial p n) : ℕ :=
  M.countP fun f ↦ decide (rep f.2.1 ≠ rep f.2.2)

/-- Definitional expansion of `crossCount`. -/
theorem crossCount_def {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n) (M : ResMonomial p n) :
    crossCount rep M = M.countP fun f ↦ decide (rep f.2.1 ≠ rep f.2.2) := by rfl

private lemma crossCount_append {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    (M₁ M₂ : ResMonomial p n) :
    crossCount rep (M₁ ++ M₂) = crossCount rep M₁ + crossCount rep M₂ := by
  simp [crossCount_def]

private lemma derivFactor_invariants {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    {i : Fin p} {μ : Fin n} (hrep : rep (Sum.inl i) = rep (Sum.inr μ)) (u : ℂ)
    (f : BbpResFac p n) :
    (derivFactor i μ u f).length = 2 ∧
    ∀ t ∈ derivFactor i μ u f,
      ‖t.1‖ = ‖u‖ ∧ t.2.length = 2 ∧
      crossCount rep [f] ≤ crossCount rep t.2 := by
  refine ⟨by simp [derivFactor], fun t ht ↦ ?_⟩
  simp only [derivFactor, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨by cases hf : f.1 <;> simp, rfl, ?_⟩
    simp only [crossCount_def, List.countP_cons, List.countP_nil, zero_add]
    by_cases h : rep f.2.1 = rep f.2.2
    · simp [h]
    · have h12 : rep f.2.1 ≠ rep (Sum.inl i) ∨ rep (Sum.inr μ) ≠ rep f.2.2 := by
        by_contra hcon; push Not at hcon
        exact h (hcon.1.trans (hrep.trans hcon.2))
      rcases h12 with h1 | h2
      · simp [h, h1]
      · simp [h, h2]
  · refine ⟨by cases hf : f.1 <;> simp, rfl, ?_⟩
    simp only [crossCount_def, List.countP_cons, List.countP_nil, zero_add]
    by_cases h : rep f.2.1 = rep f.2.2
    · simp [h]
    · have h12 : rep f.2.1 ≠ rep (Sum.inr μ) ∨ rep (Sum.inl i) ≠ rep f.2.2 := by
        by_contra hcon; push Not at hcon
        exact h (hcon.1.trans (hrep.symm.trans hcon.2))
      rcases h12 with h1 | h2
      · simp [h, h1]
      · simp [h, h2]

private lemma derivMonomial_invariants {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    {i : Fin p} {μ : Fin n} (hrep : rep (Sum.inl i) = rep (Sum.inr μ)) (u : ℂ)
    (M : ResMonomial p n) :
    (derivMonomial i μ u M).length = 2 * M.length ∧
    ∀ t ∈ derivMonomial i μ u M,
      ‖t.1‖ = ‖u‖ ∧ t.2.length = M.length + 1 ∧
      crossCount rep M ≤ crossCount rep t.2 := by
  induction M with
  | nil => simp [derivMonomial]
  | cons f rest ih =>
    obtain ⟨hfl, hf_inv⟩ := derivFactor_invariants rep hrep u f
    obtain ⟨hrl, hr_inv⟩ := ih
    constructor
    · simp only [derivMonomial, List.length_append, List.length_map, hfl, hrl, List.length_cons]
      omega
    · intro t ht
      simp only [derivMonomial, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨hsn, hsl, hsc⟩ := hf_inv s hs
        refine ⟨hsn, by simp [hsl]; omega, ?_⟩
        rw [crossCount_append]
        have heq : crossCount rep (f :: rest) = crossCount rep [f] + crossCount rep rest := by
          simpa using crossCount_append rep [f] rest
        omega
      · obtain ⟨hsn, hsl, hsc⟩ := hr_inv s hs
        refine ⟨hsn, by simp [hsl], ?_⟩
        have heq1 : crossCount rep (f :: rest) = crossCount rep [f] + crossCount rep rest := by
          simpa using crossCount_append rep [f] rest
        have heq2 : crossCount rep (f :: s.2) = crossCount rep [f] + crossCount rep s.2 := by
          simpa using crossCount_append rep [f] s.2
        dsimp only; omega

private lemma derivLinComb_invariants {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    {i : Fin p} {μ : Fin n} (hrep : rep (Sum.inl i) = rep (Sum.inr μ)) (u : ℂ)
    {L : List (ℂ × ResMonomial p n)} {k c₀ : ℕ} {C : ℝ} (_hC : 0 ≤ C)
    (hL : ∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2) :
    (derivLinComb i μ u L).length = 2 * k * L.length ∧
    ∀ t ∈ derivLinComb i μ u L,
      ‖t.1‖ ≤ C * ‖u‖ ∧ t.2.length = k + 1 ∧ c₀ ≤ crossCount rep t.2 := by
  induction L with
  | nil => simp [derivLinComb]
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..)
    obtain ⟨hml, hm_inv⟩ := derivMonomial_invariants rep hrep u hd.2
    obtain ⟨htl_len, htl_inv⟩ := ih fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
    constructor
    · simp only [derivLinComb, List.flatMap_cons, List.length_append, List.length_map, hml,
        hhd.2.1, List.length_cons]
      have htl' : (tl.flatMap fun t ↦ (derivMonomial i μ u t.2).map fun s ↦ (t.1 * s.1, s.2)).length
          = 2 * k * tl.length := htl_len
      rw [htl']; ring
    · intro t ht
      simp only [derivLinComb, List.flatMap_cons, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | htl_mem
      · obtain ⟨hsn, hsl, hsc⟩ := hm_inv s hs
        refine ⟨?_, by rw [hsl, hhd.2.1], le_trans hhd.2.2 hsc⟩
        rw [norm_mul, hsn]
        exact mul_le_mul_of_nonneg_right hhd.1 (norm_nonneg u)
      · exact htl_inv t htl_mem

/-- Invariants propagated through 3 symbolic derivatives `deriv3LinComb i μ u L`. -/
theorem deriv3LinComb_invariants {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    {i : Fin p} {μ : Fin n} (hrep : rep (Sum.inl i) = rep (Sum.inr μ)) (u : ℂ)
    {L : List (ℂ × ResMonomial p n)} {k c₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2) :
    (deriv3LinComb i μ u L).length = 8 * (k + 2) * (k + 1) * k * L.length ∧
    ∀ t ∈ deriv3LinComb i μ u L,
      ‖t.1‖ ≤ C * ‖u‖ ^ 3 ∧ t.2.length = k + 3 ∧ c₀ ≤ crossCount rep t.2 := by
  obtain ⟨hl1, hi1⟩ := derivLinComb_invariants rep hrep u hC hL
  obtain ⟨hl2, hi2⟩ := derivLinComb_invariants rep hrep u (mul_nonneg hC (norm_nonneg u)) hi1
  obtain ⟨hl3, hi3⟩ := derivLinComb_invariants rep hrep u
    (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg u)) hi2
  refine ⟨by rw [deriv3LinComb_def, hl3, hl2, hl1]; ring, fun t ht ↦ ?_⟩
  obtain ⟨hn, hlen, hcc⟩ := hi3 t ht
  exact ⟨by convert hn using 1; ring, by omega, hcc⟩

private lemma norm_evalMonomial_le {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n) (M : ResMonomial p n)
    {B_all B_off : ℝ} (hB_off : 0 ≤ B_off) (hB_le : B_off ≤ B_all)
    (hall : ∀ a b : Fin p ⊕ Fin n, ‖linearizedResolvent X w a b‖ ≤ B_all)
    (hoff : ∀ a b : Fin p ⊕ Fin n, a ≠ b → ‖linearizedResolvent X w a b‖ ≤ B_off) :
    ‖evalMonomial X w M‖ ≤ B_all ^ (M.length - crossCount rep M) * B_off ^ crossCount rep M := by
  have hB_all : 0 ≤ B_all := hB_off.trans hB_le
  induction M with
  | nil => simp [evalMonomial_def, crossCount_def]
  | cons f rest ih =>
    have hfac_all : ‖bbpEvFac X w f‖ ≤ B_all := by
      cases hf : f.1 <;> simp [bbp_evFac_def, hf, hall]
    have hcc_le : crossCount rep rest ≤ rest.length := List.countP_le_length
    rw [evalMonomial_def, List.map_cons, List.prod_cons, norm_mul]
    by_cases hcross : rep f.2.1 ≠ rep f.2.2
    · have hne : f.2.1 ≠ f.2.2 := fun heq ↦ hcross (congrArg rep heq)
      have hfac_off : ‖bbpEvFac X w f‖ ≤ B_off := by
        cases hf : f.1 <;> simp [bbp_evFac_def, hf, hoff _ _ hne]
      have hcc_cons : crossCount rep (f :: rest) = crossCount rep rest + 1 := by
        simp [crossCount_def, hcross]
      rw [hcc_cons, List.length_cons, Nat.add_sub_add_right, pow_succ]
      calc ‖bbpEvFac X w f‖ * ‖(rest.map (bbpEvFac X w)).prod‖
          ≤ B_off * (B_all ^ (rest.length - crossCount rep rest) * B_off ^ crossCount rep rest) :=
            mul_le_mul hfac_off ih (norm_nonneg _) hB_off
        _ = B_all ^ (rest.length - crossCount rep rest) *
              (B_off ^ crossCount rep rest * B_off) := by
            ring
    · push Not at hcross
      have hcc_cons : crossCount rep (f :: rest) = crossCount rep rest := by
        simp [crossCount_def, hcross]
      rw [hcc_cons, List.length_cons, Nat.sub_add_comm hcc_le, pow_succ]
      calc ‖bbpEvFac X w f‖ * ‖(rest.map (bbpEvFac X w)).prod‖
          ≤ B_all * (B_all ^ (rest.length - crossCount rep rest) * B_off ^ crossCount rep rest) :=
            mul_le_mul hfac_all ih (norm_nonneg _) hB_all
        _ = (B_all ^ (rest.length - crossCount rep rest) * B_all) *
              B_off ^ crossCount rep rest := by
            ring

/-- Norm bound on `evalLinComb X w L` from uniform bounds on terms. -/
theorem norm_evalLinComb_le {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (w : ℂ)
    (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n) (L : List (ℂ × ResMonomial p n))
    {k c₀ : ℕ} {C B_all B_off : ℝ} (hC : 0 ≤ C) (hB_off : 0 ≤ B_off) (hB_le : B_off ≤ B_all)
    (hB_all_ge1 : 1 ≤ B_all) (hc₀_le : c₀ ≤ k)
    (hL : ∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2)
    (hall : ∀ a b : Fin p ⊕ Fin n, ‖linearizedResolvent X w a b‖ ≤ B_all)
    (hoff : ∀ a b : Fin p ⊕ Fin n, a ≠ b → ‖linearizedResolvent X w a b‖ ≤ B_off) :
    ‖evalLinComb X w L‖ ≤ (L.length : ℝ) * C * B_all ^ (k - c₀) * B_off ^ c₀ := by
  have hB_all : 0 ≤ B_all := zero_le_one.trans hB_all_ge1
  induction L with
  | nil => simp [evalLinComb_def]
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..)
    have htl := ih fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
    have hm := norm_evalMonomial_le X w rep hd.2 hB_off hB_le hall hoff
    have hcc_le_k : crossCount rep hd.2 ≤ k := hhd.2.1 ▸ List.countP_le_length
    have hmon_le : ‖evalMonomial X w hd.2‖ ≤ B_all ^ (k - c₀) * B_off ^ c₀ := by
      refine hm.trans ?_
      rw [hhd.2.1]
      have hsplit : B_off ^ crossCount rep hd.2 =
          B_off ^ c₀ * B_off ^ (crossCount rep hd.2 - c₀) := by
        rw [← pow_add, Nat.add_sub_of_le hhd.2.2]
      have hsub : k - c₀ = (k - crossCount rep hd.2) + (crossCount rep hd.2 - c₀) := by omega
      rw [hsplit, hsub, pow_add]
      have hpow : B_off ^ (crossCount rep hd.2 - c₀) ≤ B_all ^ (crossCount rep hd.2 - c₀) :=
        pow_le_pow_left₀ hB_off hB_le _
      calc B_all ^ (k - crossCount rep hd.2) * (B_off ^ c₀ * B_off ^ (crossCount rep hd.2 - c₀))
          = B_all ^ (k - crossCount rep hd.2) * B_off ^ (crossCount rep hd.2 - c₀) * B_off ^ c₀ :=
              by ring
        _ ≤ B_all ^ (k - crossCount rep hd.2) * B_all ^ (crossCount rep hd.2 - c₀) * B_off ^ c₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (pow_nonneg hB_all _)) (pow_nonneg hB_off _)
    rw [evalLinComb_def, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖hd.1 * evalMonomial X w hd.2‖ ≤ C * (B_all ^ (k - c₀) * B_off ^ c₀) := by
      rw [norm_mul]; exact mul_le_mul hhd.1 hmon_le (norm_nonneg _) hC
    have h2 : ‖(tl.map fun t ↦ t.1 * evalMonomial X w t.2).sum‖ ≤
        (tl.length : ℝ) * C * B_all ^ (k - c₀) * B_off ^ c₀ := by
      simpa [evalLinComb_def] using htl
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Simultaneously add `z s` to entry `(rows s, cols s)` of `X` for `s : Fin ℓ`. -/
def multiEntryUpdate {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n) (z : Fin ℓ → ℂ) : Matrix (Fin p) (Fin n) ℂ :=
  Fin.foldl ℓ (fun acc s ↦ singleEntryUpdate acc (rows s) (cols s) (z s) 1) X

/-- `multiEntryUpdate` for `ℓ = 0` is the identity. -/
theorem multiEntryUpdate_zero {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (rows : Fin 0 → Fin p) (cols : Fin 0 → Fin n) (z : Fin 0 → ℂ) :
    multiEntryUpdate X rows cols z = X := by rfl

/-- `multiEntryUpdate` splits off the last coordinate `Fin.last ℓ`. -/
theorem multiEntryUpdate_succ {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (rows : Fin (ℓ + 1) → Fin p) (cols : Fin (ℓ + 1) → Fin n) (z : Fin (ℓ + 1) → ℂ) :
    multiEntryUpdate X rows cols z =
      singleEntryUpdate
        (multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc))
        (rows (Fin.last ℓ)) (cols (Fin.last ℓ)) (z (Fin.last ℓ)) 1 := by
  simp [multiEntryUpdate, Fin.foldl_succ_last]

/-- `singleEntryUpdate` at scale `t` applied to `u` equals scale `1` applied to `(t : ℂ) * u`. -/
theorem singleEntryUpdate_eq_scale_one {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (i : Fin p) (μ : Fin n) (u : ℂ) (t : ℝ) :
    singleEntryUpdate X i μ u t = singleEntryUpdate X i μ ((t : ℂ) * u) 1 := by
  ext a b; simp [singleEntryUpdate_def]

/-- `singleEntryUpdate` commutes with `multiEntryUpdate` unconditionally. -/
theorem multiEntryUpdate_singleEntryUpdate_comm {p n : ℕ} :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (z : Fin ℓ → ℂ) (i : Fin p) (μ : Fin n) (u : ℂ) (t : ℝ),
      singleEntryUpdate (multiEntryUpdate X rows cols z) i μ u t =
        multiEntryUpdate (singleEntryUpdate X i μ u t) rows cols z
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, X, rows, cols, z, i, μ, u, t => by
    rw [multiEntryUpdate_succ, multiEntryUpdate_succ,
      ← multiEntryUpdate_singleEntryUpdate_comm X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
        (z ∘ Fin.castSucc) i μ u t]
    ext a b; simp [singleEntryUpdate_def]; ring

/-- Explicit `ℓ`-fold symbolic 3rd derivative along `(rows, cols)` with directions `z`. -/
def iterDeriv3LinComb {p n : ℕ} :
    ∀ {ℓ : ℕ}, (Fin ℓ → Fin p) → (Fin ℓ → Fin n) → (Fin ℓ → ℂ) →
      List (ℂ × ResMonomial p n) → List (ℂ × ResMonomial p n)
  | 0, _, _, _, L => L
  | _ + 1, rows, cols, z, L =>
    iterDeriv3LinComb (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc)
      (deriv3LinComb (rows (Fin.last _)) (cols (Fin.last _)) (z (Fin.last _)) L)

/-- Base case `ℓ = 0` of `iterDeriv3LinComb`. -/
theorem iterDeriv3LinComb_zero {p n : ℕ} (rows : Fin 0 → Fin p) (cols : Fin 0 → Fin n)
    (z : Fin 0 → ℂ) (L : List (ℂ × ResMonomial p n)) :
    iterDeriv3LinComb rows cols z L = L := by rfl

/-- Step case `ℓ + 1` of `iterDeriv3LinComb`. -/
theorem iterDeriv3LinComb_succ {p n ℓ : ℕ} (rows : Fin (ℓ + 1) → Fin p) (cols : Fin (ℓ + 1) → Fin n)
    (z : Fin (ℓ + 1) → ℂ) (L : List (ℂ × ResMonomial p n)) :
    iterDeriv3LinComb rows cols z L =
      iterDeriv3LinComb (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc)
        (deriv3LinComb (rows (Fin.last ℓ)) (cols (Fin.last ℓ)) (z (Fin.last ℓ)) L) := by rfl

/-- Uniform length, coefficient, and cross-class edge count invariants propagated through
`iterDeriv3LinComb`. -/
theorem iterDeriv3LinComb_invariants {p n : ℕ} (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n) :
    ∀ {ℓ k c₀ : ℕ} {C : ℝ} (_ : 0 ≤ C)
      (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (_ : ∀ s : Fin ℓ, rep (Sum.inl (rows s)) = rep (Sum.inr (cols s)))
      (z : Fin ℓ → ℂ) (L : List (ℂ × ResMonomial p n))
      (_ : ∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2),
      ∃ N_terms : ℕ,
        (iterDeriv3LinComb rows cols z L).length = N_terms * L.length ∧
        ∀ t ∈ iterDeriv3LinComb rows cols z L,
          ‖t.1‖ ≤ C * (∏ s : Fin ℓ, ‖z s‖ ^ 3) ∧
          t.2.length = k + 3 * ℓ ∧ c₀ ≤ crossCount rep t.2
  | 0, k, c₀, C, _, _, _, _, _, L, hL => by
    refine ⟨1, by simp [iterDeriv3LinComb_zero], fun t ht ↦ ?_⟩
    obtain ⟨hn, hlen, hcc⟩ := hL t ht
    exact ⟨by simpa using hn, by simpa using hlen, hcc⟩
  | m + 1, k, c₀, C, hC, rows, cols, hrep, z, L, hL => by
    obtain ⟨hl1, hi1⟩ := deriv3LinComb_invariants rep (hrep (Fin.last m)) (z (Fin.last m)) hC hL
    obtain ⟨N_rest, hl2, hi2⟩ := iterDeriv3LinComb_invariants rep
      (mul_nonneg hC (pow_nonneg (norm_nonneg (z (Fin.last m))) 3))
      (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (fun s ↦ hrep s.castSucc)
      (z ∘ Fin.castSucc) (deriv3LinComb (rows (Fin.last m)) (cols (Fin.last m))
        (z (Fin.last m)) L) hi1
    refine ⟨N_rest * (8 * (k + 2) * (k + 1) * k), ?_, fun t ht ↦ ?_⟩
    · rw [iterDeriv3LinComb_succ, hl2, hl1]; ring
    · obtain ⟨hn, hlen, hcc⟩ := hi2 t ht
      refine ⟨?_, by omega, hcc⟩
      refine hn.trans_eq ?_
      rw [Fin.prod_univ_castSucc]; dsimp only [Function.comp_apply]; ring

private lemma foldr_max_norm_nonneg {p n : ℕ} (L : List (ℂ × ResMonomial p n)) :
    0 ≤ L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0 := by
  induction L with
  | nil => simp
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

private lemma norm_le_foldr_max {p n : ℕ} (L : List (ℂ × ResMonomial p n)) :
    ∀ t ∈ L, ‖t.1‖ ≤ L.foldr (fun s acc ↦ max ‖s.1‖ acc) 0 := by
  induction L with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro t ht; simp only [List.mem_cons] at ht
    rcases ht with rfl | htl
    · exact le_max_left _ _
    · exact (ih t htl).trans (le_max_right _ _)

/-- Explicit term-count bound for `iterDeriv3LinComb` independent of the directions `z`. -/
theorem iterDeriv3LinComb_length_le {p n : ℕ} :
    ∀ {ℓ k : ℕ} (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n) (z : Fin ℓ → ℂ)
      (L : List (ℂ × ResMonomial p n)),
      (∀ t ∈ L, t.2.length = k) →
      (iterDeriv3LinComb rows cols z L).length ≤ (8 * (k + 3 * ℓ) ^ 3) ^ ℓ * L.length
  | 0, _, _, _, _, _, _ => by simp [iterDeriv3LinComb_zero]
  | m + 1, k, rows, cols, z, L, hk => by
    let rep0 : Fin p ⊕ Fin n → Fin p ⊕ Fin n := fun _ ↦ Sum.inl (rows (Fin.last m))
    obtain ⟨hl1, hi1⟩ := deriv3LinComb_invariants rep0 rfl (z (Fin.last m)) (k := k) (c₀ := 0)
      (C := L.foldr (fun t acc ↦ max ‖t.1‖ acc) 0) (foldr_max_norm_nonneg L)
      (fun t ht ↦ ⟨norm_le_foldr_max L t ht, hk t ht, Nat.zero_le _⟩)
    have hrec := iterDeriv3LinComb_length_le (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
      (z ∘ Fin.castSucc) (deriv3LinComb (rows (Fin.last m)) (cols (Fin.last m))
        (z (Fin.last m)) L) (fun t ht ↦ (hi1 t ht).2.1)
    rw [iterDeriv3LinComb_succ]
    refine hrec.trans ?_
    rw [hl1]
    have h1 : k + 3 + 3 * m = k + 3 * (m + 1) := by omega
    rw [h1, pow_succ]
    have hstep : 8 * (k + 2) * (k + 1) * k ≤ 8 * (k + 3 * (m + 1)) ^ 3 := by
      have hle1 : k + 2 ≤ k + 3 * (m + 1) := by omega
      have hle2 : k + 1 ≤ k + 3 * (m + 1) := by omega
      have hle3 : k ≤ k + 3 * (m + 1) := by omega
      calc 8 * (k + 2) * (k + 1) * k
          = 8 * ((k + 2) * (k + 1) * k) := by ring
        _ ≤ 8 * ((k + 3 * (m + 1)) * (k + 3 * (m + 1)) * (k + 3 * (m + 1))) := by gcongr
        _ = 8 * (k + 3 * (m + 1)) ^ 3 := by ring
    calc (8 * (k + 3 * (m + 1)) ^ 3) ^ m * (8 * (k + 2) * (k + 1) * k * L.length)
        = (8 * (k + 3 * (m + 1)) ^ 3) ^ m * (8 * (k + 2) * (k + 1) * k) * L.length := by ring
      _ ≤ (8 * (k + 3 * (m + 1)) ^ 3) ^ m * (8 * (k + 3 * (m + 1)) ^ 3) * L.length := by gcongr

/-- A family of symbolic linear combinations `L : α → List (ℂ × ResMonomial p n)` whose monomials
are fixed (independent of `q : α`) and whose scalar coefficients vary continuously in `q`. -/
def IsContLinComb {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (L : α → List (ℂ × ResMonomial p n)) : Prop :=
  ∃ (m : ℕ) (cs : Fin m → α → ℂ) (Ms : Fin m → ResMonomial p n),
    (∀ j, Continuous (cs j)) ∧ ∀ q, L q = List.ofFn fun j ↦ (cs j q, Ms j)

/-- A constant linear combination satisfies `IsContLinComb`. -/
theorem isContLinComb_const {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (L : List (ℂ × ResMonomial p n)) : IsContLinComb (fun _ : α ↦ L) :=
  ⟨L.length, fun j _ ↦ (L.get j).1, fun j ↦ (L.get j).2, fun _ ↦ continuous_const,
    fun _ ↦ (List.ofFn_get L).symm⟩

private lemma isContLinComb_append {α : Type*} [TopologicalSpace α] {p n : ℕ}
    {L₁ L₂ : α → List (ℂ × ResMonomial p n)} (h1 : IsContLinComb L₁) (h2 : IsContLinComb L₂) :
    IsContLinComb (fun q ↦ L₁ q ++ L₂ q) := by
  obtain ⟨m₁, c₁, M₁, hc₁, hL₁⟩ := h1
  obtain ⟨m₂, c₂, M₂, hc₂, hL₂⟩ := h2
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append M₁ M₂, ?_, fun q ↦ ?_⟩
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [Fin.append_left] using hc₁ i
    · simpa [Fin.append_right] using hc₂ i
  · dsimp only; rw [hL₁ q, hL₂ q]
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.length_append, List.length_ofFn] at hk1
    by_cases hk : k < m₁
    · have hlen1 : k < (List.ofFn fun j : Fin m₁ ↦ (c₁ j q, M₁ j)).length := by simpa using hk
      rw [List.getElem_append_left hlen1, List.getElem_ofFn, List.getElem_ofFn]
      have hfin : (⟨k, hk1⟩ : Fin (m₁ + m₂)) = Fin.castAdd m₂ ⟨k, hk⟩ := rfl
      rw [hfin, Fin.append_left, Fin.append_left]
    · push Not at hk
      have hlen1 : (List.ofFn fun j : Fin m₁ ↦ (c₁ j q, M₁ j)).length ≤ k := by simpa using hk
      have hk' : k - m₁ < m₂ := by omega
      rw [List.getElem_append_right hlen1, List.getElem_ofFn, List.getElem_ofFn]
      have hfin : (⟨k, hk1⟩ : Fin (m₁ + m₂)) = Fin.natAdd m₁ ⟨k - m₁, hk'⟩ := by
        ext; simp; omega
      rw [hfin, Fin.append_right, Fin.append_right]
      simp

private lemma isContLinComb_derivFactor {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (i : Fin p) (μ : Fin n) {u : α → ℂ} (hu : Continuous u) (f : BbpResFac p n) :
    IsContLinComb (fun q ↦ derivFactor i μ (u q) f) := by
  let c₁ : α → ℂ := fun q ↦ if f.1 then -star (u q) else -u q
  let c₂ : α → ℂ := fun q ↦ if f.1 then -u q else -star (u q)
  have hneg : Continuous (fun q ↦ -u q) := hu.neg
  have hconj : Continuous (fun q ↦ -(star (u q))) := by
    change Continuous (fun q ↦ -(starRingEnd ℂ (u q)))
    exact (Complex.continuous_conj.comp hu).neg
  have hc₁ : Continuous c₁ := by
    dsimp only [c₁]; cases h : f.1
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using hneg
    · simpa only [h, ↓reduceIte] using hconj
  have hc₂ : Continuous c₂ := by
    dsimp only [c₂]; cases h : f.1
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using hconj
    · simpa only [h, ↓reduceIte] using hneg
  refine ⟨2, ![c₁, c₂],
    ![[(f.1, f.2.1, Sum.inl i), (f.1, Sum.inr μ, f.2.2)],
      [(f.1, f.2.1, Sum.inr μ), (f.1, Sum.inl i, f.2.2)]],
    fun j ↦ by fin_cases j <;> assumption, fun q ↦ ?_⟩
  simp [derivFactor, List.ofFn_succ, c₁, c₂]

private lemma isContLinComb_derivMonomial {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (i : Fin p) (μ : Fin n) {u : α → ℂ} (hu : Continuous u) (M : ResMonomial p n) :
    IsContLinComb (fun q ↦ derivMonomial i μ (u q) M) := by
  induction M with
  | nil =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun _ ↦ by simp [derivMonomial]⟩
  | cons f rest ih =>
    obtain ⟨m₁, c₁, M₁, hc₁, h1⟩ := isContLinComb_derivFactor i μ hu f
    obtain ⟨m₂, c₂, M₂, hc₂, h2⟩ := ih
    have hL1 : IsContLinComb (fun q ↦ (derivFactor i μ (u q) f).map fun t ↦ (t.1, t.2 ++ rest)) :=
      ⟨m₁, c₁, fun j ↦ M₁ j ++ rest, hc₁, fun q ↦ by simp [h1 q, List.map_ofFn, Function.comp_def]⟩
    have hL2 : IsContLinComb (fun q ↦ (derivMonomial i μ (u q) rest).map fun t ↦ (t.1, f :: t.2)) :=
      ⟨m₂, c₂, fun j ↦ f :: M₂ j, hc₂, fun q ↦ by simp [h2 q, List.map_ofFn, Function.comp_def]⟩
    simpa [derivMonomial] using isContLinComb_append hL1 hL2

private lemma isContLinComb_derivLinComb {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (i : Fin p) (μ : Fin n) {u : α → ℂ} (hu : Continuous u)
    {L : α → List (ℂ × ResMonomial p n)} (hL : IsContLinComb L) :
    IsContLinComb (fun q ↦ derivLinComb i μ (u q) (L q)) := by
  obtain ⟨m, cs, Ms, hcs, heq⟩ := hL
  have haux : ∀ (k : ℕ) (cs : Fin k → α → ℂ) (Ms : Fin k → ResMonomial p n),
      (∀ j, Continuous (cs j)) →
      IsContLinComb (fun q ↦ derivLinComb i μ (u q) (List.ofFn fun j ↦ (cs j q, Ms j))) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun _ ↦ by simp [derivLinComb]⟩
    | succ k ih =>
      intro cs' Ms' hcs'
      obtain ⟨m₁, c₁, M₁, hc₁, h1⟩ := isContLinComb_derivMonomial i μ hu (Ms' 0)
      have hhd : IsContLinComb (fun q ↦
          (derivMonomial i μ (u q) (Ms' 0)).map fun s ↦ (cs' 0 q * s.1, s.2)) :=
        ⟨m₁, fun j q ↦ cs' 0 q * c₁ j q, M₁, fun j ↦ (hcs' 0).mul (hc₁ j),
          fun q ↦ by simp [h1 q, List.map_ofFn, Function.comp_def]⟩
      have htl := ih (fun j ↦ cs' j.succ) (fun j ↦ Ms' j.succ) (fun j ↦ hcs' j.succ)
      simpa [derivLinComb, List.ofFn_succ] using isContLinComb_append hhd htl
  have hres := haux m cs Ms hcs
  simpa only [← heq] using hres

/-- `deriv3LinComb` preserves `IsContLinComb`. -/
theorem isContLinComb_deriv3LinComb {α : Type*} [TopologicalSpace α] {p n : ℕ}
    (i : Fin p) (μ : Fin n) {u : α → ℂ} (hu : Continuous u)
    {L : α → List (ℂ × ResMonomial p n)} (hL : IsContLinComb L) :
    IsContLinComb (fun q ↦ deriv3LinComb i μ (u q) (L q)) :=
  isContLinComb_derivLinComb i μ hu
    (isContLinComb_derivLinComb i μ hu (isContLinComb_derivLinComb i μ hu hL))

/-- `iterDeriv3LinComb` preserves `IsContLinComb`. -/
theorem isContLinComb_iterDeriv3LinComb {α : Type*} [TopologicalSpace α] {p n : ℕ} :
    ∀ {ℓ : ℕ} (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n) {z : α → Fin ℓ → ℂ},
      (∀ s, Continuous fun q ↦ z q s) →
      ∀ {L : α → List (ℂ × ResMonomial p n)}, IsContLinComb L →
      IsContLinComb (fun q ↦ iterDeriv3LinComb rows cols (z q) (L q))
  | 0, _, _, _, _, _, hL => hL
  | _ + 1, rows, cols, _, hz, _, hL =>
    isContLinComb_iterDeriv3LinComb (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
      (fun s ↦ hz s.castSucc)
      (isContLinComb_deriv3LinComb (rows (Fin.last _)) (cols (Fin.last _)) (hz (Fin.last _)) hL)

/-- Continuity of `q ↦ evalLinComb (Y q) w (L q)` whenever `Y` is entrywise continuous and `L`
has continuous coefficients and fixed monomials. -/
theorem continuous_evalLinComb_of_isContLinComb {α : Type*} [TopologicalSpace α] {p n : ℕ}
    {w : ℂ} (hw : 0 < w.im) {Y : α → Matrix (Fin p) (Fin n) ℂ}
    (hY : ∀ a b, Continuous fun q ↦ Y q a b)
    {L : α → List (ℂ × ResMonomial p n)} (hL : IsContLinComb L) :
    Continuous (fun q ↦ evalLinComb (Y q) w (L q)) := by
  have hmat : Continuous (fun q ↦ fun a b ↦ Y q a b) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ hY a b
  have hfac (f : BbpResFac p n) : Continuous (fun q ↦ bbpEvFac (Y q) w f) := by
    have hentry : Continuous (fun q ↦ linearizedResolvent (Y q) w f.2.1 f.2.2) := by
      have hrew : (fun q ↦ linearizedResolvent (Y q) w f.2.1 f.2.2) =
          (fun Z : Fin p → Fin n → ℂ ↦
            linearizedResolvent (zeroRows (Matrix.of Z) ∅) w f.2.1 f.2.2) ∘
          (fun q a b ↦ Y q a b) := by
        ext q; simp only [Function.comp_apply, zeroRows_empty]; rfl
      rw [hrew]
      exact (continuous_linearizedResolvent_entry hw.ne' ∅ f.2.1 f.2.2).comp hmat
    have hconj : Continuous (fun q ↦ star (linearizedResolvent (Y q) w f.2.1 f.2.2)) := by
      change Continuous (fun q ↦ starRingEnd ℂ (linearizedResolvent (Y q) w f.2.1 f.2.2))
      exact Complex.continuous_conj.comp hentry
    cases hf : f.1
    · simpa only [bbp_evFac_def, hf, Bool.false_eq_true, ↓reduceIte] using hentry
    · simpa only [bbp_evFac_def, hf, ↓reduceIte] using hconj
  have hmon (M : ResMonomial p n) : Continuous (fun q ↦ evalMonomial (Y q) w M) := by
    induction M with
    | nil => simp only [evalMonomial_def, List.map_nil, List.prod_nil]; exact continuous_const
    | cons f rest ih =>
      simp only [evalMonomial_def, List.map_cons, List.prod_cons]
      exact (hfac f).mul ih
  obtain ⟨m, cs, Ms, hcs, heq⟩ := hL
  have hsum : (fun q ↦ evalLinComb (Y q) w (L q)) =
      fun q ↦ ∑ j : Fin m, cs j q * evalMonomial (Y q) w (Ms j) := by
    ext q
    simp [evalLinComb_def, heq q, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  rw [hsum]
  exact continuous_finset_sum_complex Finset.univ fun j _ ↦ (hcs j).mul (hmon (Ms j))

/-- Entrywise continuity of `q ↦ singleEntryUpdate (Y q) i μ (u q) (t q)`. -/
theorem continuous_singleEntryUpdate_entry {α : Type*} [TopologicalSpace α] {p n : ℕ}
    {Y : α → Matrix (Fin p) (Fin n) ℂ} (hY : ∀ a b, Continuous fun q ↦ Y q a b)
    (i : Fin p) (μ : Fin n) {u : α → ℂ} (hu : Continuous u) {t : α → ℝ} (ht : Continuous t)
    (a : Fin p) (b : Fin n) :
    Continuous (fun q ↦ singleEntryUpdate (Y q) i μ (u q) (t q) a b) := by
  have hrew : (fun q ↦ singleEntryUpdate (Y q) i μ (u q) (t q) a b) =
      if i = a ∧ μ = b then fun q ↦ Y q a b + (t q : ℂ) * u q else fun q ↦ Y q a b := by
    ext q; by_cases h : i = a ∧ μ = b <;> simp [singleEntryUpdate_def, h]
  rw [hrew]; split_ifs
  · exact (hY a b).add ((Complex.continuous_ofReal.comp ht).mul hu)
  · exact hY a b

/-- Entrywise continuity of `(t, z) ↦ multiEntryUpdate X rows cols (fun s ↦ (t s : ℂ) * z s)`. -/
theorem continuous_multiEntryUpdate_entry {p n : ℕ} :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (a : Fin p) (b : Fin n),
      Continuous (fun q : (Fin ℓ → ℝ) × (Fin ℓ → ℂ) ↦
        multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * q.2 s) a b)
  | 0, _, _, _, _, _ => by simp only [multiEntryUpdate_zero]; exact continuous_const
  | m + 1, X, rows, cols, a, b => by
    have hprev := continuous_multiEntryUpdate_entry X (rows ∘ Fin.castSucc)
      (cols ∘ Fin.castSucc) a b
    have hproj : Continuous (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ) ↦
        (q.1 ∘ Fin.castSucc, q.2 ∘ Fin.castSucc)) :=
      Continuous.prodMk
        (continuous_pi fun s ↦ (continuous_apply s.castSucc).comp continuous_fst)
        (continuous_pi fun s ↦ (continuous_apply s.castSucc).comp continuous_snd)
    have hbase := hprev.comp hproj
    have hrew : (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ) ↦
        multiEntryUpdate X rows cols (fun s ↦ (q.1 s : ℂ) * q.2 s) a b) =
        if rows (Fin.last m) = a ∧ cols (Fin.last m) = b then
          fun q ↦ multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
              (fun s ↦ (q.1 s.castSucc : ℂ) * q.2 s.castSucc) a b +
            (q.1 (Fin.last m) : ℂ) * q.2 (Fin.last m)
        else
          fun q ↦ multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
            (fun s ↦ (q.1 s.castSucc : ℂ) * q.2 s.castSucc) a b := by
      ext q
      by_cases h : rows (Fin.last m) = a ∧ cols (Fin.last m) = b <;>
        simp [multiEntryUpdate_succ, singleEntryUpdate_def, h, Function.comp_def]
    rw [hrew]; split_ifs
    · exact hbase.add
        ((Complex.continuous_ofReal.comp ((continuous_apply (Fin.last m)).comp continuous_fst)).mul
          ((continuous_apply (Fin.last m)).comp continuous_snd))
    · exact hbase

/-- Sign-flipping coordinates in `S : Finset (Fin ℓ)` of `z : Fin ℓ → ℂ`. -/
def signFlipVec {ℓ : ℕ} (S : Finset (Fin ℓ)) (z : Fin ℓ → ℂ) : Fin ℓ → ℂ :=
  fun s ↦ if s ∈ S then -z s else z s

/-- Definitional expansion of `signFlipVec`. -/
theorem signFlipVec_apply {ℓ : ℕ} (S : Finset (Fin ℓ)) (z : Fin ℓ → ℂ) (s : Fin ℓ) :
    signFlipVec S z s = if s ∈ S then -z s else z s := by rfl

/-- Probability measure `volume.restrict (Set.Icc 0 1)` on `ℝ`. -/
def unitIccMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `unitIccMeasure`. -/
theorem unitIccMeasure_def : unitIccMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance isProbabilityMeasure_unitIccMeasure : IsProbabilityMeasure unitIccMeasure :=
  ⟨by simp [unitIccMeasure_def, Real.volume_Icc]⟩

/-- Integrability of `z ↦ ∏ s, ‖z s‖ ^ 3` on a product measure `Measure.pi ν`. -/
theorem integrable_prod_norm_cube :
    ∀ {ℓ : ℕ} (ν : Fin ℓ → Measure ℂ) [∀ s, IsProbabilityMeasure (ν s)],
      (∀ s, Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (ν s)) →
      Integrable (fun z : Fin ℓ → ℂ ↦ ∏ s : Fin ℓ, ‖z s‖ ^ 3) (Measure.pi ν)
  | 0, _, _, _ => by simp
  | m + 1, ν, _, h3 => by
    let eC := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp : MeasurePreserving eC (Measure.pi ν)
        ((ν (Fin.last m)).prod (Measure.pi fun j : Fin m ↦ ν j.castSucc)) := by
      simpa only [Fin.succAbove_last] using measurePreserving_piFinSuccAbove ν (Fin.last m)
    have ih := integrable_prod_norm_cube (fun s : Fin m ↦ ν s.castSucc) (fun s ↦ h3 s.castSucc)
    have hprod : Integrable (fun q : ℂ × (Fin m → ℂ) ↦
        ‖q.1‖ ^ 3 * ∏ s : Fin m, ‖q.2 s‖ ^ 3)
        ((ν (Fin.last m)).prod (Measure.pi fun j : Fin m ↦ ν j.castSucc)) :=
      (h3 (Fin.last m)).mul_prod ih
    have hcomp := (hmp.integrable_comp_emb eC.measurableEmbedding).mpr hprod
    refine hcomp.congr (ae_of_all _ fun z ↦ ?_)
    simp [eC, Fin.init, Fin.prod_univ_castSucc, mul_comm]

/-- Almost-everywhere membership `∀ s, t s ∈ Set.Icc 0 1` under the product `unitIccMeasure`. -/
theorem ae_mem_unitIcc_pi {ℓ : ℕ} :
    ∀ᵐ t : Fin ℓ → ℝ ∂(Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure),
      ∀ s : Fin ℓ, t s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro s
  have hmp : MeasurePreserving (fun t : Fin ℓ → ℝ ↦ t s)
      (Measure.pi fun _ : Fin ℓ ↦ unitIccMeasure) unitIccMeasure :=
    measurePreserving_eval (fun _ : Fin ℓ ↦ unitIccMeasure) s
  exact hmp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

end ProbabilityTheory
