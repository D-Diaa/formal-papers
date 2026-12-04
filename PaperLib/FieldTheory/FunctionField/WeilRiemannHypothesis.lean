module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import PaperLib.FieldTheory.FunctionField.BombieriBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.PowerRootAmplification

/-!
# Weil's Riemann Hypothesis and Hasse–Weil Bound for Algebraic Function Fields

This module proves **Weil's Riemann Hypothesis** and the **Hasse–Weil bound** for algebraic
function fields $F/k$ over finite exact constant fields $k$ under standard Lean axioms, combining:

1. **F. K. Schmidt's theorem** and the **logarithmic-derivative trace identity**
   (`PaperLib.FieldTheory.FunctionField.ZetaBaseChange`);
2. **Bombieri's twisted-Frobenius upper and lower bounds** over an arithmetic progression of even
   constant extensions (`PaperLib.FieldTheory.FunctionField.BombieriBound`);
3. **Power-sum root amplification**
   (`PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.PowerRootAmplification`), yielding
   $\|\alpha\| \le \sqrt{q}$ for every reciprocal root $\alpha$ of $L_{F/k}(T)$; and
4. **Functional-equation palindromic symmetry** (`PaperLib.FieldTheory.FunctionField.ZetaSeries`),
   showing $q / \alpha$ is also a reciprocal root and hence $\|\alpha\| = \sqrt{q}$.

## Main results

- `PaperLib.FunctionField.exists_reciprocalRoots_zetaPolynomial`: F. K. Schmidt's existence of a
  degree-$1$ divisor together with the factorization
  $L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ over $\mathbb{C}$ with $|R| = 2g$ and
  $\|\alpha\| = \sqrt{q}$ for all $\alpha \in R$.
- `PaperLib.FunctionField.exists_reciprocalRoots_and_trace_formula`: reciprocal roots with the
  trace formula $\sum_{\alpha \in R} \alpha = q + 1 - \#\{P \mid \deg P = 1\}$.
- `PaperLib.FunctionField.norm_eq_sqrt_of_mem_reciprocalRoots`: every reciprocal root in any
  factorization of $L_{F/k}$ over $\mathbb{C}$ has norm $\sqrt{q}$.
- `PaperLib.FunctionField.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`: the
  Hasse–Weil bound $|\#\{P \mid \deg P = 1\} - (q + 1)| \le 2 g \sqrt{q}$.
- `PaperLib.FunctionField.ratFunc_weil_bound` and
  `PaperLib.FunctionField.ratFunc_classNumber_eq_one`: genus-$0$ base cases on `RatFunc k`.

## References

- A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  1041, Hermann, Paris, 1948.
- E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
  Bourbaki 430 (1972/73), Lecture Notes in Math. 383, Springer, 1974, 234–241.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 5 (Theorem 5.2.1, Corollary 5.1.11).
-/

public section

open Polynomial TauCeti MultiplicativeShiftSum
open scoped BigOperators

namespace PaperLib.FunctionField

/-- Unconditional genus-$0$ base case of the Hasse–Weil bound on `RatFunc k`:
$|\#\{P \mid \deg P = 1\} - (q + 1)| = 0 \le 2 \cdot 0 \cdot \sqrt{q}$. -/
theorem ratFunc_weil_bound (k : Type*) [Field k] [Finite k] :
    |(Nat.card {P : TauCeti.Place k (RatFunc k) // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (TauCeti.genus k (RatFunc k) : ℝ) * Real.sqrt (Nat.card k) := by
  rw [ratFunc_natCard_rationalPlaces, TauCeti.genus_ratFunc]
  simp

/-- Unconditional genus-$0$ base case of the class number evaluation:
$L_{k(t)/k}(1) = h_{k(t)} = 1$. -/
theorem ratFunc_classNumber_eq_one (k : Type*) [Field k] :
    (zetaPolynomial k (RatFunc k)).eval 1 = 1 := by
  rw [ratFunc_zetaPolynomial_eq_one, Polynomial.eval_one]

/-- Functional equation of `zetaPolynomial k F` evaluated over $\mathbb{C}$:
for every nonzero $z \in \mathbb{C}$,
$$q^g z^{2g} L_{F/k}\bigl((q z)^{-1}\bigr) = L_{F/k}(z).$$ -/
private theorem eval_zetaPolynomial_functional_eq {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1)
    {z : ℂ} (hz : z ≠ 0) :
    (Nat.card k : ℂ) ^ TauCeti.genus k F * z ^ (2 * TauCeti.genus k F) *
        ((zetaPolynomial k F).map (Int.castRingHom ℂ)).eval (((Nat.card k : ℂ) * z)⁻¹) =
      ((zetaPolynomial k F).map (Int.castRingHom ℂ)).eval z := by
  set g := TauCeti.genus k F
  set q : ℂ := (Nat.card k : ℂ)
  set LC : ℂ[X] := (zetaPolynomial k F).map (Int.castRingHom ℂ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hdeg : LC.natDegree ≤ 2 * g := by
    have h1 := Polynomial.natDegree_map_le (f := Int.castRingHom ℂ) (p := zetaPolynomial k F)
    rw [natDegree_zetaPolynomial hF hex hD₁] at h1
    exact h1
  have heval_sum : ∀ w : ℂ, LC.eval w = ∑ i ∈ Finset.range (2 * g + 1), LC.coeff i * w ^ i :=
    fun w ↦ Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self _)) w
  rw [heval_sum ((q * z)⁻¹), heval_sum z, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub_eq : 2 * g + 1 - 1 - i = 2 * g - i := by omega
  rw [hsub_eq]
  have hsym := congrArg (Int.cast : ℤ → ℂ) (pow_mul_coeff_zetaPolynomial_sub hF hex hD₁ hi_le)
  push_cast at hsym
  have hcoeff_eq : q ^ i * LC.coeff (2 * g - i) = q ^ g * LC.coeff i := by
    dsimp only [LC, q, g]
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact hsym
  have hpow_z : z ^ (2 * g) * (z⁻¹) ^ (2 * g - i) = z ^ i := by
    have h1 : (2 * g : ℕ) = i + (2 * g - i) := by omega
    calc z ^ (2 * g) * (z⁻¹) ^ (2 * g - i)
        = z ^ (i + (2 * g - i)) * (z⁻¹) ^ (2 * g - i) := by rw [← h1]
      _ = z ^ i * (z ^ (2 * g - i) * (z⁻¹) ^ (2 * g - i)) := by rw [pow_add, mul_assoc]
      _ = z ^ i * (z * z⁻¹) ^ (2 * g - i) := by rw [← mul_pow]
      _ = z ^ i := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
  have hqi_ne : q ^ i ≠ 0 := pow_ne_zero i hq_ne
  have hcoeff_div : LC.coeff (2 * g - i) = q ^ g * LC.coeff i * (q ^ i)⁻¹ := by
    rw [← hcoeff_eq, mul_comm (q ^ i), mul_assoc, mul_inv_cancel₀ hqi_ne, mul_one]
  have hq_cancel : q ^ g * (q⁻¹) ^ (2 * g - i) * q ^ g * (q ^ i)⁻¹ = 1 := by
    calc q ^ g * (q⁻¹) ^ (2 * g - i) * q ^ g * (q ^ i)⁻¹
        = (q ^ g * q ^ g) * ((q⁻¹) ^ (2 * g - i) * (q⁻¹) ^ i) := by rw [inv_pow]; ring
      _ = q ^ (2 * g) * (q⁻¹) ^ (2 * g) := by
          rw [← pow_add, ← pow_add, show g + g = 2 * g by omega,
            show 2 * g - i + i = 2 * g by omega]
      _ = (q * q⁻¹) ^ (2 * g) := by rw [← mul_pow]
      _ = 1 := by rw [mul_inv_cancel₀ hq_ne, one_pow]
  calc q ^ g * z ^ (2 * g) * (LC.coeff (2 * g - i) * ((q * z)⁻¹) ^ (2 * g - i))
      = q ^ g * z ^ (2 * g) * ((q ^ g * LC.coeff i * (q ^ i)⁻¹) *
          ((q⁻¹) ^ (2 * g - i) * (z⁻¹) ^ (2 * g - i))) := by
        rw [hcoeff_div, mul_inv, mul_pow]
    _ = (q ^ g * (q⁻¹) ^ (2 * g - i) * q ^ g * (q ^ i)⁻¹) *
          (LC.coeff i * (z ^ (2 * g) * (z⁻¹) ^ (2 * g - i))) := by ring
    _ = LC.coeff i * z ^ i := by rw [hq_cancel, one_mul, hpow_z]

/-- **Weil's Riemann Hypothesis for algebraic function fields** (A. Weil 1948; E. Bombieri 1974;
H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, Theorem 5.2.1 and
Corollary 5.1.11): for every algebraic function field $F/k$ of genus $g$ over a finite exact
constant field $k$ of cardinality $q = |k|$, there exists a divisor of degree $1$ (F. K. Schmidt)
and a multiset $R$ of $2g$ complex numbers with $\|\alpha\| = \sqrt{q}$ for all $\alpha \in R$
such that $L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ in $\mathbb{C}[T]$. -/
theorem exists_reciprocalRoots_zetaPolynomial
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1) ∧
      ∃ R : Multiset ℂ,
        R.card = 2 * TauCeti.genus k F ∧
        (∀ α ∈ R, ‖α‖ = Real.sqrt (Nat.card k)) ∧
        (zetaPolynomial k F).map (Int.castRingHom ℂ) =
          (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
  have hD₁ : ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1 :=
    exists_divisor_degree_eq_one hF hex
  refine ⟨hD₁, ?_⟩
  let LC : ℂ[X] := (zetaPolynomial k F).map (Int.castRingHom ℂ)
  let R : Multiset ℂ := reciprocalRoots LC
  have hLC0 : LC.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, coeff_zero_zetaPolynomial hF]; simp
  have hLC_deg : LC.natDegree = 2 * TauCeti.genus k F := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_zetaPolynomial hF hex hD₁]
  have hR_card : R.card = 2 * TauCeti.genus k F := by
    rw [card_reciprocalRoots, hLC_deg]
  have hLC_prod : LC = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
    rw [← reciprocalRootPoly_def]
    exact eq_reciprocalRootPoly_reciprocalRoots hLC0
  -- Step 1: Identify power sums `reciprocalRootPowerSum R m = q^m + 1 - N_m(F/k)`.
  let tSeq : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else ((Nat.card k : ℂ) ^ m + 1) - (rationalPlaceCountOver hF m : ℂ)
  have hpowerSum : ∀ m : ℕ, reciprocalRootPowerSum R m = tSeq m := by
    intro m
    exact (eq_reciprocalRootPowerSum_of_logDeriv_eq hLC0 (by simp)
      (zetaPolynomial_mul_traceSeries_eq_neg_X_mul_derivative hF hex) m).symm
  -- Step 2: Obtain Bombieri's bound on the subsequence `M * t` and amplify to `‖α‖ ≤ √q`.
  obtain ⟨M, C, hM_pos, hC_nonneg, hbound⟩ :=
    exists_even_step_abs_rationalPlaceCountOver_sub_le hF hex
  let RM : Multiset ℂ := R.map (· ^ M)
  have hRM_powerSum : ∀ t : ℕ, 1 ≤ t →
      ‖reciprocalRootPowerSum RM t‖ ≤ C * (Real.sqrt (Nat.card k) ^ M) ^ t := by
    intro t ht
    have hMt_ne : M * t ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hEq : reciprocalRootPowerSum RM t = reciprocalRootPowerSum R (M * t) := by
      rw [reciprocalRootPowerSum_of_ne_zero RM (by omega),
        reciprocalRootPowerSum_of_ne_zero R hMt_ne]
      simp only [RM, Multiset.map_map, Function.comp_def, ← pow_mul]
    rw [hEq, hpowerSum (M * t)]
    simp only [tSeq, hMt_ne, ↓reduceIte]
    exact hbound t ht
  have hB_pos : 0 < Real.sqrt (Nat.card k) ^ M :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Finite.card_pos)) M
  have hnorm_le : ∀ α ∈ R, ‖α‖ ≤ Real.sqrt (Nat.card k) := by
    intro α hα
    have hαM : ‖α ^ M‖ ≤ Real.sqrt (Nat.card k) ^ M :=
      norm_mem_le_of_powerSum_bound hC_nonneg hB_pos hRM_powerSum (Multiset.mem_map_of_mem _ hα)
    rw [norm_pow] at hαM
    exact le_of_pow_le_pow_left₀ (by omega) (Real.sqrt_nonneg _) hαM
  -- Step 3: Functional equation gives `q / α ∈ R`, hence `√q ≤ ‖α‖`, so `‖α‖ = √q`.
  have hnorm_eq : ∀ α ∈ R, ‖α‖ = Real.sqrt (Nat.card k) := by
    intro α hα
    have hα_mem := (mem_reciprocalRoots_iff (by rw [hLC0]; exact one_ne_zero)).mp hα
    obtain ⟨hα0, hα_root⟩ := hα_mem
    have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := Nat.cast_pos.mpr Finite.card_pos
    have hq_ne : (Nat.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    let β : ℂ := (Nat.card k : ℂ) / α
    have hβ0 : β ≠ 0 := div_ne_zero hq_ne hα0
    have hβ_root : LC.eval β⁻¹ = 0 := by
      have hfe := eval_zetaPolynomial_functional_eq hF hex hD₁ (inv_ne_zero hα0)
      rw [hα_root] at hfe
      have hfactor_ne :
          (Nat.card k : ℂ) ^ TauCeti.genus k F * (α⁻¹) ^ (2 * TauCeti.genus k F) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ (inv_ne_zero hα0))
      have h0 : LC.eval (((Nat.card k : ℂ) * α⁻¹)⁻¹) = 0 :=
        (mul_eq_zero.mp hfe).resolve_left hfactor_ne
      have hinv_eq : β⁻¹ = ((Nat.card k : ℂ) * α⁻¹)⁻¹ := by
        dsimp only [β]; rw [div_eq_mul_inv]
      rwa [hinv_eq]
    have hβ_mem : β ∈ R :=
      (mem_reciprocalRoots_iff (by rw [hLC0]; exact one_ne_zero)).mpr ⟨hβ0, hβ_root⟩
    have hβ_le : ‖β‖ ≤ Real.sqrt (Nat.card k) := hnorm_le β hβ_mem
    have hnorm_β : ‖β‖ = (Nat.card k : ℝ) / ‖α‖ := by
      dsimp only [β]; rw [norm_div, Complex.norm_natCast]
    rw [hnorm_β, div_le_iff₀ (norm_pos_iff.mpr hα0)] at hβ_le
    have hnorm_ge : Real.sqrt (Nat.card k) ≤ ‖α‖ := by
      have hsq : Real.sqrt (Nat.card k) * Real.sqrt (Nat.card k) = (Nat.card k : ℝ) :=
        Real.mul_self_sqrt hq_pos.le
      have hsqrt_pos : 0 < Real.sqrt (Nat.card k) := Real.sqrt_pos.mpr hq_pos
      nlinarith
    exact le_antisymm (hnorm_le α hα) hnorm_ge
  exact ⟨R, hR_card, hnorm_eq, hLC_prod⟩

/-- Linear coefficient of a product $\prod_{\alpha \in R} (1 - \alpha X)$ equals
$-\sum_{\alpha \in R} \alpha$. -/
private theorem coeff_one_multiset_prod_one_sub (R : Multiset ℂ) :
    ((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 1 = -R.sum ∧
      ((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 0 = 1 := by
  rw [← reciprocalRootPoly_def]
  exact ⟨coeff_one_reciprocalRootPoly R, coeff_zero_reciprocalRootPoly R⟩

/-- **Reciprocal roots and trace formula**: for any algebraic function field $F/k$ over a finite
exact constant field $k$, there exists a multiset $R$ of $2g$ nonzero complex numbers such that
$L_{F/k}(T) = \prod_{\alpha \in R} (1 - \alpha T)$ and
$\sum_{\alpha \in R} \alpha = q + 1 - \#\{P \mid \deg P = 1\}$.
See `exists_reciprocalRoots_zetaPolynomial` and `norm_eq_sqrt_of_mem_reciprocalRoots` for
$\|\alpha\| = \sqrt{q}$. -/
theorem exists_reciprocalRoots_and_trace_formula
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ R : Multiset ℂ,
      R.card = 2 * TauCeti.genus k F ∧
      (∀ α ∈ R, α ≠ 0) ∧
      (zetaPolynomial k F).map (Int.castRingHom ℂ) =
        (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod ∧
      R.sum = ((Nat.card k : ℂ) + 1) -
        (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℂ) := by
  obtain ⟨hD₁, R, hcard, hnorm, hprod⟩ := exists_reciprocalRoots_zetaPolynomial hF hex
  have hne : ∀ α ∈ R, α ≠ 0 := by
    intro α hα h0
    have hn := hnorm α hα
    rw [h0, norm_zero] at hn
    have hpos : (0 : ℝ) < Real.sqrt (Nat.card k) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Finite.card_pos)
    linarith
  have htrace : R.sum = ((Nat.card k : ℂ) + 1) -
      (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℂ) := by
    have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hprod
    rw [Polynomial.coeff_map, coeff_one_zetaPolynomial hF hex hD₁,
      (coeff_one_multiset_prod_one_sub R).1] at hc1
    simp only [eq_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one] at hc1
    calc R.sum = -(-R.sum) := (neg_neg _).symm
      _ = -((Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℂ) -
            ((Nat.card k : ℂ) + 1)) := by rw [hc1]
      _ = ((Nat.card k : ℂ) + 1) -
            (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℂ) := by ring
  exact ⟨R, hcard, hne, hprod, htrace⟩

/-- Every reciprocal root $\alpha$ appearing in any factorization
$L_{F/k}(T) = \prod_{\alpha \in R'} (1 - \alpha T)$ over $\mathbb{C}$ satisfies
$\|\alpha\| = \sqrt{q}$. -/
theorem norm_eq_sqrt_of_mem_reciprocalRoots
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {R' : Multiset ℂ}
    (hprod' : (zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R'.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod)
    {α : ℂ} (hα : α ∈ R') (hα0 : α ≠ 0) :
    ‖α‖ = Real.sqrt (Nat.card k) := by
  obtain ⟨_, R, _, hnorm, hprod⟩ := exists_reciprocalRoots_zetaPolynomial hF hex
  have heval : ((R.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod).eval α⁻¹ = 0 := by
    rw [← hprod, hprod', Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    refine Multiset.mem_map.mpr ⟨1 - Polynomial.C α * Polynomial.X,
      Multiset.mem_map.mpr ⟨α, hα, rfl⟩, ?_⟩
    simp [mul_inv_cancel₀ hα0]
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
  obtain ⟨_, hmem, hβ_eq⟩ := Multiset.mem_map.mp heval
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hmem
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hβ_eq
  have hαβ : α = β := by
    have h1 : β * α⁻¹ = 1 := (sub_eq_zero.mp hβ_eq).symm
    calc α = (β * α⁻¹) * α := by rw [h1, one_mul]
      _ = β * (α⁻¹ * α) := mul_assoc _ _ _
      _ = β := by rw [inv_mul_cancel₀ hα0, mul_one]
  rw [hαβ]
  exact hnorm β hβ

/-- **Hasse–Weil bound for algebraic function fields** (A. Weil 1948; Stichtenoth, Theorem 5.2.1):
for every algebraic function field $F/k$ of genus $g$ over a finite exact constant field $k$ of
cardinality $q$,
$$|\#\{P \mid \deg P = 1\} - (q + 1)| \le 2 g \sqrt{q}.$$ -/
theorem abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  obtain ⟨R, hcard, hne, hprod, htrace⟩ := exists_reciprocalRoots_and_trace_formula hF hex
  set x : ℝ := (Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)
  have hsum_eq : (x : ℂ) = -R.sum := by
    dsimp only [x]; rw [htrace]; push_cast; ring
  have habs : |x| = ‖R.sum‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum_eq, norm_neg]
  rw [habs]
  have hR_norm : ∀ α ∈ R, ‖α‖ ≤ Real.sqrt (Nat.card k) := fun α hα ↦
    le_of_eq (norm_eq_sqrt_of_mem_reciprocalRoots hF hex hprod hα (hne α hα))
  calc ‖R.sum‖
      ≤ (R.map norm).sum := norm_multiset_sum_le R
    _ ≤ (R.map fun _ ↦ Real.sqrt (Nat.card k)).sum := Multiset.sum_map_le_sum_map _ _ hR_norm
    _ = 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Nat.card k) := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
        push_cast; ring

end PaperLib.FunctionField
