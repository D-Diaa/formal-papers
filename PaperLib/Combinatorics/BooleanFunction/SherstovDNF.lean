module

public import PaperLib.Combinatorics.BooleanFunction.DNFFormula
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.BooleanFunction.NisanSzegedy

/-!
# Sherstov's Near-Linear Approximate-Degree Lower Bound for Constant-Width DNFs

This module develops the polynomial-size bounded-width and exact-width hard DNF family predicates
over the Boolean hypercube $\Omega_k = \{0, 1\}^{[k]}$ (`Fin k → Bool`), proves their standard Lean
axioms
equivalence via uniform-width padding (`BooleanFunction.DNFFormula.cleanAndPad`), establishes
standard Lean axioms special cases for $\delta \ge 1/2$ (via Nisan–Szegedy and coordinate
dictatorships) and
hypothesis-sharpness refutations (when $\delta < 0$, when the width bound is $0$, or when the DNF
size is bounded by $1$ for $\delta < 1$), and states Sherstov's near-linear approximate-degree
lower bound for constant-width polynomial-size DNF formulas for every $\delta \in (0, 1)$ together
with its normalized exact-width corollary:

1. **Hard bounded-width and exact-width DNF family predicates**:
   `PaperLib.BooleanFunction.HasHardBoundedWidthDNF` and
   `PaperLib.BooleanFunction.HasHardExactWidthDNF`, their monotonicity in $\delta$, and their
   equivalence (under standard Lean axioms)
   `PaperLib.BooleanFunction.hasHardExactWidthDNF_iff_hasHardBoundedWidthDNF`.
2. **Witnesses (under standard Lean axioms) and hypothesis-sharpness counterexamples**:
   - `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_half`,
     `PaperLib.BooleanFunction.hasHardExactWidthDNF_half`,
     `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_of_ge_half`,
     `PaperLib.BooleanFunction.hasHardExactWidthDNF_of_ge_half`,
     `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_one`, and
     `PaperLib.BooleanFunction.hasHardExactWidthDNF_one`: unconditional witnesses at $\delta = 1/2$,
     $\delta \ge 1/2$, and $\delta = 1$.
   - `PaperLib.BooleanFunction.approxDegree_eval_le_of_hasWidthAtMost_zero`,
     `PaperLib.BooleanFunction.approxDegree_eval_le_of_size_le_one`,
     `PaperLib.BooleanFunction.not_hasHardBoundedWidthDNF_of_neg`,
     `PaperLib.BooleanFunction.not_hasHardExactWidthDNF_of_neg`,
     `PaperLib.BooleanFunction.not_exists_hardWidthZeroDNF`, and
     `PaperLib.BooleanFunction.not_exists_hardSizeOneDNF`: unconditional degree upper bounds and
     sharpness refutations when $\delta < 0$, when width $W_0 = 0$ is permitted, or when the DNF
     size is at most $1$ with $\delta < 1$.
3. **Canonical megatheorem and normalized exact-width corollary**:
   - `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf`: Sherstov's theorem (2025, prelim.
     STOC 2022) that for every $\delta \in (0, 1)$, there exist $W_0 \ge 1$, $C_0 \ge 1$,
     $a_0 > 0$, and $k_0$ such that for all $k \ge k_0$ some Boolean function on $\Omega_k$ has
     $(1/3)$-approximate degree at least $a_0 k^{1 - \delta}$ and is computed by a DNF of width at
     most $W_0$ and size at most $k^{C_0}$.
   - `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf`,
     `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_of_mem_Ioo`,
     `PaperLib.BooleanFunction.hasHardExactWidthDNF_of_mem_Ioo`,
     `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf_of_pos`, and
     `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf_of_pos`: normalized exact-width DNF
     families for $\delta \in (0, 1)$ and extensions to all $\delta > 0$.

## Main declarations

- `PaperLib.BooleanFunction.HasHardBoundedWidthDNF`,
  `PaperLib.BooleanFunction.HasHardExactWidthDNF`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_of_hasHardBoundedWidthDNF`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_iff_hasHardBoundedWidthDNF`: hard bounded-width
  and exact-width DNF family predicates and their uniform-width padding equivalence.
- `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_half`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_half`,
  `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_of_ge_half`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_of_ge_half`,
  `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_one`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_one`: standard Lean axioms positive witnesses for
  $\delta \ge 1/2$.
- `PaperLib.BooleanFunction.approxDegree_eval_le_of_hasWidthAtMost_zero`,
  `PaperLib.BooleanFunction.approxDegree_eval_le_of_size_le_one`,
  `PaperLib.BooleanFunction.not_hasHardBoundedWidthDNF_of_neg`,
  `PaperLib.BooleanFunction.not_hasHardExactWidthDNF_of_neg`,
  `PaperLib.BooleanFunction.not_exists_hardWidthZeroDNF`,
  `PaperLib.BooleanFunction.not_exists_hardSizeOneDNF`: standard Lean axioms degree upper bounds
  and hypothesis-sharpness refutations.
- `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf`,
  `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf`,
  `PaperLib.BooleanFunction.hasHardBoundedWidthDNF_of_mem_Ioo`,
  `PaperLib.BooleanFunction.hasHardExactWidthDNF_of_mem_Ioo`,
  `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf_of_pos`,
  `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf_of_pos`: Sherstov's constant-width DNF
  approximate-degree lower bound and its normalized exact-width corollaries.
-/

public section

open BooleanFunction

namespace PaperLib.BooleanFunction

/-! ### 1. Hard Bounded-Width and Exact-Width DNF Family Predicates -/

section HardDNFPredicates

/-- Existence of a family of polynomial-size, constant-width DNF formulas over $\Omega_k$ whose
$(1/3)$-approximate degree grows at least as $a_0 k^{1 - \delta}$. -/
@[expose] def HasHardBoundedWidthDNF (δ : ℝ) : Prop :=
  ∃ (W₀ C₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 1 ≤ W₀ ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧
    ∀ k : ℕ, k₀ ≤ k →
      ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
        a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
        D.Computes f ∧ D.HasWidthAtMost W₀ ∧ D.size ≤ k ^ C₀

/-- Definitional unfolding of `PaperLib.BooleanFunction.HasHardBoundedWidthDNF`. -/
lemma hasHardBoundedWidthDNF_def (δ : ℝ) :
    HasHardBoundedWidthDNF δ =
      (∃ (W₀ C₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 1 ≤ W₀ ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧
        ∀ k : ℕ, k₀ ≤ k →
          ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
            a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
            D.Computes f ∧ D.HasWidthAtMost W₀ ∧ D.size ≤ k ^ C₀) :=
  rfl

@[grind =]
lemma hasHardBoundedWidthDNF_iff (δ : ℝ) :
    HasHardBoundedWidthDNF δ ↔
      ∃ (W₀ C₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 1 ≤ W₀ ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧
        ∀ k : ℕ, k₀ ≤ k →
          ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
            a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
            D.Computes f ∧ D.HasWidthAtMost W₀ ∧ D.size ≤ k ^ C₀ :=
  Iff.rfl

/-- Existence of a family of polynomial-size, exact-width DNF formulas over $\Omega_k$ with
distinct variables per term, no contradictory terms, at least one term, and $(1/3)$-approximate
degree at least $a k^{1 - \delta}$. -/
@[expose] def HasHardExactWidthDNF (δ : ℝ) : Prop :=
  ∃ (W C : ℕ) (a : ℝ) (k₀ : ℕ), 1 ≤ W ∧ 1 ≤ C ∧ 0 < a ∧
    ∀ k : ℕ, k₀ ≤ k →
      ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
        a * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
        D.Computes f ∧ 1 ≤ D.size ∧ D.size ≤ k ^ C ∧
        D.HasExactWidth W ∧ D.HasDistinctTermVars ∧ D.HasNoContradictoryTerm

/-- Definitional unfolding of `PaperLib.BooleanFunction.HasHardExactWidthDNF`. -/
lemma hasHardExactWidthDNF_def (δ : ℝ) :
    HasHardExactWidthDNF δ =
      (∃ (W C : ℕ) (a : ℝ) (k₀ : ℕ), 1 ≤ W ∧ 1 ≤ C ∧ 0 < a ∧
        ∀ k : ℕ, k₀ ≤ k →
          ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
            a * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
            D.Computes f ∧ 1 ≤ D.size ∧ D.size ≤ k ^ C ∧
            D.HasExactWidth W ∧ D.HasDistinctTermVars ∧ D.HasNoContradictoryTerm) :=
  rfl

@[grind =]
lemma hasHardExactWidthDNF_iff (δ : ℝ) :
    HasHardExactWidthDNF δ ↔
      ∃ (W C : ℕ) (a : ℝ) (k₀ : ℕ), 1 ≤ W ∧ 1 ≤ C ∧ 0 < a ∧
        ∀ k : ℕ, k₀ ≤ k →
          ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
            a * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
            D.Computes f ∧ 1 ≤ D.size ∧ D.size ≤ k ^ C ∧
            D.HasExactWidth W ∧ D.HasDistinctTermVars ∧ D.HasNoContradictoryTerm :=
  Iff.rfl

/-- Monotonicity of `PaperLib.BooleanFunction.HasHardBoundedWidthDNF`: larger $\delta$ yields a
weaker approximate-degree lower bound $k^{1 - \delta}$. -/
lemma HasHardBoundedWidthDNF.mono {δ₁ δ₂ : ℝ} (h : HasHardBoundedWidthDNF δ₁) (hle : δ₁ ≤ δ₂) :
    HasHardBoundedWidthDNF δ₂ := by
  rcases h with ⟨W₀, C₀, a₀, k₀, hW₀, hC₀, ha₀, hfam⟩
  refine ⟨W₀, C₀, a₀, max k₀ 1, hW₀, hC₀, ha₀, fun k hk ↦ ?_⟩
  rcases hfam k ((le_max_left k₀ 1).trans hk) with ⟨f, D, hDeg, hComp, hW, hS⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right k₀ 1).trans hk
  have hrpow : (k : ℝ) ^ (1 - δ₂) ≤ (k : ℝ) ^ (1 - δ₁) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  exact ⟨f, D, (mul_le_mul_of_nonneg_left hrpow ha₀.le).trans hDeg, hComp, hW, hS⟩

/-- Contradictory-term deletion and uniform-width padding (`BooleanFunction.DNFFormula.cleanAndPad`)
convert any hard bounded-width DNF family for parameter $\delta$ into a hard exact-width DNF family
with distinct variables per term, no contradictory terms, and size in $[1, k^C]$. -/
theorem hasHardExactWidthDNF_of_hasHardBoundedWidthDNF {δ : ℝ} (h : HasHardBoundedWidthDNF δ) :
    HasHardExactWidthDNF δ := by
  rcases h with ⟨W₀, C₀, a₀, k₀, hW₀, hC₀, ha₀, hfam⟩
  refine ⟨W₀, C₀ + W₀, a₀, max k₀ (max W₀ 2), hW₀, hC₀.trans (Nat.le_add_right C₀ W₀), ha₀,
    fun k hk ↦ ?_⟩
  have hk₀ : k₀ ≤ k := (le_max_left k₀ _).trans hk
  have hWk : W₀ ≤ k := (le_max_left W₀ 2).trans ((le_max_right k₀ _).trans hk)
  have hk2 : 2 ≤ k := (le_max_right W₀ 2).trans ((le_max_right k₀ _).trans hk)
  rcases hfam k hk₀ with ⟨f, D, hDeg, hComp, hWidth, hSize⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdeg_pos : 0 < approxDegree (1 / 3) (fun z ↦ (f z).toReal) := by
    have hrpow_pos : 0 < a₀ * (k : ℝ) ^ (1 - δ) :=
      mul_pos ha₀ (Real.rpow_pos_of_pos hk_pos (1 - δ))
    exact_mod_cast hrpow_pos.trans_le hDeg
  exact ⟨f, D.cleanAndPad W₀, hDeg, D.computes_cleanAndPad W₀ hComp,
    DNFFormula.one_le_size_cleanAndPad_of_approxDegree_pos W₀ (by norm_num) hComp hdeg_pos,
    D.size_cleanAndPad_le_pow hSize hk2,
    D.hasExactWidth_cleanAndPad hWidth le_rfl hWk,
    D.hasDistinctTermVars_cleanAndPad W₀,
    D.hasNoContradictoryTerm_cleanAndPad W₀⟩

/-- For every $\delta \in \mathbb{R}$, `PaperLib.BooleanFunction.HasHardExactWidthDNF` is equivalent
to `PaperLib.BooleanFunction.HasHardBoundedWidthDNF`. -/
theorem hasHardExactWidthDNF_iff_hasHardBoundedWidthDNF (δ : ℝ) :
    HasHardExactWidthDNF δ ↔ HasHardBoundedWidthDNF δ := by
  refine ⟨fun h ↦ ?_, hasHardExactWidthDNF_of_hasHardBoundedWidthDNF⟩
  rcases h with ⟨W, C, a, k₀, hW, hC, ha, hfam⟩
  refine ⟨W, C, a, k₀, hW, hC, ha, fun k hk ↦ ?_⟩
  rcases hfam k hk with ⟨f, D, hDeg, hComp, -, hSize, hExact, -, -⟩
  exact ⟨f, D, hDeg, hComp, DNFFormula.hasWidthAtMost_of_hasExactWidth hExact, hSize⟩

/-- Monotonicity of `PaperLib.BooleanFunction.HasHardExactWidthDNF`: larger $\delta$ yields a weaker
approximate-degree lower bound $k^{1 - \delta}$. -/
lemma HasHardExactWidthDNF.mono {δ₁ δ₂ : ℝ} (h : HasHardExactWidthDNF δ₁) (hle : δ₁ ≤ δ₂) :
    HasHardExactWidthDNF δ₂ :=
  hasHardExactWidthDNF_of_hasHardBoundedWidthDNF
    (((hasHardExactWidthDNF_iff_hasHardBoundedWidthDNF δ₁).mp h).mono hle)

end HardDNFPredicates

/-! ### 2. Special Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)-/

section StandardLeanAxiomsWitnessesAndSharpness

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardBoundedWidthDNF` at $\delta = 1/2$,
witnessed by the $k$-variable disjunction `BooleanFunction.orBool` and its width-$1$, size-$k$ DNF
formula `BooleanFunction.DNFFormula.orFormula` via the Nisan–Szegedy lower bound
`BooleanFunction.approxDegree_one_third_orBool_ge`. -/
theorem hasHardBoundedWidthDNF_half : HasHardBoundedWidthDNF (1 / 2) := by
  refine ⟨1, 1, 1 / 4, 1, le_rfl, le_rfl, by norm_num, fun k hk ↦ ?_⟩
  refine ⟨orBool, DNFFormula.orFormula k, ?_, DNFFormula.computes_orFormula k,
    DNFFormula.hasWidthAtMost_orFormula k, ?_⟩
  · have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    have hns := approxDegree_one_third_orBool_ge hk
    linarith
  · rw [DNFFormula.size_orFormula, pow_one]

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardExactWidthDNF` at
$\delta = 1/2$. -/
theorem hasHardExactWidthDNF_half : HasHardExactWidthDNF (1 / 2) :=
  hasHardExactWidthDNF_of_hasHardBoundedWidthDNF hasHardBoundedWidthDNF_half

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardBoundedWidthDNF` for every
$\delta \ge 1/2$ under standard Lean axioms, obtained from
`PaperLib.BooleanFunction.hasHardBoundedWidthDNF_half` by monotonicity. -/
theorem hasHardBoundedWidthDNF_of_ge_half {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    HasHardBoundedWidthDNF δ :=
  hasHardBoundedWidthDNF_half.mono hδ

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardExactWidthDNF` for every
$\delta \ge 1/2$ in standard Lean axioms. -/
theorem hasHardExactWidthDNF_of_ge_half {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    HasHardExactWidthDNF δ :=
  hasHardExactWidthDNF_half.mono hδ

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardBoundedWidthDNF` at $\delta = 1$,
witnessed directly by coordinate dictatorship formulas
`BooleanFunction.DNFFormula.dictatorship`. -/
theorem hasHardBoundedWidthDNF_one : HasHardBoundedWidthDNF 1 := by
  refine ⟨1, 1, 1, 1, le_rfl, le_rfl, zero_lt_one, fun k hk ↦ ?_⟩
  refine ⟨fun z ↦ z ⟨0, hk⟩, DNFFormula.dictatorship ⟨0, hk⟩, ?_,
    DNFFormula.computes_dictatorship ⟨0, hk⟩, DNFFormula.hasWidthAtMost_dictatorship ⟨0, hk⟩, ?_⟩
  · rw [approxDegree_one_third_dictatorship ⟨0, hk⟩]
    simp
  · rw [DNFFormula.size_dictatorship, pow_one]
    exact hk

/-- Unconditional validity of `PaperLib.BooleanFunction.HasHardExactWidthDNF` at $\delta = 1$. -/
theorem hasHardExactWidthDNF_one : HasHardExactWidthDNF 1 :=
  hasHardExactWidthDNF_of_hasHardBoundedWidthDNF hasHardBoundedWidthDNF_one

private noncomputable def literalPoly {k : ℕ} (l : Literal k) : MvPolynomial (Fin k) ℝ :=
  if l.polarity then MvPolynomial.X l.var
  else MvPolynomial.C 1 - MvPolynomial.X l.var

private lemma evalBool_literalPoly {k : ℕ} (l : Literal k) (z : Fin k → Bool) :
    evalBool (literalPoly l) z = (l.eval z).toReal := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases hv : z v <;> simp [literalPoly, hv]

private lemma totalDegree_literalPoly_le {k : ℕ} (l : Literal k) :
    (literalPoly l).totalDegree ≤ 1 := by
  rw [literalPoly]
  split_ifs
  · simp
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))

private noncomputable def termPoly {k : ℕ} (T : Finset (Literal k)) : MvPolynomial (Fin k) ℝ :=
  ∏ l ∈ T, literalPoly l

private lemma evalBool_termPoly {k : ℕ} (T : Finset (Literal k)) (z : Fin k → Bool) :
    evalBool (termPoly T) z = (Term.eval T z).toReal := by
  rw [termPoly, evalBool_prod, Term.toReal_eval_eq_prod]
  exact Finset.prod_congr rfl fun l _ ↦ evalBool_literalPoly l z

private lemma totalDegree_termPoly_le {k : ℕ} (T : Finset (Literal k)) :
    (termPoly T).totalDegree ≤ T.card := by
  rw [termPoly]
  refine (MvPolynomial.totalDegree_finsetProd T _).trans ?_
  calc ∑ l ∈ T, (literalPoly l).totalDegree
      ≤ ∑ _l ∈ T, 1 := Finset.sum_le_sum fun l _ ↦ totalDegree_literalPoly_le l
    _ = T.card := by simp

/-- Every DNF formula $D$ of width at most $0$ computes a constant Boolean function (either
identically `false` when $D$ has no terms, or identically `true` when $D$ contains the empty term),
so its $\alpha$-approximate degree vanishes for every $\alpha \ge 0$. -/
theorem approxDegree_eval_le_of_hasWidthAtMost_zero {k : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {D : DNFFormula k} (hW : D.HasWidthAtMost 0) :
    approxDegree α (fun z ↦ (D.eval z).toReal) = 0 := by
  rcases D with ⟨terms⟩
  cases terms with
  | nil =>
    exact approxDegree_toReal_eq_zero_of_forall_eq_false hα fun _ ↦ rfl
  | cons T rest =>
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hW T List.mem_cons_self))
    exact approxDegree_toReal_eq_zero_of_forall_eq_true hα fun z ↦ by
      rw [DNFFormula.eval_eq_true_iff]
      exact ⟨∅, hT0 ▸ List.mem_cons_self, Term.eval_empty z⟩

/-- Every DNF formula $D$ with at most $1$ term ($D.\mathrm{size} \le 1$) and width at most $W_0$
is represented exactly on $\Omega_k$ by a real polynomial of total degree at most $W_0$, so its
$\alpha$-approximate degree is at most $W_0$ for every $\alpha \ge 0$. -/
theorem approxDegree_eval_le_of_size_le_one {k W₀ : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {D : DNFFormula k} (hS : D.size ≤ 1) (hW : D.HasWidthAtMost W₀) :
    approxDegree α (fun z ↦ (D.eval z).toReal) ≤ W₀ := by
  rcases D with ⟨terms⟩
  cases terms with
  | nil =>
    exact (approxDegree_eval_le_of_hasWidthAtMost_zero hα (by simp)).le.trans (Nat.zero_le W₀)
  | cons T rest =>
    have hrest : rest = [] := by
      simpa [DNFFormula.size_mk] using hS
    subst hrest
    have heval : ∀ z : Fin k → Bool,
        evalBool (termPoly T) z = ((⟨[T]⟩ : DNFFormula k).eval z).toReal := fun z ↦ by
      rw [evalBool_termPoly]
      congr 1
      simp [DNFFormula.eval_def]
    refine (approxDegree_le_of_approx (termPoly T) fun z ↦ ?_).trans ?_
    · rw [heval z, sub_self, abs_zero]
      exact hα
    · exact (totalDegree_termPoly_le T).trans (hW T List.mem_cons_self)

private lemma exists_nat_gt_rpow_of_pos {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ 1 ≤ k ∧ B < (k : ℝ) ^ ε := by
  let k : ℕ := max (max k₀ 1) (Nat.ceil (B ^ ε⁻¹) + 1)
  refine ⟨k, (le_max_left k₀ 1).trans (le_max_left _ _),
    (le_max_right k₀ 1).trans (le_max_left _ _), ?_⟩
  have hk_gt : B ^ ε⁻¹ < (k : ℝ) := by
    have h1 : Nat.ceil (B ^ ε⁻¹) < k := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hB _) hk_gt hε
  rwa [← Real.rpow_mul hB, inv_mul_cancel₀ hε.ne', Real.rpow_one] at hlt

/-- **Hypothesis sharpness ($\delta > 0$)**: `PaperLib.BooleanFunction.HasHardBoundedWidthDNF` fails
for every $\delta < 0$, because every Boolean function on $\Omega_k$ has $(1/3)$-approximate degree
at most $k$ while $a_0 k^{1 - \delta}$ grows superlinearly when $\delta < 0$. -/
theorem not_hasHardBoundedWidthDNF_of_neg {δ : ℝ} (hδ : δ < 0) :
    ¬ HasHardBoundedWidthDNF δ := by
  rintro ⟨_, _, a₀, k₀, -, -, ha₀, hfam⟩
  obtain ⟨k, hk₀, hk1, hpow_gt⟩ :=
    exists_nat_gt_rpow_of_pos (inv_pos.mpr ha₀).le (neg_pos.mpr hδ) k₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_lt : 1 < a₀ * (k : ℝ) ^ (-δ) := by
    have hmul := mul_lt_mul_of_pos_left hpow_gt ha₀
    rwa [mul_inv_cancel₀ ha₀.ne'] at hmul
  have hgt_k : (k : ℝ) < a₀ * (k : ℝ) ^ (1 - δ) := by
    have hexp : 1 - δ = 1 + (-δ) := by ring
    rw [hexp, Real.rpow_add hk_pos, Real.rpow_one, mul_left_comm]
    exact lt_mul_of_one_lt_right hk_pos h1_lt
  rcases hfam k hk₀ with ⟨f, -, hDeg, -, -, -⟩
  have hle_k : (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast approxDegree_fin_le (by norm_num) (fun z ↦ (f z).toReal)
  exact (hgt_k.trans_le hDeg).not_ge hle_k

/-- **Hypothesis sharpness ($\delta > 0$, exact-width form)**:
`PaperLib.BooleanFunction.HasHardExactWidthDNF` fails for every $\delta < 0$. -/
theorem not_hasHardExactWidthDNF_of_neg {δ : ℝ} (hδ : δ < 0) : ¬ HasHardExactWidthDNF δ :=
  fun h ↦ not_hasHardBoundedWidthDNF_of_neg hδ
    ((hasHardExactWidthDNF_iff_hasHardBoundedWidthDNF δ).mp h)

/-- **Hypothesis sharpness ($W_0 \ge 1$)**: for every $\delta \in \mathbb{R}$, no family of DNF
formulas of width at most $0$ can achieve positive $(1/3)$-approximate degree $a_0 k^{1 - \delta}$
with $a_0 > 0$ for arbitrarily large $k$. -/
theorem not_exists_hardWidthZeroDNF (δ : ℝ) :
    ¬ ∃ (C₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 0 < a₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
          a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
          D.Computes f ∧ D.HasWidthAtMost 0 ∧ D.size ≤ k ^ C₀ := by
  rintro ⟨C₀, a₀, k₀, ha₀, hfam⟩
  let k : ℕ := max k₀ 1
  rcases hfam k (le_max_left k₀ 1) with ⟨f, D, hDeg, hComp, hW0, -⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right k₀ 1)
  have hrpow_pos : 0 < a₀ * (k : ℝ) ^ (1 - δ) :=
    mul_pos ha₀ (Real.rpow_pos_of_pos hk_pos (1 - δ))
  have hfun : (fun z : Fin k → Bool ↦ (f z).toReal) = fun z ↦ (D.eval z).toReal := by
    ext z
    rw [hComp z]
  rw [hfun, approxDegree_eval_le_of_hasWidthAtMost_zero (by norm_num) hW0, Nat.cast_zero] at hDeg
  exact hrpow_pos.not_ge hDeg

/-- **Hypothesis sharpness (growing polynomial size)**: for every $\delta < 1$, no family of
constant-width DNF formulas with at most $1$ term ($D.\mathrm{size} \le 1$, e.g., $C_0 = 0$) can
achieve $(1/3)$-approximate degree $a_0 k^{1 - \delta}$ with $a_0 > 0$ for all $k \ge k_0$. -/
theorem not_exists_hardSizeOneDNF {δ : ℝ} (hδ : δ < 1) :
    ¬ ∃ (W₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 1 ≤ W₀ ∧ 0 < a₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
          a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
          D.Computes f ∧ D.HasWidthAtMost W₀ ∧ D.size ≤ 1 := by
  rintro ⟨W₀, a₀, k₀, -, ha₀, hfam⟩
  have hB : 0 ≤ (W₀ : ℝ) / a₀ := div_nonneg (Nat.cast_nonneg W₀) ha₀.le
  obtain ⟨k, hk₀, -, hpow_gt⟩ := exists_nat_gt_rpow_of_pos hB (sub_pos.mpr hδ) k₀
  rcases hfam k hk₀ with ⟨f, D, hDeg, hComp, hW, hS⟩
  have hfun : (fun z : Fin k → Bool ↦ (f z).toReal) = fun z ↦ (D.eval z).toReal := by
    ext z
    rw [hComp z]
  have hle_W : (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ≤ (W₀ : ℝ) := by
    rw [hfun]
    exact_mod_cast approxDegree_eval_le_of_size_le_one (by norm_num) hS hW
  have hgt_W : (W₀ : ℝ) < a₀ * (k : ℝ) ^ (1 - δ) := by
    have hmul := mul_lt_mul_of_pos_left hpow_gt ha₀
    rwa [mul_div_cancel₀ _ ha₀.ne'] at hmul
  exact (hgt_W.trans_le hDeg).not_ge hle_W

end StandardLeanAxiomsWitnessesAndSharpness

/-! ### 3. Canonical Megatheorem: Sherstov's Constant-Width DNF Lower Bound -/

section SherstovMegatheorem

/-- **Sherstov's Constant-Width DNF Approximate-Degree Lower Bound** (Sherstov 2025, *SIAM J.
Comput.* 54(3):702–774; prelim. *STOC 2022*, pp. 998–1011): for every real constant
$\delta \in (0, 1)$, there exist constants $W_0 \ge 1$, $C_0 \ge 1$, $a_0 > 0$, and
$k_0 \in \mathbb{N}$ such that for every integer $k \ge k_0$, there exist a Boolean function
$f : \{0, 1\}^k \to \{0, 1\}$ and a DNF formula $D$ of width at most $W_0$ and size at most
$k^{C_0}$ computing $f$ whose $(1/3)$-approximate polynomial degree satisfies
$\deg_{1/3}(f) \ge a_0 k^{1 - \delta}$.

Sherstov's proof constructs $f$ by recursively composing constant-width DNF gadgets with
dual-polynomial witnesses amplified via Chebyshev extremal polynomials, smooth dual block
composition, and Razborov–Sherstov orthogonalizing distributions to preserve bounded formula width
while driving the approximate-degree exponent arbitrarily close to $1$. -/
megatheorem sherstov_hard_bounded_width_dnf {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W₀ C₀ : ℕ) (a₀ : ℝ) (k₀ : ℕ), 1 ≤ W₀ ∧ 1 ≤ C₀ ∧ 0 < a₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
          a₀ * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
          D.Computes f ∧ D.HasWidthAtMost W₀ ∧ D.size ≤ k ^ C₀

/-- Predicate-form wrapper for `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf`: every
$\delta \in (0, 1)$ satisfies `PaperLib.BooleanFunction.HasHardBoundedWidthDNF`. -/
@[megatheorem_corollary]
theorem hasHardBoundedWidthDNF_of_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasHardBoundedWidthDNF δ :=
  sherstov_hard_bounded_width_dnf hδ0 hδ1

/-- **Hard Exact-Width DNF Corollary**: for every $\delta \in (0, 1)$, there exist constants
$W \ge 1$, $C \ge 1$, $a > 0$, and $k_0 \in \mathbb{N}$ such that for every $k \ge k_0$, some
Boolean function $f : \{0, 1\}^k \to \{0, 1\}$ with $\deg_{1/3}(f) \ge a k^{1 - \delta}$ is
computed by an exact-width-$W$ DNF formula of size $1 \le s \le k^C$ whose terms involve $W$
distinct variables and contain no contradictory literal pairs. -/
@[megatheorem_corollary]
theorem sherstov_hard_exact_width_dnf {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W C : ℕ) (a : ℝ) (k₀ : ℕ), 1 ≤ W ∧ 1 ≤ C ∧ 0 < a ∧
      ∀ k : ℕ, k₀ ≤ k →
        ∃ (f : (Fin k → Bool) → Bool) (D : DNFFormula k),
          a * (k : ℝ) ^ (1 - δ) ≤ (approxDegree (1 / 3) (fun z ↦ (f z).toReal) : ℝ) ∧
          D.Computes f ∧ 1 ≤ D.size ∧ D.size ≤ k ^ C ∧
          D.HasExactWidth W ∧ D.HasDistinctTermVars ∧ D.HasNoContradictoryTerm :=
  hasHardExactWidthDNF_of_hasHardBoundedWidthDNF (sherstov_hard_bounded_width_dnf hδ0 hδ1)

/-- Predicate-form wrapper for `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf`: every
$\delta \in (0, 1)$ satisfies `PaperLib.BooleanFunction.HasHardExactWidthDNF`. -/
@[megatheorem_corollary]
theorem hasHardExactWidthDNF_of_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasHardExactWidthDNF δ :=
  sherstov_hard_exact_width_dnf hδ0 hδ1

/-- Extension of `PaperLib.BooleanFunction.sherstov_hard_bounded_width_dnf` to every positive
parameter $\delta > 0$, combining Sherstov's theorem on $(0, 1)$ with the standard Lean axioms
Nisan–Szegedy witness on $[1/2, \infty)$. -/
@[megatheorem_corollary]
theorem sherstov_hard_bounded_width_dnf_of_pos {δ : ℝ} (hδ0 : 0 < δ) :
    HasHardBoundedWidthDNF δ := by
  by_cases hδ1 : δ < 1
  · exact sherstov_hard_bounded_width_dnf hδ0 hδ1
  · exact hasHardBoundedWidthDNF_of_ge_half (by linarith)

/-- Extension of `PaperLib.BooleanFunction.sherstov_hard_exact_width_dnf` to every positive
parameter $\delta > 0$. -/
@[megatheorem_corollary]
theorem sherstov_hard_exact_width_dnf_of_pos {δ : ℝ} (hδ0 : 0 < δ) :
    HasHardExactWidthDNF δ :=
  hasHardExactWidthDNF_of_hasHardBoundedWidthDNF (sherstov_hard_bounded_width_dnf_of_pos hδ0)

end SherstovMegatheorem

end PaperLib.BooleanFunction
