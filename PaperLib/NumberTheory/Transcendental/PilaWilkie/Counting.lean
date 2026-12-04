/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
public import PaperLib.NumberTheory.Transcendental.PilaWilkie.Basic

import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore

/-!
# Pila's Bounded-Degree Counting Theorem and Pila–Wilkie Corollaries

Establishes Jonathan Pila's 2009 bounded-degree point counting theorem on definable subsets of
$\mathbb{R}^n$ (`Fin n → ℝ`) in an arbitrary geometric o-minimal structure
`Real.OMinimalStructure` under standard Lean axioms, and derives its principal consequences:
extension to arbitrary degree bounds $k \in \mathbb{N}$ (including $k = 0$), the 2006 Pila–Wilkie
rational point counting theorem on `PaperLib.Real.rationalPoints`, direct unremoved point-set
bounds under `PaperLib.Real.algebraicPart X = ∅`, and globally subanalytic point counting in the
canonical restricted real-analytic o-minimal structure `Real.restrictedAnalyticOMinimalStructure`
($\mathbb{R}_{\mathrm{an}}$). Base cases (semialgebraic subsets of $\mathbb{R}^n$ and unary
o-minimal definable subsets of $\mathbb{R}^1$) and hypothesis-sharpness counterexamples live in
`PaperLib.NumberTheory.Transcendental.PilaWilkie.Basic`.

## Main results

- `PaperLib.Real.OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le`: Pila's
  bounded-degree point counting theorem ($k \ge 1$).
- `PaperLib.Real.OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le_nat`:
  extension to all $k \in \mathbb{N}$ via degree monotonicity and Northcott finiteness.
- `PaperLib.Real.OMinimalStructure.pila_wilkie_card_rationalPoints_transcendentalPart_le`,
  `PaperLib.Real.OMinimalStructure.pila_card_boundedDegreePoints_le_of_algebraicPart_eq_empty`,
  `PaperLib.Real.OMinimalStructure.pila_card_rationalPoints_le_of_algebraicPart_eq_empty`:
  Pila–Wilkie rational point counting theorem and specializations when $X^{\mathrm{alg}} =
  \emptyset$.
- `PaperLib.Real.pila_subanalytic_card_boundedDegreePoints_transcendentalPart_le`,
  `PaperLib.Real.pila_subanalytic_card_rationalPoints_transcendentalPart_le`,
  `PaperLib.Real.pila_subanalytic_card_boundedDegreePoints_le_of_algebraicPart_eq_empty`,
  `PaperLib.Real.pila_subanalytic_card_rationalPoints_le_of_algebraicPart_eq_empty`: globally
  subanalytic point counting bounds in `Real.restrictedAnalyticOMinimalStructure`
  ($\mathbb{R}_{\mathrm{an}}$).

## References

- J. Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15 (2009), no. 1,
  151–170.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Real

namespace PaperLib.Real

/-! ### Pila's Bounded-Degree Counting Theorem -/

/-- **Pila's Bounded-Degree Counting Theorem.** For any o-minimal structure `D` expanding the real
ordered field, any `D`-definable subset $X \subseteq \mathbb{R}^n$ (`Fin n → ℝ`), any integer degree
bound $k \ge 1$, and any $\varepsilon > 0$, there exists a constant $C > 0$ such that for all
$T \ge 1$, the number of points of coordinate degree at most $k$ and absolute multiplicative Weil
height at most $T$ in the transcendental part $X^{\mathrm{trans}} = X \setminus X^{\mathrm{alg}}$
satisfies $|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$.

Reference: Jonathan Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15
(2009), no. 1, 151–170. -/
theorem OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε :=
  OMinimalStructure.card_boundedDegreePoints_transcendentalPart_le D hX hk hε

/-! ### O-Minimal Rational and Empty-Algebraic-Part Corollaries -/

/-- Extension of Pila's bounded-degree counting theorem to all natural degree bounds $k \in
\mathbb{N}$ (including $k = 0$), deduced from $k' = \max(k, 1) \ge 1$ by degree monotonicity and
Northcott finiteness of `PaperLib.Real.boundedDegreePoints`. -/
theorem OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le_nat
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le
      D hX (le_max_right k 1) hε
  refine ⟨C, hC_pos, fun T hT ↦ (Nat.cast_le.mpr ?_).trans (hbound T hT)⟩
  exact Set.ncard_le_ncard
    (boundedDegreePoints_mono_degree (transcendentalPart X) (le_max_left k 1) T)
    (finite_boundedDegreePoints (transcendentalPart X) (max k 1) T)

/-- **Pila–Wilkie Rational Point Counting Theorem.** For any o-minimal structure `D` expanding the
real ordered field, any `D`-definable subset $X \subseteq \mathbb{R}^n$ (`Fin n → ℝ`), and any
$\varepsilon > 0$, there exists $C > 0$ such that $|X^{\mathrm{trans}}(\mathbb{Q}, T)| \le
C T^\varepsilon$ for all $T \ge 1$.

Reference: Jonathan Pila and Alex J. Wilkie, *The rational points of a definable set*, Duke Math. J.
133 (2006), no. 3, 591–616. -/
theorem OMinimalStructure.pila_wilkie_card_rationalPoints_transcendentalPart_le
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((rationalPoints (transcendentalPart X) T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [boundedDegreePoints_one_eq_rationalPoints] using
    OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le D hX le_rfl hε

/-- When a `D`-definable subset $X \subseteq \mathbb{R}^n$ has empty algebraic part
(`PaperLib.Real.algebraicPart X = ∅`), for every $k \ge 1$ and $\varepsilon > 0$ there exists
$C > 0$ such that $|X(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem OMinimalStructure.pila_card_boundedDegreePoints_le_of_algebraicPart_eq_empty
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (halg : algebraicPart X = ∅) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints X k T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [transcendentalPart_eq_self_iff.mpr halg] using
    OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le D hX hk hε

/-- When a `D`-definable subset $X \subseteq \mathbb{R}^n$ has empty algebraic part
(`PaperLib.Real.algebraicPart X = ∅`), for every $\varepsilon > 0$ there exists $C > 0$ such that
$|X(\mathbb{Q}, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem OMinimalStructure.pila_card_rationalPoints_le_of_algebraicPart_eq_empty
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (halg : algebraicPart X = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((rationalPoints X T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [transcendentalPart_eq_self_iff.mpr halg] using
    OMinimalStructure.pila_wilkie_card_rationalPoints_transcendentalPart_le D hX hε

/-! ### Globally Subanalytic Point Counting in `ℝ_an` -/

/-- **Globally subanalytic bounded-degree point counting in $\mathbb{R}_{\mathrm{an}}$.** For any
subset $X \subseteq \mathbb{R}^n$ definable in `Real.restrictedAnalyticOMinimalStructure`, any
integer $k \ge 1$, and any $\varepsilon > 0$, there exists $C > 0$ such that
$|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem pila_subanalytic_card_boundedDegreePoints_transcendentalPart_le
    {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : restrictedAnalyticOMinimalStructure.IsDefinable X)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints (transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε :=
  OMinimalStructure.pila_card_boundedDegreePoints_transcendentalPart_le
    restrictedAnalyticOMinimalStructure hX hk hε

/-- **Globally subanalytic rational point counting in $\mathbb{R}_{\mathrm{an}}$.** For any subset
$X \subseteq \mathbb{R}^n$ definable in `Real.restrictedAnalyticOMinimalStructure` and any
$\varepsilon > 0$, there exists $C > 0$ such that $|X^{\mathrm{trans}}(\mathbb{Q}, T)| \le
C T^\varepsilon$ for all $T \ge 1$. -/
theorem pila_subanalytic_card_rationalPoints_transcendentalPart_le
    {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : restrictedAnalyticOMinimalStructure.IsDefinable X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((rationalPoints (transcendentalPart X) T).ncard : ℝ) ≤ C * T ^ ε :=
  OMinimalStructure.pila_wilkie_card_rationalPoints_transcendentalPart_le
    restrictedAnalyticOMinimalStructure hX hε

/-- **Globally subanalytic bounded-degree point counting without algebraic components.** For any
subset $X \subseteq \mathbb{R}^n$ definable in `Real.restrictedAnalyticOMinimalStructure` with
`PaperLib.Real.algebraicPart X = ∅`, any $k \ge 1$, and any $\varepsilon > 0$, there exists $C > 0$
such that $|X(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem pila_subanalytic_card_boundedDegreePoints_le_of_algebraicPart_eq_empty
    {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : restrictedAnalyticOMinimalStructure.IsDefinable X)
    (halg : algebraicPart X = ∅) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((boundedDegreePoints X k T).ncard : ℝ) ≤ C * T ^ ε :=
  OMinimalStructure.pila_card_boundedDegreePoints_le_of_algebraicPart_eq_empty
    restrictedAnalyticOMinimalStructure hX halg hk hε

/-- **Globally subanalytic rational point counting without algebraic components.** For any subset
$X \subseteq \mathbb{R}^n$ definable in `Real.restrictedAnalyticOMinimalStructure` with
`PaperLib.Real.algebraicPart X = ∅` and any $\varepsilon > 0$, there exists $C > 0$ such that
$|X(\mathbb{Q}, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem pila_subanalytic_card_rationalPoints_le_of_algebraicPart_eq_empty
    {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : restrictedAnalyticOMinimalStructure.IsDefinable X)
    (halg : algebraicPart X = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((rationalPoints X T).ncard : ℝ) ≤ C * T ^ ε :=
  OMinimalStructure.pila_card_rationalPoints_le_of_algebraicPart_eq_empty
    restrictedAnalyticOMinimalStructure hX halg hε

end PaperLib.Real
