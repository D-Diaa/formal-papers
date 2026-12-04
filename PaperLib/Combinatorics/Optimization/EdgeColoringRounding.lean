module

public import PaperLib.Combinatorics.Optimization.FractionalEdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Spread-Splitting and Multi-Color Rounding Tail Bounds

This module develops uniform spread-splitting and multi-color randomized rounding tail bounds for
fractional edge colorings on general finite-incidence systems:

1. **Uniform spread-splitting**: product and flattened spread-splitting
   (`FractionalEdgeColoring.splitColorWeight`, `FractionalEdgeColoring.splitColorWeightFin`)
   refining $K$-color fractional edge colorings, matching palettes, edge covers, and
   $\varepsilon$-spread LPs by a factor $B \ge 1$ into $(K \cdot B)$-color palettes with spread
   $\varepsilon / B$.
2. **Multi-color rounding marginals and uncolored-tail bounds**: $(1 - s)$-approximate rounded
   marginals (`FractionalEdgeColoring.IsApproxRoundedMarginals`), single-round and $R$-round
   uncolored edge probabilities (`FractionalEdgeColoring.uncoloredEdgeProb`,
   `FractionalEdgeColoring.multiRoundUncoloredEdgeProb`), expected coverage bounds
   $1 - s \le \sum_c p_{e, c} \le 1$, exponential tail bounds $\exp(-(1 - s))$ and
   $\exp(-R(1 - s))$, and logarithmic-round polynomial failure bounds $(\max(n, 2))^{-\beta}$.

## Main declarations

- `FractionalEdgeColoring.splitColorWeight`,
  `FractionalEdgeColoring.splitColorWeightFin`,
  `FractionalEdgeColoring.isFractionalEdgeColoringLP_splitColorWeightFin`,
  `FractionalEdgeColoring.isSpreadFractionalEdgeColoringLP_splitColorWeightFin`,
  `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP.splitColorWeightFin`: uniform
  spread-splitting of $K$-color fractional and integral edge colorings by factor $B$.
- `FractionalEdgeColoring.IsApproxRoundedMarginals`,
  `FractionalEdgeColoring.uncoloredEdgeProb`,
  `FractionalEdgeColoring.multiRoundUncoloredEdgeProb`,
  `FractionalEdgeColoring.uncoloredEdgeProb_le_exp_neg_one_sub`,
  `FractionalEdgeColoring.multiRoundUncoloredEdgeProb_le_exp_neg_mul`,
  `FractionalEdgeColoring.multiRoundUncoloredEdgeProb_le_rpow_neg_of_log_le`: $(1 - s)$-approximate
  rounded marginals and single-round / multi-round exponential and polynomial uncolored-tail bounds.
-/

@[expose] public section

section UniformSpreadSplitting

namespace FractionalEdgeColoring

variable {E : Type*}

/-- Given a $K$-color weight assignment $x : E \to \mathrm{Fin}\,K \to \mathbb{R}$ and a
refinement factor $B \in \mathbb{N}$, the product spread-split weight on
$\mathrm{Fin}\,K \times \mathrm{Fin}\,B$ assigns weight $x_{e, c} / B$ to each sub-color
$(c, b) \in \mathrm{Fin}\,K \times \mathrm{Fin}\,B$. -/
noncomputable def splitColorWeight {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ)
    (e : E) (cb : Fin K × Fin B) : ℝ :=
  x e cb.1 / (B : ℝ)

/-- Pointwise evaluation of `FractionalEdgeColoring.splitColorWeight`. -/
@[simp, grind =]
lemma splitColorWeight_apply {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ)
    (e : E) (cb : Fin K × Fin B) :
    splitColorWeight B x e cb = x e cb.1 / (B : ℝ) := rfl

/-- Definitional equality for `FractionalEdgeColoring.splitColorWeight`. -/
lemma splitColorWeight_def {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ) :
    splitColorWeight B x = fun e cb ↦ x e cb.1 / (B : ℝ) := rfl

/-- If $x_{e, c} \ge 0$, then `FractionalEdgeColoring.splitColorWeight` is nonnegative for every
$B \in \mathbb{N}$. -/
theorem splitColorWeight_nonneg {K : ℕ} (B : ℕ) {x : E → Fin K → ℝ}
    (hx : ∀ e : E, ∀ c : Fin K, 0 ≤ x e c) (e : E) (cb : Fin K × Fin B) :
    0 ≤ splitColorWeight B x e cb :=
  div_nonneg (hx e cb.1) (Nat.cast_nonneg B)

/-- If every entry of $x$ is at most $\eta$, then every entry of
`FractionalEdgeColoring.splitColorWeight` is at most $\eta / B$. -/
theorem splitColorWeight_le_of_le {K B : ℕ} {x : E → Fin K → ℝ} {eta : ℝ}
    (heta : ∀ e : E, ∀ c : Fin K, x e c ≤ eta) (e : E) (cb : Fin K × Fin B) :
    splitColorWeight B x e cb ≤ eta / (B : ℝ) :=
  div_le_div_of_nonneg_right (heta e cb.1) (Nat.cast_nonneg B)

/-- Summing the product spread-split weights over all
$(c, b) \in \mathrm{Fin}\,K \times \mathrm{Fin}\,B$ recovers the original total edge weight
$\sum_{c \in \mathrm{Fin}\,K} x_{e, c}$ whenever $B \ge 1$. -/
theorem sum_splitColorWeight_eq {K B : ℕ} (hB : 1 ≤ B) (x : E → Fin K → ℝ) (e : E) :
    ∑ cb : Fin K × Fin B, splitColorWeight B x e cb = ∑ c : Fin K, x e c := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [splitColorWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt hB_pos)]

/-- Given a $K$-color weight assignment $x : E \to \mathrm{Fin}\,K \to \mathbb{R}$ and a
refinement factor $B \in \mathbb{N}$, the flattened spread-split weight on
$\mathrm{Fin}\,(K \cdot B)$ assigns weight $x_{e, c} / B$ via `finProdFinEquiv.symm` to each
sub-color $j \in \mathrm{Fin}\,(K \cdot B)$. -/
noncomputable def splitColorWeightFin {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ)
    (e : E) (j : Fin (K * B)) : ℝ :=
  splitColorWeight B x e (finProdFinEquiv.symm j)

/-- Pointwise evaluation of `FractionalEdgeColoring.splitColorWeightFin`. -/
@[simp, grind =]
lemma splitColorWeightFin_apply {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ)
    (e : E) (j : Fin (K * B)) :
    splitColorWeightFin B x e j = x e (finProdFinEquiv.symm j).1 / (B : ℝ) := rfl

/-- Definitional equality for `FractionalEdgeColoring.splitColorWeightFin`. -/
lemma splitColorWeightFin_def {K : ℕ} (B : ℕ) (x : E → Fin K → ℝ) :
    splitColorWeightFin B x = fun e j ↦ splitColorWeight B x e (finProdFinEquiv.symm j) := rfl

/-- Summing the flattened spread-split weights over all $j \in \mathrm{Fin}\,(K \cdot B)$ recovers
the original total edge weight $\sum_{c \in \mathrm{Fin}\,K} x_{e, c}$ whenever $B \ge 1$. -/
theorem sum_splitColorWeightFin_eq {K B : ℕ} (hB : 1 ≤ B) (x : E → Fin K → ℝ) (e : E) :
    ∑ j : Fin (K * B), splitColorWeightFin B x e j = ∑ c : Fin K, x e c := by
  have h_eq : ∑ j : Fin (K * B), splitColorWeightFin B x e j =
      ∑ cb : Fin K × Fin B, splitColorWeight B x e cb :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
  rw [h_eq, sum_splitColorWeight_eq hB]

/-- Summing the flattened spread-split weights over all edges $e \in \delta(v)$ incident to $v$
divides the parent color's vertex load by $B$. -/
theorem sum_inc_splitColorWeightFin_eq {V : Type*} (inc : V → Finset E) {K B : ℕ}
    (x : E → Fin K → ℝ) (j : Fin (K * B)) (v : V) :
    ∑ e ∈ inc v, splitColorWeightFin B x e j =
      (∑ e ∈ inc v, x e (finProdFinEquiv.symm j).1) / (B : ℝ) := by
  simp only [splitColorWeightFin_apply, div_eq_mul_inv, ← Finset.sum_mul]

/-- If $x$ is a fractional $K$-edge-coloring with respect to $\delta$ and $B \ge 1$, then
`FractionalEdgeColoring.splitColorWeightFin` yields a valid fractional
$(K \cdot B)$-edge-coloring with respect to $\delta$. -/
theorem isFractionalEdgeColoringLP_splitColorWeightFin {V : Type*} {inc : V → Finset E} {K B : ℕ}
    {x : E → Fin K → ℝ} (hx : IsFractionalEdgeColoringLP inc K x) (hB : 1 ≤ B) :
    IsFractionalEdgeColoringLP inc (K * B) (splitColorWeightFin B x) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨fun e j ↦ splitColorWeight_nonneg B hx.nonneg e (finProdFinEquiv.symm j),
    fun e ↦ ?_, fun j v ↦ ?_⟩
  · rw [sum_splitColorWeightFin_eq hB, hx.sum_colors_eq_one e]
  · rw [sum_inc_splitColorWeightFin_eq]
    have hload : ∑ e ∈ inc v, x e (finProdFinEquiv.symm j).1 ≤ 1 :=
      hx.sum_inc_le_one (finProdFinEquiv.symm j).1 v
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
    exact (div_le_div_of_nonneg_right hload (le_of_lt hB_pos)).trans
      (div_le_self zero_le_one hB1)

/-- If every entry of $x$ is at most $\eta$, then every entry of
`FractionalEdgeColoring.splitColorWeightFin` is at most $\eta / B$. -/
theorem splitColorWeightFin_le_of_le {K B : ℕ} {x : E → Fin K → ℝ} {eta : ℝ}
    (heta : ∀ e : E, ∀ c : Fin K, x e c ≤ eta) (e : E) (j : Fin (K * B)) :
    splitColorWeightFin B x e j ≤ eta / (B : ℝ) :=
  splitColorWeight_le_of_le heta e (finProdFinEquiv.symm j)

/-- For any fractional $K$-edge-coloring $x$ and refinement factor $B \in \mathbb{N}$, every entry
of `FractionalEdgeColoring.splitColorWeightFin` is at most $1 / B$. -/
theorem splitColorWeightFin_le_one_div {V : Type*} {inc : V → Finset E} {K B : ℕ}
    {x : E → Fin K → ℝ}
    (hx : IsFractionalEdgeColoringLP inc K x) (e : E) (j : Fin (K * B)) :
    splitColorWeightFin B x e j ≤ 1 / (B : ℝ) :=
  splitColorWeightFin_le_of_le hx.le_one e j

/-- Splitting any fractional $K$-edge-coloring $x$ by a refinement factor $B \ge 1$ yields a
$(1 / B)$-spread fractional $(K \cdot B)$-edge-coloring. -/
theorem isSpreadFractionalEdgeColoringLP_splitColorWeightFin {V : Type*} {inc : V → Finset E}
    {K B : ℕ}
    {x : E → Fin K → ℝ} (hx : IsFractionalEdgeColoringLP inc K x) (hB : 1 ≤ B) :
    IsSpreadFractionalEdgeColoringLP inc (K * B) (splitColorWeightFin B x) (1 / (B : ℝ)) :=
  ⟨isFractionalEdgeColoringLP_splitColorWeightFin hx hB,
    fun e j ↦ splitColorWeightFin_le_one_div hx e j⟩

/-- If $x$ is a fractional $K$-edge-coloring, $B \ge 1$, and $1 / B \le \varepsilon$, then
`FractionalEdgeColoring.splitColorWeightFin` yields an $\varepsilon$-spread fractional
$(K \cdot B)$-edge-coloring. -/
theorem isSpreadFractionalEdgeColoringLP_splitColorWeightFin_of_inv_le
    {V : Type*} {inc : V → Finset E} {K B : ℕ} {x : E → Fin K → ℝ} {eps : ℝ}
    (hx : IsFractionalEdgeColoringLP inc K x) (hB : 1 ≤ B) (heps : 1 / (B : ℝ) ≤ eps) :
    IsSpreadFractionalEdgeColoringLP inc (K * B) (splitColorWeightFin B x) eps :=
  (isSpreadFractionalEdgeColoringLP_splitColorWeightFin hx hB).mono heps

/-- Splitting the $\{0, 1\}$-indicator weights of any proper integral $K$-edge-coloring by a
refinement factor $B \ge 1$ yields a $(1 / B)$-spread fractional $(K \cdot B)$-edge-coloring. -/
theorem isSpreadFractionalEdgeColoringLP_split_indicatorColorWeight
    {V : Type*} {inc : V → Finset E} {K B : ℕ} {col : E → Fin K}
    (hcol : IsProperIntegralEdgeColoring inc col) (hB : 1 ≤ B) :
    IsSpreadFractionalEdgeColoringLP inc (K * B)
      (splitColorWeightFin B (indicatorColorWeight col)) (1 / (B : ℝ)) :=
  isSpreadFractionalEdgeColoringLP_splitColorWeightFin
    (isFractionalEdgeColoringLP_indicatorColorWeight_of_isProper hcol) hB

namespace IsSpreadFractionalEdgeColoringLP

/-- Splitting an $\varepsilon$-spread fractional $K$-edge-coloring by a refinement factor
$B \ge 1$ yields an $(\varepsilon / B)$-spread fractional $(K \cdot B)$-edge-coloring. -/
theorem splitColorWeightFin {V : Type*} {inc : V → Finset E}
    {K B : ℕ}
    {x : E → Fin K → ℝ} {eps : ℝ} (hx : IsSpreadFractionalEdgeColoringLP inc K x eps)
    (hB : 1 ≤ B) :
    IsSpreadFractionalEdgeColoringLP inc (K * B)
      (FractionalEdgeColoring.splitColorWeightFin B x) (eps / (B : ℝ)) :=
  ⟨isFractionalEdgeColoringLP_splitColorWeightFin hx.1 hB, splitColorWeightFin_le_of_le hx.2⟩

end IsSpreadFractionalEdgeColoringLP

namespace IsFractionalMatchingPalette

/-- Splitting a $K$-color fractional matching palette by any refinement factor $B \in \mathbb{N}$
yields a $(K \cdot B)$-color fractional matching palette. -/
theorem splitColorWeightFin {V : Type*} {inc : V → Finset E}
    {K : ℕ} (B : ℕ)
    {x : E → Fin K → ℝ} (hx : IsFractionalMatchingPalette inc K x) :
    IsFractionalMatchingPalette inc (K * B)
      (FractionalEdgeColoring.splitColorWeightFin B x) := by
  intro j
  have hB : 1 ≤ B := Nat.succ_le_of_lt (finProdFinEquiv.symm j).2.pos
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hxj := hx (finProdFinEquiv.symm j).1
  refine ⟨fun e ↦ splitColorWeight_nonneg B (fun e' c ↦ (hx c).nonneg e') e
      (finProdFinEquiv.symm j),
    fun e ↦ (splitColorWeightFin_le_of_le (fun e' c ↦ (hx c).le_one e') e j).trans
      (div_le_self zero_le_one hB1), fun v ↦ ?_⟩
  rw [sum_inc_splitColorWeightFin_eq]
  exact (div_le_div_of_nonneg_right (hxj.sum_inc_le_one v) (Nat.cast_nonneg B)).trans
    (div_le_self zero_le_one hB1)

end IsFractionalMatchingPalette

namespace IsFractionalEdgeCoverLP

/-- Splitting a fractional $K$-edge-cover by a refinement factor $B \ge 1$ yields a fractional
$(K \cdot B)$-edge-cover. -/
theorem splitColorWeightFin {V : Type*} {inc : V → Finset E} {K B : ℕ}
    {x : E → Fin K → ℝ} (hx : IsFractionalEdgeCoverLP inc K x) (hB : 1 ≤ B) :
    IsFractionalEdgeCoverLP inc (K * B) (FractionalEdgeColoring.splitColorWeightFin B x) := by
  refine ⟨hx.isFractionalMatchingPalette.splitColorWeightFin B, fun e ↦ ?_⟩
  rw [sum_splitColorWeightFin_eq hB]
  exact hx.one_le_sum_colors e

end IsFractionalEdgeCoverLP

end FractionalEdgeColoring

end UniformSpreadSplitting

section MultiColorRoundingTailBounds

namespace FractionalEdgeColoring

variable {E : Type*}

/-- Let $E$ be an edge type and $k \in \mathbb{N}$. Given fractional weights
$x : E \to \mathrm{Fin}\,k \to \mathbb{R}$, marginal inclusion probabilities
$p : E \to \mathrm{Fin}\,k \to \mathbb{R}$, and slack $s \in \mathbb{R}$, we say that $p$ forms
$(1 - s)$-approximate rounded marginals for $x$ if $0 \le p_{e, c} \le x_{e, c}$ and
$(1 - s) x_{e, c} \le p_{e, c}$ for all $e \in E$ and $c \in \mathrm{Fin}\,k$. -/
def IsApproxRoundedMarginals (k : ℕ) (x p : E → Fin k → ℝ) (s : ℝ) : Prop :=
  (∀ e : E, ∀ c : Fin k, 0 ≤ p e c) ∧ (∀ e : E, ∀ c : Fin k, p e c ≤ x e c) ∧
    ∀ e : E, ∀ c : Fin k, (1 - s) * x e c ≤ p e c

/-- Unfolding equivalence for `FractionalEdgeColoring.IsApproxRoundedMarginals`. -/
@[simp, grind =]
lemma isApproxRoundedMarginals_iff (k : ℕ) (x p : E → Fin k → ℝ) (s : ℝ) :
    IsApproxRoundedMarginals k x p s ↔
      (∀ e : E, ∀ c : Fin k, 0 ≤ p e c) ∧ (∀ e : E, ∀ c : Fin k, p e c ≤ x e c) ∧
        ∀ e : E, ∀ c : Fin k, (1 - s) * x e c ≤ p e c := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsApproxRoundedMarginals`. -/
lemma isApproxRoundedMarginals_def (k : ℕ) (x p : E → Fin k → ℝ) (s : ℝ) :
    IsApproxRoundedMarginals k x p s =
      ((∀ e : E, ∀ c : Fin k, 0 ≤ p e c) ∧ (∀ e : E, ∀ c : Fin k, p e c ≤ x e c) ∧
        ∀ e : E, ∀ c : Fin k, (1 - s) * x e c ≤ p e c) := rfl

namespace IsApproxRoundedMarginals

/-- Marginal inclusion probabilities in $(1 - s)$-approximate rounded marginals are nonnegative. -/
lemma nonneg {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hp : IsApproxRoundedMarginals k x p s) (e : E) (c : Fin k) : 0 ≤ p e c :=
  hp.1 e c

/-- Marginal inclusion probabilities in $(1 - s)$-approximate rounded marginals do not exceed the
underlying fractional weights. -/
lemma le_weight {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hp : IsApproxRoundedMarginals k x p s) (e : E) (c : Fin k) : p e c ≤ x e c :=
  hp.2.1 e c

/-- Each marginal inclusion probability in $(1 - s)$-approximate rounded marginals is at least
$(1 - s) x_{e, c}$. -/
lemma one_sub_mul_le {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hp : IsApproxRoundedMarginals k x p s) (e : E) (c : Fin k) :
    (1 - s) * x e c ≤ p e c :=
  hp.2.2 e c

/-- Any weight assignment admitting $(1 - s)$-approximate rounded marginals is entrywise
nonnegative. -/
lemma weight_nonneg {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hp : IsApproxRoundedMarginals k x p s) (e : E) (c : Fin k) : 0 ≤ x e c :=
  (hp.nonneg e c).trans (hp.le_weight e c)

/-- If $p$ forms $(1 - s)$-approximate rounded marginals for $x$ and edge $e \in E$ satisfies
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, then $x_{e, c} \le 1$ for every color
$c \in \mathrm{Fin}\,k$. -/
theorem weight_le_one_of_sum_eq_one {k : ℕ}
    {x p : E → Fin k → ℝ} {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) (c : Fin k) : x e c ≤ 1 := by
  rw [← hsum]
  exact Finset.single_le_sum (fun c' _ ↦ hp.weight_nonneg e c') (Finset.mem_univ c)

/-- If $p$ forms $(1 - s)$-approximate rounded marginals for $x$ and edge $e \in E$ satisfies
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, then $p_{e, c} \le 1$ for every color
$c \in \mathrm{Fin}\,k$. -/
theorem le_one_of_sum_eq_one {k : ℕ}
    {x p : E → Fin k → ℝ} {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) (c : Fin k) : p e c ≤ 1 :=
  (hp.le_weight e c).trans (hp.weight_le_one_of_sum_eq_one hsum c)

end IsApproxRoundedMarginals

/-- Any nonnegative weight assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ forms exact
($s = 0$) rounded marginals for itself. -/
theorem isApproxRoundedMarginals_self_zero {k : ℕ} {x : E → Fin k → ℝ}
    (hx : ∀ e : E, ∀ c : Fin k, 0 ≤ x e c) : IsApproxRoundedMarginals k x x 0 := by
  refine ⟨hx, fun _ _ ↦ le_rfl, fun e c ↦ ?_⟩
  rw [sub_zero, one_mul]

namespace IsFractionalEdgeColoringLP

/-- Any fractional $k$-edge-coloring $x$ forms exact ($s = 0$) rounded marginals for itself. -/
theorem isApproxRounded_self_zero {V : Type*} {inc : V → Finset E}
    {k : ℕ} {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) :
    IsApproxRoundedMarginals k x x 0 :=
  isApproxRoundedMarginals_self_zero hx.nonneg

end IsFractionalEdgeColoringLP

/-- Scaling a nonnegative weight assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ uniformly by
$1 - s$ with $s \in [0, 1]$ yields $(1 - s)$-approximate rounded marginals for $x$. -/
theorem isApproxRoundedMarginals_const_mul {k : ℕ} {x : E → Fin k → ℝ} {s : ℝ}
    (hx : ∀ e : E, ∀ c : Fin k, 0 ≤ x e c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsApproxRoundedMarginals k x (fun e c ↦ (1 - s) * x e c) s :=
  ⟨fun e c ↦ mul_nonneg (sub_nonneg.mpr hs1) (hx e c),
    fun e c ↦ mul_le_of_le_one_left (hx e c) (sub_le_self 1 hs0), fun _ _ ↦ le_rfl⟩

namespace IsFractionalEdgeColoringLP

/-- Scaling a fractional $k$-edge-coloring $x$ uniformly by $1 - s$ with $s \in [0, 1]$ yields
$(1 - s)$-approximate rounded marginals for $x$. -/
theorem isApproxRounded_const_mul {V : Type*} {inc : V → Finset E}
    {k : ℕ} {x : E → Fin k → ℝ} {s : ℝ} (hx : IsFractionalEdgeColoringLP inc k x)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsApproxRoundedMarginals k x (fun e c ↦ (1 - s) * x e c) s :=
  isApproxRoundedMarginals_const_mul hx.nonneg hs0 hs1

end IsFractionalEdgeColoringLP

namespace IsApproxRoundedMarginals

/-- Monotonicity of `FractionalEdgeColoring.IsApproxRoundedMarginals` in the slack parameter
$s$. -/
theorem mono_slack {k : ℕ} {x p : E → Fin k → ℝ} {s₁ s₂ : ℝ}
    (hp : IsApproxRoundedMarginals k x p s₁) (hs : s₁ ≤ s₂) :
    IsApproxRoundedMarginals k x p s₂ :=
  ⟨hp.nonneg, hp.le_weight, fun e c ↦
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hs 1) (hp.weight_nonneg e c)).trans
      (hp.one_sub_mul_le e c)⟩

end IsApproxRoundedMarginals

/-- If $p$ forms $(1 - s)$-approximate rounded marginals for $x$ and edge $e \in E$ satisfies
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, then the expected number of rounded matchings
containing $e$ is at least $1 - s$. -/
theorem one_sub_le_sum_of_isApproxRoundedMarginals {k : ℕ} {x p : E → Fin k → ℝ}
    {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) : 1 - s ≤ ∑ c : Fin k, p e c := by
  calc
    1 - s = (1 - s) * ∑ c : Fin k, x e c := by rw [hsum, mul_one]
    _ = ∑ c : Fin k, (1 - s) * x e c := Finset.mul_sum _ _ _
    _ ≤ ∑ c : Fin k, p e c := Finset.sum_le_sum fun c _ ↦ hp.one_sub_mul_le e c

namespace IsFractionalEdgeColoringLP

/-- For any fractional $k$-edge-coloring $x$ and $(1 - s)$-approximate rounded marginals $p$, the
expected number of rounded matchings containing any edge $e \in E$ is at least $1 - s$. -/
theorem one_sub_le_sum_marginals
    {V : Type*} {inc : V → Finset E} {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hx : IsFractionalEdgeColoringLP inc k x) (hp : IsApproxRoundedMarginals k x p s)
    (e : E) : 1 - s ≤ ∑ c : Fin k, p e c :=
  one_sub_le_sum_of_isApproxRoundedMarginals hp (hx.sum_colors_eq_one e)

end IsFractionalEdgeColoringLP

/-- If $p$ forms $(1 - s)$-approximate rounded marginals for $x$ and edge $e \in E$ satisfies
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, then the expected number of rounded matchings
containing $e$ is at most $1$. -/
theorem sum_le_one_of_isApproxRoundedMarginals {k : ℕ} {x p : E → Fin k → ℝ}
    {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) : ∑ c : Fin k, p e c ≤ 1 := by
  calc
    ∑ c : Fin k, p e c ≤ ∑ c : Fin k, x e c := Finset.sum_le_sum fun c _ ↦ hp.le_weight e c
    _ = 1 := hsum

namespace IsFractionalEdgeColoringLP

/-- For any fractional $k$-edge-coloring $x$ and $(1 - s)$-approximate rounded marginals $p$, the
expected number of rounded matchings containing any edge $e \in E$ is at most $1$. -/
theorem sum_marginals_le_one
    {V : Type*} {inc : V → Finset E} {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ}
    (hx : IsFractionalEdgeColoringLP inc k x) (hp : IsApproxRoundedMarginals k x p s)
    (e : E) : ∑ c : Fin k, p e c ≤ 1 :=
  sum_le_one_of_isApproxRoundedMarginals hp (hx.sum_colors_eq_one e)

end IsFractionalEdgeColoringLP

/-- Given marginal inclusion probabilities $p : E \to \mathrm{Fin}\,k \to \mathbb{R}$, the
single-round uncolored probability of edge $e \in E$ under independent rounding across the $k$
colors is $\prod_{c \in \mathrm{Fin}\,k} (1 - p_{e, c})$. -/
def uncoloredEdgeProb {k : ℕ} (p : E → Fin k → ℝ) (e : E) : ℝ :=
  ∏ c : Fin k, (1 - p e c)

/-- Pointwise evaluation of `FractionalEdgeColoring.uncoloredEdgeProb`. -/
@[simp, grind =]
lemma uncoloredEdgeProb_apply {k : ℕ} (p : E → Fin k → ℝ) (e : E) :
    uncoloredEdgeProb p e = ∏ c : Fin k, (1 - p e c) := rfl

/-- Definitional equality for `FractionalEdgeColoring.uncoloredEdgeProb`. -/
lemma uncoloredEdgeProb_def {k : ℕ} (p : E → Fin k → ℝ) :
    uncoloredEdgeProb p = fun e ↦ ∏ c : Fin k, (1 - p e c) := rfl

/-- On $k = 0$ colors, the single-round uncolored probability of any edge $e \in E$ is $1$. -/
theorem uncoloredEdgeProb_zero_colors (p : E → Fin 0 → ℝ) (e : E) : uncoloredEdgeProb p e = 1 := by
  simp only [uncoloredEdgeProb_apply, Finset.univ_eq_empty, Finset.prod_empty]

/-- If edge $e \in E$ has zero marginal inclusion probability $p_{e, c} = 0$ in every color
$c \in \mathrm{Fin}\,k$, then its single-round uncolored probability is $1$. -/
theorem uncoloredEdgeProb_eq_one_of_eq_zero {k : ℕ} {p : E → Fin k → ℝ} {e : E}
    (hp : ∀ c : Fin k, p e c = 0) : uncoloredEdgeProb p e = 1 := by
  rw [uncoloredEdgeProb_apply]
  exact Finset.prod_eq_one fun c _ ↦ by rw [hp c, sub_zero]

/-- Under zero marginal inclusion probabilities $p_{e, c} = 0$, the single-round uncolored
probability of edge $e \in E$ is $1$. -/
theorem uncoloredEdgeProb_zero_prob (k : ℕ) (e : E) :
    uncoloredEdgeProb (fun (_ : E) (_ : Fin k) ↦ (0 : ℝ)) e = 1 :=
  uncoloredEdgeProb_eq_one_of_eq_zero fun _ ↦ rfl

/-- If edge $e \in E$ is included with probability $p_{e, c} = 1$ in some color
$c \in \mathrm{Fin}\,k$, then its single-round uncolored probability vanishes. -/
theorem uncoloredEdgeProb_eq_zero_of_eq_one {k : ℕ} {p : E → Fin k → ℝ} {e : E} {c : Fin k}
    (hc : p e c = 1) : uncoloredEdgeProb p e = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hc, sub_self])

/-- Given marginal inclusion probabilities $p : E \to \mathrm{Fin}\,k \to \mathbb{R}$, the
$R$-round uncolored probability of edge $e \in E$ across $R \in \mathbb{N}$ independent rounding
rounds is $(\prod_{c \in \mathrm{Fin}\,k} (1 - p_{e, c}))^R$. -/
def multiRoundUncoloredEdgeProb {k : ℕ} (R : ℕ) (p : E → Fin k → ℝ) (e : E) : ℝ :=
  (uncoloredEdgeProb p e) ^ R

/-- Pointwise evaluation of `FractionalEdgeColoring.multiRoundUncoloredEdgeProb`. -/
@[simp, grind =]
lemma multiRoundUncoloredEdgeProb_apply {k : ℕ} (R : ℕ) (p : E → Fin k → ℝ) (e : E) :
    multiRoundUncoloredEdgeProb R p e = (uncoloredEdgeProb p e) ^ R := rfl

/-- Definitional equality for `FractionalEdgeColoring.multiRoundUncoloredEdgeProb`. -/
lemma multiRoundUncoloredEdgeProb_def {k : ℕ} (R : ℕ) (p : E → Fin k → ℝ) :
    multiRoundUncoloredEdgeProb R p = fun e ↦ (uncoloredEdgeProb p e) ^ R := rfl

/-- Across $0$ rounding rounds, the uncolored probability of any edge $e \in E$ is $1$. -/
theorem multiRoundUncoloredEdgeProb_zero {k : ℕ} (p : E → Fin k → ℝ) (e : E) :
    multiRoundUncoloredEdgeProb 0 p e = 1 :=
  pow_zero (uncoloredEdgeProb p e)

/-- Across $1$ rounding round, `FractionalEdgeColoring.multiRoundUncoloredEdgeProb` coincides with
the single-round uncolored probability `FractionalEdgeColoring.uncoloredEdgeProb`. -/
theorem multiRoundUncoloredEdgeProb_one {k : ℕ} (p : E → Fin k → ℝ) (e : E) :
    multiRoundUncoloredEdgeProb 1 p e = uncoloredEdgeProb p e :=
  pow_one (uncoloredEdgeProb p e)

/-- Across $R + 1$ independent rounding rounds, the uncolored probability multiplies the $R$-round
uncolored probability by `FractionalEdgeColoring.uncoloredEdgeProb`. -/
theorem multiRoundUncoloredEdgeProb_succ {k : ℕ} (R : ℕ) (p : E → Fin k → ℝ) (e : E) :
    multiRoundUncoloredEdgeProb (R + 1) p e =
      multiRoundUncoloredEdgeProb R p e * uncoloredEdgeProb p e :=
  pow_succ (uncoloredEdgeProb p e) R

/-- Across $R_1 + R_2$ independent rounding rounds, the uncolored probability factors as the
product of the $R_1$-round and $R_2$-round uncolored probabilities. -/
theorem multiRoundUncoloredEdgeProb_add {k : ℕ} (R₁ R₂ : ℕ) (p : E → Fin k → ℝ) (e : E) :
    multiRoundUncoloredEdgeProb (R₁ + R₂) p e =
      multiRoundUncoloredEdgeProb R₁ p e * multiRoundUncoloredEdgeProb R₂ p e :=
  pow_add (uncoloredEdgeProb p e) R₁ R₂

/-- If $p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then
`FractionalEdgeColoring.uncoloredEdgeProb` is nonnegative. -/
theorem uncoloredEdgeProb_nonneg {k : ℕ} {p : E → Fin k → ℝ} {e : E}
    (hp1 : ∀ c : Fin k, p e c ≤ 1) : 0 ≤ uncoloredEdgeProb p e :=
  Finset.prod_nonneg fun c _ ↦ sub_nonneg.mpr (hp1 c)

/-- If $p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then the single-round uncolored
probability satisfies
$\prod_{c \in \mathrm{Fin}\,k} (1 - p_{e, c}) \le \exp(-\sum_{c \in \mathrm{Fin}\,k} p_{e, c})$. -/
theorem uncoloredEdgeProb_le_exp_neg_sum {k : ℕ} {p : E → Fin k → ℝ} {e : E}
    (hp1 : ∀ c : Fin k, p e c ≤ 1) :
    uncoloredEdgeProb p e ≤ Real.exp (-∑ c : Fin k, p e c) := by
  have hfactor : ∀ c : Fin k, 1 - p e c ≤ Real.exp (-p e c) := fun c ↦ by
    linarith [Real.add_one_le_exp (-p e c)]
  calc
    uncoloredEdgeProb p e = ∏ c : Fin k, (1 - p e c) := rfl
    _ ≤ ∏ c : Fin k, Real.exp (-p e c) := by
      gcongr with c
      · intro c _
        exact sub_nonneg.mpr (hp1 c)
      · exact hfactor c
    _ = Real.exp (∑ c : Fin k, -p e c) := (Real.exp_sum Finset.univ (fun c ↦ -p e c)).symm
    _ = Real.exp (-∑ c : Fin k, p e c) := by rw [Finset.sum_neg_distrib]

/-- If $0 \le p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then
`FractionalEdgeColoring.uncoloredEdgeProb` is at most $1$. -/
theorem uncoloredEdgeProb_le_one {k : ℕ} {p : E → Fin k → ℝ} {e : E}
    (hp0 : ∀ c : Fin k, 0 ≤ p e c) (hp1 : ∀ c : Fin k, p e c ≤ 1) :
    uncoloredEdgeProb p e ≤ 1 :=
  (uncoloredEdgeProb_le_exp_neg_sum hp1).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun c _ ↦ hp0 c)))

/-- Under $(1 - s)$-approximate rounded marginals for $x$ with
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, the single-round uncolored probability of edge $e$ is
at most $\exp(-(1 - s))$. -/
theorem uncoloredEdgeProb_le_exp_neg_one_sub
    {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) :
    uncoloredEdgeProb p e ≤ Real.exp (-(1 - s)) :=
  (uncoloredEdgeProb_le_exp_neg_sum (hp.le_one_of_sum_eq_one hsum)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (one_sub_le_sum_of_isApproxRoundedMarginals hp hsum)))

namespace IsFractionalEdgeColoringLP

/-- For any fractional $k$-edge-coloring $x$ and $(1 - s)$-approximate rounded marginals $p$, the
single-round uncolored probability of every edge $e \in E$ is at most $\exp(-(1 - s))$. -/
theorem uncoloredEdgeProb_le_exp_neg_one_sub {V : Type*}
    {inc : V → Finset E}
    {k : ℕ} {x p : E → Fin k → ℝ} {s : ℝ} (hx : IsFractionalEdgeColoringLP inc k x)
    (hp : IsApproxRoundedMarginals k x p s) (e : E) :
    uncoloredEdgeProb p e ≤ Real.exp (-(1 - s)) :=
  FractionalEdgeColoring.uncoloredEdgeProb_le_exp_neg_one_sub hp (hx.sum_colors_eq_one e)

end IsFractionalEdgeColoringLP

/-- If $p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then the $R$-round uncolored
probability `FractionalEdgeColoring.multiRoundUncoloredEdgeProb` is nonnegative for every
$R \in \mathbb{N}$. -/
theorem multiRoundUncoloredEdgeProb_nonneg {k : ℕ} (R : ℕ) {p : E → Fin k → ℝ} {e : E}
    (hp1 : ∀ c : Fin k, p e c ≤ 1) : 0 ≤ multiRoundUncoloredEdgeProb R p e :=
  pow_nonneg (uncoloredEdgeProb_nonneg hp1) R

/-- If $0 \le p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then the $R$-round uncolored
probability `FractionalEdgeColoring.multiRoundUncoloredEdgeProb` is at most $1$ for every
$R \in \mathbb{N}$. -/
theorem multiRoundUncoloredEdgeProb_le_one {k : ℕ} (R : ℕ) {p : E → Fin k → ℝ} {e : E}
    (hp0 : ∀ c : Fin k, 0 ≤ p e c) (hp1 : ∀ c : Fin k, p e c ≤ 1) :
    multiRoundUncoloredEdgeProb R p e ≤ 1 :=
  pow_le_one₀ (uncoloredEdgeProb_nonneg hp1) (uncoloredEdgeProb_le_one hp0 hp1)

/-- If $0 \le p_{e, c} \le 1$ for every color $c \in \mathrm{Fin}\,k$, then
`FractionalEdgeColoring.multiRoundUncoloredEdgeProb` is antitone in the number of rounding rounds
$R$. -/
theorem multiRoundUncoloredEdgeProb_antitone_rounds {k : ℕ} {p : E → Fin k → ℝ} {e : E}
    (hp0 : ∀ c : Fin k, 0 ≤ p e c) (hp1 : ∀ c : Fin k, p e c ≤ 1) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    multiRoundUncoloredEdgeProb R₂ p e ≤ multiRoundUncoloredEdgeProb R₁ p e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [multiRoundUncoloredEdgeProb_add]
  exact mul_le_of_le_one_right (multiRoundUncoloredEdgeProb_nonneg R₁ hp1)
    (multiRoundUncoloredEdgeProb_le_one d hp0 hp1)

/-- Across $R \in \mathbb{N}$ independent rounding rounds under $(1 - s)$-approximate rounded
marginals for $x$ with $\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$, the $R$-round uncolored
probability of edge $e$ is at most $\exp(-R(1 - s))$. -/
theorem multiRoundUncoloredEdgeProb_le_exp_neg_mul {k : ℕ} (R : ℕ) {x p : E → Fin k → ℝ} {s : ℝ}
    (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c : Fin k, x e c = 1) :
    multiRoundUncoloredEdgeProb R p e ≤ Real.exp (-(R : ℝ) * (1 - s)) := by
  have h0 : 0 ≤ uncoloredEdgeProb p e := uncoloredEdgeProb_nonneg (hp.le_one_of_sum_eq_one hsum)
  have h1 : uncoloredEdgeProb p e ≤ Real.exp (-(1 - s)) :=
    uncoloredEdgeProb_le_exp_neg_one_sub hp hsum
  calc
    multiRoundUncoloredEdgeProb R p e = (uncoloredEdgeProb p e) ^ R := rfl
    _ ≤ (Real.exp (-(1 - s))) ^ R := pow_le_pow_left₀ h0 h1 R
    _ = Real.exp ((R : ℝ) * (-(1 - s))) := (Real.exp_nat_mul (-(1 - s)) R).symm
    _ = Real.exp (-(R : ℝ) * (1 - s)) := congr_arg Real.exp (by ring)

namespace IsFractionalEdgeColoringLP

/-- Across $R \in \mathbb{N}$ independent rounding rounds under $(1 - s)$-approximate rounded
marginals for a fractional $k$-edge-coloring $x$, the $R$-round uncolored probability of every
edge $e \in E$ is at most $\exp(-R(1 - s))$. -/
theorem multiRoundUncoloredEdgeProb_le_exp
    {V : Type*} {inc : V → Finset E} {k : ℕ} (R : ℕ) {x p : E → Fin k → ℝ} {s : ℝ}
    (hx : IsFractionalEdgeColoringLP inc k x) (hp : IsApproxRoundedMarginals k x p s)
    (e : E) : multiRoundUncoloredEdgeProb R p e ≤ Real.exp (-(R : ℝ) * (1 - s)) :=
  multiRoundUncoloredEdgeProb_le_exp_neg_mul R hp (hx.sum_colors_eq_one e)

end IsFractionalEdgeColoringLP

namespace IsSpreadFractionalEdgeColoringLP

/-- Across $R \in \mathbb{N}$ independent rounding rounds under $(1 - s)$-approximate rounded
marginals for an $\varepsilon$-spread fractional $k$-edge-coloring $x$, the $R$-round uncolored
probability of every edge $e \in E$ is at most $\exp(-R(1 - s))$. -/
theorem multiRoundUncoloredEdgeProb_le_exp
    {V : Type*} {inc : V → Finset E} {k : ℕ} (R : ℕ) {x p : E → Fin k → ℝ} {eps s : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps)
    (hp : IsApproxRoundedMarginals k x p s) (e : E) :
    multiRoundUncoloredEdgeProb R p e ≤ Real.exp (-(R : ℝ) * (1 - s)) :=
  hx.isFractionalEdgeColoringLP.multiRoundUncoloredEdgeProb_le_exp R hp e

end IsSpreadFractionalEdgeColoringLP

/-- Under $(1 - s)$-approximate rounded marginals for $x$ with
$\sum_{c' \in \mathrm{Fin}\,k} x_{e, c'} = 1$, if $\beta \cdot \ln(\max(n, 2)) \le R(1 - s)$, then
the $R$-round uncolored probability of edge $e$ is at most $(\max(n, 2))^{-\beta}$. -/
theorem multiRoundUncoloredEdgeProb_le_rpow_neg_of_log_le {k : ℕ} (R n : ℕ) {beta : ℝ}
    {x p : E → Fin k → ℝ} {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c' : Fin k, x e c' = 1)
    (hR : beta * Real.log (max (n : ℝ) 2) ≤ (R : ℝ) * (1 - s)) :
    multiRoundUncoloredEdgeProb R p e ≤ (max (n : ℝ) 2) ^ (-beta) := by
  have h1 := multiRoundUncoloredEdgeProb_le_exp_neg_mul R hp hsum
  have hmax_pos : (0 : ℝ) < max (n : ℝ) 2 :=
    (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
  rw [Real.rpow_def_of_pos hmax_pos]
  exact h1.trans (Real.exp_le_exp.mpr (by linarith))

namespace IsFractionalEdgeColoringLP

/-- For any fractional $k$-edge-coloring $x$ and $(1 - s)$-approximate rounded marginals $p$, if
$\beta \cdot \ln(\max(n, 2)) \le R(1 - s)$, then every edge $e \in E$ has $R$-round uncolored
probability at most $(\max(n, 2))^{-\beta}$. -/
theorem multiRoundUncoloredEdgeProb_le_rpow_neg
    {V : Type*} {inc : V → Finset E} {k : ℕ} (R n : ℕ) {beta : ℝ}
    {x p : E → Fin k → ℝ} {s : ℝ} (hx : IsFractionalEdgeColoringLP inc k x)
    (hp : IsApproxRoundedMarginals k x p s)
    (hR : beta * Real.log (max (n : ℝ) 2) ≤ (R : ℝ) * (1 - s)) (e : E) :
    multiRoundUncoloredEdgeProb R p e ≤ (max (n : ℝ) 2) ^ (-beta) :=
  multiRoundUncoloredEdgeProb_le_rpow_neg_of_log_le R n hp (hx.sum_colors_eq_one e) hR

end IsFractionalEdgeColoringLP

/-- Under $(1 - s)$-approximate rounded marginals for $x$ with
$\sum_{c' \in \mathrm{Fin}\,k} x_{e, c'} = 1$, if $\ln(\max(n, 2)) \le R(1 - s)$, then the
$R$-round uncolored probability of edge $e$ is at most $(\max(n, 2))^{-1}$. -/
theorem multiRoundUncoloredEdgeProb_le_inv_of_log_le {k : ℕ} (R n : ℕ)
    {x p : E → Fin k → ℝ} {s : ℝ} (hp : IsApproxRoundedMarginals k x p s) {e : E}
    (hsum : ∑ c' : Fin k, x e c' = 1) (hR : Real.log (max (n : ℝ) 2) ≤ (R : ℝ) * (1 - s)) :
    multiRoundUncoloredEdgeProb R p e ≤ (max (n : ℝ) 2)⁻¹ := by
  have h := multiRoundUncoloredEdgeProb_le_rpow_neg_of_log_le R n hp hsum (beta := 1) (by linarith)
  rwa [Real.rpow_neg_one] at h

namespace IsFractionalEdgeColoringLP

/-- For any fractional $k$-edge-coloring $x$ and $(1 - s)$-approximate rounded marginals $p$, if
$\ln(\max(n, 2)) \le R(1 - s)$, then every edge $e \in E$ has $R$-round uncolored probability at
most $(\max(n, 2))^{-1}$. -/
theorem multiRoundUncoloredEdgeProb_le_inv
    {V : Type*} {inc : V → Finset E} {k : ℕ} (R n : ℕ)
    {x p : E → Fin k → ℝ} {s : ℝ} (hx : IsFractionalEdgeColoringLP inc k x)
    (hp : IsApproxRoundedMarginals k x p s)
    (hR : Real.log (max (n : ℝ) 2) ≤ (R : ℝ) * (1 - s)) (e : E) :
    multiRoundUncoloredEdgeProb R p e ≤ (max (n : ℝ) 2)⁻¹ :=
  multiRoundUncoloredEdgeProb_le_inv_of_log_le R n hp (hx.sum_colors_eq_one e) hR

end IsFractionalEdgeColoringLP

/-- Non-vacuity of `FractionalEdgeColoring.IsApproxRoundedMarginals` coupled with a genuine
fractional $3$-edge-coloring on `FractionalEdgeColoring.triangleIncidence` and strict slack
$p \ne x$. -/
theorem exists_isApproxRoundedMarginals_triangle :
    ∃ x p : Fin 3 → Fin 3 → ℝ,
      IsFractionalEdgeColoringLP triangleIncidence 3 x ∧ p ≠ x ∧
        IsApproxRoundedMarginals 3 x p (1 / 4) := by
  have hx : IsFractionalEdgeColoringLP triangleIncidence 3 (fun _ _ ↦ 1 / (3 : ℝ)) :=
    isFractionalEdgeColoringLP_const_inv_of_card_le triangleIncidence (by decide) fun v ↦
      (card_triangleIncidence_le_two v).trans (by decide)
  refine ⟨fun _ _ ↦ 1 / (3 : ℝ), fun _ _ ↦ (1 - 1 / 4) * (1 / (3 : ℝ)), hx, ?_,
    hx.isApproxRounded_const_mul (by norm_num) (by norm_num)⟩
  intro heq
  have h00 : (1 - 1 / 4) * (1 / (3 : ℝ)) = 1 / (3 : ℝ) := congr_fun (congr_fun heq 0) 0
  norm_num at h00

/-- Non-tautology of `FractionalEdgeColoring.IsApproxRoundedMarginals` on
`FractionalEdgeColoring.triangleIncidence` with $k = 3$ colors. -/
theorem exists_not_isApproxRoundedMarginals_triangle :
    ∃ x p : Fin 3 → Fin 3 → ℝ,
      IsFractionalEdgeColoringLP triangleIncidence 3 x ∧
        ¬ IsApproxRoundedMarginals 3 x p (1 / 4) := by
  have hx : IsFractionalEdgeColoringLP triangleIncidence 3 (fun _ _ ↦ 1 / (3 : ℝ)) :=
    isFractionalEdgeColoringLP_const_inv_of_card_le triangleIncidence (by decide) fun v ↦
      (card_triangleIncidence_le_two v).trans (by decide)
  refine ⟨fun _ _ ↦ 1 / (3 : ℝ), fun _ _ ↦ -1, hx, fun h ↦ ?_⟩
  have h0 := h.nonneg 0 0
  norm_num at h0

end FractionalEdgeColoring

end MultiColorRoundingTailBounds
