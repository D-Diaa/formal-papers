module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Abstract and Algebraic Cross-Ratios

This module develops the theory of abstract cross-ratios and algebraic cross-ratios on arbitrary
topological spaces (following Bourdon, Labourie, and Duchesne--Simon).

For a topological space $Y$, let $Y^{(4)}$ denote the subspace of quadruples $(a, b, c, d) \in Y^4$
having at least three pairwise distinct entries. An *abstract cross-ratio* on $Y$ is a continuous
function $B : Y^{(4)} \to [0, \infty]$ satisfying pair-swap and simultaneous-reversal invariance,
the inversion rule $B(a, b, c, d) = B(c, b, a, d)^{-1}$, the multiplicative cocycle identity
$B(x, y, x', y') = B(x, y, x'', y') \cdot B(x'', y, x', y')$ away from indeterminate
$0 \cdot \infty$ products, and the zero/infinity fiber characterizations
$B(a, b, c, d) = 0 \iff a = b \lor c = d$ and $B(a, b, c, d) = \infty \iff a = d \lor c = b$.

We establish:
- Basic algebraic consequences: right inversion, unit values when $a = c$ or $b = d$, positivity
  and finiteness on non-degenerate quadruples, the cyclic triple identity
  $B(a, b, c, d) \cdot B(b, c, a, d) \cdot B(c, a, b, d) = 1$ in the presence of a fifth distinct
  point, positive real powers $B^t$ ($t > 0$), and pullbacks along continuous injections.
- Topology generation: `Metric.AbstractCrossRatio.GeneratesTopology`, proved automatically for
  every abstract cross-ratio on a compact space.
- Separating pairings: any continuous symmetric non-negative separating pairing
  $I : Y \times Y \to \mathbb{R}$ induces an abstract cross-ratio
  $B_I(a, b, c, d) = (I(a, b) I(c, d)) / (I(a, d) I(c, b))$, which generates the topology whenever
  $I$ generates the topology and satisfies a multiplicative triangle inequality; in particular,
  every metric space $(Y, d)$ carries a canonical topology-generating abstract cross-ratio
  `Metric.AbstractCrossRatio.ofMetricSpace`.
- Algebraic cross-ratios: given three distinct reference points $z_0, z_1, z_\infty \in Y$, the
  squared affine kernel on $Y \setminus \{z_\infty\}$ is
  $K(x, y) = \bigl(R(x, y, z_0, z_\infty) R(y, z_0, z_1, z_\infty)\bigr)^2$ off the diagonal and
  $z_0$. An abstract cross-ratio is *algebraic* if this kernel is continuous and conditionally
  negative definite for every choice of distinct reference points.
- Concrete witness: the standard metric cross-ratio on $\mathbb{R}$ is a topology-generating
  algebraic cross-ratio (`Metric.AlgebraicCrossRatio.ofReal`).

All results are proved under standard Lean axioms.

## Main declarations

- `Metric.IsThreeDistinctQuad`, `Metric.ThreeDistinctQuad`: quadruples with at least three pairwise
  distinct entries and their topological subspace $Y^{(4)}$.
- `Metric.AbstractCrossRatio`: structure of abstract cross-ratios on a topological space, with
  `FunLike`, `eval`, symmetries, cocycle, `rpow`, and `comap`.
- `Metric.AbstractCrossRatio.cyclic_mul_eq_one`: the cyclic triple identity
  $B(a, b, c, d) \cdot B(b, c, a, d) \cdot B(c, a, b, d) = 1$ whenever a fifth distinct point
  exists.
- `Metric.AbstractCrossRatio.GeneratesTopology`,
  `Metric.AbstractCrossRatio.generatesTopology_of_compactSpace`: topology generation and automatic
  generation on compact spaces.
- `Metric.AbstractCrossRatio.ofPairing`, `Metric.AbstractCrossRatio.ofMetricSpace`: construction
  from continuous separating pairings and metric spaces.
- `Metric.AbstractCrossRatio.affineDist`, `Metric.AbstractCrossRatio.affineKernel`,
  `Metric.AbstractCrossRatio.IsAlgebraic`, `Metric.AlgebraicCrossRatio`: affine kernel and
  algebraic cross-ratios.
- `Metric.AlgebraicCrossRatio.ofReal`: witness that the Euclidean metric cross-ratio on
  $\mathbb{R}$ is an algebraic cross-ratio generating the topology.

## Source correspondence

- `\label{acr-sec:three-distinct}`: `Metric.IsThreeDistinctQuad`, `Metric.ThreeDistinctQuad`
- `\label{acr-sec:abstract-cross-ratio}`: `Metric.AbstractCrossRatio`,
  `Metric.AbstractCrossRatio.invert_right`, `Metric.AbstractCrossRatio.eq_one_of_eq_first_third`,
  `Metric.AbstractCrossRatio.eq_one_of_eq_second_fourth`,
  `Metric.AbstractCrossRatio.cyclic_mul_eq_one`, `Metric.AbstractCrossRatio.rpow`,
  `Metric.AbstractCrossRatio.comap`
- `\label{acr-sec:generates-topology}`: `Metric.AbstractCrossRatio.GeneratesTopology`,
  `Metric.AbstractCrossRatio.generatesTopology_of_compactSpace`
- `\label{acr-sec:pairing}`: `Metric.AbstractCrossRatio.ofPairing`,
  `Metric.AbstractCrossRatio.generatesTopology_ofPairing`,
  `Metric.AbstractCrossRatio.ofMetricSpace`,
  `Metric.AbstractCrossRatio.generatesTopology_ofMetricSpace`
- `\label{acr-sec:algebraic}`: `Metric.AbstractCrossRatio.affineDist`,
  `Metric.AbstractCrossRatio.affineKernel`, `Metric.AbstractCrossRatio.IsAlgebraic`,
  `Metric.AlgebraicCrossRatio`, `Metric.AlgebraicCrossRatio.ofReal`
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Metric

/-! ### 1. Quadruples with at Least Three Distinct Entries -/

section ThreeDistinctQuad

/-- Predicate asserting that among four points $a, b, c, d \in Y$, at least three are pairwise
distinct. -/
def IsThreeDistinctQuad {Y : Type*} (a b c d : Y) : Prop :=
  (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
  (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∨
  (a ≠ c ∧ a ≠ d ∧ c ≠ d) ∨
  (b ≠ c ∧ b ≠ d ∧ c ≠ d)

/-- Equational unfolding of `Metric.IsThreeDistinctQuad`. -/
theorem isThreeDistinctQuad_def {Y : Type*} (a b c d : Y) :
    IsThreeDistinctQuad a b c d =
      ((a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
       (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∨
       (a ≠ c ∧ a ≠ d ∧ c ≠ d) ∨
       (b ≠ c ∧ b ≠ d ∧ c ≠ d)) := by
  rfl

/-- Logical characterization of `Metric.IsThreeDistinctQuad`. -/
@[simp, grind =]
theorem isThreeDistinctQuad_iff {Y : Type*} {a b c d : Y} :
    IsThreeDistinctQuad a b c d ↔
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
      (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∨
      (a ≠ c ∧ a ≠ d ∧ c ≠ d) ∨
      (b ≠ c ∧ b ≠ d ∧ c ≠ d) :=
  Iff.rfl

variable {Y : Type*} {a b c d : Y}

/-- Four pairwise distinct points satisfy `Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.of_pairwise_ne (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsThreeDistinctQuad a b c d :=
  Or.inl ⟨hab, hac, hbc⟩

/-- If the first three entries are pairwise distinct, the quadruple has at least three distinct
entries. -/
theorem IsThreeDistinctQuad.of_three_ne_left (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsThreeDistinctQuad a b c d :=
  Or.inl ⟨hab, hac, hbc⟩

/-- If the last three entries are pairwise distinct, the quadruple has at least three distinct
entries. -/
theorem IsThreeDistinctQuad.of_three_ne_right (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsThreeDistinctQuad a b c d :=
  Or.inr <| Or.inr <| Or.inr ⟨hbc, hbd, hcd⟩

/-- If $a, b, d$ are pairwise distinct, the quadruple $(a, b, c, d)$ has at least three distinct
entries. -/
theorem IsThreeDistinctQuad.of_ne_abd (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    IsThreeDistinctQuad a b c d :=
  Or.inr <| Or.inl ⟨hab, had, hbd⟩

/-- If $a, c, d$ are pairwise distinct, the quadruple $(a, b, c, d)$ has at least three distinct
entries. -/
theorem IsThreeDistinctQuad.of_ne_acd (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    IsThreeDistinctQuad a b c d :=
  Or.inr <| Or.inr <| Or.inl ⟨hac, had, hcd⟩

/-- Swapping the two pairs $(a, b)$ and $(c, d)$ preserves `Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.swap_pairs (h : IsThreeDistinctQuad a b c d) :
    IsThreeDistinctQuad c d a b := by
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, had, hbd⟩ | ⟨hac, had, hcd⟩ | ⟨hbc, hbd, hcd⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hac.symm, hbc.symm, hab⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨had.symm, hbd.symm, hab⟩
  · exact Or.inl ⟨hcd, hac.symm, had.symm⟩
  · exact Or.inr <| Or.inl ⟨hcd, hbc.symm, hbd.symm⟩

/-- Reversing both pairs $(a, b, c, d) \mapsto (b, a, d, c)$ preserves
`Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.reverse_both (h : IsThreeDistinctQuad a b c d) :
    IsThreeDistinctQuad b a d c := by
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, had, hbd⟩ | ⟨hac, had, hcd⟩ | ⟨hbc, hbd, hcd⟩
  · exact Or.inr <| Or.inl ⟨hab.symm, hbc, hac⟩
  · exact Or.inl ⟨hab.symm, hbd, had⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨had, hac, hcd.symm⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hbd, hbc, hcd.symm⟩

/-- Swapping the first and third entries $(a, b, c, d) \mapsto (c, b, a, d)$ preserves
`Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.swap_first_third (h : IsThreeDistinctQuad a b c d) :
    IsThreeDistinctQuad c b a d := by
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, had, hbd⟩ | ⟨hac, had, hcd⟩ | ⟨hbc, hbd, hcd⟩
  · exact Or.inl ⟨hbc.symm, hac.symm, hab.symm⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨hab.symm, hbd, had⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hac.symm, hcd, had⟩
  · exact Or.inr <| Or.inl ⟨hbc.symm, hcd, hbd⟩

/-- Swapping the second and fourth entries $(a, b, c, d) \mapsto (a, d, c, b)$ preserves
`Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.swap_second_fourth (h : IsThreeDistinctQuad a b c d) :
    IsThreeDistinctQuad a d c b := by
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, had, hbd⟩ | ⟨hac, had, hcd⟩ | ⟨hbc, hbd, hcd⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hac, hab, hbc.symm⟩
  · exact Or.inr <| Or.inl ⟨had, hab, hbd.symm⟩
  · exact Or.inl ⟨had, hac, hcd.symm⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨hcd.symm, hbd.symm, hbc.symm⟩

/-- An injective map preserves `Metric.IsThreeDistinctQuad`. -/
theorem IsThreeDistinctQuad.map {Z : Type*} {f : Y → Z} (hf : Function.Injective f)
    (h : IsThreeDistinctQuad a b c d) : IsThreeDistinctQuad (f a) (f b) (f c) (f d) := by
  rcases h with ⟨hab, hac, hbc⟩ | ⟨hab, had, hbd⟩ | ⟨hac, had, hcd⟩ | ⟨hbc, hbd, hcd⟩
  · exact Or.inl ⟨hf.ne hab, hf.ne hac, hf.ne hbc⟩
  · exact Or.inr <| Or.inl ⟨hf.ne hab, hf.ne had, hf.ne hbd⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hf.ne hac, hf.ne had, hf.ne hcd⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨hf.ne hbc, hf.ne hbd, hf.ne hcd⟩

/-- In a quadruple with at least three distinct entries, the vanishing condition
$a = b \lor c = d$ and the pole condition $a = d \lor c = b$ are mutually exclusive. -/
theorem IsThreeDistinctQuad.not_zero_and_top (h : IsThreeDistinctQuad a b c d) :
    ¬ ((a = b ∨ c = d) ∧ (a = d ∨ c = b)) := by
  rintro ⟨hab | hcd, had | hcb⟩ <;> subst_vars <;> simp at h

/-- The subspace $Y^{(4)} \subset Y^4$ of quadruples with at least three pairwise distinct
entries, endowed with the subspace topology from $Y \times Y \times Y \times Y$. -/
abbrev ThreeDistinctQuad (Y : Type*) : Type _ :=
  {q : Y × Y × Y × Y // IsThreeDistinctQuad q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Convenience constructor for `Metric.ThreeDistinctQuad`. -/
abbrev ThreeDistinctQuad.mk' {Y : Type*} {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    ThreeDistinctQuad Y :=
  ⟨(a, b, c, d), h⟩

/-- First coordinate of `ThreeDistinctQuad.mk'`. -/
@[simp]
theorem ThreeDistinctQuad.mk'_fst {Y : Type*} {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    (ThreeDistinctQuad.mk' h).1.1 = a :=
  rfl

/-- Second coordinate of `ThreeDistinctQuad.mk'`. -/
@[simp]
theorem ThreeDistinctQuad.mk'_snd_fst {Y : Type*} {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) :
    (ThreeDistinctQuad.mk' h).1.2.1 = b :=
  rfl

/-- Third coordinate of `ThreeDistinctQuad.mk'`. -/
@[simp]
theorem ThreeDistinctQuad.mk'_snd_snd_fst {Y : Type*} {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) :
    (ThreeDistinctQuad.mk' h).1.2.2.1 = c :=
  rfl

/-- Fourth coordinate of `ThreeDistinctQuad.mk'`. -/
@[simp]
theorem ThreeDistinctQuad.mk'_snd_snd_snd {Y : Type*} {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) :
    (ThreeDistinctQuad.mk' h).1.2.2.2 = d :=
  rfl

end ThreeDistinctQuad

/-! ### 2. Abstract Cross-Ratios -/

section AbstractCrossRatio

/-- An *abstract cross-ratio* on a topological space $Y$ is a continuous function
$B : Y^{(4)} \to [0, \infty]$ satisfying pair-swap and simultaneous-reversal invariance,
the inversion rule, the multiplicative cocycle identity away from $0 \cdot \infty$, and the
exact zero and infinity fiber characterizations. -/
structure AbstractCrossRatio (Y : Type*) [TopologicalSpace Y] where
  /-- Underlying function $Y^{(4)} \to [0, \infty]$. -/
  toFun : ThreeDistinctQuad Y → ℝ≥0∞
  /-- Continuity of $B : Y^{(4)} \to [0, \infty]$. -/
  continuous_toFun : Continuous toFun
  /-- Pair-swap invariance: $B(a, b, c, d) = B(c, d, a, b)$. -/
  swap_pairs' : ∀ (a b c d : Y) (h : IsThreeDistinctQuad a b c d),
    toFun ⟨(a, b, c, d), h⟩ = toFun ⟨(c, d, a, b), h.swap_pairs⟩
  /-- Simultaneous-reversal invariance: $B(a, b, c, d) = B(b, a, d, c)$. -/
  reverse_both' : ∀ (a b c d : Y) (h : IsThreeDistinctQuad a b c d),
    toFun ⟨(a, b, c, d), h⟩ = toFun ⟨(b, a, d, c), h.reverse_both⟩
  /-- Left inversion rule: $B(a, b, c, d) = B(c, b, a, d)^{-1}$. -/
  invert_left' : ∀ (a b c d : Y) (h : IsThreeDistinctQuad a b c d),
    toFun ⟨(a, b, c, d), h⟩ = (toFun ⟨(c, b, a, d), h.swap_first_third⟩)⁻¹
  /-- Multiplicative cocycle identity away from indeterminate $0 \cdot \infty$ products. -/
  cocycle' : ∀ (x y x' y' x'' : Y)
    (h1 : IsThreeDistinctQuad x y x' y')
    (h2 : IsThreeDistinctQuad x y x'' y')
    (h3 : IsThreeDistinctQuad x'' y x' y'),
    ¬ (toFun ⟨(x, y, x'', y'), h2⟩ = 0 ∧ toFun ⟨(x'', y, x', y'), h3⟩ = ⊤) →
    ¬ (toFun ⟨(x, y, x'', y'), h2⟩ = ⊤ ∧ toFun ⟨(x'', y, x', y'), h3⟩ = 0) →
    toFun ⟨(x, y, x', y'), h1⟩ =
      toFun ⟨(x, y, x'', y'), h2⟩ * toFun ⟨(x'', y, x', y'), h3⟩
  /-- Zero fiber characterization: $B(a, b, c, d) = 0 \iff a = b \lor c = d$. -/
  eq_zero_iff' : ∀ (a b c d : Y) (h : IsThreeDistinctQuad a b c d),
    toFun ⟨(a, b, c, d), h⟩ = 0 ↔ a = b ∨ c = d
  /-- Pole fiber characterization: $B(a, b, c, d) = \infty \iff a = d \lor c = b$. -/
  eq_top_iff' : ∀ (a b c d : Y) (h : IsThreeDistinctQuad a b c d),
    toFun ⟨(a, b, c, d), h⟩ = ⊤ ↔ a = d ∨ c = b

namespace AbstractCrossRatio

variable {Y : Type*} [TopologicalSpace Y]

instance instFunLike : FunLike (AbstractCrossRatio Y) (ThreeDistinctQuad Y) ℝ≥0∞ where
  coe := AbstractCrossRatio.toFun
  coe_injective B₁ B₂ h := by
    cases B₁
    cases B₂
    congr

/-- Coercion unfolding from `AbstractCrossRatio.toFun` to `FunLike` coercion. -/
@[simp, grind =]
theorem toFun_eq_coe (B : AbstractCrossRatio Y) : B.toFun = B :=
  rfl

/-- Evaluating a constructed `Metric.AbstractCrossRatio` returns its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : ThreeDistinctQuad Y → ℝ≥0∞) (hf hswap hrev hinv hcoc hzero htop)
    (q : ThreeDistinctQuad Y) :
    (⟨f, hf, hswap, hrev, hinv, hcoc, hzero, htop⟩ : AbstractCrossRatio Y) q = f q :=
  rfl

/-- Extensionality for abstract cross-ratios. -/
@[ext]
theorem ext {B₁ B₂ : AbstractCrossRatio Y} (h : ∀ q, B₁ q = B₂ q) : B₁ = B₂ :=
  DFunLike.ext B₁ B₂ h

/-- Continuity of an abstract cross-ratio as a map `ThreeDistinctQuad Y → ℝ≥0∞`. -/
theorem continuous (B : AbstractCrossRatio Y) : Continuous B :=
  B.continuous_toFun

/-- Evaluate an abstract cross-ratio on four explicit points with a proof that at least three
are distinct. -/
def eval (B : AbstractCrossRatio Y) (a b c d : Y) (h : IsThreeDistinctQuad a b c d) : ℝ≥0∞ :=
  B ⟨(a, b, c, d), h⟩

/-- Equational unfolding of `Metric.AbstractCrossRatio.eval`. -/
@[simp, grind =]
theorem eval_def (B : AbstractCrossRatio Y) (a b c d : Y) (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = B ⟨(a, b, c, d), h⟩ := by
  rfl

/-- Evaluation is independent of the proof of `Metric.IsThreeDistinctQuad`. -/
theorem eval_congr (B : AbstractCrossRatio Y) {a b c d a' b' c' d' : Y}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h : IsThreeDistinctQuad a b c d) (h' : IsThreeDistinctQuad a' b' c' d') :
    B.eval a b c d h = B.eval a' b' c' d' h' := by
  subst ha; subst hb; subst hc; subst hd; rfl

/-- Pair-swap invariance in terms of `eval`. -/
theorem swap_pairs (B : AbstractCrossRatio Y) {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = B.eval c d a b h.swap_pairs :=
  B.swap_pairs' a b c d h

/-- Simultaneous-reversal invariance in terms of `eval`. -/
theorem reverse_both (B : AbstractCrossRatio Y) {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = B.eval b a d c h.reverse_both :=
  B.reverse_both' a b c d h

/-- Left inversion rule in terms of `eval`. -/
theorem invert_left (B : AbstractCrossRatio Y) {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = (B.eval c b a d h.swap_first_third)⁻¹ :=
  B.invert_left' a b c d h

/-- Right inversion rule: $B(a, b, c, d) = B(a, d, c, b)^{-1}$. -/
theorem invert_right (B : AbstractCrossRatio Y) {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = (B.eval a d c b h.swap_second_fourth)⁻¹ := by
  calc
    B.eval a b c d h = B.eval b a d c h.reverse_both := B.reverse_both h
    _ = (B.eval d a b c h.reverse_both.swap_first_third)⁻¹ := B.invert_left _
    _ = (B.eval a d c b h.swap_second_fourth)⁻¹ := by
        rw [B.reverse_both h.reverse_both.swap_first_third]

/-- Multiplicative cocycle identity in terms of `eval`. -/
theorem cocycle (B : AbstractCrossRatio Y) {x y x' y' x'' : Y}
    (h1 : IsThreeDistinctQuad x y x' y')
    (h2 : IsThreeDistinctQuad x y x'' y')
    (h3 : IsThreeDistinctQuad x'' y x' y')
    (h0t : ¬ (B.eval x y x'' y' h2 = 0 ∧ B.eval x'' y x' y' h3 = ⊤))
    (ht0 : ¬ (B.eval x y x'' y' h2 = ⊤ ∧ B.eval x'' y x' y' h3 = 0)) :
    B.eval x y x' y' h1 = B.eval x y x'' y' h2 * B.eval x'' y x' y' h3 :=
  B.cocycle' x y x' y' x'' h1 h2 h3 h0t ht0

/-- Zero fiber characterization in terms of `eval`. -/
@[grind =]
theorem eval_eq_zero_iff (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = 0 ↔ a = b ∨ c = d :=
  B.eq_zero_iff' a b c d h

/-- Pole fiber characterization in terms of `eval`. -/
@[grind =]
theorem eval_eq_top_iff (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) :
    B.eval a b c d h = ⊤ ↔ a = d ∨ c = b :=
  B.eq_top_iff' a b c d h

/-- Non-vanishing of $B(a, b, c, d)$ when $a \neq b$ and $c \neq d$. -/
theorem ne_zero_of_ne (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) (hab : a ≠ b) (hcd : c ≠ d) :
    B.eval a b c d h ≠ 0 := by
  intro hz
  rcases (B.eval_eq_zero_iff h).mp hz with rfl | rfl
  · exact hab rfl
  · exact hcd rfl

/-- Finiteness of $B(a, b, c, d)$ when $a \neq d$ and $c \neq b$. -/
theorem ne_top_of_ne (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) (had : a ≠ d) (hcb : c ≠ b) :
    B.eval a b c d h ≠ ⊤ := by
  intro ht
  rcases (B.eval_eq_top_iff h).mp ht with rfl | rfl
  · exact had rfl
  · exact hcb rfl

/-- Strict positivity of $B(a, b, c, d)$ when $a \neq b$ and $c \neq d$. -/
theorem pos_of_ne (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) (hab : a ≠ b) (hcd : c ≠ d) :
    0 < B.eval a b c d h :=
  pos_iff_ne_zero.mpr (B.ne_zero_of_ne h hab hcd)

/-- Strict finiteness $B(a, b, c, d) < \infty$ when $a \neq d$ and $c \neq b$. -/
theorem lt_top_of_ne (B : AbstractCrossRatio Y) {a b c d : Y}
    (h : IsThreeDistinctQuad a b c d) (had : a ≠ d) (hcb : c ≠ b) :
    B.eval a b c d h < ⊤ :=
  lt_top_iff_ne_top.mpr (B.ne_top_of_ne h had hcb)

/-- Cocycle identity when the middle factor $B(x, y, x'', y')$ is finite and nonzero. -/
theorem cocycle_of_ne (B : AbstractCrossRatio Y) {x y x' y' x'' : Y}
    (h1 : IsThreeDistinctQuad x y x' y')
    (h2 : IsThreeDistinctQuad x y x'' y')
    (h3 : IsThreeDistinctQuad x'' y x' y')
    (hxy : x ≠ y) (hx''y' : x'' ≠ y') (hxy' : x ≠ y') (hx''y : x'' ≠ y) :
    B.eval x y x' y' h1 = B.eval x y x'' y' h2 * B.eval x'' y x' y' h3 :=
  B.cocycle h1 h2 h3
    (fun h ↦ B.ne_zero_of_ne h2 hxy hx''y' h.1)
    (fun h ↦ B.ne_top_of_ne h2 hxy' hx''y h.1)

private theorem eq_one_of_eq_inv {r : ℝ≥0∞} (h0 : r ≠ 0) (ht : r ≠ ⊤) (h : r = r⁻¹) :
    r = 1 := by
  have hmul : r * r = 1 := by
    calc
      r * r = r * r⁻¹ := by rw [← h]
      _ = 1 := ENNReal.mul_inv_cancel h0 ht
  have hsq : r.toReal ^ 2 = 1 := by
    have := congrArg ENNReal.toReal hmul
    simpa [sq, ENNReal.toReal_mul] using this
  have hnonneg : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have htr : r.toReal = 1 := by nlinarith
  calc
    r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal ht).symm
    _ = 1 := by rw [htr, ENNReal.ofReal_one]

/-- When the first and third entries coincide, $B(y, x, y, z) = 1$. -/
theorem eq_one_of_eq_first_third (B : AbstractCrossRatio Y) {x y z : Y}
    (h : IsThreeDistinctQuad y x y z) :
    B.eval y x y z h = 1 := by
  have hne : y ≠ x ∧ y ≠ z ∧ x ≠ z := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩
    · exact (h2 rfl).elim
    · exact ⟨h1, h2, h3⟩
    · exact (h1 rfl).elim
    · exact ⟨h1.symm, h3, h2⟩
  exact eq_one_of_eq_inv
    (B.ne_zero_of_ne h hne.1 hne.2.1)
    (B.ne_top_of_ne h hne.2.1 hne.1)
    (B.invert_left h)

/-- When the second and fourth entries coincide, $B(x, y, z, y) = 1$. -/
theorem eq_one_of_eq_second_fourth (B : AbstractCrossRatio Y) {x y z : Y}
    (h : IsThreeDistinctQuad x y z y) :
    B.eval x y z y h = 1 := by
  rw [B.reverse_both h]
  exact B.eq_one_of_eq_first_third h.reverse_both

/-! #### Cyclic triple identity from a fifth point -/

/-- In a topological space containing a fifth point $e$ distinct from four pairwise distinct
points $a, b, c, d$, every abstract cross-ratio satisfies the cyclic triple identity
$B(a, b, c, d) \cdot B(b, c, a, d) \cdot B(c, a, b, d) = 1$. -/
theorem cyclic_mul_eq_one (B : AbstractCrossRatio Y) {a b c d e : Y}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    B.eval a b c d (IsThreeDistinctQuad.of_pairwise_ne hab hac hbc) *
      B.eval b c a d (IsThreeDistinctQuad.of_pairwise_ne hbc hab.symm hac.symm) *
      B.eval c a b d (IsThreeDistinctQuad.of_pairwise_ne hac.symm hbc.symm hab) = 1 := by
  let f : ∀ (p q r s : Y), IsThreeDistinctQuad p q r s → ℝ :=
    fun p q r s h ↦ Real.log (B.eval p q r s h).toReal
  have hf_swap : ∀ p q r s (h : IsThreeDistinctQuad p q r s),
      f p q r s h = f r s p q h.swap_pairs := fun _ _ _ _ h ↦ by simp only [f, B.swap_pairs h]
  have hf_rev : ∀ p q r s (h : IsThreeDistinctQuad p q r s),
      f p q r s h = f q p s r h.reverse_both := fun _ _ _ _ h ↦ by simp only [f, B.reverse_both h]
  have hf_invL : ∀ p q r s (h : IsThreeDistinctQuad p q r s),
      f p q r s h = -f r q p s h.swap_first_third := fun _ _ _ _ h ↦ by
    simp only [f, B.invert_left h, ENNReal.toReal_inv, Real.log_inv]
  have hf_coc : ∀ p q r s t
      (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hpt : p ≠ t)
      (hqr : q ≠ r) (hqt : q ≠ t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t),
      f p q r s (.of_pairwise_ne hpq hpr hqr) =
        f p q t s (.of_pairwise_ne hpq hpt hqt) +
        f t q r s (.of_pairwise_ne hqt.symm hrt.symm hqr) := by
    intro p q r s t hpq hpr hps hpt hqr hqt hrs hrt hst
    have h1 := B.cocycle_of_ne (.of_pairwise_ne hpq hpr hqr) (.of_pairwise_ne hpq hpt hqt)
      (.of_pairwise_ne hqt.symm hrt.symm hqr) hpq hst.symm hps hqt.symm
    have h20 : (B.eval p q t s (.of_pairwise_ne hpq hpt hqt)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨B.ne_zero_of_ne _ hpq hst.symm, B.ne_top_of_ne _ hps hqt.symm⟩
    have h30 : (B.eval t q r s (.of_pairwise_ne hqt.symm hrt.symm hqr)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr
        ⟨B.ne_zero_of_ne _ hqt.symm hrs, B.ne_top_of_ne _ hst.symm hqr.symm⟩
    simp only [f, h1, ENNReal.toReal_mul, Real.log_mul h20 h30]
  have hf_irs : ∀ p q r s (h : IsThreeDistinctQuad p q r s),
      f p q r s h = -f q r s p h.swap_first_third.reverse_both := fun _ _ _ _ h ↦ by
    rw [hf_invL, hf_rev]
  have habcd : IsThreeDistinctQuad a b c d := .of_pairwise_ne hab hac hbc
  have habdc : IsThreeDistinctQuad a b d c := .of_pairwise_ne hab had hbd
  have hacbd : IsThreeDistinctQuad a c b d := .of_pairwise_ne hac hab hbc.symm
  have habce : IsThreeDistinctQuad a b c e := .of_pairwise_ne hab hac hbc
  have habec : IsThreeDistinctQuad a b e c := .of_pairwise_ne hab hae hbe
  have hacbe : IsThreeDistinctQuad a c b e := .of_pairwise_ne hac hab hbc.symm
  have habde : IsThreeDistinctQuad a b d e := .of_pairwise_ne hab had hbd
  have habed : IsThreeDistinctQuad a b e d := .of_pairwise_ne hab hae hbe
  have hadbe : IsThreeDistinctQuad a d b e := .of_pairwise_ne had hab hbd.symm
  have hacde : IsThreeDistinctQuad a c d e := .of_pairwise_ne hac had hcd
  have haced : IsThreeDistinctQuad a c e d := .of_pairwise_ne hac hae hce
  have hadce : IsThreeDistinctQuad a d c e := .of_pairwise_ne had hac hcd.symm
  have hbcde : IsThreeDistinctQuad b c d e := .of_pairwise_ne hbc hbd hcd
  have hbced : IsThreeDistinctQuad b c e d := .of_pairwise_ne hbc hbe hce
  have hbdce : IsThreeDistinctQuad b d c e := .of_pairwise_ne hbd hbc hcd.symm
  have e1 : f a b c d habcd = f a b e d habed + -f b c d e hbcde := by
    simpa [hf_irs e b c d] using hf_coc a b c d e hab hac had hae hbc hbe hcd hce hde
  have e2 : f a b c e habce = f a b d e habde + -f b c e d hbced := by
    simpa [hf_irs d b c e] using hf_coc a b c e d hab hac hae had hbc hbd hce hcd hde.symm
  have e3 : f a b d c habdc = f a b e c habec + -f b d c e hbdce := by
    simpa [hf_irs e b d c] using hf_coc a b d c e hab had hac hae hbd hbe hcd.symm hde hce
  have e4 : f a c b d hacbd = f a c e d haced + -f b c e d hbced := by
    simpa [hf_invL e c b d] using hf_coc a c b d e hac hab had hae hbc.symm hce hbd hbe hde
  have e5 : f a c b e hacbe = f a c d e hacde + -f b c d e hbcde := by
    simpa [hf_invL d c b e] using hf_coc a c b e d hac hab hae had hbc.symm hcd hbe hbd hde.symm
  have e6 : f a d b e hadbe = f a d c e hadce + -f b d c e hbdce := by
    simpa [hf_invL c d b e] using
      hf_coc a d b e c had hab hae hac hbd.symm hcd.symm hbe hbc hce.symm
  have e7 : f a b d c habdc = f a b d e habde + -f a c d e hacde := by
    simpa [hf_rev b a c d, hf_rev b a e d, hf_irs e a c d] using
      hf_coc b a c d e hab.symm hbc hbd hbe hac hae hcd hce hde
  have e8 : f a b e c habec = f a b e d habed + -f a c e d haced := by
    simpa [hf_rev b a c e, hf_rev b a d e, hf_irs d a c e] using
      hf_coc b a c e d hab.symm hbc hbe hbd hac had hce hcd hde.symm
  have e9 : f a b c d habcd = f a b c e habce + -f a d c e hadce := by
    simpa [hf_rev b a d c, hf_rev b a e c, hf_irs e a d c] using
      hf_coc b a d c e hab.symm hbd hbc hbe had hae hcd.symm hde hce
  have e10 : f a c b d hacbd = f a c b e hacbe + -f a d b e hadbe := by
    simpa [hf_rev c a d b, hf_rev c a e b, hf_irs e a d b] using
      hf_coc c a d b e hac.symm hcd hbc.symm hce had hae hbd.symm hde hbe
  have hlog_sum : f a b c d habcd + f b c a d (.of_pairwise_ne hbc hab.symm hac.symm) +
      f c a b d (.of_pairwise_ne hac.symm hbc.symm hab) = 0 := by
    have r1 : f b c a d (.of_pairwise_ne hbc hab.symm hac.symm) = -f a c b d hacbd := hf_invL ..
    have r2 : f c a b d (.of_pairwise_ne hac.symm hbc.symm hab) = -f a b d c habdc := by
      rw [hf_rev, hf_invL, hf_swap]
    rw [r1, r2]; linarith
  set P := B.eval a b c d habcd * B.eval b c a d (.of_pairwise_ne hbc hab.symm hac.symm) *
    B.eval c a b d (.of_pairwise_ne hac.symm hbc.symm hab)
  have h1t := B.ne_top_of_ne habcd had hbc.symm
  have h2t := B.ne_top_of_ne (.of_pairwise_ne hbc hab.symm hac.symm) hbd hac
  have h3t := B.ne_top_of_ne (.of_pairwise_ne hac.symm hbc.symm hab) hcd hab.symm
  have hr1 : 0 < (B.eval a b c d habcd).toReal :=
    ENNReal.toReal_pos (B.ne_zero_of_ne habcd hab hcd) h1t
  have hr2 : 0 < (B.eval b c a d (.of_pairwise_ne hbc hab.symm hac.symm)).toReal :=
    ENNReal.toReal_pos (B.ne_zero_of_ne _ hbc had) h2t
  have hr3 : 0 < (B.eval c a b d (.of_pairwise_ne hac.symm hbc.symm hab)).toReal :=
    ENNReal.toReal_pos (B.ne_zero_of_ne _ hac.symm hbd) h3t
  have hP_toReal : P.toReal = 1 := by
    have hlogP : Real.log P.toReal = 0 := by
      simp only [P, ENNReal.toReal_mul]
      rw [Real.log_mul (mul_pos hr1 hr2).ne' hr3.ne', Real.log_mul hr1.ne' hr2.ne']
      exact hlog_sum
    have hPpos : 0 < P.toReal := by simp only [P, ENNReal.toReal_mul]; positivity
    simpa [Real.exp_log hPpos] using congrArg Real.exp hlogP
  calc
    P = ENNReal.ofReal P.toReal :=
      (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top h1t h2t) h3t)).symm
    _ = 1 := by rw [hP_toReal, ENNReal.ofReal_one]

/-! #### Positive powers and pullbacks -/

/-- Raising an abstract cross-ratio to a positive real power $t > 0$ yields another abstract
cross-ratio. -/
noncomputable def rpow (B : AbstractCrossRatio Y) (t : ℝ) (ht : 0 < t) :
    AbstractCrossRatio Y where
  toFun q := (B q) ^ t
  continuous_toFun := ENNReal.continuous_rpow_const.comp B.continuous
  swap_pairs' a b c d h := by
    change (B.eval a b c d h) ^ t = (B.eval c d a b h.swap_pairs) ^ t
    rw [B.swap_pairs h]
  reverse_both' a b c d h := by
    change (B.eval a b c d h) ^ t = (B.eval b a d c h.reverse_both) ^ t
    rw [B.reverse_both h]
  invert_left' a b c d h := by
    change (B.eval a b c d h) ^ t = ((B.eval c b a d h.swap_first_third) ^ t)⁻¹
    rw [B.invert_left h, ENNReal.inv_rpow]
  cocycle' x y x' y' x'' h1 h2 h3 h0t ht0 := by
    have h0t' : ¬ (B.eval x y x'' y' h2 = 0 ∧ B.eval x'' y x' y' h3 = ⊤) := by
      rintro ⟨h0, ht'⟩
      rw [eval_def] at h0 ht'
      exact h0t ⟨by rw [h0, ENNReal.zero_rpow_of_pos ht],
        by rw [ht', ENNReal.top_rpow_of_pos ht]⟩
    have ht0' : ¬ (B.eval x y x'' y' h2 = ⊤ ∧ B.eval x'' y x' y' h3 = 0) := by
      rintro ⟨ht', h0⟩
      rw [eval_def] at h0 ht'
      exact ht0 ⟨by rw [ht', ENNReal.top_rpow_of_pos ht],
        by rw [h0, ENNReal.zero_rpow_of_pos ht]⟩
    change (B.eval x y x' y' h1) ^ t =
      (B.eval x y x'' y' h2) ^ t * (B.eval x'' y x' y' h3) ^ t
    rw [B.cocycle h1 h2 h3 h0t' ht0', ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  eq_zero_iff' a b c d h := by
    change (B.eval a b c d h) ^ t = 0 ↔ a = b ∨ c = d
    rw [ENNReal.rpow_eq_zero_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
      · exact (B.eval_eq_zero_iff h).mp h0
      · exact (not_lt.mpr ht.le hneg).elim
    · intro h'
      exact Or.inl ⟨(B.eval_eq_zero_iff h).mpr h', ht⟩
  eq_top_iff' a b c d h := by
    change (B.eval a b c d h) ^ t = ⊤ ↔ a = d ∨ c = b
    rw [ENNReal.rpow_eq_top_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨ht', _⟩)
      · exact (not_lt.mpr ht.le hneg).elim
      · exact (B.eval_eq_top_iff h).mp ht'
    · intro h'
      exact Or.inr ⟨(B.eval_eq_top_iff h).mpr h', ht⟩

/-- Pointwise evaluation of `Metric.AbstractCrossRatio.rpow`. -/
@[simp, grind =]
theorem rpow_apply (B : AbstractCrossRatio Y) {t : ℝ} (ht : 0 < t) (q : ThreeDistinctQuad Y) :
    B.rpow t ht q = (B q) ^ t := by
  rfl

/-- Evaluation of `Metric.AbstractCrossRatio.rpow` on explicit points. -/
@[grind =]
theorem eval_rpow (B : AbstractCrossRatio Y) {t : ℝ} (ht : 0 < t)
    {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    (B.rpow t ht).eval a b c d h = (B.eval a b c d h) ^ t := by
  rfl

/-- Pullback of an abstract cross-ratio along a continuous injection $f : Z \to Y$. -/
def comap {Z : Type*} [TopologicalSpace Z] (B : AbstractCrossRatio Y) (f : Z → Y)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) : AbstractCrossRatio Z where
  toFun q := B ⟨(f q.1.1, f q.1.2.1, f q.1.2.2.1, f q.1.2.2.2), q.2.map hf_inj⟩
  continuous_toFun := by
    refine B.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (hf_cont.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((hf_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        ((hf_cont.comp (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
          (hf_cont.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))))
  swap_pairs' a b c d h := B.swap_pairs (h.map hf_inj)
  reverse_both' a b c d h := B.reverse_both (h.map hf_inj)
  invert_left' a b c d h := B.invert_left (h.map hf_inj)
  cocycle' x y x' y' x'' h1 h2 h3 h0t ht0 :=
    B.cocycle (h1.map hf_inj) (h2.map hf_inj) (h3.map hf_inj) h0t ht0
  eq_zero_iff' a b c d h := by
    change B.eval (f a) (f b) (f c) (f d) (h.map hf_inj) = 0 ↔ a = b ∨ c = d
    rw [B.eval_eq_zero_iff, hf_inj.eq_iff, hf_inj.eq_iff]
  eq_top_iff' a b c d h := by
    change B.eval (f a) (f b) (f c) (f d) (h.map hf_inj) = ⊤ ↔ a = d ∨ c = b
    rw [B.eval_eq_top_iff, hf_inj.eq_iff, hf_inj.eq_iff]

/-- Pointwise evaluation of `Metric.AbstractCrossRatio.comap`. -/
@[simp, grind =]
theorem comap_apply {Z : Type*} [TopologicalSpace Z] (B : AbstractCrossRatio Y)
    {f : Z → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (q : ThreeDistinctQuad Z) :
    B.comap f hf_cont hf_inj q =
      B ⟨(f q.1.1, f q.1.2.1, f q.1.2.2.1, f q.1.2.2.2), q.2.map hf_inj⟩ := by
  rfl

/-- Evaluation of `Metric.AbstractCrossRatio.comap` on explicit points. -/
@[grind =]
theorem eval_comap {Z : Type*} [TopologicalSpace Z] (B : AbstractCrossRatio Y)
    {f : Z → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    {a b c d : Z} (h : IsThreeDistinctQuad a b c d) :
    (B.comap f hf_cont hf_inj).eval a b c d h =
      B.eval (f a) (f b) (f c) (f d) (h.map hf_inj) := by
  rfl

/-! ### 3. Generating the Topology -/

/-- An abstract cross-ratio $B$ on $Y$ *generates the topology* if for every triple of pairwise
distinct points $x, y, z \in Y$, every neighborhood $U \in \mathcal{N}(x)$ contains a sublevel set
$\{w \in Y : B(w, x, y, z) < \varepsilon\}$ for some $\varepsilon > 0$. -/
def GeneratesTopology (B : AbstractCrossRatio Y) : Prop :=
  ∀ (x y z : Y) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
    ∀ U ∈ 𝓝 x, ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ w : Y, B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) < ε → w ∈ U

/-- Equational unfolding of `Metric.AbstractCrossRatio.GeneratesTopology`. -/
theorem generatesTopology_def (B : AbstractCrossRatio Y) :
    B.GeneratesTopology =
      (∀ (x y z : Y) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        ∀ U ∈ 𝓝 x, ∃ ε : ℝ≥0∞, 0 < ε ∧
          ∀ w : Y,
            B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) < ε → w ∈ U) := by
  rfl

/-- Logical characterization of `Metric.AbstractCrossRatio.GeneratesTopology`. -/
@[simp, grind =]
theorem generatesTopology_iff (B : AbstractCrossRatio Y) :
    B.GeneratesTopology ↔
      ∀ (x y z : Y) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        ∀ U ∈ 𝓝 x, ∃ ε : ℝ≥0∞, 0 < ε ∧
          ∀ w : Y,
            B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) < ε → w ∈ U :=
  Iff.rfl

/-- On any compact topological space $Y$, every abstract cross-ratio generates the topology. -/
theorem generatesTopology_of_compactSpace [CompactSpace Y] (B : AbstractCrossRatio Y) :
    B.GeneratesTopology := by
  intro x y z hxy hxz hyz U hU
  by_contra h
  push Not at h
  have hφ_cont : Continuous (fun w : Y ↦
      B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz)) := by
    refine B.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const))
  let F : ℕ → Set Y := fun n ↦
    {w : Y | B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) ≤
      (1 : ℝ≥0∞) / (n + 1 : ℕ)} ∩ (interior U)ᶜ
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_le hφ_cont continuous_const).inter isOpen_interior.isClosed_compl
  have hF_anti : ∀ i : ℕ, F (i + 1) ⊆ F i := by
    intro i w ⟨hw1, hw2⟩
    refine ⟨?_, hw2⟩
    change B.eval w x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) ≤
      (1 : ℝ≥0∞) / (i + 1 : ℕ)
    refine le_trans hw1 ?_
    gcongr
    exact Nat.le_succ _
  have hF_nonempty : ∀ n, (F n).Nonempty := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1 : ℕ) :=
      ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)
    rcases h ((1 : ℝ≥0∞) / (n + 1 : ℕ)) hpos with ⟨w, hwlt, hwnotU⟩
    exact ⟨w, hwlt.le, fun hwint ↦ hwnotU (interior_subset hwint)⟩
  obtain ⟨x', hx'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_nonempty (hF_closed 0).isCompact hF_closed
  have hx'_not : x' ∉ interior U := (Set.mem_iInter.mp hx' 0).2
  have hx'_zero : B.eval x' x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) = 0 := by
    refine le_antisymm ?_ bot_le
    have hle : ∀ n : ℕ,
        B.eval x' x y z (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) ≤
          (1 : ℝ≥0∞) / (n + 1 : ℕ) := fun n ↦ (Set.mem_iInter.mp hx' n).1
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0∞) / (n + 1 : ℕ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [one_div] using h1
    exact ge_of_tendsto' htend hle
  have hx'_eq : x' = x := by
    rcases (B.eval_eq_zero_iff _).mp hx'_zero with rfl | hyz'
    · rfl
    · exact (hyz hyz').elim
  exact hx'_not (hx'_eq ▸ mem_interior_iff_mem_nhds.mpr hU)

/-! ### 4. Abstract Cross-Ratios from Separating Pairings and Metrics -/

omit [TopologicalSpace Y] in
private theorem ofPairing_ofReal_eq_zero {I : Y → Y → ℝ}
    (hI_nonneg : ∀ x y, 0 ≤ I x y) (hI_sep : ∀ x y, I x y = 0 ↔ x = y) (u v : Y) :
    ENNReal.ofReal (I u v) = 0 ↔ u = v := by
  rw [ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ (hI_sep u v).mp (le_antisymm h (hI_nonneg u v)),
    fun h ↦ ((hI_sep u v).mpr h).le⟩

omit [TopologicalSpace Y] in
private theorem ofPairing_not_both_zero {I : Y → Y → ℝ}
    (hI_nonneg : ∀ x y, 0 ≤ I x y) (hI_sep : ∀ x y, I x y = 0 ↔ x = y)
    {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    ENNReal.ofReal (I a b) * ENNReal.ofReal (I c d) ≠ 0 ∨
    ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  have h0 := ofPairing_ofReal_eq_zero hI_nonneg hI_sep
  exact h.not_zero_and_top ⟨by simpa [mul_eq_zero, h0] using hboth.1,
    by simpa [mul_eq_zero, h0] using hboth.2⟩

omit [TopologicalSpace Y] in
private theorem ofPairing_eq_zero_iff {I : Y → Y → ℝ}
    (hI_nonneg : ∀ x y, 0 ≤ I x y) (hI_sep : ∀ x y, I x y = 0 ↔ x = y) (a b c d : Y) :
    (ENNReal.ofReal (I a b) * ENNReal.ofReal (I c d)) /
      (ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b)) = 0 ↔ a = b ∨ c = d := by
  have hdt : ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.div_eq_zero_iff]
  simp only [hdt, or_false, mul_eq_zero, ofPairing_ofReal_eq_zero hI_nonneg hI_sep]

omit [TopologicalSpace Y] in
private theorem ofPairing_eq_top_iff {I : Y → Y → ℝ}
    (hI_nonneg : ∀ x y, 0 ≤ I x y) (hI_sep : ∀ x y, I x y = 0 ↔ x = y)
    {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    (ENNReal.ofReal (I a b) * ENNReal.ofReal (I c d)) /
      (ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b)) = ⊤ ↔ a = d ∨ c = b := by
  have hnt : ENNReal.ofReal (I a b) * ENNReal.ofReal (I c d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hdt : ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.div_eq_top]
  simp only [hnt, false_and, or_false, hdt, ne_eq, mul_eq_zero,
    ofPairing_ofReal_eq_zero hI_nonneg hI_sep]
  exact ⟨fun hc ↦ hc.2, fun h' ↦ ⟨fun hz ↦ h.not_zero_and_top ⟨hz, h'⟩, h'⟩⟩

private theorem continuous_ofPairing_aux {I : Y → Y → ℝ}
    (hI_cont : Continuous (Function.uncurry I))
    (hI_nonneg : ∀ x y, 0 ≤ I x y)
    (hI_sep : ∀ x y, I x y = 0 ↔ x = y) :
    Continuous (fun q : ThreeDistinctQuad Y ↦
      (ENNReal.ofReal (I q.1.1 q.1.2.1) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.2.2)) /
      (ENNReal.ofReal (I q.1.1 q.1.2.2.2) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.1))) := by
  have h1 : Continuous (fun q : ThreeDistinctQuad Y ↦ ENNReal.ofReal (I q.1.1 q.1.2.1)) :=
    ENNReal.continuous_ofReal.comp <| hI_cont.comp <|
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have h2 : Continuous (fun q : ThreeDistinctQuad Y ↦ ENNReal.ofReal (I q.1.2.2.1 q.1.2.2.2)) :=
    ENNReal.continuous_ofReal.comp <| hI_cont.comp <|
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have h3 : Continuous (fun q : ThreeDistinctQuad Y ↦ ENNReal.ofReal (I q.1.1 q.1.2.2.2)) :=
    ENNReal.continuous_ofReal.comp <| hI_cont.comp <|
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have h4 : Continuous (fun q : ThreeDistinctQuad Y ↦ ENNReal.ofReal (I q.1.2.2.1 q.1.2.1)) :=
    ENNReal.continuous_ofReal.comp <| hI_cont.comp <|
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  have hnum_at : ContinuousAt (fun q : ThreeDistinctQuad Y ↦
      ENNReal.ofReal (I q.1.1 q.1.2.1) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.2.2)) q :=
    ENNReal.Tendsto.mul h1.continuousAt (Or.inr ENNReal.ofReal_ne_top)
      h2.continuousAt (Or.inr ENNReal.ofReal_ne_top)
  have hden_at : ContinuousAt (fun q : ThreeDistinctQuad Y ↦
      ENNReal.ofReal (I q.1.1 q.1.2.2.2) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.1)) q :=
    ENNReal.Tendsto.mul h3.continuousAt (Or.inr ENNReal.ofReal_ne_top)
      h4.continuousAt (Or.inr ENNReal.ofReal_ne_top)
  exact ENNReal.Tendsto.div hnum_at (ofPairing_not_both_zero hI_nonneg hI_sep q.2) hden_at
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

/-- An abstract cross-ratio constructed from a continuous symmetric non-negative separating
pairing $I : Y \times Y \to \mathbb{R}$ by
$B_I(a, b, c, d) = \frac{I(a, b)\,I(c, d)}{I(a, d)\,I(c, b)}$. -/
noncomputable def ofPairing (I : Y → Y → ℝ)
    (hI_cont : Continuous (Function.uncurry I))
    (hI_symm : ∀ x y, I x y = I y x)
    (hI_nonneg : ∀ x y, 0 ≤ I x y)
    (hI_sep : ∀ x y, I x y = 0 ↔ x = y) : AbstractCrossRatio Y where
  toFun q :=
    (ENNReal.ofReal (I q.1.1 q.1.2.1) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.2.2)) /
    (ENNReal.ofReal (I q.1.1 q.1.2.2.2) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.1))
  continuous_toFun := continuous_ofPairing_aux hI_cont hI_nonneg hI_sep
  swap_pairs' a b c d _ := by
    dsimp only; rw [mul_comm (ENNReal.ofReal (I a b)), mul_comm (ENNReal.ofReal (I a d))]
  reverse_both' a b c d _ := by
    dsimp only
    rw [hI_symm b a, hI_symm d c, hI_symm b c, hI_symm d a, mul_comm (ENNReal.ofReal (I c b))]
  invert_left' a b c d h := by
    dsimp only
    rw [ENNReal.inv_div
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (ofPairing_not_both_zero hI_nonneg hI_sep h.swap_first_third).symm,
      mul_comm (ENNReal.ofReal (I c d)), mul_comm (ENNReal.ofReal (I c b))]
  cocycle' x y x' y' x'' h1 h2 h3 h0t ht0 := by
    dsimp only at h0t ht0 ⊢
    have h0 := ofPairing_ofReal_eq_zero hI_nonneg hI_sep
    have hz := ofPairing_eq_zero_iff hI_nonneg hI_sep
    have ht := fun {a b c d} (h : IsThreeDistinctQuad a b c d) ↦
      ofPairing_eq_top_iff hI_nonneg hI_sep h
    by_cases hxy : x = y
    · rw [(hz x y x' y').mpr (Or.inl hxy), (hz x y x'' y').mpr (Or.inl hxy), zero_mul]
    by_cases hx'y' : x' = y'
    · rw [(hz x y x' y').mpr (Or.inr hx'y'), (hz x'' y x' y').mpr (Or.inr hx'y'), mul_zero]
    by_cases hxy' : x = y'
    · have h2t := (ht h2).mpr (Or.inl hxy')
      rw [(ht h1).mpr (Or.inl hxy'), h2t, ENNReal.top_mul fun h3z ↦ ht0 ⟨h2t, h3z⟩]
    by_cases hx'y : x' = y
    · have h3t := (ht h3).mpr (Or.inr hx'y)
      rw [(ht h1).mpr (Or.inr hx'y), h3t, ENNReal.mul_top fun h2z ↦ h0t ⟨h2z, h3t⟩]
    have hx''y' : x'' ≠ y' := fun heq ↦
      h0t ⟨(hz x y x'' y').mpr (Or.inr heq), (ht h3).mpr (Or.inl heq)⟩
    have hx''y : x'' ≠ y := fun heq ↦
      ht0 ⟨(ht h2).mpr (Or.inr heq), (hz x'' y x' y').mpr (Or.inl heq)⟩
    have hnz1 : ENNReal.ofReal (I x'' y') ≠ 0 := mt (h0 _ _).mp hx''y'
    have hnz2 : ENNReal.ofReal (I x'' y) ≠ 0 := mt (h0 _ _).mp hx''y
    have hnz3 : ENNReal.ofReal (I x y') ≠ 0 := mt (h0 _ _).mp hxy'
    have hinv_mul : ∀ u v : ℝ≥0∞, u ≠ 0 → u ≠ ⊤ → (u * v)⁻¹ = u⁻¹ * v⁻¹ := fun _ _ hu0 hut ↦
      ENNReal.mul_inv (Or.inl hu0) (Or.inl hut)
    simp only [div_eq_mul_inv]
    rw [hinv_mul _ _ hnz3 ENNReal.ofReal_ne_top, hinv_mul _ _ hnz3 ENNReal.ofReal_ne_top,
      hinv_mul _ _ hnz1 ENNReal.ofReal_ne_top]
    calc
      ENNReal.ofReal (I x y) * ENNReal.ofReal (I x' y') *
          ((ENNReal.ofReal (I x y'))⁻¹ * (ENNReal.ofReal (I x' y))⁻¹)
          = ENNReal.ofReal (I x y) * ENNReal.ofReal (I x' y') *
              ((ENNReal.ofReal (I x y'))⁻¹ * (ENNReal.ofReal (I x' y))⁻¹) *
              (ENNReal.ofReal (I x'' y') * (ENNReal.ofReal (I x'' y'))⁻¹) *
              (ENNReal.ofReal (I x'' y) * (ENNReal.ofReal (I x'' y))⁻¹) := by
            rw [ENNReal.mul_inv_cancel hnz1 ENNReal.ofReal_ne_top,
              ENNReal.mul_inv_cancel hnz2 ENNReal.ofReal_ne_top, mul_one, mul_one]
      _ = ENNReal.ofReal (I x y) * ENNReal.ofReal (I x'' y') *
            ((ENNReal.ofReal (I x y'))⁻¹ * (ENNReal.ofReal (I x'' y))⁻¹) *
            (ENNReal.ofReal (I x'' y) * ENNReal.ofReal (I x' y') *
              ((ENNReal.ofReal (I x'' y'))⁻¹ * (ENNReal.ofReal (I x' y))⁻¹)) := by ring
  eq_zero_iff' a b c d _ := ofPairing_eq_zero_iff hI_nonneg hI_sep a b c d
  eq_top_iff' a b c d h := ofPairing_eq_top_iff hI_nonneg hI_sep h

/-- Pointwise evaluation of `Metric.AbstractCrossRatio.ofPairing`. -/
@[simp, grind =]
theorem ofPairing_apply (I : Y → Y → ℝ)
    (hI_cont : Continuous (Function.uncurry I))
    (hI_symm : ∀ x y, I x y = I y x)
    (hI_nonneg : ∀ x y, 0 ≤ I x y)
    (hI_sep : ∀ x y, I x y = 0 ↔ x = y) (q : ThreeDistinctQuad Y) :
    ofPairing I hI_cont hI_symm hI_nonneg hI_sep q =
      (ENNReal.ofReal (I q.1.1 q.1.2.1) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.2.2)) /
      (ENNReal.ofReal (I q.1.1 q.1.2.2.2) * ENNReal.ofReal (I q.1.2.2.1 q.1.2.1)) := by
  rfl

/-- Evaluation of `Metric.AbstractCrossRatio.ofPairing` on explicit points. -/
@[grind =]
theorem eval_ofPairing (I : Y → Y → ℝ)
    (hI_cont : Continuous (Function.uncurry I))
    (hI_symm : ∀ x y, I x y = I y x)
    (hI_nonneg : ∀ x y, 0 ≤ I x y)
    (hI_sep : ∀ x y, I x y = 0 ↔ x = y)
    {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    (ofPairing I hI_cont hI_symm hI_nonneg hI_sep).eval a b c d h =
      (ENNReal.ofReal (I a b) * ENNReal.ofReal (I c d)) /
      (ENNReal.ofReal (I a d) * ENNReal.ofReal (I c b)) := by
  rfl

/-- If a separating pairing $I$ satisfies a multiplicative triangle inequality
$I(u, w) \le C (I(u, v) + I(v, w))$ and its sublevel sets $\{w : I(w, x) < \delta\}$ form a
neighborhood basis at every point $x$, then `ofPairing I` generates the topology of $Y$. -/
theorem generatesTopology_ofPairing (I : Y → Y → ℝ)
    (hI_cont : Continuous (Function.uncurry I))
    (hI_symm : ∀ x y, I x y = I y x)
    (hI_nonneg : ∀ x y, 0 ≤ I x y)
    (hI_sep : ∀ x y, I x y = 0 ↔ x = y)
    (hI_basis : ∀ x, ∀ U ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧ ∀ w, I w x < δ → w ∈ U)
    (hI_tri : ∃ C : ℝ, 0 < C ∧ ∀ u v w, I u w ≤ C * (I u v + I v w)) :
    (ofPairing I hI_cont hI_symm hI_nonneg hI_sep).GeneratesTopology := by
  rcases hI_tri with ⟨C, hC_pos, hC_tri⟩
  intro x y z hxy hxz hyz U hU
  rcases hI_basis x U hU with ⟨δ, hδ_pos, hδU⟩
  have hIyz : 0 < I y z := lt_of_le_of_ne (hI_nonneg y z) (Ne.symm (mt (hI_sep y z).mp hyz))
  have hIyx : 0 < I y x := lt_of_le_of_ne (hI_nonneg y x) (Ne.symm (mt (hI_sep y x).mp hxy.symm))
  have hIxz : 0 < I x z := lt_of_le_of_ne (hI_nonneg x z) (Ne.symm (mt (hI_sep x z).mp hxz))
  let ε₀ : ℝ := min (I y z / (2 * C * I y x)) (δ * I y z / (2 * C * I x z * I y x))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ENNReal.ofReal ε₀, ENNReal.ofReal_pos.mpr hε₀_pos, fun w hw ↦ ?_⟩
  apply hδU
  by_cases hwz : w = z
  · have htop : (ofPairing I hI_cont hI_symm hI_nonneg hI_sep).eval w x y z
        (IsThreeDistinctQuad.of_three_ne_right hxy hxz hyz) = ⊤ :=
      ((ofPairing I hI_cont hI_symm hI_nonneg hI_sep).eval_eq_top_iff _).mpr (Or.inl hwz)
    rw [htop] at hw
    exact (not_top_lt hw).elim
  rw [eval_ofPairing] at hw
  have hIwz_pos : 0 < I w z := lt_of_le_of_ne (hI_nonneg w z) (Ne.symm (mt (hI_sep w z).mp hwz))
  have hden_pos : 0 < I w z * I y x := mul_pos hIwz_pos hIyx
  have hden_ne_zero : ENNReal.ofReal (I w z) * ENNReal.ofReal (I y x) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hIwz_pos).ne' (ENNReal.ofReal_pos.mpr hIyx).ne'
  have hden_ne_top : ENNReal.ofReal (I w z) * ENNReal.ofReal (I y x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (I w x) * ENNReal.ofReal (I y z) <
      ENNReal.ofReal ε₀ * (ENNReal.ofReal (I w z) * ENNReal.ofReal (I y x)) :=
    (ENNReal.div_lt_iff (Or.inl hden_ne_zero) (Or.inl hden_ne_top)).mp hw
  have hreal : I w x * I y z < ε₀ * (I w z * I y x) := by
    rw [← ENNReal.ofReal_mul (hI_nonneg w x), ← ENNReal.ofReal_mul (hI_nonneg w z),
      ← ENNReal.ofReal_mul hε₀_pos.le] at hmul
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε₀_pos hden_pos)).mp hmul
  have htri : I w z ≤ C * (I w x + I x z) := hC_tri w x z
  have hε1 : ε₀ ≤ I y z / (2 * C * I y x) := min_le_left _ _
  have hε2 : ε₀ ≤ δ * I y z / (2 * C * I x z * I y x) := min_le_right _ _
  have h1 : ε₀ * (C * I y x) ≤ I y z / 2 := by
    have := mul_le_mul_of_nonneg_right hε1 (mul_pos hC_pos hIyx).le
    have heq : I y z / (2 * C * I y x) * (C * I y x) = I y z / 2 := by field_simp
    linarith
  have h2 : ε₀ * (C * I x z * I y x) ≤ δ * I y z / 2 := by
    have := mul_le_mul_of_nonneg_right hε2 (by positivity : 0 ≤ C * I x z * I y x)
    have heq : δ * I y z / (2 * C * I x z * I y x) * (C * I x z * I y x) = δ * I y z / 2 := by
      field_simp
    linarith
  have hstep : I w x * I y z < ε₀ * (C * (I w x + I x z) * I y x) :=
    lt_of_lt_of_le hreal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right htri hIyx.le) hε₀_pos.le)
  have hhalf : I w x * (I y z / 2) < δ * (I y z / 2) := by
    have hnonneg_wx : 0 ≤ I w x := hI_nonneg w x
    nlinarith
  exact lt_of_mul_lt_mul_right hhalf (by positivity)

/-! ### 5. Algebraic Cross-Ratios -/

/-- The affine distance function on $Y \setminus \{z_\infty\}$ induced by an abstract cross-ratio
$R$ and three pairwise distinct reference points $z_0, z_1, z_\infty \in Y$. -/
noncomputable def affineDist (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) : ℝ :=
  @ite _ (x.1 = y.1) (Classical.propDecidable _) 0 <|
    @dite _ (y.1 = z₀) (Classical.propDecidable _)
      (fun _ ↦ (R.eval x.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal)
      (fun hy0 ↦ @ite _ (x.1 = z₀) (Classical.propDecidable _)
        (R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal
        (R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
          R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal)

/-- Equational unfolding of `Metric.AbstractCrossRatio.affineDist`. -/
theorem affineDist_def (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      @ite _ (x.1 = y.1) (Classical.propDecidable _) 0
        (@dite _ (y.1 = z₀) (Classical.propDecidable _)
          (fun _ ↦ (R.eval x.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal)
          (fun hy0 ↦ @ite _ (x.1 = z₀) (Classical.propDecidable _)
            (R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal
            (R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
              R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal)) := by
  rfl

/-- `affineDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem affineDist_self (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf) (x : {z : Y // z ≠ z_inf}) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x x = 0 := by
  classical
  simp [affineDist_def]

/-- `affineDist` is non-negative. -/
theorem affineDist_nonneg (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    0 ≤ R.affineDist z₀ z₁ z_inf h01 h0i h1i x y := by
  classical
  rw [affineDist_def]
  split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg

/-- `affineDist` evaluated when the second argument is $z_0$ and $x \neq z_0$. -/
theorem affineDist_right_eq_z₀ (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    {x y : {z : Y // z ≠ z_inf}} (hxy : x.1 ≠ y.1) (hy0 : y.1 = z₀) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      (R.eval x.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal := by
  classical
  have hx0 : x.1 ≠ z₀ := fun h ↦ hxy (h.trans hy0.symm)
  rw [affineDist_def]
  simp [hy0, hx0]

/-- `affineDist` evaluated when the first argument is $z_0$ and $y \neq z_0$. -/
theorem affineDist_left_eq_z₀ (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    {x y : {z : Y // z ≠ z_inf}} (hxy : x.1 ≠ y.1) (hx0 : x.1 = z₀) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      (R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal := by
  classical
  have hy0 : y.1 ≠ z₀ := fun h ↦ hxy (hx0.trans h.symm)
  rw [affineDist_def]
  simp [hx0, hy0, Ne.symm hy0]

/-- `affineDist` evaluated when $x \neq y$, $x \neq z_0$, and $y \neq z_0$. -/
theorem affineDist_of_ne (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    {x y : {z : Y // z ≠ z_inf}} (hxy : x.1 ≠ y.1) (hx0 : x.1 ≠ z₀) (hy0 : y.1 ≠ z₀) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      (R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
        R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i)).toReal := by
  classical
  rw [affineDist_def]
  simp [hxy, hy0, hx0]

/-- Symmetry of `affineDist` whenever $Y$ admits a fifth point distinct from
$\{x, y, z_0, z_\infty\}$ (in particular whenever $Y$ has at least $5$ elements). -/
theorem affineDist_comm_of_exists_ne (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    {x y : {z : Y // z ≠ z_inf}}
    (hex : ∃ w : Y, w ≠ x.1 ∧ w ≠ y.1 ∧ w ≠ z₀ ∧ w ≠ z_inf) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      R.affineDist z₀ z₁ z_inf h01 h0i h1i y x := by
  by_cases hxy : x.1 = y.1
  · have hxy' : x = y := Subtype.ext hxy
    subst hxy'
    rfl
  by_cases hy0 : y.1 = z₀
  · rw [affineDist_right_eq_z₀ R z₀ z₁ z_inf h01 h0i h1i hxy hy0,
      affineDist_left_eq_z₀ R z₀ z₁ z_inf h01 h0i h1i (Ne.symm hxy) hy0]
  by_cases hx0 : x.1 = z₀
  · rw [affineDist_left_eq_z₀ R z₀ z₁ z_inf h01 h0i h1i hxy hx0,
      affineDist_right_eq_z₀ R z₀ z₁ z_inf h01 h0i h1i (Ne.symm hxy) hx0]
  have hy0' : z₀ ≠ y.1 := Ne.symm hy0
  have hx0' : z₀ ≠ x.1 := Ne.symm hx0
  rw [affineDist_of_ne R z₀ z₁ z_inf h01 h0i h1i hxy hx0 hy0,
    affineDist_of_ne R z₀ z₁ z_inf h01 h0i h1i (Ne.symm hxy) hy0 hx0]
  congr 1
  rcases hex with ⟨w, hwx, hwy, hw0, hwi⟩
  have hcyc := R.cyclic_mul_eq_one hxy hx0 x.2 hwx.symm hy0 y.2 hwy.symm h0i hw0.symm hwi.symm
  have hrel :
      R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) =
        R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i) *
        R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2) := by
    have hinv1 : R.eval y.1 z₀ x.1 z_inf (.of_pairwise_ne hy0 (Ne.symm hxy) hx0') =
        (R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2))⁻¹ := by
      rw [R.invert_left]
    have hinv2 : R.eval z₀ x.1 y.1 z_inf (.of_pairwise_ne hx0' hy0' hxy) =
        (R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i))⁻¹ := by
      rw [R.invert_left]
    have hA0 : R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2) ≠ 0 :=
      R.ne_zero_of_ne _ hx0 y.2
    have hAt : R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2) ≠ ⊤ :=
      R.ne_top_of_ne _ x.2 hy0
    have hB0 : R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i) ≠ 0 :=
      R.ne_zero_of_ne _ (Ne.symm hxy) h0i
    have hBt : R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i) ≠ ⊤ :=
      R.ne_top_of_ne _ y.2 hx0'
    have hcyc' :
        R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
          (R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2))⁻¹ *
          (R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i))⁻¹ = 1 := by
      rw [← hinv1, ← hinv2]
      exact hcyc
    calc
      R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i)
          = R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
              ((R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2))⁻¹ *
                R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2)) *
              ((R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i))⁻¹ *
                R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i)) := by
            rw [ENNReal.inv_mul_cancel hA0 hAt, ENNReal.inv_mul_cancel hB0 hBt, mul_one, mul_one]
      _ = (R.eval x.1 y.1 z₀ z_inf (.of_three_ne_right hy0 y.2 h0i) *
            (R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2))⁻¹ *
            (R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i))⁻¹) *
          (R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i) *
            R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2)) := by ring
      _ = R.eval y.1 x.1 z₀ z_inf (.of_three_ne_right hx0 x.2 h0i) *
            R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2) := by
          rw [hcyc', one_mul]
  have hcoc :
      R.eval x.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i) =
        R.eval x.1 z₀ y.1 z_inf (.of_three_ne_right hy0' h0i y.2) *
        R.eval y.1 z₀ z₁ z_inf (.of_three_ne_right h01 h0i h1i) :=
    R.cocycle_of_ne _ _ _ hx0 y.2 x.2 hy0
  rw [hrel, mul_assoc, ← hcoc]

/-- The squared affine kernel on $Y \setminus \{z_\infty\}$ associated to an abstract cross-ratio
$R$ and distinct reference points $z_0, z_1, z_\infty \in Y$. -/
noncomputable def affineKernel (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) : ℝ :=
  (R.affineDist z₀ z₁ z_inf h01 h0i h1i x y) ^ 2

/-- Equational unfolding of `Metric.AbstractCrossRatio.affineKernel`. -/
theorem affineKernel_def (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    R.affineKernel z₀ z₁ z_inf h01 h0i h1i x y =
      (R.affineDist z₀ z₁ z_inf h01 h0i h1i x y) ^ 2 := by
  rfl

/-- `affineKernel` vanishes on the diagonal. -/
@[simp, grind =]
theorem affineKernel_self (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf) (x : {z : Y // z ≠ z_inf}) :
    R.affineKernel z₀ z₁ z_inf h01 h0i h1i x x = 0 := by
  simp [affineKernel_def]

/-- `affineKernel` is non-negative. -/
theorem affineKernel_nonneg (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    0 ≤ R.affineKernel z₀ z₁ z_inf h01 h0i h1i x y :=
  sq_nonneg _

/-- Symmetry of `affineKernel` whenever a fifth point exists outside $\{x, y, z_0, z_\infty\}$. -/
theorem affineKernel_comm_of_exists_ne (R : AbstractCrossRatio Y) (z₀ z₁ z_inf : Y)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    {x y : {z : Y // z ≠ z_inf}}
    (hex : ∃ w : Y, w ≠ x.1 ∧ w ≠ y.1 ∧ w ≠ z₀ ∧ w ≠ z_inf) :
    R.affineKernel z₀ z₁ z_inf h01 h0i h1i x y =
      R.affineKernel z₀ z₁ z_inf h01 h0i h1i y x := by
  rw [affineKernel_def, affineKernel_def,
    R.affineDist_comm_of_exists_ne z₀ z₁ z_inf h01 h0i h1i hex]

/-- An abstract cross-ratio $R$ on $Y$ is *algebraic* if for every triple of pairwise distinct
reference points $z_0, z_1, z_\infty \in Y$, the squared affine kernel
`R.affineKernel z₀ z₁ z_inf` is continuous on $(Y \setminus \{z_\infty\})^2$ and conditionally
negative definite. -/
def IsAlgebraic (R : AbstractCrossRatio Y) : Prop :=
  ∀ (z₀ z₁ z_inf : Y) (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf),
    Continuous (Function.uncurry (R.affineKernel z₀ z₁ z_inf h01 h0i h1i)) ∧
    TauCeti.IsConditionallyNegDef (R.affineKernel z₀ z₁ z_inf h01 h0i h1i)

/-- Equational unfolding of `Metric.AbstractCrossRatio.IsAlgebraic`. -/
theorem isAlgebraic_def (R : AbstractCrossRatio Y) :
    R.IsAlgebraic =
      (∀ (z₀ z₁ z_inf : Y) (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf),
        Continuous (Function.uncurry (R.affineKernel z₀ z₁ z_inf h01 h0i h1i)) ∧
        TauCeti.IsConditionallyNegDef (R.affineKernel z₀ z₁ z_inf h01 h0i h1i)) := by
  rfl

/-- Logical characterization of `Metric.AbstractCrossRatio.IsAlgebraic`. -/
@[simp, grind =]
theorem isAlgebraic_iff (R : AbstractCrossRatio Y) :
    R.IsAlgebraic ↔
      ∀ (z₀ z₁ z_inf : Y) (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf),
        Continuous (Function.uncurry (R.affineKernel z₀ z₁ z_inf h01 h0i h1i)) ∧
        TauCeti.IsConditionallyNegDef (R.affineKernel z₀ z₁ z_inf h01 h0i h1i) :=
  Iff.rfl

/-- For an algebraic cross-ratio, `affineKernel` is always symmetric (even on spaces of
cardinality $4$, as conditional negative definiteness includes symmetry). -/
theorem affineKernel_comm_of_isAlgebraic {R : AbstractCrossRatio Y} (hR : R.IsAlgebraic)
    (z₀ z₁ z_inf : Y) (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    R.affineKernel z₀ z₁ z_inf h01 h0i h1i x y =
      R.affineKernel z₀ z₁ z_inf h01 h0i h1i y x :=
  (hR z₀ z₁ z_inf h01 h0i h1i).2.symm x y

/-- For an algebraic cross-ratio, `affineDist` is always symmetric. -/
theorem affineDist_comm_of_isAlgebraic {R : AbstractCrossRatio Y} (hR : R.IsAlgebraic)
    (z₀ z₁ z_inf : Y) (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : Y // z ≠ z_inf}) :
    R.affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      R.affineDist z₀ z₁ z_inf h01 h0i h1i y x := by
  have hsq : (R.affineDist z₀ z₁ z_inf h01 h0i h1i x y) ^ 2 =
      (R.affineDist z₀ z₁ z_inf h01 h0i h1i y x) ^ 2 :=
    R.affineKernel_comm_of_isAlgebraic hR z₀ z₁ z_inf h01 h0i h1i x y
  have h1 := R.affineDist_nonneg z₀ z₁ z_inf h01 h0i h1i x y
  have h2 := R.affineDist_nonneg z₀ z₁ z_inf h01 h0i h1i y x
  nlinarith

end AbstractCrossRatio

section OfMetricSpace

namespace AbstractCrossRatio

/-- A metric space $(Y, d)$ carries a canonical abstract cross-ratio
$B_d(a, b, c, d) = \frac{d(a, b)\,d(c, d)}{d(a, d)\,d(c, b)}$. -/
noncomputable def ofMetricSpace (Y : Type*) [MetricSpace Y] : AbstractCrossRatio Y :=
  ofPairing dist continuous_dist dist_comm (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero)

/-- Pointwise evaluation of `Metric.AbstractCrossRatio.ofMetricSpace`. -/
@[simp, grind =]
theorem ofMetricSpace_apply {Y : Type*} [MetricSpace Y] (q : ThreeDistinctQuad Y) :
    ofMetricSpace Y q =
      (ENNReal.ofReal (dist q.1.1 q.1.2.1) * ENNReal.ofReal (dist q.1.2.2.1 q.1.2.2.2)) /
      (ENNReal.ofReal (dist q.1.1 q.1.2.2.2) * ENNReal.ofReal (dist q.1.2.2.1 q.1.2.1)) := by
  rfl

/-- Evaluation of `Metric.AbstractCrossRatio.ofMetricSpace` on explicit points. -/
@[grind =]
theorem eval_ofMetricSpace {Y : Type*} [MetricSpace Y]
    {a b c d : Y} (h : IsThreeDistinctQuad a b c d) :
    (ofMetricSpace Y).eval a b c d h =
      (ENNReal.ofReal (dist a b) * ENNReal.ofReal (dist c d)) /
      (ENNReal.ofReal (dist a d) * ENNReal.ofReal (dist c b)) := by
  rfl

/-- For every metric space $(Y, d)$, the canonical metric cross-ratio `ofMetricSpace Y` generates
the metric topology of $Y$. -/
theorem generatesTopology_ofMetricSpace (Y : Type*) [MetricSpace Y] :
    (ofMetricSpace Y).GeneratesTopology := by
  refine generatesTopology_ofPairing dist continuous_dist dist_comm
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) ?_ ⟨1, one_pos, fun u v w ↦ ?_⟩
  · intro x U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hsub⟩
    exact ⟨δ, hδ, fun w hw ↦ hsub hw⟩
  · simpa using dist_triangle u v w

end AbstractCrossRatio

end OfMetricSpace

/-- An *algebraic cross-ratio* on a topological space $Y$ is an abstract cross-ratio whose
associated squared affine kernels are continuous and conditionally negative definite. -/
structure AlgebraicCrossRatio (Y : Type*) [TopologicalSpace Y] extends AbstractCrossRatio Y where
  /-- Continuity and conditional negative definiteness of the squared affine kernels. -/
  isAlgebraic : toAbstractCrossRatio.IsAlgebraic

namespace AlgebraicCrossRatio

variable {Y : Type*} [TopologicalSpace Y]

instance instFunLike : FunLike (AlgebraicCrossRatio Y) (ThreeDistinctQuad Y) ℝ≥0∞ where
  coe R := R.toAbstractCrossRatio
  coe_injective R₁ R₂ h := by
    cases R₁
    cases R₂
    congr
    exact DFunLike.coe_injective h

/-- Coercing the underlying `AbstractCrossRatio` of an `AlgebraicCrossRatio` agrees with coercing
the `AlgebraicCrossRatio` itself. -/
@[simp, grind =]
theorem coe_toAbstractCrossRatio (R : AlgebraicCrossRatio Y) (q : ThreeDistinctQuad Y) :
    R.toAbstractCrossRatio q = R q :=
  rfl

/-- Extensionality for algebraic cross-ratios. -/
@[ext]
theorem ext {R₁ R₂ : AlgebraicCrossRatio Y} (h : ∀ q, R₁ q = R₂ q) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h

/-! ### 6. Non-Degenerate Concrete Witness on $\mathbb{R}$ -/

private theorem ofMetricSpace_real_affineDist_eq (z₀ z₁ z_inf : ℝ)
    (h01 : z₀ ≠ z₁) (h0i : z₀ ≠ z_inf) (h1i : z₁ ≠ z_inf)
    (x y : {z : ℝ // z ≠ z_inf}) :
    (AbstractCrossRatio.ofMetricSpace ℝ).affineDist z₀ z₁ z_inf h01 h0i h1i x y =
      |((z₀ - z_inf) * (z₁ - z_inf)) / (z₁ - z₀)| * |(x.1 - z_inf)⁻¹ - (y.1 - z_inf)⁻¹| := by
  have hx : x.1 - z_inf ≠ 0 := sub_ne_zero.mpr x.2
  have hy : y.1 - z_inf ≠ 0 := sub_ne_zero.mpr y.2
  have h0i' : z₀ - z_inf ≠ 0 := sub_ne_zero.mpr h0i
  have h1i' : z₁ - z_inf ≠ 0 := sub_ne_zero.mpr h1i
  have h10' : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have h_inv_sub : |(x.1 - z_inf)⁻¹ - (y.1 - z_inf)⁻¹| =
      |x.1 - y.1| / (|x.1 - z_inf| * |y.1 - z_inf|) := by
    have : (x.1 - z_inf)⁻¹ - (y.1 - z_inf)⁻¹ = -(x.1 - y.1) / ((x.1 - z_inf) * (y.1 - z_inf)) := by
      field_simp
      ring
    rw [this, abs_div, abs_neg, abs_mul]
  have h_eval : ∀ a b c d (h : IsThreeDistinctQuad a b c d),
      ((AbstractCrossRatio.ofMetricSpace ℝ).eval a b c d h).toReal =
        |a - b| * |c - d| / (|a - d| * |c - b|) := by
    intro a b c d h
    rw [AbstractCrossRatio.eval_ofMetricSpace, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  rw [h_inv_sub, abs_div, abs_mul]
  by_cases hxy : x.1 = y.1
  · simp [AbstractCrossRatio.affineDist_def, hxy]
  by_cases hy0 : y.1 = z₀
  · rw [AbstractCrossRatio.affineDist_right_eq_z₀ _ _ _ _ _ _ _ hxy hy0, h_eval, hy0]
    have ha1 : |z₀ - z_inf| ≠ 0 := abs_ne_zero.mpr h0i'
    have ha2 : |z₁ - z₀| ≠ 0 := abs_ne_zero.mpr h10'
    have ha3 : |x.1 - z_inf| ≠ 0 := abs_ne_zero.mpr hx
    field_simp
  by_cases hx0 : x.1 = z₀
  · rw [AbstractCrossRatio.affineDist_left_eq_z₀ _ _ _ _ _ _ _ hxy hx0, h_eval, hx0]
    have ha1 : |z₀ - z_inf| ≠ 0 := abs_ne_zero.mpr h0i'
    have ha2 : |z₁ - z₀| ≠ 0 := abs_ne_zero.mpr h10'
    have ha3 : |y.1 - z_inf| ≠ 0 := abs_ne_zero.mpr hy
    rw [abs_sub_comm z₀ y.1]
    field_simp
  · rw [AbstractCrossRatio.affineDist_of_ne _ _ _ _ _ _ _ hxy hx0 hy0,
      ENNReal.toReal_mul, h_eval, h_eval]
    have ha1 : |z₀ - z_inf| ≠ 0 := abs_ne_zero.mpr h0i'
    have ha2 : |z₁ - z₀| ≠ 0 := abs_ne_zero.mpr h10'
    have ha3 : |x.1 - z_inf| ≠ 0 := abs_ne_zero.mpr hx
    have ha4 : |y.1 - z_inf| ≠ 0 := abs_ne_zero.mpr hy
    have ha5 : |z₀ - y.1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy0))
    rw [abs_sub_comm y.1 z₀]
    field_simp

/-- The canonical Euclidean metric cross-ratio on $\mathbb{R}$ is algebraic. -/
theorem isAlgebraic_ofMetricSpace_real :
    (AbstractCrossRatio.ofMetricSpace ℝ).IsAlgebraic := by
  intro z₀ z₁ z_inf h01 h0i h1i
  let c : ℝ := (((z₀ - z_inf) * (z₁ - z_inf)) / (z₁ - z₀)) ^ 2
  let φ : {z : ℝ // z ≠ z_inf} → ℝ := fun x ↦ (x.1 - z_inf)⁻¹
  have hker : ∀ x y : {z : ℝ // z ≠ z_inf},
      (AbstractCrossRatio.ofMetricSpace ℝ).affineKernel z₀ z₁ z_inf h01 h0i h1i x y =
        c * (φ x - φ y) ^ 2 := by
    intro x y
    rw [AbstractCrossRatio.affineKernel_def, ofMetricSpace_real_affineDist_eq, mul_pow,
      sq_abs, sq_abs]
  constructor
  · have hφ_cont : Continuous φ :=
      (continuous_subtype_val.sub continuous_const).inv₀ fun x ↦ sub_ne_zero.mpr x.2
    have hcont : Continuous (fun p : {z : ℝ // z ≠ z_inf} × {z : ℝ // z ≠ z_inf} ↦
        c * (φ p.1 - φ p.2) ^ 2) :=
      continuous_const.mul (((hφ_cont.comp continuous_fst).sub (hφ_cont.comp continuous_snd)).pow 2)
    exact hcont.congr fun p ↦ (hker p.1 p.2).symm
  · have hc_nonneg : 0 ≤ c := sq_nonneg _
    have hcnd : TauCeti.IsConditionallyNegDef (fun x y : {z : ℝ // z ≠ z_inf} ↦
        c * (φ x - φ y) ^ 2) :=
      (TauCeti.isConditionallyNegDef_sub_sq.comp φ).smul hc_nonneg
    exact hcnd.congr fun x y ↦ (hker x y).symm

/-- The standard Euclidean cross-ratio on $\mathbb{R}$ as a concrete `AlgebraicCrossRatio ℝ`. -/
noncomputable def ofReal : AlgebraicCrossRatio ℝ where
  toAbstractCrossRatio := AbstractCrossRatio.ofMetricSpace ℝ
  isAlgebraic := isAlgebraic_ofMetricSpace_real

/-- Unfolding the underlying `AbstractCrossRatio` of `Metric.AlgebraicCrossRatio.ofReal`. -/
@[simp, grind =]
theorem ofReal_toAbstractCrossRatio :
    ofReal.toAbstractCrossRatio = AbstractCrossRatio.ofMetricSpace ℝ := by
  rfl

/-- Pointwise evaluation of `Metric.AlgebraicCrossRatio.ofReal`. -/
@[simp, grind =]
theorem ofReal_apply (q : ThreeDistinctQuad ℝ) :
    ofReal q = AbstractCrossRatio.ofMetricSpace ℝ q := by
  rfl

/-- The standard algebraic cross-ratio on $\mathbb{R}$ generates the Euclidean topology. -/
theorem generatesTopology_ofReal :
    ofReal.toAbstractCrossRatio.GeneratesTopology :=
  AbstractCrossRatio.generatesTopology_ofMetricSpace ℝ

end AlgebraicCrossRatio

end AbstractCrossRatio

end Metric
