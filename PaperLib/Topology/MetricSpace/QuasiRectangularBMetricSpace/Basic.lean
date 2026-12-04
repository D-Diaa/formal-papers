module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Quasi-Rectangular $b$-Metric Spaces, Directional Convergence, and Cauchy Limit Uniqueness

This module develops the foundational theory of quasi-rectangular $b$-metric spaces (QRB-MS):
asymmetric generalized metric spaces $(X, \rho)$ with constant $s \ge 1$ satisfying a four-point
quadrilateral inequality $\rho(x, y) \le s \bigl(\rho(x, u) + \rho(u, v) + \rho(v, y)\bigr)$ over
distinct intermediate points $u, v \in X \setminus \{x, y\}$ with $u \ne v$.

1. **Quasi-rectangular $b$-metrics (`PaperLib.QuasiRectBMetric.IsQuasiRectBMetric`)**:
   Definition, unfolding lemmas, basic structural projections, monotonicity in $s$, restriction to
   subtypes and injective pullbacks, positive scaling, duality
   $\rho^{\mathrm{op}}(x, y) = \rho(y, x)$, bridges from metric spaces, Branciari rectangular metric
   spaces ($s = 1$), and $b$-metric spaces ($s^2$), nontriviality separation, and automatic validity
   on carriers of cardinality at most $3$.
2. **Directional convergence, Cauchyness, and completeness**:
   Forward and backward sequential convergence (`PaperLib.QuasiRectBMetric.ForwardConvergesTo`,
   `PaperLib.QuasiRectBMetric.BackwardConvergesTo`, `PaperLib.QuasiRectBMetric.ConvergesTo`),
   directional and two-sided Cauchy sequences (`PaperLib.QuasiRectBMetric.ForwardCauchySeq`,
   `PaperLib.QuasiRectBMetric.BackwardCauchySeq`, `PaperLib.QuasiRectBMetric.IsCauchySeq`),
   bicompleteness and completeness (`PaperLib.QuasiRectBMetric.IsBicomplete`,
   `PaperLib.QuasiRectBMetric.IsComplete`), metric/rectangular/$b$-metric completeness bridges,
   uniqueness of directional limits along injective one-sided Cauchy sequences and arbitrary
   two-sided Cauchy sequences, and `IsQuasiRectBMetric.isComplete_of_isBicomplete`.

## Main definitions

- `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric`,
  `PaperLib.QuasiRectBMetric.ForwardConvergesTo`,
  `PaperLib.QuasiRectBMetric.BackwardConvergesTo`,
  `PaperLib.QuasiRectBMetric.ConvergesTo`,
  `PaperLib.QuasiRectBMetric.ForwardCauchySeq`,
  `PaperLib.QuasiRectBMetric.BackwardCauchySeq`,
  `PaperLib.QuasiRectBMetric.IsCauchySeq`,
  `PaperLib.QuasiRectBMetric.IsBicomplete`,
  `PaperLib.QuasiRectBMetric.IsComplete`.

## Main results

- `PaperLib.QuasiRectBMetric.isQuasiRectBMetric_dist`,
  `PaperLib.RectangularMetric.IsRectangularMetric.isQuasiRectBMetric`,
  `PaperLib.QuasiRectBMetric.isQuasiRectBMetric_sq_of_isBMetric`,
  `PaperLib.QuasiRectBMetric.isQuasiRectBMetric_of_card_le_three`.
- `PaperLib.QuasiRectBMetric.isCauchySeq_iff_forward_and_backward`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.eq_of_forwardConvergesTo_of_backwardConvergesTo`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.isComplete_of_isBicomplete`, and (in
  `PaperLib.QuasiRectBMetric`)
  `IsQuasiRectBMetric.eq_of_forwardConvergesTo_of_backwardConvergesTo_of_isCauchySeq`.

## References

- R. George, S. Radenović, K. P. Reshma, and S. Shukla, *Rectangular $b$-metric space and
  contraction principles*, J. Nonlinear Sci. Appl. 8 (2015), DOI `10.22436/jnsa.008.06.11`.
- J. R. Roshan, V. Parvaneh, and Z. Kadelburg, *New fixed point results in $b$-rectangular metric
  spaces*, Nonlinear Anal. Model. Control 21 (2016), DOI `10.15388/na.2016.5.4`.
- A. Branciari, *A fixed point theorem of Banach-Caccioppoli type on a class of generalized metric
  spaces*, Publ. Math. Debrecen 57 (2000), DOI `10.5486/pmd.2000.2133`.
- S. Czerwik, *Contraction mappings in $b$-metric spaces*, Acta Math. Inform. Univ. Ostraviensis
  1 (1993), 5–11.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  DOI `10.1007/978-3-319-10927-5`, ISBN `978-3-319-10926-8`.
- P. Fletcher and W. F. Lindgren, *Quasi-Uniform Spaces*, Marcel Dekker, 1982,
  ISBN `978-0-8247-1839-8`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.QuasiRectBMetric

/-! ### Quasi-Rectangular $b$-Metrics -/

section Definition

variable {X : Type*}

/-- A function $\rho : X \times X \to \mathbb{R}$ is a *quasi-rectangular $b$-metric* with
constant $s \ge 1$ if $\rho$ is nonnegative, $\rho(x, y) = 0 \iff x = y$, and for all
$x, y, u, v \in X$ with $u, v \notin \{x, y\}$ and $u \ne v$,
$\rho(x, y) \le s \bigl(\rho(x, u) + \rho(u, v) + \rho(v, y)\bigr)$. -/
@[expose]
def IsQuasiRectBMetric {X : Type*} (s : ℝ) (ρ : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
    ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
      ρ x y ≤ s * (ρ x u + ρ u v + ρ v y)

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric`. -/
lemma isQuasiRectBMetric_def (s : ℝ) (ρ : X → X → ℝ) :
    IsQuasiRectBMetric s ρ =
      (1 ≤ s ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          ρ x y ≤ s * (ρ x u + ρ u v + ρ v y)) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric`. -/
@[grind =]
lemma isQuasiRectBMetric_iff {s : ℝ} {ρ : X → X → ℝ} :
    IsQuasiRectBMetric s ρ ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
        ∀ x y u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          ρ x y ≤ s * (ρ x u + ρ u v + ρ v y) := Iff.rfl

/-- Characterization of `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric` restricting the
quadrilateral inequality to quadruples of pairwise distinct points. -/
theorem isQuasiRectBMetric_iff_pairwise_ne {s : ℝ} {ρ : X → X → ℝ} :
    IsQuasiRectBMetric s ρ ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = 0 ↔ x = y) ∧
        ∀ x y u v, x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v →
          ρ x y ≤ s * (ρ x u + ρ u v + ρ v y) := by
  rw [isQuasiRectBMetric_iff]
  refine and_congr_right fun hs ↦ and_congr_right fun hnonneg ↦
    and_congr_right fun heq ↦ ?_
  refine ⟨fun h x y u v _ hux huy hvx hvy huv ↦ h x y u v hux huy hvx hvy huv,
    fun h x y u v hux huy hvx hvy huv ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [(heq x x).mpr rfl]
    exact mul_nonneg (zero_le_one.trans hs)
      (add_nonneg (add_nonneg (hnonneg x u) (hnonneg u v)) (hnonneg v x))
  · exact h x y u v hxy hux huy hvx hvy huv

/-- The constant $s$ of a quasi-rectangular $b$-metric satisfies $1 \le s$. -/
lemma IsQuasiRectBMetric.one_le {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) :
    1 ≤ s := hρ.1

/-- The constant $s$ of a quasi-rectangular $b$-metric is strictly positive. -/
lemma IsQuasiRectBMetric.pos {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) :
    0 < s := zero_lt_one.trans_le hρ.one_le

/-- The constant $s$ of a quasi-rectangular $b$-metric is nonnegative. -/
lemma IsQuasiRectBMetric.s_nonneg {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) :
    0 ≤ s := hρ.pos.le

/-- Every quasi-rectangular $b$-metric takes nonnegative values. -/
lemma IsQuasiRectBMetric.nonneg {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) (x y : X) :
    0 ≤ ρ x y := hρ.2.1 x y

/-- A quasi-rectangular $b$-metric vanishes if and only if its arguments are equal. -/
lemma IsQuasiRectBMetric.eq_zero_iff {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    {x y : X} : ρ x y = 0 ↔ x = y := hρ.2.2.1 x y

/-- Self-distance vanishes in any quasi-rectangular $b$-metric space. -/
lemma IsQuasiRectBMetric.self {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) (x : X) :
    ρ x x = 0 := hρ.eq_zero_iff.mpr rfl

/-- Distinct points in a quasi-rectangular $b$-metric space have strictly positive separation. -/
lemma IsQuasiRectBMetric.pos_of_ne {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    {x y : X} (hxy : x ≠ y) : 0 < ρ x y :=
  lt_of_le_of_ne (hρ.nonneg x y) (Ne.symm (mt hρ.eq_zero_iff.mp hxy))

/-- Four-point quadrilateral inequality of a quasi-rectangular $b$-metric with constant $s$. -/
lemma IsQuasiRectBMetric.rect {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    {x y u v : X} (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v) :
    ρ x y ≤ s * (ρ x u + ρ u v + ρ v y) :=
  hρ.2.2.2 x y u v hux huy hvx hvy huv

/-- Monotonicity in the constant $s$: if $\rho$ is a quasi-rectangular $b$-metric with constant $s$
and $s \le s'$, then $\rho$ is also a quasi-rectangular $b$-metric with constant $s'$. -/
theorem IsQuasiRectBMetric.mono_const {s s' : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    (hss' : s ≤ s') : IsQuasiRectBMetric s' ρ := by
  refine ⟨hρ.one_le.trans hss', hρ.nonneg, fun _ _ ↦ hρ.eq_zero_iff,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  calc
    ρ x y ≤ s * (ρ x u + ρ u v + ρ v y) := hρ.rect hux huy hvx hvy huv
    _ ≤ s' * (ρ x u + ρ u v + ρ v y) :=
      mul_le_mul_of_nonneg_right hss'
        (add_nonneg (add_nonneg (hρ.nonneg x u) (hρ.nonneg u v)) (hρ.nonneg v y))

/-- Pulling back a quasi-rectangular $b$-metric along an injective map yields a quasi-rectangular
$b$-metric with the same constant $s$. -/
theorem IsQuasiRectBMetric.comp_injective {Y : Type*} {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {f : Y → X} (hf : Function.Injective f) :
    IsQuasiRectBMetric s (fun y₁ y₂ ↦ ρ (f y₁) (f y₂)) :=
  ⟨hρ.one_le, fun y₁ y₂ ↦ hρ.nonneg (f y₁) (f y₂),
    fun _ _ ↦ hρ.eq_zero_iff.trans hf.eq_iff,
    fun _ _ _ _ hux huy hvx hvy huv ↦
      hρ.rect (hf.ne hux) (hf.ne huy) (hf.ne hvx) (hf.ne hvy) (hf.ne huv)⟩

/-- Restricting a quasi-rectangular $b$-metric on $X$ to any subset $S \subseteq X$ yields a
quasi-rectangular $b$-metric on $S$ with the same constant $s$. -/
theorem IsQuasiRectBMetric.subtype {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    (S : Set X) : IsQuasiRectBMetric s (fun x y : S ↦ ρ x.1 y.1) :=
  hρ.comp_injective Subtype.val_injective

/-- Scaling a quasi-rectangular $b$-metric by a positive real constant $c > 0$ yields a
quasi-rectangular $b$-metric with the same constant $s$. -/
theorem IsQuasiRectBMetric.const_mul {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ)
    {c : ℝ} (hc : 0 < c) : IsQuasiRectBMetric s (fun x y ↦ c * ρ x y) := by
  refine ⟨hρ.one_le, fun x y ↦ mul_nonneg hc.le (hρ.nonneg x y), fun x y ↦ ?_,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hρ.eq_zero_iff]
  · calc
      c * ρ x y ≤ c * (s * (ρ x u + ρ u v + ρ v y)) :=
        mul_le_mul_of_nonneg_left (hρ.rect hux huy hvx hvy huv) hc.le
      _ = s * (c * ρ x u + c * ρ u v + c * ρ v y) := by ring

/-- The dual (opposite) function $\rho^{\mathrm{op}}(x, y) = \rho(y, x)$ of a quasi-rectangular
$b$-metric is again a quasi-rectangular $b$-metric with the same constant $s$. -/
theorem IsQuasiRectBMetric.dual {s : ℝ} {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) :
    IsQuasiRectBMetric s (fun x y ↦ ρ y x) := by
  refine ⟨hρ.one_le, fun x y ↦ hρ.nonneg y x, fun x y ↦ hρ.eq_zero_iff.trans eq_comm,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  have hrect := hρ.rect hvy hvx huy hux huv.symm
  linarith

/-- Every ordinary metric space $(X, \mathrm{dist})$ is a quasi-rectangular $b$-metric space with
constant $s = 1$. -/
@[simp]
theorem isQuasiRectBMetric_dist [MetricSpace X] :
    IsQuasiRectBMetric 1 (dist : X → X → ℝ) :=
  ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun x y u v _ _ _ _ _ ↦ by
    simpa only [one_mul] using dist_triangle4 x u v y⟩

/-- On any nontrivial carrier, the identically zero function is not a quasi-rectangular
$b$-metric for any constant $s \in \mathbb{R}$. -/
theorem not_isQuasiRectBMetric_const_zero [Nontrivial X] (s : ℝ) :
    ¬ IsQuasiRectBMetric s (fun _ _ : X ↦ (0 : ℝ)) := fun hρ ↦
  let ⟨_, _, hxy⟩ := exists_pair_ne X
  hxy (hρ.eq_zero_iff.mp rfl)

/-- On any finite carrier of cardinality at most $3$, the quadrilateral inequality holds vacuously
on pairwise distinct quadruples, so any nonnegative point-separating function with $s \ge 1$ is a
quasi-rectangular $b$-metric. -/
theorem isQuasiRectBMetric_of_card_le_three [Fintype X] (hcard : Fintype.card X ≤ 3)
    {s : ℝ} (hs : 1 ≤ s) {ρ : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ ρ x y)
    (heq : ∀ x y, ρ x y = 0 ↔ x = y) : IsQuasiRectBMetric s ρ := by
  rw [isQuasiRectBMetric_iff_pairwise_ne]
  refine ⟨hs, hnonneg, heq, fun x y u v hxy hux huy hvx hvy huv ↦ ?_⟩
  let f : Fin 4 → X := fun i ↦
    match i.1 with
    | 0 => x
    | 1 => y
    | 2 => u
    | _ => v
  have hfinj : Function.Injective f := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩ hij <;> try omega
    all_goals first
      | exact absurd hij hxy | exact absurd hij hxy.symm
      | exact absurd hij hux | exact absurd hij hux.symm
      | exact absurd hij huy | exact absurd hij huy.symm
      | exact absurd hij hvx | exact absurd hij hvx.symm
      | exact absurd hij hvy | exact absurd hij hvy.symm
      | exact absurd hij huv | exact absurd hij huv.symm
  have h4 : Fintype.card (Fin 4) ≤ Fintype.card X := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at h4
  omega

end Definition

/-! ### Directional Convergence, Cauchyness, and Completeness -/

section Sequences

variable {X : Type*}

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ *forward-converges* to $l \in X$ with respect to $\rho$
if $\lim_{n \to \infty} \rho(l, x_n) = 0$. -/
@[expose]
def ForwardConvergesTo (ρ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ ρ l (x n)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.ForwardConvergesTo`. -/
lemma forwardConvergesTo_def (ρ : X → X → ℝ) (x : ℕ → X) (l : X) :
    ForwardConvergesTo ρ x l = Tendsto (fun n ↦ ρ l (x n)) atTop (𝓝 0) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.ForwardConvergesTo`. -/
@[grind =]
lemma forwardConvergesTo_iff {ρ : X → X → ℝ} {x : ℕ → X} {l : X} :
    ForwardConvergesTo ρ x l ↔ Tendsto (fun n ↦ ρ l (x n)) atTop (𝓝 0) := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ *backward-converges* to $l \in X$ with respect to $\rho$
if $\lim_{n \to \infty} \rho(x_n, l) = 0$. -/
@[expose]
def BackwardConvergesTo (ρ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ ρ (x n) l) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.BackwardConvergesTo`. -/
lemma backwardConvergesTo_def (ρ : X → X → ℝ) (x : ℕ → X) (l : X) :
    BackwardConvergesTo ρ x l = Tendsto (fun n ↦ ρ (x n) l) atTop (𝓝 0) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.BackwardConvergesTo`. -/
@[grind =]
lemma backwardConvergesTo_iff {ρ : X → X → ℝ} {x : ℕ → X} {l : X} :
    BackwardConvergesTo ρ x l ↔ Tendsto (fun n ↦ ρ (x n) l) atTop (𝓝 0) := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ *converges* (bidirectionally) to $l \in X$ with respect
to $\rho$ if it both forward-converges and backward-converges to $l$. -/
@[expose]
def ConvergesTo (ρ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  ForwardConvergesTo ρ x l ∧ BackwardConvergesTo ρ x l

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.ConvergesTo`. -/
lemma convergesTo_def (ρ : X → X → ℝ) (x : ℕ → X) (l : X) :
    ConvergesTo ρ x l = (ForwardConvergesTo ρ x l ∧ BackwardConvergesTo ρ x l) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {ρ : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo ρ x l ↔ ForwardConvergesTo ρ x l ∧ BackwardConvergesTo ρ x l := Iff.rfl

/-- $\varepsilon$-$N$ characterization of forward convergence in a quasi-rectangular $b$-metric
space. -/
theorem IsQuasiRectBMetric.forwardConvergesTo_iff_eps {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} {l : X} :
    ForwardConvergesTo ρ x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ρ l (x n) < ε := by
  rw [forwardConvergesTo_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg l (x n))] at hdist
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg l (x n))]
    exact hN n hn

/-- $\varepsilon$-$N$ characterization of backward convergence in a quasi-rectangular $b$-metric
space. -/
theorem IsQuasiRectBMetric.backwardConvergesTo_iff_eps {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} {l : X} :
    BackwardConvergesTo ρ x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ρ (x n) l < ε :=
  hρ.dual.forwardConvergesTo_iff_eps

/-- Shifting a sequence by $k$ steps preserves forward convergence. -/
theorem ForwardConvergesTo.shift {ρ : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ForwardConvergesTo ρ x l) (k : ℕ) :
    ForwardConvergesTo ρ (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- Every strictly monotone subsequence of a forward-convergent sequence forward-converges to the
same limit. -/
theorem ForwardConvergesTo.subseq {ρ : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ForwardConvergesTo ρ x l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ForwardConvergesTo ρ (fun k ↦ x (φ k)) l :=
  hx.comp hφ.tendsto_atTop

/-- Shifting a sequence by $k$ steps preserves backward convergence. -/
theorem BackwardConvergesTo.shift {ρ : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : BackwardConvergesTo ρ x l) (k : ℕ) :
    BackwardConvergesTo ρ (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- Every strictly monotone subsequence of a backward-convergent sequence backward-converges to the
same limit. -/
theorem BackwardConvergesTo.subseq {ρ : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : BackwardConvergesTo ρ x l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    BackwardConvergesTo ρ (fun k ↦ x (φ k)) l :=
  hx.comp hφ.tendsto_atTop

/-- Shifting a sequence by $k$ steps preserves bidirectional convergence. -/
theorem ConvergesTo.shift {ρ : X → X → ℝ} {x : ℕ → X} {l : X} (hx : ConvergesTo ρ x l) (k : ℕ) :
    ConvergesTo ρ (fun n ↦ x (n + k)) l :=
  ⟨hx.1.shift k, hx.2.shift k⟩

/-- Every strictly monotone subsequence of a bidirectionally convergent sequence converges
bidirectionally to the same limit. -/
theorem ConvergesTo.subseq {ρ : X → X → ℝ} {x : ℕ → X} {l : X} (hx : ConvergesTo ρ x l)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ConvergesTo ρ (fun k ↦ x (φ k)) l :=
  ⟨hx.1.subseq hφ, hx.2.subseq hφ⟩

/-- Every constant sequence converges bidirectionally to its constant value in a quasi-rectangular
$b$-metric space. -/
theorem IsQuasiRectBMetric.convergesTo_const {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) (c : X) : ConvergesTo ρ (fun _ ↦ c) c := by
  refine ⟨?_, ?_⟩ <;> simp [forwardConvergesTo_iff, backwardConvergesTo_iff, hρ.self c]

/-- Any sequence eventually equal to $l$ converges bidirectionally to $l$ in a quasi-rectangular
$b$-metric space. -/
theorem IsQuasiRectBMetric.convergesTo_of_eventually_eq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} {l : X} (hx : ∀ᶠ n in atTop, x n = l) :
    ConvergesTo ρ x l :=
  ⟨(hρ.convergesTo_const l).1.congr' (hx.mono fun _ hn ↦ congrArg (ρ l ·) hn.symm),
    (hρ.convergesTo_const l).2.congr' (hx.mono fun _ hn ↦ congrArg (ρ · l) hn.symm)⟩

/-- On a metric space, `PaperLib.QuasiRectBMetric.ConvergesTo dist x l` agrees with standard
topological convergence `Tendsto x atTop (𝓝 l)`. -/
@[simp]
theorem convergesTo_dist_iff [MetricSpace X] {x : ℕ → X} {l : X} :
    ConvergesTo (dist : X → X → ℝ) x l ↔ Tendsto x atTop (𝓝 l) := by
  rw [convergesTo_iff, forwardConvergesTo_iff, backwardConvergesTo_iff]
  have hcomm : (fun n ↦ dist l (x n)) = fun n ↦ dist (x n) l :=
    funext fun n ↦ dist_comm l (x n)
  rw [hcomm, and_self, ← tendsto_iff_dist_tendsto_zero]

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *forward-Cauchy* with respect to $\rho$ if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\rho(x_n, x_m) < \varepsilon$ for all
$N \le n \le m$. -/
@[expose]
def ForwardCauchySeq (ρ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x n) (x m) < ε

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.ForwardCauchySeq`. -/
lemma forwardCauchySeq_def (ρ : X → X → ℝ) (x : ℕ → X) :
    ForwardCauchySeq ρ x =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x n) (x m) < ε) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.ForwardCauchySeq`. -/
@[grind =]
lemma forwardCauchySeq_iff {ρ : X → X → ℝ} {x : ℕ → X} :
    ForwardCauchySeq ρ x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x n) (x m) < ε := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *backward-Cauchy* with respect to $\rho$ if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\rho(x_m, x_n) < \varepsilon$ for all
$N \le n \le m$. -/
@[expose]
def BackwardCauchySeq (ρ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x m) (x n) < ε

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.BackwardCauchySeq`. -/
lemma backwardCauchySeq_def (ρ : X → X → ℝ) (x : ℕ → X) :
    BackwardCauchySeq ρ x =
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x m) (x n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.BackwardCauchySeq`. -/
@[grind =]
lemma backwardCauchySeq_iff {ρ : X → X → ℝ} {x : ℕ → X} :
    BackwardCauchySeq ρ x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m → ρ (x m) (x n) < ε := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *(two-sided) Cauchy* with respect to $\rho$ if for
every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\rho(x_m, x_n) < \varepsilon$
for all $m, n \ge N$. -/
@[expose]
def IsCauchySeq (ρ : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ρ (x m) (x n) < ε

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (ρ : X → X → ℝ) (x : ℕ → X) :
    IsCauchySeq ρ x = (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ρ (x m) (x n) < ε) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {ρ : X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq ρ x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ρ (x m) (x n) < ε := Iff.rfl

/-- A sequence is two-sided Cauchy if and only if it is both forward-Cauchy and backward-Cauchy. -/
theorem isCauchySeq_iff_forward_and_backward {ρ : X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq ρ x ↔ ForwardCauchySeq ρ x ∧ BackwardCauchySeq ρ x := by
  constructor
  · intro hx
    exact ⟨fun ε hε ↦ let ⟨N, hN⟩ := hx ε hε; ⟨N, fun m n hn hnm ↦ hN n m hn (hn.trans hnm)⟩,
      fun ε hε ↦ let ⟨N, hN⟩ := hx ε hε; ⟨N, fun m n hn hnm ↦ hN m n (hn.trans hnm) hn⟩⟩
  · rintro ⟨hf, hb⟩ ε hε
    rcases hf ε hε with ⟨N₁, hN₁⟩
    rcases hb ε hε with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hN₁ n m ((le_max_left N₁ N₂).trans hm) hmn
    · exact hN₂ m n ((le_max_right N₁ N₂).trans hn) hnm

/-- Shifting a forward-Cauchy sequence preserves forward-Cauchyness. -/
theorem ForwardCauchySeq.shift {ρ : X → X → ℝ} {x : ℕ → X} (hx : ForwardCauchySeq ρ x) (k : ℕ) :
    ForwardCauchySeq ρ (fun n ↦ x (n + k)) := fun ε hε ↦
  let ⟨N, hN⟩ := hx ε hε
  ⟨N, fun m n hn hnm ↦
    hN (m + k) (n + k) (hn.trans (Nat.le_add_right n k)) (Nat.add_le_add_right hnm k)⟩

/-- Every strictly monotone subsequence of a forward-Cauchy sequence is forward-Cauchy. -/
theorem ForwardCauchySeq.subseq {ρ : X → X → ℝ} {x : ℕ → X} (hx : ForwardCauchySeq ρ x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ForwardCauchySeq ρ (fun k ↦ x (φ k)) := fun ε hε ↦
  let ⟨N, hN⟩ := hx ε hε
  ⟨N, fun m n hn hnm ↦ hN (φ m) (φ n) (hn.trans (hφ.id_le n)) (hφ.monotone hnm)⟩

/-- Shifting a backward-Cauchy sequence preserves backward-Cauchyness. -/
theorem BackwardCauchySeq.shift {ρ : X → X → ℝ} {x : ℕ → X} (hx : BackwardCauchySeq ρ x) (k : ℕ) :
    BackwardCauchySeq ρ (fun n ↦ x (n + k)) := fun ε hε ↦
  let ⟨N, hN⟩ := hx ε hε
  ⟨N, fun m n hn hnm ↦
    hN (m + k) (n + k) (hn.trans (Nat.le_add_right n k)) (Nat.add_le_add_right hnm k)⟩

/-- Every strictly monotone subsequence of a backward-Cauchy sequence is backward-Cauchy. -/
theorem BackwardCauchySeq.subseq {ρ : X → X → ℝ} {x : ℕ → X} (hx : BackwardCauchySeq ρ x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : BackwardCauchySeq ρ (fun k ↦ x (φ k)) := fun ε hε ↦
  let ⟨N, hN⟩ := hx ε hε
  ⟨N, fun m n hn hnm ↦ hN (φ m) (φ n) (hn.trans (hφ.id_le n)) (hφ.monotone hnm)⟩

/-- Shifting a two-sided Cauchy sequence preserves Cauchyness. -/
theorem IsCauchySeq.shift {ρ : X → X → ℝ} {x : ℕ → X} (hx : IsCauchySeq ρ x) (k : ℕ) :
    IsCauchySeq ρ (fun n ↦ x (n + k)) :=
  isCauchySeq_iff_forward_and_backward.mpr
    ⟨(isCauchySeq_iff_forward_and_backward.mp hx).1.shift k,
      (isCauchySeq_iff_forward_and_backward.mp hx).2.shift k⟩

/-- Every strictly monotone subsequence of a two-sided Cauchy sequence is two-sided Cauchy. -/
theorem IsCauchySeq.subseq {ρ : X → X → ℝ} {x : ℕ → X} (hx : IsCauchySeq ρ x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsCauchySeq ρ (fun k ↦ x (φ k)) :=
  isCauchySeq_iff_forward_and_backward.mpr
    ⟨(isCauchySeq_iff_forward_and_backward.mp hx).1.subseq hφ,
      (isCauchySeq_iff_forward_and_backward.mp hx).2.subseq hφ⟩

/-- Every constant sequence in a quasi-rectangular $b$-metric space is Cauchy. -/
theorem IsQuasiRectBMetric.isCauchySeq_const {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) (c : X) : IsCauchySeq ρ (fun _ ↦ c) :=
  fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [hρ.self c] using hε⟩

/-- Adjacent forward distances $\rho(x_n, x_{n+1})$ tend to $0$ along a forward-Cauchy sequence. -/
theorem IsQuasiRectBMetric.tendsto_succ_forward_of_forwardCauchySeq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hx : ForwardCauchySeq ρ x) :
    Tendsto (fun n ↦ ρ (x n) (x (n + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg _ _)]
  exact hN (n + 1) n hn (Nat.le_succ n)

/-- Adjacent backward distances $\rho(x_{n+1}, x_n)$ tend to $0$ along a backward-Cauchy
sequence. -/
theorem IsQuasiRectBMetric.tendsto_succ_backward_of_backwardCauchySeq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hx : BackwardCauchySeq ρ x) :
    Tendsto (fun n ↦ ρ (x (n + 1)) (x n)) atTop (𝓝 0) :=
  hρ.dual.tendsto_succ_forward_of_forwardCauchySeq hx

/-- On a metric space, `PaperLib.QuasiRectBMetric.IsCauchySeq dist x` agrees with `CauchySeq x`. -/
@[simp]
theorem isCauchySeq_dist_iff [MetricSpace X] {x : ℕ → X} :
    IsCauchySeq (dist : X → X → ℝ) x ↔ CauchySeq x := by
  rw [Metric.cauchySeq_iff, isCauchySeq_iff]
  exact ⟨fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm n hn ↦ hN m n hm hn⟩,
    fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m n hm hn ↦ hN m hm n hn⟩⟩

/-- A quasi-rectangular $b$-metric space $(X, \rho)$ is *bicomplete* if every forward-Cauchy
sequence forward-converges and every backward-Cauchy sequence backward-converges. -/
@[expose]
def IsBicomplete (ρ : X → X → ℝ) : Prop :=
  (∀ x : ℕ → X, ForwardCauchySeq ρ x → ∃ l, ForwardConvergesTo ρ x l) ∧
    (∀ x : ℕ → X, BackwardCauchySeq ρ x → ∃ l, BackwardConvergesTo ρ x l)

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsBicomplete`. -/
lemma isBicomplete_def (ρ : X → X → ℝ) :
    IsBicomplete ρ =
      ((∀ x : ℕ → X, ForwardCauchySeq ρ x → ∃ l, ForwardConvergesTo ρ x l) ∧
        (∀ x : ℕ → X, BackwardCauchySeq ρ x → ∃ l, BackwardConvergesTo ρ x l)) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsBicomplete`. -/
@[grind =]
lemma isBicomplete_iff {ρ : X → X → ℝ} :
    IsBicomplete ρ ↔
      (∀ x : ℕ → X, ForwardCauchySeq ρ x → ∃ l, ForwardConvergesTo ρ x l) ∧
        (∀ x : ℕ → X, BackwardCauchySeq ρ x → ∃ l, BackwardConvergesTo ρ x l) := Iff.rfl

/-- A quasi-rectangular $b$-metric space $(X, \rho)$ is *complete* if every two-sided Cauchy
sequence converges bidirectionally to some limit in $X$. -/
@[expose]
def IsComplete (ρ : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq ρ x → ∃ l : X, ConvergesTo ρ x l

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsComplete`. -/
lemma isComplete_def (ρ : X → X → ℝ) :
    IsComplete ρ = (∀ x : ℕ → X, IsCauchySeq ρ x → ∃ l : X, ConvergesTo ρ x l) := rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {ρ : X → X → ℝ} :
    IsComplete ρ ↔ ∀ x : ℕ → X, IsCauchySeq ρ x → ∃ l : X, ConvergesTo ρ x l := Iff.rfl

/-- On a metric space, `PaperLib.QuasiRectBMetric.IsComplete dist` agrees with `CompleteSpace X`. -/
@[simp]
theorem isComplete_dist_iff [MetricSpace X] :
    IsComplete (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    rcases h x (isCauchySeq_dist_iff.mpr hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_iff.mp hl⟩
  · intro h x hx
    have : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete (isCauchySeq_dist_iff.mp hx) with ⟨l, hl⟩
    exact ⟨l, convergesTo_dist_iff.mpr hl⟩

private lemma eventually_ne_of_injective {x : ℕ → X} (hinj : Function.Injective x) (a : X) :
    ∀ᶠ n in atTop, x n ≠ a := by
  by_cases hex : ∃ k, x k = a
  · rcases hex with ⟨k, rfl⟩
    exact eventually_atTop.mpr ⟨k + 1, fun n hn hnk ↦ by have := hinj hnk; omega⟩
  · push Not at hex
    exact Eventually.of_forall hex

/-- Along an injective sequence that is either forward-Cauchy or backward-Cauchy in a
quasi-rectangular $b$-metric space, any forward limit and backward limit must coincide. -/
theorem IsQuasiRectBMetric.eq_of_forwardConvergesTo_of_backwardConvergesTo {s : ℝ}
    {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hinj : Function.Injective x)
    (hc : ForwardCauchySeq ρ x ∨ BackwardCauchySeq ρ x) {a b : X}
    (ha : ForwardConvergesTo ρ x a) (hb : BackwardConvergesTo ρ x b) : a = b := by
  by_contra hab
  have hpos : 0 < ρ a b := hρ.pos_of_ne hab
  have hε : 0 < ρ a b / (4 * s) := div_pos hpos (mul_pos (by norm_num) hρ.pos)
  rcases (hρ.forwardConvergesTo_iff_eps.mp ha) _ hε with ⟨N₁, hN₁⟩
  rcases (hρ.backwardConvergesTo_iff_eps.mp hb) _ hε with ⟨N₂, hN₂⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj a) with ⟨N₃, hN₃⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hinj b) with ⟨N₄, hN₄⟩
  have hbound : ∃ n m, max (max N₁ N₂) (max N₃ N₄) ≤ n ∧ n < m ∧
      (ρ (x n) (x m) < ρ a b / (4 * s) ∨ ρ (x m) (x n) < ρ a b / (4 * s)) := by
    rcases hc with hf | hb'
    · rcases hf _ hε with ⟨N₅, hN₅⟩
      let n := max (max (max N₁ N₂) (max N₃ N₄)) N₅
      exact ⟨n, n + 1, le_max_left _ _, Nat.lt_succ_self n,
        Or.inl (hN₅ (n + 1) n (le_max_right _ _) (Nat.le_succ n))⟩
    · rcases hb' _ hε with ⟨N₅, hN₅⟩
      let n := max (max (max N₁ N₂) (max N₃ N₄)) N₅
      exact ⟨n, n + 1, le_max_left _ _, Nat.lt_succ_self n,
        Or.inr (hN₅ (n + 1) n (le_max_right _ _) (Nat.le_succ n))⟩
  rcases hbound with ⟨n, m, hnm_ge, hnm_lt, hstep⟩
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hnm_ge
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hnm_ge
  have hn3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnm_ge
  have hn4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnm_ge
  have hm1 : N₁ ≤ m := hn1.trans hnm_lt.le
  have hm2 : N₂ ≤ m := hn2.trans hnm_lt.le
  have hm3 : N₃ ≤ m := hn3.trans hnm_lt.le
  have hm4 : N₄ ≤ m := hn4.trans hnm_lt.le
  have hne : x n ≠ x m := fun heq ↦ by have := hinj heq; omega
  have hbound_val : ρ a b < (3 / 4 : ℝ) * ρ a b := by
    rcases hstep with hfwd | hbwd
    · have hrect := hρ.rect (hN₃ n hn3) (hN₄ n hn4) (hN₃ m hm3) (hN₄ m hm4) hne
      have hsum : ρ a (x n) + ρ (x n) (x m) + ρ (x m) b < 3 * (ρ a b / (4 * s)) := by
        linarith [hN₁ n hn1, hfwd, hN₂ m hm2]
      have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
      have hsne : s ≠ 0 := hρ.pos.ne'
      have heq : s * (3 * (ρ a b / (4 * s))) = (3 / 4 : ℝ) * ρ a b := by
        field_simp [hsne]
      linarith
    · have hrect := hρ.rect (hN₃ m hm3) (hN₄ m hm4) (hN₃ n hn3) (hN₄ n hn4) hne.symm
      have hsum : ρ a (x m) + ρ (x m) (x n) + ρ (x n) b < 3 * (ρ a b / (4 * s)) := by
        linarith [hN₁ m hm1, hbwd, hN₂ n hn2]
      have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
      have hsne : s ≠ 0 := hρ.pos.ne'
      have heq : s * (3 * (ρ a b / (4 * s))) = (3 / 4 : ℝ) * ρ a b := by
        field_simp [hsne]
      linarith
  linarith

/-- Along any two-sided Cauchy sequence in a quasi-rectangular $b$-metric space (without assuming
injectivity), any forward limit and backward limit must coincide. -/
theorem IsQuasiRectBMetric.eq_of_forwardConvergesTo_of_backwardConvergesTo_of_isCauchySeq {s : ℝ}
    {ρ : X → X → ℝ} (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hc : IsCauchySeq ρ x)
    {a b : X} (ha : ForwardConvergesTo ρ x a) (hb : BackwardConvergesTo ρ x b) : a = b := by
  by_contra hab
  have hpos : 0 < ρ a b := hρ.pos_of_ne hab
  by_cases hfa : ∃ᶠ n in atTop, x n = a
  · rcases (hρ.backwardConvergesTo_iff_eps.mp hb) (ρ a b) hpos with ⟨N, hN⟩
    rcases (frequently_atTop.mp hfa) N with ⟨n, _, hxn⟩
    have hlt := hN n (by assumption)
    rw [hxn] at hlt
    exact lt_irrefl _ hlt
  · by_cases hfb : ∃ᶠ n in atTop, x n = b
    · rcases (hρ.forwardConvergesTo_iff_eps.mp ha) (ρ a b) hpos with ⟨N, hN⟩
      rcases (frequently_atTop.mp hfb) N with ⟨n, _, hxn⟩
      have hlt := hN n (by assumption)
      rw [hxn] at hlt
      exact lt_irrefl _ hlt
    · rw [not_frequently, eventually_atTop] at hfa hfb
      rcases hfa with ⟨N₁, hN₁⟩
      rcases hfb with ⟨N₂, hN₂⟩
      have hε : 0 < ρ a b / (4 * s) := div_pos hpos (mul_pos (by norm_num) hρ.pos)
      rcases (hρ.forwardConvergesTo_iff_eps.mp ha) _ hε with ⟨N₃, hN₃⟩
      rcases (hρ.backwardConvergesTo_iff_eps.mp hb) _ hε with ⟨N₄, hN₄⟩
      rcases hc _ hε with ⟨N₅, hN₅⟩
      let N := max (max N₁ N₂) (max (max N₃ N₄) N₅)
      have hN1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      have hN2 : N₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
      have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hN4 : N₄ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hN5 : N₅ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
      have hex : ∃ m ≥ N, x m ≠ x N := by
        by_contra hconst
        push Not at hconst
        have hzero : ρ a (x N) = 0 := by
          refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (hρ.nonneg a (x N))
          rcases (hρ.forwardConvergesTo_iff_eps.mp ha) δ hδ with ⟨M, hM⟩
          have hlt := hM (max M N) (le_max_left M N)
          rw [hconst (max M N) (le_max_right M N)] at hlt
          linarith
        exact hN₁ N hN1 (hρ.eq_zero_iff.mp hzero).symm
      rcases hex with ⟨m, hm, hxm⟩
      have hm1 : N₁ ≤ m := hN1.trans hm
      have hm2 : N₂ ≤ m := hN2.trans hm
      have hm3 : N₃ ≤ m := hN3.trans hm
      have hm5 : N₅ ≤ m := hN5.trans hm
      have hrect := hρ.rect (hN₁ m hm1) (hN₂ m hm2) (hN₁ N hN1) (hN₂ N hN2) hxm
      have hsum : ρ a (x m) + ρ (x m) (x N) + ρ (x N) b < 3 * (ρ a b / (4 * s)) := by
        linarith [hN₃ m hm3, hN₅ m N hm5 hN5, hN₄ N hN4]
      have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
      have hsne : s ≠ 0 := hρ.pos.ne'
      have heq : s * (3 * (ρ a b / (4 * s))) = (3 / 4 : ℝ) * ρ a b := by
        field_simp [hsne]
      linarith

private lemma le_foldr_max_self (L : List ℕ) (M : ℕ) {a : ℕ} (ha : a ∈ L) :
    a ≤ L.foldr max M := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    rcases List.mem_cons.mp ha with rfl | haL
    · exact le_max_left _ _
    · exact (ih haL).trans (le_max_right _ _)

private lemma exists_strictMono_injective_of_eventually_ne {x : ℕ → X}
    (hev_ne : ∀ a : X, ∀ᶠ n in atTop, x n ≠ a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (fun k ↦ x (φ k)) := by
  have hnext : ∀ L : List ℕ, ∃ m : ℕ, ∀ a ∈ L, a < m ∧ x m ≠ x a := by
    intro L
    have hall : ∀ᶠ m in atTop, ∀ a ∈ L, x m ≠ x a := by
      induction L with
      | nil => simp
      | cons a L ih =>
        filter_upwards [hev_ne (x a), ih] with m hma hmL b hb
        rcases List.mem_cons.mp hb with rfl | hbL
        · exact hma
        · exact hmL b hbL
    rcases eventually_atTop.mp hall with ⟨M, hM⟩
    have hM_le : M ≤ L.foldr max M := by
      clear hall hM
      induction L with
      | nil => exact le_rfl
      | cons c L ih => exact ih.trans (le_max_right _ _)
    refine ⟨L.foldr max M + 1, fun a ha ↦
      ⟨Nat.lt_succ_of_le (le_foldr_max_self L M ha), hM _ (Nat.le_succ_of_le hM_le) a ha⟩⟩
  let build : ℕ → List ℕ :=
    Nat.rec [0] fun _ prev ↦ Classical.choose (hnext prev) :: prev
  have hbuild_nonempty : ∀ k : ℕ, build k ≠ [] := fun k ↦ by
    induction k with
    | zero => simp [build]
    | succ k _ => simp [build]
  let φ : ℕ → ℕ := fun k ↦ (build k).head (hbuild_nonempty k)
  have hhead_mem : ∀ k : ℕ, φ k ∈ build k := fun k ↦ List.head_mem (hbuild_nonempty k)
  have hbuild_mono : ∀ k : ℕ, build k ⊆ build (k + 1) := fun k a ha ↦
    List.mem_cons_of_mem _ ha
  have hbuild_le : ∀ i j : ℕ, i ≤ j → build i ⊆ build j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ h ↦ h
    | step _ ih => exact fun a ha ↦ hbuild_mono _ (ih ha)
  have hstep_prop : ∀ k : ℕ, ∀ a ∈ build k, a < φ (k + 1) ∧ x (φ (k + 1)) ≠ x a := by
    intro k a ha
    have hch := Classical.choose_spec (hnext (build k)) a ha
    simpa only [φ, build, List.head_cons] using hch
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep_prop k (φ k) (hhead_mem k)).1
  have hφ_inj : Function.Injective (fun k ↦ x (φ k)) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem : φ i ∈ build (j - 1) :=
        hbuild_le i (j - 1) (Nat.le_pred_of_lt hlt) (hhead_mem i)
      have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.zero_lt_of_lt hlt)
      have hne := (hstep_prop (j - 1) (φ i) hmem).2
      rw [hj_eq] at hne
      exact absurd hij.symm hne
    · rfl
    · have hmem : φ j ∈ build (i - 1) :=
        hbuild_le j (i - 1) (Nat.le_pred_of_lt hgt) (hhead_mem j)
      have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.zero_lt_of_lt hgt)
      have hne := (hstep_prop (i - 1) (φ j) hmem).2
      rw [hi_eq] at hne
      exact absurd hij hne
  exact ⟨φ, hφ_strict, hφ_inj⟩

private lemma isComplete_of_isBicomplete_tail {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hx : IsCauchySeq ρ x)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_inj : Function.Injective (fun k ↦ x (φ k)))
    {a : X} (ha_both : ConvergesTo ρ (fun k ↦ x (φ k)) a) :
    ForwardConvergesTo ρ x a := by
  refine hρ.forwardConvergesTo_iff_eps.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / (4 * s) := div_pos hε (mul_pos (by norm_num) hρ.pos)
  rcases hx _ hδ with ⟨N₁, hN₁⟩
  rcases (hρ.forwardConvergesTo_iff_eps.mp ha_both.1) _ hδ with ⟨K₁, hK₁⟩
  rcases eventually_atTop.mp (eventually_ne_of_injective hφ_inj a) with ⟨K₃, hK₃⟩
  let K := max K₁ (max K₃ N₁)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  by_cases hxa : x n = a
  · simpa only [hxa, hρ.self a] using hε
  · have hpick : ∃ k ≥ K, x (φ k) ≠ x n ∧ x (φ (k + 1)) ≠ x n := by
      by_cases h0 : x (φ K) = x n ∨ x (φ (K + 1)) = x n
      · refine ⟨K + 2, by omega, ?_, ?_⟩ <;> intro heq <;> rcases h0 with h0' | h0'
        · have := hφ_inj (heq.trans h0'.symm); omega
        · have := hφ_inj (heq.trans h0'.symm); omega
        · have := hφ_inj (heq.trans h0'.symm); omega
        · have := hφ_inj (heq.trans h0'.symm); omega
      · push Not at h0
        exact ⟨K, le_rfl, h0.1, h0.2⟩
    rcases hpick with ⟨k, hk, hkn, hk1n⟩
    have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk3 : K₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hkN1 : N₁ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hφk_N1 : N₁ ≤ φ k := hkN1.trans (hφ_mono.id_le k)
    have hφk1_N1 : N₁ ≤ φ (k + 1) := hφk_N1.trans (hφ_mono (Nat.lt_succ_self k)).le
    have hkk1 : x (φ k) ≠ x (φ (k + 1)) := fun heq ↦ by have := hφ_inj heq; omega
    have hrect := hρ.rect (hK₃ k hk3) hkn (hK₃ (k + 1) (hk3.trans (Nat.le_succ k))) hk1n hkk1
    have hsum : ρ a (x (φ k)) + ρ (x (φ k)) (x (φ (k + 1))) + ρ (x (φ (k + 1))) (x n) <
        3 * (ε / (4 * s)) := by
      linarith [hK₁ k hk1, hN₁ (φ k) (φ (k + 1)) hφk_N1 hφk1_N1,
        hN₁ (φ (k + 1)) n hφk1_N1 hn]
    have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
    have hsne : s ≠ 0 := hρ.pos.ne'
    have heq : s * (3 * (ε / (4 * s))) = (3 / 4 : ℝ) * ε := by field_simp [hsne]
    linarith

/-- Every bicomplete quasi-rectangular $b$-metric space is complete. -/
theorem IsQuasiRectBMetric.isComplete_of_isBicomplete {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) (hbi : IsBicomplete ρ) : IsComplete ρ := by
  intro x hx
  by_cases hfreq : ∃ a : X, ∃ᶠ n in atTop, x n = a
  · rcases hfreq with ⟨a, ha⟩
    refine ⟨a, hρ.forwardConvergesTo_iff_eps.mpr fun ε hε ↦ ?_,
      hρ.backwardConvergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
    · rcases hx ε hε with ⟨N, hN⟩
      rcases (frequently_atTop.mp ha) N with ⟨m, hm, hxm⟩
      exact ⟨N, fun n hn ↦ by simpa only [hxm] using hN m n hm hn⟩
    · rcases hx ε hε with ⟨N, hN⟩
      rcases (frequently_atTop.mp ha) N with ⟨m, hm, hxm⟩
      exact ⟨N, fun n hn ↦ by simpa only [hxm] using hN n m hn hm⟩
  · push Not at hfreq
    rcases exists_strictMono_injective_of_eventually_ne hfreq with ⟨φ, hφ_mono, hφ_inj⟩
    have hsub_cauchy : IsCauchySeq ρ (fun k ↦ x (φ k)) := hx.subseq hφ_mono
    have hsub_lr := isCauchySeq_iff_forward_and_backward.mp hsub_cauchy
    rcases hbi.1 (fun k ↦ x (φ k)) hsub_lr.1 with ⟨a, ha⟩
    rcases hbi.2 (fun k ↦ x (φ k)) hsub_lr.2 with ⟨b, hb⟩
    have hab : a = b :=
      hρ.eq_of_forwardConvergesTo_of_backwardConvergesTo hφ_inj (Or.inl hsub_lr.1) ha hb
    subst hab
    have hx_dual : IsCauchySeq (fun u v ↦ ρ v u) x := fun ε hε ↦ by
      rcases hx ε hε with ⟨N, hN⟩
      exact ⟨N, fun m n hm hn ↦ hN n m hn hm⟩
    exact ⟨a, isComplete_of_isBicomplete_tail hρ hx hφ_mono hφ_inj ⟨ha, hb⟩,
      isComplete_of_isBicomplete_tail hρ.dual hx_dual hφ_mono hφ_inj ⟨hb, ha⟩⟩

end Sequences

section BMetricBridges

variable {X : Type*}

/-- Every $b$-metric space with constant $s$ is a quasi-rectangular $b$-metric space with constant
$s^2$. -/
theorem isQuasiRectBMetric_sq_of_isBMetric {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) :
    IsQuasiRectBMetric (s ^ 2) d := by
  have hs1 : 1 ≤ s := hd.one_le
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hss2 : s ≤ s ^ 2 := by nlinarith
  refine ⟨hs2, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, fun x y u v _ _ _ _ _ ↦ ?_⟩
  have h1 : d x y ≤ s * (d x u + d u y) := hd.triangle x y u
  have h2 : d u y ≤ s * (d u v + d v y) := hd.triangle u y v
  have hdxu : 0 ≤ d x u := hd.nonneg x u
  nlinarith

/-- Every complete $b$-metric space is complete as a quasi-rectangular $b$-metric space. -/
theorem isComplete_of_bMetric {s : ℝ} {d : X → X → ℝ} (hc : BMetric.IsComplete d)
    (hd : BMetric.IsBMetric s d) : IsComplete d := by
  intro x hx
  have hcx : BMetric.IsCauchySeq d x := fun ε hε ↦ by
    rcases hx ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ hN m n hm hn⟩
  rcases hc x hcx with ⟨l, hl⟩
  refine ⟨l, ?_, hl⟩
  rw [forwardConvergesTo_iff]
  exact hl.congr fun n ↦ hd.symm (x n) l

end BMetricBridges

end PaperLib.QuasiRectBMetric

/-! ### Upstream Receiver Bridges -/

namespace PaperLib.RectangularMetric

section Bridges

variable {X : Type*}

/-- Every Branciari rectangular metric space is a quasi-rectangular $b$-metric space with constant
$s = 1$. -/
theorem IsRectangularMetric.isQuasiRectBMetric {d : X → X → ℝ} (hd : IsRectangularMetric d) :
    PaperLib.QuasiRectBMetric.IsQuasiRectBMetric 1 d :=
  ⟨le_rfl, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, fun _ _ _ _ hux huy hvx hvy huv ↦ by
    simpa only [one_mul] using hd.rect hux huy hvx hvy huv⟩

/-- Every complete Branciari rectangular metric space is complete as a quasi-rectangular
$b$-metric space. -/
theorem IsComplete.isComplete_qrb {d : X → X → ℝ} (hc : IsComplete d)
    (hd : IsRectangularMetric d) : PaperLib.QuasiRectBMetric.IsComplete d := by
  intro x hx
  have hcx : IsCauchySeq d x := fun ε hε ↦ by
    rcases hx ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ hN m n hm hn⟩
  rcases hc x hcx with ⟨l, hl⟩
  refine ⟨l, ?_, hl⟩
  rw [PaperLib.QuasiRectBMetric.forwardConvergesTo_iff]
  exact hl.congr fun n ↦ hd.symm (x n) l

end Bridges

end PaperLib.RectangularMetric
