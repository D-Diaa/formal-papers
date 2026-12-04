/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.EuclideanConfiguration.Defs
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.MeasureTheory.EuclideanConfiguration.Basic
import PaperLib.Meta.Megatheorem

/-!
# Ziegler's Large-Scale Euclidean Configuration Theorem

Canonical statement of Tamar Ziegler's large-scale Euclidean configuration theorem
(`PaperLib.MeasureTheory.ziegler_large_scale_configurations`, declared via `megatheorem`) for
subsets of $\mathbb{R}^d$ ($d \ge 2$) of positive upper Lebesgue density, together with its proved
`@[megatheorem_corollary]` consequences removing the closedness/measurability hypothesis via
topological closure and specializing to isometric equivalences and indexed $k$-point configurations.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module also develops
an unconditional proper closed half-space base case (`PaperLib.MeasureTheory.upperHalfSpace`),
verifies joint-hypothesis non-vacuity on a proper closed subset of $\mathbb{R}^2$ and a
non-degenerate triangle, and establishes explicit sharpness counterexamples showing that none of
$d \ge 2$, positive upper Lebesgue density, or finiteness of $V$ can be dropped.

All declarations below live in `PaperLib.MeasureTheory`:

## Main definitions

- `upperHalfSpace`: closed upper coordinate half-space $H_d^+$ in $\mathbb{R}^d$.

## Main results

- `ziegler_large_scale_configurations` (`megatheorem`): Ziegler's theorem for closed subsets
  $E \subset \mathbb{R}^d$ ($d \ge 2$) of positive upper Lebesgue density.
- `exists_congruent_smul_subset_thickening_of_hasPositiveUpperLebesgueDensity`
  (`@[megatheorem_corollary]`): closure-free form for arbitrary subsets $E \subset \mathbb{R}^d$
  ($d \ge 2$) of positive upper Lebesgue density.
- `exists_isometryEquiv_smul_subset_thickening` (`@[megatheorem_corollary]`): global isometric
  equivalence form $f(l V) \subseteq E_\delta$.
- `exists_congruent_origin_configuration_in_thickening` (`@[megatheorem_corollary]`):
  origin-anchored configuration form $V = \{0, v_1, \dots, v_{k-1}\}$.
- `isClosed_upperHalfSpace`, `upperHalfSpace_ne_univ`,
  `hasPositiveUpperLebesgueDensity_upperHalfSpace`, `ziegler_upperHalfSpace`,
  `ziegler_joint_hypotheses_nonempty`: proper closed half-space base case and joint-hypothesis
  non-vacuity under standard Lean axioms.
- `not_ziegler_dim_one`, `not_ziegler_without_positive_density`,
  `not_ziegler_without_finite_config`: hypothesis-sharpness counterexamples under standard Lean
  axioms.

## References

- T. Ziegler, *Nilfactors of $\mathbb{R}^m$ and configurations in sets of positive upper density
  in $\mathbb{R}^m$*, J. Anal. Math. **99** (2006), no. 1, 249–266, Theorem 1.1,
  `doi:10.1007/bf02789447`.
- H. Furstenberg, Y. Katznelson, and B. Weiss, *Ergodic theory and configurations in sets of
  positive density*, Mathematics of Ramsey Theory, Algorithms and Combinatorics **5**, Springer,
  1990, 184–198, `doi:10.1007/978-3-642-72905-8_13`.
- P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge Studies in Advanced Mathematics
  **150**, Cambridge University Press, 2015, `doi:10.1017/cbo9781316227619`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Ziegler's Pillar Theorem and Closure-Free Corollaries -/

section PillarAndCorollaries

/-- **Ziegler's large-scale Euclidean configuration theorem** (T. Ziegler, *Nilfactors of
$\mathbb{R}^m$ and configurations in sets of positive upper density in $\mathbb{R}^m$*,
*J. Anal. Math.* **99** (2006), no. 1, 249–266, Theorem 1.1, `doi:10.1007/bf02789447`): for every
dimension $d \ge 2$, every closed subset $E \subset \mathbb{R}^d$ of positive upper Lebesgue
density, and every finite point configuration $V \subset \mathbb{R}^d$, there exists a threshold
scale $l_0 > 0$ such that for every $l > l_0$ and every $\delta > 0$, the open
$\delta$-neighborhood `Metric.thickening δ E` contains a subset $S$ Euclidean congruent to $l V$. -/
megatheorem ziegler_large_scale_configurations
    {d : ℕ} (hd : 2 ≤ d) {E : Set (EuclideanSpace ℝ (Fin d))} (hE_closed : IsClosed E)
    (hE_dens : HasPositiveUpperLebesgueDensity d E)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ Metric.thickening δ E ∧
          EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V)

/-- **Closure-free Ziegler theorem**: for every $d \ge 2$, every subset $E \subset \mathbb{R}^d$
(not assumed closed or measurable) of positive upper Lebesgue density, and every finite subset
$V \subset \mathbb{R}^d$, there exists $l_0 > 0$ such that for all $l > l_0$ and $\delta > 0$,
`Metric.thickening δ E` contains a subset Euclidean congruent to $l V$. -/
@[megatheorem_corollary]
theorem exists_congruent_smul_subset_thickening_of_hasPositiveUpperLebesgueDensity
    {d : ℕ} (hd : 2 ≤ d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_dens : HasPositiveUpperLebesgueDensity d E)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S ⊆ Metric.thickening δ E ∧
          EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  obtain ⟨l₀, hl₀, hscale⟩ :=
    ziegler_large_scale_configurations hd isClosed_closure hE_dens.closure hV
  refine ⟨l₀, hl₀, fun l hl δ hδ ↦ ?_⟩
  obtain ⟨S, hS_sub, hcong⟩ := hscale l hl δ hδ
  rw [Metric.thickening_closure] at hS_sub
  exact ⟨S, hS_sub, hcong⟩

/-- Global isometric-equivalence form of Ziegler's theorem: for $d \ge 2$, $E \subset \mathbb{R}^d$
of positive upper Lebesgue density, and finite $V \subset \mathbb{R}^d$, there exists $l_0 > 0$
such that for all $l > l_0$ and $\delta > 0$, some global isometric equivalence $f$ of
$\mathbb{R}^d$ maps $l V$ into `Metric.thickening δ E`. -/
@[megatheorem_corollary]
theorem exists_isometryEquiv_smul_subset_thickening
    {d : ℕ} (hd : 2 ≤ d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_dens : HasPositiveUpperLebesgueDensity d E)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : V.Finite) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
      ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        f '' ((l • ·) '' V) ⊆ Metric.thickening δ E := by
  obtain ⟨l₀, hl₀, hscale⟩ :=
    exists_congruent_smul_subset_thickening_of_hasPositiveUpperLebesgueDensity hd hE_dens hV
  refine ⟨l₀, hl₀, fun l hl δ hδ ↦ ?_⟩
  obtain ⟨S, hS_sub, hcong⟩ := hscale l hl δ hδ
  obtain ⟨f, rfl⟩ := EuclideanGeometry.isEuclideanCongruent_iff.mp hcong.symm
  exact ⟨f, hS_sub⟩

/-- Origin-anchored indexed configuration form of Ziegler's theorem: for $d \ge 2$, $k \ge 1$,
$E \subset \mathbb{R}^d$ of positive upper Lebesgue density, and
$v : \mathrm{Fin}\ (k - 1) \to \mathbb{R}^d$, setting $V = \{0\} \cup \mathrm{range}(v)$ yields
$l_0 > 0$ such that for every $l > l_0$ and $\delta > 0$, there exists an indexed $k$-tuple
$x : \mathrm{Fin}\ k \to \mathbb{R}^d$ with $\mathrm{range}(x) \subseteq
\mathrm{thickening}\ \delta\ E$ and $\mathrm{range}(x)$ Euclidean congruent to $l V$. -/
@[megatheorem_corollary]
theorem exists_congruent_origin_configuration_in_thickening
    {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE_dens : HasPositiveUpperLebesgueDensity d E)
    (v : Fin (k - 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
      ∃ x : Fin k → EuclideanSpace ℝ (Fin d),
        Set.range x ⊆ Metric.thickening δ E ∧
          EuclideanGeometry.IsEuclideanCongruent (Set.range x)
            ((l • ·) '' insert (0 : EuclideanSpace ℝ (Fin d)) (Set.range v)) := by
  obtain ⟨l₀, hl₀, hscale⟩ := exists_isometryEquiv_smul_subset_thickening hd hE_dens
    ((Set.finite_range v).insert (0 : EuclideanSpace ℝ (Fin d)))
  refine ⟨l₀, hl₀, fun l hl δ hδ ↦ ?_⟩
  obtain ⟨f, hf_sub⟩ := hscale l hl δ hδ
  let x : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : i.val = 0 then f 0 else f (l • v ⟨i.val - 1, by omega⟩)
  have hrange : Set.range x =
      f '' ((l • ·) '' insert (0 : EuclideanSpace ℝ (Fin d)) (Set.range v)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val = 0
      · simp only [x, hi, ↓reduceDIte]
        exact ⟨0, ⟨0, Set.mem_insert 0 _, smul_zero l⟩, rfl⟩
      · simp only [x, hi, ↓reduceDIte]
        exact ⟨l • v ⟨i.val - 1, by omega⟩,
          ⟨v ⟨i.val - 1, by omega⟩, Set.mem_insert_of_mem 0 ⟨_, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rcases hw with rfl | ⟨j, rfl⟩
      · refine ⟨⟨0, hk⟩, ?_⟩
        simp [x]
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        simp [x]
  refine ⟨x, hrange ▸ hf_sub, ?_⟩
  rw [hrange, EuclideanGeometry.isEuclideanCongruent_iff]
  exact ⟨f.symm, f.symm_image_image _⟩

end PillarAndCorollaries

/-! ### Unconditional Half-Space Base Case, Joint Non-Vacuity, and Sharpness Witnesses -/

section BaseAndSharpness

/-- Closed upper coordinate half-space
$H_d^+ = \{x \in \mathbb{R}^d \mid i = 0 \implies x_i \ge 0\}$ in $\mathbb{R}^d$. -/
@[expose] def upperHalfSpace (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, i.val = 0 → 0 ≤ x i}

/-- Membership characterization for `PaperLib.MeasureTheory.upperHalfSpace`. -/
theorem mem_upperHalfSpace_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ upperHalfSpace d ↔ ∀ i : Fin d, i.val = 0 → 0 ≤ x i :=
  Iff.rfl

/-- `upperHalfSpace d` is closed in $\mathbb{R}^d$ for every dimension $d \in \mathbb{N}$. -/
theorem isClosed_upperHalfSpace (d : ℕ) : IsClosed (upperHalfSpace d) := by
  have heq : upperHalfSpace d =
      ⋂ i : Fin d, ⋂ _ : i.val = 0, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} := by
    ext x
    simp [upperHalfSpace]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- For every $d \ge 1$, `upperHalfSpace d` is a proper subset of $\mathbb{R}^d$. -/
theorem upperHalfSpace_ne_univ {d : ℕ} (hd : 1 ≤ d) :
    upperHalfSpace d ≠ Set.univ := by
  intro h
  let x : EuclideanSpace ℝ (Fin d) := -(EuclideanSpace.single ⟨0, hd⟩ 1)
  have hx : x ∈ upperHalfSpace d := by
    rw [h]
    exact Set.mem_univ x
  have hle : (0 : ℝ) ≤ x ⟨0, hd⟩ := hx ⟨0, hd⟩ rfl
  simp only [x, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte, Left.nonneg_neg_iff] at hle
  linarith

/-- For every $d \ge 1$, `upperHalfSpace d` has positive upper Lebesgue density
($\overline{d}(H_d^+) \ge 1 / 2 > 0$). -/
theorem hasPositiveUpperLebesgueDensity_upperHalfSpace {d : ℕ} (hd : 1 ≤ d) :
    HasPositiveUpperLebesgueDensity d (upperHalfSpace d) := by
  rw [hasPositiveUpperLebesgueDensity_iff, upperLebesgueDensity_def]
  let box : ℝ → Set (Fin d → ℝ) := fun R ↦
    Set.univ.pi fun i : Fin d ↦ if i.val = 0 then Set.Icc 0 R else Set.Icc (-R) R
  have hbox_meas : ∀ R : ℝ, MeasurableSet (box R) := fun R ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  have hev : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal (1 / 2) ≤
        volume (upperHalfSpace d ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 ≤ R := by linarith
    let B : Set (EuclideanSpace ℝ (Fin d)) := WithLp.ofLp ⁻¹' box R
    have hB_sub : B ⊆ upperHalfSpace d ∩ closedCube d R := by
      intro x hx
      refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
      · have hxi := hx i trivial
        simp only [hi, ↓reduceIte, Set.mem_Icc] at hxi
        exact hxi.1
      · have hxi := hx i trivial
        dsimp only at hxi
        split_ifs at hxi
        · exact ⟨by linarith [hxi.1], hxi.2⟩
        · exact hxi
    have hB_vol : volume B = ENNReal.ofReal ((1 / 2 : ℝ) * (2 * R) ^ d) := by
      rw [show B = WithLp.ofLp ⁻¹' box R from rfl,
        (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (hbox_meas R).nullMeasurableSet,
        volume_pi_pi]
      have hfactor : ∀ i : Fin d,
          volume (if i.val = 0 then Set.Icc 0 R else Set.Icc (-R) R) =
            if i.val = 0 then ENNReal.ofReal R else ENNReal.ofReal (2 * R) := fun i ↦ by
        split_ifs
        · simp [Real.volume_Icc, sub_zero]
        · simp [Real.volume_Icc, sub_neg_eq_add, two_mul]
      simp_rw [hfactor]
      have hi0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ hi0]
      simp only [↓reduceIte]
      have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
          (if i.val = 0 then ENNReal.ofReal R else ENNReal.ofReal (2 * R)) =
            ENNReal.ofReal (2 * R) := by
        intro i hi
        have hne : i ≠ ⟨0, hd⟩ := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp [hval]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem hi0,
        Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hR0]
      have hpow : R * (2 * R) ^ (d - 1) = (1 / 2 : ℝ) * (2 * R) ^ d := by
        cases d with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ']
          ring
      rw [hpow]
    have hvol_le : ENNReal.ofReal ((1 / 2 : ℝ) * (2 * R) ^ d) ≤
        volume (upperHalfSpace d ∩ closedCube d R) :=
      hB_vol ▸ measure_mono hB_sub
    have hden_pos : 0 < (2 * R) ^ d := by positivity
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hden_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num)]
    exact hvol_le
  have hlim : ENNReal.ofReal (1 / 2) ≤ Filter.limsup
      (fun R : ℝ ↦ volume (upperHalfSpace d ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d))
      atTop :=
    Filter.le_limsup_of_frequently_le hev.frequently
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hlim

/-- Unconditional proper-subset base case under standard Lean axioms: for every dimension
$d \in \mathbb{N}$, every finite subset $V \subset \mathbb{R}^d$, every scale $l \in \mathbb{R}$,
and every $\delta > 0$, `Metric.thickening δ (upperHalfSpace d)` contains a subset $S$ Euclidean
congruent to $l V$. -/
theorem ziegler_upperHalfSpace (d : ℕ) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : V.Finite) (l : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S ⊆ Metric.thickening δ (upperHalfSpace d) ∧
        EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  classical
  cases d with
  | zero =>
    refine ⟨(l • ·) '' V, fun x _ ↦ ?_, EuclideanGeometry.IsEuclideanCongruent.refl _⟩
    exact Metric.self_subset_thickening hδ (upperHalfSpace 0) fun i _ ↦ False.elim (Fin.elim0 i)
  | succ m =>
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    let c : ℝ := 1 + ∑ v ∈ hV.toFinset, |l * v 0|
    let t : EuclideanSpace ℝ (Fin (m + 1)) := c • e₀
    let f : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (m + 1)) :=
      IsometryEquiv.vaddConst t
    refine ⟨f '' ((l • ·) '' V), ?_, ⟨f.symm, f.symm_image_image _⟩⟩
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine Metric.self_subset_thickening hδ (upperHalfSpace (m + 1)) fun i hi ↦ ?_
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    have hv_fin : v ∈ hV.toFinset := hV.mem_toFinset.mpr hv
    have hle_abs : -(l * v 0) ≤ |l * v 0| := neg_le_abs (l * v 0)
    have hle_sum : |l * v 0| ≤ ∑ w ∈ hV.toFinset, |l * w 0| :=
      Finset.single_le_sum (fun w _ ↦ abs_nonneg (l * w 0)) hv_fin
    have hcoord : f (l • v) 0 = l * v 0 + c := by
      simp [f, t, e₀, vadd_eq_add]
    rw [hcoord]
    dsimp only [c]
    linarith

/-- Joint-hypothesis non-vacuity for `ziegler_large_scale_configurations` proved under standard
Lean axioms: in $\mathbb{R}^2$, the proper closed half-space `upperHalfSpace 2` and the
non-degenerate triangle $\{0, e_0, e_1\}$ jointly satisfy every hypothesis of Ziegler's theorem. -/
theorem ziegler_joint_hypotheses_nonempty :
    ∃ (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) (V : Set (EuclideanSpace ℝ (Fin d))),
      2 ≤ d ∧ IsClosed E ∧ HasPositiveUpperLebesgueDensity d E ∧ E ≠ Set.univ ∧
        V.Finite ∧ V.Nonempty ∧ ¬ Collinear ℝ V := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  refine ⟨2, upperHalfSpace 2, V, le_rfl, isClosed_upperHalfSpace 2,
    hasPositiveUpperLebesgueDensity_upperHalfSpace (by norm_num),
    upperHalfSpace_ne_univ (by norm_num), ?_, ⟨0, Set.mem_insert 0 _⟩, ?_⟩
  · exact ((Set.finite_singleton e₁).insert e₀).insert 0
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert (0 : EuclideanSpace ℝ (Fin 2)) _)] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨t₀, ht₀⟩ := hv e₀ (Set.mem_insert_of_mem 0 (Set.mem_insert e₀ _))
    obtain ⟨t₁, ht₁⟩ := hv e₁ (Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem e₀ rfl))
    have he₀ : e₀ = t₀ • v := by simpa [vadd_eq_add] using ht₀
    have he₁ : e₁ = t₁ • v := by simpa [vadd_eq_add] using ht₁
    have hdot01 : inner ℝ e₀ e₁ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_right]
    have hnorm0 : ‖e₀‖ = 1 := by simp [e₀]
    have hnorm1 : ‖e₁‖ = 1 := by simp [e₁]
    have hdot0 : inner ℝ e₀ e₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm0, one_pow]
    have hv_dot : inner ℝ e₀ v ≠ 0 := by
      intro h0
      have h1 : inner ℝ e₀ (t₀ • v) = 1 := by rw [← he₀, hdot0]
      rw [inner_smul_right, h0, mul_zero] at h1
      exact one_ne_zero h1.symm
    have ht₁_zero : t₁ = 0 := by
      have h0 : t₁ * inner ℝ e₀ v = 0 := by
        calc t₁ * inner ℝ e₀ v = inner ℝ e₀ (t₁ • v) := (inner_smul_right e₀ v t₁).symm
          _ = inner ℝ e₀ e₁ := by rw [← he₁]
          _ = 0 := hdot01
      exact (mul_eq_zero.mp h0).resolve_right hv_dot
    rw [ht₁_zero, zero_smul] at he₁
    have : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := he₁ ▸ hnorm1
    simp at this

private lemma isClosed_periodicHalfIntervals : IsClosed periodicHalfIntervals := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hnot : ∀ n : ℤ, x 0 < 2 * (n : ℝ) ∨ 2 * (n : ℝ) + 1 / 2 < x 0 := by
    intro n
    by_contra hle
    push Not at hle
    exact hx ⟨n, hle.1, hle.2⟩
  let n : ℤ := Int.floor (x 0 / 2)
  have hn_le : (n : ℝ) ≤ x 0 / 2 := Int.floor_le (x 0 / 2)
  have hlt_succ : x 0 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (x 0 / 2)
  have hx_lo : 2 * (n : ℝ) + 1 / 2 < x 0 := by
    rcases hnot n with hlt | hgt
    · linarith
    · exact hgt
  have hx_hi : x 0 < 2 * ((n : ℝ) + 1) := by linarith
  let ε : ℝ := min (x 0 - (2 * (n : ℝ) + 1 / 2)) (2 * ((n : ℝ) + 1) - x 0)
  have hε : 0 < ε := lt_min (sub_pos.mpr hx_lo) (sub_pos.mpr hx_hi)
  refine ⟨ε, hε, fun y hy ⟨m, hm1, hm2⟩ ↦ ?_⟩
  have hy_dist : |y 0 - x 0| < ε := by
    have hcoord : |y 0 - x 0| ≤ ‖y - x‖ := by
      have hsq : |y 0 - x 0| ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact lt_of_le_of_lt hcoord (mem_ball_iff_norm.mp hy)
  have hy_lo : 2 * (n : ℝ) + 1 / 2 < y 0 := by
    have h1 := (abs_lt.mp hy_dist).1
    have h2 : ε ≤ x 0 - (2 * (n : ℝ) + 1 / 2) := min_le_left _ _
    linarith
  have hy_hi : y 0 < 2 * ((n : ℝ) + 1) := by
    have h1 := (abs_lt.mp hy_dist).2
    have h2 : ε ≤ 2 * ((n : ℝ) + 1) - x 0 := min_le_right _ _
    linarith
  rcases le_or_gt m n with hmn | hmn
  · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  · have hmn' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hmn
    linarith

/-- Hypothesis sharpness for dimension $d \ge 2$ proved under standard Lean axioms: at $d = 1$,
even for closed sets $E \subset \mathbb{R}^1$ of positive upper Lebesgue density and finite
$V \subset \mathbb{R}^1$, the conclusion of `ziegler_large_scale_configurations` fails. -/
theorem not_ziegler_dim_one :
    ¬ ∀ (E : Set (EuclideanSpace ℝ (Fin 1))),
        IsClosed E → HasPositiveUpperLebesgueDensity 1 E →
        ∀ V : Set (EuclideanSpace ℝ (Fin 1)), V.Finite →
          ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
            ∃ S : Set (EuclideanSpace ℝ (Fin 1)),
              S ⊆ Metric.thickening δ E ∧
                EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  intro h
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}
  have hV : V.Finite := (Set.finite_singleton (EuclideanSpace.single 0 1)).insert 0
  obtain ⟨l₀, hl₀, hscale⟩ := h periodicHalfIntervals isClosed_periodicHalfIntervals
    hasPositiveUpperLebesgueDensity_periodicHalfIntervals V hV
  apply not_exists_large_scale_congruent_periodicHalfIntervals
  refine ⟨l₀, hl₀, fun l hl ↦ hscale l hl (1 / 8) (by norm_num)⟩

/-- Hypothesis sharpness for `HasPositiveUpperLebesgueDensity` proved under standard Lean axioms:
dropping the positive upper Lebesgue density hypothesis fails even for nonempty closed sets in
$\mathbb{R}^2$ (witnessed by $E = \{0\}$). -/
theorem not_ziegler_without_positive_density :
    ¬ ∀ (d : ℕ), 2 ≤ d →
        ∀ (E : Set (EuclideanSpace ℝ (Fin d))), IsClosed E → E.Nonempty →
          ∀ V : Set (EuclideanSpace ℝ (Fin d)), V.Finite →
            ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
              ∃ S : Set (EuclideanSpace ℝ (Fin d)),
                S ⊆ Metric.thickening δ E ∧
                  EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  intro h
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {0, EuclideanSpace.single 0 1}
  have hV : V.Finite := (Set.finite_singleton (EuclideanSpace.single 0 1)).insert 0
  obtain ⟨l₀, hl₀, hscale⟩ := h 2 le_rfl E isClosed_singleton (Set.singleton_nonempty 0) V hV
  set l : ℝ := l₀ + 1
  have hl_gt : l₀ < l := by dsimp [l]; linarith
  have hl_gt1 : 1 < l := by dsimp [l]; linarith
  obtain ⟨S, hS_sub, hcong⟩ := hscale l hl_gt (1 / 4) (by norm_num)
  obtain ⟨f, hf⟩ := EuclideanGeometry.isEuclideanCongruent_iff.mp hcong.symm
  let a := f 0
  let b := f (l • EuclideanSpace.single 0 1)
  have ha_mem : a ∈ Metric.thickening (1 / 4) E :=
    hS_sub (hf ▸ ⟨0, ⟨0, Set.mem_insert 0 _, smul_zero l⟩, rfl⟩)
  have hb_mem : b ∈ Metric.thickening (1 / 4) E :=
    hS_sub (hf ▸ ⟨l • EuclideanSpace.single 0 1,
      ⟨EuclideanSpace.single 0 1, Set.mem_insert_of_mem 0 rfl, rfl⟩, rfl⟩)
  have ha0 : dist a 0 < 1 / 4 := by simpa [E] using Metric.mem_thickening_iff.mp ha_mem
  have hb0 : dist b 0 < 1 / 4 := by simpa [E] using Metric.mem_thickening_iff.mp hb_mem
  have hab_lt : dist a b < 1 / 2 :=
    (dist_triangle a 0 b).trans_lt (by rw [dist_comm 0 b]; linarith)
  have hab_eq : dist a b = l := by
    calc dist a b = dist 0 (l • EuclideanSpace.single 0 (1 : ℝ)) := f.dist_eq _ _
      _ = l := by simp [dist_zero_left, norm_smul, abs_of_pos (zero_lt_one.trans hl_gt1)]
  linarith

/-- Hypothesis sharpness for `V.Finite` proved under standard Lean axioms: dropping finiteness of
$V$ fails even in $\mathbb{R}^2$ for the proper closed positive-density set $E = H_2^+$ (witnessed
by $V = \mathbb{R}^2$). -/
theorem not_ziegler_without_finite_config :
    ¬ ∀ (d : ℕ), 2 ≤ d →
        ∀ (E : Set (EuclideanSpace ℝ (Fin d))),
          IsClosed E → HasPositiveUpperLebesgueDensity d E →
          ∀ V : Set (EuclideanSpace ℝ (Fin d)),
            ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, l₀ < l → ∀ δ : ℝ, 0 < δ →
              ∃ S : Set (EuclideanSpace ℝ (Fin d)),
                S ⊆ Metric.thickening δ E ∧
                  EuclideanGeometry.IsEuclideanCongruent S ((l • ·) '' V) := by
  intro h
  obtain ⟨l₀, hl₀, hscale⟩ := h 2 le_rfl (upperHalfSpace 2) (isClosed_upperHalfSpace 2)
    (hasPositiveUpperLebesgueDensity_upperHalfSpace (by norm_num)) Set.univ
  set l : ℝ := l₀ + 1
  have hl_gt : l₀ < l := by dsimp [l]; linarith
  have hl_ne : l ≠ 0 := by dsimp [l]; linarith
  obtain ⟨S, hS_sub, hcong⟩ := hscale l hl_gt (1 / 2) (by norm_num)
  obtain ⟨f, hf⟩ := EuclideanGeometry.isEuclideanCongruent_iff.mp hcong.symm
  let p : EuclideanSpace ℝ (Fin 2) := -(EuclideanSpace.single 0 1)
  have hp_univ : p ∈ S := by
    have hp_pre : f.symm p ∈ (l • ·) '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨l⁻¹ • f.symm p, Set.mem_univ _, by simp [smul_smul, hl_ne]⟩
    have : f (f.symm p) ∈ S := hf ▸ Set.mem_image_of_mem f hp_pre
    simpa using this
  obtain ⟨y, hy, hdist⟩ := Metric.mem_thickening_iff.mp (hS_sub hp_univ)
  have hy0 : 0 ≤ y 0 := hy 0 rfl
  have hp0 : p 0 = -1 := by simp [p]
  have hcoord : |p 0 - y 0| ≤ dist p y := by
    rw [dist_eq_norm]
    have hsq : |p 0 - y 0| ^ 2 ≤ ‖p - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h0 : (p 0 - y 0) ^ 2 ≤ ∑ i : Fin 2, (p i - y i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 2 ↦ (p i - y i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
      simpa [PiLp.sub_apply, sq_abs] using h0
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  have hge1 : (1 : ℝ) ≤ |p 0 - y 0| := by
    rw [hp0, abs_of_nonpos (by linarith)]
    linarith
  linarith

end BaseAndSharpness

end PaperLib.MeasureTheory
