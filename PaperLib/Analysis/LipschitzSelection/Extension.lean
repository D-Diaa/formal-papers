module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import PaperLib.Analysis.LipschitzSelection.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection
import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Lipschitz Extension Constants on Extended Pseudometric Spaces

This module defines the Lipschitz extension constant `Metric.lipschitzExtConst M X` (`e(M, X)`)
of a real normed vector space `X` with respect to an extended pseudometric space `M`, and develops
its theory (under standard Lean axioms):

1. **Definition and basic calculus**: `Metric.lipschitzExtConst` valued in `ℝ≥0∞`, with
   `lipschitzExtConst_def`, order characterizations (`lipschitzExtConst_le_iff`,
   `le_lipschitzExtConst_iff`, `lipschitzExtConst_lt_iff`), the `LipschitzWith` reduction
   `lipschitzExtConst_le_of_forall_lipschitzWith`, and target linear-isometry invariance
   `LinearIsometryEquiv.lipschitzExtConst_eq`.
2. **Degenerate and non-degenerate evaluations**: `lipschitzExtConst_subsingleton_target`,
   `lipschitzExtConst_eq_zero_of_edist_eq_zero_or_top`, and `one_le_lipschitzExtConst`.
3. **Finite-dimensional Tychonoff attainment**:
   `exists_lipschitzESeminorm_extension_of_lipschitzExtConst_le` and
   `exists_lipschitzWith_extension_of_lipschitzExtConst_le`, showing that on
   `[FiniteDimensional ℝ X]` any bound `lipschitzExtConst M X ≤ lam` (`0 < lam`) is attained
   exactly without losing an `ε`.
4. **McShane–Whitney on extended pseudometric spaces**: `exists_lipschitzWith_extension_real`,
   `lipschitzExtConst_real_le_one`, `lipschitzExtConst_real_eq_one`,
   `exists_lipschitzWith_extension_piLp_top`, `lipschitzExtConst_piLp_top_le_one`, and
   `lipschitzExtConst_piLp_top_eq_one`.
5. **Kirszbraun extension between inner product spaces**:
   `lipschitzExtConst_innerProductSpace_subtype_le_one`,
   `lipschitzExtConst_innerProductSpace_le_one`, and
   `lipschitzExtConst_innerProductSpace_subtype_eq_one`.
6. **Rieffel's projection-constant domination and corollaries (under standard Lean axioms)**:
   `lipschitzExtConst_le_projectionConstant` (`e(M, X) ≤ λ_ℝ(X)` for finite-dimensional `X`,
   proved via finite `ε`-nets on the unit sphere of `StrongDual ℝ X` to stay universe-polymorphic),
   the Kadec–Snobar corollary `lipschitzExtConst_le_sqrt_finrank`, and Grünbaum's `4 / π` bound
   `lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two`.

## Main declarations

* `Metric.lipschitzExtConst`, `Metric.lipschitzExtConst_def`,
  `Metric.lipschitzExtConst_le_iff`, `Metric.le_lipschitzExtConst_iff`,
  `Metric.lipschitzExtConst_lt_iff`, `Metric.lipschitzExtConst_le_of_forall_lipschitzWith`,
  `LinearIsometryEquiv.lipschitzExtConst_eq`.
* `Metric.lipschitzExtConst_subsingleton_target`,
  `Metric.lipschitzExtConst_eq_zero_of_edist_eq_zero_or_top`,
  `Metric.one_le_lipschitzExtConst`.
* `Metric.exists_lipschitzESeminorm_extension_of_lipschitzExtConst_le`,
  `Metric.exists_lipschitzWith_extension_of_lipschitzExtConst_le`.
* `Metric.exists_lipschitzWith_extension_real`, `Metric.lipschitzExtConst_real_le_one`,
  `Metric.lipschitzExtConst_real_eq_one`, `Metric.exists_lipschitzWith_extension_piLp_top`,
  `Metric.lipschitzExtConst_piLp_top_le_one`, `Metric.lipschitzExtConst_piLp_top_eq_one`.
* `Metric.lipschitzExtConst_innerProductSpace_subtype_le_one`,
  `Metric.lipschitzExtConst_innerProductSpace_le_one`,
  `Metric.lipschitzExtConst_innerProductSpace_subtype_eq_one`.
* `Metric.lipschitzExtConst_le_projectionConstant`,
  `Metric.lipschitzExtConst_le_sqrt_finrank`,
  `Metric.lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two`.
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace Metric

/-! ### 1. Lipschitz extension constant: definition and basic calculus -/

section DefinitionAndAPI

/-- The **Lipschitz extension constant** `e(M, X) ∈ ℝ≥0∞` of a normed abelian group `X` (in
particular any real normed vector space) with respect to an extended pseudometric space `M`: the
infimum of all `lam > 0` such that every subset `S ⊆ M` and every map `f : S → X` with finite
`lipschitzESeminorm f < ⊤` admits a global extension `g : M → X` satisfying
`lipschitzESeminorm g ≤ lam * lipschitzESeminorm f`. -/
noncomputable def lipschitzExtConst (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : ∀ (S : Set M) (f : S → X), lipschitzESeminorm f < ⊤ →
      ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
        lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f), (lam : ℝ≥0∞)

/-- Definitional expansion of `Metric.lipschitzExtConst`. -/
theorem lipschitzExtConst_def (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] :
    lipschitzExtConst M X =
      ⨅ (lam : ℝ≥0) (_ : 0 < lam)
        (_ : ∀ (S : Set M) (f : S → X), lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f), (lam : ℝ≥0∞) := rfl

section HelperLemmas

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- Helper: finite-distance reachability to `S` is invariant along finite-distance pairs. -/
private lemma exists_edist_ne_top_iff {S : Set M} {x y : M} (hxy : edist x y ≠ ⊤) :
    (∃ s : S, edist x s.1 ≠ ⊤) ↔ (∃ s : S, edist y s.1 ≠ ⊤) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, ((edist_triangle y x s.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(edist_comm y x ▸ hxy).lt_top, hs.lt_top⟩)).ne⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, ((edist_triangle x y s.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hxy.lt_top, hs.lt_top⟩)).ne⟩

/-- Helper: equivalence between `edist` and real `dist` Lipschitz inequalities at finite distance.
-/
private lemma edist_le_coe_mul_iff {a b : X} {C : ℝ≥0} {x y : M} (hfin : edist x y ≠ ⊤) :
    edist a b ≤ (C : ℝ≥0∞) * edist x y ↔ dist a b ≤ (C : ℝ) * (edist x y).toReal := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) ENNReal.toReal_nonneg)]

/-- Helper: extending a map `f : S → X` with `lipschitzESeminorm f = 0` to a global `0`-Lipschitz
map on `M` (constant on each finite-distance component meeting `S`, and `0` elsewhere). -/
private lemma exists_zero_lipschitzESeminorm_extension {S : Set M} {f : S → X}
    (hf : lipschitzESeminorm f = 0) :
    ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧ lipschitzESeminorm g = 0 := by
  classical
  have hfin : ∀ x y : S, edist x y ≠ ⊤ → f x = f y := by
    intro x y hxy
    have hle := edist_le_lipschitzESeminorm_mul_edist (hf ▸ ENNReal.zero_ne_top) hxy
    rw [hf, zero_mul] at hle
    exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp hle)
  let g : M → X := fun x ↦
    if h : ∃ s : S, edist x s.1 ≠ ⊤ then f h.choose else 0
  have hg_ext : ∀ x : S, g x.1 = f x := by
    intro x
    have hx : ∃ s : S, edist x.1 s.1 ≠ ⊤ := ⟨x, by simp⟩
    have hgx : g x.1 = f hx.choose := dite_eq_left hx
    rw [hgx]
    exact hfin hx.choose x (by simpa [Subtype.edist_eq, edist_comm] using hx.choose_spec)
  have hg_lip : ∀ L : ℝ≥0, 0 < L → LipschitzWith L g := by
    intro L hL x y
    rcases eq_or_ne (edist x y) ⊤ with htop | hxy
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL.ne')]; exact le_top
    · have heq : g x = g y := by
        by_cases hx : ∃ s : S, edist x s.1 ≠ ⊤
        · have hy : ∃ s : S, edist y s.1 ≠ ⊤ := (exists_edist_ne_top_iff hxy).mp hx
          have hgx : g x = f hx.choose := dite_eq_left hx
          have hgy : g y = f hy.choose := dite_eq_left hy
          rw [hgx, hgy]
          refine hfin hx.choose hy.choose ?_
          have h1 : edist hx.choose.1 x ≠ ⊤ := by
            rw [edist_comm]; exact hx.choose_spec
          have h2 : edist x hy.choose.1 ≠ ⊤ :=
            ((edist_triangle x y hy.choose.1).trans_lt
              (ENNReal.add_lt_top.mpr ⟨hxy.lt_top, hy.choose_spec.lt_top⟩)).ne
          exact ((edist_triangle hx.choose.1 x hy.choose.1).trans_lt
            (ENNReal.add_lt_top.mpr ⟨h1.lt_top, h2.lt_top⟩)).ne
        · have hy : ¬ ∃ s : S, edist y s.1 ≠ ⊤ := fun h ↦ hx ((exists_edist_ne_top_iff hxy).mpr h)
          have hgx : g x = 0 := dite_eq_right hx
          have hgy : g y = 0 := dite_eq_right hy
          rw [hgx, hgy]
      rw [heq, edist_self]
      exact zero_le
  refine ⟨g, hg_ext, nonpos_iff_eq_zero.mp ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  exact lipschitzESeminorm_le_of_lipschitzWith (hg_lip ε hε)

end HelperLemmas

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- Strict upper-bound characterization of `Metric.lipschitzExtConst`. -/
theorem lipschitzExtConst_lt_iff {c : ℝ≥0∞} :
    lipschitzExtConst M X < c ↔
      ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) < c ∧
        ∀ (S : Set M) (f : S → X), lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := by
  rw [lipschitzExtConst_def]
  simp only [iInf_lt_iff]
  exact ⟨fun ⟨lam, hpos, hext, hlt⟩ ↦ ⟨lam, hpos, hlt, hext⟩,
    fun ⟨lam, hpos, hlt, hext⟩ ↦ ⟨lam, hpos, hext, hlt⟩⟩

/-- Lower-bound characterization of `Metric.lipschitzExtConst`. -/
theorem le_lipschitzExtConst_iff {c : ℝ≥0∞} :
    c ≤ lipschitzExtConst M X ↔
      ∀ lam : ℝ≥0, 0 < lam →
        (∀ (S : Set M) (f : S → X), lipschitzESeminorm f < ⊤ →
          ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
            lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f) →
        c ≤ (lam : ℝ≥0∞) := by
  rw [lipschitzExtConst_def]
  simp only [le_iInf_iff]

/-- Upper-bound characterization of `Metric.lipschitzExtConst`: `lipschitzExtConst M X ≤ c` iff for
every `ε > 0` (when `c ≠ ⊤`) there is a positive extension factor `lam ≤ c + ε`. -/
theorem lipschitzExtConst_le_iff {c : ℝ≥0∞} :
    lipschitzExtConst M X ≤ c ↔
      ∀ ε : ℝ≥0, 0 < ε → c ≠ ⊤ →
        ∃ lam : ℝ≥0, 0 < lam ∧ (lam : ℝ≥0∞) ≤ c + ε ∧
          ∀ (S : Set M) (f : S → X), lipschitzESeminorm f < ⊤ →
            ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
              lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := by
  constructor
  · intro h ε hε hc
    have hlt : lipschitzExtConst M X < c + ε :=
      h.trans_lt (ENNReal.lt_add_right hc (ENNReal.coe_ne_zero.mpr hε.ne'))
    obtain ⟨lam, hpos, hlam_lt, hext⟩ := lipschitzExtConst_lt_iff.mp hlt
    exact ⟨lam, hpos, hlam_lt.le, hext⟩
  · intro h
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hc ↦ ?_
    obtain ⟨lam, hpos, hlam_le, hext⟩ := h ε hε hc.ne
    exact (iInf₂_le_of_le lam hpos (iInf_le _ hext)).trans hlam_le

/-- Direct upper bound on `Metric.lipschitzExtConst` from a global extension property stated in
terms of `LipschitzWith`. -/
theorem lipschitzExtConst_le_of_forall_lipschitzWith {lam : ℝ≥0} (hlam : 0 < lam)
    (hext : ∀ (S : Set M) (c : ℝ≥0) (f : S → X), LipschitzWith c f →
      ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧ LipschitzWith (lam * c) g) :
    lipschitzExtConst M X ≤ (lam : ℝ≥0∞) := by
  rw [lipschitzExtConst_def]
  refine iInf₂_le_of_le lam hlam (iInf_le _ ?_)
  intro S f hf
  rcases eq_or_ne (lipschitzESeminorm f) 0 with h0 | hne0
  · obtain ⟨g, hg_ext, hg_zero⟩ := exists_zero_lipschitzESeminorm_extension h0
    exact ⟨g, hg_ext, by simp [h0, hg_zero]⟩
  · lift lipschitzESeminorm f to ℝ≥0 using hf.ne with c hc
    have hc_pos : 0 < c := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hc ▸ hne0))
    have hf_lip : LipschitzWith c f := lipschitzWith_of_lipschitzESeminorm_le hc_pos hc.symm.le
    obtain ⟨g, hg_ext, hg_lip⟩ := hext S c f hf_lip
    refine ⟨g, hg_ext, ?_⟩
    calc
      lipschitzESeminorm g ≤ ((lam * c : ℝ≥0) : ℝ≥0∞) :=
        lipschitzESeminorm_le_of_lipschitzWith hg_lip
      _ = (lam : ℝ≥0∞) * (c : ℝ≥0∞) := by push_cast; rfl

end DefinitionAndAPI

section IsometricInvariance

/-- A linear isometric equivalence preserves `Metric.lipschitzESeminorm` of maps into the target. -/
private lemma lipschitzESeminorm_comp_linearIsometryEquiv {M X Y : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : X ≃ₗᵢ[ℝ] Y) (f : M → X) :
    lipschitzESeminorm (fun x ↦ U (f x)) = lipschitzESeminorm f := by
  have hiff : ∀ L : ℝ≥0, LipschitzWith L (fun x ↦ U (f x)) ↔ LipschitzWith L f := fun L ↦ by
    simp only [LipschitzWith, U.isometry.edist_eq]
  simp_rw [lipschitzESeminorm_def, hiff]

/-- Helper: one direction of target isometric invariance of `Metric.lipschitzExtConst`. -/
private lemma lipschitzExtConst_le_of_linearIsometryEquiv {M X Y : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : X ≃ₗᵢ[ℝ] Y) :
    lipschitzExtConst M Y ≤ lipschitzExtConst M X := by
  rw [le_lipschitzExtConst_iff]
  intro lam hlam hext
  rw [lipschitzExtConst_def]
  refine iInf₂_le_of_le lam hlam (iInf_le _ ?_)
  intro S f hf
  have hf' : lipschitzESeminorm (fun x : S ↦ V.symm (f x)) < ⊤ := by
    rwa [lipschitzESeminorm_comp_linearIsometryEquiv V.symm f]
  obtain ⟨g, hg_ext, hg_le⟩ := hext S (fun x : S ↦ V.symm (f x)) hf'
  refine ⟨fun x ↦ V (g x), fun x ↦ by simp [hg_ext x], ?_⟩
  rw [lipschitzESeminorm_comp_linearIsometryEquiv V g]
  simpa only [lipschitzESeminorm_comp_linearIsometryEquiv V.symm f] using hg_le

/-- Target isometric invariance of `Metric.lipschitzExtConst`: any linear isometric equivalence
`U : X ≃ₗᵢ[ℝ] Y` satisfies `lipschitzExtConst M X = lipschitzExtConst M Y`. -/
theorem _root_.LinearIsometryEquiv.lipschitzExtConst_eq {M X Y : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : X ≃ₗᵢ[ℝ] Y) :
    lipschitzExtConst M X = lipschitzExtConst M Y :=
  le_antisymm (lipschitzExtConst_le_of_linearIsometryEquiv U.symm)
    (lipschitzExtConst_le_of_linearIsometryEquiv U)

end IsometricInvariance

/-! ### 2. Degenerate and non-degenerate evaluations -/

section DegenerateAndLowerBound

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- Every subsingleton target space `{0}` has `lipschitzExtConst M X = 0`. -/
@[simp, grind =]
theorem lipschitzExtConst_subsingleton_target [Subsingleton X] :
    lipschitzExtConst M X = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  refine lipschitzExtConst_le_of_forall_lipschitzWith hε fun S c f _ ↦ ?_
  refine ⟨fun _ ↦ 0, fun x ↦ Subsingleton.elim _ _, fun x y ↦ ?_⟩
  simp

/-- If `M` has only `{0, ⊤}` extended distances, then every map on any subset with finite Lipschitz
seminorm has `lipschitzESeminorm = 0`, whence `lipschitzExtConst M X = 0`. -/
theorem lipschitzExtConst_eq_zero_of_edist_eq_zero_or_top
    (h : ∀ x y : M, edist x y = 0 ∨ edist x y = ⊤) :
    lipschitzExtConst M X = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add, lipschitzExtConst_def]
  refine iInf₂_le_of_le ε hε (iInf_le _ ?_)
  intro S f hf
  have hf_zero : lipschitzESeminorm f = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add]
    refine lipschitzESeminorm_le_of_lipschitzWith (L := δ) fun x y ↦ ?_
    rcases h x.1 y.1 with h0 | htop
    · have hfin : edist x y ≠ ⊤ := by
        rw [Subtype.edist_eq, h0]; exact ENNReal.zero_ne_top
      have hle := edist_le_lipschitzESeminorm_mul_edist hf.ne hfin
      simpa [Subtype.edist_eq, h0] using hle
    · rw [Subtype.edist_eq, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hδ.ne')]
      exact le_top
  obtain ⟨g, hg_ext, hg_zero⟩ := exists_zero_lipschitzESeminorm_extension hf_zero
  exact ⟨g, hg_ext, by simp [hg_zero]⟩

/-- Helper: right cancellation of a nonzero finite factor in `ℝ≥0∞` inequalities. -/
private lemma le_of_mul_le_mul_right_ennreal {a b : ℝ≥0∞} {c : ℝ≥0} (hc : 0 < c)
    (h : a * (c : ℝ≥0∞) ≤ b * (c : ℝ≥0∞)) : a ≤ b := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hcT : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  calc
    a = a * (c : ℝ≥0∞) / (c : ℝ≥0∞) := (ENNReal.mul_div_cancel_right hc0 hcT).symm
    _ ≤ b * (c : ℝ≥0∞) / (c : ℝ≥0∞) := ENNReal.div_le_div_right h (c : ℝ≥0∞)
    _ = b := ENNReal.mul_div_cancel_right hc0 hcT

/-- Non-degenerate lower bound: whenever `X` is nontrivial and `M` has two points at strictly
positive finite extended distance, `1 ≤ lipschitzExtConst M X`. -/
theorem one_le_lipschitzExtConst [Nontrivial X]
    (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    1 ≤ lipschitzExtConst M X := by
  classical
  obtain ⟨x₀, y₀, hpos, hlt⟩ := hM
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ by simp [h] at hpos
  let S : Set M := {x₀, y₀}
  let f : S → X := fun z ↦ if z.1 = x₀ then 0 else v
  lift edist x₀ y₀ to ℝ≥0 using hlt.ne with d hd
  have hd_pos : 0 < d := ENNReal.coe_pos.mp (hd ▸ hpos)
  have hv_pos : 0 < ‖v‖₊ := nnNorm_pos.mpr hv
  let K : ℝ≥0 := ‖v‖₊ / d
  have hK_pos : 0 < K := div_pos hv_pos hd_pos
  have hKd : (K : ℝ≥0∞) * (d : ℝ≥0∞) = (‖v‖₊ : ℝ≥0∞) := by
    norm_cast
    exact div_mul_cancel₀ _ hd_pos.ne'
  have hf_lip : LipschitzWith K f := by
    intro a b
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
    · simp [f, ha, hb]
    · rw [Set.mem_singleton_iff] at hb
      have hfa : f a = 0 := ite_eq_left ha
      have hfb : f b = v := ite_eq_right (hb.symm ▸ hxy_ne.symm)
      rw [hfa, hfb, edist_zero_left, Subtype.edist_eq, ha, hb, ← hd, hKd]
    · rw [Set.mem_singleton_iff] at ha
      have hfa : f a = v := ite_eq_right (ha.symm ▸ hxy_ne.symm)
      have hfb : f b = 0 := ite_eq_left hb
      rw [hfa, hfb, edist_zero_right, eNorm_eq_nnNorm, Subtype.edist_eq, ha, hb, edist_comm,
        ← hd, hKd]
    · rw [Set.mem_singleton_iff] at ha hb
      have hfa : f a = v := ite_eq_right (ha.symm ▸ hxy_ne.symm)
      have hfb : f b = v := ite_eq_right (hb.symm ▸ hxy_ne.symm)
      rw [hfa, hfb, edist_self]
      exact zero_le
  have hf_le : lipschitzESeminorm f ≤ K := lipschitzESeminorm_le_of_lipschitzWith hf_lip
  have hf_ge : (K : ℝ≥0∞) ≤ lipschitzESeminorm f := by
    let sx : S := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
    let sy : S := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
    have hfin_xy : edist sx sy ≠ ⊤ := by
      rw [Subtype.edist_eq, ← hd]
      exact ENNReal.coe_ne_top
    have hpt := edist_le_lipschitzESeminorm_mul_edist (hf_le.trans_lt ENNReal.coe_lt_top).ne hfin_xy
    have hfx : f sx = 0 := ite_eq_left rfl
    have hfy : f sy = v := ite_eq_right hxy_ne.symm
    rw [hfx, hfy, edist_zero_left, Subtype.edist_eq, ← hd] at hpt
    have hmul : (K : ℝ≥0∞) * (d : ℝ≥0∞) ≤ lipschitzESeminorm f * (d : ℝ≥0∞) := by rwa [hKd]
    exact le_of_mul_le_mul_right_ennreal hd_pos hmul
  have hf_eq : lipschitzESeminorm f = K := le_antisymm hf_le hf_ge
  rw [le_lipschitzExtConst_iff]
  intro lam hlam hext
  obtain ⟨g, hg_ext, hg_le⟩ := hext S f (hf_eq ▸ ENNReal.coe_lt_top)
  have hres : lipschitzESeminorm f ≤ lipschitzESeminorm g := by
    have hEq : f = S.domRestrict g := funext fun z ↦ (hg_ext z).symm
    rw [hEq, ← lipschitzESeminormOn_def]
    exact lipschitzESeminormOn_le g S
  have hK_le : (K : ℝ≥0∞) ≤ (lam : ℝ≥0∞) * (K : ℝ≥0∞) := by
    rw [← hf_eq]
    exact hres.trans hg_le
  have h1 : (1 : ℝ≥0∞) * (K : ℝ≥0∞) ≤ (lam : ℝ≥0∞) * (K : ℝ≥0∞) := by simpa using hK_le
  exact le_of_mul_le_mul_right_ennreal hK_pos h1

end DegenerateAndLowerBound

/-! ### 3. Tychonoff attainment on finite-dimensional targets -/

section TychonoffAttainment

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Helper: Tychonoff compactness of products of closed balls in a finite-dimensional target space
`X` yields an exact `L`-Lipschitz extension whenever `(L + 1/(n+1))`-Lipschitz extensions exist for
all `n : ℕ`. -/
private lemma exists_lipschitzWith_extension_of_forall_add_pos [FiniteDimensional ℝ X]
    {S : Set M} {L : ℝ≥0} (hL : 0 < L) {f : S → X}
    (happrox : ∀ n : ℕ, ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
      LipschitzWith (L + (1 : ℝ≥0) / (n + 1 : ℕ)) g) :
    ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧ LipschitzWith L g := by
  classical
  have hcomp_ball : ∀ x : M, IsCompact (
      if h : ∃ s : S, edist x s.1 ≠ ⊤ then
        Metric.closedBall (f h.choose) (((L + 1 : ℝ≥0) : ℝ) * (edist x h.choose.1).toReal)
      else ({0} : Set X)) := by
    intro x
    split_ifs with h
    · exact isCompact_closedBall _ _
    · exact isCompact_singleton
  let B : M → Set X := fun x ↦
    if h : ∃ s : S, edist x s.1 ≠ ⊤ then
      Metric.closedBall (f h.choose) (((L + 1 : ℝ≥0) : ℝ) * (edist x h.choose.1).toReal)
    else ({0} : Set X)
  let K : Set (M → X) := Set.univ.pi B
  have hK_comp : IsCompact K := isCompact_univ_pi hcomp_ball
  let T : ℕ → Set (M → X) := fun n ↦
    K ∩ {g : M → X | (∀ x : S, g x.1 = f x) ∧
      LipschitzWith (L + (1 : ℝ≥0) / (n + 1 : ℕ)) g}
  have hT_anti : ∀ n : ℕ, T (n + 1) ⊆ T n := by
    intro n g ⟨hgK, hg_ext, hg_lip⟩
    refine ⟨hgK, hg_ext, hg_lip.weaken ?_⟩
    gcongr
    exact Nat.le_succ n
  have hT_closed : ∀ n : ℕ, IsClosed (T n) := by
    intro n
    have hK_cl : IsClosed K := isClosed_set_pi fun x _ ↦ (hcomp_ball x).isClosed
    have hext_cl : IsClosed {g : M → X | ∀ x : S, g x.1 = f x} := by
      have hEq : {g : M → X | ∀ x : S, g x.1 = f x} = ⋂ x : S, {g : M → X | g x.1 = f x} := by
        ext g; simp
      rw [hEq]
      exact isClosed_iInter fun x ↦ isClosed_eq (continuous_apply x.1) continuous_const
    let C : ℝ≥0 := L + (1 : ℝ≥0) / (n + 1 : ℕ)
    have hC_pos : 0 < C := add_pos_of_pos_of_nonneg hL zero_le
    have hlip_cl : IsClosed {g : M → X | LipschitzWith C g} := by
      have hEq : {g : M → X | LipschitzWith C g} =
          ⋂ (x : M) (y : M), {g : M → X | edist (g x) (g y) ≤ (C : ℝ≥0∞) * edist x y} := by
        ext g; simp [LipschitzWith]
      rw [hEq]
      refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
      rcases eq_or_ne (edist x y) ⊤ with htop | hfin
      · simp [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]
      · have hset : {g : M → X | edist (g x) (g y) ≤ (C : ℝ≥0∞) * edist x y} =
            {g : M → X | dist (g x) (g y) ≤ (C : ℝ) * (edist x y).toReal} := by
          ext g
          exact edist_le_coe_mul_iff hfin
        rw [hset]
        exact isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
    have hT_eq : T n = K ∩ ({g : M → X | ∀ x : S, g x.1 = f x} ∩
        {g : M → X | LipschitzWith C g}) := by
      ext g; simp [T, C]
    rw [hT_eq]
    exact hK_cl.inter (hext_cl.inter hlip_cl)
  have hT_nonempty : ∀ n : ℕ, (T n).Nonempty := by
    intro n
    obtain ⟨g₀, hg₀_ext, hg₀_lip⟩ := happrox n
    let g : M → X := fun x ↦ if ∃ s : S, edist x s.1 ≠ ⊤ then g₀ x else 0
    have hC_le : L + (1 : ℝ≥0) / (n + 1 : ℕ) ≤ L + 1 := by
      gcongr
      exact div_le_self zero_le_one (by exact_mod_cast Nat.succ_pos n)
    have hC_pos : 0 < L + (1 : ℝ≥0) / (n + 1 : ℕ) :=
      add_pos_of_pos_of_nonneg hL zero_le
    have hg_K : g ∈ K := by
      intro x _
      dsimp only [B, g]
      split_ifs with h
      · rw [Metric.mem_closedBall, ← hg₀_ext h.choose]
        have h1 : edist (g₀ x) (g₀ h.choose.1) ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) * edist x h.choose.1 :=
          (hg₀_lip.weaken hC_le) x h.choose.1
        exact (edist_le_coe_mul_iff h.choose_spec).mp h1
      · exact Set.mem_singleton 0
    have hg_ext : ∀ x : S, g x.1 = f x := by
      intro x
      have hx : ∃ s : S, edist x.1 s.1 ≠ ⊤ := ⟨x, by simp⟩
      have hgx : g x.1 = g₀ x.1 := ite_eq_left hx
      rw [hgx, hg₀_ext x]
    have hg_lip : LipschitzWith (L + (1 : ℝ≥0) / (n + 1 : ℕ)) g := by
      intro x y
      rcases eq_or_ne (edist x y) ⊤ with htop | hxy
      · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]; exact le_top
      · by_cases hx : ∃ s : S, edist x s.1 ≠ ⊤
        · have hy : ∃ s : S, edist y s.1 ≠ ⊤ := (exists_edist_ne_top_iff hxy).mp hx
          have hgx : g x = g₀ x := ite_eq_left hx
          have hgy : g y = g₀ y := ite_eq_left hy
          rw [hgx, hgy]
          exact hg₀_lip x y
        · have hy : ¬ ∃ s : S, edist y s.1 ≠ ⊤ := fun h ↦ hx ((exists_edist_ne_top_iff hxy).mpr h)
          have hgx : g x = 0 := ite_eq_right hx
          have hgy : g y = 0 := ite_eq_right hy
          rw [hgx, hgy, edist_self]
          exact zero_le
    exact ⟨g, hg_K, hg_ext, hg_lip⟩
  have hT0_comp : IsCompact (T 0) := hK_comp.of_isClosed_subset (hT_closed 0) Set.inter_subset_left
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hT_anti hT_nonempty hT0_comp hT_closed
  rw [Set.mem_iInter] at hg
  refine ⟨g, (hg 0).2.1, ?_⟩
  refine lipschitzWith_of_lipschitzESeminorm_le hL ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have hle_n : ((1 : ℝ≥0) / (n + 1 : ℕ)) ≤ ε := by exact_mod_cast hn.le
  calc
    lipschitzESeminorm g
      ≤ ((L + (1 : ℝ≥0) / (n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) :=
        lipschitzESeminorm_le_of_lipschitzWith (hg n).2.2
    _ ≤ ((L + ε : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = (L : ℝ≥0∞) + (ε : ℝ≥0∞) := by push_cast; rfl

/-- **Exact finite-dimensional attainment (seminorm form).** When `X` is finite-dimensional over
`ℝ`, `0 < lam`, and `lipschitzExtConst M X ≤ lam`, every map `f : S → X` on `S ⊆ M` with finite
`lipschitzESeminorm f < ⊤` admits a global extension `g : M → X` achieving the exact bound
`lipschitzESeminorm g ≤ lam * lipschitzESeminorm f`. -/
theorem exists_lipschitzESeminorm_extension_of_lipschitzExtConst_le [FiniteDimensional ℝ X]
    {lam : ℝ≥0} (hlam : 0 < lam) (hconst : lipschitzExtConst M X ≤ (lam : ℝ≥0∞))
    {S : Set M} {f : S → X} (hf : lipschitzESeminorm f < ⊤) :
    ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
      lipschitzESeminorm g ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := by
  rcases eq_or_ne (lipschitzESeminorm f) 0 with h0 | hne0
  · obtain ⟨g, hg_ext, hg_zero⟩ := exists_zero_lipschitzESeminorm_extension h0
    exact ⟨g, hg_ext, by simp [h0, hg_zero]⟩
  · lift lipschitzESeminorm f to ℝ≥0 using hf.ne with c hc
    have hc_pos : 0 < c := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hc ▸ hne0))
    have hL_pos : 0 < lam * c := mul_pos hlam hc_pos
    have happrox : ∀ n : ℕ, ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧
        LipschitzWith (lam * c + (1 : ℝ≥0) / (n + 1 : ℕ)) g := by
      intro n
      let ε : ℝ≥0 := ((1 : ℝ≥0) / (n + 1 : ℕ)) / c
      have hε_pos : 0 < ε := div_pos (by positivity) hc_pos
      have hlt : lipschitzExtConst M X < ((lam + ε : ℝ≥0) : ℝ≥0∞) :=
        hconst.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right lam hε_pos))
      obtain ⟨lam', -, hlam'_lt, hext⟩ := lipschitzExtConst_lt_iff.mp hlt
      obtain ⟨g, hg_ext, hg_le⟩ := hext S f (hc ▸ ENNReal.coe_lt_top)
      refine ⟨g, hg_ext, lipschitzWith_of_lipschitzESeminorm_le
        (add_pos_of_pos_of_nonneg hL_pos zero_le) ?_⟩
      calc
        lipschitzESeminorm g
          ≤ (lam' : ℝ≥0∞) * (c : ℝ≥0∞) := by simpa [hc] using hg_le
        _ ≤ ((lam + ε : ℝ≥0) : ℝ≥0∞) * (c : ℝ≥0∞) := by gcongr
        _ = ((lam * c + (1 : ℝ≥0) / (n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
          norm_cast
          rw [add_mul, div_mul_cancel₀ _ hc_pos.ne']
    obtain ⟨g, hg_ext, hg_lip⟩ := exists_lipschitzWith_extension_of_forall_add_pos hL_pos happrox
    refine ⟨g, hg_ext, ?_⟩
    calc
      lipschitzESeminorm g ≤ ((lam * c : ℝ≥0) : ℝ≥0∞) :=
        lipschitzESeminorm_le_of_lipschitzWith hg_lip
      _ = (lam : ℝ≥0∞) * (c : ℝ≥0∞) := by push_cast; rfl

/-- **Exact finite-dimensional attainment (`LipschitzWith` form).** When `X` is finite-dimensional
over `ℝ`, `0 < lam`, and `lipschitzExtConst M X ≤ lam`, every `c`-Lipschitz map `f : S → X`
extends to a `(lam * c)`-Lipschitz map `g : M → X`. -/
theorem exists_lipschitzWith_extension_of_lipschitzExtConst_le [FiniteDimensional ℝ X]
    {lam : ℝ≥0} (hlam : 0 < lam) (hconst : lipschitzExtConst M X ≤ (lam : ℝ≥0∞))
    {S : Set M} {c : ℝ≥0} {f : S → X} (hf : LipschitzWith c f) :
    ∃ g : M → X, (∀ x : S, g x.1 = f x) ∧ LipschitzWith (lam * c) g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases Set.eq_empty_or_nonempty S with rfl | ⟨s₀, hs₀⟩
    · exact ⟨fun _ ↦ 0, fun x ↦ x.2.elim, by rw [mul_zero]; exact LipschitzWith.const (0 : X)⟩
    · refine ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun x ↦ ?_,
        by rw [mul_zero]; exact LipschitzWith.const (f ⟨s₀, hs₀⟩)⟩
      have h0 : edist (f ⟨s₀, hs₀⟩) (f x) ≤ 0 := by simpa using hf ⟨s₀, hs₀⟩ x
      exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp h0)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc
    have hf_le : lipschitzESeminorm f ≤ (c : ℝ≥0∞) := lipschitzESeminorm_le_of_lipschitzWith hf
    obtain ⟨g, hg_ext, hg_le⟩ := exists_lipschitzESeminorm_extension_of_lipschitzExtConst_le
      hlam hconst (hf_le.trans_lt ENNReal.coe_lt_top)
    refine ⟨g, hg_ext, lipschitzWith_of_lipschitzESeminorm_le (mul_pos hlam hc_pos) ?_⟩
    calc
      lipschitzESeminorm g
        ≤ (lam : ℝ≥0∞) * lipschitzESeminorm f := hg_le
      _ ≤ (lam : ℝ≥0∞) * (c : ℝ≥0∞) := by gcongr
      _ = ((lam * c : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

end TychonoffAttainment

/-! ### 4. McShane–Whitney extension on extended pseudometric spaces -/

section McShaneWhitney

variable {M : Type*} [PseudoEMetricSpace M]

/-- **McShane–Whitney extension into `ℝ` on an arbitrary extended pseudometric space.** Every
`c`-Lipschitz map `f : S → ℝ` on `S ⊆ M` extends to a `c`-Lipschitz map `g : M → ℝ`. -/
theorem exists_lipschitzWith_extension_real {S : Set M} {c : ℝ≥0} {f : S → ℝ}
    (hf : LipschitzWith c f) :
    ∃ g : M → ℝ, (∀ x : S, g x.1 = f x) ∧ LipschitzWith c g := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · rcases Set.eq_empty_or_nonempty S with rfl | ⟨s₀, hs₀⟩
    · exact ⟨fun _ ↦ 0, fun x ↦ x.2.elim, LipschitzWith.const 0⟩
    · refine ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun x ↦ ?_, LipschitzWith.const (f ⟨s₀, hs₀⟩)⟩
      have h0 : edist (f ⟨s₀, hs₀⟩) (f x) ≤ 0 := by simpa using hf ⟨s₀, hs₀⟩ x
      exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp h0)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc
    have hbdd : ∀ (x : M) (s₀ : S), edist x s₀.1 ≠ ⊤ →
        BddBelow (Set.range fun s : {s : S // edist x s.1 ≠ ⊤} ↦
          f s.1 + (c : ℝ) * (edist x s.1.1).toReal) := by
      intro x s₀ hs₀
      refine ⟨f s₀ - (c : ℝ) * (edist x s₀.1).toReal, ?_⟩
      rintro _ ⟨s, rfl⟩
      have htri : (edist s₀.1 s.1.1).toReal ≤ (edist x s₀.1).toReal + (edist x s.1.1).toReal := by
        rw [← ENNReal.toReal_add hs₀ s.2]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs₀, s.2⟩) ?_
        simpa [edist_comm x s₀.1] using edist_triangle s₀.1 x s.1.1
      have hfs : f s₀ - f s.1 ≤ (c : ℝ) * (edist s₀.1 s.1.1).toReal := by
        have hfin : edist s₀.1 s.1.1 ≠ ⊤ :=
          ((edist_triangle s₀.1 x s.1.1).trans_lt
            (ENNReal.add_lt_top.mpr ⟨(edist_comm s₀.1 x ▸ hs₀).lt_top, s.2.lt_top⟩)).ne
        have hdist : dist (f s₀) (f s.1) ≤ (c : ℝ) * (edist s₀.1 s.1.1).toReal :=
          (edist_le_coe_mul_iff hfin).mp (by simpa [Subtype.edist_eq] using hf s₀ s.1)
        exact (le_abs_self (f s₀ - f s.1)).trans (by simpa [Real.dist_eq] using hdist)
      nlinarith [NNReal.coe_nonneg c]
    let g : M → ℝ := fun x ↦
      if ∃ s : S, edist x s.1 ≠ ⊤ then
        ⨅ s : {s : S // edist x s.1 ≠ ⊤}, (f s.1 + (c : ℝ) * (edist x s.1.1).toReal)
      else 0
    have hg_ext : ∀ x : S, g x.1 = f x := by
      intro x
      have hx : ∃ s : S, edist x.1 s.1 ≠ ⊤ := ⟨x, by simp⟩
      have : Nonempty {s : S // edist x.1 s.1 ≠ ⊤} := ⟨⟨x, by simp⟩⟩
      have hgx : g x.1 =
          ⨅ s : {s : S // edist x.1 s.1 ≠ ⊤}, (f s.1 + (c : ℝ) * (edist x.1 s.1.1).toReal) :=
        ite_eq_left hx
      rw [hgx]
      refine le_antisymm ?_ ?_
      · have hle := ciInf_le (hbdd x.1 x (by simp)) ⟨x, by simp⟩
        simpa using hle
      · refine le_ciInf fun s ↦ ?_
        have hdist : dist (f x) (f s.1) ≤ (c : ℝ) * (edist x.1 s.1.1).toReal :=
          (edist_le_coe_mul_iff s.2).mp (by simpa [Subtype.edist_eq] using hf x s.1)
        have hsub : f x - f s.1 ≤ (c : ℝ) * (edist x.1 s.1.1).toReal :=
          (le_abs_self _).trans (by simpa [Real.dist_eq] using hdist)
        linarith
    have hg_le_add : ∀ x y : M, edist x y ≠ ⊤ → g x ≤ g y + (c : ℝ) * (edist x y).toReal := by
      intro x y hxy
      by_cases hx : ∃ s : S, edist x s.1 ≠ ⊤
      · have hy : ∃ s : S, edist y s.1 ≠ ⊤ := (exists_edist_ne_top_iff hxy).mp hx
        have hgx : g x =
            ⨅ s : {s : S // edist x s.1 ≠ ⊤}, (f s.1 + (c : ℝ) * (edist x s.1.1).toReal) :=
          ite_eq_left hx
        have hgy : g y =
            ⨅ s : {s : S // edist y s.1 ≠ ⊤}, (f s.1 + (c : ℝ) * (edist y s.1.1).toReal) :=
          ite_eq_left hy
        rcases hx with ⟨s₀, hs₀⟩
        rcases hy with ⟨t₀, ht₀⟩
        have : Nonempty {s : S // edist y s.1 ≠ ⊤} := ⟨⟨t₀, ht₀⟩⟩
        rw [hgx, hgy, ← sub_le_iff_le_add]
        refine le_ciInf fun s ↦ ?_
        rw [sub_le_iff_le_add]
        have hxs : edist x s.1.1 ≠ ⊤ :=
          ((edist_triangle x y s.1.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hxy.lt_top, s.2.lt_top⟩)).ne
        have hci := ciInf_le (hbdd x s₀ hs₀) ⟨s.1, hxs⟩
        have htri : (edist x s.1.1).toReal ≤ (edist x y).toReal + (edist y s.1.1).toReal := by
          rw [← ENNReal.toReal_add hxy s.2]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, s.2⟩) (edist_triangle x y s.1.1)
        calc
          (⨅ t : {t : S // edist x t.1 ≠ ⊤}, (f t.1 + (c : ℝ) * (edist x t.1.1).toReal))
            ≤ f s.1 + (c : ℝ) * (edist x s.1.1).toReal := hci
          _ ≤ f s.1 + (c : ℝ) * ((edist x y).toReal + (edist y s.1.1).toReal) := by gcongr
          _ = (f s.1 + (c : ℝ) * (edist y s.1.1).toReal) + (c : ℝ) * (edist x y).toReal := by ring
      · have hy : ¬ ∃ s : S, edist y s.1 ≠ ⊤ := fun h ↦ hx ((exists_edist_ne_top_iff hxy).mpr h)
        have hgx : g x = 0 := ite_eq_right hx
        have hgy : g y = 0 := ite_eq_right hy
        rw [hgx, hgy, zero_add]
        exact mul_nonneg (NNReal.coe_nonneg c) ENNReal.toReal_nonneg
    refine ⟨g, hg_ext, fun x y ↦ ?_⟩
    rcases eq_or_ne (edist x y) ⊤ with htop | hxy
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_pos.ne')]; exact le_top
    · rw [edist_le_coe_mul_iff hxy, Real.dist_eq, abs_le]
      have h1 := hg_le_add x y hxy
      have h2 := hg_le_add y x (by rwa [edist_comm])
      rw [edist_comm] at h2
      exact ⟨by linarith, by linarith⟩

/-- McShane–Whitney upper bound `lipschitzExtConst M ℝ ≤ 1` for every extended pseudometric space
`M`. -/
theorem lipschitzExtConst_real_le_one : lipschitzExtConst M ℝ ≤ 1 := by
  simpa using lipschitzExtConst_le_of_forall_lipschitzWith zero_lt_one fun S c f hf ↦ by
    simpa using exists_lipschitzWith_extension_real hf

/-- Exact evaluation `lipschitzExtConst M ℝ = 1` whenever `M` has two points at strictly positive
finite extended distance. -/
theorem lipschitzExtConst_real_eq_one (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    lipschitzExtConst M ℝ = 1 :=
  le_antisymm lipschitzExtConst_real_le_one (one_le_lipschitzExtConst hM)

/-- Coordinatewise McShane–Whitney extension into `PiLp ⊤ (fun _ : ι ↦ ℝ)` for any finite index
type `ι`. -/
theorem exists_lipschitzWith_extension_piLp_top {ι : Type*} [Fintype ι] {S : Set M} {c : ℝ≥0}
    {f : S → PiLp ⊤ (fun _ : ι ↦ ℝ)} (hf : LipschitzWith c f) :
    ∃ g : M → PiLp ⊤ (fun _ : ι ↦ ℝ), (∀ x : S, g x.1 = f x) ∧ LipschitzWith c g := by
  have hcoord : ∀ i : ι, ∃ g : M → ℝ, (∀ x : S, g x.1 = f x i) ∧ LipschitzWith c g := by
    intro i
    refine exists_lipschitzWith_extension_real (f := fun x : S ↦ f x i) fun x y ↦ ?_
    exact (PiLp.edist_apply_le (f x) (f y) i).trans (hf x y)
  choose g hg_ext hg_lip using hcoord
  refine ⟨fun x ↦ WithLp.toLp ⊤ (fun i ↦ g i x), fun x ↦ ?_, fun x y ↦ ?_⟩
  · ext i
    exact hg_ext i x
  · rw [PiLp.edist_eq_iSup]
    exact iSup_le fun i ↦ hg_lip i x y

/-- Upper bound `lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) ≤ 1` for every finite index type `ι`
and every extended pseudometric space `M`. -/
theorem lipschitzExtConst_piLp_top_le_one (ι : Type*) [Fintype ι] :
    lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) ≤ 1 := by
  simpa using lipschitzExtConst_le_of_forall_lipschitzWith zero_lt_one fun S c f hf ↦ by
    simpa using exists_lipschitzWith_extension_piLp_top hf

/-- Exact evaluation `lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) = 1` for every nonempty finite
index type `ι` whenever `M` has two points at strictly positive finite extended distance. -/
theorem lipschitzExtConst_piLp_top_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (hM : ∃ x y : M, 0 < edist x y ∧ edist x y < ⊤) :
    lipschitzExtConst M (PiLp ⊤ (fun _ : ι ↦ ℝ)) = 1 := by
  have : Nontrivial (PiLp ⊤ (fun _ : ι ↦ ℝ)) := by
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨0, WithLp.toLp ⊤ (fun _ ↦ 1), fun h ↦ ?_⟩
    exact zero_ne_one (congrArg (fun u : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ u i₀) h)
  exact le_antisymm (lipschitzExtConst_piLp_top_le_one ι) (one_le_lipschitzExtConst hM)

end McShaneWhitney

/-! ### 5. Kirszbraun extension between real inner product spaces -/

section Kirszbraun

/-- **Kirszbraun bound on subsets of a real inner product space.** For any subset `A` of a real
inner product space `E` and any real Hilbert space `X`, `lipschitzExtConst A X ≤ 1`. -/
theorem lipschitzExtConst_innerProductSpace_subtype_le_one {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (A : Set E) :
    lipschitzExtConst A X ≤ 1 := by
  simpa using lipschitzExtConst_le_of_forall_lipschitzWith (M := A) (X := X) zero_lt_one
    fun S c f hf ↦ by
      classical
      let S' : Set E := Subtype.val '' S
      have hmem : ∀ z : S', ∃ a : S, a.1.1 = z.1 := fun z ↦ by
        rcases z.2 with ⟨a, ha, hza⟩
        exact ⟨⟨a, ha⟩, hza⟩
      let liftS : S' → S := fun z ↦ (hmem z).choose
      have hlift_val : ∀ z : S', (liftS z).1.1 = z.1 := fun z ↦ (hmem z).choose_spec
      let f' : S' → X := fun z ↦ f (liftS z)
      have hf' : LipschitzWith c f' := fun x y ↦ by
        have h := hf (liftS x) (liftS y)
        simpa only [Subtype.edist_eq, hlift_val x, hlift_val y] using h
      obtain ⟨G, hG_lip, hG_ext⟩ := InnerProductSpace.exists_lipschitzWith_extension_subtype hf'
      refine ⟨fun a ↦ G a.1, fun x ↦ ?_, ?_⟩
      · have hx' : x.1.1 ∈ S' := ⟨x.1, x.2, rfl⟩
        have hlift_eq : liftS ⟨x.1.1, hx'⟩ = x :=
          Subtype.ext (Subtype.ext (hlift_val ⟨x.1.1, hx'⟩))
        have h := hG_ext ⟨x.1.1, hx'⟩
        simpa [f', hlift_eq] using h
      · rw [one_mul]
        intro a b
        exact hG_lip a.1 b.1

/-- **Kirszbraun bound on a real inner product space.** For any real inner product space `E` and
any real Hilbert space `X`, `lipschitzExtConst E X ≤ 1`. -/
theorem lipschitzExtConst_innerProductSpace_le_one {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    lipschitzExtConst E X ≤ 1 := by
  simpa using lipschitzExtConst_le_of_forall_lipschitzWith (M := E) (X := X) zero_lt_one
    fun S c f hf ↦ by
      obtain ⟨g, hg_lip, hg_ext⟩ := InnerProductSpace.exists_lipschitzWith_extension_subtype hf
      exact ⟨g, hg_ext, by simpa using hg_lip⟩

/-- Exact Kirszbraun evaluation `lipschitzExtConst A X = 1` for any nontrivial subset `A` of a
real inner product space `E` and any nontrivial real Hilbert space `X`. -/
theorem lipschitzExtConst_innerProductSpace_subtype_eq_one {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {A : Set E} (hA : A.Nontrivial) :
    lipschitzExtConst A X = 1 := by
  refine le_antisymm (lipschitzExtConst_innerProductSpace_subtype_le_one A) ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := hA
  refine one_le_lipschitzExtConst ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_⟩
  · simp [Subtype.edist_eq, edist_pos, hxy]
  · simp [Subtype.edist_eq, edist_lt_top]

end Kirszbraun

/-! ### 6. Rieffel's projection-constant domination and corollaries (under standard Lean axioms) -/

section Rieffel

/-- Helper: given a finite-dimensional nontrivial real normed space `X` and `ε ∈ (0, 1)`, there
exists a nonempty `F : Finset (StrongDual ℝ X)` of unit functionals providing a `(1 - ε)`-almost
isometric linear embedding `J : X →L[ℝ] PiLp ⊤ (fun _ : F ↦ ℝ)` in the same universe as `X`. -/
private lemma exists_almost_isometric_piLp_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (F : Finset (StrongDual ℝ X)) (_ : Nonempty F)
      (J : X →L[ℝ] PiLp ⊤ (fun _ : F ↦ ℝ)),
      (∀ x : X, ‖J x‖ ≤ ‖x‖) ∧ (∀ x : X, (1 - ε) * ‖x‖ ≤ ‖J x‖) := by
  classical
  have hcomp : IsCompact (Metric.sphere (0 : StrongDual ℝ X) 1) := isCompact_sphere 0 1
  have hcov : Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
      ⋃ φ ∈ Metric.sphere (0 : StrongDual ℝ X) 1, Metric.ball φ ε :=
    fun φ hφ ↦ Set.mem_biUnion hφ (Metric.mem_ball_self hε0)
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
    (fun φ _ ↦ Metric.isOpen_ball) hcov
  let F : Finset (StrongDual ℝ X) := hs_fin.toFinset
  have hF_norm : ∀ φ ∈ F, ‖φ‖ = 1 := by
    intro φ hφ
    have hmem : φ ∈ Metric.sphere (0 : StrongDual ℝ X) 1 := hs_sub (hs_fin.mem_toFinset.mp hφ)
    simpa [Metric.mem_sphere] using hmem
  have hF_net : ∀ ψ : StrongDual ℝ X, ‖ψ‖ = 1 → ∃ φ ∈ F, ‖ψ - φ‖ < ε := by
    intro ψ hψ
    have hmem : ψ ∈ ⋃ φ ∈ s, Metric.ball φ ε := hs_cov (by simpa [Metric.mem_sphere] using hψ)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨φ, hφs, hφb⟩
    refine ⟨φ, hs_fin.mem_toFinset.mpr hφs, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hφb
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨ψ₀, hψ₀_norm, -⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.mpr hx₀)
  obtain ⟨φ₀, hφ₀F, -⟩ := hF_net ψ₀ hψ₀_norm
  have hF_ne : Nonempty F := ⟨⟨φ₀, hφ₀F⟩⟩
  let J_lin : X →ₗ[ℝ] PiLp ⊤ (fun _ : F ↦ ℝ) :=
    (WithLp.linearEquiv ⊤ ℝ (F → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun φ : F ↦ φ.1.toLinearMap)
  have hJ_le : ∀ x : X, ‖J_lin x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul, PiLp.norm_eq_ciSup]
    refine ciSup_le fun φ : F ↦ ?_
    change ‖φ.1 x‖ ≤ ‖x‖
    exact (φ.1.le_opNorm x).trans_eq (by rw [hF_norm φ.1 φ.2, one_mul])
  let J : X →L[ℝ] PiLp ⊤ (fun _ : F ↦ ℝ) := J_lin.mkContinuous 1 hJ_le
  refine ⟨F, hF_ne, J, fun x ↦ by simpa [J] using hJ_le x, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    obtain ⟨φ, hφF, hφ_dist⟩ := hF_net ψ hψ_norm
    have hψ_eq : ψ x = ‖x‖ := by simpa using hψ_val
    have hdiff : |ψ x - φ x| ≤ ε * ‖x‖ := by
      calc
        |ψ x - φ x| = ‖(ψ - φ) x‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖ψ - φ‖ * ‖x‖ := (ψ - φ).le_opNorm x
        _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hφ_dist.le (norm_nonneg x)
    have hφ_ge : (1 - ε) * ‖x‖ ≤ |φ x| := by
      have hsub : ‖x‖ - ε * ‖x‖ ≤ φ x := by
        have := (abs_le.mp hdiff).2
        linarith
      calc
        (1 - ε) * ‖x‖ = ‖x‖ - ε * ‖x‖ := by ring
        _ ≤ φ x := hsub
        _ ≤ |φ x| := le_abs_self _
    have hcoord : |φ x| ≤ ‖J x‖ := by
      have h := PiLp.norm_apply_le (J x) ⟨φ, hφF⟩
      simpa [J, J_lin, Real.norm_eq_abs] using h
    exact hφ_ge.trans hcoord

/-- Helper: given `ε ∈ (0, 1)` and `δ > 0` on a finite-dimensional nontrivial real normed space `X`
with `projectionConstant ℝ X = lamP`, `lipschitzExtConst M X ≤ (1 - ε)⁻¹ * ((1 - ε)⁻¹ * lamP + δ)`.
-/
private lemma lipschitzExtConst_le_rieffel_approx {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    {lamP : ℝ≥0} (hlamP : (lamP : ℝ≥0∞) = NormedSpace.projectionConstant ℝ X)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    lipschitzExtConst M X ≤
      ENNReal.ofReal ((1 - ε)⁻¹ * ((1 - ε)⁻¹ * (lamP : ℝ) + δ)) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  obtain ⟨F, hF_ne, J, hJ_le, hJ_ge⟩ := exists_almost_isometric_piLp_top (X := X) hε0
  let Y := PiLp ⊤ (fun _ : F ↦ ℝ)
  let M₀ : Submodule ℝ Y := LinearMap.range J.toLinearMap
  have hJ_inj : Function.Injective J := by
    intro x₁ x₂ h
    have h0 : J (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hle := hJ_ge (x₁ - x₂)
    rw [h0, norm_zero] at hle
    have hn : ‖x₁ - x₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hle h1ε_pos
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  let eLin : X ≃ₗ[ℝ] M₀ := LinearEquiv.ofInjective J.toLinearMap hJ_inj
  let T_fwd : X →L[ℝ] M₀ := J.codRestrict M₀ fun x ↦ LinearMap.mem_range_self _ x
  have hT_fwd_norm : ‖T_fwd‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [T_fwd] using hJ_le x
  let T_inv : M₀ →L[ℝ] X :=
    eLin.symm.toLinearMap.mkContinuous (1 - ε)⁻¹ fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      have heq : eLin.symm y = x := by
        apply eLin.injective
        rw [eLin.apply_symm_apply]
        exact Subtype.ext hx.symm
      change ‖eLin.symm y‖ ≤ (1 - ε)⁻¹ * ‖y‖
      rw [heq]
      have hy : ‖y‖ = ‖J x‖ := by
        change ‖(y : Y)‖ = ‖J x‖
        rw [← hx]
        rfl
      rw [hy]
      exact (le_inv_mul_iff₀ h1ε_pos).mpr (hJ_ge x)
  have hT_inv_norm : ‖T_inv‖ ≤ (1 - ε)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr h1ε_pos.le) _
  let T : X ≃L[ℝ] M₀ :=
    { toLinearEquiv := eLin
      continuous_toFun := T_fwd.continuous
      continuous_invFun := T_inv.continuous }
  have hT_coe : (T : X →L[ℝ] M₀) = T_fwd := rfl
  have hT_symm_coe : (T.symm : M₀ →L[ℝ] X) = T_inv := rfl
  have hM₀_le : M₀.relativeProjectionConstant ≤ ENNReal.ofReal ((1 - ε)⁻¹ * (lamP : ℝ)) := by
    calc
      M₀.relativeProjectionConstant
        ≤ NormedSpace.projectionConstant ℝ M₀ :=
          M₀.relativeProjectionConstant_le_projectionConstant
      _ ≤ ‖(T : X →L[ℝ] M₀)‖ₑ * ‖(T.symm : M₀ →L[ℝ] X)‖ₑ *
            NormedSpace.projectionConstant ℝ X :=
          T.projectionConstant_le
      _ ≤ 1 * ENNReal.ofReal (1 - ε)⁻¹ * (lamP : ℝ≥0∞) := by
          rw [← hlamP, hT_coe, hT_symm_coe, ← ofReal_norm, ← ofReal_norm]
          have h1 : ENNReal.ofReal ‖T_fwd‖ ≤ 1 := ENNReal.ofReal_le_one.mpr hT_fwd_norm
          have h2 : ENNReal.ofReal ‖T_inv‖ ≤ ENNReal.ofReal (1 - ε)⁻¹ :=
            ENNReal.ofReal_le_ofReal hT_inv_norm
          exact mul_le_mul_left (mul_le_mul h1 h2 zero_le zero_le) (lamP : ℝ≥0∞)
      _ = ENNReal.ofReal ((1 - ε)⁻¹ * (lamP : ℝ)) := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr h1ε_pos.le)]
  have hM₀_lt : M₀.relativeProjectionConstant <
      ENNReal.ofReal ((1 - ε)⁻¹ * (lamP : ℝ) + δ) := by
    refine hM₀_le.trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  obtain ⟨P, hP_ret, hP_lt⟩ := Submodule.relativeProjectionConstant_lt_iff.mp hM₀_lt
  have hP_norm : ‖P‖ ≤ (1 - ε)⁻¹ * (lamP : ℝ) + δ := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hP_lt
    exact hP_lt.le
  let R : Y →L[ℝ] X := T_inv.comp P
  have hR_ret : ∀ x : X, R (J x) = x := by
    intro x
    have hP : P (T_fwd x) = T_fwd x := hP_ret (T_fwd x)
    change T_inv (P (T_fwd x)) = x
    rw [hP]
    exact T.symm_apply_apply x
  let μ_real : ℝ := (1 - ε)⁻¹ * ((1 - ε)⁻¹ * (lamP : ℝ) + δ)
  have hμ_pos : 0 < μ_real := by positivity
  have hR_norm : ‖R‖ ≤ μ_real :=
    (ContinuousLinearMap.opNorm_comp_le T_inv P).trans
      (mul_le_mul hT_inv_norm hP_norm (norm_nonneg P) (inv_nonneg.mpr h1ε_pos.le))
  let μ : ℝ≥0 := ⟨μ_real, hμ_pos.le⟩
  have hμ_nnpos : 0 < μ := hμ_pos
  have hR_lip : LipschitzWith μ R := R.lipschitzWith.weaken (by exact_mod_cast hR_norm)
  have hJ_lip : LipschitzWith 1 J :=
    J.lipschitzWith.weaken (by
      change ‖J‖ ≤ 1
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa using hJ_le x)
  have hle_μ : lipschitzExtConst M X ≤ (μ : ℝ≥0∞) := by
    refine lipschitzExtConst_le_of_forall_lipschitzWith hμ_nnpos fun S c f hf ↦ ?_
    have hJf : LipschitzWith c (fun x : S ↦ J (f x)) := by
      have hcomp := hJ_lip.comp hf
      rw [one_mul] at hcomp
      exact hcomp
    obtain ⟨G, hG_ext, hG_lip⟩ := exists_lipschitzWith_extension_piLp_top hJf
    refine ⟨fun x ↦ R (G x), fun x ↦ ?_, hR_lip.comp hG_lip⟩
    dsimp only
    rw [hG_ext x, hR_ret (f x)]
  have hμ_eq : (μ : ℝ≥0∞) = ENNReal.ofReal μ_real := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  exact hμ_eq ▸ hle_μ

/-- **Rieffel's projection-constant domination.** For every extended pseudometric space `M` and
every finite-dimensional real normed space `X`,
`Metric.lipschitzExtConst M X ≤ NormedSpace.projectionConstant ℝ X`. -/
theorem lipschitzExtConst_le_projectionConstant (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    lipschitzExtConst M X ≤ NormedSpace.projectionConstant ℝ X := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · simp
  · have hproj_lt_top : NormedSpace.projectionConstant ℝ X < ⊤ :=
      NormedSpace.projectionConstant_lt_top_of_finiteDimensional X
    lift NormedSpace.projectionConstant ℝ X to ℝ≥0 using hproj_lt_top.ne with lamP hlamP
    have hlamP_ge_one : (1 : ℝ≥0) ≤ lamP := by
      have h1 : (1 : ℝ≥0∞) ≤ NormedSpace.projectionConstant ℝ X :=
        NormedSpace.one_le_projectionConstant
      rw [← hlamP] at h1
      exact_mod_cast h1
    have hlamP_pos : (0 : ℝ) < (lamP : ℝ) :=
      lt_of_lt_of_le zero_lt_one (by exact_mod_cast hlamP_ge_one)
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    have hη_real : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
    let ε : ℝ := min (1 / 2) (η / (16 * (lamP : ℝ) + η))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη_real (by positivity))
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε1 : ε < 1 := lt_of_le_of_lt hε_half (by norm_num)
    have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
    have h1ε_pos : 0 < 1 - ε := by linarith
    have hinv_le : (1 - ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1ε_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hε_le_frac : ε ≤ η / (16 * (lamP : ℝ) + η) := min_le_right _ _
    have hε_mul : ε * (16 * (lamP : ℝ)) ≤ η := by
      have h1 : ε * (16 * (lamP : ℝ) + η) ≤ η :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (lamP : ℝ) + η)).mp hε_le_frac
      nlinarith
    let δ : ℝ := (η : ℝ) / 4
    have hδ0 : 0 < δ := by positivity
    have hmain : (1 - ε)⁻¹ * ((1 - ε)⁻¹ * (lamP : ℝ) + δ) ≤ (lamP : ℝ) + (η : ℝ) := by
      have hsq : (1 - ε)⁻¹ * (1 - ε)⁻¹ - 1 ≤ 8 * ε := by
        have hdiff : (1 - ε)⁻¹ * (1 - ε)⁻¹ - 1 = ε * (2 - ε) / ((1 - ε) * (1 - ε)) := by
          field_simp [h1ε_pos.ne']
          ring
        rw [hdiff, div_le_iff₀ (mul_pos h1ε_pos h1ε_pos)]
        have hdenom : (1 / 4 : ℝ) ≤ (1 - ε) * (1 - ε) := by nlinarith
        nlinarith
      have hterm1 : (1 - ε)⁻¹ * (1 - ε)⁻¹ * (lamP : ℝ) ≤ (lamP : ℝ) + (η : ℝ) / 2 := by
        have h1 : ((1 - ε)⁻¹ * (1 - ε)⁻¹ - 1) * (lamP : ℝ) ≤ (8 * ε) * (lamP : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hlamP_pos.le
        nlinarith
      have hterm2 : (1 - ε)⁻¹ * δ ≤ (η : ℝ) / 2 := by
        calc
          (1 - ε)⁻¹ * δ ≤ 2 * ((η : ℝ) / 4) := mul_le_mul_of_nonneg_right hinv_le hδ0.le
          _ = (η : ℝ) / 2 := by ring
      calc
        (1 - ε)⁻¹ * ((1 - ε)⁻¹ * (lamP : ℝ) + δ)
          = (1 - ε)⁻¹ * (1 - ε)⁻¹ * (lamP : ℝ) + (1 - ε)⁻¹ * δ := by ring
        _ ≤ ((lamP : ℝ) + (η : ℝ) / 2) + (η : ℝ) / 2 := add_le_add hterm1 hterm2
        _ = (lamP : ℝ) + (η : ℝ) := by ring
    calc
      lipschitzExtConst M X
        ≤ ENNReal.ofReal ((1 - ε)⁻¹ * ((1 - ε)⁻¹ * (lamP : ℝ) + δ)) :=
          lipschitzExtConst_le_rieffel_approx hlamP hε0 hε1 hδ0
      _ ≤ ENNReal.ofReal ((lamP : ℝ) + (η : ℝ)) := ENNReal.ofReal_le_ofReal hmain
      _ = (lamP : ℝ≥0∞) + (η : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (NNReal.coe_nonneg lamP) (NNReal.coe_nonneg η),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Kadec–Snobar–Rieffel bound.** Every finite-dimensional real normed space `X` satisfies
`lipschitzExtConst M X ≤ ENNReal.ofReal (Real.sqrt (Module.finrank ℝ X))`. -/
theorem lipschitzExtConst_le_sqrt_finrank (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    lipschitzExtConst M X ≤ ENNReal.ofReal (Real.sqrt (Module.finrank ℝ X)) :=
  (lipschitzExtConst_le_projectionConstant M X).trans
    (NormedSpace.projectionConstant_le_sqrt_finrank X)

/-- **Grünbaum–Rieffel bound (standard Lean axioms only).** Every real inner product space `X` with
`Module.finrank ℝ X ≤ 2` satisfies `lipschitzExtConst M X ≤ ENNReal.ofReal (4 / Real.pi)`. -/
theorem lipschitzExtConst_le_four_div_pi_of_innerProductSpace_finrank_le_two (M X : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (h : Module.finrank ℝ X ≤ 2) :
    lipschitzExtConst M X ≤ ENNReal.ofReal (4 / Real.pi) :=
  (lipschitzExtConst_le_projectionConstant M X).trans
    (NormedSpace.projectionConstant_le_four_div_pi_of_innerProductSpace_finrank_le_two h)

end Rieffel

end Metric
