/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# `p`-Normed Quasi-Banach Spaces, Aoki–Rolewicz Renorming, and Baire Principles

Self-contained development of complete `p`-normed quasi-Banach spaces (`0 < p ≤ 1`), induced
complete `p`-metrics and Baire spaces, operator quasi-norms, Aoki–Rolewicz `p`-renorming via
Frink's dyadic chain inequality, `p`-convex absolute series convergence, and the Baire-category
principles (Banach–Steinhaus, Open Mapping, Bounded Inverse, and Closed Graph) with concrete
non-degenerate positive and negative witnesses, under standard Lean axioms.

## Main declarations

* `PaperLib.Condensed.NuclearLiquidSolid.IsPNormedQuasiBanach`, `.pMetricSpace`,
  `.baireSpace_pMetricSpace`: complete `p`-normed quasi-Banach spaces (`0 < p ≤ 1`) and their
  induced complete `p`-metric spaces.
* `PaperLib.Condensed.NuclearLiquidSolid.IsPNormedQuasiBanach.opQuasiNorm`,
  `.aokiRolewicz_pSubadditive_triangle`: operator quasi-norm and sharp `p`-subadditive triangle
  inequality.
* `PaperLib.Condensed.NuclearLiquidSolid.IsQuasiNormFun`, `.aokiRolewiczExponent`,
  `.pNormRenorm`, `.aokiRolewicz_renorm_equiv`: Frink's dyadic chain inequality and Aoki–Rolewicz
  `p`-renorming.
* `PaperLib.Condensed.NuclearLiquidSolid.summable_of_summable_norm_rpow`,
  `.banachSteinhaus_pNormed`, `.openMapping_pNormed`, `.boundedInverse_pNormed`,
  `.closedGraph_pNormed`: `p`-convex series convergence and Baire-category theorems.
-/

public section

open Filter Finset Function Set
open Real (rpow_nonneg rpow_pos_of_pos rpow_le_rpow rpow_lt_rpow rpow_le_rpow_iff
  rpow_lt_rpow_iff mul_rpow rpow_mul zero_rpow rpow_one rpow_eq_zero)
open scoped Topology

namespace PaperLib.Condensed.NuclearLiquidSolid

universe u v w

private lemma rpow_mul_one_div {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) : (a ^ p) ^ (1 / p) = a := by
  rw [← rpow_mul ha, mul_one_div_cancel hp.ne', rpow_one]

private lemma rpow_one_div_mul {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) : (a ^ (1 / p)) ^ p = a := by
  rw [← rpow_mul ha, one_div_mul_cancel hp.ne', rpow_one]

private lemma rpow_div_cancel {a p r : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hr : 0 < r) :
    (a ^ (r / p)) ^ (p / r) = a := by
  rw [← rpow_mul ha, show r / p * (p / r) = 1 by field_simp [hp.ne', hr.ne'], rpow_one]

/-! ### Section 1: `IsPNormedQuasiBanach` and Core Functional-Analytic Structure -/

/-- A complete `p`-normed quasi-Banach space over a normed field `𝕜` (`0 < p ≤ 1`). -/
class IsPNormedQuasiBanach (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] (p : ℝ) : Prop where
  /-- Positivity of the subadditivity exponent `p`. -/
  hp_pos : 0 < p
  /-- Upper bound `p ≤ 1` for `p`-convexity. -/
  hp_le : p ≤ 1
  /-- Nonnegativity of the `p`-norm. -/
  norm_nonneg' : ∀ x : E, 0 ≤ ‖x‖
  /-- Definiteness of the `p`-norm. -/
  eq_zero_of_norm_eq_zero' : ∀ x : E, ‖x‖ = 0 → x = 0
  /-- Absolute `1`-homogeneity under scalar multiplication. -/
  norm_smul' : ∀ (c : 𝕜) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖
  /-- `p`-subadditivity `‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`. -/
  norm_add_rpow_le' : ∀ x y : E, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p
  /-- Sequential completeness in the induced `p`-metric `d(x, y) = ‖x - y‖ ^ p`. -/
  cauchySeq_converges' : ∀ u : ℕ → E,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ^ p < ε) →
    ∃ l : E, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖u n - l‖ ^ p < ε

namespace IsPNormedQuasiBanach

section BasicAPI

variable {𝕜 : Type u} {E : Type v} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [Norm E] {p : ℝ}
variable (h : IsPNormedQuasiBanach 𝕜 E p)
include h

/-- Every element of a `p`-normed quasi-Banach space has nonnegative norm. -/
theorem norm_nonneg (x : E) : 0 ≤ ‖x‖ := h.norm_nonneg' x

/-- Scalar homogeneity `‖c • x‖ = ‖c‖ * ‖x‖`. -/
theorem norm_smul (c : 𝕜) (x : E) : ‖c • x‖ = ‖c‖ * ‖x‖ := h.norm_smul' c x

/-- The norm of `0` vanishes. -/
theorem norm_zero : ‖(0 : E)‖ = 0 := by simpa using h.norm_smul (0 : 𝕜) (0 : E)

/-- Definiteness characterization `‖x‖ = 0 ↔ x = 0`. -/
theorem norm_eq_zero {x : E} : ‖x‖ = 0 ↔ x = 0 :=
  ⟨h.eq_zero_of_norm_eq_zero' x, fun hx ↦ hx ▸ h.norm_zero⟩

/-- Positivity characterization `0 < ‖x‖ ↔ x ≠ 0`. -/
theorem norm_pos_iff {x : E} : 0 < ‖x‖ ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (h.norm_nonneg x), ne_comm, not_iff_not, h.norm_eq_zero]

/-- Negation invariance `‖-x‖ = ‖x‖`. -/
theorem norm_neg (x : E) : ‖-x‖ = ‖x‖ := by simpa using h.norm_smul (-1 : 𝕜) x

/-- Symmetry of the `p`-norm difference `‖x - y‖ = ‖y - x‖`. -/
theorem norm_sub_comm (x y : E) : ‖x - y‖ = ‖y - x‖ := by
  rw [← h.norm_neg (x - y), neg_sub]

/-- `p`-subadditivity `‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`. -/
theorem norm_add_rpow_le (x y : E) : ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p :=
  h.norm_add_rpow_le' x y

/-- `p`-subadditivity for differences `‖x - y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`. -/
theorem norm_sub_rpow_le (x y : E) : ‖x - y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
  rw [sub_eq_add_neg, ← h.norm_neg y]; exact h.norm_add_rpow_le x (-y)

/-- Reverse `p`-triangle inequality `|‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ ^ p`. -/
theorem abs_norm_rpow_sub_le (x y : E) : |‖x‖ ^ p - ‖y‖ ^ p| ≤ ‖x - y‖ ^ p := by
  have h1 := h.norm_add_rpow_le x (y - x); rw [add_sub_cancel, h.norm_sub_comm] at h1
  have h2 := h.norm_add_rpow_le y (x - y); rw [add_sub_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quasi-triangle inequality `‖x + y‖ ≤ 2 ^ (1 / p - 1) * (‖x‖ + ‖y‖)`. -/
theorem norm_add_le_rpow_const (x y : E) :
    ‖x + y‖ ≤ (2 : ℝ) ^ (1 / p - 1) * (‖x‖ + ‖y‖) := by
  have hxy := add_nonneg (h.norm_nonneg x) (h.norm_nonneg y)
  have h2 := mul_le_mul_of_nonneg_left ((Real.concaveOn_rpow h.hp_pos.le h.hp_le).2
    (h.norm_nonneg x) (h.norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) zero_le_two
  simp only [smul_eq_mul] at h2
  rw [show 2 * (1 / 2 * ‖x‖ ^ p + 1 / 2 * ‖y‖ ^ p) = ‖x‖ ^ p + ‖y‖ ^ p by ring,
    show 1 / 2 * ‖x‖ + 1 / 2 * ‖y‖ = (‖x‖ + ‖y‖) / 2 by ring,
    Real.div_rpow hxy zero_le_two] at h2
  exact (rpow_le_rpow_iff (h.norm_nonneg _)
    (mul_nonneg (rpow_nonneg zero_le_two _) hxy) h.hp_pos).mp (by
      rw [mul_rpow (rpow_nonneg zero_le_two _) hxy, ← rpow_mul zero_le_two,
        show (1 / p - 1) * p = 1 - p by field_simp [h.hp_pos.ne']]
      exact (h.norm_add_rpow_le x y).trans
        (h2.trans_eq (by rw [Real.rpow_sub zero_lt_two, rpow_one]; ring)))

/-- Exponent monotonicity: every `p`-normed quasi-Banach space is `r`-normed for `0 < r ≤ p`. -/
theorem of_le {r : ℝ} (hr₀ : 0 < r) (hrp : r ≤ p) : IsPNormedQuasiBanach 𝕜 E r where
  hp_pos := hr₀
  hp_le := hrp.trans h.hp_le
  norm_nonneg' := h.norm_nonneg
  eq_zero_of_norm_eq_zero' := h.eq_zero_of_norm_eq_zero'
  norm_smul' := h.norm_smul
  norm_add_rpow_le' x y := by
    have hrw : ∀ z : E, ‖z‖ ^ r = (‖z‖ ^ p) ^ (r / p) := fun z ↦ by
      rw [← rpow_mul (h.norm_nonneg z), mul_div_cancel₀ r h.hp_pos.ne']
    rw [hrw, hrw, hrw]
    exact (rpow_le_rpow (rpow_nonneg (h.norm_nonneg _) p) (h.norm_add_rpow_le x y)
      (div_pos hr₀ h.hp_pos).le).trans
      (Real.rpow_add_le_add_rpow (rpow_nonneg (h.norm_nonneg x) p)
        (rpow_nonneg (h.norm_nonneg y) p) (div_pos hr₀ h.hp_pos).le ((div_le_one h.hp_pos).mpr hrp))
  cauchySeq_converges' u hu := by
    have hsc : ∀ {a b ε : ℝ} {x : E}, 0 < a → 0 < b → 0 < ε → ‖x‖ ^ a < ε ^ (a / b) →
        ‖x‖ ^ b < ε := fun {a b ε x} ha hb hε hlt ↦ by
      have hp := rpow_lt_rpow (rpow_nonneg (h.norm_nonneg x) a) hlt (div_pos hb ha)
      rwa [← rpow_mul (h.norm_nonneg x), mul_div_cancel₀ b ha.ne', rpow_div_cancel hε.le hb ha]
        at hp
    obtain ⟨l, hl⟩ := h.cauchySeq_converges' u fun ε hε ↦
      let ⟨N, hN⟩ := hu (ε ^ (r / p)) (rpow_pos_of_pos hε _)
      ⟨N, fun m hm n hn ↦ hsc hr₀ h.hp_pos hε (hN m hm n hn)⟩
    exact ⟨l, fun ε hε ↦ let ⟨N, hN⟩ := hl (ε ^ (p / r)) (rpow_pos_of_pos hε _)
      ⟨N, fun n hn ↦ hsc h.hp_pos hr₀ hε (hN n hn)⟩⟩

/-- Induced translation-invariant metric space `d(x, y) = ‖x - y‖ ^ p`. -/
@[expose, instance_reducible] noncomputable def pMetricSpace : MetricSpace E where
  dist x y := ‖x - y‖ ^ p
  edist x y := ENNReal.ofReal (‖x - y‖ ^ p)
  edist_dist _ _ := rfl
  dist_self x := by rw [sub_self, h.norm_zero, zero_rpow h.hp_pos.ne']
  dist_comm x y := by rw [h.norm_sub_comm]
  dist_triangle x y z := by
    rw [show x - z = (x - y) + (y - z) by abel]; exact h.norm_add_rpow_le _ _
  eq_of_dist_eq_zero {x y} hxy := sub_eq_zero.mp <|
    h.norm_eq_zero.mp ((rpow_eq_zero (h.norm_nonneg _) h.hp_pos.ne').mp hxy)

/-- Topology induced by `pMetricSpace`. -/
noncomputable abbrev pTop : TopologicalSpace E := h.pMetricSpace.toUniformSpace.toTopologicalSpace

/-- Distance formula in the induced `p`-metric space. -/
@[simp] theorem pMetricSpace_dist (x y : E) : @dist E h.pMetricSpace.toDist x y = ‖x - y‖ ^ p :=
  rfl

/-- Completeness of the induced `p`-metric uniform structure. -/
theorem completeSpace_pMetricSpace : @CompleteSpace E h.pMetricSpace.toUniformSpace := by
  let _ := h.pMetricSpace
  exact Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    let ⟨l, hl⟩ := h.cauchySeq_converges' u (Metric.cauchySeq_iff.mp hu)
    ⟨l, Metric.tendsto_atTop.mpr hl⟩

/-- Baire property of the induced `p`-metric topology. -/
theorem baireSpace_pMetricSpace : @BaireSpace E h.pTop := by
  let _ := h.pMetricSpace; let _ := h.completeSpace_pMetricSpace
  exact BaireSpace.of_completelyPseudoMetrizable

/-- Continuity of `x ↦ ‖x‖` in the `p`-metric topology. -/
theorem continuous_norm : @Continuous E ℝ h.pTop _ norm := by
  let _ := h.pMetricSpace
  convert (Real.continuous_rpow_const (one_div_nonneg.mpr h.hp_pos.le)).comp
    (Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
      rw [Real.dist_eq]; exact (h.abs_norm_rpow_sub_le y x).trans_lt hy⟩) using 1
  exact funext fun x ↦ (rpow_mul_one_div (h.norm_nonneg x) h.hp_pos).symm

/-- Continuity of addition in the `p`-metric topology. -/
theorem continuous_add :
    @Continuous (E × E) E (@instTopologicalSpaceProd E E h.pTop h.pTop) h.pTop
      (fun z ↦ z.1 + z.2) := by
  let _ := h.pMetricSpace
  exact Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε / 2, half_pos hε, fun w hw ↦ by
    rw [Prod.dist_eq, h.pMetricSpace_dist, h.pMetricSpace_dist] at hw
    rw [h.pMetricSpace_dist, show (w.1 + w.2) - (z.1 + z.2) = (w.1 - z.1) + (w.2 - z.2) by abel]
    exact (h.norm_add_rpow_le _ _).trans_lt
      (by linarith [(le_max_left _ _).trans_lt hw, (le_max_right _ _).trans_lt hw])⟩

/-- Continuity of negation in the `p`-metric topology. -/
theorem continuous_neg : @Continuous E E h.pTop h.pTop Neg.neg := by
  let _ := h.pMetricSpace
  exact Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rwa [h.pMetricSpace_dist, show -y - -x = -(y - x) by abel, h.norm_neg]⟩

/-- Continuity of subtraction in the `p`-metric topology. -/
theorem continuous_sub :
    @Continuous (E × E) E (@instTopologicalSpaceProd E E h.pTop h.pTop) h.pTop
      (fun z ↦ z.1 - z.2) := by
  let _ := h.pMetricSpace
  exact (show (fun z : E × E ↦ z.1 - z.2) = (fun z ↦ z.1 + z.2) ∘ fun z ↦ (z.1, -z.2) from
    funext fun _ ↦ sub_eq_add_neg _ _) ▸
    h.continuous_add.comp (continuous_fst.prodMk (h.continuous_neg.comp continuous_snd))

/-- Every closed `𝕜`-subspace inherits a complete `p`-normed quasi-Banach structure. -/
theorem closedSubspace (W : Submodule 𝕜 E) (hW : @IsClosed E h.pTop (W : Set E)) :
    @IsPNormedQuasiBanach 𝕜 W _ _ _ ⟨fun x ↦ ‖x.1‖⟩ p := by
  let _ : Norm W := ⟨fun x ↦ ‖x.1‖⟩; let _ := h.pMetricSpace
  exact {
    hp_pos := h.hp_pos
    hp_le := h.hp_le
    norm_nonneg' := fun x ↦ h.norm_nonneg x.1
    eq_zero_of_norm_eq_zero' := fun x hx ↦ Subtype.ext (h.norm_eq_zero.mp hx)
    norm_smul' := fun c x ↦ h.norm_smul c x.1
    norm_add_rpow_le' := fun x y ↦ h.norm_add_rpow_le x.1 y.1
    cauchySeq_converges' := fun u hu ↦
      let ⟨l, hl⟩ := h.cauchySeq_converges' (fun n ↦ (u n).1) hu
      ⟨⟨l, hW.mem_of_tendsto (Metric.tendsto_atTop.mpr hl)
        (Eventually.of_forall fun n ↦ (u n).2)⟩, hl⟩ }

/-- Binary product of complete `p`-normed quasi-Banach spaces under
`‖(x, y)‖ = (‖x‖ ^ p + ‖y‖ ^ p) ^ (1 / p)`. -/
theorem prod {F : Type w} [AddCommGroup F] [Module 𝕜 F] [Norm F]
    (hF : IsPNormedQuasiBanach 𝕜 F p) :
    @IsPNormedQuasiBanach 𝕜 (E × F) _ _ _ ⟨fun z ↦ (‖z.1‖ ^ p + ‖z.2‖ ^ p) ^ (1 / p)⟩ p := by
  let _ : Norm (E × F) := ⟨fun z ↦ (‖z.1‖ ^ p + ‖z.2‖ ^ p) ^ (1 / p)⟩
  have hnn : ∀ z : E × F, 0 ≤ ‖z.1‖ ^ p + ‖z.2‖ ^ p := fun z ↦
    add_nonneg (rpow_nonneg (h.norm_nonneg _) p) (rpow_nonneg (hF.norm_nonneg _) p)
  have hrp : ∀ z : E × F, ‖z‖ ^ p = ‖z.1‖ ^ p + ‖z.2‖ ^ p := fun z ↦
    rpow_one_div_mul (hnn z) h.hp_pos
  exact {
    hp_pos := h.hp_pos
    hp_le := h.hp_le
    norm_nonneg' := fun z ↦ rpow_nonneg (hnn z) _
    eq_zero_of_norm_eq_zero' := fun z hz ↦ by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (rpow_nonneg (h.norm_nonneg z.1) p)
        (rpow_nonneg (hF.norm_nonneg z.2) p)).mp (by rw [← hrp z, hz, zero_rpow h.hp_pos.ne'])
      exact Prod.ext (h.norm_eq_zero.mp ((rpow_eq_zero (h.norm_nonneg _) h.hp_pos.ne').mp h1))
        (hF.norm_eq_zero.mp ((rpow_eq_zero (hF.norm_nonneg _) h.hp_pos.ne').mp h2))
    norm_smul' := fun c z ↦ by
      change (‖c • z.1‖ ^ p + ‖c • z.2‖ ^ p) ^ (1 / p) =
        ‖c‖ * (‖z.1‖ ^ p + ‖z.2‖ ^ p) ^ (1 / p)
      rw [h.norm_smul, hF.norm_smul, mul_rpow (_root_.norm_nonneg c) (h.norm_nonneg _),
        mul_rpow (_root_.norm_nonneg c) (hF.norm_nonneg _), ← mul_add,
        mul_rpow (rpow_nonneg (_root_.norm_nonneg c) p) (hnn z),
        rpow_mul_one_div (_root_.norm_nonneg c) h.hp_pos]
    norm_add_rpow_le' := fun z w ↦ by
      rw [hrp, hrp, hrp, Prod.fst_add, Prod.snd_add]
      linarith [h.norm_add_rpow_le z.1 w.1, hF.norm_add_rpow_le z.2 w.2]
    cauchySeq_converges' := fun u hu ↦ by
      obtain ⟨l₁, hl₁⟩ := h.cauchySeq_converges' (fun n ↦ (u n).1) fun ε hε ↦
        let ⟨N, hN⟩ := hu ε hε; ⟨N, fun m hm n hn ↦ by
          have hlt := hrp (u m - u n) ▸ hN m hm n hn
          rw [Prod.fst_sub, Prod.snd_sub] at hlt
          linarith [rpow_nonneg (hF.norm_nonneg ((u m).2 - (u n).2)) p]⟩
      obtain ⟨l₂, hl₂⟩ := hF.cauchySeq_converges' (fun n ↦ (u n).2) fun ε hε ↦
        let ⟨N, hN⟩ := hu ε hε; ⟨N, fun m hm n hn ↦ by
          have hlt := hrp (u m - u n) ▸ hN m hm n hn
          rw [Prod.fst_sub, Prod.snd_sub] at hlt
          linarith [rpow_nonneg (h.norm_nonneg ((u m).1 - (u n).1)) p]⟩
      refine ⟨(l₁, l₂), fun ε hε ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := hl₁ (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hl₂ (ε / 2) (half_pos hε)
      exact ⟨max N₁ N₂, fun n hn ↦ by
        rw [hrp, Prod.fst_sub, Prod.snd_sub]
        linarith [hN₁ n (le_trans (le_max_left _ _) hn),
          hN₂ n (le_trans (le_max_right _ _) hn)]⟩ }

end BasicAPI

/-- Every Banach space over `𝕜` is a complete `1`-normed quasi-Banach space. -/
theorem ofBanach {𝕜 : Type u} {E : Type v} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    IsPNormedQuasiBanach 𝕜 E 1 where
  hp_pos := zero_lt_one
  hp_le := le_rfl
  norm_nonneg' := _root_.norm_nonneg
  eq_zero_of_norm_eq_zero' _ hx := _root_.norm_eq_zero.mp hx
  norm_smul' := _root_.norm_smul
  norm_add_rpow_le' x y := by simp only [rpow_one]; exact norm_add_le x y
  cauchySeq_converges' u hu := by
    have hcu : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := hu ε hε
      ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm, rpow_one] using hN m hm n hn⟩
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcu
    exact ⟨l, fun ε hε ↦ let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
      ⟨N, fun n hn ↦ by simpa [dist_eq_norm, rpow_one] using hN n hn⟩⟩

section LinearOperators

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [AddCommGroup F] [Module 𝕜 F] [Norm F] {p q : ℝ}

/-- A linear map between `p`- and `q`-normed quasi-Banach spaces is continuous iff norm-bounded. -/
theorem continuous_linearMap_iff_bounded (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F) :
    @Continuous E F hE.pTop hF.pTop T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  let _ := hE.pMetricSpace; let _ := hF.pMetricSpace; constructor
  · intro hcont; obtain ⟨δ, hδ, hball⟩ := (Metric.continuous_iff.mp hcont) 0 1 zero_lt_one
    have hrad : 0 < (δ / 2) ^ (1 / p) := rpow_pos_of_pos (half_pos hδ) _
    refine ⟨((δ / 2) ^ (1 / p))⁻¹, inv_nonneg.mpr hrad.le, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · rw [hx, map_zero, hF.norm_zero, hE.norm_zero, mul_zero]
    · have hnx := hE.norm_pos_iff.mpr hx; set r : ℝ := (δ / 2) ^ (1 / p) / ‖x‖ with hr_d
      have hr : 0 < r := div_pos hrad hnx
      have hTle : ‖T ((r : 𝕜) • x)‖ ≤ 1 := (rpow_le_rpow_iff (hF.norm_nonneg _) zero_le_one
        hF.hp_pos).mp (by
          rw [Real.one_rpow]; exact (show ‖T ((r : 𝕜) • x)‖ ^ q < 1 by
            simpa [hF.pMetricSpace_dist] using hball ((r : 𝕜) • x) (by
              rw [hE.pMetricSpace_dist, sub_zero, hE.norm_smul, RCLike.norm_ofReal, abs_of_pos hr,
                hr_d, div_mul_cancel₀ _ hnx.ne', rpow_one_div_mul (half_pos hδ).le hE.hp_pos]
              linarith)).le)
      rw [map_smul, hF.norm_smul, RCLike.norm_ofReal, abs_of_pos hr] at hTle
      have hm := mul_le_mul_of_nonneg_left hTle (inv_nonneg.mpr hr.le)
      rw [inv_mul_cancel_left₀ hr.ne', mul_one, hr_d, inv_div, div_eq_inv_mul] at hm; linarith
  · rintro ⟨C, _, hbound⟩; refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    have hC1 : 0 < C + 1 := by linarith
    refine ⟨(ε ^ (1 / q) / (C + 1)) ^ p,
      rpow_pos_of_pos (div_pos (rpow_pos_of_pos hε _) hC1) p, fun y hy ↦ ?_⟩
    rw [hF.pMetricSpace_dist, ← map_sub]; rw [hE.pMetricSpace_dist] at hy
    have hp := rpow_lt_rpow (hF.norm_nonneg _) (((hbound (y - x)).trans
      (by nlinarith [hE.norm_nonneg (y - x)])).trans_lt ((mul_lt_mul_of_pos_left
      ((rpow_lt_rpow_iff (hE.norm_nonneg _) (div_nonneg (rpow_nonneg hε.le _) hC1.le)
        hE.hp_pos).mp hy) hC1).trans_eq (mul_div_cancel₀ _ hC1.ne'))) hF.hp_pos
    rwa [rpow_one_div_mul hε.le hF.hp_pos] at hp

/-- Operator quasi-norm of a linear map between quasi-Banach spaces. -/
@[expose] noncomputable def opQuasiNorm (T : E →ₗ[𝕜] F) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖}

/-- Definitional unfolding of `opQuasiNorm`. -/
theorem opQuasiNorm_def (T : E →ₗ[𝕜] F) :
    opQuasiNorm T = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖} := by rfl

/-- Nonnegativity of `opQuasiNorm`. -/
theorem opQuasiNorm_nonneg (T : E →ₗ[𝕜] F) : 0 ≤ opQuasiNorm T :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- The operator quasi-norm of `0` vanishes. -/
theorem opQuasiNorm_zero (hF : IsPNormedQuasiBanach 𝕜 F q) :
    opQuasiNorm (0 : E →ₗ[𝕜] F) = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ ⟨le_rfl, fun _ ↦ by simp [hF.norm_zero]⟩)
    (opQuasiNorm_nonneg 0)

/-- Upper bound on `opQuasiNorm T` from an explicit operator constant `C ≥ 0`. -/
theorem opQuasiNorm_le_of_bound (T : E →ₗ[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ x : E, ‖T x‖ ≤ C * ‖x‖) : opQuasiNorm T ≤ C :=
  csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hC, hT⟩

/-- Every bounded linear map satisfies `‖T x‖ ≤ opQuasiNorm T * ‖x‖`. -/
theorem norm_map_le_opQuasiNorm (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) (x : E) :
    ‖T x‖ ≤ opQuasiNorm T * ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero, hF.norm_zero, hE.norm_zero, mul_zero]
  · have hnx := hE.norm_pos_iff.mpr hx
    exact (div_le_iff₀ hnx).mp (le_csInf hbdd fun _ hC ↦ (div_le_iff₀ hnx).mpr (hC.2 x))

/-- Scalar homogeneity of `opQuasiNorm`. -/
theorem opQuasiNorm_smul (hE : IsPNormedQuasiBanach 𝕜 E p) (hF : IsPNormedQuasiBanach 𝕜 F q)
    (c : 𝕜) (T : E →ₗ[𝕜] F) (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) :
    opQuasiNorm (c • T) = ‖c‖ * opQuasiNorm T := by
  by_cases hc : c = 0
  · simp [hc, opQuasiNorm_zero hF]
  · have hnc : 0 < ‖c‖ := _root_.norm_pos_iff.mpr hc; obtain ⟨C, hC, hT⟩ := hbdd
    have hbdd' : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖(c • T) x‖ ≤ C * ‖x‖ :=
      ⟨‖c‖ * C, mul_nonneg hnc.le hC, fun x ↦ by
        rw [LinearMap.smul_apply, hF.norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hT x) hnc.le⟩
    refine le_antisymm (opQuasiNorm_le_of_bound (c • T) (mul_nonneg hnc.le (opQuasiNorm_nonneg T))
      fun x ↦ by rw [LinearMap.smul_apply, hF.norm_smul, mul_assoc]
                 exact mul_le_mul_of_nonneg_left
                   (norm_map_le_opQuasiNorm hE hF T ⟨C, hC, hT⟩ x) hnc.le)
      ((mul_comm _ _).trans_le ((le_div_iff₀ hnc).mp (opQuasiNorm_le_of_bound T
        (div_nonneg (opQuasiNorm_nonneg (c • T)) hnc.le) fun x ↦ by
          have h1 := norm_map_le_opQuasiNorm hE hF (c • T) hbdd' x
          rw [LinearMap.smul_apply, hF.norm_smul] at h1
          rw [div_mul_eq_mul_div, le_div_iff₀ hnc]; linarith)))

/-- `q`-subadditivity of `opQuasiNorm` for operators into a `q`-normed quasi-Banach space. -/
theorem opQuasiNorm_add_rpow_le (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T S : E →ₗ[𝕜] F)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖S x‖ ≤ C * ‖x‖) :
    opQuasiNorm (T + S) ^ q ≤ opQuasiNorm T ^ q + opQuasiNorm S ^ q := by
  have hnn : 0 ≤ opQuasiNorm T ^ q + opQuasiNorm S ^ q :=
    add_nonneg (rpow_nonneg (opQuasiNorm_nonneg T) q) (rpow_nonneg (opQuasiNorm_nonneg S) q)
  refine (rpow_le_rpow (opQuasiNorm_nonneg _)
    (opQuasiNorm_le_of_bound (T + S) (rpow_nonneg hnn _) fun x ↦
      (rpow_le_rpow_iff (hF.norm_nonneg _) (mul_nonneg (rpow_nonneg hnn _) (hE.norm_nonneg x))
        hF.hp_pos).mp (by
          rw [LinearMap.add_apply, mul_rpow (rpow_nonneg hnn _) (hE.norm_nonneg x),
            rpow_one_div_mul hnn hF.hp_pos, add_mul]
          exact (hF.norm_add_rpow_le _ _).trans ((add_le_add
            (rpow_le_rpow (hF.norm_nonneg _) (norm_map_le_opQuasiNorm hE hF T hT x) hF.hp_pos.le)
            (rpow_le_rpow (hF.norm_nonneg _) (norm_map_le_opQuasiNorm hE hF S hS x) hF.hp_pos.le)
            ).trans_eq (by rw [mul_rpow (opQuasiNorm_nonneg T) (hE.norm_nonneg x),
              mul_rpow (opQuasiNorm_nonneg S) (hE.norm_nonneg x)]))))
    hF.hp_pos.le).trans_eq (rpow_one_div_mul hnn hF.hp_pos)

/-- Submultiplicativity of `opQuasiNorm` under composition. -/
theorem opQuasiNorm_comp_le {G : Type*} [AddCommGroup G] [Module 𝕜 G] [Norm G] {r : ℝ}
    (hE : IsPNormedQuasiBanach 𝕜 E p) (hF : IsPNormedQuasiBanach 𝕜 F q)
    (hG : IsPNormedQuasiBanach 𝕜 G r) (S : F →ₗ[𝕜] G) (T : E →ₗ[𝕜] F)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ‖S y‖ ≤ C * ‖y‖)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) :
    opQuasiNorm (S.comp T) ≤ opQuasiNorm S * opQuasiNorm T :=
  opQuasiNorm_le_of_bound (S.comp T) (mul_nonneg (opQuasiNorm_nonneg S) (opQuasiNorm_nonneg T))
    fun x ↦ ((norm_map_le_opQuasiNorm hF hG S hS (T x)).trans (mul_le_mul_of_nonneg_left
      (norm_map_le_opQuasiNorm hE hF T hT x) (opQuasiNorm_nonneg S))).trans_eq (by ring)

end LinearOperators

end IsPNormedQuasiBanach

/-! ### Section 2: Aoki–Rolewicz Theorem, `p`-Convex Series, and Baire Principles -/

section AokiRolewiczAndPrinciples

/-- Finite `p`-subadditive triangle inequality `‖∑ i ∈ s, x i‖ ^ p ≤ ∑ i ∈ s, ‖x i‖ ^ p`. -/
theorem aokiRolewicz_pSubadditive_triangle {𝕜 : Type u} {E : Type v} {ι : Type*}
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [Norm E] {p : ℝ}
    (h : IsPNormedQuasiBanach 𝕜 E p) (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, x i‖ ^ p ≤ ∑ i ∈ s, ‖x i‖ ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.norm_zero, zero_rpow h.hp_pos.ne']
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h.norm_add_rpow_le (x a) _).trans (add_le_add le_rfl ih)

/-- A `K`-quasi-norm functional `N : E → ℝ` on a vector space `E` over `𝕜 ∈ {ℝ, ℂ}`. -/
structure IsQuasiNormFun (𝕜 : Type u) {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : ℝ) (N : E → ℝ) : Prop where
  /-- Quasi-triangle constant bound `1 ≤ K`. -/
  one_le : 1 ≤ K
  /-- Nonnegativity of `N`. -/
  nonneg : ∀ x : E, 0 ≤ N x
  /-- Definiteness of `N`. -/
  eq_zero : ∀ x : E, N x = 0 ↔ x = 0
  /-- Absolute `1`-homogeneity of `N`. -/
  smul : ∀ (c : 𝕜) (x : E), N (c • x) = ‖c‖ * N x
  /-- `K`-quasi-triangle inequality `N (x + y) ≤ K * (N x + N y)`. -/
  add_le : ∀ x y : E, N (x + y) ≤ K * (N x + N y)

/-- The Aoki–Rolewicz exponent `p = log 2 / log (2 * K)` associated to `K ≥ 1`. -/
noncomputable def aokiRolewiczExponent (K : ℝ) : ℝ := Real.log 2 / Real.log (2 * K)

/-- Definitional unfolding of `aokiRolewiczExponent`. -/
theorem aokiRolewiczExponent_def (K : ℝ) :
    aokiRolewiczExponent K = Real.log 2 / Real.log (2 * K) := by rfl

/-- Characterization `(2 * K) ^ p = 2 ↔ p = aokiRolewiczExponent K` for `1 ≤ K`. -/
theorem aokiRolewicz_exponent_eq_iff {K p : ℝ} (hK : 1 ≤ K) :
    (2 * K) ^ p = 2 ↔ p = aokiRolewiczExponent K := by
  have h2K : 0 < 2 * K := by linarith
  have hlog : 0 < Real.log (2 * K) := Real.log_pos (by linarith)
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    rw [h, aokiRolewiczExponent_def, Real.rpow_def_of_pos h2K, mul_div_cancel₀ _ hlog.ne',
      Real.exp_log zero_lt_two]⟩
  have hl := congrArg Real.log heq; rw [Real.log_rpow h2K] at hl
  rw [aokiRolewiczExponent_def]; exact (eq_div_iff hlog.ne').mpr hl

/-- The Aoki–Rolewicz `p`-norm renorming of a functional `N : E → ℝ`. -/
noncomputable def pNormRenorm {E : Type*} [AddCommMonoid E] (N : E → ℝ) (p : ℝ) (x : E) : ℝ :=
  (sInf {r : ℝ | ∃ l : List E, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p)

/-- Definitional unfolding of `pNormRenorm`. -/
theorem pNormRenorm_def {E : Type*} [AddCommMonoid E] (N : E → ℝ) (p : ℝ) :
    pNormRenorm N p = fun x ↦
      (sInf {r : ℝ | ∃ l : List E, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p) := by
  rfl

/-- Pointwise evaluation formula for `pNormRenorm`. -/
@[simp, grind =] theorem pNormRenorm_apply {E : Type*} [AddCommMonoid E] (N : E → ℝ) (p : ℝ)
    (x : E) : pNormRenorm N p x =
      (sInf {r : ℝ | ∃ l : List E, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}) ^ (1 / p) := by
  rfl

private def arW {X : Type*} (g : X → ℝ) (n : ℕ) (a : ℕ → X) : ℝ :=
  if n ≤ 1 then ∑ i ∈ range n, g (a i) else 2 * (∑ i ∈ range n, g (a i)) - g (a 0) - g (a (n - 1))

private lemma arW_nonneg {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) (n : ℕ) (a : ℕ → X) :
    0 ≤ arW g n a := by
  unfold arW; split_ifs
  · exact sum_nonneg fun _ _ ↦ hg0 _
  · linarith [single_le_sum (s := range n) (f := fun i ↦ g (a i)) (fun _ _ ↦ hg0 _)
      (mem_range.mpr (by omega : 0 < n)), single_le_sum (s := range n) (f := fun i ↦ g (a i))
      (fun _ _ ↦ hg0 _) (mem_range.mpr (by omega : n - 1 < n))]

private lemma arW_shift {X : Type*} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) {n : ℕ} (hn : 2 ≤ n)
    (a : ℕ → X) : g (a 0) + arW g (n - 1) (fun i ↦ a (1 + i)) ≤ arW g n a := by
  have hsum : ∑ i ∈ range n, g (a i) = g (a 0) + ∑ i ∈ range (n - 1), g (a (1 + i)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ']
    rw [add_comm]; exact congrArg (g (a 0) + ·) (sum_congr rfl fun i _ ↦ by rw [add_comm])
  unfold arW; split_ifs <;> try omega
  · obtain rfl : n = 2 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp; linarith
  · dsimp only; rw [hsum, show 1 + (n - 1 - 1) = n - 1 by omega]; linarith [hg0 (a (1 + 0))]

private lemma arFrink_sum_le {X : Type*} [AddCommMonoid X] {g : X → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hmax : ∀ x y, g (x + y) ≤ 2 * max (g x) (g y)) :
    ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ → X, g (∑ i ∈ range n, a i) ≤ 2 * arW g n a := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    by_cases hn1 : n = 1
    · subst hn1; simp [arW]; linarith [hg0 (a 0)]
    by_cases hn2 : n = 2
    · subst hn2; rw [sum_range_succ, sum_range_one]
      have hW2 : arW g 2 a = g (a 0) + g (a 1) := by
        unfold arW; split_ifs; · omega
        · rw [sum_range_succ, sum_range_one]; ring
      rw [hW2]; linarith [hmax (a 0) (a 1),
        max_le (le_add_of_nonneg_right (hg0 (a 1))) (le_add_of_nonneg_left (hg0 (a 0)))]
    let A : ℝ := arW g n a
    have hL1 : g (a 0) ≤ A := by
      linarith [arW_nonneg hg0 (n - 1) (fun i ↦ a (1 + i)), arW_shift hg0 (by omega : 2 ≤ n) a]
    have hRn1 : g (a (n - 1)) ≤ A := by
      dsimp only [A]; unfold arW; split_ifs; · omega
      · have hsum : ∑ i ∈ range n, g (a i) =
            (∑ i ∈ range (n - 1), g (a i)) + g (a (n - 1)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ]
        linarith [single_le_sum (s := range (n - 1)) (f := fun i ↦ g (a i)) (fun _ _ ↦ hg0 _)
          (mem_range.mpr (by omega : 0 < n - 1)), hg0 (a 0), hg0 (a (n - 1))]
    by_cases hc1 : A / 2 < g (a 0)
    · have hIH := ih (n - 1) (by omega) (by omega) (fun i ↦ a (1 + i))
      have hR1 : arW g (n - 1) (fun i ↦ a (1 + i)) ≤ A / 2 := by
        linarith [arW_shift hg0 (by omega : 2 ≤ n) a]
      rw [show ∑ i ∈ range n, a i = a 0 + ∑ i ∈ range (n - 1), a (1 + i) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ']
        rw [add_comm]; exact congrArg (a 0 + ·) (sum_congr rfl fun i _ ↦ by rw [add_comm])]
      linarith [hmax (a 0) (∑ i ∈ range (n - 1), a (1 + i)),
        max_le hL1 (by linarith : g (∑ i ∈ range (n - 1), a (1 + i)) ≤ A)]
    by_cases hc2 : arW g (n - 1) a ≤ A / 2
    · have hIH := ih (n - 1) (by omega) (by omega) a
      rw [show ∑ i ∈ range n, a i = (∑ i ∈ range (n - 1), a i) + a (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ]]
      linarith [hmax (∑ i ∈ range (n - 1), a i) (a (n - 1)),
        max_le (by linarith : g (∑ i ∈ range (n - 1), a i) ≤ A) hRn1]
    push Not at hc1 hc2; classical
    have hQ : ∃ j, A / 2 < arW g j a := ⟨n - 1, hc2⟩
    let j₀ := Nat.find hQ; have hj₀_gt : A / 2 < arW g j₀ a := Nat.find_spec hQ
    have hj₀_le : j₀ ≤ n - 1 := Nat.find_min' hQ hc2
    have hj₀_ge2 : 2 ≤ j₀ := by
      by_contra hlt; rcases (by omega : j₀ = 0 ∨ j₀ = 1) with hj0 | hj1
      · rw [hj0] at hj₀_gt; simp [arW] at hj₀_gt; linarith [arW_nonneg hg0 n a]
      · rw [hj1] at hj₀_gt; simp [arW] at hj₀_gt; linarith
    let m := j₀ - 1
    have hLm : arW g m a ≤ A / 2 := not_lt.mp (Nat.find_min hQ (by omega : m < j₀))
    have hLm1 : A / 2 < arW g (m + 1) a := by rwa [show m + 1 = j₀ by omega]
    have hsp : arW g (m + 1) a + arW g (n - m) (fun i ↦ a (m + i)) = A := by
      dsimp only [A]; unfold arW; split_ifs <;> try omega
      have h2 : ∑ i ∈ range n, g (a i) =
          (∑ i ∈ range m, g (a i)) + ∑ i ∈ range (n - m), g (a (m + i)) := by
        conv_lhs => rw [show n = m + (n - m) by omega, sum_range_add]
      dsimp only; rw [sum_range_succ, h2, show m + 1 - 1 = m by omega, add_zero,
        show m + (n - m - 1) = n - 1 by omega]; ring
    have hL := ih m (by omega) (by omega) a
    have hR := ih (n - m) (by omega) (by omega) (fun i ↦ a (m + i))
    rw [show ∑ i ∈ range n, a i = (∑ i ∈ range m, a i) + ∑ i ∈ range (n - m), a (m + i) by
      conv_lhs => rw [show n = m + (n - m) by omega, sum_range_add]]
    linarith [hmax (∑ i ∈ range m, a i) (∑ i ∈ range (n - m), a (m + i)),
      max_le (by linarith : g (∑ i ∈ range m, a i) ≤ A)
        (by linarith : g (∑ i ∈ range (n - m), a (m + i)) ≤ A)]

private lemma list_sum_eq_range {M : Type*} [AddCommMonoid M] (xs : List M) :
    xs.sum = ∑ i ∈ range xs.length, xs.getD i 0 := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.sum_cons, List.length_cons, sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private lemma list_sum_rpow_le_four_mul {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {K : ℝ} {N : E → ℝ} (hN : IsQuasiNormFun 𝕜 K N)
    (hp₀ : 0 < aokiRolewiczExponent K) (l : List E) :
    N l.sum ^ aokiRolewiczExponent K ≤
      4 * (l.map (fun x ↦ N x ^ aokiRolewiczExponent K)).sum := by
  set p := aokiRolewiczExponent K
  have h2K : (2 * K) ^ p = 2 := (aokiRolewicz_exponent_eq_iff hN.one_le).mpr rfl
  have hg0 : ∀ x : E, 0 ≤ N x ^ p := fun x ↦ rpow_nonneg (hN.nonneg x) p
  have hmax : ∀ x y : E, N (x + y) ^ p ≤ 2 * max (N x ^ p) (N y ^ p) := fun x y ↦ by
    have hmax_xy : N x + N y ≤ 2 * max (N x) (N y) := by
      linarith [le_max_left (N x) (N y), le_max_right (N x) (N y)]
    have htri : N (x + y) ≤ (2 * K) * max (N x) (N y) :=
      (hN.add_le x y).trans ((mul_le_mul_of_nonneg_left hmax_xy
        (by linarith [hN.one_le])).trans_eq (by ring))
    refine ((rpow_le_rpow (hN.nonneg _) htri hp₀.le).trans_eq
      (mul_rpow (by linarith [hN.one_le]) ((hN.nonneg x).trans (le_max_left _ _)))).trans_eq ?_
    rw [h2K]; congr 1
    rcases le_total (N x) (N y) with h | h
    · rw [max_eq_right h, max_eq_right (rpow_le_rpow (hN.nonneg x) h hp₀.le)]
    · rw [max_eq_left h, max_eq_left (rpow_le_rpow (hN.nonneg y) h hp₀.le)]
  cases l with
  | nil => simp [(hN.eq_zero 0).mpr rfl, zero_rpow hp₀.ne']
  | cons hd tl =>
    let l' : List E := hd :: tl
    have h1 := arFrink_sum_le hg0 hmax l'.length (Nat.succ_pos _) (fun i ↦ l'.getD i 0)
    have h2 : arW (fun x ↦ N x ^ p) l'.length (fun i ↦ l'.getD i 0) ≤
        2 * ∑ i ∈ range l'.length, N (l'.getD i 0) ^ p := by
      unfold arW; split_ifs
      · linarith [sum_nonneg (s := range l'.length) fun i _ ↦ hg0 (l'.getD i 0)]
      · linarith [hg0 (l'.getD 0 0), hg0 (l'.getD (l'.length - 1) 0)]
    rw [← list_sum_eq_range l'] at h1
    have hmap : (l'.map (fun x ↦ N x ^ p)).sum = ∑ i ∈ range l'.length, N (l'.getD i 0) ^ p := by
      rw [list_sum_eq_range (l'.map _), List.length_map]
      refine sum_congr rfl fun i hi ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (mem_range.mp hi)]
    rw [hmap]; linarith

/-- Aoki–Rolewicz `p`-renorming theorem for any `K`-quasinorm `N`. -/
theorem aokiRolewicz_renorm_equiv {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K : ℝ} {N : E → ℝ} (hN : IsQuasiNormFun 𝕜 K N) :
    let p := aokiRolewiczExponent K
    let N' := pNormRenorm N p
    0 < p ∧ p ≤ 1 ∧ (2 * K) ^ p = 2 ∧
      (∀ x : E, (4 : ℝ) ^ (-(1 / p)) * N x ≤ N' x ∧ N' x ≤ N x) ∧
      (∀ (c : 𝕜) (x : E), N' (c • x) = ‖c‖ * N' x) ∧
      (∀ {ι : Type*} (s : Finset ι) (f : ι → E),
        N' (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, N' (f i) ^ p) := by
  set p := aokiRolewiczExponent K; set N' := pNormRenorm N p
  have hlog2 := Real.log_pos one_lt_two
  have hlog2K := Real.log_le_log zero_lt_two (by linarith [hN.one_le] : (2 : ℝ) ≤ 2 * K)
  have hp₀ : 0 < p := div_pos hlog2 (lt_of_lt_of_le hlog2 hlog2K)
  have hp₁ : p ≤ 1 := (div_le_one (lt_of_lt_of_le hlog2 hlog2K)).mpr hlog2K
  let S : E → Set ℝ := fun x ↦
    {r : ℝ | ∃ l : List E, l.sum = x ∧ r = (l.map (fun u ↦ N u ^ p)).sum}
  have hSne : ∀ x : E, (S x).Nonempty := fun x ↦ ⟨N x ^ p, [x], by simp, by simp⟩
  have hSbdd : ∀ x : E, BddBelow (S x) := fun x ↦
    ⟨(1 / 4 : ℝ) * N x ^ p, by
      rintro _ ⟨l, rfl, rfl⟩; linarith [list_sum_rpow_le_four_mul hN hp₀ l]⟩
  have hSnn : ∀ x : E, 0 ≤ sInf (S x) := fun x ↦ le_csInf (hSne x) fun _ ⟨l, _, hr⟩ ↦ by
    rw [hr]; exact List.sum_nonneg fun _ hy ↦ by
      rcases List.mem_map.mp hy with ⟨u, _, rfl⟩; exact rpow_nonneg (hN.nonneg u) p
  have hrp : ∀ x : E, N' x ^ p = sInf (S x) := fun x ↦ by
    rw [show N' x = (sInf (S x)) ^ (1 / p) from rfl]
    exact rpow_one_div_mul (hSnn x) hp₀
  have hle : ∀ x : E, N' x ≤ N x := fun x ↦ by
    rw [show N' x = (sInf (S x)) ^ (1 / p) from rfl]
    exact (rpow_le_rpow (hSnn x) (csInf_le (hSbdd x)
      ⟨[x], by simp, by simp⟩) (one_div_nonneg.mpr hp₀.le)).trans_eq
      (rpow_mul_one_div (hN.nonneg x) hp₀)
  have hlow : ∀ x : E, (4 : ℝ) ^ (-(1 / p)) * N x ≤ N' x := fun x ↦ by
    have hp := rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (rpow_nonneg (hN.nonneg x) p))
      (le_csInf (hSne x) (by rintro _ ⟨l, hl, rfl⟩; rw [← hl]
                             linarith [list_sum_rpow_le_four_mul hN hp₀ l]))
      (one_div_nonneg.mpr hp₀.le)
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (rpow_nonneg (hN.nonneg x) p),
      rpow_mul_one_div (hN.nonneg x) hp₀, one_div 4, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)] at hp
    exact hp
  have hadd : ∀ x y : E, N' (x + y) ^ p ≤ N' x ^ p + N' y ^ p := fun x y ↦ by
    rw [hrp, hrp, hrp]
    have h2 : sInf (S (x + y)) - sInf (S y) ≤ sInf (S x) :=
      le_csInf (hSne x) fun _ ⟨l₁, hl₁, hr₁⟩ ↦ by
        subst hr₁
        have h1 : sInf (S (x + y)) - (l₁.map fun u ↦ N u ^ p).sum ≤ sInf (S y) :=
          le_csInf (hSne y) fun _ ⟨l₂, hl₂, hr₂⟩ ↦ by
            subst hr₂
            exact sub_le_iff_le_add'.mpr (csInf_le (hSbdd (x + y))
              ⟨l₁ ++ l₂, by rw [List.sum_append, hl₁, hl₂],
                by rw [List.map_append, List.sum_append]⟩)
        linarith
    linarith
  have hsmul_le : ∀ (c : 𝕜) (x : E), sInf (S (c • x)) ≤ ‖c‖ ^ p * sInf (S x) := fun c x ↦ by
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, norm_zero, zero_rpow hp₀.ne', zero_mul]
      exact csInf_le (hSbdd 0) ⟨[0], by simp, by simp [(hN.eq_zero 0).mpr rfl, zero_rpow hp₀.ne']⟩
    · have hcp : 0 < ‖c‖ ^ p := rpow_pos_of_pos (norm_pos_iff.mpr hc) p
      have hms : ∀ l : List E, (l.map (c • ·)).sum = c • l.sum := fun l ↦ by
        induction l with | nil => simp | cons _ _ ih => simp [smul_add, ih]
      have hmm : ∀ l : List ℝ, (l.map (‖c‖ ^ p * ·)).sum = ‖c‖ ^ p * l.sum := fun l ↦ by
        induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]
      rw [← div_le_iff₀' hcp]
      refine le_csInf (hSne x) fun r ⟨l, hl, hr⟩ ↦ (div_le_iff₀' hcp).mpr
        (csInf_le (hSbdd (c • x)) ⟨l.map (c • ·), by rw [hms, hl], by
          rw [hr, ← hmm, List.map_map, List.map_map]; congr 1
          exact List.map_congr_left fun u _ ↦ by
            simp only [comp_apply, hN.smul, mul_rpow (norm_nonneg c) (hN.nonneg u)]⟩)
  have hsmul : ∀ (c : 𝕜) (x : E), N' (c • x) = ‖c‖ * N' x := fun c x ↦ by
    by_cases hc : c = 0
    · subst hc; rw [zero_smul, norm_zero, zero_mul]
      exact le_antisymm ((hle 0).trans_eq ((hN.eq_zero 0).mpr rfl)) (rpow_nonneg (hSnn 0) _)
    · have hcp : 0 < ‖c‖ ^ p := rpow_pos_of_pos (norm_pos_iff.mpr hc) p
      have hrev : ‖c‖ ^ p * sInf (S x) ≤ sInf (S (c • x)) := by
        have h1 := hsmul_le c⁻¹ (c • x)
        rw [inv_smul_smul₀ hc, norm_inv, Real.inv_rpow (norm_nonneg c)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hcp.le
        rwa [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul] at h2
      rw [show N' (c • x) = sInf (S (c • x)) ^ (1 / p) from pNormRenorm_apply N p (c • x),
        show N' x = sInf (S x) ^ (1 / p) from pNormRenorm_apply N p x,
        le_antisymm (hsmul_le c x) hrev, mul_rpow (rpow_nonneg (norm_nonneg c) p) (hSnn x),
        rpow_mul_one_div (norm_nonneg c) hp₀]
  refine ⟨hp₀, hp₁, (aokiRolewicz_exponent_eq_iff hN.one_le).mpr rfl,
    fun x ↦ ⟨hlow x, hle x⟩, hsmul, fun {ι} s f ↦ ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty,
      show pNormRenorm N p 0 = 0 by simpa [N'] using hsmul (0 : 𝕜) (0 : E),
      zero_rpow hp₀.ne']
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (hadd _ _).trans (add_le_add le_rfl ih)

/-- `p`-convex absolute series convergence in a `p`-normed quasi-Banach space. -/
theorem summable_of_summable_norm_rpow {𝕜 : Type u} {E : Type v} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] {p : ℝ} (h : IsPNormedQuasiBanach 𝕜 E p)
    {x : ℕ → E} (hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ p)) :
    @Summable E ℕ _ h.pTop x (SummationFilter.unconditional ℕ) ∧
      ‖@tsum E ℕ _ h.pTop x (SummationFilter.unconditional ℕ)‖ ^ p ≤ ∑' n : ℕ, ‖x n‖ ^ p := by
  let _ := h.pMetricSpace; let _ := h.completeSpace_pMetricSpace
  let F : Finset ℕ → E := fun s ↦ ∑ n ∈ s, x n
  have hFc : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hx (ε / 2) (half_pos hε)
    refine ⟨s₀, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hsp : ∀ s : Finset ℕ, s₀ ⊆ s → F s = F s₀ + ∑ n ∈ s \ s₀, x n := fun s hs ↦ by
      dsimp [F]; rw [← sum_sdiff hs, add_comm]
    have ht : ∀ s : Finset ℕ, ‖∑ n ∈ s \ s₀, x n‖ ^ p < ε / 2 := fun s ↦ by
      have hlt := hs₀ (s \ s₀) disjoint_sdiff_self_left
      rw [Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun n _ ↦ rpow_nonneg (h.norm_nonneg _) p)] at hlt
      exact (aokiRolewicz_pSubadditive_triangle h (s \ s₀) x).trans_lt hlt
    rw [hsp s₁ hs₁, hsp s₂ hs₂, h.pMetricSpace_dist, add_sub_add_left_eq_sub]
    exact (h.norm_sub_rpow_le _ _).trans_lt ((add_lt_add (ht s₁) (ht s₂)).trans_eq (add_halves ε))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff.mp hFc ε hε
    obtain ⟨N, hN⟩ := exists_nat_subset_range s₀
    exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ hs₀ _ (hN.trans (range_mono hm₁)) _ (hN.trans (range_mono hn₁))⟩)
  have hhs : HasSum x a := tendsto_nhds_of_cauchySeq_of_subseq hFc tendsto_finset_range ha
  exact ⟨⟨a, hhs⟩, hhs.tsum_eq ▸ le_of_tendsto_of_tendsto
    (((Real.continuous_rpow_const h.hp_pos.le).comp h.continuous_norm).continuousAt.tendsto.comp ha)
    hx.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ aokiRolewicz_pSubadditive_triangle h (range N) x)⟩

/-! #### `p`-Banach Banach–Steinhaus, Open Mapping, Bounded Inverse, and Closed Graph Theorems -/

section BairePrinciples

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [AddCommGroup F] [Module 𝕜 F] [Norm F] {p q : ℝ}

/-- Banach–Steinhaus Uniform Boundedness Principle for `p`-normed quasi-Banach spaces. -/
theorem banachSteinhaus_pNormed {ι : Type*} (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : ι → (E →ₗ[𝕜] F))
    (hcont : ∀ i : ι, @Continuous E F hE.pTop hF.pTop (T i))
    (hpt : ∀ x : E, ∃ M : ℝ, ∀ i : ι, ‖T i x‖ ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (x : E), ‖T i x‖ ≤ M * ‖x‖ := by
  let _ := hE.pMetricSpace; let _ := hF.pMetricSpace; let _ := hE.baireSpace_pMetricSpace
  let C : ℕ → Set E := fun n ↦ {x : E | ∀ i : ι, ‖T i x‖ ≤ (n : ℝ)}
  obtain ⟨n, ⟨x₀, hx₀⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (show C n = ⋂ i : ι, {x : E | ‖T i x‖ ≤ (n : ℝ)} by ext x; simp [C]) ▸
      isClosed_iInter fun i ↦ isClosed_Iic.preimage (hF.continuous_norm.comp (hcont i)))
    (by ext x; simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨M, hM⟩ := hpt x; obtain ⟨n, hn⟩ :=
          exists_nat_ge M; exact ⟨n, fun i ↦ (hM i).trans hn⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hrad : 0 < (r / 2) ^ (1 / p) := rpow_pos_of_pos (half_pos hr) _
  set K : ℝ := (2 : ℝ) ^ (1 / q) * (n : ℝ) / (r / 2) ^ (1 / p) with hK
  refine ⟨K, div_nonneg (mul_nonneg (rpow_nonneg zero_le_two _) (Nat.cast_nonneg n)) hrad.le,
    fun i x ↦ ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, hF.norm_zero, hE.norm_zero, mul_zero]
  · have hnx := hE.norm_pos_iff.mpr hx; set s : ℝ := (r / 2) ^ (1 / p) / ‖x‖ with hs_d
    have hs : 0 < s := div_pos hrad hnx
    have hy : x₀ + (s : 𝕜) • x ∈ C n := interior_subset (hball (by
      rw [Metric.mem_ball, hE.pMetricSpace_dist, add_sub_cancel_left, hE.norm_smul,
        RCLike.norm_ofReal, abs_of_pos hs, hs_d, div_mul_cancel₀ _ hnx.ne',
        rpow_one_div_mul (half_pos hr).le hE.hp_pos]; linarith))
    have hb : ‖T i ((s : 𝕜) • x)‖ ≤ (2 : ℝ) ^ (1 / q) * (n : ℝ) := (rpow_le_rpow_iff
      (hF.norm_nonneg _) (mul_nonneg (rpow_nonneg zero_le_two _) (Nat.cast_nonneg n)) hF.hp_pos).mp
      (by rw [mul_rpow (rpow_nonneg zero_le_two _) (Nat.cast_nonneg n),
            rpow_one_div_mul zero_le_two hF.hp_pos, show T i ((s : 𝕜) • x) =
              T i (x₀ + (s : 𝕜) • x) - T i x₀ by rw [map_add, add_sub_cancel_left]]
          exact (hF.norm_sub_rpow_le _ _).trans ((add_le_add
            (rpow_le_rpow (hF.norm_nonneg _) (hy i) hF.hp_pos.le)
            (rpow_le_rpow (hF.norm_nonneg _) (interior_subset hx₀ i) hF.hp_pos.le)).trans_eq
              (by ring)))
    rw [map_smul, hF.norm_smul, RCLike.norm_ofReal, abs_of_pos hs] at hb
    have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs.le)
    rw [inv_mul_cancel_left₀ hs.ne', hs_d, inv_div] at hm; exact hm.trans_eq (by rw [hK]; ring)

private theorem exists_approx_lift_of_surjective (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F) (hsurj : Surjective T) :
    ∃ A : ℝ, 0 < A ∧ ∀ y : F, ∃ x : E, ‖x‖ ≤ A * ‖y‖ ∧ ‖y - T x‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  let _ := hF.pMetricSpace; let _ := hF.baireSpace_pMetricSpace
  let B : ℕ → Set E := fun n ↦ {x : E | ‖x‖ < (n + 1 : ℝ)}
  obtain ⟨n, ⟨y₀, hy₀⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n : ℕ ↦ closure (T '' B n)) (fun _ ↦ isClosed_closure) (by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := hsurj y; obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, subset_closure ⟨x, lt_trans hn (by exact_mod_cast Nat.lt_succ_self n), rfl⟩⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  set R : ℝ := (2 : ℝ) ^ (1 / p) * (n + 1 : ℝ) with hR_d
  set δ : ℝ := (ρ / 2) ^ (1 / q) with hδ_d
  have hR : 0 < R := mul_pos (rpow_pos_of_pos zero_lt_two _) (by positivity)
  have hδ : 0 < δ := rpow_pos_of_pos (half_pos hρ) _
  refine ⟨R / δ, div_pos hR hδ, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy, hE.norm_zero, hF.norm_zero], by simp [hy, hF.norm_zero]⟩
  · have hny := hF.norm_pos_iff.mpr hy
    set t : ℝ := δ / ‖y‖ with ht_d; have ht : 0 < t := div_pos hδ hny
    have hzb : y₀ + (t : 𝕜) • y ∈ Metric.ball y₀ ρ := by
      rw [Metric.mem_ball, hF.pMetricSpace_dist, add_sub_cancel_left, hF.norm_smul,
        RCLike.norm_ofReal, abs_of_pos ht, ht_d, div_mul_cancel₀ _ hny.ne', hδ_d,
        rpow_one_div_mul (half_pos hρ).le hF.hp_pos]; exact half_lt_self hρ
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hw₁⟩ := Metric.mem_closure_iff.mp (interior_subset (hball hzb))
      ((δ / 2) ^ q / 2) (half_pos (rpow_pos_of_pos (half_pos hδ) q))
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hw₂⟩ := Metric.mem_closure_iff.mp (interior_subset hy₀)
      ((δ / 2) ^ q / 2) (half_pos (rpow_pos_of_pos (half_pos hδ) q))
    rw [hF.pMetricSpace_dist] at hw₁ hw₂
    have hu_lt : ‖x₁ - x₂‖ < R := (rpow_lt_rpow_iff (hE.norm_nonneg _) hR.le hE.hp_pos).mp (by
      rw [hR_d, mul_rpow (rpow_nonneg zero_le_two _) (by positivity),
        rpow_one_div_mul zero_le_two hE.hp_pos]
      exact (hE.norm_sub_rpow_le x₁ x₂).trans_lt ((add_lt_add
        (rpow_lt_rpow (hE.norm_nonneg x₁) hx₁ hE.hp_pos)
        (rpow_lt_rpow (hE.norm_nonneg x₂) hx₂ hE.hp_pos)).trans_eq (by ring)))
    have hu_le : ‖(t : 𝕜) • y - T (x₁ - x₂)‖ ≤ δ / 2 :=
      ((rpow_lt_rpow_iff (hF.norm_nonneg _) (half_pos hδ).le hF.hp_pos).mp (by
        rw [show (t : 𝕜) • y - T (x₁ - x₂) = ((y₀ + (t : 𝕜) • y) - T x₁) - (y₀ - T x₂) by
          rw [map_sub]; abel]
        exact (hF.norm_sub_rpow_le _ _).trans_lt (by linarith))).le
    refine ⟨((t⁻¹ : ℝ) : 𝕜) • (x₁ - x₂), ?_, ?_⟩
    · rw [hE.norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ht), ht_d, inv_div]
      exact (mul_le_mul_of_nonneg_left hu_lt.le (div_nonneg hny.le hδ.le)).trans_eq (by ring)
    · rw [show y - T (((t⁻¹ : ℝ) : 𝕜) • (x₁ - x₂)) =
          ((t⁻¹ : ℝ) : 𝕜) • ((t : 𝕜) • y - T (x₁ - x₂)) by
        rw [map_smul, smul_sub, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ ht.ne',
          RCLike.ofReal_one, one_smul], hF.norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr ht)]
      exact (mul_le_mul_of_nonneg_left hu_le (inv_pos.mpr ht).le).trans_eq
        (by rw [ht_d, inv_div]; field_simp [hδ.ne'])

/-- Quantitative Open Mapping Theorem (Banach–Schauder) for `p`-normed quasi-Banach spaces. -/
theorem openMapping_pNormed (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F) (hcont : @Continuous E F hE.pTop hF.pTop T)
    (hsurj : Surjective T) : ∃ C : ℝ, 0 < C ∧ ∀ y : F, ∃ x : E, T x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨A, hA, hstep⟩ := exists_approx_lift_of_surjective hE hF T hsurj
  choose lift hln hlr using hstep
  have hhl : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hE.hp_pos
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ p := sub_pos.mpr hhl
  set C : ℝ := A / (1 - (1 / 2 : ℝ) ^ p) ^ (1 / p) with hC_d
  have hC : 0 < C := div_pos hA (rpow_pos_of_pos hden _)
  refine ⟨C, hC, fun y ↦ ?_⟩
  let r : ℕ → F := Nat.rec y (fun _ rk ↦ rk - T (lift rk))
  let xseq : ℕ → E := fun k ↦ lift (r k)
  have hr_sum : ∀ k : ℕ, r k = y - T (∑ j ∈ range k, xseq j) := fun k ↦ by
    induction k with
    | zero => simp [r]
    | succ k ih => change r k - T (xseq k) = _; rw [ih, sum_range_succ, map_add]; abel
  have hr_norm : ∀ k : ℕ, ‖r k‖ ≤ (1 / 2 : ℝ) ^ k * ‖y‖ := by
    intro k
    induction k with
    | zero => simp [r]
    | succ k ih =>
      exact ((hlr (r k)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq
        (by rw [pow_succ']; ring)
  have hxb : ∀ k : ℕ, ‖xseq k‖ ^ p ≤ (A * ‖y‖) ^ p * ((1 / 2 : ℝ) ^ p) ^ k := fun k ↦ by
    have hle_k : ‖xseq k‖ ≤ (A * ‖y‖) * (1 / 2 : ℝ) ^ k :=
      (hln (r k)).trans ((mul_le_mul_of_nonneg_left (hr_norm k) hA.le).trans_eq (by ring))
    refine (rpow_le_rpow (hE.norm_nonneg _) hle_k hE.hp_pos.le).trans_eq ?_
    rw [mul_rpow (mul_nonneg hA.le (hF.norm_nonneg y)) (by positivity)]; congr 1
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ p) k, ← Real.rpow_natCast (1 / 2 : ℝ) k,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_comm]
  have hgeom := (summable_geometric_of_lt_one (rpow_nonneg (by norm_num) p) hhl).mul_left
    ((A * ‖y‖) ^ p)
  have hxs := Summable.of_nonneg_of_le (fun _ ↦ rpow_nonneg (hE.norm_nonneg _) p) hxb hgeom
  obtain ⟨hsumm, htle⟩ := summable_of_summable_norm_rpow hE hxs
  let _ := hE.pMetricSpace; let _ := hF.pMetricSpace; set x : E := ∑' k : ℕ, xseq k
  refine ⟨x, tendsto_nhds_unique ((hcont.tendsto x).comp hsumm.hasSum.tendsto_sum_nat)
      (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_),
    (rpow_le_rpow_iff (hE.norm_nonneg x) (mul_nonneg hC.le (hF.norm_nonneg y)) hE.hp_pos).mp
      ((htle.trans (hxs.tsum_le_tsum hxb hgeom)).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (rpow_nonneg (by norm_num) p) hhl,
          ← div_eq_mul_inv, hC_d, div_mul_eq_mul_div,
          Real.div_rpow (mul_nonneg hA.le (hF.norm_nonneg y)) (rpow_nonneg hden.le _),
          rpow_one_div_mul hden.le hE.hp_pos]))⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖y‖) (ε ^ (1 / q)) (rpow_pos_of_pos hε _)
  refine ⟨N, fun k hk ↦ ?_⟩
  dsimp only [comp_apply]; rw [hF.pMetricSpace_dist, hF.norm_sub_comm, ← hr_sum k]
  have hlt2 : (1 / 2 : ℝ) ^ k * ‖y‖ < ε ^ (1 / q) := by
    have hN' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hF.norm_nonneg y))]
      at hN'
    simpa [one_div, inv_pow] using hN'
  have hp := rpow_lt_rpow (hF.norm_nonneg _) ((hr_norm k).trans_lt hlt2) hF.hp_pos
  rwa [rpow_one_div_mul hε.le hF.hp_pos] at hp

/-- Open Mapping Theorem in topological form: every continuous surjective linear map is open. -/
theorem isOpenMap_of_surjective_pNormed (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F) (hcont : @Continuous E F hE.pTop hF.pTop T)
    (hsurj : Surjective T) : @IsOpenMap E F hE.pTop hF.pTop T := by
  let _ := hE.pMetricSpace; let _ := hF.pMetricSpace
  obtain ⟨C, hC, hlift⟩ := openMapping_pNormed hE hF T hcont hsurj
  intro U hU; refine Metric.isOpen_iff.mpr fun _ ⟨x, hxU, hx_eq⟩ ↦ ?_
  subst hx_eq; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨(r ^ (1 / p) / (2 * C)) ^ q,
    rpow_pos_of_pos (div_pos (rpow_pos_of_pos hr _) (by positivity)) q, fun y' hy' ↦ ?_⟩
  rw [Metric.mem_ball, hF.pMetricSpace_dist] at hy'
  obtain ⟨z, hz_map, hz_norm⟩ := hlift (y' - T x)
  have hz_lt : ‖z‖ < r ^ (1 / p) := ((hz_norm.trans_lt (mul_lt_mul_of_pos_left
    ((rpow_lt_rpow_iff (hF.norm_nonneg _) (by positivity) hF.hp_pos).mp hy') hC)).trans_eq
    (by field_simp [hC.ne'])).trans (half_lt_self (rpow_pos_of_pos hr _))
  refine ⟨x + z, hball ?_, by rw [map_add, hz_map, add_sub_cancel]⟩
  rw [Metric.mem_ball, hE.pMetricSpace_dist, add_sub_cancel_left]
  have hp := rpow_lt_rpow (hE.norm_nonneg z) hz_lt hE.hp_pos
  rwa [rpow_one_div_mul hr.le hE.hp_pos] at hp

/-- Bounded Inverse Theorem for `p`-normed quasi-Banach spaces. -/
theorem boundedInverse_pNormed (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F) (hcont : @Continuous E F hE.pTop hF.pTop T)
    (hbij : Bijective T) : ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖x‖ ≤ C * ‖T x‖ := by
  obtain ⟨C, hC, hlift⟩ := openMapping_pNormed hE hF T hcont hbij.2
  exact ⟨C, hC, fun x ↦ by obtain ⟨x', hx', hle⟩ := hlift (T x); rwa [hbij.1 hx'] at hle⟩

private lemma continuous_of_rpow_le {α β : Type*} [MetricSpace α] [MetricSpace β]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : α → β} {n : β → β → ℝ}
    (hn : ∀ x y, 0 ≤ n x y) (hd : ∀ x y, dist x y = n x y ^ b)
    (hle : ∀ x y, n (f x) (f y) ^ a ≤ dist x y) : Continuous f :=
  Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨(ε ^ (1 / b)) ^ a, rpow_pos_of_pos (rpow_pos_of_pos hε _) a, fun y hy ↦ by
      rw [hd]; have hp := rpow_lt_rpow (hn _ _)
        ((rpow_lt_rpow_iff (hn _ _) (rpow_nonneg hε.le _) ha).mp ((hle y x).trans_lt hy)) hb
      rwa [rpow_one_div_mul hε.le hb] at hp⟩

/-- Closed Graph Theorem for `p`-normed and `q`-normed quasi-Banach spaces. -/
theorem closedGraph_pNormed (hE : IsPNormedQuasiBanach 𝕜 E p)
    (hF : IsPNormedQuasiBanach 𝕜 F q) (T : E →ₗ[𝕜] F)
    (hclosed : @IsClosed (E × F) (@instTopologicalSpaceProd E F hE.pTop hF.pTop)
      {z : E × F | z.2 = T z.1}) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖) ∧ @Continuous E F hE.pTop hF.pTop T := by
  set r : ℝ := min p q; have hr₀ : 0 < r := lt_min hE.hp_pos hF.hp_pos
  have hE' := hE.of_le hr₀ (min_le_left p q); have hF' := hF.of_le hr₀ (min_le_right p q)
  let _ : Norm (E × F) := ⟨fun z ↦ (‖z.1‖ ^ r + ‖z.2‖ ^ r) ^ (1 / r)⟩
  have hprod := hE'.prod hF'
  have hpr : ∀ z : E × F, ‖z‖ ^ r = ‖z.1‖ ^ r + ‖z.2‖ ^ r := fun z ↦
    rpow_one_div_mul (add_nonneg (rpow_nonneg (hE.norm_nonneg _) r)
      (rpow_nonneg (hF.norm_nonneg _) r)) hr₀
  have hgc : @IsClosed (E × F) hprod.pTop {z : E × F | z.2 = T z.1} := by
    let mP := hprod.pMetricSpace; let _ := hE.pMetricSpace; let _ := hF.pMetricSpace
    exact @IsClosed.preimage (E × F) (E × F) hprod.pTop instTopologicalSpaceProd id
      (@Continuous.prodMk E F (E × F) _ _ hprod.pTop Prod.fst Prod.snd
        (@continuous_of_rpow_le (E × F) E mP _ r p hr₀ hE.hp_pos Prod.fst (fun x y ↦ ‖x - y‖)
          (fun _ _ ↦ hE.norm_nonneg _) hE.pMetricSpace_dist fun w z ↦ by
            rw [hprod.pMetricSpace_dist, hpr, Prod.fst_sub, Prod.snd_sub]
            linarith [rpow_nonneg (hF.norm_nonneg (w.2 - z.2)) r])
        (@continuous_of_rpow_le (E × F) F mP _ r q hr₀ hF.hp_pos Prod.snd (fun x y ↦ ‖x - y‖)
          (fun _ _ ↦ hF.norm_nonneg _) hF.pMetricSpace_dist fun w z ↦ by
            rw [hprod.pMetricSpace_dist, hpr, Prod.fst_sub, Prod.snd_sub]
            linarith [rpow_nonneg (hE.norm_nonneg (w.1 - z.1)) r])) _ hclosed
  let G : Submodule 𝕜 (E × F) :=
    { carrier := {z : E × F | z.2 = T z.1}
      add_mem' := fun ha hb ↦ by change _ + _ = T (_ + _); rw [map_add, ha, hb]
      zero_mem' := by change (0 : F) = T 0; rw [map_zero]
      smul_mem' := fun c _ ha ↦ by change c • _ = T (c • _); rw [map_smul, ha] }
  let _ : Norm G := ⟨fun z ↦ ‖z.1‖⟩; have hG := hprod.closedSubspace G hgc
  let π₁ : G →ₗ[𝕜] E := (LinearMap.fst 𝕜 E F).comp G.subtype
  obtain ⟨C, hC, hinv⟩ := boundedInverse_pNormed hG hE' π₁
    ((IsPNormedQuasiBanach.continuous_linearMap_iff_bounded hG hE' π₁).mpr ⟨1, zero_le_one,
      fun z ↦ by
        rw [one_mul]; exact (rpow_le_rpow_iff (hE.norm_nonneg _) (hG.norm_nonneg z) hr₀).mp
          (by change ‖z.1.1‖ ^ r ≤ ‖z.1‖ ^ r; rw [hpr]
              linarith [rpow_nonneg (hF.norm_nonneg z.1.2) r])⟩)
    ⟨fun a b hab ↦ Subtype.ext (Prod.ext hab (by rw [a.2, b.2]; exact congrArg T hab)),
     fun x ↦ ⟨⟨(x, T x), rfl⟩, rfl⟩⟩
  have hTb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := ⟨C, hC.le, fun x ↦ by
    let z : G := ⟨(x, T x), rfl⟩
    exact ((rpow_le_rpow_iff (hF.norm_nonneg _) (hG.norm_nonneg z) hr₀).mp
      (by change ‖T x‖ ^ r ≤ ‖z.1‖ ^ r; rw [hpr]
          linarith [rpow_nonneg (hE.norm_nonneg x) r])).trans (hinv z)⟩
  exact ⟨hTb, (IsPNormedQuasiBanach.continuous_linearMap_iff_bounded hE hF T).mpr hTb⟩

end BairePrinciples

/-! #### Non-degenerate positive and negative witnesses -/

/-- Non-degenerate positive witness for `IsPNormedQuasiBanach`: `ℝ` is complete `1`-normed. -/
private theorem isPNormedQuasiBanach_real_witness :
    IsPNormedQuasiBanach ℝ ℝ 1 ∧ (1 : ℝ) ≠ 0 :=
  ⟨IsPNormedQuasiBanach.ofBanach, one_ne_zero⟩

/-- Negative witness: `ℝ` is not a `2`-normed quasi-Banach space (`p ≤ 1` fails). -/
theorem not_isPNormedQuasiBanach_real_two : ¬ IsPNormedQuasiBanach ℝ ℝ 2 :=
  fun h ↦ by linarith [h.hp_le]

/-- Non-degenerate `K = 2` quasi-norm witness on `ℝ × ℝ`:
`N(x, y) = (|x| ^ (1/2) + |y| ^ (1/2)) ^ 2`. -/
private theorem isQuasiNormFun_prodHalf_witness :
    let N : ℝ × ℝ → ℝ := fun z ↦ (|z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
    IsQuasiNormFun ℝ 2 N ∧ N (1, 1) = 4 := by
  let N : ℝ × ℝ → ℝ := fun z ↦ (|z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hhalf_sq : ∀ t : ℝ, 0 ≤ t → (t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = t := fun t ht ↦ by
    rw [← rpow_mul ht]; norm_num
  have hval : N (1, 1) = 4 := by norm_num [N]
  refine ⟨{
    one_le := by norm_num
    nonneg := fun z ↦ by positivity
    eq_zero := fun z ↦ by
      change (|z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 0 ↔ z = 0
      rw [Real.rpow_two, sq_eq_zero_iff,
        add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
        rpow_eq_zero (abs_nonneg _) hp₀.ne', rpow_eq_zero (abs_nonneg _) hp₀.ne',
        abs_eq_zero, abs_eq_zero, Prod.ext_iff]
      rfl
    smul := fun c z ↦ by
      change (|c * z.1| ^ (1 / 2 : ℝ) + |c * z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        ‖c‖ * (|z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
      rw [abs_mul, abs_mul,
        mul_rpow (abs_nonneg _) (abs_nonneg _), mul_rpow (abs_nonneg _) (abs_nonneg _),
        ← mul_add, mul_rpow (rpow_nonneg (abs_nonneg _) _) (by positivity),
        hhalf_sq |c| (abs_nonneg c), Real.norm_eq_abs]
    add_le := fun z w ↦ by
      change (|z.1 + w.1| ^ (1 / 2 : ℝ) + |z.2 + w.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
        2 * ((|z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) +
          (|w.1| ^ (1 / 2 : ℝ) + |w.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ))
      have h1 : |z.1 + w.1| ^ (1 / 2 : ℝ) ≤ |z.1| ^ (1 / 2 : ℝ) + |w.1| ^ (1 / 2 : ℝ) :=
        (rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp₀.le).trans
          (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp₀.le hp₁)
      have h2 : |z.2 + w.2| ^ (1 / 2 : ℝ) ≤ |z.2| ^ (1 / 2 : ℝ) + |w.2| ^ (1 / 2 : ℝ) :=
        (rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp₀.le).trans
          (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp₀.le hp₁)
      set A := |z.1| ^ (1 / 2 : ℝ) + |z.2| ^ (1 / 2 : ℝ)
      set B := |w.1| ^ (1 / 2 : ℝ) + |w.2| ^ (1 / 2 : ℝ)
      have hsq : (|z.1 + w.1| ^ (1 / 2 : ℝ) + |z.2 + w.2| ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
          (A + B) ^ (2 : ℝ) :=
        rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      simp_rw [Real.rpow_two] at hsq ⊢
      nlinarith [sq_nonneg (A - B)] }, hval⟩

/-- Negative witness: `|·|` does not satisfy `IsQuasiNormFun` with constant `K = 1 / 2 < 1`. -/
theorem not_isQuasiNormFun_abs_half : ¬ IsQuasiNormFun ℝ (1 / 2 : ℝ) (fun x : ℝ ↦ |x|) :=
  fun h ↦ by linarith [h.one_le]

end AokiRolewiczAndPrinciples

end PaperLib.Condensed.NuclearLiquidSolid
