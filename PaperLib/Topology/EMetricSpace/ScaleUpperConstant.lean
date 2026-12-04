module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.EMetricSpace.LipschitzDerivative
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale-Localized Upper Lipschitz Constants and Borel Complexity of Infinity Sets

This module develops under standard Lean axioms the scale-localized upper Lipschitz constant
$\mathrm{Lip}^r f(x)$, extended-real global and subset-restricted Lipschitz seminorms
$\|f\|_{\mathrm{lip}}$ and $\|f|_s\|_{\mathrm{lip}}$, the little Lipschitz derivative
$\mathrm{lip}\, f(x)$, and the topological and finite Borel hierarchy classifications of the
pointwise Lipschitz infinity sets.

## Main declarations

- `PaperLib.Metric.lipAtScale`, `PaperLib.Metric.lipAtScale_def`,
  `PaperLib.Metric.lipAtScale_of_nonpos`, `PaperLib.Metric.le_lipAtScale_of_mem_ball`,
  `PaperLib.Metric.lipAtScale_le_iff`, `PaperLib.Metric.lipAtScale_const`,
  `PaperLib.Metric.lipAtScale_subtype_eq`, `PaperLib.Metric.lipAtScale_congr`,
  `PaperLib.Metric.lipAtScale_le_of_lipschitzOnWith`,
  `PaperLib.Metric.lipAtScale_le_of_lipschitzWith`,
  `PaperLib.Metric.lipschitzWith_comp_lipAtScale_le`: scale-$r$ upper Lipschitz constant on
  pseudometric domains with extended pseudometric codomains, together with real-distance
  specializations (`PaperLib.Metric.lipAtScale_eq_biSup_ofReal`,
  `PaperLib.Metric.lipAtScale_real_eq`, `PaperLib.Metric.ofReal_div_le_lipAtScale_of_mem_ball`,
  `PaperLib.Metric.ofReal_le_lipAtScale_of_mem_ball`, `PaperLib.Metric.lipAtScale_le_iff_ofReal`)
  and seminormed group calculus (`PaperLib.Metric.lipAtScale_neg`,
  `PaperLib.Metric.lipAtScale_add_le`, `PaperLib.Metric.lipAtScale_const_smul`).
- `PaperLib.Metric.lipNorm`, `PaperLib.Metric.lipNorm_def`, `PaperLib.Metric.lipNormOn`,
  `PaperLib.Metric.lipNormOn_def`, `PaperLib.Metric.lipNormOn_eq_biSup`,
  `PaperLib.Metric.lipNormOn_mono`, `PaperLib.Metric.lipNorm_const`,
  `PaperLib.Metric.lipNormOn_const`, `PaperLib.Metric.lipNormOn_le_of_lipschitzOnWith`,
  `PaperLib.Metric.lipNorm_le_of_lipschitzWith`,
  `PaperLib.Metric.localLipschitzDeriv_eq_iInf_lipNormOn`,
  `PaperLib.Metric.localLipschitzDeriv_eq_iInf_lipNorm_domRestrict`: extended-real Lipschitz
  seminorms and ball-restriction infimum representations of `TauCeti.localLipschitzDeriv`.
- `PaperLib.Metric.littleLipDeriv`, `PaperLib.Metric.littleLipDeriv_def`,
  `PaperLib.Metric.limsup_lipAtScale_eq_localLipschitzConstant`,
  `PaperLib.Metric.littleLipDeriv_le_localLipschitzConstant`,
  `PaperLib.Metric.littleLipDeriv_le_localLipschitzDeriv`,
  `PaperLib.Metric.littleLipDeriv_le_of_lipschitzOnWith`,
  `PaperLib.Metric.littleLipDeriv_le_of_lipschitzWith`, `PaperLib.Metric.littleLipDeriv_const`,
  `PaperLib.Metric.littleLipDeriv_congr`, `PaperLib.Metric.littleLipDeriv_subtype_eq_of_isOpen`,
  `PaperLib.Metric.littleLipDeriv_eq_zero_of_notMem_derivedSet`,
  `PaperLib.Metric.localLipschitzConstant_eq_zero_of_notMem_derivedSet`,
  `PaperLib.Metric.localLipschitzDeriv_eq_zero_of_notMem_derivedSet`,
  `PaperLib.Metric.littleLipDeriv_eq_top_of_forall_Ioo`,
  `PaperLib.Metric.localLipschitzConstant_eq_top_of_tendsto`, `PaperLib.Metric.lipAtScale_id_real`,
  `PaperLib.Metric.littleLipDeriv_id_real`: little Lipschitz derivative, comparison with the big
  and local Lipschitz derivatives, isolated-point vanishing, divergence criteria, and real-line
  witnesses.
- `PaperLib.Metric.isClosed_setOf_forall_Ioo_le_lipAtScale`, `PaperLib.Metric.bigLipInfSet`,
  `PaperLib.Metric.littleLipInfSet`, `PaperLib.Metric.localLipInfSet`,
  `PaperLib.Metric.littleLipInfSet_subset_bigLipInfSet`,
  `PaperLib.Metric.bigLipInfSet_subset_localLipInfSet`,
  `PaperLib.Metric.littleLipInfSet_subset_localLipInfSet`,
  `PaperLib.Metric.localLipInfSet_subset_derivedSet`,
  `PaperLib.Metric.bigLipInfSet_subset_derivedSet`,
  `PaperLib.Metric.littleLipInfSet_subset_derivedSet`, `PaperLib.Metric.isClosed_localLipInfSet`,
  `PaperLib.Metric.isGδ_bigLipInfSet`, `PaperLib.Metric.isBoldfacePi0_three_littleLipInfSet`,
  `PaperLib.Metric.isClosed_localLipInfSet_and_isGδ_and_isFσδ`: closedness of small-scale
  lower-bound loci for continuous maps and the closed, $G_\delta$, and $\boldsymbol{\Pi}^0_3$
  ($F_{\sigma\delta}$) classifications of the local, big, and little Lipschitz infinity sets.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Metric

/-! ### Scale-Localized Upper Lipschitz Constant (`lipAtScale`) -/

section LipAtScale

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- The scale-`r` upper Lipschitz constant
$\mathrm{Lip}^r f(x) = \sup_{u \in B(x, r)} \mathrm{edist}(f(x), f(u)) / \mathrm{ofReal}(r)$ of
`f : X → Y` at `x : X`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def lipAtScale (f : X → Y) (r : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ u ∈ Metric.ball x r, edist (f x) (f u) / ENNReal.ofReal r

/-- Definitional unfolding of `PaperLib.Metric.lipAtScale`. -/
theorem lipAtScale_def (f : X → Y) (r : ℝ) (x : X) :
    lipAtScale f r x = ⨆ u ∈ Metric.ball x r, edist (f x) (f u) / ENNReal.ofReal r := by
  simp only [lipAtScale]

/-- For nonpositive radius `r ≤ 0`, the open ball `Metric.ball x r` is empty and
`PaperLib.Metric.lipAtScale` equals `0`. -/
theorem lipAtScale_of_nonpos (f : X → Y) {r : ℝ} (hr : r ≤ 0) (x : X) :
    lipAtScale f r x = 0 := by
  simp [lipAtScale_def, Metric.ball_eq_empty.mpr hr]

/-- Every point `u ∈ Metric.ball x r` bounds `PaperLib.Metric.lipAtScale f r x` from below by
`edist (f x) (f u) / ENNReal.ofReal r`. -/
theorem le_lipAtScale_of_mem_ball {f : X → Y} {r : ℝ} {x u : X} (hu : u ∈ Metric.ball x r) :
    edist (f x) (f u) / ENNReal.ofReal r ≤ lipAtScale f r x := by
  rw [lipAtScale_def]
  exact le_biSup (fun y ↦ edist (f x) (f y) / ENNReal.ofReal r) hu

/-- Upper-bound characterization of `PaperLib.Metric.lipAtScale f r x` over points in
`Metric.ball x r`. -/
theorem lipAtScale_le_iff {f : X → Y} {r : ℝ} {x : X} {c : ℝ≥0∞} :
    lipAtScale f r x ≤ c ↔ ∀ u ∈ Metric.ball x r, edist (f x) (f u) / ENNReal.ofReal r ≤ c := by
  rw [lipAtScale_def]
  exact iSup₂_le_iff

/-- A constant map has scale-`r` upper Lipschitz constant `0` at every scale and point. -/
@[simp]
theorem lipAtScale_const (c : Y) (r : ℝ) (x : X) :
    lipAtScale (fun _ : X ↦ c) r x = 0 := by
  simp [lipAtScale_def]

/-- When `Metric.ball (x : X) r` is contained in a subset `s`, the scale-`r` upper Lipschitz
constant of `s.domRestrict f` at `x : s` coincides with that of `f` at `(x : X)`. -/
theorem lipAtScale_subtype_eq {s : Set X} (f : X → Y) {r : ℝ} (x : s)
    (hs : Metric.ball (x : X) r ⊆ s) :
    lipAtScale (s.domRestrict f) r x = lipAtScale f r x := by
  refine le_antisymm (lipAtScale_le_iff.mpr fun u hu ↦ ?_) (lipAtScale_le_iff.mpr fun u hu ↦ ?_)
  · have hu' : (u : X) ∈ Metric.ball (x : X) r := hu
    rw [lipAtScale_def]
    exact le_biSup (fun y ↦ edist (f x) (f y) / ENNReal.ofReal r) hu'
  · have hus : u ∈ s := hs hu
    have hu' : (⟨u, hus⟩ : s) ∈ Metric.ball x r := hu
    rw [lipAtScale_def]
    exact le_biSup
      (fun y : s ↦ edist (s.domRestrict f x) (s.domRestrict f y) / ENNReal.ofReal r) hu'

/-- Two maps agreeing on `Metric.ball x r` (and at `x` when `0 < r`) have equal scale-`r` upper
Lipschitz constants at `x`. -/
theorem lipAtScale_congr {f g : X → Y} {r : ℝ} {x : X}
    (h : ∀ u ∈ Metric.ball x r, f u = g u) (hx : 0 < r → f x = g x) :
    lipAtScale f r x = lipAtScale g r x := by
  by_cases hr : 0 < r
  · have hfx : f x = g x := hx hr
    rw [lipAtScale_def, lipAtScale_def]
    refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
    rw [hfx, h u hu]
  · have hr' : r ≤ 0 := not_lt.mp hr
    rw [lipAtScale_of_nonpos f hr', lipAtScale_of_nonpos g hr']

/-- If `f` is `K`-Lipschitz on a subset `s` containing `Metric.ball x r`, then
`PaperLib.Metric.lipAtScale f r x ≤ K`. -/
theorem lipAtScale_le_of_lipschitzOnWith {f : X → Y} {K : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) {r : ℝ} {x : X} (hs : Metric.ball x r ⊆ s) :
    lipAtScale f r x ≤ K := by
  by_cases hr : 0 < r
  · refine lipAtScale_le_iff.mpr fun u hu ↦ ?_
    have hxs : x ∈ s := hs (Metric.mem_ball_self hr)
    have hus : u ∈ s := hs hu
    have hdist : edist x u ≤ ENNReal.ofReal r := by
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hu).le
    refine ENNReal.div_le_of_le_mul ((hf hxs hus).trans ?_)
    gcongr
  · rw [lipAtScale_of_nonpos f (not_lt.mp hr)]
    exact zero_le

/-- A globally `K`-Lipschitz map has scale-`r` upper Lipschitz constant at most `K` everywhere. -/
theorem lipAtScale_le_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f)
    (r : ℝ) (x : X) :
    lipAtScale f r x ≤ K :=
  lipAtScale_le_of_lipschitzOnWith hf.lipschitzOnWith (subset_univ _)

/-- Post-composing with a `K`-Lipschitz map scales `PaperLib.Metric.lipAtScale` by at most `K`. -/
theorem lipschitzWith_comp_lipAtScale_le {Z : Type*} [PseudoEMetricSpace Z] {K : ℝ≥0}
    {g : Y → Z} (hg : LipschitzWith K g) (f : X → Y) (r : ℝ) (x : X) :
    lipAtScale (g ∘ f) r x ≤ K * lipAtScale f r x := by
  by_cases hr : 0 < r
  · refine lipAtScale_le_iff.mpr fun u hu ↦ ?_
    calc
      edist ((g ∘ f) x) ((g ∘ f) u) / ENNReal.ofReal r
        ≤ ((K : ℝ≥0∞) * edist (f x) (f u)) / ENNReal.ofReal r :=
          ENNReal.div_le_div_right (hg (f x) (f u)) (ENNReal.ofReal r)
      _ = (K : ℝ≥0∞) * (edist (f x) (f u) / ENNReal.ofReal r) :=
          mul_div_assoc (K : ℝ≥0∞) (edist (f x) (f u)) (ENNReal.ofReal r)
      _ ≤ (K : ℝ≥0∞) * lipAtScale f r x := by
          have hle := le_lipAtScale_of_mem_ball (f := f) hu
          gcongr
  · rw [lipAtScale_of_nonpos (g ∘ f) (not_lt.mp hr)]
    exact zero_le

end LipAtScale

section LipAtScalePseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- For a pseudometric codomain, `PaperLib.Metric.lipAtScale f r x` is the supremum of
`ENNReal.ofReal (dist (f x) (f u) / r)` over `u ∈ Metric.ball x r`. -/
theorem lipAtScale_eq_biSup_ofReal (f : X → Y) (r : ℝ) (x : X) :
    lipAtScale f r x = ⨆ u ∈ Metric.ball x r, ENNReal.ofReal (dist (f x) (f u) / r) := by
  by_cases hr : 0 < r
  · rw [lipAtScale_def]
    refine iSup_congr fun u ↦ iSup_congr fun _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_div_of_pos hr]
  · have hr' : r ≤ 0 := not_lt.mp hr
    rw [lipAtScale_of_nonpos f hr']
    simp [Metric.ball_eq_empty.mpr hr']

/-- Specialization of `PaperLib.Metric.lipAtScale` to real-valued functions `f : X → ℝ`. -/
theorem lipAtScale_real_eq (f : X → ℝ) (r : ℝ) (x : X) :
    lipAtScale f r x = ⨆ u ∈ Metric.ball x r, ENNReal.ofReal (|f x - f u| / r) := by
  rw [lipAtScale_eq_biSup_ofReal]
  simp only [Real.dist_eq]

/-- For a pseudometric codomain and `0 < r`, any `u ∈ Metric.ball x r` yields the lower bound
`ENNReal.ofReal (dist (f x) (f u) / r) ≤ PaperLib.Metric.lipAtScale f r x`. -/
theorem ofReal_div_le_lipAtScale_of_mem_ball {f : X → Y} {r : ℝ} {x u : X} (hr : 0 < r)
    (hu : u ∈ Metric.ball x r) :
    ENNReal.ofReal (dist (f x) (f u) / r) ≤ lipAtScale f r x := by
  rw [ENNReal.ofReal_div_of_pos hr, ← edist_dist]
  exact le_lipAtScale_of_mem_ball hu

/-- If `0 < r`, `u ∈ Metric.ball x r`, and `c * r ≤ dist (f x) (f u)`, then
`ENNReal.ofReal c ≤ PaperLib.Metric.lipAtScale f r x`. -/
theorem ofReal_le_lipAtScale_of_mem_ball {f : X → Y} {r c : ℝ} {x u : X} (hr : 0 < r)
    (hu : u ∈ Metric.ball x r) (hc : c * r ≤ dist (f x) (f u)) :
    ENNReal.ofReal c ≤ lipAtScale f r x :=
  (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr).mpr hc)).trans
    (ofReal_div_le_lipAtScale_of_mem_ball hr hu)

/-- Real-distance upper-bound characterization of `PaperLib.Metric.lipAtScale f r x`. -/
theorem lipAtScale_le_iff_ofReal {f : X → Y} {r : ℝ} {x : X} {c : ℝ≥0∞} :
    lipAtScale f r x ≤ c ↔ ∀ u ∈ Metric.ball x r, ENNReal.ofReal (dist (f x) (f u) / r) ≤ c := by
  rw [lipAtScale_eq_biSup_ofReal]
  exact iSup₂_le_iff

end LipAtScalePseudoMetric

section LipAtScaleSeminormed

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Negating a function preserves `PaperLib.Metric.lipAtScale`. -/
@[simp]
theorem lipAtScale_neg (f : X → E) (r : ℝ) (x : X) :
    lipAtScale (-f) r x = lipAtScale f r x := by
  simp only [lipAtScale_def, Pi.neg_apply, edist_neg_neg]

/-- Subadditivity of `PaperLib.Metric.lipAtScale` for functions into a seminormed additive group. -/
theorem lipAtScale_add_le (f g : X → E) (r : ℝ) (x : X) :
    lipAtScale (f + g) r x ≤ lipAtScale f r x + lipAtScale g r x := by
  by_cases hr : 0 < r
  · refine lipAtScale_le_iff.mpr fun u hu ↦ ?_
    calc
      edist ((f + g) x) ((f + g) u) / ENNReal.ofReal r
        ≤ (edist (f x) (f u) + edist (g x) (g u)) / ENNReal.ofReal r :=
          ENNReal.div_le_div_right (edist_add_add_le (f x) (g x) (f u) (g u)) (ENNReal.ofReal r)
      _ = edist (f x) (f u) / ENNReal.ofReal r + edist (g x) (g u) / ENNReal.ofReal r :=
          ENNReal.add_div
      _ ≤ lipAtScale f r x + lipAtScale g r x :=
          add_le_add (le_lipAtScale_of_mem_ball hu) (le_lipAtScale_of_mem_ball hu)
  · rw [lipAtScale_of_nonpos (f + g) (not_lt.mp hr)]
    exact zero_le

/-- Positive homogeneity of `PaperLib.Metric.lipAtScale` under scalar multiplication. -/
@[simp]
theorem lipAtScale_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) (f : X → E) (r : ℝ) (x : X) :
    lipAtScale (c • f) r x = ‖c‖ₑ * lipAtScale f r x := by
  simp only [lipAtScale_def, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
    mul_div_assoc, ENNReal.mul_iSup]
  rfl

end LipAtScaleSeminormed

/-! ### Extended-Real Global and Subset-Restricted Lipschitz Seminorms (`lipNorm`, `lipNormOn`) -/

section LipNorm

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The extended-real global Lipschitz seminorm
$\|f\|_{\mathrm{lip}} = \sup_{u \neq v} \mathrm{edist}(f(u), f(v)) / \mathrm{edist}(u, v)$ of
`f : X → Y`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def lipNorm (f : X → Y) : ℝ≥0∞ :=
  ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v

/-- Definitional unfolding of `PaperLib.Metric.lipNorm`. -/
theorem lipNorm_def (f : X → Y) :
    lipNorm f = ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v := by
  simp only [lipNorm]

/-- The extended-real Lipschitz seminorm $\|f|_s\|_{\mathrm{lip}}$ of the restriction of
`f : X → Y` to a subset `s : Set X`. -/
@[expose] noncomputable def lipNormOn (f : X → Y) (s : Set X) : ℝ≥0∞ :=
  lipNorm (s.domRestrict f)

/-- Definitional unfolding of `PaperLib.Metric.lipNormOn`. -/
theorem lipNormOn_def (f : X → Y) (s : Set X) :
    lipNormOn f s = lipNorm (s.domRestrict f) := by
  simp only [lipNormOn]

/-- Explicit double bounded supremum formula for `PaperLib.Metric.lipNormOn f s` over distinct
points of `s`. -/
theorem lipNormOn_eq_biSup (f : X → Y) (s : Set X) :
    lipNormOn f s =
      ⨆ (u ∈ s) (v ∈ s) (_ : u ≠ v), edist (f u) (f v) / edist u v := by
  rw [lipNormOn_def, lipNorm_def]
  refine le_antisymm
    (iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun huv ↦ ?_)
    (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_)
  · have hne : (u : X) ≠ (v : X) := fun h ↦ huv (Subtype.ext h)
    exact le_iSup₂_of_le (u : X) u.2 <|
      le_iSup₂_of_le (v : X) v.2 <|
        le_iSup_of_le hne le_rfl
  · have hne : (⟨u, hu⟩ : s) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    exact le_iSup_of_le (⟨u, hu⟩ : s) <|
      le_iSup_of_le (⟨v, hv⟩ : s) <|
        le_iSup_of_le hne le_rfl

/-- Monotonicity of `PaperLib.Metric.lipNormOn` with respect to subset inclusion. -/
theorem lipNormOn_mono (f : X → Y) {s t : Set X} (hst : s ⊆ t) :
    lipNormOn f s ≤ lipNormOn f t := by
  rw [lipNormOn_eq_biSup, lipNormOn_eq_biSup]
  exact iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦
    le_iSup₂_of_le u (hst hu) <| le_iSup₂_of_le v (hst hv) <| le_iSup_of_le huv le_rfl

/-- A constant map has global Lipschitz seminorm `0`. -/
@[simp]
theorem lipNorm_const (c : Y) :
    lipNorm (fun _ : X ↦ c) = 0 := by
  simp [lipNorm_def]

/-- A constant map has subset-restricted Lipschitz seminorm `0`. -/
@[simp]
theorem lipNormOn_const (c : Y) (s : Set X) :
    lipNormOn (fun _ : X ↦ c) s = 0 := by
  simp [lipNormOn_def, lipNorm_def]

/-- If `f` is `K`-Lipschitz on `s`, then `PaperLib.Metric.lipNormOn f s ≤ K`. -/
theorem lipNormOn_le_of_lipschitzOnWith {f : X → Y} {K : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) :
    lipNormOn f s ≤ K := by
  rw [lipNormOn_eq_biSup]
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun _ ↦ ?_
  exact ENNReal.div_le_of_le_mul (hf hu hv)

/-- If `f` is globally `K`-Lipschitz, then `PaperLib.Metric.lipNorm f ≤ K`. -/
theorem lipNorm_le_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    lipNorm f ≤ K := by
  rw [lipNorm_def]
  refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun _ ↦ ?_
  exact ENNReal.div_le_of_le_mul (hf u v)

end LipNorm

section LipNormPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- On a pseudometric domain, `TauCeti.localLipschitzDeriv f x` equals the infimum over positive
radii `r : ℝ` of `PaperLib.Metric.lipNormOn f (Metric.ball x r)`. -/
theorem localLipschitzDeriv_eq_iInf_lipNormOn (f : X → Y) (x : X) :
    TauCeti.localLipschitzDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), lipNormOn f (Metric.ball x r) := by
  rw [TauCeti.localLipschitzDeriv_eq_iInf_ball]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  exact (lipNormOn_eq_biSup f (Metric.ball x r)).symm

/-- On a pseudometric domain, `TauCeti.localLipschitzDeriv f x` equals the infimum over positive
radii `r : ℝ` of `PaperLib.Metric.lipNorm ((Metric.ball x r).domRestrict f)`. -/
theorem localLipschitzDeriv_eq_iInf_lipNorm_domRestrict (f : X → Y) (x : X) :
    TauCeti.localLipschitzDeriv f x =
      ⨅ (r : ℝ) (_ : 0 < r), lipNorm ((Metric.ball x r).domRestrict f) :=
  localLipschitzDeriv_eq_iInf_lipNormOn f x

end LipNormPseudoMetric

/-! ### Little Lipschitz Derivative (`littleLipDeriv`) & Pointwise Derivative Calculus -/

section LittleLipDeriv

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- The little Lipschitz derivative
$\mathrm{lip}\, f(x) = \liminf_{r \to 0^+} \mathrm{Lip}^r f(x)$ of `f : X → Y` at `x : X`, valued
in `ℝ≥0∞`. -/
@[expose] noncomputable def littleLipDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0)

/-- Definitional unfolding of `PaperLib.Metric.littleLipDeriv`. -/
theorem littleLipDeriv_def (f : X → Y) (x : X) :
    littleLipDeriv f x = Filter.liminf (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0) := by
  simp only [littleLipDeriv]

/-- The upper limit of `PaperLib.Metric.lipAtScale f r x` as `r → 0⁺` coincides with the big
Lipschitz derivative `TauCeti.localLipschitzConstant f x`. -/
theorem limsup_lipAtScale_eq_localLipschitzConstant (f : X → Y) (x : X) :
    Filter.limsup (fun r : ℝ ↦ lipAtScale f r x) (𝓝[>] 0) = TauCeti.localLipschitzConstant f x := by
  rw [TauCeti.localLipschitzConstant_eq_limsup_eball]
  have hmap : Filter.map ENNReal.ofReal (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ≥0∞) := by
    refine le_antisymm ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact ENNReal.ofReal_pos.mpr hr
    · intro s hs
      rw [Filter.mem_map] at *
      rw [(nhdsGT_basis (0 : ℝ)).mem_iff] at hs
      rcases hs with ⟨ε, hε, hsub⟩
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (ENNReal.ofReal_pos.mpr hε)) ?_
      intro r ⟨hr0, hrε⟩
      have hr_top : r ≠ ⊤ := ne_top_of_lt (hrε.trans ENNReal.ofReal_lt_top)
      have htr : r.toReal ∈ Ioo (0 : ℝ) ε := by
        refine ⟨ENNReal.toReal_pos hr0.ne' hr_top, ?_⟩
        exact (ENNReal.lt_ofReal_iff_toReal_lt hr_top).mp hrε
      have hmem := hsub htr
      simpa [ENNReal.ofReal_toReal hr_top] using hmem
  rw [← hmap, ← Filter.limsup_comp]
  refine Filter.limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  rw [lipAtScale_def]
  refine iSup_congr fun u ↦ iSup_congr_Prop ?_ fun _ ↦ ?_
  · simp [Metric.mem_ball]
  · rw [edist_comm]

/-- The little Lipschitz derivative is bounded above by the big Lipschitz derivative. -/
theorem littleLipDeriv_le_localLipschitzConstant (f : X → Y) (x : X) :
    littleLipDeriv f x ≤ TauCeti.localLipschitzConstant f x := by
  rw [littleLipDeriv_def, ← limsup_lipAtScale_eq_localLipschitzConstant]
  exact Filter.liminf_le_limsup

/-- The little Lipschitz derivative is bounded above by the local Lipschitz derivative. -/
theorem littleLipDeriv_le_localLipschitzDeriv (f : X → Y) (x : X) :
    littleLipDeriv f x ≤ TauCeti.localLipschitzDeriv f x :=
  (littleLipDeriv_le_localLipschitzConstant f x).trans
    (TauCeti.localLipschitzConstant_le_localLipschitzDeriv f x)

/-- If `f` is `K`-Lipschitz on a neighborhood `s` of `x`, then
`PaperLib.Metric.littleLipDeriv f x ≤ K`. -/
theorem littleLipDeriv_le_of_lipschitzOnWith {f : X → Y} {K : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) {x : X} (hs : s ∈ 𝓝 x) :
    littleLipDeriv f x ≤ K :=
  (littleLipDeriv_le_localLipschitzDeriv f x).trans (hf.localLipschitzDeriv_le hs)

/-- A globally `K`-Lipschitz map has little Lipschitz derivative at most `K` everywhere. -/
theorem littleLipDeriv_le_of_lipschitzWith {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : X) :
    littleLipDeriv f x ≤ K :=
  littleLipDeriv_le_of_lipschitzOnWith hf.lipschitzOnWith univ_mem

/-- A constant map has little Lipschitz derivative `0` everywhere. -/
@[simp]
theorem littleLipDeriv_const (c : Y) (x : X) :
    littleLipDeriv (fun _ : X ↦ c) x = 0 := by
  rw [littleLipDeriv_def]
  simp only [lipAtScale_const]
  exact Filter.liminf_const (0 : ℝ≥0∞)

/-- Two maps agreeing on a neighborhood of `x` have the same little Lipschitz derivative at `x`. -/
theorem littleLipDeriv_congr {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    littleLipDeriv f x = littleLipDeriv g x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp h
  rw [littleLipDeriv_def, littleLipDeriv_def]
  refine Filter.liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact lipAtScale_congr (fun u hu ↦ hball (Metric.ball_subset_ball hr.2.le hu))
    (fun _ ↦ h.self_of_nhds)

/-- On an open subset `s : Set X`, the little Lipschitz derivative of `s.domRestrict f` at `x : s`
coincides with that of `f` at `(x : X)`. -/
theorem littleLipDeriv_subtype_eq_of_isOpen {s : Set X} (hs : IsOpen s) (f : X → Y) (x : s) :
    littleLipDeriv (s.domRestrict f) x = littleLipDeriv f x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hs x.1 x.2
  rw [littleLipDeriv_def, littleLipDeriv_def]
  refine Filter.liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact lipAtScale_subtype_eq f x ((Metric.ball_subset_ball hr.2.le).trans hball)

private lemma exists_ball_subset_singleton_of_notMem_derivedSet {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    ∃ r₀ > 0, Metric.ball x r₀ ⊆ {x} := by
  rw [mem_derivedSet, AccPt, principal_univ, inf_top_eq, not_neBot, nhdsWithin,
    inf_principal_eq_bot, compl_compl] at hx
  exact Metric.mem_nhds_iff.mp hx

private lemma eventually_lipAtScale_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    (fun r : ℝ ↦ lipAtScale f r x) =ᶠ[𝓝[>] 0] 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_subset_singleton_of_notMem_derivedSet hx
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  refine le_antisymm (lipAtScale_le_iff.mpr fun u hu ↦ ?_) zero_le
  have hux : u = x := mem_singleton_iff.mp (hball (Metric.ball_subset_ball hr.2.le hu))
  simp [hux]

/-- At an isolated point `x ∉ derivedSet Set.univ`, the little Lipschitz derivative vanishes. -/
theorem littleLipDeriv_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    littleLipDeriv f x = 0 := by
  rw [littleLipDeriv_def,
    Filter.liminf_congr (eventually_lipAtScale_eq_zero_of_notMem_derivedSet f hx)]
  exact Filter.liminf_const (0 : ℝ≥0∞)

/-- At an isolated point `x ∉ derivedSet Set.univ`, the big Lipschitz derivative vanishes. -/
theorem localLipschitzConstant_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    TauCeti.localLipschitzConstant f x = 0 := by
  rw [← limsup_lipAtScale_eq_localLipschitzConstant,
    Filter.limsup_congr (eventually_lipAtScale_eq_zero_of_notMem_derivedSet f hx)]
  exact Filter.limsup_const (0 : ℝ≥0∞)

/-- At an isolated point `x ∉ derivedSet Set.univ`, the local Lipschitz derivative vanishes. -/
theorem localLipschitzDeriv_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (Set.univ : Set X)) :
    TauCeti.localLipschitzDeriv f x = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_ball_subset_singleton_of_notMem_derivedSet hx
  rw [localLipschitzDeriv_eq_iInf_lipNormOn]
  refine le_antisymm ((iInf₂_le r₀ hr₀).trans ?_) zero_le
  rw [lipNormOn_eq_biSup]
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
  have hux : u = x := mem_singleton_iff.mp (hball hu)
  have hvx : v = x := mem_singleton_iff.mp (hball hv)
  exact False.elim (huv (hux.trans hvx.symm))

/-- Scale-interval divergence criterion for `PaperLib.Metric.littleLipDeriv f x = ⊤`: if for
every `M : ℝ` there exists `δ > 0` such that `ENNReal.ofReal M ≤ PaperLib.Metric.lipAtScale f r x`
for all `r ∈ (0, δ)`, then `PaperLib.Metric.littleLipDeriv f x = ⊤`. -/
theorem littleLipDeriv_eq_top_of_forall_Ioo {f : X → Y} {x : X}
    (h : ∀ M : ℝ, ∃ δ > 0, ∀ r ∈ Set.Ioo 0 δ, ENNReal.ofReal M ≤ lipAtScale f r x) :
    littleLipDeriv f x = ⊤ := by
  rw [littleLipDeriv_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  obtain ⟨δ, hδ, hM⟩ := h (M : ℝ)
  rw [Filter.liminf_eq_iSup_iInf]
  refine le_iSup₂_of_le (Set.Ioo 0 δ) (Ioo_mem_nhdsGT hδ) ?_
  refine le_iInf₂ fun r hr ↦ ?_
  simpa [ENNReal.ofReal_coe_nnreal] using hM r hr

end LittleLipDeriv

section LittleLipDerivPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Sequential divergence criterion for `TauCeti.localLipschitzConstant f x = ⊤`: if a sequence
`u n → x` eventually distinct from `x` has difference quotients
`dist (f (u n)) (f x) / dist (u n) x → +∞`, then `TauCeti.localLipschitzConstant f x = ⊤`. -/
theorem localLipschitzConstant_eq_top_of_tendsto {f : X → Y} {x : X}
    {u : ℕ → X} (hu_ne : ∀ᶠ n in atTop, u n ≠ x) (hu_lim : Tendsto u atTop (𝓝 x))
    (hquot : Tendsto (fun n ↦ dist (f (u n)) (f x) / dist (u n) x) atTop atTop) :
    TauCeti.localLipschitzConstant f x = ⊤ := by
  rw [TauCeti.localLipschitzConstant_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  rw [Filter.limsup_eq_iInf_iSup]
  refine le_iInf₂ fun s hs ↦ ?_
  have hu_nhds : Tendsto u atTop (𝓝[≠] x) := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_ne⟩
  have h_ev : ∀ᶠ n in atTop, u n ∈ s ∧ (M : ℝ) ≤ dist (f (u n)) (f x) / dist (u n) x :=
    (hu_nhds.eventually hs).and (hquot.eventually_ge_atTop (M : ℝ))
  obtain ⟨n, hns, hnM⟩ := h_ev.exists
  have hle_quot :
      ENNReal.ofReal (dist (f (u n)) (f x) / dist (u n) x) ≤
        edist (f (u n)) (f x) / edist (u n) x := by
    by_cases hd0 : dist (u n) x = 0
    · simp [hd0]
    · have hd_pos : 0 < dist (u n) x := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      rw [ENNReal.ofReal_div_of_pos hd_pos, edist_dist, edist_dist]
  calc
    (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (dist (f (u n)) (f x) / dist (u n) x) := ENNReal.ofReal_le_ofReal hnM
    _ ≤ edist (f (u n)) (f x) / edist (u n) x := hle_quot
    _ ≤ ⨆ y ∈ s, edist (f y) (f x) / edist y x :=
      le_biSup (fun y ↦ edist (f y) (f x) / edist y x) hns

end LittleLipDerivPseudoMetric

section RealWitnesses

/-- On Euclidean `ℝ`, the identity function satisfies `PaperLib.Metric.lipAtScale id r x = 1` at
every point `x : ℝ` and positive scale `0 < r`. -/
theorem lipAtScale_id_real (x : ℝ) {r : ℝ} (hr : 0 < r) :
    lipAtScale (id : ℝ → ℝ) r x = 1 := by
  refine le_antisymm (by simpa using lipAtScale_le_of_lipschitzWith LipschitzWith.id r x) ?_
  by_contra! hlt
  set b : ℝ := (lipAtScale (id : ℝ → ℝ) r x).toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_enn : ENNReal.ofReal b = lipAtScale (id : ℝ → ℝ) r x :=
    ENNReal.ofReal_toReal hlt.ne_top
  have hb1 : b < 1 := by
    have h1 : ENNReal.ofReal b < ENNReal.ofReal 1 := by simpa [hb_enn] using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1
  set u : ℝ := x + (b + 1) / 2 * r
  have hstep_pos : 0 < (b + 1) / 2 * r := mul_pos (by linarith) hr
  have hstep_lt : (b + 1) / 2 * r < r := by nlinarith
  have hu_ball : u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : u - x = (b + 1) / 2 * r := by
      dsimp [u]
      ring
    rw [hsub, abs_of_pos hstep_pos]
    exact hstep_lt
  have hquot : |(id x : ℝ) - id u| / r = (b + 1) / 2 := by
    simp only [id_eq]
    have hsub : x - u = -((b + 1) / 2 * r) := by
      dsimp [u]
      ring
    rw [hsub, abs_neg, abs_of_pos hstep_pos]
    field_simp [hr.ne']
  have hle := ofReal_div_le_lipAtScale_of_mem_ball (f := (id : ℝ → ℝ)) hr hu_ball
  rw [Real.dist_eq, hquot, ← hb_enn] at hle
  have hge : (b + 1) / 2 ≤ b := (ENNReal.ofReal_le_ofReal_iff hb_nonneg).mp hle
  linarith

/-- On Euclidean `ℝ`, the identity function satisfies `PaperLib.Metric.littleLipDeriv id x = 1`
at every point `x : ℝ`. -/
theorem littleLipDeriv_id_real (x : ℝ) :
    littleLipDeriv (id : ℝ → ℝ) x = 1 := by
  rw [littleLipDeriv_def]
  have hev : (fun r : ℝ ↦ lipAtScale (id : ℝ → ℝ) r x) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact lipAtScale_id_real x hr
  rw [Filter.liminf_congr hev]
  exact Filter.liminf_const (1 : ℝ≥0∞)

end RealWitnesses

/-! ### Scale-Localized Upper Lipschitz Sets & Descriptive Complexity -/

section DescriptiveComplexity

/-- For a continuous map `f : X → Y` between pseudometric spaces, any real threshold `M : ℝ`, and
any `δ : ℝ`, the locus of points `x : X` where
`ENNReal.ofReal M ≤ PaperLib.Metric.lipAtScale f r x` holds for all scales `r ∈ (0, δ)` is closed
in `X`. -/
theorem isClosed_setOf_forall_Ioo_le_lipAtScale {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f) (M δ : ℝ) :
    IsClosed {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) δ, ENNReal.ofReal M ≤ lipAtScale f r x} := by
  by_cases hδ : δ ≤ 0
  · have hset :
        {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) δ, ENNReal.ofReal M ≤ lipAtScale f r x} = Set.univ := by
      ext x
      simp [Set.Ioo_eq_empty_of_le hδ]
    rw [hset]
    exact isClosed_univ
  by_cases hM : M ≤ 0
  · have hset :
        {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) δ, ENNReal.ofReal M ≤ lipAtScale f r x} = Set.univ := by
      ext x
      simp [ENNReal.ofReal_of_nonpos hM]
    rw [hset]
    exact isClosed_univ
  have hM_pos : 0 < M := not_le.mp hM
  rw [← closure_subset_iff_isClosed]
  intro x hx r ⟨hr₀, hr₁⟩
  by_contra! hlt
  have hne_top : lipAtScale f r x ≠ ⊤ := hlt.ne_top
  set b : ℝ := (lipAtScale f r x).toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_enn : ENNReal.ofReal b = lipAtScale f r x := ENNReal.ofReal_toReal hne_top
  have hbM : b < M := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp (hb_enn ▸ hlt)
  set ε : ℝ := M - b
  have : 0 < ε := sub_pos.mpr hbM
  have : ε ≤ M := by linarith
  set θ : ℝ := max (1 / 2) (1 - ε / (4 * M))
  have hθ₀ : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ₁ : θ < 1 := max_lt (by norm_num) (by
    have hdiv : 0 < ε / (4 * M) := by positivity
    linarith)
  have hθ_ge : 1 - ε / (4 * M) ≤ θ := le_max_right _ _
  set r' : ℝ := θ * r
  have hr'₀ : 0 < r' := mul_pos hθ₀ hr₀
  have hr'r : r' < r := mul_lt_of_lt_one_left hr₀ hθ₁
  have hr'₁ : r' < δ := hr'r.trans hr₁
  set η : ℝ := ε * r / 4
  have hη : 0 < η := by positivity
  have hnhds : Metric.ball x (r - r') ∩ (f ⁻¹' Metric.ball (f x) η) ∈ 𝓝 x :=
    inter_mem (Metric.ball_mem_nhds x (sub_pos.mpr hr'r))
      (hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x) hη))
  obtain ⟨y, ⟨hy_ball, hy_f⟩, hyF⟩ := (mem_closure_iff_nhds.mp hx) _ hnhds
  have hy_scale : ENNReal.ofReal M ≤ lipAtScale f r' y := hyF r' ⟨hr'₀, hr'₁⟩
  have hMε_pos : 0 < M - ε / 4 := by linarith
  have hlt_scale : ENNReal.ofReal (M - ε / 4) < lipAtScale f r' y :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)) hy_scale
  rw [lipAtScale_eq_biSup_ofReal] at hlt_scale
  obtain ⟨u, hu_ball, hu_gt⟩ := lt_biSup_iff.mp hlt_scale
  have hu_quot : M - ε / 4 < dist (f y) (f u) / r' := by
    by_contra! hle
    exact not_le_of_gt hu_gt (ENNReal.ofReal_le_ofReal hle)
  have hu_diff : (M - ε / 4) * r' < dist (f y) (f u) := (lt_div_iff₀ hr'₀).mp hu_quot
  have hu_in_x : u ∈ Metric.ball x r := by
    rw [Metric.mem_ball] at hu_ball hy_ball ⊢
    linarith [dist_triangle u y x]
  have hfyx : dist (f y) (f x) < η := hy_f
  have htri : dist (f y) (f u) ≤ dist (f y) (f x) + dist (f x) (f u) :=
    dist_triangle (f y) (f x) (f u)
  have hprod : M - ε / 2 ≤ (M - ε / 4) * θ := by
    have hmul : (M - ε / 4) * (1 - ε / (4 * M)) ≤ (M - ε / 4) * θ :=
      mul_le_mul_of_nonneg_left hθ_ge hMε_pos.le
    have hid : (M - ε / 4) * (1 - ε / (4 * M)) = M - ε / 2 + ε ^ 2 / (16 * M) := by
      field_simp [hM_pos.ne']
      ring
    have hsq : 0 ≤ ε ^ 2 / (16 * M) := by positivity
    linarith
  have hmul_r : (M - ε / 2) * r ≤ (M - ε / 4) * r' := by
    dsimp [r']
    nlinarith
  have hfxu : b * r < dist (f x) (f u) := by
    dsimp [η, ε] at hfyx hmul_r ⊢
    nlinarith
  have hb_lt_quot : b < dist (f x) (f u) / r := (lt_div_iff₀ hr₀).mpr hfxu
  have hcontr : lipAtScale f r x < lipAtScale f r x := by
    calc
      lipAtScale f r x = ENNReal.ofReal b := hb_enn.symm
      _ < ENNReal.ofReal (dist (f x) (f u) / r) :=
        (ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith [mul_nonneg hb_nonneg hr₀.le]) hr₀)).mpr
          hb_lt_quot
      _ ≤ lipAtScale f r x := ofReal_div_le_lipAtScale_of_mem_ball hr₀ hu_in_x
  exact lt_irrefl _ hcontr

section InfinitySets

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- The infinity set $L^\infty(f) = \{x \in X \mid \mathrm{Lip}\, f(x) = \infty\}$ where the big
Lipschitz derivative equals `⊤`. -/
@[expose] def bigLipInfSet (f : X → Y) : Set X :=
  {x : X | TauCeti.localLipschitzConstant f x = ⊤}

/-- The infinity set $\ell^\infty(f) = \{x \in X \mid \mathrm{lip}\, f(x) = \infty\}$ where the
little Lipschitz derivative equals `⊤`. -/
@[expose] def littleLipInfSet (f : X → Y) : Set X :=
  {x : X | littleLipDeriv f x = ⊤}

/-- The infinity set $\mathbb{L}^\infty(f) = \{x \in X \mid \mathbb{L}\mathrm{ip}\, f(x) = \infty\}$
where the local Lipschitz derivative equals `⊤`. -/
@[expose] def localLipInfSet (f : X → Y) : Set X :=
  {x : X | TauCeti.localLipschitzDeriv f x = ⊤}

/-- Definitional unfolding of `PaperLib.Metric.bigLipInfSet`. -/
theorem bigLipInfSet_def (f : X → Y) :
    bigLipInfSet f = {x : X | TauCeti.localLipschitzConstant f x = ⊤} := by
  simp only [bigLipInfSet]

/-- Definitional unfolding of `PaperLib.Metric.littleLipInfSet`. -/
theorem littleLipInfSet_def (f : X → Y) :
    littleLipInfSet f = {x : X | littleLipDeriv f x = ⊤} := by
  simp only [littleLipInfSet]

/-- Definitional unfolding of `PaperLib.Metric.localLipInfSet`. -/
theorem localLipInfSet_def (f : X → Y) :
    localLipInfSet f = {x : X | TauCeti.localLipschitzDeriv f x = ⊤} := by
  simp only [localLipInfSet]

/-- Membership characterization for `PaperLib.Metric.bigLipInfSet`. -/
@[simp, grind =]
theorem mem_bigLipInfSet_iff {f : X → Y} {x : X} :
    x ∈ bigLipInfSet f ↔ TauCeti.localLipschitzConstant f x = ⊤ := by
  rw [bigLipInfSet_def]
  rfl

/-- Membership characterization for `PaperLib.Metric.littleLipInfSet`. -/
@[simp, grind =]
theorem mem_littleLipInfSet_iff {f : X → Y} {x : X} :
    x ∈ littleLipInfSet f ↔ littleLipDeriv f x = ⊤ := by
  rw [littleLipInfSet_def]
  rfl

/-- Membership characterization for `PaperLib.Metric.localLipInfSet`. -/
@[simp, grind =]
theorem mem_localLipInfSet_iff {f : X → Y} {x : X} :
    x ∈ localLipInfSet f ↔ TauCeti.localLipschitzDeriv f x = ⊤ := by
  rw [localLipInfSet_def]
  rfl

/-- Inclusion $\ell^\infty(f) \subseteq L^\infty(f)$. -/
theorem littleLipInfSet_subset_bigLipInfSet (f : X → Y) :
    littleLipInfSet f ⊆ bigLipInfSet f :=
  fun x hx ↦ eq_top_mono (littleLipDeriv_le_localLipschitzConstant f x) hx

/-- Inclusion $L^\infty(f) \subseteq \mathbb{L}^\infty(f)$. -/
theorem bigLipInfSet_subset_localLipInfSet (f : X → Y) :
    bigLipInfSet f ⊆ localLipInfSet f :=
  fun x hx ↦ eq_top_mono (TauCeti.localLipschitzConstant_le_localLipschitzDeriv f x) hx

/-- Inclusion $\ell^\infty(f) \subseteq \mathbb{L}^\infty(f)$. -/
theorem littleLipInfSet_subset_localLipInfSet (f : X → Y) :
    littleLipInfSet f ⊆ localLipInfSet f :=
  (littleLipInfSet_subset_bigLipInfSet f).trans (bigLipInfSet_subset_localLipInfSet f)

/-- Every point of $\mathbb{L}^\infty(f)$ belongs to `derivedSet Set.univ`. -/
theorem localLipInfSet_subset_derivedSet (f : X → Y) :
    localLipInfSet f ⊆ derivedSet (Set.univ : Set X) := by
  intro x hx
  by_contra hnot
  have hzero := localLipschitzDeriv_eq_zero_of_notMem_derivedSet f hnot
  rw [mem_localLipInfSet_iff, hzero] at hx
  exact ENNReal.zero_ne_top hx

/-- Every point of $L^\infty(f)$ belongs to `derivedSet Set.univ`. -/
theorem bigLipInfSet_subset_derivedSet (f : X → Y) :
    bigLipInfSet f ⊆ derivedSet (Set.univ : Set X) :=
  (bigLipInfSet_subset_localLipInfSet f).trans (localLipInfSet_subset_derivedSet f)

/-- Every point of $\ell^\infty(f)$ belongs to `derivedSet Set.univ`. -/
theorem littleLipInfSet_subset_derivedSet (f : X → Y) :
    littleLipInfSet f ⊆ derivedSet (Set.univ : Set X) :=
  (littleLipInfSet_subset_localLipInfSet f).trans (localLipInfSet_subset_derivedSet f)

/-- For any map `f : X → Y`, the local Lipschitz infinity set $\mathbb{L}^\infty(f)$ is closed in
`X`. -/
theorem isClosed_localLipInfSet (f : X → Y) :
    IsClosed (localLipInfSet f) :=
  TauCeti.isClosed_setOf_localLipschitzDeriv_eq_top f

/-- For any continuous map `f : X → Y`, the big Lipschitz infinity set $L^\infty(f)$ is a
$G_\delta$ subset of `X`. -/
theorem isGδ_bigLipInfSet {f : X → Y} (hf : Continuous f) :
    IsGδ (bigLipInfSet f) :=
  hf.isGδ_setOf_localLipschitzConstant_eq_top

end InfinitySets

section InfinitySetsPseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- For any continuous map `f : X → Y` between pseudometric spaces, the little Lipschitz infinity
set $\ell^\infty(f)$ lies in $\boldsymbol{\Pi}^0_3(X)$ (`PaperLib.Descriptive.IsBoldfacePi0 3`). -/
theorem isBoldfacePi0_three_littleLipInfSet {f : X → Y} (hf : Continuous f) :
    PaperLib.Descriptive.IsBoldfacePi0 3 (littleLipInfSet f) := by
  let F : ℕ → ℕ → Set X := fun m k ↦
    {x : X | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      ENNReal.ofReal ((m : ℝ) + 1) ≤ lipAtScale f r x}
  have heq : littleLipInfSet f = ⋂ m : ℕ, ⋃ k : ℕ, F m k := by
    ext x
    simp only [mem_littleLipInfSet_iff, mem_iInter, mem_iUnion]
    constructor
    · intro htop m
      rw [littleLipDeriv_def, Filter.liminf_eq_iSup_iInf] at htop
      have hlt_top :
          ENNReal.ofReal ((m : ℝ) + 1) < ⨆ s ∈ 𝓝[>] (0 : ℝ), ⨅ r ∈ s, lipAtScale f r x := by
        rw [htop]
        exact ENNReal.ofReal_lt_top
      obtain ⟨s, hs, hms⟩ := lt_biSup_iff.mp hlt_top
      obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine ⟨k, fun r hr ↦ ?_⟩
      have hrs : r ∈ s := hδs ⟨hr.1, hr.2.trans hk⟩
      exact hms.le.trans (biInf_le (fun r' ↦ lipAtScale f r' x) hrs)
    · intro hall
      refine littleLipDeriv_eq_top_of_forall_Ioo fun M ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_ge M
      obtain ⟨k, hxk⟩ := hall m
      have hpos : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
      refine ⟨1 / ((k : ℝ) + 1), hpos, fun r hr ↦
        (ENNReal.ofReal_le_ofReal (by linarith)).trans (hxk r hr)⟩
  rw [PaperLib.Descriptive.isBoldfacePi0_add_two_iff]
  refine ⟨fun m ↦ ⋃ k : ℕ, F m k, fun m ↦ ?_, heq⟩
  rw [PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  exact ⟨fun k ↦ F m k,
    fun k ↦ isClosed_setOf_forall_Ioo_le_lipAtScale hf ((m : ℝ) + 1) (1 / ((k : ℝ) + 1)), rfl⟩

/-- Combined Borel classification of the three Lipschitz infinity sets for a continuous map
`f : X → Y` between pseudometric spaces: $\mathbb{L}^\infty(f)$ is closed, $L^\infty(f)$ is
$G_\delta$, and $\ell^\infty(f)$ is $\boldsymbol{\Pi}^0_3(X)$
(`PaperLib.Descriptive.IsBoldfacePi0 3`). -/
theorem isClosed_localLipInfSet_and_isGδ_and_isFσδ {f : X → Y}
    (hf : Continuous f) :
    IsClosed (localLipInfSet f) ∧ IsGδ (bigLipInfSet f) ∧
      PaperLib.Descriptive.IsBoldfacePi0 3 (littleLipInfSet f) :=
  ⟨isClosed_localLipInfSet f, isGδ_bigLipInfSet hf, isBoldfacePi0_three_littleLipInfSet hf⟩

end InfinitySetsPseudoMetric

end DescriptiveComplexity

end PaperLib.Metric
