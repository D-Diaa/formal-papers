/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Krasnosel'skii's Contraction-Plus-Compact Fixed-Point Theorem

Let $C$ be a nonempty closed convex subset of a real Banach space $E$, let $G_1 \colon E \to E$ be
a $K$-contraction on $C$ with $K < 1$, and let $G_2 \colon E \to E$ be continuous on $C$ with
relatively compact image $\overline{G_2(C)}$ such that $G_1(x) + G_2(y) \in C$ for all $x, y \in C$.
**Krasnosel'skii's fixed-point theorem** asserts that $G_1 + G_2$ admits a fixed point $z \in C$
satisfying $G_1(z) + G_2(z) = z$, unifying Banach's contraction mapping theorem ($G_2 = 0$) and
Schauder's fixed-point theorem ($G_1 = 0$).

The proof factors through the closed locus of **admissible shifts**
$\mathrm{admissibleShifts}(C, G_1) = \{y \in E : \forall x \in C,\, G_1(x) + y \in C\}$:
for each admissible shift $y$, the map $x \mapsto G_1(x) + y$ is a strict contraction of the
complete metric space $C$ into itself, so Banach's theorem yields a unique fixed point
$R(y) \in C$ solving $G_1(R(y)) + y = R(y)$. The parameterized resolvent $R$ satisfies the
Lipschitz bound $\|R(y_1) - R(y_2)\| \le (1 - K)^{-1} \|y_1 - y_2\|$ on admissible shifts, and
$\overline{G_2(C)}$ lies inside $\mathrm{admissibleShifts}(C, G_1)$, so $R \circ G_2$ is a
continuous self-map of $C$ whose image has compact closure; applying
`TauCeti.schauderFixedPoint_closedConvex_continuousOn` produces a fixed point of $G_1 + G_2$ in $C$.

## Main declarations

* `NormedSpace.admissibleShifts`, `NormedSpace.admissibleShifts_def`,
  `NormedSpace.mem_admissibleShifts_iff`:
  the shift locus $\{y \in E : \forall x \in C,\, G_1(x) + y \in C\}$.
* `NormedSpace.isClosed_admissibleShifts`, `NormedSpace.closure_image_subset_admissibleShifts`:
  closedness of `admissibleShifts C G₁` and inclusion of `closure (G₂ '' C)` under sum invariance.
* `NormedSpace.existsUnique_fixedPt_add_of_lipschitzOnWith`: unique fixed point in `C` of
  `x ↦ G₁ x + y` for `K < 1` and `y ∈ admissibleShifts C G₁`.
* `NormedSpace.krasnoselskiiResolvent`, `NormedSpace.krasnoselskiiResolvent_def`,
  `NormedSpace.krasnoselskiiResolvent_mem`, `NormedSpace.krasnoselskiiResolvent_eq`,
  `NormedSpace.eq_krasnoselskiiResolvent_of_mem_eq`: the parameterized resolvent
  $R(y) = (I - G_1)^{-1}(y)$ on `C` and its defining fixed-point characterization.
* `NormedSpace.norm_krasnoselskiiResolvent_sub_le`,
  `NormedSpace.lipschitzOnWith_krasnoselskiiResolvent`,
  `NormedSpace.continuousOn_krasnoselskiiResolvent`: $(1 - K)^{-1}$-Lipschitz bound and continuity
  of `krasnoselskiiResolvent C G₁` on `admissibleShifts C G₁`.
* `NormedSpace.krasnoselskiiFixedPoint_closedConvex`,
  `NormedSpace.krasnoselskiiFixedPoint_of_norm_sub_le`,
  `NormedSpace.krasnoselskiiFixedPoint_of_bounded`: Krasnosel'skii's fixed-point theorem on nonempty
  closed convex sets in `LipschitzOnWith`, real-norm, and bounded-set completely-continuous forms.
* `NormedSpace.krasnoselskiiFixedPoint_closedBall`,
  `NormedSpace.krasnoselskiiFixedPoint_closedBall_of_norm_sub_le`: closed-ball specializations on
  `Metric.closedBall (0 : E) R` for `0 ≤ R`.
* `NormedSpace.exists_fixedPt_krasnoselskii_witness_Icc`,
  `NormedSpace.exists_bounded_closedConvex_nonexpansive_no_fixedPt`: positive witness on $[0, 1]$
  and infinite-dimensional sharpness counterexample on the unit positive simplex in
  $\ell^1(\mathbb{N})$ showing that $K < 1$ cannot be relaxed to $1$-Lipschitz isometry even for
  $G_2 = 0$.
-/

public section

open Filter Function Metric Set Topology

namespace NormedSpace

/-! ### Admissible shift locus and parameterized resolvent -/

section AdmissibleShiftsDefs

variable {E : Type*} [Add E]

/-- The locus of **admissible shifts** for a subset `C : Set E` and an operator `G₁ : E → E`:
those vectors `y : E` such that `x ↦ G₁ x + y` maps `C` into `C`. -/
def admissibleShifts (C : Set E) (G₁ : E → E) : Set E :=
  {y : E | ∀ x ∈ C, G₁ x + y ∈ C}

/-- Definitional unfolding of `NormedSpace.admissibleShifts`. -/
theorem admissibleShifts_def (C : Set E) (G₁ : E → E) :
    admissibleShifts C G₁ = {y : E | ∀ x ∈ C, G₁ x + y ∈ C} := by
  rfl

@[simp, grind =]
theorem mem_admissibleShifts_iff {C : Set E} {G₁ : E → E} {y : E} :
    y ∈ admissibleShifts C G₁ ↔ ∀ x ∈ C, G₁ x + y ∈ C := by
  rfl

/-- The **Krasnosel'skii parameterized resolvent** $(I - G_1)^{-1}(y)$ on `C`: if there exists
`z ∈ C` solving `G₁ z + y = z`, chooses such a `z`, and defaults to `y` otherwise. When `C` is a
nonempty closed subset of a complete normed group, `G₁` is `K`-Lipschitz on `C` with `K < 1`, and
`y ∈ admissibleShifts C G₁`, the solution in `C` exists and is unique. -/
noncomputable def krasnoselskiiResolvent (C : Set E) (G₁ : E → E) (y : E) : E := by
  classical exact if h : ∃ z ∈ C, G₁ z + y = z then h.choose else y

/-- Definitional unfolding of `NormedSpace.krasnoselskiiResolvent`. -/
theorem krasnoselskiiResolvent_def (C : Set E) (G₁ : E → E) (y : E) :
    krasnoselskiiResolvent C G₁ y =
      by classical exact if h : ∃ z ∈ C, G₁ z + y = z then h.choose else y := by
  rfl

end AdmissibleShiftsDefs

section AdmissibleShiftsTopology

variable {E : Type*} [NormedAddCommGroup E]

/-- If `C` is closed in a normed additive group, then `admissibleShifts C G₁` is closed for any map
`G₁ : E → E` (even without continuity assumptions on `G₁`, since each slice `y ↦ G₁ x + y` is a
continuous translation). -/
theorem isClosed_admissibleShifts {C : Set E} (hC : IsClosed C) (G₁ : E → E) :
    IsClosed (admissibleShifts C G₁) := by
  have heq : admissibleShifts C G₁ = ⋂ x ∈ C, (fun y ↦ G₁ x + y) ⁻¹' C := by
    ext y
    simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦ hC.preimage (continuous_const_add (G₁ x))

/-- If `C` is closed and `G₁ x + G₂ w ∈ C` for all `x, w ∈ C`, then the closure of `G₂ '' C` is
contained in `admissibleShifts C G₁`. -/
theorem closure_image_subset_admissibleShifts {C : Set E} {G₁ G₂ : E → E} (hC : IsClosed C)
    (hsum : ∀ x ∈ C, ∀ w ∈ C, G₁ x + G₂ w ∈ C) :
    closure (G₂ '' C) ⊆ admissibleShifts C G₁ := by
  refine closure_minimal ?_ (isClosed_admissibleShifts hC G₁)
  rintro _ ⟨w, hw, rfl⟩
  exact mem_admissibleShifts_iff.mpr fun x hx ↦ hsum x hx w hw

/-- Uniqueness characterization of `krasnoselskiiResolvent`: if `G₁` is `K`-Lipschitz on `C` with
`K < 1`, then any `z ∈ C` solving `G₁ z + y = z` coincides with `krasnoselskiiResolvent C G₁ y`. -/
theorem eq_krasnoselskiiResolvent_of_mem_eq {C : Set E} {G₁ : E → E} {K : NNReal} (hK : K < 1)
    (hG₁ : LipschitzOnWith K G₁ C) {y z : E} (hz : z ∈ C) (heq : G₁ z + y = z) :
    z = krasnoselskiiResolvent C G₁ y := by
  have hex : ∃ w ∈ C, G₁ w + y = w := ⟨z, hz, heq⟩
  have hdef : krasnoselskiiResolvent C G₁ y = hex.choose := by
    rw [krasnoselskiiResolvent_def, dite_eq_left hex]
  set w := hex.choose
  obtain ⟨hwC, hweq⟩ := hex.choose_spec
  rw [hdef]
  have hsub : z - w = G₁ z - G₁ w := by
    calc z - w = (G₁ z + y) - (G₁ w + y) := by rw [heq, hweq]
      _ = G₁ z - G₁ w := add_sub_add_right_eq_sub (G₁ z) (G₁ w) y
  have hle : ‖z - w‖ ≤ (K : ℝ) * ‖z - w‖ :=
    calc ‖z - w‖ = ‖G₁ z - G₁ w‖ := congrArg norm hsub
      _ = dist (G₁ z) (G₁ w) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist z w := hG₁.dist_le_mul z hz w hwC
      _ = (K : ℝ) * ‖z - w‖ := by rw [dist_eq_norm]
  have hKpos : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  have hzero : ‖z - w‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

end AdmissibleShiftsTopology

section ResolventComplete

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- For a nonempty closed subset `C` of a complete normed additive group, a strict contraction
`G₁` on `C` with constant `K < 1`, and an admissible shift `y ∈ admissibleShifts C G₁`, there exists
a unique `z ∈ C` satisfying `G₁ z + y = z`. -/
theorem existsUnique_fixedPt_add_of_lipschitzOnWith {C : Set E} (hC : IsClosed C)
    (hne : C.Nonempty) {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    ∃! z, z ∈ C ∧ G₁ z + y = z := by
  have : CompleteSpace C := hC.completeSpace_coe
  have : Nonempty C := hne.to_subtype
  let F : C → C := fun x ↦ ⟨G₁ x + y, mem_admissibleShifts_iff.mp hy x x.2⟩
  have hF_lip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun u v ↦ by
    change dist (G₁ u + y) (G₁ v + y) ≤ (K : ℝ) * dist (u : E) (v : E)
    rw [dist_add_right]
    exact hG₁.dist_le_mul u u.2 v v.2
  have hF_contr : ContractingWith K F := ⟨hK, hF_lip⟩
  let z₀ : C := hF_contr.fixedPoint F
  have hz₀ : F z₀ = z₀ := hF_contr.fixedPoint_isFixedPt
  refine ⟨z₀, ⟨z₀.2, congrArg Subtype.val hz₀⟩, ?_⟩
  rintro w ⟨hwC, hwy⟩
  have hw_fix : IsFixedPt F ⟨w, hwC⟩ := Subtype.ext hwy
  exact congrArg Subtype.val (hF_contr.fixedPoint_unique hw_fix)

/-- Under the hypotheses of `existsUnique_fixedPt_add_of_lipschitzOnWith`, the parameterized
resolvent `krasnoselskiiResolvent C G₁ y` belongs to `C`. -/
theorem krasnoselskiiResolvent_mem {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    krasnoselskiiResolvent C G₁ y ∈ C := by
  obtain ⟨z, ⟨hzC, hzeq⟩, -⟩ := existsUnique_fixedPt_add_of_lipschitzOnWith hC hne hK hG₁ hy
  have hex : ∃ w ∈ C, G₁ w + y = w := ⟨z, hzC, hzeq⟩
  rw [krasnoselskiiResolvent_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Under the hypotheses of `existsUnique_fixedPt_add_of_lipschitzOnWith`, the parameterized
resolvent `krasnoselskiiResolvent C G₁ y` solves `G₁ (krasnoselskiiResolvent C G₁ y) + y =
krasnoselskiiResolvent C G₁ y`. -/
theorem krasnoselskiiResolvent_eq {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y : E} (hy : y ∈ admissibleShifts C G₁) :
    G₁ (krasnoselskiiResolvent C G₁ y) + y = krasnoselskiiResolvent C G₁ y := by
  obtain ⟨z, ⟨hzC, hzeq⟩, -⟩ := existsUnique_fixedPt_add_of_lipschitzOnWith hC hne hK hG₁ hy
  have hex : ∃ w ∈ C, G₁ w + y = w := ⟨z, hzC, hzeq⟩
  rw [krasnoselskiiResolvent_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-! ### Lipschitz continuity of the parameterized resolvent -/

/-- **Lipschitz estimate for the Krasnosel'skii resolvent**: for a nonempty closed subset `C` of a
complete normed additive group and `G₁` `K`-Lipschitz on `C` with `K < 1`, any two admissible
shifts `y₁, y₂ ∈ admissibleShifts C G₁` satisfy
`‖krasnoselskiiResolvent C G₁ y₁ - krasnoselskiiResolvent C G₁ y₂‖ ≤ (1 - K)⁻¹ * ‖y₁ - y₂‖`. -/
theorem norm_krasnoselskiiResolvent_sub_le {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ admissibleShifts C G₁) (hy₂ : y₂ ∈ admissibleShifts C G₁) :
    ‖krasnoselskiiResolvent C G₁ y₁ - krasnoselskiiResolvent C G₁ y₂‖ ≤
      (1 - (K : ℝ))⁻¹ * ‖y₁ - y₂‖ := by
  set z₁ := krasnoselskiiResolvent C G₁ y₁
  set z₂ := krasnoselskiiResolvent C G₁ y₂
  have hz₁C : z₁ ∈ C := krasnoselskiiResolvent_mem hC hne hK hG₁ hy₁
  have hz₂C : z₂ ∈ C := krasnoselskiiResolvent_mem hC hne hK hG₁ hy₂
  have heq₁ : G₁ z₁ + y₁ = z₁ := krasnoselskiiResolvent_eq hC hne hK hG₁ hy₁
  have heq₂ : G₁ z₂ + y₂ = z₂ := krasnoselskiiResolvent_eq hC hne hK hG₁ hy₂
  have hdiff : z₁ - z₂ = (G₁ z₁ - G₁ z₂) + (y₁ - y₂) := by
    calc z₁ - z₂ = (G₁ z₁ + y₁) - (G₁ z₂ + y₂) := by rw [heq₁, heq₂]
      _ = (G₁ z₁ - G₁ z₂) + (y₁ - y₂) := by abel
  have hG₁_est : ‖G₁ z₁ - G₁ z₂‖ ≤ (K : ℝ) * ‖z₁ - z₂‖ := by
    simpa only [dist_eq_norm] using hG₁.dist_le_mul z₁ hz₁C z₂ hz₂C
  have htri : ‖z₁ - z₂‖ ≤ (K : ℝ) * ‖z₁ - z₂‖ + ‖y₁ - y₂‖ := by
    calc ‖z₁ - z₂‖ = ‖(G₁ z₁ - G₁ z₂) + (y₁ - y₂)‖ := by rw [hdiff]
      _ ≤ ‖G₁ z₁ - G₁ z₂‖ + ‖y₁ - y₂‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖z₁ - z₂‖ + ‖y₁ - y₂‖ := by gcongr
  have hKpos : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  have hmul : (1 - (K : ℝ)) * ‖z₁ - z₂‖ ≤ ‖y₁ - y₂‖ := by linarith
  calc ‖z₁ - z₂‖ = (1 - (K : ℝ))⁻¹ * ((1 - (K : ℝ)) * ‖z₁ - z₂‖) := by
        rw [inv_mul_cancel_left₀ hKpos.ne']
    _ ≤ (1 - (K : ℝ))⁻¹ * ‖y₁ - y₂‖ :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hKpos.le)

/-- `LipschitzOnWith` form of the Krasnosel'skii resolvent estimate on `admissibleShifts C G₁`. -/
theorem lipschitzOnWith_krasnoselskiiResolvent {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C) :
    LipschitzOnWith (1 - K)⁻¹ (krasnoselskiiResolvent C G₁) (admissibleShifts C G₁) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [NNReal.coe_inv, NNReal.coe_sub hK.le, NNReal.coe_one, dist_eq_norm, dist_eq_norm]
  exact norm_krasnoselskiiResolvent_sub_le hC hne hK hG₁ hy₁ hy₂

/-- Continuity of `krasnoselskiiResolvent C G₁` on `admissibleShifts C G₁` when `C` is nonempty and
closed and `G₁` is `K`-Lipschitz on `C` with `K < 1`. -/
theorem continuousOn_krasnoselskiiResolvent {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    {G₁ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C) :
    ContinuousOn (krasnoselskiiResolvent C G₁) (admissibleShifts C G₁) :=
  (lipschitzOnWith_krasnoselskiiResolvent hC hne hK hG₁).continuousOn

end ResolventComplete

/-! ### Krasnosel'skii's fixed-point theorem and corollaries -/

section KrasnoselskiiFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Krasnosel'skii's fixed-point theorem**: let `C` be a nonempty closed convex subset of a real
Banach space `E`, let `G₁ : E → E` be `K`-Lipschitz on `C` with `K < 1`, and let `G₂ : E → E` be
continuous on `C` such that `closure (G₂ '' C)` is compact and `G₁ x + G₂ y ∈ C` for all
`x, y ∈ C`. Then there exists `z ∈ C` such that `G₁ z + G₂ z = z`. -/
theorem krasnoselskiiFixedPoint_closedConvex {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {G₁ G₂ : E → E} {K : NNReal} (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ C)
    (hG₂_cont : ContinuousOn G₂ C) (hG₂_comp : IsCompact (closure (G₂ '' C)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z := by
  let R := krasnoselskiiResolvent C G₁
  have hcl_sub : closure (G₂ '' C) ⊆ admissibleShifts C G₁ :=
    closure_image_subset_admissibleShifts hC hsum
  have hG₂_maps_cl : MapsTo G₂ C (closure (G₂ '' C)) :=
    fun x hx ↦ subset_closure (mem_image_of_mem G₂ hx)
  have hR_cont_cl : ContinuousOn R (closure (G₂ '' C)) :=
    (continuousOn_krasnoselskiiResolvent hC hne hK hG₁).mono hcl_sub
  have hRG₂_cont : ContinuousOn (R ∘ G₂) C :=
    hR_cont_cl.comp hG₂_cont hG₂_maps_cl
  have hRG₂_maps : MapsTo (R ∘ G₂) C C :=
    fun x hx ↦ krasnoselskiiResolvent_mem hC hne hK hG₁ (hcl_sub (hG₂_maps_cl hx))
  have hR_img_comp : IsCompact (R '' closure (G₂ '' C)) :=
    hG₂_comp.image_of_continuousOn hR_cont_cl
  have hRG₂_comp : IsCompact (closure ((R ∘ G₂) '' C)) := by
    refine hR_img_comp.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hR_img_comp.isClosed)
    rw [image_comp]
    exact image_mono subset_closure
  obtain ⟨z, hzC, hz_fix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hC hconv hne hRG₂_cont hRG₂_maps hRG₂_comp
  have hz_adm : G₂ z ∈ admissibleShifts C G₁ := hcl_sub (hG₂_maps_cl hzC)
  have hz_res : G₁ (R (G₂ z)) + G₂ z = R (G₂ z) :=
    krasnoselskiiResolvent_eq hC hne hK hG₁ hz_adm
  have hz_eq : R (G₂ z) = z := hz_fix.eq
  rw [hz_eq] at hz_res
  exact ⟨z, hzC, hz_res⟩

/-- Real-constant formulation of **Krasnosel'skii's fixed-point theorem**: if `0 ≤ k < 1` and
`‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖` for all `x, y ∈ C`, together with continuity and relative compactness
of `G₂` on `C` and sum invariance `G₁ x + G₂ y ∈ C`, then `G₁ + G₂` has a fixed point in `C`. -/
theorem krasnoselskiiFixedPoint_of_norm_sub_le {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {G₁ G₂ : E → E} {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hG₁ : ∀ x ∈ C, ∀ y ∈ C, ‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖)
    (hG₂_cont : ContinuousOn G₂ C) (hG₂_comp : IsCompact (closure (G₂ '' C)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z := by
  let K : NNReal := ⟨k, hk₀⟩
  have hK : K < 1 := NNReal.coe_lt_one.mp hk₁
  have hG₁_lip : LipschitzOnWith K G₁ C := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hG₁ x hx y hy
  exact krasnoselskiiFixedPoint_closedConvex hC hconv hne hK hG₁_lip hG₂_cont hG₂_comp hsum

/-- Bounded-domain completely-continuous formulation of **Krasnosel'skii's fixed-point theorem**:
on a nonempty bounded closed convex set `C`, if `G₁` is a strict contraction on `C`, `G₂` is
continuous on `C` and sends every bounded subset of `C` to a set with compact closure, and
`G₁ x + G₂ y ∈ C` for all `x, y ∈ C`, then `G₁ + G₂` has a fixed point in `C`. -/
theorem krasnoselskiiFixedPoint_of_bounded {C : Set E} (hC : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (hbdd : Bornology.IsBounded C) {G₁ G₂ : E → E} {K : NNReal} (hK : K < 1)
    (hG₁ : LipschitzOnWith K G₁ C) (hG₂_cont : ContinuousOn G₂ C)
    (hG₂_comp : ∀ S ⊆ C, Bornology.IsBounded S → IsCompact (closure (G₂ '' S)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) :
    ∃ z ∈ C, G₁ z + G₂ z = z :=
  krasnoselskiiFixedPoint_closedConvex hC hconv hne hK hG₁ hG₂_cont
    (hG₂_comp C Subset.rfl hbdd) hsum

/-- **Krasnosel'skii's fixed-point theorem on a closed ball**: for `0 ≤ R`, if `G₁` is
`K`-Lipschitz on `Metric.closedBall (0 : E) R` with `K < 1`, `G₂` is continuous on the ball with
compactly-closed image, and `‖G₁ x + G₂ y‖ ≤ R` whenever `x, y ∈ Metric.closedBall (0 : E) R`,
then `G₁ + G₂` has a fixed point in `Metric.closedBall (0 : E) R`. -/
theorem krasnoselskiiFixedPoint_closedBall {R : ℝ} (hR : 0 ≤ R) {G₁ G₂ : E → E} {K : NNReal}
    (hK : K < 1) (hG₁ : LipschitzOnWith K G₁ (closedBall 0 R))
    (hG₂_cont : ContinuousOn G₂ (closedBall 0 R))
    (hG₂_comp : IsCompact (closure (G₂ '' closedBall 0 R)))
    (hsum : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x + G₂ y‖ ≤ R) :
    ∃ z ∈ closedBall (0 : E) R, G₁ z + G₂ z = z :=
  krasnoselskiiFixedPoint_closedConvex isClosed_closedBall (convex_closedBall 0 R)
    (nonempty_closedBall.2 hR) hK hG₁ hG₂_cont hG₂_comp fun x hx y hy ↦
      mem_closedBall_zero_iff.mpr (hsum x hx y hy)

/-- Real-constant closed-ball corollary of **Krasnosel'skii's fixed-point theorem**: for `0 ≤ R`
and `0 ≤ k < 1`, if `‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖` and `‖G₁ x + G₂ y‖ ≤ R` for all
`x, y ∈ Metric.closedBall (0 : E) R`, and `G₂` is continuous on the ball with compactly-closed
image, then `G₁ + G₂` has a fixed point in `Metric.closedBall (0 : E) R`. -/
theorem krasnoselskiiFixedPoint_closedBall_of_norm_sub_le {R : ℝ} (hR : 0 ≤ R) {G₁ G₂ : E → E}
    {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hG₁ : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x - G₁ y‖ ≤ k * ‖x - y‖)
    (hG₂_cont : ContinuousOn G₂ (closedBall 0 R))
    (hG₂_comp : IsCompact (closure (G₂ '' closedBall 0 R)))
    (hsum : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, ‖G₁ x + G₂ y‖ ≤ R) :
    ∃ z ∈ closedBall (0 : E) R, G₁ z + G₂ z = z :=
  krasnoselskiiFixedPoint_of_norm_sub_le isClosed_closedBall (convex_closedBall 0 R)
    (nonempty_closedBall.2 hR) hk₀ hk₁ hG₁ hG₂_cont hG₂_comp fun x hx y hy ↦
      mem_closedBall_zero_iff.mpr (hsum x hx y hy)

end KrasnoselskiiFixedPoint

/-! ### Positive witness and infinite-dimensional sharpness at `K = 1` -/

section Sharpness

/-- **Positive Krasnosel'skii witness on `[0, 1]`**: there exist a strict contraction
`G₁ : ℝ → ℝ` (`x ↦ x / 2`, with Lipschitz constant `1 / 2 < 1`) and a nonlinear continuous map
`G₂ : ℝ → ℝ` (`y ↦ y ^ 2 / 4 + 1 / 4`) satisfying every hypothesis of
`krasnoselskiiFixedPoint_closedConvex` on `Set.Icc (0 : ℝ) 1` and admitting a fixed point in
`Set.Icc (0 : ℝ) 1`. -/
theorem exists_fixedPt_krasnoselskii_witness_Icc :
    ∃ (G₁ G₂ : ℝ → ℝ) (K : NNReal),
      K < 1 ∧
      LipschitzOnWith K G₁ (Icc (0 : ℝ) 1) ∧
      ContinuousOn G₂ (Icc (0 : ℝ) 1) ∧
      IsCompact (closure (G₂ '' Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G₁ x + G₂ y ∈ Icc (0 : ℝ) 1) ∧
      ∃ z ∈ Icc (0 : ℝ) 1, G₁ z + G₂ z = z := by
  let G₁ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  let G₂ : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * y ^ 2 + 1 / 4
  let K : NNReal := 1 / 2
  have hK : K < 1 := by norm_num [K]
  have hG₁_lip : LipschitzOnWith K G₁ (Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      simp only [G₁, K, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← mul_sub,
        norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), le_rfl]
  have hG₂_cont_all : Continuous G₂ := by fun_prop
  have hG₂_cont : ContinuousOn G₂ (Icc (0 : ℝ) 1) := hG₂_cont_all.continuousOn
  have hG₂_img_comp : IsCompact (G₂ '' Icc (0 : ℝ) 1) := isCompact_Icc.image hG₂_cont_all
  have hG₂_comp : IsCompact (closure (G₂ '' Icc (0 : ℝ) 1)) := by
    rwa [hG₂_img_comp.isClosed.closure_eq]
  have hsum : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G₁ x + G₂ y ∈ Icc (0 : ℝ) 1 := by
    rintro x ⟨hx₀, hx₁⟩ y ⟨hy₀, hy₁⟩
    refine ⟨by positivity, ?_⟩
    dsimp only [G₁, G₂]
    nlinarith
  exact ⟨G₁, G₂, K, hK, hG₁_lip, hG₂_cont, hG₂_comp, hsum,
    krasnoselskiiFixedPoint_closedConvex isClosed_Icc (convex_Icc 0 1)
      (nonempty_Icc.mpr zero_le_one) hK hG₁_lip hG₂_cont hG₂_comp hsum⟩

/-- Coordinatewise right shift on sequences `ℕ → ℝ`: sends index `0` to `0` and `n + 1` to `f n`. -/
private def rightShiftSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

private lemma memℓp_one_rightShiftSeq (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    Memℓp (rightShiftSeq x) 1 := by
  apply memℓp_gen
  rw [← summable_nat_add_iff 1]
  simpa [rightShiftSeq] using x.2.summable (by simp)

/-- Right shift on `ℓ¹(ℕ, ℝ)` as an operator `lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1`. -/
private noncomputable def lpOneRightShift (x : lp (fun _ : ℕ ↦ ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨rightShiftSeq x, memℓp_one_rightShiftSeq x⟩

private lemma isometry_lpOneRightShift : Isometry lpOneRightShift := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
  have hsum : Summable fun n ↦ ‖(lpOneRightShift x - lpOneRightShift y) n‖ := by
    simpa using (lpOneRightShift x - lpOneRightShift y).2.summable (by simp)
  rw [hsum.tsum_eq_zero_add]
  have hzero : ‖(lpOneRightShift x - lpOneRightShift y) 0‖ = 0 := by
    change ‖rightShiftSeq x 0 - rightShiftSeq y 0‖ = 0
    simp [rightShiftSeq]
  have hsucc : (fun n ↦ ‖(lpOneRightShift x - lpOneRightShift y) (n + 1)‖) =
      fun n ↦ ‖(x - y) n‖ := by
    ext n
    rfl
  rw [hzero, zero_add, hsucc]

/-- **Sharpness of `K < 1` in Krasnosel'skii's fixed-point theorem**: on the real Banach space
`lp (fun _ : ℕ ↦ ℝ) 1`, the unit positive simplex
`C = {x | (∀ n, 0 ≤ x n) ∧ ∑' n, x n = 1}` is nonempty, closed, convex, and bounded; the right
shift `G₁` is a global isometry (hence `1`-Lipschitz on `C`) mapping `C` into `C`; and `G₂ = 0` is
continuous with compactly-closed image such that `G₁ x + G₂ y ∈ C` for all `x, y ∈ C`, yet
`G₁ + G₂` has no fixed point in `C`. -/
theorem exists_bounded_closedConvex_nonexpansive_no_fixedPt :
    ∃ (C : Set (lp (fun _ : ℕ ↦ ℝ) 1))
      (G₁ G₂ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1),
      IsClosed C ∧
      Convex ℝ C ∧
      C.Nonempty ∧
      Bornology.IsBounded C ∧
      Isometry G₁ ∧
      LipschitzOnWith 1 G₁ C ∧
      ContinuousOn G₂ C ∧
      IsCompact (closure (G₂ '' C)) ∧
      (∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C) ∧
      ¬ ∃ z ∈ C, G₁ z + G₂ z = z := by
  let C : Set (lp (fun _ : ℕ ↦ ℝ) 1) := {x | (∀ n, 0 ≤ x n) ∧ ∑' n, x n = 1}
  let G₁ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1 := lpOneRightShift
  let G₂ : lp (fun _ : ℕ ↦ ℝ) 1 → lp (fun _ : ℕ ↦ ℝ) 1 := fun _ ↦ 0
  have hC_closed : IsClosed C := by
    have heq : C = (⋂ n : ℕ, (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ x n) ⁻¹' Ici 0) ∩
        {x : lp (fun _ : ℕ ↦ ℝ) 1 | lp.tsumCLM ℝ ℕ ℝ x = 1} := by
      ext x
      simp [C]
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_eq (lp.tsumCLM ℝ ℕ ℝ).continuous continuous_const)
    exact isClosed_iInter fun n ↦ isClosed_Ici.preimage (lp.lipschitzWith_one_eval 1 n).continuous
  have hC_conv : Convex ℝ C := by
    rintro x ⟨hx_nn, hx_sum⟩ y ⟨hy_nn, hy_sum⟩ a b ha hb hab
    refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hx_nn n)) (mul_nonneg hb (hy_nn n)), ?_⟩
    have hlin := (lp.tsumCLM ℝ ℕ ℝ).map_add (a • x) (b • y)
    rw [map_smul, map_smul] at hlin
    simpa [hx_sum, hy_sum, hab] using hlin
  have hC_ne : C.Nonempty := by
    refine ⟨lp.single 1 0 (1 : ℝ), fun n ↦ ?_, ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [Pi.single_eq_of_ne hn]
    · rw [tsum_eq_single 0 fun n hn ↦ by simp [Pi.single_eq_of_ne hn]]
      simp
  have hC_bdd : Bornology.IsBounded C := by
    refine (isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)) (r := 1)).subset
      fun x ⟨hx_nn, hx_sum⟩ ↦ ?_
    rw [mem_closedBall_zero_iff, lp.norm_eq_tsum_rpow (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
    have hnorm : (fun n ↦ ‖x n‖) = fun n ↦ x n := by
      ext n
      exact Real.norm_of_nonneg (hx_nn n)
    rw [hnorm, hx_sum]
  have hG₁_iso : Isometry G₁ := isometry_lpOneRightShift
  have hG₁_lip : LipschitzOnWith 1 G₁ C := hG₁_iso.lipschitzWith.lipschitzOnWith
  have hG₂_cont : ContinuousOn G₂ C := continuousOn_const
  have hG₂_comp : IsCompact (closure (G₂ '' C)) := by
    refine isCompact_singleton (x := (0 : lp (fun _ : ℕ ↦ ℝ) 1)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_singleton)
    rintro _ ⟨_, _, rfl⟩
    exact mem_singleton 0
  have hsum : ∀ x ∈ C, ∀ y ∈ C, G₁ x + G₂ y ∈ C := by
    rintro x ⟨hx_nn, hx_sum⟩ y -
    change G₁ x + 0 ∈ C
    rw [add_zero]
    refine ⟨fun n ↦ ?_, ?_⟩
    · cases n with
      | zero => exact le_rfl
      | succ n => exact hx_nn n
    · have hs : Summable fun n ↦ G₁ x n := (G₁ x).2.summable_of_one
      rw [hs.tsum_eq_zero_add]
      change 0 + ∑' n, x n = 1
      rw [zero_add, hx_sum]
  have hno_fix : ¬ ∃ z ∈ C, G₁ z + G₂ z = z := by
    rintro ⟨z, ⟨-, hz_sum⟩, hz_eq⟩
    change G₁ z + 0 = z at hz_eq
    rw [add_zero] at hz_eq
    have hz_zero : ∀ n, z n = 0 := by
      intro n
      induction n with
      | zero =>
        rw [← hz_eq]
        rfl
      | succ n ih =>
        have hstep : z (n + 1) = G₁ z (n + 1) := congrArg (fun w : lp (fun _ : ℕ ↦ ℝ) 1 ↦ w (n + 1))
          hz_eq.symm
        exact hstep.trans ih
    simp [hz_zero] at hz_sum
  exact ⟨C, G₁, G₂, hC_closed, hC_conv, hC_ne, hC_bdd, hG₁_iso, hG₁_lip, hG₂_cont, hG₂_comp,
    hsum, hno_fix⟩

end Sharpness

end NormedSpace
