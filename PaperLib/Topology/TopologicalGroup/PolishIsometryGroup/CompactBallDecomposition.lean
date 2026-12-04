/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Compact-Ball Chain Decomposition and Local Compactness of Stabilized Isometry Groups

For a locally compact metric space `M`, this module constructs the canonical isometry-invariant
compact-ball radius function `PaperLib.Metric.compactRadius`, the associated clopen equivalence
relation `PaperLib.Metric.compactChainRel` whose classes partition `M` into countably many
clopen pieces when `M` is separable, and proves that for every finite subset `F : Finset M` the
pointwise isometry group of the finite union of classes `⋃ x ∈ F, compactChainClass x` is locally
compact (under standard Lean axioms).

## Main declarations

- `PaperLib.Metric.compactRadius`: maximal radius in $[0, 1]$ whose closed ball is compact.
- `PaperLib.Metric.compactRadius_pos`, `PaperLib.Metric.compactRadius_le_one`,
  `PaperLib.Metric.isCompact_closedBall_of_lt_compactRadius`,
  `PaperLib.Metric.compactRadius_map`, `PaperLib.Metric.abs_compactRadius_sub_le`.
- `PaperLib.Metric.compactChainRel`, `PaperLib.Metric.compactChainSetoid`,
  `PaperLib.Metric.compactChainClass`: the isometry-invariant clopen chain equivalence relation.
- `PaperLib.Metric.isOpen_compactChainClass`, `PaperLib.Metric.isClosed_compactChainClass`,
  `PaperLib.Metric.compactChainRel_map`, `PaperLib.Metric.countable_quotient_compactChainSetoid`.
- `PaperLib.Metric.locallyCompactSpace_pointwiseIsometryGroup_of_finset_classes`: local
  compactness of `PointwiseIsometryGroup (⋃ x ∈ F, compactChainClass x)`.

## References

- A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  Ergodic Theory Dynam. Systems **31** (2011), no. 2, 405–421, DOI `10.1017/S0143385709001138`.
- D. van Dantzig and B. L. van der Waerden, *Über metrisch homogene Räume*, Abh. Math. Sem. Univ.
  Hamburg **6** (1928), 367–376, DOI `10.1007/BF02940623`.
-/

namespace PaperLib.Metric

open Filter Function Set TopologicalSpace Topology
open scoped Topology

section CompactRadius

variable {M : Type*} [MetricSpace M]

/-- The compact-ball radius at `x : M`: the supremum of radii `r ∈ [0, 1]` for which the closed
ball `Metric.closedBall x r` is compact. -/
public noncomputable def compactRadius (x : M) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall x r)}

private lemma compactRadius_set_nonempty (x : M) :
    {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall x r)}.Nonempty :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

private lemma compactRadius_set_bddAbove (x : M) :
    BddAbove {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ IsCompact (Metric.closedBall x r)} :=
  ⟨1, fun _ hr ↦ hr.2.1⟩

public section

/-- `compactRadius x` is always at most `1`. -/
theorem compactRadius_le_one (x : M) : compactRadius x ≤ 1 :=
  csSup_le (compactRadius_set_nonempty x) fun _ hr ↦ hr.2.1

/-- `compactRadius x` is strictly positive in every locally compact metric space. -/
theorem compactRadius_pos [LocallyCompactSpace M] (x : M) : 0 < compactRadius x := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp hK_nhds
  let r := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hr_mem : r ∈ {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ IsCompact (Metric.closedBall x t)} := by
    refine ⟨hr_pos.le, min_le_right _ _, hK_comp.of_isClosed_subset Metric.isClosed_closedBall ?_⟩
    exact (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))).trans
      hδK
  exact lt_of_lt_of_le hr_pos (le_csSup (compactRadius_set_bddAbove x) hr_mem)

/-- Every closed ball of radius strictly smaller than `compactRadius x` is compact. -/
theorem isCompact_closedBall_of_lt_compactRadius {x : M} {r : ℝ} (hr : r < compactRadius x) :
    IsCompact (Metric.closedBall x r) := by
  obtain ⟨r', hr', hrr'⟩ := exists_lt_of_lt_csSup (compactRadius_set_nonempty x) hr
  exact hr'.2.2.of_isClosed_subset Metric.isClosed_closedBall
    (Metric.closedBall_subset_closedBall hrr'.le)

/-- `compactRadius` is invariant under every surjective isometry. -/
theorem compactRadius_map (φ : M ≃ᵢ M) (x : M) : compactRadius (φ x) = compactRadius x := by
  unfold compactRadius
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have himg : φ '' Metric.closedBall x r = Metric.closedBall (φ x) r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, φ.dist_eq] using hz
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [Metric.mem_closedBall] at hy ⊢
      rwa [← φ.dist_eq (φ.symm y) x, φ.apply_symm_apply]
  rw [← himg]
  exact ⟨fun h ↦ by
      have := h.image φ.symm.continuous
      rwa [Set.image_image, show (fun z ↦ φ.symm (φ z)) = id from funext φ.symm_apply_apply,
        Set.image_id] at this,
    fun h ↦ h.image φ.continuous⟩

/-- `compactRadius` is `1`-Lipschitz: `|compactRadius x - compactRadius y| ≤ dist x y`. -/
theorem abs_compactRadius_sub_le (x y : M) : |compactRadius x - compactRadius y| ≤ dist x y := by
  have hle : ∀ a b : M, compactRadius b - dist a b ≤ compactRadius a := fun a b ↦ by
    have hnonneg : 0 ≤ compactRadius a :=
      le_csSup (compactRadius_set_bddAbove a) ⟨le_rfl, zero_le_one, by simp⟩
    by_cases hbd : compactRadius b ≤ dist a b
    · linarith
    · push Not at hbd
      have hsup : compactRadius b ≤ compactRadius a + dist a b := by
        refine csSup_le (compactRadius_set_nonempty b) fun r hr ↦ ?_
        by_cases hrd : r ≤ dist a b
        · linarith
        · push Not at hrd
          have hmem : r - dist a b ∈
              {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ IsCompact (Metric.closedBall a t)} := by
            refine ⟨by linarith, by linarith [hr.2.1, dist_nonneg (x := a) (y := b)],
              hr.2.2.of_isClosed_subset Metric.isClosed_closedBall ?_⟩
            intro z hz
            rw [Metric.mem_closedBall] at hz ⊢
            linarith [dist_triangle z a b]
          have hle_a : r - dist a b ≤ compactRadius a :=
            le_csSup (compactRadius_set_bddAbove a) hmem
          linarith
      linarith
  rw [abs_le]
  constructor
  · linarith [hle x y]
  · rw [dist_comm]; linarith [hle y x]

/-- Continuity of `compactRadius`. -/
@[fun_prop]
theorem continuous_compactRadius : Continuous (compactRadius (M := M)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using abs_compactRadius_sub_le x y).continuous

/-- For a closed subspace `S ⊆ M`, the intrinsic `compactRadius` in `S` is at least the ambient
`compactRadius` in `M`. -/
theorem compactRadius_le_subtype {S : Set M} (hS : IsClosed S) (x : S) :
    compactRadius (x : M) ≤ compactRadius x := by
  refine csSup_le (compactRadius_set_nonempty (x : M)) fun r hr ↦ ?_
  refine le_csSup (compactRadius_set_bddAbove x) ⟨hr.1, hr.2.1, ?_⟩
  have hpre : (Subtype.val : S → M) ⁻¹' Metric.closedBall (x : M) r = Metric.closedBall x r := by
    ext y; rfl
  rw [← hpre]
  exact hS.isClosedEmbedding_subtypeVal.isCompact_preimage hr.2.2

end

end CompactRadius

section ChainRelation

variable {M : Type*} [MetricSpace M]

/-- Single chain step: two points at distance strictly less than
$\frac{1}{4}\min(\rho(x), \rho(y))$. -/
private def compactStep (x y : M) : Prop :=
  dist x y < (1 / 4 : ℝ) * min (compactRadius x) (compactRadius y)

private lemma compactStep_symm {x y : M} (h : compactStep x y) : compactStep y x := by
  simpa [compactStep, dist_comm, min_comm] using h

public section

/-- The chain equivalence relation generated by `dist x y < (1 / 4) * min (ρ x) (ρ y)`. -/
def compactChainRel (x y : M) : Prop :=
  Relation.ReflTransGen (compactStep (M := M)) x y

/-- `compactChainRel` is an equivalence relation on `M`. -/
theorem compactChainRel_equivalence : Equivalence (compactChainRel (M := M)) where
  refl _ := Relation.ReflTransGen.refl
  symm := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (compactStep_symm hstep) ih
  trans := Relation.ReflTransGen.trans

variable (M) in
/-- Setoid associated to `compactChainRel`. -/
def compactChainSetoid : Setoid M :=
  ⟨compactChainRel, compactChainRel_equivalence⟩

/-- The equivalence relation of `compactChainSetoid M` is `compactChainRel`. -/
@[simp]
lemma compactChainSetoid_r {x y : M} :
    (compactChainSetoid M).r x y ↔ compactChainRel x y := Iff.rfl

/-- The `compactChainRel` equivalence class of `x : M`. -/
def compactChainClass (x : M) : Set M :=
  {y : M | compactChainRel x y}

/-- Membership in `compactChainClass x` is `compactChainRel x y`. -/
@[simp]
lemma mem_compactChainClass {x y : M} : y ∈ compactChainClass x ↔ compactChainRel x y := Iff.rfl

/-- Every point belongs to its own `compactChainClass`. -/
lemma self_mem_compactChainClass (x : M) : x ∈ compactChainClass x :=
  Relation.ReflTransGen.refl

/-- Every `compactChainClass` is open in a locally compact metric space. -/
theorem isOpen_compactChainClass [LocallyCompactSpace M] (x : M) :
    IsOpen (compactChainClass x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨compactRadius y / 8, by linarith [compactRadius_pos y], fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hz
  have hlip := abs_compactRadius_sub_le z y
  have hρz : (7 / 8 : ℝ) * compactRadius y < compactRadius z := by
    have := (abs_le.mp hlip).1
    linarith
  have hmin : (7 / 8 : ℝ) * compactRadius y ≤ min (compactRadius y) (compactRadius z) :=
    le_min (by linarith [compactRadius_pos y]) hρz.le
  have hstep : compactStep y z := by
    dsimp [compactStep]
    rw [dist_comm]
    linarith [compactRadius_pos y]
  exact Relation.ReflTransGen.tail hy hstep

/-- Every `compactChainClass` is closed in a locally compact metric space. -/
theorem isClosed_compactChainClass [LocallyCompactSpace M] (x : M) :
    IsClosed (compactChainClass x) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ⟨compactChainClass y, ?_,
    isOpen_compactChainClass y, self_mem_compactChainClass y⟩
  intro z hz hzx
  exact hy (compactChainRel_equivalence.trans hzx (compactChainRel_equivalence.symm hz))

/-- Surjective isometries preserve `compactChainRel`. -/
theorem compactChainRel_map (φ : M ≃ᵢ M) {x y : M} :
    compactChainRel (φ x) (φ y) ↔ compactChainRel x y := by
  have hstep : ∀ (ψ : M ≃ᵢ M) {a b : M}, compactStep a b → compactStep (ψ a) (ψ b) :=
    fun ψ a b h ↦ by
      simpa [compactStep, ψ.dist_eq, compactRadius_map] using h
  have hdir : ∀ (ψ : M ≃ᵢ M) {a b : M}, compactChainRel a b → compactChainRel (ψ a) (ψ b) :=
    fun ψ a b h ↦ by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hstep ψ hs)
  refine ⟨fun h ↦ ?_, hdir φ⟩
  simpa using hdir φ.symm h

/-- In a locally compact separable metric space, there are countably many `compactChainRel`
equivalence classes. -/
theorem countable_quotient_compactChainSetoid [LocallyCompactSpace M] [SeparableSpace M] :
    Countable (Quotient (compactChainSetoid M)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have _ : Countable D := hD_count.to_subtype
  let q : D → Quotient (compactChainSetoid M) := fun d ↦ Quotient.mk (compactChainSetoid M) d.1
  have hsurj : Surjective q := fun c ↦ by
    refine Quotient.inductionOn' c fun x ↦ ?_
    obtain ⟨d, hd_class, hd_D⟩ := hD_dense.inter_open_nonempty (compactChainClass x)
      (isOpen_compactChainClass x) ⟨x, self_mem_compactChainClass x⟩
    exact ⟨⟨d, hd_D⟩, Quotient.sound' (compactChainRel_equivalence.symm hd_class)⟩
  exact hsurj.countable

/-- A finite union of `compactChainClass`es is open. -/
theorem isOpen_biUnion_compactChainClass [LocallyCompactSpace M] (F : Finset M) :
    IsOpen (⋃ x ∈ F, compactChainClass x) :=
  isOpen_biUnion fun x _ ↦ isOpen_compactChainClass x

/-- A finite union of `compactChainClass`es is closed. -/
theorem isClosed_biUnion_compactChainClass [LocallyCompactSpace M] (F : Finset M) :
    IsClosed (⋃ x ∈ F, compactChainClass x) :=
  isClosed_biUnion_finset fun x _ ↦ isClosed_compactChainClass x

end

end ChainRelation

section LocalCompactness

/-- If a locally compact metric space `X` is covered by the `compactChainRel` classes of a finite
set `F₀ : Finset X`, then `PointwiseIsometryGroup X` is locally compact. -/
private theorem locallyCompactSpace_pointwiseIsometryGroup_of_finset_cover
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    (F₀ : Finset X) (hcov : ∀ y : X, ∃ x ∈ F₀, compactChainRel x y) :
    LocallyCompactSpace (PointwiseIsometryGroup X) := by
  let U : Set (PointwiseIsometryGroup X) :=
    {φ | ∀ x ∈ F₀, dist (φ x) x ≤ compactRadius x / 8}
  have hU_symm : ∀ {φ : PointwiseIsometryGroup X}, φ ∈ U → φ⁻¹ ∈ U := fun {φ} hφ x hx ↦ by
    have h1 := hφ x hx
    rw [← φ.dist_eq (φ⁻¹ x) x, φ.apply_inv_self, dist_comm]
    exact h1
  have hU_nhds : U ∈ 𝓝 (1 : PointwiseIsometryGroup X) := by
    let V : Set (PointwiseIsometryGroup X) :=
      ⋂ x ∈ F₀, {φ : PointwiseIsometryGroup X | dist (φ x) x < compactRadius x / 8}
    have hV_open : IsOpen V := isOpen_biInter_finset fun x _ ↦ by
      have hcont : Continuous (fun φ : PointwiseIsometryGroup X ↦ dist (φ x) x) :=
        (PointwiseIsometryGroup.continuous_eval x).dist continuous_const
      exact isOpen_lt hcont continuous_const
    have h1V : (1 : PointwiseIsometryGroup X) ∈ V := by
      simp only [V, mem_iInter, mem_ofPred_eq, PointwiseIsometryGroup.one_apply, dist_self]
      intro x _
      linarith [compactRadius_pos x]
    exact Filter.mem_of_superset (hV_open.mem_nhds h1V) fun φ hφ x hx ↦
      le_of_lt (Set.mem_iInter₂.mp hφ x hx)
  -- Every point `y : X` has relatively compact `U`-orbit by induction along the chain from `F₀`.
  have horbit_compact : ∀ y : X, ∃ K : Set X, IsCompact K ∧ ∀ φ ∈ U, φ y ∈ K := fun y ↦ by
    obtain ⟨x₀, hx₀F, hchain⟩ := hcov y
    induction hchain with
    | refl =>
      refine ⟨Metric.closedBall x₀ (compactRadius x₀ / 8),
        isCompact_closedBall_of_lt_compactRadius (by linarith [compactRadius_pos x₀]),
        fun φ hφ ↦ hφ x₀ hx₀F⟩
    | @tail z w _ hstep ih =>
      obtain ⟨Kz, hKz_comp, hKz_mem⟩ := ih
      let K' : Set X := Kz ∩ {v : X | compactRadius v = compactRadius z}
      have hK'_comp : IsCompact K' :=
        hKz_comp.inter_right (isClosed_eq continuous_compactRadius continuous_const)
      let r : ℝ := compactRadius z / 4
      have hr_pos : 0 < r := div_pos (compactRadius_pos z) (by norm_num)
      have hdzw : dist z w < r := by
        dsimp [compactStep] at hstep
        dsimp [r]
        linarith [min_le_left (compactRadius z) (compactRadius w)]
      have hcover : K' ⊆ ⋃ v ∈ K', Metric.ball v r := fun v hv ↦
        mem_biUnion hv (Metric.mem_ball_self hr_pos)
      obtain ⟨T, hTK', hTfin, hTcov⟩ := hK'_comp.elim_finite_subcover_image
        (fun v _ ↦ Metric.isOpen_ball) hcover
      let Kw : Set X := ⋃ v ∈ T, Metric.closedBall v (3 * r)
      have hKw_comp : IsCompact Kw := hTfin.isCompact_biUnion fun v hv ↦ by
        have hvρ : compactRadius v = compactRadius z := (hTK' hv).2
        exact isCompact_closedBall_of_lt_compactRadius (by
          rw [hvρ]; dsimp [r]; linarith [compactRadius_pos z])
      refine ⟨Kw, hKw_comp, fun φ hφ ↦ ?_⟩
      have hφz_K' : φ z ∈ K' := ⟨hKz_mem φ hφ, compactRadius_map φ.toIsometryEquiv z⟩
      obtain ⟨v, hvT, hv_ball⟩ := mem_iUnion₂.mp (hTcov hφz_K')
      rw [Metric.mem_ball] at hv_ball
      refine mem_biUnion hvT ?_
      rw [Metric.mem_closedBall]
      have hd : dist (φ w) (φ z) = dist z w := by rw [φ.dist_eq, dist_comm]
      linarith [dist_triangle (φ w) (φ z) v]
  choose K hK_comp hK_mem using horbit_compact
  -- Embed `PointwiseIsometryGroup X` into `(X → X) × (X → X)` via `φ ↦ (φ, φ⁻¹)` and apply
  -- Tychonoff's theorem.
  let Ψ : PointwiseIsometryGroup X → (X → X) × (X → X) := fun φ ↦ (⇑φ, ⇑φ⁻¹)
  have hΨ_cont : Continuous Ψ :=
    (continuous_pi fun x ↦ PointwiseIsometryGroup.continuous_eval x).prodMk
      (continuous_pi fun x ↦ (PointwiseIsometryGroup.continuous_eval x).comp continuous_inv)
  have hΨ_ind : IsInducing Ψ := by
    rw [isInducing_iff_nhds]
    intro φ₀
    refine le_antisymm (hΨ_cont.tendsto φ₀).le_comap ?_
    have h1 := PointwiseIsometryGroup.isInducing_coeFn (M := X)
    rw [isInducing_iff_nhds] at h1
    rw [h1 φ₀]
    have hcomp : (fun φ : PointwiseIsometryGroup X ↦ (⇑φ : X → X)) = Prod.fst ∘ Ψ := rfl
    rw [hcomp, ← Filter.comap_comap]
    exact Filter.comap_mono (continuous_fst.tendsto (Ψ φ₀)).le_comap
  have hΨ_emb : IsEmbedding Ψ :=
    ⟨hΨ_ind, fun φ₁ φ₂ h ↦ PointwiseIsometryGroup.ext fun x ↦ congrFun (congrArg Prod.fst h) x⟩
  let C : Set ((X → X) × (X → X)) := (Set.univ.pi K) ×ˢ (Set.univ.pi K)
  have hC_comp : IsCompact C :=
    (isCompact_univ_pi hK_comp).prod (isCompact_univ_pi hK_comp)
  have hΨU_sub : Ψ '' U ⊆ C := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨fun x _ ↦ hK_mem x φ hφ, fun x _ ↦ hK_mem x φ⁻¹ (hU_symm hφ)⟩
  have hΨU_closed : IsClosed (Ψ '' U) := by
    rw [← closure_subset_iff_isClosed]
    rintro ⟨f, g⟩ hfg
    -- Show `f` and `g` are isometries and mutual inverses.
    have hf_iso : ∀ a b : X, dist (f a) (f b) = dist a b := fun a b ↦ by
      have hcont : Continuous (fun p : (X → X) × (X → X) ↦ dist (p.1 a) (p.1 b)) :=
        ((continuous_apply a).comp continuous_fst).dist ((continuous_apply b).comp continuous_fst)
      have hcl : IsClosed {p : (X → X) × (X → X) | dist (p.1 a) (p.1 b) = dist a b} :=
        isClosed_eq hcont continuous_const
      exact closure_minimal (by rintro _ ⟨φ, _, rfl⟩; exact φ.dist_eq a b) hcl hfg
    have hfg_inv : ∀ a : X, f (g a) = a := fun a ↦ by
      refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let O₁ : Set ((X → X) × (X → X)) :=
        {p | dist (p.2 a) (g a) < ε / 2}
      let O₂ : Set ((X → X) × (X → X)) :=
        {p | dist (p.1 (g a)) (f (g a)) < ε / 2}
      have hO₁ : IsOpen O₁ := isOpen_lt
        (((continuous_apply a).comp continuous_snd).dist continuous_const) continuous_const
      have hO₂ : IsOpen O₂ := isOpen_lt
        (((continuous_apply (g a)).comp continuous_fst).dist continuous_const) continuous_const
      have hmem : (f, g) ∈ O₁ ∩ O₂ := ⟨by simp [O₁, half_pos hε], by simp [O₂, half_pos hε]⟩
      obtain ⟨_, ⟨h1, h2⟩, ⟨φ, _, rfl⟩⟩ := mem_closure_iff.mp hfg _ (hO₁.inter hO₂) hmem
      have htri : dist (f (g a)) a ≤ dist (f (g a)) (φ (g a)) + dist (φ (g a)) a :=
        dist_triangle _ _ _
      have hd2 : dist (φ (g a)) a = dist (g a) (φ⁻¹ a) := by
        rw [← φ.dist_eq (g a) (φ⁻¹ a), φ.apply_inv_self]
      have h1' : dist (φ⁻¹ a) (g a) < ε / 2 := h1
      have h2' : dist (φ (g a)) (f (g a)) < ε / 2 := h2
      rw [dist_comm (φ⁻¹ a) (g a)] at h1'
      rw [dist_comm (φ (g a)) (f (g a))] at h2'
      linarith
    have hgf_inv : ∀ a : X, g (f a) = a := fun a ↦ by
      refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let O₁ : Set ((X → X) × (X → X)) :=
        {p | dist (p.1 a) (f a) < ε / 2}
      let O₂ : Set ((X → X) × (X → X)) :=
        {p | dist (p.2 (f a)) (g (f a)) < ε / 2}
      have hO₁ : IsOpen O₁ := isOpen_lt
        (((continuous_apply a).comp continuous_fst).dist continuous_const) continuous_const
      have hO₂ : IsOpen O₂ := isOpen_lt
        (((continuous_apply (f a)).comp continuous_snd).dist continuous_const) continuous_const
      have hmem : (f, g) ∈ O₁ ∩ O₂ := ⟨by simp [O₁, half_pos hε], by simp [O₂, half_pos hε]⟩
      obtain ⟨_, ⟨h1, h2⟩, ⟨φ, _, rfl⟩⟩ := mem_closure_iff.mp hfg _ (hO₁.inter hO₂) hmem
      have htri : dist (g (f a)) a ≤ dist (g (f a)) (φ⁻¹ (f a)) + dist (φ⁻¹ (f a)) a :=
        dist_triangle _ _ _
      have hd2 : dist (φ⁻¹ (f a)) a = dist (f a) (φ a) := by
        rw [← φ⁻¹.dist_eq (f a) (φ a), φ.inv_apply_self]
      have h1' : dist (φ a) (f a) < ε / 2 := h1
      have h2' : dist (φ⁻¹ (f a)) (g (f a)) < ε / 2 := h2
      rw [dist_comm (φ a) (f a)] at h1'
      rw [dist_comm (φ⁻¹ (f a)) (g (f a))] at h2'
      linarith
    let φ₀ : PointwiseIsometryGroup X := PointwiseIsometryGroup.ofIsometryEquiv
      { toFun := f
        invFun := g
        left_inv := hgf_inv
        right_inv := hfg_inv
        isometry_toFun := Isometry.of_dist_eq hf_iso }
    refine ⟨φ₀, fun x hx ↦ ?_, Prod.ext (funext fun x ↦ rfl) (funext fun x ↦ ?_)⟩
    · have hcont : Continuous (fun p : (X → X) × (X → X) ↦ dist (p.1 x) x) :=
        ((continuous_apply x).comp continuous_fst).dist continuous_const
      have hcl : IsClosed {p : (X → X) × (X → X) | dist (p.1 x) x ≤ compactRadius x / 8} :=
        isClosed_le hcont continuous_const
      exact closure_minimal (by rintro _ ⟨φ, hφ, rfl⟩; exact hφ x hx) hcl hfg
    · change φ₀⁻¹ x = g x
      rw [← hgf_inv (φ₀⁻¹ x)]
      change g (φ₀ (φ₀⁻¹ x)) = g x
      rw [φ₀.apply_inv_self]
  have hU_comp : IsCompact U :=
    hΨ_emb.isCompact_iff.mpr (hC_comp.of_isClosed_subset hΨU_closed hΨU_sub)
  have _ : WeaklyLocallyCompactSpace (PointwiseIsometryGroup X) := ⟨fun φ ↦
    ⟨(φ * ·) '' U, hU_comp.image (continuous_const.mul continuous_id),
      by
        have hmem := (Homeomorph.mulLeft φ).isOpenMap.image_mem_nhds hU_nhds
        simpa using hmem⟩⟩
  infer_instance

public section

/-- For any finite subset `F : Finset M` of a locally compact metric space `M`, the pointwise
isometry group of the finite union of chain classes `⋃ x ∈ F, compactChainClass x` is locally
compact. -/
theorem locallyCompactSpace_pointwiseIsometryGroup_of_finset_classes
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] (F : Finset M) :
    LocallyCompactSpace (PointwiseIsometryGroup (⋃ x ∈ F, compactChainClass x : Set M)) := by
  classical
  let S : Set M := ⋃ x ∈ F, compactChainClass x
  have hS_closed : IsClosed S := isClosed_biUnion_compactChainClass F
  have _ : LocallyCompactSpace S := hS_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let F₀ : Finset S := F.attach.image fun x ↦
    ⟨x.1, mem_biUnion x.2 (self_mem_compactChainClass x.1)⟩
  refine locallyCompactSpace_pointwiseIsometryGroup_of_finset_cover F₀ fun y ↦ ?_
  obtain ⟨x, hxF, hchain⟩ := mem_iUnion₂.mp y.2
  have hxS : x ∈ S := mem_biUnion hxF (self_mem_compactChainClass x)
  refine ⟨⟨x, hxS⟩, Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  -- Lift the ambient chain in `M` into `S`, since every intermediate vertex belongs to `S` and
  -- `compactRadius` in `S` is at least `compactRadius` in `M`.
  have hlift : ∀ {a b : M} (ha : a ∈ S) (hb : b ∈ S),
      compactChainRel a b → compactChainRel (⟨a, ha⟩ : S) (⟨b, hb⟩ : S) := by
    intro a b ha hb hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d hac hstep ih =>
      have hcS : c ∈ S := by
        obtain ⟨u, huF, hu⟩ := mem_iUnion₂.mp ha
        exact mem_biUnion huF (compactChainRel_equivalence.trans hu hac)
      refine Relation.ReflTransGen.tail (ih hcS) ?_
      dsimp [compactStep] at hstep ⊢
      have hle : min (compactRadius c) (compactRadius d) ≤
          min (compactRadius (⟨c, hcS⟩ : S)) (compactRadius (⟨d, hb⟩ : S)) :=
        le_min (le_trans (min_le_left _ _) (compactRadius_le_subtype hS_closed ⟨c, hcS⟩))
          (le_trans (min_le_right _ _) (compactRadius_le_subtype hS_closed ⟨d, hb⟩))
      exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left hle (by norm_num))
  exact hlift hxS y.2 hchain

/-- In particular, for every point `x : M` in a locally compact metric space `M`, the pointwise
isometry group of its `compactChainClass x` is locally compact. -/
theorem locallyCompactSpace_pointwiseIsometryGroup_compactChainClass
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] (x : M) :
    LocallyCompactSpace (PointwiseIsometryGroup (compactChainClass x)) := by
  have heq : (⋃ y ∈ ({x} : Finset M), compactChainClass y) = compactChainClass x := by simp
  let e : (⋃ y ∈ ({x} : Finset M), compactChainClass y : Set M) ≃ᵢ compactChainClass x :=
    { toFun := fun z ↦ ⟨z.1, heq ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, heq.symm ▸ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have _ := locallyCompactSpace_pointwiseIsometryGroup_of_finset_classes ({x} : Finset M)
  exact (PointwiseIsometryGroup.congr e).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

end

end LocalCompactness

end PaperLib.Metric
