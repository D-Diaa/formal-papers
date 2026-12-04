module

public import PaperLib.AlgebraicTopology.Cohomology.WedgeSum.Product
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Topology.Compactification.OnePoint.Sphere
public import TauCeti.Topology.Compactification.OnePoint.UnitBall

import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Geometry.Sphere.Connected

/-!
# Manifold Disk-Pinch Surgery and Cohomology Evaluation Additivity

Given a compact oriented `(m + 1)`-manifold `M` equipped with an open coordinate embedding
`e : (Fin (m + 1) → ℝ) → M` (`IsOpenEmbedding e`) and continuous maps `f : C(M, N)` and
`ν : C(S^{m + 1}, N)` into a path-connected space `N`, this module constructs the topological
disk-pinch map `p : M → M ∨ S^{m + 1}`, the collar-adjusted surgery map `f_ν : M → N`, and
proves cohomology-evaluation additivity (`lem:change_of_euler`) together with stabilization
invariance and sign-reversible surgery iteration.

## Main declarations

- `TauCeti.chartCollapseToSphere`, `TauCeti.degree_chartCollapseToSphere`: collapse
  `M → S^{m + 1}` on `e(ball 0 1)` of degree `±1`.
- `TauCeti.manifoldPinchMap`, `homotopic_proj_zero_manifoldPinchMap`,
  `homotopic_proj_one_manifoldPinchMap`: disk-pinch map `M → M ∨ S^{m + 1}` and its projections.
- `TauCeti.sphereReflection`, `degree_sphereReflection_eq_neg_one`: basepoint-fixing reflection on
  `S^{m + 1}` of degree `-1`.
- `TauCeti.manifoldSurgeryMap`, `evalFundamentalClass_manifoldSurgeryMap`,
  `homotopic_comp_manifoldSurgeryMap_of_nullhomotopic`: collar-adjusted surgery map, evaluation
  additivity, and stabilization homotopy invariance.
- `TauCeti.exists_manifoldSurgeryMap_add_and_sub`,
  `TauCeti.exists_iterated_manifoldSurgeryMap_eval_eq_zero`: `+`/`-` surgery and iterated killing.
-/

public section

noncomputable section

open CategoryTheory Metric Module OnePoint Set Topology
open scoped unitInterval

namespace TauCeti

section DiskPinchHelpers

variable {k : ℕ}

private lemma continuous_ite_norm_half {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {m : ℕ} {ρ : X → Fin m → ℝ} (hρ : Continuous ρ) {f g : X → Z}
    (hf : Continuous f) (hg : Continuous g) (hagree : ∀ x, ‖ρ x‖ = 1 / 2 → f x = g x) :
    Continuous (fun x ↦ if ‖ρ x‖ ≤ 1 / 2 then f x else g x) :=
  Continuous.if_le hf hg (continuous_norm.comp hρ) continuous_const hagree

private lemma continuous_extend_of_isOpenEmbedding {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {j : X → Y} (hj : IsOpenEmbedding j)
    {K : Set X} (hK : IsCompact K) {g₁ : X → Z} {g₂ : Y → Z} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) (hag : ∀ x ∉ K, g₁ x = g₂ (j x)) :
    Continuous (Function.extend j g₁ g₂) := by
  classical
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y ∈ range j
  · have hcont : ContinuousOn (fun y' : Y ↦
        if h : y' ∈ range j then g₁ (hj.toHomeomorph.symm ⟨y', h⟩)
        else g₂ y') (range j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfn : (range j).domRestrict (fun y' : Y ↦
          if h : y' ∈ range j then g₁ (hj.toHomeomorph.symm ⟨y', h⟩) else g₂ y') =
          g₁ ∘ hj.toHomeomorph.symm := funext fun y' ↦ dite_eq_left y'.2
      rw [hfn]; exact hg₁.comp hj.toHomeomorph.symm.continuous
    refine (hcont.continuousAt (hj.isOpen_range.mem_nhds hy)).congr
      (Filter.eventuallyEq_of_mem (hj.isOpen_range.mem_nhds hy) fun y' ⟨x, hxj⟩ ↦ ?_)
    subst hxj; rw [hj.injective.extend_apply, dite_eq_left ⟨x, rfl⟩]
    have hjx : hj.toHomeomorph x = ⟨j x, ⟨x, rfl⟩⟩ := rfl
    rw [← hjx, hj.toHomeomorph.symm_apply_apply]
  · have hyK : y ∈ (j '' K)ᶜ := fun ⟨x, _, hxj⟩ ↦ hy ⟨x, hxj⟩
    refine hg₂.continuousAt.congr
      (Filter.eventuallyEq_of_mem ((hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds hyK)
        fun y' hy' ↦ ?_)
    by_cases hr : y' ∈ range j
    · obtain ⟨x, rfl⟩ := hr
      rw [hj.injective.extend_apply]; exact (hag x fun hxK ↦ hy' ⟨x, hxK, rfl⟩).symm
    · exact (Function.extend_apply' _ _ _ hr).symm

/-- Continuous map sending `v ∈ ℝ^k` to `OnePoint.some (univUnitBall.symm v)` for `‖v‖ < 1`
and to `∞` for `1 ≤ ‖v‖`, composed with `onePointHomeomorphSphere k s₀`. -/
@[expose] def unitBallCollapseToSphere (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(Fin k → ℝ, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  ⟨fun v ↦ onePointHomeomorphSphere k s₀ (unitBallToOnePoint v),
    (onePointHomeomorphSphere k s₀).continuous.comp continuous_unitBallToOnePoint⟩

@[simp]
theorem unitBallCollapseToSphere_apply (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : Fin k → ℝ) :
    unitBallCollapseToSphere s₀ v = onePointHomeomorphSphere k s₀ (unitBallToOnePoint v) := rfl

theorem unitBallCollapseToSphere_of_one_le_norm
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {v : Fin k → ℝ} (hv : 1 ≤ ‖v‖) :
    unitBallCollapseToSphere s₀ v = s₀ := by
  rw [unitBallCollapseToSphere_apply, unitBallToOnePoint_apply_of_one_le_norm hv,
    onePointHomeomorphSphere_infty]

theorem unitBallCollapseToSphere_zero (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    unitBallCollapseToSphere s₀ 0 = onePointHomeomorphSphere k s₀ (0 : Fin k → ℝ) := by
  rw [unitBallCollapseToSphere_apply,
    unitBallToOnePoint_apply_of_norm_lt (by simp : ‖(0 : Fin k → ℝ)‖ < 1),
    OpenPartialHomeomorph.univUnitBall_symm_apply_zero]

/-- Radial rescaling `v ↦ ((2 * ‖v‖ - 1) / ‖v‖) • v` for `1 / 2 < ‖v‖ < 1`, `0` for
`‖v‖ ≤ 1 / 2`, and `v` for `1 ≤ ‖v‖`. -/
@[expose] def radialAnnulusExpand (v : Fin k → ℝ) : Fin k → ℝ :=
  if 1 ≤ ‖v‖ then v else if ‖v‖ ≤ 1 / 2 then 0 else ((2 * ‖v‖ - 1) / ‖v‖) • v

theorem radialAnnulusExpand_def (v : Fin k → ℝ) :
    radialAnnulusExpand v =
      if 1 ≤ ‖v‖ then v
      else if ‖v‖ ≤ 1 / 2 then 0 else ((2 * ‖v‖ - 1) / ‖v‖) • v := rfl

@[simp]
theorem radialAnnulusExpand_of_one_le {v : Fin k → ℝ} (hv : 1 ≤ ‖v‖) :
    radialAnnulusExpand v = v := ite_eq_left hv

theorem radialAnnulusExpand_of_le_half {v : Fin k → ℝ} (hv : ‖v‖ ≤ 1 / 2) :
    radialAnnulusExpand v = 0 := by
  rw [radialAnnulusExpand, ite_eq_right (by linarith), ite_eq_left hv]

theorem radialAnnulusExpand_of_mem_annulus
    {v : Fin k → ℝ} (h1 : 1 / 2 < ‖v‖) (h2 : ‖v‖ < 1) :
    radialAnnulusExpand v = ((2 * ‖v‖ - 1) / ‖v‖) • v := by
  rw [radialAnnulusExpand, ite_eq_right h2.not_ge, ite_eq_right h1.not_ge]

theorem continuous_radialAnnulusExpand : Continuous (radialAnnulusExpand (k := k)) := by
  rw [continuous_iff_continuousAt]; intro v₀
  rcases lt_or_ge ‖v₀‖ (1 / 2) with hlt | hge
  · refine (continuous_const (y := (0 : Fin k → ℝ))).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with v hv
    exact (radialAnnulusExpand_of_le_half hv.le).symm
  · have hpos : 0 < ‖v₀‖ := by linarith
    let c : (Fin k → ℝ) → ℝ := fun v ↦ min 1 (max 0 ((2 * ‖v‖ - 1) / ‖v‖))
    have hc : ContinuousAt c v₀ := continuousAt_const.min (continuousAt_const.max
      (((continuous_const.mul continuous_norm).sub continuous_const).continuousAt.div
        continuous_norm.continuousAt hpos.ne'))
    refine (hc.smul continuousAt_id).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hpos] with v hv
    have hv0 : 0 < ‖v‖ := hv
    change c v • v = radialAnnulusExpand v
    by_cases h1 : 1 ≤ ‖v‖
    · rw [radialAnnulusExpand_of_one_le h1]
      have hge1 : 1 ≤ (2 * ‖v‖ - 1) / ‖v‖ := by rw [le_div_iff₀ hv0]; linarith
      dsimp only [c]; rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1, one_smul]
    · by_cases h2 : ‖v‖ ≤ 1 / 2
      · rw [radialAnnulusExpand_of_le_half h2]
        have hle0 : (2 * ‖v‖ - 1) / ‖v‖ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hv0.le
        dsimp only [c]; rw [max_eq_left hle0, min_eq_right zero_le_one, zero_smul]
      · push Not at h1 h2; rw [radialAnnulusExpand_of_mem_annulus h2 h1]
        have h0 : 0 ≤ (2 * ‖v‖ - 1) / ‖v‖ := div_nonneg (by linarith) hv0.le
        have h1' : (2 * ‖v‖ - 1) / ‖v‖ ≤ 1 := by rw [div_le_iff₀ hv0]; linarith
        dsimp only [c]; rw [max_eq_right h0, min_eq_right h1']

/-- Continuous radial map `ℝ^k → ℝ^k` collapsing `closedBall 0 (1 / 2)` to `0` and fixing
`{v | 1 ≤ ‖v‖}` pointwise. -/
@[expose] def radialAnnulusExpandMap : C(Fin k → ℝ, Fin k → ℝ) :=
  ⟨radialAnnulusExpand, continuous_radialAnnulusExpand⟩

@[simp]
theorem radialAnnulusExpandMap_apply (v : Fin k → ℝ) :
    radialAnnulusExpandMap v = radialAnnulusExpand v := rfl

/-- Continuous radial homotopy from `id` to `radialAnnulusExpandMap` fixing
`{v | 1 ≤ ‖v‖}`. -/
def radialAnnulusExpandHomotopy :
    (ContinuousMap.id (Fin k → ℝ)).HomotopyRel radialAnnulusExpandMap {v | 1 ≤ ‖v‖} where
  toFun p := (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • radialAnnulusExpand p.2
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_radialAnnulusExpand.comp continuous_snd))
  map_zero_left v := by simp
  map_one_left v := by simp
  prop' t v hv := by
    change (1 - (t : ℝ)) • v + (t : ℝ) • radialAnnulusExpand v = v
    rw [radialAnnulusExpand_of_one_le hv, ← add_smul, sub_add_cancel, one_smul]

/-- Radial rescaling `v ↦ 2 • v` sending `ball 0 (1 / 2)` onto `ball 0 1`, composed with
`unitBallCollapseToSphere`. It sends `{v | 1 / 2 ≤ ‖v‖}` to `s₀`. -/
@[expose] def halfBallCollapseToSphere (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(Fin k → ℝ, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  ⟨fun v ↦ unitBallCollapseToSphere s₀ ((2 : ℝ) • v),
    (unitBallCollapseToSphere s₀).continuous.comp
      ((continuous_const : Continuous fun _ : Fin k → ℝ ↦ (2 : ℝ)).smul continuous_id)⟩

@[simp]
theorem halfBallCollapseToSphere_apply (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : Fin k → ℝ) :
    halfBallCollapseToSphere s₀ v = unitBallCollapseToSphere s₀ ((2 : ℝ) • v) := rfl

theorem halfBallCollapseToSphere_of_half_le_norm
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {v : Fin k → ℝ} (hv : 1 / 2 ≤ ‖v‖) :
    halfBallCollapseToSphere s₀ v = s₀ := by
  refine unitBallCollapseToSphere_of_one_le_norm s₀ ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- Homotopy from `halfBallCollapseToSphere s₀` to `unitBallCollapseToSphere s₀` fixing
`{v | 1 ≤ ‖v‖}` pointwise. -/
def halfBallCollapseHomotopy (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (halfBallCollapseToSphere s₀).HomotopyRel
      (unitBallCollapseToSphere s₀) {v | 1 ≤ ‖v‖} where
  toFun p := unitBallCollapseToSphere s₀ (((2 : ℝ) - (p.1 : ℝ)) • p.2)
  continuous_toFun :=
    (unitBallCollapseToSphere s₀).continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd)
  map_zero_left v := by simp
  map_one_left v := by norm_num
  prop' t v hv := by
    have hv1 : (1 : ℝ) ≤ ‖v‖ := hv
    have hge : 1 ≤ ‖((2 : ℝ) - (t : ℝ)) • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]; nlinarith [t.2.2]
    change unitBallCollapseToSphere s₀ (((2 : ℝ) - (t : ℝ)) • v) =
      halfBallCollapseToSphere s₀ v
    rw [unitBallCollapseToSphere_of_one_le_norm s₀ hge,
      halfBallCollapseToSphere_of_half_le_norm s₀ (by linarith)]

/-- Extend a continuous map `g : (Fin k → ℝ) → Z` agreeing with `h : M → Z` on
`{v | 1 ≤ ‖v‖}` along an open embedding `e` into a Hausdorff space `M`. -/
def patchOnChart {M Z : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Z]
    {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e) (g : C(Fin k → ℝ, Z)) (h : C(M, Z))
    (hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g v = h (e v)) : C(M, Z) :=
  ⟨Function.extend e g h,
    continuous_extend_of_isOpenEmbedding he (isCompact_closedBall 0 1) g.continuous h.continuous
      fun v hv ↦ hagree v (not_le.1 (mt mem_closedBall_zero_iff.2 hv)).le⟩

@[simp]
theorem patchOnChart_apply_emb {M Z : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Z] {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (g : C(Fin k → ℝ, Z)) (h : C(M, Z))
    (hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g v = h (e v)) (v : Fin k → ℝ) :
    patchOnChart he g h hagree (e v) = g v :=
  he.injective.extend_apply g h v

@[simp]
theorem patchOnChart_apply_of_notMem_range {M Z : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Z] {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (g : C(Fin k → ℝ, Z)) (h : C(M, Z))
    (hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g v = h (e v)) {x : M} (hx : x ∉ range e) :
    patchOnChart he g h hagree x = h x :=
  Function.extend_apply' g h x hx

theorem patchOnChart_apply_of_notMem_ball {M Z : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Z] {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (g : C(Fin k → ℝ, Z)) (h : C(M, Z))
    (hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g v = h (e v))
    {x : M} (hx : x ∉ e '' ball 0 1) :
    patchOnChart he g h hagree x = h x := by
  by_cases hxr : x ∈ range e
  · obtain ⟨v, rfl⟩ := hxr; rw [patchOnChart_apply_emb]
    exact hagree v (by_contra fun hlt ↦ hx ⟨v, mem_ball_zero_iff.2 (lt_of_not_ge hlt), rfl⟩)
  · exact patchOnChart_apply_of_notMem_range he g h hagree hxr

private lemma patchOnChart_comp_eq {M Z : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Z] {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e) (h : C(M, Z)) :
    patchOnChart he (h.comp ⟨e, he.continuous⟩) h (fun _ _ ↦ rfl) = h := by
  ext x; by_cases hx : x ∈ range e
  · obtain ⟨v, rfl⟩ := hx; rw [patchOnChart_apply_emb]; rfl
  · rw [patchOnChart_apply_of_notMem_range _ _ _ _ hx]

/-- Patching a relative homotopy `H : g₀.HomotopyRel g₁ {v | 1 ≤ ‖v‖}` along `e` gives a
homotopy between `patchOnChart he g₀ h _` and `patchOnChart he g₁ h _`. -/
def patchOnChartHomotopy {M Z : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Z]
    {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    {g₀ g₁ : C(Fin k → ℝ, Z)} (H : g₀.HomotopyRel g₁ {v | 1 ≤ ‖v‖}) (h : C(M, Z))
    (hagree₀ : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g₀ v = h (e v))
    (hagree₁ : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ → g₁ v = h (e v)) :
    (patchOnChart he g₀ h hagree₀).Homotopy (patchOnChart he g₁ h hagree₁) :=
  let hj : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) e) :=
    IsOpenEmbedding.id.prodMap he
  { toFun := Function.extend (Prod.map (id : unitInterval → unitInterval) e) H (fun p ↦ h p.2)
    continuous_toFun := continuous_extend_of_isOpenEmbedding hj
      (isCompact_univ.prod (isCompact_closedBall 0 1))
      H.continuous (h.continuous.comp continuous_snd) fun ⟨t, v⟩ htv ↦ by
        have hv1 : 1 ≤ ‖v‖ :=
          (not_le.1 fun hle ↦ htv ⟨mem_univ t, mem_closedBall_zero_iff.2 hle⟩).le
        exact (H.eq_fst t hv1).trans (hagree₀ v hv1)
    map_zero_left := fun x ↦ by
      by_cases hx : x ∈ range e
      · obtain ⟨v, rfl⟩ := hx
        change Function.extend (Prod.map (id : unitInterval → unitInterval) e) _ _
          (Prod.map (id : unitInterval → unitInterval) e (0, v)) = _
        rw [hj.injective.extend_apply, patchOnChart_apply_emb]; exact H.map_zero_left v
      · have hx' : ((0 : unitInterval), x) ∉
            range (Prod.map (id : unitInterval → unitInterval) e) :=
          fun ⟨⟨_, v⟩, hv⟩ ↦ hx ⟨v, congrArg Prod.snd hv⟩
        rw [Function.extend_apply' _ _ _ hx', patchOnChart_apply_of_notMem_range _ _ _ _ hx]
    map_one_left := fun x ↦ by
      by_cases hx : x ∈ range e
      · obtain ⟨v, rfl⟩ := hx
        change Function.extend (Prod.map (id : unitInterval → unitInterval) e) _ _
          (Prod.map (id : unitInterval → unitInterval) e (1, v)) = _
        rw [hj.injective.extend_apply, patchOnChart_apply_emb]; exact H.map_one_left v
      · have hx' : ((1 : unitInterval), x) ∉
            range (Prod.map (id : unitInterval → unitInterval) e) :=
          fun ⟨⟨_, v⟩, hv⟩ ↦ hx ⟨v, congrArg Prod.snd hv⟩
        rw [Function.extend_apply' _ _ _ hx', patchOnChart_apply_of_notMem_range _ _ _ _ hx] }

end DiskPinchHelpers

section ChartCollapse

variable {M : Type} [TopologicalSpace M] [T2Space M] {k : ℕ}

/-- **Disk collapse of a manifold onto `S^k`**: collapse `M \ e(ball 0 1)` to `s₀ ∈ S^k` and
send `e(ball 0 1)` homeomorphically onto `S^k \ {s₀}`. -/
def chartCollapseToSphere {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  patchOnChart he (unitBallCollapseToSphere s₀) (ContinuousMap.const M s₀)
    fun _ hv ↦ unitBallCollapseToSphere_of_one_le_norm s₀ hv

@[simp]
theorem chartCollapseToSphere_apply_emb {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (v : Fin k → ℝ) :
    chartCollapseToSphere he s₀ (e v) = unitBallCollapseToSphere s₀ v :=
  patchOnChart_apply_emb he _ _ _ v

theorem chartCollapseToSphere_of_notMem_ball {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x : M} (hx : x ∉ e '' ball 0 1) :
    chartCollapseToSphere he s₀ x = s₀ :=
  patchOnChart_apply_of_notMem_ball he _ _ _ hx

/-- The fibre of `chartCollapseToSphere he s₀` over the image of `0` is `{e 0}`. -/
theorem chartCollapseToSphere_preimage_center {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    chartCollapseToSphere he s₀ ⁻¹' {chartCollapseToSphere he s₀ (e 0)} = {e 0} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, chartCollapseToSphere_apply_emb,
    unitBallCollapseToSphere_zero]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, chartCollapseToSphere_apply_emb,
    unitBallCollapseToSphere_zero]⟩
  by_cases hball : x ∈ e '' ball 0 1
  · obtain ⟨v, hv, rfl⟩ := hball
    rw [chartCollapseToSphere_apply_emb, unitBallCollapseToSphere_apply,
      (onePointHomeomorphSphere k s₀).injective.eq_iff,
      unitBallToOnePoint_apply_of_norm_lt (mem_ball_zero_iff.1 hv)] at hx
    have hv0 := congrArg OpenPartialHomeomorph.univUnitBall (OnePoint.coe_eq_coe.1 hx)
    rw [OpenPartialHomeomorph.univUnitBall.right_inv hv,
      OpenPartialHomeomorph.univUnitBall_apply_zero] at hv0
    rw [hv0]
  · rw [chartCollapseToSphere_of_notMem_ball he s₀ hball] at hx
    exact absurd ((onePointHomeomorphSphere k s₀).injective
      ((onePointHomeomorphSphere_infty k s₀).trans hx)) (by simp)

/-- `chartCollapseToSphere he s₀` is a local homeomorphism on `e '' ball 0 1`. -/
theorem isLocalHomeomorphOn_chartCollapseToSphere {e : (Fin k → ℝ) → M}
    (he : IsOpenEmbedding e) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    IsLocalHomeomorphOn (chartCollapseToSphere he s₀) (e '' ball 0 1) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]; intro x hx
  refine ⟨e '' ball 0 1, (he.isOpenMap _ isOpen_ball).mem_nhds hx, ?_⟩
  have hrb :
      range (e ∘ ((↑) : ↥(ball (0 : Fin k → ℝ) 1) → Fin k → ℝ)) =
        e '' ball 0 1 := by
    rw [range_comp, Subtype.range_coe]
  let h₁ : ↥(e '' ball 0 1) ≃ₜ ↥(ball (0 : Fin k → ℝ) 1) :=
    (Homeomorph.setCongr hrb.symm).trans
      (he.comp isOpen_ball.isOpenEmbedding_subtypeVal).toHomeomorph.symm
  have hcomp : ((e '' ball 0 1).domRestrict (chartCollapseToSphere he s₀)) =
      (onePointHomeomorphSphere k s₀) ∘
        ((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)) ∘
        (OpenPartialHomeomorph.univUnitBall.symm ∘ Subtype.val ∘ h₁) := by
    funext ⟨y, hy⟩; obtain ⟨v, hv, rfl⟩ := hy
    have hv' : (h₁ ⟨e v, ⟨v, hv, rfl⟩⟩ : Fin k → ℝ) = v :=
      he.injective (congrArg Subtype.val
        ((he.comp isOpen_ball.isOpenEmbedding_subtypeVal).toHomeomorph.apply_symm_apply
          ⟨e v, ⟨⟨v, hv⟩, rfl⟩⟩))
    simp only [Set.domRestrict_apply, Function.comp_apply, chartCollapseToSphere_apply_emb,
      unitBallCollapseToSphere_apply, hv',
      unitBallToOnePoint_apply_of_norm_lt (mem_ball_zero_iff.1 hv)]
  rw [hcomp]
  have hemb_ball : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall.symm ∘
      ((↑) : ↥(ball (0 : Fin k → ℝ) 1) → Fin k → ℝ)) := by
    rw [show OpenPartialHomeomorph.univUnitBall.symm ∘
          ((↑) : ↥(ball (0 : Fin k → ℝ) 1) → Fin k → ℝ) =
        (Homeomorph.Set.univ _).toFun ∘
          OpenPartialHomeomorph.univUnitBall.toHomeomorphSourceTarget.symm ∘
          (Homeomorph.setCongr OpenPartialHomeomorph.univUnitBall_target.symm) from rfl]
    exact (Homeomorph.Set.univ _).isOpenEmbedding.comp
      (OpenPartialHomeomorph.univUnitBall.toHomeomorphSourceTarget.symm.isOpenEmbedding.comp
        (Homeomorph.setCongr _).isOpenEmbedding)
  exact (onePointHomeomorphSphere k s₀).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp (hemb_ball.comp h₁.isOpenEmbedding))

/-- **Degree of the disk collapse is `±1`.** For a compact oriented `(m + 1)`-manifold `M` and
an open coordinate embedding `e : (Fin (m + 1) → ℝ) → M`, `chartCollapseToSphere he s₀` has
degree `1` or `-1`. -/
theorem degree_chartCollapseToSphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M] {m : ℕ}
    (oM : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    oM.degree oS hE (chartCollapseToSphere he s₀) = 1 ∨
      oM.degree oS hE (chartCollapseToSphere he s₀) = -1 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    connectedSpace_euclideanSphere (by omega)
  exact oM.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oS hE finrank_euclideanSpace_fin
    (map_continuous _).isProperMap (chartCollapseToSphere_preimage_center he s₀)
    (isLocalHomeomorphOn_chartCollapseToSphere he s₀) ⟨0, mem_ball_self one_pos, rfl⟩

end ChartCollapse

section ManifoldPinch

/-- The two-summand index family `(M, S^k)` for a manifold pinch map, indexed by `Bool`
(`false ↦ M`, `true ↦ S^k`). -/
abbrev pinchFamily (M : Type) (k : ℕ) : Bool → Type
  | false => M
  | true => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

instance instTopologicalSpacePinchFamily {M : Type} [TopologicalSpace M] (k : ℕ) :
    ∀ b : Bool, TopologicalSpace (pinchFamily M k b)
  | false => ‹TopologicalSpace M›
  | true => inferInstance

/-- Basepoints `(e 0, s₀)` for the wedge sum `M ∨ S^k`. -/
@[expose] def pinchBase {M : Type} {k : ℕ} {e : (Fin k → ℝ) → M}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ∀ b : Bool, pinchFamily M k b
  | false => e 0
  | true => s₀

@[simp]
theorem pinchBase_false {M : Type} {k : ℕ} {e : (Fin k → ℝ) → M}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pinchBase (e := e) s₀ false = e 0 := rfl

@[simp]
theorem pinchBase_true {M : Type} {k : ℕ} {e : (Fin k → ℝ) → M}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    pinchBase (e := e) s₀ true = s₀ := rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] {k : ℕ}

/-- On the coordinate chart `ℝ^k`, map `‖v‖ ≤ 1 / 2` to `S^k` via
`halfBallCollapseToSphere s₀` and `1 / 2 ≤ ‖v‖` to `M` via `e ∘ radialAnnulusExpand`. -/
def chartPinchLocal {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(Fin k → ℝ, WedgeSum (pinchBase (e := e) s₀)) :=
  ⟨fun v ↦ if ‖v‖ ≤ 1 / 2 then
      WedgeSum.incl (pinchBase (e := e) s₀) true (halfBallCollapseToSphere s₀ v)
    else
      WedgeSum.incl (pinchBase (e := e) s₀) false (e (radialAnnulusExpand v)),
    continuous_ite_norm_half continuous_id
      ((WedgeSum.incl _ true).continuous.comp (halfBallCollapseToSphere s₀).continuous)
      ((WedgeSum.incl _ false).continuous.comp (he.continuous.comp continuous_radialAnnulusExpand))
      fun v (hv : ‖v‖ = 1 / 2) ↦ by
        rw [halfBallCollapseToSphere_of_half_le_norm s₀ hv.ge,
          radialAnnulusExpand_of_le_half hv.le]
        exact (WedgeSum.incl_apply_self true).trans (WedgeSum.incl_apply_self false).symm⟩

/-- **The manifold disk-pinch map `p : M → M ∨ S^k`**: collapses `e(sphere 0 (1 / 2))` to the
wedge basepoint, sends `e(ball 0 (1 / 2))` onto the `S^k` summand, and stretches
`M \ e(closedBall 0 (1 / 2))` back onto the `M` summand while fixing `M \ e(ball 0 1)`. -/
def manifoldPinchMap {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(M, WedgeSum (pinchBase (e := e) s₀)) :=
  patchOnChart he (chartPinchLocal he s₀) (WedgeSum.incl (pinchBase (e := e) s₀) false)
    fun v hv ↦ by
      change (if ‖v‖ ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by linarith), radialAnnulusExpand_of_one_le hv]

theorem manifoldPinchMap_apply_emb_of_le_half {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {v : Fin k → ℝ} (hv : ‖v‖ ≤ 1 / 2) :
    manifoldPinchMap he s₀ (e v) =
      WedgeSum.incl (pinchBase (e := e) s₀) true (halfBallCollapseToSphere s₀ v) := by
  rw [manifoldPinchMap, patchOnChart_apply_emb]; exact ite_eq_left hv

theorem manifoldPinchMap_apply_emb_of_half_le {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    {v : Fin k → ℝ} (hv : 1 / 2 ≤ ‖v‖) :
    manifoldPinchMap he s₀ (e v) =
      WedgeSum.incl (pinchBase (e := e) s₀) false (e (radialAnnulusExpand v)) := by
  rw [manifoldPinchMap, patchOnChart_apply_emb]
  change (if ‖v‖ ≤ 1 / 2 then _ else _) = _
  by_cases hle : ‖v‖ ≤ 1 / 2
  · rw [ite_eq_left hle, halfBallCollapseToSphere_of_half_le_norm s₀ hv,
      radialAnnulusExpand_of_le_half hle]
    exact (WedgeSum.incl_apply_self true).trans (WedgeSum.incl_apply_self false).symm
  · rw [ite_eq_right hle]

theorem manifoldPinchMap_of_notMem_ball {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x : M} (hx : x ∉ e '' ball 0 1) :
    manifoldPinchMap he s₀ x = WedgeSum.incl (pinchBase (e := e) s₀) false x :=
  patchOnChart_apply_of_notMem_ball he _ _ _ hx

/-- Projecting `manifoldPinchMap he s₀` onto the `M` summand is homotopic to `id_M`. -/
theorem homotopic_proj_zero_manifoldPinchMap {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ((WedgeSum.proj (pinchBase (e := e) s₀) false).comp (manifoldPinchMap he s₀)).Homotopic
      (ContinuousMap.id M) := by
  let e_emb : C(Fin k → ℝ, M) := ⟨e, he.continuous⟩
  have hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ →
      (e_emb.comp radialAnnulusExpandMap) v = ContinuousMap.id M (e v) := fun v hv ↦
    congrArg e (radialAnnulusExpand_of_one_le hv)
  have heq : (WedgeSum.proj (pinchBase (e := e) s₀) false).comp (manifoldPinchMap he s₀) =
      patchOnChart he (e_emb.comp radialAnnulusExpandMap) (ContinuousMap.id M) hagree := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx
      rw [ContinuousMap.comp_apply, patchOnChart_apply_emb, ContinuousMap.comp_apply]
      by_cases hle : ‖v‖ ≤ 1 / 2
      · rw [manifoldPinchMap_apply_emb_of_le_half he s₀ hle,
          WedgeSum.proj_incl_of_ne (by decide : false ≠ true).symm]
        exact (congrArg e (radialAnnulusExpand_of_le_half hle)).symm
      · rw [manifoldPinchMap_apply_emb_of_half_le he s₀ (le_of_not_ge hle),
          WedgeSum.proj_incl_self]; rfl
    · rw [ContinuousMap.comp_apply, manifoldPinchMap,
        patchOnChart_apply_of_notMem_range _ _ _ _ hx, WedgeSum.proj_incl_self,
        patchOnChart_apply_of_notMem_range _ _ _ _ hx]; rfl
  have hstep : (patchOnChart he (e_emb.comp radialAnnulusExpandMap) (ContinuousMap.id M)
      hagree).Homotopic (patchOnChart he ((ContinuousMap.id M).comp e_emb) (ContinuousMap.id M)
      (fun _ _ ↦ rfl)) :=
    ⟨(patchOnChartHomotopy he (radialAnnulusExpandHomotopy.compContinuousMap e_emb)
      (ContinuousMap.id M) (fun _ _ ↦ rfl) hagree).symm⟩
  rw [heq]; rw [patchOnChart_comp_eq he (ContinuousMap.id M)] at hstep; exact hstep

/-- Projecting `manifoldPinchMap he s₀` onto the `S^k` summand is homotopic to
`chartCollapseToSphere he s₀`. -/
theorem homotopic_proj_one_manifoldPinchMap {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ((WedgeSum.proj (pinchBase (e := e) s₀) true).comp (manifoldPinchMap he s₀)).Homotopic
      (chartCollapseToSphere he s₀) := by
  have hagree : ∀ v : Fin k → ℝ, 1 ≤ ‖v‖ →
      halfBallCollapseToSphere s₀ v = ContinuousMap.const M s₀ (e v) :=
    fun _ hv ↦ halfBallCollapseToSphere_of_half_le_norm s₀ (by linarith)
  have heq : (WedgeSum.proj (pinchBase (e := e) s₀) true).comp (manifoldPinchMap he s₀) =
      patchOnChart he (halfBallCollapseToSphere s₀) (ContinuousMap.const M s₀) hagree := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx
      rw [ContinuousMap.comp_apply, patchOnChart_apply_emb]
      by_cases hle : ‖v‖ ≤ 1 / 2
      · rw [manifoldPinchMap_apply_emb_of_le_half he s₀ hle, WedgeSum.proj_incl_self]
      · rw [manifoldPinchMap_apply_emb_of_half_le he s₀ (le_of_not_ge hle),
          WedgeSum.proj_incl_of_ne (by decide : false ≠ true),
          halfBallCollapseToSphere_of_half_le_norm s₀ (le_of_not_ge hle)]; rfl
    · rw [ContinuousMap.comp_apply, manifoldPinchMap,
        patchOnChart_apply_of_notMem_range _ _ _ _ hx,
        WedgeSum.proj_incl_of_ne (by decide : false ≠ true),
        patchOnChart_apply_of_notMem_range _ _ _ _ hx]; rfl
  rw [heq]
  exact ⟨patchOnChartHomotopy he (halfBallCollapseHomotopy s₀) (ContinuousMap.const M s₀)
    hagree (fun _ hv ↦ unitBallCollapseToSphere_of_one_le_norm s₀ hv)⟩

omit [T2Space M] in
/-- **Good basepoint neighborhood on `M`**: `e '' ball 0 1` strong deformation retracts onto
`{e 0}`. -/
lemma exists_good_nbhd_chart {e : (Fin k → ℝ) → M} (he : IsOpenEmbedding e) :
    ∃ (U : Set M) (_ : IsOpen U) (h0 : e 0 ∈ U),
      Nonempty ((ContinuousMap.id ↥U).HomotopyRel
        (ContinuousMap.const ↥U (⟨e 0, h0⟩ : ↥U)) {(⟨e 0, h0⟩ : ↥U)}) := by
  let U : Set M := e '' ball 0 1
  have h0U : e 0 ∈ U := ⟨0, mem_ball_self one_pos, rfl⟩
  have hrb : range (e ∘ ((↑) : ↥(ball (0 : Fin k → ℝ) 1) → Fin k → ℝ)) = U := by
    rw [range_comp, Subtype.range_coe]
  let hhome : ↥U ≃ₜ ↥(ball (0 : Fin k → ℝ) 1) :=
    (Homeomorph.setCongr hrb.symm).trans
      (he.comp isOpen_ball.isOpenEmbedding_subtypeVal).toHomeomorph.symm
  have hhome0 : hhome ⟨e 0, h0U⟩ = ⟨0, mem_ball_self one_pos⟩ := Subtype.ext <| he.injective
    (congrArg Subtype.val
      ((he.comp isOpen_ball.isOpenEmbedding_subtypeVal).toHomeomorph.apply_symm_apply
        ⟨e 0, ⟨⟨0, mem_ball_self one_pos⟩, rfl⟩⟩))
  have hsym0 : hhome.symm ⟨0, mem_ball_self one_pos⟩ = ⟨e 0, h0U⟩ := by
    rw [← hhome0, hhome.symm_apply_apply]
  have hmem_ball : ∀ p : unitInterval × ↥(ball (0 : Fin k → ℝ) 1),
      (1 - (p.1 : ℝ)) • (p.2 : Fin k → ℝ) ∈ ball (0 : Fin k → ℝ) 1 := fun p ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
    have hv : ‖(p.2 : Fin k → ℝ)‖ < 1 := mem_ball_zero_iff.1 p.2.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ p.1.2.1)) hv
  let Hball : (ContinuousMap.id (ball (0 : Fin k → ℝ) 1)).HomotopyRel
      (ContinuousMap.const _ ⟨0, mem_ball_self one_pos⟩) {⟨0, mem_ball_self one_pos⟩} :=
    { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (p.2 : Fin k → ℝ), hmem_ball p⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)) hmem_ball
      map_zero_left := fun v ↦ Subtype.ext (by simp)
      map_one_left := fun v ↦ Subtype.ext (by simp)
      prop' := fun t v hv ↦ by
        rw [mem_singleton_iff] at hv; subst hv; exact Subtype.ext (smul_zero _) }
  refine ⟨U, he.isOpenMap _ isOpen_ball, h0U, ⟨{
    toFun := fun p ↦ hhome.symm (Hball (p.1, hhome p.2))
    continuous_toFun := hhome.symm.continuous.comp
      (Hball.continuous.comp (continuous_fst.prodMk (hhome.continuous.comp continuous_snd)))
    map_zero_left := fun u ↦ (congrArg hhome.symm (Hball.map_zero_left (hhome u))).trans
      (hhome.symm_apply_apply u)
    map_one_left := fun u ↦ (congrArg hhome.symm (Hball.map_one_left (hhome u))).trans hsym0
    prop' := fun t u hu ↦ by
      rw [mem_singleton_iff] at hu; subst hu
      change hhome.symm (Hball (t, hhome ⟨e 0, h0U⟩)) = ⟨e 0, h0U⟩
      rw [hhome0, Hball.eq_fst t rfl]; exact hsym0 }⟩⟩

/-- **Good basepoint neighborhood on `S^k`**: `S^k \ {-s₀}` is homeomorphic to `ℝ^k` via
`onePointHomeomorphSphere`, so it strong deformation retracts onto `{s₀}`. -/
lemma exists_good_nbhd_sphere (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ∃ (U : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
        (_ : IsOpen U) (hs : s₀ ∈ U),
      Nonempty ((ContinuousMap.id ↥U).HomotopyRel
        (ContinuousMap.const ↥U (⟨s₀, hs⟩ : ↥U)) {(⟨s₀, hs⟩ : ↥U)}) := by
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := {-s₀}ᶜ
  have hs₀ : s₀ ∈ U := mem_compl_singleton_iff.2 (ne_neg_of_mem_unit_sphere ℝ s₀)
  let φ := onePointHomeomorphSphere k (-s₀)
  let e_s : (Fin k → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun v ↦ φ v
  have he_s : IsOpenEmbedding e_s := φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hrange : range e_s = U := by
    ext x; constructor
    · rintro ⟨v, rfl⟩ hx
      exact OnePoint.coe_ne_infty v
        (φ.injective (hx.trans (onePointHomeomorphSphere_infty k (-s₀)).symm))
    · intro hx; cases h : φ.symm x with
      | infty =>
        exfalso; apply hx; have := congrArg φ h
        rwa [φ.apply_symm_apply, onePointHomeomorphSphere_infty] at this
      | coe v => exact ⟨v, by simpa [e_s, h] using φ.apply_symm_apply x⟩
  have hs_mem : s₀ ∈ range e_s := by rwa [hrange]
  obtain ⟨v₀, hv₀⟩ := id hs_mem
  let hhome : ↥U ≃ₜ (Fin k → ℝ) :=
    (Homeomorph.setCongr hrange.symm).trans he_s.toHomeomorph.symm
  have hhome0 : hhome ⟨s₀, hs₀⟩ = v₀ := he_s.injective <|
    (congrArg Subtype.val (he_s.toHomeomorph.apply_symm_apply ⟨s₀, hs_mem⟩)).trans hv₀.symm
  have hsym0 : hhome.symm v₀ = ⟨s₀, hs₀⟩ := by rw [← hhome0, hhome.symm_apply_apply]
  refine ⟨U, isOpen_compl_singleton, hs₀, ⟨{
    toFun := fun p ↦ hhome.symm ((1 - (p.1 : ℝ)) • hhome p.2 + (p.1 : ℝ) • v₀)
    continuous_toFun := hhome.symm.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hhome.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
    map_zero_left := fun u ↦ by simp
    map_one_left := fun u ↦ by simp [hsym0]
    prop' := fun t u hu ↦ by
      rw [mem_singleton_iff] at hu; subst hu
      change hhome.symm ((1 - (t : ℝ)) • hhome ⟨s₀, hs₀⟩ + (t : ℝ) • v₀) =
        ⟨s₀, hs₀⟩
      rw [hhome0, ← add_smul, sub_add_cancel, one_smul]; exact hsym0 }⟩⟩

/-- **Cohomology decomposition on `WedgeSum (pinchBase s₀)`**: every positive-degree cohomology
class `α ∈ H^{m + 1}(M ∨ S^{m + 1}; A)` equals
`(proj false)^* ((incl false)^* α) + (proj true)^* ((incl true)^* α)`. -/
theorem singularCohomology_wedgeSum_eq_sum_proj_incl {m : ℕ}
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (A : ModuleCat.{0} ℤ)
    (α : (TopCat.of (WedgeSum (pinchBase (e := e) s₀))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A (m + 1)) :
    α = TopCat.singularCohomologyMap
          (TopCat.ofHom (WedgeSum.proj (pinchBase (e := e) s₀) false)) (m + 1)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) false)) (m + 1) α) +
        TopCat.singularCohomologyMap
          (TopCat.ofHom (WedgeSum.proj (pinchBase (e := e) s₀) true)) (m + 1)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) true)) (m + 1) α) := by
  obtain ⟨U₀, hU₀o, h0U₀, hU₀⟩ := exists_good_nbhd_chart he
  obtain ⟨U₁, hU₁o, h1U₁, hU₁⟩ := exists_good_nbhd_sphere s₀
  let U : ∀ b : Bool, Set (pinchFamily M (m + 1) b) | false => U₀ | true => U₁
  have hclosed :
      ∀ b : Bool, IsClosed ({pinchBase (e := e) s₀ b} : Set (pinchFamily M (m + 1) b))
    | false => isClosed_singleton | true => isClosed_singleton
  have hUo : ∀ b : Bool, IsOpen (U b) | false => hU₀o | true => hU₁o
  have hxU : ∀ b : Bool, pinchBase (e := e) s₀ b ∈ U b | false => h0U₀ | true => h1U₁
  have hU : ∀ b : Bool, Nonempty ((ContinuousMap.id ↥(U b)).HomotopyRel
      (ContinuousMap.const ↥(U b) ⟨pinchBase (e := e) s₀ b, hxU b⟩)
      {⟨pinchBase (e := e) s₀ b, hxU b⟩}) | false => hU₀ | true => hU₁
  let eqv := WedgeSum.singularCohomologySuccPiEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A
    (pinchBase (e := e) s₀) hclosed hUo hxU hU m
  have hnull (b₁ b₂ : Bool) (hneq : b₁ ≠ b₂) :
      (TopCat.singularCohomologyMap (TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) b₁) ≫
        TopCat.ofHom (WedgeSum.proj (pinchBase (e := e) s₀) b₂)) (m + 1))
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) b₂)) (m + 1) α) = 0 := by
    have hconst : TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) b₁) ≫
        TopCat.ofHom (WedgeSum.proj (pinchBase (e := e) s₀) b₂) =
        TopCat.ofHom (ContinuousMap.const _ (pinchBase (e := e) s₀ b₂)) := by
      ext y; exact WedgeSum.proj_incl_of_ne (x := pinchBase (e := e) s₀) hneq y
    have hnh : (TopCat.ofHom (ContinuousMap.const (pinchFamily M (m + 1) b₁)
        (pinchBase (e := e) s₀ b₂))).hom.Nullhomotopic :=
      ⟨pinchBase (e := e) s₀ b₂, ContinuousMap.Homotopic.refl _⟩
    rw [hconst,
      TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hnh (Nat.succ_ne_zero m)]; rfl
  have hid (b₁ : Bool) :
      TopCat.ofHom (WedgeSum.incl (pinchBase (e := e) s₀) b₁) ≫
        TopCat.ofHom (WedgeSum.proj (pinchBase (e := e) s₀) b₁) = 𝟙 _ := by
    ext y; exact WedgeSum.proj_incl_self (x := pinchBase (e := e) s₀) b₁ y
  apply eqv.injective; ext b
  rw [map_add, Pi.add_apply, WedgeSum.singularCohomologySuccPiEquiv_apply,
    WedgeSum.singularCohomologySuccPiEquiv_apply, WedgeSum.singularCohomologySuccPiEquiv_apply]
  conv_rhs => arg 1; rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  conv_rhs => arg 2; rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp]
  cases b
  · rw [hid false, TopCat.singularCohomologyMap_id,
      hnull false true (by decide : (false : Bool) ≠ true), add_zero]; rfl
  · rw [hnull true false (by decide : (true : Bool) ≠ false), hid true,
      TopCat.singularCohomologyMap_id, zero_add]; rfl

end ManifoldPinch

section SphereReflection

private def clampOneSubTwoNorm (k : ℕ) : C(Fin k → ℝ, unitInterval) :=
  ⟨fun v ↦ ⟨max 0 (min 1 (1 - 2 * ‖v‖)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩,
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul continuous_norm)))) _⟩

private lemma clampOneSubTwoNorm_of_le_half {k : ℕ} {v : Fin k → ℝ} (hv : ‖v‖ ≤ 1 / 2) :
    (clampOneSubTwoNorm k v : ℝ) = 1 - 2 * ‖v‖ := by
  simp [clampOneSubTwoNorm, max_eq_right (by linarith : 0 ≤ 1 - 2 * ‖v‖)]

private def scaledClampMap (k : ℕ) : C(unitInterval × (Fin k → ℝ), unitInterval) :=
  ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * (clampOneSubTwoNorm k p.2 : ℝ),
    ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) (clampOneSubTwoNorm k p.2).2.1,
      by nlinarith [p.1.2.1, p.1.2.2, (clampOneSubTwoNorm k p.2).2.1,
        (clampOneSubTwoNorm k p.2).2.2]⟩⟩,
  Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((clampOneSubTwoNorm k).continuous.comp continuous_snd))) _⟩

private lemma scaledClampMap_zero_left {k : ℕ} (v : Fin k → ℝ) :
    scaledClampMap k (0, v) = clampOneSubTwoNorm k v :=
  Subtype.ext (by simp [scaledClampMap])

private lemma scaledClampMap_one_left {k : ℕ} (v : Fin k → ℝ) :
    scaledClampMap k (1, v) = 0 :=
  Subtype.ext (by simp [scaledClampMap])

private lemma scaledClampMap_of_norm_eq_half {k : ℕ} (t : unitInterval) {v : Fin k → ℝ}
    (hv : ‖v‖ = 1 / 2) : scaledClampMap k (t, v) = 0 :=
  Subtype.ext (by simp [scaledClampMap, clampOneSubTwoNorm_of_le_half hv.le, hv])

private lemma nontrivial_orth_span_sphere {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    Nontrivial (Submodule.span ℝ {(s₀ : EuclideanSpace ℝ (Fin (m + 2)))})ᗮ := by
  have h1 := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(s₀ : EuclideanSpace ℝ (Fin (m + 2)))})
  rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere s₀),
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)] at h1
  have horth :
      finrank ℝ (Submodule.span ℝ {(s₀ : EuclideanSpace ℝ (Fin (m + 2)))})ᗮ = m + 1 := by
    omega
  exact Module.nontrivial_of_finrank_eq_succ horth

private def orthNonzeroVec {m : ℕ} (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    (Submodule.span ℝ {(s₀ : EuclideanSpace ℝ (Fin (m + 2)))})ᗮ :=
  @Exists.choose _ (· ≠ 0) (@exists_ne _ (nontrivial_orth_span_sphere s₀) 0)

private lemma orthNonzeroVec_ne_zero {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    (orthNonzeroVec s₀ : EuclideanSpace ℝ (Fin (m + 2))) ≠ 0 := fun h0 ↦
  @Exists.choose_spec _ (· ≠ 0)
    (@exists_ne _ (nontrivial_orth_span_sphere s₀) 0) (Subtype.ext h0)

/-- **Orientation-reversing reflection on `S^{m + 1}` fixing `s₀`**: restriction to `S^{m + 1}` of
the hyperplane reflection in `(ℝ ∙ w)ᗮ` for a nonzero vector `w ⊥ s₀`. -/
def sphereReflection {m : ℕ} (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
  ⟨(ℝ ∙ (orthNonzeroVec s₀ :
      EuclideanSpace ℝ (Fin (m + 2))))ᗮ.reflection.toLinearIsometry.unitSphereMap,
    (ℝ ∙ (orthNonzeroVec s₀ :
      EuclideanSpace ℝ (Fin (m + 2))))ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩

/-- `sphereReflection s₀` fixes the basepoint `s₀`. -/
@[simp]
theorem sphereReflection_apply_base {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    sphereReflection s₀ s₀ = s₀ := by
  apply Subtype.ext
  rw [sphereReflection, ContinuousMap.coe_mk, LinearIsometry.coe_unitSphereMap_apply]
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (orthNonzeroVec s₀).2

/-- **The reflection `sphereReflection s₀` has homological degree `-1`**. -/
theorem degree_sphereReflection_eq_neg_one {m : ℕ}
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    oS.degree oS finrank_euclideanSpace_fin (sphereReflection s₀) = -1 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    connectedSpace_euclideanSphere (by omega)
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hred : (reducedSingularHomologyFunctor R (m + 1)).map
      (TopCat.ofHom (sphereReflection s₀)) = -𝟙 _ := by
    rw [sphereReflection]
    exact reducedSingularHomologyFunctor_map_reflection_unitSphereMap R
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)) (orthNonzeroVec_ne_zero s₀)
  have hord : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj R).map
      (TopCat.ofHom (sphereReflection s₀)) = -𝟙 _ := by
    have hnat := (reducedSingularHomologyι R (m + 1)).naturality
      (TopCat.ofHom (sphereReflection s₀))
    let ιs := (reducedSingularHomologyι R (m + 1)).app
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1))
    have : IsIso ιs := by dsimp only [ιs]; rw [reducedSingularHomologyι_succ_app]; infer_instance
    rw [hred, Preadditive.neg_comp, Category.id_comp] at hnat
    have hneg : -ιs = ιs ≫ (-𝟙 _) := by rw [Preadditive.comp_neg, Category.comp_id]
    rw [hneg] at hnat
    exact (cancel_epi ιs).1 hnat.symm
  have hmap := oS.mapFundamentalClass_eq_degree_smul oS finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (sphereReflection s₀)
  rw [HomologicalOrientation.mapFundamentalClass_def, hord] at hmap
  change -(oS.fundamentalClass finrank_euclideanSpace_fin) = _ at hmap
  rw [← neg_one_zsmul] at hmap
  exact ((oS.fundamentalClassEquiv finrank_euclideanSpace_fin).injective (by
    change (oS.fundamentalClassEquiv finrank_euclideanSpace_fin) (-1) =
      (oS.fundamentalClassEquiv finrank_euclideanSpace_fin)
        (oS.degree oS finrank_euclideanSpace_fin (sphereReflection s₀))
    rw [HomologicalOrientation.fundamentalClassEquiv_apply,
      HomologicalOrientation.fundamentalClassEquiv_apply]
    exact hmap)).symm

end SphereReflection

section ManifoldSurgery

private def sphereChartOrigin {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) : Fin (m + 1) → ℝ :=
  match (onePointHomeomorphSphere (m + 1) (-s₀)).symm s₀ with
  | ∞ => 0
  | OnePoint.some v => v

private lemma sphereChartOrigin_spec {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    onePointHomeomorphSphere (m + 1) (-s₀) (sphereChartOrigin s₀) = s₀ := by
  dsimp only [sphereChartOrigin]; set φ := onePointHomeomorphSphere (m + 1) (-s₀)
  cases h : φ.symm s₀ with
  | infty =>
    exfalso; apply ne_neg_of_mem_unit_sphere ℝ s₀
    have := congrArg φ h; rwa [φ.apply_symm_apply, onePointHomeomorphSphere_infty] at this
  | coe v => simpa [h] using φ.apply_symm_apply s₀

private def sphereLocalChart {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    (Fin (m + 1) → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
  (onePointHomeomorphSphere (m + 1) (-s₀)) ∘
    ((↑) : (Fin (m + 1) → ℝ) → OnePoint (Fin (m + 1) → ℝ)) ∘
    (Homeomorph.addRight (sphereChartOrigin s₀))

private lemma isOpenEmbedding_sphereLocalChart {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    IsOpenEmbedding (sphereLocalChart s₀) :=
  (onePointHomeomorphSphere (m + 1) (-s₀)).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addRight _).isOpenEmbedding)

private lemma sphereLocalChart_zero {m : ℕ}
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    sphereLocalChart s₀ 0 = s₀ := by
  change onePointHomeomorphSphere (m + 1) (-s₀)
    ((0 + sphereChartOrigin s₀ : Fin (m + 1) → ℝ)) = s₀
  rw [zero_add, sphereChartOrigin_spec]

section BasepointAdjust

variable {N : Type} [TopologicalSpace N] [PathConnectedSpace N] {m : ℕ}

private def basepointAdjustLocal (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (y₀ : N) :
    C(Fin (m + 1) → ℝ, N) :=
  let γ : Path (ν s₀) y₀ := (PathConnectedSpace.joined (ν s₀) y₀).somePath
  ⟨fun v ↦ if ‖v‖ ≤ 1 / 2 then γ (clampOneSubTwoNorm (m + 1) v)
      else ν (sphereLocalChart s₀ (radialAnnulusExpand v)),
    continuous_ite_norm_half continuous_id
      (γ.continuous.comp (clampOneSubTwoNorm (m + 1)).continuous)
      (ν.continuous.comp ((isOpenEmbedding_sphereLocalChart s₀).continuous.comp
        continuous_radialAnnulusExpand))
      fun v (hv : ‖v‖ = 1 / 2) ↦ by
        have hτ0 : clampOneSubTwoNorm (m + 1) v = 0 := Subtype.ext (by
          change (clampOneSubTwoNorm (m + 1) v : ℝ) = 0
          rw [clampOneSubTwoNorm_of_le_half hv.le, hv]; norm_num)
        rw [hτ0, γ.source, radialAnnulusExpand_of_le_half hv.le, sphereLocalChart_zero]⟩

private lemma basepointAdjustLocal_agree (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (y₀ : N)
    (v : Fin (m + 1) → ℝ) (hv : 1 ≤ ‖v‖) :
    basepointAdjustLocal s₀ ν y₀ v = ν (sphereLocalChart s₀ v) := by
  change (if ‖v‖ ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right (by linarith), radialAnnulusExpand_of_one_le hv]

/-- **Basepoint-adjusted map on `S^{m + 1}`**: deform `ν` along a path from `ν s₀` to `y₀`
inside a small disk around `s₀`, obtaining `ν' : C(S^{m + 1}, N)` homotopic to `ν` with
`ν' s₀ = y₀`. -/
def basepointAdjustSphereMap (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (y₀ : N) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N) :=
  patchOnChart (isOpenEmbedding_sphereLocalChart s₀)
    (basepointAdjustLocal s₀ ν y₀) ν (basepointAdjustLocal_agree s₀ ν y₀)

/-- `basepointAdjustSphereMap s₀ ν y₀` sends `s₀` to `y₀`. -/
@[simp]
theorem basepointAdjustSphereMap_apply_base (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (y₀ : N) :
    basepointAdjustSphereMap s₀ ν y₀ s₀ = y₀ := by
  have happ := patchOnChart_apply_emb (isOpenEmbedding_sphereLocalChart s₀)
    (basepointAdjustLocal s₀ ν y₀) ν (basepointAdjustLocal_agree s₀ ν y₀) 0
  rw [sphereLocalChart_zero] at happ; rw [basepointAdjustSphereMap, happ]
  have hτ1 : clampOneSubTwoNorm (m + 1) 0 = 1 := Subtype.ext (by
    change (clampOneSubTwoNorm (m + 1) 0 : ℝ) = 1
    rw [clampOneSubTwoNorm_of_le_half (by simp)]; norm_num)
  change (if ‖(0 : Fin (m + 1) → ℝ)‖ ≤ 1 / 2 then _ else _) = y₀
  rw [ite_eq_left (by simp), hτ1]; exact (PathConnectedSpace.joined (ν s₀) y₀).somePath.target

/-- `basepointAdjustSphereMap s₀ ν y₀` is homotopic to `ν`. -/
theorem homotopic_basepointAdjustSphereMap (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (y₀ : N) :
    (basepointAdjustSphereMap s₀ ν y₀).Homotopic ν := by
  set γ : Path (ν s₀) y₀ := (PathConnectedSpace.joined (ν s₀) y₀).somePath
  let e_s := sphereLocalChart s₀; have he_s := isOpenEmbedding_sphereLocalChart s₀
  let g_mid : C(Fin (m + 1) → ℝ, N) :=
    (ν.comp ⟨e_s, he_s.continuous⟩).comp radialAnnulusExpandMap
  let H₁ : (basepointAdjustLocal s₀ ν y₀).HomotopyRel g_mid {v | 1 ≤ ‖v‖} :=
    { toFun := fun p ↦ if ‖p.2‖ ≤ 1 / 2 then γ (scaledClampMap (m + 1) p)
        else ν (e_s (radialAnnulusExpand p.2))
      continuous_toFun := continuous_ite_norm_half continuous_snd
        (γ.continuous.comp (scaledClampMap (m + 1)).continuous)
        (ν.continuous.comp (he_s.continuous.comp
          (continuous_radialAnnulusExpand.comp continuous_snd)))
        fun p (hv : ‖p.2‖ = 1 / 2) ↦ by
          rw [scaledClampMap_of_norm_eq_half p.1 hv, γ.source,
            radialAnnulusExpand_of_le_half hv.le]
          exact congrArg ν (sphereLocalChart_zero s₀).symm
      map_zero_left := fun v ↦ by
        change (if ‖v‖ ≤ 1 / 2 then γ (scaledClampMap (m + 1) (0, v)) else _) =
          if ‖v‖ ≤ 1 / 2 then γ (clampOneSubTwoNorm (m + 1) v) else _
        by_cases hle : ‖v‖ ≤ 1 / 2
        · rw [ite_eq_left hle, ite_eq_left hle, scaledClampMap_zero_left]
        · rw [ite_eq_right hle, ite_eq_right hle]
      map_one_left := fun v ↦ by
        change (if ‖v‖ ≤ 1 / 2 then γ (scaledClampMap (m + 1) (1, v)) else _) =
          ν (e_s (radialAnnulusExpand v))
        by_cases hle : ‖v‖ ≤ 1 / 2
        · rw [ite_eq_left hle, scaledClampMap_one_left, γ.source,
            radialAnnulusExpand_of_le_half hle]
          exact congrArg ν (sphereLocalChart_zero s₀).symm
        · rw [ite_eq_right hle]
      prop' := fun t v hv ↦ by
        have hv1 : (1 : ℝ) ≤ ‖v‖ := hv
        have hnle : ¬ ‖v‖ ≤ 1 / 2 := by linarith
        change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
        rw [ite_eq_right hnle, ite_eq_right hnle] }
  have hmid_ag : ∀ v : Fin (m + 1) → ℝ, 1 ≤ ‖v‖ → g_mid v = ν (e_s v) := fun v hv ↦
    congrArg (fun u ↦ ν (e_s u)) (radialAnnulusExpand_of_one_le hv)
  have hstep1 :
      (basepointAdjustSphereMap s₀ ν y₀).Homotopic (patchOnChart he_s g_mid ν hmid_ag) := by
    rw [basepointAdjustSphereMap]
    exact ⟨patchOnChartHomotopy he_s H₁ ν (basepointAdjustLocal_agree s₀ ν y₀) hmid_ag⟩
  have hstep2 : (patchOnChart he_s g_mid ν hmid_ag).Homotopic
      (patchOnChart he_s (ν.comp ⟨e_s, he_s.continuous⟩) ν (fun _ _ ↦ rfl)) :=
    ⟨(patchOnChartHomotopy he_s
      (radialAnnulusExpandHomotopy.compContinuousMap (ν.comp ⟨e_s, he_s.continuous⟩))
      ν (fun _ _ ↦ rfl) hmid_ag).symm⟩
  rw [patchOnChart_comp_eq he_s ν] at hstep2; exact hstep1.trans hstep2

end BasepointAdjust

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [PathConnectedSpace N] {m : ℕ}

/-- Wedge-sum fold `M ∨ S^{m + 1} → N` gluing `f` on `M` with
`basepointAdjustSphereMap s₀ ν (f (e 0))` on `S^{m + 1}` along `(e 0, s₀)`. -/
def surgeryFold (e : (Fin (m + 1) → ℝ) → M)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) :
    C(WedgeSum (pinchBase (e := e) s₀), N) :=
  WedgeSum.lift
    (fun b : Bool ↦ match b with
      | false => f
      | true => basepointAdjustSphereMap s₀ ν (f (e 0)))
    (f (e 0))
    (fun b ↦ match b with
      | false => rfl
      | true => basepointAdjustSphereMap_apply_base s₀ ν (f (e 0)))

theorem surgeryFold_incl_false (e : (Fin (m + 1) → ℝ) → M)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (x : M) :
    surgeryFold e s₀ f ν (WedgeSum.incl (pinchBase (e := e) s₀) false x) = f x := by
  rw [surgeryFold, WedgeSum.lift_incl]

theorem surgeryFold_incl_true (e : (Fin (m + 1) → ℝ) → M)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N))
    (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    surgeryFold e s₀ f ν (WedgeSum.incl (pinchBase (e := e) s₀) true z) =
      basepointAdjustSphereMap s₀ ν (f (e 0)) z := by
  rw [surgeryFold, WedgeSum.lift_incl]

variable [T2Space M]

/-- **Manifold disk-pinch surgery map `f_ν : M → N`**. -/
@[expose] def manifoldSurgeryMap {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) : C(M, N) :=
  (surgeryFold e s₀ f ν).comp (manifoldPinchMap he s₀)

/-- Definitional formula for `manifoldSurgeryMap` via `surgeryFold` and `manifoldPinchMap`. -/
theorem manifoldSurgeryMap_def {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) :
    manifoldSurgeryMap he s₀ f ν = (surgeryFold e s₀ f ν).comp (manifoldPinchMap he s₀) := rfl

private lemma continuous_stage1Cap {Z : Type} [TopologicalSpace Z] {m : ℕ}
    {s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1}
    {ν' : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, Z)}
    {z₀ : Z} (H : ν'.Homotopy (.const _ z₀)) {g_outer : C(Fin (m + 1) → ℝ, Z)}
    (hg_base : ∀ v, ‖v‖ = 1 / 2 → H (0, s₀) = g_outer v) :
    Continuous fun p : unitInterval × (Fin (m + 1) → ℝ) ↦
      if ‖p.2‖ ≤ 1 / 2 then
        if 2 * ‖p.2‖ < 1 - (p.1 : ℝ) then
          H (p.1, unitBallCollapseToSphere s₀ (((2 : ℝ) / (1 - (p.1 : ℝ))) • p.2))
        else H (clampOneSubTwoNorm (m + 1) p.2, s₀)
      else g_outer p.2 := by
  let τ_cap := clampOneSubTwoNorm (m + 1)
  let g_cap : C(Fin (m + 1) → ℝ, Z) :=
    ⟨fun v ↦ if ‖v‖ ≤ 1 / 2 then H (τ_cap v, s₀) else g_outer v,
      continuous_ite_norm_half continuous_id
        (H.continuous.comp (τ_cap.continuous.prodMk continuous_const)) g_outer.continuous
        fun v (hv : ‖v‖ = 1 / 2) ↦ by
          have hτ0 : τ_cap v = 0 := Subtype.ext (by
            change (clampOneSubTwoNorm (m + 1) v : ℝ) = 0
            rw [clampOneSubTwoNorm_of_le_half hv.le, hv]; norm_num)
          rw [hτ0]; exact hg_base v hv⟩
  let stage1Fn : unitInterval × (Fin (m + 1) → ℝ) → Z := fun p ↦
    if ‖p.2‖ ≤ 1 / 2 then
      if 2 * ‖p.2‖ < 1 - (p.1 : ℝ) then
        H (p.1, unitBallCollapseToSphere s₀ (((2 : ℝ) / (1 - (p.1 : ℝ))) • p.2))
      else H (τ_cap p.2, s₀)
    else g_outer p.2
  have hEq_gt {t₀ : unitInterval} {v₀ : Fin (m + 1) → ℝ}
      (hgt : 1 - (t₀ : ℝ) < 2 * ‖v₀‖) : ContinuousAt stage1Fn (t₀, v₀) := by
    have hopen : IsOpen {p : unitInterval × (Fin (m + 1) → ℝ) |
        1 - (p.1 : ℝ) < 2 * ‖p.2‖} :=
      isOpen_lt (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_const.mul (continuous_norm.comp continuous_snd))
    refine (g_cap.continuous.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hgt] with p hp
    change (if ‖p.2‖ ≤ 1 / 2 then H (τ_cap p.2, s₀) else g_outer p.2) = stage1Fn p
    by_cases hlep : ‖p.2‖ ≤ 1 / 2
    · dsimp only [stage1Fn]; rw [ite_eq_left hlep, ite_eq_left hlep, ite_eq_right hp.not_gt]
    · dsimp only [stage1Fn]; rw [ite_eq_right hlep, ite_eq_right hlep]
  change Continuous stage1Fn; rw [continuous_iff_continuousAt]; rintro ⟨t₀, v₀⟩
  rcases lt_or_ge (1 / 2 : ℝ) ‖v₀‖ with hgt | hle
  · refine (g_outer.continuous.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hgt]
      with p hp
    have hp' : 1 / 2 < ‖p.2‖ := hp
    dsimp only [stage1Fn]; exact (ite_eq_right (not_le.2 hp')).symm
  · by_cases ht1 : (t₀ : ℝ) = 1
    · by_cases hv0 : ‖v₀‖ = 0
      · have hτ1 : τ_cap v₀ = 1 := Subtype.ext (by
          change (clampOneSubTwoNorm (m + 1) v₀ : ℝ) = 1
          rw [clampOneSubTwoNorm_of_le_half hle, hv0]; norm_num)
        have hval0 : stage1Fn (t₀, v₀) = z₀ := by
          dsimp only [stage1Fn]
          rw [ite_eq_left hle, ite_eq_right (by rw [ht1, hv0]; norm_num), hτ1]
          exact H.map_one_left s₀
        rw [ContinuousAt, hval0, _root_.tendsto_nhds]; intro W hWo hzW
        have hslice : ({1} : Set unitInterval) ×ˢ
            (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) ⊆ H ⁻¹' W := by
          rintro ⟨t, x⟩ ⟨ht, _⟩; rw [mem_singleton_iff] at ht; subst ht
          have h1x : H (1, x) = z₀ := H.map_one_left x
          rwa [mem_preimage, h1x]
        obtain ⟨U_t, S_u, hUto, _, h1Ut, huSu, hprod⟩ := generalized_tube_lemma
          isCompact_singleton isCompact_univ (hWo.preimage H.continuous) hslice
        have hU_nhds : U_t ∈ 𝓝 (1 : unitInterval) := hUto.mem_nhds (h1Ut rfl)
        have ht0_eq : t₀ = 1 := Subtype.ext ht1
        have hP_nhds : U_t ×ˢ {v : Fin (m + 1) → ℝ | ‖v‖ < 1 / 2 ∧ τ_cap v ∈ U_t} ∈
            𝓝 (t₀, v₀) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod (by rwa [ht0_eq])
            (Filter.inter_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds
              (show ‖v₀‖ < 1 / 2 by rw [hv0]; norm_num))
              (τ_cap.continuous.continuousAt.preimage_mem_nhds (by rwa [hτ1])))
        filter_upwards [hP_nhds] with p ⟨hp1, hp2⟩
        change stage1Fn p ∈ W; dsimp only [stage1Fn]; rw [ite_eq_left hp2.1.le]
        by_cases hlt : 2 * ‖p.2‖ < 1 - (p.1 : ℝ)
        · rw [ite_eq_left hlt]; exact hprod ⟨hp1, huSu (mem_univ _)⟩
        · rw [ite_eq_right hlt]; exact hprod ⟨hp2.2, huSu (mem_univ _)⟩
      · exact hEq_gt (by have := lt_of_le_of_ne (norm_nonneg v₀) (Ne.symm hv0); linarith)
    · have htlt : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 ht1
      let innerFn : unitInterval × (Fin (m + 1) → ℝ) → Z := fun p ↦
        H (p.1, unitBallCollapseToSphere s₀ (((2 : ℝ) / (1 - (p.1 : ℝ))) • p.2))
      have hinner_at : ContinuousAt innerFn (t₀, v₀) :=
        H.continuous.continuousAt.comp <| continuousAt_fst.prodMk <|
          (unitBallCollapseToSphere s₀).continuous.continuousAt.comp <|
            (continuousAt_const.div (continuousAt_const.sub
              (continuous_subtype_val.continuousAt.comp continuousAt_fst))
              (sub_ne_zero.2 htlt.ne')).smul continuousAt_snd
      rcases lt_trichotomy (2 * ‖v₀‖) (1 - (t₀ : ℝ)) with hlt | heq | hgt
      · have hopen :
            IsOpen {p : unitInterval × (Fin (m + 1) → ℝ) | 2 * ‖p.2‖ < 1 - (p.1 : ℝ)} :=
          isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_snd))
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        refine hinner_at.congr ?_
        filter_upwards [hopen.mem_nhds hlt] with p hp
        have hp' : 2 * ‖p.2‖ < 1 - (p.1 : ℝ) := hp
        have hlep : ‖p.2‖ ≤ 1 / 2 := by linarith [p.1.2.1]
        dsimp only [stage1Fn]; rw [ite_eq_left hlep, ite_eq_left hp']
      · have hτ_eq : τ_cap v₀ = t₀ := Subtype.ext (by
          change (clampOneSubTwoNorm (m + 1) v₀ : ℝ) = t₀
          rw [clampOneSubTwoNorm_of_le_half hle]; linarith)
        have hge1 : 1 ≤ ‖((2 : ℝ) / (1 - (t₀ : ℝ))) • v₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
          exact ((div_eq_one_iff_eq (by linarith)).2 heq).ge
        have hinner0 : innerFn (t₀, v₀) = H (t₀, s₀) := by
          dsimp only [innerFn]; rw [unitBallCollapseToSphere_of_one_le_norm s₀ hge1]
        have hgcap0 : g_cap v₀ = H (t₀, s₀) := by
          change (if ‖v₀‖ ≤ 1 / 2 then H (τ_cap v₀, s₀) else _) = H (t₀, s₀)
          rw [ite_eq_left hle, hτ_eq]
        have hval0 : stage1Fn (t₀, v₀) = H (t₀, s₀) := by
          dsimp only [stage1Fn]; rw [ite_eq_left hle, ite_eq_right heq.not_lt, hτ_eq]
        rw [ContinuousAt, hval0, _root_.tendsto_nhds]; intro W hWo hW
        have hW_nhds : W ∈ 𝓝 (H (t₀, s₀)) := hWo.mem_nhds hW
        filter_upwards [Filter.inter_mem (hinner_at.preimage_mem_nhds (by rwa [hinner0]))
          ((g_cap.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
            (show W ∈ 𝓝 (g_cap v₀) by rwa [hgcap0]))] with p ⟨hp1, hp2⟩
        change stage1Fn p ∈ W
        by_cases hlep : ‖p.2‖ ≤ 1 / 2
        · by_cases hltp : 2 * ‖p.2‖ < 1 - (p.1 : ℝ)
          · dsimp only [stage1Fn]; rw [ite_eq_left hlep, ite_eq_left hltp]; exact hp1
          · dsimp only [stage1Fn]; rw [ite_eq_left hlep, ite_eq_right hltp]
            change (if ‖p.2‖ ≤ 1 / 2 then H (τ_cap p.2, s₀) else g_outer p.2) ∈ W at hp2
            rwa [ite_eq_left hlep] at hp2
        · dsimp only [stage1Fn]; rw [ite_eq_right hlep]
          change (if ‖p.2‖ ≤ 1 / 2 then H (τ_cap p.2, s₀) else g_outer p.2) ∈ W at hp2
          rwa [ite_eq_right hlep] at hp2
      · exact hEq_gt hgt

/-- **Stabilization homotopy invariance of disk-pinch surgery**: if `ψ ∘ ν` is nullhomotopic
into a space `Z`, then `ψ ∘ manifoldSurgeryMap he s₀ f ν` is homotopic to `ψ ∘ f`. -/
theorem homotopic_comp_manifoldSurgeryMap_of_nullhomotopic {Z : Type} [TopologicalSpace Z]
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N))
    (ψ : C(N, Z)) {z₀ : Z} (hnull : (ψ.comp ν).Homotopic (ContinuousMap.const _ z₀)) :
    (ψ.comp (manifoldSurgeryMap he s₀ f ν)).Homotopic (ψ.comp f) := by
  let ν' := basepointAdjustSphereMap s₀ ν (f (e 0))
  obtain ⟨H⟩ := ((ContinuousMap.Homotopic.refl ψ).comp
    (homotopic_basepointAdjustSphereMap s₀ ν (f (e 0)))).trans hnull
  have hbase : H (0, s₀) = ψ (f (e 0)) := (H.map_zero_left s₀).trans
    (congrArg ψ (basepointAdjustSphereMap_apply_base s₀ ν (f (e 0))))
  let g_flat : C(Fin (m + 1) → ℝ, Z) :=
    ((ψ.comp f).comp ⟨e, he.continuous⟩).comp radialAnnulusExpandMap
  let f₀ : C(Fin (m + 1) → ℝ, Z) :=
    ⟨fun v ↦ if ‖v‖ ≤ 1 / 2 then ψ (ν' (halfBallCollapseToSphere s₀ v))
      else g_flat v, by
      have hcomp : (fun v ↦ ψ (surgeryFold e s₀ f ν (manifoldPinchMap he s₀ (e v)))) =
          fun v ↦ if ‖v‖ ≤ 1 / 2 then
            ψ (ν' (halfBallCollapseToSphere s₀ v)) else g_flat v :=
        funext fun v ↦ by
          by_cases hle : ‖v‖ ≤ 1 / 2
          · rw [manifoldPinchMap_apply_emb_of_le_half he s₀ hle, surgeryFold,
              WedgeSum.lift_incl, ite_eq_left hle]
          · rw [manifoldPinchMap_apply_emb_of_half_le he s₀ (le_of_not_ge hle),
              surgeryFold, WedgeSum.lift_incl, ite_eq_right hle]; rfl
      rw [← hcomp]
      exact (ψ.continuous.comp ((surgeryFold e s₀ f ν).continuous.comp
        ((manifoldPinchMap he s₀).continuous.comp he.continuous)))⟩
  let τ_cap := clampOneSubTwoNorm (m + 1)
  have hg_base (v : Fin (m + 1) → ℝ) (hv : ‖v‖ = 1 / 2) : H (0, s₀) = g_flat v := by
    change H (0, s₀) = ψ (f (e (radialAnnulusExpand v)))
    rw [hbase, radialAnnulusExpand_of_le_half hv.le]
  let g_cap : C(Fin (m + 1) → ℝ, Z) :=
    ⟨fun v ↦ if ‖v‖ ≤ 1 / 2 then H (τ_cap v, s₀) else g_flat v,
      continuous_ite_norm_half continuous_id
        (H.continuous.comp (τ_cap.continuous.prodMk continuous_const)) g_flat.continuous
        fun v (hv : ‖v‖ = 1 / 2) ↦ by
          have hτ0 : τ_cap v = 0 := Subtype.ext (by
            change (τ_cap v : ℝ) = 0; rw [clampOneSubTwoNorm_of_le_half hv.le, hv]; norm_num)
          rw [hτ0]; exact hg_base v hv⟩
  let stage1Fn : unitInterval × (Fin (m + 1) → ℝ) → Z := fun p ↦
    if ‖p.2‖ ≤ 1 / 2 then
      if 2 * ‖p.2‖ < 1 - (p.1 : ℝ) then
        H (p.1, unitBallCollapseToSphere s₀ (((2 : ℝ) / (1 - (p.1 : ℝ))) • p.2))
      else H (τ_cap p.2, s₀)
    else g_flat p.2
  let H_stage1 : f₀.HomotopyRel g_cap {v | 1 ≤ ‖v‖} :=
    { toFun := stage1Fn
      continuous_toFun := continuous_stage1Cap H hg_base
      map_zero_left := fun v ↦ by
        by_cases hle : ‖v‖ ≤ 1 / 2
        · by_cases hlt : 2 * ‖v‖ < 1
          · have hlt' : 2 * ‖v‖ < 1 - ((0 : unitInterval) : ℝ) := by simpa using hlt
            change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
            rw [ite_eq_left hle, ite_eq_left hlt', ite_eq_left hle,
              show ((2 : ℝ) / (1 - ((0 : unitInterval) : ℝ))) • v =
                (2 : ℝ) • v by norm_num]
            exact H.map_zero_left (halfBallCollapseToSphere s₀ v)
          · have hhalf : ‖v‖ = 1 / 2 := by linarith
            have hτ0 : τ_cap v = 0 := Subtype.ext (by
              change (τ_cap v : ℝ) = 0; rw [clampOneSubTwoNorm_of_le_half hle, hhalf]; norm_num)
            have hlt' : ¬ 2 * ‖v‖ < 1 - ((0 : unitInterval) : ℝ) := by simpa using hlt
            change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
            rw [ite_eq_left hle, ite_eq_right hlt', ite_eq_left hle, hτ0, hbase,
              halfBallCollapseToSphere_of_half_le_norm s₀ hhalf.ge]
            exact congrArg ψ (basepointAdjustSphereMap_apply_base s₀ ν (f (e 0))).symm
        · change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
          rw [ite_eq_right hle, ite_eq_right hle]
      map_one_left := fun v ↦ by
        by_cases hle : ‖v‖ ≤ 1 / 2
        · have hnlt : ¬ 2 * ‖v‖ < 1 - ((1 : unitInterval) : ℝ) := by
            simp only [Set.Icc.coe_one, sub_self, not_lt]; positivity
          change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
          rw [ite_eq_left hle, ite_eq_right hnlt, ite_eq_left hle]
        · change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
          rw [ite_eq_right hle, ite_eq_right hle]
      prop' := fun t v hv ↦ by
        have hv1 : (1 : ℝ) ≤ ‖v‖ := hv
        have hnle : ¬ ‖v‖ ≤ 1 / 2 := by linarith
        change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
        rw [ite_eq_right hnle, ite_eq_right hnle] }
  let H_stage2 : g_cap.HomotopyRel g_flat {v | 1 ≤ ‖v‖} :=
    { toFun := fun p ↦
        if ‖p.2‖ ≤ 1 / 2 then H (scaledClampMap (m + 1) p, s₀) else g_flat p.2
      continuous_toFun := continuous_ite_norm_half continuous_snd
        (H.continuous.comp ((scaledClampMap (m + 1)).continuous.prodMk continuous_const))
        (g_flat.continuous.comp continuous_snd)
        fun p (hv : ‖p.2‖ = 1 / 2) ↦ by
          rw [scaledClampMap_of_norm_eq_half p.1 hv]; exact hg_base p.2 hv
      map_zero_left := fun v ↦ by
        change (if ‖v‖ ≤ 1 / 2 then H (scaledClampMap (m + 1) (0, v), s₀) else _) =
          if ‖v‖ ≤ 1 / 2 then H (τ_cap v, s₀) else _
        by_cases hle : ‖v‖ ≤ 1 / 2
        · rw [ite_eq_left hle, ite_eq_left hle, scaledClampMap_zero_left]
        · rw [ite_eq_right hle, ite_eq_right hle]
      map_one_left := fun v ↦ by
        change (if ‖v‖ ≤ 1 / 2 then H (scaledClampMap (m + 1) (1, v), s₀) else _) = g_flat v
        by_cases hle : ‖v‖ ≤ 1 / 2
        · rw [ite_eq_left hle, scaledClampMap_one_left, hbase]
          exact congrArg (fun u ↦ ψ (f (e u))) (radialAnnulusExpand_of_le_half hle).symm
        · rw [ite_eq_right hle]
      prop' := fun t v hv ↦ by
        have hv1 : (1 : ℝ) ≤ ‖v‖ := hv
        have hnle : ¬ ‖v‖ ≤ 1 / 2 := by linarith
        change (if ‖v‖ ≤ 1 / 2 then _ else _) = if ‖v‖ ≤ 1 / 2 then _ else _
        rw [ite_eq_right hnle, ite_eq_right hnle] }
  have hagree_flat (v : Fin (m + 1) → ℝ) (hv : 1 ≤ ‖v‖) : g_flat v = (ψ.comp f) (e v) :=
    congrArg (fun u ↦ ψ (f (e u))) (radialAnnulusExpand_of_one_le hv)
  have hagree_f0 (v : Fin (m + 1) → ℝ) (hv : 1 ≤ ‖v‖) : f₀ v = (ψ.comp f) (e v) := by
    change (if ‖v‖ ≤ 1 / 2 then _ else g_flat v) = _; rw [ite_eq_right (by linarith)]
    exact hagree_flat v hv
  have hagree_cap (v : Fin (m + 1) → ℝ) (hv : 1 ≤ ‖v‖) : g_cap v = (ψ.comp f) (e v) := by
    change (if ‖v‖ ≤ 1 / 2 then _ else g_flat v) = _; rw [ite_eq_right (by linarith)]
    exact hagree_flat v hv
  have hpf0 :
      ψ.comp (manifoldSurgeryMap he s₀ f ν) = patchOnChart he f₀ (ψ.comp f) hagree_f0 := by
    ext x; by_cases hx : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx; rw [patchOnChart_apply_emb, ContinuousMap.comp_apply,
        manifoldSurgeryMap, ContinuousMap.comp_apply]
      change ψ (surgeryFold e s₀ f ν (manifoldPinchMap he s₀ (e v))) =
        if ‖v‖ ≤ 1 / 2 then ψ (ν' (halfBallCollapseToSphere s₀ v)) else g_flat v
      by_cases hle : ‖v‖ ≤ 1 / 2
      · rw [manifoldPinchMap_apply_emb_of_le_half he s₀ hle, surgeryFold, WedgeSum.lift_incl,
          ite_eq_left hle]
      · rw [manifoldPinchMap_apply_emb_of_half_le he s₀ (le_of_not_ge hle),
          surgeryFold, WedgeSum.lift_incl, ite_eq_right hle]; rfl
    · rw [patchOnChart_apply_of_notMem_range _ _ _ _ hx, ContinuousMap.comp_apply,
        manifoldSurgeryMap, ContinuousMap.comp_apply,
        manifoldPinchMap_of_notMem_ball he s₀ fun ⟨v, _, hv⟩ ↦ hx ⟨v, hv⟩,
        surgeryFold, WedgeSum.lift_incl]; rfl
  let p₀ : C(M, M) :=
    (WedgeSum.proj (pinchBase (e := e) s₀) false).comp (manifoldPinchMap he s₀)
  have hpflat : patchOnChart he g_flat (ψ.comp f) hagree_flat = (ψ.comp f).comp p₀ := by
    ext x; by_cases hx : x ∈ range e
    · obtain ⟨v, rfl⟩ := hx; rw [patchOnChart_apply_emb]
      change ψ (f (e (radialAnnulusExpand v))) =
        ψ (f ((WedgeSum.proj (pinchBase (e := e) s₀) false) (manifoldPinchMap he s₀ (e v))))
      by_cases hle : ‖v‖ ≤ 1 / 2
      · rw [manifoldPinchMap_apply_emb_of_le_half he s₀ hle,
          WedgeSum.proj_incl_of_ne (by decide : false ≠ true).symm,
          radialAnnulusExpand_of_le_half hle]; rfl
      · rw [manifoldPinchMap_apply_emb_of_half_le he s₀ (le_of_not_ge hle),
          WedgeSum.proj_incl_self]
    · rw [patchOnChart_apply_of_notMem_range _ _ _ _ hx]
      change ψ (f x) =
        ψ (f ((WedgeSum.proj (pinchBase (e := e) s₀) false) (manifoldPinchMap he s₀ x)))
      rw [manifoldPinchMap_of_notMem_ball he s₀ fun ⟨v, _, hv⟩ ↦ hx ⟨v, hv⟩,
        WedgeSum.proj_incl_self]
  have h1 : (patchOnChart he f₀ (ψ.comp f) hagree_f0).Homotopic
      (patchOnChart he g_cap (ψ.comp f) hagree_cap) :=
    ⟨patchOnChartHomotopy he H_stage1 (ψ.comp f) hagree_f0 hagree_cap⟩
  have h2 : (patchOnChart he g_cap (ψ.comp f) hagree_cap).Homotopic
      (patchOnChart he g_flat (ψ.comp f) hagree_flat) :=
    ⟨patchOnChartHomotopy he H_stage2 (ψ.comp f) hagree_cap hagree_flat⟩
  have h3 : ((ψ.comp f).comp p₀).Homotopic (ψ.comp f) := by
    simpa [ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl (ψ.comp f)).comp (homotopic_proj_zero_manifoldPinchMap he s₀)
  rw [hpf0]; exact h1.trans (h2.trans (hpflat ▸ h3))

/-- **Cohomology-evaluation additivity under disk-pinch surgery (`lem:change_of_euler`)**:
`⟨f_ν^* c, [M]⟩ = ⟨f^* c, [M]⟩ + deg(c_e) • ⟨ν^* c, [S^{m+1}]⟩`. -/
theorem evalFundamentalClass_manifoldSurgeryMap
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M]
    (oM : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (f : C(M, N))
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (A : ModuleCat.{0} ℤ)
    (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A (m + 1)) :
    oM.evalFundamentalClass hE A (manifoldSurgeryMap he s₀ f ν) c =
      oM.evalFundamentalClass hE A f c + oM.degree oS hE (chartCollapseToSphere he s₀) •
        oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    connectedSpace_euclideanSphere (by omega)
  let fold := surgeryFold e s₀ f ν
  have hfold0 : fold.comp (WedgeSum.incl (pinchBase (e := e) s₀) false) = f :=
    ContinuousMap.ext fun x ↦ WedgeSum.lift_incl _ _ _ false x
  have hfold1 : fold.comp (WedgeSum.incl (pinchBase (e := e) s₀) true) =
      basepointAdjustSphereMap s₀ ν (f (e 0)) :=
    ContinuousMap.ext fun x ↦ WedgeSum.lift_incl _ _ _ true x
  let α := TopCat.singularCohomologyMap (TopCat.ofHom fold) (m + 1) c
  rw [manifoldSurgeryMap, oM.evalFundamentalClass_comp hE A fold (manifoldPinchMap he s₀) c]
  change oM.evalFundamentalClass hE A (manifoldPinchMap he s₀) α = _
  rw [singularCohomology_wedgeSum_eq_sum_proj_incl he s₀ A α, map_add]; congr 1
  · rw [← oM.evalFundamentalClass_comp hE A (WedgeSum.proj (pinchBase (e := e) s₀) false)
        (manifoldPinchMap he s₀),
      oM.evalFundamentalClass_eq_of_homotopic hE A (homotopic_proj_zero_manifoldPinchMap he s₀),
      HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
      ← oM.evalFundamentalClass_comp hE A fold (WedgeSum.incl (pinchBase (e := e) s₀) false) c,
      hfold0]
  · rw [← oM.evalFundamentalClass_comp hE A (WedgeSum.proj (pinchBase (e := e) s₀) true)
        (manifoldPinchMap he s₀),
      oM.evalFundamentalClass_eq_of_homotopic hE A (homotopic_proj_one_manifoldPinchMap he s₀),
      ← oM.evalFundamentalClass_comp hE A (WedgeSum.incl (pinchBase (e := e) s₀) true)
        (chartCollapseToSphere he s₀) α,
      oM.evalFundamentalClass_comp_eq_degree_smul hE A oS finrank_euclideanSpace_fin
        (WedgeSum.incl (pinchBase (e := e) s₀) true) (chartCollapseToSphere he s₀) α,
      ← oS.evalFundamentalClass_comp finrank_euclideanSpace_fin A fold
        (WedgeSum.incl (pinchBase (e := e) s₀) true) c, hfold1,
      oS.evalFundamentalClass_eq_of_homotopic finrank_euclideanSpace_fin A
        (homotopic_basepointAdjustSphereMap s₀ ν (f (e 0)))]

/-- **Signed cohomology-evaluation shift**:
`⟨f_ν^* c, [M]⟩ = ⟨f^* c, [M]⟩ ± ⟨ν^* c, [S^{m + 1}]⟩`. -/
theorem evalFundamentalClass_manifoldSurgeryMap_add_or_sub
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M]
    (oM : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (f : C(M, N))
    (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) (A : ModuleCat.{0} ℤ)
    (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A (m + 1)) :
    oM.evalFundamentalClass hE A (manifoldSurgeryMap he s₀ f ν) c =
        oM.evalFundamentalClass hE A f c +
          oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c ∨
      oM.evalFundamentalClass hE A (manifoldSurgeryMap he s₀ f ν) c =
        oM.evalFundamentalClass hE A f c -
          oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c := by
  rw [evalFundamentalClass_manifoldSurgeryMap oM hE oS he s₀ f ν A c]
  rcases degree_chartCollapseToSphere oM hE oS he s₀ with hdeg | hdeg
  · left; rw [hdeg, one_zsmul]
  · right; rw [hdeg, neg_one_zsmul, sub_eq_add_neg]

/-- **Simultaneous `+` and `-` surgery maps (`lem:change_of_euler`, both signs)**: using `ν`
and `ν ∘ sphereReflection s₀`, there exist `f₊, f₋ : C(M, N)` preserving stabilized
homotopies and shifting evaluation by `+⟨ν^* c, [S^{m+1}]⟩` and `-⟨ν^* c, [S^{m+1}]⟩`. -/
theorem exists_manifoldSurgeryMap_add_and_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]
    (oM : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N)) :
    ∃ f_add f_sub : C(M, N),
      (∀ (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z),
        (ψ.comp ν).Homotopic (.const _ z₀) →
        (ψ.comp f_add).Homotopic (ψ.comp f) ∧ (ψ.comp f_sub).Homotopic (ψ.comp f)) ∧
      (∀ (A : ModuleCat.{0} ℤ)
        (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A (m + 1)),
        oM.evalFundamentalClass hE A f_add c = oM.evalFundamentalClass hE A f c +
            oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c ∧
          oM.evalFundamentalClass hE A f_sub c = oM.evalFundamentalClass hE A f c -
            oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    connectedSpace_euclideanSphere (by omega)
  let ν_neg := ν.comp (sphereReflection s₀)
  let g₁ := manifoldSurgeryMap he s₀ f ν; let g₂ := manifoldSurgeryMap he s₀ f ν_neg
  have hnull_neg (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z)
      (hnull : (ψ.comp ν).Homotopic (ContinuousMap.const _ z₀)) :
      (ψ.comp ν_neg).Homotopic (ContinuousMap.const _ z₀) := by
    change ((ψ.comp ν).comp (sphereReflection s₀)).Homotopic _
    simpa [ContinuousMap.const_comp] using hnull.comp (.refl (sphereReflection s₀))
  have hstab₁ (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z) :=
    homotopic_comp_manifoldSurgeryMap_of_nullhomotopic (z₀ := z₀) he s₀ f ν ψ
  have hstab₂ (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z)
      (h : (ψ.comp ν).Homotopic (.const _ z₀)) :=
    homotopic_comp_manifoldSurgeryMap_of_nullhomotopic he s₀ f ν_neg ψ (hnull_neg Z ψ z₀ h)
  have heval_neg (A : ModuleCat.{0} ℤ) (c) :
      oS.evalFundamentalClass finrank_euclideanSpace_fin A ν_neg c =
        -oS.evalFundamentalClass finrank_euclideanSpace_fin A ν c := by
    rw [oS.evalFundamentalClass_comp_eq_degree_smul finrank_euclideanSpace_fin A oS
        finrank_euclideanSpace_fin ν (sphereReflection s₀) c,
      degree_sphereReflection_eq_neg_one oS s₀, neg_one_zsmul]
  rcases degree_chartCollapseToSphere oM hE oS he s₀ with hdeg | hdeg
  · refine ⟨g₁, g₂, fun Z _ ψ z₀ h ↦ ⟨hstab₁ Z ψ z₀ h, hstab₂ Z ψ z₀ h⟩,
      fun A c ↦ ⟨?_, ?_⟩⟩
    · rw [evalFundamentalClass_manifoldSurgeryMap oM hE oS he s₀ f ν A c, hdeg, one_zsmul]
    · rw [evalFundamentalClass_manifoldSurgeryMap oM hE oS he s₀ f ν_neg A c, hdeg, one_zsmul,
        heval_neg A c, sub_eq_add_neg]
  · refine ⟨g₂, g₁, fun Z _ ψ z₀ h ↦ ⟨hstab₂ Z ψ z₀ h, hstab₁ Z ψ z₀ h⟩,
      fun A c ↦ ⟨?_, ?_⟩⟩
    · rw [evalFundamentalClass_manifoldSurgeryMap oM hE oS he s₀ f ν_neg A c,
        hdeg, neg_one_zsmul, heval_neg A c, neg_neg]
    · rw [evalFundamentalClass_manifoldSurgeryMap oM hE oS he s₀ f ν A c, hdeg, neg_one_zsmul,
        sub_eq_add_neg]

/-- **Iterated disk-pinch surgery**: given `f : C(M, N)`, `ν : C(S^{m + 1}, N)`, and
`c ∈ H^{m + 1}(N; ℤ)` with `⟨f^* c, [M]⟩ = q * ⟨ν^* c, [S^{m+1}]⟩`, there exists
`f' : C(M, N)` with `⟨(f')^* c, [M]⟩ = 0` preserving stabilized homotopies whenever
`ψ ∘ ν` is nullhomotopic. -/
theorem exists_iterated_manifoldSurgeryMap_eval_eq_zero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [CompactSpace M]
    (oM : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    {e : (Fin (m + 1) → ℝ) → M} (he : IsOpenEmbedding e)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (f : C(M, N)) (ν : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, N))
    (c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1)) {q : ℤ}
    (hq : (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) f c).down =
      q * (oS.evalFundamentalClass finrank_euclideanSpace_fin
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ν c).down) :
    ∃ f' : C(M, N),
      (∀ (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z),
        (ψ.comp ν).Homotopic (.const _ z₀) → (ψ.comp f').Homotopic (ψ.comp f)) ∧
      (oM.evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ)) f' c).down = 0 := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let stepVal : ℤ := (oS.evalFundamentalClass finrank_euclideanSpace_fin R ν c).down
  suffices h : ∀ (n : ℕ) (g : C(M, N)) (q' : ℤ), q'.natAbs = n →
      (oM.evalFundamentalClass hE R g c).down = q' * stepVal → ∃ g' : C(M, N),
        (∀ (Z : Type) [TopologicalSpace Z] (ψ : C(N, Z)) (z₀ : Z),
          (ψ.comp ν).Homotopic (.const _ z₀) → (ψ.comp g').Homotopic (ψ.comp g)) ∧
        (oM.evalFundamentalClass hE R g' c).down = 0 from h q.natAbs f q rfl hq
  intro n; induction n with
  | zero =>
    intro g q' hq0 hg
    exact ⟨g, fun _ _ _ _ _ ↦ .refl _, by rw [hg, Int.natAbs_eq_zero.1 hq0, zero_mul]⟩
  | succ n ih =>
    intro g q' hqabs hg
    obtain ⟨g_add, g_sub, hstab, heval⟩ :=
      exists_manifoldSurgeryMap_add_and_sub oM hE oS he s₀ g ν
    rcases lt_or_gt_of_ne (show q' ≠ 0 by intro h0; simp [h0] at hqabs) with hneg | hpos
    · have hval : (oM.evalFundamentalClass hE R g_add c).down = (q' + 1) * stepVal := by
        rw [congrArg ULift.down (heval R c).1]
        change (oM.evalFundamentalClass hE R g c).down + stepVal = _; rw [hg, add_mul, one_mul]
      obtain ⟨g', hst', hz'⟩ := ih g_add (q' + 1) (by omega) hval
      exact ⟨g', fun Z _ ψ z₀ h ↦ (hst' Z ψ z₀ h).trans (hstab Z ψ z₀ h).1, hz'⟩
    · have hval : (oM.evalFundamentalClass hE R g_sub c).down = (q' - 1) * stepVal := by
        rw [congrArg ULift.down (heval R c).2]
        change (oM.evalFundamentalClass hE R g c).down - stepVal = _; rw [hg, sub_mul, one_mul]
      obtain ⟨g', hst', hz'⟩ := ih g_sub (q' - 1) (by omega) hval
      exact ⟨g', fun Z _ ψ z₀ h ↦ (hst' Z ψ z₀ h).trans (hstab Z ψ z₀ h).2, hz'⟩

end ManifoldSurgery

end TauCeti

end
