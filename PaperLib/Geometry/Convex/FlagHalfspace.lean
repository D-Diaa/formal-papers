module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Generalized Halfspaces, Spherical Convexity, Donoho's Lemma, and Flag Halfspaces

## Main declarations

* `Metric.closedHalfspace`, `Metric.originHalfspace`, `Metric.openOriginHalfspace`,
  `Metric.IsGeneralizedHalfspace`, `Metric.isGeneralizedHalfspace_iff_exists_inner_le`.
* `Metric.posRadialCone`, `Metric.IsSphericalConvex`,
  `Metric.mem_of_mem_posRadialCone_of_mem_sphere`, `Metric.isSphericalConvex_empty`,
  `Metric.isSphericalConvex_iInter`, `Metric.isSphericalConvex_openHemisphere`,
  `Metric.not_isSphericalConvex_univ`.
* `Convex.donoho_tfae`, `Convex.exists_finset_subset_zero_mem_convexHull`.
* `Convex.FlagHalfspace`, `Convex.FlagHalfspace.toSet`, `Convex.FlagHalfspace.zero_mem`,
  `Convex.FlagHalfspace.measurableSet_toSet`, `Convex.FlagHalfspace.convex_toSet`,
  `Convex.FlagHalfspace.mem_iff_neg_notMem`, `Convex.FlagHalfspace.ofUnitVector`,
  `Convex.FlagHalfspace.exists_tendsto_originHalfspace_indicator`.
* `Convex.exists_flagHalfspace_measureReal_eq_iInf`,
  `Convex.iInf_flagHalfspace_measureReal_eq_iInf_originHalfspace`,
  `Convex.exists_flagHalfspace_measureReal_eq_iInf_mem`.
* Concrete positive/negative witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Closed, Open, and Generalized Halfspaces; Radial Cones and Spherical Convexity -/

namespace Metric

section Halfspaces

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed halfspace `{y | ⟪x, u⟫ ≤ ⟪y, u⟫}` through `x` with inward normal `u`. -/
def closedHalfspace (x u : E) : Set E := {y | ⟪x, u⟫ ≤ ⟪y, u⟫}

theorem closedHalfspace_def (x u : E) : closedHalfspace x u = {y | ⟪x, u⟫ ≤ ⟪y, u⟫} := rfl

@[simp, grind =]
theorem mem_closedHalfspace {x u y : E} : y ∈ closedHalfspace x u ↔ ⟪x, u⟫ ≤ ⟪y, u⟫ := Iff.rfl

/-- The closed origin halfspace `{y | 0 ≤ ⟪y, u⟫}` in direction `u`. -/
def originHalfspace (u : E) : Set E := closedHalfspace 0 u

theorem originHalfspace_def (u : E) : originHalfspace u = closedHalfspace 0 u := rfl

@[simp, grind =] theorem mem_originHalfspace {u y : E} : y ∈ originHalfspace u ↔ 0 ≤ ⟪y, u⟫ := by
  simp [originHalfspace_def]

theorem measurableSet_originHalfspace [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) :
    MeasurableSet (originHalfspace u) := (isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The open origin halfspace `{y | 0 < ⟪y, u⟫}` in direction `u`. -/
def openOriginHalfspace (u : E) : Set E := {y | 0 < ⟪y, u⟫}

theorem openOriginHalfspace_def (u : E) : openOriginHalfspace u = {y | 0 < ⟪y, u⟫} := rfl

@[simp, grind =]
theorem mem_openOriginHalfspace {u y : E} : y ∈ openOriginHalfspace u ↔ 0 < ⟪y, u⟫ := Iff.rfl

theorem convex_openOriginHalfspace (u : E) : Convex ℝ (openOriginHalfspace u) := fun _ hy₁ _ hy₂
    a b ha hb hab ↦ by
  rw [mem_openOriginHalfspace, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using mul_pos (by linarith : 0 < b) hy₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁) (mul_nonneg hb (le_of_lt hy₂))

theorem measurableSet_openOriginHalfspace [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) :
    MeasurableSet (openOriginHalfspace u) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

theorem openOriginHalfspace_subset_originHalfspace (u : E) :
    openOriginHalfspace u ⊆ originHalfspace u :=
  fun _ hy ↦ mem_originHalfspace.2 (le_of_lt (mem_openOriginHalfspace.1 hy))

/-- A subset `H ⊆ E` is a **generalized halfspace** if it is empty, `Set.univ`, or a closed
halfspace with a unit normal vector. -/
def IsGeneralizedHalfspace (H : Set E) : Prop :=
  H = ∅ ∨ H = Set.univ ∨ ∃ x : E, ∃ u : sphere (0 : E) 1, H = closedHalfspace x u

theorem isGeneralizedHalfspace_def (H : Set E) : IsGeneralizedHalfspace H =
    (H = ∅ ∨ H = Set.univ ∨ ∃ x : E, ∃ u : sphere (0 : E) 1, H = closedHalfspace x u) := rfl

@[simp, grind =] theorem isGeneralizedHalfspace_iff {H : Set E} : IsGeneralizedHalfspace H ↔
    H = ∅ ∨ H = Set.univ ∨ ∃ x : E, ∃ u : sphere (0 : E) 1, H = closedHalfspace x u := Iff.rfl

/-- Characterization of `Metric.IsGeneralizedHalfspace` as `{y | a ≤ ⟪y, v⟫}`. -/
theorem isGeneralizedHalfspace_iff_exists_inner_le {H : Set E} :
    IsGeneralizedHalfspace H ↔ ∃ (v : E) (a : ℝ), H = {y | a ≤ ⟪y, v⟫} := by
  constructor
  · rintro (rfl | rfl | ⟨x, u, rfl⟩)
    · exact ⟨0, 1, by ext y; simp⟩
    · exact ⟨0, 0, by ext y; simp⟩
    · exact ⟨(u : E), ⟪x, (u : E)⟫, rfl⟩
  · rintro ⟨v, a, rfl⟩; by_cases hv : ‖v‖ = 0
    · have hinner : ∀ y : E, ⟪y, v⟫ = 0 := fun y ↦ by
        have hle := abs_real_inner_le_norm y v; rwa [hv, mul_zero, abs_nonpos_iff] at hle
      rcases le_or_gt a 0 with ha | ha
      · exact Or.inr (Or.inl (by ext y; simp [hinner y, ha]))
      · exact Or.inl (by ext y; simp [hinner y, ha])
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      let u : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv])⟩
      refine Or.inr (Or.inr ⟨(a / ‖v‖) • (u : E), u, ?_⟩)
      ext y; rw [mem_closedHalfspace, real_inner_smul_left,
        show ⟪(u : E), (u : E)⟫ = 1 by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow],
        mul_one, Set.mem_ofPred_eq,
        show ⟪y, (u : E)⟫ = ‖v‖⁻¹ * ⟪y, v⟫ by simp [u, real_inner_smul_right],
        div_eq_mul_inv, mul_comm a ‖v‖⁻¹, mul_le_mul_iff_right₀ (inv_pos.2 hv_pos)]

theorem isGeneralizedHalfspace_originHalfspace (u : E) :
    IsGeneralizedHalfspace (originHalfspace u) :=
  isGeneralizedHalfspace_iff_exists_inner_le.2 ⟨u, 0, by ext y; simp⟩

end Halfspaces

section RadialCone

/-- The positive radial cone `{y | ∃ a ∈ A, ∃ t > 0, y = t • a}` generated by `A : Set E`. -/
def posRadialCone {E : Type*} [SMul ℝ E] (A : Set E) : Set E :=
  {y | ∃ a ∈ A, ∃ t : ℝ, 0 < t ∧ y = t • a}

theorem posRadialCone_def {E : Type*} [SMul ℝ E] (A : Set E) :
    posRadialCone A = {y | ∃ a ∈ A, ∃ t : ℝ, 0 < t ∧ y = t • a} := rfl

@[simp, grind =]
theorem mem_posRadialCone {E : Type*} [SMul ℝ E] {A : Set E} {y : E} :
    y ∈ posRadialCone A ↔ ∃ a ∈ A, ∃ t : ℝ, 0 < t ∧ y = t • a := Iff.rfl

@[simp]
theorem posRadialCone_empty {E : Type*} [SMul ℝ E] :
    posRadialCone (∅ : Set E) = ∅ := by ext; simp

theorem subset_posRadialCone {E : Type*} [MulAction ℝ E] (A : Set E) : A ⊆ posRadialCone A :=
  fun a ha ↦ ⟨a, ha, 1, zero_lt_one, (one_smul ℝ a).symm⟩

theorem posRadialCone_mono {E : Type*} [SMul ℝ E] {A B : Set E} (h : A ⊆ B) :
    posRadialCone A ⊆ posRadialCone B := fun _ ⟨a, ha, t, ht, hy⟩ ↦ ⟨a, h ha, t, ht, hy⟩

theorem zero_notMem_posRadialCone {E : Type*} [AddCommMonoid E] [Module ℝ E] {A : Set E}
    (h0 : (0 : E) ∉ A) : (0 : E) ∉ posRadialCone A := fun ⟨a, ha, t, ht, heq⟩ ↦ h0 <|
  (by simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using congrArg (fun z : E ↦ t⁻¹ • z) heq.symm) ▸ ha

/-- A unit-sphere point in `Metric.posRadialCone S` (`S ⊆ Metric.sphere (0 : E) 1`) lies in `S`. -/
theorem mem_of_mem_posRadialCone_of_mem_sphere {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : S ⊆ sphere (0 : E) 1) {x : E} (hx : x ∈ posRadialCone S)
    (hx_sph : x ∈ sphere (0 : E) 1) : x ∈ S := by
  obtain ⟨a, ha, t, ht, rfl⟩ := hx; have h := mem_sphere_zero_iff_norm.1 hx_sph
  rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 (hS ha), mul_one] at h
  simpa [h] using ha

theorem coe_mem_posRadialCone_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (sphere (0 : E) 1)} {x : sphere (0 : E) 1} :
    (x : E) ∈ posRadialCone (Subtype.val '' A) ↔ x ∈ A := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_posRadialCone _ ⟨x, hx, rfl⟩⟩
  obtain ⟨u, hu, heq⟩ := (Set.mem_image _ _ _).1 (mem_of_mem_posRadialCone_of_mem_sphere
    (fun _ h ↦ by obtain ⟨v, _, rfl⟩ := h; exact v.2) hx x.2)
  exact Subtype.ext heq ▸ hu

theorem posRadialCone_coe_iInter {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nonempty ι] (A : ι → Set (sphere (0 : E) 1)) :
    posRadialCone (Subtype.val '' ⋂ i, A i) = ⋂ i, posRadialCone (Subtype.val '' A i) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun i ↦
      posRadialCone_mono (Set.image_mono (Set.iInter_subset A i))) fun y hy ↦ ?_
  rw [Set.mem_iInter] at hy; obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨_, ⟨a₀, _, rfl⟩, t₀, ht₀, rfl⟩ := hy i₀
  refine ⟨(a₀ : E), ⟨a₀, Set.mem_iInter.2 fun i ↦ ?_, rfl⟩, t₀, ht₀, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, t, ht, heq⟩ := hy i
  have hnorm : t₀ = t := by
    simpa [norm_smul, Real.norm_of_nonneg ht₀.le, Real.norm_of_nonneg ht.le,
      norm_eq_of_mem_sphere] using congrArg norm heq
  exact (Subtype.ext <| smul_right_injective E ht₀.ne' (by simpa [hnorm] using heq.symm)) ▸ ha

@[simp]
theorem posRadialCone_coe_openHemisphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    posRadialCone (Subtype.val '' openHemisphere u) = openOriginHalfspace u := by
  ext y; rw [mem_posRadialCone, mem_openOriginHalfspace]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, rfl⟩
    rw [real_inner_smul_left]; exact mul_pos ht (mem_openHemisphere.1 ha)
  · intro hy; have hyn : 0 < ‖y‖ := norm_pos_iff.2 (fun h0 ↦ by simp [h0] at hy)
    let a : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hyn.le), inv_mul_cancel₀ hyn.ne'])⟩
    refine ⟨(a : E), ⟨a, mem_openHemisphere.2 ?_, rfl⟩, ‖y‖, hyn, ?_⟩
    · simp only [a, real_inner_smul_left]; exact mul_pos (inv_pos.2 hyn) hy
    · simp [a, smul_smul, mul_inv_cancel₀ hyn.ne']

end RadialCone

section SphericalConvexity

/-- A subset `A` of `Metric.sphere (0 : E) 1` is **spherically convex** if its positive radial cone
`Metric.posRadialCone (Subtype.val '' A)` is convex in `E`. -/
def IsSphericalConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (sphere (0 : E) 1)) : Prop := Convex ℝ (posRadialCone (Subtype.val '' A))

theorem isSphericalConvex_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (sphere (0 : E) 1)) :
    IsSphericalConvex A = Convex ℝ (posRadialCone (Subtype.val '' A)) := rfl

@[simp, grind =]
theorem isSphericalConvex_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (sphere (0 : E) 1)} :
    IsSphericalConvex A ↔ Convex ℝ (posRadialCone (Subtype.val '' A)) := Iff.rfl

/-- The empty subset of the unit sphere is spherically convex. -/
theorem isSphericalConvex_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSphericalConvex (∅ : Set (sphere (0 : E) 1)) := by simp [convex_empty]

/-- An arbitrary nonempty intersection of spherically convex sets is spherically convex. -/
theorem isSphericalConvex_iInter {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nonempty ι] {A : ι → Set (sphere (0 : E) 1)} (hA : ∀ i, IsSphericalConvex (A i)) :
    IsSphericalConvex (⋂ i, A i) := by
  rw [isSphericalConvex_iff, posRadialCone_coe_iInter]
  exact convex_iInter fun i ↦ isSphericalConvex_iff.1 (hA i)

/-- Every open hemisphere `Metric.openHemisphere u` is spherically convex. -/
theorem isSphericalConvex_openHemisphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) : IsSphericalConvex (openHemisphere u) := by
  rw [isSphericalConvex_iff, posRadialCone_coe_openHemisphere]; exact convex_openOriginHalfspace u

/-- In a nontrivial real normed space, `Set.univ` on the unit sphere is not spherically convex. -/
theorem not_isSphericalConvex_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsSphericalConvex (Set.univ : Set (sphere (0 : E) 1)) := by
  intro hconv
  obtain ⟨u⟩ : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h0 : (0 : E) ∈ posRadialCone (Subtype.val '' (Set.univ : Set (sphere (0 : E) 1))) := by
    simpa [coe_neg_sphere, smul_neg] using (isSphericalConvex_iff.1 hconv)
      (coe_mem_posRadialCone_iff.2 (Set.mem_univ u))
      (coe_mem_posRadialCone_iff.2 (Set.mem_univ (-u)))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  exact zero_notMem_posRadialCone (fun h0img ↦ by
    obtain ⟨v, _, hv0⟩ := (Set.mem_image _ _ _).1 h0img
    have h1 := norm_eq_of_mem_sphere v; simp [hv0] at h1) h0

end SphericalConvexity

end Metric

/-! ### 2. Donoho's Covering--Convex-Hull Lemma -/

namespace Convex

section Donoho

private lemma isOpen_posRadialCone_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) :
    IsOpen (Metric.posRadialCone (Subtype.val '' U)) := by
  let proj : ({0}ᶜ : Set E) → Metric.sphere (0 : E) 1 := fun y ↦
    ⟨‖(y : E)‖⁻¹ • (y : E), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)])⟩
  have hproj : Continuous proj := Continuous.subtype_mk
    ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun y ↦ norm_ne_zero_iff.2 y.2) |>.smul continuous_subtype_val) _
  have himg : Metric.posRadialCone (Subtype.val '' U) = Subtype.val '' (proj ⁻¹' U) := by
    ext y; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, t, ht, rfl⟩
      have hne : t • (u : E) ≠ 0 :=
        smul_ne_zero ht.ne' fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
      have hpu : proj ⟨t • (u : E), hne⟩ = u := Subtype.ext <| by
        simp [proj, norm_smul, Real.norm_of_nonneg ht.le, norm_eq_of_mem_sphere u,
          smul_smul, inv_mul_cancel₀ ht.ne']
      exact ⟨⟨t • (u : E), hne⟩, by change proj ⟨t • (u : E), hne⟩ ∈ U; rwa [hpu], rfl⟩
    · rintro ⟨y₀, hy₀, rfl⟩; have hyn : 0 < ‖(y₀ : E)‖ := norm_pos_iff.2 y₀.2
      exact ⟨(proj y₀ : E), ⟨proj y₀, hy₀, rfl⟩, ‖(y₀ : E)‖, hyn,
        by simp [proj, smul_smul, mul_inv_cancel₀ hyn.ne']⟩
  rw [himg]; exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hproj)

private lemma not_forall_originHalfspace_of_strongDual_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R : Set E} (hR_ne : R.Nonempty)
    (φ : StrongDual ℝ E) (hφ : ∀ r ∈ R, φ r < 0) :
    ¬ ∀ x : Metric.sphere (0 : E) 1, ∃ r ∈ R, (x : E) ∈ Metric.originHalfspace r := by
  let w : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hfw : ∀ y : E, φ y = ⟪w, y⟫ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨r₀, hr₀⟩ := hR_ne
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦ by
    have hr := hφ r₀ hr₀; rw [hfw, h0, inner_zero_left] at hr; exact lt_irrefl 0 hr
  let x : Metric.sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le), inv_mul_cancel₀ hwn.ne'])⟩
  intro hcov; obtain ⟨r, hrR, hxr⟩ := hcov x
  rw [Metric.mem_originHalfspace, show (x : E) = ‖w‖⁻¹ • w from rfl,
    real_inner_smul_left, ← hfw r] at hxr
  linarith [mul_neg_of_pos_of_neg (inv_pos.2 hwn) (hφ r hrR)]

private lemma mem_convexHull_coe_of_mem_convexHull_posRadialCone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Metric.sphere (0 : E) 1)}
    (h0 : (0 : E) ∈ convexHull ℝ (Metric.posRadialCone (Subtype.val '' U))) :
    (0 : E) ∈ convexHull ℝ (Subtype.val '' U) := by
  obtain ⟨ι, _, z, w, hz_range, _, hw_pos, hw_sum, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hι : Nonempty ι := by
    by_contra hne; have : IsEmpty ι := not_nonempty_iff.1 hne; simp at hw_sum
  have h_ex : ∀ i : ι, ∃ u ∈ U, ∃ t : ℝ, 0 < t ∧ z i = t • (u : E) := fun i ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, t, ht, hz⟩ := hz_range (Set.mem_range_self i); exact ⟨u, hu, t, ht, hz⟩
  choose u hu t ht hzu using h_ex
  let M : ℝ := ∑ i, w i * t i
  have hM_pos : 0 < M := Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (ht i)) Finset.univ_nonempty
  let γ : ι → ℝ := fun i ↦ (w i * t i) / M
  have hcomb : ∑ i : ι, γ i • (u i : E) = 0 := by
    calc ∑ i, γ i • (u i : E) = M⁻¹ • ∑ i, (w i * t i) • (u i : E) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]; dsimp only [γ]; rw [div_eq_inv_mul, mul_comm]
      _ = M⁻¹ • ∑ i, w i • z i := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hzu i, smul_smul]
      _ = 0 := by rw [hsum, smul_zero]
  rw [show (0 : E) ∈ convexHull ℝ (Subtype.val '' U) ↔
      ∑ i, γ i • (u i : E) ∈ convexHull ℝ (Subtype.val '' U) by rw [hcomb]]
  exact (convex_convexHull ℝ (Subtype.val '' U)).sum_mem
    (fun i _ ↦ div_nonneg (mul_pos (hw_pos i) (ht i)).le hM_pos.le)
    (by simp only [γ, ← Finset.sum_div, M]; exact div_self hM_pos.ne')
    fun i _ ↦ subset_convexHull ℝ _ ⟨u i, hu i, rfl⟩

/-- **Donoho's Covering--Convex-Hull Lemma**: equivalence of `0 ∈ convexHull (Subtype.val '' U)`,
`0 ∈ convexHull (posRadialCone ...)`, and unit-sphere covering by origin halfspaces for open or
finite `U ⊆ Metric.sphere (0 : E) 1`. -/
theorem donoho_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {U : Set (Metric.sphere (0 : E) 1)}
    (hU : IsOpen U ∨ U.Finite) :
    [ (0 : E) ∈ convexHull ℝ (Subtype.val '' U),
      (0 : E) ∈ convexHull ℝ (Metric.posRadialCone (Subtype.val '' U)),
      ∀ x : Metric.sphere (0 : E) 1,
        ∃ r ∈ Metric.posRadialCone (Subtype.val '' U), (x : E) ∈ Metric.originHalfspace r,
      ∀ x : Metric.sphere (0 : E) 1,
        ∃ u ∈ U, (x : E) ∈ Metric.originHalfspace (u : E) ].TFAE := by
  classical
  let S : Set E := Subtype.val '' U; let R : Set E := Metric.posRadialCone S
  tfae_have 1 → 2 := fun h0 ↦ convexHull_mono (Metric.subset_posRadialCone S) h0
  tfae_have 2 → 1 := mem_convexHull_coe_of_mem_convexHull_posRadialCone
  tfae_have 2 → 3 := fun h0 x ↦ by
    by_contra hnot; push Not at hnot
    have hsub : R ⊆ {y : E | ⟪y, (x : E)⟫ < 0} := fun r hrR ↦ by
      have hx := hnot r hrR; rwa [Metric.mem_originHalfspace, not_le, real_inner_comm] at hx
    have hconv : Convex ℝ {y : E | ⟪y, (x : E)⟫ < 0} := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa using mul_neg_of_pos_of_neg (by linarith : 0 < b) hy₂
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos hy₁)
          (mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy₂))
    have h0_lt := convexHull_min hsub hconv h0; simp at h0_lt
  tfae_have 3 → 2 := fun hcov ↦ by
    by_contra h0; by_cases hUne : U.Nonempty
    · have hR_ne : R.Nonempty :=
        hUne.elim fun u hu ↦ ⟨(u : E), Metric.subset_posRadialCone S ⟨u, hu, rfl⟩⟩
      rcases hU with hU_open | hU_fin
      · obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ R)
          (isOpen_posRadialCone_of_isOpen hU_open).convexHull h0
        exact not_forall_originHalfspace_of_strongDual_neg hR_ne φ
          (fun r hrR ↦ by simpa using hφ r (subset_convexHull ℝ R hrR)) hcov
      · have h0S : (0 : E) ∉ convexHull ℝ S :=
          fun h0S ↦ h0 (convexHull_mono (Metric.subset_posRadialCone S) h0S)
        obtain ⟨φ, _, hφ_lt, hφ_0⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
          (hU_fin.image Subtype.val).isCompact.convexHull.isClosed h0S
        simp only [map_zero] at hφ_0
        refine not_forall_originHalfspace_of_strongDual_neg hR_ne φ ?_ hcov
        rintro _ ⟨_, ⟨v, hv, rfl⟩, t, ht, rfl⟩; rw [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg ht ((hφ_lt _ (subset_convexHull ℝ S ⟨v, hv, rfl⟩)).trans hφ_0)
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : E) 1) :=
        (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
      obtain ⟨r, hr, _⟩ := hcov x; simp [hUne] at hr
  tfae_have 3 ↔ 4 := forall_congr' fun x ↦ ⟨
    by rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, t, ht, rfl⟩, hx⟩
       rw [Metric.mem_originHalfspace, real_inner_smul_right] at hx
       exact ⟨u, hu, Metric.mem_originHalfspace.2 (nonneg_of_mul_nonneg_right hx ht)⟩,
    fun ⟨u, hu, hx⟩ ↦ ⟨(u : E), Metric.subset_posRadialCone S ⟨u, hu, rfl⟩, hx⟩⟩
  tfae_finish

/-- Carathéodory finset extraction on the unit sphere: if `0 ∈ convexHull ℝ (Subtype.val '' U)`,
there is a nonempty finset `t` with `↑t ⊆ U`, `t.card ≤ Module.finrank ℝ E + 1`, and
`0 ∈ convexHull ℝ (Subtype.val '' (t : Set (Metric.sphere (0 : E) 1)))`. -/
theorem exists_finset_subset_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (U : Set (Metric.sphere (0 : E) 1))
    (h0 : (0 : E) ∈ convexHull ℝ (Subtype.val '' U)) :
    ∃ t : Finset (Metric.sphere (0 : E) 1),
      (t : Set (Metric.sphere (0 : E) 1)) ⊆ U ∧ t.Nonempty ∧
        t.card ≤ Module.finrank ℝ E + 1 ∧
        (0 : E) ∈ convexHull ℝ (Subtype.val '' (t : Set (Metric.sphere (0 : E) 1))) := by
  classical
  rw [convexHull_eq_union] at h0; simp only [Set.mem_iUnion, exists_prop] at h0
  obtain ⟨s, hs_sub, hs_aff, h0s⟩ := h0
  let t : Finset (Metric.sphere (0 : E) 1) := s.subtype (· ∈ Metric.sphere (0 : E) 1)
  have ht_img : Subtype.val '' (t : Set (Metric.sphere (0 : E) 1)) = (s : Set E) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subtype.exists, t]
    exact ⟨fun ⟨_, _, hx, hy⟩ ↦ hy ▸ hx,
      fun hy ↦ ⟨y, (hs_sub hy).elim fun u hu ↦ hu.2 ▸ u.2, hy, rfl⟩⟩
  have ht_ne : t.Nonempty := by
    by_contra hte; rw [Finset.not_nonempty_iff_eq_empty] at hte
    have hse : (s : Set E) = ∅ := by rw [← ht_img, hte]; simp
    rw [hse, convexHull_empty] at h0s; exact h0s
  refine ⟨t, fun u hu ↦ ?_, ht_ne, ?_, ht_img ▸ h0s⟩
  · obtain ⟨v, hv, hvu⟩ := hs_sub (Finset.mem_subtype.1 hu); exact Subtype.ext hvu ▸ hv
  · refine (Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ Finset.mem_subtype.1 hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans ?_
    have hc : Fintype.card s ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) + 1 :=
      hs_aff.card_le_finrank_succ
    rw [Fintype.card_coe] at hc; exact hc.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

end Donoho

/-! ### 3. Flag Halfspaces -/

/-- A **flag halfspace** in a finite-dimensional real inner product space `E`: the lexicographic
cone determined by an ordered orthonormal basis `basis : OrthonormalBasis (Fin d) ℝ E`. -/
@[ext]
structure FlagHalfspace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The ordered orthonormal basis defining the lexicographic flag halfspace. -/
  basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E

namespace FlagHalfspace

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The underlying subset of `E` cut out by a flag halfspace `F`. -/
def toSet (F : FlagHalfspace E) : Set E :=
  {y | y = 0 ∨ ∃ k : Fin (Module.finrank ℝ E),
    (∀ j < k, ⟪y, F.basis j⟫ = 0) ∧ 0 < ⟪y, F.basis k⟫}

theorem toSet_def (F : FlagHalfspace E) :
    F.toSet = {y | y = 0 ∨ ∃ k : Fin (Module.finrank ℝ E),
      (∀ j < k, ⟪y, F.basis j⟫ = 0) ∧ 0 < ⟪y, F.basis k⟫} := rfl

/-- Two flag halfspaces with the same underlying set are equal. -/
theorem ext_of_toSet_eq {F G : FlagHalfspace E} (hFG : F.toSet = G.toSet) : F = G := by
  have hbasis_nat : ∀ n (hn : n < Module.finrank ℝ E),
      F.basis ⟨n, hn⟩ = G.basis ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; let k : Fin (Module.finrank ℝ E) := ⟨n, hn⟩
      have h_ih : ∀ j < k, F.basis j = G.basis j := fun j hj ↦ ih j.1 hj j.2
      have hk_in_G : F.basis k ∈ G.toSet :=
        hFG ▸ Or.inr ⟨k, fun j hj ↦ by rw [F.basis.inner_eq_zero hj.ne'], by simp⟩
      have hc_nonneg : 0 ≤ ⟪F.basis k, G.basis k⟫ := by
        rcases hk_in_G with h0 | ⟨m, hm_orth, hm_pos⟩
        · exact absurd h0 (fun heq ↦ by have h1 := F.basis.norm_eq_one k; simp [heq] at h1)
        · rcases lt_trichotomy m k with hmk | rfl | hkm
          · linarith [show ⟪F.basis k, G.basis m⟫ = 0 by
              rw [← h_ih m hmk, F.basis.inner_eq_zero hmk.ne']]
          · exact hm_pos.le
          · exact (hm_orth k hkm).ge
      by_contra hne; set c : ℝ := ⟪F.basis k, G.basis k⟫
      have hc_lt_one : c < 1 := by
        by_contra hge; push Not at hge
        have hc1 : c = 1 := le_antisymm (by
          have h := abs_real_inner_le_norm (F.basis k) (G.basis k)
          rw [F.basis.norm_eq_one k, G.basis.norm_eq_one k, mul_one] at h; exact (abs_le.1 h).2) hge
        exact hne ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (F.basis.norm_eq_one k)
          (G.basis.norm_eq_one k)).1 hc1)
      let y : E := ((c + 1) / 2) • F.basis k - G.basis k
      have hy_orth : ∀ j < k, ⟪y, F.basis j⟫ = 0 := fun j hj ↦ by
        simp only [y, inner_sub_left, real_inner_smul_left, F.basis.inner_eq_zero hj.ne',
          mul_zero, zero_sub, neg_eq_zero]; rw [h_ih j hj, G.basis.inner_eq_zero hj.ne']
      have hy_pos : 0 < ⟪y, F.basis k⟫ := by
        simp only [y, inner_sub_left, real_inner_smul_left, F.basis.inner_eq_one, mul_one]
        rw [real_inner_comm]; change 0 < (c + 1) / 2 - c; linarith
      have hy_neg : ⟪y, G.basis k⟫ < 0 := by
        simp only [y, inner_sub_left, real_inner_smul_left, G.basis.inner_eq_one]
        change ((c + 1) / 2) * c - 1 < 0; nlinarith
      rcases (hFG ▸ Or.inr ⟨k, hy_orth, hy_pos⟩ : y ∈ G.toSet) with h0 | ⟨m, hm_orth, hm_pos⟩
      · rw [h0, inner_zero_left] at hy_pos; exact lt_irrefl 0 hy_pos
      · rcases lt_trichotomy m k with hmk | rfl | hkm
        · linarith [h_ih m hmk ▸ hy_orth m hmk]
        · linarith
        · linarith [hm_orth k hkm]
  ext1; exact DFunLike.ext _ _ fun k ↦ hbasis_nat k.1 k.2

instance instSetLike : SetLike (FlagHalfspace E) E where
  coe := toSet
  coe_injective _ _ h := ext_of_toSet_eq h

theorem coe_eq_toSet (F : FlagHalfspace E) : (F : Set E) = F.toSet := rfl

@[simp, grind =] theorem mem_iff {F : FlagHalfspace E} {y : E} : y ∈ F ↔ y = 0 ∨
    ∃ k : Fin (Module.finrank ℝ E), (∀ j < k, ⟪y, F.basis j⟫ = 0) ∧ 0 < ⟪y, F.basis k⟫ := Iff.rfl

@[simp, grind =] theorem mem_toSet {F : FlagHalfspace E} {y : E} : y ∈ F.toSet ↔ y = 0 ∨
    ∃ k : Fin (Module.finrank ℝ E), (∀ j < k, ⟪y, F.basis j⟫ = 0) ∧ 0 < ⟪y, F.basis k⟫ := Iff.rfl

/-- The origin belongs to every flag halfspace. -/
theorem zero_mem (F : FlagHalfspace E) : (0 : E) ∈ F := Or.inl rfl

theorem smul_mem_toSet (F : FlagHalfspace E) {c : ℝ} (hc : 0 ≤ c) {y : E} (hy : y ∈ F.toSet) :
    c • y ∈ F.toSet := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  rcases hy with rfl | ⟨k, hk_orth, hk_pos⟩; · simp
  exact Or.inr ⟨k, fun j hj ↦ by simp [real_inner_smul_left, hk_orth j hj],
    by rw [real_inner_smul_left]; exact mul_pos hc_pos hk_pos⟩

private lemma exists_witness_add (F : FlagHalfspace E) {x y : E}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : x ∈ F.toSet) (hy : y ∈ F.toSet) :
    ∃ k : Fin (Module.finrank ℝ E), (∀ j < k, ⟪x + y, F.basis j⟫ = 0) ∧ 0 < ⟪x + y, F.basis k⟫ := by
  rcases hx with rfl | ⟨k₁, hk₁_orth, hk₁_pos⟩; · exact (hx0 rfl).elim
  rcases hy with rfl | ⟨k₂, hk₂_orth, hk₂_pos⟩; · exact (hy0 rfl).elim
  refine ⟨min k₁ k₂, fun j hj ↦ ?_, ?_⟩
  · rw [lt_min_iff] at hj; rw [inner_add_left, hk₁_orth j hj.1, hk₂_orth j hj.2, add_zero]
  · rw [inner_add_left]; rcases le_total k₁ k₂ with hle | hle
    · rw [min_eq_left hle]; rcases eq_or_lt_of_le hle with rfl | hlt
      · exact add_pos hk₁_pos hk₂_pos
      · rw [hk₂_orth k₁ hlt, add_zero]; exact hk₁_pos
    · rw [min_eq_right hle]; rcases eq_or_lt_of_le hle with rfl | hlt
      · exact add_pos hk₁_pos hk₂_pos
      · rw [hk₁_orth k₂ hlt, zero_add]; exact hk₂_pos

/-- Every flag halfspace `F.toSet` is convex. -/
theorem convex_toSet (F : FlagHalfspace E) : Convex ℝ F.toSet := fun x hx y hy a b ha hb _ ↦ by
  by_cases hu0 : a • x = 0; · simp [hu0, F.smul_mem_toSet hb hy]
  by_cases hv0 : b • y = 0; · simp [hv0, F.smul_mem_toSet ha hx]
  exact Or.inr (F.exists_witness_add hu0 hv0 (F.smul_mem_toSet ha hx) (F.smul_mem_toSet hb hy))

/-- Every flag halfspace `F.toSet` is measurable. -/
theorem measurableSet_toSet (F : FlagHalfspace E) [MeasurableSpace E] [OpensMeasurableSpace E] :
    MeasurableSet F.toSet := by
  have heq : F.toSet = ({(0 : E)} : Set E) ∪ ⋃ k : Fin (Module.finrank ℝ E),
      ((⋂ j : {j : Fin (Module.finrank ℝ E) // j < k}, {y : E | ⟪y, F.basis j⟫ = 0}) ∩
        {y : E | 0 < ⟪y, F.basis k⟫}) := by
    ext y; simp only [mem_toSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Set.mem_ofPred_eq]
  rw [heq]; exact (measurableSet_singleton 0).union (MeasurableSet.iUnion fun k ↦
    (MeasurableSet.iInter fun j ↦ (isClosed_eq (by fun_prop) continuous_const).measurableSet).inter
      (isOpen_lt continuous_const (by fun_prop)).measurableSet)

/-- On `E \ {0}`, a flag halfspace contains exactly one of each antipodal pair `{y, -y}`. -/
theorem mem_iff_neg_notMem (F : FlagHalfspace E) {y : E} (hy0 : y ≠ 0) :
    y ∈ F.toSet ↔ -y ∉ F.toSet := by
  refine ⟨fun hy hny ↦ ?_, fun hny ↦ ?_⟩
  · obtain ⟨k, _, hk_pos⟩ := F.exists_witness_add hy0 (neg_ne_zero.2 hy0) hy hny; simp at hk_pos
  · classical
    let S : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter fun j ↦ ⟪y, F.basis j⟫ ≠ 0
    have hSne : S.Nonempty := by
      by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe; apply hy0
      rw [← F.basis.sum_repr' y]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : ⟪y, F.basis j⟫ = 0 := by
        by_contra hj
        exact Finset.notMem_empty j (hSe ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
      rw [real_inner_comm, hj0, zero_smul]
    let k := S.min' hSne
    have hk_orth : ∀ j < k, ⟪y, F.basis j⟫ = 0 := fun j hj ↦ by
      by_contra hne
      exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 (S.min'_mem hSne)).2 with hk_neg | hk_pos
    · exact absurd (Or.inr ⟨k, fun j hj ↦ by rw [inner_neg_left, hk_orth j hj, neg_zero],
        by rw [inner_neg_left]; exact neg_pos.2 hk_neg⟩) hny
    · exact Or.inr ⟨k, hk_orth, hk_pos⟩

end Basic

section OfUnitVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend a unit vector `u` to a flag halfspace whose `0`-th basis vector is `(u : E)`. -/
noncomputable def ofUnitVector [Nontrivial E] (u : Metric.sphere (0 : E) 1) : FlagHalfspace E :=
  ⟨by classical
      let i₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
      have hv : Orthonormal ℝ
          (({i₀} : Set (Fin (Module.finrank ℝ E))).domRestrict fun _ ↦ (u : E)) := by
        rw [orthonormal_iff_ite]; intro i j
        have hij : i = j := Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
          (Set.mem_singleton_iff.1 j.2).symm)
        subst hij; simp [norm_eq_of_mem_sphere u]
      exact Classical.choose (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (Fintype.card_fin (Module.finrank ℝ E)).symm hv)⟩

/-- The `0`-th basis vector of `FlagHalfspace.ofUnitVector u` is `(u : E)`. -/
@[simp]
theorem basis_ofUnitVector_zero [Nontrivial E] (u : Metric.sphere (0 : E) 1) :
    (ofUnitVector u).basis ⟨0, Module.finrank_pos⟩ = (u : E) := by
  classical
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  have hv : Orthonormal ℝ
      (({i₀} : Set (Fin (Module.finrank ℝ E))).domRestrict fun _ ↦ (u : E)) := by
    rw [orthonormal_iff_ite]; intro i j
    have hij : i = j := Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)
    subst hij; simp [norm_eq_of_mem_sphere u]
  exact Classical.choose_spec (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin (Module.finrank ℝ E)).symm hv) i₀ rfl

/-- `FlagHalfspace.ofUnitVector u` is contained in `Metric.originHalfspace (u : E)`. -/
theorem ofUnitVector_subset_originHalfspace [Nontrivial E] (u : Metric.sphere (0 : E) 1) :
    (ofUnitVector u).toSet ⊆ Metric.originHalfspace (u : E) := by
  intro y hy; rw [Metric.mem_originHalfspace, ← basis_ofUnitVector_zero u]
  rcases hy with rfl | ⟨k, hk_orth, hk_pos⟩; · simp
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
  · exact (Fin.ext hk0.symm : (⟨0, Module.finrank_pos⟩ : Fin _) = k) ▸ hk_pos.le
  · exact (hk_orth ⟨0, Module.finrank_pos⟩ hk0).ge

end OfUnitVector

section Approximation

private lemma eventually_inner_pos_of_mem_flagHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : FlagHalfspace E)
    {y : E} (hy0 : y ≠ 0) (hy : y ∈ F.toSet) :
    let d := Module.finrank ℝ E; let ε : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
    ∀ᶠ n in atTop, 0 < ⟪y, ∑ k : Fin d, (ε n) ^ (k : ℕ) • F.basis k⟫ := by
  intro d ε; rcases hy with rfl | ⟨k₀, hk₀_orth, hk₀_pos⟩; · exact (hy0 rfl).elim
  let M : ℝ := ∑ k : Fin d, |⟪y, F.basis k⟫|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ⟪y, F.basis k₀⟫ / (2 * (M + 1)))
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hε_pos : 0 < ε n := inv_pos.2 (by positivity)
  have hnat : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.le_succ_of_le (Nat.succ_le_succ hn)
  have hε_lt : ε n < ⟪y, F.basis k₀⟫ / (2 * (M + 1)) :=
    (inv_anti₀ (by positivity) hnat).trans_lt (by simpa [one_div] using hN)
  have hM_ge : ⟪y, F.basis k₀⟫ ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k : Fin d ↦ |⟪y, F.basis k⟫|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k₀))
  have hε_le_one : ε n ≤ 1 := by
    have h2 : ⟪y, F.basis k₀⟫ / (2 * (M + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have htail_le : |∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k₀ < k),
      (ε n) ^ (k : ℕ) * ⟪y, F.basis k⟫| ≤ (ε n) ^ ((k₀ : ℕ) + 1) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg (pow_nonneg hε_pos.le _) (abs_nonneg _)).trans_eq
        (by rw [← Finset.mul_sum])))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε_pos.le _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε_pos.le hε_le_one
      (Finset.mem_filter.1 hk).2) (abs_nonneg _)
  have hεM_lt : ε n * M < ⟪y, F.basis k₀⟫ / 2 :=
    (mul_le_mul_of_nonneg_left (lt_add_one M).le hε_pos.le).trans_lt
      ((mul_lt_mul_of_pos_right hε_lt (by positivity)).trans_eq (by field_simp))
  have hsplit : ⟪y, ∑ k : Fin d, (ε n) ^ (k : ℕ) • F.basis k⟫ =
      (ε n) ^ (k₀ : ℕ) * ⟪y, F.basis k₀⟫ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k₀ < k), (ε n) ^ (k : ℕ) * ⟪y, F.basis k⟫ := by
    rw [inner_sum]; simp_rw [real_inner_smul_right]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d ↦ k₀ < k), add_comm]
    congr 1
    have hle : Finset.univ.filter (fun k : Fin d ↦ ¬ k₀ < k) =
        insert k₀ (Finset.univ.filter (fun k : Fin d ↦ k < k₀)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hle, Finset.sum_insert (by simp), Finset.sum_eq_zero (fun j hj ↦ by
      rw [hk₀_orth j (Finset.mem_filter.1 hj).2, mul_zero]), add_zero]
  have hbound : (ε n) ^ ((k₀ : ℕ) + 1) * M < (ε n) ^ (k₀ : ℕ) * (⟪y, F.basis k₀⟫ / 2) := by
    rw [pow_succ, mul_assoc]; exact mul_lt_mul_of_pos_left hεM_lt (pow_pos hε_pos _)
  have hpos : 0 < (ε n) ^ (k₀ : ℕ) * (⟪y, F.basis k₀⟫ / 2) :=
    mul_pos (pow_pos hε_pos _) (half_pos hk₀_pos)
  linarith [(abs_le.1 htail_le).1]

/-- Every flag halfspace `F` is the pointwise indicator limit of a sequence of closed origin
halfspaces `Metric.originHalfspace (u n)` with `u n : Metric.sphere (0 : E) 1`. -/
theorem exists_tendsto_originHalfspace_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (F : FlagHalfspace E) :
    ∃ u : ℕ → Metric.sphere (0 : E) 1,
      ∀ y : E, Tendsto (fun n ↦ (Metric.originHalfspace (u n : E)).indicator (1 : E → ℝ) y)
        atTop (𝓝 (F.toSet.indicator (1 : E → ℝ) y)) := by
  let d := Module.finrank ℝ E; let i₀ : Fin d := ⟨0, Module.finrank_pos⟩
  let ε : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)⁻¹
  let v : ℕ → E := fun n ↦ ∑ k : Fin d, (ε n) ^ (k : ℕ) • F.basis k
  have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n h0 ↦ by
    have hcoeff := congrArg (fun x ↦ ⟪x, F.basis i₀⟫) h0
    dsimp only [v] at hcoeff; rw [inner_zero_left, sum_inner] at hcoeff
    simp_rw [real_inner_smul_left, F.basis.inner_eq_ite] at hcoeff
    exact one_ne_zero ((by simp [i₀] :
      (∑ k : Fin d, ε n ^ (k : ℕ) * (if k = i₀ then 1 else 0)) = 1).symm.trans hcoeff)
  let u : ℕ → Metric.sphere (0 : E) 1 := fun n ↦
    ⟨‖v n‖⁻¹ • v n, mem_sphere_zero_iff_norm.2 (by
      have hvn : 0 < ‖v n‖ := norm_pos_iff.2 (hv_ne n)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne'])⟩
  refine ⟨u, fun y ↦ ?_⟩; by_cases hy0 : y = 0; · subst hy0; simp
  by_cases hy : y ∈ F.toSet
  · refine tendsto_const_nhds.congr'
      ((eventually_inner_pos_of_mem_flagHalfspace F hy0 hy).mono fun n hn ↦ ?_)
    have hmem : y ∈ Metric.originHalfspace (u n : E) := by
      rw [Metric.mem_originHalfspace, show (u n : E) = ‖v n‖⁻¹ • v n from rfl,
        real_inner_smul_right]; exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hn.le
    simp [hmem, hy]
  · have hny : -y ∈ F.toSet := (F.mem_iff_neg_notMem (neg_ne_zero.2 hy0)).2 (by simpa using hy)
    refine tendsto_const_nhds.congr'
      ((eventually_inner_pos_of_mem_flagHalfspace F (neg_ne_zero.2 hy0) hny).mono fun n hn ↦ ?_)
    have hnot : y ∉ Metric.originHalfspace (u n : E) := by
      rw [Metric.mem_originHalfspace, show (u n : E) = ‖v n‖⁻¹ • v n from rfl,
        real_inner_smul_right, not_le]; rw [inner_neg_left, neg_pos] at hn
      exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (hv_ne n))) hn
    simp [hnot, hy]

end Approximation

end FlagHalfspace

/-! ### 4. Pokorný--Laketa--Nagy Attainment Theorems -/

section PokornyLaketaNagy

private lemma sphere_sub_inner_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u₀ u : Metric.sphere (0 : V) 1) :
    (u : V) - ⟪(u : V), (u₀ : V)⟫ • (u₀ : V) ∈ (ℝ ∙ (u₀ : V))ᗮ ∧
      ‖(u : V) - ⟪(u : V), (u₀ : V)⟫ • (u₀ : V)‖ ^ 2 = 1 - ⟪(u : V), (u₀ : V)⟫ ^ 2 := by
  have hu₀ : ⟪(u₀ : V), (u₀ : V)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow]
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, hu₀, real_inner_comm, mul_one, sub_self]
  · rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_eq_of_mem_sphere u₀, norm_eq_of_mem_sphere u]; ring

private lemma sphere_sub_inner_smul_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u₀ u : Metric.sphere (0 : V) 1} (hne : u ≠ u₀) (hne_neg : u ≠ -u₀) :
    (u : V) - ⟪(u : V), (u₀ : V)⟫ • (u₀ : V) ≠ 0 := fun h0 ↦ by
  have hnorm : 1 - ⟪(u : V), (u₀ : V)⟫ ^ 2 = 0 := by
    simpa [h0] using (sphere_sub_inner_smul u₀ u).2.symm
  rcases sq_eq_one_iff.1 (by linarith : ⟪(u : V), (u₀ : V)⟫ ^ 2 = 1) with h1 | hneg1
  · exact hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere u₀)).1 h1))
  · refine hne_neg (Subtype.ext ?_); rw [coe_neg_sphere]
    have hneg_norm : ‖-(u₀ : V)‖ = 1 := by rw [norm_neg, norm_eq_of_mem_sphere u₀]
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u) hneg_norm).1
      (by rw [inner_neg_right, hneg1, neg_neg])

private lemma eventually_ne_neg_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℕ → Metric.sphere (0 : V) 1} {u₀ : Metric.sphere (0 : V) 1}
    (hu : Tendsto u atTop (𝓝 u₀)) : ∀ᶠ n in atTop, u n ≠ -u₀ := by
  have hdist : dist u₀ (-u₀) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_neg_sphere, sub_neg_eq_add, ← two_smul ℝ,
      norm_smul, Real.norm_of_nonneg zero_le_two, norm_eq_of_mem_sphere u₀, mul_one]
  filter_upwards [(Metric.tendsto_nhds.1 hu) 1 zero_lt_one] with n hn hneg
  rw [hneg, dist_comm, hdist] at hn; linarith

private noncomputable def FlagHalfspace.prepend {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (hd : Module.finrank ℝ V = d + 1)
    (u₀ : Metric.sphere (0 : V) 1) (F' : FlagHalfspace (ℝ ∙ (u₀ : V))ᗮ) : FlagHalfspace V where
  basis := by
    classical
    let H₀ := (ℝ ∙ (u₀ : V))ᗮ
    have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
    have : Fact (Module.finrank ℝ V = d + 1) := ⟨hd⟩
    let b' : OrthonormalBasis (Fin d) ℝ H₀ := F'.basis.reindex
      (finCongr (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := V) (n := d) hu₀_ne))
    let v : Fin (d + 1) → V := Fin.cons (u₀ : V) fun j ↦ (b' j : V)
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]; intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [v, norm_eq_of_mem_sphere u₀]
      · simp [v, (Fin.succ_ne_zero j').symm,
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b' j').2]
      · simp [v, Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b' i').2]
      · simp [v, show ⟪(b' i' : V), (b' j' : V)⟫ = ⟪b' i', b' j'⟫ from rfl, b'.inner_eq_ite]
    let bas := basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent (by simp [hd])
    exact (bas.toOrthonormalBasis (by
      rwa [coe_basisOfLinearIndependentOfCardEqFinrank])).reindex (finCongr hd.symm)

private lemma FlagHalfspace.prepend_toSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (hd : Module.finrank ℝ V = d + 1)
    (u₀ : Metric.sphere (0 : V) 1) (F' : FlagHalfspace (ℝ ∙ (u₀ : V))ᗮ) :
    (FlagHalfspace.prepend hd u₀ F').toSet =
      Metric.openOriginHalfspace (u₀ : V) ∪ Subtype.val '' F'.toSet := by
  classical
  let H₀ := (ℝ ∙ (u₀ : V))ᗮ
  have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
  have : Fact (Module.finrank ℝ V = d + 1) := ⟨hd⟩
  let e := Fin.castOrderIso hd
  let e' := Fin.castOrderIso
    (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := V) (n := d) hu₀_ne)
  have hb0 : (FlagHalfspace.prepend hd u₀ F').basis (e.symm 0) = (u₀ : V) := by
    simp [FlagHalfspace.prepend, e]
  have hbs : ∀ j : Fin (Module.finrank ℝ H₀),
      (FlagHalfspace.prepend hd u₀ F').basis (e.symm (e' j).succ) = ((F'.basis j : H₀) : V) :=
    fun j ↦ by simp [FlagHalfspace.prepend, e, e', H₀]
  ext y; rw [FlagHalfspace.mem_toSet, Set.mem_union, Metric.mem_openOriginHalfspace, Set.mem_image]
  constructor
  · rintro (rfl | ⟨k, hk_orth, hk_pos⟩); · exact Or.inr ⟨0, F'.zero_mem, rfl⟩
    rcases Fin.eq_zero_or_eq_succ (e k) with h0 | ⟨j, hj⟩
    · rw [show k = e.symm 0 by rw [← e.symm_apply_apply k, h0], hb0] at hk_pos
      exact Or.inl hk_pos
    · have h0lt : e.symm 0 < k := by
        rw [← e.lt_iff_lt, e.apply_symm_apply, hj]; exact Fin.succ_pos j
      have hyH : y ∈ H₀ := Submodule.mem_orthogonal_singleton_iff_inner_left.2
        (by simpa [hb0] using hk_orth (e.symm 0) h0lt)
      refine Or.inr ⟨⟨y, hyH⟩, Or.inr ⟨e'.symm j, fun i hi ↦ ?_, ?_⟩, rfl⟩
      · have hlt : e.symm (e' i).succ < k := by
          rw [← e.lt_iff_lt, e.apply_symm_apply, hj, Fin.succ_lt_succ_iff]
          exact e'.lt_iff_lt.1 (by simpa using hi)
        simpa [hbs i] using hk_orth (e.symm (e' i).succ) hlt
      · have hkm : e.symm (e' (e'.symm j)).succ = k := by
          rw [e'.apply_symm_apply, ← hj, e.symm_apply_apply]
        rw [← hkm, hbs (e'.symm j)] at hk_pos; exact hk_pos
  · rintro (hy | ⟨y', hy', rfl⟩)
    · exact Or.inr ⟨e.symm 0, fun j hj ↦ by
        rw [← e.lt_iff_lt, e.apply_symm_apply] at hj; exact absurd hj (Fin.not_lt_zero _),
        by simpa [hb0] using hy⟩
    · rcases hy' with hy0 | ⟨m, hm_orth, hm_pos⟩; · exact Or.inl (by simp [hy0])
      have hyu : ⟪(y' : V), (u₀ : V)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 y'.2
      refine Or.inr ⟨e.symm (e' m).succ, fun j hj ↦ ?_, by simpa [hbs m] using hm_pos⟩
      rcases Fin.eq_zero_or_eq_succ (e j) with h0 | ⟨i, hi⟩
      · simpa [show j = e.symm 0 by rw [← e.symm_apply_apply j, h0], hb0] using hyu
      · have hij : e'.symm i < m := by
          rw [← e.lt_iff_lt, e.apply_symm_apply, hi, Fin.succ_lt_succ_iff] at hj
          exact e'.symm_apply_lt.2 hj
        rw [show j = e.symm (e' (e'.symm i)).succ by
          rw [← e.symm_apply_apply j, hi, e'.apply_symm_apply], hbs (e'.symm i)]
        exact hm_orth (e'.symm i) hij

private lemma FlagHalfspace.disjoint_openOriginHalfspace_coe_prepend {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u₀ : Metric.sphere (0 : V) 1) (F' : FlagHalfspace (ℝ ∙ (u₀ : V))ᗮ) :
    Disjoint (Metric.openOriginHalfspace (u₀ : V)) (Subtype.val '' F'.toSet) := by
  rw [Set.disjoint_left]; rintro y hy ⟨y', _, rfl⟩
  have hy0 : ⟪(y' : V), (u₀ : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 y'.2
  rw [Metric.mem_openOriginHalfspace, hy0] at hy; exact lt_irrefl 0 hy

private lemma tendsto_measureReal_of_tendsto_indicator {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] (μ : Measure α) [IsFiniteMeasure μ] (g : α → E) (hg : Measurable g)
    {S : ℕ → Set E} (hS : ∀ n, MeasurableSet (S n)) {T : Set E} (hT : MeasurableSet T)
    (htend : ∀ y : E, Tendsto (fun n ↦ (S n).indicator (1 : E → ℝ) y) atTop
      (𝓝 (T.indicator (1 : E → ℝ) y))) :
    Tendsto (fun n ↦ μ.real {y : α | g y ∈ S n}) atTop (𝓝 (μ.real {y : α | g y ∈ T})) := by
  have heq : ∀ U : Set E, MeasurableSet U →
      μ.real {y : α | g y ∈ U} = ∫ y : α, U.indicator (1 : E → ℝ) (g y) ∂μ := fun U hU ↦ by
    change μ.real (g ⁻¹' U) = _; rw [← integral_indicator_one (hU.preimage hg)]; rfl
  simp_rw [fun n ↦ heq (S n) (hS n), heq T hT]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ae_of_all μ fun y ↦ by by_cases hy : g y ∈ S n <;> simp [hy])
    (ae_of_all μ fun y ↦ htend (g y))
  have hind : (fun y : α ↦ (S n).indicator (1 : E → ℝ) (g y)) =
      {y : α | g y ∈ S n}.indicator (1 : α → ℝ) := by ext y; by_cases hy : g y ∈ S n <;> simp [hy]
  rw [hind]; exact (measurable_const.indicator ((hS n).preimage hg)).aestronglyMeasurable

private lemma tendsto_measureReal_originHalfspace_sdiff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsFiniteMeasure ν] {u : ℕ → Metric.sphere (0 : V) 1}
    {u₀ : Metric.sphere (0 : V) 1} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ ν.real (Metric.originHalfspace (u n : V) \ (ℝ ∙ (u₀ : V))ᗮ))
      atTop (𝓝 (ν.real (Metric.openOriginHalfspace (u₀ : V)))) := by
  let H₀ : Set V := ((ℝ ∙ (u₀ : V))ᗮ : Set V)
  have hH₀_meas : MeasurableSet H₀ := (ℝ ∙ (u₀ : V))ᗮ.isClosed_of_finiteDimensional.measurableSet
  refine tendsto_measureReal_of_tendsto_indicator ν id measurable_id
    (fun n ↦ (Metric.measurableSet_originHalfspace _).diff hH₀_meas)
    (Metric.measurableSet_openOriginHalfspace _) fun y ↦ ?_
  have hinner : Tendsto (fun n ↦ ⟪y, (u n : V)⟫) atTop (𝓝 ⟪y, (u₀ : V)⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu)
  by_cases hyH : y ∈ H₀
  · have hnot : y ∉ Metric.openOriginHalfspace (u₀ : V) := fun h ↦ by
      rw [Metric.mem_openOriginHalfspace,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 hyH] at h; exact lt_irrefl 0 h
    simp [hyH, hnot]
  · have hne : ⟪y, (u₀ : V)⟫ ≠ 0 :=
      fun h0 ↦ hyH (Submodule.mem_orthogonal_singleton_iff_inner_left.2 h0)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine tendsto_const_nhds.congr' ((hinner.eventually (Iio_mem_nhds hlt)).mono fun n hn ↦ ?_)
      have h1 : y ∉ Metric.originHalfspace (u n : V) \ H₀ :=
        fun h ↦ not_le_of_gt hn (Metric.mem_originHalfspace.1 h.1)
      have h2 : y ∉ Metric.openOriginHalfspace (u₀ : V) :=
        fun h ↦ lt_asymm hlt (Metric.mem_openOriginHalfspace.1 h)
      simp [h1, h2]
    · refine tendsto_const_nhds.congr' ((hinner.eventually (Ioi_mem_nhds hgt)).mono fun n hn ↦ ?_)
      have h1 : y ∈ Metric.originHalfspace (u n : V) \ H₀ :=
        ⟨Metric.mem_originHalfspace.2 hn.le, hyH⟩
      have h2 : y ∈ Metric.openOriginHalfspace (u₀ : V) := Metric.mem_openOriginHalfspace.2 hgt
      simp [h1, h2]

private lemma measureReal_originHalfspace_eq_add_comap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsFiniteMeasure ν] (u₀ u : Metric.sphere (0 : V) 1)
    (hne : u ≠ u₀) (hne_neg : u ≠ -u₀) :
    let H₀ := (ℝ ∙ (u₀ : V))ᗮ
    let w : H₀ := ⟨(u : V) - ⟪(u : V), (u₀ : V)⟫ • (u₀ : V), (sphere_sub_inner_smul u₀ u).1⟩
    let v : Metric.sphere (0 : H₀) 1 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 (fun h0 ↦
        sphere_sub_inner_smul_ne_zero hne hne_neg (congrArg Subtype.val h0))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le), inv_mul_cancel₀ hwn.ne'])⟩
    ν.real (Metric.originHalfspace (u : V)) =
      ν.real (Metric.originHalfspace (u : V) \ (H₀ : Set V)) +
        (ν.comap Subtype.val).real (Metric.originHalfspace (v : H₀)) := by
  intro H₀ w v
  have hwn : 0 < ‖w‖ :=
    norm_pos_iff.2 fun h0 ↦ sphere_sub_inner_smul_ne_zero hne hne_neg (congrArg Subtype.val h0)
  have hH₀_meas : MeasurableSet (H₀ : Set V) := H₀.isClosed_of_finiteDimensional.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : H₀ → V) := MeasurableEmbedding.subtype_coe hH₀_meas
  have hinter : Metric.originHalfspace (u : V) ∩ (H₀ : Set V) =
      Subtype.val '' Metric.originHalfspace (v : H₀) := by
    ext y; simp only [Set.mem_inter_iff, Metric.mem_originHalfspace, SetLike.mem_coe, Set.mem_image]
    have hyw : ∀ hyH : y ∈ H₀, ⟪(⟨y, hyH⟩ : H₀), w⟫ = ⟪y, (u : V)⟫ := fun hyH ↦ by
      change ⟪y, (u : V) - ⟪(u : V), (u₀ : V)⟫ • (u₀ : V)⟫ = ⟪y, (u : V)⟫
      rw [inner_sub_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 hyH, mul_zero, sub_zero]
    constructor
    · rintro ⟨hyu, hyH⟩; refine ⟨⟨y, hyH⟩, ?_, rfl⟩
      change 0 ≤ ⟪(⟨y, hyH⟩ : H₀), ‖w‖⁻¹ • w⟫
      rw [real_inner_smul_right, hyw hyH]; exact mul_nonneg (inv_nonneg.2 hwn.le) hyu
    · rintro ⟨⟨y', hyH⟩, hyv, rfl⟩
      change 0 ≤ ⟪(⟨y', hyH⟩ : H₀), ‖w‖⁻¹ • w⟫ at hyv
      rw [real_inner_smul_right, hyw hyH] at hyv
      exact ⟨nonneg_of_mul_nonneg_right hyv (inv_pos.2 hwn), hyH⟩
  have hsplit := measureReal_inter_add_sdiff (μ := ν) (s := Metric.originHalfspace (u : V))
    hH₀_meas (measure_ne_top ν _)
  rw [← hsplit, add_comm, hinter]; simp only [measureReal_def, hemb.comap_apply]

private lemma exists_flagHalfspace_of_seq_limit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (hd : Module.finrank ℝ V = d + 1) (ν : Measure V) [IsFiniteMeasure ν]
    {u : ℕ → Metric.sphere (0 : V) 1} {u₀ : Metric.sphere (0 : V) 1} {α : ℝ}
    (hu_lim : Tendsto u atTop (𝓝 u₀))
    (hval_lim : Tendsto (fun n ↦ ν.real (Metric.originHalfspace (u n : V))) atTop (𝓝 α))
    (P : FlagHalfspace V → Prop)
    (h_const : ν.real (Metric.originHalfspace (u₀ : V)) = α → ∃ F : FlagHalfspace V,
      P F ∧ F.toSet ⊆ Metric.originHalfspace (u₀ : V))
    (h_step : ∀ (_hd_pos : 0 < d), (∀ᶠ n in atTop, u n ≠ u₀ ∧ u n ≠ -u₀) →
      ∃ F' : FlagHalfspace (ℝ ∙ (u₀ : V))ᗮ, P (FlagHalfspace.prepend hd u₀ F') ∧
        ∀ᶠ n in atTop, ν.real (Metric.originHalfspace (u n : V) \ ((ℝ ∙ (u₀ : V))ᗮ : Set V)) +
          (ν.comap Subtype.val).real F'.toSet ≤ ν.real (Metric.originHalfspace (u n : V))) :
    ∃ F : FlagHalfspace V, P F ∧ ν.real F.toSet ≤ α := by
  by_cases hfreq : ∃ᶠ n in atTop, u n = u₀
  · have hα_eq : ν.real (Metric.originHalfspace (u₀ : V)) = α :=
      (tendsto_nhds_unique_of_frequently_eq hval_lim (tendsto_const_nhds)
        (hfreq.mono fun n hn ↦ by rw [hn])).symm
    obtain ⟨F, hPF, hsub⟩ := h_const hα_eq; exact ⟨F, hPF, (measureReal_mono hsub).trans_eq hα_eq⟩
  · rw [Filter.not_frequently] at hfreq
    have hne := hfreq.and (eventually_ne_neg_of_tendsto hu_lim)
    let H₀ := (ℝ ∙ (u₀ : V))ᗮ
    have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
    have : Fact (Module.finrank ℝ V = d + 1) := ⟨hd⟩
    have hdimH : Module.finrank ℝ H₀ = d := Submodule.finrank_orthogonal_span_singleton hu₀_ne
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exfalso; have : Subsingleton H₀ := Module.finrank_zero_iff.1 hdimH
      obtain ⟨n, hn_ne, hn_neg⟩ := hne.exists
      exact sphere_sub_inner_smul_ne_zero hn_ne hn_neg (congrArg Subtype.val (Subsingleton.elim
        (⟨(u n : V) - ⟪(u n : V), (u₀ : V)⟫ • (u₀ : V),
          (sphere_sub_inner_smul u₀ (u n)).1⟩ : H₀) 0))
    · obtain ⟨F', hPF', hle_ev⟩ := h_step hd_pos hne
      have hemb : MeasurableEmbedding (Subtype.val : H₀ → V) :=
        MeasurableEmbedding.subtype_coe H₀.isClosed_of_finiteDimensional.measurableSet
      have hle_α := le_of_tendsto_of_tendsto
        ((tendsto_measureReal_originHalfspace_sdiff ν hu_lim).add tendsto_const_nhds)
        hval_lim hle_ev
      refine ⟨FlagHalfspace.prepend hd u₀ F', hPF', ?_⟩
      rw [FlagHalfspace.prepend_toSet hd u₀ F',
        measureReal_union (FlagHalfspace.disjoint_openOriginHalfspace_coe_prepend u₀ F')
          (hemb.measurableSet_image.2 F'.measurableSet_toSet),
        show ν.real (Subtype.val '' F'.toSet) = (ν.comap Subtype.val).real F'.toSet by
          rw [measureReal_def, measureReal_def, hemb.comap_apply]]
      exact hle_α

private lemma isFiniteMeasure_comap_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsFiniteMeasure ν] (H : Submodule ℝ V) :
    IsFiniteMeasure (ν.comap (Subtype.val : H → V)) :=
  ⟨by have hemb : MeasurableEmbedding (Subtype.val : H → V) :=
        MeasurableEmbedding.subtype_coe H.isClosed_of_finiteDimensional.measurableSet
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hemb.measurableSet_image.2 hs)
        _ MeasurableSet.univ]; exact measure_lt_top ν _⟩

private lemma exists_subseq_tendsto_iInf_sphere {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V]
    (ν : Measure V) {K : Set (Metric.sphere (0 : V) 1)} (hK_cpt : IsCompact K)
    (hK_ne : K.Nonempty) :
    ∃ (u : ℕ → K) (u₀ : Metric.sphere (0 : V) 1), u₀ ∈ K ∧
      Tendsto (fun n ↦ (u n : Metric.sphere (0 : V) 1)) atTop (𝓝 u₀) ∧
      Tendsto (fun n ↦ ν.real (Metric.originHalfspace ((u n : Metric.sphere (0 : V) 1) : V)))
        atTop (𝓝 (⨅ v : K, ν.real (Metric.originHalfspace (v.1 : V)))) := by
  classical
  have : Nonempty K := hK_ne.to_subtype
  let f : K → ℝ := fun v ↦ ν.real (Metric.originHalfspace (v.1 : V))
  obtain ⟨y, _, hy_lim, hy_mem⟩ := exists_seq_tendsto_sInf (Set.range_nonempty f)
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  choose u_raw hu_raw using fun n ↦ hy_mem n
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK_cpt.tendsto_subseq (x := fun n ↦ (u_raw n).1) fun n ↦ (u_raw n).2
  change Tendsto y atTop (𝓝 (⨅ v, f v)) at hy_lim
  exact ⟨fun n ↦ u_raw (φ n), u₀, hu₀_mem, hφ_lim,
    (hy_lim.congr fun n ↦ (hu_raw n).symm).comp hφ_mono.tendsto_atTop⟩

private lemma exists_flagHalfspace_measureReal_le_iInf_aux :
    ∀ (d : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V], Module.finrank ℝ V = d + 1 →
      ∀ (ν : Measure V) [IsFiniteMeasure ν], ∃ F : FlagHalfspace V,
        ν.real F.toSet ≤ ⨅ u : Metric.sphere (0 : V) 1, ν.real (Metric.originHalfspace (u : V))
  | d, V, _, _, _, _, _, hd, ν, _ => by
    classical
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hd
    have hS_ne : (Set.univ : Set (Metric.sphere (0 : V) 1)).Nonempty :=
      let ⟨u⟩ := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype; ⟨u, Set.mem_univ u⟩
    obtain ⟨u, u₀, _, hu_lim, hval_lim⟩ := exists_subseq_tendsto_iInf_sphere ν isCompact_univ hS_ne
    have hinf_eq : (⨅ v : (Set.univ : Set (Metric.sphere (0 : V) 1)),
          ν.real (Metric.originHalfspace (v.1 : V))) =
        ⨅ v : Metric.sphere (0 : V) 1, ν.real (Metric.originHalfspace (v : V)) :=
      (Equiv.Set.univ (Metric.sphere (0 : V) 1)).iInf_congr fun _ ↦ rfl
    rw [hinf_eq] at hval_lim
    have ⟨F, _, hF⟩ := exists_flagHalfspace_of_seq_limit hd ν hu_lim hval_lim (fun _ ↦ True)
      (fun _ ↦ ⟨FlagHalfspace.ofUnitVector u₀, trivial,
        FlagHalfspace.ofUnitVector_subset_originHalfspace u₀⟩)
      (fun hd_pos hne ↦ by
        let H₀ := (ℝ ∙ (u₀ : V))ᗮ
        have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by
          have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
        have : Fact (Module.finrank ℝ V = d + 1) := ⟨hd⟩
        have hdimH : Module.finrank ℝ H₀ = d := Submodule.finrank_orthogonal_span_singleton hu₀_ne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        have : IsFiniteMeasure (ν.comap (Subtype.val : H₀ → V)) :=
          isFiniteMeasure_comap_submodule ν H₀
        obtain ⟨F', hF'⟩ := exists_flagHalfspace_measureReal_le_iInf_aux k (hdimH.trans hk)
          (ν.comap (Subtype.val : H₀ → V))
        refine ⟨F', trivial, hne.mono fun n ⟨hn_ne, hn_neg⟩ ↦ ?_⟩
        rw [measureReal_originHalfspace_eq_add_comap ν u₀ (u n).1 hn_ne hn_neg]
        exact add_le_add le_rfl (hF'.trans (ciInf_le (f := fun v : Metric.sphere (0 : H₀) 1 ↦
          (ν.comap (Subtype.val : H₀ → V)).real (Metric.originHalfspace (v : H₀)))
          ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ _)))
    exact ⟨F, hF⟩

private lemma exists_flagHalfspace_measureReal_le_iInf_mem_aux :
    ∀ (d : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V], Module.finrank ℝ V = d + 1 →
      ∀ (ν : Measure V) [IsFiniteMeasure ν] (x : Metric.sphere (0 : V) 1),
      ∃ F : FlagHalfspace V, (x : V) ∈ F.toSet ∧ ν.real F.toSet ≤
        ⨅ u : {u : Metric.sphere (0 : V) 1 // (x : V) ∈ Metric.originHalfspace (u : V)},
          ν.real (Metric.originHalfspace (u.1 : V))
  | d, V, _, _, _, _, _, hd, ν, _, x => by
    classical
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hd
    let K : Set (Metric.sphere (0 : V) 1) := {u | (x : V) ∈ Metric.originHalfspace (u : V)}
    have hK_eq : K = Metric.closedSphericalCap (x : V) 0 := by
      ext v; simp [K, Metric.mem_closedSphericalCap, Metric.mem_originHalfspace, real_inner_comm]
    have hx_mem_K : x ∈ K := by
      dsimp only [K]; rw [Set.mem_ofPred_eq, Metric.mem_originHalfspace, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x]; norm_num
    obtain ⟨u, u₀, hu₀_mem, hu_lim, hval_lim⟩ := exists_subseq_tendsto_iInf_sphere ν
      (hK_eq ▸ Metric.isCompact_closedSphericalCap (x : V) 0) ⟨x, hx_mem_K⟩
    let H₀ := (ℝ ∙ (u₀ : V))ᗮ
    have hu₀_ne : (u₀ : V) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
    have : Fact (Module.finrank ℝ V = d + 1) := ⟨hd⟩
    have hdimH : Module.finrank ℝ H₀ = d := Submodule.finrank_orthogonal_span_singleton hu₀_ne
    have : IsFiniteMeasure (ν.comap (Subtype.val : H₀ → V)) := isFiniteMeasure_comap_submodule ν H₀
    rcases lt_or_eq_of_le (Metric.mem_originHalfspace.1 hu₀_mem) with hx_pos | hx_zero
    · refine exists_flagHalfspace_of_seq_limit hd ν hu_lim hval_lim (fun F ↦ (x : V) ∈ F.toSet)
        (fun _ ↦ ⟨FlagHalfspace.ofUnitVector u₀, Or.inr ⟨⟨0, Module.finrank_pos⟩,
          fun j hj ↦ absurd hj (Nat.not_lt_zero j.1),
          by simpa [FlagHalfspace.basis_ofUnitVector_zero] using hx_pos⟩,
          FlagHalfspace.ofUnitVector_subset_originHalfspace u₀⟩)
        (fun hd_pos hne ↦ by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
          obtain ⟨F', hF'⟩ := exists_flagHalfspace_measureReal_le_iInf_aux k (hdimH.trans hk)
            (ν.comap (Subtype.val : H₀ → V))
          refine ⟨F', ?_, hne.mono fun n ⟨hn_ne, hn_neg⟩ ↦ ?_⟩
          · rw [FlagHalfspace.prepend_toSet hd u₀ F']
            exact Or.inl (Metric.mem_openOriginHalfspace.2 hx_pos)
          · rw [measureReal_originHalfspace_eq_add_comap ν u₀ (u n).1 hn_ne hn_neg]
            exact add_le_add le_rfl (hF'.trans (ciInf_le (f := fun v : Metric.sphere (0 : H₀) 1 ↦
              (ν.comap (Subtype.val : H₀ → V)).real (Metric.originHalfspace (v : H₀)))
              ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ _)))
    · have hxH : (x : V) ∈ H₀ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx_zero.symm
      let x' : Metric.sphere (0 : H₀) 1 := ⟨⟨(x : V), hxH⟩, mem_sphere_zero_iff_norm.2
        (by rw [← Submodule.norm_coe, Submodule.coe_mk, norm_eq_of_mem_sphere x])⟩
      refine exists_flagHalfspace_of_seq_limit hd ν hu_lim hval_lim (fun F ↦ (x : V) ∈ F.toSet)
        (fun _ ↦ by
          have hd_pos : 0 < d := by
            by_contra hd0
            have : Subsingleton H₀ :=
              Module.finrank_zero_iff.1 (hdimH.trans (Nat.eq_zero_of_not_pos hd0))
            have h1 := norm_eq_of_mem_sphere x'; simp [Subsingleton.elim (x' : H₀) 0] at h1
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
          have : Nontrivial H₀ := Module.nontrivial_of_finrank_eq_succ (hdimH.trans hk)
          refine ⟨FlagHalfspace.prepend hd u₀ (FlagHalfspace.ofUnitVector x'), ?_, ?_⟩
          · rw [FlagHalfspace.prepend_toSet hd u₀]
            refine Or.inr ⟨(x' : H₀), Or.inr ⟨⟨0, Module.finrank_pos⟩,
              fun j hj ↦ absurd hj (Nat.not_lt_zero j.1), ?_⟩, rfl⟩
            rw [FlagHalfspace.basis_ofUnitVector_zero, real_inner_self_eq_norm_sq,
              norm_eq_of_mem_sphere x']; norm_num
          · rw [FlagHalfspace.prepend_toSet hd u₀]
            exact Set.union_subset (Metric.openOriginHalfspace_subset_originHalfspace _)
              fun _ ⟨y', _, hy'⟩ ↦ hy' ▸ Metric.mem_originHalfspace.2
                (Submodule.mem_orthogonal_singleton_iff_inner_left.1 y'.2).ge)
        (fun hd_pos hne ↦ by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
          obtain ⟨F', hxF', hF'⟩ := exists_flagHalfspace_measureReal_le_iInf_mem_aux k
            (hdimH.trans hk) (ν.comap (Subtype.val : H₀ → V)) x'
          refine ⟨F', ?_, hne.mono fun n ⟨hn_ne, hn_neg⟩ ↦ ?_⟩
          · rw [FlagHalfspace.prepend_toSet hd u₀ F']; exact Or.inr ⟨(x' : H₀), hxF', rfl⟩
          · rw [measureReal_originHalfspace_eq_add_comap ν u₀ (u n).1 hn_ne hn_neg]
            let w : H₀ := ⟨((u n).1 : V) - ⟪((u n).1 : V), (u₀ : V)⟫ • (u₀ : V),
              (sphere_sub_inner_smul u₀ (u n).1).1⟩
            have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦
              sphere_sub_inner_smul_ne_zero hn_ne hn_neg (congrArg Subtype.val h0)
            let v : Metric.sphere (0 : H₀) 1 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le),
                      inv_mul_cancel₀ hwn.ne'])⟩
            have hv_mem : (x' : H₀) ∈ Metric.originHalfspace (v : H₀) := by
              rw [Metric.mem_originHalfspace]; change 0 ≤ ⟪(x' : H₀), ‖w‖⁻¹ • w⟫
              rw [real_inner_smul_right, show ⟪(x' : H₀), w⟫ = ⟪(x : V), ((u n).1 : V)⟫ by
                change ⟪(x : V), ((u n).1 : V) - ⟪((u n).1 : V), (u₀ : V)⟫ • (u₀ : V)⟫ = _
                rw [inner_sub_right, real_inner_smul_right, hx_zero.symm, mul_zero, sub_zero]]
              exact mul_nonneg (inv_nonneg.2 hwn.le) (Metric.mem_originHalfspace.1 (u n).2)
            exact add_le_add le_rfl (hF'.trans (ciInf_le (f := fun v' :
              {v : Metric.sphere (0 : H₀) 1 // (x' : H₀) ∈ Metric.originHalfspace (v : H₀)} ↦
                (ν.comap (Subtype.val : H₀ → V)).real (Metric.originHalfspace (v'.1 : H₀)))
              ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ ⟨v, hv_mem⟩)))

private lemma map_subtype_measureReal_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure (Metric.sphere (0 : E) 1)) {S : Set E} (hS : MeasurableSet S) :
    (μ.map Subtype.val).real S = μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ S} := by
  rw [measureReal_def, Measure.map_apply continuous_subtype_val.measurable hS, measureReal_def]; rfl

private lemma isEmpty_sphere_of_not_nontrivial {E : Type*} [NormedAddCommGroup E]
    (hE : ¬ Nontrivial E) : IsEmpty (Metric.sphere (0 : E) 1) := by
  rw [not_nontrivial_iff_subsingleton] at hE
  exact ⟨fun x ↦ by have h1 := norm_eq_of_mem_sphere x; simp [Subsingleton.elim (x : E) 0] at h1⟩

/-- **Pokorný--Laketa--Nagy Attainment Theorem (Unconditional Infimum Equality)**: for any
finite Borel measure `μ` on `Metric.sphere (0 : E) 1`, the infimum of `μ.real` over flag
halfspaces equals the infimum of `μ.real` over closed origin halfspaces. -/
theorem iInf_flagHalfspace_measureReal_eq_iInf_originHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    (⨅ G : FlagHalfspace E, μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.toSet}) =
      ⨅ u : Metric.sphere (0 : E) 1,
        μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u : E)} := by
  by_cases hE : Nontrivial E
  · have : Nonempty (FlagHalfspace E) := ⟨⟨stdOrthonormalBasis ℝ E⟩⟩
    have : Nonempty (Metric.sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    refine le_antisymm ?_ (le_ciInf fun G ↦ ?_)
    · refine le_ciInf fun u ↦ le_trans (ciInf_le
        ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ (FlagHalfspace.ofUnitVector u)) ?_
      exact measureReal_mono fun _ hy ↦ FlagHalfspace.ofUnitVector_subset_originHalfspace u hy
    · obtain ⟨u, hu⟩ := FlagHalfspace.exists_tendsto_originHalfspace_indicator G
      exact ge_of_tendsto (tendsto_measureReal_of_tendsto_indicator μ Subtype.val
        continuous_subtype_val.measurable (fun n ↦ Metric.measurableSet_originHalfspace _)
        G.measurableSet_toSet hu) (Eventually.of_forall fun n ↦
          ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ (u n))
  · have := isEmpty_sphere_of_not_nontrivial hE; simp [Set.eq_empty_of_isEmpty]

/-- **Pokorný--Laketa--Nagy Attainment Theorem (Unconditional Minimum)**: for any finite Borel
measure `μ` on `Metric.sphere (0 : E) 1`, there exists a flag halfspace `F` attaining the
minimum `μ.real` measure among all flag halfspaces. -/
theorem exists_flagHalfspace_measureReal_eq_iInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    ∃ F : FlagHalfspace E,
      μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} =
        ⨅ G : FlagHalfspace E, μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ G.toSet} := by
  by_cases hE : Nontrivial E
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
    have : IsFiniteMeasure (μ.map Subtype.val) := Measure.isFiniteMeasure_map μ Subtype.val
    obtain ⟨F, hF⟩ := exists_flagHalfspace_measureReal_le_iInf_aux d hd (μ.map Subtype.val)
    have hF_le : μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} ≤
        ⨅ u : Metric.sphere (0 : E) 1,
          μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u : E)} := by
      rw [← map_subtype_measureReal_eq μ F.measurableSet_toSet]; refine hF.trans_eq ?_
      congr 1; funext u; exact map_subtype_measureReal_eq μ (Metric.measurableSet_originHalfspace _)
    refine ⟨F, le_antisymm ?_ (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ F)⟩
    rwa [iInf_flagHalfspace_measureReal_eq_iInf_originHalfspace]
  · have := isEmpty_sphere_of_not_nontrivial hE
    exact ⟨⟨stdOrthonormalBasis ℝ E⟩, by simp [Set.eq_empty_of_isEmpty]⟩

/-- **Pokorný--Laketa--Nagy Attainment Theorem (Pointwise Angular Halfspace Depth Attainment)**:
for any finite Borel measure `μ` on `Metric.sphere (0 : E) 1` and any unit vector `x`, there exists
a flag halfspace `F` containing `(x : E)` whose `μ.real` mass equals the angular halfspace depth
infimum of `μ.real` over closed origin halfspaces containing `(x : E)`. -/
theorem exists_flagHalfspace_measureReal_eq_iInf_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] (x : Metric.sphere (0 : E) 1) :
    ∃ F : FlagHalfspace E, (x : E) ∈ F.toSet ∧
      μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} =
        ⨅ u : {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)},
          μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u.1 : E)} := by
  have hx_ne : (x : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere x; simp [h0] at h1
  have : Nontrivial E := ⟨⟨(x : E), 0, hx_ne⟩⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have : IsFiniteMeasure (μ.map Subtype.val) := Measure.isFiniteMeasure_map μ Subtype.val
  obtain ⟨F, hxF, hF⟩ := exists_flagHalfspace_measureReal_le_iInf_mem_aux d hd (μ.map Subtype.val) x
  have hF_le : μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ F.toSet} ≤
      ⨅ u : {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)},
        μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (u.1 : E)} := by
    rw [← map_subtype_measureReal_eq μ F.measurableSet_toSet]; refine hF.trans_eq ?_
    congr 1; funext u; exact map_subtype_measureReal_eq μ (Metric.measurableSet_originHalfspace _)
  refine ⟨F, hxF, le_antisymm hF_le ?_⟩
  obtain ⟨u, hu⟩ := FlagHalfspace.exists_tendsto_originHalfspace_indicator F
  have hev_mem : ∀ᶠ n in atTop, (x : E) ∈ Metric.originHalfspace (u n : E) := by
    have hlim_x := hu (x : E)
    rw [show F.toSet.indicator (1 : E → ℝ) (x : E) = 1 by simp [hxF]] at hlim_x
    filter_upwards [hlim_x.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    by_contra hnot; simp [hnot] at hn; linarith
  exact ge_of_tendsto (tendsto_measureReal_of_tendsto_indicator μ Subtype.val
    continuous_subtype_val.measurable (fun n ↦ Metric.measurableSet_originHalfspace _)
    F.measurableSet_toSet hu) (hev_mem.mono fun n hn ↦
      ciInf_le (f := fun v :
          {u : Metric.sphere (0 : E) 1 // (x : E) ∈ Metric.originHalfspace (u : E)} ↦
          μ.real {y : Metric.sphere (0 : E) 1 | (y : E) ∈ Metric.originHalfspace (v.1 : E)})
        ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ ⟨u n, hn⟩)

end PokornyLaketaNagy

end Convex

/-! ### 5. Concrete Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace Metric

/-- Positive witness: `Metric.originHalfspace (1, 0)` in `EuclideanSpace ℝ (Fin 2)` is a
generalized halfspace. -/
theorem isGeneralizedHalfspace_originHalfspace_east_euclideanFinTwo :
    IsGeneralizedHalfspace (originHalfspace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
  isGeneralizedHalfspace_originHalfspace _

/-- Negative witness: `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is not a generalized
halfspace. -/
theorem not_isGeneralizedHalfspace_closedBall_euclideanFinTwo :
    ¬ IsGeneralizedHalfspace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isGeneralizedHalfspace_iff_exists_inner_le]; rintro ⟨v, a, heq⟩
  let east : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h0 : a ≤ 0 := by
    have hm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
    simpa [heq] using hm
  rcases le_total 0 ⟪east, v⟫ with hv | hv
  · have hm : (2 : ℝ) • east ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [heq, Set.mem_ofPred_eq, real_inner_smul_left]; exact h0.trans (mul_nonneg zero_le_two hv)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two,
      show ‖east‖ = 1 by simp [east]] at hm; linarith
  · have hm : (-2 : ℝ) • east ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [heq, Set.mem_ofPred_eq, real_inner_smul_left]
      exact h0.trans (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hv)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      show ‖east‖ = 1 by simp [east], mul_one] at hm; norm_num at hm

/-- Positive witness: `Metric.openHemisphere (0, 1)` in `EuclideanSpace ℝ (Fin 2)` is spherically
convex. -/
theorem isSphericalConvex_openHemisphere_north_euclideanFinTwo :
    IsSphericalConvex (openHemisphere (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
  isSphericalConvex_openHemisphere _

/-- Negative witness: `Metric.closedHemisphere (0, 1)` in `EuclideanSpace ℝ (Fin 2)` is not
spherically convex. -/
theorem not_isSphericalConvex_closedHemisphere_north_euclideanFinTwo :
    ¬ IsSphericalConvex (closedHemisphere (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
  intro hconv
  let e : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have he : e ∈ closedHemisphere (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    simp [mem_closedHemisphere, e, EuclideanSpace.inner_single_right]
  have hne : -e ∈ closedHemisphere (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    simp [mem_closedHemisphere, e, EuclideanSpace.inner_single_right]
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      posRadialCone (Subtype.val ''
        closedHemisphere (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
    simpa [coe_neg_sphere, smul_neg] using (isSphericalConvex_iff.1 hconv)
      (coe_mem_posRadialCone_iff.2 he) (coe_mem_posRadialCone_iff.2 hne)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  exact zero_notMem_posRadialCone (fun h0img ↦ by
    obtain ⟨u, _, hu0⟩ := (Set.mem_image _ _ _).1 h0img
    have h1 := norm_eq_of_mem_sphere u; simp [hu0] at h1) h0

/-- Negative witness: `Set.univ` on the unit circle in `EuclideanSpace ℝ (Fin 2)` is not
spherically convex. -/
theorem not_isSphericalConvex_univ_euclideanFinTwo :
    ¬ IsSphericalConvex (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  not_isSphericalConvex_univ

end Metric

namespace Convex

/-- Donoho positive witness: `0` lies in the convex hull of `{(1, 0), (-1, 0)}` on the unit
circle, which covers the circle by closed origin halfspaces. -/
theorem zero_mem_convexHull_pair_euclideanFinTwo :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Subtype.val '' ({e, -e} :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ u ∈ ({e, -e} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
          (x : EuclideanSpace ℝ (Fin 2)) ∈
            Metric.originHalfspace (u : EuclideanSpace ℝ (Fin 2)) := by
  intro e
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ
      (Subtype.val '' ({e, -e} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
    have h1 := subset_convexHull ℝ (Subtype.val '' ({e, -e} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) ⟨e, Or.inl rfl, rfl⟩
    have h2 := subset_convexHull ℝ (Subtype.val '' ({e, -e} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) ⟨-e, Or.inr rfl, rfl⟩
    simpa [coe_neg_sphere, smul_neg] using (convex_convexHull ℝ _) h1 h2
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, ((donoho_tfae (E := EuclideanSpace ℝ (Fin 2))
    (U := {e, -e}) (Or.inr (Set.toFinite _))).out 1 4).1 h0⟩

/-- Donoho negative witness: `0` does not lie in the convex hull of `{(1, 0), (0, 1)}`. -/
theorem zero_notMem_convexHull_east_north_euclideanFinTwo :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ
      (Subtype.val '' ({e, n} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  intro e n h0
  have hsub : Subtype.val '' ({e, n} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ⊆
      Metric.openOriginHalfspace ((e : EuclideanSpace ℝ (Fin 2)) + (n : _)) := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with rfl | rfl <;> simp [e, n, inner_add_right, EuclideanSpace.inner_single_right]
  have hlt := convexHull_min hsub (Metric.convex_openOriginHalfspace _) h0; simp at hlt

namespace FlagHalfspace

/-- Positive and negative membership witnesses on `EuclideanSpace ℝ (Fin 2)` for the standard
lexicographic flag halfspace. -/
theorem stdEuclideanFinTwo_mem_and_neg_notMem :
    let F : FlagHalfspace (EuclideanSpace ℝ (Fin 2)) :=
      ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr (by simp))⟩
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e ∈ F.toSet ∧ n ∈ F.toSet ∧ -e ∉ F.toSet ∧ -n ∉ F.toSet := by
  intro F e n
  have he : e ∈ F.toSet :=
    Or.inr ⟨⟨0, by simp⟩, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by simp [F, e]⟩
  have hn : n ∈ F.toSet := Or.inr ⟨⟨1, by simp⟩, fun j hj ↦ by
    have hj0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 hj)
    rw [hj0]; simp [F, n, EuclideanSpace.inner_single_right], by simp [F, n]⟩
  refine ⟨he, hn, (F.mem_iff_neg_notMem (fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; norm_num [e] at this)).1 he,
    (F.mem_iff_neg_notMem (fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; norm_num [n] at this)).1 hn⟩

end FlagHalfspace

/-- Positive attainment witness on `EuclideanSpace ℝ (Fin 2)` for the Dirac measure at `(1, 0)`. -/
theorem exists_dirac_flagHalfspace_measureReal_eq_iInf_euclideanFinTwo :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Measure.dirac e
    ∃ F : FlagHalfspace (EuclideanSpace ℝ (Fin 2)),
      μ.real {y | (y : EuclideanSpace ℝ (Fin 2)) ∈ F.toSet} = 0 ∧
        (⨅ G : FlagHalfspace (EuclideanSpace ℝ (Fin 2)),
          μ.real {y | (y : EuclideanSpace ℝ (Fin 2)) ∈ G.toSet}) = 0 := by
  intro e μ; let F : FlagHalfspace (EuclideanSpace ℝ (Fin 2)) := FlagHalfspace.ofUnitVector (-e)
  have : Nonempty (FlagHalfspace (EuclideanSpace ℝ (Fin 2))) := ⟨F⟩
  have hnot : (e : EuclideanSpace ℝ (Fin 2)) ∉ F.toSet := fun hmem ↦ by
    have hsub := FlagHalfspace.ofUnitVector_subset_originHalfspace (-e) hmem
    simp [Metric.mem_originHalfspace, coe_neg_sphere, e] at hsub; norm_num at hsub
  have hF0 : μ.real {y | (y : EuclideanSpace ℝ (Fin 2)) ∈ F.toSet} = 0 := by
    rw [measureReal_def]; change (Measure.dirac e (Subtype.val ⁻¹' F.toSet)).toReal = 0
    rw [Measure.dirac_apply' _ (F.measurableSet_toSet.preimage continuous_subtype_val.measurable),
      Set.indicator_of_notMem (by simpa using hnot)]; simp
  exact ⟨F, hF0, le_antisymm
    (hF0 ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩ F)
    (le_ciInf fun _ ↦ measureReal_nonneg)⟩

/-- Sharp non-attainment witness on `EuclideanSpace ℝ (Fin 2)`: no closed origin halfspace
containing `(1, 0)` has zero mass under `μ`, yet a flag halfspace containing `(1, 0)` attains
`0`. -/
theorem exists_measure_no_originHalfspace_attains_mem_euclideanFinTwo :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∃ (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      IsFiniteMeasure μ ∧
        (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (e : EuclideanSpace ℝ (Fin 2)) ∈ Metric.originHalfspace (u : EuclideanSpace ℝ (Fin 2)) →
            0 < μ.real {y | (y : EuclideanSpace ℝ (Fin 2)) ∈
              Metric.originHalfspace (u : EuclideanSpace ℝ (Fin 2))}) ∧
        (∃ F : FlagHalfspace (EuclideanSpace ℝ (Fin 2)),
          (e : EuclideanSpace ℝ (Fin 2)) ∈ F.toSet ∧
            μ.real {y | (y : EuclideanSpace ℝ (Fin 2)) ∈ F.toSet} = 0) := by
  intro e
  let east : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let north : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun n ↦
    ⟨WithLp.toLp 2 ![Real.cos (Real.pi / (n + 2 : ℝ)), Real.sin (Real.pi / (n + 2 : ℝ))], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Real.cos_sq_add_sin_sq]⟩
  let terms : ℕ → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun n ↦
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac (p n)
  let μ₁ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := Measure.sum terms
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := μ₁ + Measure.dirac (-e)
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [terms, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    have h2 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
    have hsum : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
      simp_rw [pow_succ']; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h2,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simp [hsum]⟩
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · intro u hu
    have hu0 : 0 ≤ (u : EuclideanSpace ℝ (Fin 2)) 0 := by
      simpa [Metric.mem_originHalfspace, e, EuclideanSpace.inner_single_left] using hu
    rcases eq_or_lt_of_le hu0 with hu0_eq | hu0_pos
    · have hne_mem :
          -e ∈ Subtype.val ⁻¹' Metric.originHalfspace (u : EuclideanSpace ℝ (Fin 2)) := by
        rw [Set.mem_preimage, Metric.mem_originHalfspace, coe_neg_sphere, inner_neg_left]
        simp [e, EuclideanSpace.inner_single_left, ← hu0_eq]
      have hge1 : (1 : ℝ≥0∞) ≤ μ (Subtype.val ⁻¹' Metric.originHalfspace (u : _)) := le_trans
        (by rw [Measure.dirac_apply' _ ((Metric.measurableSet_originHalfspace _).preimage
          continuous_subtype_val.measurable), Set.indicator_of_mem hne_mem]; simp)
        (le_add_self (a := Measure.dirac (-e) _) (b := μ₁ _))
      rw [measureReal_def]
      exact ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hge1).ne' (measure_ne_top μ _)
    · have harg : Tendsto (fun n : ℕ ↦ Real.pi / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim_p : Tendsto (fun n ↦ (p n : EuclideanSpace ℝ (Fin 2))) atTop (𝓝 east) := by
        have heq : east = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [east]
        rw [heq]; refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp
          (tendsto_pi_nhds.2 fun i ↦ ?_)
        fin_cases i
        · exact Real.cos_zero ▸ Real.continuous_cos.continuousAt.tendsto.comp harg
        · exact Real.sin_zero ▸ Real.continuous_sin.continuousAt.tendsto.comp harg
      have hu_pos : 0 < ⟪east, (u : EuclideanSpace ℝ (Fin 2))⟫ := by
        simpa [east, EuclideanSpace.inner_single_left] using hu0_pos
      obtain ⟨N, hN⟩ := eventually_atTop.1 (((continuous_id.inner continuous_const).continuousAt
        |>.tendsto.comp hlim_p).eventually (Ioi_mem_nhds hu_pos))
      have hpN : p N ∈ Subtype.val ⁻¹' Metric.originHalfspace (u : EuclideanSpace ℝ (Fin 2)) :=
        Metric.mem_originHalfspace.2 (hN N le_rfl).le
      have hge_pow : (2⁻¹ : ℝ≥0∞) ^ (N + 1) ≤ μ (Subtype.val ⁻¹' Metric.originHalfspace (u : _)) :=
        le_trans (le_trans (by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
          ((Metric.measurableSet_originHalfspace _).preimage continuous_subtype_val.measurable),
          Set.indicator_of_mem hpN, Pi.one_apply, mul_one]) (Measure.le_sum terms N _))
          (le_self_add (a := μ₁ _) (b := Measure.dirac (-e) _))
      rw [measureReal_def]
      exact ENNReal.toReal_pos (ENNReal.pow_pos (by norm_num) _ |>.trans_le hge_pow).ne'
        (measure_ne_top μ _)
  · let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![-north, east]
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [v, north, east, EuclideanSpace.inner_single_right]
    let bas := basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent (by simp)
    have hbas : (bas : Fin 2 → EuclideanSpace ℝ (Fin 2)) = v :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    let F : FlagHalfspace (EuclideanSpace ℝ (Fin 2)) :=
      ⟨(bas.toOrthonormalBasis (by rwa [hbas])).reindex (finCongr (by simp))⟩
    have hb0 : F.basis ⟨0, by simp⟩ = -north := by simp [F, hbas, v]
    have hb1 : F.basis ⟨1, by simp⟩ = east := by simp [F, hbas, v]
    have heast_mem : (e : EuclideanSpace ℝ (Fin 2)) ∈ F.toSet := Or.inr ⟨⟨1, by simp⟩,
      fun j hj ↦ by
        have hj0 : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 hj)
        rw [hj0, hb0]; simp [e, north, EuclideanSpace.inner_single_right],
      by rw [hb1]; simp [e, east]⟩
    have hne_notMem : (-e : EuclideanSpace ℝ (Fin 2)) ∉ F.toSet := fun hmem ↦
      (F.mem_iff_neg_notMem (fun h0 ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; norm_num [e] at this)).1
        heast_mem (by simpa [coe_neg_sphere] using hmem)
    have hp_notMem : ∀ n : ℕ, (p n : EuclideanSpace ℝ (Fin 2)) ∉ F.toSet := fun n hmem ↦ by
      have hp_sin : 0 < Real.sin (Real.pi / (n + 2 : ℝ)) := Real.sin_pos_of_pos_of_lt_pi
        (div_pos Real.pi_pos (by positivity)) (div_lt_self Real.pi_pos (by norm_cast; omega))
      have hneg : ⟪(p n : EuclideanSpace ℝ (Fin 2)), -north⟫ < 0 := by
        dsimp only [north]; rw [inner_neg_right, EuclideanSpace.inner_single_right]
        simpa [p] using hp_sin
      rcases hmem with h0 | ⟨k, hk_orth, hk_pos⟩
      · have h1 := norm_eq_of_mem_sphere (p n); simp [h0] at h1
      · by_cases hk0 : (k : ℕ) = 0
        · have hk_eq : k = ⟨0, by simp⟩ := Fin.ext hk0; rw [hk_eq, hb0] at hk_pos; linarith
        · have heq0 := hk_orth ⟨0, by simp⟩ (Nat.pos_of_ne_zero hk0); rw [hb0] at heq0; linarith
    have hm_pre :
        MeasurableSet ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) ⁻¹'
          F.toSet) := F.measurableSet_toSet.preimage continuous_subtype_val.measurable
    have hμ0 : μ (Subtype.val ⁻¹' F.toSet) = 0 := by
      change (μ₁ + Measure.dirac (-e)) _ = 0
      rw [add_apply, Measure.sum_apply _ hm_pre, Measure.dirac_apply' _ hm_pre,
        Set.indicator_of_notMem (by simpa using hne_notMem), add_zero]
      exact tsum_eq_zero_iff.2 fun n ↦ by
        dsimp only [terms]; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_pre,
          Set.indicator_of_notMem (by simpa using hp_notMem n), mul_zero]
    exact ⟨F, heast_mem, by rw [measureReal_def]; exact hμ0 ▸ ENNReal.toReal_zero⟩

end Convex
