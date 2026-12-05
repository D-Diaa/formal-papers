module

public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere
public import PaperLib.Geometry.HyperbolicPolyhedra.SurfaceTriangulation

/-!
# Epstein–Penner Convex Hulls, De Sitter Lifting, and Discrete Conformal Equivalence

Lorentzian and combinatorial geometry for Epstein–Penner convex-hull decompositions in Minkowski
space `ℝ × E`, de Sitter tangent-plane lifting into `ℝ × EuclideanSpace ℝ (Fin 3)`, discrete
conformal vertex scalings on `HyperbolicSurface.IdealTriangulation`, and local finiteness.

## Main declarations

- `HyperbolicSurface.epsteinPennerRaySet`, `HyperbolicSurface.epsteinPennerHull`,
  `HyperbolicSurface.epsteinPennerLightlikeBoundary`,
  `HyperbolicSurface.epsteinPennerTimelikeBoundary`: Epstein–Penner hull, light-like and time-like
  boundaries, 3-dimensionality, and unique timelike-ray intersection.
- `HyperbolicSurface.IsSupportingTimelikeNormal`, `HyperbolicSurface.supportingFace`,
  `HyperbolicSurface.triangleSupportingNormal`: supporting normals, supporting faces, Heron's
  timelike criterion, and unique supporting normal of a non-concentric triple.
- `HyperbolicSurface.deSitterLift`: de Sitter lifting `ℝ × ℝ² → ℝ × ℝ³`, half-space containment,
  signed-distance and geometric tangency/separation bridges, and common tangent-plane criteria.
- `HyperbolicSurface.IsVertexScaling`, `HyperbolicSurface.AreConformalOnTriangulation`,
  `HyperbolicSurface.upperLength_le_of_rho_ge`,
  `HyperbolicSurface.finite_edgeSets_of_rho_lower_bound`: discrete conformal equivalence,
  semi-ideal prism weight bridges, and local finiteness.
-/

@[expose] public section

open Set TauCeti TauCeti.Hyperboloid
open scoped InnerProductSpace

open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.Hyperboloid
namespace HyperbolicSurface

/-! ### Lorentzian cone and bilinear-form helpers -/

section LorentzHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma lorentzForm_add_left (u v w : ℝ × E) :
    lorentzForm (u + v) w = lorentzForm u w + lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_sub_left (u v w : ℝ × E) :
    lorentzForm (u - v) w = lorentzForm u w - lorentzForm v w := by simp [lorentzForm_apply]

private lemma lorentzForm_smul_left (c : ℝ) (u v : ℝ × E) :
    lorentzForm (c • u) v = c * lorentzForm u v := by simp [lorentzForm_apply]

private lemma lorentzForm_add_right (u v w : ℝ × E) :
    lorentzForm u (v + w) = lorentzForm u v + lorentzForm u w := map_add (lorentzForm u) v w

private lemma lorentzForm_smul_right (c : ℝ) (u v : ℝ × E) :
    lorentzForm u (c • v) = c * lorentzForm u v := by simp [lorentzForm_apply]

private lemma lorentzForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ × E) (w : ℝ × E) :
    lorentzForm (∑ i ∈ s, f i) w = ∑ i ∈ s, lorentzForm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lorentzForm_add_left, ih, Finset.sum_insert ha]

private lemma lorentzForm_sum_right {ι : Type*} (s : Finset ι) (u : ℝ × E) (f : ι → ℝ × E) :
    lorentzForm u (∑ i ∈ s, f i) = ∑ i ∈ s, lorentzForm u (f i) := map_sum (lorentzForm u) f s

/-- Positive scalar multiples preserve `TauCeti.futureCone E`. -/
theorem smul_mem_futureCone {c : ℝ} (hc : 0 < c) {v : ℝ × E} (hv : v ∈ futureCone E) :
    c • v ∈ futureCone E := by
  rw [mem_futureCone, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc]; exact mul_lt_mul_of_pos_left (mem_futureCone.mp hv) hc

/-- Every vector in `TauCeti.futureCone E` has strictly negative Lorentz self-pairing. -/
theorem lorentzForm_self_lt_zero_of_mem_futureCone {v : ℝ × E} (hv : v ∈ futureCone E) :
    lorentzForm v v < 0 := by linarith [minkowskiNormSq_pos hv, lorentzForm_self v]

/-- Any two vectors in `TauCeti.futureCone E` have strictly negative Lorentz pairing. -/
theorem lorentzForm_lt_zero_of_mem_futureCone {u v : ℝ × E} (hu : u ∈ futureCone E)
    (hv : v ∈ futureCone E) : lorentzForm u v < 0 := by
  rw [lorentzForm_apply]; nlinarith [mem_futureCone.mp hu, mem_futureCone.mp hv,
    real_inner_le_norm u.2 v.2, norm_nonneg u.2, norm_nonneg v.2]

/-- A timelike vector with negative pairing against `positiveLightCone E` lies in `futureCone E`. -/
theorem mem_futureCone_of_lorentzForm_self_neg {m l : ℝ × E} (hl : l ∈ positiveLightCone E)
    (hmm : lorentzForm m m < 0) (hml : lorentzForm m l < 0) : m ∈ futureCone E := by
  have hmink : ‖m.2‖ ^ 2 < m.1 ^ 2 := by linarith [lorentzForm_self m, minkowskiNormSq_def m]
  have hm1_pos : 0 < m.1 := by
    by_contra hle; push Not at hle
    have hlt : ‖m.2‖ < -m.1 := (sq_lt_sq₀ (norm_nonneg m.2) (by linarith)).mp (by linarith)
    have habs : |⟪m.2, l.2⟫_ℝ| ≤ ‖m.2‖ * l.1 := by
      simpa [norm_snd_eq_fst_of_mem_positiveLightCone hl] using abs_real_inner_le_norm m.2 l.2
    rw [lorentzForm_apply] at hml
    linarith [mul_lt_mul_of_pos_right hlt (time_pos_of_mem_positiveLightCone hl),
      neg_abs_le ⟪m.2, l.2⟫_ℝ]
  exact mem_futureCone.mpr ((sq_lt_sq₀ (norm_nonneg m.2) hm1_pos.le).mp hmink)

private lemma mem_hyperboloid_of_lorentzForm_neg {y l : ℝ × E} (hl : l ∈ positiveLightCone E)
    (hyy : lorentzForm y y = -1) (hyl : lorentzForm y l < 0) : y ∈ hyperboloid E :=
  mem_hyperboloid.mpr ⟨(norm_nonneg y.2).trans_lt
    (mem_futureCone.mp (mem_futureCone_of_lorentzForm_self_neg hl (by linarith) hyl)),
    by linarith [lorentzForm_self y]⟩

private lemma horocycleStep_mem_horosphere (x : hyperboloid E) {w l : ℝ × E}
    (hl : l ∈ positiveLightCone E) (hxl : lorentzForm (x : ℝ × E) l = -1) (hww : IsSpacelikeUnit w)
    (hxw : lorentzForm (x : ℝ × E) w = 0) (hwl : lorentzForm w l = 0) (s : ℝ) :
    ∃ y ∈ horosphere l, (y : ℝ × E) = (x : ℝ × E) + s • w + (s ^ 2 / 2) • l := by
  let yv : ℝ × E := (x : ℝ × E) + s • w + (s ^ 2 / 2) • l
  have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hl
  have hyl : lorentzForm yv l = -1 := by
    simp only [yv, lorentzForm_add_left, lorentzForm_smul_left, hxl, hwl, hll]; ring
  have hyy : lorentzForm yv yv = -1 := by
    have hlx : lorentzForm l (x : ℝ × E) = -1 := by rw [lorentzForm_comm, hxl]
    have hwx : lorentzForm w (x : ℝ × E) = 0 := by rw [lorentzForm_comm, hxw]
    have hlw : lorentzForm l w = 0 := by rw [lorentzForm_comm, hwl]
    simp only [yv, lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
      lorentzForm_smul_right, lorentzForm_self_eq_neg_one, isSpacelikeUnit_iff.mp hww, hxl, hlx,
      hll, hxw, hwx, hwl, hlw]; ring
  exact ⟨⟨yv, mem_hyperboloid_of_lorentzForm_neg hl hyy (by linarith)⟩, mem_horosphere.mpr hyl, rfl⟩

private lemma exists_unit_tangent_orthogonal (hdim : 2 ≤ Module.rank ℝ E) (p : hyperboloid E)
    (u : ℝ × E) :
    ∃ w : ℝ × E, IsSpacelikeUnit w ∧ lorentzForm (p : ℝ × E) w = 0 ∧ lorentzForm w u = 0 := by
  obtain ⟨e, he⟩ := (Module.le_rank_iff (R := ℝ) (M := E) (n := 2)).mp (by simpa using hdim)
  let φ : E →ₗ[ℝ] ℝ := (lorentzForm u).toLinearMap.comp (tangentLift p).toLinearMap
  have ⟨y, hy_ne, hy_ker⟩ : ∃ y : E, y ≠ 0 ∧ φ y = 0 := by
    by_cases h0 : φ (e 0) = 0; · exact ⟨e 0, he.ne_zero 0, h0⟩
    · refine ⟨φ (e 1) • e 0 - φ (e 0) • e 1, fun hsub ↦ h0 ?_,
        by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]⟩
      have hcomb : ∑ i : Fin 2, (![φ (e 1), -φ (e 0)] i) • e i = 0 := by
        rw [Fin.sum_univ_two]; simpa [sub_eq_add_neg, neg_smul] using hsub
      simpa using Fintype.linearIndependent_iff.mp he ![φ (e 1), -φ (e 0)] hcomb 1
  let v : tangent p := ⟨tangentLift p y, tangentLift_mem p y⟩
  have hv_pos : 0 < lorentzForm (v : ℝ × E) v := lorentzForm_self_pos p v
    fun hv0 ↦ hy_ne (by simpa [v] using congrArg (tangentEquiv p) hv0)
  have huv : lorentzForm u (v : ℝ × E) = 0 := hy_ker
  exact ⟨(Real.sqrt (lorentzForm (v : ℝ × E) v))⁻¹ • (v : ℝ × E),
    by rw [isSpacelikeUnit_iff, lorentzForm_smul_left, lorentzForm_smul_right, ← mul_assoc,
      ← mul_inv, ← sq, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne'],
    by rw [lorentzForm_smul_right, lorentzForm_eq_zero_of_mem_tangent p v.2, mul_zero],
    by rw [lorentzForm_smul_left, lorentzForm_comm (v : ℝ × E) u, huv, mul_zero]⟩
end LorentzHelpers

/-! ### Epstein–Penner convex hull and boundary decomposition -/

section EpsteinPennerHull
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- The **Epstein–Penner ray set** `{α • l | l ∈ L, 1 ≤ α}` generated by polar vectors `L`. -/
def epsteinPennerRaySet (L : Set (ℝ × E)) : Set (ℝ × E) :=
  {v | ∃ l ∈ L, ∃ α : ℝ, 1 ≤ α ∧ v = α • l}

lemma epsteinPennerRaySet_def (L : Set (ℝ × E)) :
    epsteinPennerRaySet L = {v | ∃ l ∈ L, ∃ α : ℝ, 1 ≤ α ∧ v = α • l} := rfl

@[simp, grind =] theorem mem_epsteinPennerRaySet {L : Set (ℝ × E)} {v : ℝ × E} :
    v ∈ epsteinPennerRaySet L ↔ ∃ l ∈ L, ∃ α : ℝ, 1 ≤ α ∧ v = α • l := Iff.rfl

/-- Every generator in `L` belongs to `epsteinPennerRaySet L`. -/
theorem subset_epsteinPennerRaySet (L : Set (ℝ × E)) : L ⊆ epsteinPennerRaySet L :=
  fun l hl ↦ ⟨l, hl, 1, le_rfl, (one_smul ℝ l).symm⟩

/-- Scaling by any `β ≥ 1` preserves `epsteinPennerRaySet L`. -/
theorem smul_mem_epsteinPennerRaySet {L : Set (ℝ × E)} {v : ℝ × E}
    (hv : v ∈ epsteinPennerRaySet L) {β : ℝ} (hβ : 1 ≤ β) : β • v ∈ epsteinPennerRaySet L :=
  let ⟨l, hl, α, hα, heq⟩ := hv
  ⟨l, hl, β * α, one_le_mul_of_one_le_of_one_le hβ hα, heq ▸ smul_smul β α l⟩
end EpsteinPennerHull

section EpsteinPennerConvex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- The **Epstein–Penner convex hull** `convexHull ℝ (epsteinPennerRaySet L)`. -/
def epsteinPennerHull (L : Set (ℝ × E)) : Set (ℝ × E) := convexHull ℝ (epsteinPennerRaySet L)

lemma epsteinPennerHull_def (L : Set (ℝ × E)) :
    epsteinPennerHull L = convexHull ℝ (epsteinPennerRaySet L) := rfl

/-- The Epstein–Penner hull is convex. -/
theorem convex_epsteinPennerHull (L : Set (ℝ × E)) : Convex ℝ (epsteinPennerHull L) :=
  convex_convexHull ℝ (epsteinPennerRaySet L)

/-- The ray set `epsteinPennerRaySet L` is contained in `epsteinPennerHull L`. -/
theorem epsteinPennerRaySet_subset_epsteinPennerHull (L : Set (ℝ × E)) :
    epsteinPennerRaySet L ⊆ epsteinPennerHull L := subset_convexHull ℝ (epsteinPennerRaySet L)

/-- The generating set `L` is contained in `epsteinPennerHull L`. -/
theorem subset_epsteinPennerHull (L : Set (ℝ × E)) : L ⊆ epsteinPennerHull L :=
  (subset_epsteinPennerRaySet L).trans (epsteinPennerRaySet_subset_epsteinPennerHull L)

/-- Scaling by any `β ≥ 1` preserves `epsteinPennerHull L`. -/
theorem smul_mem_epsteinPennerHull {L : Set (ℝ × E)} {v : ℝ × E}
    (hv : v ∈ epsteinPennerHull L) {β : ℝ} (hβ : 1 ≤ β) : β • v ∈ epsteinPennerHull L := by
  let f : (ℝ × E) →ₗ[ℝ] (ℝ × E) := LinearMap.lsmul ℝ (ℝ × E) β
  have hmem : f v ∈ f '' convexHull ℝ (epsteinPennerRaySet L) := ⟨v, hv, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  exact convexHull_mono (by rintro _ ⟨w, hw, rfl⟩; exact smul_mem_epsteinPennerRaySet hw hβ) hmem

private lemma exists_pos_convex_comb_of_mem_epsteinPennerHull {L : Set (ℝ × E)} {v : ℝ × E}
    (hv : v ∈ epsteinPennerHull L) :
    ∃ (ι : Type) (s : Finset ι) (w : ι → ℝ) (z : ι → ℝ × E), s.Nonempty ∧ (∀ i ∈ s, 0 < w i) ∧
      ∑ i ∈ s, w i = 1 ∧ (∀ i ∈ s, z i ∈ epsteinPennerRaySet L) ∧ ∑ i ∈ s, w i • z i = v := by
  classical
  obtain ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩ := convexHull_eq _ |>.subset hv
  let s' : Finset ι := s.filter (fun i ↦ 0 < w i)
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
  have hw1' : ∑ i ∈ s', w i = 1 := by
    rw [← hw1]; exact Finset.sum_subset hs'_sub fun i his hi ↦
      le_antisymm (by simpa [s', his] using hi) (hw0 i his)
  have hv_eq : ∑ i ∈ s', w i • z i = v := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    exact Finset.sum_subset hs'_sub fun i his hi ↦ by
      rw [le_antisymm (by simpa [s', his] using hi) (hw0 i his), zero_smul]
  refine ⟨ι, s', w, z, Finset.nonempty_iff_ne_empty.mpr fun h ↦ ?_,
    fun _ hi ↦ (Finset.mem_filter.mp hi).2, hw1', fun i hi ↦ hz i (hs'_sub hi), hv_eq⟩
  rw [h, Finset.sum_empty] at hw1'; norm_num at hw1'
end EpsteinPennerConvex

section EpsteinPennerBoundaries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- If `L ⊆ positiveLightCone E`, then `epsteinPennerRaySet L ⊆ positiveLightCone E`. -/
theorem epsteinPennerRaySet_subset_positiveLightCone {L : Set (ℝ × E)}
    (hL : L ⊆ positiveLightCone E) : epsteinPennerRaySet L ⊆ positiveLightCone E := by
  rintro v ⟨l, hl, α, hα, rfl⟩; exact smul_mem_positiveLightCone (by linarith) (hL hl)

/-- The **light-like boundary** `epsteinPennerHull L ∩ positiveLightCone E`. -/
def epsteinPennerLightlikeBoundary (L : Set (ℝ × E)) : Set (ℝ × E) :=
  epsteinPennerHull L ∩ positiveLightCone E

lemma epsteinPennerLightlikeBoundary_def (L : Set (ℝ × E)) :
    epsteinPennerLightlikeBoundary L = epsteinPennerHull L ∩ positiveLightCone E := rfl

@[simp, grind =] theorem mem_epsteinPennerLightlikeBoundary {L : Set (ℝ × E)} {v : ℝ × E} :
    v ∈ epsteinPennerLightlikeBoundary L ↔ v ∈ epsteinPennerHull L ∧ v ∈ positiveLightCone E :=
  Iff.rfl

/-- The **time-like boundary** of `epsteinPennerHull L`: future-timelike hull points admitting no
strict radial contraction inside `epsteinPennerHull L`. -/
def epsteinPennerTimelikeBoundary (L : Set (ℝ × E)) : Set (ℝ × E) :=
  {v ∈ epsteinPennerHull L |
    v ∈ futureCone E ∧ ∀ t : ℝ, 0 < t → t < 1 → t • v ∉ epsteinPennerHull L}

lemma epsteinPennerTimelikeBoundary_def (L : Set (ℝ × E)) :
    epsteinPennerTimelikeBoundary L = {v ∈ epsteinPennerHull L |
      v ∈ futureCone E ∧ ∀ t : ℝ, 0 < t → t < 1 → t • v ∉ epsteinPennerHull L} := rfl

@[simp, grind =] theorem mem_epsteinPennerTimelikeBoundary {L : Set (ℝ × E)} {v : ℝ × E} :
    v ∈ epsteinPennerTimelikeBoundary L ↔ v ∈ epsteinPennerHull L ∧ v ∈ futureCone E ∧
      ∀ t : ℝ, 0 < t → t < 1 → t • v ∉ epsteinPennerHull L := Iff.rfl

/-- The time-like and light-like boundaries of the Epstein–Penner hull are disjoint. -/
theorem disjoint_epsteinPennerTimelikeBoundary_lightlikeBoundary (L : Set (ℝ × E)) :
    Disjoint (epsteinPennerTimelikeBoundary L) (epsteinPennerLightlikeBoundary L) :=
  Set.disjoint_left.mpr fun _ hvt hvl ↦ by
    linarith [mem_futureCone.mp hvt.2.1, norm_snd_eq_fst_of_mem_positiveLightCone hvl.2]

/-- If `L ⊆ positiveLightCone E`, `epsteinPennerHull L ⊆ futureCone E ∪ positiveLightCone E`. -/
theorem epsteinPennerHull_subset_futureCone_union_positiveLightCone {L : Set (ℝ × E)}
    (hL : L ⊆ positiveLightCone E) : epsteinPennerHull L ⊆ futureCone E ∪ positiveLightCone E := by
  let C : Set (ℝ × E) := {v | 0 < v.1 ∧ ‖v.2‖ ≤ v.1}
  have hC : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ ⟨by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hv.1
    · linarith [mul_pos ha_pos hu.1, mul_nonneg hb hv.1.le], by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc ‖a • u.2 + b • v.2‖ ≤ ‖a • u.2‖ + ‖b • v.2‖ := norm_add_le _ _
      _ = a * ‖u.2‖ + b * ‖v.2‖ := by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * u.1 + b * v.1 := by gcongr; exacts [hu.2, hv.2]⟩
  have hsub : epsteinPennerRaySet L ⊆ C := fun w hw ↦
    let hlc := epsteinPennerRaySet_subset_positiveLightCone hL hw
    ⟨time_pos_of_mem_positiveLightCone hlc, (norm_snd_eq_fst_of_mem_positiveLightCone hlc).le⟩
  intro v hv; have hvC : v ∈ C := convexHull_min hsub hC hv
  exact (lt_or_eq_of_le hvC.2).imp mem_futureCone.mpr fun heq ↦
    mem_positiveLightCone.mpr ⟨hvC.1, by rw [minkowskiNormSq_def, heq, sub_self]⟩

/-- Every vector in `epsteinPennerHull L` (`L ⊆ positiveLightCone E`) has positive time. -/
theorem time_pos_of_mem_epsteinPennerHull {L : Set (ℝ × E)} (hL : L ⊆ positiveLightCone E)
    {v : ℝ × E} (hv : v ∈ epsteinPennerHull L) : 0 < v.1 :=
  (epsteinPennerHull_subset_futureCone_union_positiveLightCone hL hv).elim
    (fun hfc ↦ (norm_nonneg v.2).trans_lt (mem_futureCone.mp hfc)) time_pos_of_mem_positiveLightCone
end EpsteinPennerBoundaries

/-! ### Three-dimensionality, light-like boundary, timelike rays, and supporting planes -/

section EpsteinPennerGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Light-like boundary of the Epstein–Penner hull**: if `L ⊆ positiveLightCone E` contains no
two distinct concentric vectors, then `epsteinPennerLightlikeBoundary L = epsteinPennerRaySet L`. -/
theorem epsteinPennerLightlikeBoundary_eq_raySet {L : Set (ℝ × E)} (hL : L ⊆ positiveLightCone E)
    (hnc : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ = l₂ ∨ AreNonConcentric l₁ l₂) :
    epsteinPennerLightlikeBoundary L = epsteinPennerRaySet L := by
  classical
  refine Set.Subset.antisymm (fun v ⟨hv_hull, hv_lc⟩ ↦ ?_) fun v hv ↦
    ⟨epsteinPennerRaySet_subset_epsteinPennerHull L hv,
      epsteinPennerRaySet_subset_positiveLightCone hL hv⟩
  obtain ⟨ι, s', w, z, ⟨i₀, hi₀⟩, hwpos, hw1', hz, hv_eq⟩ :=
    exists_pos_convex_comb_of_mem_epsteinPennerHull hv_hull
  have hzero : ∑ i ∈ s', ∑ j ∈ s', w i * w j * lorentzForm (z i) (z j) = 0 := by
    have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hv_lc
    rw [← hv_eq, lorentzForm_sum_left] at hll; rw [← hll]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [lorentzForm_sum_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [lorentzForm_smul_left, lorentzForm_smul_right]; ring
  have hterm : ∀ i ∈ s', ∀ j ∈ s', w i * w j * lorentzForm (z i) (z j) ≤ 0 := fun i hi j hj ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwpos i hi).le (hwpos j hj).le)
      (lorentzForm_le_zero_of_mem_positiveLightCone
        (epsteinPennerRaySet_subset_positiveLightCone hL (hz i hi))
        (epsteinPennerRaySet_subset_positiveLightCone hL (hz j hj)))
  have hrow := (Finset.sum_eq_zero_iff_of_nonpos
    (fun i hi ↦ Finset.sum_nonpos fun j hj ↦ hterm i hi j hj)).mp hzero i₀ hi₀
  choose l hl α hα hzl using fun i (hi : i ∈ s') ↦ hz i hi
  have hl_eq : ∀ j (hj : j ∈ s'), l j hj = l i₀ hi₀ := fun j hj ↦ by
    have h0 : lorentzForm (z i₀) (z j) = 0 :=
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos (hterm i₀ hi₀)).mp hrow j hj)).resolve_left
        (mul_pos (hwpos i₀ hi₀) (hwpos j hj)).ne'
    rw [hzl i₀ hi₀, hzl j hj, lorentzForm_smul_left, lorentzForm_smul_right] at h0
    have hl0 : lorentzForm (l i₀ hi₀) (l j hj) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by linarith [hα i₀ hi₀]))).resolve_left
        (by linarith [hα j hj])
    exact (hnc _ (hl i₀ hi₀) _ (hl j hj)).elim Eq.symm fun hnonc ↦
      ((lorentzForm_lt_zero_of_areNonConcentric (hL (hl i₀ hi₀)) (hL (hl j hj)) hnonc).ne hl0).elim
  refine ⟨l i₀ hi₀, hl i₀ hi₀, ∑ j ∈ s'.attach, w j.1 * α j.1 j.2, ?_, ?_⟩
  · rw [← hw1', ← Finset.sum_attach s' w]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [(hwpos j.1 j.2).le, hα j.1 j.2]
  · rw [← hv_eq, Finset.sum_smul, ← Finset.sum_attach s' (fun j ↦ w j • z j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hzl j.1 j.2, hl_eq j.1 j.2, mul_smul]

/-- If `lorentzForm m l ≤ -1` on `L`, then `lorentzForm m v ≤ -1` on `epsteinPennerHull L`. -/
theorem lorentzForm_le_neg_one_of_mem_epsteinPennerHull {L : Set (ℝ × E)} {m : ℝ × E}
    (hm : ∀ l ∈ L, lorentzForm m l ≤ -1) {v : ℝ × E} (hv : v ∈ epsteinPennerHull L) :
    lorentzForm m v ≤ -1 := by
  let H : Set (ℝ × E) := {w | lorentzForm m w ≤ -1}
  have hH : Convex ℝ H := fun u hu w hw a b ha hb hab ↦ by
    change lorentzForm m (a • u + b • w) ≤ -1
    rw [lorentzForm_add_right, lorentzForm_smul_right, lorentzForm_smul_right]
    nlinarith [show lorentzForm m u ≤ -1 from hu, show lorentzForm m w ≤ -1 from hw]
  exact convexHull_min (by
    rintro _ ⟨l, hl, α, hα, rfl⟩; change lorentzForm m (α • l) ≤ -1
    rw [lorentzForm_smul_right]; nlinarith [hm l hl]) hH hv

/-- **Unique timelike-ray intersection**: a closed hull bounded away from `0` by a future-timelike
functional meets every reachable future-timelike ray at a unique time-like boundary point. -/
theorem existsUnique_smul_mem_epsteinPennerTimelikeBoundary {L : Set (ℝ × E)} {x : ℝ × E}
    (hx : x ∈ futureCone E) (hclosed : IsClosed (epsteinPennerHull L))
    (hreach : ∃ t : ℝ, 0 < t ∧ t • x ∈ epsteinPennerHull L)
    (hbound : ∃ m ∈ futureCone E, ∀ l ∈ L, lorentzForm m l ≤ -1) :
    ∃! t : ℝ, 0 < t ∧ t • x ∈ epsteinPennerTimelikeBoundary L := by
  obtain ⟨m, hm_fc, hm_le⟩ := hbound
  have hmx_neg := lorentzForm_lt_zero_of_mem_futureCone hm_fc hx
  let S : Set ℝ := {t | 0 < t ∧ t • x ∈ epsteinPennerHull L}
  have hlb : ∀ t ∈ S, (-lorentzForm m x)⁻¹ ≤ t := fun t ht ↦ by
    have hle := lorentzForm_le_neg_one_of_mem_epsteinPennerHull hm_le ht.2
    rw [lorentzForm_smul_right] at hle
    exact (inv_le_comm₀ (neg_pos.mpr hmx_neg) ht.1).mpr
      ((inv_le_iff_one_le_mul₀' ht.1).mpr (by linarith))
  have hS_bdd : BddBelow S := ⟨(-lorentzForm m x)⁻¹, hlb⟩
  set t₀ : ℝ := sInf S
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (inv_pos.mpr (neg_pos.mpr hmx_neg)) (le_csInf hreach hlb)
  have ht₀_mem : t₀ • x ∈ epsteinPennerHull L :=
    (hclosed.preimage (continuous_id.smul continuous_const)).closure_subset_iff.mpr
      (show S ⊆ {t : ℝ | t • x ∈ epsteinPennerHull L} from fun _ ht ↦ ht.2)
      (csInf_mem_closure hreach hS_bdd)
  refine ⟨t₀, ⟨ht₀_pos, ht₀_mem, smul_mem_futureCone ht₀_pos hx, fun s hs0 hs1 hmem ↦ by
      nlinarith [csInf_le hS_bdd ⟨mul_pos hs0 ht₀_pos, by rwa [← smul_smul]⟩]⟩,
    fun t₁ ⟨ht₁_pos, ht₁_hull, _, ht₁_min⟩ ↦ ?_⟩
  exact (eq_or_lt_of_le (csInf_le hS_bdd ⟨ht₁_pos, ht₁_hull⟩)).elim Eq.symm fun hlt ↦
    (ht₁_min (t₀ / t₁) (div_pos ht₀_pos ht₁_pos) ((div_lt_one ht₁_pos).mpr hlt)
      (by rwa [smul_smul, div_mul_cancel₀ _ ht₁_pos.ne'])).elim

/-- A vector `m : ℝ × E` is a **supporting timelike normal** to `L` if `m ∈ futureCone E`,
`lorentzForm m l ≤ -1` on `L`, and equality holds for some `l ∈ L`. -/
def IsSupportingTimelikeNormal (L : Set (ℝ × E)) (m : ℝ × E) : Prop :=
  m ∈ futureCone E ∧ (∀ l ∈ L, lorentzForm m l ≤ -1) ∧ ∃ l ∈ L, lorentzForm m l = -1

lemma isSupportingTimelikeNormal_def (L : Set (ℝ × E)) (m : ℝ × E) :
    IsSupportingTimelikeNormal L m =
      (m ∈ futureCone E ∧ (∀ l ∈ L, lorentzForm m l ≤ -1) ∧ ∃ l ∈ L, lorentzForm m l = -1) := rfl

@[simp, grind =] theorem isSupportingTimelikeNormal_iff {L : Set (ℝ × E)} {m : ℝ × E} :
    IsSupportingTimelikeNormal L m ↔
      m ∈ futureCone E ∧ (∀ l ∈ L, lorentzForm m l ≤ -1) ∧ ∃ l ∈ L, lorentzForm m l = -1 := Iff.rfl

/-- The **supporting face** `{l ∈ L | lorentzForm m l = -1}` selected by a normal `m`. -/
def supportingFace (L : Set (ℝ × E)) (m : ℝ × E) : Set (ℝ × E) := {l ∈ L | lorentzForm m l = -1}

lemma supportingFace_def (L : Set (ℝ × E)) (m : ℝ × E) :
    supportingFace L m = {l ∈ L | lorentzForm m l = -1} := rfl

@[simp, grind =] theorem mem_supportingFace {L : Set (ℝ × E)} {m l : ℝ × E} :
    l ∈ supportingFace L m ↔ l ∈ L ∧ lorentzForm m l = -1 := Iff.rfl

/-- A supporting timelike normal has nonempty supporting face. -/
theorem supportingFace_nonempty_of_isSupportingTimelikeNormal {L : Set (ℝ × E)} {m : ℝ × E}
    (hm : IsSupportingTimelikeNormal L m) : (supportingFace L m).Nonempty :=
  let ⟨l, hl, heq⟩ := hm.2.2; ⟨l, hl, heq⟩

/-- Future-timelike hull points with `lorentzForm m v = -1` lie on the time-like boundary. -/
theorem mem_epsteinPennerTimelikeBoundary_of_lorentzForm_eq_neg_one {L : Set (ℝ × E)} {m v : ℝ × E}
    (hm : ∀ l ∈ L, lorentzForm m l ≤ -1) (hv : v ∈ epsteinPennerHull L)
    (hv_fc : v ∈ futureCone E) (hvm : lorentzForm m v = -1) :
    v ∈ epsteinPennerTimelikeBoundary L :=
  ⟨hv, hv_fc, fun t _ ht1 hmem ↦ by
    have hle := lorentzForm_le_neg_one_of_mem_epsteinPennerHull hm hmem
    rw [lorentzForm_smul_right, hvm] at hle; linarith⟩

/-- Hull points with `lorentzForm m v = -1` belong to `convexHull ℝ (supportingFace L m)`. -/
theorem mem_convexHull_supportingFace_of_lorentzForm_eq_neg_one {L : Set (ℝ × E)} {m v : ℝ × E}
    (hm : ∀ l ∈ L, lorentzForm m l ≤ -1) (hv : v ∈ epsteinPennerHull L)
    (hvm : lorentzForm m v = -1) : v ∈ convexHull ℝ (supportingFace L m) := by
  classical
  obtain ⟨ι, s', w, z, _, hwpos, hw1', hz, hv_eq⟩ :=
    exists_pos_convex_comb_of_mem_epsteinPennerHull hv
  have hnonpos : ∀ i ∈ s', w i * (lorentzForm m (z i) + 1) ≤ 0 := fun i hi ↦ by
    obtain ⟨l, hl, α, hα, heq⟩ := hz i hi; rw [heq, lorentzForm_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (hwpos i hi).le (by nlinarith [hm l hl])
  have hsum : ∑ i ∈ s', w i * (lorentzForm m (z i) + 1) = 0 := by
    have hexp : ∑ i ∈ s', w i * (lorentzForm m (z i) + 1) = lorentzForm m v + ∑ i ∈ s', w i := by
      rw [← hv_eq, lorentzForm_sum_right, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [lorentzForm_smul_right]; ring
    rw [hexp, hvm, hw1']; ring
  rw [convexHull_eq]; refine ⟨ι, s', w, z, fun i hi ↦ (hwpos i hi).le, hw1', fun i hi ↦ ?_,
    by rw [Finset.centerMass_eq_of_sum_1 _ _ hw1', hv_eq]⟩
  have hzi : lorentzForm m (z i) = -1 := by
    linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum i hi
      )).resolve_left (hwpos i hi).ne']
  obtain ⟨l, hl, α, hα, heq⟩ := hz i hi; rw [heq, lorentzForm_smul_right] at hzi
  have hα1 : α = 1 := by nlinarith [hm l hl]
  rw [heq, hα1, one_smul]; exact ⟨hl, by rwa [hα1, one_mul] at hzi⟩

/-- The **unique supporting normal** in the span of `l₁, l₂, l₃` with `lorentzForm m lᵢ = -1`. -/
noncomputable def triangleSupportingNormal (l₁ l₂ l₃ : ℝ × E) : ℝ × E :=
  let a := -lorentzForm l₂ l₃; let b := -lorentzForm l₃ l₁; let c := -lorentzForm l₁ l₂
  ((b + c - a) / (2 * b * c)) • l₁ + ((c + a - b) / (2 * c * a)) • l₂ +
    ((a + b - c) / (2 * a * b)) • l₃

lemma triangleSupportingNormal_def (l₁ l₂ l₃ : ℝ × E) :
    triangleSupportingNormal l₁ l₂ l₃ =
      ((-lorentzForm l₃ l₁ + -lorentzForm l₁ l₂ - -lorentzForm l₂ l₃) /
          (2 * -lorentzForm l₃ l₁ * -lorentzForm l₁ l₂)) • l₁ +
        ((-lorentzForm l₁ l₂ + -lorentzForm l₂ l₃ - -lorentzForm l₃ l₁) /
          (2 * -lorentzForm l₁ l₂ * -lorentzForm l₂ l₃)) • l₂ +
        ((-lorentzForm l₂ l₃ + -lorentzForm l₃ l₁ - -lorentzForm l₁ l₂) /
          (2 * -lorentzForm l₂ l₃ * -lorentzForm l₃ l₁)) • l₃ := rfl

/-- Cyclic invariance of `triangleSupportingNormal`. -/
theorem triangleSupportingNormal_cycle (l₁ l₂ l₃ : ℝ × E) :
    triangleSupportingNormal l₁ l₂ l₃ = triangleSupportingNormal l₂ l₃ l₁ := by
  rw [triangleSupportingNormal_def, triangleSupportingNormal_def]; abel
end EpsteinPennerGeometry

section EpsteinPennerTriple
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l₁ l₂ l₃ : ℝ × E}
/-- Three pairwise non-concentric vectors in `positiveLightCone E` are linearly independent. -/
theorem linearIndependent_of_pairwise_areNonConcentric (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    LinearIndependent ℝ ![l₁, l₂, l₃] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_three] at hg; change g 0 • l₁ + g 1 • l₂ + g 2 • l₃ = 0 at hg
  set a := -lorentzForm l₂ l₃; set b := -lorentzForm l₃ l₁; set c := -lorentzForm l₁ l₂
  have ha : 0 < a := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₂ h₃ h₂₃)
  have hb : 0 < b := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₃ h₁ h₃₁)
  have hc : 0 < c := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ h₁₂)
  have pair_zero : ∀ w, g 0 * lorentzForm l₁ w + g 1 * lorentzForm l₂ w +
      g 2 * lorentzForm l₃ w = 0 := fun w ↦ by
    simpa [lorentzForm_add_left, lorentzForm_smul_left] using congrArg (fun v ↦ lorentzForm v w) hg
  have eq1 : c * g 1 + b * g 2 = 0 := by
    have h := pair_zero l₁
    rw [lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁, lorentzForm_comm l₂ l₁] at h; linarith
  have eq2 : c * g 0 + a * g 2 = 0 := by
    have h := pair_zero l₂
    rw [lorentzForm_self_eq_zero_of_mem_positiveLightCone h₂, lorentzForm_comm l₃ l₂] at h; linarith
  have eq3 : b * g 0 + a * g 1 = 0 := by
    have h := pair_zero l₃
    rw [lorentzForm_self_eq_zero_of_mem_positiveLightCone h₃, lorentzForm_comm l₁ l₃] at h; linarith
  have h2 : g 2 = 0 := (mul_eq_zero.mp (show 2 * a * b * g 2 = 0 by nlinarith)).resolve_left
    (by positivity)
  have h1 : g 1 = 0 := (mul_eq_zero.mp (show c * g 1 = 0 by nlinarith)).resolve_left hc.ne'
  have h0 : g 0 = 0 := (mul_eq_zero.mp (show b * g 0 = 0 by nlinarith)).resolve_left hb.ne'
  intro i; fin_cases i; exacts [h0, h1, h2]

/-- `triangleSupportingNormal l₁ l₂ l₃` pairs to `-1` with `l₁`. -/
theorem lorentzForm_triangleSupportingNormal_left (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    lorentzForm (triangleSupportingNormal l₁ l₂ l₃) l₁ = -1 := by
  have ha := (lorentzForm_lt_zero_of_areNonConcentric h₂ h₃ h₂₃).ne
  have hb := (lorentzForm_lt_zero_of_areNonConcentric h₃ h₁ h₃₁).ne
  have hc := (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ h₁₂).ne
  rw [triangleSupportingNormal_def, lorentzForm_add_left, lorentzForm_add_left,
    lorentzForm_smul_left, lorentzForm_smul_left, lorentzForm_smul_left,
    lorentzForm_self_eq_zero_of_mem_positiveLightCone h₁, lorentzForm_comm l₂ l₁]
  field_simp [ha, hb, hc]; ring

/-- `triangleSupportingNormal l₁ l₂ l₃` pairs to `-1` with `l₂`. -/
theorem lorentzForm_triangleSupportingNormal_mid (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    lorentzForm (triangleSupportingNormal l₁ l₂ l₃) l₂ = -1 :=
  triangleSupportingNormal_cycle l₁ l₂ l₃ ▸
    lorentzForm_triangleSupportingNormal_left h₂ h₃ h₁ h₂₃ h₃₁ h₁₂

/-- `triangleSupportingNormal l₁ l₂ l₃` pairs to `-1` with `l₃`. -/
theorem lorentzForm_triangleSupportingNormal_right (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    lorentzForm (triangleSupportingNormal l₁ l₂ l₃) l₃ = -1 := by
  rw [triangleSupportingNormal_cycle, triangleSupportingNormal_cycle]
  exact lorentzForm_triangleSupportingNormal_left h₃ h₁ h₂ h₃₁ h₁₂ h₂₃

/-- Exact Heron-type formula for the Lorentz square norm of `triangleSupportingNormal l₁ l₂ l₃`. -/
theorem lorentzForm_triangleSupportingNormal_self (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    lorentzForm (triangleSupportingNormal l₁ l₂ l₃) (triangleSupportingNormal l₁ l₂ l₃) =
      -(2 * (-lorentzForm l₂ l₃) * (-lorentzForm l₃ l₁) +
          2 * (-lorentzForm l₃ l₁) * (-lorentzForm l₁ l₂) +
          2 * (-lorentzForm l₁ l₂) * (-lorentzForm l₂ l₃) -
          (-lorentzForm l₂ l₃) ^ 2 - (-lorentzForm l₃ l₁) ^ 2 - (-lorentzForm l₁ l₂) ^ 2) /
        (2 * (-lorentzForm l₂ l₃) * (-lorentzForm l₃ l₁) * (-lorentzForm l₁ l₂)) := by
  have ha := (lorentzForm_lt_zero_of_areNonConcentric h₂ h₃ h₂₃).ne
  have hb := (lorentzForm_lt_zero_of_areNonConcentric h₃ h₁ h₃₁).ne
  have hc := (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ h₁₂).ne
  conv_lhs => arg 2; rw [triangleSupportingNormal_def]
  rw [lorentzForm_add_right, lorentzForm_add_right, lorentzForm_smul_right, lorentzForm_smul_right,
    lorentzForm_smul_right, lorentzForm_triangleSupportingNormal_left h₁ h₂ h₃ h₁₂ h₂₃ h₃₁,
    lorentzForm_triangleSupportingNormal_mid h₁ h₂ h₃ h₁₂ h₂₃ h₃₁,
    lorentzForm_triangleSupportingNormal_right h₁ h₂ h₃ h₁₂ h₂₃ h₃₁]; field_simp [ha, hb, hc]; ring

/-- **Heron timelike criterion**: `triangleSupportingNormal l₁ l₂ l₃` is timelike iff the square
roots of the pairwise Lorentz pairings satisfy the strict triangle inequalities. -/
theorem lorentzForm_triangleSupportingNormal_self_lt_zero_iff (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    lorentzForm (triangleSupportingNormal l₁ l₂ l₃) (triangleSupportingNormal l₁ l₂ l₃) < 0 ↔
      Real.sqrt (-lorentzForm l₂ l₃) <
          Real.sqrt (-lorentzForm l₃ l₁) + Real.sqrt (-lorentzForm l₁ l₂) ∧
        Real.sqrt (-lorentzForm l₃ l₁) <
          Real.sqrt (-lorentzForm l₁ l₂) + Real.sqrt (-lorentzForm l₂ l₃) ∧
        Real.sqrt (-lorentzForm l₁ l₂) <
          Real.sqrt (-lorentzForm l₂ l₃) + Real.sqrt (-lorentzForm l₃ l₁) := by
  set a := -lorentzForm l₂ l₃; set b := -lorentzForm l₃ l₁; set c := -lorentzForm l₁ l₂
  have ha : 0 < a := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₂ h₃ h₂₃)
  have hb : 0 < b := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₃ h₁ h₃₁)
  have hc : 0 < c := neg_pos.mpr (lorentzForm_lt_zero_of_areNonConcentric h₁ h₂ h₁₂)
  set x := Real.sqrt a; set y := Real.sqrt b; set z := Real.sqrt c
  have hx : 0 < x := Real.sqrt_pos.mpr ha; have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hz : 0 < z := Real.sqrt_pos.mpr hc
  have hheron : 2 * a * b + 2 * b * c + 2 * c * a - a ^ 2 - b ^ 2 - c ^ 2 =
      (x + y + z) * (y + z - x) * (z + x - y) * (x + y - z) := by
    rw [← Real.sq_sqrt ha.le, ← Real.sq_sqrt hb.le, ← Real.sq_sqrt hc.le]; ring
  rw [lorentzForm_triangleSupportingNormal_self h₁ h₂ h₃ h₁₂ h₂₃ h₃₁,
    div_lt_iff₀ (show 0 < 2 * a * b * c by positivity), zero_mul, neg_lt_zero, hheron]
  refine ⟨fun hprod ↦ ?_, fun ⟨_, _, _⟩ ↦
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)⟩
  have h3 : 0 < (y + z - x) * (z + x - y) * (x + y - z) := by
    nlinarith [show 0 < x + y + z by linarith, mul_assoc (x + y + z) (y + z - x) (z + x - y)]
  refine ⟨?_, ?_, ?_⟩ <;> (by_contra hle; push Not at hle)
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (show y + z - x ≤ 0 by linarith) (show 0 ≤ z + x - y by linarith))
      (show 0 ≤ x + y - z by linarith)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ y + z - x by linarith) (show z + x - y ≤ 0 by linarith))
      (show 0 ≤ x + y - z by linarith)]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0 ≤ y + z - x by linarith)
      (show 0 ≤ z + x - y by linarith)) (show x + y - z ≤ 0 by linarith)]

/-- `triangleSupportingNormal l₁ l₂ l₃ ∈ futureCone E` iff the square roots of the pairwise Lorentz
pairings satisfy the strict triangle inequalities. -/
theorem triangleSupportingNormal_mem_futureCone_iff (h₁ : l₁ ∈ positiveLightCone E)
    (h₂ : l₂ ∈ positiveLightCone E) (h₃ : l₃ ∈ positiveLightCone E) (h₁₂ : AreNonConcentric l₁ l₂)
    (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    triangleSupportingNormal l₁ l₂ l₃ ∈ futureCone E ↔
      Real.sqrt (-lorentzForm l₂ l₃) <
          Real.sqrt (-lorentzForm l₃ l₁) + Real.sqrt (-lorentzForm l₁ l₂) ∧
        Real.sqrt (-lorentzForm l₃ l₁) <
          Real.sqrt (-lorentzForm l₁ l₂) + Real.sqrt (-lorentzForm l₂ l₃) ∧
        Real.sqrt (-lorentzForm l₁ l₂) <
          Real.sqrt (-lorentzForm l₂ l₃) + Real.sqrt (-lorentzForm l₃ l₁) := by
  rw [← lorentzForm_triangleSupportingNormal_self_lt_zero_iff h₁ h₂ h₃ h₁₂ h₂₃ h₃₁]
  exact ⟨lorentzForm_self_lt_zero_of_mem_futureCone, fun hneg ↦
    mem_futureCone_of_lorentzForm_self_neg h₁ hneg
      (by linarith [lorentzForm_triangleSupportingNormal_left h₁ h₂ h₃ h₁₂ h₂₃ h₃₁])⟩
end EpsteinPennerTriple

section EpsteinPennerFin2
private lemma finrank_minkowski2 : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
variable {l₁ l₂ l₃ : ℝ × EuclideanSpace ℝ (Fin 2)}
private lemma span_three_eq_top_fin2 (h₁ : l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₂ : l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₃ : l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₁₂ : AreNonConcentric l₁ l₂) (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    Submodule.span ℝ (Set.range ![l₁, l₂, l₃]) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (linearIndependent_of_pairwise_areNonConcentric h₁ h₂ h₃ h₁₂ h₂₃ h₃₁),
      Fintype.card_fin, finrank_minkowski2])

/-- **3-dimensionality of the Epstein–Penner hull**: three pairwise non-concentric light-cone
vectors in `L` force `Submodule.span ℝ (epsteinPennerHull L) = ⊤` in `ℝ × ℝ²`. -/
theorem span_epsteinPennerHull_eq_top {L : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hl₃ : l₃ ∈ L)
    (h₁ : l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₂ : l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₃ : l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₁₂ : AreNonConcentric l₁ l₂) (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    Submodule.span ℝ (epsteinPennerHull L) = ⊤ :=
  top_unique <| (span_three_eq_top_fin2 h₁ h₂ h₃ h₁₂ h₂₃ h₃₁).symm.le.trans <| Submodule.span_mono
    (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [subset_epsteinPennerHull L hl₁,
      subset_epsteinPennerHull L hl₂, subset_epsteinPennerHull L hl₃])

/-- Three pairwise non-concentric light-cone vectors in `L` give `finrank (span (hull L)) = 3`. -/
theorem finrank_span_epsteinPennerHull_eq_three {L : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hl₃ : l₃ ∈ L)
    (h₁ : l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₂ : l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₃ : l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₁₂ : AreNonConcentric l₁ l₂) (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    Module.finrank ℝ (Submodule.span ℝ (epsteinPennerHull L)) = 3 := by
  rw [span_epsteinPennerHull_eq_top hl₁ hl₂ hl₃ h₁ h₂ h₃ h₁₂ h₂₃ h₃₁, finrank_top,
    finrank_minkowski2]

/-- **Unique supporting normal in `ℝ × ℝ²`**: three pairwise non-concentric light-cone vectors
determine a unique `m` satisfying `lorentzForm m lᵢ = -1` (`i = 1, 2, 3`). -/
theorem existsUnique_lorentzForm_eq_neg_one (h₁ : l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₂ : l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₃ : l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    (h₁₂ : AreNonConcentric l₁ l₂) (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁) :
    ∃! m : ℝ × EuclideanSpace ℝ (Fin 2),
      lorentzForm m l₁ = -1 ∧ lorentzForm m l₂ = -1 ∧ lorentzForm m l₃ = -1 := by
  have hl1 := lorentzForm_triangleSupportingNormal_left h₁ h₂ h₃ h₁₂ h₂₃ h₃₁
  have hl2 := lorentzForm_triangleSupportingNormal_mid h₁ h₂ h₃ h₁₂ h₂₃ h₃₁
  have hl3 := lorentzForm_triangleSupportingNormal_right h₁ h₂ h₃ h₁₂ h₂₃ h₃₁
  refine ⟨triangleSupportingNormal l₁ l₂ l₃, ⟨hl1, hl2, hl3⟩, fun m ⟨hm1, hm2, hm3⟩ ↦ ?_⟩
  let d : ℝ × EuclideanSpace ℝ (Fin 2) := m - triangleSupportingNormal l₁ l₂ l₃
  have hd_range : ∀ v ∈ Set.range ![l₁, l₂, l₃], lorentzForm d v = 0 := by
    rintro _ ⟨i, rfl⟩; rw [lorentzForm_sub_left]; fin_cases i
    · change lorentzForm m l₁ - lorentzForm _ l₁ = 0; linarith
    · change lorentzForm m l₂ - lorentzForm _ l₂ = 0; linarith
    · change lorentzForm m l₃ - lorentzForm _ l₃ = 0; linarith
  have hd_flip : lorentzForm d (-d.1, d.2) = 0 :=
    Submodule.span_induction (p := fun w _ ↦ lorentzForm d w = 0) hd_range
      (map_zero (lorentzForm d)) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero])
      (by rw [span_three_eq_top_fin2 h₁ h₂ h₃ h₁₂ h₂₃ h₃₁]; trivial)
  rw [lorentzForm_apply, real_inner_self_eq_norm_sq] at hd_flip
  change ‖d.2‖ ^ 2 - d.1 * (-d.1) = 0 at hd_flip
  have hd1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg ‖d.2‖]
  have hd2 : d.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg d.1, sq_nonneg ‖d.2‖])
  exact sub_eq_zero.mp (Prod.ext hd1 hd2)
end EpsteinPennerFin2

/-! ### Horosphere half-space criteria and de Sitter tangent-plane lifting -/

section HorosphereHalfSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- If `IsSpacelikeUnit n` and `lorentzForm n l ≤ -1`, `horoball l ⊆ hyperboloidHalfSpace n`. -/
theorem horoball_subset_hyperboloidHalfSpace_of_lorentzForm_le_neg_one {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) (hnl : lorentzForm n l ≤ -1) :
    horoball l ⊆ hyperboloidHalfSpace n := fun x hx ↦ by
  rw [mem_hyperboloidHalfSpace]; obtain ⟨hxl_ge, hxl_lt⟩ := mem_horoball.mp hx
  have hcs := lorentzForm_tangent_sq_le x (tangentProjection x l) (tangentProjection x n)
  rw [lorentzForm_tangentProjection_apply, lorentzForm_tangentProjection_self,
    lorentzForm_tangentProjection_self, lorentzForm_self_eq_zero_of_mem_positiveLightCone hl,
    isSpacelikeUnit_iff.mp hn, zero_add, lorentzForm_comm l n] at hcs
  set t := -lorentzForm (x : ℝ × E) l; set s := lorentzForm (x : ℝ × E) n
  have h1 : lorentzForm (x : ℝ × E) l = -t := by simp [t]
  rw [h1, show lorentzForm n l + (-t) * s = lorentzForm n l - t * s by ring, neg_sq] at hcs
  nlinarith [neg_pos.mpr hxl_lt, show -2 * t * s * lorentzForm n l ≤ t ^ 2 - lorentzForm n l ^ 2
    by nlinarith, show t ^ 2 - lorentzForm n l ^ 2 ≤ 0 by nlinarith,
    show 0 < -2 * t * lorentzForm n l by nlinarith]

/-- If `IsSpacelikeUnit n` and `lorentzForm n l < -1`, `hyperboloidGeodesic n` and `horoball l`
are disjoint. -/
theorem disjoint_hyperboloidGeodesic_horoball_of_lorentzForm_lt_neg_one {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) (hnl : lorentzForm n l < -1) :
    Disjoint (hyperboloidGeodesic n) (horoball l) := by
  have hne : lorentzForm n l ≠ 0 := by linarith
  have hpos : 0 < sdistPlaneHorosphere n l := by
    rw [sdistPlaneHorosphere_def, Real.log_pos_iff (abs_pos.mpr hne).le, abs_of_neg (by linarith)]
    linarith
  exact Set.disjoint_iff_inter_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    linarith [(sdistPlaneHorosphere_le_zero_iff_nonempty_inter_horoball hn hl hne).mpr ⟨x, hx⟩])

/-- **Unique tangency point**: when `lorentzForm n l = -1`, `hyperboloidGeodesic n` meets
`horosphere l` uniquely at `planeHorosphereProj`. -/
theorem existsUnique_mem_hyperboloidGeodesic_inter_horosphere_of_lorentzForm_eq_neg_one
    {n l : ℝ × E} (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E)
    (hnl : lorentzForm n l = -1) :
    ∃! p : hyperboloid E, p ∈ hyperboloidGeodesic n ∩ horosphere l := by
  have hne : lorentzForm n l ≠ 0 := by linarith
  refine ⟨planeHorosphereProj hn hl hne, ⟨planeHorosphereProj_mem_hyperboloidGeodesic hn hl hne,
    by rw [mem_horosphere, lorentzForm_planeHorosphereProj_light hn hl hne, hnl]; norm_num⟩,
    fun q ⟨hq_geo, hq_horo⟩ ↦ (lorentzForm_eq_neg_one_iff q _).mp (by
      rw [coe_planeHorosphereProj, hnl]; simp only [abs_neg, abs_one, inv_one, one_smul, neg_smul,
        sub_neg_eq_add, lorentzForm_add_right, mem_horosphere.mp hq_horo,
        mem_hyperboloidGeodesic.mp hq_geo, add_zero])⟩

private lemma exists_mem_horosphere_lorentzForm_pos_of_le_zero {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) (hgt : -1 < lorentzForm n l)
    (hle0 : lorentzForm n l ≤ 0) : ∃ y ∈ horosphere l, 0 < lorentzForm (y : ℝ × E) n := by
  rcases eq_or_lt_of_le hle0 with hc0 | hc_neg
  · let o : hyperboloid E := ⟨(1, 0), by rw [mem_hyperboloid, minkowskiNormSq_def]; simp⟩
    let p : hyperboloid E := geodesicProj hn o; let x : hyperboloid E := horosphereProj p hl
    have hpn := mem_hyperboloidGeodesic.mp (geodesicProj_mem_hyperboloidGeodesic hn o)
    have hxl : lorentzForm (x : ℝ × E) l = -1 :=
      mem_horosphere.mp (horosphereProj_mem_horosphere p hl)
    have hxn : lorentzForm (x : ℝ × E) n = 0 := by
      rw [coe_horosphereProj, lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
        hpn, lorentzForm_comm l n, hc0, mul_zero, mul_zero, add_zero]
    obtain ⟨y, hy, hy_eq⟩ := horocycleStep_mem_horosphere x hl hxl hn hxn hc0 1
    refine ⟨y, hy, ?_⟩; rw [hy_eq, lorentzForm_add_left, lorentzForm_add_left,
      lorentzForm_smul_left, lorentzForm_smul_left, hxn, isSpacelikeUnit_iff.mp hn,
      lorentzForm_comm l n, hc0]; norm_num
  · let p : hyperboloid E := planeHorosphereProj hn hl hc_neg.ne
    have hqn : lorentzForm (horosphereProj p hl : ℝ × E) n =
        (1 - |lorentzForm n l|⁻¹ ^ 2) / 2 * lorentzForm n l := by
      rw [coe_horosphereProj, lorentzForm_planeHorosphereProj_light hn hl hc_neg.ne, neg_neg,
        lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left,
        mem_hyperboloidGeodesic.mp (planeHorosphereProj_mem_hyperboloidGeodesic hn hl hc_neg.ne),
        lorentzForm_comm l n, mul_zero, zero_add]
    have hinv : 1 < |lorentzForm n l|⁻¹ :=
      (one_lt_inv₀ (abs_pos.mpr hc_neg.ne)).mpr (by rw [abs_of_neg hc_neg]; linarith)
    exact ⟨horosphereProj p hl, horosphereProj_mem_horosphere p hl,
      by nlinarith [show 1 < |lorentzForm n l|⁻¹ ^ 2 by nlinarith]⟩

/-- **Half-space containment criterion for horospheres** (for `2 ≤ Module.rank ℝ E`):
`horosphere l ⊆ hyperboloidHalfSpace n ↔ lorentzForm n l ≤ -1`. -/
theorem horosphere_subset_hyperboloidHalfSpace_iff (hdim : 2 ≤ Module.rank ℝ E) {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) :
    horosphere l ⊆ hyperboloidHalfSpace n ↔ lorentzForm n l ≤ -1 := by
  refine ⟨fun hsub ↦ ?_, fun hle ↦ (horosphere_subset_horoball l).trans
    (horoball_subset_hyperboloidHalfSpace_of_lorentzForm_le_neg_one hn hl hle)⟩
  by_contra hlt; push Not at hlt
  rcases le_or_gt (lorentzForm n l) 0 with hle0 | hc_pos
  · obtain ⟨y, hy, hpos⟩ := exists_mem_horosphere_lorentzForm_pos_of_le_zero hn hl hlt hle0
    linarith [mem_hyperboloidHalfSpace.mp (hsub hy)]
  · let o : hyperboloid E := ⟨(1, 0), by rw [mem_hyperboloid, minkowskiNormSq_def]; simp⟩
    let x : hyperboloid E := horosphereProj o hl
    have hxl : lorentzForm (x : ℝ × E) l = -1 :=
      mem_horosphere.mp (horosphereProj_mem_horosphere o hl)
    obtain ⟨w, hww_u, hxw, hwl⟩ := exists_unit_tangent_orthogonal hdim x l
    set c := lorentzForm n l
    have hx_le := mem_hyperboloidHalfSpace.mp (hsub (horosphereProj_mem_horosphere o hl))
    have hwn_nn : 0 ≤ 2 * lorentzForm w n ^ 2 / c := by positivity
    let R := (2 * (1 - lorentzForm (x : ℝ × E) n) + 2 * lorentzForm w n ^ 2 / c) / c
    have hR_nn : 0 ≤ R := div_nonneg (by linarith) hc_pos.le
    let t := Real.sqrt R + 1; let s := if 0 ≤ lorentzForm w n then t else -t
    have hs_sq : t ^ 2 ≤ s ^ 2 := by dsimp [s]; split_ifs <;> nlinarith
    have hsw_nn : 0 ≤ s * lorentzForm w n := by
      dsimp [s]; split_ifs with hw_nn
      · exact mul_nonneg (by positivity) hw_nn
      · exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [t]; linarith [Real.sqrt_nonneg R])
          (by linarith)
    obtain ⟨y, hy, hy_eq⟩ := horocycleStep_mem_horosphere x hl hxl hww_u hxw hwl s
    have hyn : lorentzForm (y : ℝ × E) n =
        lorentzForm (x : ℝ × E) n + s * lorentzForm w n + s ^ 2 / 2 * c := by
      rw [hy_eq, lorentzForm_add_left, lorentzForm_add_left, lorentzForm_smul_left,
        lorentzForm_smul_left, lorentzForm_comm l n]
    have ht_gt : R < t ^ 2 := by
      have hsq := Real.sq_sqrt hR_nn; dsimp [t]; nlinarith [Real.sqrt_nonneg R]
    have hc_gt : 1 - lorentzForm (x : ℝ × E) n < s ^ 2 / 2 * c := by
      have hmul := mul_lt_mul_of_pos_right (ht_gt.trans_le hs_sq) hc_pos
      dsimp [R] at hmul; rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul; linarith
    linarith [mem_hyperboloidHalfSpace.mp (hsub hy)]

/-- **Half-space containment criterion for horoballs**: `horoball l ⊆ hyperboloidHalfSpace n` iff
`lorentzForm n l ≤ -1`. -/
theorem horoball_subset_hyperboloidHalfSpace_iff {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) :
    horoball l ⊆ hyperboloidHalfSpace n ↔ lorentzForm n l ≤ -1 := by
  refine ⟨fun hsub ↦ ?_, horoball_subset_hyperboloidHalfSpace_of_lorentzForm_le_neg_one hn hl⟩
  by_contra hlt; push Not at hlt
  rcases le_or_gt (lorentzForm n l) 0 with hle0 | hc_pos
  · obtain ⟨y, hy, hpos⟩ := exists_mem_horosphere_lorentzForm_pos_of_le_zero hn hl hlt hle0
    linarith [mem_hyperboloidHalfSpace.mp (hsub (horosphere_subset_horoball l hy))]
  · set c := lorentzForm n l; have hln : lorentzForm l n = c := lorentzForm_comm l n
    have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hl
    let p : hyperboloid E := planeHorosphereProj hn hl hc_pos.ne'
    have hpn : lorentzForm (p : ℝ × E) n = 0 :=
      mem_hyperboloidGeodesic.mp (planeHorosphereProj_mem_hyperboloidGeodesic hn hl hc_pos.ne')
    have hpl : lorentzForm (p : ℝ × E) l = -c := by
      have h := lorentzForm_planeHorosphereProj_light hn hl hc_pos.ne'
      rwa [abs_of_pos hc_pos] at h
    have hlp : lorentzForm l (p : ℝ × E) = -c := by rw [lorentzForm_comm, hpl]
    set t := min c 1 / (2 * c)
    have ht_pos : 0 < t := div_pos (lt_min hc_pos one_pos) (by positivity)
    have htc_eq : t * c = min c 1 / 2 := by dsimp [t]; field_simp [hc_pos.ne']
    let qv : ℝ × E := t • (p : ℝ × E) + ((1 - t ^ 2) / (2 * t * c)) • l
    have hql : lorentzForm qv l = -(t * c) := by
      simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, hpl, hll]; ring
    have hqq : lorentzForm qv qv = -1 := by
      simp only [qv, lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
        lorentzForm_smul_right, lorentzForm_self_eq_neg_one, hpl, hlp, hll]
      field_simp [ht_pos.ne', hc_pos.ne']; ring
    let q : hyperboloid E := ⟨qv, mem_hyperboloid_of_lorentzForm_neg hl hqq
      (by linarith [mul_pos ht_pos hc_pos])⟩
    have hq_hb : q ∈ horoball l := mem_horoball.mpr
      ⟨by change lorentzForm qv l ≥ -1; linarith [min_le_right c 1],
        by change lorentzForm qv l < 0; linarith [mul_pos ht_pos hc_pos]⟩
    have ht_lt_one : t < 1 := (div_lt_one (by positivity)).mpr (by linarith [min_le_left c 1])
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hqn : lorentzForm (q : ℝ × E) n = (1 - t ^ 2) / (2 * t) := by
      change lorentzForm qv n = _; simp only [qv, lorentzForm_add_left, lorentzForm_smul_left, hpn,
        hln]; field_simp [ht_pos.ne', hc_pos.ne']; ring
    linarith [mem_hyperboloidHalfSpace.mp (hsub hq_hb),
      show 0 < lorentzForm (q : ℝ × E) n by rw [hqn]; positivity]

/-- Tangency characterization (for `2 ≤ Module.rank ℝ E`): `lorentzForm n l = -1` iff
`horosphere l ⊆ hyperboloidHalfSpace n` and `(hyperboloidGeodesic n ∩ horosphere l).Nonempty`. -/
theorem lorentzForm_eq_neg_one_iff_tangent_halfSpace (hdim : 2 ≤ Module.rank ℝ E) {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) :
    lorentzForm n l = -1 ↔
      horosphere l ⊆ hyperboloidHalfSpace n ∧ (hyperboloidGeodesic n ∩ horosphere l).Nonempty := by
  refine ⟨fun h ↦ ⟨(horosphere_subset_hyperboloidHalfSpace_iff hdim hn hl).mpr h.le,
    let ⟨p, hp, _⟩ :=
      existsUnique_mem_hyperboloidGeodesic_inter_horosphere_of_lorentzForm_eq_neg_one hn hl h
    ⟨p, hp⟩⟩, fun ⟨hsub, ⟨p, hp_geo, hp_horo⟩⟩ ↦ ?_⟩
  exact (eq_or_lt_of_le
    ((horosphere_subset_hyperboloidHalfSpace_iff hdim hn hl).mp hsub)).resolve_right
    fun hlt ↦ Set.disjoint_left.mp
      (disjoint_hyperboloidGeodesic_horoball_of_lorentzForm_lt_neg_one hn hl hlt)
      hp_geo (horosphere_subset_horoball l hp_horo)

/-- Strict separation characterization (for `2 ≤ Module.rank ℝ E`): `lorentzForm n l < -1` iff
`horosphere l ⊆ hyperboloidHalfSpace n` and `Disjoint (hyperboloidGeodesic n) (horosphere l)`. -/
theorem lorentzForm_lt_neg_one_iff_disjoint_halfSpace (hdim : 2 ≤ Module.rank ℝ E) {n l : ℝ × E}
    (hn : IsSpacelikeUnit n) (hl : l ∈ positiveLightCone E) :
    lorentzForm n l < -1 ↔
      horosphere l ⊆ hyperboloidHalfSpace n ∧ Disjoint (hyperboloidGeodesic n) (horosphere l) := by
  refine ⟨fun h ↦ ⟨(horosphere_subset_hyperboloidHalfSpace_iff hdim hn hl).mpr h.le,
    (disjoint_hyperboloidGeodesic_horoball_of_lorentzForm_lt_neg_one hn hl h).mono_right
      (horosphere_subset_horoball l)⟩, fun ⟨hsub, hdisj⟩ ↦ ?_⟩
  exact (eq_or_lt_of_le
    ((horosphere_subset_hyperboloidHalfSpace_iff hdim hn hl).mp hsub)).resolve_left
    fun heq ↦ let ⟨_, ⟨hp_geo, hp_horo⟩, _⟩ :=
      existsUnique_mem_hyperboloidGeodesic_inter_horosphere_of_lorentzForm_eq_neg_one hn hl heq
      Set.disjoint_left.mp hdisj hp_geo hp_horo
end HorosphereHalfSpace

section DeSitterLift
private lemma two_le_rank_fin3 : 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- The **de Sitter lift** `embedH2ToH3 m + √(1 - lorentzForm m m) • unitNormalH2` sending `m` with
`lorentzForm m m ≤ 1` to a unit spacelike normal in `ℝ × ℝ³` preserving pairings on `ℝ × ℝ²`. -/
noncomputable def deSitterLift (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  embedH2ToH3 m + Real.sqrt (1 - lorentzForm m m) • unitNormalH2

lemma deSitterLift_def (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    deSitterLift m = embedH2ToH3 m + Real.sqrt (1 - lorentzForm m m) • unitNormalH2 := rfl

@[simp, grind =] theorem deSitterLift_fst (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (deSitterLift m).1 = m.1 := by simp [deSitterLift_def]

@[simp, grind =] theorem deSitterLift_snd_zero (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (deSitterLift m).2 0 = m.2 0 := by simp [deSitterLift_def]

@[simp, grind =] theorem deSitterLift_snd_one (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (deSitterLift m).2 1 = m.2 1 := by simp [deSitterLift_def]

@[simp, grind =] theorem deSitterLift_snd_two (m : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (deSitterLift m).2 2 = Real.sqrt (1 - lorentzForm m m) := by simp [deSitterLift_def]

/-- `deSitterLift m` has the same Lorentz pairing against `embedH2ToH3 v` as `m` against `v`. -/
@[grind =] theorem lorentzForm_deSitterLift_embedH2ToH3
    (m v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm (deSitterLift m) (embedH2ToH3 v) = lorentzForm m v := by
  rw [deSitterLift_def, lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_embedH2ToH3,
    lorentzForm_comm unitNormalH2, lorentzForm_embedH2ToH3_unitNormalH2, mul_zero, add_zero]

/-- Whenever `lorentzForm m m ≤ 1`, `deSitterLift m` is a unit spacelike normal in `ℝ × ℝ³`. -/
theorem isSpacelikeUnit_deSitterLift {m : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hm : lorentzForm m m ≤ 1) : IsSpacelikeUnit (deSitterLift m) := by
  rw [isSpacelikeUnit_iff, deSitterLift_def]
  simp only [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_smul_left,
    lorentzForm_smul_right, lorentzForm_embedH2ToH3, lorentzForm_embedH2ToH3_unitNormalH2,
    lorentzForm_comm unitNormalH2 (embedH2ToH3 m),
    isSpacelikeUnit_iff.mp isSpacelikeUnit_unitNormalH2]
  linarith [Real.mul_self_sqrt (show 0 ≤ 1 - lorentzForm m m by linarith)]

/-- Every future-timelike normal lifts via `deSitterLift` to a unit spacelike normal. -/
theorem isSpacelikeUnit_deSitterLift_of_mem_futureCone {m : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ futureCone (EuclideanSpace ℝ (Fin 2))) : IsSpacelikeUnit (deSitterLift m) :=
  isSpacelikeUnit_deSitterLift (by linarith [lorentzForm_self_lt_zero_of_mem_futureCone hm])

/-- `deSitterLift` is globally injective on `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem deSitterLift_injective : Function.Injective deSitterLift := fun _ _ h ↦
  Prod.ext (by simpa using congrArg Prod.fst h) (by
    ext i; fin_cases i
    · simpa using congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.2 0) h
    · simpa using congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) ↦ w.2 1) h)

/-- Signed-distance tangency bridge for `deSitterLift`. -/
theorem lorentzForm_eq_neg_one_iff_deSitterLift_sdist_eq_zero
    (m l : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm m l = -1 ↔ sdistPlaneHorosphere (deSitterLift m) (embedH2ToH3 l) = 0 ∧
      lorentzForm (deSitterLift m) (embedH2ToH3 l) < 0 := by
  rw [sdistPlaneHorosphere_def, lorentzForm_deSitterLift_embedH2ToH3]
  refine ⟨fun h ↦ ⟨by rw [h]; simp, by linarith⟩, fun ⟨hsd, hneg⟩ ↦ ?_⟩
  rw [abs_of_neg hneg, Real.log_eq_zero] at hsd; rcases hsd with h | h | h <;> linarith

/-- Signed-distance strict separation bridge for `deSitterLift`. -/
theorem lorentzForm_lt_neg_one_iff_deSitterLift_sdist_pos
    (m l : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm m l < -1 ↔ 0 < sdistPlaneHorosphere (deSitterLift m) (embedH2ToH3 l) ∧
      lorentzForm (deSitterLift m) (embedH2ToH3 l) < 0 := by
  rw [sdistPlaneHorosphere_def, lorentzForm_deSitterLift_embedH2ToH3]
  refine ⟨fun h ↦ ⟨by rw [abs_of_neg (by linarith), Real.log_pos_iff (by linarith)]; linarith,
    by linarith⟩, fun ⟨hsd, hneg⟩ ↦ ?_⟩
  rw [abs_of_neg hneg, Real.log_pos_iff (by linarith)] at hsd; linarith

/-- Geometric tangency bridge for `deSitterLift`. -/
theorem lorentzForm_eq_neg_one_iff_deSitterLift_tangent {m l : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ futureCone (EuclideanSpace ℝ (Fin 2)))
    (hl : l ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2))) :
    lorentzForm m l = -1 ↔ horosphere (embedH2ToH3 l) ⊆ hyperboloidHalfSpace (deSitterLift m) ∧
      (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l)).Nonempty :=
  lorentzForm_deSitterLift_embedH2ToH3 m l ▸
    lorentzForm_eq_neg_one_iff_tangent_halfSpace two_le_rank_fin3
      (isSpacelikeUnit_deSitterLift_of_mem_futureCone hm)
      (embedH2ToH3_mem_positiveLightCone_iff.mpr hl)

/-- Geometric strict separation bridge for `deSitterLift`. -/
theorem lorentzForm_lt_neg_one_iff_deSitterLift_disjoint {m l : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hm : m ∈ futureCone (EuclideanSpace ℝ (Fin 2)))
    (hl : l ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2))) :
    lorentzForm m l < -1 ↔ horosphere (embedH2ToH3 l) ⊆ hyperboloidHalfSpace (deSitterLift m) ∧
      Disjoint (hyperboloidGeodesic (deSitterLift m)) (horosphere (embedH2ToH3 l)) :=
  lorentzForm_deSitterLift_embedH2ToH3 m l ▸
    lorentzForm_lt_neg_one_iff_disjoint_halfSpace two_le_rank_fin3
      (isSpacelikeUnit_deSitterLift_of_mem_futureCone hm)
      (embedH2ToH3_mem_positiveLightCone_iff.mpr hl)

/-- **De Sitter supporting-plane characterization**: `m ∈ futureCone` is a supporting timelike
normal of `L ⊆ positiveLightCone` iff all lifted horospheres lie in
`hyperboloidHalfSpace (deSitterLift m)` and at least one is tangent to its boundary plane. -/
theorem isSupportingTimelikeNormal_iff_commonTangentPlane
    {L : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hL : L ⊆ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    {m : ℝ × EuclideanSpace ℝ (Fin 2)} (hm : m ∈ futureCone (EuclideanSpace ℝ (Fin 2))) :
    IsSupportingTimelikeNormal L m ↔
      (∀ l ∈ L, horosphere (embedH2ToH3 l) ⊆ hyperboloidHalfSpace (deSitterLift m)) ∧
        ∃ l ∈ L, (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l)).Nonempty := by
  have hn := isSpacelikeUnit_deSitterLift_of_mem_futureCone hm
  refine ⟨fun ⟨_, hle, ⟨l₀, hl₀, heq₀⟩⟩ ↦ ⟨fun l hl ↦
      (horosphere_subset_hyperboloidHalfSpace_iff two_le_rank_fin3 hn
        (embedH2ToH3_mem_positiveLightCone_iff.mpr (hL hl))).mpr
        (by rw [lorentzForm_deSitterLift_embedH2ToH3]; exact hle l hl),
      ⟨l₀, hl₀, ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm (hL hl₀)).mp heq₀).2⟩⟩,
    fun ⟨hsub, ⟨l₀, hl₀, htan⟩⟩ ↦ ⟨hm, fun l hl ↦ by
      have h := (horosphere_subset_hyperboloidHalfSpace_iff two_le_rank_fin3 hn
        (embedH2ToH3_mem_positiveLightCone_iff.mpr (hL hl))).mp (hsub l hl)
      rwa [lorentzForm_deSitterLift_embedH2ToH3] at h,
      ⟨l₀, hl₀, (lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm (hL hl₀)).mpr
        ⟨hsub l₀ hl₀, htan⟩⟩⟩⟩

/-- **Epstein–Penner common tangent-plane characterization for triangles**: `l₁, l₂, l₃ ∈ L` form a
supporting triangle iff all lifted horospheres lie in the half-space bounded by their common tangent
plane in `hyperboloid (EuclideanSpace ℝ (Fin 3))`. -/
theorem triangle_in_supportingFace_iff_commonTangentPlane
    {L : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hL : L ⊆ positiveLightCone (EuclideanSpace ℝ (Fin 2)))
    {l₁ l₂ l₃ : ℝ × EuclideanSpace ℝ (Fin 2)} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hl₃ : l₃ ∈ L)
    (h₁₂ : AreNonConcentric l₁ l₂) (h₂₃ : AreNonConcentric l₂ l₃) (h₃₁ : AreNonConcentric l₃ l₁)
    (hm : triangleSupportingNormal l₁ l₂ l₃ ∈ futureCone (EuclideanSpace ℝ (Fin 2))) :
    let m := triangleSupportingNormal l₁ l₂ l₃
    (IsSupportingTimelikeNormal L m ∧
        l₁ ∈ supportingFace L m ∧ l₂ ∈ supportingFace L m ∧ l₃ ∈ supportingFace L m) ↔
      (∀ l ∈ L, horosphere (embedH2ToH3 l) ⊆ hyperboloidHalfSpace (deSitterLift m)) ∧
        (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₁)).Nonempty ∧
        (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₂)).Nonempty ∧
        (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₃)).Nonempty := by
  have hm1 := lorentzForm_triangleSupportingNormal_left (hL hl₁) (hL hl₂) (hL hl₃) h₁₂ h₂₃ h₃₁
  have hm2 := lorentzForm_triangleSupportingNormal_mid (hL hl₁) (hL hl₂) (hL hl₃) h₁₂ h₂₃ h₃₁
  have hm3 := lorentzForm_triangleSupportingNormal_right (hL hl₁) (hL hl₂) (hL hl₃) h₁₂ h₂₃ h₃₁
  have htan1 := ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm (hL hl₁)).mp hm1).2
  have htan2 := ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm (hL hl₂)).mp hm2).2
  have htan3 := ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm (hL hl₃)).mp hm3).2
  exact ⟨fun ⟨hsup, _, _, _⟩ ↦
      ⟨((isSupportingTimelikeNormal_iff_commonTangentPlane hL hm).mp hsup).1, htan1, htan2, htan3⟩,
    fun ⟨hsub, _, _, _⟩ ↦
      ⟨(isSupportingTimelikeNormal_iff_commonTangentPlane hL hm).mpr ⟨hsub, ⟨l₁, hl₁, htan1⟩⟩,
        ⟨hl₁, hm1⟩, ⟨hl₂, hm2⟩, ⟨hl₃, hm3⟩⟩⟩
end DeSitterLift

/-! ### Discrete conformal equivalence and semi-ideal prism weight bridge -/

section DiscreteConformal
variable {g n : ℕ} {F E : Type*} [Fintype F] [Fintype E]
/-- Edge-length assignments `a₁, a₂ : E → ℝ` on `T` are related by **vertex scaling** with factor
`u : Fin n → ℝ` if `sinh (a₁ e / 2) = exp (u (edgeStart e) + u (edgeEnd e)) * sinh (a₂ e / 2)`. -/
def IsVertexScaling (T : IdealTriangulation g n F E) (a₁ a₂ : E → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ e : E, Real.sinh (a₁ e / 2) =
    Real.exp (u (T.edgeStart e) + u (T.edgeEnd e)) * Real.sinh (a₂ e / 2)

lemma isVertexScaling_def (T : IdealTriangulation g n F E) (a₁ a₂ : E → ℝ) (u : Fin n → ℝ) :
    IsVertexScaling T a₁ a₂ u = ∀ e : E, Real.sinh (a₁ e / 2) =
      Real.exp (u (T.edgeStart e) + u (T.edgeEnd e)) * Real.sinh (a₂ e / 2) := rfl

@[simp, grind =] theorem isVertexScaling_iff {T : IdealTriangulation g n F E} {a₁ a₂ : E → ℝ}
    {u : Fin n → ℝ} : IsVertexScaling T a₁ a₂ u ↔ ∀ e : E, Real.sinh (a₁ e / 2) =
      Real.exp (u (T.edgeStart e) + u (T.edgeEnd e)) * Real.sinh (a₂ e / 2) := Iff.rfl

/-- Reflexivity of `IsVertexScaling` with zero conformal factor. -/
theorem isVertexScaling_refl (T : IdealTriangulation g n F E) (a : E → ℝ) :
    IsVertexScaling T a a 0 := fun _ ↦ by simp

/-- Symmetry of `IsVertexScaling` under negating the conformal factor. -/
theorem IsVertexScaling.symm {T : IdealTriangulation g n F E} {a₁ a₂ : E → ℝ} {u : Fin n → ℝ}
    (h : IsVertexScaling T a₁ a₂ u) : IsVertexScaling T a₂ a₁ (-u) := fun e ↦ by
  rw [Pi.neg_apply, Pi.neg_apply, ← neg_add, Real.exp_neg, h e, ← mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- Transitivity of `IsVertexScaling` under adding conformal factors. -/
theorem IsVertexScaling.trans {T : IdealTriangulation g n F E} {a₁ a₂ a₃ : E → ℝ}
    {u v : Fin n → ℝ} (h₁ : IsVertexScaling T a₁ a₂ u) (h₂ : IsVertexScaling T a₂ a₃ v) :
    IsVertexScaling T a₁ a₃ (u + v) := fun e ↦ by
  rw [h₁ e, h₂ e, ← mul_assoc, ← Real.exp_add]; simp only [Pi.add_apply]; congr 2; ring

/-- Edge-length assignments `a₁, a₂` on `T` are **discretely conformally equivalent on `T`** if
there exists a vertex scaling factor `u : Fin n → ℝ`. -/
def AreConformalOnTriangulation (T : IdealTriangulation g n F E) (a₁ a₂ : E → ℝ) : Prop :=
  ∃ u : Fin n → ℝ, IsVertexScaling T a₁ a₂ u

lemma areConformalOnTriangulation_def (T : IdealTriangulation g n F E) (a₁ a₂ : E → ℝ) :
    AreConformalOnTriangulation T a₁ a₂ = ∃ u : Fin n → ℝ, IsVertexScaling T a₁ a₂ u := rfl

@[simp, grind =] theorem areConformalOnTriangulation_iff {T : IdealTriangulation g n F E}
    {a₁ a₂ : E → ℝ} :
    AreConformalOnTriangulation T a₁ a₂ ↔ ∃ u : Fin n → ℝ, IsVertexScaling T a₁ a₂ u := Iff.rfl

/-- Reflexivity of `AreConformalOnTriangulation`. -/
theorem areConformalOnTriangulation_refl (T : IdealTriangulation g n F E) (a : E → ℝ) :
    AreConformalOnTriangulation T a a := ⟨0, isVertexScaling_refl T a⟩

/-- Symmetry of `AreConformalOnTriangulation`. -/
theorem AreConformalOnTriangulation.symm {T : IdealTriangulation g n F E} {a₁ a₂ : E → ℝ}
    (h : AreConformalOnTriangulation T a₁ a₂) : AreConformalOnTriangulation T a₂ a₁ :=
  let ⟨u, hu⟩ := h; ⟨-u, hu.symm⟩

/-- Transitivity of `AreConformalOnTriangulation`. -/
theorem AreConformalOnTriangulation.trans {T : IdealTriangulation g n F E} {a₁ a₂ a₃ : E → ℝ}
    (h₁ : AreConformalOnTriangulation T a₁ a₂) (h₂ : AreConformalOnTriangulation T a₂ a₃) :
    AreConformalOnTriangulation T a₁ a₃ :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨u + v, hu.trans hv⟩

/-- Half-angle bridge: `0 < a` and `cosh a = 1 + 2 * exp t` imply `sinh (a / 2) = exp (t / 2)`. -/
theorem sinh_half_eq_exp_of_cosh_eq {a t : ℝ} (ha : 0 < a)
    (hcosh : Real.cosh a = 1 + 2 * Real.exp t) : Real.sinh (a / 2) = Real.exp (t / 2) := by
  have h1 : Real.cosh (2 * (a / 2)) = Real.cosh (a / 2) ^ 2 + Real.sinh (a / 2) ^ 2 := by
    rw [two_mul, Real.cosh_add, sq, sq]
  rw [mul_div_cancel₀ a two_ne_zero] at h1
  have hsq : Real.sinh (a / 2) ^ 2 = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ t two_ne_zero]
    linarith [Real.cosh_sq_sub_sinh_sq (a / 2)]
  exact (sq_eq_sq₀ (Real.sinh_pos_iff.mpr (half_pos ha)).le (Real.exp_pos _).le).mp hsq

/-- **Semi-ideal prism weight bridge (forward)**: shared upper edge lengths `l` with lateral
weights `r₁, r₂` yield `IsVertexScaling T a₁ a₂ (fun i ↦ (r₂ i - r₁ i) / 2)`. -/
theorem isVertexScaling_of_cosh_eq_one_add_two_exp (T : IdealTriangulation g n F E)
    {a₁ a₂ l : E → ℝ} {r₁ r₂ : Fin n → ℝ} (ha₁ : ∀ e, 0 < a₁ e) (ha₂ : ∀ e, 0 < a₂ e)
    (h₁ : ∀ e, Real.cosh (a₁ e) = 1 + 2 * Real.exp (l e - r₁ (T.edgeStart e) - r₁ (T.edgeEnd e)))
    (h₂ : ∀ e, Real.cosh (a₂ e) = 1 + 2 * Real.exp (l e - r₂ (T.edgeStart e) - r₂ (T.edgeEnd e))) :
    IsVertexScaling T a₁ a₂ (fun i ↦ (r₂ i - r₁ i) / 2) := fun e ↦ by
  rw [sinh_half_eq_exp_of_cosh_eq (ha₁ e) (h₁ e), sinh_half_eq_exp_of_cosh_eq (ha₂ e) (h₂ e),
    ← Real.exp_add]; congr 1; ring

/-- **Semi-ideal prism weight bridge (converse)**: `IsVertexScaling T a₁ a₂ u` with
`u i = (r₂ i - r₁ i) / 2` forces equality of the induced upper edge lengths `l₁ = l₂`. -/
theorem upperLength_eq_of_isVertexScaling {T : IdealTriangulation g n F E}
    {a₁ a₂ l₁ l₂ : E → ℝ} {r₁ r₂ u : Fin n → ℝ} (ha₁ : ∀ e, 0 < a₁ e) (ha₂ : ∀ e, 0 < a₂ e)
    (h₁ : ∀ e, Real.cosh (a₁ e) = 1 + 2 * Real.exp (l₁ e - r₁ (T.edgeStart e) - r₁ (T.edgeEnd e)))
    (h₂ : ∀ e, Real.cosh (a₂ e) = 1 + 2 * Real.exp (l₂ e - r₂ (T.edgeStart e) - r₂ (T.edgeEnd e)))
    (hvs : IsVertexScaling T a₁ a₂ u) (hu : ∀ i, (r₂ i - r₁ i) / 2 = u i) : l₁ = l₂ := by
  funext e; have he := hvs e
  rw [sinh_half_eq_exp_of_cosh_eq (ha₁ e) (h₁ e), sinh_half_eq_exp_of_cosh_eq (ha₂ e) (h₂ e),
    ← Real.exp_add, ← hu (T.edgeStart e), ← hu (T.edgeEnd e)] at he
  linarith [Real.exp_injective he]
end DiscreteConformal

/-! ### Local finiteness from prism height bounds and discrete length spectra -/

section LocalFiniteness
/-- **Uniform upper edge-length bound**: from `0 < c ≤ ρ` and
`cosh a = 1 + 2 / sinh² ρ = 1 + 2 * exp (l - r₁ - r₂)` follows `l ≤ r₁ + r₂ - 2 * log (sinh c)`. -/
theorem upperLength_le_of_rho_ge {a l r₁ r₂ ρ c : ℝ} (hc : 0 < c) (hρ : c ≤ ρ)
    (hcosh_rho : Real.cosh a = 1 + 2 / Real.sinh ρ ^ 2)
    (hcosh_exp : Real.cosh a = 1 + 2 * Real.exp (l - r₁ - r₂)) :
    l ≤ r₁ + r₂ - 2 * Real.log (Real.sinh c) := by
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hexp_eq : Real.exp (l - r₁ - r₂) = (Real.sinh ρ ^ 2)⁻¹ := by
    have h2 : 2 * Real.exp (l - r₁ - r₂) = 2 / Real.sinh ρ ^ 2 := by linarith
    rw [div_eq_mul_inv] at h2; linarith
  have hlog := Real.log_le_log (Real.exp_pos _) <| hexp_eq.le.trans <|
    inv_anti₀ (sq_pos_of_pos hsc) ((sq_le_sq₀ hsc.le
      (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hc hρ)).le).mpr (Real.sinh_le_sinh.mpr hρ))
  rw [Real.log_exp, Real.log_inv, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Under a discrete length spectrum, only finitely many `S : Finset Γ` satisfy `len ≤ M`. -/
theorem finite_edgeSets_of_discrete_spectrum {Γ : Type*} (len : Γ → ℝ)
    (hdisc : ∀ M : ℝ, {γ : Γ | len γ ≤ M}.Finite) (M : ℝ) :
    {S : Finset Γ | ∀ γ ∈ S, len γ ≤ M}.Finite :=
  ((hdisc M).toFinset.powerset.finite_toSet).subset fun _ hS ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun γ hγ ↦
      (Set.Finite.mem_toFinset (hdisc M)).mpr (hS γ hγ))

/-- **Local finiteness of bounded-cardinality triangulation edge sets**: under a discrete length
spectrum, only finitely many edge sets of cardinality `≤ k` have lengths `≤ M`. -/
theorem finite_triangulation_edgeSets_of_discrete_spectrum {Γ : Type*} (len : Γ → ℝ)
    (hdisc : ∀ M : ℝ, {γ : Γ | len γ ≤ M}.Finite) (M : ℝ) (k : ℕ) :
    {S : Finset Γ | S.card ≤ k ∧ ∀ γ ∈ S, len γ ≤ M}.Finite :=
  (finite_edgeSets_of_discrete_spectrum len hdisc M).subset fun _ hS ↦ hS.2

/-- **Local finiteness on a compact decoration box**: under a discrete length spectrum, vertex
weights `≤ B` and trapezoid heights `ρ ≥ c > 0` admit only finitely many edge sets `S : Finset Γ`.
-/
theorem finite_edgeSets_of_rho_lower_bound {Γ : Type*} (len : Γ → ℝ)
    (hdisc : ∀ M : ℝ, {γ : Γ | len γ ≤ M}.Finite) {B c : ℝ} (hc : 0 < c) :
    {S : Finset Γ | ∀ γ ∈ S, ∃ a r₁ r₂ ρ : ℝ, r₁ ≤ B ∧ r₂ ≤ B ∧ c ≤ ρ ∧
      Real.cosh a = 1 + 2 / Real.sinh ρ ^ 2 ∧
      Real.cosh a = 1 + 2 * Real.exp (len γ - r₁ - r₂)}.Finite :=
  (finite_edgeSets_of_discrete_spectrum len hdisc
    (2 * B - 2 * Real.log (Real.sinh c))).subset fun _ hS γ hγ ↦
    let ⟨_, _, _, _, hr₁, hr₂, hρ, hcr, hce⟩ := hS γ hγ
    by linarith [upperLength_le_of_rho_ge hc hρ hcr hce]
end LocalFiniteness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
private lemma lorentzForm_fin2 (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzForm u v = u.2 0 * v.2 0 + u.2 1 * v.2 1 - u.1 * v.1 := by
  rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma mem_positiveLightCone_fin2 {t x y : ℝ} (ht : 0 < t) (hsq : t ^ 2 = x ^ 2 + y ^ 2) :
    (t, WithLp.toLp 2 ![x, y]) ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) := by
  refine mem_positiveLightCone.mpr ⟨ht, ?_⟩
  have h := lorentzForm_self (t, WithLp.toLp 2 ![x, y]); rw [lorentzForm_fin2] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linarith [sq x, sq y, sq t]

private lemma witness_triple_fin2 {t : ℝ} (ht : 0 < t) :
    let l₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 0])
    let l₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![-1, 0])
    let l₃ : ℝ × EuclideanSpace ℝ (Fin 2) := (t, WithLp.toLp 2 ![0, t])
    l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      AreNonConcentric l₁ l₂ ∧ AreNonConcentric l₂ l₃ ∧ AreNonConcentric l₃ l₁ ∧
      lorentzForm (triangleSupportingNormal l₁ l₂ l₃) (triangleSupportingNormal l₁ l₂ l₃) =
        (1 - 2 * t) / t ^ 2 := by
  let l₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 0])
  let l₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![-1, 0])
  let l₃ : ℝ × EuclideanSpace ℝ (Fin 2) := (t, WithLp.toLp 2 ![0, t])
  have h₁ := mem_positiveLightCone_fin2 (t := 1) (x := 1) (y := 0) one_pos (by norm_num)
  have h₂ := mem_positiveLightCone_fin2 (t := 1) (x := -1) (y := 0) one_pos (by norm_num)
  have h₃ := mem_positiveLightCone_fin2 (t := t) (x := 0) (y := t) ht (by ring)
  have h12 : lorentzForm l₁ l₂ = -2 := by rw [lorentzForm_fin2]; simp [l₁, l₂]; norm_num
  have h23 : lorentzForm l₂ l₃ = -t := by rw [lorentzForm_fin2]; simp [l₂, l₃]
  have h31 : lorentzForm l₃ l₁ = -t := by rw [lorentzForm_fin2]; simp [l₃, l₁]
  have hnc12 := (lorentzForm_lt_zero_iff_areNonConcentric h₁ h₂).mp (by linarith)
  have hnc23 := (lorentzForm_lt_zero_iff_areNonConcentric h₂ h₃).mp (by linarith)
  have hnc31 := (lorentzForm_lt_zero_iff_areNonConcentric h₃ h₁).mp (by linarith)
  refine ⟨h₁, h₂, h₃, hnc12, hnc23, hnc31, ?_⟩
  rw [lorentzForm_triangleSupportingNormal_self h₁ h₂ h₃ hnc12 hnc23 hnc31, h12, h23, h31]
  field_simp [ht.ne']; ring

/-- **Positive witness**: three pairwise non-concentric light-cone vectors in `ℝ × ℝ²` whose unique
normal lies in `futureCone` and lifts via `deSitterLift` to a common tangent plane. -/
theorem exists_triangleSupportingNormal_mem_futureCone_and_deSitterLift :
    ∃ l₁ l₂ l₃ : ℝ × EuclideanSpace ℝ (Fin 2),
      l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      AreNonConcentric l₁ l₂ ∧ AreNonConcentric l₂ l₃ ∧ AreNonConcentric l₃ l₁ ∧
      let m := triangleSupportingNormal l₁ l₂ l₃
      m ∈ futureCone (EuclideanSpace ℝ (Fin 2)) ∧ IsSupportingTimelikeNormal {l₁, l₂, l₃} m ∧
      IsSpacelikeUnit (deSitterLift m) ∧
      (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₁)).Nonempty ∧
      (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₂)).Nonempty ∧
      (hyperboloidGeodesic (deSitterLift m) ∩ horosphere (embedH2ToH3 l₃)).Nonempty := by
  obtain ⟨h₁, h₂, h₃, hnc12, hnc23, hnc31, hself⟩ := witness_triple_fin2 (t := 1) one_pos
  have hm1 := lorentzForm_triangleSupportingNormal_left h₁ h₂ h₃ hnc12 hnc23 hnc31
  have hm2 := lorentzForm_triangleSupportingNormal_mid h₁ h₂ h₃ hnc12 hnc23 hnc31
  have hm3 := lorentzForm_triangleSupportingNormal_right h₁ h₂ h₃ hnc12 hnc23 hnc31
  have hm_fc := mem_futureCone_of_lorentzForm_self_neg h₁ (by rw [hself]; norm_num) (by linarith)
  exact ⟨_, _, _, h₁, h₂, h₃, hnc12, hnc23, hnc31, hm_fc,
    ⟨hm_fc, fun l hl ↦ by rcases hl with rfl | rfl | rfl; exacts [hm1.le, hm2.le, hm3.le],
      ⟨_, by simp, hm1⟩⟩, isSpacelikeUnit_deSitterLift_of_mem_futureCone hm_fc,
    ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm_fc h₁).mp hm1).2,
    ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm_fc h₂).mp hm2).2,
    ((lorentzForm_eq_neg_one_iff_deSitterLift_tangent hm_fc h₃).mp hm3).2⟩

/-- **Sharpness witness for Heron's timelike criterion**: three pairwise non-concentric light-cone
vectors in `ℝ × ℝ²` whose unique normal is spacelike and lies outside `futureCone`. -/
theorem exists_triangleSupportingNormal_notMem_futureCone :
    ∃ l₁ l₂ l₃ : ℝ × EuclideanSpace ℝ (Fin 2),
      l₁ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₂ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      l₃ ∈ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      AreNonConcentric l₁ l₂ ∧ AreNonConcentric l₂ l₃ ∧ AreNonConcentric l₃ l₁ ∧
      0 < lorentzForm (triangleSupportingNormal l₁ l₂ l₃) (triangleSupportingNormal l₁ l₂ l₃) ∧
      triangleSupportingNormal l₁ l₂ l₃ ∉ futureCone (EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨h₁, h₂, h₃, hnc12, hnc23, hnc31, hself⟩ := witness_triple_fin2 (t := 1 / 4) (by norm_num)
  refine ⟨_, _, _, h₁, h₂, h₃, hnc12, hnc23, hnc31, by rw [hself]; norm_num, fun hfc ↦ ?_⟩
  have hneg := lorentzForm_self_lt_zero_of_mem_futureCone hfc
  rw [hself] at hneg; norm_num at hneg

/-- **Negative witness for `IsSupportingTimelikeNormal`**: a future-timelike vector whose pairing
exceeds `-1` on a nonempty light-cone set is not a supporting timelike normal. -/
theorem exists_not_isSupportingTimelikeNormal :
    ∃ (L : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (m : ℝ × EuclideanSpace ℝ (Fin 2)),
      L.Nonempty ∧ L ⊆ positiveLightCone (EuclideanSpace ℝ (Fin 2)) ∧
      m ∈ futureCone (EuclideanSpace ℝ (Fin 2)) ∧ ¬ IsSupportingTimelikeNormal L m := by
  let l : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 0])
  let m : ℝ × EuclideanSpace ℝ (Fin 2) := (1 / 2, WithLp.toLp 2 ![0, 0])
  have hl := mem_positiveLightCone_fin2 (t := 1) (x := 1) (y := 0) one_pos (by norm_num)
  have hm : m ∈ futureCone (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_futureCone, norm_eq_zero.mpr (by ext i; fin_cases i <;> simp [m])]; norm_num [m]
  refine ⟨{l}, m, Set.singleton_nonempty l, Set.singleton_subset_iff.mpr hl, hm, fun hsup ↦ ?_⟩
  have hle := hsup.2.1 l rfl; rw [lorentzForm_fin2] at hle
  simp only [m, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  norm_num at hle

/-- **Positive witness for `IsVertexScaling`**: on `genusTwoTwoCuspTriangulation`, distinct
strictly positive edge-length assignments related by a nonzero vertex scaling factor. -/
theorem exists_isVertexScaling_nontrivial :
    ∃ (a₁ a₂ : Fin 12 → ℝ) (u : Fin 2 → ℝ),
      (∀ e, 0 < a₁ e) ∧ (∀ e, 0 < a₂ e) ∧ a₁ ≠ a₂ ∧ u ≠ 0 ∧
      IsVertexScaling genusTwoTwoCuspTriangulation a₁ a₂ u := by
  let a₁ : Fin 12 → ℝ := fun _ ↦ 2 * Real.arsinh (Real.exp 2)
  let a₂ : Fin 12 → ℝ := fun _ ↦ 2 * Real.arsinh 1; let u : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨a₁, a₂, u, fun _ ↦ mul_pos two_pos (Real.arsinh_pos_iff.mpr (Real.exp_pos 2)),
    fun _ ↦ mul_pos two_pos (Real.arsinh_pos_iff.mpr one_pos),
    fun heq ↦ ?_, fun hu0 ↦ by have h0 := congrFun hu0 0; norm_num [u] at h0, fun _ ↦ ?_⟩
  · have hsinh := congrArg (fun x ↦ Real.sinh (x / 2)) (congrFun heq 0)
    dsimp only [a₁, a₂] at hsinh
    rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh,
      Real.sinh_arsinh] at hsinh; linarith [Real.one_lt_exp_iff.mpr two_pos]
  · dsimp only [a₁, a₂, u]
    rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh,
      Real.sinh_arsinh, mul_one]; norm_num

/-- **Negative witness for `AreConformalOnTriangulation`**: on `genusTwoTwoCuspTriangulation`,
strictly positive edge-length assignments not related by any vertex scaling. -/
theorem exists_not_areConformalOnTriangulation :
    ∃ (a₁ a₂ : Fin 12 → ℝ), (∀ e, 0 < a₁ e) ∧ (∀ e, 0 < a₂ e) ∧
      ¬ AreConformalOnTriangulation genusTwoTwoCuspTriangulation a₁ a₂ := by
  obtain ⟨e₁, e₂, hne, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (f := fun e : Fin 12 ↦
      (genusTwoTwoCuspTriangulation.edgeStart e, genusTwoTwoCuspTriangulation.edgeEnd e)) (by simp)
  let a₁ : Fin 12 → ℝ := fun e ↦ if e = e₁ then 2 else 1
  refine ⟨a₁, fun _ ↦ 1, fun e ↦ by dsimp [a₁]; split_ifs <;> norm_num, fun _ ↦ one_pos, ?_⟩
  rintro ⟨u, hu⟩; have h1 := hu e₁; have h2 := hu e₂
  obtain ⟨hs, he⟩ := Prod.mk.inj hpair; rw [hs, he] at h1
  have hsinh : Real.sinh (a₁ e₁ / 2) = Real.sinh (a₁ e₂ / 2) := by rw [h1, ← h2]
  have hlt : Real.sinh (1 / 2 : ℝ) < Real.sinh (2 / 2 : ℝ) := Real.sinh_lt_sinh.mpr (by norm_num)
  simp only [a₁, ↓reduceIte, hne.symm] at hsinh; linarith
end Witnesses

end HyperbolicSurface
