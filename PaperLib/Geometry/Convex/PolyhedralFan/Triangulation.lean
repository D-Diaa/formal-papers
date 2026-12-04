module

public import PaperLib.Geometry.Convex.PolyhedralFan.BarycentricRefinement
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Face Fans, Simplex Triangulations, and Homothetic Simplex Subdivision

Constructs real polyhedral fans from finite salient finitely-generated cone collections
(`Convex.PolyhedralFan.ofSalientFG`), builds the face fan (`Convex.IsPolytope.faceFan`) of an
origin-interior convex polytope via polar duality with `normalFan`, proves existence of finite
simplex triangulations of full-dimensional convex polytopes
(`Convex.IsPolytope.exists_simplex_triangulation`), and constructs the equal-volume $1/m$ Kuhn
order-simplex subdivision of any full-dimensional simplex
(`Convex.IsSimplex.exists_homothetic_subdivision`), together with arbitrary-mesh diameter
corollaries and concrete Euclidean witnesses and sharpness examples.

## Main declarations

- **Finite salient cone collection & polytope face fan**:
  `Convex.PolyhedralFan.ofSalientFG`, `Convex.PolyhedralFan.ofSalientFG_cones_def`,
  `Convex.PolyhedralFan.mem_ofSalientFG_cones`, `Convex.IsPolytope.faceFan`,
  `Convex.IsPolytope.mem_faceFan_cones`, `Convex.IsPolytope.isComplete_faceFan`.
- **Polytope triangulation & Kuhn $1/m$ simplex subdivision**:
  `Convex.IsPolytope.exists_simplex_triangulation`,
  `Convex.IsSimplex.exists_homothetic_subdivision`,
  `Convex.IsSimplex.exists_subdivision_diam_lt`,
  `Convex.IsPolytope.exists_triangulation_diam_lt`.
- **Concrete Euclidean witnesses & sharpness**:
  `Convex.PolyhedralFan.exists_incomplete_maximalCones_volume_zero`,
  `Convex.exists_nonFullDim_polytope_no_simplex_triangulation`,
  `Convex.exists_simplex_subdivision_zero_fails`,
  `Convex.exists_stdEuclideanSimplex_two_subdivision_four`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex.PolyhedralFan

section SalientFG

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Construct a `PolyhedralFan` from a finite set `S` of finitely generated salient pointed cones
closed under faces and pairwise intersections being faces. -/
def ofSalientFG (S : Finset (PointedCone ℝ E))
    (hFG : ∀ σ ∈ S, σ.FG) (hSal : ∀ σ ∈ S, (σ : ConvexCone ℝ E).Salient)
    (hFaces : ∀ σ ∈ S, ∀ τ : PointedCone ℝ E, τ.IsFaceOf σ → τ ∈ S)
    (hInter : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (σ₁ ⊓ σ₂).IsFaceOf σ₁) :
    PolyhedralFan E where
  cones := (S : Set (PointedCone ℝ E))
  finite_cones := S.finite_toSet
  isFG _ h := hFG _ h
  salient _ h := hSal _ h
  mem_of_isFaceOf _ _ hσ hτ := hFaces _ hσ _ hτ
  inf_isFaceOf_left _ _ hσ₁ hσ₂ := hInter _ hσ₁ _ hσ₂

/-- Definitional unfolding of `(ofSalientFG ...).cones`. -/
theorem ofSalientFG_cones_def (S : Finset (PointedCone ℝ E))
    (hFG : ∀ σ ∈ S, σ.FG) (hSal : ∀ σ ∈ S, (σ : ConvexCone ℝ E).Salient)
    (hFaces : ∀ σ ∈ S, ∀ τ : PointedCone ℝ E, τ.IsFaceOf σ → τ ∈ S)
    (hInter : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (σ₁ ⊓ σ₂).IsFaceOf σ₁) :
    (ofSalientFG S hFG hSal hFaces hInter).cones = (S : Set (PointedCone ℝ E)) := rfl

/-- Membership in `(ofSalientFG ...).cones`. -/
@[simp, grind =]
theorem mem_ofSalientFG_cones {S : Finset (PointedCone ℝ E)}
    {hFG : ∀ σ ∈ S, σ.FG} {hSal : ∀ σ ∈ S, (σ : ConvexCone ℝ E).Salient}
    {hFaces : ∀ σ ∈ S, ∀ τ : PointedCone ℝ E, τ.IsFaceOf σ → τ ∈ S}
    {hInter : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (σ₁ ⊓ σ₂).IsFaceOf σ₁}
    {σ : PointedCone ℝ E} :
    σ ∈ (ofSalientFG S hFG hSal hFaces hInter).cones ↔ σ ∈ S := Iff.rfl

end SalientFG

end Convex.PolyhedralFan

namespace Convex

open _root_.PaperLib.Convex

section FaceFanAndTriangulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma normalPointedCone_polar_eq_hull {P G' : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P)
    (hG' : IsFace (InnerProductSpace.oneSidedPolar P) G') (hG'ne : G'.Nonempty) :
    normalPointedCone (InnerProductSpace.oneSidedPolar P) G' hG'.subset =
      PointedCone.hull ℝ (dualFace P G') := by
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨_, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
  · by_cases hu0 : u = 0
    · subst hu0; exact Submodule.zero_mem _
    · rw [mem_normalPointedCone_iff, mem_normalCone_iff_forall hG'.subset] at hu
      obtain ⟨y₀, hy₀⟩ := hG'ne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0'
      let t : ℝ := r / (2 * (‖u‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have htu_mem : t • u ∈ P' := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖u‖ + 1))]
        nlinarith [norm_nonneg u]
      have htu_le : ⟪t • u, u⟫ ≤ ⟪y₀, u⟫ := hu y₀ hy₀ (t • u) htu_mem
      have hm_pos : 0 < ⟪y₀, u⟫ := by
        rw [real_inner_smul_left] at htu_le
        exact lt_of_lt_of_le (mul_pos ht (real_inner_self_pos.mpr hu0)) htu_le
      let x : E := ⟪y₀, u⟫⁻¹ • u
      have hx_mem : x ∈ dualFace P G' := by
        refine ⟨?_, fun y hy ↦ ?_⟩
        · rw [← hP'', InnerProductSpace.mem_oneSidedPolar]
          intro y hy
          rw [real_inner_smul_right]
          exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith [hu y₀ hy₀ y hy])
        · have h_eq : ⟪y, u⟫ = ⟪y₀, u⟫ :=
            le_antisymm (hu y₀ hy₀ y (hG'.subset hy)) (hu y hy y₀ (hG'.subset hy₀))
          rw [real_inner_smul_right, h_eq, inv_mul_cancel₀ hm_pos.ne']
      have hu_eq : u = ⟪y₀, u⟫ • x := by
        simp [x, smul_smul, mul_inv_cancel₀ hm_pos.ne']
      rw [hu_eq]
      exact PointedCone.smul_mem _ hm_pos.le (PointedCone.subset_hull hx_mem)
  · obtain ⟨hxP, hx_eq⟩ := hx
    have hsub : G' ⊆ InnerProductSpace.oneSidedPolar P := hG'.subset
    change x ∈ (normalPointedCone (InnerProductSpace.oneSidedPolar P) G' hsub : Set E)
    rw [SetLike.mem_coe, mem_normalPointedCone_iff, mem_normalCone_iff_forall hsub]
    intro y₀ hy₀ y hyP'
    have hy1 : ⟪y, x⟫ ≤ 1 := by
      have hxP'' : x ∈ InnerProductSpace.oneSidedPolar P' := hP'' ▸ hxP
      exact InnerProductSpace.mem_oneSidedPolar.mp hxP'' y hyP'
    have hy₀1 : ⟪y₀, x⟫ = 1 := hx_eq y₀ hy₀
    linarith

/-- The **face fan** of a convex polytope `P` with `0 ∈ interior P`: its cones are the conic hulls
`PointedCone.hull ℝ F` over all proper faces `F ≠ P` of `P`. Realized via polar duality as the
normal fan of the one-sided polar `P°`. -/
def IsPolytope.faceFan {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    PolyhedralFan E :=
  (isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1.normalFan
    ⟨0, (isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).2.1⟩

/-- The cones of `hP.faceFan h0` are precisely the conic hulls `PointedCone.hull ℝ F` of proper
faces `F` of `P`. -/
theorem IsPolytope.mem_faceFan_cones {P : Set E} {hP : IsPolytope P} {h0 : (0 : E) ∈ interior P}
    {σ : PointedCone ℝ E} :
    σ ∈ (hP.faceFan h0).cones ↔
      ∃ F : Set E, IsFace P F ∧ F ≠ P ∧ σ = PointedCone.hull ℝ F := by
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP', h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let hInt' : (interior P').Nonempty := ⟨0, h0'⟩
  have hfan_eq : hP.faceFan h0 = hP'.normalFan hInt' := rfl
  rw [hfan_eq, IsPolytope.mem_normalFan_cones]
  constructor
  · rintro ⟨G', hG', hG'ne, rfl⟩
    refine ⟨dualFace P G', ?_, ?_, normalPointedCone_polar_eq_hull hP h0 hG' hG'ne⟩
    · have hf := isFace_dualFace_of_isPolytope hP' hG'
      rwa [hP''] at hf
    · intro hEq
      have h0mem : (0 : E) ∈ dualFace P G' := by rw [hEq]; exact interior_subset h0
      obtain ⟨y₀, hy₀⟩ := hG'ne
      have h1 := h0mem.2 y₀ hy₀
      simp at h1
  · rintro ⟨F, hF, hFP, rfl⟩
    let G' := dualFace P' F
    have hG' : IsFace P' G' := isFace_dualFace_of_isPolytope hP hF
    have hG'ne : G'.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have hinv := dualFace_dualFace_of_zero_mem_interior hP h0 hF
      change dualFace P G' = F at hinv
      rw [hEmp, dualFace_empty] at hinv
      exact hFP hinv.symm
    refine ⟨G', hG', hG'ne, ?_⟩
    rw [normalPointedCone_polar_eq_hull hP h0 hG' hG'ne,
      dualFace_dualFace_of_zero_mem_interior hP h0 hF]

/-- The face fan of a convex polytope with `0 ∈ interior P` is complete. -/
theorem IsPolytope.isComplete_faceFan {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) : (hP.faceFan h0).IsComplete :=
  (isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1.isComplete_normalFan
    ⟨0, (isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).2.1⟩

omit [FiniteDimensional ℝ E] in
private lemma scale_hull_mem_of_ne_zero {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) {y : E} (hy : y ∈ dualFace (InnerProductSpace.oneSidedPolar P) F)
    {b : E} (hb : b ∈ PointedCone.hull ℝ F) (hb0 : b ≠ 0) :
    0 < ⟪b, y⟫ ∧ (⟪b, y⟫)⁻¹ • b ∈ F := by
  classical
  have hb' : b ∈ Submodule.span (Nonneg ℝ) F := hb
  rw [Submodule.mem_span_set'] at hb'
  obtain ⟨m, c, v, hsum⟩ := hb'
  have hsum_c : ∑ i : Fin m, (c i : ℝ) = ⟪b, y⟫ := by
    rw [← hsum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm : c i • (v i : E) = (c i : ℝ) • (v i : E) := rfl
    rw [hsm, real_inner_smul_left, hy.2 (v i).1 (v i).2, mul_one]
  have hpos_sum : 0 < ∑ i : Fin m, (c i : ℝ) := by
    by_contra hle
    have h0 : ∑ i : Fin m, (c i : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ (c i).2)
    have hall0 : ∀ i : Fin m, (c i : ℝ) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (c j).2)).mp h0 i (Finset.mem_univ i)
    have hbzero : b = 0 := by
      rw [← hsum]; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show c i = 0 from Subtype.ext (hall0 i)]
    exact hb0 hbzero
  have hyb_pos : 0 < ⟪b, y⟫ := hsum_c ▸ hpos_sum
  refine ⟨hyb_pos, ?_⟩
  have hmem_F : Finset.univ.centerMass (fun i ↦ (c i : ℝ)) (fun i ↦ (v i).1) ∈ F :=
    (hF.convex hP.convex).centerMass_mem (fun i _ ↦ (c i).2) hpos_sum (fun i _ ↦ (v i).2)
  simpa [Finset.centerMass, hsum_c, hsum] using hmem_F

private lemma isFace_image_affineEquiv {P F : Set E} (e : E ≃ᵃ[ℝ] E) :
    IsFace (e '' P) (e '' F) ↔ IsFace P F := by
  have he (w : E) : e w = e.linear w + e 0 := by
    have h := e.map_vadd 0 w
    rw [vadd_eq_add, vadd_eq_add, add_zero] at h
    exact h
  rw [isFace_iff, isFace_iff]
  constructor
  · intro h hne
    obtain ⟨f, hf⟩ := h (hne.image e)
    let g : StrongDual ℝ E := (f.toLinearMap.comp e.linear.toLinearMap).toContinuousLinearMap
    refine ⟨g, ?_⟩
    ext x
    have hx : e x ∈ {y ∈ e '' P | ∀ z ∈ e '' P, f z ≤ f y} ↔ e x ∈ e '' F := by rw [hf]
    have hfa : ∀ y, f (e y) = f (e.linear y) + f (e 0) := fun y ↦ by rw [he y, map_add]
    have hg : ∀ y, g y = f (e.linear y) := fun y ↦ rfl
    change x ∈ F ↔ (x ∈ P ∧ ∀ y ∈ P, g y ≤ g x)
    constructor
    · intro hxF
      have hex := hx.mpr ⟨x, hxF, rfl⟩
      refine ⟨?_, fun y hyP ↦ ?_⟩
      · obtain ⟨z, hzP, hze⟩ := hex.1
        exact (e.injective hze) ▸ hzP
      · have := hex.2 (e y) ⟨y, hyP, rfl⟩
        rw [hg y, hg x]
        linarith [hfa y, hfa x]
    · intro ⟨hxP, hxle⟩
      have hex : e x ∈ e '' F := hx.mp ⟨⟨x, hxP, rfl⟩, by
        rintro _ ⟨y, hyP, rfl⟩
        have := hxle y hyP
        rw [hg y, hg x] at this
        linarith [hfa y, hfa x]⟩
      obtain ⟨z, hzF, hze⟩ := hex
      exact (e.injective hze) ▸ hzF
  · intro h hne
    obtain ⟨_, z, hzF, rfl⟩ := hne
    obtain ⟨f, hf⟩ := h ⟨z, hzF⟩
    let g : StrongDual ℝ E := (f.toLinearMap.comp e.symm.linear.toLinearMap).toContinuousLinearMap
    refine ⟨g, ?_⟩
    ext y'
    obtain ⟨x, rfl⟩ := e.surjective y'
    have hx : x ∈ {w ∈ P | ∀ u ∈ P, f u ≤ f w} ↔ x ∈ F := by rw [hf]
    have hfb : ∀ w, g (e w) = f w + g (e 0) := fun w ↦ by
      change f (e.symm.linear (e w)) = f w + f (e.symm.linear (e 0))
      rw [he w, map_add]
      have hlin : e.symm.linear (e.linear w) = w := by simp
      rw [hlin, map_add]
    change e x ∈ e '' F ↔ (e x ∈ e '' P ∧ ∀ y ∈ e '' P, g y ≤ g (e x))
    constructor
    · rintro ⟨a, haF, hae⟩
      have hax : a = x := e.injective hae
      subst hax
      have ha := hx.mpr haF
      refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
      rintro _ ⟨w, hwP, rfl⟩
      linarith [ha.2 w hwP, hfb w, hfb a]
    · rintro ⟨⟨a, haP, hae⟩, hale⟩
      have hax : a = x := e.injective hae
      subst hax
      have ha : a ∈ F := hx.mp ⟨haP, fun w hwP ↦ by
        have := hale (e w) ⟨w, hwP, rfl⟩
        linarith [hfb w, hfb a]⟩
      exact ⟨a, ha, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma exists_max_cone_of_isChain {Δ₀ : PolyhedralFan E}
    (S : Finset {σ : PointedCone ℝ E // σ ∈ Δ₀.cones ∧ σ ≠ ⊥})
    (hS : IsChain (fun a b : {σ : PointedCone ℝ E // σ ∈ Δ₀.cones ∧ σ ≠ ⊥} ↦ a.1 ≤ b.1) (S : Set _))
    (hSne : S.Nonempty) :
    ∃ m ∈ S, ∀ a ∈ S, a.1 ≤ m.1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_insert_self _ _, fun b hb ↦ by rw [Finset.mem_singleton.mp hb]⟩
    · obtain ⟨m, hm, hm_max⟩ := ih (hS.mono (by simp)) hsne
      have hne_am : a ≠ m := fun h ↦ has (h ▸ hm)
      rcases hS (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) hne_am with hle | hle
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hle
        · exact hm_max b hbs
      · refine ⟨a, Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact le_rfl
        · exact (hm_max b hbs).trans hle

private lemma cone_inter_isSimplex_and_face {Q : Set E} (hQ : IsPolytope Q)
    (h0 : (0 : E) ∈ interior Q)
    (σ : PointedCone ℝ E) (hσM : σ ∈ (hQ.faceFan h0).barycentricRefinement.maximalCones) :
    IsSimplex (Q ∩ (σ : Set E)) ∧
      ∀ τ ∈ (hQ.faceFan h0).barycentricRefinement.maximalCones,
        IsFace (Q ∩ (σ : Set E)) ((Q ∩ (σ : Set E)) ∩ (Q ∩ (τ : Set E))) := by
  classical
  let Δ₀ := hQ.faceFan h0
  let Δ := Δ₀.barycentricRefinement
  let n := Module.finrank ℝ E
  obtain ⟨hσ_mem, hσ_span⟩ := PolyhedralFan.mem_maximalCones.mp hσM
  obtain ⟨S, hS_chain, rfl⟩ := PolyhedralFan.mem_barycentricRefinement_cones.mp hσ_mem
  have hli : LinearIndependent ℝ (fun τ : S ↦ Δ₀.barycenter τ.1) :=
    Δ₀.linearIndependent_barycenter_of_isChain S hS_chain
  have hspan_range : Submodule.span ℝ (Set.range fun τ : S ↦ Δ₀.barycenter τ.1) = ⊤ := by
    have himg : Δ₀.barycenter '' (S : Set _) = Set.range fun τ : S ↦ Δ₀.barycenter τ.1 := by
      ext x; change (∃ a ∈ S, Δ₀.barycenter a = x) ↔ _; simp
    rw [← himg]
    have hsp : Submodule.span ℝ (PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) : Set E) =
        Submodule.span ℝ (Δ₀.barycenter '' (S : Set _)) := by
      refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
        (Submodule.span_mono PointedCone.subset_hull)
      exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ha ↦ Submodule.smul_mem _ (c : ℝ) ha) hx
    rw [← hsp, hσ_span]
  have hcard_S : S.card = n := by
    have hfe := finrank_span_eq_card hli
    rw [hspan_range, finrank_top, Fintype.card_coe] at hfe
    exact hfe.symm
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hn0 : n = 0 := by simpa using hcard_S.symm
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    let p : Fin (n + 1) → E := fun _ ↦ 0
    have hp : AffineIndependent ℝ p := by
      rw [affineIndependent_iff_linearIndependent_sub_zero]
      exact linearIndependent_iff.mpr fun l _ ↦ Finsupp.ext fun i ↦ by
        have hi0 : i.1 < 0 := hn0 ▸ i.2; omega
    let s0 : Affine.Simplex ℝ E n := ⟨p, hp⟩
    let empS : Finset {σ : PointedCone ℝ E // σ ∈ Δ₀.cones ∧ σ ≠ ⊥} := ∅
    have hs_eq : Q ∩ (PointedCone.hull ℝ (Δ₀.barycenter '' (empS : Set _)) : Set E) =
        s0.closedSimplex := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      simp only [Set.mem_inter_iff, interior_subset h0, SetLike.mem_coe, Submodule.zero_mem,
        and_self, true_iff]
      exact s0.point_mem_closedSimplex 0
    refine ⟨⟨inferInstance, s0, hs_eq⟩, fun τ _ ↦ ?_⟩
    have heq : (Q ∩ (PointedCone.hull ℝ (Δ₀.barycenter '' (empS : Set _)) : Set E)) ∩
        (Q ∩ (τ : Set E)) =
        Q ∩ (PointedCone.hull ℝ (Δ₀.barycenter '' (empS : Set _)) : Set E) := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0, τ.zero_mem]
    rw [heq]
    exact isFace_self _
  · obtain ⟨m, _, hm_max⟩ := exists_max_cone_of_isChain S hS_chain hSne
    obtain ⟨F_max, hF_max, hF_max_ne, hcone_eq⟩ := IsPolytope.mem_faceFan_cones.mp m.2.1
    obtain ⟨y, hy_df⟩ : (dualFace (InnerProductSpace.oneSidedPolar Q) F_max).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have hinv := dualFace_dualFace_of_zero_mem_interior hQ h0 hF_max
      rw [hEmp, dualFace_empty] at hinv
      exact hF_max_ne hinv.symm
    let x_fn : S → E := fun a ↦ (⟪Δ₀.barycenter a.1, y⟫)⁻¹ • Δ₀.barycenter a.1
    have hx_props : ∀ a : S, 0 < ⟪Δ₀.barycenter a.1, y⟫ ∧ x_fn a ∈ F_max ∧ ⟪x_fn a, y⟫ = 1 := by
      intro a
      have ha_mem : Δ₀.barycenter a.1 ∈ PointedCone.hull ℝ F_max := by
        rw [← hcone_eq]
        exact hm_max a.1 a.2 (Δ₀.barycenter_mem_cone a.1)
      obtain ⟨hpos, hxF⟩ := scale_hull_mem_of_ne_zero hQ hF_max hy_df ha_mem
        (Δ₀.barycenter_ne_zero a.1)
      refine ⟨hpos, hxF, ?_⟩
      simp [x_fn, real_inner_smul_left, inv_mul_cancel₀ hpos.ne']
    have hhull_eq : PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) =
        PointedCone.hull ℝ (Set.range x_fn) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, ha, rfl⟩
        have hx_in : x_fn ⟨a, ha⟩ ∈ PointedCone.hull ℝ (Set.range x_fn) :=
          PointedCone.subset_hull ⟨⟨a, ha⟩, rfl⟩
        have heq : Δ₀.barycenter a = (⟨⟪Δ₀.barycenter a, y⟫, (hx_props ⟨a, ha⟩).1.le⟩ : Nonneg ℝ) •
            x_fn ⟨a, ha⟩ := by
          change Δ₀.barycenter a = ⟪Δ₀.barycenter a, y⟫ • x_fn ⟨a, ha⟩
          simp [x_fn, smul_smul, mul_inv_cancel₀ (hx_props ⟨a, ha⟩).1.ne']
        rw [heq]
        exact Submodule.smul_mem _ _ hx_in
      · rintro _ ⟨a, rfl⟩
        have ha_in : Δ₀.barycenter a.1 ∈ PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) :=
          PointedCone.subset_hull ⟨a.1, a.2, rfl⟩
        have hx_eq : x_fn a =
            (⟨(⟪Δ₀.barycenter a.1, y⟫)⁻¹, inv_nonneg.mpr (hx_props a).1.le⟩ : Nonneg ℝ) •
            Δ₀.barycenter a.1 := rfl
        rw [hx_eq]
        exact Submodule.smul_mem _ _ ha_in
    have hli_x : LinearIndependent ℝ x_fn := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hc' : ∑ b : S, (c b * (⟪Δ₀.barycenter b.1, y⟫)⁻¹) • Δ₀.barycenter b.1 = 0 := by
        simpa [x_fn, smul_smul] using hc
      have hb0 := Fintype.linearIndependent_iff.mp hli _ hc' a
      exact (mul_eq_zero.mp hb0).resolve_right (inv_ne_zero (hx_props a).1.ne')
    let eS : Fin n ≃ S := (finCongr hcard_S.symm).trans S.equivFin.symm
    let p : Fin (n + 1) → E := Fin.cons 0 (x_fn ∘ eS)
    have hp : AffineIndependent ℝ p := by
      rw [affineIndependent_iff_linearIndependent_sub_zero]
      have hdiff : (fun i : Fin n ↦ p i.succ - p 0) = x_fn ∘ eS := by ext i; simp [p]
      rw [hdiff]
      exact hli_x.comp eS eS.injective
    let s : Affine.Simplex ℝ E n := ⟨p, hp⟩
    have hs_eq : Q ∩ (PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) : Set E) =
        s.closedSimplex := by
      rw [hhull_eq]
      have hrange_p : Set.range p = insert 0 (Set.range x_fn) := by
        ext z; simp only [p, Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
          Set.mem_insert_iff, Function.comp_apply]
        exact ⟨fun | Or.inl h => Or.inl h.symm | Or.inr ⟨i, h⟩ => Or.inr ⟨eS i, h⟩,
          fun | Or.inl h => Or.inl h.symm | Or.inr ⟨a, h⟩ => Or.inr ⟨eS.symm a, by simpa using h⟩⟩
      refine Set.Subset.antisymm (fun z ⟨hzQ, hzcone⟩ ↦ ?_) ?_
      · have hz_img : z ∈ PointedCone.hull ℝ (x_fn '' Set.univ) := by simpa using hzcone
        obtain ⟨c, -, hc_nn, hcz⟩ := PointedCone.mem_hull_image_iff_linearCombination.mp hz_img
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hcz
        have hyz_le : ⟪z, y⟫ ≤ 1 :=
          InnerProductSpace.mem_oneSidedPolar.mp hy_df.1 z hzQ
        have hsum_c : ∑ a : S, c a = ⟪z, y⟫ := by
          rw [← hcz, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [real_inner_smul_left, (hx_props a).2.2, mul_one]
        let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ a : S, c a) (c ∘ eS)
        have hw_nn : ∀ i, 0 ≤ w i := by
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [w, Fin.cons_zero]
            exact sub_nonneg.mpr (hsum_c.symm ▸ hyz_le)
          · simp [w, hc_nn]
        have hw_sum : ∑ i, w i = 1 := by
          rw [Fin.sum_univ_succ]
          simp only [w, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
          have hsum_e : ∑ j : Fin n, c (eS j) = ∑ a : S, c a :=
            Fintype.sum_equiv eS _ _ fun _ ↦ rfl
          linarith
        have hw_pt : ∑ i, w i • p i = z := by
          rw [Fin.sum_univ_succ]
          simp only [w, p, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add,
            Function.comp_apply]
          have hsum_e : ∑ j : Fin n, c (eS j) • x_fn (eS j) = ∑ a : S, c a • x_fn a :=
            Fintype.sum_equiv eS _ _ fun _ ↦ rfl
          rw [hsum_e, hcz]
        exact s.mem_closedSimplex_iff.mpr ⟨w, hw_nn, hw_sum, hw_pt⟩
      · rw [Affine.Simplex.closedSimplex_def, hrange_p]
        refine convexHull_min ?_ (hQ.convex.inter (PointedCone.hull ℝ (Set.range x_fn)).convex)
        rintro z (rfl | ⟨a, rfl⟩)
        · exact ⟨interior_subset h0, Submodule.zero_mem _⟩
        · exact ⟨hF_max.subset (hx_props a).2.1, PointedCone.subset_hull ⟨a, rfl⟩⟩
    refine ⟨⟨inferInstance, s, hs_eq⟩, fun τ hτM ↦ ?_⟩
    obtain ⟨hτ_mem, -⟩ := PolyhedralFan.mem_maximalCones.mp hτM
    have hface_cone : (PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) ⊓ τ).IsFaceOf
        (PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _))) :=
      Δ.inf_isFaceOf_left hσ_mem hτ_mem
    let K : Finset (Fin (n + 1)) :=
      insert 0 ((Finset.univ.filter fun j : Fin n ↦ x_fn (eS j) ∈ τ).map (Fin.succEmb n))
    have hinter_eq : (Q ∩ (PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) : Set E)) ∩
        (Q ∩ (τ : Set E)) = s.faceSet K := by
      rw [hs_eq]
      refine Set.Subset.antisymm (fun z ⟨hzs, _, hzτ⟩ ↦ ?_) ?_
      · obtain ⟨w, hw_nn, hw_sum, hwz⟩ := s.mem_closedSimplex_iff.mp hzs
        have hsum_pos : ∑ j : Fin n, w j.succ • x_fn (eS j) ∈ τ := by
          have hz_eq : z = ∑ j : Fin n, w j.succ • x_fn (eS j) := by
            rw [← hwz, Fin.sum_univ_succ]; simp [s, p]
          exact hz_eq ▸ hzτ
        have hsupp : ∀ j : Fin n, 0 < w j.succ → x_fn (eS j) ∈ τ := by
          intro j hj
          have hin : x_fn (eS j) ∈ PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) := by
            rw [hhull_eq]; exact PointedCone.subset_hull ⟨eS j, rfl⟩
          have hrest_in : ∑ k ∈ Finset.univ.erase j, w k.succ • x_fn (eS k) ∈
              PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) :=
            Submodule.sum_mem _ fun k _ ↦ PointedCone.smul_mem _ (hw_nn k.succ) (by
              rw [hhull_eq]; exact PointedCone.subset_hull ⟨eS k, rfl⟩)
          have htot_in : w j.succ • x_fn (eS j) +
              ∑ k ∈ Finset.univ.erase j, w k.succ • x_fn (eS k) ∈
              PointedCone.hull ℝ (Δ₀.barycenter '' (S : Set _)) ⊓ τ := by
            have hadd : w j.succ • x_fn (eS j) +
                ∑ k ∈ Finset.univ.erase j, w k.succ • x_fn (eS k) =
                ∑ k : Fin n, w k.succ • x_fn (eS k) :=
              Finset.add_sum_erase _ (fun k ↦ w k.succ • x_fn (eS k)) (Finset.mem_univ j)
            rw [hadd]
            exact ⟨Submodule.sum_mem _ fun k _ ↦ PointedCone.smul_mem _ (hw_nn k.succ)
              (by rw [hhull_eq]; exact PointedCone.subset_hull ⟨eS k, rfl⟩), hsum_pos⟩
          exact (hface_cone.mem_of_smul_add_mem hin hrest_in hj htot_in).2
        have hsum_w : ∑ i ∈ K, w i = 1 := by
          rw [← hw_sum]
          refine Finset.sum_subset (Finset.subset_univ K) fun i _ hi ↦ ?_
          by_contra hne
          have hpos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hne)
          induction i using Fin.cases with
          | zero => exact hi (Finset.mem_insert_self _ _)
          | succ j =>
            exact hi (Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsupp j hpos⟩, rfl⟩))
        have hsum_pt : ∑ i ∈ K, w i • s.points i = z := by
          rw [← hwz]
          refine Finset.sum_subset (Finset.subset_univ K) fun i _ hi ↦ ?_
          by_contra hne
          have hpos : 0 < w i := by
            refine lt_of_le_of_ne (hw_nn i) fun h0 ↦ hne ?_
            simp [← h0]
          induction i using Fin.cases with
          | zero => exact hi (Finset.mem_insert_self _ _)
          | succ j =>
            exact hi (Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsupp j hpos⟩, rfl⟩))
        have hcm : K.centerMass w s.points = z := by
          simp [Finset.centerMass, hsum_w, hsum_pt]
        rw [← hcm, Affine.Simplex.faceSet_def]
        exact Finset.centerMass_mem_convexHull K (fun i _ ↦ hw_nn i)
          (hsum_w ▸ zero_lt_one) (fun i hi ↦ ⟨i, hi, rfl⟩)
      · rw [Affine.Simplex.faceSet_def]
        refine convexHull_min ?_ (s.convex_closedSimplex.inter (hQ.convex.inter τ.convex))
        rintro _ ⟨i, hiK, rfl⟩
        rcases Finset.mem_insert.mp hiK with rfl | hj
        · exact ⟨s.point_mem_closedSimplex 0, interior_subset h0, τ.zero_mem⟩
        · obtain ⟨j, hjf, rfl⟩ := Finset.mem_map.mp hj
          have hxτ : x_fn (eS j) ∈ τ := (Finset.mem_filter.mp hjf).2
          exact ⟨s.point_mem_closedSimplex j.succ, hF_max.subset (hx_props (eS j)).2.1, hxτ⟩
    have hface_s : IsFace s.closedSimplex (s.faceSet K) :=
      (isFace_closedSimplex_iff s).mpr ⟨(K : Set (Fin (n + 1))), Affine.Simplex.faceSet_def s K⟩
    rw [← hs_eq, ← hinter_eq] at hface_s
    exact hface_s

private lemma exists_simplex_triangulation_zero_interior [MeasurableSpace E] [BorelSpace E]
    {Q : Set E} (hQ : IsPolytope Q) (h0 : (0 : E) ∈ interior Q) :
    ∃ (N : ℕ) (T : Fin N → Set E),
      0 < N ∧
      Q = ⋃ i, T i ∧
      (∀ i, IsSimplex (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → volume (T i ∩ T j) = 0) ∧
      (∀ i j, IsFace (T i) (T i ∩ T j)) := by
  classical
  let Δ := (hQ.faceFan h0).barycentricRefinement
  have hΔ_comp : Δ.IsComplete :=
    PolyhedralFan.isComplete_barycentricRefinement (hQ.isComplete_faceFan h0)
  let M := Δ.maximalCones
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have huniv := PolyhedralFan.iUnion_maximalCones_eq_univ hΔ_comp
    rw [show M = Δ.maximalCones from rfl] at hemp
    rw [hemp] at huniv
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at huniv
    exact Set.univ_nonempty.ne_empty huniv.symm
  let N := M.card
  let eM : Fin N ≃ M := M.equivFin.symm
  let T : Fin N → Set E := fun i ↦ Q ∩ ((eM i).1 : Set E)
  refine ⟨N, T, Finset.card_pos.mpr hM_ne, ?_, ?_, ?_, ?_, ?_⟩
  · have hunion : (⋃ σ ∈ M, (σ : Set E)) = Set.univ :=
      PolyhedralFan.iUnion_maximalCones_eq_univ hΔ_comp
    ext x
    simp only [Set.mem_iUnion, T]
    constructor
    · intro hxQ
      have hx_u : x ∈ ⋃ σ ∈ M, (σ : Set E) := hunion ▸ Set.mem_univ x
      simp only [Set.mem_iUnion] at hx_u
      obtain ⟨σ, hσM, hxσ⟩ := hx_u
      exact ⟨eM.symm ⟨σ, hσM⟩, hxQ, by simpa using hxσ⟩
    · rintro ⟨i, hxQ, -⟩; exact hxQ
  · intro i
    exact (cone_inter_isSimplex_and_face hQ h0 (eM i).1 (eM i).2).1
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hopen : IsOpen (interior (T i) ∩ interior (T j)) := isOpen_interior.inter isOpen_interior
    have hpos : 0 < volume (interior (T i) ∩ interior (T j)) :=
      hopen.measure_pos volume ⟨x, hxi, hxj⟩
    have hsub : interior (T i) ∩ interior (T j) ⊆ ((eM i).1 : Set E) ∩ ((eM j).1 : Set E) :=
      fun z ⟨hzi, hzj⟩ ↦ ⟨(interior_subset hzi).2, (interior_subset hzj).2⟩
    have hne_cone : (eM i).1 ≠ (eM j).1 := fun heq ↦ hij (eM.injective (Subtype.ext heq))
    have hzero : volume (interior (T i) ∩ interior (T j)) = 0 :=
      measure_mono_null hsub (Δ.volume_inter_maximalCones_eq_zero (eM i).2 (eM j).2 hne_cone)
    exact hpos.ne' hzero
  · intro i j hij
    have hsub : T i ∩ T j ⊆ ((eM i).1 : Set E) ∩ ((eM j).1 : Set E) :=
      fun z ⟨hzi, hzj⟩ ↦ ⟨hzi.2, hzj.2⟩
    have hne_cone : (eM i).1 ≠ (eM j).1 := fun heq ↦ hij (eM.injective (Subtype.ext heq))
    exact measure_mono_null hsub (Δ.volume_inter_maximalCones_eq_zero (eM i).2 (eM j).2 hne_cone)
  · intro i j
    exact (cone_inter_isSimplex_and_face hQ h0 (eM i).1 (eM i).2).2 (eM j).1 (eM j).2

/-- Every full-dimensional convex polytope `P` (`(interior P).Nonempty`) in a finite-dimensional
real inner product space admits a finite simplex triangulation: a covering by finitely many
full-dimensional simplices `T i` meeting face-to-face with disjoint interiors and measure-zero
pairwise intersections. -/
theorem IsPolytope.exists_simplex_triangulation [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : IsPolytope P) (hInt : (interior P).Nonempty) :
    ∃ (N : ℕ) (T : Fin N → Set E),
      0 < N ∧
      P = ⋃ i, T i ∧
      (∀ i, IsSimplex (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → volume (T i ∩ T j) = 0) ∧
      (∀ i j, IsFace (T i) (T i ∩ T j)) := by
  obtain ⟨p₀, hp₀⟩ := hInt
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (-p₀)
  let Q : Set E := e '' P
  have hQ_eq : Q = (-p₀) +ᵥ P := by
    ext x
    simp only [Q, e, AffineEquiv.vaddConst_apply, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h ▸ add_comm _ _⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h ▸ add_comm _ _⟩⟩
  have hQ : IsPolytope Q := by
    classical
    obtain ⟨S, rfl⟩ := hP
    exact ⟨S.image e, by rw [Finset.coe_image]; exact (e.toAffineMap.image_convexHull _).symm⟩
  have h0Q : (0 : E) ∈ interior Q := by
    rw [hQ_eq, interior_vadd]
    exact ⟨p₀, hp₀, by simp⟩
  obtain ⟨N, S, hN, hcov, hSimp, hDisj, hVol, hFace⟩ :=
    exists_simplex_triangulation_zero_interior hQ h0Q
  refine ⟨N, fun i ↦ e.symm '' S i, hN, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image, e.symm_apply_eq]
    constructor
    · intro hxP
      have hxQ : e x ∈ ⋃ i, S i := hcov ▸ ⟨x, hxP, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxQ
      exact ⟨i, e x, hi, rfl⟩
    · rintro ⟨i, y, hyS, hye⟩
      have hyQ : y ∈ Q := hcov.symm ▸ Set.mem_iUnion.mpr ⟨i, hyS⟩
      obtain ⟨z, hzP, hze⟩ := hyQ
      have hzx : z = x := by
        have : e z = e x := hze.trans hye
        exact e.injective this
      exact hzx ▸ hzP
  · intro i
    exact (hSimp i).image_affineEquiv e.symm
  · intro i j hij
    have he_int (A : Set E) : interior (e.symm '' A) = e.symm '' interior A :=
      (e.symm.toContinuousAffineEquiv.toHomeomorph.image_interior A).symm
    rw [he_int, he_int, Set.disjoint_left]
    rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy2, heq⟩
    rw [e.symm.injective heq] at hy2
    exact Set.disjoint_left.mp (hDisj i j hij) hx1 hy2
  · intro i j hij
    rw [← Set.image_inter e.symm.injective]
    have hvol : volume (e.symm '' (S i ∩ S j)) = volume (S i ∩ S j) := by
      have hsub : e.symm '' (S i ∩ S j) = p₀ +ᵥ (S i ∩ S j) := by
        ext x
        simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, by
            have h1 : e.symm y = y + p₀ := by simp [e]
            rw [h1, add_comm]⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y, hy, by simp [e, add_comm]⟩
      rw [hsub, measure_vadd]
    rw [hvol]
    exact hVol i j hij
  · intro i j
    rw [← Set.image_inter e.symm.injective, isFace_image_affineEquiv e.symm]
    exact hFace i j

end FaceFanAndTriangulation

section KuhnSubdivision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def ordSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {t | (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧ Antitone t}

private lemma mem_interior_ordSimplex {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ interior (ordSimplex n)) :
    (∀ j, 0 < w j ∧ w j < 1) ∧ StrictAnti w := by
  have hw_sub : w ∈ ordSimplex n := interior_subset hw
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw
  obtain ⟨ε, hε, hball⟩ := hw
  have hmem (v : Fin n → ℝ) (hv : ∀ j, |v j - w j| < ε) : v ∈ ordSimplex n :=
    hball (Metric.mem_ball.mpr (by
      rw [dist_pi_lt_iff hε]
      intro j; simpa [Real.dist_eq] using hv j))
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · have h := hmem (Function.update w j (w j - ε / 2)) (fun k ↦ by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε)]; linarith
      · simp [hk, hε])
    have hj := (h.1 j).1; simp at hj; linarith
  · have h := hmem (Function.update w j (w j + ε / 2)) (fun k ↦ by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self, add_sub_cancel_left,
          abs_of_pos (half_pos hε)]; linarith
      · simp [hk, hε])
    have hj := (h.1 j).2; simp at hj; linarith
  · have hle : w j ≤ w i := hw_sub.2 hij.le
    by_contra hnot
    have heq : w j = w i := le_antisymm hle (not_lt.mp hnot)
    have h := hmem (Function.update w j (w j + ε / 2)) (fun k ↦ by
      by_cases hk : k = j
      · subst hk; rw [Function.update_self, add_sub_cancel_left,
          abs_of_pos (half_pos hε)]; linarith
      · simp [hk, hε])
    have hanti := h.2 hij.le
    rw [Function.update_self, Function.update_of_ne hij.ne] at hanti
    linarith

private lemma sum_range_smul_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    (t : ℕ → ℝ) (u : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range n, t j • (u (j + 1) - u j) =
      (∑ k ∈ Finset.range n, (t k - t (k + 1)) • u (k + 1)) + t n • u n - t 0 • u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [smul_sub, sub_smul]
    abel

private lemma sum_fin_consec_sub {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (t : Fin n → ℝ) (u : Fin (n + 1) → M) (hu0 : u 0 = 0) :
    ∑ j : Fin n, t j • (u j.succ - u j.castSucc) =
      ∑ k : Fin n, (t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0) • u k.succ := by
  let t' : ℕ → ℝ := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else 0
  let u' : ℕ → M := fun k ↦ if hk : k < n + 1 then u ⟨k, hk⟩ else 0
  have h1 : ∑ j : Fin n, t j • (u j.succ - u j.castSucc) =
      ∑ j ∈ Finset.range n, t' j • (u' (j + 1) - u' j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjn : j.1 < n := j.2
    simp [t', u', hjn]; rfl
  have h2 : ∑ k : Fin n, (t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0) • u k.succ =
      ∑ k ∈ Finset.range n, (t' k - t' (k + 1)) • u' (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkn : k.1 < n := k.2
    simp [t', u', hkn]; rfl
  rw [h1, h2, sum_range_smul_sub]
  have htn : t' n = 0 := by simp [t']
  have hu0' : u' 0 = 0 := by simp [u', hu0]
  simp [htn, hu0']

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_consec_edges {n : ℕ} (s : Affine.Simplex ℝ E n) :
    LinearIndependent ℝ (fun j : Fin n ↦ s.points j.succ - s.points j.castSucc) := by
  have hli0 := s.linearIndependent_points_succ_sub_zero
  rw [linearIndependent_iff']
  intro t c hc i hit
  let f : Fin n → ℝ := fun j ↦ if j ∈ t then c j else 0
  have hc_full : ∑ j : Fin n, f j • (s.points j.succ - s.points j.castSucc) = 0 := by
    simpa [f, Finset.sum_ite_mem, Finset.univ_inter] using hc
  let u : Fin (n + 1) → E := fun k ↦ s.points k - s.points 0
  have hu0 : u 0 = 0 := sub_self _
  have hdiff_eq : ∀ j : Fin n, s.points j.succ - s.points j.castSucc = u j.succ - u j.castSucc :=
    fun j ↦ by simp [u]
  simp_rw [hdiff_eq] at hc_full
  rw [sum_fin_consec_sub f u hu0] at hc_full
  have hd0 : ∀ k : Fin n, (f k - if h : k.1 + 1 < n then f ⟨k.1 + 1, h⟩ else 0) = 0 :=
    fun k ↦ (linearIndependent_iff'.mp hli0) Finset.univ _ hc_full k (Finset.mem_univ k)
  have htail : ∀ d : ℕ, ∀ k : Fin n, n - k.1 ≤ d → f k = 0 := by
    intro d
    induction d with
    | zero => intro k hk; have := k.2; omega
    | succ d ih =>
      intro k hk
      have hdk := hd0 k
      split_ifs at hdk with h
      · have ihk := ih ⟨k.1 + 1, h⟩ (by dsimp; omega)
        linarith
      · rw [sub_zero] at hdk; exact hdk
  have hfi := htail n i (by omega)
  simpa [f, hit] using hfi

private lemma volume_affine_perm_inv_scale [MeasurableSpace E] [BorelSpace E]
    {n m : ℕ} (hm : 0 < m) (Ψ : (Fin n → ℝ) ≃ᵃ[ℝ] E)
    (π : Equiv.Perm (Fin n)) (A₀ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (hA_lin : ∀ u j, A₀.linear u j = (m : ℝ)⁻¹ * u (π j)) (K : Set E) :
    volume (((Ψ.symm.trans (A₀.trans Ψ)) : E ≃ᵃ[ℝ] E) '' K) =
      ENNReal.ofReal ((m : ℝ)⁻¹ ^ n) * volume K := by
  let T_aff : E ≃ᵃ[ℝ] E := Ψ.symm.trans (A₀.trans Ψ)
  have hvol_vadd : volume (T_aff '' K) = volume ((T_aff.linear : E →ₗ[ℝ] E) '' K) := by
    have heq : T_aff '' K = T_aff 0 +ᵥ ((T_aff.linear : E →ₗ[ℝ] E) '' K) := by
      ext z
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      have hlin : ∀ x : E, T_aff x = T_aff 0 + T_aff.linear x := fun x ↦ by
        have hv : T_aff x = T_aff.linear x +ᵥ T_aff 0 := by
          have h := T_aff.map_vadd 0 x
          rw [vadd_eq_add, vadd_eq_add, add_zero] at h
          exact h
        rw [vadd_eq_add] at hv
        rw [hv, add_comm]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨T_aff.linear x, ⟨x, hx, rfl⟩, (hlin x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hlin x⟩
    rw [heq, measure_vadd]
  rw [hvol_vadd, Measure.addHaar_image_linearMap]
  have hdet_conj : LinearMap.det (T_aff.linear : E →ₗ[ℝ] E) =
      LinearMap.det (A₀.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    have hcomp : (T_aff.linear : E →ₗ[ℝ] E) =
        (Ψ.linear : (Fin n → ℝ) →ₗ[ℝ] E).comp
          ((A₀.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
            (Ψ.linear.symm : E →ₗ[ℝ] (Fin n → ℝ))) := rfl
    rw [hcomp]
    exact LinearMap.det_conj (A₀.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) Ψ.linear
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u j ↦ u (π j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_eq : (A₀.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      ((m : ℝ)⁻¹ • LinearMap.id).comp P := by
    ext u j
    simp [hA_lin, P]
  have hdet_P : |LinearMap.det P| = 1 := by
    have hfin : IsOfFinOrder π := isOfFinOrder_of_finite π
    obtain ⟨k, hk0, hk⟩ := hfin.exists_pow_eq_one
    have hP_pow : ∀ r : ℕ, P ^ r =
        { toFun := fun u j ↦ u ((π ^ r) j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } := by
      intro r
      induction r with
      | zero => ext u j; simp
      | succ r ih =>
        refine LinearMap.ext fun u ↦ funext fun j ↦ ?_
        rw [pow_succ']
        change P ((P ^ r) u) j = u ((π ^ (r + 1)) j)
        rw [ih]
        dsimp [P]
        rw [← Equiv.Perm.mul_apply, ← pow_succ]
    have hPk : P ^ k = 1 := by ext u j; rw [hP_pow k, hk]; rfl
    have hdetk : (LinearMap.det P) ^ k = 1 := by
      rw [← map_pow LinearMap.det P k, hPk, map_one]
    have habs_k : |LinearMap.det P| ^ k = 1 := by rw [← abs_pow, hdetk, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk0.ne').mp habs_k
  have hdet_L : |LinearMap.det (A₀.linear : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = (m : ℝ)⁻¹ ^ n := by
    rw [hL_eq, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_fin_fun, abs_mul, hdet_P, mul_one, abs_of_nonneg (by positivity)]
  rw [hdet_conj, hdet_L]

/-- **Kuhn / Freudenthal equal-volume $1/m$ subdivision** of any full-dimensional simplex `K`:
for every positive integer `m`, `K` is covered by `m ^ (Module.finrank ℝ E)` simplices `S i`
with disjoint interiors, measure-zero pairwise overlaps, equal volume
`ENNReal.ofReal ((m : ℝ)⁻¹ ^ Module.finrank ℝ E) * volume K`, and diameters bounded by
`(Module.finrank ℝ E : ℝ) * Metric.diam K / m`. -/
theorem IsSimplex.exists_homothetic_subdivision [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsSimplex K) {m : ℕ} (hm : 0 < m) :
    ∃ S : Fin (m ^ Module.finrank ℝ E) → Set E,
      K = ⋃ i, S i ∧
      (∀ i, IsSimplex (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ∧
      (∀ i j, i ≠ j → volume (S i ∩ S j) = 0) ∧
      (∀ i, volume (S i) = ENNReal.ofReal ((m : ℝ)⁻¹ ^ Module.finrank ℝ E) * volume K) ∧
      (∀ i, Metric.diam (S i) ≤ (Module.finrank ℝ E : ℝ) * Metric.diam K / (m : ℝ)) := by
  classical
  let n := Module.finrank ℝ E
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  let v : Fin n → E := fun j ↦ s.points j.succ - s.points j.castSucc
  have hv_li : LinearIndependent ℝ v := linearIndependent_consec_edges s
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hfr := finrank_span_eq_card hv_li
    rw [Fintype.card_fin] at hfr
    exact (Submodule.eq_top_of_finrank_eq hfr).ge
  let b : Module.Basis (Fin n) ℝ E := Module.Basis.mk hv_li hspan_top
  have hb_coe : ∀ j : Fin n, b j = v j := fun j ↦ by simp [b]
  let Ψ : (Fin n → ℝ) ≃ᵃ[ℝ] E :=
    b.equivFun.symm.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (s.points 0))
  have hΨ_apply (t : Fin n → ℝ) : Ψ t = s.points 0 + ∑ j : Fin n, t j • v j := by
    simp only [Ψ, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.vaddConst_apply, vadd_eq_add, Module.Basis.equivFun_symm_apply, hb_coe]
    exact add_comm _ _
  let u_vec : Fin (n + 1) → E := fun k ↦ s.points k - s.points 0
  have hu0 : u_vec 0 = 0 := sub_self _
  have htel_vec (t : Fin n → ℝ) :
      ∑ j : Fin n, t j • v j =
        ∑ k : Fin n, (t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0) • u_vec k.succ := by
    have hv_eq : v = fun j : Fin n ↦ u_vec j.succ - u_vec j.castSucc := funext fun j ↦ by
      simp [v, u_vec]
    rw [hv_eq, sum_fin_consec_sub t u_vec hu0]
  have hshift_pts (α : Fin (n + 1) → ℝ) (hsum : ∑ i, α i = 1) :
      ∑ i, α i • s.points i = s.points 0 + ∑ k : Fin n, α k.succ • u_vec k.succ := by
    have h1 : ∑ i : Fin (n + 1), α i • u_vec i =
        (∑ i, α i • s.points i) - (∑ i, α i) • s.points 0 := by
      simp [u_vec, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [hsum, one_smul] at h1
    rw [Fin.sum_univ_succ, hu0, smul_zero, zero_add] at h1
    have h2 := eq_add_of_sub_eq h1.symm
    rw [h2, add_comm]
  have hΨ_ord : Ψ '' ordSimplex n = s.closedSimplex := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hΨ_apply]
      let α : Fin (n + 1) → ℝ := Fin.cons (if h : 0 < n then 1 - t ⟨0, h⟩ else 1)
        (fun k ↦ t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0)
      have hα_nn : ∀ i, 0 ≤ α i := by
        intro i
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · dsimp only [α]; rw [Fin.cons_zero]
          split_ifs with h
          · linarith [(ht.1 ⟨0, h⟩).2]
          · norm_num
        · dsimp only [α]; rw [Fin.cons_succ]
          split_ifs with h
          · exact sub_nonneg.mpr (ht.2 (show k ≤ ⟨k.1 + 1, h⟩ from Nat.le_succ k.1))
          · rw [sub_zero]; exact (ht.1 k).1
      have hα_sum : ∑ i : Fin (n + 1), α i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [α, Fin.cons_zero, Fin.cons_succ]
        let t' : ℕ → ℝ := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else 0
        have htel : ∑ k : Fin n, (t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0) =
            t' 0 - t' n := by
          calc ∑ k : Fin n, (t k - if h : k.1 + 1 < n then t ⟨k.1 + 1, h⟩ else 0)
              = ∑ k ∈ Finset.range n, (t' k - t' (k + 1)) := by
                rw [← Fin.sum_univ_eq_sum_range (fun k ↦ t' k - t' (k + 1))]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hkn : k.1 < n := k.2
                simp [t', hkn]
            _ = t' 0 - t' n := Finset.sum_range_sub' t' n
        have htn : t' n = 0 := by simp [t']
        rw [htel, htn, sub_zero]
        by_cases h0n : 0 < n <;> simp [t', h0n]
      have hα_pt : ∑ i : Fin (n + 1), α i • s.points i = s.points 0 + ∑ j : Fin n, t j • v j := by
        rw [hshift_pts α hα_sum, htel_vec]
        simp [α]
      exact s.mem_closedSimplex_iff.mpr ⟨α, hα_nn, hα_sum, hα_pt⟩
    · intro hz
      obtain ⟨α, hα_nn, hα_sum, hα_pt⟩ := s.mem_closedSimplex_iff.mp hz
      let t : Fin n → ℝ := fun j ↦ ∑ k : Fin n, if j ≤ k then α k.succ else 0
      refine ⟨t, ⟨fun j ↦ ⟨Finset.sum_nonneg fun k _ ↦ by
          by_cases hjk : j ≤ k <;> simp [hjk, hα_nn k.succ], ?_⟩,
          fun i j hij ↦ Finset.sum_le_sum fun k _ ↦ by
            split_ifs with hik hjk
            · exact le_rfl
            · exact absurd (hij.trans hik) hjk
            · exact hα_nn k.succ
            · exact le_rfl⟩, ?_⟩
      · calc t j ≤ ∑ k : Fin n, α k.succ :=
              Finset.sum_le_sum fun k _ ↦ by by_cases hjk : j ≤ k <;> simp [hjk, hα_nn k.succ]
          _ ≤ α 0 + ∑ k : Fin n, α k.succ := le_add_of_nonneg_left (hα_nn 0)
          _ = 1 := by rw [← Fin.sum_univ_succ, hα_sum]
      · rw [hΨ_apply, htel_vec, ← hα_pt, hshift_pts α hα_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        dsimp [t]
        split_ifs with h
        · rw [← Finset.sum_sub_distrib]
          have hsingle : ∀ x : Fin n,
              ((if k ≤ x then α x.succ else 0) -
                (if (⟨k.1 + 1, h⟩ : Fin n) ≤ x then α x.succ else 0)) =
                if x = k then α k.succ else 0 := by
            intro x
            by_cases hxk : x = k
            · subst hxk
              have hnot : ¬ (⟨x.1 + 1, h⟩ : Fin n) ≤ x := by simp [Fin.le_def]
              simp [hnot]
            · by_cases hkx : k ≤ x
              · have hlt : k.1 < x.1 := lt_of_le_of_ne hkx (Fin.val_ne_iff.mpr hxk).symm
                have hsucc : (⟨k.1 + 1, h⟩ : Fin n) ≤ x := Fin.le_def.mpr hlt
                simp [hkx, hsucc, hxk]
              · have hnot : ¬ (⟨k.1 + 1, h⟩ : Fin n) ≤ x := fun hle ↦
                  hkx (le_trans (Fin.le_def.mpr (Nat.le_succ k.1)) hle)
                simp [hkx, hnot, hxk]
          simp [hsingle]
        · have hlast : ∀ x : Fin n, (if k ≤ x then α x.succ else 0) =
              if x = k then α k.succ else 0 := fun x ↦ by
            by_cases hxk : x = k
            · subst hxk; simp
            · have hnot : ¬ k ≤ x := fun hle ↦ by
                have := x.2; have : k.1 < x.1 := lt_of_le_of_ne hle (Fin.val_ne_iff.mpr hxk).symm
                omega
              simp [hnot, hxk]
          simp [hlast]
  let A (l : Fin n → Fin m) : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
    let π := Tuple.sortDesc l
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun u j ↦ (m : ℝ)⁻¹ * u (π j)
        map_add' := fun u w ↦ funext fun j ↦ by simp [mul_add]
        map_smul' := fun r u ↦ funext fun j ↦ by simp; ring
        invFun := fun w i ↦ (m : ℝ) * w (π.symm i)
        left_inv := fun u ↦ funext fun i ↦ by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          simp [mul_inv_cancel_left₀ hm0]
        right_inv := fun w ↦ funext fun j ↦ by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          simp [inv_mul_cancel_left₀ hm0] }
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ fun j ↦ ((l (π j) : ℕ) : ℝ) / (m : ℝ))
  have hA_apply (l : Fin n → Fin m) (u : Fin n → ℝ) (j : Fin n) :
      A l u j = (((l (Tuple.sortDesc l j) : ℕ) : ℝ) + u (Tuple.sortDesc l j)) / (m : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    dsimp [A]
    field_simp [hm0]
    ring
  have hA_mem (l : Fin n → Fin m) {u : Fin n → ℝ} (hu : u ∈ ordSimplex n) :
      A l u ∈ ordSimplex n := by
    let π := Tuple.sortDesc l
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · rw [hA_apply]
      exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (hu.1 _).1) hm_pos.le
    · rw [hA_apply, div_le_one hm_pos]
      have h1 : (l (π j) : ℕ) + 1 ≤ m := (l (π j)).2
      have h2 : ((l (π j) : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h1
      linarith [(hu.1 (π j)).2]
    · rw [hA_apply, hA_apply, div_le_div_iff_of_pos_right hm_pos]
      have hk_anti : Antitone (l ∘ π) := Tuple.antitone_sortDesc l
      have hle : l (π j) ≤ l (π i) := hk_anti hij
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h1 : (l (π j) : ℕ) = (l (π i) : ℕ) := congrArg Fin.val heq
        have hst : π i ≤ π j := Tuple.isStable_sortDesc l hij heq.symm
        have huij : u (π j) ≤ u (π i) := hu.2 hst
        change ((l (π j) : ℕ) : ℝ) + u (π j) ≤ ((l (π i) : ℕ) : ℝ) + u (π i)
        rw [h1]
        linarith
      · have h1 : (l (π j) : ℕ) + 1 ≤ (l (π i) : ℕ) := hlt
        have h2 : ((l (π j) : ℕ) : ℝ) + 1 ≤ ((l (π i) : ℕ) : ℝ) := by exact_mod_cast h1
        change ((l (π j) : ℕ) : ℝ) + u (π j) ≤ ((l (π i) : ℕ) : ℝ) + u (π i)
        linarith [(hu.1 (π i)).1, (hu.1 (π j)).2]
  let idxEquiv : (Fin n → Fin m) ≃ Fin (m ^ n) :=
    (Fintype.equivFin (Fin n → Fin m)).trans (finCongr (by simp))
  let S : Fin (m ^ n) → Set E := fun a ↦
    (Ψ.toAffineMap ∘ (A (idxEquiv.symm a)).toAffineMap ∘ Ψ.symm.toAffineMap) '' s.closedSimplex
  have hS_simplex : ∀ a, IsSimplex (S a) := by
    intro a
    let T_aff : E ≃ᵃ[ℝ] E := Ψ.symm.trans ((A (idxEquiv.symm a)).trans Ψ)
    have hS_eq : S a = T_aff '' s.closedSimplex := by ext z; simp [S, T_aff]
    rw [hS_eq]
    exact IsSimplex.image_affineEquiv ⟨inferInstance, s, rfl⟩ T_aff
  have hS_disj : ∀ a b, a ≠ b → Disjoint (interior (S a)) (interior (S b)) := by
    intro a b hab
    have hl_ne : idxEquiv.symm a ≠ idxEquiv.symm b := fun h ↦ hab (idxEquiv.symm.injective h)
    let T (l : Fin n → Fin m) : (Fin n → ℝ) ≃ᵃ[ℝ] E := (A l).trans Ψ
    have hT_int (l : Fin n → Fin m) :
        interior (S (idxEquiv l)) = T l '' interior (ordSimplex n) := by
      have hS_eq : S (idxEquiv l) = T l '' ordSimplex n := by
        ext z
        simp only [S, T, Equiv.symm_apply_apply, Set.mem_image, Function.comp_apply,
          AffineEquiv.coe_trans, ← hΨ_ord]
        exact ⟨fun ⟨x, ⟨u, hu, hux⟩, hx⟩ ↦ ⟨u, hu, by simpa [← hux] using hx⟩,
          fun ⟨u, hu, hx⟩ ↦ ⟨Ψ u, ⟨u, hu, rfl⟩, by simpa using hx⟩⟩
      rw [hS_eq]
      exact ((T l).toContinuousAffineEquiv.toHomeomorph.image_interior _).symm
    rw [Set.disjoint_left]
    intro z hza hzb
    have hza' : z ∈ interior (S (idxEquiv (idxEquiv.symm a))) := by simpa using hza
    have hzb' : z ∈ interior (S (idxEquiv (idxEquiv.symm b))) := by simpa using hzb
    rw [hT_int] at hza' hzb'
    obtain ⟨w₁, hw₁, rfl⟩ := hza'
    obtain ⟨w₂, hw₂, hzeq⟩ := hzb'
    have hAeq : A (idxEquiv.symm a) w₁ = A (idxEquiv.symm b) w₂ := Ψ.injective hzeq.symm
    let l₁ := idxEquiv.symm a
    let l₂ := idxEquiv.symm b
    let π₁ := Tuple.sortDesc l₁
    let π₂ := Tuple.sortDesc l₂
    have hw₁_prop := mem_interior_ordSimplex hw₁
    have hw₂_prop := mem_interior_ordSimplex hw₂
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hcoord (j : Fin n) : l₁ (π₁ j) = l₂ (π₂ j) ∧ w₁ (π₁ j) = w₂ (π₂ j) := by
      have h1 := congrArg (fun f : Fin n → ℝ ↦ f j * (m : ℝ)) hAeq
      simp only [hA_apply, div_mul_cancel₀ _ hm_ne] at h1
      change ((l₁ (π₁ j) : ℕ) : ℝ) + w₁ (π₁ j) = ((l₂ (π₂ j) : ℕ) : ℝ) + w₂ (π₂ j) at h1
      have hfl1 : ⌊((l₁ (π₁ j) : ℕ) : ℝ) + w₁ (π₁ j)⌋₊ = (l₁ (π₁ j) : ℕ) := by
        rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (hw₁_prop.1 (π₁ j)).1.le)]
        exact ⟨by linarith [(hw₁_prop.1 (π₁ j)).1], by linarith [(hw₁_prop.1 (π₁ j)).2]⟩
      have hfl2 : ⌊((l₂ (π₂ j) : ℕ) : ℝ) + w₂ (π₂ j)⌋₊ = (l₂ (π₂ j) : ℕ) := by
        rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (hw₂_prop.1 (π₂ j)).1.le)]
        exact ⟨by linarith [(hw₂_prop.1 (π₂ j)).1], by linarith [(hw₂_prop.1 (π₂ j)).2]⟩
      have hk_val : (l₁ (π₁ j) : ℕ) = (l₂ (π₂ j) : ℕ) := by rw [← hfl1, ← hfl2, h1]
      refine ⟨Fin.ext hk_val, ?_⟩
      rw [hk_val] at h1
      exact add_left_cancel h1
    have hw_comp : w₁ ∘ π₁ = w₂ ∘ π₂ := funext fun j ↦ (hcoord j).2
    have hw12 : w₁ = w₂ := by
      have hw_inv : (w₁ ∘ π₁) ∘ π₁.symm = (w₂ ∘ π₂) ∘ π₂.symm := by
        rw [← hw_comp]
        exact Tuple.unique_antitone
          (by simpa [Function.comp_assoc] using hw₁_prop.2.antitone)
          (by simpa [hw_comp, Function.comp_assoc] using hw₂_prop.2.antitone)
      simpa [Function.comp_assoc] using hw_inv
    have hπ_eq : π₁ = π₂ := Equiv.ext fun j ↦
      hw₁_prop.2.injective (by simpa [hw12] using (hcoord j).2)
    have hl_eq : l₁ = l₂ := funext fun i ↦ by
      obtain ⟨j, rfl⟩ := π₁.surjective i
      have h := (hcoord j).1
      rwa [← hπ_eq] at h
    exact hl_ne hl_eq
  refine ⟨S, ?_, hS_simplex, hS_disj, ?_, ?_, ?_⟩
  · -- Covering
    have hcov_ord : ordSimplex n = ⋃ l : Fin n → Fin m, A l '' ordSimplex n := by
      refine Set.Subset.antisymm (fun t ht ↦ ?_)
        (Set.iUnion_subset fun l _ ⟨u, hu, heq⟩ ↦ heq ▸ hA_mem l hu)
      let k₀ : Fin n → ℕ := fun j ↦ min ⌊(m : ℝ) * t j⌋₊ (m - 1)
      have hk₀_lt : ∀ j, k₀ j < m := fun j ↦
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
      let k : Fin n → Fin m := fun j ↦ ⟨k₀ j, hk₀_lt j⟩
      have hk_anti : Antitone k := fun i j hij ↦ by
        change k₀ j ≤ k₀ i
        exact min_le_min (Nat.floor_mono
          (mul_le_mul_of_nonneg_left (ht.2 hij) (Nat.cast_nonneg m))) le_rfl
      let r : Fin n → ℝ := fun j ↦ (m : ℝ) * t j - (k₀ j : ℝ)
      have hr_bounds : ∀ j, 0 ≤ r j ∧ r j ≤ 1 := fun j ↦ by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hfloor_nn : 0 ≤ (m : ℝ) * t j := mul_nonneg hm_pos.le (ht.1 j).1
        have hmin_le : (k₀ j : ℝ) ≤ ⌊(m : ℝ) * t j⌋₊ := by exact_mod_cast min_le_left _ _
        refine ⟨sub_nonneg.mpr (hmin_le.trans (Nat.floor_le hfloor_nn)), ?_⟩
        by_cases hlt1 : t j < 1
        · have hm_lt : (m : ℝ) * t j < m := by nlinarith
          have hfl_lt : ⌊(m : ℝ) * t j⌋₊ < m := (Nat.floor_lt hfloor_nn).mpr hm_lt
          have hfl_eq : k₀ j = ⌊(m : ℝ) * t j⌋₊ := min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
          dsimp [r]; rw [hfl_eq]; linarith [Nat.lt_floor_add_one ((m : ℝ) * t j)]
        · have heq1 : t j = 1 := le_antisymm (ht.1 j).2 (not_lt.mp hlt1)
          have hk_eq : k₀ j = m - 1 := by simp [k₀, heq1, Nat.floor_natCast]
          dsimp [r]; rw [heq1, hk_eq, Nat.cast_sub hm, Nat.cast_one]
          linarith
      let π := Tuple.sortDesc r
      let l : Fin n → Fin m := k ∘ π
      have hsort_l : Tuple.sortDesc l = π.symm := by
        symm
        rw [Tuple.eq_sortDesc_iff]
        refine ⟨by simpa [l, Function.comp_assoc] using hk_anti, fun a b hab heq ↦ ?_⟩
        have hkab : k a = k b := by simpa [l] using heq
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hk0_eq : k₀ a = k₀ b := congrArg Fin.val hkab
          have hrab : r b ≤ r a := by simp only [r, hk0_eq]; gcongr; exact ht.2 hlt.le
          rcases lt_or_ge (π.symm a) (π.symm b) with hlt' | hle'
          · exact hlt'.le
          · rcases eq_or_lt_of_le hrab with heq_r | hlt_r
            · have hst := (Tuple.isStable_iff_imp r π).mp (Tuple.isStable_sortDesc r) heq_r
              exact absurd (hst hle') hlt.not_ge
            · have hle := Tuple.antitone_sortDesc r hle'
              simp only [Function.comp_apply, Equiv.apply_symm_apply, π] at hle
              linarith
      refine Set.mem_iUnion.mpr ⟨l, r ∘ π, ⟨fun j ↦ hr_bounds (π j), Tuple.antitone_sortDesc r⟩,
        funext fun j ↦ ?_⟩
      rw [hA_apply, hsort_l]
      simp only [l, Function.comp_apply, Equiv.apply_symm_apply, r]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm_ne]; ring
    rw [← hΨ_ord, hcov_ord, Set.image_iUnion]
    refine iUnion_congr_of_surjective idxEquiv idxEquiv.surjective fun l ↦ ?_
    ext z; simp [S, ← hΨ_ord]
  · -- Measure-zero overlaps
    intro a b hab
    have hdisj := hS_disj a b hab
    have hsub : S a ∩ S b ⊆ frontier (S a) := by
      intro x ⟨hxa, hxb⟩
      have hx_not_int : x ∉ interior (S a) := by
        intro hxint
        have hxb_cl : x ∈ closure (interior (S b)) := by
          have hcl := (hS_simplex b).convex.closure_interior_eq_closure_of_nonempty_interior
            (hS_simplex b).nonempty_interior
          rw [hcl, (hS_simplex b).isClosed.closure_eq]
          exact hxb
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
        obtain ⟨y, hyb, hdist⟩ := Metric.mem_closure_iff.mp hxb_cl r hr
        exact Set.disjoint_left.mp hdisj
          (hball (Metric.mem_ball.mpr (by rwa [dist_comm]))) hyb
      exact ⟨subset_closure hxa, hx_not_int⟩
    exact measure_mono_null hsub ((hS_simplex a).convex.addHaar_frontier volume)
  · -- Equal volume
    intro a
    have hS_eq : S a = ((Ψ.symm.trans ((A (idxEquiv.symm a)).trans Ψ)) : E ≃ᵃ[ℝ] E) ''
        s.closedSimplex := by
      ext z; simp [S]
    rw [hS_eq]
    refine volume_affine_perm_inv_scale hm Ψ (Tuple.sortDesc (idxEquiv.symm a))
      (A (idxEquiv.symm a)) (fun _ _ ↦ rfl) s.closedSimplex
  · -- Diameter bound
    intro a
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := (hΨ_ord ▸ hx₀ : x₀ ∈ Ψ '' ordSimplex n)
    obtain ⟨w, hw, rfl⟩ := (hΨ_ord ▸ hy₀ : y₀ ∈ Ψ '' ordSimplex n)
    simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply]
    have hdiff : Ψ (A (idxEquiv.symm a) u) - Ψ (A (idxEquiv.symm a) w) =
        ∑ j : Fin n, (A (idxEquiv.symm a) u j - A (idxEquiv.symm a) w j) • v j := by
      rw [hΨ_apply, hΨ_apply]
      simp [sub_smul, Finset.sum_sub_distrib]
    rw [dist_eq_norm, hdiff]
    calc ‖∑ j : Fin n, (A (idxEquiv.symm a) u j - A (idxEquiv.symm a) w j) • v j‖
        ≤ ∑ j : Fin n, ‖(A (idxEquiv.symm a) u j - A (idxEquiv.symm a) w j) • v j‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin n, |A (idxEquiv.symm a) u j - A (idxEquiv.symm a) w j| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, (m : ℝ)⁻¹ * Metric.diam s.closedSimplex := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · rw [hA_apply, hA_apply]
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hsub : ((idxEquiv.symm a (Tuple.sortDesc (idxEquiv.symm a) j) : ℕ) : ℝ) +
                u (Tuple.sortDesc (idxEquiv.symm a) j) -
                (((idxEquiv.symm a (Tuple.sortDesc (idxEquiv.symm a) j) : ℕ) : ℝ) +
                  w (Tuple.sortDesc (idxEquiv.symm a) j)) =
                u (Tuple.sortDesc (idxEquiv.symm a) j) -
                  w (Tuple.sortDesc (idxEquiv.symm a) j) := by ring
            rw [← sub_div, hsub, abs_div, abs_of_pos hm_pos, div_eq_mul_inv]
            have hub : |u (Tuple.sortDesc (idxEquiv.symm a) j) -
                w (Tuple.sortDesc (idxEquiv.symm a) j)| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
                [(hu.1 (Tuple.sortDesc (idxEquiv.symm a) j)).1,
                 (hu.1 (Tuple.sortDesc (idxEquiv.symm a) j)).2,
                 (hw.1 (Tuple.sortDesc (idxEquiv.symm a) j)).1,
                 (hw.1 (Tuple.sortDesc (idxEquiv.symm a) j)).2]
            calc |u (Tuple.sortDesc (idxEquiv.symm a) j) -
                  w (Tuple.sortDesc (idxEquiv.symm a) j)| * (m : ℝ)⁻¹
                ≤ 1 * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hub (by positivity)
              _ = (m : ℝ)⁻¹ := one_mul _
          · rw [← dist_eq_norm]
            exact Metric.dist_le_diam_of_mem s.isCompact_closedSimplex.isBounded
              (s.point_mem_closedSimplex j.succ) (s.point_mem_closedSimplex j.castSucc)
      _ = (n : ℝ) * Metric.diam s.closedSimplex / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Arbitrary-mesh diameter subdivision of any full-dimensional simplex `K`: for every `ε > 0`,
`K` is covered by finitely many simplices of diameter strictly less than `ε` with disjoint
interiors and measure-zero overlaps. -/
theorem IsSimplex.exists_subdivision_diam_lt [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsSimplex K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (S : Fin N → Set E),
      0 < N ∧
      K = ⋃ i, S i ∧
      (∀ i, IsSimplex (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ∧
      (∀ i j, i ≠ j → volume (S i ∩ S j) = 0) ∧
      (∀ i, Metric.diam (S i) < ε) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) * Metric.diam K / ε)
  let m' := max m 1
  have hm' : 0 < m' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨S, hcov, hSimp, hDisj, hVol, _, hDiam⟩ := IsSimplex.exists_homothetic_subdivision hK hm'
  refine ⟨m' ^ Module.finrank ℝ E, S, pow_pos hm' _, hcov, hSimp, hDisj, hVol, fun i ↦ ?_⟩
  have hlt : (Module.finrank ℝ E : ℝ) * Metric.diam K / (m' : ℝ) < ε := by
    have hm'_gt : (Module.finrank ℝ E : ℝ) * Metric.diam K / ε < m' :=
      lt_of_lt_of_le hm (Nat.cast_le.mpr (le_max_left _ _))
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hm')).mpr (by linarith [(div_lt_iff₀ hε).mp hm'_gt])
  exact (hDiam i).trans_lt hlt

/-- Arbitrary-mesh simplex triangulation of any full-dimensional convex polytope `P`: for every
`ε > 0`, `P` is covered by finitely many simplices of diameter strictly less than `ε` with
disjoint interiors and measure-zero overlaps. -/
theorem IsPolytope.exists_triangulation_diam_lt [MeasurableSpace E] [BorelSpace E]
    {P : Set E} (hP : IsPolytope P) (hInt : (interior P).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (T : Fin N → Set E),
      0 < N ∧
      P = ⋃ i, T i ∧
      (∀ i, IsSimplex (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → volume (T i ∩ T j) = 0) ∧
      (∀ i, Metric.diam (T i) < ε) := by
  classical
  obtain ⟨M, P', hM, hPcov, hPSimp, hPDisj, hPVol, -⟩ :=
    hP.exists_simplex_triangulation hInt
  have hsub : ∀ i : Fin M, ∃ (Nᵢ : ℕ) (Sᵢ : Fin Nᵢ → Set E),
      0 < Nᵢ ∧ P' i = ⋃ j, Sᵢ j ∧ (∀ j, IsSimplex (Sᵢ j)) ∧
      (∀ j k, j ≠ k → Disjoint (interior (Sᵢ j)) (interior (Sᵢ k))) ∧
      (∀ j k, j ≠ k → volume (Sᵢ j ∩ Sᵢ k) = 0) ∧
      (∀ j, Metric.diam (Sᵢ j) < ε) :=
    fun i ↦ IsSimplex.exists_subdivision_diam_lt (hPSimp i) hε
  choose Nᵢ Sᵢ hNᵢ hcovᵢ hSimpᵢ hDisjᵢ hVolᵢ hDiamᵢ using hsub
  let ι := Σ i : Fin M, Fin (Nᵢ i)
  have hι_ne : Nonempty ι := ⟨⟨⟨0, hM⟩, ⟨0, hNᵢ ⟨0, hM⟩⟩⟩⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let T : Fin (Fintype.card ι) → Set E := fun a ↦ Sᵢ (e.symm a).1 (e.symm a).2
  refine ⟨Fintype.card ι, T, Fintype.card_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPcov]
    ext x
    simp only [Set.mem_iUnion, T]
    constructor
    · rintro ⟨i, hx⟩
      rw [hcovᵢ i, Set.mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx
      refine ⟨e ⟨i, j⟩, ?_⟩
      rw [e.symm_apply_apply]
      exact hj
    · rintro ⟨a, ha⟩
      exact ⟨(e.symm a).1, (hcovᵢ _).symm ▸ Set.mem_iUnion.mpr ⟨(e.symm a).2, ha⟩⟩
  · intro a; exact hSimpᵢ _ _
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h ↦ hab (e.symm.injective h)
    have hTa : T a = Sᵢ (e.symm a).1 (e.symm a).2 := rfl
    have hTb : T b = Sᵢ (e.symm b).1 (e.symm b).2 := rfl
    rcases ha : e.symm a with ⟨i, ja⟩
    rcases hb : e.symm b with ⟨i', jb⟩
    rw [hTa, hTb, ha, hb]
    dsimp only
    rcases eq_or_ne i i' with rfl | hij
    · refine hDisjᵢ i ja jb fun hja ↦ hne ?_
      rw [ha, hb, hja]
    · have hsub_a : Sᵢ i ja ⊆ P' i := by rw [hcovᵢ]; exact Set.subset_iUnion _ _
      have hsub_b : Sᵢ i' jb ⊆ P' i' := by rw [hcovᵢ]; exact Set.subset_iUnion _ _
      exact (hPDisj i i' hij).mono (interior_mono hsub_a) (interior_mono hsub_b)
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h ↦ hab (e.symm.injective h)
    have hTa : T a = Sᵢ (e.symm a).1 (e.symm a).2 := rfl
    have hTb : T b = Sᵢ (e.symm b).1 (e.symm b).2 := rfl
    rcases ha : e.symm a with ⟨i, ja⟩
    rcases hb : e.symm b with ⟨i', jb⟩
    rw [hTa, hTb, ha, hb]
    dsimp only
    rcases eq_or_ne i i' with rfl | hij
    · refine hVolᵢ i ja jb fun hja ↦ hne ?_
      rw [ha, hb, hja]
    · have hsub_ab : Sᵢ i ja ∩ Sᵢ i' jb ⊆ P' i ∩ P' i' := fun x ⟨hxa, hxb⟩ ↦
        ⟨(hcovᵢ i).symm ▸ Set.mem_iUnion.mpr ⟨ja, hxa⟩,
         (hcovᵢ i').symm ▸ Set.mem_iUnion.mpr ⟨jb, hxb⟩⟩
      exact measure_mono_null hsub_ab (hPVol i i' hij)
  · intro a; exact hDiamᵢ _ _

end KuhnSubdivision

section WitnessesAndSharpness

/-- **Sharpness witness**: completeness cannot be omitted in `iUnion_maximalCones_eq_univ` or
`volume_eq_sum_restrict_maximalCones`. In `EuclideanSpace ℝ (Fin 2)`, the single-ray fan
`{⊥, cone(e₀)}` has `maximalCones = ∅`, so the union of its maximal cones has measure `0`. -/
theorem PolyhedralFan.exists_incomplete_maximalCones_volume_zero :
    ∃ Δ : PolyhedralFan (EuclideanSpace ℝ (Fin 2)),
      ¬ Δ.IsComplete ∧
      (⋃ σ ∈ Δ.maximalCones, (σ : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ ∧
      volume (⋃ σ ∈ Δ.maximalCones, (σ : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ρ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) := PointedCone.hull ℝ ({e₀} : Set _)
  let S : Finset (PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) := {⊥, ρ}
  have hFG : ∀ σ ∈ S, σ.FG := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hρ
    · exact ⟨∅, by simp⟩
    · rw [Finset.mem_singleton.mp hρ]; exact ⟨{e₀}, by simp [ρ]⟩
  have hSal : ∀ σ ∈ S, (σ : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hρ
    · intro x hx hx0 _; exact absurd ((Submodule.mem_bot ℝ).mp hx) hx0
    · rw [Finset.mem_singleton.mp hρ]
      intro x hx hx0 hneg
      obtain ⟨c₁, hc₁, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
      obtain ⟨c₂, hc₂, h2⟩ := PointedCone.mem_hull_singleton.mp hneg
      have hsum : (c₁ + c₂) • e₀ = 0 := by rw [add_smul, h2, add_neg_cancel]
      have h0 := (smul_eq_zero.mp hsum).resolve_right (by simp [e₀])
      have hc₁0 : c₁ = 0 := by linarith
      exact hx0 (by simp [hc₁0])
  have hFaces : ∀ σ ∈ S, ∀ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)),
      τ.IsFaceOf σ → τ ∈ S := by
    intro σ hσ τ hτ
    rcases Finset.mem_insert.mp hσ with rfl | hρ
    · exact Finset.mem_insert_self _ _ |> fun h ↦ (le_bot_iff.mp hτ.le).symm ▸ h
    · rw [Finset.mem_singleton.mp hρ] at hτ
      by_cases hτ_bot : τ = ⊥
      · exact hτ_bot ▸ Finset.mem_insert_self _ _
      · obtain ⟨x, hxτ, hx0⟩ : ∃ x ∈ τ, x ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hτ_bot (le_bot_iff.mp fun y hy ↦ hnone y hy)
        obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp (hτ.le hxτ)
        have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h ↦ by
          rw [← h, zero_smul] at hceq; exact hx0 hceq.symm
        have he₀ : e₀ ∈ τ := by
          have : e₀ = c⁻¹ • x := by rw [← hceq, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
          exact this ▸ τ.smul_mem (inv_nonneg.mpr hcpos.le) hxτ
        have hle : ρ ≤ τ := Submodule.span_le.mpr (by simp [he₀])
        exact (le_antisymm hτ.le hle).symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hInter : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (σ₁ ⊓ σ₂).IsFaceOf σ₁ := by
    intro σ₁ hσ₁ σ₂ hσ₂
    rcases Finset.mem_insert.mp hσ₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hσ₂ with rfl | h2
    · rw [inf_idem]
    · rw [bot_inf_eq]
    · rw [Finset.mem_singleton.mp h1, inf_bot_eq]
      exact (hSal ρ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).bot_isFaceOf
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2, inf_idem]
  let Δ := PolyhedralFan.ofSalientFG S hFG hSal hFaces hInter
  have hmax_empty : Δ.maximalCones = ∅ := by
    ext σ
    simp only [PolyhedralFan.mem_maximalCones, Finset.notMem_empty, iff_false, not_and]
    intro hσ htop
    have hle1 : Module.finrank ℝ (Submodule.span ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 := by
      rcases Finset.mem_insert.mp hσ with rfl | hρ
      · rw [Submodule.bot_coe, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · rw [Finset.mem_singleton.mp hρ]
        have hsp : Submodule.span ℝ (ρ : Set (EuclideanSpace ℝ (Fin 2))) =
            Submodule.span ℝ ({e₀} : Set _) := by
          refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
            (Submodule.span_mono PointedCone.subset_hull)
          obtain ⟨c, _, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
          exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
        rw [hsp]
        exact (finrank_span_le_card ({e₀} : Set _)).trans (by simp)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hle1
    omega
  refine ⟨Δ, ?_, by simp [hmax_empty], by simp [hmax_empty]⟩
  intro hcomp
  have huniv := PolyhedralFan.iUnion_maximalCones_eq_univ hcomp
  rw [hmax_empty] at huniv
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at huniv
  exact Set.univ_nonempty.ne_empty huniv.symm

/-- **Sharpness witness**: `(interior P).Nonempty` cannot be dropped from
`IsPolytope.exists_simplex_triangulation`. In `EuclideanSpace ℝ (Fin 2)`, the unit segment
`P = conv{0, e₀}` is a polytope of volume `0`, so no nonempty family of full-dimensional simplices
can cover `P`. -/
theorem exists_nonFullDim_polytope_no_simplex_triangulation :
    ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
      IsPolytope P ∧ (interior P).Nonempty = False ∧
      ¬ ∃ (N : ℕ) (T : Fin N → Set (EuclideanSpace ℝ (Fin 2))),
        0 < N ∧ P = ⋃ i, T i ∧ ∀ i, IsSimplex (T i) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let P : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, e₀} : Set _)
  have hP : IsPolytope P := ⟨{0, e₀}, by simp [P]⟩
  have hspan_lt : Submodule.span ℝ P ≠ ⊤ := by
    intro htop
    have hle : Submodule.span ℝ P ≤ Submodule.span ℝ ({e₀} : Set _) := by
      refine Submodule.span_le.mpr <| convexHull_min ?_ (Submodule.span ℝ ({e₀} : Set _)).convex
      rintro x (rfl | rfl)
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span rfl
    have hdim : Module.finrank ℝ (Submodule.span ℝ P) ≤ 1 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({e₀} : Set _)).trans (by simp))
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  have hvolP : volume P = 0 := PolyhedralFan.volume_eq_zero_of_span_ne_top hspan_lt
  refine ⟨P, hP, eq_false ?_, ?_⟩
  · intro hint
    have hpos : 0 < volume (interior P) := isOpen_interior.measure_pos volume hint
    exact hpos.ne' (measure_mono_null interior_subset hvolP)
  · rintro ⟨N, T, hN, hcov, hSimp⟩
    have hpos : 0 < volume (interior (T ⟨0, hN⟩)) :=
      isOpen_interior.measure_pos volume (hSimp ⟨0, hN⟩).nonempty_interior
    have hsub : interior (T ⟨0, hN⟩) ⊆ P :=
      interior_subset.trans (hcov ▸ Set.subset_iUnion T ⟨0, hN⟩)
    exact hpos.ne' (measure_mono_null hsub hvolP)

/-- **Sharpness witness**: `0 < m` cannot be omitted in `IsSimplex.exists_homothetic_subdivision`.
In `EuclideanSpace ℝ (Fin 1)`, `TauCeti.fullSimplex 1` is nonempty, while `Fin (0 ^ 1)` is empty. -/
theorem exists_simplex_subdivision_zero_fails :
    ∃ K : Set (EuclideanSpace ℝ (Fin 1)), IsSimplex K ∧
      ¬ ∃ S : Fin (0 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) →
        Set (EuclideanSpace ℝ (Fin 1)), K = ⋃ i, S i := by
  have hS : IsSimplex (TauCeti.fullSimplex 1) := by simpa using isSimplex_stdEuclideanSimplex 1
  refine ⟨TauCeti.fullSimplex 1, hS, ?_⟩
  rintro ⟨S, hcov⟩
  obtain ⟨x, hx⟩ := hS.nonempty
  rw [hcov] at hx
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp hx
  have h0 : 0 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [finrank_euclideanSpace_fin, pow_one]
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.2 h0)

/-- **Concrete Euclidean witness**: the standard `2`-simplex `TauCeti.fullSimplex 2` in
`EuclideanSpace ℝ (Fin 2)` admits an explicit `m = 2` subdivision into `2 ^ 2 = 4` simplices of
volume `(1 / 4 : ℝ≥0∞) * volume (TauCeti.fullSimplex 2)` and diameter at most
`Metric.diam (TauCeti.fullSimplex 2)`. -/
theorem exists_stdEuclideanSimplex_two_subdivision_four :
    ∃ S : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      TauCeti.fullSimplex 2 = ⋃ i, S i ∧
      (∀ i, IsSimplex (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ∧
      (∀ i j, i ≠ j → volume (S i ∩ S j) = 0) ∧
      (∀ i, volume (S i) = ENNReal.ofReal (1 / 4 : ℝ) * volume (TauCeti.fullSimplex 2)) ∧
      (∀ i, Metric.diam (S i) ≤ Metric.diam (TauCeti.fullSimplex 2)) := by
  have hS : IsSimplex (TauCeti.fullSimplex 2) := by simpa using isSimplex_stdEuclideanSimplex 2
  obtain ⟨S, hcov, hSimp, hDisj, hVol, hEqVol, hDiam⟩ :=
    IsSimplex.exists_homothetic_subdivision hS (m := 2) (by decide)
  let e : Fin 4 ≃ Fin (2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine ⟨fun i ↦ S (e i), ?_, fun i ↦ hSimp (e i),
    fun i j hij ↦ hDisj (e i) (e j) (fun h ↦ hij (e.injective h)),
    fun i j hij ↦ hVol (e i) (e j) (fun h ↦ hij (e.injective h)),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hcov]; exact (iUnion_congr_of_surjective e e.surjective fun _ ↦ rfl).symm
  · rw [hEqVol (e i)]; congr 1; rw [finrank_euclideanSpace_fin]; norm_num
  · refine (hDiam (e i)).trans_eq ?_; rw [finrank_euclideanSpace_fin]; norm_num
end WitnessesAndSharpness
end Convex
