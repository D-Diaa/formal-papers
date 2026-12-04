module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.PiolaRTInterp

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse

/-!
# Global $H(\mathrm{div}; \Omega)$-Conforming Raviart–Thomas Space

Develops the global $H(\mathrm{div}; \Omega)$-conforming Raviart–Thomas finite element space
$\mathrm{RT}_k(\mathcal{T}_h) \subset H(\mathrm{div}; \Omega)$ on conforming planar
triangulations $\mathcal{T}_h$ of bounded regular-open domains $\Omega \subset \mathbb{R}^2$:

1. **Global Raviart–Thomas space (`globalRTSpace`)**: submodule of `HDiv2D Omega` whose vector
   fields agree almost everywhere on each open triangle `openTriangle T` (`T ∈ mesh`) with a
   polynomial field in `physicalRTSpace k`, with membership `mem_globalRTSpace_iff`.
2. **Canonical local polynomial extraction (`globalRTAt`)**: uniqueness and linearity of local
   restrictions, elementwise divergence compatibility `div_globalRTSpace_ae`, injective evaluation
   `globalRTEvalLM`, finite-dimensionality `finiteDimensional_globalRTSpace`, and Hilbert
   completeness `instCompleteSpaceGlobalRTSpace`.
3. **Normal-jump gluing theorem (`mem_globalRTSpace_iff_normal_jump_eq_zero`)**: broken
   elementwise Raviart–Thomas families belong to `globalRTSpace Omega mesh k` if and only if
   their normal component jumps vanish across all interior mesh edges.

## Main declarations

* `FiniteElement.SimplicialSobolev.globalRTSpace`,
  `FiniteElement.SimplicialSobolev.globalRTSpace_def`,
  `FiniteElement.SimplicialSobolev.mem_globalRTSpace_iff`,
  `FiniteElement.SimplicialSobolev.physicalRTSpace_eq_of_aeEq_openTriangle`,
  `FiniteElement.SimplicialSobolev.globalRTAt`,
  `FiniteElement.SimplicialSobolev.globalRTAt_ae`,
  `FiniteElement.SimplicialSobolev.globalRTAt_unique`,
  `FiniteElement.SimplicialSobolev.globalRTAt_zero`,
  `FiniteElement.SimplicialSobolev.globalRTAt_add`,
  `FiniteElement.SimplicialSobolev.globalRTAt_smul`,
  `FiniteElement.SimplicialSobolev.div_globalRTSpace_ae`,
  `FiniteElement.SimplicialSobolev.globalRTEvalLM`,
  `FiniteElement.SimplicialSobolev.globalRTEvalLM_apply`,
  `FiniteElement.SimplicialSobolev.globalRTEvalLM_injective`,
  `FiniteElement.SimplicialSobolev.finiteDimensional_globalRTSpace`,
  `FiniteElement.SimplicialSobolev.instCompleteSpaceGlobalRTSpace`,
  `FiniteElement.SimplicialSobolev.mem_globalRTSpace_iff_normal_jump_eq_zero`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section GlobalRTSpace

private lemma isCompact_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsCompact (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma memLp_of_cont_isBounded {E : Type*} [NormedAddCommGroup E]
    {S : Set Vec2} (hSm : MeasurableSet S) (hSb : IsBounded S)
    {f : Vec2 → E} (hf : Continuous f) : MemLp f 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hSb.isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hSm).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma memLp_ind_tri {E : Type*} [NormedAddCommGroup E] {Omega : Opens Vec2}
    {T : Affine.Triangle ℝ Vec2} (hsub : openTriangle T ⊆ (Omega : Set Vec2))
    {f : Vec2 → E} (hf : Continuous f) :
    MemLp ((openTriangle T).indicator f) 2 (volume.restrict (Omega : Set Vec2)) := by
  rw [memLp_indicator_iff_restrict (isOpen_openTriangle T).nullMeasurableSet,
    Measure.restrict_restrict (isOpen_openTriangle T).measurableSet, Set.inter_eq_left.mpr hsub]
  exact memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet (isBounded_openTriangle T) hf

private lemma integrableOn_tri_cont {T : Affine.Triangle ℝ Vec2} {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f (openTriangle T) volume :=
  (hf.continuousOn.integrableOn_compact (isBounded_openTriangle T).isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_edge_cont {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (triangleEdge T i) (μHE[1] : Measure Vec2) := by
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
    ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
        exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_triangleEdge T i).exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (isCompact_triangleEdge T i).measurableSet).mpr
      (Eventually.of_forall hM))).integrable le_rfl

private lemma integrableOn_div_test {Omega : Opens Vec2}
    (d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) (φ : 𝓓(Omega, ℝ)) :
    IntegrableOn (fun x ↦ d x * φ x) (Omega : Set Vec2) volume := by
  have hc : (fun x ↦ d x * φ x) =ᵐ[volume.restrict (Omega : Set Vec2)]
      fun x ↦ d x * TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2 φ x := by
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ] with x hx
    simp [hx]
  rw [IntegrableOn, integrable_congr hc]
  exact MemLp.integrable_mul (Lp.memLp d)
    (Lp.memLp (TauCeti.testFunctionLp (mu := volume) (Omega := Omega) 2 φ))

private lemma integrableOn_fderiv_test {Omega : Opens Vec2}
    (τ : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))) (φ : 𝓓(Omega, ℝ)) :
    IntegrableOn (fun x ↦ (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x)) (Omega : Set Vec2) volume := by
  have hc : (fun x ↦ (fderiv ℝ (φ : Vec2 → ℝ) x) (τ x)) =ᵐ[volume.restrict (Omega : Set Vec2)]
      fun x ↦ ⟪TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Omega) 2 φ x, τ x⟫_ℝ := by
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ]
      with x hx
    rw [hx, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  rw [IntegrableOn, integrable_congr hc]
  exact L2.integrable_inner (𝕜 := ℝ)
    (TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Omega) 2 φ) τ

private lemma volume_sdiff_biUnion_openTriangle_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh) :
    (volume : Measure Vec2) ((Omega : Set Vec2) \ ⋃ T ∈ mesh, openTriangle T) = 0 := by
  have hbdry : (volume : Measure Vec2) (⋃ T ∈ mesh, (T.closedInterior \ openTriangle T)) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero fun T _ ↦ ?_))
      bot_le
    have hfin : volume (openTriangle T) ≠ ⊤ := by
      rw [volume_openTriangle]; exact ENNReal.ofReal_ne_top
    rw [measure_sdiff (openTriangle_subset_closedInterior T)
      (isOpen_openTriangle T).nullMeasurableSet hfin,
      volume_closedInterior_triangle, volume_openTriangle, tsub_self]
  refine measure_mono_null (fun x ⟨hx_om, hx_not⟩ ↦ ?_) hbdry
  have hx_cl : x ∈ closure (Omega : Set Vec2) := subset_closure hx_om
  rw [← hconf.1, mem_iUnion₂] at hx_cl
  obtain ⟨T, hT, hxT⟩ := hx_cl; exact mem_biUnion hT ⟨hxT, fun hxo ↦ hx_not (mem_biUnion hT hxo)⟩

private lemma isBounded_openPolyhedron_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) := by
  rw [← openTriangle_eq_openPolyhedron]; exact isBounded_openTriangle T

private lemma triangleEdge_subset_closedInterior (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge T i ⊆ T.closedInterior := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, closedInterior_eq_closedPolyhedron]
  exact inter_subset_left

private lemma mem_triangleEdge_iff_inner_eq (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ T.closedInterior) :
    x ∈ triangleEdge T i ↔ ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, mem_inter_iff,
    TauCeti.mem_polyhedronHyperplane_iff, ← closedInterior_eq_closedPolyhedron]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma inner_triangleNormal_of_mem_relintSegment (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {x : Vec2} (hx : x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) :
    ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i ∧
    ∀ j : Fin 3, j ≠ i → ⟪x, triangleNormal T j⟫_ℝ < triangleOffset T j := by
  obtain ⟨t, ⟨ht0, ht1⟩, htx⟩ := mem_relintSegment_iff.mp hx
  let w : Fin 3 → ℝ := fun j ↦ if j = i then 0 else if j = i + 1 then 1 - t else t
  have hwi : w i = 0 := by simp [w]
  have hw1 : w (i + 1) = 1 - t := by simp [w, show i + 1 ≠ i by fin_cases i <;> decide]
  have hw2 : w (i + 2) = t := by
    simp [w, show i + 2 ≠ i by fin_cases i <;> decide, show i + 2 ≠ i + 1 by fin_cases i <;> decide]
  have hsum : ∑ j : Fin 3, w j = 1 := by
    rw [Fin.sum_univ_three]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 <;>
      rw [hwi, hw1, hw2] <;> ring
  have hcomb : Finset.univ.affineCombination ℝ T.points w = x := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 htx <;>
      · rw [hwi, hw1, hw2, ← htx]; module
  refine ⟨by have h := triangleOffset_sub_inner_affineCombination T i hsum; rw [hcomb, hwi] at h
             linarith, fun j hji ↦ ?_⟩
  have h := triangleOffset_sub_inner_affineCombination T j hsum; rw [hcomb] at h
  have hd := div_pos (mul_pos two_pos (triangleArea_pos T)) (triangleEdgeLength_pos T j)
  have hwj : 0 < w j := by
    rcases show j = i + 1 ∨ j = i + 2 by revert hji; fin_cases i <;> fin_cases j <;> decide with
      rfl | rfl
    · rw [hw1]; linarith
    · rw [hw2]; exact ht0
  linarith [mul_pos hd hwj]

private lemma exists_triangleEdge_of_points_ne (T : Affine.Triangle ℝ Vec2) {a b : Fin 3}
    (hab : a ≠ b) : ∃ j : Fin 3, segment ℝ (T.points a) (T.points b) = triangleEdge T j := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact ⟨2, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨2, by rw [triangleEdge_def, segment_symm]; rfl⟩
    | exact ⟨1, by rw [triangleEdge_def, segment_symm]; rfl⟩
    | exact ⟨1, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨0, by rw [triangleEdge_def]; rfl⟩
    | exact ⟨0, by rw [triangleEdge_def, segment_symm]; rfl⟩

private lemma segment_eq_segment_endpoints {a b c d : Vec2} (hab : a ≠ b)
    (heq : segment ℝ a b = segment ℝ c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hpar : ∀ {p q x : Vec2}, x ∈ segment ℝ p q →
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = x := fun hx ↦ by rwa [segment_eq_image] at hx
  obtain ⟨tc, ⟨htc0, htc1⟩, htc⟩ := hpar (heq ▸ left_mem_segment ℝ c d)
  obtain ⟨td, ⟨htd0, htd1⟩, htd⟩ := hpar (heq ▸ right_mem_segment ℝ c d)
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hpar (heq.symm ▸ left_mem_segment ℝ a b)
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hpar (heq.symm ▸ right_mem_segment ℝ a b)
  have ha_s : (1 - u) * tc + u * td = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - u) • c + u • d - a = ((1 - u) * tc + u * td) • (b - a) := by
      rw [← htc, ← htd]; module
    rw [hu, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab.symm)
  have hb_s : (1 - v) * (1 - tc) + v * (1 - td) = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - v) • c + v • d - b = ((1 - v) * (1 - tc) + v * (1 - td)) • (a - b) := by
      rw [← htc, ← htd]; module
    rw [hv, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab)
  have ha_c : tc = 0 ∨ td = 0 := by
    have h2 : u * td = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) htc0, mul_nonneg hu0 htd0]
    rcases eq_or_ne u 0 with rfl | hu_ne
    · exact Or.inl (by linarith)
    · exact Or.inr ((mul_eq_zero.mp h2).resolve_left hu_ne)
  have hb_c : tc = 1 ∨ td = 1 := by
    have h2 : v * (1 - td) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr htc1),
        mul_nonneg hv0 (sub_nonneg.mpr htd1)]
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [(mul_eq_zero.mp h2).resolve_left hv_ne])
  rcases ha_c with htc' | htd' <;> rcases hb_c with htc'' | htd''
  · linarith
  · exact Or.inl ⟨by rw [← htc, htc']; module, by rw [← htd, htd'']; module⟩
  · exact Or.inr ⟨by rw [← htc, htc'']; module, by rw [← htd, htd']; module⟩
  · linarith

private lemma trace_fderiv_smul_vec2 {p : Vec2 → ℝ} {v : Vec2 → Vec2}
    (hp : Differentiable ℝ p) (hv : Differentiable ℝ v) (x : Vec2) :
    LinearMap.trace ℝ Vec2 (fderiv ℝ (fun y ↦ p y • v y) x : Vec2 →ₗ[ℝ] Vec2) =
      divVec2 v x * p x + (fderiv ℝ p x) (v x) := by
  have hfd : fderiv ℝ (fun y ↦ p y • v y) x = p x • fderiv ℝ v x + (fderiv ℝ p x).smulRight (v x) :=
    ((hp x).hasFDerivAt.smul (hv x).hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul, divVec2_def, mul_comm (p x)]
  congr 1
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [ContinuousLinearMap.coe_smulRight, EuclideanSpace.basisFun_apply]
  have hsum : ∑ i : Fin 2, ⟪v x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
      (fderiv ℝ p x) (EuclideanSpace.single i (1 : ℝ)) =
      (fderiv ℝ p x) (∑ i : Fin 2, (v x) i • EuclideanSpace.single i (1 : ℝ)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, EuclideanSpace.inner_single_right]; simp
  calc ∑ i : Fin 2, ⟪EuclideanSpace.single i (1 : ℝ),
          (fderiv ℝ p x) (EuclideanSpace.single i (1 : ℝ)) • v x⟫_ℝ
      = ∑ i : Fin 2, ⟪v x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
          (fderiv ℝ p x) (EuclideanSpace.single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm, mul_comm]
    _ = (fderiv ℝ p x) (v x) := by
        rw [hsum, show ∑ i : Fin 2, (v x) i • EuclideanSpace.single i (1 : ℝ) = v x by
          ext j; fin_cases j <;> simp]

/-- Global $H(\mathrm{div}; \Omega)$-conforming Raviart–Thomas space $\mathrm{RT}_k(\mathcal{T}_h)
\subseteq H(\mathrm{div}; \Omega)$: the `ℝ`-submodule spanned by elements `τ : HDiv2D Omega` whose
vector field agrees almost everywhere on each open triangle `openTriangle T` (`T ∈ mesh`) with a
polynomial field in `physicalRTSpace k`. -/
def globalRTSpace (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    Submodule ℝ (HDiv2D Omega) :=
  Submodule.span ℝ {τ : HDiv2D Omega | ∀ T ∈ mesh, ∃ v_T ∈ physicalRTSpace k,
    (HDiv2D.val τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v_T}

theorem globalRTSpace_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    globalRTSpace Omega mesh k =
      Submodule.span ℝ {τ : HDiv2D Omega | ∀ T ∈ mesh, ∃ v_T ∈ physicalRTSpace k,
        (HDiv2D.val τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v_T} := by rfl

/-- Membership characterization for `globalRTSpace` whenever every open triangle `openTriangle T`
(`T ∈ mesh`) lies inside `Omega`. -/
theorem mem_globalRTSpace_iff {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ} {τ : HDiv2D Omega} :
    τ ∈ globalRTSpace Omega mesh k ↔
      ∀ T ∈ mesh, ∃ v_T ∈ physicalRTSpace k,
        (HDiv2D.val τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v_T := by
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ Submodule.subset_span hτ⟩
  induction hτ using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    intro T hT; refine ⟨0, Submodule.zero_mem _, ?_⟩
    have hz : HDiv2D.val (0 : HDiv2D Omega) = 0 := map_zero _
    have h0 : (HDiv2D.val (0 : HDiv2D Omega) : Vec2 → Vec2) =ᵐ[volume.restrict (Omega : Set Vec2)]
        0 := by rw [hz]; exact Lp.coeFn_zero Vec2 2 _
    exact ae_restrict_of_ae_restrict_of_subset (hsub T hT) h0
  | add τ₁ τ₂ _ _ h₁ h₂ =>
    intro T hT; obtain ⟨v₁, hv₁, hae₁⟩ := h₁ T hT; obtain ⟨v₂, hv₂, hae₂⟩ := h₂ T hT
    refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
    have hadd : HDiv2D.val (τ₁ + τ₂) = HDiv2D.val τ₁ + HDiv2D.val τ₂ := map_add _ _ _
    have ha : (HDiv2D.val (τ₁ + τ₂) : Vec2 → Vec2) =ᵐ[volume.restrict (Omega : Set Vec2)]
        (HDiv2D.val τ₁ + HDiv2D.val τ₂ : Vec2 → Vec2) := by
      rw [hadd]; exact Lp.coeFn_add (HDiv2D.val τ₁) (HDiv2D.val τ₂)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) ha, hae₁, hae₂]
      with x hx hx₁ hx₂
    rw [hx, Pi.add_apply, hx₁, hx₂]; rfl
  | smul c τ₁ _ h₁ =>
    intro T hT; obtain ⟨v₁, hv₁, hae₁⟩ := h₁ T hT
    refine ⟨c • v₁, Submodule.smul_mem _ c hv₁, ?_⟩
    have hsm : HDiv2D.val (c • τ₁) = c • HDiv2D.val τ₁ := map_smul _ _ _
    have hs : (HDiv2D.val (c • τ₁) : Vec2 → Vec2) =ᵐ[volume.restrict (Omega : Set Vec2)]
        (c • HDiv2D.val τ₁ : Vec2 → Vec2) := by
      rw [hsm]; exact Lp.coeFn_smul c (HDiv2D.val τ₁)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) hs, hae₁] with x hx hx₁
    rw [hx, Pi.smul_apply, hx₁]; rfl

/-- Two polynomial vector fields in `physicalRTSpace k` agreeing almost everywhere on
`openTriangle T` are identically equal on `Vec2`. -/
theorem physicalRTSpace_eq_of_aeEq_openTriangle {T : Affine.Triangle ℝ Vec2} {k : ℕ}
    {v₁ v₂ : Vec2 → Vec2} (hv₁ : v₁ ∈ physicalRTSpace k) (hv₂ : v₂ ∈ physicalRTSpace k)
    (hae : v₁ =ᵐ[volume.restrict (openTriangle T)] v₂) : v₁ = v₂ := by
  rcases mem_physicalBDMSpace_iff.mp
    (physicalRTSpace_le_physicalBDMSpace_succ k (Submodule.sub_mem _ hv₁ hv₂)) with ⟨hd₀, hd₁⟩
  have hint : (interior (openTriangle T)).Nonempty := by
    rw [(isOpen_openTriangle T).interior_eq]; exact nonempty_openTriangle T
  have heqOn : EqOn v₁ v₂ (openTriangle T) := Measure.eqOn_open_of_ae_eq hae (isOpen_openTriangle T)
    (contDiff_of_mem_physicalRTSpace hv₁).continuous.continuousOn
    (contDiff_of_mem_physicalRTSpace hv₂).continuous.continuousOn
  have hc₀ := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint hd₀ fun x hx ↦ by
    change v₁ x 0 - v₂ x 0 = 0; rw [heqOn hx, sub_self]
  have hc₁ := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint hd₁ fun x hx ↦ by
    change v₁ x 1 - v₂ x 1 = 0; rw [heqOn hx, sub_self]
  ext x j; fin_cases j
  · exact sub_eq_zero.mp (congrFun hc₀ x)
  · exact sub_eq_zero.mp (congrFun hc₁ x)

/-- Canonical local Raviart–Thomas polynomial restriction `τ|_T ∈ physicalRTSpace k` of
`τ ∈ globalRTSpace Omega mesh k` to an element `T ∈ mesh`. -/
def globalRTAt {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (τ : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (_ : T ∈ mesh) :
    physicalRTSpace k := by
  classical
  exact if h : ∃ v ∈ physicalRTSpace k,
      (HDiv2D.val τ.1 : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v
    then ⟨h.choose, h.choose_spec.1⟩ else 0

theorem globalRTAt_ae {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (τ : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (HDiv2D.val τ.1 : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
      (globalRTAt τ hT : Vec2 → Vec2) := by
  classical
  have hex := (mem_globalRTSpace_iff hsub).mp τ.2 T hT
  rw [globalRTAt]; split_ifs with h'
  · exact h'.choose_spec.2
  · exact False.elim (h' hex)

theorem globalRTAt_unique {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (τ : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    {v : Vec2 → Vec2} (hv : v ∈ physicalRTSpace k)
    (hae : (HDiv2D.val τ.1 : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v) :
    globalRTAt τ hT = ⟨v, hv⟩ := by
  ext1; exact physicalRTSpace_eq_of_aeEq_openTriangle (globalRTAt τ hT).2 hv
    ((globalRTAt_ae hsub τ hT).symm.trans hae)

@[simp]
theorem globalRTAt_zero {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    globalRTAt (0 : globalRTSpace Omega mesh k) hT = 0 := by
  refine globalRTAt_unique hsub 0 hT (Submodule.zero_mem _) ?_
  have hz : HDiv2D.val ((0 : globalRTSpace Omega mesh k).1) = 0 := map_zero _
  have h0 : (HDiv2D.val ((0 : globalRTSpace Omega mesh k).1) : Vec2 → Vec2) =ᵐ[
      volume.restrict (Omega : Set Vec2)] 0 := by rw [hz]; exact Lp.coeFn_zero Vec2 2 _
  exact ae_restrict_of_ae_restrict_of_subset (hsub T hT) h0

@[simp]
theorem globalRTAt_add {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (u v : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    globalRTAt (u + v) hT = globalRTAt u hT + globalRTAt v hT := by
  refine globalRTAt_unique hsub (u + v) hT
    (Submodule.add_mem _ (globalRTAt u hT).2 (globalRTAt v hT).2) ?_
  have hadd : HDiv2D.val ((u : HDiv2D Omega) + (v : HDiv2D Omega)) =
      HDiv2D.val (u : HDiv2D Omega) + HDiv2D.val (v : HDiv2D Omega) := map_add _ _ _
  have ha : (HDiv2D.val ((u : HDiv2D Omega) + (v : HDiv2D Omega)) : Vec2 → Vec2) =ᵐ[
      volume.restrict (Omega : Set Vec2)]
      (HDiv2D.val (u : HDiv2D Omega) + HDiv2D.val (v : HDiv2D Omega) : Vec2 → Vec2) := by
    rw [hadd]; exact Lp.coeFn_add (HDiv2D.val u.1) (HDiv2D.val v.1)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) ha,
    globalRTAt_ae hsub u hT, globalRTAt_ae hsub v hT] with x hx hxu hxv
  rw [Submodule.coe_add, hx, Pi.add_apply, hxu, hxv]; rfl

@[simp]
theorem globalRTAt_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    globalRTAt (c • v) hT = c • globalRTAt v hT := by
  refine globalRTAt_unique hsub (c • v) hT (Submodule.smul_mem _ c (globalRTAt v hT).2) ?_
  have hsm : HDiv2D.val (c • (v : HDiv2D Omega)) = c • HDiv2D.val (v : HDiv2D Omega) :=
    map_smul _ _ _
  have hs : (HDiv2D.val (c • (v : HDiv2D Omega)) : Vec2 → Vec2) =ᵐ[
      volume.restrict (Omega : Set Vec2)]
      (c • HDiv2D.val (v : HDiv2D Omega) : Vec2 → Vec2) := by
    rw [hsm]; exact Lp.coeFn_smul c (HDiv2D.val v.1)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) hs,
    globalRTAt_ae hsub v hT] with x hx hxv
  rw [Submodule.coe_smul, hx, Pi.smul_apply, hxv]; rfl

private lemma setIntegral_openTriangle_trace_fderiv_smul (T : Affine.Triangle ℝ Vec2)
    {p : Vec2 → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) {v : Vec2 → Vec2} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∫ x in openTriangle T, (divVec2 v x * p x + (fderiv ℝ p x) (v x)) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i, ⟪v y, triangleNormal T i⟫_ℝ * p y
        ∂(μHE[1] : Measure Vec2) := by
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv (norm_triangleNormal T)
    (pairwise_ne_triangleNormal T) (triangleOffset T) (isBounded_openPolyhedron_triangle T)
    (Φ := fun x ↦ p x • v x) ((hp.of_le (by simp)).smul (hv.of_le (by simp)))
  rw [← openTriangle_eq_openPolyhedron, finrank_euclideanSpace_fin] at hgg
  simp_rw [trace_fderiv_smul_vec2 (hp.differentiable (by simp)) (hv.differentiable (by simp)),
    polyhedronFacet_triangle_eq_triangleEdge, inner_smul_left, starRingEnd_apply,
    star_trivial, mul_comm (p _)] at hgg
  exact hgg

/-- On each open element `openTriangle T` (`T ∈ mesh`), the weak divergence `HDiv2D.div τ.1` of
`τ ∈ globalRTSpace Omega mesh k` agrees almost everywhere with `divVec2 (globalRTAt τ hT)`. -/
theorem div_globalRTSpace_ae {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (τ : globalRTSpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    (HDiv2D.div τ.1 : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)]
      divVec2 (globalRTAt τ hT : Vec2 → Vec2) := by
  let vT : Vec2 → Vec2 := globalRTAt τ hT
  have hvT_cd := contDiff_of_mem_physicalRTSpace (globalRTAt τ hT).2
  have hdT_cd := (contDiff_of_mem_polyFunSubmodule
    (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace (globalRTAt τ hT).2)).continuous
  let d_res : Lp ℝ 2 (volume.restrict (openTriangleOpens T : Set Vec2)) :=
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      rw [one_smul]; exact Measure.restrict_mono (hsub T hT) le_rfl)) (HDiv2D.div τ.1)
  let d_poly : Lp ℝ 2 (volume.restrict (openTriangleOpens T : Set Vec2)) :=
    (memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet
      (isBounded_openTriangle T) hdT_cd).toLp (divVec2 vT)
  have hd_eq : d_res = d_poly := by
    refine eq_of_forall_setIntegral_mul_testFunction_eq (Omega := openTriangleOpens T) fun φ ↦ ?_
    let φΩ : 𝓓(Omega, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (hsub T hT)⟩
    have hibp := HDiv2D.integral_fderiv_apply_eq_neg_integral_div_mul τ.1 φΩ
    have hL_om : ∫ x in (Omega : Set Vec2), (fderiv ℝ (φΩ : Vec2 → ℝ) x) (HDiv2D.val τ.1 x) =
        ∫ x in openTriangle T, (fderiv ℝ (φ : Vec2 → ℝ) x) (vT x) := by
      have hind : ∫ x in (Omega : Set Vec2), (fderiv ℝ (φΩ : Vec2 → ℝ) x) (HDiv2D.val τ.1 x) =
          ∫ x in (Omega : Set Vec2), (openTriangle T).indicator
            (fun y ↦ (fderiv ℝ (φ : Vec2 → ℝ) y) (HDiv2D.val τ.1 y)) x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxT : x ∈ openTriangle T
        · rw [Set.indicator_of_mem hxT]; rfl
        · have hnot : x ∉ tsupport (φ : Vec2 → ℝ) := fun hts ↦ hxT (φ.tsupport_subset hts)
          rw [Set.indicator_of_notMem hxT]; dsimp only
          rw [show (φΩ : Vec2 → ℝ) = (φ : Vec2 → ℝ) from rfl,
            (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; simp
      rw [hind, setIntegral_indicator (isOpen_openTriangle T).measurableSet,
        Set.inter_eq_right.mpr (hsub T hT)]
      refine integral_congr_ae ?_; filter_upwards [globalRTAt_ae hsub τ hT] with x hx; rw [hx]
    have hR_om : ∫ x in (Omega : Set Vec2), HDiv2D.div τ.1 x * φΩ x =
        ∫ x in openTriangle T, d_res x * φ x := by
      have hind : ∫ x in (Omega : Set Vec2), HDiv2D.div τ.1 x * φΩ x =
          ∫ x in (Omega : Set Vec2),
            (openTriangle T).indicator (fun y ↦ HDiv2D.div τ.1 y * φ y) x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxT : x ∈ openTriangle T
        · rw [Set.indicator_of_mem hxT]; rfl
        · have h0 : (φ : Vec2 → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hts ↦ hxT (φ.tsupport_subset hts)
          rw [Set.indicator_of_notMem hxT]; change HDiv2D.div τ.1 x * (φ : Vec2 → ℝ) x = 0
          rw [h0, mul_zero]
      rw [hind, setIntegral_indicator (isOpen_openTriangle T).measurableSet,
        Set.inter_eq_right.mpr (hsub T hT)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
        (by rw [one_smul]; exact Measure.restrict_mono (hsub T hT) le_rfl) (HDiv2D.div τ.1)]
        with x hx; rw [hx]
    have hgg := setIntegral_openTriangle_trace_fderiv_smul T φ.contDiff hvT_cd
    have hbnd0 : ∑ i : Fin 3, ∫ y in triangleEdge T i, ⟪vT y, triangleNormal T i⟫_ℝ * φ y
        ∂(μHE[1] : Measure Vec2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot_op : y ∉ openTriangle T := fun hyo ↦ by
        have hlt : ⟪y, triangleNormal T i⟫_ℝ < triangleOffset T i := by
          rw [openTriangle_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff] at hyo; exact hyo i
        linarith [hlt, (mem_triangleEdge_iff_inner_eq T i
          (openTriangle_subset_closedInterior T hyo)).mp hy]
      rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_op (φ.tsupport_subset hts), mul_zero]
    change (∫ x in openTriangle T, (divVec2 vT x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (vT x))) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i, ⟪vT y, triangleNormal T i⟫_ℝ * φ y
        ∂(μHE[1] : Measure Vec2) at hgg
    have hint1 : IntegrableOn (fun x ↦ divVec2 vT x * φ x) (openTriangle T) volume :=
      integrableOn_tri_cont (hdT_cd.mul φ.continuous)
    have hint2 : IntegrableOn (fun x ↦ (fderiv ℝ (φ : Vec2 → ℝ) x) (vT x))
        (openTriangle T) volume :=
      integrableOn_tri_cont ((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        hvT_cd.continuous)
    rw [hbnd0, integral_add hint1 hint2] at hgg
    have hR_poly : ∫ x in openTriangle T, d_poly x * φ x =
        ∫ x in openTriangle T, divVec2 vT x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet
        (isBounded_openTriangle T) hdT_cd).coeFn_toLp] with x hx; rw [hx]
    change ∫ x in openTriangle T, d_res x * φ x = ∫ x in openTriangle T, d_poly x * φ x
    rw [hR_poly]; linarith [hibp, hL_om, hR_om, hgg]
  have hd_res_ae : (d_res : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)]
      (HDiv2D.div τ.1 : Vec2 → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_mono (hsub T hT) le_rfl) (HDiv2D.div τ.1)
  have hd_poly_ae : (d_poly : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] divVec2 vT :=
    (memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet
      (isBounded_openTriangle T) hdT_cd).coeFn_toLp
  exact hd_res_ae.symm.trans (hd_eq ▸ hd_poly_ae)

/-- Elementwise restriction map `globalRTSpace Omega mesh k →ₗ[ℝ] (mesh → physicalRTSpace k)`. -/
def globalRTEvalLM (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ) :
    globalRTSpace Omega mesh k →ₗ[ℝ] (mesh → physicalRTSpace k) where
  toFun τ T := globalRTAt τ T.2
  map_add' u v := funext fun T ↦ globalRTAt_add hsub u v T.2
  map_smul' c v := funext fun T ↦ globalRTAt_smul hsub c v T.2

theorem globalRTEvalLM_apply (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ)
    (τ : globalRTSpace Omega mesh k) (T : mesh) :
    globalRTEvalLM Omega mesh hsub k τ T = globalRTAt τ T.2 := by rfl

theorem globalRTEvalLM_injective {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    Function.Injective (globalRTEvalLM Omega mesh
      (fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) k) := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  intro u v huv; ext1; apply HDiv2D.ext_val; rw [Lp.ext_iff]
  have hae_un : ∀ T ∈ mesh,
      ∀ᵐ x ∂volume, x ∈ openTriangle T → (HDiv2D.val u.1 : Vec2 → Vec2) x =
        (HDiv2D.val v.1 : Vec2 → Vec2) x := fun T hT ↦ by
    have hT_eq : globalRTAt u hT = globalRTAt v hT := congrFun huv ⟨T, hT⟩
    have hae_v := globalRTAt_ae hsub v hT
    rw [← hT_eq] at hae_v
    exact (ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mp
      ((globalRTAt_ae hsub u hT).trans hae_v.symm)
  have hae_all : ∀ᵐ x ∂volume,
      x ∈ (Omega : Set Vec2) → (HDiv2D.val u.1 : Vec2 → Vec2) x =
        (HDiv2D.val v.1 : Vec2 → Vec2) x := by
    filter_upwards [(ae_ball_iff mesh.countable_toSet).mpr hae_un,
      compl_mem_ae_iff.mpr (volume_sdiff_biUnion_openTriangle_eq_zero hconf)] with x hxT hxnd hx_om
    by_cases hun : x ∈ ⋃ T ∈ mesh, openTriangle T
    · obtain ⟨T, hT, hx_open⟩ := mem_iUnion₂.mp hun; exact hxT T hT hx_open
    · exact False.elim (hxnd ⟨hx_om, hun⟩)
  exact (ae_restrict_iff' Omega.isOpen.measurableSet).mpr hae_all

/-- Finite-dimensionality of `globalRTSpace Omega mesh k` on a conforming triangulation. -/
theorem finiteDimensional_globalRTSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    FiniteDimensional ℝ (globalRTSpace Omega mesh k) :=
  FiniteDimensional.of_injective _ (globalRTEvalLM_injective hconf hreg k)

/-- Completeness of `globalRTSpace Omega mesh k` as a closed finite-dimensional subspace of
`HDiv2D Omega`. -/
theorem instCompleteSpaceGlobalRTSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    CompleteSpace (globalRTSpace Omega mesh k) := by
  have := finiteDimensional_globalRTSpace hconf hreg k
  have := (globalRTSpace Omega mesh k).isClosed_of_finiteDimensional
  exact IsClosed.completeSpace_coe

private lemma not_vertex_of_mem_relintSegment {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {x : Vec2} (hx : x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) (j : Fin 3) :
    x ≠ T.points j := by
  intro hj
  obtain ⟨t, ⟨ht0, ht1⟩, htx⟩ := mem_relintSegment_iff.mp hx
  have hd := div_pos (mul_pos two_pos (triangleArea_pos T)) (triangleEdgeLength_pos T j)
  let w : Fin 3 → ℝ := ![
    if (0 : Fin 3) = i + 1 then 1 - t else if (0 : Fin 3) = i + 2 then t else 0,
    if (1 : Fin 3) = i + 1 then 1 - t else if (1 : Fin 3) = i + 2 then t else 0,
    if (2 : Fin 3) = i + 1 then 1 - t else if (2 : Fin 3) = i + 2 then t else 0]
  have hw : ∑ l : Fin 3, w l = 1 := by fin_cases i <;> simp [w, Fin.sum_univ_three]
  have hcomb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ T.points w = x := by
    rw [← htx]; fin_cases i <;>
      simp [w, Fin.sum_univ_three]; module
  have h1 := triangleOffset_sub_inner_affineCombination T j hw
  rw [hcomb, hj, triangleOffset_sub_inner_vertex] at h1
  have hwj : w j = 1 := (mul_eq_left₀ hd.ne').mp h1.symm
  fin_cases i <;> fin_cases j <;> simp [w] at hwj <;> linarith

private lemma relintSegment_disjoint_other_meshEdge {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3)
    {e' : Set Vec2} (he' : e' ∈ meshEdges mesh) (hne : e' ≠ triangleEdge T i) :
    Disjoint (relintSegment (T.points (i + 1)) (T.points (i + 2))) e' := by
  rw [Set.disjoint_left]; intro x hx hx'
  obtain ⟨T', hT', i', rfl⟩ := mem_meshEdges_iff.mp he'
  have hx_in_T : x ∈ T.closedInterior :=
    triangleEdge_subset_closedInterior T i (relintSegment_subset_segment _ _ hx)
  have hx_in_T' : x ∈ T'.closedInterior := triangleEdge_subset_closedInterior T' i' hx'
  by_cases hTT' : T = T'
  · subst hTT'
    linarith [(inner_triangleNormal_of_mem_relintSegment T i hx).2 i' (fun h ↦ hne (congrArg _ h)),
      (mem_triangleEdge_iff_inner_eq T i' hx_in_T).mp hx']
  · rcases hconf.2.2 T hT T' hT' hTT' with hemp | ⟨p, _, _, hsing⟩ |
        ⟨p₁, p₂, q₁, q₂, hp12, hq12, hpq1, hpq2, hseg⟩
    · rw [Set.ext_iff] at hemp; exact (hemp x).mp ⟨hx_in_T, hx_in_T'⟩
    · exact not_vertex_of_mem_relintSegment hx p
        (mem_singleton_iff.mp (hsing ▸ ⟨hx_in_T, hx_in_T'⟩))
    · have hx_seg : x ∈ segment ℝ (T.points p₁) (T.points p₂) := hseg ▸ ⟨hx_in_T, hx_in_T'⟩
      obtain ⟨j, hj⟩ := exists_triangleEdge_of_points_ne T hp12
      have hji : j = i := by
        by_contra hji; rw [hj, mem_triangleEdge_iff_inner_eq T j hx_in_T] at hx_seg
        linarith [(inner_triangleNormal_of_mem_relintSegment T i hx).2 j hji]
      obtain ⟨j', hj'⟩ := exists_triangleEdge_of_points_ne T' hq12
      have hsame : triangleEdge T' j' = triangleEdge T i := by
        rw [← hj', ← hji, ← hj, hpq1, hpq2]
      have hj'_ne : j' + 1 ≠ j' + 2 := by fin_cases j' <;> decide
      have hend := segment_eq_segment_endpoints (T'.independent.injective.ne hj'_ne)
        (by simpa [triangleEdge_def] using hsame)
      have hx_rel' : x ∈ relintSegment (T'.points (j' + 1)) (T'.points (j' + 2)) := by
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [← h1, ← h2]
        · rw [relintSegment_symm]; rwa [← h1, ← h2]
      have hj'i' : j' = i' := by
        by_contra hj'i'
        linarith [(inner_triangleNormal_of_mem_relintSegment T' j' hx_rel').2 i' (Ne.symm hj'i'),
          (mem_triangleEdge_iff_inner_eq T' i' hx_in_T').mp hx']
      exact hne (hj'i' ▸ hsame)

private lemma elementwise_divergence_identity
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {k : ℕ} {v : Affine.Triangle ℝ Vec2 → Vec2 → Vec2} (hv : ∀ T ∈ mesh, v T ∈ physicalRTSpace k)
    {τ_val : Lp Vec2 2 (volume.restrict (Omega : Set Vec2))}
    {d_val : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))}
    (hτ_ae : ∀ T ∈ mesh, (τ_val : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v T)
    (hd_ae : ∀ T ∈ mesh, (d_val : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] divVec2 (v T))
    (φ : 𝓓(Omega, ℝ)) :
    (∫ x in (Omega : Set Vec2), (d_val x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (τ_val x))) =
      ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e,
          ∫ y in triangleEdge T (edgeIndexOf T e),
            ⟪v T y, triangleNormal T (edgeIndexOf T e)⟫_ℝ * φ y ∂(μHE[1] : Measure Vec2) := by
  classical
  have hint : IntegrableOn (fun x ↦ d_val x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (τ_val x))
      (Omega : Set Vec2) volume :=
    (integrableOn_div_test d_val φ).add (integrableOn_fderiv_test τ_val φ)
  rw [setIntegral_openTriangle_sum_eq hconf hreg hint]
  have htri : ∀ T ∈ mesh,
      ∫ x in openTriangle T, (d_val x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (τ_val x)) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i, ⟪v T y, triangleNormal T i⟫_ℝ * φ y
        ∂(μHE[1] : Measure Vec2) := fun T hT ↦ by
    have hcongr : ∫ x in openTriangle T,
          (d_val x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (τ_val x)) =
        ∫ x in openTriangle T, (divVec2 (v T) x * φ x + (fderiv ℝ (φ : Vec2 → ℝ) x) (v T x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hd_ae T hT, hτ_ae T hT] with x hdx hτx; rw [hdx, hτx]
    exact hcongr.trans (setIntegral_openTriangle_trace_fderiv_smul T φ.contDiff
      (contDiff_of_mem_physicalRTSpace (hv T hT)))
  rw [Finset.sum_congr rfl htri, sum_triangleEdge_eq_boundary_add_interior Omega mesh]
  have hbnd0 : ∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
      ∑ T ∈ incidentTriangles mesh e,
        ∫ y in triangleEdge T (edgeIndexOf T e),
          ⟪v T y, triangleNormal T (edgeIndexOf T e)⟫_ℝ * φ y ∂(μHE[1] : Measure Vec2) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun T hT ↦
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    obtain ⟨_, i, hi⟩ := mem_incidentTriangles_iff.mp hT
    have hyf : y ∈ frontier (Omega : Set Vec2) :=
      (mem_boundaryEdges_iff.mp he).2 (by rwa [triangleEdge_edgeIndexOf ⟨i, hi⟩] at hy)
    have hnot_om : y ∉ (Omega : Set Vec2) := by
      rw [frontier, Omega.isOpen.interior_eq] at hyf; exact hyf.2
    rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_om (φ.tsupport_subset hts), mul_zero]
  rw [hbnd0, zero_add]

private lemma exists_bump_testFunction_in_ball {Omega : Opens Vec2} {z : Vec2} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall z r ⊆ (Omega : Set Vec2)) :
    ∃ φ : 𝓓(Omega, ℝ), (∀ x : Vec2, 0 ≤ φ x) ∧ 0 < φ z ∧
      ∀ x : Vec2, x ∉ Metric.ball z r → φ x = 0 := by
  let b : ContDiffBump z :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hball⟩,
    fun _ ↦ b.nonneg, ?_, fun x hx ↦ ?_⟩
  · change 0 < b z
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]; exact zero_lt_one
  · change b x = 0; by_contra hne
    have hmem : x ∈ Function.support (b : Vec2 → ℝ) := hne
    rw [b.support_eq] at hmem; exact hx hmem

private lemma setIntegral_triangleEdge_bump_pos {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {z : Vec2} (hz : z ∈ triangleEdge T i) {g : Vec2 → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ y ∈ triangleEdge T i, 0 ≤ g y) (hg_pos : 0 < g z) :
    0 < ∫ y in triangleEdge T i, g y ∂(μHE[1] : Measure Vec2) := by
  have hab : T.points (i + 1) ≠ T.points (i + 2) :=
    T.independent.injective.ne (by fin_cases i <;> decide)
  rw [triangleEdge_def, setIntegral_segment_euclideanHausdorffMeasure_one _ _ hab, smul_eq_mul]
  refine mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) ?_
  let γ : ℝ → Vec2 := fun t ↦ (1 - t) • T.points (i + 1) + t • T.points (i + 2)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨t₀, ht₀, rfl⟩ := (by rwa [triangleEdge_def, segment_eq_image] at hz :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t = z)
  exact intervalIntegral.integral_pos zero_lt_one (hg_cont.comp hγ_cont).continuousOn
    (fun t ht ↦ hg_nonneg (γ t) (by
      rw [triangleEdge_def, segment_eq_image]; exact ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩))
    ⟨t₀, ht₀, hg_pos⟩

private lemma lp_coeFn_sum {ι E : Type*} [NormedAddCommGroup E] {μ : Measure Vec2}
    (s : Finset ι) (f : ι → Lp E 2 μ) :
    (⇑(∑ i ∈ s, f i) : Vec2 → E) =ᵐ[μ] ∑ i ∈ s, (f i : Vec2 → E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E 2 μ
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hix
    rw [hx, Pi.add_apply, Pi.add_apply, hix]

private lemma exists_piecewise_lp_of_cont {E : Type*} [NormedAddCommGroup E]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (f : Affine.Triangle ℝ Vec2 → Vec2 → E) (hf : ∀ T ∈ mesh, Continuous (f T)) :
    ∃ u : Lp E 2 (volume.restrict (Omega : Set Vec2)),
      ∀ T ∈ mesh, (u : Vec2 → E) =ᵐ[volume.restrict (openTriangle T)] f T := by
  classical
  let piece (T : mesh) :=
    memLp_ind_tri (openTriangle_subset_of_isConformingTriangulation2D hconf hreg T.2) (hf T.1 T.2)
  refine ⟨∑ T ∈ mesh.attach, (piece T).toLp ((openTriangle T.1).indicator (f T.1)), fun T hT ↦ ?_⟩
  have hsub := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (lp_coeFn_sum mesh.attach
        (fun T' : mesh ↦ (piece T').toLp ((openTriangle T'.1).indicator (f T'.1)))),
    ae_restrict_of_ae_restrict_of_subset hsub
      ((ae_ball_iff mesh.attach.countable_toSet).mpr (fun (T' : mesh) _ ↦ (piece T').coeFn_toLp)),
    ae_restrict_mem (isOpen_openTriangle T).measurableSet] with x hx hxi hxT
  rw [hx, Finset.sum_apply, Finset.sum_congr rfl (fun T' hT' ↦ hxi T' hT'),
    Finset.sum_attach mesh (fun T' ↦ (openTriangle T').indicator (f T') x),
    ← Finset.add_sum_erase _ _ hT, Set.indicator_of_mem hxT]
  have hother : ∑ T' ∈ mesh.erase T, (openTriangle T').indicator (f T') x = 0 :=
    Finset.sum_eq_zero fun T' hT' ↦ Set.indicator_of_notMem
      (fun hxT' ↦ Set.disjoint_left.mp
        (hconf.2.1 T hT T' (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT').symm)
        hxT hxT') _
  rw [hother, add_zero]

/-- **Normal-jump gluing theorem (`\label{thm:ss-global-rt-gluing}`)**: a broken elementwise
Raviart–Thomas polynomial family `v_T ∈ physicalRTSpace k` (`T ∈ mesh`) defines an element
`τ ∈ globalRTSpace Omega mesh k` (with `HDiv2D.val τ =ᵐ v_T` and `HDiv2D.div τ =ᵐ divVec2 v_T` on
each `openTriangle T`) if and only if the normal component jump
`⟪v T₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪v T₂ y, triangleNormal T₂ i₂⟫_ℝ` vanishes identically along
every interior edge `e ∈ interiorEdges (Omega : Set Vec2) mesh` shared by `T₁ ≠ T₂`. -/
theorem mem_globalRTSpace_iff_normal_jump_eq_zero
    [DecidableEq (Affine.Triangle ℝ Vec2)]
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {k : ℕ} {v : Affine.Triangle ℝ Vec2 → Vec2 → Vec2}
    (hv : ∀ T ∈ mesh, v T ∈ physicalRTSpace k) :
    (∃ τ ∈ globalRTSpace Omega mesh k,
      ∀ T ∈ mesh, (HDiv2D.val τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)] v T ∧
        (HDiv2D.div τ : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle T)] divVec2 (v T)) ↔
    ∀ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      ∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, ∀ i₁ i₂ : Fin 3,
        T₁ ≠ T₂ → incidentTriangles mesh e = ({T₁, T₂} : Finset (Affine.Triangle ℝ Vec2)) →
        triangleEdge T₁ i₁ = e → triangleEdge T₂ i₂ = e →
        ∀ y ∈ e, ⟪v T₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪v T₂ y, triangleNormal T₂ i₂⟫_ℝ = 0 := by
  classical
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  constructor
  · rintro ⟨τ, _, hτ_ae⟩ e he T₁ hT₁ T₂ hT₂ i₁ i₂ hne hpair hi₁ hi₂ y hy
    obtain ⟨T₁', _, _, _, j₁, _, _, _, hj₁, _, _, hrel_sub⟩ :=
      exists_two_triangles_of_mem_interiorEdges hconf hreg he
    have hsum_zero : ∀ φ : 𝓓(Omega, ℝ),
        ∑ e' ∈ interiorEdges (Omega : Set Vec2) mesh,
          ∑ T ∈ incidentTriangles mesh e',
            ∫ z in triangleEdge T (edgeIndexOf T e'),
              ⟪v T z, triangleNormal T (edgeIndexOf T e')⟫_ℝ * φ z
                ∂(μHE[1] : Measure Vec2) = 0 := by
      intro φ
      rw [← elementwise_divergence_identity hconf hreg hv
        (fun T hT ↦ (hτ_ae T hT).1) (fun T hT ↦ (hτ_ae T hT).2) φ,
        integral_add (integrableOn_div_test (HDiv2D.div τ) φ)
          (integrableOn_fderiv_test (HDiv2D.val τ) φ),
        HDiv2D.integral_fderiv_apply_eq_neg_integral_div_mul τ φ, add_neg_cancel]
    let jump : Vec2 → ℝ := fun z ↦
      ⟪v T₁ z, triangleNormal T₁ i₁⟫_ℝ + ⟪v T₂ z, triangleNormal T₂ i₂⟫_ℝ
    have hjump_cont : Continuous jump :=
      ((contDiff_of_mem_physicalRTSpace (hv T₁ hT₁)).continuous.inner continuous_const).add
        ((contDiff_of_mem_physicalRTSpace (hv T₂ hT₂)).continuous.inner continuous_const)
    have hjump_rel : ∀ z ∈ relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)),
        jump z = 0 := by
      intro z hz; by_contra hnz
      have hz_om : z ∈ (Omega : Set Vec2) := by
        have hseg_eq : segment ℝ (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) =
            segment ℝ (T₁'.points (j₁ + 1)) (T₁'.points (j₁ + 2)) := by
          rw [← triangleEdge_def, ← triangleEdge_def, hi₁, hj₁]
        have h1n : T₁.points (i₁ + 1) ≠ T₁.points (i₁ + 2) :=
          T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
        rcases segment_eq_segment_endpoints h1n hseg_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hrel_sub (h1 ▸ h2 ▸ hz)
        · exact hrel_sub (h1 ▸ h2 ▸ (relintSegment_symm _ _ ▸ hz))
      let otherEdges := (meshEdges mesh).filter (· ≠ e)
      have hopen_other : IsOpen (⋂ e' ∈ otherEdges, (e')ᶜ) :=
        isOpen_biInter_finset fun e' hm ↦ by
          obtain ⟨T', _, i', rfl⟩ := mem_meshEdges_iff.mp (Finset.mem_filter.mp hm).1
          exact (isCompact_triangleEdge T' i').isClosed.isOpen_compl
      have hz_other : z ∈ ⋂ e' ∈ otherEdges, (e')ᶜ := mem_biInter fun e' hm ↦
        Set.disjoint_left.mp (relintSegment_disjoint_other_meshEdge hconf hT₁ i₁
          (Finset.mem_filter.mp hm).1 (hi₁.symm ▸ (Finset.mem_filter.mp hm).2)) hz
      obtain ⟨R, hR, hbR⟩ := Metric.isOpen_iff.mp
        ((Omega.isOpen.inter hopen_other).inter
          (isOpen_lt continuous_const (continuous_const.mul hjump_cont))) z
        ⟨⟨hz_om, hz_other⟩, mul_self_pos.mpr hnz⟩
      set r : ℝ := R / 2; have hr : 0 < r := half_pos hR
      obtain ⟨φ, hφ_nn, hφ_pos, hφ_supp⟩ := exists_bump_testFunction_in_ball hr
        ((Metric.closedBall_subset_ball (half_lt_self hR)).trans
          (hbR.trans (inter_subset_left.trans inter_subset_left)))
      have hsum_e : (∑ e' ∈ interiorEdges (Omega : Set Vec2) mesh,
          ∑ T ∈ incidentTriangles mesh e',
            ∫ w in triangleEdge T (edgeIndexOf T e'),
              ⟪v T w, triangleNormal T (edgeIndexOf T e')⟫_ℝ * φ w ∂(μHE[1] : Measure Vec2)) =
          ∫ w in e, jump w * φ w ∂(μHE[1] : Measure Vec2) := by
        rw [← Finset.add_sum_erase _ _ he]
        have herase0 : ∑ e' ∈ (interiorEdges (Omega : Set Vec2) mesh).erase e,
            ∑ T ∈ incidentTriangles mesh e',
              ∫ w in triangleEdge T (edgeIndexOf T e'),
                ⟪v T w, triangleNormal T (edgeIndexOf T e')⟫_ℝ * φ w
                  ∂(μHE[1] : Measure Vec2) = 0 := by
          refine Finset.sum_eq_zero fun e' he' ↦ Finset.sum_eq_zero fun T hT ↦
            setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
          obtain ⟨_, i', hi'⟩ := mem_incidentTriangles_iff.mp hT
          have hwe' : w ∈ e' := by rwa [triangleEdge_edgeIndexOf ⟨i', hi'⟩] at hw
          have hw_not_ball : w ∉ Metric.ball z r := fun hwb ↦
            (mem_iInter₂.mp (hbR (Metric.ball_subset_ball (half_lt_self hR).le hwb)).1.2 e'
              (Finset.mem_filter.mpr ⟨interiorEdges_subset_meshEdges (Finset.mem_of_mem_erase he'),
                (Finset.mem_erase.mp he').1⟩)) hwe'
          rw [hφ_supp w hw_not_ball, mul_zero]
        rw [herase0, add_zero, hpair, Finset.sum_pair hne,
          edgeIndexOf_eq_of_triangleEdge_eq hi₁, edgeIndexOf_eq_of_triangleEdge_eq hi₂, hi₁, hi₂,
          ← integral_add
            (hi₁ ▸ integrableOn_edge_cont
              (((contDiff_of_mem_physicalRTSpace (hv T₁ hT₁)).continuous.inner continuous_const).mul
                φ.continuous))
            (hi₂ ▸ integrableOn_edge_cont
              (((contDiff_of_mem_physicalRTSpace (hv T₂ hT₂)).continuous.inner continuous_const).mul
                φ.continuous))]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only [jump]; ring
      have hint_zero : ∫ w in e, (jump z * jump w) * φ w ∂(μHE[1] : Measure Vec2) = 0 := by
        simp_rw [mul_assoc]; rw [integral_const_mul, ← hsum_e, hsum_zero φ, mul_zero]
      have hpos_int : 0 < ∫ w in triangleEdge T₁ i₁, (jump z * jump w) * φ w
          ∂(μHE[1] : Measure Vec2) :=
        setIntegral_triangleEdge_bump_pos
          (by rw [triangleEdge_def]; exact relintSegment_subset_segment _ _ hz)
          ((continuous_const.mul hjump_cont).mul φ.continuous)
          (fun w _ ↦ by
            by_cases hwb : w ∈ Metric.ball z r
            · exact mul_nonneg (hbR (Metric.ball_subset_ball (half_lt_self hR).le hwb)).2.le
                (hφ_nn w)
            · rw [hφ_supp w hwb, mul_zero])
          (mul_pos (mul_self_pos.mpr hnz) hφ_pos)
      rw [hi₁] at hpos_int; linarith
    have hcl_eq : EqOn jump 0 e :=
      ((isClosed_eq hjump_cont continuous_const).closure_subset_iff.mpr hjump_rel).trans'
        (by rw [← hi₁, triangleEdge_def, relintSegment_def, closure_openSegment])
    exact hcl_eq hy
  · intro hjump
    obtain ⟨τ_val, hτ_T⟩ := exists_piecewise_lp_of_cont hconf hreg v
      fun T hT ↦ (contDiff_of_mem_physicalRTSpace (hv T hT)).continuous
    obtain ⟨d_val, hd_T⟩ := exists_piecewise_lp_of_cont hconf hreg (fun T ↦ divVec2 (v T))
      fun T hT ↦ (contDiff_of_mem_polyFunSubmodule
        (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace (hv T hT))).continuous
    have hibp : ∀ φ : 𝓓(Omega, ℝ),
        ∫ x in (Omega : Set Vec2), (fderiv ℝ (φ : Vec2 → ℝ) x) (τ_val x) =
          -∫ x in (Omega : Set Vec2), d_val x * φ x := by
      intro φ
      have hid := elementwise_divergence_identity hconf hreg hv hτ_T hd_T φ
      have hint0 : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
          ∑ T ∈ incidentTriangles mesh e,
            ∫ y in triangleEdge T (edgeIndexOf T e),
              ⟪v T y, triangleNormal T (edgeIndexOf T e)⟫_ℝ * φ y ∂(μHE[1] : Measure Vec2) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, _, hsum⟩ :=
          sum_incidentTriangles_interiorEdge_eq_add hconf hreg
            (fun T i ↦ ∫ y in triangleEdge T i, ⟪v T y, triangleNormal T i⟫_ℝ * φ y
              ∂(μHE[1] : Measure Vec2)) he
        rw [hsum, hi₁, hi₂, ← integral_add
          (hi₁ ▸ integrableOn_edge_cont
            (((contDiff_of_mem_physicalRTSpace (hv T₁ hT₁)).continuous.inner continuous_const).mul
              φ.continuous))
          (hi₂ ▸ integrableOn_edge_cont
            (((contDiff_of_mem_physicalRTSpace (hv T₂ hT₂)).continuous.inner continuous_const).mul
              φ.continuous))]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hj := hjump e he T₁ hT₁ T₂ hT₂ i₁ i₂ hne hpair hi₁ hi₂ y hy
        calc ⟪v T₁ y, triangleNormal T₁ i₁⟫_ℝ * φ y + ⟪v T₂ y, triangleNormal T₂ i₂⟫_ℝ * φ y
            = (⟪v T₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪v T₂ y, triangleNormal T₂ i₂⟫_ℝ) * φ y := by ring
          _ = 0 := by rw [hj, zero_mul]
      rw [integral_add (integrableOn_div_test d_val φ)
        (integrableOn_fderiv_test τ_val φ), hint0] at hid
      linarith
    refine ⟨HDiv2D.mk τ_val d_val hibp,
      (mem_globalRTSpace_iff hsub).mpr fun T hT ↦ ⟨v T, hv T hT, by
        rw [HDiv2D.val_mk]; exact hτ_T T hT⟩,
      fun T hT ↦ ⟨by rw [HDiv2D.val_mk]; exact hτ_T T hT,
        by rw [HDiv2D.div_mk]; exact hd_T T hT⟩⟩

end GlobalRTSpace

end FiniteElement.SimplicialSobolev

end
