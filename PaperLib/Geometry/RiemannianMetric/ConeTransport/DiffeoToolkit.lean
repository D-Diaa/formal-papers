module

public import PaperLib.Geometry.Diffeomorphism.Orientation
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

import PaperLib.Geometry.Diffeomorphism.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.IsManifold.InteriorChart
import TauCeti.Topology.ConnectedComponents

/-!
# Differential-Topology Diffeomorphism Toolkit on Interior Charts

Pure differential-topology and Riemannian-nullness results on manifolds with or without boundary
modelled on finite-dimensional real normed spaces of dimension `≥ 2`, avoiding PL triangulation
machinery:

1. **Interior connectedness and punctured connectedness**: the intrinsic interior `I.interior M`
   of a connected `C^n` (`n ≠ 0`) manifold with corners is connected, removing a finite set from a
   preconnected open subset of `I.interior M` preserves preconnectedness when
   `1 < Module.rank ℝ E`, and `I.boundary M` has `riemannianVolume` zero.
2. **Orientation-preserving multi-point isotopy**: any two injective finite configurations in a
   preconnected open subset `V ⊆ I.interior M` (in particular, in `I.interior M` of a connected
   manifold of dimension `≥ 2`) are intertwined by a `C^n` diffeomorphism compactly supported in
   `V` that preserves every orientation of `M`.
3. **Radial and local scalar scaling**: compactly supported `C^n` radial scaling diffeomorphisms on
   inner product and normed spaces, preserving every orientation.
4. **Local chart linearization and conformal multi-point realization**: modifying any
   diffeomorphism locally around finitely many interior points to read in charts as an exact
   affine map with prescribed Jacobian determinant magnitudes, plus disjoint chart ball families.

## Main declarations

* `ModelWithCorners.isPreconnected_interior`, `ModelWithCorners.isConnected_interior`:
  preconnectedness and connectedness of `I.interior M`.
* `TauCeti.isPreconnected_sdiff_finite_of_isOpen_interior`,
  `TauCeti.isPreconnected_interior_sdiff_finite`: finite-set deletion in dimension `≥ 2`.
* `TauCeti.riemannianVolume_boundary_eq_zero`: `I.boundary M` is Riemannian-volume null.
* `Diffeomorph.exists_isOrientationPreserving_apply_eq_of_isOpen`,
  `Diffeomorph.exists_isOrientationPreserving_comp_eq_of_isOpen`,
  `Diffeomorph.exists_isOrientationPreserving_comp_eq_of_connected`:
  compactly supported orientation-preserving point motion and finite-configuration matching.
* `Diffeomorph.exists_radialScale_inner`, `Diffeomorph.exists_localScale_normedSpace`:
  compactly supported radial and local scalar scaling diffeomorphisms on model spaces.
* `Diffeomorph.isOrientationPreserving_chartExtend_of_eqOn_compl_ball`,
  `Diffeomorph.exists_linearize_local`,
  `Diffeomorph.exists_isOrientationPreserving_affine_near_fin`:
  chart-extended orientation preservation, local linearization, and finite affine realization.
* `TauCeti.exists_pairwise_disjoint_open_nhds`,
  `TauCeti.exists_pairwise_disjoint_chartBalls_in_interior`:
  pairwise disjoint open neighborhoods and Euclidean chart balls inside `I.interior M`.

## Source correspondence

Reusable Layer 3 differential-topology infrastructure supporting smooth realization on manifolds
with or without boundary (following Milnor, *Topology from the Differentiable Viewpoint*, §4, and
Hirsch, *Differential Topology*, Ch. 8).
-/

@[expose] public section

noncomputable section

open Bundle Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

/-! ### 1. Connectedness of the Intrinsic Interior and Boundary Nullness -/

namespace ModelWithCorners

section InteriorConnected

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  [IsManifold I n M]

/-- The intrinsic interior `I.interior M` of a preconnected `C^n` (`n ≠ 0`) manifold with corners
is preconnected. -/
theorem isPreconnected_interior [PreconnectedSpace M] (hn : n ≠ 0) :
    IsPreconnected (I.interior M) := by
  intro U V hU hV hUV hUne hVne
  by_contra hdisj
  let A : Set M := closure (I.interior M ∩ U)
  let B : Set M := closure (I.interior M ∩ V)
  have hAB_univ : A ∪ B = univ := by
    rw [← closure_union, ← inter_union_distrib_left,
      inter_eq_left.mpr hUV, (I.dense_interior M hn).closure_eq]
  have hAB_disj : Disjoint A B := by
    refine disjoint_left.mpr fun x hxA hxB ↦ ?_
    set e := extChartAt I x
    have hmem : e.target ∈ 𝓝[range I] e x := extChartAt_target_mem_nhdsWithin x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    let W : Set M := e.source ∩ e ⁻¹' ball (e x) r
    have hWopen : IsOpen W := isOpen_extChartAt_preimage' x isOpen_ball
    have hxW : x ∈ W := ⟨mem_extChartAt_source x, mem_ball_self hr⟩
    have him : e.symm '' (ball (e x) r ∩ interior (range I)) = W ∩ I.interior M := by
      ext y; constructor
      · rintro ⟨z, ⟨hzb, hzi⟩, rfl⟩
        have hzt : z ∈ e.target := hball ⟨hzb, interior_subset hzi⟩
        have hys : e.symm z ∈ e.source := e.map_target hzt
        have hey : e (e.symm z) = z := e.right_inv hzt
        refine ⟨⟨hys, by simpa [W, hey] using hzb⟩, ?_⟩
        change I.IsInteriorPoint (e.symm z)
        rw [I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
          (by simpa [e, extChartAt_source] using hys)]
        have hzt' : I.symm z ∈ (chartAt H x).target := by
          have h' := hzt; rw [extChartAt_target] at h'; exact h'.1
        have hI : I (I.symm z) = z := I.right_inv (interior_subset hzi)
        change e (e.symm z) ∈ interior e.target; rw [hey]
        simpa [e, extChartAt, hI] using
          (chartAt H x).mem_interior_extend_target (I := I) hzt' (hI.symm ▸ hzi)
      · rintro ⟨⟨hys, hyb⟩, hyi⟩
        refine ⟨e y, ⟨hyb, ?_⟩, e.left_inv hys⟩
        change I.IsInteriorPoint y at hyi
        rw [I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
          (by simpa [e, extChartAt_source] using hys)] at hyi
        exact (chartAt H x).interior_extend_target_subset_interior_range hyi
    have hWint_pre : IsPreconnected (W ∩ I.interior M) := by
      rw [← him]
      exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
        ((continuousOn_extChartAt_symm x).mono fun z hz ↦ hball ⟨hz.1, interior_subset hz.2⟩)
    have hWU : (W ∩ (I.interior M ∩ U)).Nonempty := mem_closure_iff.mp hxA W hWopen hxW
    have hWV : (W ∩ (I.interior M ∩ V)).Nonempty := mem_closure_iff.mp hxB W hWopen hxW
    obtain ⟨w, hw⟩ := hWint_pre U V hU hV (fun y hy ↦ hUV hy.2)
      ⟨hWU.some, ⟨hWU.some_mem.1, hWU.some_mem.2.1⟩, hWU.some_mem.2.2⟩
      ⟨hWV.some, ⟨hWV.some_mem.1, hWV.some_mem.2.1⟩, hWV.some_mem.2.2⟩
    exact hdisj ⟨w, hw.1.2, hw.2⟩
  have hA_eq : A = Bᶜ := Set.ext fun z ↦
    ⟨fun hzA hzB ↦ disjoint_left.mp hAB_disj hzA hzB,
      fun hzB ↦ (hAB_univ ▸ mem_univ z).resolve_right hzB⟩
  rcases isClopen_iff.mp
      ⟨isClosed_closure, hA_eq ▸ isClosed_closure.isOpen_compl⟩ with hA0 | hA1
  · obtain ⟨x, hx⟩ := hUne; have h := subset_closure hx; rw [hA0] at h; exact h
  · obtain ⟨x, hx⟩ := hVne
    exact disjoint_left.mp hAB_disj (by dsimp [A]; rw [hA1]; trivial) (subset_closure hx)

/-- The intrinsic interior `I.interior M` of a connected `C^n` (`n ≠ 0`) manifold with corners is
connected. -/
theorem isConnected_interior [ConnectedSpace M] (hn : n ≠ 0) :
    IsConnected (I.interior M) := by
  refine ⟨?_, isPreconnected_interior hn⟩
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  simpa using (I.dense_interior M hn).inter_open_nonempty univ isOpen_univ ⟨x₀, trivial⟩

end InteriorConnected

end ModelWithCorners

namespace TauCeti

section PuncturedInterior

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- In a manifold with corners modelled on a real normed space of dimension greater than one,
every intrinsic interior point has arbitrarily small neighborhoods whose punctured versions are
connected. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton_of_isInteriorPoint
    (hdim : 1 < Module.rank ℝ E) {x : M} (hx : I.IsInteriorPoint x) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) := by
  let φ : OpenPartialHomeomorph M E := (chartAt H x).trans I.interiorChart
  have hxφ : x ∈ φ.source := ⟨mem_chart_source H x, by
    rw [ModelWithCorners.interiorChart_source, mem_preimage]
    exact (chartAt H x).interior_extend_target_subset_interior_range
      ((I.isInteriorPoint_iff).1 hx)⟩
  exact exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source hdim φ hxφ hU

/-- Removing a finite set from a preconnected open subset of the intrinsic interior of a manifold
of real dimension greater than one leaves it preconnected. -/
theorem isPreconnected_sdiff_finite_of_isOpen_interior [T2Space M]
    (hdim : 1 < Module.rank ℝ E) {U F : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hUc : IsPreconnected U) (hF : F.Finite) : IsPreconnected (U \ F) := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  let _ : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hUc
  let s : Set V := Subtype.val ⁻¹' F
  have hc : IsPreconnected sᶜ := by
    refine isPreconnected_compl_of_isDiscrete (hF.isClosed.preimage continuous_subtype_val)
      (hF.isDiscrete.preimage continuous_subtype_val.continuousOn Subtype.val_injective)
      fun x _ W hW ↦ ?_
    obtain ⟨K, hKx, hKsub, hKc⟩ :=
      exists_mem_nhds_subset_isConnected_sdiff_singleton_of_isInteriorPoint
        hdim (hUI x.2) (Filter.inter_mem ((hU.isOpenEmbedding_subtypeVal.image_mem_nhds).mpr hW)
          (hU.mem_nhds x.2))
    refine ⟨Subtype.val ⁻¹' K, continuous_subtype_val.continuousAt.preimage_mem_nhds hKx,
      fun y hy ↦ by
        obtain ⟨w, hwW, hwy⟩ := (hKsub hy).1; exact Subtype.val_injective hwy ▸ hwW,
      ?_⟩
    have him : Subtype.val '' ((Subtype.val ⁻¹' K) \ {x}) = K \ {x.1} := by
      ext z; constructor
      · rintro ⟨w, ⟨hwK, hwx⟩, rfl⟩
        exact ⟨hwK, fun h ↦ hwx (Subtype.val_injective h)⟩
      · rintro ⟨hzK, hzx⟩
        exact ⟨⟨z, (hKsub hzK).2⟩, ⟨hzK, fun h ↦ hzx (congrArg Subtype.val h)⟩, rfl⟩
    refine ⟨?_, hU.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image.mp
      (him ▸ hKc.isPreconnected)⟩
    obtain ⟨z, hz⟩ := hKc.nonempty; rw [← him] at hz; exact ⟨hz.choose, hz.choose_spec.1⟩
  have himage : Subtype.val '' sᶜ = U \ F := by rw [image_compl_preimage, Subtype.range_val]; rfl
  exact himage ▸ hc.image _ continuous_subtype_val.continuousOn

/-- Removing a finite set from the intrinsic interior `I.interior M` of a connected `C^n`
(`n ≠ 0`) manifold of real dimension greater than one leaves it preconnected. -/
theorem isPreconnected_interior_sdiff_finite [T2Space M] [PreconnectedSpace M]
    {n : ℕ∞ω} [IsManifold I n M] (hn : n ≠ 0) (hdim : 1 < Module.rank ℝ E)
    {F : Set M} (hF : F.Finite) : IsPreconnected (I.interior M \ F) :=
  isPreconnected_sdiff_finite_of_isOpen_interior hdim (I.isOpen_interior hn) Subset.rfl
    (I.isPreconnected_interior hn) hF

end PuncturedInterior

section BoundaryNull

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- On a `C¹` Lindelöf Riemannian manifold with corners, the intrinsic boundary `I.boundary M` has
Riemannian volume zero. -/
theorem riemannianVolume_boundary_eq_zero :
    riemannianVolume I M (I.boundary M) = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [← isNullSet_iff_riemannianVolume_eq_zero, isNullSet_iff]
  intro α μ _
  refine MeasureTheory.measure_mono_null (fun y hy ↦ ?_) (I.convex_range.addHaar_frontier μ)
  obtain ⟨x, ⟨hx, hxs⟩, rfl⟩ := hy
  have hxs' : x ∈ (chartAt H α).source := by simpa [extChartAt_source] using hxs
  have hxb : ¬ I.IsInteriorPoint x := (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := (1 : ℕ∞ω)) one_ne_zero
    (chart_mem_atlas H α) hxs'] at hxb
  rw [I.isClosed_range.frontier_eq]
  exact ⟨⟨chartAt H α x, rfl⟩, fun hmem ↦ hxb
    ((chartAt H α).mem_interior_extend_target ((chartAt H α).map_source hxs') hmem)⟩

end BoundaryNull

end TauCeti

/-! ### 2. Orientation-Preserving Multi-Point Isotopy in the Intrinsic Interior -/

namespace Diffeomorph

section Isotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {n : ℕ∞} [IsManifold I 1 M] [IsManifold I n M]

private theorem isOrientationPreserving_chartExtend_of_family (hn : 1 ≤ n) {K : Set E}
    (hK : IsCompact K) {x₀ : M} (hKt : K ⊆ interior (extChartAt I x₀).target)
    {τ : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      fun q : ℝ × E ↦ τ q.1 q.2)
    (hτK : ∀ t, ∀ p ∉ K, τ t p = p) (hτ0 : ∀ p, τ 0 p = p)
    {κ : Type*} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ) :
    ((τ 1).chartExtend x₀ hK hKt (hτK 1)).IsOrientationPreserving o o := by
  let F : ℝ × M → M := fun q ↦ TauCeti.chartExtend I (τ q.1) x₀ q.2
  have hmaps (t : ℝ) : MapsTo (τ t) K K := fun p hp ↦ by
    by_contra hp'
    have heq := hτK t ((τ t) p) hp'; rw [(τ t).injective heq] at hp'; exact hp' hp
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 F :=
    TauCeti.contMDiff_chartExtend hτ hK hKt hmaps hτK
  have hFt (t : ℝ) : (fun y ↦ F (t, y)) = ⇑((τ t).chartExtend x₀ hK hKt (hτK t)) :=
    (Diffeomorph.coe_chartExtend (φ := τ t) (x := x₀) (hK := hK) (hKt := hKt)
      (hφ := hτK t)).symm
  have hD (z : M) (t : ℝ) : (mfderiv I I (fun y ↦ F (t, y)) z).IsInvertible := by
    rw [hFt t]
    exact ((τ t).chartExtend x₀ hK hKt (hτK t)).isInvertible_mfderiv
      (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne') (x := z)
  intro z
  rw [← hFt 1, TauCeti.Manifold.Orientation.isOrientationPreservingAt_family_iff
    (L := 𝓘(ℝ, ℝ)) o o hF z (hD z) 1 0]
  have hF0 : (fun y ↦ F (0, y)) = id := by
    ext y; change TauCeti.chartExtend I (τ 0) x₀ y = id y
    rw [show ⇑(τ 0) = id from funext hτ0, TauCeti.chartExtend_id]
  rw [hF0]; exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z

/-- In a Hausdorff `C^n` (`1 ≤ n`) manifold with corners, any two points of a preconnected open
subset `V ⊆ I.interior M` are carried one to the other by an orientation-preserving `C^n`
diffeomorphism supported in a compact subset of `V`. -/
theorem exists_isOrientationPreserving_apply_eq_of_isOpen (hn : 1 ≤ n)
    {V : Set M} (hV : IsOpen V) (hVI : V ⊆ I.interior M) (hVc : IsPreconnected V)
    {x y : M} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ (Φ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M), IsCompact K ∧ K ⊆ V ∧
      (∀ z ∉ K, Φ z = z) ∧ Φ x = y ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o := by
  let _ : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVc
  let R (a b : V) : Prop :=
    ∃ (Φ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M), IsCompact K ∧ K ⊆ V ∧
      (∀ z ∉ K, Φ z = z) ∧ Φ a.1 = b.1 ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o
  have hR_refl (a : V) : R a a :=
    ⟨Diffeomorph.refl I M n, ∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl, rfl,
      fun o ↦ IsOrientationPreserving.refl o⟩
  have hR_symm {a b : V} (hab : R a b) : R b a := by
    obtain ⟨Φ, K, hK, hKV, hKfix, hΦab, ho⟩ := hab
    refine ⟨Φ.symm, K, hK, hKV, fun z hz ↦ ?_, Φ.symm_apply_eq.mpr hΦab.symm,
      fun o ↦ (ho o).symm (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne')⟩
    calc Φ.symm z = Φ.symm (Φ z) := by rw [hKfix z hz]
      _ = z := Φ.symm_apply_apply z
  have hR_trans {a b c : V} (hab : R a b) (hbc : R b c) : R a c := by
    obtain ⟨Φ₁, K₁, hK₁, hK₁V, hfix₁, h₁, ho₁⟩ := hab
    obtain ⟨Φ₂, K₂, hK₂, hK₂V, hfix₂, h₂, ho₂⟩ := hbc
    refine ⟨Φ₁.trans Φ₂, K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁V hK₂V,
      fun z hz ↦ by simp only [mem_union, not_or] at hz; simp [hfix₁ z hz.1, hfix₂ z hz.2],
      by simp [h₁, h₂], fun o ↦ (ho₁ o).trans (ho₂ o)⟩
  have hR_local (z : V) : ∃ W ∈ 𝓝 z, ∀ w ∈ W, R z w := by
    set e := extChartAt I z.1
    let c : E := e z.1
    have htarget : e.target ∈ 𝓝 c :=
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := (1 : ℕ∞ω)) one_ne_zero z.1 (mem_extChartAt_source z.1) (hVI z.2)
    have hcont_symm : ContinuousAt e.symm c :=
      (continuousOn_extChartAt_symm z.1).continuousAt htarget
    have hpreV : e.symm ⁻¹' V ∈ 𝓝 c :=
      hcont_symm.preimage_mem_nhds <| by
        simpa [c, e.left_inv (mem_extChartAt_source z.1)] using hV.mem_nhds z.2
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (interior_mem_nhds.mpr htarget) hpreV)
    have hKc : IsCompact (closedBall c r) := isCompact_closedBall c r
    have hKt : closedBall c r ⊆ interior e.target := hball.trans inter_subset_left
    have hKm : IsCompact (e.symm '' closedBall c r) :=
      hKc.image_of_continuousOn
        ((continuousOn_extChartAt_symm z.1).mono (hKt.trans interior_subset))
    obtain ⟨δ, hδ, τ, hτ, hτsupp, hτ0, hτadd⟩ :=
      TauCeti.exists_diffeomorph_family_apply_eq_add c hr hn
    have hW_mem : e.source ∩ e ⁻¹' ball c (min r δ) ∈ 𝓝 z.1 := Filter.inter_mem
      ((isOpen_extChartAt_source z.1).mem_nhds (mem_extChartAt_source z.1))
      ((continuousAt_extChartAt z.1).preimage_mem_nhds (Metric.ball_mem_nhds c (lt_min hr hδ)))
    refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' ball c (min r δ)),
      continuous_subtype_val.continuousAt.preimage_mem_nhds hW_mem, fun w hw ↦ ?_⟩
    let d : E := e w.1 - c
    have hd_δ : ‖d‖ < δ :=
      lt_of_lt_of_le (by simpa [d, dist_eq_norm] using hw.2) (min_le_right _ _)
    let τ' : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun t ↦ τ (t • d)
    have hτK : ∀ t : ℝ, ∀ p ∉ closedBall c r, τ' t p = p :=
      fun t p hp ↦ hτsupp (t • d) p fun hpb ↦ hp (ball_subset_closedBall hpb)
    refine ⟨(τ' 1).chartExtend z.1 hKc hKt (hτK 1), e.symm '' closedBall c r, hKm,
      image_subset_iff.mpr (hball.trans inter_subset_right),
      fun u hu ↦ Diffeomorph.chartExtend_eq_self hu, ?_, fun {_} _ o ↦ ?_⟩
    · have hΦz := Diffeomorph.chartExtend_extChartAt_symm (φ := τ' 1) (x := z.1)
        (hK := hKc) (hKt := hKt) (hφ := hτK 1) (mem_extChartAt_target z.1)
      rw [extChartAt_to_inv] at hΦz
      rw [show ((τ' 1).chartExtend z.1 hKc hKt (hτK 1)) z.1 = e.symm (τ' 1 c) from hΦz]
      simp only [τ', one_smul, hτadd d hd_δ, d, c, add_sub_cancel, e.left_inv hw.1]
    · have hsmul : ContDiff ℝ n (fun q : ℝ × E ↦ (q.1 • d, q.2)) :=
        (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
      have hcomp := contMDiff_iff_contDiff.mpr (hτ.comp hsmul)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcomp
      exact isOrientationPreserving_chartExtend_of_family hn hKc hKt
        (hcomp.of_le (m := (1 : ℕ∞ω)) (n := (n : ℕ∞ω)) (by exact_mod_cast hn))
        hτK (fun p ↦ by simp [τ', hτ0]) o
  let S : Set V := {w : V | R ⟨x, hx⟩ w}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun w hw ↦
    let ⟨W, hW, hRW⟩ := hR_local w
    Filter.mem_of_superset hW fun u hu ↦ hR_trans hw (hRW u hu)
  have hS_closed : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun w hw ↦
    let ⟨W, hW, hRW⟩ := hR_local w
    Filter.mem_of_superset hW fun u hu hxu ↦ hw (hR_trans hxu (hR_symm (hRW u hu)))
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨x, hx⟩, hR_refl ⟨x, hx⟩⟩)
  have hmem : ⟨y, hy⟩ ∈ S := hS_univ ▸ trivial
  exact hmem

/-- Matching two injective finite-set configurations in a preconnected open subset `V` of
`I.interior M` (when `1 < Module.rank ℝ E`) by an orientation-preserving `C^n` diffeomorphism
supported in a compact subset of `V`. -/
theorem exists_isOrientationPreserving_eqOn_of_isOpen (hn : 1 ≤ n)
    (hdim : 1 < Module.rank ℝ E) {V : Set M} (hV : IsOpen V) (hVI : V ⊆ I.interior M)
    (hVc : IsPreconnected V) {ι : Type*} (s : Finset ι) {f g : ι → M}
    (hf : InjOn f s) (hg : InjOn g s) (hfV : MapsTo f s V) (hgV : MapsTo g s V) :
    ∃ (Φ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M), IsCompact K ∧ K ⊆ V ∧
      (∀ z ∉ K, Φ z = z) ∧ EqOn (Φ ∘ f) g s ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl I M n, ∅, isCompact_empty, empty_subset _, fun _ _ ↦ rfl,
      by simp, fun o ↦ IsOrientationPreserving.refl o⟩
  | @insert a s has ih =>
    have hs : (s : Set ι) ⊆ (↑(insert a s) : Set ι) := by simp
    obtain ⟨Φ, K, hK, hKV, hΦK, hΦ, hoΦ⟩ :=
      ih (hf.mono hs) (hg.mono hs) (hfV.mono_left hs) (hgV.mono_left hs)
    let P : Set M := g '' (s : Set ι)
    have hP : P.Finite := s.finite_toSet.image g
    have hfaV : Φ (f a) ∈ V := by
      by_cases hfa : f a ∈ K
      · by_contra hnot
        have hfix : Φ (Φ (f a)) = Φ (f a) := hΦK _ fun h ↦ hnot (hKV h)
        exact hnot ((Φ.injective hfix).symm ▸ hfV (by simp))
      · rw [hΦK _ hfa]; exact hfV (by simp)
    have hfaP : Φ (f a) ∉ P := fun ⟨i, hi, heq⟩ ↦
      has (hf (by simp) (hs hi) (Φ.injective (heq.symm.trans (hΦ hi).symm)) ▸ hi)
    have hgaP : g a ∉ P := fun ⟨i, hi, heq⟩ ↦ has (hg (hs hi) (by simp) heq ▸ hi)
    obtain ⟨Ψ, L, hL, hLV, hΨL, hΨ, hoΨ⟩ :=
      exists_isOrientationPreserving_apply_eq_of_isOpen hn (hV.sdiff hP.isClosed)
        (sdiff_subset.trans hVI)
        (TauCeti.isPreconnected_sdiff_finite_of_isOpen_interior hdim hV hVI hVc hP)
        ⟨hfaV, hfaP⟩ ⟨hgV (by simp), hgaP⟩
    refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, union_subset hKV (hLV.trans sdiff_subset),
      fun z hz ↦ by simp only [mem_union, not_or] at hz; simp [hΦK z hz.1, hΨL z hz.2],
      fun i hi ↦ ?_, fun o ↦ (hoΦ o).trans (hoΨ o)⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa only [Diffeomorph.coe_trans, Function.comp_apply] using hΨ
    · have hΦi : Φ (f i) = g i := hΦ hi
      have hΨfix := hΨL (g i) fun hiL ↦ (hLV hiL).2 ⟨i, hi, rfl⟩
      simp only [Diffeomorph.coe_trans, Function.comp_apply, hΦi, hΨfix]

/-- Matching two injective finite configurations in a preconnected open subset `V` of
`I.interior M` (when `1 < Module.rank ℝ E`) by an orientation-preserving `C^n` diffeomorphism
supported in a compact subset of `V`. -/
theorem exists_isOrientationPreserving_comp_eq_of_isOpen (hn : 1 ≤ n)
    (hdim : 1 < Module.rank ℝ E) {V : Set M} (hV : IsOpen V) (hVI : V ⊆ I.interior M)
    (hVc : IsPreconnected V) {ι : Type*} [Finite ι] {f g : ι → M}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfV : ∀ i, f i ∈ V) (hgV : ∀ i, g i ∈ V) :
    ∃ (Φ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M), IsCompact K ∧ K ⊆ V ∧
      (∀ z ∉ K, Φ z = z) ∧ Φ ∘ f = g ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o := by
  classical
  cases nonempty_fintype ι
  obtain ⟨Φ, K, hK, hKV, hΦK, hΦ, ho⟩ :=
    exists_isOrientationPreserving_eqOn_of_isOpen hn hdim hV hVI hVc Finset.univ hf.injOn
      hg.injOn (fun i _ ↦ hfV i) (fun i _ ↦ hgV i)
  exact ⟨Φ, K, hK, hKV, hΦK, funext fun i ↦ hΦ (by simp), ho⟩

/-- On a connected Hausdorff `C^n` (`1 ≤ n`) manifold with corners of dimension greater than one,
any two injective finite configurations in `I.interior M` are intertwined by an
orientation-preserving `C^n` diffeomorphism compactly supported in `I.interior M`. -/
theorem exists_isOrientationPreserving_comp_eq_of_connected [ConnectedSpace M] (hn : 1 ≤ n)
    (hdim : 1 < Module.rank ℝ E) {ι : Type*} [Finite ι] {f g : ι → M}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfI : ∀ i, f i ∈ I.interior M) (hgI : ∀ i, g i ∈ I.interior M) :
    ∃ (Φ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M), IsCompact K ∧ K ⊆ I.interior M ∧
      (∀ z ∉ K, Φ z = z) ∧ Φ ∘ f = g ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o :=
  exists_isOrientationPreserving_comp_eq_of_isOpen hn hdim
    (I.isOpen_interior (n := (n : ℕ∞ω))
      (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne')) Subset.rfl
    (I.isPreconnected_interior (n := (n : ℕ∞ω))
      (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'))
    hf hg hfI hgI

end Isotopy

end Diffeomorph

/-! ### 3. Radial Scaling and Orientation-Preserving Linear Germs -/

namespace Diffeomorph

section RadialAndLinear

/-- Any `C^n` (`1 ≤ n`) diffeomorphism of a finite-dimensional real normed space `E` that fixes
the complement of some ball `ball c R` preserves every orientation of `E`. -/
theorem isOrientationPreserving_of_eqOn_compl_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n)
    {c : E} {R : ℝ} {Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hΦ : ∀ x ∉ ball c R, Φ x = x)
    {κ : Type*} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ) :
    Φ.IsOrientationPreserving o o := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · intro x
    have hid : (Φ : E → E) = id := funext fun z ↦ Subsingleton.elim _ _
    change o.IsOrientationPreservingAt o (Φ : E → E) x; rw [hid]
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hR₀ : 0 < max R 1 + 1 := by linarith [le_max_right R 1]
    let y : E := c + ((max R 1 + 1) / ‖v‖) • v
    have hy_not : y ∉ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR₀.le (norm_nonneg v)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
      linarith [le_max_left R 1]
    have hev : (Φ : E → E) =ᶠ[𝓝 y] id := Filter.eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds hy_not)
      fun z hz ↦ hΦ z fun hzb ↦ hz (ball_subset_closedBall hzb)
    have hy_sign : o.orientationSign o Φ y = 1 := by
      obtain ⟨e, he, heo⟩ :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o o id y).mp
          (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o y)
      rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff,
        TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
      refine ⟨e, he.trans hev.mfderiv_eq.symm, ?_⟩
      change _root_.Orientation.map κ e.toLinearEquiv (o.orientationAt y) = o.orientationAt (Φ y)
      rw [heo, hev.eq_of_nhds]
    intro x
    rw [← TauCeti.Manifold.Orientation.orientationSign_eq_one_iff,
      Diffeomorph.orientationSign_eq_orientationSign o o Φ
        (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne') x y]
    exact hy_sign

private theorem exists_radialScale_inner_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c₀ : E) {a b c : ℝ} (ha : 0 < a)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hab : a < b) {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ x ∈ ball c₀ a, Φ x = c₀ + c • (x - c₀)) ∧
      (∀ x ∉ ball c₀ b, Φ x = x) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        Φ.IsOrientationPreserving o o := by
  have hba : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hab)
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - a ^ 2) / (b ^ 2 - a ^ 2))
  have hχ_diff : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_mono : Monotone χ := fun t₁ t₂ ht ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right ht _) hba.le)
  have hχ_zero {t : ℝ} (ht : t ≤ a ^ 2) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le)
  have hχ_one {t : ℝ} (ht : b ^ 2 ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hba]; linarith)
  let lam : ℝ → ℝ := fun t ↦ c + (1 - c) * χ t
  have hlam_ge (t : ℝ) : c ≤ lam t := by
    have : 0 ≤ (1 - c) * χ t := mul_nonneg (sub_nonneg.mpr hc1) (Real.smoothTransition.nonneg _)
    dsimp [lam]; linarith
  have hlam_pos (t : ℝ) : 0 < lam t := lt_of_lt_of_le hc0 (hlam_ge t)
  have hlam_mono : Monotone lam := fun t₁ t₂ ht ↦ by
    dsimp [lam]; linarith [mul_le_mul_of_nonneg_left (hχ_mono ht) (sub_nonneg.mpr hc1)]
  have hlam_diff : ContDiff ℝ ∞ lam := contDiff_const.add (contDiff_const.mul hχ_diff)
  let g : E → E := fun y ↦ lam ⟪y, y⟫_ℝ • y
  have hg_diff : ContDiff ℝ ∞ g :=
    (hlam_diff.comp (contDiff_id.inner ℝ contDiff_id)).smul contDiff_id
  have hg_fderiv (y : E) : ∃ e : E ≃L[ℝ] E, HasFDerivAt g (e : E →L[ℝ] E) y := by
    let α : ℝ := lam ⟪y, y⟫_ℝ
    let β : ℝ := 2 * deriv lam ⟪y, y⟫_ℝ
    let L : E →L[ℝ] E :=
      α • ContinuousLinearMap.id ℝ E + (β • innerSL ℝ y).smulRight y
    have hL_deriv : HasFDerivAt g L y := by
      have h1 : HasFDerivAt (fun z : E ↦ ⟪z, z⟫_ℝ) (2 • innerSL ℝ y) y := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have heq :
            (fun h : E ↦ ⟪y + h, y + h⟫_ℝ - ⟪y, y⟫_ℝ - (2 • innerSL ℝ y) h) =
            fun h : E ↦ ‖h‖ ^ 2 := funext fun h ↦ by
          rw [two_smul, add_apply, innerSL_apply_apply, inner_add_left, inner_add_right,
            inner_add_right, real_inner_comm h y, real_inner_self_eq_norm_sq h]; ring
        rw [heq, Asymptotics.isLittleO_iff]
        intro ε hε; filter_upwards [Metric.ball_mem_nhds 0 hε] with h hh
        rw [mem_ball_zero_iff] at hh
        rw [sq, Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
        exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
      have h2 : HasDerivAt lam (deriv lam ⟪y, y⟫_ℝ) ⟪y, y⟫_ℝ :=
        (hlam_diff.differentiable (by simp) _).hasDerivAt
      convert (h2.comp_hasFDerivAt (f := fun z : E ↦ ⟪z, z⟫_ℝ) y h1).smul (hasFDerivAt_id y)
        using 1
      · ext v; rfl
      · ext v
        change L v = α • v + ((deriv lam ⟪y, y⟫_ℝ • (2 • innerSL ℝ y)) v) • y
        dsimp [L, α, β]
        simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, two_smul]
        ring_nf
    have hcoerc (v : E) : c * ‖v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ := by
      have hβ : 0 ≤ β := mul_nonneg zero_le_two hlam_mono.deriv_nonneg
      have hinner : ⟪L v, v⟫_ℝ = α * ‖v‖ ^ 2 + β * ⟪y, v⟫_ℝ ^ 2 := by
        change ⟪α • v + (β * ⟪y, v⟫_ℝ) • y, v⟫_ℝ = _
        rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
      nlinarith [hlam_ge ⟪y, y⟫_ℝ, sq_nonneg ‖v‖, sq_nonneg ⟪y, v⟫_ℝ]
    have hinj : Function.Injective L := by
      rw [show Function.Injective L ↔ Function.Injective L.toLinearMap from Iff.rfl,
        ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hsq : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left
        (by simpa [show L v = 0 from hv] using hcoerc v) hc0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    let e0 : E ≃ₗ[ℝ] E :=
      LinearEquiv.ofBijective L.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have he0 : (e0.toContinuousLinearEquiv : E →L[ℝ] E) = L := by ext v; rfl
    exact ⟨e0.toContinuousLinearEquiv, he0 ▸ hL_deriv⟩
  have hg_bij : Function.Bijective g := by
    let ρ : ℝ → ℝ := fun r ↦ r * lam (r ^ 2)
    have hρ_strict : StrictMonoOn ρ (Ici 0) := fun r₁ hr₁ r₂ _ hlt ↦
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (hlam_pos _))
        (mul_le_mul_of_nonneg_left (hlam_mono (sq_le_sq' (by linarith [mem_Ici.mp hr₁]) hlt.le))
          (le_trans (mem_Ici.mp hr₁) hlt.le))
    have hnorm (y : E) : ‖g y‖ = ρ ‖y‖ := by
      simp only [g, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (hlam_pos _).le,
        ρ, mul_comm]
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun w ↦ ?_⟩
    · have hnr : ‖y₁‖ = ‖y₂‖ := hρ_strict.injOn (mem_Ici.mpr (norm_nonneg _))
        (mem_Ici.mpr (norm_nonneg _)) (by rw [← hnorm y₁, ← hnorm y₂, heq])
      have hlam_eq : lam ⟪y₁, y₁⟫_ℝ = lam ⟪y₂, y₂⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnr]
      dsimp [g] at heq; rw [hlam_eq] at heq
      exact smul_right_injective E (hlam_pos _).ne' heq
    · by_cases hw : w = 0
      · exact ⟨0, by simp [g, hw]⟩
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let M : ℝ := max b ‖w‖
        have hM_sq : b ^ 2 ≤ M ^ 2 :=
          sq_le_sq' (by linarith [le_max_left b ‖w‖]) (le_max_left _ _)
        have hρM : ρ M = M := by dsimp [ρ, lam]; rw [hχ_one hM_sq]; ring
        have hρ_cont : ContinuousOn ρ (Icc 0 M) :=
          (continuous_id.mul (hlam_diff.continuous.comp (continuous_pow 2))).continuousOn
        obtain ⟨r, ⟨hr0, _⟩, hρr⟩ := intermediate_value_Icc
          (le_trans hw_pos.le (le_max_right _ _)) hρ_cont
          (by rw [hρM]; exact ⟨by simp [ρ], le_max_right _ _⟩)
        have hr_pos : 0 < r := (eq_or_lt_of_le hr0).elim
          (fun h ↦ by simp [ρ, ← h] at hρr; exact absurd hρr.symm hw_pos.ne') id
        refine ⟨(r / ‖w‖) • w, ?_⟩
        have hnorm_y : ‖(r / ‖w‖) • w‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hw_pos.le),
            div_mul_cancel₀ _ hw_pos.ne']
        have hlam_r : lam (r ^ 2) = ‖w‖ / r := by
          have : r * lam (r ^ 2) = ‖w‖ := hρr; field_simp [hr_pos.ne']; linarith
        dsimp [g]; rw [real_inner_self_eq_norm_sq, hnorm_y, hlam_r, smul_smul,
          show (‖w‖ / r) * (r / ‖w‖) = 1 by field_simp [hr_pos.ne', hw_pos.ne'], one_smul]
  let eg : E ≃ E := Equiv.ofBijective g hg_bij
  have hinv_diff : ContDiff ℝ ∞ (eg.symm : E → E) := by
    rw [contDiff_iff_contDiffAt]; intro w₀
    obtain ⟨e, he⟩ := hg_fderiv (eg.symm w₀)
    have hcd : ContDiffAt ℝ ∞ g (eg.symm w₀) := hg_diff.contDiffAt
    set ψ := hcd.toOpenPartialHomeomorph g he (by simp)
    have hgy : g (eg.symm w₀) = w₀ := eg.apply_symm_apply w₀
    refine ((hgy ▸ hcd.to_localInverse he (by simp) :
        ContDiffAt ℝ ∞ (hcd.localInverse he (by simp)) w₀)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds
      (hgy ▸ hcd.image_mem_toOpenPartialHomeomorph_target he (by simp))] with w hw
    exact eg.symm_apply_eq.mpr (ψ.right_inv hw).symm
  let Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun x ↦ c₀ + eg (x - c₀), invFun := fun y ↦ c₀ + eg.symm (y - c₀)
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      contMDiff_toFun := contMDiff_iff_contDiff.mpr <|
        (contDiff_const.add (hg_diff.comp (contDiff_id.sub contDiff_const))).of_le
          (by exact_mod_cast le_top)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr <|
        (contDiff_const.add (hinv_diff.comp (contDiff_id.sub contDiff_const))).of_le
          (by exact_mod_cast le_top) }
  have hΦ_in : ∀ x ∈ ball c₀ a, Φ x = c₀ + c • (x - c₀) := fun x hx ↦ by
    change c₀ + lam ⟪x - c₀, x - c₀⟫_ℝ • (x - c₀) = c₀ + c • (x - c₀)
    rw [real_inner_self_eq_norm_sq]; simp [lam, hχ_zero
      (sq_le_sq' (by linarith [norm_nonneg (x - c₀)]) (mem_ball_iff_norm.mp hx).le)]
  have hΦ_out : ∀ x ∉ ball c₀ b, Φ x = x := fun x hx ↦ by
    change c₀ + lam ⟪x - c₀, x - c₀⟫_ℝ • (x - c₀) = x
    rw [real_inner_self_eq_norm_sq]
    simp [lam, hχ_one (pow_le_pow_left₀ (le_trans ha.le hab.le)
      (show b ≤ ‖x - c₀‖ by simpa [mem_ball, dist_eq_norm] using hx) 2)]
  exact ⟨Φ, hΦ_in, hΦ_out, fun o ↦ isOrientationPreserving_of_eqOn_compl_ball hn hΦ_out o⟩

/-- Compactly supported radial scaling diffeomorphism on a finite-dimensional real inner product
space: scales `ball c₀ a` linearly by `c > 0` around `c₀`, fixes `(ball c₀ b)ᶜ` when
`max a (c * a) < b`, and preserves every orientation. -/
theorem exists_radialScale_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c₀ : E) {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hab : max a (c * a) < b) {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ x ∈ ball c₀ a, Φ x = c₀ + c • (x - c₀)) ∧
      (∀ x ∉ ball c₀ b, Φ x = x) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        Φ.IsOrientationPreserving o o := by
  by_cases hc1 : c ≤ 1
  · exact exists_radialScale_inner_le_one c₀ ha hc hc1 (lt_of_le_of_lt (le_max_left _ _) hab) hn
  · have hc_gt : 1 < c := lt_of_not_ge hc1
    obtain ⟨Ψ, hΨ_in, hΨ_out, ho⟩ := exists_radialScale_inner_le_one c₀ (mul_pos hc ha)
      (inv_pos.mpr hc) (inv_le_one_of_one_le₀ hc_gt.le) (lt_of_le_of_lt (le_max_right _ _) hab) hn
    refine ⟨Ψ.symm, fun x hx ↦ ?_, fun x hx ↦ Ψ.symm_apply_eq.mpr (hΨ_out x hx).symm,
      fun o ↦ (ho o).symm (WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne')⟩
    have hy : c₀ + c • (x - c₀) ∈ ball c₀ (c * a) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hx) hc
    have hy_eq : Ψ (c₀ + c • (x - c₀)) = x := by simpa [smul_smul, hc.ne'] using hΨ_in _ hy
    exact Ψ.symm_apply_eq.mpr hy_eq.symm

private def RealizableGerm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ∞) (L : E ≃L[ℝ] E) : Prop :=
  ∀ (c₀ : E) {R : ℝ}, 0 < R →
    ∃ (r : ℝ) (Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), 0 < r ∧
      (∀ x ∈ ball c₀ r, Φ x = c₀ + L (x - c₀)) ∧ (∀ x ∉ ball c₀ R, Φ x = x) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        Φ.IsOrientationPreserving o o

private theorem realizableGerm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} : RealizableGerm E n 1 := fun c₀ R hR ↦
  ⟨R, Diffeomorph.refl 𝓘(ℝ, E) E n, hR, fun x _ ↦ by change x = c₀ + (x - c₀); abel,
    fun _ _ ↦ rfl, fun o ↦ IsOrientationPreserving.refl o⟩

private theorem realizableGerm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {L₁ L₂ : E ≃L[ℝ] E}
    (h₁ : RealizableGerm E n L₁) (h₂ : RealizableGerm E n L₂) :
    RealizableGerm E n (L₁ * L₂) := by
  intro c₀ R hR
  obtain ⟨r₁, Φ₁, hr₁, h₁_in, h₁_out, ho₁⟩ := h₁ c₀ hR
  obtain ⟨r₂, Φ₂, hr₂, h₂_in, h₂_out, ho₂⟩ := h₂ c₀ hR
  let M : ℝ := ‖L₂.toContinuousLinearMap‖ + 1; have hM : 0 < M := by positivity
  refine ⟨min r₂ (r₁ / M), Φ₂.trans Φ₁, lt_min hr₂ (div_pos hr₁ hM),
    fun x hx ↦ ?_, fun x hx ↦ by change Φ₁ (Φ₂ x) = x; rw [h₂_out x hx, h₁_out x hx],
    fun o ↦ (ho₂ o).trans (ho₁ o)⟩
  have hΦ₂x := h₂_in x <| mem_ball_iff_norm.mpr <|
    (mem_ball_iff_norm.mp hx).trans_le (min_le_left _ _)
  have hmem₁ : Φ₂ x ∈ ball c₀ r₁ := by
    rw [hΦ₂x, mem_ball_iff_norm, add_sub_cancel_left]
    have hxM : ‖x - c₀‖ < r₁ / M := (mem_ball_iff_norm.mp hx).trans_le (min_le_right _ _)
    calc ‖L₂ (x - c₀)‖ ≤ ‖L₂.toContinuousLinearMap‖ * ‖x - c₀‖ :=
        L₂.toContinuousLinearMap.le_opNorm _
      _ ≤ M * ‖x - c₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (r₁ / M) := mul_lt_mul_of_pos_left hxM hM
      _ = r₁ := mul_div_cancel₀ r₁ hM.ne'
  change Φ₁ (Φ₂ x) = c₀ + (L₁ * L₂) (x - c₀)
  rw [h₁_in (Φ₂ x) hmem₁, hΦ₂x, add_sub_cancel_left]; rfl

private theorem realizableGerm_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ∞} {L : E ≃L[ℝ] E}
    (hL : RealizableGerm E n L) (k : ℕ) :
    RealizableGerm E n (L ^ k) := by
  induction k with
  | zero => simpa using realizableGerm_one
  | succ k ih => rw [pow_succ']; exact realizableGerm_mul hL ih

private theorem exists_linearGerm_near_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ δ > 0, ∀ (T : E ≃L[ℝ] E),
      ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < δ →
      RealizableGerm E n T := by
  let ρ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  let δ : ℝ := 1 / (2 * ((Lρ : ℝ) + 1))
  refine ⟨δ, by positivity, fun T hT c₀ R hR ↦ ?_⟩
  let A : E →L[ℝ] E := T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E
  let u : E → E := fun x ↦ ρ x • A x
  have hlip_bound : ∀ x y : E, dist (u x) (u y) ≤ ((Lρ + 1) * ‖A‖) * dist x y := by
    have hstep (x y : E) (hx1 : ‖x‖ ≤ 1) :
        dist (u x) (u y) ≤ ((Lρ + 1) * ‖A‖) * dist x y := by
      have heq : u x - u y = (ρ x - ρ y) • A x + ρ y • A (x - y) := by
        simp only [u, sub_smul, smul_sub, map_sub]; abel
      rw [dist_eq_norm, heq]
      calc ‖(ρ x - ρ y) • A x + ρ y • A (x - y)‖
          ≤ ‖(ρ x - ρ y) • A x‖ + ‖ρ y • A (x - y)‖ := norm_add_le _ _
        _ = |ρ x - ρ y| * ‖A x‖ + |ρ y| * ‖A (x - y)‖ := by simp [norm_smul]
        _ ≤ ((Lρ : ℝ) * dist x y) * ‖A‖ + 1 * (‖A‖ * dist x y) := add_le_add
            (mul_le_mul (by simpa [Real.dist_eq] using hLρ.dist_le_mul x y)
              (by simpa using (A.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx1
                (norm_nonneg _))) (norm_nonneg _) (by positivity))
            (by rw [abs_of_nonneg ρ.nonneg, dist_eq_norm]
                exact mul_le_mul ρ.le_one (A.le_opNorm _) (norm_nonneg _) zero_le_one)
        _ = ((Lρ + 1) * ‖A‖) * dist x y := by ring
    intro x y
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact hstep x y hx
    · rcases le_or_gt ‖y‖ 1 with hy | hy
      · rw [dist_comm, dist_comm x y]; exact hstep y x hy
      · have h0 (z : E) (hz : 1 < ‖z‖) : u z = 0 := by
          dsimp [u]; rw [ρ.zero_of_le_dist (by simpa using hz.le), zero_smul]
        rw [h0 x hx, h0 y hy, dist_self]; positivity
  let K : ℝ≥0 := (Lρ + 1) * ‖A‖₊
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    calc (K : ℝ) = ((Lρ : ℝ) + 1) * ‖A‖ := by simp [K]
      _ < ((Lρ : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hT (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp
      _ < 1 := by norm_num
  obtain ⟨Φ₀, hΦ₀⟩ := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    ((ρ.contDiff (n := n)).smul (A.contDiff.of_le (by exact_mod_cast le_top)))
    (by exact_mod_cast hn)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [K, NNReal.coe_mul] using hlip_bound x y) hK
  let Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun x ↦ c₀ + R • Φ₀ (R⁻¹ • (x - c₀))
      invFun := fun y ↦ c₀ + R • Φ₀.symm (R⁻¹ • (y - c₀))
      left_inv := fun x ↦ by simp [smul_smul, hR.ne']
      right_inv := fun y ↦ by simp [smul_smul, hR.ne']
      contMDiff_toFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp Φ₀.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const))))
      contMDiff_invFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp Φ₀.symm.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const)))) }
  have hΦ_out : ∀ x ∉ ball c₀ R, Φ x = x := fun x hx ↦ by
    have hnorm : 1 ≤ dist (R⁻¹ • (x - c₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        ← div_eq_inv_mul, le_div_iff₀ hR, one_mul]; simpa [mem_ball, dist_eq_norm] using hx
    change c₀ + R • Φ₀ (R⁻¹ • (x - c₀)) = x
    rw [hΦ₀]; dsimp [u]
    rw [ρ.zero_of_le_dist hnorm, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hR.ne',
      one_smul, add_sub_cancel]
  refine ⟨R / 2, Φ, half_pos hR, fun x hx ↦ ?_, hΦ_out,
    fun o ↦ isOrientationPreserving_of_eqOn_compl_ball hn hΦ_out o⟩
  have hmem : R⁻¹ • (x - c₀) ∈ closedBall (0 : E) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ← div_eq_inv_mul, div_le_iff₀ hR]; linarith [mem_ball_iff_norm.mp hx]
  have hΦ₀x : Φ₀ (R⁻¹ • (x - c₀)) = T (R⁻¹ • (x - c₀)) := by
    rw [hΦ₀]; dsimp [u]; rw [ρ.one_of_mem_closedBall hmem, one_smul]
    change _ + (T (R⁻¹ • (x - c₀)) - R⁻¹ • (x - c₀)) = _; abel
  change c₀ + R • Φ₀ (R⁻¹ • (x - c₀)) = c₀ + T (x - c₀)
  rw [hΦ₀x, ← map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- Local radial scaling diffeomorphism on any finite-dimensional real normed space: for every
`R > 0` and `c > 0`, there exist `r > 0` and an orientation-preserving `C^n` diffeomorphism
supported in `ball c₀ R` that acts as `c₀ + c • (x - c₀)` on `ball c₀ r`. -/
theorem exists_localScale_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c₀ : E) {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {n : ℕ∞}
    (hn : 1 ≤ n) :
    ∃ (r : ℝ) (Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), 0 < r ∧
      (∀ x ∈ ball c₀ r, Φ x = c₀ + c • (x - c₀)) ∧
      (∀ x ∉ ball c₀ R, Φ x = x) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E κ),
        Φ.IsOrientationPreserving o o := by
  let sc (t : ℝ) (ht : t ≠ 0) : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := fun x ↦ t • x, invFun := fun x ↦ t⁻¹ • x
          left_inv := fun x ↦ by simp [smul_smul, ht]
          right_inv := fun x ↦ by simp [smul_smul, ht]
          map_add' := fun x y ↦ smul_add t x y, map_smul' := fun r x ↦ smul_comm t r x }
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  obtain ⟨δ, hδ, hnear⟩ := exists_linearGerm_near_one (E := E) hn
  have htend : Filter.Tendsto (fun N : ℕ ↦ c ^ (1 / (N : ℝ))) Filter.atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((continuousAt_const.rpow continuousAt_id
      (Or.inl hc.ne')).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend δ hδ
  let N : ℕ := max N₀ 1
  let rN : ℝ := c ^ (1 / (N : ℝ))
  have hrN : 0 < rN := Real.rpow_pos_of_pos hc _
  have hN_dist : |rN - 1| < δ := by simpa [Real.dist_eq, rN] using hN₀ N (le_max_left N₀ 1)
  have hnorm : ‖(sc rN hrN.ne').toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < δ := by
    have hsub : (sc rN hrN.ne').toContinuousLinearMap - ContinuousLinearMap.id ℝ E =
        (rN - 1) • ContinuousLinearMap.id ℝ E := by ext x; simp [sc, sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans_lt
      (by simpa using hN_dist)
  have hpow : (sc rN hrN.ne') ^ N = sc c hc.ne' := by
    have hmul (k : ℕ) (x : E) : ((sc rN hrN.ne') ^ k) x = (rN ^ k) • x := by
      induction k with
      | zero => simp only [pow_zero, one_smul]; rfl
      | succ k ih =>
        rw [pow_succ']; change sc rN hrN.ne' (((sc rN hrN.ne') ^ k) x) = _
        rw [ih]; dsimp [sc]; rw [smul_smul, ← pow_succ']
    ext x; rw [hmul N x]
    have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show rN ^ N = c by
      dsimp [rN]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_cancel hN1,
        Real.rpow_one]]; rfl
  exact (hpow ▸ realizableGerm_pow (hnear (sc rN hrN.ne') hnorm) N) c₀ hR

end RadialAndLinear

end Diffeomorph

/-! ### 4. Local Chart Linearization and Finite Multi-Point Realization -/

namespace Diffeomorph

section LocalLinearization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {n : ℕ∞} [IsManifold I 1 M] [IsManifold I n M]

/-- Extending any `C^n` (`1 ≤ n`) diffeomorphism of `E` supported in `closedBall c R` through a
chart at `x₀` yields an orientation-preserving `C^n` diffeomorphism of `M`. -/
theorem isOrientationPreserving_chartExtend_of_eqOn_compl_ball (hn : 1 ≤ n) (x₀ : M)
    {c : E} {R : ℝ} (hR : 0 < R) (hKt : closedBall c R ⊆ interior (extChartAt I x₀).target)
    {φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E} (hφ : ∀ p ∉ closedBall c R, φ p = p)
    {κ : Type*} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ) :
    (φ.chartExtend x₀ (isCompact_closedBall c R) hKt hφ).IsOrientationPreserving o o := by
  let Φ := φ.chartExtend x₀ (isCompact_closedBall c R) hKt hφ
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hid : (Φ : M → M) = id := funext fun z ↦ by
      dsimp [Φ]; rw [Diffeomorph.coe_chartExtend]
      by_cases hs : z ∈ (extChartAt I x₀).source
      · rw [TauCeti.chartExtend_of_mem hs,
          Subsingleton.elim (φ (extChartAt I x₀ z)) (extChartAt I x₀ z),
          (extChartAt I x₀).left_inv hs]
      · exact TauCeti.chartExtend_of_notMem hs
    intro z; change o.IsOrientationPreservingAt o (Φ : M → M) z; rw [hid]
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hK_closed : IsClosed ((extChartAt I x₀).symm '' closedBall c R) :=
      ((isCompact_closedBall c R).image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono (hKt.trans interior_subset))).isClosed
    have hsign_out : ∀ z ∉ (extChartAt I x₀).symm '' closedBall c R,
        o.orientationSign o Φ z = 1 := fun z hz ↦ by
      have hev : (Φ : M → M) =ᶠ[𝓝 z] id := Filter.eventually_of_mem
        (hK_closed.isOpen_compl.mem_nhds hz) fun w hw ↦ Diffeomorph.chartExtend_eq_self hw
      obtain ⟨e, he, heo⟩ :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o o id z).mp
          (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o z)
      rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff,
        TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
      exact ⟨e, he.trans hev.mfderiv_eq.symm, by rw [hev.eq_of_nhds]; exact heo⟩
    obtain ⟨δ, hδ, hthick⟩ :=
      (isCompact_closedBall c R).exists_thickening_subset_open isOpen_interior hKt
    have hball_sub : ball c (R + δ) ⊆ interior (extChartAt I x₀).target :=
      fun p hp ↦ hthick <| by
        by_cases hpc : p ∈ closedBall c R
        · exact self_subset_thickening hδ (closedBall c R) hpc
        · have hRp : R < ‖p - c‖ := by simpa [mem_closedBall, dist_eq_norm] using hpc
          have hp0 : 0 < ‖p - c‖ := hR.trans hRp
          let w : E := c + (R / ‖p - c‖) • (p - c)
          refine mem_thickening_iff.mpr ⟨w, ?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (div_nonneg hR.le hp0.le), div_mul_cancel₀ _ hp0.ne']
          · rw [dist_eq_norm, show p - w = (1 - R / ‖p - c‖) • (p - c) by dsimp [w]; module,
              norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hRp.le hp0.le)),
              sub_mul, one_mul, div_mul_cancel₀ _ hp0.ne']
            linarith [mem_ball_iff_norm.mp hp]
    let U : Set M := (extChartAt I x₀).symm '' ball c (R + δ)
    have hU_pre : IsPreconnected U := (convex_ball c (R + δ)).isPreconnected.image _
      ((continuousOn_extChartAt_symm x₀).mono (hball_sub.trans interior_subset))
    let p₀ : E := c + ((R + δ / 2) / ‖v‖) • v
    have hp₀_norm : ‖p₀ - c‖ = R + δ / 2 := by
      dsimp [p₀]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hp₀_ball : p₀ ∈ ball c (R + δ) := by rw [mem_ball_iff_norm, hp₀_norm]; linarith
    let y₀ := (extChartAt I x₀).symm p₀
    have hy₀_not : y₀ ∉ (extChartAt I x₀).symm '' closedBall c R := by
      rintro ⟨q, hq, hqy⟩
      have heq := congrArg (extChartAt I x₀) hqy
      rw [(extChartAt I x₀).right_inv (hKt.trans interior_subset hq),
        (extChartAt I x₀).right_inv (hball_sub.trans interior_subset hp₀_ball)] at heq
      have : ‖p₀ - c‖ ≤ R := heq ▸ mem_closedBall_iff_norm.mp hq
      linarith [hp₀_norm]
    intro z; rw [← TauCeti.Manifold.Orientation.orientationSign_eq_one_iff]
    by_cases hz : z ∈ (extChartAt I x₀).symm '' closedBall c R
    · obtain ⟨q, hq, rfl⟩ := hz
      have hzU : (extChartAt I x₀).symm q ∈ U := ⟨q, mem_ball_iff_norm.mpr
        (lt_of_le_of_lt (mem_closedBall_iff_norm.mp hq) (by linarith)), rfl⟩
      exact ((isLocallyConstant_orientationSign o o Φ hn0).apply_eq_of_isPreconnected
        hU_pre hzU ⟨p₀, hp₀_ball, rfl⟩).trans (hsign_out y₀ hy₀_not)
    · exact hsign_out z hz

/-- Locally linearizes a `C^n` (`1 ≤ n`) diffeomorphism `Φ` around an interior point `x₀` by
composing with an orientation-preserving `C^n` diffeomorphism `Ψ` compactly supported in any given
open neighborhood `W` of `Φ x₀`. -/
theorem exists_linearize_local (hn : 1 ≤ n) (Φ : M ≃ₘ^n⟮I, I⟯ M)
    {x₀ : M} (hx₀ : x₀ ∈ I.interior M) {W : Set M} (hW : IsOpen W) (hΦW : Φ x₀ ∈ W) :
    ∃ (Ψ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M) (δ : ℝ) (A : E ≃L[ℝ] E),
      IsCompact K ∧ K ⊆ W ∩ I.interior M ∧ 0 < δ ∧
      closedBall (extChartAt I x₀ x₀) δ ⊆ interior (extChartAt I x₀).target ∧
      (∀ z ∉ K, Ψ z = z) ∧
      (∀ p ∈ ball (extChartAt I x₀ x₀) δ,
        Ψ (Φ ((extChartAt I x₀).symm p)) =
          (extChartAt I (Φ x₀)).symm
            (extChartAt I (Φ x₀) (Φ x₀) + A (p - extChartAt I x₀ x₀)) ∧
        extChartAt I (Φ x₀) (Ψ (Φ ((extChartAt I x₀).symm p))) =
          extChartAt I (Φ x₀) (Φ x₀) + A (p - extChartAt I x₀ x₀)) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Ψ.IsOrientationPreserving o o := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  set e₁ := extChartAt I x₀; set e₂ := extChartAt I (Φ x₀)
  let p₀ := e₁ x₀; let q₀ := e₂ (Φ x₀)
  have hΦx₀ : Φ x₀ ∈ I.interior M :=
    ((Φ.isLocalDiffeomorph x₀).isInteriorPoint_iff hn0).1 hx₀
  have hp₀_t : e₁.target ∈ 𝓝 p₀ :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := (1 : ℕ∞ω)) one_ne_zero x₀ (mem_extChartAt_source x₀) hx₀
  have hq₀_t : e₂.target ∈ 𝓝 q₀ :=
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := (1 : ℕ∞ω)) one_ne_zero (Φ x₀) (mem_extChartAt_source (Φ x₀)) hΦx₀
  let F : E → E := e₂ ∘ Φ ∘ e₁.symm; let G : E → E := e₁ ∘ Φ.symm ∘ e₂.symm
  have hF_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n F p₀ :=
    (contMDiffAt_extChartAt (I := I) (x := Φ x₀)).comp_of_eq
      (Φ.contMDiffAt.comp p₀ ((contMDiffOn_extChartAt_symm x₀).contMDiffAt hp₀_t))
      (by simp [p₀, e₁.left_inv (mem_extChartAt_source x₀)])
  let W₂ : Set E := interior e₂.target ∩ e₂.symm ⁻¹' (Φ.symm ⁻¹' e₁.source)
  have hW₂_open : IsOpen W₂ :=
    ((continuousOn_extChartAt_symm (Φ x₀)).mono interior_subset).isOpen_inter_preimage
      isOpen_interior (Φ.symm.continuous.isOpen_preimage _ (isOpen_extChartAt_source x₀))
  have hq₀_W₂ : q₀ ∈ W₂ := ⟨mem_interior_iff_mem_nhds.mpr hq₀_t, by
    change Φ.symm (e₂.symm (e₂ (Φ x₀))) ∈ e₁.source
    rw [e₂.left_inv (mem_extChartAt_source (Φ x₀)), Φ.symm_apply_apply]
    exact mem_extChartAt_source x₀⟩
  have hG_m : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n G W₂ := fun q hq ↦
    ((contMDiffAt_extChartAt' (I := I) (x := x₀)
      (by rw [← extChartAt_source (I := I)]; exact hq.2)).comp q
      (Φ.symm.contMDiffAt.comp q ((contMDiffOn_extChartAt_symm (Φ x₀)).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hq.1)))).contMDiffWithinAt
  have hGF : G ∘ F =ᶠ[𝓝 p₀] id := by
    have hcont : ContinuousAt (Φ ∘ e₁.symm) p₀ :=
      Φ.continuous.continuousAt.comp ((continuousOn_extChartAt_symm x₀).continuousAt hp₀_t)
    filter_upwards [hp₀_t, hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (Φ x₀)).mem_nhds <| by
        change Φ (e₁.symm p₀) ∈ e₂.source
        rw [e₁.left_inv (mem_extChartAt_source x₀)]
        exact mem_extChartAt_source (Φ x₀))] with p hp₁ hp₃
    change Φ (e₁.symm p) ∈ e₂.source at hp₃
    dsimp only [Function.comp_apply, G, F, id_eq]
    rw [e₂.left_inv hp₃, Φ.symm_apply_apply, e₁.right_inv hp₁]
  have hFG : F ∘ G =ᶠ[𝓝 q₀] id := by
    have hcont : ContinuousAt (Φ.symm ∘ e₂.symm) q₀ :=
      Φ.symm.continuous.continuousAt.comp
        ((continuousOn_extChartAt_symm (Φ x₀)).continuousAt hq₀_t)
    filter_upwards [hq₀_t, hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) x₀).mem_nhds <| by
        change Φ.symm (e₂.symm q₀) ∈ e₁.source
        rw [e₂.left_inv (mem_extChartAt_source (Φ x₀)), Φ.symm_apply_apply]
        exact mem_extChartAt_source x₀)] with q hq₁ hq₂
    change Φ.symm (e₂.symm q) ∈ e₁.source at hq₂
    dsimp only [Function.comp_apply, F, G, id_eq]
    rw [e₁.left_inv hq₂, Φ.apply_symm_apply, e₂.right_inv hq₁]
  let AF := fderiv ℝ F p₀; let AG := fderiv ℝ G q₀
  have hFp₀ : F p₀ = q₀ := by simp [F, p₀, q₀, e₁.left_inv (mem_extChartAt_source x₀)]
  have hGq₀ : G q₀ = p₀ := by
    simp [G, p₀, q₀, e₂.left_inv (mem_extChartAt_source (Φ x₀))]
  have hFd : DifferentiableAt ℝ F p₀ := hF_m.contDiffAt.differentiableAt hn0
  have hGd : DifferentiableAt ℝ G q₀ :=
    (hG_m.contMDiffAt (hW₂_open.mem_nhds hq₀_W₂)).contDiffAt.differentiableAt hn0
  have hAGF : AG.comp AF = ContinuousLinearMap.id ℝ E := by
    have h1 := ((by rw [hFp₀]; exact hGd.hasFDerivAt : HasFDerivAt G AG (F p₀)).comp p₀
      hFd.hasFDerivAt |>.congr_of_eventuallyEq hGF.symm).fderiv
    rw [fderiv_id] at h1; exact h1.symm
  have hAFG : AF.comp AG = ContinuousLinearMap.id ℝ E := by
    have h1 := ((by rw [hGq₀]; exact hFd.hasFDerivAt : HasFDerivAt F AF (G q₀)).comp q₀
      hGd.hasFDerivAt |>.congr_of_eventuallyEq hFG.symm).fderiv
    rw [fderiv_id] at h1; exact h1.symm
  let A : E ≃L[ℝ] E :=
    { toFun := AF, invFun := AG
      left_inv := fun v ↦ congrArg (fun f : E →L[ℝ] E ↦ f v) hAGF
      right_inv := fun v ↦ congrArg (fun f : E →L[ℝ] E ↦ f v) hAFG
      map_add' := AF.map_add, map_smul' := AF.map_smul
      continuous_toFun := AF.continuous, continuous_invFun := AG.continuous }
  let u : E → E := fun q ↦ (q₀ + AF (G q - p₀)) - q
  have hu_diff : ∀ q ∈ W₂, ContDiffAt ℝ n u q := fun q hq ↦
    (contDiffAt_const.add (AF.contDiff.contDiffAt.comp q
      (((hG_m.contMDiffAt (hW₂_open.mem_nhds hq)).contDiffAt).sub contDiffAt_const))).sub
      contDiffAt_id
  have hu_deriv : fderiv ℝ u q₀ = 0 := by
    have h := ((AF.hasFDerivAt.comp q₀ (hGd.hasFDerivAt.sub_const p₀)).const_add q₀).sub
      (hasFDerivAt_id q₀)
    rw [show u = (fun x ↦ q₀ + (⇑AF ∘ fun x ↦ G x - p₀) x) - id from rfl, h.fderiv,
      hAFG, sub_self]
  let ρ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    (ρ.contDiff (n := 1)) one_ne_zero
  let ε : ℝ := 1 / (4 * ((Lρ : ℝ) + 1)); have hε : 0 < ε := by positivity
  have hpreWI : e₂.symm ⁻¹' (W ∩ I.interior M) ∈ 𝓝 q₀ :=
    ((continuousOn_extChartAt_symm (Φ x₀)).continuousAt hq₀_t).preimage_mem_nhds <| by
      rw [e₂.left_inv (mem_extChartAt_source (Φ x₀))]
      exact (hW.inter (I.isOpen_interior hn0)).mem_nhds ⟨hΦW, hΦx₀⟩
  have hderiv_nhd : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ u q‖ ≤ ε := by
    have hc : Filter.Tendsto (fderiv ℝ u) (𝓝 q₀) (𝓝 0) :=
      hu_deriv ▸ (hu_diff q₀ hq₀_W₂).continuousAt_fderiv hn0
    filter_upwards [hc.eventually (Metric.closedBall_mem_nhds 0 hε)] with q hq
    simpa [dist_zero_right] using hq
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp <|
    Filter.inter_mem (hW₂_open.mem_nhds hq₀_W₂)
      (Filter.inter_mem (interior_mem_nhds.mpr hq₀_t) (Filter.inter_mem hpreWI hderiv_nhd))
  let r : ℝ := R₀ / 2; have hr : 0 < r := half_pos hR₀
  have hball_r : closedBall q₀ r ⊆ ball q₀ R₀ :=
    closedBall_subset_ball (by dsimp [r]; linarith)
  let v : E → E := fun z ↦ ρ z • (r⁻¹ • u (q₀ + r • z))
  have hv_in (z : E) (hz : ‖z‖ < 3 / 2) : q₀ + r • z ∈ ball q₀ R₀ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    dsimp [r]; nlinarith
  have hv_diff : ContDiff ℝ n v := by
    rw [contDiff_iff_contDiffAt]; intro z
    rcases lt_or_ge ‖z‖ (3 / 2) with hz | hz
    · exact (ρ.contDiff (n := n)).contDiffAt.smul (contDiffAt_const.smul
        ((hu_diff _ (hR₀_sub (hv_in z hz)).1).comp z
          (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
        (show z ∉ closedBall (0 : E) 1 by rw [mem_closedBall_zero_iff]; linarith)] with w hw
      dsimp [v]
      have hdist : ρ.rOut ≤ dist w 0 := by
        rw [dist_zero_right]
        exact (by simpa [mem_closedBall, dist_eq_norm] using hw : (1 : ℝ) < ‖w‖).le
      rw [ρ.zero_of_le_dist hdist, zero_smul]
  have hv_bound : ∀ z : E, ‖fderiv ℝ v z‖ ≤ 1 / 2 := fun z ↦ by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · have hqz : q₀ + r • z ∈ ball q₀ R₀ := hv_in z (by linarith)
      have hu_mvt : ‖u (q₀ + r • z)‖ ≤ ε * r := by
        have hle := (convex_ball q₀ R₀).norm_image_sub_le_of_norm_fderiv_le
          (fun q hq ↦ (hu_diff q (hR₀_sub hq).1).differentiableAt hn0)
          (fun q hq ↦ (hR₀_sub hq).2.2.2) (mem_ball_self hR₀) hqz
        rw [show u q₀ = 0 by simp [u, hGq₀], sub_zero, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hz hr.le).trans_eq (mul_one r)) hε.le)
      have hu_at : HasFDerivAt (fun w ↦ r⁻¹ • u (q₀ + r • w))
          (fderiv ℝ u (q₀ + r • z)) z := by
        have h1 := ((hu_diff _ (hR₀_sub hqz).1).differentiableAt hn0).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_smul r |>.const_add q₀)
        convert h1.const_smul r⁻¹ using 1
        · rfl
        · ext w
          change fderiv ℝ u (q₀ + r • z) w = r⁻¹ • fderiv ℝ u (q₀ + r • z) (r • w)
          rw [map_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      have hsr : ‖(fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖ ≤
          ‖fderiv ℝ ρ z‖ * ‖r⁻¹ • u (q₀ + r • z)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right ((fderiv ℝ (⇑ρ) z).le_opNorm w)
            (norm_nonneg _)).trans_eq (by ring)
      change ‖fderiv ℝ (⇑ρ • fun w ↦ r⁻¹ • u (q₀ + r • w)) z‖ ≤ 1 / 2
      rw [(((ρ.contDiff (n := 1)).differentiable one_ne_zero z).hasFDerivAt.smul hu_at).fderiv]
      calc ‖ρ z • fderiv ℝ u (q₀ + r • z) +
              (fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖
          ≤ ‖ρ z • fderiv ℝ u (q₀ + r • z)‖ +
            ‖(fderiv ℝ ρ z).smulRight (r⁻¹ • u (q₀ + r • z))‖ := norm_add_le _ _
        _ ≤ |ρ z| * ‖fderiv ℝ u (q₀ + r • z)‖ +
              ‖fderiv ℝ ρ z‖ * ‖r⁻¹ • u (q₀ + r • z)‖ := by
            refine add_le_add ?_ hsr; simp [norm_smul]
        _ ≤ 1 * ε + (Lρ : ℝ) * ε := add_le_add
            (mul_le_mul (by rw [abs_of_nonneg ρ.nonneg]; exact ρ.le_one)
              (hR₀_sub hqz).2.2.2 (norm_nonneg _) zero_le_one)
            (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hLρ)
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
                    div_le_iff₀ hr]; exact hu_mvt) (norm_nonneg _) (by positivity))
        _ = 1 / 4 := by dsimp [ε]; field_simp; ring
        _ ≤ 1 / 2 := by norm_num
    · have hev : v =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds
          (show z ∉ closedBall (0 : E) 1 by rw [mem_closedBall_zero_iff]; linarith))
        fun w hw ↦ by
          dsimp [v]
          have hdist : ρ.rOut ≤ dist w 0 := by
            rw [dist_zero_right]
            exact (by simpa [mem_closedBall, dist_eq_norm] using hw : (1 : ℝ) < ‖w‖).le
          rw [ρ.zero_of_le_dist hdist, zero_smul]
      rw [hev.fderiv_eq]; simp
  obtain ⟨φ₀, hφ₀⟩ := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith hv_diff
    (by exact_mod_cast hn)
    (lipschitzWith_of_nnNorm_fderiv_le (hv_diff.differentiable (by exact_mod_cast hn0))
      fun z ↦ by rw [← NNReal.coe_le_coe]; simpa using hv_bound z)
    (by norm_num : (1 / 2 : ℝ≥0) < 1)
  let φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun q ↦ q₀ + r • φ₀ (r⁻¹ • (q - q₀))
      invFun := fun q ↦ q₀ + r • φ₀.symm (r⁻¹ • (q - q₀))
      left_inv := fun q ↦ by simp [smul_smul, hr.ne']
      right_inv := fun q ↦ by simp [smul_smul, hr.ne']
      contMDiff_toFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp φ₀.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const))))
      contMDiff_invFun := contMDiff_iff_contDiff.mpr <| contDiff_const.add (contDiff_const.smul
        ((contMDiff_iff_contDiff.mp φ₀.symm.contMDiff).comp
          (contDiff_const.smul (contDiff_id.sub contDiff_const)))) }
  have hφ_out : ∀ q ∉ closedBall q₀ r, φ q = q := fun q hq ↦ by
    have hnorm : 1 ≤ dist (r⁻¹ • (q - q₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ← div_eq_inv_mul, le_div_iff₀ hr, one_mul]
      exact (not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hq)).le
    change q₀ + r • φ₀ (r⁻¹ • (q - q₀)) = q
    rw [hφ₀]; dsimp [v]
    rw [ρ.zero_of_le_dist hnorm, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, add_sub_cancel]
  have hKt₂ : closedBall q₀ r ⊆ interior e₂.target :=
    fun q hq ↦ (hR₀_sub (hball_r hq)).2.1
  let Ψ := φ.chartExtend (Φ x₀) (isCompact_closedBall q₀ r) hKt₂ hφ_out
  have hcont_src : (Φ ∘ e₁.symm) ⁻¹' e₂.source ∈ 𝓝 p₀ :=
    (Φ.continuous.continuousAt.comp
      ((continuousOn_extChartAt_symm x₀).continuousAt hp₀_t)).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := I) (Φ x₀)).mem_nhds <| by
          change Φ (e₁.symm p₀) ∈ e₂.source
          rw [e₁.left_inv (mem_extChartAt_source x₀)]; exact mem_extChartAt_source (Φ x₀))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp <|
    Filter.inter_mem (interior_mem_nhds.mpr hp₀_t)
      (Filter.inter_mem
        (hF_m.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F p₀) (half_pos hr)))
        (Filter.inter_mem hGF hcont_src))
  refine ⟨Ψ, e₂.symm '' closedBall q₀ r, δ / 2, A,
    (isCompact_closedBall q₀ r).image_of_continuousOn
      ((continuousOn_extChartAt_symm (Φ x₀)).mono (hKt₂.trans interior_subset)),
    fun z ⟨q, hq, hqz⟩ ↦ hqz ▸ (hR₀_sub (hball_r hq)).2.2.1, half_pos hδ,
    (closedBall_subset_ball (by linarith)).trans (fun p hp ↦ (hδ_sub hp).1),
    fun z hz ↦ Diffeomorph.chartExtend_eq_self hz, fun p hp ↦ ?_,
    fun o ↦
      isOrientationPreserving_chartExtend_of_eqOn_compl_ball hn (Φ x₀) hr hKt₂ hφ_out o⟩
  have hpδ : p ∈ ball p₀ δ := ball_subset_ball (by linarith) hp
  have hFp_ball : F p ∈ ball q₀ (r / 2) := by simpa [hFp₀] using (hδ_sub hpδ).2.1
  have hmem : r⁻¹ • (F p - q₀) ∈ closedBall (0 : E) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_le_iff₀ hr]; linarith [mem_ball_iff_norm.mp hFp_ball]
  have hφF : φ (F p) = q₀ + A (p - p₀) := by
    have hφ₀F : φ₀ (r⁻¹ • (F p - q₀)) = r⁻¹ • (F p - q₀) + r⁻¹ • u (F p) := by
      rw [hφ₀]; dsimp [v]
      rw [ρ.one_of_mem_closedBall hmem, one_smul, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, add_sub_cancel]
    change q₀ + r • φ₀ (r⁻¹ • (F p - q₀)) = q₀ + AF (p - p₀)
    rw [hφ₀F, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul]
    have hGFp : G (F p) = p := (hδ_sub hpδ).2.2.1
    simp only [u, hGFp]; abel
  have hFp_c : F p ∈ closedBall q₀ r :=
    ball_subset_closedBall (ball_subset_ball (by linarith) hFp_ball)
  have hΨ_eq := Diffeomorph.chartExtend_extChartAt_symm (φ := φ) (x := Φ x₀)
    (hK := isCompact_closedBall q₀ r) (hKt := hKt₂) (hφ := hφ_out)
    (hKt₂.trans interior_subset hFp_c)
  have hφFp_c : φ (F p) ∈ closedBall q₀ r := by
    by_contra hnot; exact hnot ((φ.injective (hφ_out (φ (F p)) hnot)).symm ▸ hFp_c)
  have hΨ_symm : Ψ (Φ (e₁.symm p)) = e₂.symm (q₀ + A (p - p₀)) := by
    have : Ψ (e₂.symm (F p)) = e₂.symm (φ (F p)) := hΨ_eq
    rw [← hφF, ← this]; congr 1; exact (e₂.left_inv (hδ_sub hpδ).2.2.2).symm
  exact ⟨hΨ_symm,
    by rw [hΨ_symm, e₂.right_inv (hKt₂.trans interior_subset (hφF ▸ hφFp_c))]⟩

/-- Modifies a `C^n` (`1 ≤ n`) diffeomorphism `Φ` locally inside pairwise disjoint open
neighborhoods `W i` of `Φ (x i)` so that around each interior point `x i` it reads in charts as
an exact affine map whose linear part has prescribed determinant magnitude `c i > 0`, while fixing
`x i`'s image and remaining unchanged where `Φ z ∉ ⋃ i, K i`. -/
theorem exists_isOrientationPreserving_affine_near_fin [Nontrivial E] (hn : 1 ≤ n)
    (Φ : M ≃ₘ^n⟮I, I⟯ M) {k : ℕ} {x : Fin k → M} (hxI : ∀ i, x i ∈ I.interior M)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {W : Fin k → Set M}
    (hWo : ∀ i, IsOpen (W i)) (hWΦ : ∀ i, Φ (x i) ∈ W i)
    (hWdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) :
    ∃ (Φ' : M ≃ₘ^n⟮I, I⟯ M) (K : Fin k → Set M)
        (L : Fin k → (E ≃L[ℝ] E)) (δ : ℝ),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ W i ∩ I.interior M) ∧ 0 < δ ∧
      (∀ i, closedBall (extChartAt I (x i) (x i)) δ ⊆ interior (extChartAt I (x i)).target) ∧
      (∀ i, |(L i).toLinearMap.det| = c i) ∧
      (∀ z, Φ z ∉ (⋃ i, K i) → Φ' z = Φ z) ∧ (∀ i, Φ' (x i) = Φ (x i)) ∧
      (∀ i, ∀ p ∈ ball (extChartAt I (x i) (x i)) δ,
        extChartAt I (Φ (x i)) (Φ' ((extChartAt I (x i)).symm p)) =
          extChartAt I (Φ (x i)) (Φ (x i)) + L i (p - extChartAt I (x i) (x i))) ∧
      ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
        Φ.IsOrientationPreserving o o → Φ'.IsOrientationPreserving o o := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr (zero_lt_one.trans_le hn).ne'
  let d : ℕ := Module.finrank ℝ E
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hsingle (i : Fin k) :
      ∃ (Ψ : M ≃ₘ^n⟮I, I⟯ M) (K : Set M) (L : E ≃L[ℝ] E) (δ : ℝ),
        IsCompact K ∧ K ⊆ W i ∩ I.interior M ∧ 0 < δ ∧
        closedBall (extChartAt I (x i) (x i)) δ ⊆ interior (extChartAt I (x i)).target ∧
        |L.toLinearMap.det| = c i ∧ (∀ z ∉ K, Ψ z = z) ∧ Ψ (Φ (x i)) = Φ (x i) ∧
        (∀ p ∈ ball (extChartAt I (x i) (x i)) δ,
          Φ ((extChartAt I (x i)).symm p) ∈ W i ∧
          extChartAt I (Φ (x i)) (Ψ (Φ ((extChartAt I (x i)).symm p))) =
            extChartAt I (Φ (x i)) (Φ (x i)) + L (p - extChartAt I (x i) (x i))) ∧
        ∀ {κ : Type} [Fintype κ] (o : TauCeti.Manifold.Orientation I M κ),
          Ψ.IsOrientationPreserving o o := by
    set e₁ := extChartAt I (x i); set e₂ := extChartAt I (Φ (x i))
    let p₀ := e₁ (x i); let q₀ := e₂ (Φ (x i))
    obtain ⟨Ψ₁, K₁, δ₁, A₁, hK₁c, hK₁W, hδ₁, hδ₁t,
        hΨ₁_out, hΨ₁_in, ho₁⟩ :=
      exists_linearize_local hn Φ (hxI i) (hWo i) (hWΦ i)
    have hdet_ne : A₁.toLinearMap.det ≠ 0 := right_ne_zero_of_mul_eq_one <| by
      rw [← LinearMap.det_comp,
        show A₁.symm.toLinearMap.comp A₁.toLinearMap = LinearMap.id from by ext v; simp,
        LinearMap.det_id]
    have hΦx_I : Φ (x i) ∈ I.interior M :=
      ((Φ.isLocalDiffeomorph (x i)).isInteriorPoint_iff hn0).1 (hxI i)
    have hp₀_t : e₁.target ∈ 𝓝 p₀ :=
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := (1 : ℕ∞ω)) one_ne_zero (x i) (mem_extChartAt_source (x i)) (hxI i)
    have hq₀_t : e₂.target ∈ 𝓝 q₀ :=
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := (1 : ℕ∞ω)) one_ne_zero (Φ (x i)) (mem_extChartAt_source (Φ (x i))) hΦx_I
    have hp_inv : e₁.symm p₀ = x i := e₁.left_inv (mem_extChartAt_source (x i))
    have hq_inv : e₂.symm q₀ = Φ (x i) := e₂.left_inv (mem_extChartAt_source (Φ (x i)))
    have hpreWI : e₂.symm ⁻¹' (W i ∩ I.interior M) ∈ 𝓝 q₀ :=
      ((continuousOn_extChartAt_symm (Φ (x i))).continuousAt hq₀_t).preimage_mem_nhds <| by
        rw [hq_inv]; exact ((hWo i).inter (I.isOpen_interior hn0)).mem_nhds ⟨hWΦ i, hΦx_I⟩
    obtain ⟨R₂, hR₂, hR₂_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (Filter.inter_mem (interior_mem_nhds.mpr hq₀_t) hpreWI)
    let α : ℝ := (c i / |A₁.toLinearMap.det|) ^ ((d : ℝ)⁻¹)
    have hα : 0 < α := Real.rpow_pos_of_pos (div_pos (hc i) (abs_pos.mpr hdet_ne)) _
    obtain ⟨r₂, φ₂, hr₂, hφ₂_in, hφ₂_out, -⟩ :=
      exists_localScale_normedSpace q₀ hR₂ hα hn
    have hKt₂ : closedBall q₀ R₂ ⊆ interior e₂.target := fun q hq ↦ (hR₂_sub hq).1
    have hφ₂_c : ∀ q ∉ closedBall q₀ R₂, φ₂ q = q :=
      fun q hq ↦ hφ₂_out q fun hb ↦ hq (ball_subset_closedBall hb)
    let Ψ₂ := φ₂.chartExtend (Φ (x i)) (isCompact_closedBall q₀ R₂) hKt₂ hφ₂_c
    let L : E ≃L[ℝ] E :=
      { toFun := fun v ↦ α • A₁ v, invFun := fun v ↦ α⁻¹ • A₁.symm v
        left_inv := fun v ↦ by simp [smul_smul, hα.ne']
        right_inv := fun v ↦ by simp [smul_smul, hα.ne']
        map_add' := fun u v ↦ by simp [smul_add]
        map_smul' := fun r v ↦ by simp [smul_comm α r]
        continuous_toFun := continuous_const.smul A₁.continuous
        continuous_invFun := continuous_const.smul A₁.symm.continuous }
    have hL_det : |L.toLinearMap.det| = c i := by
      rw [show L.toLinearMap = α • A₁.toLinearMap from rfl, LinearMap.det_smul, abs_mul,
        abs_of_pos (pow_pos hα _), show α ^ Module.finrank ℝ E = c i / |A₁.toLinearMap.det| by
          dsimp [α]; rw [← Real.rpow_natCast,
            ← Real.rpow_mul (div_nonneg (hc i).le (abs_nonneg _)), inv_mul_cancel₀ hd_ne,
            Real.rpow_one], div_mul_cancel₀ _ (abs_ne_zero.mpr hdet_ne)]
    have hpreW₁ : e₁.symm ⁻¹' (Φ ⁻¹' W i) ∈ 𝓝 p₀ :=
      (Φ.continuous.continuousAt.comp
        ((continuousOn_extChartAt_symm (x i)).continuousAt hp₀_t)).preimage_mem_nhds <| by
          change W i ∈ 𝓝 (Φ (e₁.symm p₀)); rw [hp_inv]; exact (hWo i).mem_nhds (hWΦ i)
    obtain ⟨rW, hrW, hrW_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpreW₁
    let M₁ : ℝ := ‖A₁.toContinuousLinearMap‖ + 1; have hM₁ : 0 < M₁ := by positivity
    let δ : ℝ := min (min δ₁ rW) (min r₂ R₂ / M₁)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hrW) (div_pos (lt_min hr₂ hR₂) hM₁)
    have hΨ₁_fix : Ψ₁ (Φ (x i)) = Φ (x i) := by
      have h0 := (hΨ₁_in p₀ (mem_ball_self hδ₁)).1
      rw [show (extChartAt I (x i)).symm p₀ = x i from hp_inv,
        show extChartAt I (Φ (x i)) (Φ (x i)) = q₀ from rfl, sub_self, map_zero, add_zero,
        show (extChartAt I (Φ (x i))).symm q₀ = Φ (x i) from hq_inv] at h0
      exact h0
    have hΨ₂_fix : Ψ₂ (Φ (x i)) = Φ (x i) := by
      have hq := Diffeomorph.chartExtend_extChartAt_symm (φ := φ₂) (x := Φ (x i))
        (hK := isCompact_closedBall q₀ R₂) (hKt := hKt₂) (hφ := hφ₂_c)
        (mem_extChartAt_target (Φ (x i)))
      have hl : e₂.symm (e₂ (Φ (x i))) = Φ (x i) := hq_inv
      rw [hl, show extChartAt I (Φ (x i)) (Φ (x i)) = q₀ from rfl,
        hφ₂_in q₀ (mem_ball_self hr₂), sub_self, smul_zero, add_zero] at hq
      exact hq.trans hq_inv
    refine ⟨Ψ₁.trans Ψ₂, K₁ ∪ e₂.symm '' closedBall q₀ R₂, L, δ,
      hK₁c.union ((isCompact_closedBall q₀ R₂).image_of_continuousOn
        ((continuousOn_extChartAt_symm (Φ (x i))).mono (hKt₂.trans interior_subset))),
      union_subset hK₁W (fun z ⟨q, hq, hqz⟩ ↦ hqz ▸ (hR₂_sub hq).2), hδ,
      (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))).trans hδ₁t,
      hL_det, fun z hz ↦ by
        simp only [mem_union, not_or] at hz; change Ψ₂ (Ψ₁ z) = z
        rw [hΨ₁_out z hz.1, Diffeomorph.chartExtend_eq_self hz.2],
      by change Ψ₂ (Ψ₁ (Φ (x i))) = Φ (x i); rw [hΨ₁_fix, hΨ₂_fix], fun p hp ↦ ?_,
      fun o ↦ (ho₁ o).trans
        (isOrientationPreserving_chartExtend_of_eqOn_compl_ball
          hn (Φ (x i)) hR₂ hKt₂ hφ₂_c o)⟩
    refine ⟨hrW_sub (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp), ?_⟩
    have hAp_ball : q₀ + A₁ (p - p₀) ∈ ball q₀ (min r₂ R₂) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      have hpM : ‖p - p₀‖ < min r₂ R₂ / M₁ :=
        (mem_ball_iff_norm.mp hp).trans_le (min_le_right _ _)
      exact ((A₁.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt
        ((mul_lt_mul_of_pos_left hpM hM₁).trans_eq (mul_div_cancel₀ _ hM₁.ne'))
    have hAp_R₂ : q₀ + A₁ (p - p₀) ∈ closedBall q₀ R₂ :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hAp_ball)
    have hΨ₂_eq := Diffeomorph.chartExtend_extChartAt_symm (φ := φ₂) (x := Φ (x i))
      (hK := isCompact_closedBall q₀ R₂) (hKt := hKt₂) (hφ := hφ₂_c)
      (hKt₂.trans interior_subset hAp_R₂)
    have hφ₂_c_mem : φ₂ (q₀ + A₁ (p - p₀)) ∈ closedBall q₀ R₂ := by
      by_contra hnot; exact hnot ((φ₂.injective (hφ₂_c _ hnot)).symm ▸ hAp_R₂)
    change e₂ (Ψ₂ (Ψ₁ (Φ (e₁.symm p)))) = q₀ + α • A₁ (p - p₀)
    rw [(hΨ₁_in p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp)).1]
    have hΨ₂_symm : Ψ₂ (e₂.symm (q₀ + A₁ (p - p₀))) =
        e₂.symm (φ₂ (q₀ + A₁ (p - p₀))) := hΨ₂_eq
    rw [hΨ₂_symm, e₂.right_inv (hKt₂.trans interior_subset hφ₂_c_mem),
      hφ₂_in _ (ball_subset_ball (min_le_left _ _) hAp_ball), add_sub_cancel_left]
  choose Ψ K L δi hKc hKW hδi hδit hL_det hΨ_out hΨ_fix hΨ_in hoΨ using hsingle
  let foldList (l : List (Fin k)) : M ≃ₘ^n⟮I, I⟯ M :=
    l.foldr (fun i acc ↦ acc.trans (Ψ i)) (Diffeomorph.refl I M n)
  have hfold_pres (l : List (Fin k)) {κ : Type} [Fintype κ]
      (o : TauCeti.Manifold.Orientation I M κ) : (foldList l).IsOrientationPreserving o o := by
    induction l with | nil => exact IsOrientationPreserving.refl o | cons i is ih =>
      exact ih.trans (hoΨ i o)
  have hfold_out (l : List (Fin k)) (z : M) (hz : ∀ i ∈ l, z ∉ K i) : foldList l z = z := by
    induction l with | nil => rfl | cons i is ih =>
      change Ψ i (foldList is z) = z
      rw [ih fun j hj ↦ hz j (List.mem_cons_of_mem i hj), hΨ_out i z (hz i List.mem_cons_self)]
  have hfold_in (l : List (Fin k)) (hl : l.Nodup) {i : Fin k} (hi : i ∈ l) {z : M}
      (hz : z ∈ W i) : foldList l z = Ψ i z := by
    induction l with
    | nil => simp at hi
    | cons j js ih =>
      rw [List.nodup_cons] at hl
      rcases List.mem_cons.mp hi with rfl | hi_js
      · change Ψ i (foldList js z) = Ψ i z
        rw [hfold_out js z fun m hm hmK ↦ (disjoint_left.mp
          (hWdisj (show i ≠ m from fun h ↦ hl.1 (h ▸ hm))) hz) (hKW m hmK).1]
      · have hΨiW : Ψ i z ∈ W i := by
          by_cases hzK : z ∈ K i
          · exact (hKW i (by_contra fun hnot ↦
              hnot (((Ψ i).injective (hΨ_out i (Ψ i z) hnot)).symm ▸ hzK))).1
          · rwa [hΨ_out i z hzK]
        change Ψ j (foldList js z) = Ψ i z
        rw [ih hl.2 hi_js, hΨ_out j (Ψ i z) fun hK ↦
          disjoint_left.mp (hWdisj (show j ≠ i from fun h ↦ hl.1 (h ▸ hi_js)))
            (hKW j hK).1 hΨiW]
  let F_all := foldList (List.finRange k); let Φ' := Φ.trans F_all
  have hΦ'_out (z : M) (hz : Φ z ∉ ⋃ i, K i) : Φ' z = Φ z :=
    hfold_out _ (Φ z) fun i _ hKi ↦ hz (mem_iUnion.mpr ⟨i, hKi⟩)
  by_cases hk : k = 0
  · refine ⟨Φ', K, L, 1, hKc, hKW, zero_lt_one, fun i ↦ Fin.elim0 (hk ▸ i),
      hL_det, hΦ'_out, fun i ↦ Fin.elim0 (hk ▸ i), fun i ↦ Fin.elim0 (hk ▸ i),
      fun o ho ↦ ho.trans (hfold_pres _ o)⟩
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, by simp⟩
    let δ : ℝ := Finset.univ.inf' hne δi
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun j _ ↦ hδi j
    have hδ_le (i : Fin k) : δ ≤ δi i := Finset.inf'_le _ (Finset.mem_univ i)
    have hΦ'_in (i : Fin k) (p : E) (hp : p ∈ ball (extChartAt I (x i) (x i)) δ) :
        extChartAt I (Φ (x i)) (Φ' ((extChartAt I (x i)).symm p)) =
          extChartAt I (Φ (x i)) (Φ (x i)) + L i (p - extChartAt I (x i) (x i)) := by
      have hpi := hΨ_in i p (ball_subset_ball (hδ_le i) hp)
      change extChartAt I (Φ (x i)) (F_all (Φ ((extChartAt I (x i)).symm p))) = _
      rw [hfold_in (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i) hpi.1]
      exact hpi.2
    refine ⟨Φ', K, L, δ, hKc, hKW, hδ,
      fun i ↦ (closedBall_subset_closedBall (hδ_le i)).trans (hδit i), hL_det, hΦ'_out,
      fun i ↦ ?_, hΦ'_in, fun o ho ↦ ho.trans (hfold_pres _ o)⟩
    change F_all (Φ (x i)) = Φ (x i)
    rw [hfold_in (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i) (hWΦ i)]
    exact hΨ_fix i

end LocalLinearization

end Diffeomorph

namespace TauCeti

section DisjointNeighborhoods

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- In a Hausdorff space, any injective finite family of points admits pairwise disjoint open
neighborhoods. -/
theorem exists_pairwise_disjoint_open_nhds [T2Space M] {k : ℕ} (y : Fin k → M)
    (hy : Function.Injective y) :
    ∃ W : Fin k → Set M, (∀ i, IsOpen (W i)) ∧ (∀ i, y i ∈ W i) ∧
      Pairwise fun i j ↦ Disjoint (W i) (W j) := by
  classical
  have hsep (i j : Fin k) (hij : i ≠ j) :
      ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ y i ∈ U ∧ y j ∈ V ∧ Disjoint U V :=
    t2_separation (hy.ne hij)
  choose U V hUo hVo hyU hyV hUV using hsep
  refine ⟨fun i ↦ ⋂ j : Fin k,
      if hij : i = j then univ else U i j hij ∩ V j i (Ne.symm hij),
    fun i ↦ isOpen_iInter_of_finite fun j ↦ by
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceDIte]; exact (hUo i j h).inter (hVo j i (Ne.symm h)),
    fun i ↦ mem_iInter.mpr fun j ↦ by
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceDIte]; exact ⟨hyU i j h, hyV j i (Ne.symm h)⟩,
    fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  have hzi' := mem_iInter.mp hzi j; simp only [hij, ↓reduceDIte, mem_inter_iff] at hzi'
  have hzj' := mem_iInter.mp hzj i; simp only [hij.symm, ↓reduceDIte, mem_inter_iff] at hzj'
  exact disjoint_left.mp (hUV i j hij) hzi'.1 hzj'.2

/-- Inside any open neighborhood `U ⊆ M` of an interior point `x₀ ∈ I.interior M`, there exist
`k` pairwise disjoint Euclidean closed balls in the chart target at `x₀` whose chart images lie
inside `U ∩ I.interior M`. -/
theorem exists_pairwise_disjoint_chartBalls_in_interior [Nontrivial E]
    [IsManifold I 1 M] {U : Set M} (hU : IsOpen U) {x₀ : M} (hx₀U : x₀ ∈ U)
    (hx₀I : x₀ ∈ I.interior M) (k : ℕ) :
    ∃ (c : Fin k → E) (r : ℝ), 0 < r ∧
      (∀ i, closedBall (c i) r ⊆ interior (extChartAt I x₀).target) ∧
      (∀ i, (extChartAt I x₀).symm '' closedBall (c i) r ⊆ U ∩ I.interior M) ∧
      Pairwise fun i j ↦ Disjoint (closedBall (c i) r) (closedBall (c j) r) := by
  by_cases hk : k = 0
  · exact ⟨fun i ↦ Fin.elim0 (hk ▸ i), 1, zero_lt_one, fun i ↦ Fin.elim0 (hk ▸ i),
      fun i ↦ Fin.elim0 (hk ▸ i), fun i ↦ Fin.elim0 (hk ▸ i)⟩
  · set e := extChartAt I x₀; let p₀ := e x₀
    have hp₀_t : e.target ∈ 𝓝 p₀ :=
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := (1 : ℕ∞ω)) one_ne_zero x₀ (mem_extChartAt_source x₀) hx₀I
    have hpreUI : e.symm ⁻¹' (U ∩ I.interior M) ∈ 𝓝 p₀ :=
      ((continuousOn_extChartAt_symm x₀).continuousAt hp₀_t).preimage_mem_nhds <| by
        rw [show e.symm p₀ = x₀ from e.left_inv (mem_extChartAt_source x₀)]
        exact (hU.inter (I.isOpen_interior (n := (1 : ℕ∞ω)) one_ne_zero)).mem_nhds
          ⟨hx₀U, hx₀I⟩
    obtain ⟨R, hR, hR_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (Filter.inter_mem (interior_mem_nhds.mpr hp₀_t) hpreUI)
    obtain ⟨v, hv⟩ := exists_ne (0 : E); let u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let step : ℝ := R / (2 * k); let r : ℝ := R / (6 * k)
    have hstep : 0 < step := by positivity
    have hr : 0 < r := by positivity
    let c : Fin k → E := fun i ↦ p₀ + (((i : ℝ) + 1) * step) • u
    have hball_sub (i : Fin k) : closedBall (c i) r ⊆ ball p₀ R := fun q hq ↦ by
      have hcp : ‖c i - p₀‖ = ((i : ℝ) + 1) * step := by
        simp [c, norm_smul, hu_norm,
          Real.norm_of_nonneg (by positivity : 0 ≤ ((i : ℝ) + 1) * step)]
      have hi1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hci_le : ((i : ℝ) + 1) * step ≤ R / 2 :=
        (mul_le_mul_of_nonneg_right hi1 hstep.le).trans_eq
          (by dsimp [step]; field_simp [hk_pos.ne'])
      have hr_le : r ≤ R / 6 := div_le_div_of_nonneg_left hR.le (by positivity)
        (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast Nat.pos_of_ne_zero hk])
      rw [mem_ball_iff_norm]
      calc ‖q - p₀‖ = ‖(q - c i) + (c i - p₀)‖ := by abel_nf
        _ ≤ ‖q - c i‖ + ‖c i - p₀‖ := norm_add_le _ _
        _ ≤ r + ((i : ℝ) + 1) * step := add_le_add (mem_closedBall_iff_norm.mp hq) hcp.le
        _ < R := by linarith
    refine ⟨c, r, hr, fun i ↦ (hball_sub i).trans (hR_sub.trans inter_subset_left),
      fun i ↦ image_subset_iff.mpr ((hball_sub i).trans (hR_sub.trans inter_subset_right)),
      fun i j hij ↦ disjoint_left.mpr fun q hqi hqj ↦ ?_⟩
    have hdist_ij : 3 * r ≤ dist (c i) (c j) := by
      have hsub : c i - c j = (((i : ℝ) - (j : ℝ)) * step) • u := by
        dsimp [c]; rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_mul, add_sub_add_right_eq_sub]
      rw [dist_eq_norm, hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hstep]
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Int.ofNat.inj h)))
      have hnat : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by exact_mod_cast h1
      exact (by dsimp [r, step]; ring : 3 * r = 1 * step).trans_le
        (mul_le_mul_of_nonneg_right hnat hstep.le)
    linarith [dist_triangle (c i) q (c j), mem_closedBall'.mp hqi, mem_closedBall.mp hqj]

end DisjointNeighborhoods

end TauCeti
