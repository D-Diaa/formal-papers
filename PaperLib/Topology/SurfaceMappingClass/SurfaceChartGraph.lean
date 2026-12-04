module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartCut

import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-!
# Chart Jordan Curve Planar Graph Construction

Given a `SurfaceDiskPatch` `P` on a Hausdorff space `S` and a coordinate chart
`φ : V ≃ₜ ball (0 : ℂ) 3`, this module refines `P` (preserving `P.carrier`) along a shortcut
Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` enclosing `closedBall (0 : ℂ) 1`,
and constructs the embedded planar graph `G_J` in `TauCeti.filledHull J_ℂ` combining all patch
edges inside `D_S = φ⁻¹(filledHull J_ℂ)` with the outer arcs of `J_ℂ \ φ(P'.graph.locus)`.

It also provides the Schoenflies local two-sided split neighborhood lemma and basic planar
topology helpers consumed by `SurfaceChartFill.lean`.

## Main Results

- `Homeomorph.MappingClassGroup.exists_schoenflies_split_ball`
- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_chart_planar_graph`
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Schoenflies Local Split Neighborhood and Planar Helpers -/

/-- Around any point `z` of a Jordan curve `K ⊆ ℂ` avoiding a closed set `F`, there exists an open
neighborhood `N` avoiding `F` such that `N \ K` is the disjoint union of two connected open sets
`A_in ⊆ jordanInside K` and `A_out ⊆ jordanOutside K`, both having every point of `N ∩ K` in
their closure. -/
theorem exists_schoenflies_split_ball {K F : Set ℂ} (hK : TauCeti.IsJordanCurve K)
    {z : ℂ} (hzK : z ∈ K) (hF : IsClosed F) (hzF : z ∉ F) :
    ∃ N A_in A_out : Set ℂ,
      IsOpen N ∧ z ∈ N ∧ Disjoint N F ∧
      IsOpen A_in ∧ IsConnected A_in ∧ A_in ⊆ TauCeti.jordanInside K ∧
      IsOpen A_out ∧ IsConnected A_out ∧ A_out ⊆ TauCeti.jordanOutside K ∧
      Disjoint A_in A_out ∧
      N \ K = A_in ∪ A_out ∧
      (∀ w ∈ N ∩ K, w ∈ closure A_in ∧ w ∈ closure A_out) := by
  obtain ⟨h, hsph, hball, hcb⟩ := hK.exists_homeomorph_image_sphere
  have hball_in : h '' ball (0 : ℂ) 1 = TauCeti.jordanInside K := by
    rw [hball]; ext w; exact TauCeti.mem_jordanInside_iff.symm
  have hcompl_out : h '' (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside K := by
    rw [h.image_compl, hcb]; ext w; exact TauCeti.mem_jordanOutside_iff.symm
  let u : ℂ := h.symm z
  have hu_sph : u ∈ sphere (0 : ℂ) 1 := by
    have hz : z ∈ h '' sphere (0 : ℂ) 1 := hsph.symm ▸ hzK
    obtain ⟨v, hv, hvz⟩ := hz
    have : u = v := h.injective (by simp [u, hvz])
    exact this ▸ hv
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have hpre_open : IsOpen (h ⁻¹' Fᶜ) := hF.isOpen_compl.preimage h.continuous
  have hu_pre : u ∈ h ⁻¹' Fᶜ := by
    change h (h.symm z) ∉ F; rw [h.apply_symm_apply]; exact hzF
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open u hu_pre
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by norm_num)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_lt0 : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  let B : Set ℂ := ball u r
  let Bin : Set ℂ := B ∩ ball (0 : ℂ) 1
  let Bout : Set ℂ := B \ closedBall (0 : ℂ) 1
  have hBin_conn : IsConnected Bin := by
    refine ⟨⟨((1 - r / 2 : ℝ) : ℂ) * u, ?_, ?_⟩,
      ((convex_ball u r).inter (convex_ball (0 : ℂ) 1)).isPreconnected⟩
    · rw [mem_ball, dist_eq_norm]
      have hsub : ((1 - r / 2 : ℝ) : ℂ) * u - u = ((-(r / 2) : ℝ) : ℂ) * u := by
        push_cast; ring
      rw [hsub, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    · rw [mem_ball_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hBout_conn : IsConnected Bout := by
    have hpc := (isPathConnected_ball_one_sdiff_closedBall_zero hr_pos hr_lt1).isConnected
    have himg : (fun w : ℂ ↦ u * w) '' (ball (1 : ℂ) r \ closedBall (0 : ℂ) 1) = Bout := by
      ext w; constructor
      · rintro ⟨v, ⟨hvB, hvC⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm] at hvB ⊢
          have : u * v - u = u * (v - 1) := by ring
          rwa [this, norm_mul, hu_norm, one_mul]
        · rw [mem_closedBall_zero_iff] at hvC ⊢
          rwa [norm_mul, hu_norm, one_mul]
      · rintro ⟨hwB, hwC⟩
        have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_norm
        refine ⟨u⁻¹ * w, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hu_ne w⟩
        · rw [mem_ball, dist_eq_norm] at hwB ⊢
          have h1 : u⁻¹ * w - 1 = u⁻¹ * (w - u) := by
            rw [mul_sub, inv_mul_cancel₀ hu_ne]
          rw [h1, norm_mul, norm_inv, hu_norm, inv_one, one_mul]; exact hwB
        · rw [mem_closedBall_zero_iff] at hwC ⊢
          rwa [norm_mul, norm_inv, hu_norm, inv_one, one_mul]
    rw [← himg]
    exact hpc.image (fun w ↦ u * w) (continuous_const.mul continuous_id).continuousOn
  have hBout_sub : Bout ⊆ (closedBall (0 : ℂ) 1)ᶜ := fun _ hx ↦ hx.2
  refine ⟨h '' B, h '' Bin, h '' Bout,
    h.isOpenMap _ isOpen_ball, ⟨u, mem_ball_self hr_pos, h.apply_symm_apply z⟩, ?_,
    h.isOpenMap _ (isOpen_ball.inter isOpen_ball), hBin_conn.image h h.continuous.continuousOn,
    (image_mono inter_subset_right).trans hball_in.subset,
    h.isOpenMap _ (isOpen_ball.sdiff isClosed_closedBall),
    hBout_conn.image h h.continuous.continuousOn,
    (image_mono hBout_sub).trans hcompl_out.subset, ?_, ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨v, hvB, rfl⟩ hvF
    exact hr₀_sub (Metric.ball_subset_ball hr_lt0.le hvB) hvF
  · rw [disjoint_left]; rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hEq⟩
    have hv := h.injective hEq
    exact hv₂.2 (ball_subset_closedBall (hv ▸ hv₁.2))
  · rw [← hsph, ← Set.image_sdiff h.injective, ← image_union]
    congr 1; ext v; simp only [mem_sdiff, mem_union, Bin, Bout, mem_inter_iff,
      mem_sphere_zero_iff_norm, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨hvB, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hvB, hlt⟩
      · exact Or.inr ⟨hvB, hgt⟩
    · rintro (⟨hvB, hlt⟩ | ⟨hvB, hgt⟩)
      · exact ⟨hvB, hlt.ne⟩
      · exact ⟨hvB, hgt.ne'⟩
  · rintro w ⟨⟨v, hvB, rfl⟩, hwK⟩
    have hv_sph : v ∈ sphere (0 : ℂ) 1 := by
      have : h v ∈ h '' sphere (0 : ℂ) 1 := hsph.symm ▸ hwK
      obtain ⟨v', hv', hEq⟩ := this; exact h.injective hEq ▸ hv'
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sph
    have hcl_in : v ∈ closure Bin := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball v hvB
      let t := min (min (ε / 2) (δ / 2)) (1 / 2)
      have ht_pos : 0 < t := lt_min (lt_min (half_pos hε) (half_pos hδ_pos)) (by norm_num)
      have ht_ltε : t < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (half_lt_self hε)
      have ht_ltδ : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
        (half_lt_self hδ_pos)
      have ht_le : t ≤ 1 / 2 := min_le_right _ _
      let v' : ℂ := ((1 - t : ℝ) : ℂ) * v
      have hdist : dist v' v = t := by
        rw [dist_eq_norm, show v' - v = ((-t : ℝ) : ℂ) * v by dsimp [v']; push_cast; ring,
          norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos ht_pos]
      refine ⟨v', ⟨hδ_sub (by rw [mem_ball, hdist]; exact ht_ltδ), ?_⟩,
        by rw [dist_comm, hdist]; exact ht_ltε⟩
      rw [mem_ball_zero_iff, norm_mul, hv_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hcl_out : v ∈ closure Bout := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball v hvB
      let t := min (min (ε / 2) (δ / 2)) (1 / 2)
      have ht_pos : 0 < t := lt_min (lt_min (half_pos hε) (half_pos hδ_pos)) (by norm_num)
      have ht_ltε : t < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (half_lt_self hε)
      have ht_ltδ : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
        (half_lt_self hδ_pos)
      let v' : ℂ := ((1 + t : ℝ) : ℂ) * v
      have hdist : dist v' v = t := by
        rw [dist_eq_norm, show v' - v = ((t : ℝ) : ℂ) * v by dsimp [v']; push_cast; ring,
          norm_mul, hv_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      refine ⟨v', ⟨hδ_sub (by rw [mem_ball, hdist]; exact ht_ltδ), ?_⟩,
        by rw [dist_comm, hdist]; exact ht_ltε⟩
      rw [mem_closedBall_zero_iff, not_le, norm_mul, hv_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    exact ⟨image_closure_subset_closure_image h.continuous ⟨v, hcl_in, rfl⟩,
      image_closure_subset_closure_image h.continuous ⟨v, hcl_out, rfl⟩⟩

/-- Removing a finite set from a Jordan curve `J_ℂ` leaves a dense subset of `J_ℂ`. -/
theorem jordan_subset_closure_sdiff_finset {J_ℂ : Set ℂ} (hJ : TauCeti.IsJordanCurve J_ℂ)
    (F : Finset ℂ) : J_ℂ ⊆ closure (J_ℂ \ (F : Set ℂ)) := by
  obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
  intro z hz
  rw [_root_.mem_closure_iff]
  intro U hU hzU
  let c₀ : Circle := eJ ⟨z, hz⟩
  have hpre : IsOpen ((fun θ : ℝ ↦ (eJ.symm (c₀ * Circle.exp θ) : ℂ)) ⁻¹' U) :=
    hU.preimage ((continuous_subtype_val.comp eJ.symm.continuous).comp
      (continuous_const.mul Circle.exp.continuous))
  have h0 : (0 : ℝ) ∈ (fun θ : ℝ ↦ (eJ.symm (c₀ * Circle.exp θ) : ℂ)) ⁻¹' U := by
    change (eJ.symm (c₀ * Circle.exp 0) : ℂ) ∈ U
    simp only [Circle.exp_zero, mul_one, c₀]; rw [eJ.symm_apply_apply]; exact hzU
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hpre 0 h0
  let δ := min (ε / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) Real.pi_pos
  have hinj : InjOn (fun θ : ℝ ↦ (eJ.symm (c₀ * Circle.exp θ) : ℂ)) (Ioo 0 δ) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hc : Circle.exp θ₁ = Circle.exp θ₂ :=
      mul_left_cancel (eJ.symm.injective (Subtype.ext hEq))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : Circle.exp (θ₂ - θ₁) = 1 := by
        apply Subtype.ext; change Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) = 1
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show Complex.exp ((θ₂ : ℂ) * Complex.I) = Complex.exp ((θ₁ : ℂ) * Complex.I) from
            congrArg Subtype.val hc.symm, div_self (Complex.exp_ne_zero _)]
      exact circle_exp_ne_one_of_mem_Ioo
        ⟨sub_pos.mpr hlt, by linarith [h₁.1, h₂.2, min_le_right (ε / 2) Real.pi, Real.pi_pos]⟩ hexp
    · have hexp : Circle.exp (θ₁ - θ₂) = 1 := by
        apply Subtype.ext; change Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
          show Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) from
            congrArg Subtype.val hc, div_self (Complex.exp_ne_zero _)]
      exact circle_exp_ne_one_of_mem_Ioo
        ⟨sub_pos.mpr hgt, by linarith [h₂.1, h₁.2, min_le_right (ε / 2) Real.pi, Real.pi_pos]⟩ hexp
  have hinf : ((fun θ : ℝ ↦ (eJ.symm (c₀ * Circle.exp θ) : ℂ)) '' Ioo 0 δ).Infinite :=
    (Set.Ioo_infinite hδ_pos).image hinj
  obtain ⟨w, ⟨θ, hθ, rfl⟩, hwF⟩ := (hinf.sdiff F.finite_toSet).nonempty
  have hθ_ball : θ ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hθ.1.le]
    linarith [hθ.2, min_le_left (ε / 2) Real.pi]
  exact ⟨(eJ.symm (c₀ * Circle.exp θ) : ℂ), hε_sub hθ_ball, (eJ.symm _).2, hwF⟩

/-- A punctured open disk `ball v r \ {v}` in `ℂ` is connected for `0 < r`. -/
theorem isConnected_ball_sdiff_singleton_plane (v : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball v r \ {v}) := by
  have hpc := (isPathConnected_ball_sdiff_zero hr).isConnected
  have himg : (fun z : ℂ ↦ z + v) '' (ball (0 : ℂ) r \ {0}) = ball v r \ {v} := by
    ext w; constructor
    · rintro ⟨z, ⟨hzB, hz0⟩, rfl⟩
      refine ⟨by simpa [mem_ball, dist_eq_norm] using hzB, fun h ↦ hz0 (by simpa using h)⟩
    · rintro ⟨hwB, hwv⟩
      refine ⟨w - v, ⟨by simpa [mem_ball, dist_eq_norm] using hwB, sub_ne_zero.mpr hwv⟩,
        sub_add_cancel w v⟩
  rw [← himg]
  exact hpc.image (fun z ↦ z + v) (continuous_id.add continuous_const).continuousOn

/-- Every bounded nonempty open subset of `ℂ` has nonempty frontier. -/
theorem frontier_nonempty_of_isOpen_isBounded {U : Set ℂ} (hU_open : IsOpen U)
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) : (frontier U).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hU_cl : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x hx; by_contra hnx
    have : x ∈ frontier U := ⟨hx, hU_open.interior_eq.symm ▸ hnx⟩
    rw [hempty] at this; exact this
  have hU_univ : U = univ := isClopen_iff.mp ⟨hU_cl, hU_open⟩ |>.resolve_left hU_ne.ne_empty
  rw [hU_univ] at hU_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  have h1 := hC (((max C 0 + 1 : ℝ) : ℂ)) (mem_univ _)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_max_left C 0]

/-- Connectedness of an open edge `e \ G.verts` of a `PlanarGraph`. -/
theorem planarGraph_isConnected_edge_sdiff_verts (G : PlanarGraph) {e : Set ℂ}
    (he : e ∈ G.edges) : IsConnected (e \ (G.verts : Set ℂ)) := by
  obtain ⟨a, haV, b, hbV, _, γ, hγ, rfl, hγV⟩ := G.edge_arc e he
  have hEq : range γ \ (G.verts : Set ℂ) = γ '' Ioo (0 : I) 1 := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzV⟩
      refine ⟨t, ⟨show (0 : ℝ) < t.1 from lt_of_le_of_ne t.2.1 fun h0 ↦ hzV (by
        have : t = 0 := Subtype.ext h0.symm; rw [this, γ.source]; exact haV),
        show t.1 < 1 from lt_of_le_of_ne t.2.2 fun h1 ↦ hzV (by
        have : t = 1 := Subtype.ext h1; rw [this, γ.target]; exact hbV)⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨mem_range_self t, fun hzV ↦ ?_⟩
      rcases (hγV.subset ⟨mem_range_self t, hzV⟩ : γ t ∈ ({a, b} : Set ℂ)) with h | h
      · exact h0.ne' (hγ (h.trans γ.source.symm))
      · exact h1.ne (hγ (h.trans γ.target.symm))
  rw [hEq]
  exact ⟨⟨γ ⟨1 / 2, by norm_num, by norm_num⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl⟩⟩,
    isPreconnected_Ioo.image γ γ.continuous.continuousOn⟩

/-! ### 2. Chart Planar Graph Theorem -/

/-- Given a `SurfaceDiskPatch` `P` and a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3`, refines `P`
along a Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` enclosing `closedBall (0 : ℂ) 1`
and builds the embedded planar graph `G_J` in `TauCeti.filledHull J_ℂ` combining all patch edges
inside `D_S = φ⁻¹(filledHull J_ℂ)` with the outer arcs of `J_ℂ`. -/
theorem SurfaceDiskPatch.exists_chart_planar_graph {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {V : Set S} (hV_open : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3) :
    let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
    let toC : Set S → Set ℂ := fun A ↦ {w : ℂ | ∃ h : w ∈ ball (0 : ℂ) 3, ψ ⟨w, h⟩ ∈ A}
    ∃ (J_ℂ : Set ℂ) (P' : SurfaceDiskPatch S) (G_J : PlanarGraph),
      TauCeti.IsJordanCurve J_ℂ ∧
      closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ ∧
      TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 2 ∧
      P'.carrier = P.carrier ∧
      G_J.locus ⊆ TauCeti.filledHull J_ℂ ∧
      J_ℂ ⊆ G_J.locus ∧
      let D_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ TauCeti.filledHull J_ℂ}
      let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
      (∀ C ∈ P'.cells, Disjoint (interior C) J_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ J_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) J_S) ∧
      (∀ C ∈ P'.cells, C ⊆ D_S ∨ Disjoint (interior C) D_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ D_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) D_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ D_S → toC e ∈ G_J.edges) ∧
      (∀ e ∈ G_J.edges,
        (∃ e_S ∈ P'.graph.edges, e_S ⊆ D_S ∧ e = toC e_S) ∨
        (e ⊆ J_ℂ ∧ Disjoint (e \ (G_J.verts : Set ℂ)) (toC P'.carrier))) ∧
      toC (P'.graph.locus ∩ D_S) ⊆ G_J.locus ∧
      (G_J.verts : Set ℂ) ∩ toC P'.graph.locus = toC ((P'.graph.verts : Set S) ∩ D_S) ∧
      toC ((P'.graph.verts : Set S) ∩ D_S) ⊆ (G_J.verts : Set ℂ) := by
  classical
  intro ψ toC
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hψ_open : IsOpenMap ψ :=
    (hV_open.isOpenEmbedding_subtypeVal.isOpenMap).comp φ.symm.isOpenMap
  obtain ⟨J_ℂ, P', hJ, hcb1_in, hfill_ball2, hP'_car, hcells_disj, hedges_dich, hJS_car_loc,
      houter_cases⟩ := P.exists_chart_jordan_subdivision hV_open φ
  have hfill_ball3 : TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦
    mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hfill_ball2 hz)])
  have hJ_ball3 : J_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦ hfill_ball3 (TauCeti.subset_filledHull hz)
  let D_ℂ : Set ℂ := TauCeti.filledHull J_ℂ
  let I_ℂ : Set ℂ := TauCeti.jordanInside J_ℂ
  let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
  let D_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ D_ℂ}
  let I_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ I_ℂ}
  have hD_S_sub_V : D_S ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact (φ.symm z).2
  have htoC_fromC : ∀ B : Set ℂ, B ⊆ ball (0 : ℂ) 3 →
      toC (ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ B}) = B := fun B hB ↦ by
    ext w; constructor
    · rintro ⟨hw3, z, hzB, hzEq⟩
      have hz : (z : ℂ) = w := congrArg Subtype.val (hψ_inj hzEq)
      exact hz ▸ hzB
    · intro hwB; exact ⟨hB hwB, ⟨w, hB hwB⟩, hwB, rfl⟩
  have htoC_mono : ∀ {A B : Set S}, A ⊆ B → toC A ⊆ toC B := fun h _ ⟨hw, hA⟩ ↦ ⟨hw, h hA⟩
  have hIS_open : IsOpen I_S :=
    hψ_open _ (hJ.isOpen_jordanInside.preimage continuous_subtype_val)
  have hDS_cl : IsClosed D_S := by
    have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ D_ℂ} = D_ℂ := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hw; exact ⟨⟨w, hfill_ball3 hw⟩, hw, rfl⟩
    exact ((Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (by rw [himg]; exact hJ.isCompact_filledHull)).image hψ_cont).isClosed
  have hDS_eq : D_S = I_S ∪ J_S := by
    ext x; simp only [D_S, I_S, J_S, mem_union, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hzD, rfl⟩
      by_cases hzJ : (z : ℂ) ∈ J_ℂ
      · exact Or.inr ⟨z, hzJ, rfl⟩
      · exact Or.inl ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hzD, hzJ⟩, rfl⟩
    · rintro (⟨z, hzI, rfl⟩ | ⟨z, hzJ, rfl⟩)
      · exact ⟨z, TauCeti.jordanInside_subset_filledHull J_ℂ hzI, rfl⟩
      · exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩
  have hIS_disj_DScompl : Disjoint I_S (D_S)ᶜ :=
    disjoint_left.mpr fun x hxI hxnc ↦ hxnc (hDS_eq.symm ▸ Or.inl hxI)
  -- Step 1: Cell and edge dichotomies with respect to `D_S`.
  have hcell_dich : ∀ C ∈ P'.cells, C ⊆ D_S ∨ Disjoint (interior C) D_S := fun C hC ↦ by
    obtain ⟨eC, heC_int, -, -, -, -, -⟩ := P'.cell_disk C hC
    have hint_conn : IsConnected (interior C) := by
      rw [← heC_int]
      have hB : IsConnected {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} :=
        ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos⟩,
         isPreconnected_subtype_preimage ball_subset_closedBall
           (convex_ball (0 : ℂ) 1).isPreconnected⟩
      exact hB.image (fun z ↦ (eC z : S)) (continuous_subtype_val.comp eC.continuous).continuousOn
    have hcov : interior C ⊆ I_S ∪ (D_S)ᶜ := fun x hx ↦ by
      by_cases hxD : x ∈ D_S
      · rcases hDS_eq.subset hxD with h1 | h2
        · exact Or.inl h1
        · exact (disjoint_left.mp (hcells_disj C hC) hx h2).elim
      · exact Or.inr hxD
    by_cases hhit : (interior C ∩ I_S).Nonempty
    · left
      have hint_sub : interior C ⊆ I_S := by
        by_contra hnot
        obtain ⟨y, hyC, hyI⟩ := not_subset.mp hnot
        have hyc : y ∈ (D_S)ᶜ := (hcov hyC).resolve_left hyI
        obtain ⟨w, -, hw1, hw2⟩ := hint_conn.isPreconnected I_S (D_S)ᶜ hIS_open hDS_cl.isOpen_compl
          hcov hhit ⟨y, hyC, hyc⟩
        exact disjoint_left.mp hIS_disj_DScompl hw1 hw2
      rw [← P'.closure_interior_cell hC]
      exact closure_minimal (hint_sub.trans (hDS_eq.symm ▸ subset_union_left)) hDS_cl
    · right
      rw [disjoint_left]; intro x hxC hxD
      rcases hDS_eq.subset hxD with h1 | h2
      · exact hhit ⟨x, hxC, h1⟩
      · exact disjoint_left.mp (hcells_disj C hC) hxC h2
  have hedge_dich_D : ∀ e ∈ P'.graph.edges,
      e ⊆ D_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) D_S := fun e he ↦ by
    rcases hedges_dich e he with heJ | heDisj
    · exact Or.inl (heJ.trans (hDS_eq.symm ▸ subset_union_right))
    · have hconn := P'.graph.isConnected_edge_sdiff_verts he
      have hcov : e \ (P'.graph.verts : Set S) ⊆ I_S ∪ (D_S)ᶜ := fun x hx ↦ by
        by_cases hxD : x ∈ D_S
        · rcases hDS_eq.subset hxD with h1 | h2
          · exact Or.inl h1
          · exact (disjoint_left.mp heDisj hx h2).elim
        · exact Or.inr hxD
      by_cases hhit : ((e \ (P'.graph.verts : Set S)) ∩ I_S).Nonempty
      · left
        have hsub : e \ (P'.graph.verts : Set S) ⊆ I_S := by
          by_contra hnot
          obtain ⟨y, hy, hyI⟩ := not_subset.mp hnot
          have hyc : y ∈ (D_S)ᶜ := (hcov hy).resolve_left hyI
          obtain ⟨w, -, hw1, hw2⟩ := hconn.isPreconnected I_S (D_S)ᶜ hIS_open hDS_cl.isOpen_compl
            hcov hhit ⟨y, hy, hyc⟩
          exact disjoint_left.mp hIS_disj_DScompl hw1 hw2
        rw [← P'.graph.closure_edge_sdiff_verts he]
        exact closure_minimal (hsub.trans (hDS_eq.symm ▸ subset_union_left)) hDS_cl
      · right
        rw [disjoint_left]; intro x hx hxD
        rcases hDS_eq.subset hxD with h1 | h2
        · exact hhit ⟨x, hx, h1⟩
        · exact disjoint_left.mp heDisj hx h2
  -- Step 2: Uniform outer-arc package `(V_out, E_out)` covering `J_ℂ \ toC P'.graph.locus`.
  have houter_pkg : ∃ (V_out : Finset ℂ) (E_out : Finset (Set ℂ)),
      (∀ e ∈ E_out, ∃ a ∈ V_out, ∃ b ∈ V_out, a ≠ b ∧ ∃ α : Path a b,
        Injective α ∧ range α = e ∧ e ⊆ J_ℂ ∧ e ∩ (V_out : Set ℂ) = {a, b} ∧
        Disjoint (e \ {a, b}) (toC P'.carrier)) ∧
      (∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ → e₁ ∩ e₂ ⊆ (V_out : Set ℂ)) ∧
      (∀ v ∈ V_out, ∃ e ∈ E_out, v ∈ e) ∧
      (J_ℂ \ toC P'.graph.locus ⊆ ⋃ e ∈ E_out, e) ∧
      ((V_out : Set ℂ) ∩ toC P'.carrier ⊆ toC ((P'.graph.verts : Set S) ∩ D_S)) := by
    have hsplit_two : ∀ a ∈ J_ℂ, (∀ w ∈ J_ℂ, w ≠ a → w ∉ toC P'.carrier) →
        (a ∈ toC P'.carrier → a ∈ toC ((P'.graph.verts : Set S) ∩ D_S)) →
        ∃ (V_out : Finset ℂ) (E_out : Finset (Set ℂ)),
          (∀ e ∈ E_out, ∃ u ∈ V_out, ∃ v ∈ V_out, u ≠ v ∧ ∃ α : Path u v,
            Injective α ∧ range α = e ∧ e ⊆ J_ℂ ∧ e ∩ (V_out : Set ℂ) = {u, v} ∧
            Disjoint (e \ {u, v}) (toC P'.carrier)) ∧
          (∀ e₁ ∈ E_out, ∀ e₂ ∈ E_out, e₁ ≠ e₂ → e₁ ∩ e₂ ⊆ (V_out : Set ℂ)) ∧
          (∀ v ∈ V_out, ∃ e ∈ E_out, v ∈ e) ∧
          (J_ℂ \ toC P'.graph.locus ⊆ ⋃ e ∈ E_out, e) ∧
          ((V_out : Set ℂ) ∩ toC P'.carrier ⊆ toC ((P'.graph.verts : Set S) ∩ D_S)) := by
      intro a haJ hother haV
      obtain ⟨b, hbJ, hab⟩ : ∃ b ∈ J_ℂ, a ≠ b := by
        obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
        let c := eJ ⟨a, haJ⟩
        refine ⟨(eJ.symm (-c) : ℂ), (eJ.symm (-c)).2, fun hEq ↦ ?_⟩
        have h1 : eJ.symm (-c) = ⟨a, haJ⟩ := Subtype.ext hEq.symm
        have h2 : (-c : Circle) = c := by have := congrArg eJ h1; simpa [c] using this
        have h3 : -(c : ℂ) = (c : ℂ) := congrArg (Subtype.val : Circle → ℂ) h2
        have h4 : (c : ℂ) = 0 := by
          have h2c : (2 : ℂ) * (c : ℂ) = 0 := by linear_combination -h3
          exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
        have h5 := Circle.norm_coe c; simp [h4] at h5
      obtain ⟨α₁, α₂, hα₁, hα₂, hα_un, hα_inter⟩ :=
        TauCeti.exists_jordan_arcs_of_ne hJ haJ hbJ hab
      have hα₁_sub : range α₁ ⊆ J_ℂ := hα_un ▸ subset_union_left
      have hα₂_sub : range α₂ ⊆ J_ℂ := hα_un ▸ subset_union_right
      refine ⟨{a, b}, {range α₁, range α₂}, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he2
        · refine ⟨a, by simp, b, by simp, hab, α₁, hα₁, rfl, hα₁_sub, ?_, ?_⟩
          · ext w; simp only [mem_inter_iff, Finset.coe_insert, Finset.coe_singleton,
              mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ α₁.source_mem_range, Or.inl h⟩)
              (fun h ↦ ⟨h ▸ α₁.target_mem_range, Or.inr h⟩)⟩
          · rw [disjoint_left]; intro w ⟨hw1, hw2⟩ hwcar
            exact hother w (hα₁_sub hw1) (fun h ↦ hw2 (Or.inl h)) hwcar
        · rw [Finset.mem_singleton.mp he2]
          refine ⟨a, by simp, b, by simp, hab, α₂, hα₂, rfl, hα₂_sub, ?_, ?_⟩
          · ext w; simp only [mem_inter_iff, Finset.coe_insert, Finset.coe_singleton,
              mem_insert_iff, mem_singleton_iff]
            exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ hw.elim (fun h ↦ ⟨h ▸ α₂.source_mem_range, Or.inl h⟩)
              (fun h ↦ ⟨h ▸ α₂.target_mem_range, Or.inr h⟩)⟩
          · rw [disjoint_left]; intro w ⟨hw1, hw2⟩ hwcar
            exact hother w (hα₂_sub hw1) (fun h ↦ hw2 (Or.inl h)) hwcar
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp h2, hα_inter]; simp
        · rw [Finset.mem_singleton.mp h1, inter_comm, hα_inter]; simp
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
          exact (hne rfl).elim
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact ⟨range α₁, by simp, α₁.source_mem_range⟩
        · rw [Finset.mem_singleton.mp hv2]; exact ⟨range α₁, by simp, α₁.target_mem_range⟩
      · intro w ⟨hwJ, _⟩
        rcases hα_un.symm.subset hwJ with h1 | h2
        · exact mem_iUnion₂.mpr ⟨range α₁, by simp, h1⟩
        · exact mem_iUnion₂.mpr ⟨range α₂, by simp, h2⟩
      · intro w ⟨hwV, hwcar⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hwV
        rcases hwV with rfl | rfl
        · exact haV hwcar
        · exact (hother w hbJ hab.symm hwcar).elim
    rcases houter_cases with hdisj | hsub_loc | ⟨w₀, hw₀V, hsing⟩ |
        ⟨k, u, v, γ, _, huv, hγ_inj, hγ_un, hγ_disj⟩
    · obtain ⟨a, haJ⟩ := hJ.isConnected.nonempty
      exact hsplit_two a haJ
        (fun w hwJ _ ⟨hw3, hwcar⟩ ↦ disjoint_left.mp hdisj ⟨⟨w, hw3⟩, hwJ, rfl⟩ hwcar)
        (fun ⟨ha3, hacar⟩ ↦ (disjoint_left.mp hdisj ⟨⟨a, ha3⟩, haJ, rfl⟩ hacar).elim)
    · refine ⟨∅, ∅, by simp, by simp, by simp, ?_, by simp⟩
      intro w ⟨hwJ, hwnloc⟩
      exact (hwnloc ⟨hJ_ball3 hwJ, hsub_loc ⟨⟨w, hJ_ball3 hwJ⟩, hwJ, rfl⟩⟩).elim
    · have hw₀_mem : w₀ ∈ J_S ∩ P'.carrier := hsing.symm ▸ mem_singleton w₀
      obtain ⟨z₀, hz₀J, hz₀Eq⟩ := hw₀_mem.1
      refine hsplit_two (z₀ : ℂ) hz₀J (fun w hwJ hne ⟨hw3, hwcar⟩ ↦ hne ?_) (fun _ ↦ ?_)
      · have hEq : ψ ⟨w, hw3⟩ = w₀ := hsing.subset ⟨⟨⟨w, hw3⟩, hwJ, rfl⟩, hwcar⟩
        exact congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj (hEq.trans hz₀Eq.symm))
      · exact ⟨z₀.2, hz₀Eq.symm ▸ ⟨hw₀V, hDS_eq.symm ▸ Or.inr hw₀_mem.1⟩⟩
    · have hγ_sub_JS : ∀ i : Fin k, range (γ i) ⊆ J_S := fun i ↦ by
        have hIoo_sub : γ i '' Ioo (0 : I) 1 ⊆ J_S := fun x hx ↦
          (hγ_un ▸ mem_iUnion.mpr ⟨i, hx⟩).1
        have hJS_cl : IsClosed J_S := by
          have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
              {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ} = J_ℂ := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩; exact hz
            · intro hw; exact ⟨⟨w, hJ_ball3 hw⟩, hw, rfl⟩
          exact ((Topology.IsInducing.subtypeVal.isCompact_iff.mpr
            (by rw [himg]; exact hJ.isCompact)).image hψ_cont).isClosed
        have hcl_sub : closure (γ i '' Ioo (0 : I) 1) ⊆ J_S := closure_minimal hIoo_sub hJS_cl
        rintro _ ⟨t, rfl⟩
        have ht_cl : t ∈ closure (Ioo (0 : I) 1) := by
          rw [Metric.mem_closure_iff]; intro ε hε
          let δ' := min (ε / 2) (1 / 4)
          have hδp : 0 < δ' := lt_min (half_pos hε) (by norm_num)
          have hδ1 : δ' ≤ ε / 2 := min_le_left _ _
          have hδ2 : δ' ≤ 1 / 4 := min_le_right _ _
          rcases le_or_gt t.1 (1 / 2) with hle | hgt
          · refine ⟨⟨t.1 + δ', by linarith [t.2.1], by linarith⟩,
              ⟨show (0 : ℝ) < t.1 + δ' by linarith [t.2.1], show t.1 + δ' < 1 by linarith⟩, ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 + δ') = -δ' by ring,
              abs_neg, abs_of_pos hδp]; linarith
          · refine ⟨⟨t.1 - δ', by linarith, by linarith [t.2.2]⟩,
              ⟨show (0 : ℝ) < t.1 - δ' by linarith, show t.1 - δ' < 1 by linarith [t.2.2]⟩, ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 - δ') = δ' by ring,
              abs_of_pos hδp]; linarith
        exact hcl_sub (image_closure_subset_closure_image (γ i).continuous ⟨t, ht_cl, rfl⟩)
      have hJS_sub_V : J_S ⊆ V := (hDS_eq.symm ▸ subset_union_right).trans hD_S_sub_V
      let uC : Fin k → ℂ := fun i ↦ (φ ⟨u i, hJS_sub_V (hγ_sub_JS i (γ i).source_mem_range)⟩ : ℂ)
      let vC : Fin k → ℂ := fun i ↦ (φ ⟨v i, hJS_sub_V (hγ_sub_JS i (γ i).target_mem_range)⟩ : ℂ)
      let γC : ∀ i : Fin k, Path (uC i) (vC i) := fun i ↦
        { toFun := fun t ↦ (φ ⟨γ i t, hJS_sub_V (hγ_sub_JS i (mem_range_self t))⟩ : ℂ)
          continuous_toFun := continuous_subtype_val.comp
            (φ.continuous.comp ((γ i).continuous.subtype_mk _))
          source' := by dsimp [uC]; congr 2; exact Subtype.ext (γ i).source
          target' := by dsimp [vC]; congr 2; exact Subtype.ext (γ i).target }
      have hγC_inj : ∀ i, Injective (γC i) := fun i s t h ↦
        hγ_inj i (congrArg Subtype.val (φ.injective (Subtype.ext h)))
      have hψ_γC : ∀ i t, ψ (φ ⟨γ i t, hJS_sub_V (hγ_sub_JS i (mem_range_self t))⟩) = γ i t :=
        fun i t ↦ congrArg Subtype.val (φ.symm_apply_apply _)
      have hγC_sub_J : ∀ i, range (γC i) ⊆ J_ℂ := fun i ↦ by
        rintro _ ⟨t, rfl⟩
        obtain ⟨z, hzJ, hzEq⟩ := hγ_sub_JS i (mem_range_self t)
        have hEq : φ ⟨γ i t, hJS_sub_V (hγ_sub_JS i (mem_range_self t))⟩ = z :=
          hψ_inj ((hψ_γC i t).trans hzEq.symm)
        change (φ ⟨γ i t, _⟩ : ℂ) ∈ J_ℂ; rw [hEq]; exact hzJ
      have hγC_Ioo_ncar : ∀ i t, t ∈ Ioo (0 : I) 1 → γC i t ∉ toC P'.carrier :=
        fun i t ht ⟨h3, hcar⟩ ↦ by
          have hψEq : ψ ⟨γC i t, h3⟩ = γ i t := by
            have : (⟨γC i t, h3⟩ : ball (0 : ℂ) 3) =
                φ ⟨γ i t, hJS_sub_V (hγ_sub_JS i (mem_range_self t))⟩ := Subtype.ext rfl
            rw [this]; exact hψ_γC i t
          have hmem : γ i t ∈ J_S \ P'.graph.locus := hγ_un ▸ mem_iUnion.mpr ⟨i, t, ht, rfl⟩
          exact hmem.2 (hJS_car_loc ⟨hmem.1, hψEq ▸ hcar⟩)
      let V_out : Finset ℂ := Finset.univ.image uC ∪ Finset.univ.image vC
      let E_out : Finset (Set ℂ) := Finset.univ.image fun i ↦ range (γC i)
      have hV_out_sub : (V_out : Set ℂ) ⊆ toC ((P'.graph.verts : Set S) ∩ D_S) := by
        intro w hw
        simp only [V_out, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ,
          mem_union, mem_range] at hw
        rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · let z := φ ⟨u i, hJS_sub_V (hγ_sub_JS i (γ i).source_mem_range)⟩
          have hψz : ψ z = u i := congrArg Subtype.val (φ.symm_apply_apply _)
          exact ⟨z.2, hψz.symm ▸ ⟨(huv i).1,
            hDS_eq.symm ▸ Or.inr (hγ_sub_JS i (γ i).source_mem_range)⟩⟩
        · let z := φ ⟨v i, hJS_sub_V (hγ_sub_JS i (γ i).target_mem_range)⟩
          have hψz : ψ z = v i := congrArg Subtype.val (φ.symm_apply_apply _)
          exact ⟨z.2, hψz.symm ▸ ⟨(huv i).2.1,
            hDS_eq.symm ▸ Or.inr (hγ_sub_JS i (γ i).target_mem_range)⟩⟩
      refine ⟨V_out, E_out, ?_, ?_, ?_, ?_, inter_subset_left.trans hV_out_sub⟩
      · intro e he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
        have huvC : uC i ≠ vC i := fun h ↦ (huv i).2.2
          (congrArg Subtype.val (φ.injective (Subtype.ext h)))
        refine ⟨uC i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          vC i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          huvC, γC i, hγC_inj i, rfl, hγC_sub_J i, ?_, ?_⟩
        · ext w; constructor
          · rintro ⟨⟨t, rfl⟩, hwV⟩
            by_contra hnot
            have ht0 : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 fun h0 ↦ hnot (Or.inl (by
              have : t = 0 := Subtype.ext h0.symm; rw [this, (γC i).source]))
            have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦ hnot (Or.inr (by
              have : t = 1 := Subtype.ext h1; rw [this, (γC i).target]; exact mem_singleton _))
            obtain ⟨h3, hv, _⟩ := hV_out_sub hwV
            exact hγC_Ioo_ncar i t ⟨ht0, ht1⟩
              ⟨h3, P'.locus_subset_carrier (P'.graph.verts_subset_locus hv)⟩
          · rintro (rfl | rfl)
            · exact ⟨(γC i).source_mem_range, Finset.mem_coe.mpr
                (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
            · exact ⟨(γC i).target_mem_range, Finset.mem_coe.mpr
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
        · rw [disjoint_left]; rintro _ ⟨⟨t, rfl⟩, hnot⟩ hcar
          have ht0 : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 fun h0 ↦ hnot (Or.inl (by
            have : t = 0 := Subtype.ext h0.symm; rw [this, (γC i).source]))
          have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦ hnot (Or.inr (by
            have : t = 1 := Subtype.ext h1; rw [this, (γC i).target]; exact mem_singleton _))
          exact hγC_Ioo_ncar i t ⟨ht0, ht1⟩ hcar
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp he₂
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg (fun i ↦ range (γC i)) h)
        rintro w ⟨⟨t₁, rfl⟩, ⟨t₂, hEq⟩⟩
        by_contra hnw
        have ht₁0 : (0 : ℝ) < t₁.1 := lt_of_le_of_ne t₁.2.1 fun h0 ↦ hnw (by
          have : t₁ = 0 := Subtype.ext h0.symm; rw [this, (γC i₁).source]
          exact Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        have ht₁1 : t₁.1 < 1 := lt_of_le_of_ne t₁.2.2 fun h1 ↦ hnw (by
          have : t₁ = 1 := Subtype.ext h1; rw [this, (γC i₁).target]
          exact Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        have ht₂0 : (0 : ℝ) < t₂.1 := lt_of_le_of_ne t₂.2.1 fun h0 ↦ hnw (by
          have : t₂ = 0 := Subtype.ext h0.symm; rw [← hEq, this, (γC i₂).source]
          exact Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        have ht₂1 : t₂.1 < 1 := lt_of_le_of_ne t₂.2.2 fun h1 ↦ hnw (by
          have : t₂ = 1 := Subtype.ext h1; rw [← hEq, this, (γC i₂).target]
          exact Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        have hγEq : γ i₂ t₂ = γ i₁ t₁ := congrArg Subtype.val (φ.injective (Subtype.ext hEq))
        exact disjoint_left.mp (hγ_disj hi_ne) ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ ⟨t₂, ⟨ht₂0, ht₂1⟩, hγEq⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
          exact ⟨range (γC i), Finset.mem_image_of_mem _ (Finset.mem_univ i),
            (γC i).source_mem_range⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h2
          exact ⟨range (γC i), Finset.mem_image_of_mem _ (Finset.mem_univ i),
            (γC i).target_mem_range⟩
      · intro w ⟨hwJ, hwnloc⟩
        have hmem : ψ ⟨w, hJ_ball3 hwJ⟩ ∈ J_S \ P'.graph.locus :=
          ⟨⟨⟨w, hJ_ball3 hwJ⟩, hwJ, rfl⟩, fun hl ↦ hwnloc ⟨hJ_ball3 hwJ, hl⟩⟩
        rw [← hγ_un] at hmem
        obtain ⟨i, t, _, htEq⟩ := mem_iUnion.mp hmem
        refine mem_iUnion₂.mpr ⟨range (γC i), Finset.mem_image_of_mem _ (Finset.mem_univ i), t, ?_⟩
        have h1 : φ ⟨γ i t, hJS_sub_V (hγ_sub_JS i (mem_range_self t))⟩ = ⟨w, hJ_ball3 hwJ⟩ :=
          hψ_inj ((hψ_γC i t).trans htEq)
        exact congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) h1
  obtain ⟨V_out, E_out, hE_out_arc, hE_out_disj, hV_out_inc, hJ_sdiff_cov, hV_out_car⟩ := houter_pkg
  -- Step 3: Build the planar graph `G_J` in `D_ℂ`.
  let edges_in : Finset (Set S) := P'.graph.edges.filter (· ⊆ D_S)
  let E_in : Finset (Set ℂ) := edges_in.image toC
  let V_in : Finset ℂ :=
    (P'.graph.verts.filter (· ∈ D_S)).attach.image fun x ↦
      (φ ⟨x.1, hD_S_sub_V (Finset.mem_filter.mp x.2).2⟩ : ℂ)
  have hV_in_eq : (V_in : Set ℂ) = toC ((P'.graph.verts : Set S) ∩ D_S) := by
    ext w; simp only [V_in, Finset.coe_image, Finset.coe_attach, mem_image, Subtype.exists,
      Finset.mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨hvV, hvD⟩, rfl⟩
      let z := φ ⟨v, hD_S_sub_V hvD⟩
      have hψz : ψ z = v := congrArg Subtype.val (φ.symm_apply_apply _)
      exact ⟨z.2, hψz.symm ▸ ⟨hvV, hvD⟩⟩
    · rintro ⟨hw3, hvV, hvD⟩
      refine ⟨ψ ⟨w, hw3⟩, ⟨hvV, hvD⟩, ?_⟩
      have h1 : (⟨ψ ⟨w, hw3⟩, hD_S_sub_V hvD⟩ : V) = φ.symm ⟨w, hw3⟩ := Subtype.ext rfl
      change (φ _ : ℂ) = w; rw [h1, φ.apply_symm_apply]
  have hE_in_sub : ∀ e_S ∈ edges_in, toC e_S ⊆ D_ℂ := fun e_S he ↦ by
    have hsub : e_S ⊆ D_S := (Finset.mem_filter.mp he).2
    exact (htoC_mono hsub).trans (htoC_fromC D_ℂ hfill_ball3).subset
  have hG_J_edge_arc : ∀ e ∈ E_in ∪ E_out, ∃ a ∈ V_in ∪ V_out, ∃ b ∈ V_in ∪ V_out, a ≠ b ∧
      ∃ γ : Path a b, Injective γ ∧ range γ = e ∧
        e ∩ ((V_in ∪ V_out : Finset ℂ) : Set ℂ) = {a, b} := by
    intro e he
    rcases Finset.mem_union.mp he with he_in | he_out
    · obtain ⟨e_S, heS_mem, rfl⟩ := Finset.mem_image.mp he_in
      obtain ⟨heS_ed, heS_D⟩ := Finset.mem_filter.mp heS_mem
      obtain ⟨aS, haS, bS, hbS, habS, γS, hγS_inj, hγS_r, hγS_V⟩ := P'.graph.edge_arc e_S heS_ed
      have haSD : aS ∈ D_S := heS_D (hγS_r ▸ γS.source_mem_range)
      have hbSD : bS ∈ D_S := heS_D (hγS_r ▸ γS.target_mem_range)
      let za := φ ⟨aS, hD_S_sub_V haSD⟩
      let zb := φ ⟨bS, hD_S_sub_V hbSD⟩
      let aC : ℂ := (za : ℂ)
      let bC : ℂ := (zb : ℂ)
      have hψa : ψ za = aS := congrArg Subtype.val (φ.symm_apply_apply _)
      have hψb : ψ zb = bS := congrArg Subtype.val (φ.symm_apply_apply _)
      have haC_in : aC ∈ V_in := by
        rw [← Finset.mem_coe, hV_in_eq]
        exact ⟨za.2, by change ψ za ∈ _; rw [hψa]; exact ⟨haS, haSD⟩⟩
      have hbC_in : bC ∈ V_in := by
        rw [← Finset.mem_coe, hV_in_eq]
        exact ⟨zb.2, by change ψ zb ∈ _; rw [hψb]; exact ⟨hbS, hbSD⟩⟩
      let γC : Path aC bC :=
        { toFun := fun t ↦ (φ ⟨γS t, hD_S_sub_V (heS_D (hγS_r ▸ mem_range_self t))⟩ : ℂ)
          continuous_toFun := continuous_subtype_val.comp
            (φ.continuous.comp (γS.continuous.subtype_mk _))
          source' := by dsimp [aC, za]; congr 2; exact Subtype.ext γS.source
          target' := by dsimp [bC, zb]; congr 2; exact Subtype.ext γS.target }
      have hγC_r : range γC = toC e_S := by
        ext w; constructor
        · rintro ⟨t, rfl⟩
          let z := φ ⟨γS t, hD_S_sub_V (heS_D (hγS_r ▸ mem_range_self t))⟩
          have hψz : ψ z = γS t := congrArg Subtype.val (φ.symm_apply_apply _)
          exact ⟨z.2, hψz.symm ▸ (hγS_r ▸ mem_range_self t)⟩
        · rintro ⟨hw3, hweS⟩
          obtain ⟨t, ht⟩ : ψ ⟨w, hw3⟩ ∈ range γS := hγS_r.symm ▸ hweS
          refine ⟨t, ?_⟩
          have h1 : (⟨γS t, hD_S_sub_V (heS_D (hγS_r ▸ mem_range_self t))⟩ : V) =
              φ.symm ⟨w, hw3⟩ := Subtype.ext ht
          change (φ _ : ℂ) = w; rw [h1, φ.apply_symm_apply]
      refine ⟨aC, Finset.mem_union_left _ haC_in, bC, Finset.mem_union_left _ hbC_in,
        fun h ↦ habS (congrArg Subtype.val (φ.injective (Subtype.ext h))),
        γC, fun s t h ↦ hγS_inj (congrArg Subtype.val (φ.injective (Subtype.ext h))), hγC_r, ?_⟩
      ext w; constructor
      · rintro ⟨⟨hw3, hweS⟩, hwV⟩
        have hw_car : w ∈ toC P'.carrier :=
          ⟨hw3, P'.locus_subset_carrier
            (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_S, heS_ed, hweS⟩)⟩
        have hw_V : w ∈ toC ((P'.graph.verts : Set S) ∩ D_S) := by
          rw [Finset.coe_union] at hwV
          rcases hwV with h1 | h2
          · exact hV_in_eq ▸ h1
          · exact hV_out_car ⟨h2, hw_car⟩
        obtain ⟨_, hvP, _⟩ := hw_V
        rcases (hγS_V.subset ⟨hweS, hvP⟩ : ψ ⟨w, hw3⟩ ∈ ({aS, bS} : Set S)) with hEq | hEq
        · left
          have : φ.symm ⟨w, hw3⟩ = ⟨aS, hD_S_sub_V haSD⟩ := Subtype.ext hEq
          have h2 := congrArg φ this; rw [φ.apply_symm_apply] at h2
          exact congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) h2
        · right
          have : φ.symm ⟨w, hw3⟩ = ⟨bS, hD_S_sub_V hbSD⟩ := Subtype.ext hEq
          have h2 := congrArg φ this; rw [φ.apply_symm_apply] at h2
          exact congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) h2
      · rintro (rfl | rfl)
        · exact ⟨hγC_r ▸ γC.source_mem_range, Finset.mem_coe.mpr (Finset.mem_union_left _ haC_in)⟩
        · exact ⟨hγC_r ▸ γC.target_mem_range, Finset.mem_coe.mpr (Finset.mem_union_left _ hbC_in)⟩
    · obtain ⟨a, ha, b, hb, hab, α, hα_inj, rfl, _, hαV, hα_disj⟩ := hE_out_arc e he_out
      refine ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, hab, α, hα_inj,
        rfl, ?_⟩
      ext w; constructor
      · rintro ⟨hwα, hwV⟩
        rw [Finset.coe_union] at hwV
        rcases hwV with h1 | h2
        · rw [hV_in_eq] at h1
          by_contra hnot
          exact disjoint_left.mp hα_disj ⟨hwα, hnot⟩
            ⟨h1.1, P'.locus_subset_carrier (P'.graph.verts_subset_locus h1.2.1)⟩
        · exact hαV.subset ⟨hwα, h2⟩
      · rintro (rfl | rfl)
        · exact ⟨α.source_mem_range, Finset.mem_coe.mpr (Finset.mem_union_right _ ha)⟩
        · exact ⟨α.target_mem_range, Finset.mem_coe.mpr (Finset.mem_union_right _ hb)⟩
  have hG_J_edge_disj : ∀ e₁ ∈ E_in ∪ E_out, ∀ e₂ ∈ E_in ∪ E_out, e₁ ≠ e₂ →
      e₁ ∩ e₂ ⊆ ((V_in ∪ V_out : Finset ℂ) : Set ℂ) := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
    rcases Finset.mem_union.mp he₂ with h2 | h2
    · obtain ⟨e₁S, hm₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂S, hm₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨he₁S, hD₁⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨he₂S, _⟩ := Finset.mem_filter.mp hm₂
      have hneS : e₁S ≠ e₂S := fun h ↦ hne (congrArg toC h)
      rintro w ⟨⟨hw3, hwe1⟩, ⟨_, hwe2⟩⟩
      rw [Finset.coe_union]; left; rw [hV_in_eq]
      exact ⟨hw3, P'.graph.edge_disj e₁S he₁S e₂S he₂S hneS ⟨hwe1, hwe2⟩, hD₁ hwe1⟩
    · obtain ⟨e₁S, hm₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨he₁S, _⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨a, ha, b, hb, _, _, _, _, _, _, hdisj⟩ := hE_out_arc e₂ h2
      rintro w ⟨⟨hw3, hwe1⟩, hwe2⟩
      rw [Finset.coe_union]; right
      have hwcar : w ∈ toC P'.carrier :=
        ⟨hw3, P'.locus_subset_carrier
          (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₁S, he₁S, hwe1⟩)⟩
      by_contra hnw
      exact disjoint_left.mp hdisj ⟨hwe2, fun hab ↦ hnw (hab.elim (· ▸ ha) (· ▸ hb))⟩ hwcar
    · obtain ⟨e₂S, hm₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨he₂S, _⟩ := Finset.mem_filter.mp hm₂
      obtain ⟨a, ha, b, hb, _, _, _, _, _, _, hdisj⟩ := hE_out_arc e₁ h1
      rintro w ⟨hwe1, ⟨hw3, hwe2⟩⟩
      rw [Finset.coe_union]; right
      have hwcar : w ∈ toC P'.carrier :=
        ⟨hw3, P'.locus_subset_carrier
          (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₂S, he₂S, hwe2⟩)⟩
      by_contra hnw
      exact disjoint_left.mp hdisj ⟨hwe1, fun hab ↦ hnw (hab.elim (· ▸ ha) (· ▸ hb))⟩ hwcar
    · exact (hE_out_disj e₁ h1 e₂ h2 hne).trans (Finset.coe_subset.mpr Finset.subset_union_right)
  have hG_J_vert_mem : ∀ v ∈ V_in ∪ V_out, ∃ e ∈ E_in ∪ E_out, v ∈ e := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv_in | hv_out
    · obtain ⟨hv3, hvP, hvD⟩ := hV_in_eq ▸ Finset.mem_coe.mpr hv_in
      rcases hDS_eq.subset hvD with hvI | hvJ
      · obtain ⟨e_S, heS, hveS⟩ := P'.graph.vert_mem_edge _ hvP
        have heS_D : e_S ⊆ D_S := (hedge_dich_D e_S heS).resolve_right fun hdisj ↦ by
          have hcl := P'.graph.closure_edge_sdiff_verts heS
          obtain ⟨y, hyI, hye⟩ := _root_.mem_closure_iff.mp (hcl.symm ▸ hveS) I_S hIS_open hvI
          exact disjoint_left.mp hdisj hye (hDS_eq.symm ▸ Or.inl hyI)
        exact ⟨toC e_S, Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨heS, heS_D⟩)), hv3, hveS⟩
      · have hvJ_ℂ : v ∈ J_ℂ := by
          obtain ⟨z, hzJ, hzEq⟩ := hvJ
          have hz : (z : ℂ) = v := congrArg Subtype.val (hψ_inj hzEq)
          exact hz ▸ hzJ
        have hcov_dense : J_ℂ \ (V_in : Set ℂ) ⊆ ⋃ e ∈ E_in ∪ E_out, e := by
          intro w ⟨hwJ, hwnV⟩
          by_cases hwloc : w ∈ toC P'.graph.locus
          · obtain ⟨hw3, hloc⟩ := hwloc
            rw [P'.graph.locus_def] at hloc
            obtain ⟨e_S, heS, hweS⟩ := mem_iUnion₂.mp hloc
            have hw_nv : ψ ⟨w, hw3⟩ ∉ (P'.graph.verts : Set S) := fun hv' ↦
              hwnV (hV_in_eq.symm ▸ ⟨hw3, hv', hDS_eq.symm ▸ Or.inr ⟨⟨w, hw3⟩, hwJ, rfl⟩⟩)
            have heS_D : e_S ⊆ D_S := (hedge_dich_D e_S heS).resolve_right fun hdisj ↦
              disjoint_left.mp hdisj ⟨hweS, hw_nv⟩ (hDS_eq.symm ▸ Or.inr ⟨⟨w, hw3⟩, hwJ, rfl⟩)
            exact mem_iUnion₂.mpr ⟨toC e_S, Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨heS, heS_D⟩)), hw3, hweS⟩
          · obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp (hJ_sdiff_cov ⟨hwJ, hwloc⟩)
            exact mem_iUnion₂.mpr ⟨e, Finset.mem_union_right _ he, hwe⟩
        have hun_cl : IsClosed (⋃ e ∈ E_in ∪ E_out, e) :=
          isClosed_biUnion_finset fun e he ↦ by
            obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := hG_J_edge_arc e he
            exact (isCompact_range γ.continuous).isClosed
        have hv_un : v ∈ ⋃ e ∈ E_in ∪ E_out, e :=
          closure_minimal hcov_dense hun_cl (jordan_subset_closure_sdiff_finset hJ V_in hvJ_ℂ)
        obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp hv_un
        exact ⟨e, he, hve⟩
    · obtain ⟨e, he, hve⟩ := hV_out_inc v hv_out
      exact ⟨e, Finset.mem_union_right _ he, hve⟩
  let G_J : PlanarGraph :=
    { verts := V_in ∪ V_out
      edges := E_in ∪ E_out
      edge_arc := hG_J_edge_arc
      edge_disj := hG_J_edge_disj
      vert_mem_edge := hG_J_vert_mem }
  refine ⟨J_ℂ, P', G_J, hJ, hcb1_in, hfill_ball2, hP'_car, ?_, ?_,
    hcells_disj, hedges_dich, hcell_dich, hedge_dich_D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G_J.locus_def]
    intro w hw
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hw
    rcases Finset.mem_union.mp he with he_in | he_out
    · obtain ⟨e_S, hm, rfl⟩ := Finset.mem_image.mp he_in
      exact hE_in_sub e_S hm hwe
    · obtain ⟨_, _, _, _, _, _, _, _, hsubJ, _, _⟩ := hE_out_arc e he_out
      exact TauCeti.subset_filledHull (hsubJ hwe)
  · intro w hwJ
    by_cases hwloc : w ∈ toC P'.graph.locus
    · by_cases hwV : w ∈ (V_in : Set ℂ)
      · exact G_J.verts_subset_locus (Finset.mem_union_left _ (Finset.mem_coe.mp hwV))
      · obtain ⟨hw3, hloc⟩ := hwloc
        rw [P'.graph.locus_def] at hloc
        obtain ⟨e_S, heS, hweS⟩ := mem_iUnion₂.mp hloc
        have hw_nv : ψ ⟨w, hw3⟩ ∉ (P'.graph.verts : Set S) := fun hv' ↦
          hwV (hV_in_eq.symm ▸ ⟨hw3, hv', hDS_eq.symm ▸ Or.inr ⟨⟨w, hw3⟩, hwJ, rfl⟩⟩)
        have heS_D : e_S ⊆ D_S := (hedge_dich_D e_S heS).resolve_right fun hdisj ↦
          disjoint_left.mp hdisj ⟨hweS, hw_nv⟩ (hDS_eq.symm ▸ Or.inr ⟨⟨w, hw3⟩, hwJ, rfl⟩)
        exact G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨toC e_S, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨heS, heS_D⟩)), hw3, hweS⟩
    · obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp (hJ_sdiff_cov ⟨hwJ, hwloc⟩)
      exact G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, Finset.mem_union_right _ he, hwe⟩
  · intro e he heD
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, heD⟩))
  · intro e he
    rcases Finset.mem_union.mp he with he_in | he_out
    · obtain ⟨e_S, hm, rfl⟩ := Finset.mem_image.mp he_in
      obtain ⟨heS, heD⟩ := Finset.mem_filter.mp hm
      exact Or.inl ⟨e_S, heS, heD, rfl⟩
    · obtain ⟨a, ha, b, hb, _, _, _, _, heJ, _, hdisj⟩ := hE_out_arc e he_out
      refine Or.inr ⟨heJ, disjoint_left.mpr fun w ⟨hwe, hwnv⟩ hwcar ↦
        disjoint_left.mp hdisj ⟨hwe, fun hab ↦ hwnv (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (hab.elim (· ▸ ha) (· ▸ hb))))⟩ hwcar⟩
  · rintro w ⟨hw3, hloc, hwD⟩
    by_cases hwV : ψ ⟨w, hw3⟩ ∈ (P'.graph.verts : Set S)
    · exact G_J.verts_subset_locus (Finset.mem_union_left _ (Finset.mem_coe.mp
        (hV_in_eq.symm ▸ ⟨hw3, hwV, hwD⟩)))
    · rw [P'.graph.locus_def] at hloc
      obtain ⟨e_S, heS, hweS⟩ := mem_iUnion₂.mp hloc
      have heS_D : e_S ⊆ D_S := (hedge_dich_D e_S heS).resolve_right fun hdisj ↦
        disjoint_left.mp hdisj ⟨hweS, hwV⟩ hwD
      exact G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨toC e_S, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨heS, heS_D⟩)), hw3, hweS⟩
  · ext w; constructor
    · rintro ⟨hwV, hwloc⟩
      change w ∈ ((V_in ∪ V_out : Finset ℂ) : Set ℂ) at hwV
      rw [Finset.coe_union] at hwV
      rcases hwV with h1 | h2
      · exact hV_in_eq ▸ h1
      · exact hV_out_car ⟨h2, ⟨hwloc.1, P'.locus_subset_carrier hwloc.2⟩⟩
    · intro hw
      refine ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp (hV_in_eq.symm ▸ hw))),
        hw.1, P'.graph.verts_subset_locus hw.2.1⟩
  · intro w hw
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp (hV_in_eq.symm ▸ hw)))

end Homeomorph.MappingClassGroup
