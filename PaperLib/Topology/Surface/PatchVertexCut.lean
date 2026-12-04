/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.Surface.BorderedSubsurface
public import PaperLib.Topology.SurfaceMappingClass.CubicTruncation
public import PaperLib.Topology.SurfaceMappingClass.SurfaceDiskPatch
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGraphCore
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies

/-!
# Cell Unpinching Along Vertex Neighborhoods in Surface Disk Patches

This module isolates the single-cell planar crosscut geometry used to unpinch boundary vertices of a
finite `SurfaceDiskPatch S`:

- `PaperLib.CompactBorderedSubsurface.surfaceGraphToEmbedded`: converts a `SurfaceGraph S` into an
  `EmbeddedSurfaceGraph S` with the same vertex finset, edge count, and locus.
- `PaperLib.CompactBorderedSubsurface.cell_sdiff_vertexDisk_homeomorph_closedBall`: around any
  boundary vertex `v` on the frontier of a cell `C`, removing a small vertex-crossing Jordan disk
  cuts off a boundary corner of `C` via a crosscut and leaves `C \ intD_v` homeomorphic to a closed
  disk.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Manifold unitInterval

namespace PaperLib

namespace CompactBorderedSubsurface

private lemma closedBall_homeomorph_filledHull_jordan {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J) :
    ∃ ψ : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull J,
      ((fun z : closedBall (0 : ℂ) 1 ↦ (ψ z : ℂ)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
        TauCeti.jordanInside J ∧
      ((fun z : closedBall (0 : ℂ) 1 ↦ (ψ z : ℂ)) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = J := by
  obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let φ : sphere (0 : ℂ) 1 ≃ₜ J := Circle.homeomorphSphere.symm.trans eJ.symm
  obtain ⟨ψ, hψS, hψB⟩ := TauCeti.exists_homeomorph_closedBall_filledHull_of_boundary hJ φ
  refine ⟨ψ, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact TauCeti.mem_jordanInside_iff.mpr ((hψB z).mp hz)
    · intro hw
      have hw' := TauCeti.mem_jordanInside_iff.mp hw
      let z : closedBall (0 : ℂ) 1 := ψ.symm ⟨w, hw'.1⟩
      have hz_eq : (ψ z : ℂ) = w := congrArg Subtype.val (ψ.apply_symm_apply ⟨w, hw'.1⟩)
      exact ⟨z, (hψB z).mpr (hz_eq.symm ▸ hw'), hz_eq⟩
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z = ⟨z.1, sphere_subset_closedBall hz⟩ := rfl
      change (ψ z : ℂ) ∈ J
      rw [hz', hψS ⟨z.1, hz⟩]; exact (φ ⟨z.1, hz⟩).2
    · intro hw
      let u : sphere (0 : ℂ) 1 := φ.symm ⟨w, hw⟩
      refine ⟨⟨u.1, sphere_subset_closedBall u.2⟩, u.2, ?_⟩
      change (ψ ⟨u.1, sphere_subset_closedBall u.2⟩ : ℂ) = w
      rw [hψS u]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)

private lemma filledHull_sphere_zero_eq (r : ℝ) (hr : 0 ≤ r) :
    TauCeti.filledHull (sphere (0 : ℂ) r) = closedBall (0 : ℂ) r := by
  rw [← TauCeti.jordanInside_union_self, TauCeti.jordanInside_sphere (0 : ℂ) hr, ball_union_sphere]

private lemma filledHull_subset_ball_one {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_ball : J ⊆ ball (0 : ℂ) 1) : TauCeti.filledHull J ⊆ ball (0 : ℂ) 1 := by
  obtain ⟨w, hwJ, hmax⟩ := hJ.isCompact.exists_isMaxOn hJ.nonempty continuous_norm.continuousOn
  have hr : ‖w‖ < 1 := mem_ball_zero_iff.mp (hJ_ball hwJ)
  have hsub : J ⊆ TauCeti.filledHull (sphere (0 : ℂ) ‖w‖) := by
    rw [filledHull_sphere_zero_eq ‖w‖ (norm_nonneg w)]
    exact fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)
  have hmono : TauCeti.filledHull J ⊆ TauCeti.filledHull (sphere (0 : ℂ) ‖w‖) := by
    rw [← TauCeti.filledHull_filledHull (sphere (0 : ℂ) ‖w‖)]
    exact TauCeti.filledHull_mono hsub
  rw [filledHull_sphere_zero_eq ‖w‖ (norm_nonneg w)] at hmono
  exact hmono.trans (closedBall_subset_ball hr)

/-- Convert a finite topological `SurfaceGraph S` into a `TopologicalSpace.EmbeddedSurfaceGraph S`
with identical vertex finset, edge count, and locus. -/
def surfaceGraphToEmbedded {S : Type*} [TopologicalSpace S]
    (G : Homeomorph.MappingClassGroup.SurfaceGraph S) :
    { Ge : TopologicalSpace.EmbeddedSurfaceGraph S //
      Ge.verts = G.verts ∧
      Ge.numEdges = G.edges.card ∧
      Ge.carrier = G.locus ∧
      ∃ eIso : Fin Ge.numEdges ≃ G.edges,
        ∀ i : Fin Ge.numEdges, range (Ge.edge i) = (eIso i).1 } := by
  classical
  let eIso : Fin G.edges.card ≃ G.edges := (G.edges.equivFin).symm
  have hArc : ∀ i : Fin G.edges.card, ∃ a ∈ G.verts, ∃ b ∈ G.verts, a ≠ b ∧
      ∃ γ : Path a b, Function.Injective γ ∧ range γ = (eIso i).1 ∧
        (eIso i).1 ∩ (G.verts : Set S) = {a, b} :=
    fun i ↦ G.edge_arc (eIso i).1 (eIso i).2
  choose a haV b hbV hab γ hγ_inj hγ_r hγV using hArc
  let Ge : TopologicalSpace.EmbeddedSurfaceGraph S :=
    { verts := G.verts
      numEdges := G.edges.card
      edge := fun i ↦ (γ i).toContinuousMap
      edge_injective := hγ_inj
      edge_endpoints := fun i ↦ ⟨by
        change γ i 0 ∈ G.verts; rw [(γ i).source]; exact haV i, by
        change γ i 1 ∈ G.verts; rw [(γ i).target]; exact hbV i⟩
      edge_open_disjoint_verts := fun i t ht hmem ↦ by
        have h1 : γ i t ∈ (eIso i).1 ∩ (G.verts : Set S) := ⟨hγ_r i ▸ mem_range_self t, hmem⟩
        rw [hγV i] at h1
        rcases h1 with h1 | h1
        · exact ht.1.ne' (hγ_inj i (h1.trans (γ i).source.symm))
        · exact ht.2.ne (hγ_inj i (h1.trans (γ i).target.symm))
      edge_open_disjoint_edge := fun i₁ i₂ hne t₁ ht₁ t₂ heq ↦ by
        have hneE : (eIso i₁).1 ≠ (eIso i₂).1 := fun h ↦ hne (eIso.injective (Subtype.ext h))
        have hmemV : γ i₁ t₁ ∈ (G.verts : Set S) := by
          refine G.edge_disj _ (eIso i₁).2 _ (eIso i₂).2 hneE ⟨?_, ?_⟩
          · rw [← hγ_r i₁]; exact mem_range_self t₁
          · rw [← hγ_r i₂]; exact ⟨t₂, heq.symm⟩
        have h1 : γ i₁ t₁ ∈ (eIso i₁).1 ∩ (G.verts : Set S) := ⟨hγ_r i₁ ▸ mem_range_self t₁, hmemV⟩
        rw [hγV i₁] at h1
        rcases h1 with h1 | h1
        · exact ht₁.1.ne' (hγ_inj i₁ (h1.trans (γ i₁).source.symm))
        · exact ht₁.2.ne (hγ_inj i₁ (h1.trans (γ i₁).target.symm)) }
  refine ⟨Ge, rfl, rfl, ?_, eIso, fun i ↦ hγ_r i⟩
  ext x
  rw [Ge.mem_carrier_iff, G.mem_locus_iff]
  dsimp only [Ge]
  simp only [mem_range]
  constructor
  · rintro (hx | ⟨i, t, rfl⟩)
    · obtain ⟨e, he, hxe⟩ := G.vert_mem_edge x hx; exact ⟨e, he, hxe⟩
    · refine ⟨(eIso i).1, (eIso i).2, ?_⟩; rw [← hγ_r i]; exact mem_range_self t
  · rintro ⟨e, he, hxe⟩
    right
    refine ⟨eIso.symm ⟨e, he⟩, ?_⟩
    have hreq : range (γ (eIso.symm ⟨e, he⟩)) = e := by
      rw [hγ_r (eIso.symm ⟨e, he⟩), Equiv.apply_symm_apply]
    obtain ⟨t, ht⟩ := hreq.symm ▸ hxe
    exact ⟨t, ht⟩

private lemma frontier_cell_eq_biUnion_edges {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells) :
    frontier C = ⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e := by
  classical
  obtain ⟨eC, -, hSph, hfront_sub, hdich, -, -⟩ := P.cell_disk C hC
  let F : Finset S := P.graph.verts
  have hdense : closure (frontier C \ (F : Set S)) = frontier C := by
    refine Subset.antisymm (closure_minimal sdiff_subset isClosed_frontier) ?_
    intro x hx
    rw [mem_closure_iff_nhds]
    intro U hU
    have hx' : x ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
        {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} := hSph.symm ▸ hx
    obtain ⟨z₀, hz₀_sph, hz₀_eq⟩ := hx'
    let g : sphere (0 : ℂ) 1 → S := fun u ↦ (eC ⟨u.1, sphere_subset_closedBall u.2⟩ : S)
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (eC.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val fun u ↦ sphere_subset_closedBall u.2))
    have hgx : g ⟨z₀.1, hz₀_sph⟩ = x := hz₀_eq
    have hU_pre : g ⁻¹' U ∈ 𝓝 (⟨z₀.1, hz₀_sph⟩ : sphere (0 : ℂ) 1) :=
      hg_cont.continuousAt.preimage_mem_nhds (hgx.symm ▸ hU)
    obtain ⟨O, hOU, hO_open, hz₀_O⟩ := _root_.mem_nhds_iff.mp hU_pre
    have h_inf : O.Infinite := by
      let expS : ℝ → sphere (0 : ℂ) 1 := fun θ ↦
        ⟨z₀.1 * Complex.exp ((θ : ℂ) * Complex.I), by
          rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp hz₀_sph, one_mul,
            Complex.norm_exp_ofReal_mul_I]⟩
      have hexpS_cont : Continuous expS := Continuous.subtype_mk
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))) fun θ ↦ by
          rw [mem_sphere_zero_iff_norm]
          change ‖z₀.1 * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1
          rw [norm_mul, mem_sphere_zero_iff_norm.mp hz₀_sph, one_mul,
            Complex.norm_exp_ofReal_mul_I]
      have hexpS_nhd : expS ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
        hexpS_cont.continuousAt.preimage_mem_nhds (hO_open.mem_nhds (by simpa [expS] using hz₀_O))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hexpS_nhd
      let δ' : ℝ := min (δ / 2) (Real.pi / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
      have himg_inf : (expS '' Ioo 0 δ').Infinite := by
        refine (Set.Ioo_infinite hδ'_pos).image ?_
        intro a ha b hb hab
        have hz0_ne : z₀.1 ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz₀_sph]; exact one_ne_zero)
        have h1 : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) :=
          mul_left_cancel₀ hz0_ne (congrArg Subtype.val hab)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
        have h_im := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, zero_add, Complex.intCast_re,
          Complex.intCast_im, Complex.mul_re, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h_im
        have hdiff : |a - b| < 2 * Real.pi := by
          have : δ' ≤ Real.pi / 2 := min_le_right _ _
          rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
        have hk0 : k = 0 := by
          by_contra hne
          have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h_eq_pi : a - b = 2 * (k : ℝ) * Real.pi := by linarith
          have hpi : |a - b| = 2 * |(k : ℝ)| * Real.pi := by
            rw [h_eq_pi, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at h_im
        exact h_im
      exact himg_inf.mono (image_subset_iff.mpr fun t ht ↦ hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (half_lt_self hδ_pos).le)))
    have h_nonfin : ¬ (g '' O ⊆ (F : Set S)) := fun hsub ↦ by
      have h_inj : InjOn g O := fun a _ b _ hab ↦ by
        apply Subtype.ext
        exact congrArg (fun z : closedBall (0 : ℂ) 1 ↦ z.1) (eC.injective (Subtype.ext hab))
      exact h_inf (F.finite_toSet.subset hsub |>.of_finite_image h_inj)
    obtain ⟨y, ⟨u, huO, rfl⟩, hyF⟩ := not_subset.mp h_nonfin
    refine ⟨g u, hOU huO, ?_, hyF⟩
    rw [← hSph]
    exact ⟨⟨u.1, sphere_subset_closedBall u.2⟩, u.2, rfl⟩
  have h_eq : (⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e) =
      ⋃ e ∈ P.graph.edges.filter (· ⊆ frontier C), e := by
    ext z; simp only [mem_iUnion, Finset.mem_filter, exists_prop]; tauto
  have hclosed_rhs : IsClosed (⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e) := by
    rw [h_eq]
    exact (P.graph.edges.filter (· ⊆ frontier C)).finite_toSet.isClosed_biUnion fun _ he ↦
      P.graph.isClosed_edge (Finset.mem_filter.mp he).1
  have hsub_diff : frontier C \ (F : Set S) ⊆
      ⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e := by
    rintro x ⟨hx, hxF⟩
    obtain ⟨e, he, hxe⟩ := P.graph.mem_locus_iff.mp (hfront_sub hx)
    rcases hdich e he with he_sub | hdisj
    · exact mem_iUnion₂.mpr ⟨e, he, mem_iUnion.mpr ⟨he_sub, hxe⟩⟩
    · exfalso; exact Set.disjoint_left.mp hdisj ⟨hxe, hxF⟩ hx
  refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ ↦ iUnion_subset fun heC ↦ heC)
  calc frontier C = closure (frontier C \ (F : Set S)) := hdense.symm
    _ ⊆ ⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e := closure_minimal hsub_diff hclosed_rhs

private lemma sphere_stereographic_openEmbedding (z₀ : sphere (0 : ℂ) 1) :
    ∃ η : ℝ → sphere (0 : ℂ) 1,
      IsOpenEmbedding η ∧ η 0 = z₀ ∧
      Set.range η = ({w : sphere (0 : ℂ) 1 | w.1 ≠ -z₀.1} : Set (sphere (0 : ℂ) 1)) := by
  have h_norm1 : ∀ t : ℝ,
      z₀.1 * ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) +
        (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp z₀.2, one_mul,
      Complex.norm_eq_sqrt_sq_add_sq]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
      field_simp [hpos.ne']; ring
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [hsq, Real.sqrt_one]
  let st : ℝ → sphere (0 : ℂ) 1 := fun t ↦ ⟨_, h_norm1 t⟩
  have hz₀_ne : z₀.1 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z₀.2]; exact one_ne_zero)
  have hst_cont : Continuous st := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) h_norm1
    have hpos : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
    exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_id.pow 2)).div
          (continuous_const.add (continuous_id.pow 2)) hpos)).add
      ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div
          (continuous_const.add (continuous_id.pow 2)) hpos)).mul continuous_const)
  let U : Set (sphere (0 : ℂ) 1) := {w | w.1 ≠ -z₀.1}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
  let invSt : U → ℝ := fun w ↦ (w.1.1 / z₀.1).im / (1 + (w.1.1 / z₀.1).re)
  have hden_pos : ∀ w : U, 0 < 1 + (w.1.1 / z₀.1).re := fun w ↦ by
    let u := w.1.1 / z₀.1
    have hu_norm : ‖u‖ = 1 := by
      simp [u, mem_sphere_zero_iff_norm.mp w.1.2, mem_sphere_zero_iff_norm.mp z₀.2]
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu_norm
      rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
      exact this
    have hu_re : -1 ≤ u.re := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    rcases eq_or_lt_of_le hu_re with heq | hlt
    · exfalso
      have him0 : u.im = 0 := by nlinarith [sq_nonneg u.im]
      have hu_neg1 : u = -1 := Complex.ext heq.symm (by simpa using him0)
      apply w.2
      calc w.1.1 = u * z₀.1 := (div_mul_cancel₀ _ hz₀_ne).symm
        _ = -z₀.1 := by rw [hu_neg1, neg_one_mul]
    · linarith
  have hst_mem : ∀ t : ℝ, st t ∈ U := fun t h ↦ by
    have h1 := mul_left_cancel₀ hz₀_ne (h.trans (mul_neg_one z₀.1).symm)
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
      Complex.one_re] at hre
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [div_eq_iff hpos.ne'] at hre
    nlinarith [sq_nonneg t]
  let e : ℝ ≃ₜ U :=
    { toFun := fun t ↦ ⟨st t, hst_mem t⟩
      invFun := invSt
      left_inv := fun t ↦ by
        dsimp only [invSt, st]
        rw [mul_div_cancel_left₀ _ hz₀_ne]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, Complex.add_re,
          Complex.mul_re, sub_zero]
        have hpos : 0 < 1 + t ^ 2 := by positivity
        field_simp [hpos.ne']; ring
      right_inv := fun w ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [st, invSt]
        let u := w.1.1 / z₀.1
        have hu_norm : ‖u‖ = 1 := by
          simp [u, mem_sphere_zero_iff_norm.mp w.1.2, mem_sphere_zero_iff_norm.mp z₀.2]
        have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu_norm
          rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
          exact this
        have hden : 1 + u.re ≠ 0 := (hden_pos w).ne'
        have hden2 : 1 + (u.im / (1 + u.re)) ^ 2 = 2 / (1 + u.re) := by
          field_simp [hden]; linarith
        have hu_eq : ((((1 - (u.im / (1 + u.re)) ^ 2) / (1 + (u.im / (1 + u.re)) ^ 2) : ℝ) : ℂ) +
            (((2 * (u.im / (1 + u.re))) / (1 + (u.im / (1 + u.re)) ^ 2) : ℝ) : ℂ) * Complex.I) =
            u := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            rw [hden2]; field_simp [hden]; linarith
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
            rw [hden2]; field_simp [hden]
        rw [hu_eq, mul_div_cancel₀ _ hz₀_ne]
      continuous_toFun := Continuous.subtype_mk hst_cont hst_mem
      continuous_invFun := by
        have hcont_u : Continuous (fun w : U ↦ w.1.1 / z₀.1) :=
          (continuous_subtype_val.comp continuous_subtype_val).div_const _
        exact (Complex.continuous_im.comp hcont_u).div
          (continuous_const.add (Complex.continuous_re.comp hcont_u))
          (fun w ↦ (hden_pos w).ne') }
  refine ⟨st, hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, ?_⟩
  · apply Subtype.ext; simp [st]
  · ext w; constructor
    · rintro ⟨t, rfl⟩; exact hst_mem t
    · intro hw; exact ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩

private lemma closure_image_jordanInside_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    (f : closedBall (0 : ℂ) 1 → S) (hf : Continuous f) {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_sub : TauCeti.filledHull J ⊆ closedBall (0 : ℂ) 1) :
    closure (f '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside J}) =
      f '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.filledHull J} := by
  have him_int : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
      {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ TauCeti.jordanInside J} = TauCeti.jordanInside J := by
    ext z
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu,
      fun hz ↦ ⟨⟨z, hJ_sub (TauCeti.jordanInside_subset_filledHull _ hz)⟩, hz, rfl⟩⟩
  have hcl_cb : closure {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ TauCeti.jordanInside J} =
      {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ TauCeti.filledHull J} := by
    ext w
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, him_int,
      hJ.closure_jordanInside]
    rfl
  have hcomp : IsCompact {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ TauCeti.filledHull J} :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      have him : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
          {w : closedBall (0 : ℂ) 1 | (w : ℂ) ∈ TauCeti.filledHull J} = TauCeti.filledHull J := by
        ext z; exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hz ↦ ⟨⟨z, hJ_sub hz⟩, hz, rfl⟩⟩
      rw [him]; exact hJ.isCompact_filledHull)
  refine Subset.antisymm (closure_minimal
    (fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ ⟨z, TauCeti.jordanInside_subset_filledHull _ hz, rfl⟩)
    (hcomp.image hf).isClosed) ?_
  rw [← hcl_cb]; exact image_closure_subset_closure_image hf

private lemma jordanInside_crosscut_subset_ball {q₁ q₂ : ℂ} {δ_a δ_b γ : Path q₁ q₂}
    (hSph : range δ_a ∪ range δ_b = sphere (0 : ℂ) 1)
    (hFHU : TauCeti.filledHull (range δ_a ∪ range γ) ∪
      TauCeti.filledHull (range δ_b ∪ range γ) = closedBall (0 : ℂ) 1)
    (hFHI : TauCeti.filledHull (range δ_a ∪ range γ) ∩
      TauCeti.filledHull (range δ_b ∪ range γ) = range γ) :
    TauCeti.jordanInside (range δ_a ∪ range γ) ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
  have hz' := TauCeti.mem_jordanInside_iff.mp hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := hFHU ▸ Or.inl hz'.1
  rcases (mem_closedBall_zero_iff.mp hzc).lt_or_eq with hlt | heq
  · exact mem_ball_zero_iff.mpr hlt
  · exfalso
    have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
    rw [← hSph] at hzs
    rcases hzs with hz1 | hz2
    · exact hz'.2 (Or.inl hz1)
    · exact hz'.2 (Or.inr (hFHI ▸ ⟨hz'.1, TauCeti.subset_filledHull (Or.inl hz2)⟩))

private lemma isOpen_image_disk_subset {S : Type*} [TopologicalSpace S] {D intD : Set S}
    (e : closedBall (0 : ℂ) 1 ≃ₜ D) (hintD_open : IsOpen intD)
    (h_ball : ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
      intD)
    {A : Set ℂ} (hA_open : IsOpen A) (hA_sub : A ⊆ ball (0 : ℂ) 1) :
    IsOpen ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ A}) := by
  let U_b : Set (closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∈ A}
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp
    (e.isOpenMap U_b (hA_open.preimage continuous_subtype_val))
  have h_sub_D : ∀ y ∈ intD, y ∈ D := fun y hy ↦ by
    rw [← h_ball] at hy; obtain ⟨z, _, rfl⟩ := hy; exact (e z).2
  have heq_O : (fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ A} = O ∩ intD := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzO : (e z : S) ∈ O := by
        change e z ∈ (Subtype.val : D → S) ⁻¹' O; rw [hO_eq]; exact ⟨z, hz, rfl⟩
      exact ⟨hzO, h_ball ▸ ⟨z, hA_sub hz, rfl⟩⟩
    · rintro ⟨hyO, hy_intD⟩
      have hy' : (⟨y, h_sub_D y hy_intD⟩ : D) ∈ (Subtype.val : D → S) ⁻¹' O := hyO
      rw [hO_eq] at hy'
      obtain ⟨z, hzU, hze⟩ := hy'
      exact ⟨z, hzU, congrArg Subtype.val hze⟩
  exact heq_O ▸ hO_open.inter hintD_open

private lemma crosscut_image_sdiff_eq {S : Type*} [TopologicalSpace S]
    {D intD : Set S} (e : closedBall (0 : ℂ) 1 ≃ₜ D) {p₁ p₂ : S} (hp₁ : p₁ ∈ D) (hp₂ : p₂ ∈ D)
    {cc : Path p₁ p₂} (hcc_mem : ∀ u, cc u ∈ D)
    {q₁ q₂ : ℂ} (_ : q₁ = (e.symm ⟨p₁, hp₁⟩).1) (_ : q₂ = (e.symm ⟨p₂, hp₂⟩).1)
    {γ : Path q₁ q₂} (hγ_eq : ∀ u, γ u = (e.symm ⟨cc u, hcc_mem u⟩).1)
    (hγ_int : γ '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1)
    {δ₁ δ₂ : Path q₁ q₂} (hTr : TauCeti.IsThetaTriad δ₁ γ δ₂)
    (hSph : range δ₁ ∪ range δ₂ = sphere (0 : ℂ) 1)
    (h_ball : ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
      intD) :
    intD \ range cc =
      ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ₁ ∪ range γ)}) ∪
      ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ₂ ∪ range γ)}) := by
  have hsub := hTr.inside_sdiff_range_eq_union_of_crosscut (by
    rw [hSph, filledHull_sphere_zero_eq 1 zero_le_one, closedBall_sdiff_sphere]; exact hγ_int)
  rw [hSph, filledHull_sphere_zero_eq 1 zero_le_one, closedBall_sdiff_sphere,
    ← TauCeti.jordanInside_def, ← TauCeti.jordanInside_def] at hsub
  have h_eγ : ∀ u, (e ⟨γ u, (hγ_eq u ▸ (e.symm ⟨cc u, hcc_mem u⟩).2)⟩ : S) = cc u := fun u ↦ by
    have h_z : (⟨γ u, (hγ_eq u ▸ (e.symm ⟨cc u, hcc_mem u⟩).2)⟩ : closedBall (0 : ℂ) 1) =
        e.symm ⟨cc u, hcc_mem u⟩ := Subtype.ext (hγ_eq u)
    rw [h_z]; exact congrArg Subtype.val (e.apply_symm_apply ⟨cc u, hcc_mem u⟩)
  ext y; constructor
  · rintro ⟨hyD, hycc⟩
    rw [← h_ball] at hyD; obtain ⟨z, hz, rfl⟩ := hyD
    have hz_nγ : z.1 ∉ range γ := fun ⟨u, hu⟩ ↦ hycc ⟨u, by
      have h_z : z = ⟨γ u, (hγ_eq u ▸ (e.symm ⟨cc u, hcc_mem u⟩).2)⟩ := Subtype.ext hu.symm
      change cc u = (e z : S)
      rw [h_z]; exact (h_eγ u).symm⟩
    have hz_mem : z.1 ∈ ball (0 : ℂ) 1 \ range γ := ⟨hz, hz_nγ⟩
    rw [hsub] at hz_mem
    rcases hz_mem with h1 | h2
    · exact Or.inl ⟨z, h1, rfl⟩
    · exact Or.inr ⟨z, h2, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · have h1 : z.1 ∈ ball (0 : ℂ) 1 \ range γ := by rw [hsub]; exact Or.inl hz
      exact ⟨h_ball ▸ ⟨z, h1.1, rfl⟩, fun ⟨u, hu⟩ ↦
        h1.2 ⟨u, (hγ_eq u).trans (congrArg Subtype.val
          (e.symm_apply_eq.mpr (Subtype.ext (by exact hu))))⟩⟩
    · have h2 : z.1 ∈ ball (0 : ℂ) 1 \ range γ := by rw [hsub]; exact Or.inr hz
      exact ⟨h_ball ▸ ⟨z, h2.1, rfl⟩, fun ⟨u, hu⟩ ↦
        h2.2 ⟨u, (hγ_eq u).trans (congrArg Subtype.val
          (e.symm_apply_eq.mpr (Subtype.ext (by exact hu))))⟩⟩

private lemma isPreconnected_image_jordanInside {S : Type*} [TopologicalSpace S]
    (f : closedBall (0 : ℂ) 1 → S) (hf : Continuous f) {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_sub : TauCeti.filledHull J ⊆ closedBall (0 : ℂ) 1) :
    IsPreconnected (f '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside J}) := by
  have him : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
      {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside J} = TauCeti.jordanInside J := by
    ext w
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz,
      fun hw ↦ ⟨⟨w, hJ_sub (TauCeti.jordanInside_subset_filledHull _ hw)⟩, hw, rfl⟩⟩
  have hpre : IsPreconnected ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ''
      {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside J}) := by
    rw [him]; exact hJ.isConnected_jordanInside.isPreconnected
  exact (Topology.IsEmbedding.subtypeVal.isPreconnected_image.mp hpre).image f hf.continuousOn

private lemma two_incident_edges_frontier_cell {S : Type*} [TopologicalSpace S] [T2Space S]
    [DecidableEq S] (P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S)
    {C : Set S} (hC : C ∈ P.cells)
    (Ge : TopologicalSpace.EmbeddedSurfaceGraph S)
    (hGe_verts : Ge.verts = P.graph.verts)
    (hGe_bi : (⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e) =
      ⋃ (i : Fin Ge.numEdges) (_ : range (Ge.edge i) ⊆ frontier C), range (Ge.edge i))
    {v : S} (hv : v ∈ P.graph.verts) (hvC : v ∈ frontier C) :
    ∃ (i₁ i₂ : Fin Ge.numEdges) (_ : i₁ ∈ Ge.incEdges v) (_ : i₂ ∈ Ge.incEdges v),
      i₁ ≠ i₂ ∧ range (Ge.edge i₁) ⊆ frontier C ∧ range (Ge.edge i₂) ⊆ frontier C ∧
      ∀ i ∈ Ge.incEdges v, range (Ge.edge i) ⊆ frontier C → i = i₁ ∨ i = i₂ := by
  classical
  obtain ⟨eC, -, hSph, -, -, -, -⟩ := P.cell_disk C hC
  have hv_sph : ∃ z₀ : sphere (0 : ℂ) 1,
      (eC ⟨z₀.1, sphere_subset_closedBall z₀.2⟩ : S) = v := by
    have hv' : v ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
        {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} := hSph.symm ▸ hvC
    obtain ⟨z, hz, hzv⟩ := hv'
    exact ⟨⟨z.1, hz⟩, hzv⟩
  obtain ⟨z₀, hz₀⟩ := hv_sph
  obtain ⟨ηS, hηS_emb, hηS0, _⟩ := sphere_stereographic_openEmbedding z₀
  have h_inv_sph : ∀ y : frontier C,
      (eC.symm ⟨y.1, frontier_subset_closure.trans_eq
        (P.isClosed_cell hC).closure_eq y.2⟩).1 ∈ sphere (0 : ℂ) 1 := fun y ↦ by
    have hy' : y.1 ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
        {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} := hSph.symm ▸ y.2
    obtain ⟨w, hw, hw_eq⟩ := hy'
    have hzw : eC.symm ⟨y.1, frontier_subset_closure.trans_eq
        (P.isClosed_cell hC).closure_eq y.2⟩ = w :=
      eC.injective (Subtype.ext ((congrArg Subtype.val (eC.apply_symm_apply _)).trans hw_eq.symm))
    change (eC.symm _).1 ∈ sphere (0 : ℂ) 1; rw [hzw]; exact hw
  let φ_fr : sphere (0 : ℂ) 1 ≃ₜ frontier C :=
    { toFun := fun u ↦ ⟨(eC ⟨u.1, sphere_subset_closedBall u.2⟩ : S), by
        rw [← hSph]; exact ⟨⟨u.1, sphere_subset_closedBall u.2⟩, u.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(eC.symm ⟨y.1, frontier_subset_closure.trans_eq
          (P.isClosed_cell hC).closure_eq y.2⟩).1, h_inv_sph y⟩
      left_inv := fun u ↦ Subtype.ext <| by
        change (eC.symm ⟨(eC ⟨u.1, sphere_subset_closedBall u.2⟩ : S), _⟩ : ℂ) = u.1
        have heq : (⟨(eC ⟨u.1, sphere_subset_closedBall u.2⟩ : S),
            (eC ⟨u.1, sphere_subset_closedBall u.2⟩).2⟩ : C) =
            eC ⟨u.1, sphere_subset_closedBall u.2⟩ := rfl
        rw [heq, eC.symm_apply_apply]
      right_inv := fun y ↦ Subtype.ext <| by
        change (eC ⟨(eC.symm ⟨y.1, _⟩ : ℂ), _⟩ : S) = y.1
        exact congrArg Subtype.val (eC.apply_symm_apply _)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (eC.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val fun u ↦ sphere_subset_closedBall u.2)))
        fun u ↦ by
          rw [← hSph]; exact ⟨⟨u.1, sphere_subset_closedBall u.2⟩, u.2, rfl⟩
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (eC.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val fun y ↦
            frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq y.2))) h_inv_sph }
  let η_sub : ℝ → frontier C := fun t ↦ φ_fr (ηS t)
  have hη_emb : IsOpenEmbedding η_sub := φ_fr.isOpenEmbedding.comp hηS_emb
  let η : ℝ → S := fun t ↦ (η_sub t).1
  have hη_inj : Function.Injective η := fun _ _ h ↦ hη_emb.injective (Subtype.ext h)
  have hη0 : η 0 = v := by dsimp [η, η_sub, φ_fr]; rw [hηS0]; exact hz₀
  let F_other : Set S :=
    ((Ge.verts.erase v : Finset S) : Set S) ∪
      ⋃ i ∈ Finset.univ.filter (fun i : Fin Ge.numEdges ↦ i ∉ Ge.incEdges v), range (Ge.edge i)
  have hF_closed : IsClosed F_other :=
    (Finset.finite_toSet _).isClosed.union
      ((Finset.univ.filter _).finite_toSet.isClosed_biUnion fun i _ ↦
        (isCompact_range (Ge.edge i).continuous).isClosed)
  have hv_not_F : v ∉ F_other := by
    rintro (hv_er | h_union)
    · exact (Finset.mem_erase.mp hv_er).1 rfl
    · obtain ⟨i, hi, t, hti⟩ := mem_iUnion₂.mp h_union
      have hi_not := (Finset.mem_filter.mp hi).2
      by_cases ht0 : t = 0
      · exact hi_not ((Ge.mem_incEdges_iff v i).mpr (Or.inl (ht0 ▸ hti)))
      · by_cases ht1 : t = 1
        · exact hi_not ((Ge.mem_incEdges_iff v i).mpr (Or.inr (ht1 ▸ hti)))
        · exact Ge.edge_open_disjoint_verts i t
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
            (hti.symm ▸ (hGe_verts.symm ▸ hv))
  have hη_nhd : η_sub ⁻¹' (Subtype.val ⁻¹' F_otherᶜ) ∈ 𝓝 (0 : ℝ) :=
    hη_emb.continuous.continuousAt.preimage_mem_nhds
      ((hF_closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (by change (η_sub 0).1 ∉ F_other; change η 0 ∉ F_other; rw [hη0]; exact hv_not_F))
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhds_iff.mp hη_nhd
  let I_fr : Finset (Fin Ge.numEdges) :=
    Finset.univ.filter fun i ↦ i ∈ Ge.incEdges v ∧ range (Ge.edge i) ⊆ frontier C
  let ph_η := hη_emb.toOpenPartialHomeomorph η_sub
  let invη : frontier C → ℝ := ph_η.symm
  have h_branch : ∀ i : I_fr, ∃ (δᵢ : ℝ) (_ : 0 < δᵢ) (_ : δᵢ ≤ 1) (sgn : Bool),
      (∀ t : I, t.1 < δᵢ → Ge.orientFrom v i.1 t ∈ η '' Ioo (-ε₀) ε₀) ∧
      (∀ s ∈ Ioo (0 : ℝ) δᵢ, ∃ hs : s ∈ I,
        let r := invη ⟨Ge.orientFrom v i.1 ⟨s, hs⟩, (Finset.mem_filter.mp i.2).2.2
          (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩
        (if sgn then 0 < r else r < 0) ∧ η r = Ge.orientFrom v i.1 ⟨s, hs⟩) := fun i ↦ by
    have hi_inc : i.1 ∈ Ge.incEdges v := (Finset.mem_filter.mp i.2).2.1
    have hi_sub : range (Ge.edge i.1) ⊆ frontier C := (Finset.mem_filter.mp i.2).2.2
    let γ : I → frontier C := fun t ↦ ⟨Ge.orientFrom v i.1 t,
      hi_sub (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self t)⟩
    have hγ_cont : Continuous γ := Continuous.subtype_mk (Ge.orientFrom v i.1).continuous fun t ↦
      hi_sub (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self t)
    have hγ0_mem : γ 0 ∈ η_sub '' Ioo (-ε₀) ε₀ := by
      refine ⟨0, ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩, Subtype.ext ?_⟩
      change η 0 = Ge.orientFrom v i.1 0
      rw [hη0, Ge.orientFrom_zero hi_inc]
    have hγ_nhd : γ ⁻¹' (η_sub '' Ioo (-ε₀) ε₀) ∈ 𝓝 (0 : I) :=
      hγ_cont.continuousAt.preimage_mem_nhds
        ((hη_emb.isOpenMap _ isOpen_Ioo).mem_nhds hγ0_mem)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hγ_nhd
    let δᵢ : ℝ := min (δ / 2) 1
    have hδᵢ_pos : 0 < δᵢ := lt_min (half_pos hδ_pos) one_pos
    have hδᵢ_le : δᵢ ≤ 1 := min_le_right _ _
    have h_in_U : ∀ t : I, t.1 < δᵢ → γ t ∈ η_sub '' Ioo (-ε₀) ε₀ := fun t ht ↦ hδ_ball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show (0 : I).1 = 0 from rfl,
        sub_zero, abs_of_nonneg t.2.1]
      exact lt_of_lt_of_le ht ((min_le_left _ _).trans (half_lt_self hδ_pos).le))
    let τ : Ico (0 : ℝ) δᵢ → ℝ := fun s ↦
      invη (γ ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩)
    have hτ_cont : Continuous τ := ph_η.continuousOn_invFun.comp_continuous
      (hγ_cont.comp (Continuous.subtype_mk continuous_subtype_val fun s ↦
        ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩)) fun s ↦ by
        obtain ⟨r, -, hr⟩ := h_in_U ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩ s.2.2
        rw [hη_emb.toOpenPartialHomeomorph_target]
        exact ⟨r, hr⟩
    have hτ_eq : ∀ s : Ico (0 : ℝ) δᵢ,
        η (τ s) = Ge.orientFrom v i.1 ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩ := fun s ↦ by
      obtain ⟨r, -, hr⟩ := h_in_U ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩ s.2.2
      have h_mem_t : γ ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩ ∈ ph_η.target := by
        rw [hη_emb.toOpenPartialHomeomorph_target]; exact ⟨r, hr⟩
      have h1 : invη (γ ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩) = r := by
        apply hη_emb.injective
        change ph_η (ph_η.symm _) = η_sub r
        rw [ph_η.right_inv h_mem_t, hr]
      change (η_sub (τ s)).1 = _; dsimp [τ]; rw [h1]; exact congrArg Subtype.val hr
    have hτ_ne0 : ∀ s : Ico (0 : ℝ) δᵢ, 0 < s.1 → τ s ≠ 0 := fun s hs h0 ↦ by
      have h1 : Ge.orientFrom v i.1 ⟨s.1, ⟨s.2.1, s.2.2.le.trans hδᵢ_le⟩⟩ =
          Ge.orientFrom v i.1 0 := by rw [← hτ_eq s, h0, hη0, Ge.orientFrom_zero hi_inc]
      exact hs.ne' (congrArg Subtype.val (Ge.orientFrom_injective v i.1 h1))
    have hIoo_conn : IsPreconnected {s : Ico (0 : ℝ) δᵢ | 0 < s.1} := by
      have him : (Subtype.val : Ico (0 : ℝ) δᵢ → ℝ) ''
          {s : Ico (0 : ℝ) δᵢ | 0 < s.1} = Ioo 0 δᵢ := by
        ext r; constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨hs, s.2.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨r, ⟨h1.le, h2⟩⟩, h1, rfl⟩
      exact Topology.IsEmbedding.subtypeVal.isPreconnected_image.mp
        (him ▸ (convex_Ioo 0 δᵢ).isPreconnected)
    have h_dich : (∀ s : Ico (0 : ℝ) δᵢ, 0 < s.1 → 0 < τ s) ∨
        (∀ s : Ico (0 : ℝ) δᵢ, 0 < s.1 → τ s < 0) := by
      have h_cov : τ '' {s : Ico (0 : ℝ) δᵢ | 0 < s.1} ⊆ Ioi 0 ∪ Iio 0 := by
        rw [Set.image_subset_iff]
        intro s hs
        rcases lt_trichotomy (τ s) 0 with h | h | h
        · exact Or.inr h
        · exact absurd h (hτ_ne0 s hs)
        · exact Or.inl h
      rcases (hIoo_conn.image τ hτ_cont.continuousOn).subset_or_subset isOpen_Ioi isOpen_Iio
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) h_cov with hpos | hneg
      · exact Or.inl fun s hs ↦ hpos ⟨s, hs, rfl⟩
      · exact Or.inr fun s hs ↦ hneg ⟨s, hs, rfl⟩
    rcases h_dich with hpos | hneg
    · refine ⟨δᵢ, hδᵢ_pos, hδᵢ_le, true, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨r, hr, hrt⟩ := h_in_U t ht; exact ⟨r, hr, congrArg Subtype.val hrt⟩
      · refine ⟨⟨hs.1.le, hs.2.le.trans hδᵢ_le⟩, hpos ⟨s, ⟨hs.1.le, hs.2⟩⟩ hs.1, ?_⟩
        exact (hτ_eq ⟨s, ⟨hs.1.le, hs.2⟩⟩)
    · refine ⟨δᵢ, hδᵢ_pos, hδᵢ_le, false, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
      · obtain ⟨r, hr, hrt⟩ := h_in_U t ht; exact ⟨r, hr, congrArg Subtype.val hrt⟩
      · refine ⟨⟨hs.1.le, hs.2.le.trans hδᵢ_le⟩, hneg ⟨s, ⟨hs.1.le, hs.2⟩⟩ hs.1, ?_⟩
        exact (hτ_eq ⟨s, ⟨hs.1.le, hs.2⟩⟩)
  choose δ_f hδ_pos hδ_le sgn_f h_in_U h_sgn_eq using h_branch
  have h_covers_side : ∀ i : I_fr, ∃ c > 0, c ≤ ε₀ ∧
      ∀ r ∈ Ioo (0 : ℝ) c,
        (if sgn_f i then η r else η (-r)) ∈ Ge.orientFrom v i.1 '' Ioo (0 : I) 1 := fun i ↦ by
    let δᵢ := δ_f i
    have h0_mem : 0 < δᵢ / 2 ∧ δᵢ / 2 < δᵢ := ⟨half_pos (hδ_pos i), half_lt_self (hδ_pos i)⟩
    obtain ⟨hs, hr_sgn, -⟩ := h_sgn_eq i (δᵢ / 2) h0_mem
    let τ_fun : ℝ → ℝ := fun s ↦
      if hs' : s ∈ Icc 0 (δᵢ / 2) then
        invη ⟨Ge.orientFrom v i.1 ⟨s, ⟨hs'.1, hs'.2.trans (by linarith [hδ_le i])⟩⟩,
          (Finset.mem_filter.mp i.2).2.2
            (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩
      else 0
    have hτ_cont : ContinuousOn τ_fun (Icc 0 (δᵢ / 2)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun s : ↥(Icc (0 : ℝ) (δᵢ / 2)) ↦
          invη ⟨Ge.orientFrom v i.1 ⟨s.1, ⟨s.2.1, s.2.2.trans (by linarith [hδ_le i])⟩⟩,
            (Finset.mem_filter.mp i.2).2.2 (by
              rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩) := by
        refine ph_η.continuousOn_invFun.comp_continuous
          (Continuous.subtype_mk ((Ge.orientFrom v i.1).continuous.comp
            (Continuous.subtype_mk continuous_subtype_val fun s ↦
              ⟨s.2.1, s.2.2.trans (by linarith [hδ_le i])⟩)) fun s ↦
            (Finset.mem_filter.mp i.2).2.2 (by
              rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)) fun s ↦ ?_
        obtain ⟨y, -, hy⟩ := h_in_U i ⟨s.1, ⟨s.2.1, s.2.2.trans (by linarith [hδ_le i])⟩⟩
          (lt_of_le_of_lt s.2.2 (half_lt_self (hδ_pos i)))
        rw [hη_emb.toOpenPartialHomeomorph_target]
        exact ⟨y, Subtype.ext hy⟩
      refine hcont.congr fun s ↦ ?_
      dsimp [Set.domRestrict, τ_fun]
      split_ifs with h
      · rfl
      · exact absurd s.2 h
    have hτ0 : τ_fun 0 = 0 := by
      dsimp [τ_fun]
      split_ifs with h0
      · apply hη_emb.injective
        have h0in : (⟨Ge.orientFrom v i.1 0, (Finset.mem_filter.mp i.2).2.2 (by
            rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ : frontier C) ∈
            ph_η.target := by
          rw [hη_emb.toOpenPartialHomeomorph_target]
          exact ⟨0, Subtype.ext (by
            change η 0 = Ge.orientFrom v i.1 0
            rw [hη0, Ge.orientFrom_zero (Finset.mem_filter.mp i.2).2.1])⟩
        change ph_η (ph_η.symm _) = η_sub 0
        rw [ph_η.right_inv h0in]
        exact Subtype.ext (by
          change Ge.orientFrom v i.1 0 = η 0
          rw [Ge.orientFrom_zero (Finset.mem_filter.mp i.2).2.1, hη0])
      · exact absurd ⟨le_rfl, (half_pos (hδ_pos i)).le⟩ h0
    let r_end := τ_fun (δᵢ / 2)
    have hr_end_eq : r_end = invη ⟨Ge.orientFrom v i.1 ⟨δᵢ / 2, hs⟩,
        (Finset.mem_filter.mp i.2).2.2 (by
          rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ := by
      dsimp [r_end, τ_fun]
      split_ifs with h
      · rfl
      · exact absurd ⟨(half_pos (hδ_pos i)).le, le_rfl⟩ h
    have h_inv_at : ∀ s ∈ Ioo 0 (δᵢ / 2), ∀ r, τ_fun s = r →
        ∃ hs : s ∈ I, η r = Ge.orientFrom v i.1 ⟨s, hs⟩ := fun s hs_Ioo r hτs ↦ by
      have hsI : s ∈ I := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans (by linarith [hδ_le i])⟩
      obtain ⟨r', -, hr'⟩ := h_in_U i ⟨s, hsI⟩ (lt_trans hs_Ioo.2 (half_lt_self (hδ_pos i)))
      have hτs_inv : invη ⟨Ge.orientFrom v i.1 ⟨s, hsI⟩, (Finset.mem_filter.mp i.2).2.2
          (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ = r := by
        simp only [τ_fun, mem_Icc, hs_Ioo.1.le, hs_Ioo.2.le, and_self, ↓reduceDIte] at hτs
        exact hτs
      have h_mem_t : (⟨Ge.orientFrom v i.1 ⟨s, hsI⟩, (Finset.mem_filter.mp i.2).2.2
          (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ : frontier C) ∈
          ph_η.target := by
        rw [hη_emb.toOpenPartialHomeomorph_target]; exact ⟨r', Subtype.ext hr'⟩
      have h_inv_eq : invη ⟨Ge.orientFrom v i.1 ⟨s, hsI⟩, (Finset.mem_filter.mp i.2).2.2
          (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ = r' := by
        apply hη_emb.injective
        change ph_η (ph_η.symm _) = η_sub r'
        rw [ph_η.right_inv h_mem_t]; exact Subtype.ext hr'.symm
      exact ⟨hsI, by rw [← hτs_inv, h_inv_eq, hr']⟩
    by_cases hsgn : sgn_f i
    · have hr_pos : 0 < r_end := by
        have h' := hr_sgn; simp only [hsgn, ↓reduceIte] at h'; exact hr_end_eq.symm ▸ h'
      refine ⟨min r_end ε₀, lt_min hr_pos hε₀_pos, min_le_right _ _, fun r hr ↦ ?_⟩
      simp only [hsgn, ↓reduceIte]
      obtain ⟨s, hs_mem, hτs⟩ := intermediate_value_Icc (half_pos (hδ_pos i)).le hτ_cont
        (⟨by rw [hτ0]; exact hr.1.le, (lt_of_lt_of_le hr.2 (min_le_left _ _)).le⟩ :
          r ∈ Icc (τ_fun 0) (τ_fun (δᵢ / 2)))
      have hs_Ioo : s ∈ Ioo 0 (δᵢ / 2) :=
        ⟨lt_of_le_of_ne hs_mem.1 fun h0 ↦ by rw [← h0, hτ0] at hτs; exact hr.1.ne hτs,
         lt_of_le_of_ne hs_mem.2 fun h1 ↦ by
           have hτs' : r_end = r := by dsimp [r_end]; rw [← h1]; exact hτs
           exact (lt_of_lt_of_le hr.2 (min_le_left _ _)).ne hτs'.symm⟩
      obtain ⟨hsI, hηr⟩ := h_inv_at s hs_Ioo r hτs
      exact ⟨⟨s, hsI⟩, ⟨hs_Ioo.1, hs_Ioo.2.trans
        (by change δᵢ / 2 < (1 : I).1; norm_num; linarith [hδ_pos i, hδ_le i])⟩, hηr.symm⟩
    · have hr_neg : r_end < 0 := by
        have h' := hr_sgn; simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at h'
        exact hr_end_eq.symm ▸ h'
      refine ⟨min (-r_end) ε₀, lt_min (neg_pos.mpr hr_neg) hε₀_pos, min_le_right _ _, fun r hr ↦ ?_⟩
      simp only [hsgn, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hs_mem, hτs⟩ := intermediate_value_Icc' (half_pos (hδ_pos i)).le hτ_cont
        (⟨by linarith [lt_of_lt_of_le hr.2 (min_le_left _ _)], by rw [hτ0]; linarith [hr.1]⟩ :
          -r ∈ Icc (τ_fun (δᵢ / 2)) (τ_fun 0))
      have hs_Ioo : s ∈ Ioo 0 (δᵢ / 2) :=
        ⟨lt_of_le_of_ne hs_mem.1 fun h0 ↦ by rw [← h0, hτ0] at hτs; linarith [hr.1],
         lt_of_le_of_ne hs_mem.2 fun h1 ↦ by
           have hτs' : r_end = -r := by dsimp [r_end]; rw [← h1]; exact hτs
           linarith [lt_of_lt_of_le hr.2 (min_le_left _ _)]⟩
      obtain ⟨hsI, hηr⟩ := h_inv_at s hs_Ioo (-r) hτs
      exact ⟨⟨s, hsI⟩, ⟨hs_Ioo.1, hs_Ioo.2.trans
        (by change δᵢ / 2 < (1 : I).1; norm_num; linarith [hδ_pos i, hδ_le i])⟩, hηr.symm⟩
  have h_uniq_sgn : ∀ i j : I_fr, sgn_f i = sgn_f j → i = j := fun i j hsgn ↦ by
    by_contra hne
    obtain ⟨ci, hci_pos, -, hci⟩ := h_covers_side i
    obtain ⟨cj, hcj_pos, -, hcj⟩ := h_covers_side j
    let r := min ci cj / 2
    have hr_pos : 0 < r := half_pos (lt_min hci_pos hcj_pos)
    obtain ⟨ti, hti_Ioo, hti_eq⟩ :=
      hci r ⟨hr_pos, lt_of_lt_of_le (half_lt_self (lt_min hci_pos hcj_pos)) (min_le_left _ _)⟩
    obtain ⟨tj, htj_Ioo, htj_eq⟩ :=
      hcj r ⟨hr_pos, lt_of_lt_of_le (half_lt_self (lt_min hci_pos hcj_pos)) (min_le_right _ _)⟩
    rw [hsgn] at hti_eq
    obtain ⟨si, hsi_Ioo, hsi_eq⟩ := Ge.orientFrom_mem_Ioo_iff v i.1 hti_Ioo
    obtain ⟨sj, _, hsj_eq⟩ := Ge.orientFrom_mem_Ioo_iff v j.1 htj_Ioo
    exact Ge.edge_open_disjoint_edge i.1 j.1 (fun h ↦ hne (Subtype.ext h)) si hsi_Ioo sj
      (hsi_eq.symm.trans ((hti_eq.trans htj_eq.symm).trans hsj_eq))
  let tailSet : Set S := ⋃ i : I_fr, Ge.orientFrom v i.1 '' Icc ⟨δ_f i / 2,
    (half_pos (hδ_pos i)).le, (half_lt_self (hδ_pos i)).le.trans (hδ_le i)⟩ 1
  have htail_closed : IsClosed tailSet := isClosed_iUnion_of_finite fun i : I_fr ↦
    (isCompact_Icc.image (Ge.orientFrom v i.1).continuous).isClosed
  have hv_not_tail : v ∉ tailSet := fun hmem ↦ by
    obtain ⟨i, t, ht_mem, htv⟩ := mem_iUnion.mp hmem
    have ht0 : t.1 = 0 := congrArg Subtype.val
      (Ge.orientFrom_injective v i.1
        ((Ge.orientFrom_zero (Finset.mem_filter.mp i.2).2.1).trans htv.symm)).symm
    have ht_ge : δ_f i / 2 ≤ t.1 := Subtype.coe_le_coe.mp ht_mem.1
    linarith [half_pos (hδ_pos i)]
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hη_emb.continuous.continuousAt.preimage_mem_nhds
      ((htail_closed.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (by change (η_sub 0).1 ∉ tailSet; change η 0 ∉ tailSet; rw [hη0]; exact hv_not_tail)))
  let r₀ := min (ε₀ / 2) (ε₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)
  have h_hit_Ifr : ∀ r : ℝ, r ∈ Ioo (-ε₀) ε₀ → r ∈ Ioo (-ε₁) ε₁ → r ≠ 0 →
      ∃ i : I_fr, ∃ t : I, 0 < t.1 ∧ t.1 < δ_f i / 2 ∧ Ge.orientFrom v i.1 t = η r := by
    intro r hr0 hr1 hr_ne
    have h_not_F : η r ∉ F_other :=
      hε₀_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hr0)
    have h_not_tail : η r ∉ tailSet :=
      hε₁_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hr1)
    have h_fr_mem : η r ∈ frontier C := (η_sub r).2
    rw [frontier_cell_eq_biUnion_edges P hC, hGe_bi] at h_fr_mem
    obtain ⟨i, hi_fr, hi_rng⟩ := mem_iUnion₂.mp h_fr_mem
    have hi_inc : i ∈ Ge.incEdges v := by
      by_contra hnot
      exact h_not_F (Or.inr (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩) hi_rng))
    let i' : I_fr := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_inc, hi_fr⟩⟩
    rw [← Ge.range_orientFrom v i] at hi_rng
    obtain ⟨t, ht⟩ := hi_rng
    have ht0 : t ≠ 0 := fun h ↦ hr_ne
      (hη_inj (by rw [ht.symm, h, Ge.orientFrom_zero hi_inc, ← hη0]))
    have ht_lt : t.1 < δ_f i' / 2 := by
      by_contra hge; push Not at hge
      exact h_not_tail (mem_iUnion.mpr ⟨i', t, ⟨hge, t.2.2⟩, ht⟩)
    exact ⟨i', t, lt_of_le_of_ne t.2.1 (Ne.symm (fun h ↦ ht0 (Subtype.ext h))), ht_lt, ht⟩
  have hε₀_lt : r₀ < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
  have hε₁_lt : r₀ < ε₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₁_pos)
  obtain ⟨i₁, t₁, ht₁_pos, ht₁_lt, hti₁⟩ :=
    h_hit_Ifr r₀ ⟨by linarith, hε₀_lt⟩ ⟨by linarith, hε₁_lt⟩ hr₀_pos.ne'
  obtain ⟨i₂, t₂, ht₂_pos, ht₂_lt, hti₂⟩ :=
    h_hit_Ifr (-r₀) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (neg_ne_zero.mpr hr₀_pos.ne')
  have h_inv_hit : ∀ (i : I_fr) (t : I) (r : ℝ) (hs : t.1 ∈ I),
      Ge.orientFrom v i.1 t = η r →
      invη ⟨Ge.orientFrom v i.1 ⟨t.1, hs⟩, (Finset.mem_filter.mp i.2).2.2
        (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ = r :=
    fun i t r hs hti ↦ by
      have h_mem_t : (⟨Ge.orientFrom v i.1 ⟨t.1, hs⟩, (Finset.mem_filter.mp i.2).2.2
          (by rw [← Ge.range_orientFrom v i.1]; exact mem_range_self _)⟩ : frontier C) =
          η_sub r := Subtype.ext hti
      rw [h_mem_t]
      change ph_η.symm (ph_η r) = r
      exact ph_η.left_inv (mem_univ r)
  have hsgn₁ : sgn_f i₁ = true := by
    obtain ⟨hs, hsgn_eq, -⟩ := h_sgn_eq i₁ t₁.1 ⟨ht₁_pos, ht₁_lt.trans (half_lt_self (hδ_pos i₁))⟩
    by_cases h : sgn_f i₁
    · exact h
    · exfalso; simp only [h, Bool.false_eq_true, ↓reduceIte] at hsgn_eq
      rw [h_inv_hit i₁ t₁ r₀ hs hti₁] at hsgn_eq; linarith
  have hsgn₂ : sgn_f i₂ = false := by
    obtain ⟨hs, hsgn_eq, -⟩ := h_sgn_eq i₂ t₂.1 ⟨ht₂_pos, ht₂_lt.trans (half_lt_self (hδ_pos i₂))⟩
    by_cases h : sgn_f i₂
    · exfalso; simp only [h, ↓reduceIte] at hsgn_eq
      rw [h_inv_hit i₂ t₂ (-r₀) hs hti₂] at hsgn_eq; linarith
    · exact Bool.eq_false_iff.mpr h
  have hi₁₂_ne : i₁.1 ≠ i₂.1 := fun heq ↦ by
    have : i₁ = i₂ := Subtype.ext heq
    have htf : true = false := hsgn₁.symm.trans (this ▸ hsgn₂)
    exact Bool.noConfusion htf
  refine ⟨i₁.1, i₂.1, (Finset.mem_filter.mp i₁.2).2.1, (Finset.mem_filter.mp i₂.2).2.1,
    hi₁₂_ne, (Finset.mem_filter.mp i₁.2).2.2, (Finset.mem_filter.mp i₂.2).2.2, fun i hi hiC ↦ ?_⟩
  let i' : I_fr := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hiC⟩⟩
  by_cases h : sgn_f i'
  · left; exact congrArg Subtype.val (h_uniq_sgn i' i₁ (h.trans hsgn₁.symm))
  · right; exact congrArg Subtype.val (h_uniq_sgn i' i₂ (by simpa [h] using hsgn₂.symm))

/-- Around a boundary vertex `v` lying on the frontier of a cell `C` of a `SurfaceDiskPatch S`,
removing a small vertex-crossing Jordan disk cuts off a corner of `C` and leaves `C \ intD_v`
homeomorphic to `closedBall (0 : ℂ) 1`. -/
theorem cell_sdiff_vertexDisk_homeomorph_closedBall {S : Type*} [TopologicalSpace S] [T2Space S]
    [DecidableEq S] (P : Homeomorph.MappingClassGroup.SurfaceDiskPatch S)
    {C : Set S} (hC : C ∈ P.cells)
    (Ge : TopologicalSpace.EmbeddedSurfaceGraph S)
    (hGe_verts : Ge.verts = P.graph.verts)
    (hGe_bi : (⋃ (e ∈ P.graph.edges) (_ : e ⊆ frontier C), e) =
      ⋃ (i : Fin Ge.numEdges) (_ : range (Ge.edge i) ⊆ frontier C), range (Ge.edge i))
    {v : S} (hv : v ∈ P.graph.verts) (hv_nint : v ∉ interior P.carrier) (hvC : v ∈ frontier C)
    {ψ' : ℂ → S} (hψ' : IsOpenEmbedding ψ') (hψ'0 : ψ' 0 = v)
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hΓ_ball : Γ ⊆ ball (0 : ℂ) (1 / 2))
    (h0_in : (0 : ℂ) ∈ TauCeti.jordanInside Γ)
    (m : Ge.incEdges v → I)
    (hm_Ioo : ∀ e, m e ∈ Ioo (0 : I) 1)
    (hm_Γ : ∀ e, Ge.orientFrom v e.1 (m e) ∈ ψ' '' Γ)
    (hm_lt : ∀ e (t : I), t < m e → Ge.orientFrom v e.1 t ∈ ψ' '' TauCeti.jordanInside Γ)
    (hm_gt : ∀ e (t : I), m e < t → Ge.orientFrom v e.1 t ∉ ψ' '' TauCeti.filledHull Γ)
    (h_noninc : ∀ e : Fin Ge.numEdges, e ∉ Ge.incEdges v →
      Disjoint (range (Ge.edge e)) (ψ' '' closedBall (0 : ℂ) 1)) :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥(C \ (ψ' '' TauCeti.jordanInside Γ))) := by
  classical
  let D_v : Set S := ψ' '' TauCeti.filledHull Γ
  let J_v : Set S := ψ' '' Γ
  let intD_v : Set S := ψ' '' TauCeti.jordanInside Γ
  have hD_ball : TauCeti.filledHull Γ ⊆ ball (0 : ℂ) 1 :=
    filledHull_subset_ball_one hΓ (hΓ_ball.trans (Metric.ball_subset_ball (by norm_num)))
  have hD_sub_B : D_v ⊆ ψ' '' closedBall (0 : ℂ) 1 :=
    image_mono (hD_ball.trans ball_subset_closedBall)
  have hintD_open : IsOpen intD_v := hψ'.isOpenMap _ hΓ.isOpen_jordanInside
  have hintD_sub_D : intD_v ⊆ D_v := image_mono (TauCeti.jordanInside_subset_filledHull Γ)
  have hD_eq : D_v = intD_v ∪ J_v := by
    dsimp [D_v, intD_v, J_v]
    rw [← image_union]; congr 1; exact (TauCeti.jordanInside_union_self Γ).symm
  have hdisj_intD_J : Disjoint intD_v J_v := Set.disjoint_left.mpr fun x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ ↦
    Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self Γ) ha
      ((hψ'.injective (hax.trans hbx.symm)) ▸ hb)
  have hv_intD : v ∈ intD_v := ⟨0, h0_in, hψ'0⟩
  obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂, hi₁_fr, hi₂_fr, hi_uniq⟩ :=
    two_incident_edges_frontier_cell P hC Ge hGe_verts hGe_bi hv hvC
  let t₁ := m ⟨i₁, hi₁⟩
  let t₂ := m ⟨i₂, hi₂⟩
  let p₁ : S := Ge.orientFrom v i₁ t₁
  let p₂ : S := Ge.orientFrom v i₂ t₂
  have hp₁_J : p₁ ∈ J_v := hm_Γ ⟨i₁, hi₁⟩
  have hp₂_J : p₂ ∈ J_v := hm_Γ ⟨i₂, hi₂⟩
  have hp₁_fr : p₁ ∈ frontier C :=
    hi₁_fr (by rw [← Ge.range_orientFrom v i₁]; exact mem_range_self _)
  have hp₂_fr : p₂ ∈ frontier C :=
    hi₂_fr (by rw [← Ge.range_orientFrom v i₂]; exact mem_range_self _)
  have hfr_inter_J : frontier C ∩ J_v = {p₁, p₂} := by
    ext y; constructor
    · rintro ⟨hy_fr, hy_J⟩
      have hy_D : y ∈ D_v := hD_eq ▸ Or.inr hy_J
      have hy_B : y ∈ ψ' '' closedBall (0 : ℂ) 1 := hD_sub_B hy_D
      rw [frontier_cell_eq_biUnion_edges P hC, hGe_bi] at hy_fr
      obtain ⟨i, hi_fr, t, hti⟩ := mem_iUnion₂.mp hy_fr
      have hi_inc : i ∈ Ge.incEdges v := by
        by_contra hnot
        exact Set.disjoint_left.mp (h_noninc i hnot) (hti ▸ mem_range_self t) hy_B
      have hmem_or : (Ge.edge i) t ∈ range (Ge.orientFrom v i) := by
        rw [Ge.range_orientFrom v i]; exact mem_range_self t
      obtain ⟨s, hs⟩ := hmem_or
      rw [hti] at hs
      have hs_eq : s = m ⟨i, hi_inc⟩ := by
        rcases lt_trichotomy s (m ⟨i, hi_inc⟩) with hlt | heq | hgt
        · exfalso; exact Set.disjoint_left.mp hdisj_intD_J (hs ▸ hm_lt ⟨i, hi_inc⟩ s hlt) hy_J
        · exact heq
        · exfalso; exact hm_gt ⟨i, hi_inc⟩ s hgt (hs.symm ▸ hy_D)
      rcases hi_uniq i hi_inc hi_fr with rfl | rfl
      · left; exact hs.symm.trans (congrArg (Ge.orientFrom v i) hs_eq)
      · right; exact mem_singleton_iff.mpr (hs.symm.trans (congrArg (Ge.orientFrom v i) hs_eq))
    · rintro (rfl | rfl)
      · exact ⟨hp₁_fr, hp₁_J⟩
      · exact ⟨hp₂_fr, hp₂_J⟩
  let γ₁_rev : Path p₁ v :=
    { toFun := fun u ↦ Ge.orientFrom v i₁ ⟨(1 - u.1) * t₁.1,
        ⟨mul_nonneg (sub_nonneg.mpr u.2.2) t₁.2.1,
          (mul_le_of_le_one_left t₁.2.1 (sub_le_self 1 u.2.1)).trans t₁.2.2⟩⟩
      continuous_toFun := (Ge.orientFrom v i₁).continuous.comp
        (Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).mul continuous_const)
          fun u ↦ ⟨mul_nonneg (sub_nonneg.mpr u.2.2) t₁.2.1,
            (mul_le_of_le_one_left t₁.2.1 (sub_le_self 1 u.2.1)).trans t₁.2.2⟩)
      source' := by dsimp [p₁]; congr 1; exact Subtype.ext (by simp)
      target' := (congrArg (Ge.orientFrom v i₁) (Subtype.ext
        (by change (1 - (1 : I).1) * t₁.1 = (0 : I).1; norm_num))).trans
        (Ge.orientFrom_zero hi₁) }
  let γ₂_fwd : Path v p₂ :=
    { toFun := fun u ↦ Ge.orientFrom v i₂ ⟨u.1 * t₂.1,
        ⟨mul_nonneg u.2.1 t₂.2.1, (mul_le_of_le_one_left t₂.2.1 u.2.2).trans t₂.2.2⟩⟩
      continuous_toFun := (Ge.orientFrom v i₂).continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const)
          fun u ↦ ⟨mul_nonneg u.2.1 t₂.2.1, (mul_le_of_le_one_left t₂.2.1 u.2.2).trans t₂.2.2⟩)
      source' := (congrArg (Ge.orientFrom v i₂) (Subtype.ext
        (by change (0 : I).1 * t₂.1 = (0 : I).1; norm_num))).trans
        (Ge.orientFrom_zero hi₂)
      target' := by dsimp [p₂]; congr 1; exact Subtype.ext (by simp) }
  let crosscut_D : Path p₁ p₂ := γ₁_rev.trans γ₂_fwd
  have hccD_inj : Function.Injective crosscut_D := by
    intro u₁ u₂ heq
    have ht₁_pos : 0 < t₁.1 := (hm_Ioo ⟨i₁, hi₁⟩).1
    have ht₂_pos : 0 < t₂.1 := (hm_Ioo ⟨i₂, hi₂⟩).1
    have hγ₁_inj : Function.Injective γ₁_rev := fun a b h ↦ Subtype.ext <| by
      have h2 : (1 - a.1) * t₁.1 = (1 - b.1) * t₁.1 :=
        congrArg Subtype.val (Ge.orientFrom_injective v i₁ h)
      nlinarith
    have hγ₂_inj : Function.Injective γ₂_fwd := fun a b h ↦ Subtype.ext <| by
      have h2 : a.1 * t₂.1 = b.1 * t₂.1 :=
        congrArg Subtype.val (Ge.orientFrom_injective v i₂ h)
      nlinarith
    have hdisj_γ : ∀ a b : I, γ₁_rev a = γ₂_fwd b → a = 1 ∧ b = 0 := fun a b h ↦ by
      by_cases ha : a = 1
      · exact ⟨ha, hγ₂_inj ((h.symm.trans (ha ▸ γ₁_rev.target)).trans γ₂_fwd.source.symm)⟩
      · by_cases hb : b = 0
        · exact ⟨hγ₁_inj (h.trans (hb ▸ γ₂_fwd.source) |>.trans γ₁_rev.target.symm), hb⟩
        · exfalso
          have ha_pos : 0 < (1 - a.1) * t₁.1 :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne a.2.2 fun h1 ↦ ha (Subtype.ext h1))) ht₁_pos
          have ha_lt_one : (1 - a.1) * t₁.1 < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left t₁.2.1 (sub_le_self 1 a.2.1)) (hm_Ioo ⟨i₁, hi₁⟩).2
          have hb_pos : 0 < b.1 * t₂.1 :=
            mul_pos (lt_of_le_of_ne b.2.1 fun h0 ↦ hb (Subtype.ext h0.symm)) ht₂_pos
          have hb_lt_one : b.1 * t₂.1 < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left t₂.2.1 b.2.2) (hm_Ioo ⟨i₂, hi₂⟩).2
          let ia : I := ⟨(1 - a.1) * t₁.1, ⟨ha_pos.le, ha_lt_one.le⟩⟩
          let ib : I := ⟨b.1 * t₂.1, ⟨hb_pos.le, hb_lt_one.le⟩⟩
          obtain ⟨s₁, hs₁, he₁⟩ := Ge.orientFrom_mem_Ioo_iff v i₁
            (⟨Subtype.coe_lt_coe.mp ha_pos, Subtype.coe_lt_coe.mp ha_lt_one⟩ : ia ∈ Ioo 0 1)
          obtain ⟨s₂, _, he₂⟩ := Ge.orientFrom_mem_Ioo_iff v i₂
            (⟨Subtype.coe_lt_coe.mp hb_pos, Subtype.coe_lt_coe.mp hb_lt_one⟩ : ib ∈ Ioo 0 1)
          exact Ge.edge_open_disjoint_edge i₁ i₂ hi₁₂ s₁ hs₁ s₂ (he₁.symm.trans (h.trans he₂))
    change crosscut_D u₁ = crosscut_D u₂ at heq
    rw [Path.trans_apply, Path.trans_apply] at heq
    split_ifs at heq with h1 h2 h2
    · exact Subtype.ext (by have h' := congrArg Subtype.val (hγ₁_inj heq); dsimp at h'; linarith)
    · obtain ⟨ha, hb⟩ := hdisj_γ _ _ heq
      have h1' : (2 : ℝ) * u₁.1 = 1 := congrArg Subtype.val ha
      have h2' : 2 * u₂.1 - 1 = 0 := congrArg Subtype.val hb
      exact Subtype.ext (by linarith)
    · obtain ⟨ha, hb⟩ := hdisj_γ _ _ heq.symm
      have h1' : (2 : ℝ) * u₂.1 = 1 := congrArg Subtype.val ha
      have h2' : 2 * u₁.1 - 1 = 0 := congrArg Subtype.val hb
      exact Subtype.ext (by linarith)
    · exact Subtype.ext (by have h' := congrArg Subtype.val (hγ₂_inj heq); dsimp at h'; linarith)
  have hccD_int : crosscut_D '' Ioo (0 : I) 1 ⊆ intD_v := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Path.trans_apply]
    split_ifs with hu1
    · refine hm_lt ⟨i₁, hi₁⟩ _ (Subtype.coe_lt_coe.mp ?_)
      change (1 - (2 * u.1)) * t₁.1 < t₁.1
      have hu0 : (0 : ℝ) < u.1 := hu.1
      have ht1p : 0 < t₁.1 := (hm_Ioo ⟨i₁, hi₁⟩).1
      nlinarith
    · refine hm_lt ⟨i₂, hi₂⟩ _ (Subtype.coe_lt_coe.mp ?_)
      change (2 * u.1 - 1) * t₂.1 < t₂.1
      have hu1' : u.1 < 1 := hu.2
      have ht2p : 0 < t₂.1 := (hm_Ioo ⟨i₂, hi₂⟩).1
      nlinarith
  have hccD_sub_fr : range crosscut_D ⊆ frontier C := by
    rintro _ ⟨u, rfl⟩
    rw [Path.trans_apply]
    split_ifs
    · exact hi₁_fr (by rw [← Ge.range_orientFrom v i₁]; exact mem_range_self _)
    · exact hi₂_fr (by rw [← Ge.range_orientFrom v i₂]; exact mem_range_self _)
  obtain ⟨ψ_D, hψD_ball, hψD_sph⟩ := closedBall_homeomorph_filledHull_jordan hΓ
  let eImg : TauCeti.filledHull Γ ≃ₜ D_v :=
    { toFun := fun w ↦ ⟨ψ' w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun w ↦ Subtype.ext <|
        hψ'.injective (Classical.choose_spec (⟨w.1, w.2, rfl⟩ : ψ' w.1 ∈ D_v)).2
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2
      continuous_toFun := Continuous.subtype_mk (hψ'.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (hψ'.isEmbedding.isInducing.continuous_iff.mpr (continuous_subtype_val.congr fun y ↦
          (Classical.choose_spec y.2).2.symm)) _ }
  let eD : closedBall (0 : ℂ) 1 ≃ₜ D_v := ψ_D.trans eImg
  have heD_img : ∀ A : Set ℂ,
      ((fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) '' {z | (z : ℂ) ∈ A}) =
        ψ' '' ((fun z : closedBall (0 : ℂ) 1 ↦ (ψ_D z : ℂ)) '' {z | (z : ℂ) ∈ A}) := fun A ↦ by
    ext y; constructor
    · rintro ⟨z, hz, hz_eq⟩; exact ⟨(ψ_D z).1, ⟨z, hz, rfl⟩, hz_eq⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩; exact ⟨z, hz, hy⟩
  have heD_ball : ((fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
      {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) = intD_v := (heD_img _).trans (congrArg (ψ' '' ·) hψD_ball)
  have heD_sph : ((fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
      {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = J_v := (heD_img _).trans (congrArg (ψ' '' ·) hψD_sph)
  have h_symm_mem : ∀ {A : Set ℂ} {D E : Set S} (e : closedBall (0 : ℂ) 1 ≃ₜ D),
      ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ A}) = E →
      ∀ {p : S} (hpD : p ∈ D), p ∈ E → (e.symm ⟨p, hpD⟩).1 ∈ A := by
    intro A D E e hE p hpD hpE
    rw [← hE] at hpE; obtain ⟨z, hz, hze⟩ := hpE
    have h_eq : e.symm ⟨p, hpD⟩ = z := e.symm_apply_eq.mpr (Subtype.ext hze.symm)
    change (e.symm ⟨p, hpD⟩).1 ∈ A; rw [h_eq]; exact hz
  let q₁D : ℂ := (eD.symm ⟨p₁, hD_eq ▸ Or.inr hp₁_J⟩).1
  let q₂D : ℂ := (eD.symm ⟨p₂, hD_eq ▸ Or.inr hp₂_J⟩).1
  have hq₁D_sph : q₁D ∈ sphere (0 : ℂ) 1 := h_symm_mem eD heD_sph _ hp₁_J
  have hq₂D_sph : q₂D ∈ sphere (0 : ℂ) 1 := h_symm_mem eD heD_sph _ hp₂_J
  have hccD_mem_D : ∀ u : I, crosscut_D u ∈ D_v := fun u ↦ by
    rcases eq_or_lt_of_le u.2.1 with h0 | hu0
    · rw [show u = 0 from Subtype.ext h0.symm, crosscut_D.source]; exact hD_eq ▸ Or.inr hp₁_J
    · rcases eq_or_lt_of_le u.2.2 with h1 | hu1
      · rw [show u = 1 from Subtype.ext h1, crosscut_D.target]; exact hD_eq ▸ Or.inr hp₂_J
      · exact hintD_sub_D (hccD_int ⟨u, ⟨hu0, hu1⟩, rfl⟩)
  let γ_D : Path q₁D q₂D :=
    { toFun := fun u ↦ (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).1
      continuous_toFun := continuous_subtype_val.comp (eD.symm.continuous.comp
        (Continuous.subtype_mk crosscut_D.continuous hccD_mem_D))
      source' := by dsimp [q₁D]; congr 1; exact congrArg eD.symm (Subtype.ext crosscut_D.source)
      target' := by dsimp [q₂D]; congr 1; exact congrArg eD.symm (Subtype.ext crosscut_D.target) }
  have hγD_inj : Function.Injective γ_D := fun _ _ h ↦
    hccD_inj (congrArg Subtype.val (eD.symm.injective (Subtype.ext h)))
  have hγD_int : γ_D '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact h_symm_mem eD heD_ball _ (hccD_int ⟨u, hu, rfl⟩)
  obtain ⟨δ₁, δ₂, hTriadD, hSphD_union, hFHD_union, hFHD_inter, -, -⟩ :=
    TauCeti.exists_closedBall_crosscut_splitting hq₁D_sph hq₂D_sph γ_D hγD_inj hγD_int
  have h_split_D : ∀ (δ_in δ_out : Path q₁D q₂D),
      TauCeti.IsThetaTriad δ_in γ_D δ_out →
      range δ_in ∪ range δ_out = sphere (0 : ℂ) 1 →
      TauCeti.filledHull (range δ_in ∪ range γ_D) ∪
        TauCeti.filledHull (range δ_out ∪ range γ_D) = closedBall (0 : ℂ) 1 →
      TauCeti.filledHull (range δ_in ∪ range γ_D) ∩
        TauCeti.filledHull (range δ_out ∪ range γ_D) = range γ_D →
      let intD_in := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ_in ∪ range γ_D)}
      let intD_out := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ_out ∪ range γ_D)}
      intD_in ⊆ interior C → Disjoint intD_out (interior C) →
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥(C \ intD_v)) := by
    intro δ_in δ_out hTr hSphU hFHU hFHI intD_in intD_out h_in_sub h_out_disj
    let D_in_C := TauCeti.filledHull (range δ_in ∪ range γ_D)
    let intD_in_C := TauCeti.jordanInside (range δ_in ∪ range γ_D)
    let D_in := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) '' {z | (z : ℂ) ∈ D_in_C}
    have hJ_in : TauCeti.IsJordanCurve (range δ_in ∪ range γ_D) := hTr.isJordanCurve_union_left
    have h_din_sub : D_in_C ⊆ closedBall (0 : ℂ) 1 := by rw [← hFHU]; exact subset_union_left
    have h_int_sub_ball : intD_in_C ⊆ ball (0 : ℂ) 1 :=
      jordanInside_crosscut_subset_ball hSphU hFHU hFHI
    have hint_in_open : IsOpen intD_in :=
      isOpen_image_disk_subset eD hintD_open heD_ball hJ_in.isOpen_jordanInside h_int_sub_ball
    have hδ_in_sph : ∀ u : I, δ_in u ∈ sphere (0 : ℂ) 1 := fun u ↦ by
      have : δ_in u ∈ range δ_in ∪ range δ_out := Or.inl (mem_range_self u); rwa [hSphU] at this
    let α_in : Path p₁ p₂ :=
      { toFun := fun u ↦ (eD ⟨δ_in u, sphere_subset_closedBall (hδ_in_sph u)⟩ : S)
        continuous_toFun := continuous_subtype_val.comp (eD.continuous.comp
          (Continuous.subtype_mk δ_in.continuous fun u ↦ sphere_subset_closedBall (hδ_in_sph u)))
        source' := by
          have : (⟨δ_in 0, sphere_subset_closedBall (hδ_in_sph 0)⟩ : closedBall (0 : ℂ) 1) =
              eD.symm ⟨p₁, hD_eq ▸ Or.inr hp₁_J⟩ := Subtype.ext δ_in.source
          rw [this]; exact congrArg Subtype.val (eD.apply_symm_apply _)
        target' := by
          have : (⟨δ_in 1, sphere_subset_closedBall (hδ_in_sph 1)⟩ : closedBall (0 : ℂ) 1) =
              eD.symm ⟨p₂, hD_eq ▸ Or.inr hp₂_J⟩ := Subtype.ext δ_in.target
          rw [this]; exact congrArg Subtype.val (eD.apply_symm_apply _) }
    have hδ_in_inj : Function.Injective δ_in := (TauCeti.isThetaTriad_iff.mp hTr).1
    have hα_in_inj : Function.Injective α_in := fun _ _ h ↦
      hδ_in_inj (congrArg Subtype.val (eD.injective (Subtype.ext h)))
    have h_intD_in_not_cut : ∀ y ∈ intD_in, y ∉ range α_in := fun y hy ⟨u, hu⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := hy
      have hz_eq : z = ⟨δ_in u, sphere_subset_closedBall (hδ_in_sph u)⟩ :=
        eD.injective (Subtype.ext hu.symm)
      exact (TauCeti.mem_jordanInside_iff.mp hz).2 (Or.inl ⟨u, congrArg Subtype.val hz_eq.symm⟩)
    have hcl_intD_in : closure intD_in = D_in :=
      closure_image_jordanInside_eq (fun z ↦ (eD z : S))
        (continuous_subtype_val.comp eD.continuous) hJ_in h_din_sub
    have hα_in_intC : α_in '' Ioo (0 : I) 1 ⊆ interior C := by
      rintro _ ⟨u, hu, rfl⟩
      have h_in_C : α_in u ∈ C := (closure_minimal (h_in_sub.trans interior_subset)
        (P.isClosed_cell hC))
        (hcl_intD_in.symm ▸ ⟨_, TauCeti.subset_filledHull (Or.inl (mem_range_self u)), rfl⟩)
      have h_not_fr : α_in u ∉ frontier C := fun hfr ↦ by
        rcases hfr_inter_J.subset ⟨hfr, heD_sph ▸ ⟨_, hδ_in_sph u, rfl⟩⟩ with h1 | h2
        · exact hu.1.ne' (hδ_in_inj (congrArg Subtype.val
            (eD.injective (Subtype.ext (h1.trans α_in.source.symm)))))
        · exact hu.2.ne (hδ_in_inj (congrArg Subtype.val
            (eD.injective (Subtype.ext (h2.trans α_in.target.symm)))))
      rcases (P.cell_eq_interior_union_frontier hC ▸ h_in_C) with hin | hfr
      · exact hin
      · exact absurd hfr h_not_fr
    obtain ⟨eC, heC_ball, heC_sph, -, -, -, -⟩ := P.cell_disk C hC
    have hfr_sub_C : frontier C ⊆ C :=
      frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq
    let q₁C : ℂ := (eC.symm ⟨p₁, hfr_sub_C hp₁_fr⟩).1
    let q₂C : ℂ := (eC.symm ⟨p₂, hfr_sub_C hp₂_fr⟩).1
    have hq₁C_sph : q₁C ∈ sphere (0 : ℂ) 1 := h_symm_mem eC heC_sph _ hp₁_fr
    have hq₂C_sph : q₂C ∈ sphere (0 : ℂ) 1 := h_symm_mem eC heC_sph _ hp₂_fr
    have hα_mem_C : ∀ u : I, α_in u ∈ C := fun u ↦ by
      rcases eq_or_lt_of_le u.2.1 with h0 | hu0
      · rw [show u = 0 from Subtype.ext h0.symm, α_in.source]
        exact hfr_sub_C hp₁_fr
      · rcases eq_or_lt_of_le u.2.2 with h1 | hu1
        · rw [show u = 1 from Subtype.ext h1, α_in.target]
          exact hfr_sub_C hp₂_fr
        · exact interior_subset (hα_in_intC ⟨u, ⟨hu0, hu1⟩, rfl⟩)
    let γ_C : Path q₁C q₂C :=
      { toFun := fun u ↦ (eC.symm ⟨α_in u, hα_mem_C u⟩).1
        continuous_toFun := continuous_subtype_val.comp (eC.symm.continuous.comp
          (Continuous.subtype_mk α_in.continuous hα_mem_C))
        source' := by dsimp [q₁C]; congr 1; exact congrArg eC.symm (Subtype.ext α_in.source)
        target' := by dsimp [q₂C]; congr 1; exact congrArg eC.symm (Subtype.ext α_in.target) }
    have hγC_inj : Function.Injective γ_C := fun _ _ h ↦
      hα_in_inj (congrArg (fun p : C ↦ p.1) (eC.symm.injective (Subtype.ext h)))
    have hγC_int : γ_C '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact h_symm_mem eC heC_ball _ (hα_in_intC ⟨u, hu, rfl⟩)
    obtain ⟨β₁, β₂, hTrC, hSphC_union, hFHC_union, hFHC_inter, heC₁, heC₂⟩ :=
      TauCeti.exists_closedBall_crosscut_splitting hq₁C_sph hq₂C_sph γ_C hγC_inj hγC_int
    have h_intD_conn : IsConnected intD_in := by
      obtain ⟨w, hw⟩ := hJ_in.isConnected_jordanInside.nonempty
      refine ⟨⟨_, ⟨⟨w, h_din_sub (TauCeti.jordanInside_subset_filledHull _ hw)⟩, hw, rfl⟩⟩, ?_⟩
      exact isPreconnected_image_jordanInside (fun z ↦ (eD z : S))
        (continuous_subtype_val.comp eD.continuous) hJ_in h_din_sub
    obtain ⟨z_D, hz_D⟩ := h_intD_conn.nonempty
    have h_identify : ∀ (β_in β_out : Path q₁C q₂C)
        (hTr' : TauCeti.IsThetaTriad β_in γ_C β_out)
        (hSph' : range β_in ∪ range β_out = sphere (0 : ℂ) 1)
        (hFHU' : TauCeti.filledHull (range β_in ∪ range γ_C) ∪
          TauCeti.filledHull (range β_out ∪ range γ_C) = closedBall (0 : ℂ) 1)
        (hFHI' : TauCeti.filledHull (range β_in ∪ range γ_C) ∩
          TauCeti.filledHull (range β_out ∪ range γ_C) = range γ_C)
        (he_out : Nonempty (closedBall (0 : ℂ) 1 ≃ₜ
          TauCeti.filledHull (range β_out ∪ range γ_C))),
        z_D ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
          {z | (z : ℂ) ∈ TauCeti.jordanInside (range β_in ∪ range γ_C)} →
        Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥(C \ intD_v)) := by
      intro β_in β_out hTr' hSph' hFHU' hFHI' ⟨e_out⟩ hz_in_bin
      let C_in_C := TauCeti.filledHull (range β_in ∪ range γ_C)
      let C_out_C := TauCeti.filledHull (range β_out ∪ range γ_C)
      let intC_in_C := TauCeti.jordanInside (range β_in ∪ range γ_C)
      let intC_out_C := TauCeti.jordanInside (range β_out ∪ range γ_C)
      let C_in := (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ C_in_C}
      let C_out := (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ C_out_C}
      let intC_in := (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ intC_in_C}
      let intC_out := (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ intC_out_C}
      have h_intC_in_ball : intC_in_C ⊆ ball (0 : ℂ) 1 :=
        jordanInside_crosscut_subset_ball hSph' hFHU' hFHI'
      have h_intC_in_sub : intC_in ⊆ interior C := fun y ⟨z, hz, hy⟩ ↦ by
        rw [← hy, ← heC_ball]; exact ⟨z, h_intC_in_ball hz, rfl⟩
      have h_intC_out_sub : intC_out ⊆ interior C := fun y ⟨z, hz, hy⟩ ↦ by
        rw [← hy, ← heC_ball]
        exact ⟨z, jordanInside_crosscut_subset_ball (union_comm _ _ ▸ hSph')
          (union_comm _ _ ▸ hFHU') (inter_comm _ _ ▸ hFHI') hz, rfl⟩
      have h_int_in_conn : IsConnected intC_in :=
        ⟨⟨z_D, hz_in_bin⟩, isPreconnected_image_jordanInside (fun z ↦ (eC z : S))
          (continuous_subtype_val.comp eC.continuous) hTr'.isJordanCurve_union_left
          (by rw [← hFHU']; exact subset_union_left)⟩
      have h_intC_in_open : IsOpen intC_in :=
        isOpen_image_disk_subset eC isOpen_interior heC_ball
          hTr'.isJordanCurve_union_left.isOpen_jordanInside h_intC_in_ball
      have h_cin_sub_din : intC_in ⊆ intD_in := by
        have hfr_sub : frontier intD_in ⊆ range α_in ∪ range crosscut_D := by
          have hsub : intD_in ⊆ D_in := fun _ ⟨z, hz, h⟩ ↦
            h ▸ ⟨z, TauCeti.jordanInside_subset_filledHull _ hz, rfl⟩
          have hD_cl : IsClosed D_in := by rw [← hcl_intD_in]; exact isClosed_closure
          intro y hy
          have hyn : y ∉ intD_in := by
            intro hin; exact hy.2 (by rwa [hint_in_open.interior_eq])
          obtain ⟨z, hzD, rfl⟩ := closure_minimal hsub hD_cl hy.1
          have hz_bd : z.1 ∈ range δ_in ∪ range γ_D := by
            by_contra hnot; exact hyn ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hzD, hnot⟩, rfl⟩
          rcases hz_bd with ⟨u, hu⟩ | ⟨u, hu⟩
          · left; exact ⟨u, congrArg (fun w : closedBall (0 : ℂ) 1 ↦ (eD w : S)) (Subtype.ext hu)⟩
          · right; refine ⟨u, ?_⟩
            have h_ap : eD ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ =
                ⟨crosscut_D u, hccD_mem_D u⟩ := eD.apply_symm_apply _
            have h_z : z = ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ := Subtype.ext hu.symm
            rw [h_z]; exact (congrArg Subtype.val h_ap).symm
        have hdisj_fr : Disjoint intC_in (frontier intD_in) := by
          rw [Set.disjoint_left]; intro y hyC hyfr
          rcases hfr_sub hyfr with ⟨u, rfl⟩ | hcc
          · obtain ⟨z, hz, hze⟩ := hyC
            exact (TauCeti.mem_jordanInside_iff.mp hz).2
              (Or.inr ⟨u, congrArg Subtype.val (eC.symm_apply_eq.mpr (Subtype.ext hze.symm))⟩)
          · exact (hccD_sub_fr hcc).2 (h_intC_in_sub hyC)
        have hcov : intC_in ⊆ intD_in ∪ (closure intD_in)ᶜ := fun y hy ↦ by
          by_cases hy_cl : y ∈ closure intD_in
          · left; by_contra hyn
            exact Set.disjoint_left.mp hdisj_fr hy ⟨hy_cl, by rwa [hint_in_open.interior_eq]⟩
          · right; exact hy_cl
        rcases h_int_in_conn.isPreconnected.subset_or_subset hint_in_open
            isClosed_closure.isOpen_compl
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (subset_closure h1)) hcov with hL | hR
        · exact hL
        · exfalso; exact hR hz_in_bin (subset_closure hz_D)
      have h_din_sub_cin : intD_in ⊆ intC_in := by
        have hcl_Cin : closure intC_in = C_in :=
          closure_image_jordanInside_eq (fun z ↦ (eC z : S))
            (continuous_subtype_val.comp eC.continuous) hTr'.isJordanCurve_union_left
            (by rw [← hFHU']; exact subset_union_left)
        have hdisj_fr : Disjoint intD_in (frontier intC_in) := by
          have hfr_sub : frontier intC_in ⊆ C_in \ intC_in := fun y hy ↦ by
            have hcl : IsClosed C_in := by rw [← hcl_Cin]; exact isClosed_closure
            have hsub : intC_in ⊆ C_in := fun _ ⟨z, hz, h⟩ ↦
              h ▸ ⟨z, TauCeti.jordanInside_subset_filledHull _ hz, rfl⟩
            exact ⟨closure_minimal hsub hcl hy.1,
              fun hin ↦ hy.2 (by rwa [h_intC_in_open.interior_eq])⟩
          rw [Set.disjoint_left]; intro y hyD hyfr
          have hy_intC : y ∈ interior C := h_in_sub hyD
          have hy_nα : y ∉ range α_in := h_intD_in_not_cut y hyD
          obtain ⟨⟨z, hzC, rfl⟩, hyn⟩ := hfr_sub hyfr
          have hz_bd : z.1 ∈ range β_in ∪ range γ_C := by
            by_contra hnot; exact hyn ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hzC, hnot⟩, rfl⟩
          rcases hz_bd with ⟨u, hu⟩ | ⟨u, hu⟩
          · have hz_sph : z.1 ∈ sphere (0 : ℂ) 1 := hu ▸ (hSph' ▸ Or.inl (mem_range_self u))
            obtain ⟨w, hw, hwe⟩ := heC_ball ▸ hy_intC
            have hzw : w = z := eC.injective (Subtype.ext hwe)
            exact (mem_sphere_zero_iff_norm.mp hz_sph).not_lt (mem_ball_zero_iff.mp (hzw ▸ hw))
          · exact hy_nα ⟨u, by
              have h_ap : eC ⟨γ_C u, (eC.symm ⟨α_in u, hα_mem_C u⟩).2⟩ = ⟨α_in u, hα_mem_C u⟩ :=
                eC.apply_symm_apply _
              have h_z : z = ⟨γ_C u, (eC.symm ⟨α_in u, hα_mem_C u⟩).2⟩ := Subtype.ext hu.symm
              rw [h_z]; exact (congrArg Subtype.val h_ap).symm⟩
        rcases h_intD_conn.isPreconnected.subset_or_subset h_intC_in_open
            isClosed_closure.isOpen_compl
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (subset_closure h1)) (fun y hy ↦ by
              by_cases hy_cl : y ∈ closure intC_in
              · left; by_contra hyn
                exact Set.disjoint_left.mp hdisj_fr hy ⟨hy_cl, by rwa [h_intC_in_open.interior_eq]⟩
              · right; exact hy_cl) with hL | hR
        · exact hL
        · exfalso; exact hR hz_D (subset_closure hz_in_bin)
      have hint_eq : intC_in = intD_in := Subset.antisymm h_cin_sub_din h_din_sub_cin
      have hC_in_eq : C_in = D_in := by
        have hcl_C : closure intC_in = C_in :=
          closure_image_jordanInside_eq (fun z ↦ (eC z : S))
            (continuous_subtype_val.comp eC.continuous) hTr'.isJordanCurve_union_left
            (by rw [← hFHU']; exact subset_union_left)
        rw [← hcl_C, hint_eq, hcl_intD_in]
      have hC_out_eq : C_out = C \ intD_v := by
        have hC_union : C_in ∪ C_out = C := by
          ext y; constructor
          · rintro (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) <;> exact (eC z).2
          · intro hy
            let z := eC.symm ⟨y, hy⟩
            have hz_eq : (eC z : S) = y := congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy⟩)
            have hz_mem : z.1 ∈ C_in_C ∪ C_out_C := by rw [hFHU']; exact z.2
            rcases hz_mem with h1 | h2
            · exact Or.inl ⟨z, h1, hz_eq⟩
            · exact Or.inr ⟨z, h2, hz_eq⟩
        have hdisj_Cout_intD : Disjoint C_out intD_v := by
          have hcl_Cout : closure intC_out = C_out :=
            closure_image_jordanInside_eq (fun z ↦ (eC z : S))
              (continuous_subtype_val.comp eC.continuous) hTr'.symm₂₃.isJordanCurve_union_mid
              (by rw [← hFHU']; exact subset_union_right)
          have hdisj_int : Disjoint intC_out intD_v := by
            rw [Set.disjoint_left]; intro y hyC hyD
            have hy_intC : y ∈ interior C := h_intC_out_sub hyC
            have hy_ncc : y ∉ range crosscut_D := fun hcc ↦ (hccD_sub_fr hcc).2 hy_intC
            have hy_de : intD_v \ range crosscut_D = intD_in ∪ intD_out :=
              crosscut_image_sdiff_eq eD (hD_eq ▸ Or.inr hp₁_J) (hD_eq ▸ Or.inr hp₂_J)
                hccD_mem_D rfl rfl (fun _ ↦ rfl) hγD_int hTr hSphU heD_ball
            have hy_union : y ∈ intD_in ∪ intD_out := by rw [← hy_de]; exact ⟨hyD, hy_ncc⟩
            rcases hy_union with hin | hout
            · rw [← hint_eq] at hin
              obtain ⟨z₁, hz₁, rfl⟩ := hyC
              obtain ⟨z₂, hz₂, heq⟩ := hin
              have hzeq : z₁.1 = z₂.1 := congrArg Subtype.val (eC.injective (Subtype.ext heq.symm))
              have hdisj_C := hTr'.disjoint_inside_of_crosscut (by
                rw [hSph', filledHull_sphere_zero_eq 1 zero_le_one, closedBall_sdiff_sphere]
                exact hγC_int)
              rw [← TauCeti.jordanInside_def, ← TauCeti.jordanInside_def] at hdisj_C
              exact Set.disjoint_left.mp hdisj_C (hzeq ▸ hz₂) hz₁
            · exact Set.disjoint_left.mp h_out_disj hout hy_intC
          rw [← hcl_Cout]; exact hdisj_int.closure_left hintD_open
        refine Subset.antisymm
          (subset_sdiff.mpr ⟨by rintro _ ⟨z, _, rfl⟩; exact (eC z).2, hdisj_Cout_intD⟩) ?_
        rintro y ⟨hyC, hy_nD⟩
        by_cases hy_out : y ∈ C_out
        · exact hy_out
        · exfalso
          have hy_in : y ∈ C_in := (hC_union ▸ hyC).resolve_right hy_out
          rw [hC_in_eq] at hy_in
          obtain ⟨z, hz, rfl⟩ := hy_in
          have h_cut_mem : (eD z : S) ∈ range α_in := by
            have hz' : z.1 ∈ intD_in_C ∪ (range δ_in ∪ range γ_D) := by
              rw [TauCeti.jordanInside_union_self]; exact hz
            rcases hz' with h_int | h_bd
            · exact absurd (heD_ball ▸ ⟨z, h_int_sub_ball h_int, rfl⟩) hy_nD
            · rcases h_bd with ⟨u, hu⟩ | ⟨u, hu⟩
              · exact ⟨u, congrArg (fun w : closedBall (0 : ℂ) 1 ↦ (eD w : S)) (Subtype.ext hu)⟩
              · have hu_cc : (eD z : S) = crosscut_D u := by
                  have h_ap : eD ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ =
                      ⟨crosscut_D u, hccD_mem_D u⟩ := eD.apply_symm_apply _
                  have h_z : z = ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ :=
                    Subtype.ext hu.symm
                  rw [h_z]; exact congrArg Subtype.val h_ap
                rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) u.2 with
                  rfl | rfl | hu_oo
                · rw [hu_cc, crosscut_D.source]; exact ⟨0, α_in.source⟩
                · rw [hu_cc, crosscut_D.target]; exact ⟨1, α_in.target⟩
                · exfalso; apply hy_nD; change (eD z : S) ∈ intD_v; rw [hu_cc]
                  exact hccD_int ⟨u, hu_oo, rfl⟩
          obtain ⟨u, hu⟩ := h_cut_mem
          have hγu_Cout : γ_C u ∈ C_out_C := by
            have hmem : γ_C u ∈ C_in_C ∩ C_out_C := by rw [hFHI']; exact mem_range_self u
            exact hmem.2
          have hγu_eq : (eC ⟨γ_C u, hFHU' ▸ Or.inr hγu_Cout⟩ : S) = (eD z : S) := by
            rw [← hu]
            exact congrArg Subtype.val (eC.apply_symm_apply ⟨α_in u, hα_mem_C u⟩)
          exact hy_out ⟨⟨γ_C u, hFHU' ▸ Or.inr hγu_Cout⟩, hγu_Cout, hγu_eq⟩
      let eC_out : C_out_C ≃ₜ C_out :=
        { toFun := fun z ↦
            ⟨(eC ⟨z.1, hFHU' ▸ Or.inr z.2⟩ : S), ⟨⟨z.1, hFHU' ▸ Or.inr z.2⟩, z.2, rfl⟩⟩
          invFun := fun y ↦
            let z := eC.symm ⟨y.1, (hC_out_eq.subset y.2).1⟩
            ⟨z.1, by
              obtain ⟨z₀, hz₀, hze⟩ := y.2
              have hzz : z = z₀ := eC.injective (Subtype.ext
                ((congrArg Subtype.val (eC.apply_symm_apply _)).trans hze.symm))
              exact hzz ▸ hz₀⟩
          left_inv := fun z ↦ Subtype.ext <| by
            change (eC.symm ⟨(eC ⟨z.1, _⟩ : S), _⟩ : ℂ) = z.1
            exact congrArg (fun w : closedBall 0 1 ↦ w.1) (eC.symm_apply_apply ⟨z.1, _⟩)
          right_inv := fun y ↦ Subtype.ext <| by
            change (eC ⟨(eC.symm ⟨y.1, _⟩ : ℂ), _⟩ : S) = y.1
            exact congrArg Subtype.val (eC.apply_symm_apply _)
          continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (eC.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val fun z ↦ hFHU' ▸ Or.inr z.2))) _
          continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
            (eC.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val
              fun y ↦ (hC_out_eq.subset y.2).1))) _ }
      exact ⟨e_out.trans (eC_out.trans (Homeomorph.setCongr hC_out_eq))⟩
    have hz_in_cut : z_D ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range β₁ ∪ range γ_C)} ∨
        z_D ∈ (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) ''
          {z | (z : ℂ) ∈ TauCeti.jordanInside (range β₂ ∪ range γ_C)} := by
      have heq := crosscut_image_sdiff_eq eC
        (frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq hp₁_fr)
        (frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq hp₂_fr)
        hα_mem_C rfl rfl (fun _ ↦ rfl) hγC_int hTrC hSphC_union heC_ball
      have h_mem : z_D ∈ interior C \ range α_in := ⟨h_in_sub hz_D, h_intD_in_not_cut z_D hz_D⟩
      rwa [heq] at h_mem
    rcases hz_in_cut with hz1 | hz2
    · exact h_identify β₁ β₂ hTrC hSphC_union hFHC_union hFHC_inter heC₂ hz1
    · exact h_identify β₂ β₁ hTrC.symm₁₃ (union_comm _ _ ▸ hSphC_union)
        (union_comm _ _ ▸ hFHC_union) (inter_comm _ _ ▸ hFHC_inter) heC₁ hz2
  have h_fr_D : frontier C ∩ D_v ⊆ range crosscut_D := by
    rintro y ⟨hy_fr, hy_D⟩
    have hy_B : y ∈ ψ' '' closedBall (0 : ℂ) 1 := hD_sub_B hy_D
    rw [frontier_cell_eq_biUnion_edges P hC, hGe_bi] at hy_fr
    obtain ⟨i, hi_fr, t, hti⟩ := mem_iUnion₂.mp hy_fr
    have hi_inc : i ∈ Ge.incEdges v := by
      by_contra hnot
      exact Set.disjoint_left.mp (h_noninc i hnot) (hti ▸ mem_range_self t) hy_B
    have hmem_or : (Ge.edge i) t ∈ range (Ge.orientFrom v i) := by
      rw [Ge.range_orientFrom v i]; exact mem_range_self t
    obtain ⟨s, hs⟩ := hmem_or
    rw [hti] at hs
    have hs_le : s ≤ m ⟨i, hi_inc⟩ := by
      by_contra hgt; push Not at hgt
      exact hm_gt ⟨i, hi_inc⟩ s hgt (hs.symm ▸ hy_D)
    rcases hi_uniq i hi_inc hi_fr with hi_eq | hi_eq
    · have hs1 : Ge.orientFrom v i₁ s = y := by rw [← hi_eq]; exact hs
      have hs_le1 : s ≤ t₁ := by subst hi_eq; exact hs_le
      have ht₁_pos : 0 < t₁.1 := (hm_Ioo ⟨i₁, hi₁⟩).1
      let r : ℝ := 1 - s.1 / t₁.1
      have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_one ht₁_pos).mpr hs_le1)
      have hr1 : r ≤ 1 := sub_le_self 1 (div_nonneg s.2.1 ht₁_pos.le)
      refine ⟨⟨r / 2, by linarith, by linarith⟩, ?_⟩
      rw [Path.trans_apply]
      split_ifs with hhalf
      · dsimp [γ₁_rev]; rw [← hs1]; congr 1; apply Subtype.ext
        change (1 - (2 * (r / 2))) * t₁.1 = s.1
        dsimp [r]; field_simp [ht₁_pos.ne']; ring
      · exfalso; apply hhalf; change r / 2 ≤ 1 / 2; linarith
    · have hs2 : Ge.orientFrom v i₂ s = y := by rw [← hi_eq]; exact hs
      have hs_le2 : s ≤ t₂ := by subst hi_eq; exact hs_le
      have ht₂_pos : 0 < t₂.1 := (hm_Ioo ⟨i₂, hi₂⟩).1
      let r : ℝ := s.1 / t₂.1
      have hr0 : 0 ≤ r := div_nonneg s.2.1 ht₂_pos.le
      have hr1 : r ≤ 1 := (div_le_one ht₂_pos).mpr hs_le2
      refine ⟨⟨(r + 1) / 2, by linarith, by linarith⟩, ?_⟩
      rw [Path.trans_apply]
      split_ifs with hhalf
      · have hr_zero : r = 0 := by have : (r + 1) / 2 ≤ 1 / 2 := hhalf; linarith
        have hs0 : s = 0 := Subtype.ext <|
          (div_eq_zero_iff.mp (hr_zero : s.1 / t₂.1 = 0)).resolve_right ht₂_pos.ne'
        exact (congrArg γ₁_rev (Subtype.ext
          (by change 2 * ((r + 1) / 2) = ((1 : I) : ℝ); simp [hr_zero]))).trans
          (γ₁_rev.target.trans (by rw [← hs2, hs0, Ge.orientFrom_zero hi₂]))
      · dsimp [γ₂_fwd]; rw [← hs2]; congr 1; apply Subtype.ext
        change (2 * ((r + 1) / 2) - 1) * t₂.1 = s.1
        dsimp [r]; field_simp [ht₂_pos.ne']; ring
  let intD₁ := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
    {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ₁ ∪ range γ_D)}
  let intD₂ := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
    {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ₂ ∪ range γ_D)}
  have h_side_dich : ∀ (δ_a : Path q₁D q₂D) (hJ_a : TauCeti.IsJordanCurve (range δ_a ∪ range γ_D))
      (hFHU_a : TauCeti.filledHull (range δ_a ∪ range γ_D) ⊆ closedBall (0 : ℂ) 1),
      let intD_a := (fun z : closedBall (0 : ℂ) 1 ↦ (eD z : S)) ''
        {z | (z : ℂ) ∈ TauCeti.jordanInside (range δ_a ∪ range γ_D)}
      intD_a ⊆ interior C ∨ Disjoint intD_a (interior C) := by
    intro δ_a hJ_a hFHU_a intD_a
    have h_conn : IsPreconnected intD_a := isPreconnected_image_jordanInside
      (fun z ↦ (eD z : S)) (continuous_subtype_val.comp eD.continuous) hJ_a hFHU_a
    have h_disj_fr : Disjoint intD_a (frontier C) := by
      rw [Set.disjoint_left]; intro y hy hy_fr
      have hy_D : y ∈ D_v := by obtain ⟨z, _, rfl⟩ := hy; exact (eD z).2
      obtain ⟨u, hu⟩ := h_fr_D ⟨hy_fr, hy_D⟩
      obtain ⟨z, hz, rfl⟩ := hy
      have h_ap : eD ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ =
          ⟨crosscut_D u, hccD_mem_D u⟩ := eD.apply_symm_apply _
      have hz_eq : z = ⟨γ_D u, (eD.symm ⟨crosscut_D u, hccD_mem_D u⟩).2⟩ :=
        eD.injective (Subtype.ext ((congrArg Subtype.val h_ap).trans hu).symm)
      exact (TauCeti.mem_jordanInside_iff.mp hz).2
        (Or.inr ⟨u, congrArg Subtype.val hz_eq.symm⟩)
    have h_cov : intD_a ⊆ interior C ∪ Cᶜ := fun y hy ↦ by
      by_cases hyC : y ∈ C
      · by_cases hy_int : y ∈ interior C
        · exact Or.inl hy_int
        · exact absurd ⟨(P.isClosed_cell hC).closure_eq.symm ▸ hyC, hy_int⟩
            (Set.disjoint_left.mp h_disj_fr hy)
      · exact Or.inr hyC
    rcases h_conn.subset_or_subset isOpen_interior (P.isClosed_cell hC).isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) h_cov with hL | hR
    · exact Or.inl hL
    · exact Or.inr (disjoint_compl_right.mono_left interior_subset |>.symm.mono_left hR)
  have h_intD_sdiff : intD_v \ range crosscut_D = intD₁ ∪ intD₂ :=
    crosscut_image_sdiff_eq eD (hD_eq ▸ Or.inr hp₁_J) (hD_eq ▸ Or.inr hp₂_J)
      hccD_mem_D rfl rfl (fun _ ↦ rfl) hγD_int hTriadD hSphD_union heD_ball
  have h_not_both_disj : ¬ (Disjoint intD₁ (interior C) ∧ Disjoint intD₂ (interior C)) := by
    rintro ⟨hd₁, hd₂⟩
    have hv_cl : v ∈ closure (interior C) := by
      rw [P.closure_interior_cell hC]
      exact frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq hvC
    obtain ⟨w, hw_intD, hw_intC⟩ := mem_closure_iff.mp hv_cl intD_v hintD_open hv_intD
    have hw_ncc : w ∉ range crosscut_D := fun hcc ↦ (hccD_sub_fr hcc).2 hw_intC
    rcases (h_intD_sdiff ▸ ⟨hw_intD, hw_ncc⟩ : w ∈ intD₁ ∪ intD₂) with hw1 | hw2
    · exact Set.disjoint_left.mp hd₁ hw1 hw_intC
    · exact Set.disjoint_left.mp hd₂ hw2 hw_intC
  have h_not_both_sub : ¬ (intD₁ ⊆ interior C ∧ intD₂ ⊆ interior C) := by
    rintro ⟨hs₁, hs₂⟩
    have hC_sub_P : C ⊆ P.carrier := P.carrier_def.symm ▸ subset_biUnion_of_mem (u := id) hC
    have hintD_sub_C : intD_v ⊆ P.carrier := fun y hy ↦ by
      by_cases hy_cc : y ∈ range crosscut_D
      · exact hC_sub_P
          (frontier_subset_closure.trans_eq (P.isClosed_cell hC).closure_eq (hccD_sub_fr hy_cc))
      · rcases (h_intD_sdiff ▸ ⟨hy, hy_cc⟩ : y ∈ intD₁ ∪ intD₂) with h1 | h2
        · exact hC_sub_P (interior_subset (hs₁ h1))
        · exact hC_sub_P (interior_subset (hs₂ h2))
    exact hv_nint (interior_maximal hintD_sub_C hintD_open hv_intD)
  rcases h_side_dich δ₁ hTriadD.isJordanCurve_union_left
      (by rw [← hFHD_union]; exact subset_union_left) with h1_sub | h1_disj
  · rcases h_side_dich δ₂ hTriadD.symm₁₃.isJordanCurve_union_left
        (by rw [← hFHD_union]; exact subset_union_right) with h2_sub | h2_disj
    · exact absurd ⟨h1_sub, h2_sub⟩ h_not_both_sub
    · exact h_split_D δ₁ δ₂ hTriadD hSphD_union hFHD_union hFHD_inter h1_sub h2_disj
  · rcases h_side_dich δ₂ hTriadD.symm₁₃.isJordanCurve_union_left
        (by rw [← hFHD_union]; exact subset_union_right) with h2_sub | h2_disj
    · exact h_split_D δ₂ δ₁ hTriadD.symm₁₃ (union_comm _ _ ▸ hSphD_union)
        (union_comm _ _ ▸ hFHD_union) (inter_comm _ _ ▸ hFHD_inter) h2_sub h1_disj
    · exact absurd ⟨h1_disj, h2_disj⟩ h_not_both_disj

end CompactBorderedSubsurface

end PaperLib
