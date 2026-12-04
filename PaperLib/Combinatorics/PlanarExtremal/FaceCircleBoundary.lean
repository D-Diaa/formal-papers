module

public import PaperLib.Combinatorics.PlanarExtremal.FaceBoundarySides
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Basic
import PaperLib.Combinatorics.PlanarExtremal.FaceLocalChart
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.ArcConstancy
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.BoundaryCluster
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.JordanCurve.Subcontinuum

/-!
# Conformal Circle Boundary Decomposition for Bounded Planar Faces

This module establishes the Carathéodory conformal boundary uniformization and cyclic edge-arc
decomposition for any bounded face `f` of a finite connected topological planar drawing
`(H, ν, γ)` in `ℂ`, proved under standard Lean axioms:

1. `SimpleGraph.edgeFaceMultiplicity_of_isBridge`: a bridge edge meeting the frontier of a face `f`
   has boundary multiplicity `2` on `f`.
2. `SimpleGraph.IsPlanarDrawing.ncard_sphere_fiber_of_mem_edgeInterior`: for any conformal disc
   map `g` onto a face `f` extending continuously to `closedBall 0 1`, every interior point of an
   edge `e` on `frontier (faceSet D f)` has exact boundary fiber cardinality
   `edgeFaceMultiplicity γ f e` (`1` for non-bridges, `2` for bridges).
3. `SimpleGraph.IsPlanarDrawing.exists_faceCircleBoundary`: for any bounded face `f` of a finite
   connected planar drawing `(H, ν, γ)`, the unit circle `sphere 0 1` decomposes into
   `s = faceBoundarySides H ν γ f` strictly increasing corner angles `θ : Fin s → ℝ` in
   `[0, 2π)` mapping to vertices `range ν`, separated by `s` open counterclockwise edge-arcs
   mapped bijectively onto the boundary edge interiors `edgeInterior γ (sideEdge j)`.
-/

public section

open Set Function Metric
open scoped unitInterval Topology

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Bridge edge multiplicity on a planar face -/

private lemma isPreconnected_ball_inter_compl_closedBall {δ : ℝ} (hδ0 : 0 < δ) :
    IsPreconnected (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  let S : Set ℂ := Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ
  let p₀ : ℂ := ((1 + δ / 2 : ℝ) : ℂ)
  have hp₀ : p₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_eq_norm, p₀]
      have hsub : ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ0)]; linarith
    · simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, p₀,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + δ / 2)]; linarith
  refine IsConnected.isPreconnected (IsPathConnected.isConnected ⟨p₀, hp₀, fun z hz ↦ ?_⟩)
  have hzB : ‖z - 1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
  have hz1 : 1 < ‖z‖ := by
    simpa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hz.2
  let r : ℝ := ‖z‖; let θ : ℝ := Complex.arg z
  have hnorm_sq : ∀ α : ℝ,
      ‖(r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - 1‖ ^ 2 =
        r ^ 2 - 2 * r * Real.cos α + 1 := fun α ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - 1).re = r * Real.cos α - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - 1).im = r * Real.sin α := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq α]
  have hθ_sq : r ^ 2 - 2 * r * Real.cos θ + 1 < δ ^ 2 := by
    rw [← hnorm_sq θ, Complex.norm_mul_exp_arg_mul_I z]
    exact (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mpr hzB
  let γ₁ : _root_.Path z (r : ℂ) :=
    { toFun := fun t ↦ (r : ℂ) * Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [r, θ, Complex.norm_mul_exp_arg_mul_I]
      target' := by simp }
  have hγ₁_sub : ∀ t : I, γ₁ t ∈ S := fun t ↦ by
    have hcos : Real.cos θ ≤ Real.cos ((1 - (t : ℝ)) * θ) := by
      rw [← Real.cos_abs θ, ← Real.cos_abs ((1 - (t : ℝ)) * θ)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Complex.abs_arg_le_pi z) ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) hδ0.le).mp ?_
      dsimp only [γ₁, _root_.Path.coe_mk_mk]; rw [hnorm_sq ((1 - (t : ℝ)) * θ)]; nlinarith [hz1]
    · simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, γ₁,
        _root_.Path.coe_mk_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < r), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz1
  have hr_lt : r < 1 + δ := by
    have h1 := hγ₁_sub 1; rw [γ₁.target] at h1
    have hd : ‖(r : ℂ) - 1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using h1.1
    have hsub : (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hd; linarith
  let γ₂ : _root_.Path (r : ℂ) p₀ :=
    { toFun := fun t ↦ (((1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2) : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [p₀] }
  have hγ₂_sub : ∀ t : I, γ₂ t ∈ S := fun t ↦ by
    have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hu1 : 1 < (1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2) := by nlinarith
    have hu2 : (1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2) < 1 + δ := by nlinarith
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_eq_norm, γ₂, _root_.Path.coe_mk_mk]
      have hsub : (((1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2) : ℝ) : ℂ) - 1 =
          (((1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, γ₂,
        _root_.Path.coe_mk_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < (1 - (t : ℝ)) * r + (t : ℝ) * (1 + δ / 2))]
      exact hu1
  exact (JoinedIn.symm ⟨γ₂, hγ₂_sub⟩).trans (JoinedIn.symm ⟨γ₁, hγ₁_sub⟩)

private lemma faceSet_disjoint_of_ne' {D : Set ℂ} {f₁ f₂ : ConnectedComponents ↥Dᶜ}
    (hne : f₁ ≠ f₂) : Disjoint (faceSet D f₁) (faceSet D f₂) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨x₁, hx₁, rfl, h1⟩ := exists_faceSet_eq_connectedComponentIn f₁
  obtain ⟨x₂, hx₂, rfl, h2⟩ := exists_faceSet_eq_connectedComponentIn f₂
  rw [h1] at hz₁; rw [h2] at hz₂
  exact hne ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₁ hx₂).mpr
    ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm))

/-- For a bridge edge `e ∈ H.edgeSet` in a finite planar drawing, `edgeFaceMultiplicity γ f e`
is `2` when `edgeInterior γ e` meets `frontier (faceSet D_H f)` and `0` otherwise. -/
theorem edgeFaceMultiplicity_of_isBridge [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) {e : Sym2 V}
    (he : e ∈ H.edgeSet) (hbr : H.IsBridge e) :
    edgeFaceMultiplicity γ f e = by
      classical
      exact if (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty
        then 2 else 0 := by
  classical
  rw [edgeFaceMultiplicity_def]; split_ifs with h1 h2
  · exfalso
    obtain ⟨f', hne, hne'⟩ := h2; obtain ⟨z, hze, hzfr⟩ := h1
    have hzfr' := hD.edgeInterior_subset_frontier_of_inter_nonempty f' he hne' hze
    obtain ⟨N, N₁, N₂, hN_open, hN₁_open, hN₂_open, hzN, hdisj, hNface, _, hAll⟩ :=
      (hD.exists_local_face_sides_of_mem_edgeInterior f he hze hzfr).2 hbr
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨φ, δ, hδ0, _, hφ1, hND, _⟩ :=
      hD.exists_local_circle_chart_of_mem_edgeInterior he hze
    obtain ⟨r, hr0, hball_N⟩ :=
      Metric.isOpen_iff.mp (hN_open.preimage φ.continuous) (1 : ℂ) (by simpa [hφ1] using hzN)
    let δ' : ℝ := min δ r; have hδ'0 : 0 < δ' := lt_min hδ0 hr0
    let B' : Set ℂ := Metric.ball (1 : ℂ) δ'; let D := planarDrawingSet H ν γ
    let A₁ : Set ℂ := φ '' (B' ∩ Metric.ball (0 : ℂ) 1)
    let A₂ : Set ℂ := φ '' (B' ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ)
    have hB'N : φ '' B' ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩; exact hball_N (Metric.ball_subset_ball (min_le_right _ _) hx)
    have hB'Dc : (φ '' B') ∩ Dᶜ = A₁ ∪ A₂ := by
      ext w; constructor
      · rintro ⟨⟨x, hxB, rfl⟩, hxDc⟩
        have hxne : ‖x‖ ≠ 1 := fun hnorm ↦ hxDc (show φ x ∈ (φ '' Metric.ball (1 : ℂ) δ) ∩ D by
          rw [hND]; exact ⟨x, ⟨Metric.ball_subset_ball (min_le_left _ _) hxB,
            by simpa [Metric.mem_sphere] using hnorm⟩, rfl⟩).2
        exact (lt_or_gt_of_ne hxne).imp
          (fun hlt ↦ ⟨x, ⟨hxB, by simpa [Metric.mem_ball] using hlt⟩, rfl⟩)
          (fun hgt ↦ ⟨x, ⟨hxB, by simpa [Metric.mem_closedBall, not_le] using hgt⟩, rfl⟩)
      · have hnot : ∀ x ∈ B', x ∉ Metric.sphere (0 : ℂ) 1 → φ x ∉ D := fun x hxB hxS hxD ↦ by
          obtain ⟨y, ⟨_, hyS⟩, hEq⟩ := (show φ x ∈ φ '' (Metric.ball (1 : ℂ) δ ∩
              Metric.sphere (0 : ℂ) 1) by
            rw [← hND]; exact ⟨⟨x, Metric.ball_subset_ball (min_le_left _ _) hxB, rfl⟩, hxD⟩)
          exact hxS (φ.injective hEq ▸ hyS)
        rintro (⟨x, ⟨hxB, hx1⟩, rfl⟩ | ⟨x, ⟨hxB, hx2⟩, rfl⟩)
        · exact ⟨⟨x, hxB, rfl⟩, hnot x hxB fun hs ↦ by
            simp only [Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hx1 hs; linarith⟩
        · exact ⟨⟨x, hxB, rfl⟩, hnot x hxB fun hs ↦ by
            simp only [mem_compl_iff, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
              not_le] at hx2 hs; linarith⟩
    have hA₁_pre : IsPreconnected A₁ :=
      ((convex_ball (1 : ℂ) δ').inter (convex_ball (0 : ℂ) 1)).isPreconnected.image φ
        φ.continuous.continuousOn
    have hA₂_pre : IsPreconnected A₂ :=
      (isPreconnected_ball_inter_compl_closedBall hδ'0).image φ φ.continuous.continuousOn
    have hsub_of_meet : ∀ {A : Set ℂ} {g : ConnectedComponents ↥Dᶜ},
        IsPreconnected A → A ⊆ Dᶜ → (A ∩ faceSet D g).Nonempty → A ⊆ faceSet D g := by
      intro A g hApre hADc ⟨q, hqA, hqg⟩
      obtain ⟨x, hx, rfl, hgeq⟩ := exists_faceSet_eq_connectedComponentIn g
      rw [hgeq] at hqg ⊢; rw [connectedComponentIn_eq hqg]
      exact hApre.subset_connectedComponentIn hqA hADc
    have hcontra : ∀ {A B : Set ℂ}, (φ '' B') ∩ Dᶜ = A ∪ B →
        IsPreconnected A → IsPreconnected B → A ⊆ N → B ⊆ N →
        (A ∩ faceSet D f').Nonempty → False := by
      intro A B hAB hApre hBpre _ hBN hAf'ne
      have hADc : A ⊆ Dᶜ := fun w hw ↦ (show w ∈ (φ '' B') ∩ Dᶜ by rw [hAB]; exact Or.inl hw).2
      have hBDc : B ⊆ Dᶜ := fun w hw ↦ (show w ∈ (φ '' B') ∩ Dᶜ by rw [hAB]; exact Or.inr hw).2
      have hAf' : A ⊆ faceSet D f' := hsub_of_meet hApre hADc hAf'ne
      have hsubB : (φ '' B') ∩ faceSet D f ⊆ B := fun w ⟨hwB', hwf⟩ ↦ by
        rcases (show w ∈ A ∪ B by rw [← hAB]; exact ⟨hwB', faceSet_subset_compl f hwf⟩) with h1 | h2
        · exact (Set.disjoint_left.mp (faceSet_disjoint_of_ne' hne) (hAf' h1) hwf).elim
        · exact h2
      have hB'open : IsOpen (φ '' B') := φ.isOpenMap _ Metric.isOpen_ball
      have hzB' : z ∈ φ '' B' := ⟨1, Metric.mem_ball_self hδ'0, hφ1⟩
      obtain ⟨q₁, hq₁B', hq₁N₁⟩ :=
        _root_.mem_closure_iff.mp (hAll z ⟨hzN, hze⟩).1 (φ '' B') hB'open hzB'
      obtain ⟨q₂, hq₂B', hq₂N₂⟩ :=
        _root_.mem_closure_iff.mp (hAll z ⟨hzN, hze⟩).2.1 (φ '' B') hB'open hzB'
      have hq₁f : q₁ ∈ faceSet D f :=
        (show q₁ ∈ N ∩ faceSet D f by rw [hNface]; exact Or.inl hq₁N₁).2
      have hq₂f : q₂ ∈ faceSet D f :=
        (show q₂ ∈ N ∩ faceSet D f by rw [hNface]; exact Or.inr hq₂N₂).2
      have hBf : B ⊆ faceSet D f := hsub_of_meet hBpre hBDc ⟨q₁, hsubB ⟨hq₁B', hq₁f⟩, hq₁f⟩
      have hBcov : B ⊆ N₁ ∪ N₂ := fun w hwB ↦ by rw [← hNface]; exact ⟨hBN hwB, hBf hwB⟩
      obtain ⟨_, _, hw1, hw2⟩ := hBpre N₁ N₂ hN₁_open hN₂_open hBcov
        ⟨q₁, hsubB ⟨hq₁B', hq₁f⟩, hq₁N₁⟩ ⟨q₂, hsubB ⟨hq₂B', hq₂f⟩, hq₂N₂⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    obtain ⟨w', hw'B, hw'f'⟩ := _root_.mem_closure_iff.mp hzfr'.1 (φ '' B')
      (φ.isOpenMap _ Metric.isOpen_ball) ⟨1, Metric.mem_ball_self hδ'0, hφ1⟩
    rcases (show w' ∈ A₁ ∪ A₂ by rw [← hB'Dc]; exact ⟨hw'B, faceSet_subset_compl f' hw'f'⟩) with
      h1 | h2
    · exact hcontra hB'Dc hA₁_pre hA₂_pre ((image_mono inter_subset_left).trans hB'N)
        ((image_mono inter_subset_left).trans hB'N) ⟨w', h1, hw'f'⟩
    · exact hcontra (hB'Dc.trans (union_comm A₁ A₂)) hA₂_pre hA₁_pre
        ((image_mono inter_subset_left).trans hB'N) ((image_mono inter_subset_left).trans hB'N)
        ⟨w', h2, hw'f'⟩
  · rfl
  · rfl

/-! ### 2. Conformal boundary fibers and exact fiber count on edge interiors -/

private lemma image_sphere_eq_frontier {g : ℂ → ℂ} {Ω : Set ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω) :
    g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  rw [← frontier_ball (0 : ℂ) one_ne_zero]
  exact (TauCeti.image_frontier_eq_frontier_image Metric.isOpen_ball Metric.isBounded_ball hgd
    hgbij.injOn (hcl.symm ▸ hgc) (fun _ _ ↦ rfl)).trans (congrArg frontier hgbij.image_eq)

private lemma subsingleton_of_isPreconnected_subset_sphere_fiber {g : ℂ → ℂ} {c : ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgi : Set.InjOn g (Metric.ball (0 : ℂ) 1))
    {S : Set ℂ} (hS : S ⊆ {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = c}) (hpre : IsPreconnected S) :
    S.Subsingleton := by
  let F : Set ℂ := Metric.sphere (0 : ℂ) 1 ∩ g ⁻¹' {c}
  have hF_closed : IsClosed F :=
    (hgc.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed isClosed_sphere
      isClosed_singleton
  let T : Set ℂ := closure S
  have hTF : T ⊆ F := hF_closed.closure_subset_iff.mpr fun z hz ↦ ⟨(hS hz).1, (hS hz).2⟩
  have hTS : T ⊆ Metric.sphere (0 : ℂ) 1 := hTF.trans inter_subset_left
  have hT_comp : IsCompact T := (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset isClosed_closure hTS
  have hT_dense : T ⊆ closure (Metric.sphere (0 : ℂ) 1 \ T) := fun x hxT ↦ by
    rw [_root_.mem_closure_iff]; intro U hU hxU
    have hnc := TauCeti.not_eqOn_const_inter_sphere_of_injOn zero_lt_one hU
      (hgc.mono inter_subset_right) hgd hgi ⟨x, hxU, hTS hxT⟩ c
    have hex : ∃ y ∈ U ∩ Metric.sphere (0 : ℂ) 1, g y ≠ c := by
      by_contra hno; push Not at hno; exact hnc fun y hy ↦ hno y hy
    obtain ⟨y, ⟨hyU, hyS⟩, hyg⟩ := hex
    exact ⟨y, hyU, hyS, fun hyT ↦ hyg (hTF hyT).2⟩
  exact ((TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).subsingleton_of_subset_closure_sdiff
    hTS hT_comp hpre.closure hT_dense).anti subset_closure

private lemma not_forall_eq_circleExp_Ioo {g : ℂ → ℂ} {a b : ℝ} (hab : a < b) (c : ℂ)
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgi : Set.InjOn g (Metric.ball (0 : ℂ) 1)) :
    ¬ ∀ θ ∈ Ioo a b, g (Circle.exp θ : ℂ) = c := by
  intro hall
  let S : Set ℂ := (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) '' Ioo a b
  have hsub := subsingleton_of_isPreconnected_subset_sphere_fiber hgc hgd hgi
    (S := S) (by rintro _ ⟨θ, hθ, rfl⟩; exact ⟨by simp, hall θ hθ⟩)
    (isPreconnected_Ioo.image _ (continuous_subtype_val.comp Circle.exp.continuous).continuousOn)
  let d : ℝ := min ((b - a) / 3) (Real.pi / 2)
  have hd0 : 0 < d := lt_min (by linarith) (by positivity)
  have hd1 : d ≤ (b - a) / 3 := min_le_left _ _
  have hd2 : d ≤ Real.pi / 2 := min_le_right _ _
  have hEq : Circle.exp (a + d) = Circle.exp (a + 2 * d) := Subtype.ext <|
    hsub ⟨a + d, ⟨by linarith, by linarith⟩, rfl⟩ ⟨a + 2 * d, ⟨by linarith, by linarith⟩, rfl⟩
  linarith [Circle.exp_injOn_Ico (a := a + d) (b := a + d + 2 * Real.pi) (by linarith)
    ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hEq]

private lemma exists_notMem_finite_on_circleExp_Ioo {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgi : Set.InjOn g (Metric.ball (0 : ℂ) 1))
    {A : Set ℂ} (hA : A.Finite) :
    ∀ {a b : ℝ}, a < b → ∃ θ ∈ Ioo a b, g (Circle.exp θ : ℂ) ∉ A := by
  have hcont : Continuous (fun θ : ℝ ↦ g (Circle.exp θ : ℂ)) :=
    hgc.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous) fun θ ↦ by simp
  refine Set.Finite.induction_on A hA ?_ ?_
  · intro a b hab; exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by simp⟩
  · intro c A _ _ ih a b hab
    have hex : ∃ θ₀ ∈ Ioo a b, g (Circle.exp θ₀ : ℂ) ≠ c := by
      by_contra hno; push Not at hno; exact not_forall_eq_circleExp_Ioo hab c hgc hgd hgi hno
    obtain ⟨θ₀, hθ₀, hne⟩ := hex
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_compl_singleton.preimage hcont).inter isOpen_Ioo) θ₀ ⟨hne, hθ₀⟩
    obtain ⟨θ, hθI, hθA⟩ := ih (show θ₀ - δ / 2 < θ₀ + δ / 2 by linarith)
    have hmem := hball (show θ ∈ Metric.ball θ₀ δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθI.1, hθI.2])
    exact ⟨θ, hmem.2, fun h ↦ h.elim hmem.1 hθA⟩

private lemma exists_unique_cluster_of_side {g : ℂ → ℂ} {Ω N₁ : Set ℂ} {z : ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    (hN₁_sub : N₁ ⊆ Ω) (hzfr : z ∈ frontier Ω) (hzcl : z ∈ closure N₁)
    (hApp : TauCeti.IsPreconnectedApproachAt N₁ z) :
    ∃ ζ₁ ∈ Metric.sphere (0 : ℂ) 1, g ζ₁ = z ∧
      TauCeti.clusterSetOn (invFunOn g (Metric.ball (0 : ℂ) 1)) N₁ z = {ζ₁} := by
  let gInv := invFunOn g (Metric.ball (0 : ℂ) 1)
  have hgInv_cont : ContinuousOn gInv Ω := by
    rw [← hgbij.image_eq]; exact (hgd.invFunOn Metric.isOpen_ball hgbij.injOn).continuousOn
  have hK_conn : IsConnected (TauCeti.clusterSetOn gInv N₁ z) :=
    TauCeti.isConnected_clusterSetOn (isCompact_closedBall (0 : ℂ) 1)
      (fun _ hw ↦ ball_subset_closedBall (hgbij.surjOn.mapsTo_invFunOn (hN₁_sub hw)))
      (hgInv_cont.mono hN₁_sub) hzcl hApp
  have hK_sub : TauCeti.clusterSetOn gInv N₁ z ⊆ {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z} := by
    have h2 : TauCeti.clusterSetOn gInv Ω z = {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z} := by
      have h := TauCeti.clusterSetOn_invFunOn_eq_boundary_fiber hgbij.injOn
        ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hgc) (fun _ _ ↦ rfl)
        (hgbij.image_eq.symm ▸ hzfr)
      rwa [hgbij.image_eq, frontier_ball (0 : ℂ) one_ne_zero] at h
    exact (TauCeti.clusterSetOn_mono hN₁_sub).trans (le_of_eq h2)
  have hsub := subsingleton_of_isPreconnected_subset_sphere_fiber hgc hgd hgbij.injOn hK_sub
    hK_conn.isPreconnected
  obtain ⟨ζ₁, hζ₁⟩ := hK_conn.nonempty
  exact ⟨ζ₁, (hK_sub hζ₁).1, (hK_sub hζ₁).2,
    Set.ext fun _ ↦ ⟨fun hw ↦ hsub hw hζ₁, fun hw ↦ hw ▸ hζ₁⟩⟩

private lemma mem_clusterSetOn_of_ball_mapsTo_side {g : ℂ → ℂ} {Ω N₁ : Set ℂ} {z ζ : ℂ} {δ : ℝ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    (hζS : ζ ∈ Metric.sphere (0 : ℂ) 1) (hζg : g ζ = z) (hδ0 : 0 < δ)
    (hmaps : g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N₁) :
    ζ ∈ TauCeti.clusterSetOn (invFunOn g (Metric.ball (0 : ℂ) 1)) N₁ z := by
  rw [TauCeti.mem_clusterSetOn_iff_forall_exists]; intro ε hε r hr
  obtain ⟨η, hη0, hη⟩ :=
    Metric.continuousWithinAt_iff.mp (hgc ζ (sphere_subset_closedBall hζS)) r hr
  let ρ : ℝ := min (min δ ε) η
  have hρ0 : 0 < ρ := lt_min (lt_min hδ0 hε) hη0
  have hζcl : ζ ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hζS
  obtain ⟨w, hwB, hwρ⟩ := Metric.mem_closure_iff.mp hζcl ρ hρ0
  have hwd : Dist.dist w ζ < ρ := by rwa [_root_.dist_comm]
  refine ⟨g w, hmaps ⟨w, ⟨hwB, hwd.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩, rfl⟩,
    by simpa only [hζg] using hη (ball_subset_closedBall hwB) (hwd.trans_le (min_le_right _ _)),
    by rw [hgbij.invOn_invFunOn.1 hwB]
       exact hwd.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩

private lemma notMem_clusterSetOn_of_ball_mapsTo_disjoint_side {g : ℂ → ℂ} {Ω N₁ N₂ : Set ℂ}
    {z ζ : ℂ} {δ : ℝ} (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    (hN₂_sub : N₂ ⊆ Ω) (hdisj : Disjoint N₁ N₂) (hδ0 : 0 < δ)
    (hmaps : g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N₁) :
    ζ ∉ TauCeti.clusterSetOn (invFunOn g (Metric.ball (0 : ℂ) 1)) N₂ z := fun hmem ↦ by
  obtain ⟨y, hyN₂, _, hyδ⟩ :=
    TauCeti.mem_clusterSetOn_iff_forall_exists.mp hmem δ hδ0 1 zero_lt_one
  exact Set.disjoint_left.mp hdisj
    ((hgbij.invOn_invFunOn.2 (hN₂_sub hyN₂)) ▸
      hmaps ⟨_, ⟨hgbij.surjOn.mapsTo_invFunOn (hN₂_sub hyN₂), hyδ⟩, rfl⟩) hyN₂

private lemma exists_ball_mapsTo_side_of_local_two_sides {g : ℂ → ℂ} {Ω N N₁ N₂ : Set ℂ} {z ζ : ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    (hN_open : IsOpen N) (hN₁_open : IsOpen N₁) (hN₂_open : IsOpen N₂)
    (hdisj : Disjoint N₁ N₂) (hNΩ : N ∩ Ω = N₁ ∪ N₂)
    (hzN : z ∈ N) (hζS : ζ ∈ Metric.sphere (0 : ℂ) 1) (hζg : g ζ = z) :
    ∃ δ > 0, g '' (Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N ∧
      (g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N₁ ∨
       g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N₂) := by
  obtain ⟨r, hr0, hball_N⟩ := Metric.isOpen_iff.mp hN_open z hzN
  obtain ⟨δ, hδ0, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hgc ζ (sphere_subset_closedBall hζS)) r hr0
  have hcl_maps : g '' (Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N := by
    rintro _ ⟨w, ⟨hwcl, hwδ⟩, rfl⟩
    exact hball_N (by simpa only [Metric.mem_ball, hζg] using hδ hwcl hwδ)
  have hB_pre : IsPreconnected (g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ)) :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball ζ δ)).isPreconnected.image g
      (hgc.mono (inter_subset_left.trans ball_subset_closedBall))
  have hB_cov : g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ⊆ N₁ ∪ N₂ := by
    rintro _ ⟨w, ⟨hw1, hwδ⟩, rfl⟩; rw [← hNΩ]
    exact ⟨hcl_maps ⟨w, ⟨ball_subset_closedBall hw1, hwδ⟩, rfl⟩, hgbij.mapsTo hw1⟩
  refine ⟨δ, hδ0, hcl_maps, ?_⟩
  by_cases h1 : (g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ δ) ∩ N₁).Nonempty
  · refine Or.inl fun y hy ↦ (hB_cov hy).elim id fun hy2 ↦ ?_
    obtain ⟨_, _, hq1, hq2⟩ := hB_pre N₁ N₂ hN₁_open hN₂_open hB_cov h1 ⟨y, hy, hy2⟩
    exact (Set.disjoint_left.mp hdisj hq1 hq2).elim
  · exact Or.inr fun y hy ↦ (hB_cov hy).elim (fun hy1 ↦ (h1 ⟨y, hy, hy1⟩).elim) id

/-- **Exact boundary fiber count on edge interiors**: if `g` maps `ball 0 1` conformally onto a
face `f` of a finite planar drawing `(H, ν, γ)` and extends continuously to `closedBall 0 1`, then
every interior point `z` of an edge `e ∈ H.edgeSet` on `frontier (faceSet D f)` has exact boundary
fiber cardinality `edgeFaceMultiplicity γ f e` (`1` for a non-bridge, `2` for a bridge). -/
theorem IsPlanarDrawing.ncard_sphere_fiber_of_mem_edgeInterior [Finite V]
    {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) (faceSet (planarDrawingSet H ν γ) f))
    {e : Sym2 V} (he : e ∈ H.edgeSet)
    {z : ℂ} (hz : z ∈ edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)) :
    {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z}.ncard = edgeFaceMultiplicity γ f e := by
  classical
  let Ω := faceSet (planarDrawingSet H ν γ) f
  have hfr : g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := image_sphere_eq_frontier hgc hgd hgbij
  by_cases hbr : H.IsBridge e
  · rw [edgeFaceMultiplicity_of_isBridge hD f he hbr,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨z, hz⟩).elim]
    obtain ⟨N, N₁, N₂, hN_open, hN₁_open, hN₂_open, hzN, hdisj, hNΩ, _, hAll⟩ :=
      (hD.exists_local_face_sides_of_mem_edgeInterior f he hz.1 hz.2).2 hbr
    have hN₁_sub : N₁ ⊆ Ω := fun w hw ↦ (show w ∈ N ∩ Ω by rw [hNΩ]; exact Or.inl hw).2
    have hN₂_sub : N₂ ⊆ Ω := fun w hw ↦ (show w ∈ N ∩ Ω by rw [hNΩ]; exact Or.inr hw).2
    obtain ⟨hzcl1, hzcl2, hApp1, hApp2⟩ := hAll z ⟨hzN, hz.1⟩
    obtain ⟨ζ₁, hζ₁S, hζ₁g, hK₁⟩ :=
      exists_unique_cluster_of_side hgc hgd hgbij hN₁_sub hz.2 hzcl1 hApp1
    obtain ⟨ζ₂, hζ₂S, hζ₂g, hK₂⟩ :=
      exists_unique_cluster_of_side hgc hgd hgbij hN₂_sub hz.2 hzcl2 hApp2
    have hne : ζ₁ ≠ ζ₂ := fun hEq ↦ by
      obtain ⟨δ, hδ0, _, hside⟩ := exists_ball_mapsTo_side_of_local_two_sides hgc hgbij hN_open
        hN₁_open hN₂_open hdisj hNΩ hzN hζ₁S hζ₁g
      rcases hside with h1 | h2
      · exact notMem_clusterSetOn_of_ball_mapsTo_disjoint_side hgbij hN₂_sub hdisj hδ0 h1
          (by rw [hK₂, hEq]; exact mem_singleton ζ₂)
      · exact notMem_clusterSetOn_of_ball_mapsTo_disjoint_side hgbij hN₁_sub hdisj.symm hδ0 h2
          (by rw [hK₁]; exact mem_singleton ζ₁)
    have hfib : {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z} = {ζ₁, ζ₂} := by
      ext ζ; constructor
      · rintro ⟨hζS, hζg⟩
        obtain ⟨δ, hδ0, _, hside⟩ := exists_ball_mapsTo_side_of_local_two_sides hgc hgbij hN_open
          hN₁_open hN₂_open hdisj hNΩ hzN hζS hζg
        exact hside.imp
          (fun h1 ↦ mem_singleton_iff.mp (hK₁ ▸ mem_clusterSetOn_of_ball_mapsTo_side hgc hgbij
            hζS hζg hδ0 h1))
          (fun h2 ↦ mem_singleton_iff.mp (hK₂ ▸ mem_clusterSetOn_of_ball_mapsTo_side hgc hgbij
            hζS hζg hδ0 h2))
      · rintro (rfl | rfl); exacts [⟨hζ₁S, hζ₁g⟩, ⟨hζ₂S, hζ₂g⟩]
    rw [hfib, Set.ncard_pair hne]
  · rw [edgeFaceMultiplicity_of_not_isBridge hD f he hbr,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨z, hz⟩).elim]
    obtain ⟨N, _, hzN, hApp, _⟩ :=
      (hD.exists_local_face_sides_of_mem_edgeInterior f he hz.1 hz.2).1 hbr
    have hsub := TauCeti.subsingleton_sphere_fiber_of_isPreconnectedApproachAt hgd hgbij.injOn hgc
      (fun _ _ ↦ rfl) (hgbij.image_eq.symm ▸ hApp z ⟨hzN, hz.1⟩)
    obtain ⟨ζ₀, hζ₀S, hζ₀g⟩ := hfr.symm ▸ hz.2
    have hfib : {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z} = {ζ₀} :=
      Set.ext fun _ ↦ ⟨fun hζ ↦ hsub hζ ⟨hζ₀S, hζ₀g⟩, fun h ↦ h ▸ ⟨hζ₀S, hζ₀g⟩⟩
    rw [hfib, Set.ncard_singleton]

private lemma local_injOn_of_mem_edgeInterior [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) (faceSet (planarDrawingSet H ν γ) f))
    {e : Sym2 V} (he : e ∈ H.edgeSet) {ζ₀ : ℂ} (hζ₀S : ζ₀ ∈ Metric.sphere (0 : ℂ) 1)
    (hζ₀e : g ζ₀ ∈ edgeInterior γ e) :
    ∃ δ > 0, Set.InjOn g (Metric.sphere (0 : ℂ) 1 ∩ Metric.ball ζ₀ δ ∩ g ⁻¹' edgeInterior γ e) := by
  let Ω := faceSet (planarDrawingSet H ν γ) f
  have hfr : g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := image_sphere_eq_frontier hgc hgd hgbij
  have hzfr : g ζ₀ ∈ frontier Ω := hfr ▸ mem_image_of_mem g hζ₀S
  by_cases hbr : H.IsBridge e
  · obtain ⟨N, N₁, N₂, hN_open, hN₁_open, hN₂_open, hzN, hdisj, hNΩ, _, hAll⟩ :=
      (hD.exists_local_face_sides_of_mem_edgeInterior f he hζ₀e hzfr).2 hbr
    obtain ⟨δ, hδ0, hclN, hside⟩ := exists_ball_mapsTo_side_of_local_two_sides hgc hgbij hN_open
      hN₁_open hN₂_open hdisj hNΩ hzN hζ₀S rfl
    have hstep : ∀ {M : Set ℂ} {ζ₁ ζ₂ : ℂ}, M ⊆ Ω →
        g '' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball ζ₀ δ) ⊆ M →
        ζ₁ ∈ Metric.sphere (0 : ℂ) 1 ∩ Metric.ball ζ₀ δ →
        ζ₂ ∈ Metric.sphere (0 : ℂ) 1 ∩ Metric.ball ζ₀ δ →
        g ζ₁ = g ζ₂ → g ζ₁ ∈ closure M → TauCeti.IsPreconnectedApproachAt M (g ζ₁) →
        ζ₁ = ζ₂ := by
      intro M ζ₁ ζ₂ hMsub hMmaps h₁ h₂ hEq hcl hApp
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ₁ h₁.2
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ₂ h₂.2
      obtain ⟨_, _, _, hK⟩ := exists_unique_cluster_of_side hgc hgd hgbij hMsub
        (hfr ▸ mem_image_of_mem g h₁.1) hcl hApp
      have hm₁ := mem_clusterSetOn_of_ball_mapsTo_side hgc hgbij h₁.1 rfl hr₁
        ((image_mono (inter_subset_inter_right _ hB₁)).trans hMmaps)
      have hm₂ := mem_clusterSetOn_of_ball_mapsTo_side hgc hgbij h₂.1 hEq.symm hr₂
        ((image_mono (inter_subset_inter_right _ hB₂)).trans hMmaps)
      exact (mem_singleton_iff.mp (hK ▸ hm₁)).trans (mem_singleton_iff.mp (hK ▸ hm₂)).symm
    refine ⟨δ, hδ0, fun ζ₁ h₁ ζ₂ h₂ hEq ↦ ?_⟩
    obtain ⟨hcl1, hcl2, hApp1, hApp2⟩ := hAll (g ζ₁)
      ⟨hclN ⟨ζ₁, ⟨sphere_subset_closedBall h₁.1.1, h₁.1.2⟩, rfl⟩, h₁.2⟩
    rcases hside with h1 | h2
    · exact hstep (fun w hw ↦ (show w ∈ N ∩ Ω by rw [hNΩ]; exact Or.inl hw).2)
        h1 h₁.1 h₂.1 hEq hcl1 hApp1
    · exact hstep (fun w hw ↦ (show w ∈ N ∩ Ω by rw [hNΩ]; exact Or.inr hw).2)
        h2 h₁.1 h₂.1 hEq hcl2 hApp2
  · refine ⟨1, zero_lt_one, fun ζ₁ h₁ ζ₂ h₂ hEq ↦ ?_⟩
    obtain ⟨N, _, hzN, hApp, _⟩ := (hD.exists_local_face_sides_of_mem_edgeInterior f he h₁.2
      (hfr ▸ mem_image_of_mem g h₁.1.1)).1 hbr
    exact TauCeti.subsingleton_sphere_fiber_of_isPreconnectedApproachAt hgd hgbij.injOn hgc
      (fun _ _ ↦ rfl) (hgbij.image_eq.symm ▸ hApp (g ζ₁) ⟨hzN, h₁.2⟩) ⟨h₁.1.1, rfl⟩
      ⟨h₂.1.1, hEq.symm⟩

/-! ### 3. Local injectivity on open intervals and circle-arc components -/

private lemma not_isMinOn_interior_of_local_injOn {α : ℝ → ℝ} {a b x y m : ℝ}
    (hcont : ContinuousOn α (Ioo a b))
    (hloc : ∀ t ∈ Ioo a b, ∃ δ > 0, InjOn α (Ioo (t - δ) (t + δ) ∩ Ioo a b))
    (hxy : Icc x y ⊆ Ioo a b) (hm : m ∈ Ioo x y) (hmin : IsMinOn α (Icc x y) m) : False := by
  obtain ⟨δ, hδ0, hinj⟩ := hloc m (hxy ⟨hm.1.le, hm.2.le⟩)
  let ρ : ℝ := min (min (m - x) (y - m)) (δ / 2)
  have hρ0 : 0 < ρ := lt_min (lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2)) (half_pos hδ0)
  have hρ1 : ρ ≤ m - x := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ y - m := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ ≤ δ / 2 := min_le_right _ _
  have hl_mem : m - ρ ∈ Icc x y := ⟨by linarith, by linarith [hm.2]⟩
  have hr_mem : m + ρ ∈ Icc x y := ⟨by linarith [hm.1], by linarith⟩
  have hsub_loc : Icc (m - ρ) (m + ρ) ⊆ Ioo (m - δ) (m + δ) ∩ Ioo a b := fun t ht ↦
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxy ⟨hl_mem.1.trans ht.1, ht.2.trans hr_mem.2⟩⟩
  have hlt_l : α m < α (m - ρ) := lt_of_le_of_ne (hmin hl_mem) fun hEq ↦ by
    linarith [hinj (hsub_loc ⟨by linarith, by linarith⟩) (hsub_loc ⟨le_rfl, by linarith⟩) hEq]
  have hlt_r : α m < α (m + ρ) := lt_of_le_of_ne (hmin hr_mem) fun hEq ↦ by
    linarith [hinj (hsub_loc ⟨by linarith, by linarith⟩) (hsub_loc ⟨by linarith, le_rfl⟩) hEq]
  let v : ℝ := (α m + min (α (m - ρ)) (α (m + ρ))) / 2
  have hv1 : α m < v := by dsimp only [v]; linarith [lt_min hlt_l hlt_r]
  have hvl : v < α (m - ρ) := by dsimp only [v]; linarith [min_le_left (α (m - ρ)) (α (m + ρ))]
  have hvr : v < α (m + ρ) := by dsimp only [v]; linarith [min_le_right (α (m - ρ)) (α (m + ρ))]
  obtain ⟨p, hp, hαp⟩ := intermediate_value_Icc' (show m - ρ ≤ m by linarith)
    (hcont.mono fun t ht ↦ hxy ⟨hl_mem.1.trans ht.1, ht.2.trans hm.2.le⟩) ⟨hv1.le, hvl.le⟩
  obtain ⟨q, hq, hαq⟩ := intermediate_value_Icc (show m ≤ m + ρ by linarith)
    (hcont.mono fun t ht ↦ hxy ⟨hm.1.le.trans ht.1, ht.2.trans hr_mem.2⟩) ⟨hv1.le, hvr.le⟩
  have hpm : p < m := lt_of_le_of_ne hp.2 fun hEq ↦ hv1.ne (hEq ▸ hαp)
  have hmq : m < q := lt_of_le_of_ne hq.1 fun hEq ↦ hv1.ne (hEq.symm ▸ hαq)
  linarith [hinj (hsub_loc ⟨hp.1, hp.2.trans (by linarith)⟩)
    (hsub_loc ⟨(by linarith : m - ρ ≤ m).trans hq.1, hq.2⟩) (hαp.trans hαq.symm)]

private lemma injOn_Ioo_of_continuousOn_of_local_injOn {α : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn α (Ioo a b))
    (hloc : ∀ t ∈ Ioo a b, ∃ δ > 0, InjOn α (Ioo (t - δ) (t + δ) ∩ Ioo a b)) :
    InjOn α (Ioo a b) := by
  intro x hx y hy hEq; by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this hy hx hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hxy) (Ne.symm hne))
  have hsub : Icc x y ⊆ Ioo a b := fun t ht ↦ ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) (hcont.mono hsub)
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) (hcont.mono hsub)
  by_cases h1 : α m ≠ α x
  · exact not_isMinOn_interior_of_local_injOn hcont hloc hsub
      ⟨lt_of_le_of_ne hm.1 fun h ↦ h1 (h ▸ rfl), lt_of_le_of_ne hm.2 fun h ↦ h1 (h ▸ hEq.symm)⟩
      hmin
  · push Not at h1
    by_cases h2 : α M ≠ α x
    · exact not_isMinOn_interior_of_local_injOn hcont.neg
        (fun t ht ↦ let ⟨δ, hδ, hi⟩ := hloc t ht
          ⟨δ, hδ, fun u hu v hv h ↦ hi hu hv (neg_inj.mp h)⟩) hsub
        ⟨lt_of_le_of_ne hM.1 fun h ↦ h2 (h ▸ rfl), lt_of_le_of_ne hM.2 fun h ↦ h2 (h ▸ hEq.symm)⟩
        (fun t ht ↦ neg_le_neg (hmax ht))
    · push Not at h2
      have hmid : (x + y) / 2 ∈ Ioo a b := hsub ⟨by linarith, by linarith⟩
      obtain ⟨δ, hδ0, hinj⟩ := hloc ((x + y) / 2) hmid
      let ρ : ℝ := min ((y - x) / 4) (δ / 2)
      have hρ0 : 0 < ρ := lt_min (by linarith) (half_pos hδ0)
      have hconst : ∀ t ∈ Icc x y, α t = α x := fun t ht ↦
        le_antisymm ((hmax ht).trans_eq h2) (h1.symm.trans_le (hmin ht))
      have hEq_mid : (x + y) / 2 = (x + y) / 2 + ρ :=
        hinj ⟨⟨by linarith, by linarith⟩, hmid⟩
          ⟨⟨by linarith, by linarith [min_le_right ((y - x) / 4) (δ / 2)]⟩,
           hsub ⟨by linarith, by linarith [min_le_left ((y - x) / 4) (δ / 2)]⟩⟩
          ((hconst _ ⟨by linarith, by linarith⟩).trans
            (hconst _ ⟨by linarith, by linarith [min_le_left ((y - x) / 4) (δ / 2)]⟩).symm)
      linarith

private lemma not_eq_zero_both_of_injOn_Ioo {α : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn α (Icc a b)) (hinj : InjOn α (Ioo a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < α t) (ha : α a = 0) (hb : α b = 0) : False := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hmp : 0 < α ((a + b) / 2) := hpos _ hm
  obtain ⟨p, hp, hαp⟩ := intermediate_value_Icc (show a ≤ (a + b) / 2 by linarith)
    (hcont.mono (Icc_subset_Icc_right (by linarith)))
    (show α ((a + b) / 2) / 2 ∈ Icc (α a) (α ((a + b) / 2)) by rw [ha]; constructor <;> linarith)
  obtain ⟨q, hq, hαq⟩ := intermediate_value_Icc' (show (a + b) / 2 ≤ b by linarith)
    (hcont.mono (Icc_subset_Icc_left (by linarith)))
    (show α ((a + b) / 2) / 2 ∈ Icc (α b) (α ((a + b) / 2)) by rw [hb]; constructor <;> linarith)
  have hpa : a < p := lt_of_le_of_ne hp.1 fun h ↦ by subst h; linarith
  have hpm : p < (a + b) / 2 := lt_of_le_of_ne hp.2 fun h ↦ by subst h; linarith
  have hmq : (a + b) / 2 < q := lt_of_le_of_ne hq.1 fun h ↦ by subst h; linarith
  have hqb : q < b := lt_of_le_of_ne hq.2 fun h ↦ by subst h; linarith
  linarith [hinj ⟨hpa, hpm.trans hm.2⟩ ⟨hm.1.trans hmq, hqb⟩ (hαp.trans hαq.symm)]

private lemma bijOn_Ioo_of_continuousOn_Icc_of_injOn_Ioo {α : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn α (Icc a b)) (hinj : InjOn α (Ioo a b))
    (hmaps : MapsTo α (Ioo a b) (Ioo (0 : ℝ) 1))
    (ha : α a = 0 ∨ α a = 1) (hb : α b = 0 ∨ α b = 1) :
    BijOn α (Ioo a b) (Ioo (0 : ℝ) 1) := by
  have hne : α a ≠ α b := fun hEq ↦ by
    rcases ha with ha0 | ha1
    · exact not_eq_zero_both_of_injOn_Ioo hab hcont hinj (fun t ht ↦ (hmaps ht).1) ha0
        (hEq.symm.trans ha0)
    · exact not_eq_zero_both_of_injOn_Ioo hab (continuousOn_const.sub hcont)
        (fun x hx y hy h ↦ hinj hx hy (by dsimp at h; linarith))
        (fun t ht ↦ sub_pos.mpr (hmaps ht).2)
        (by dsimp; linarith) (by dsimp; linarith [hEq.symm.trans ha1])
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  have hmem : ∃ t ∈ Icc a b, α t = y := by
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · exact (hne (ha0.trans hb0.symm)).elim
    · exact intermediate_value_Icc hab.le hcont ⟨ha0.symm ▸ hy.1.le, hb1.symm ▸ hy.2.le⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb0.symm ▸ hy.1.le, ha1.symm ▸ hy.2.le⟩
    · exact (hne (ha1.trans hb1.symm)).elim
  obtain ⟨t, ht, hαt⟩ := hmem
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ ?_, lt_of_le_of_ne ht.2 fun h ↦ ?_⟩, hαt⟩
  · rcases ha with ha0 | ha1 <;> linarith [h ▸ hαt, hy.1, hy.2]
  · rcases hb with hb0 | hb1 <;> linarith [h ▸ hαt, hy.1, hy.2]

private lemma isClosed_planarDrawingSet_sdiff_edgeInterior [Finite V] {H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    IsClosed (planarDrawingSet H ν γ \ edgeInterior γ e) := by
  induction e using Sym2.ind with | _ u v =>
  have h : H.Adj u v := he
  let H' := H.deleteEdges {s(u, v)}
  let γ' : ∀ ⦃a b : V⦄, H'.Adj a b → _root_.Path (ν a) (ν b) :=
    fun _ _ h' ↦ γ (deleteEdges_le _ h')
  have hEq : planarDrawingSet H ν γ \ edgeInterior γ s(u, v) = planarDrawingSet H' ν γ' := by
    ext z; simp only [mem_sdiff, mem_planarDrawingSet_iff, hD.edgeInterior_mk h]; constructor
    · rintro ⟨⟨w, rfl⟩ | ⟨a, b, hab, hz⟩, hnot⟩
      · exact Or.inl ⟨w, rfl⟩
      · by_cases heq : s(a, b) = s(u, v)
        · have hz' : z ∈ range (γ h) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [← hD.range_symm h]
          have hmem : z ∈ ({ν u, ν v} : Set ℂ) := by_contra fun hno ↦
            hnot ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)) ▸
              ⟨hz', hno⟩)
          exact hmem.elim (fun h1 ↦ Or.inl ⟨u, h1.symm⟩) (fun h2 ↦ Or.inl ⟨v, h2.symm⟩)
        · exact Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz⟩
    · rintro (⟨w, rfl⟩ | ⟨a, b, hab, hz⟩)
      · exact ⟨Or.inl ⟨w, rfl⟩, hD.vertex_notMem_image_Ioo h w⟩
      · exact ⟨Or.inr ⟨a, b, deleteEdges_le _ hab, hz⟩, fun hioo ↦
          Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne h (deleteEdges_le _ hab)
            (Ne.symm (deleteEdges_adj.mp hab).2)) hioo hz⟩
  rw [hEq]; exact isCompact_planarDrawingSet.isClosed

private lemma bijOn_circleExp_Ico (a : ℝ) :
    BijOn Circle.exp (Ico a (a + 2 * Real.pi)) univ := by
  refine ⟨fun _ _ ↦ trivial, Circle.exp_injOn_Ico (by linarith), fun z _ ↦ ?_⟩
  let t₀ : ℝ := Complex.arg (z : ℂ)
  let k : ℤ := Int.floor ((a - t₀) / (2 * Real.pi))
  let m : ℤ := if (k : ℝ) * (2 * Real.pi) < a - t₀ then k + 1 else k
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfl1 := (le_div_iff₀ hpi).mp (Int.floor_le ((a - t₀) / (2 * Real.pi)))
  have hfl2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((a - t₀) / (2 * Real.pi)))
  refine ⟨t₀ + (m : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩,
    by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]⟩
  · dsimp only [m]; split_ifs with h <;> (push_cast; linarith)
  · dsimp only [m]; split_ifs with h <;> (push_cast; linarith)

private lemma coe_image_connectedComponents_mk_preimage_eq {X : Type*} [TopologicalSpace X]
    {U : Set X} {x : X} (hx : x ∈ U) :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk ⟨x, hx⟩}) =
      connectedComponentIn U x := by
  ext z; simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨hzU, hEq⟩ ↦ ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzU hx).mp
      hEq) ▸ mem_connectedComponentIn hzU,
    fun hz ↦ let hzU := connectedComponentIn_subset U x hz
      ⟨hzU, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzU hx).mpr
        (connectedComponentIn_eq hz).symm⟩⟩

private lemma exists_arc_bijOn_edgeInterior_of_mem_compl [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) (faceSet (planarDrawingSet H ν γ) f))
    (hK_ne : {ζ : Circle | g (ζ : ℂ) ∈ Set.range ν}.Nonempty)
    {ζ₀ : Circle} (hζ₀ : g (ζ₀ : ℂ) ∉ Set.range ν) :
    ∃ (a b : ℝ) (e : Sym2 V),
      a < b ∧ b - a ≤ 2 * Real.pi ∧
      g (Circle.exp a : ℂ) ∈ Set.range ν ∧ g (Circle.exp b : ℂ) ∈ Set.range ν ∧
      connectedComponentIn {ζ : Circle | g (ζ : ℂ) ∉ Set.range ν} ζ₀ = Circle.exp '' Ioo a b ∧
      e ∈ H.edgeSet ∧
      BijOn (fun ζ : Circle ↦ g (ζ : ℂ))
        (connectedComponentIn {ζ : Circle | g (ζ : ℂ) ∉ Set.range ν} ζ₀) (edgeInterior γ e) := by
  classical
  let D := planarDrawingSet H ν γ; let Ω := faceSet D f
  let U : Set Circle := {ζ : Circle | g (ζ : ℂ) ∉ Set.range ν}
  let φ : ℝ → ℂ := fun t ↦ g (Circle.exp t : ℂ)
  let KR : Set ℝ := {t : ℝ | φ t ∈ Set.range ν}
  have hfr : g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := image_sphere_eq_frontier hgc hgd hgbij
  have hφ_cont : Continuous φ :=
    hgc.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous) fun t ↦ by simp
  have hKR_cl : IsClosed KR := (Set.finite_range ν).isClosed.preimage hφ_cont
  have hKR_per : ∀ (t : ℝ) (m : ℤ), t ∈ KR ↔ t + (m : ℝ) * (2 * Real.pi) ∈ KR := fun t m ↦ by
    simp only [KR, mem_ofPred_eq, φ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective ζ₀
  have ht₀_not : t₀ ∉ KR := by simpa only [KR, mem_ofPred_eq, φ, ht₀] using hζ₀
  obtain ⟨ξ, hξ⟩ := hK_ne; obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective ξ
  have hs₀_KR : s₀ ∈ KR := by simpa only [KR, mem_ofPred_eq, φ, hs₀] using hξ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hKR_below : (KR ∩ Iic t₀).Nonempty :=
    ⟨s₀ + (Int.floor ((t₀ - s₀) / (2 * Real.pi)) : ℝ) * (2 * Real.pi),
      (hKR_per s₀ _).mp hs₀_KR,
      show s₀ + (Int.floor ((t₀ - s₀) / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ≤ t₀ by
        linarith [(le_div_iff₀ hpi).mp (Int.floor_le ((t₀ - s₀) / (2 * Real.pi)))]⟩
  have hKR_above : (KR ∩ Ici t₀).Nonempty :=
    ⟨s₀ + (Int.ceil ((t₀ - s₀) / (2 * Real.pi)) : ℝ) * (2 * Real.pi),
      (hKR_per s₀ _).mp hs₀_KR,
      show t₀ ≤ s₀ + (Int.ceil ((t₀ - s₀) / (2 * Real.pi)) : ℝ) * (2 * Real.pi) by
        linarith [(div_le_iff₀ hpi).mp (Int.le_ceil ((t₀ - s₀) / (2 * Real.pi)))]⟩
  let a : ℝ := sSup (KR ∩ Iic t₀); let b : ℝ := sInf (KR ∩ Ici t₀)
  have hbdd_above : BddAbove (KR ∩ Iic t₀) := ⟨t₀, fun _ hx ↦ hx.2⟩
  have hbdd_below : BddBelow (KR ∩ Ici t₀) := ⟨t₀, fun _ hx ↦ hx.2⟩
  have ha_mem : a ∈ KR ∩ Iic t₀ := (hKR_cl.inter isClosed_Iic).csSup_mem hKR_below hbdd_above
  have hb_mem : b ∈ KR ∩ Ici t₀ := (hKR_cl.inter isClosed_Ici).csInf_mem hKR_above hbdd_below
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_mem.2 fun h ↦ ht₀_not (h ▸ ha_mem.1)
  have hb_gt : t₀ < b := lt_of_le_of_ne hb_mem.2 fun h ↦ ht₀_not (h.symm ▸ hb_mem.1)
  have hab : a < b := ha_lt.trans hb_gt
  have hba : b - a ≤ 2 * Real.pi := by
    have ha2 : a + 2 * Real.pi ∈ KR := by simpa using (hKR_per a 1).mp ha_mem.1
    have ht_lt : t₀ < a + 2 * Real.pi := by_contra fun hle ↦ by
      have : a + 2 * Real.pi ≤ a := le_csSup hbdd_above ⟨ha2, not_lt.mp hle⟩
      linarith [Real.pi_pos]
    linarith [csInf_le hbdd_below ⟨ha2, ht_lt.le⟩]
  have hIoo_sub : Ioo a b ⊆ KRᶜ := fun t ⟨hta, htb⟩ htKR ↦
    (le_total t t₀).elim (fun hle ↦ not_lt_of_ge (le_csSup hbdd_above ⟨htKR, hle⟩) hta)
      (fun hge ↦ not_lt_of_ge (csInf_le hbdd_below ⟨htKR, hge⟩) htb)
  have hJ_eq : connectedComponentIn U ζ₀ = Circle.exp '' Ioo a b := by
    let J : Set Circle := Circle.exp '' Ioo a b
    have hJ_sub_comp : J ⊆ connectedComponentIn U ζ₀ :=
      (isConnected_Ioo hab).isPreconnected.image Circle.exp Circle.exp.continuous.continuousOn
        |>.subset_connectedComponentIn ⟨t₀, ⟨ha_lt, hb_gt⟩, ht₀⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hIoo_sub ht)
    have hclJ : closure J ⊆ J ∪ {Circle.exp a, Circle.exp b} :=
      ((isCompact_Icc.image Circle.exp.continuous).isClosed.closure_subset_iff.mpr
        (image_mono Ioo_subset_Icc_self)).trans fun _ ⟨t, ⟨ht1, ht2⟩, hEq⟩ ↦ by
          by_cases h1 : t = a; · exact Or.inr (Or.inl (h1 ▸ hEq.symm))
          · by_cases h2 : t = b; · exact Or.inr (Or.inr (h2 ▸ hEq.symm))
            · exact Or.inl ⟨t, ⟨lt_of_le_of_ne ht1 (Ne.symm h1), lt_of_le_of_ne ht2 h2⟩, hEq⟩
    refine Subset.antisymm (fun z hz ↦ ?_) hJ_sub_comp
    have hcov : connectedComponentIn U ζ₀ ⊆ J ∪ (closure J)ᶜ := fun w hw ↦ by
      by_cases hwcl : w ∈ closure J
      · rcases hclJ hwcl with hwJ | (rfl | rfl)
        · exact Or.inl hwJ
        · exact (connectedComponentIn_subset U ζ₀ hw ha_mem.1).elim
        · exact (connectedComponentIn_subset U ζ₀ hw hb_mem.1).elim
      · exact Or.inr hwcl
    refine (hcov hz).elim id fun hzout ↦ ?_
    obtain ⟨_, _, hwJ, hwout⟩ := isPreconnected_connectedComponentIn J (closure J)ᶜ
      (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo) isClosed_closure.isOpen_compl hcov
      ⟨ζ₀, mem_connectedComponentIn hζ₀, ⟨t₀, ⟨ha_lt, hb_gt⟩, ht₀⟩⟩ ⟨z, hz, hzout⟩
    exact (hwout (subset_closure hwJ)).elim
  have hφ_in_D : ∀ t : ℝ, φ t ∈ D := fun t ↦
    frontier_faceSet_subset isCompact_planarDrawingSet.isClosed f
      (hfr ▸ ⟨(Circle.exp t : ℂ), by simp, rfl⟩)
  have hφ_edge : ∀ t : ℝ, t ∉ KR → ∃ e ∈ H.edgeSet, φ t ∈ edgeInterior γ e := fun t ht ↦ by
    rcases mem_planarDrawingSet_iff.mp (hφ_in_D t) with hv | ⟨u, v, hadj, hz⟩
    · exact (ht hv).elim
    · refine ⟨s(u, v), hadj, ?_⟩
      rw [hD.edgeInterior_mk hadj, ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
        (hD.injective_arc hadj)]
      exact ⟨hz, fun hm ↦ hm.elim (fun h1 ↦ ht ⟨u, h1.symm⟩) (fun h2 ↦ ht ⟨v, h2.symm⟩)⟩
  obtain ⟨e, he, hφt₀_e⟩ := hφ_edge t₀ ht₀_not
  have hIoo_edge : ∀ t ∈ Ioo a b, φ t ∈ edgeInterior γ e := by
    let O₁ : Set ℝ := φ ⁻¹' (D \ edgeInterior γ e)ᶜ
    let O₂ : Set ℝ := ⋃ (e' : Sym2 V) (_ : e' ∈ H.edgeSet) (_ : e' ≠ e),
      φ ⁻¹' (D \ edgeInterior γ e')ᶜ
    have hO₁ : IsOpen O₁ :=
      (isClosed_planarDrawingSet_sdiff_edgeInterior hD he).isOpen_compl.preimage hφ_cont
    have hO₂ : IsOpen O₂ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun he' ↦ isOpen_iUnion fun _ ↦
      (isClosed_planarDrawingSet_sdiff_edgeInterior hD he').isOpen_compl.preimage hφ_cont
    have hcov : Ioo a b ⊆ O₁ ∪ O₂ := fun t ht ↦ by
      obtain ⟨e', he', hte'⟩ := hφ_edge t (hIoo_sub ht)
      by_cases heq : e' = e
      · exact Or.inl fun h ↦ h.2 (heq ▸ hte')
      · exact Or.inr (mem_iUnion.mpr ⟨e', mem_iUnion.mpr ⟨he', mem_iUnion.mpr
          ⟨heq, fun h ↦ h.2 hte'⟩⟩⟩)
    intro t ht; by_contra hnot
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_Ioo O₁ O₂ hO₁ hO₂ hcov
      ⟨t₀, ⟨ha_lt, hb_gt⟩, fun h ↦ h.2 hφt₀_e⟩
      ⟨t, ht, (hcov ht).resolve_left fun h ↦ h ⟨hφ_in_D t, hnot⟩⟩
    have hwe : φ w ∈ edgeInterior γ e := by_contra fun hno ↦ hw1 ⟨hφ_in_D w, hno⟩
    simp only [O₂, mem_iUnion, mem_preimage, mem_compl_iff] at hw2
    obtain ⟨e', he', hne', hw2'⟩ := hw2
    have hwe' : φ w ∈ edgeInterior γ e' := by_contra fun hno ↦ hw2' ⟨hφ_in_D w, hno⟩
    induction e using Sym2.ind with | _ u₁ v₁ =>
    induction e' using Sym2.ind with | _ u₂ v₂ =>
    rw [hD.edgeInterior_mk he] at hwe; rw [hD.edgeInterior_mk he'] at hwe'
    exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne he he' (Ne.symm hne')) hwe
      (image_subset_range _ _ hwe')
  have hbij_Ioo : BijOn φ (Ioo a b) (edgeInterior γ e) := by
    induction e using Sym2.ind with | _ u v =>
    have hadj : H.Adj u v := he
    let ψ : I ≃ₜ range (γ hadj) := (γ hadj).rangeHomeomorph (hD.injective_arc hadj)
    have hcl_range : ∀ t ∈ Icc a b, φ t ∈ range (γ hadj) := fun t ht ↦ by
      have hcl_sub : closure (φ '' Ioo a b) ⊆ range (γ hadj) :=
        (isCompact_range (γ hadj).continuous).isClosed.closure_subset_iff.mpr <| by
          rintro _ ⟨s, hs, rfl⟩
          exact image_subset_range _ _ ((hD.edgeInterior_mk hadj) ▸ hIoo_edge s hs)
      exact hcl_sub (image_closure_subset_closure_image hφ_cont
        ⟨t, (closure_Ioo hab.ne).symm ▸ ht, rfl⟩)
    let α : ℝ → ℝ := fun t ↦ if ht : φ t ∈ range (γ hadj) then ((ψ.symm ⟨φ t, ht⟩ : I) : ℝ) else 0
    have hα_val : ∀ {t : ℝ} (ht : φ t ∈ range (γ hadj)), α t = ((ψ.symm ⟨φ t, ht⟩ : I) : ℝ) :=
      fun ht ↦ dite_eq_left ht
    have hα_cont : ContinuousOn α (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (ψ.symm.continuous.comp
        ((hφ_cont.comp continuous_subtype_val).subtype_mk fun t : Icc a b ↦
          hcl_range t.1 t.2))).congr fun t ↦ (hα_val (hcl_range t.1 t.2)).symm
    have hα_maps : MapsTo α (Ioo a b) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
      obtain ⟨s, hs, hgs⟩ : φ t ∈ γ hadj '' Ioo (0 : I) 1 :=
        (hD.edgeInterior_mk hadj) ▸ hIoo_edge t ht
      have hr := hcl_range t (Ioo_subset_Icc_self ht)
      have hsymm : ψ.symm ⟨φ t, hr⟩ = s := by
        rw [show (⟨φ t, hr⟩ : range (γ hadj)) =
          ⟨γ hadj s, mem_range_self s⟩ from Subtype.ext hgs.symm]
        exact _root_.Path.rangeHomeomorph_symm_apply_coe (γ hadj) (hD.injective_arc hadj) s _
      rw [hα_val hr, hsymm]; exact hs
    have hα_end : ∀ t ∈ Icc a b, t ∈ KR → α t = 0 ∨ α t = 1 := fun t ht htKR ↦ by
      have hr := hcl_range t ht; let s : I := ψ.symm ⟨φ t, hr⟩
      have hgs : γ hadj s = φ t :=
        _root_.Path.apply_rangeHomeomorph_symm (γ hadj) (hD.injective_arc hadj) ⟨φ t, hr⟩
      rw [hα_val hr]
      by_cases h0 : (s : ℝ) = 0; · exact Or.inl h0
      · by_cases h1 : (s : ℝ) = 1; · exact Or.inr h1
        · obtain ⟨w, hw⟩ := htKR
          exact (hD.vertex_notMem_image_Ioo hadj w ⟨s,
            ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne s.2.1 (Ne.symm h0)),
             Subtype.coe_lt_coe.mp (lt_of_le_of_ne s.2.2 h1)⟩, hgs.trans hw.symm⟩).elim
    have hα_loc : ∀ t ∈ Ioo a b, ∃ δ > 0, InjOn α (Ioo (t - δ) (t + δ) ∩ Ioo a b) := by
      intro t ht
      obtain ⟨r, hr0, hinj_g⟩ := local_injOn_of_mem_edgeInterior hD f hgc hgd hgbij he
        (by simp : (Circle.exp t : ℂ) ∈ Metric.sphere (0 : ℂ) 1) (hIoo_edge t ht)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
        ((continuous_subtype_val.comp Circle.exp.continuous).continuousAt (x := t)) r hr0
      refine ⟨δ, hδ0, fun s₁ hs₁ s₂ hs₂ hαEq ↦ ?_⟩
      have hr₁ := hcl_range s₁ (Ioo_subset_Icc_self hs₁.2)
      have hr₂ := hcl_range s₂ (Ioo_subset_Icc_self hs₂.2)
      rw [hα_val hr₁, hα_val hr₂] at hαEq
      have hφeq : φ s₁ = φ s₂ := congrArg Subtype.val (ψ.symm.injective (Subtype.ext hαEq))
      have hce : Circle.exp s₁ = Circle.exp s₂ := Subtype.ext <| hinj_g
        ⟨⟨show (Circle.exp s₁ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 by simp,
          hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs₁.1.1, hs₁.1.2])⟩,
          hIoo_edge s₁ hs₁.2⟩
        ⟨⟨show (Circle.exp s₂ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 by simp,
          hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs₂.1.1, hs₂.1.2])⟩,
          hIoo_edge s₂ hs₂.2⟩ hφeq
      exact Circle.exp_injOn_Ico hba (Ioo_subset_Ico_self hs₁.2) (Ioo_subset_Ico_self hs₂.2) hce
    have hα_bij := bijOn_Ioo_of_continuousOn_Icc_of_injOn_Ioo hab hα_cont
      (injOn_Ioo_of_continuousOn_of_local_injOn (hα_cont.mono Ioo_subset_Icc_self) hα_loc)
      hα_maps (hα_end a (left_mem_Icc.mpr hab.le) ha_mem.1)
      (hα_end b (right_mem_Icc.mpr hab.le) hb_mem.1)
    refine ⟨hIoo_edge, fun s₁ hs₁ s₂ hs₂ hφEq ↦ ?_, fun z hz ↦ ?_⟩
    · apply hα_bij.injOn hs₁ hs₂
      rw [hα_val (hcl_range s₁ (Ioo_subset_Icc_self hs₁)),
        hα_val (hcl_range s₂ (Ioo_subset_Icc_self hs₂))]
      congr 2; exact Subtype.ext hφEq
    · rw [hD.edgeInterior_mk hadj] at hz; obtain ⟨s, hs, rfl⟩ := hz
      obtain ⟨t, ht, hαt⟩ := hα_bij.surjOn (show (s : ℝ) ∈ Ioo (0 : ℝ) 1 from hs)
      have hr := hcl_range t (Ioo_subset_Icc_self ht); rw [hα_val hr] at hαt
      have hst : ψ.symm ⟨φ t, hr⟩ = s := Subtype.ext hαt
      have hval := _root_.Path.apply_rangeHomeomorph_symm (γ hadj) (hD.injective_arc hadj) ⟨φ t, hr⟩
      rw [hst] at hval; exact ⟨t, ht, hval.symm⟩
  refine ⟨a, b, e, hab, hba, ha_mem.1, hb_mem.1, hJ_eq, he, ?_⟩
  rw [hJ_eq]
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact hbij_Ioo.mapsTo ht,
    by rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hEq
       exact congrArg Circle.exp (hbij_Ioo.injOn ht₁ ht₂ hEq),
    fun z hz ↦ let ⟨t, ht, hφt⟩ := hbij_Ioo.surjOn hz; ⟨Circle.exp t, ⟨t, ht, rfl⟩, hφt⟩⟩

/-! ### 4. Main conformal circle boundary decomposition theorem -/

private lemma exists_strictMono_angles_bijection {U : Set Circle}
    (hK_fin : Uᶜ.Finite) (hK_ne : Uᶜ.Nonempty) :
    ∃ (n : ℕ) (hn_pos : 0 < n) (θ : Fin n → ℝ) (e : Fin n ≃ ConnectedComponents ↥U),
      StrictMono θ ∧
      (∀ i : Fin n, θ i ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ ζ : Circle, ζ ∈ Uᶜ ↔ ∃ i : Fin n, ζ = Circle.exp (θ i)) ∧
      ∀ j : Fin n,
        let nextθ : ℝ :=
          if h : j.1 + 1 < n then θ ⟨j.1 + 1, h⟩ else θ ⟨0, hn_pos⟩ + 2 * Real.pi
        θ j < nextθ ∧ nextθ - θ j ≤ 2 * Real.pi ∧
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {e j}) = Circle.exp '' Ioo (θ j) nextθ := by
  let SR : Set ℝ := {t ∈ Ico (0 : ℝ) (2 * Real.pi) | Circle.exp t ∈ Uᶜ}
  have hbij0 := bijOn_circleExp_Ico 0; simp only [zero_add] at hbij0
  have hSR_fin : SR.Finite :=
    Set.Finite.of_finite_image (hK_fin.subset fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ht.2)
      (hbij0.injOn.mono fun _ ht ↦ ht.1)
  have hSR_ne : SR.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hK_ne; obtain ⟨t, ht, rfl⟩ := hbij0.surjOn (mem_univ ζ); exact ⟨t, ht, hζ⟩
  let n := hSR_fin.toFinset.card
  have hn_pos : 0 < n := Finset.card_pos.mpr (by simpa [Set.Finite.mem_toFinset] using hSR_ne)
  let θ : Fin n → ℝ := hSR_fin.toFinset.orderEmbOfFin rfl
  have hθ_mono : StrictMono θ := (hSR_fin.toFinset.orderEmbOfFin rfl).strictMono
  have hθ_mem : ∀ i : Fin n, θ i ∈ SR := fun i ↦
    hSR_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hSR_fin.toFinset rfl i)
  have hSR_eq : ∀ t : ℝ, t ∈ SR → ∃ k : Fin n, θ k = t := fun t ht ↦ by
    have htfin : t ∈ (hSR_fin.toFinset : Set ℝ) := by simpa [Set.Finite.mem_toFinset] using ht
    rwa [← Finset.range_orderEmbOfFin hSR_fin.toFinset rfl] at htfin
  have hθ_iff : ∀ ζ : Circle, ζ ∈ Uᶜ ↔ ∃ i : Fin n, ζ = Circle.exp (θ i) := fun ζ ↦ by
    refine ⟨fun hζ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (hθ_mem i).2⟩
    obtain ⟨t, ht, rfl⟩ := hbij0.surjOn (mem_univ ζ)
    obtain ⟨i, hi⟩ := hSR_eq t ⟨ht, hζ⟩; exact ⟨i, congrArg Circle.exp hi.symm⟩
  let nextθ : Fin n → ℝ := fun j ↦
    if h : j.1 + 1 < n then θ ⟨j.1 + 1, h⟩ else θ ⟨0, hn_pos⟩ + 2 * Real.pi
  have hnext_bounds : ∀ j : Fin n, θ j < nextθ j ∧ nextθ j - θ j ≤ 2 * Real.pi := fun j ↦ by
    dsimp only [nextθ]; split_ifs with h
    · exact ⟨hθ_mono (by simp [Fin.lt_def]),
        by linarith [(hθ_mem j).1.1, (hθ_mem ⟨j.1 + 1, h⟩).1.2]⟩
    · exact ⟨by linarith [(hθ_mem ⟨0, hn_pos⟩).1.1, (hθ_mem j).1.2],
        by linarith [hθ_mono.monotone (show (⟨0, hn_pos⟩ : Fin n) ≤ j from Nat.zero_le j.1)]⟩
  have hIoo_sub_Ico : ∀ j : Fin n,
      Ioo (θ j) (nextθ j) ⊆ Ico (θ ⟨0, hn_pos⟩) (θ ⟨0, hn_pos⟩ + 2 * Real.pi) := fun j t ht ↦ by
    refine ⟨(hθ_mono.monotone (show (⟨0, hn_pos⟩ : Fin n) ≤ j from Nat.zero_le j.1)).trans ht.1.le,
      ?_⟩
    dsimp only [nextθ] at ht; split_ifs at ht with h
    · exact ht.2.trans (by linarith [(hθ_mem ⟨0, hn_pos⟩).1.1, (hθ_mem ⟨j.1 + 1, h⟩).1.2])
    · exact ht.2
  have hIoo_sub_U : ∀ j : Fin n, ∀ t ∈ Ioo (θ j) (nextθ j), Circle.exp t ∈ U :=
    fun j t ht ↦ by_contra fun hnot ↦ by
    dsimp only [nextθ] at ht; split_ifs at ht with h
    · obtain ⟨k, hk⟩ := hSR_eq t ⟨⟨(hθ_mem j).1.1.trans ht.1.le,
        ht.2.trans (hθ_mem ⟨j.1 + 1, h⟩).1.2⟩, hnot⟩
      have h1 : j.1 < k.1 := Fin.lt_def.mp (hθ_mono.lt_iff_lt.mp (hk.symm ▸ ht.1))
      have h2 : k.1 < j.1 + 1 := Fin.lt_def.mp (hθ_mono.lt_iff_lt.mp (hk.symm ▸ ht.2))
      omega
    · by_cases ht2 : t < 2 * Real.pi
      · obtain ⟨k, hk⟩ := hSR_eq t ⟨⟨(hθ_mem j).1.1.trans ht.1.le, ht2⟩, hnot⟩
        have h1 : j.1 < k.1 := Fin.lt_def.mp (hθ_mono.lt_iff_lt.mp (hk.symm ▸ ht.1))
        have h2 : k.1 < n := k.2; omega
      · obtain ⟨k, hk⟩ := hSR_eq (t - 2 * Real.pi)
          ⟨⟨by linarith [not_lt.mp ht2], by linarith [(hθ_mem ⟨0, hn_pos⟩).1.2, ht.2]⟩,
           by rwa [Circle.exp_sub_two_pi]⟩
        have hk0 : k.1 < 0 := Fin.lt_def.mp (hθ_mono.lt_iff_lt.mp
          (show θ k < θ ⟨0, hn_pos⟩ by linarith [hk, ht.2]))
        omega
  let arc : Fin n → Set Circle := fun j ↦ Circle.exp '' Ioo (θ j) (nextθ j)
  have harc_disj : Pairwise fun j₁ j₂ : Fin n ↦ Disjoint (arc j₁) (arc j₂) := by
    intro j₁ j₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have htEq := (bijOn_circleExp_Ico (θ ⟨0, hn_pos⟩)).injOn
      (hIoo_sub_Ico j₁ ht₁) (hIoo_sub_Ico j₂ ht₂) hEq.symm
    subst htEq
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hne.symm ht₂ ht₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    have hj1 : j₁.1 + 1 < n := by omega
    have hle : nextθ j₁ ≤ θ j₂ := by
      simp only [nextθ, dite_eq_left hj1]
      exact hθ_mono.monotone (show (⟨j₁.1 + 1, hj1⟩ : Fin n) ≤ j₂ by simp [Fin.le_def]; omega)
    linarith [ht₁.2, ht₂.1]
  have harc_cover : ∀ ζ ∈ U, ∃ j : Fin n, ζ ∈ arc j := fun ζ hζ ↦ by
    obtain ⟨t, htI, rfl⟩ := (bijOn_circleExp_Ico (θ ⟨0, hn_pos⟩)).surjOn (mem_univ ζ)
    have ht0 : θ ⟨0, hn_pos⟩ < t :=
      lt_of_le_of_ne htI.1 fun h ↦ (h ▸ (hθ_mem ⟨0, hn_pos⟩).2) hζ
    let S_lt : Finset (Fin n) := Finset.univ.filter fun i ↦ θ i < t
    have hS_ne : S_lt.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
    let j : Fin n := S_lt.max' hS_ne
    refine ⟨j, t, ⟨(Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2, ?_⟩, rfl⟩
    dsimp only [nextθ]; split_ifs with h
    · have hnot : ⟨j.1 + 1, h⟩ ∉ S_lt := fun hm ↦ by
        have := Finset.le_max' S_lt ⟨j.1 + 1, h⟩ hm; simp [Fin.le_def] at this; omega
      have hle : t ≤ θ ⟨j.1 + 1, h⟩ := not_lt.mp fun hlt ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact lt_of_le_of_ne hle fun hEq ↦ (hEq ▸ (hθ_mem ⟨j.1 + 1, h⟩).2) hζ
    · exact htI.2
  have harc_comp : ∀ j : Fin n, ∀ ζ ∈ arc j, connectedComponentIn U ζ = arc j := fun j ζ hζ ↦ by
    have hsub1 : arc j ⊆ connectedComponentIn U ζ :=
      (isConnected_Ioo (hnext_bounds j).1).isPreconnected.image Circle.exp
        Circle.exp.continuous.continuousOn |>.subset_connectedComponentIn hζ
        (by rintro _ ⟨t, ht, rfl⟩; exact hIoo_sub_U j t ht)
    let rest : Set Circle := ⋃ (k : Fin n) (_ : k ≠ j), arc k
    have hcov : connectedComponentIn U ζ ⊆ arc j ∪ rest := fun w hw ↦ by
      obtain ⟨k, hk⟩ := harc_cover w (connectedComponentIn_subset U ζ hw)
      by_cases hkj : k = j; · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩)
    refine Subset.antisymm (fun w hw ↦ (hcov hw).elim id fun hwr ↦ ?_) hsub1
    obtain ⟨_, _, hqj, hqr⟩ := isPreconnected_connectedComponentIn (arc j) rest
      (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)
      (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isLocalHomeomorph_circleExp.isOpenMap _
        isOpen_Ioo) hcov
      ⟨ζ, mem_connectedComponentIn (by obtain ⟨t, ht, rfl⟩ := hζ; exact hIoo_sub_U j t ht), hζ⟩
      ⟨w, hw, hwr⟩
    simp only [rest, mem_iUnion] at hqr; obtain ⟨k, hkj, hqk⟩ := hqr
    exact (Set.disjoint_left.mp (harc_disj hkj) hqk hqj).elim
  let mid : Fin n → Circle := fun j ↦ Circle.exp ((θ j + nextθ j) / 2)
  have hmid_mem : ∀ j : Fin n, mid j ∈ arc j := fun j ↦
    ⟨(θ j + nextθ j) / 2, ⟨by linarith [(hnext_bounds j).1], by linarith [(hnext_bounds j).1]⟩, rfl⟩
  have hmid_U : ∀ j : Fin n, mid j ∈ U := fun j ↦
    hIoo_sub_U j _ ⟨by linarith [(hnext_bounds j).1], by linarith [(hnext_bounds j).1]⟩
  let toComp : Fin n → ConnectedComponents ↥U := fun j ↦ ConnectedComponents.mk ⟨mid j, hmid_U j⟩
  have htoComp_eq : ∀ j : Fin n,
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {toComp j}) = arc j := fun j ↦
    (coe_image_connectedComponents_mk_preimage_eq (hmid_U j)).trans
      (harc_comp j (mid j) (hmid_mem j))
  have htoComp_bij : Bijective toComp := by
    refine ⟨fun j₁ j₂ hEq ↦ by_contra fun hne ↦ Set.disjoint_left.mp (harc_disj hne)
      (hmid_mem j₁) (by rw [← htoComp_eq j₂, ← hEq, htoComp_eq j₁]; exact hmid_mem j₁),
      fun c ↦ ?_⟩
    obtain ⟨⟨ζ, hζU⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨j, hζj⟩ := harc_cover ζ hζU
    exact ⟨j, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hmid_U j) hζU).mpr
      ((harc_comp j (mid j) (hmid_mem j)).trans (harc_comp j ζ hζj).symm)⟩
  exact ⟨n, hn_pos, θ, Equiv.ofBijective toComp htoComp_bij, hθ_mono, fun i ↦ (hθ_mem i).1,
    hθ_iff, fun j ↦ ⟨(hnext_bounds j).1, (hnext_bounds j).2, htoComp_eq j⟩⟩

/-- **Carathéodory Conformal Circle Boundary Decomposition**: for every bounded face `f` of a
finite connected topological planar drawing `(H, ν, γ)` in `ℂ`, there exists a conformal disc
map `g` onto `faceSet (planarDrawingSet H ν γ) f` extending continuously to `closedBall 0 1`,
strictly increasing corner angles `θ : Fin s → ℝ` in `[0, 2π)` where
`s = faceBoundarySides H ν γ f`, and boundary edge assignments `sideEdge : Fin s → Sym2 V` such
that:
- `g '' sphere 0 1 = frontier (faceSet (planarDrawingSet H ν γ) f)`,
- the points of `sphere 0 1` mapped by `g` into `range ν` are precisely `{Circle.exp (θ i)}`, and
- each open counterclockwise arc `Ioo (θ j) nextθ` is mapped bijectively by `t ↦ g (Circle.exp t)`
  onto `edgeInterior γ (sideEdge j)`. -/
theorem IsPlanarDrawing.exists_faceCircleBoundary [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) (hConn : H.Connected)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    (hbdd : Bornology.IsBounded (faceSet (planarDrawingSet H ν γ) f)) :
    let s := faceBoundarySides H ν γ f
    ∃ (g : ℂ → ℂ) (θ : Fin s → ℝ) (sideEdge : Fin s → Sym2 V),
      ContinuousOn g (Metric.closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      Set.BijOn g (Metric.ball (0 : ℂ) 1) (faceSet (planarDrawingSet H ν γ) f) ∧
      g '' Metric.sphere (0 : ℂ) 1 = frontier (faceSet (planarDrawingSet H ν γ) f) ∧
      StrictMono θ ∧
      (∀ i : Fin s, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ i : Fin s, g (Circle.exp (θ i) : ℂ) ∈ Set.range ν) ∧
      (∀ j : Fin s, sideEdge j ∈ H.edgeSet) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1,
        g z ∈ Set.range ν ↔ ∃ i : Fin s, z = (Circle.exp (θ i) : ℂ)) ∧
      ∀ j : Fin s,
        let nextθ : ℝ :=
          if h : j.1 + 1 < s then θ ⟨j.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi
        Set.BijOn (fun t : ℝ ↦ g (Circle.exp t : ℂ)) (Set.Ioo (θ j) nextθ)
          (edgeInterior γ (sideEdge j)) := by
  classical
  intro s; let D := planarDrawingSet H ν γ; let Ω := faceSet D f
  have hΩ_open : IsOpen Ω := isOpen_faceSet isCompact_planarDrawingSet.isClosed f
  have hΩ_sc : IsSimplyConnected Ω := isSimplyConnected_faceSet hConn f hbdd
  have : LocallyConnectedSpace (frontier Ω) := hD.locallyConnectedSpace_frontier_faceSet f
  obtain ⟨g, hgc, hgd, hgbij⟩ :=
    TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier
      hΩ_open hΩ_sc hbdd
  have hfr : g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := image_sphere_eq_frontier hgc hgd hgbij
  let U : Set Circle := {ζ : Circle | g (ζ : ℂ) ∉ Set.range ν}
  let toCircle : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) 1 → Circle := fun {z} hz ↦
    Circle.homeomorphSphere.symm ⟨z, hz⟩
  have htoCircle_coe : ∀ {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1), (toCircle hz : ℂ) = z :=
    fun {z} hz ↦ Circle.coe_homeomorphSphere_symm_apply ⟨z, hz⟩
  have hK_ne : {ζ : Circle | g (ζ : ℂ) ∈ Set.range ν}.Nonempty := by
    have h3 : 3 ≤ s := three_le_faceBoundarySides_of_isBounded hD hbdd
    have hex_edge : ∃ e ∈ H.edgeSet, (edgeInterior γ e ∩ frontier Ω).Nonempty := by
      by_contra hno
      have hs0 : s = 0 := by
        change faceBoundarySides H ν γ f = 0; rw [faceBoundarySides_def]
        let _ : Fintype H.edgeSet := Fintype.ofFinite _
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [edgeFaceMultiplicity_def, ite_eq_right_iff.mpr fun h ↦ (hno ⟨e.1, e.2, h⟩).elim]
      omega
    obtain ⟨e, he, hne⟩ := hex_edge
    induction e using Sym2.ind with | _ u v =>
    have hadj : H.Adj u v := he
    have hsub := hD.edgeInterior_subset_frontier_of_inter_nonempty f hadj hne
    have hcl0 : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
      have himg : (Subtype.val : I → ℝ) '' Ioo (0 : I) 1 = Ioo (0 : ℝ) 1 := by
        ext r; simp only [mem_image, mem_Ioo, Subtype.exists]
        exact ⟨fun ⟨_, _, ha, hEq⟩ ↦ hEq ▸ ha, fun hr ↦ ⟨r, ⟨hr.1.le, hr.2.le⟩, hr, rfl⟩⟩
      rw [himg, closure_Ioo (zero_ne_one (α := ℝ))]; exact left_mem_Icc.mpr zero_le_one
    have hνu_fr : ν u ∈ frontier Ω := by
      refine isClosed_frontier.closure_subset_iff.mpr hsub ?_
      rw [hD.edgeInterior_mk hadj]
      have h0 : γ hadj 0 ∈ closure (γ hadj '' Ioo (0 : I) 1) :=
        image_closure_subset_closure_image (γ hadj).continuous ⟨0, hcl0, rfl⟩
      rwa [(γ hadj).source] at h0
    obtain ⟨ζ, hζS, hζg⟩ := hfr.symm ▸ hνu_fr
    exact ⟨toCircle hζS, by rw [mem_ofPred_eq, htoCircle_coe hζS, hζg]; exact mem_range_self u⟩
  let compSet : ConnectedComponents ↥U → Set Circle := fun c ↦
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  have hcomp_data : ∀ c : ConnectedComponents ↥U,
      ∃ (a b : ℝ) (e : Sym2 V),
        a < b ∧ b - a ≤ 2 * Real.pi ∧
        g (Circle.exp a : ℂ) ∈ Set.range ν ∧ g (Circle.exp b : ℂ) ∈ Set.range ν ∧
        compSet c = Circle.exp '' Ioo a b ∧ e ∈ H.edgeSet ∧
        BijOn (fun ζ : Circle ↦ g (ζ : ℂ)) (compSet c) (edgeInterior γ e) := fun c ↦ by
    obtain ⟨⟨ζ₀, hζ₀⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa only [compSet, coe_image_connectedComponents_mk_preimage_eq hζ₀] using
      exists_arc_bijOn_edgeInterior_of_mem_compl hD f hgc hgd hgbij hK_ne hζ₀
  let edgeOfComp : ConnectedComponents ↥U → H.edgeSet := fun c ↦
    ⟨(hcomp_data c).choose_spec.choose_spec.choose,
     (hcomp_data c).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1⟩
  have hedgeOfComp_bij : ∀ c : ConnectedComponents ↥U,
      BijOn (fun ζ : Circle ↦ g (ζ : ℂ)) (compSet c) (edgeInterior γ (edgeOfComp c).1) :=
    fun c ↦ (hcomp_data c).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
  have hfiber_card : ∀ e : H.edgeSet,
      (edgeOfComp ⁻¹' {e}).Finite ∧ (edgeOfComp ⁻¹' {e}).ncard = edgeFaceMultiplicity γ f e.1 := by
    intro ⟨e, he⟩
    by_cases hne : (edgeInterior γ e ∩ frontier Ω).Nonempty
    · obtain ⟨z, hze, hzfr⟩ := hne
      let Fz : Set ℂ := {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = z}
      have hFz_card : Fz.ncard = edgeFaceMultiplicity γ f e :=
        hD.ncard_sphere_fiber_of_mem_edgeInterior f hgc hgd hgbij he ⟨hze, hzfr⟩
      have hFz_fin : Fz.Finite := Set.finite_of_ncard_ne_zero <| by
        rw [hFz_card, edgeFaceMultiplicity_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨z, hze, hzfr⟩).elim]
        split_ifs <;> omega
      have hz_not_ν : z ∉ Set.range ν := by
        induction e using Sym2.ind with | _ u v =>
        rintro ⟨w, rfl⟩; exact hD.vertex_notMem_image_Ioo he w ((hD.edgeInterior_mk he) ▸ hze)
      let Φ : Fz → ↥(edgeOfComp ⁻¹' {⟨e, he⟩}) := fun ⟨ζ, hζS, hζg⟩ ↦
        let ξ : Circle := toCircle hζS
        let hξU : ξ ∈ U := by simpa [U, ξ, htoCircle_coe hζS, hζg] using hz_not_ν
        ⟨ConnectedComponents.mk ⟨ξ, hξU⟩, by
          simp only [mem_preimage, mem_singleton_iff]; apply Subtype.ext
          have hz1 : z ∈ edgeInterior γ (edgeOfComp (ConnectedComponents.mk ⟨ξ, hξU⟩)).1 := by
            have hmem : ξ ∈ compSet (ConnectedComponents.mk ⟨ξ, hξU⟩) := ⟨⟨ξ, hξU⟩, rfl, rfl⟩
            simpa [ξ, htoCircle_coe hζS, hζg] using (hedgeOfComp_bij _).mapsTo hmem
          by_contra hne_e
          have hne' : (edgeOfComp (ConnectedComponents.mk ⟨ξ, hξU⟩)).1 ≠ e := hne_e
          have he1 := (edgeOfComp (ConnectedComponents.mk ⟨ξ, hξU⟩)).2
          generalize (edgeOfComp (ConnectedComponents.mk ⟨ξ, hξU⟩)).1 = e₁ at hz1 he1 hne'
          induction e using Sym2.ind with | _ u₁ v₁ =>
          induction e₁ using Sym2.ind with | _ u₂ v₂ =>
          rw [hD.edgeInterior_mk he] at hze; rw [hD.edgeInterior_mk he1] at hz1
          exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne he he1 (Ne.symm hne'))
            hze (image_subset_range _ _ hz1)⟩
      have hΦ_bij : Bijective Φ := by
        refine ⟨fun ⟨ζ₁, h₁⟩ ⟨ζ₂, h₂⟩ hEq ↦ Subtype.ext ?_, fun ⟨c, hc⟩ ↦ ?_⟩
        · let c := (Φ ⟨ζ₁, h₁⟩).1
          have hcEq : (Φ ⟨ζ₂, h₂⟩).1 = c := (congrArg Subtype.val hEq).symm
          have hξ₁ : toCircle h₁.1 ∈ compSet c :=
            ⟨⟨toCircle h₁.1, by simpa [U, htoCircle_coe h₁.1, h₁.2] using hz_not_ν⟩, rfl, rfl⟩
          have hξ₂ : toCircle h₂.1 ∈ compSet c := by
            rw [← hcEq]
            exact ⟨⟨toCircle h₂.1, by simpa [U, htoCircle_coe h₂.1, h₂.2] using hz_not_ν⟩, rfl, rfl⟩
          have hceq := (hedgeOfComp_bij c).injOn hξ₁ hξ₂ (by
            rw [htoCircle_coe h₁.1, htoCircle_coe h₂.1, h₁.2, h₂.2])
          have hval := congrArg (Subtype.val : Circle → ℂ) hceq
          rwa [htoCircle_coe h₁.1, htoCircle_coe h₂.1] at hval
        · have he_eq : (edgeOfComp c).1 = e := congrArg Subtype.val hc
          obtain ⟨ξ, hξc, hξg⟩ := (hedgeOfComp_bij c).surjOn (he_eq.symm ▸ hze)
          have hξS : (ξ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
          refine ⟨⟨(ξ : ℂ), hξS, hξg⟩, Subtype.ext ?_⟩
          obtain ⟨⟨ξ', hξ'U⟩, hmk, hval⟩ := hξc
          dsimp only [Φ]; rw [← hmk]; congr 1
          exact Subtype.ext (Subtype.ext
            ((htoCircle_coe hξS).trans (congrArg Subtype.val hval.symm)))
      have : Finite Fz := hFz_fin.to_subtype
      have hfin_sub : Finite ↥(edgeOfComp ⁻¹' {⟨e, he⟩}) :=
        Finite.of_equiv Fz (Equiv.ofBijective Φ hΦ_bij)
      refine ⟨Set.finite_coe_iff.mp hfin_sub, ?_⟩
      rw [← Nat.card_coe_set_eq, ← hFz_card, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofBijective Φ hΦ_bij).symm
    · have hemp : edgeOfComp ⁻¹' {⟨e, he⟩} = ∅ := by
        ext c; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hc
        induction e using Sym2.ind with | _ u v =>
        let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
        have hz : γ he half ∈ edgeInterior γ s(u, v) := by
          rw [hD.edgeInterior_mk he]
          exact ⟨half, ⟨Subtype.coe_lt_coe.mp (by norm_num),
            Subtype.coe_lt_coe.mp (by norm_num)⟩, rfl⟩
        have he_eq : (edgeOfComp c).1 = s(u, v) := congrArg Subtype.val hc
        obtain ⟨ξ, _, hξg⟩ := (hedgeOfComp_bij c).surjOn (he_eq.symm ▸ hz)
        exact hne ⟨γ he half, hz, hfr ▸ ⟨(ξ : ℂ), by simp, hξg⟩⟩
      rw [hemp, Set.ncard_empty, edgeFaceMultiplicity_def,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      exact ⟨Set.finite_empty, rfl⟩
  have hcomp_fin : Finite (ConnectedComponents ↥U) := by
    have huniv : (univ : Set (ConnectedComponents ↥U)) = ⋃ e : H.edgeSet, edgeOfComp ⁻¹' {e} := by
      ext c; simp
    exact Set.finite_univ_iff.mp (huniv ▸ Set.finite_iUnion fun e ↦ (hfiber_card e).1)
  have hcomp_card : Nat.card (ConnectedComponents ↥U) = s := by
    let _ : Fintype (ConnectedComponents ↥U) := Fintype.ofFinite _
    let _ : Fintype H.edgeSet := Fintype.ofFinite _
    change Nat.card (ConnectedComponents ↥U) = faceBoundarySides H ν γ f
    rw [Nat.card_eq_fintype_card, faceBoundarySides_def,
      show Fintype.card (ConnectedComponents ↥U) = Finset.univ.card from rfl,
      Finset.card_eq_sum_card_fiberwise (f := edgeOfComp) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← (hfiber_card e).2, ← Set.ncard_coe_finset]; congr 1; ext c; simp
  have hK_fin : Uᶜ.Finite := by
    have hU_dense : closure U = univ := by
      ext ζ; simp only [mem_univ, iff_true]; rw [_root_.mem_closure_iff]; intro W hW hζW
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp (hW.preimage Circle.exp.continuous) t hζW
      obtain ⟨r, hr, hrnot⟩ := exists_notMem_finite_on_circleExp_Ioo hgc hgd hgbij.injOn
        (Set.finite_range ν) (show t - δ / 2 < t + δ / 2 by linarith)
      exact ⟨Circle.exp r, hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.1, hr.2]), hrnot⟩
    have hU_union : U = ⋃ c : ConnectedComponents ↥U, compSet c := by
      ext ζ; simp only [mem_iUnion, compSet, mem_image, mem_preimage, mem_singleton_iff,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun hζ ↦ ⟨ConnectedComponents.mk ⟨ζ, hζ⟩, hζ, rfl⟩, fun ⟨_, hζ, _⟩ ↦ hζ⟩
    let ends : ConnectedComponents ↥U → Set Circle := fun c ↦
      {Circle.exp (hcomp_data c).choose, Circle.exp (hcomp_data c).choose_spec.choose}
    have hsub_ends : Uᶜ ⊆ ⋃ c : ConnectedComponents ↥U, ends c := fun ζ hζ ↦ by
      have hmem : ζ ∈ ⋃ c : ConnectedComponents ↥U, closure (compSet c) := by
        rw [← closure_iUnion_of_finite, ← hU_union, hU_dense]; exact mem_univ ζ
      obtain ⟨c, hζcl⟩ := mem_iUnion.mp hmem; refine mem_iUnion.mpr ⟨c, ?_⟩
      set a_c := (hcomp_data c).choose
      set b_c := (hcomp_data c).choose_spec.choose
      have heq : compSet c = Circle.exp '' Ioo a_c b_c :=
        (hcomp_data c).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      have hcl_sub : closure (compSet c) ⊆ Circle.exp '' Icc a_c b_c := by
        calc closure (compSet c) = closure (Circle.exp '' Ioo a_c b_c) := congrArg closure heq
          _ ⊆ Circle.exp '' Icc a_c b_c :=
            (isCompact_Icc.image Circle.exp.continuous).isClosed.closure_subset_iff.mpr
              (image_mono Ioo_subset_Icc_self)
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hcl_sub hζcl
      by_cases h1 : t = a_c; · exact Or.inl (h1 ▸ rfl)
      · by_cases h2 : t = b_c; · exact Or.inr (h2 ▸ rfl)
        · exact (hζ (hU_union ▸ mem_iUnion.mpr ⟨c, by
            rw [heq]; exact ⟨t, ⟨lt_of_le_of_ne ht1 (Ne.symm h1), lt_of_le_of_ne ht2 h2⟩,
              rfl⟩⟩)).elim
    exact (Set.finite_iUnion fun c ↦ (Set.finite_singleton _).insert _).subset hsub_ends
  have hU_compl_ne : Uᶜ.Nonempty := by
    obtain ⟨ζ, hζ⟩ := hK_ne; exact ⟨ζ, not_not.mpr hζ⟩
  obtain ⟨n, hn_pos, θ₀, eqv, hθ₀_mono, hθ₀_Ico, hθ₀_iff, harc⟩ :=
    exists_strictMono_angles_bijection hK_fin hU_compl_ne
  have hn_eq : n = s := by rw [← hcomp_card, ← Nat.card_congr eqv, Nat.card_fin]
  subst hn_eq
  let sideEdge : Fin s → Sym2 V := fun j ↦ (edgeOfComp (eqv j)).1
  refine ⟨g, θ₀, sideEdge, hgc, hgd, hgbij, hfr, hθ₀_mono, hθ₀_Ico,
    fun i ↦ by simpa [U] using (hθ₀_iff (Circle.exp (θ₀ i))).mpr ⟨i, rfl⟩,
    fun j ↦ (edgeOfComp (eqv j)).2, fun z hzS ↦ ?_, fun j ↦ ?_⟩
  · have hiff := hθ₀_iff (toCircle hzS)
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_not, htoCircle_coe hzS] at hiff
    rw [hiff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (htoCircle_coe hzS).symm.trans (congrArg Subtype.val hi)⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext ((htoCircle_coe hzS).trans hi)⟩⟩
  · obtain ⟨_, hle2pi, hcomp_eq⟩ := harc j
    have hbij_exp : BijOn Circle.exp
        (Ioo (θ₀ j) (if h : j.1 + 1 < s then θ₀ ⟨j.1 + 1, h⟩ else θ₀ ⟨0, hn_pos⟩ + 2 * Real.pi))
        (compSet (eqv j)) := by
      rw [show compSet (eqv j) = Circle.exp '' _ from hcomp_eq]
      exact (Circle.exp_injOn_Ico hle2pi |>.mono Ioo_subset_Ico_self).bijOn_image
    exact (hedgeOfComp_bij (eqv j)).comp hbij_exp

end SimpleGraph

end
