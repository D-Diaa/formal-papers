module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceCrosscutSplit
public import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinate Chart Tools for Topological Surfaces

This module provides the local 2-manifold coordinate-chart lemmas used in Radó's disk-cover
construction and spanning-tree polygon gluing:

1. `Homeomorph.MappingClassGroup.exists_chart_ball_three`: centered coordinate charts
   `φ : V ≃ₜ ball (0 : ℂ) 3` inside any open neighborhood of `x` on a 2-manifold.
2. `Homeomorph.MappingClassGroup.isConnected_compl_finset_surface`: removing finitely many points
   from a connected Hausdorff 2-manifold leaves a connected open set.
3. `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_init_chart`: initial 1-cell disk patch
   on `φ⁻¹(closedBall 0 1)` inside a coordinate chart.
4. `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_local_sector_at_edge` and
   `Homeomorph.MappingClassGroup.SurfaceDiskPatch.mem_interior_carrier_of_two_cells`: local
   half-disk neighborhoods along edges, showing two-cell edges lie in `interior P.carrier`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Centered Coordinate Charts and Punctured-Surface Connectedness -/

/-- Any point `x` in an open set `W` of a topological 2-manifold admits an open neighborhood
`V ⊆ W` with a homeomorphism `φ : V ≃ₜ ball (0 : ℂ) 3` sending `x ↦ 0`. -/
theorem exists_chart_ball_three {S E : Type*} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) {W : Set S} (hW : IsOpen W) {x : S} (hxW : x ∈ W) :
    ∃ (V : Set S) (_ : IsOpen V) (_ : V ⊆ W) (hxV : x ∈ V)
      (φ : V ≃ₜ ball (0 : ℂ) 3), φ ⟨x, hxV⟩ = ⟨0, mem_ball_self (by norm_num)⟩ := by
  let L : E ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let e : OpenPartialHomeomorph S E := chartAt E x
  have hxe : x ∈ e.source := mem_chart_source E x
  let U : Set S := e.source ∩ W
  have hU_open : IsOpen U := e.open_source.inter hW
  have hxU : x ∈ U := ⟨hxe, hxW⟩
  have hImg_open : IsOpen (L '' (e.target ∩ e.symm ⁻¹' U)) :=
    L.toHomeomorph.isOpenMap _ (e.isOpen_inter_preimage_symm hU_open)
  let c : ℂ := L (e x)
  have hc_mem : c ∈ L '' (e.target ∩ e.symm ⁻¹' U) :=
    ⟨e x, ⟨e.map_source hxe, by simpa only [mem_preimage, e.left_inv hxe] using hxU⟩, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hImg_open c hc_mem
  let B : Set E := L ⁻¹' ball c r
  have hB_open : IsOpen B := isOpen_ball.preimage L.continuous
  have hB_sub : B ⊆ e.target ∩ e.symm ⁻¹' U := fun v hv ↦ by
    obtain ⟨w, hw, hwEq⟩ := hr_sub hv
    exact L.injective hwEq ▸ hw
  let V : Set S := e.source ∩ e ⁻¹' B
  have hV_open : IsOpen V := e.isOpen_inter_preimage hB_open
  have hV_sub : V ⊆ W := fun y ⟨hys, hyB⟩ ↦ by
    have h1 : e.symm (e y) ∈ U := (hB_sub hyB).2
    rw [e.left_inv hys] at h1
    exact h1.2
  have hxV : x ∈ V := ⟨hxe, mem_ball_self hr_pos⟩
  let toFun : V → ball (0 : ℂ) 3 := fun y ↦
    ⟨((3 / r : ℝ) : ℂ) * (L (e y.1) - c), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by norm_num) hr_pos.le)]
      have hy : ‖L (e y.1) - c‖ < r := by simpa [dist_eq_norm] using mem_ball.mp y.2.2
      have : (3 / r) * ‖L (e y.1) - c‖ < (3 / r) * r :=
        mul_lt_mul_of_pos_left hy (div_pos (by norm_num) hr_pos)
      rwa [div_mul_cancel₀ _ hr_pos.ne'] at this⟩
  let invFun : ball (0 : ℂ) 3 → V := fun z ↦
    let w : ℂ := c + ((r / 3 : ℝ) : ℂ) * z.1
    have hw_ball : w ∈ ball c r := by
      rw [mem_ball, dist_eq_norm]
      change ‖c + ((r / 3 : ℝ) : ℂ) * z.1 - c‖ < r
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr_pos.le (by norm_num))]
      have hz : ‖(z : ℂ)‖ < 3 := mem_ball_zero_iff.mp z.2
      nlinarith
    have hLw_mem : L.symm w ∈ B := by
      change L (L.symm w) ∈ ball c r; rwa [L.apply_symm_apply]
    have hLw_tgt : L.symm w ∈ e.target := (hB_sub hLw_mem).1
    ⟨e.symm (L.symm w), ⟨e.map_target hLw_tgt,
      by change L (e (e.symm (L.symm w))) ∈ ball c r
         rw [e.right_inv hLw_tgt, L.apply_symm_apply]; exact hw_ball⟩⟩
  have hleft : LeftInverse invFun toFun := fun ⟨y, hys, hyB⟩ ↦ by
    apply Subtype.ext
    change e.symm (L.symm (c + ((r / 3 : ℝ) : ℂ) * (((3 / r : ℝ) : ℂ) * (L (e y) - c)))) = y
    have hEq : c + ((r / 3 : ℝ) : ℂ) * (((3 / r : ℝ) : ℂ) * (L (e y) - c)) = L (e y) := by
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have h1 : (r / 3) * (3 / r) = 1 := by field_simp [hr_pos.ne']
      rw [h1, Complex.ofReal_one, one_mul, add_sub_cancel]
    rw [hEq, L.symm_apply_apply, e.left_inv hys]
  have hright : RightInverse invFun toFun := fun ⟨z, hz⟩ ↦ by
    apply Subtype.ext
    change ((3 / r : ℝ) : ℂ) *
      (L (e (e.symm (L.symm (c + ((r / 3 : ℝ) : ℂ) * z)))) - c) = z
    have hw_ball : c + ((r / 3 : ℝ) : ℂ) * z ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr_pos.le (by norm_num))]
      have hz' : ‖z‖ < 3 := mem_ball_zero_iff.mp hz; nlinarith
    have hLw_tgt : L.symm (c + ((r / 3 : ℝ) : ℂ) * z) ∈ e.target :=
      (hB_sub (show L (L.symm _) ∈ ball c r by rw [L.apply_symm_apply]; exact hw_ball)).1
    rw [e.right_inv hLw_tgt, L.apply_symm_apply, add_sub_cancel_left, ← mul_assoc,
      ← Complex.ofReal_mul]
    have h1 : (3 / r) * (r / 3) = 1 := by field_simp [hr_pos.ne']
    rw [h1, Complex.ofReal_one, one_mul]
  have hcont_to : Continuous toFun := Continuous.subtype_mk
    (continuous_const.mul ((L.continuous.comp
      (e.continuousOn.comp_continuous continuous_subtype_val
        fun y ↦ y.2.1)).sub continuous_const)) _
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    have hinner : Continuous fun z : ball (0 : ℂ) 3 ↦ L.symm (c + ((r / 3 : ℝ) : ℂ) * z.1) :=
      L.symm.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))
    exact e.continuousOn_symm.comp_continuous hinner fun z ↦ by
      have hw_ball : c + ((r / 3 : ℝ) : ℂ) * z.1 ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hr_pos.le (by norm_num))]
        have hz' : ‖(z : ℂ)‖ < 3 := mem_ball_zero_iff.mp z.2; nlinarith
      exact (hB_sub (show L (L.symm _) ∈ ball c r by rw [L.apply_symm_apply]; exact hw_ball)).1
  let φ : V ≃ₜ ball (0 : ℂ) 3 :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  refine ⟨V, hV_open, hV_sub, hxV, φ, Subtype.ext ?_⟩
  change ((3 / r : ℝ) : ℂ) * (c - c) = 0
  simp

/-- The punctured planar ball `ball (0 : ℂ) r \ {0}` is path-connected for `r > 0`. -/
theorem isPathConnected_ball_sdiff_zero {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : ℂ) r \ {0}) := by
  let x₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hx₀ : x₀ ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · simp only [mem_singleton_iff, x₀, Complex.ofReal_eq_zero]; linarith
  refine ⟨x₀, hx₀, fun z ⟨hzB, hz0⟩ ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hz0)
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hzB
  -- First move radially from `x₀` to `‖z‖` along `(0, r)`, then along the circle of radius `‖z‖`.
  have h1 : JoinedIn (ball (0 : ℂ) r \ {0}) x₀ ((‖z‖ : ℝ) : ℂ) := by
    refine ⟨{ toFun := fun t ↦ ((((1 - t.1) * (r / 2) + t.1 * ‖z‖) : ℝ) : ℂ)
              continuous_toFun := Complex.continuous_ofReal.comp
                (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const))
              source' := by simp [x₀]
              target' := by simp }, fun t ↦ ?_⟩
    have hpos : 0 < (1 - t.1) * (r / 2) + t.1 * ‖z‖ := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; linarith
      · have : 0 ≤ (1 - t.1) * (r / 2) := mul_nonneg (by linarith [t.2.2]) (by linarith)
        have : 0 < t.1 * ‖z‖ := mul_pos ht0 hzn
        linarith
    have hlt : (1 - t.1) * (r / 2) + t.1 * ‖z‖ < r := by
      have : (1 - t.1) * (r / 2) < (1 - t.1) * r ∨ t.1 = 1 := by
        rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · exact Or.inr ht1
        · exact Or.inl (mul_lt_mul_of_pos_left (by linarith) (by linarith))
      rcases this with h | ht1
      · nlinarith [t.2.1]
      · rw [ht1]; linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖((((1 - t.1) * (r / 2) + t.1 * ‖z‖) : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hlt
    · rw [mem_singleton_iff]
      change ((((1 - t.1) * (r / 2) + t.1 * ‖z‖) : ℝ) : ℂ) ≠ 0
      rw [Complex.ofReal_ne_zero]; exact hpos.ne'
  have h2 : JoinedIn (ball (0 : ℂ) r \ {0}) ((‖z‖ : ℝ) : ℂ) z := by
    let θ : ℝ := Complex.arg z
    refine ⟨{ toFun := fun t ↦ ((‖z‖ : ℝ) : ℂ) * Complex.exp ((t.1 * θ : ℝ) * Complex.I)
              continuous_toFun := continuous_const.mul (Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul
                  continuous_const))
              source' := by simp
              target' := by
                change ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 : ℝ) * θ : ℝ) * Complex.I) = z
                rw [one_mul]; exact Complex.norm_mul_exp_arg_mul_I z }, fun t ↦ ?_⟩
    have hnorm : ‖((‖z‖ : ℝ) : ℂ) * Complex.exp ((t.1 * θ : ℝ) * Complex.I)‖ = ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖((‖z‖ : ℝ) : ℂ) * Complex.exp ((t.1 * θ : ℝ) * Complex.I)‖ < r
      rw [hnorm]; exact hzr
    · rw [mem_singleton_iff]
      change ((‖z‖ : ℝ) : ℂ) * Complex.exp ((t.1 * θ : ℝ) * Complex.I) ≠ 0
      intro h0; rw [h0, norm_zero] at hnorm; linarith
  exact h1.trans h2

/-- Removing a single point from a connected open set in a Hausdorff 2-manifold yields a connected
open set. -/
theorem isConnected_sdiff_singleton_of_open_surface {S E : Type*} [TopologicalSpace S] [T2Space S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) {U : Set S} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (v : S) : IsConnected (U \ {v}) := by
  by_cases hvU : v ∈ U
  · obtain ⟨V, hV_open, hV_sub, hvV, φ, hφv⟩ := exists_chart_ball_three hE hU_open hvU
    have hVpunc_conn : IsConnected (V \ {v}) := by
      have himg : (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} = V \ {v} := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(φ.symm z).2, fun hEq ↦ hz.2 ?_⟩
          have hEq' : (φ.symm z : S) = v := hEq
          have hz_eq : z = φ ⟨v, hvV⟩ := by
            have := congrArg φ (Subtype.ext hEq' : φ.symm z = ⟨v, hvV⟩)
            simpa only [φ.apply_symm_apply] using this
          rw [hz_eq, hφv]; rfl
        · rintro ⟨hyV, hyv⟩
          refine ⟨φ ⟨y, hyV⟩, ⟨(φ ⟨y, hyV⟩).2, fun h0 ↦ hyv ?_⟩,
            congrArg Subtype.val (φ.symm_apply_apply ⟨y, hyV⟩)⟩
          have hEq : φ ⟨y, hyV⟩ = φ ⟨v, hvV⟩ :=
            Subtype.ext (h0.trans (congrArg Subtype.val hφv).symm)
          exact congrArg Subtype.val (φ.injective hEq)
      rw [← himg]
      have hsub_conn : IsConnected {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} := by
        have hpc := (isPathConnected_ball_sdiff_zero (r := 3) (by norm_num)).isConnected
        refine ⟨⟨⟨1, by rw [mem_ball_zero_iff, norm_one]; norm_num⟩,
          ⟨by rw [mem_ball_zero_iff, norm_one]; norm_num, one_ne_zero⟩⟩, ?_⟩
        apply (Topology.IsInducing.subtypeVal.isPreconnected_image (s :=
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}})).mp
        have heq : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
            {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 3 \ {0}} = ball (0 : ℂ) 3 \ {0} := by
          ext w; constructor
          · rintro ⟨z, hz, rfl⟩; exact hz
          · intro hw; exact ⟨⟨w, hw.1⟩, hw, rfl⟩
        rw [heq]; exact hpc.isPreconnected
      exact hsub_conn.image _ (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    refine ⟨hVpunc_conn.nonempty.mono (sdiff_subset_sdiff hV_sub Subset.rfl), ?_⟩
    intro A B hA hB hcov hAn hBn
    have hV_sub_AB : V \ {v} ⊆ A ∪ B := (sdiff_subset_sdiff hV_sub Subset.rfl).trans hcov
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hV_side : V \ {v} ⊆ A ∨ V \ {v} ⊆ B := by
      by_contra hnot; push Not at hnot
      obtain ⟨x₁, hx₁, hx₁n⟩ := not_subset.mp hnot.1
      obtain ⟨x₂, hx₂, hx₂n⟩ := not_subset.mp hnot.2
      have hx₁B : x₁ ∈ B := (hV_sub_AB hx₁).resolve_left hx₁n
      have hx₂A : x₂ ∈ A := (hV_sub_AB hx₂).resolve_right hx₂n
      obtain ⟨w, hwV, hwA, hwB⟩ := hVpunc_conn.isPreconnected A B hA hB hV_sub_AB
        ⟨x₂, hx₂, hx₂A⟩ ⟨x₁, hx₁, hx₁B⟩
      have : w ∈ (U \ {v}) ∩ (A ∩ B) := ⟨⟨hV_sub hwV.1, hwV.2⟩, hwA, hwB⟩
      rw [hdisj] at this; exact this
    rcases hV_side with hVA | hVB
    · let A' : Set S := A ∪ V
      let B' : Set S := B \ {v}
      have hcov' : U ⊆ A' ∪ B' := fun y hy ↦ by
        by_cases hyv : y = v
        · exact Or.inl (Or.inr (hyv ▸ hvV))
        · rcases hcov ⟨hy, hyv⟩ with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨h, hyv⟩
      have hAn' : (U ∩ A').Nonempty := ⟨v, hvU, Or.inr hvV⟩
      have hBn' : (U ∩ B').Nonempty := by
        obtain ⟨y, hyU, hyB⟩ := hBn; exact ⟨y, hyU.1, hyB, hyU.2⟩
      obtain ⟨w, hwU, hwA', hwB'⟩ := hU_conn.isPreconnected A' B'
        (hA.union hV_open) (hB.sdiff isClosed_singleton) hcov' hAn' hBn'
      rcases hwA' with hwA | hwV
      · have : w ∈ (U \ {v}) ∩ (A ∩ B) := ⟨⟨hwU, hwB'.2⟩, hwA, hwB'.1⟩
        rw [hdisj] at this; exact this
      · have : w ∈ (U \ {v}) ∩ (A ∩ B) := ⟨⟨hwU, hwB'.2⟩, hVA ⟨hwV, hwB'.2⟩, hwB'.1⟩
        rw [hdisj] at this; exact this
    · let A' : Set S := A \ {v}
      let B' : Set S := B ∪ V
      have hcov' : U ⊆ A' ∪ B' := fun y hy ↦ by
        by_cases hyv : y = v
        · exact Or.inr (Or.inr (hyv ▸ hvV))
        · rcases hcov ⟨hy, hyv⟩ with h | h
          · exact Or.inl ⟨h, hyv⟩
          · exact Or.inr (Or.inl h)
      have hAn' : (U ∩ A').Nonempty := by
        obtain ⟨y, hyU, hyA⟩ := hAn; exact ⟨y, hyU.1, hyA, hyU.2⟩
      have hBn' : (U ∩ B').Nonempty := ⟨v, hvU, Or.inr hvV⟩
      obtain ⟨w, hwU, hwA', hwB'⟩ := hU_conn.isPreconnected A' B'
        (hA.sdiff isClosed_singleton) (hB.union hV_open) hcov' hAn' hBn'
      rcases hwB' with hwB | hwV
      · have : w ∈ (U \ {v}) ∩ (A ∩ B) := ⟨⟨hwU, hwA'.2⟩, hwA'.1, hwB⟩
        rw [hdisj] at this; exact this
      · have : w ∈ (U \ {v}) ∩ (A ∩ B) := ⟨⟨hwU, hwA'.2⟩, hwA'.1, hVB ⟨hwV, hwA'.2⟩⟩
        rw [hdisj] at this; exact this
  · have hEq : U \ {v} = U := by
      ext y; simp only [mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
      rintro hy rfl; exact hvU hy
    rwa [hEq]

/-- Removing any finite set of points from a connected Hausdorff 2-manifold leaves a connected
open set. -/
theorem isConnected_compl_finset_surface {S E : Type*} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E S] (hE : Module.finrank ℝ E = 2) (F : Finset S) :
    IsConnected ((F : Set S)ᶜ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isConnected_univ
  | @insert v s _ ih =>
    have hopen : IsOpen ((s : Set S)ᶜ) := s.finite_toSet.isClosed.isOpen_compl
    have hEq : ((insert v s : Finset S) : Set S)ᶜ = (s : Set S)ᶜ \ {v} := by
      ext y; simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or, mem_sdiff,
        mem_singleton_iff, and_comm]
    rw [hEq]
    exact isConnected_sdiff_singleton_of_open_surface hE hopen ih v

/-! ### 2. Initial Single-Cell Patch Inside a Coordinate Chart -/

/-- Any coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3` yields an initial 1-cell `SurfaceDiskPatch`
covering `φ⁻¹(closedBall 0 1)` with two vertices `φ⁻¹(1), φ⁻¹(-1)` and two semicircle edges. -/
theorem SurfaceDiskPatch.exists_init_chart {S : Type*} [TopologicalSpace S] [T2Space S]
    {V : Set S} (hV_open : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3) :
    ∃ P : SurfaceDiskPatch S,
      P.carrier = (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ closedBall (0 : ℂ) 1} := by
  classical
  let emb : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
  have hemb_inj : Injective emb := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hemb_cont : Continuous emb := continuous_subtype_val.comp φ.symm.continuous
  have hcb_ball3 : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → z ∈ ball (0 : ℂ) 3 := fun z hz ↦ by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hz]
  let f_cb : closedBall (0 : ℂ) 1 → S := fun z ↦ emb ⟨z.1, hcb_ball3 z.1 z.2⟩
  have hf_cont : Continuous f_cb := hemb_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hf_inj : Injective f_cb := fun z₁ z₂ h ↦ by
    have h0 := hemb_inj h
    exact Subtype.ext (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) h0)
  let C : Set S := range f_cb
  have hC_eq : C = emb '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ closedBall (0 : ℂ) 1} := by
    ext x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨⟨z.1, hcb_ball3 z.1 z.2⟩, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z.1, hz⟩, rfl⟩
  have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let eC : closedBall (0 : ℂ) 1 ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun z ↦ ⟨f_cb z, mem_range_self z⟩)
      ⟨fun z₁ z₂ h ↦ hf_inj (congrArg (Subtype.val : C → S) h), fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩⟩)
      (hf_cont.subtype_mk _)
  have hC_closed : IsClosed C := (isCompact_range hf_cont).isClosed
  have hB_open : IsOpen (f_cb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1}) := by
    let U_V : Set V := φ ⁻¹' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 1}
    have hUV_open : IsOpen U_V :=
      (isOpen_ball.preimage continuous_subtype_val).preimage φ.continuous
    have hEq : f_cb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} =
        (Subtype.val : V → S) '' U_V := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨φ.symm ⟨z.1, hcb_ball3 z.1 z.2⟩, ?_, rfl⟩
        change (φ (φ.symm ⟨z.1, hcb_ball3 z.1 z.2⟩) : ℂ) ∈ ball (0 : ℂ) 1
        simpa [φ.apply_symm_apply] using hz
      · rintro ⟨y, hy, rfl⟩
        have hyB : (φ y : ℂ) ∈ ball (0 : ℂ) 1 := hy
        refine ⟨⟨(φ y : ℂ), ball_subset_closedBall hyB⟩, hyB, ?_⟩
        change (φ.symm ⟨(φ y : ℂ), _⟩ : S) = y.1
        exact congrArg Subtype.val (φ.symm_apply_apply y)
    rw [hEq]
    exact hV_open.isOpenMap_subtype_val _ hUV_open
  have hint_C : f_cb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} = interior C := by
    refine Subset.antisymm (interior_maximal (fun _ ⟨z, _, h⟩ ↦ h ▸ mem_range_self z) hB_open) ?_
    intro x hxint
    obtain ⟨z, rfl⟩ := interior_subset hxint
    by_cases hzS : (z : ℂ) ∈ sphere (0 : ℂ) 1
    · exfalso
      have hopen_pre : IsOpen (emb ⁻¹' interior C) := isOpen_interior.preimage hemb_cont
      have hz_pre : ⟨z.1, hcb_ball3 z.1 z.2⟩ ∈ emb ⁻¹' interior C := hxint
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen_pre _ hz_pre
      let δ : ℝ := min (η / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hη) one_pos
      let w : ℂ := ((1 + δ : ℝ) : ℂ) * z.1
      have hwn : ‖w‖ = 1 + δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          mem_sphere_zero_iff_norm.mp hzS, mul_one]
      have hw3 : w ∈ ball (0 : ℂ) 3 := by
        rw [mem_ball_zero_iff, hwn]; linarith [min_le_right (η / 2) 1]
      have hw_dist : dist (⟨w, hw3⟩ : ball (0 : ℂ) 3) ⟨z.1, hcb_ball3 z.1 z.2⟩ < η := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsub : w - z.1 = (δ : ℂ) * z.1 := by dsimp [w]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
          mem_sphere_zero_iff_norm.mp hzS, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
      obtain ⟨z', hEq⟩ := interior_subset (hη_sub hw_dist)
      have hw_eq : (z' : ℂ) = w := congrArg Subtype.val (hemb_inj hEq)
      have := mem_closedBall_zero_iff.mp z'.2
      rw [hw_eq, hwn] at this; linarith
    · refine ⟨z, ?_, rfl⟩
      rw [mem_ofPred_eq, mem_ball_zero_iff]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2)
        (fun h ↦ hzS (mem_sphere_zero_iff_norm.mpr h))
  have hfr_C : f_cb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ sphere (0 : ℂ) 1} = frontier C := by
    rw [hC_closed.frontier_eq, ← hint_C]; ext x; constructor
    · rintro ⟨z, hzS, rfl⟩
      refine ⟨mem_range_self z, fun ⟨w, hwB, hEq⟩ ↦ ?_⟩
      have := hf_inj hEq; subst this
      have := mem_ball_zero_iff.mp hwB; have := mem_sphere_zero_iff_norm.mp hzS; linarith
    · rintro ⟨⟨z, rfl⟩, hnotB⟩
      refine ⟨z, ?_, rfl⟩
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp z.2) (not_lt.mp fun hlt ↦
        hnotB ⟨z, mem_ball_zero_iff.mpr hlt, rfl⟩)
  let p₁ : closedBall (0 : ℂ) 1 := ⟨1, by rw [mem_closedBall_zero_iff, norm_one]⟩
  let p₂ : closedBall (0 : ℂ) 1 := ⟨-1, by rw [mem_closedBall_zero_iff, norm_neg, norm_one]⟩
  let a : S := f_cb p₁
  let b : S := f_cb p₂
  have hab : a ≠ b := fun h ↦ by
    have := congrArg Subtype.val (hf_inj h); norm_num [p₁, p₂] at this
  let c₁ : Path (1 : ℂ) (-1 : ℂ) :=
    { toFun := fun t ↦ Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I)
      continuous_toFun := Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
          continuous_const)
      source' := by simp
      target' := by simp [Complex.exp_pi_mul_I] }
  let c₂ : Path (1 : ℂ) (-1 : ℂ) :=
    { toFun := fun t ↦ Complex.exp ((-(Real.pi * t.1) : ℝ) * Complex.I)
      continuous_toFun := Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_subtype_val).neg).mul continuous_const)
      source' := by simp
      target' := by
        change Complex.exp ((-(Real.pi * 1) : ℝ) * Complex.I) = -1
        rw [mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
          inv_one] }
  have hc₁_sph : ∀ t : I, c₁ t ∈ sphere (0 : ℂ) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _
  have hc₂_sph : ∀ t : I, c₂ t ∈ sphere (0 : ℂ) 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_ofReal_mul_I _
  have hc₁_inj : Injective c₁ := fun s t h ↦ by
    have hre : Real.cos (Real.pi * s.1) = Real.cos (Real.pi * t.1) := by
      have h1 := congrArg Complex.re h
      change (Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * Complex.I)).re =
        (Complex.exp (((Real.pi * t.1 : ℝ) : ℂ) * Complex.I)).re at h1
      rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h1
    have hpi := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le s.2.1, by nlinarith [Real.pi_pos, s.2.2]⟩
      ⟨mul_nonneg Real.pi_pos.le t.2.1, by nlinarith [Real.pi_pos, t.2.2]⟩ hre
    exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' hpi)
  have hc₂_inj : Injective c₂ := fun s t h ↦ by
    have hre : Real.cos (Real.pi * s.1) = Real.cos (Real.pi * t.1) := by
      have h1 := congrArg Complex.re h
      change (Complex.exp (((-(Real.pi * s.1) : ℝ) : ℂ) * Complex.I)).re =
        (Complex.exp (((-(Real.pi * t.1) : ℝ) : ℂ) * Complex.I)).re at h1
      rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, Real.cos_neg] at h1
    have hpi := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le s.2.1, by nlinarith [Real.pi_pos, s.2.2]⟩
      ⟨mul_nonneg Real.pi_pos.le t.2.1, by nlinarith [Real.pi_pos, t.2.2]⟩ hre
    exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' hpi)
  have hc_un : range c₁ ∪ range c₂ = sphere (0 : ℂ) 1 := by
    refine Subset.antisymm
      (union_subset (range_subset_iff.mpr hc₁_sph) (range_subset_iff.mpr hc₂_sph)) ?_
    intro z hz
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hre : z = Complex.exp ((Complex.arg z : ℝ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z; rw [hzn, Complex.ofReal_one, one_mul] at h
      exact h.symm
    rcases le_or_gt 0 (Complex.arg z) with harg | harg
    · left
      refine ⟨⟨Complex.arg z / Real.pi, div_nonneg harg Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi z)⟩, ?_⟩
      change Complex.exp ((Real.pi * (Complex.arg z / Real.pi) : ℝ) * Complex.I) = z
      rw [mul_div_cancel₀ _ Real.pi_pos.ne']; exact hre.symm
    · right
      refine ⟨⟨-Complex.arg z / Real.pi, div_nonneg (by linarith) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg z])⟩, ?_⟩
      change Complex.exp ((-(Real.pi * (-Complex.arg z / Real.pi)) : ℝ) * Complex.I) = z
      rw [mul_div_cancel₀ _ Real.pi_pos.ne', neg_neg]; exact hre.symm
  have hc_inter : range c₁ ∩ range c₂ = {(1 : ℂ), -1} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨c₁.source_mem_range, c₂.source_mem_range⟩
      · exact ⟨c₁.target_mem_range, c₂.target_mem_range⟩)
    rintro z ⟨⟨s, rfl⟩, ⟨t, hEq⟩⟩
    have him : Real.sin (Real.pi * s.1) = -Real.sin (Real.pi * t.1) := by
      have h1 := congrArg Complex.im hEq.symm
      change (Complex.exp (((Real.pi * s.1 : ℝ) : ℂ) * Complex.I)).im =
        (Complex.exp (((-(Real.pi * t.1) : ℝ) : ℂ) * Complex.I)).im at h1
      rwa [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h1
    have hs_nn : 0 ≤ Real.sin (Real.pi * s.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
        (by nlinarith [Real.pi_pos, s.2.2])
    have ht_nn : 0 ≤ Real.sin (Real.pi * t.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
        (by nlinarith [Real.pi_pos, t.2.2])
    have hs0 : Real.sin (Real.pi * s.1) = 0 := by linarith
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · left; have : s = 0 := Subtype.ext h0.symm; rw [this, c₁.source]
    · rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · right; have : s = 1 := Subtype.ext h1; rw [this, c₁.target]; simp
      · exfalso
        have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
        linarith
  let γ₁ : Path a b :=
    { toFun := fun t ↦ f_cb ⟨c₁ t, sphere_subset_closedBall (hc₁_sph t)⟩
      continuous_toFun := hf_cont.comp (c₁.continuous.subtype_mk _)
      source' := congrArg f_cb (Subtype.ext c₁.source)
      target' := congrArg f_cb (Subtype.ext c₁.target) }
  let γ₂ : Path a b :=
    { toFun := fun t ↦ f_cb ⟨c₂ t, sphere_subset_closedBall (hc₂_sph t)⟩
      continuous_toFun := hf_cont.comp (c₂.continuous.subtype_mk _)
      source' := congrArg f_cb (Subtype.ext c₂.source)
      target' := congrArg f_cb (Subtype.ext c₂.target) }
  have hγ₁_inj : Injective γ₁ := fun s t h ↦ hc₁_inj (congrArg Subtype.val (hf_inj h))
  have hγ₂_inj : Injective γ₂ := fun s t h ↦ hc₂_inj (congrArg Subtype.val (hf_inj h))
  have hγ_inter : range γ₁ ∩ range γ₂ = {a, b} := by
    refine Subset.antisymm ?_ (by
      rintro x (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, γ₂.source_mem_range⟩
      · exact ⟨γ₁.target_mem_range, γ₂.target_mem_range⟩)
    rintro _ ⟨⟨s, rfl⟩, ⟨t, hEq⟩⟩
    have hcEq : c₂ t = c₁ s := congrArg Subtype.val (hf_inj hEq)
    rcases hc_inter.subset ⟨⟨s, rfl⟩, ⟨t, hcEq⟩⟩ with h1 | hm1
    · exact Or.inl (congrArg f_cb (Subtype.ext h1))
    · exact Or.inr (congrArg f_cb (Subtype.ext hm1))
  have hγ_un : range γ₁ ∪ range γ₂ = frontier C := by
    rw [← hfr_C]; ext x; constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨⟨c₁ t, sphere_subset_closedBall (hc₁_sph t)⟩, hc₁_sph t, rfl⟩
      · exact ⟨⟨c₂ t, sphere_subset_closedBall (hc₂_sph t)⟩, hc₂_sph t, rfl⟩
    · rintro ⟨z, hzS, rfl⟩
      rcases hc_un.symm.subset hzS with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, congrArg f_cb (Subtype.ext ht)⟩
      · exact Or.inr ⟨t, congrArg f_cb (Subtype.ext ht)⟩
  let G : SurfaceGraph S :=
    { verts := {a, b}
      edges := {range γ₁, range γ₂}
      edge_arc := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine ⟨a, by simp, b, by simp, hab, γ₁, hγ₁_inj, rfl, ?_⟩
          rw [Finset.coe_insert, Finset.coe_singleton]
          exact inter_eq_right.mpr (by
            rintro x (rfl | rfl); exacts [γ₁.source_mem_range, γ₁.target_mem_range])
        · refine ⟨a, by simp, b, by simp, hab, γ₂, hγ₂_inj, rfl, ?_⟩
          rw [Finset.coe_insert, Finset.coe_singleton]
          exact inter_eq_right.mpr (by
            rintro x (rfl | rfl); exacts [γ₂.source_mem_range, γ₂.target_mem_range])
      edge_disj := fun e₁ he₁ e₂ he₂ hne ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rw [Finset.coe_insert, Finset.coe_singleton]
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact hγ_inter.subset
        · rw [inter_comm]; exact hγ_inter.subset
        · exact (hne rfl).elim
      vert_mem_edge := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨range γ₁, by simp, γ₁.source_mem_range⟩
        · exact ⟨range γ₁, by simp, γ₁.target_mem_range⟩ }
  have hG_loc : G.locus = frontier C := by
    rw [SurfaceGraph.locus_def, ← hγ_un]; ext x
    simp only [G, mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton, mem_union]
    exact ⟨fun ⟨_, h, hx⟩ ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ hx)) (fun h2 ↦ Or.inr (h2 ▸ hx)),
      fun h ↦ h.elim (fun h1 ↦ ⟨range γ₁, Or.inl rfl, h1⟩) (fun h2 ↦ ⟨range γ₂, Or.inr rfl, h2⟩)⟩
  let P : SurfaceDiskPatch S :=
    { graph := G
      cells := {C}
      cell_disk := fun D hD ↦ by
        rw [Finset.mem_singleton.mp hD]
        refine ⟨eC, hint_C, hfr_C, hG_loc.symm.subset, fun ed hed ↦ ?_,
          ⟨a, by simp [G], b, by simp [G], hab, hγ_un ▸ Or.inl γ₁.source_mem_range,
            hγ_un ▸ Or.inl γ₁.target_mem_range⟩, ?_⟩
        · left; rw [← hG_loc]; exact fun x hx ↦ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨ed, hed, hx⟩
        · rw [hG_loc, hC_closed.frontier_eq]; exact disjoint_sdiff_self_right
      cell_disj := fun C₁ h₁ C₂ h₂ hne ↦ by
        rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at hne; exact (hne rfl).elim
      edge_cells := fun ed hed ↦ by
        left
        refine ⟨C, ⟨Finset.mem_singleton_self C, ?_⟩, fun D ⟨hD, _⟩ ↦ Finset.mem_singleton.mp hD⟩
        have hsub : ed ⊆ frontier C :=
          hG_loc ▸ fun x hx ↦ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨ed, hed, hx⟩
        exact hsub.trans hC_closed.frontier_subset }
  refine ⟨P, ?_⟩
  rw [SurfaceDiskPatch.carrier_def]
  simp only [P, Finset.mem_singleton, iUnion_iUnion_eq_left]
  exact hC_eq

/-! ### 3. Local Edge Sectors, Two-Cell Interiority, and Circle-Avoiding Cell Splits -/

/-- Around any open-edge subarc `γ [t₀ - η, t₀ + η]` of an edge `e ⊆ C` contained in an open set
`W`, there is a continuous injection `h : I × I → C ∩ W` mapping `(u, 0) ↦ γ (t₀ - η + 2η u)` and
`I × (0, 1]` into `interior C`. -/
theorem SurfaceDiskPatch.exists_local_sector_at_edge {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {C e : Set S} (hC : C ∈ P.cells) (he : e ∈ P.graph.edges)
    (heC : e ⊆ C) {a b : S} {γ : Path a b} (hγ_inj : Injective γ) (hγ_r : range γ = e)
    {t₀ : I} {η : ℝ} (hη_pos : 0 < η) (hlo : 0 < (t₀ : ℝ) - η) (hhi : (t₀ : ℝ) + η < 1)
    {W : Set S} (hW_open : IsOpen W)
    (harc_W : ∀ u : I, γ ⟨(t₀ : ℝ) - η + 2 * η * u.1,
      by nlinarith [u.2.1], by nlinarith [u.2.2]⟩ ∈ W) :
    ∃ h : I × I → S,
      Continuous h ∧ Injective h ∧ range h ⊆ C ∩ W ∧
      (∀ u : I, h (u, 0) = γ ⟨(t₀ : ℝ) - η + 2 * η * u.1,
        by nlinarith [u.2.1], by nlinarith [u.2.2]⟩) ∧
      (∀ p : I × I, (0 : I) < p.2 → h p ∈ interior C) := by
  obtain ⟨eC, heC_int, heC_fr, -, -, -, -⟩ := P.cell_disk C hC
  have he_fr : e ⊆ frontier C := P.edge_subset_frontier_of_subset_cell he hC heC
  let param : I → I :=
    fun u ↦ ⟨(t₀ : ℝ) - η + 2 * η * u.1, by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  have hparam_cont : Continuous param :=
    Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _
  have hparam_inj : Injective param := fun u₁ u₂ h ↦ Subtype.ext (by
    have hval := congrArg Subtype.val h
    change (t₀ : ℝ) - η + 2 * η * u₁.1 = (t₀ : ℝ) - η + 2 * η * u₂.1 at hval
    nlinarith)
  let g : I → closedBall (0 : ℂ) 1 := fun u ↦ eC.symm ⟨γ (param u), heC (hγ_r ▸ mem_range_self _)⟩
  have hg_cont : Continuous g :=
    eC.symm.continuous.comp ((γ.continuous.comp hparam_cont).subtype_mk _)
  have hg_inj : Injective g := fun u₁ u₂ h ↦
    hparam_inj (hγ_inj (congrArg Subtype.val (eC.symm.injective h)))
  have hg_sph : ∀ u : I, (g u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u ↦ by
    obtain ⟨z, hzS, hze⟩ := heC_fr.symm.subset (he_fr (hγ_r ▸ mem_range_self (param u)))
    have hEq : z = g u := eC.injective (Subtype.ext (hze.trans
      (congrArg Subtype.val (eC.apply_symm_apply
        ⟨γ (param u), heC (hγ_r ▸ mem_range_self _)⟩)).symm))
    exact hEq ▸ hzS
  -- Find `δ ∈ (0, 1/2]` such that `eC ((1 - δ * v) • g u) ∈ W` for all `(u, v) ∈ I × I`.
  let emb : closedBall (0 : ℂ) 1 → S := fun z ↦ (eC z : S)
  have hemb_cont : Continuous emb := continuous_subtype_val.comp eC.continuous
  let preW : Set (closedBall (0 : ℂ) 1) := emb ⁻¹' W
  have hpreW_open : IsOpen preW := hW_open.preimage hemb_cont
  -- By compactness of `I`, get a uniform `ε > 0` with `I × [0, ε]` mapping into `preW`.
  have htube : ∃ ε : ℝ, 0 < ε ∧ ∃ hεle : ε ≤ 1 / 2, ∀ u : I, ∀ r : ℝ,
      ∀ hr0 : 0 ≤ r, ∀ hrle : r ≤ ε,
      (⟨((1 - r : ℝ) : ℝ) • (g u : ℂ), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
          mem_sphere_zero_iff_norm.mp (hg_sph u), mul_one]; linarith⟩ :
        closedBall (0 : ℂ) 1) ∈ preW := by
    have hK_sub : ∀ u : I, g u ∈ preW := fun u ↦ by
      change (eC (g u) : S) ∈ W
      have : (eC (g u) : S) = γ (param u) := congrArg Subtype.val (eC.apply_symm_apply _)
      rw [this]; exact harc_W u
    have hex : ∀ u : I, ∃ d > 0, ball (g u) d ⊆ preW := fun u ↦
      Metric.isOpen_iff.mp hpreW_open (g u) (hK_sub u)
    choose d hd_pos hd_sub using hex
    have hcov : (univ : Set I) ⊆ ⋃ u : I, g ⁻¹' ball (g u) (d u / 2) := fun u _ ↦
      mem_iUnion.mpr ⟨u, mem_ball_self (half_pos (hd_pos u))⟩
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun u ↦ g ⁻¹' ball (g u) (d u / 2)) (fun u ↦ isOpen_ball.preimage hg_cont) hcov
    have hF_ne : F.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hF_cov (mem_univ (0 : I)); simp [h] at this
    let ε₀ := F.inf' hF_ne (fun u ↦ d u / 2)
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hF_ne).mpr fun u _ ↦ half_pos (hd_pos u)
    refine ⟨min ε₀ (1 / 2), lt_min hε₀_pos (by norm_num), min_le_right _ _, fun u r hr0 hrle ↦ ?_⟩
    obtain ⟨u₀, hu₀F, hu_ball⟩ := mem_iUnion₂.mp (hF_cov (mem_univ u))
    have hdu₀ : ε₀ ≤ d u₀ / 2 := Finset.inf'_le (fun v ↦ d v / 2) hu₀F
    have hdist_u : dist (g u) (g u₀) < d u₀ / 2 := hu_ball
    let w : closedBall (0 : ℂ) 1 := ⟨((1 - r : ℝ) : ℝ) • (g u : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by linarith [min_le_right ε₀ (1 / 2)]),
        mem_sphere_zero_iff_norm.mp (hg_sph u), mul_one]; linarith⟩
    have hdist_w : dist w (g u) = r := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hsub : ((1 - r : ℝ) • (g u : ℂ)) - (g u : ℂ) = (-r : ℝ) • (g u : ℂ) := by
        rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      change ‖((1 - r : ℝ) • (g u : ℂ)) - (g u : ℂ)‖ = r
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0,
        mem_sphere_zero_iff_norm.mp (hg_sph u), mul_one]
    have hdist_tot : dist w (g u₀) < d u₀ := by
      have htri := dist_triangle w (g u) (g u₀)
      have hre : r ≤ ε₀ := hrle.trans (min_le_left _ _)
      linarith
    exact hd_sub u₀ hdist_tot
  obtain ⟨ε, hε_pos, hε_le, hε_W⟩ := htube
  let sec : I × I → closedBall (0 : ℂ) 1 := fun p ↦
    ⟨(1 - ε * p.2.1 : ℝ) • (g p.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (by nlinarith [p.2.2.2]),
        mem_sphere_zero_iff_norm.mp (hg_sph p.1), mul_one]
      nlinarith [p.2.2.1]⟩
  have hsec_cont : Continuous sec := Continuous.subtype_mk
    ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
      (continuous_subtype_val.comp (hg_cont.comp continuous_fst))) _
  have hsec_inj : Injective sec := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ by
    have hval : (1 - ε * v₁.1 : ℝ) • (g u₁ : ℂ) = (1 - ε * v₂.1 : ℝ) • (g u₂ : ℂ) :=
      congrArg Subtype.val h
    have hn₁ : ‖(1 - ε * v₁.1 : ℝ) • (g u₁ : ℂ)‖ = 1 - ε * v₁.1 := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [v₁.2.2]),
        mem_sphere_zero_iff_norm.mp (hg_sph u₁), mul_one]
    have hn₂ : ‖(1 - ε * v₂.1 : ℝ) • (g u₂ : ℂ)‖ = 1 - ε * v₂.1 := by
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [v₂.2.2]),
        mem_sphere_zero_iff_norm.mp (hg_sph u₂), mul_one]
    have hnorm_eq : 1 - ε * v₁.1 = 1 - ε * v₂.1 := by rw [← hn₁, ← hn₂, hval]
    have hv_eq : v₁ = v₂ := Subtype.ext (by nlinarith)
    subst hv_eq
    have hpos : (1 - ε * v₁.1 : ℝ) ≠ 0 := by nlinarith [v₁.2.2]
    have hg_eq : (g u₁ : ℂ) = (g u₂ : ℂ) := smul_right_injective ℂ hpos hval
    exact Prod.ext (hg_inj (Subtype.ext hg_eq)) rfl
  let h : I × I → S := emb ∘ sec
  refine ⟨h, hemb_cont.comp hsec_cont, fun p₁ p₂ hEq ↦ hsec_inj (eC.injective (Subtype.ext hEq)),
    ?_, fun u ↦ ?_, fun p hp ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine ⟨(eC (sec p)).2, ?_⟩
    exact hε_W p.1 (ε * p.2.1) (mul_nonneg hε_pos.le p.2.2.1) (by nlinarith [p.2.2.2])
  · change (eC (sec (u, 0)) : S) = γ (param u)
    have hsec0 : sec (u, 0) = g u := Subtype.ext (by simp [sec])
    rw [hsec0]; exact congrArg Subtype.val (eC.apply_symm_apply _)
  · rw [← heC_int]
    refine ⟨sec p, ?_, rfl⟩
    rw [mem_ofPred_eq, mem_ball_zero_iff]
    change ‖(1 - ε * p.2.1 : ℝ) • (g p.1 : ℂ)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith [p.2.2.2]),
      mem_sphere_zero_iff_norm.mp (hg_sph p.1), mul_one]
    have hp_real : (0 : ℝ) < p.2.1 := hp
    nlinarith

/-- On a Hausdorff 2-manifold, if an edge `e ∈ P.graph.edges` belongs to two distinct cells
`C₁, C₂ ∈ P.cells`, then its open interior `e \ P.graph.verts` lies in `interior P.carrier`. -/
theorem SurfaceDiskPatch.mem_interior_carrier_of_two_cells {S E : Type*} [TopologicalSpace S]
    [T2Space S] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) (P : SurfaceDiskPatch S) {e C₁ C₂ : Set S}
    (he : e ∈ P.graph.edges) (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (hne : C₁ ≠ C₂)
    (he₁ : e ⊆ C₁) (he₂ : e ⊆ C₂) :
    e \ (P.graph.verts : Set S) ⊆ interior P.carrier := by
  obtain ⟨a, haV, b, hbV, _, γ, hγ_inj, rfl, hγV⟩ := P.graph.edge_arc e he
  rintro x ⟨⟨t₀, rfl⟩, hxV⟩
  have ht₀_pos : (0 : ℝ) < t₀.1 := lt_of_le_of_ne t₀.2.1 fun h ↦
    hxV (by have : t₀ = 0 := Subtype.ext h.symm; rw [this, γ.source]; exact haV)
  have ht₀_lt1 : t₀.1 < 1 := lt_of_le_of_ne t₀.2.2 fun h ↦
    hxV (by have : t₀ = 1 := Subtype.ext h; rw [this, γ.target]; exact hbV)
  obtain ⟨V, hV_open, -, hxV_in, φ, -⟩ := exists_chart_ball_three hE isOpen_univ (mem_univ (γ t₀))
  have hpre_open : IsOpen (γ ⁻¹' V) := hV_open.preimage γ.continuous
  obtain ⟨d, hd_pos, hd_sub⟩ := Metric.isOpen_iff.mp hpre_open t₀ hxV_in
  let η : ℝ := min (min (d / 2) (t₀.1 / 2)) ((1 - t₀.1) / 2)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hd_pos) (half_pos ht₀_pos))
    (half_pos (sub_pos.mpr ht₀_lt1))
  have hη_lo : 0 < t₀.1 - η := by
    have h1 : η ≤ t₀.1 / 2 :=
      (min_le_left (min (d / 2) (t₀.1 / 2)) ((1 - t₀.1) / 2)).trans
        (min_le_right (d / 2) (t₀.1 / 2))
    linarith
  have hη_hi : t₀.1 + η < 1 := by
    have h1 : η ≤ (1 - t₀.1) / 2 := min_le_right (min (d / 2) (t₀.1 / 2)) ((1 - t₀.1) / 2)
    linarith
  have harc_V : ∀ u : I, γ ⟨t₀.1 - η + 2 * η * u.1,
      by nlinarith [u.2.1], by nlinarith [u.2.2]⟩ ∈ V := fun u ↦ by
    apply hd_sub
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hsub : t₀.1 - η + 2 * η * u.1 - t₀.1 = η * (2 * u.1 - 1) := by ring
    change |t₀.1 - η + 2 * η * u.1 - t₀.1| < d
    rw [hsub, abs_mul, abs_of_pos hη_pos]
    have habs : |2 * u.1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    have hηd : η ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith
  obtain ⟨h₁, hh₁_cont, hh₁_inj, hh₁_r, hh₁_bdy, hh₁_int⟩ :=
    P.exists_local_sector_at_edge hC₁ he he₁ hγ_inj rfl hη_pos hη_lo hη_hi hV_open harc_V
  obtain ⟨h₂, hh₂_cont, hh₂_inj, hh₂_r, hh₂_bdy, hh₂_int⟩ :=
    P.exists_local_sector_at_edge hC₂ he he₂ hγ_inj rfl hη_pos hη_lo hη_hi hV_open harc_V
  -- Glue `h₁` on `{v ≥ 1/2}` and `h₂` on `{v ≤ 1/2}` into a continuous injection `H : I × I → V`.
  let H : I × I → S := fun p ↦
    if hv : (1 / 2 : ℝ) ≤ p.2.1 then
      h₁ (p.1, ⟨2 * p.2.1 - 1, by linarith, by linarith [p.2.2.2]⟩)
    else
      h₂ (p.1, ⟨1 - 2 * p.2.1, by linarith, by linarith [p.2.2.1]⟩)
  have hH_sub_V : ∀ p : I × I, H p ∈ V := fun p ↦ by
    dsimp [H]; split_ifs with hv
    · exact (hh₁_r (mem_range_self _)).2
    · exact (hh₂_r (mem_range_self _)).2
  have hH_sub_car : ∀ p : I × I, H p ∈ P.carrier := fun p ↦ by
    dsimp [H]; split_ifs with hv
    · exact P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C₁, hC₁, (hh₁_r (mem_range_self _)).1⟩
    · exact P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C₂, hC₂, (hh₂_r (mem_range_self _)).1⟩
  have hH_cont : Continuous H := by
    let A : Set (I × I) := {p | (1 / 2 : ℝ) ≤ p.2.1}
    let B : Set (I × I) := {p | p.2.1 ≤ (1 / 2 : ℝ)}
    have hA_cl : IsClosed A :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hB_cl : IsClosed B :=
      isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hcov : A ∪ B = univ := by ext p; simp [A, B, le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA_cl hB_cl
    · have hcontA : ContinuousOn (fun p : I × I ↦
          h₁ (p.1, ⟨max 0 (2 * p.2.1 - 1), le_max_left _ _,
            max_le zero_le_one (by linarith [p.2.2.2])⟩)) A :=
        (hh₁_cont.comp (continuous_fst.prodMk (Continuous.subtype_mk
          (continuous_const.max ((continuous_const.mul
            (continuous_subtype_val.comp continuous_snd)).sub continuous_const)) _))).continuousOn
      refine hcontA.congr fun p hp ↦ ?_
      have hp' : (1 / 2 : ℝ) ≤ p.2.1 := hp
      simp only [H, hp', ↓reduceDIte]
      exact congrArg h₁ (Prod.ext rfl (Subtype.ext (max_eq_right (by linarith)).symm))
    · have hcontB : ContinuousOn (fun p : I × I ↦
          h₂ (p.1, ⟨max 0 (1 - 2 * p.2.1), le_max_left _ _,
            max_le zero_le_one (by linarith [p.2.2.1])⟩)) B :=
        (hh₂_cont.comp (continuous_fst.prodMk (Continuous.subtype_mk
          (continuous_const.max (continuous_const.sub (continuous_const.mul
            (continuous_subtype_val.comp continuous_snd)))) _))).continuousOn
      refine hcontB.congr fun p hp ↦ ?_
      have hp' : p.2.1 ≤ (1 / 2 : ℝ) := hp
      rcases eq_or_lt_of_le hp' with heq | hlt
      · have hge : (1 / 2 : ℝ) ≤ p.2.1 := heq.ge
        simp only [H, hge, ↓reduceDIte]
        have h0' : (⟨max 0 (1 - 2 * p.2.1), le_max_left _ _,
            max_le zero_le_one (by linarith [p.2.2.1])⟩ : I) = 0 := by
          apply Subtype.ext; change max 0 (1 - 2 * p.2.1) = 0; rw [heq]; norm_num
        have hEq1 : h₁ (p.1, ⟨2 * p.2.1 - 1, by linarith, by linarith [p.2.2.2]⟩) =
            h₁ (p.1, 0) :=
          congrArg h₁ (Prod.ext rfl (Subtype.ext (by change 2 * p.2.1 - 1 = 0; linarith)))
        have hEq2 : h₂ (p.1, ⟨max 0 (1 - 2 * p.2.1), le_max_left _ _,
            max_le zero_le_one (by linarith [p.2.2.1])⟩) = h₂ (p.1, 0) :=
          congrArg h₂ (Prod.ext rfl h0')
        rw [hEq1, hEq2, hh₁_bdy, hh₂_bdy]
      · have hnot : ¬ (1 / 2 : ℝ) ≤ p.2.1 := not_le.mpr hlt
        simp only [H, hnot, ↓reduceDIte]
        exact congrArg h₂ (Prod.ext rfl (Subtype.ext (max_eq_right (by linarith)).symm))
  obtain ⟨-, -, -, -, -, -, hdisj₁⟩ := P.cell_disk C₁ hC₁
  obtain ⟨-, -, -, -, -, -, hdisj₂⟩ := P.cell_disk C₂ hC₂
  have hH_inj : Injective H := fun p₁ p₂ hEq ↦ by
    dsimp [H] at hEq
    by_cases h1 : (1 / 2 : ℝ) ≤ p₁.2.1 <;> by_cases h2 : (1 / 2 : ℝ) ≤ p₂.2.1
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hpair := Prod.mk.inj (hh₁_inj hEq)
      have hv : 2 * p₁.2.1 - 1 = 2 * p₂.2.1 - 1 := congrArg Subtype.val hpair.2
      exact Prod.ext hpair.1 (Subtype.ext (by linarith))
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hlt2 : (0 : ℝ) < 1 - 2 * p₂.2.1 := by linarith
      have hint2 : h₂ (p₂.1, ⟨1 - 2 * p₂.2.1, by linarith, by linarith [p₂.2.2.1]⟩) ∈
          interior C₂ := hh₂_int _ hlt2
      have hmem1 : h₂ (p₂.1, ⟨1 - 2 * p₂.2.1, by linarith, by linarith [p₂.2.2.1]⟩) ∈ C₁ :=
        hEq ▸ (hh₁_r (mem_range_self _)).1
      exact (disjoint_left.mp hdisj₂ hint2
        (P.cell_disj C₁ hC₁ C₂ hC₂ hne ⟨hmem1, interior_subset hint2⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hlt1 : (0 : ℝ) < 1 - 2 * p₁.2.1 := by linarith
      have hint1 : h₂ (p₁.1, ⟨1 - 2 * p₁.2.1, by linarith, by linarith [p₁.2.2.1]⟩) ∈
          interior C₂ := hh₂_int _ hlt1
      have hmem2 : h₂ (p₁.1, ⟨1 - 2 * p₁.2.1, by linarith, by linarith [p₁.2.2.1]⟩) ∈ C₁ :=
        hEq.symm ▸ (hh₁_r (mem_range_self _)).1
      exact (disjoint_left.mp hdisj₂ hint1
        (P.cell_disj C₁ hC₁ C₂ hC₂ hne ⟨hmem2, interior_subset hint1⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hpair := Prod.mk.inj (hh₂_inj hEq)
      have hv : 1 - 2 * p₁.2.1 = 1 - 2 * p₂.2.1 := congrArg Subtype.val hpair.2
      exact Prod.ext hpair.1 (Subtype.ext (by linarith))
  -- Pull back to `closedBall 0 1` and push to `ℂ` via `φ`, then apply 2D invariance of domain.
  let F : closedBall (0 : ℂ) 1 → ℂ := fun z ↦
    (φ ⟨H (TauCeti.unitSquareHomeomorphClosedBall.symm z), hH_sub_V _⟩ : ℂ)
  have hF_cont : Continuous F :=
    continuous_subtype_val.comp (φ.continuous.comp
      ((hH_cont.comp TauCeti.unitSquareHomeomorphClosedBall.symm.continuous).subtype_mk _))
  have hF_inj : Injective F := fun z₁ z₂ h ↦
    TauCeti.unitSquareHomeomorphClosedBall.symm.injective
      (hH_inj (congrArg Subtype.val (φ.injective (Subtype.ext h))))
  obtain ⟨-, -, -, hopen_FB⟩ :=
    image_closedBall_eq_filledHull_of_continuous_injective hF_cont hF_inj
  let U_S : Set S := (Subtype.val : V → S) ''
    (φ ⁻¹' {w : ball (0 : ℂ) 3 |
      (w : ℂ) ∈ F '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1}})
  have hUS_open : IsOpen U_S := hV_open.isOpenMap_subtype_val _
    ((hopen_FB.preimage continuous_subtype_val).preimage φ.continuous)
  have hUS_sub : U_S ⊆ P.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, -, hzEq⟩ := hy
    have hyEq : y = ⟨H (TauCeti.unitSquareHomeomorphClosedBall.symm z), hH_sub_V _⟩ :=
      φ.injective (Subtype.ext hzEq.symm)
    rw [hyEq]; exact hH_sub_car _
  have hmid_in : γ t₀ ∈ U_S := by
    let p₀ : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
    let z₀ : closedBall (0 : ℂ) 1 := TauCeti.unitSquareHomeomorphClosedBall p₀
    have hz₀_ball : (z₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [TauCeti.unitSquareHomeomorphClosedBall_mem_ball_iff]
      exact ⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩,
        ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩⟩
    have hHp₀ : H p₀ = γ t₀ := by
      simp only [H, p₀, le_refl, ↓reduceDIte]
      have h0 : (⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩ : I) = 0 := by
        apply Subtype.ext; norm_num
      change h₁ (⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩) = γ t₀
      rw [h0, hh₁_bdy]; congr 1; apply Subtype.ext; change t₀.1 - η + 2 * η * (1 / 2) = t₀.1; ring
    refine ⟨⟨γ t₀, hxV_in⟩, ?_, rfl⟩
    refine ⟨z₀, hz₀_ball, ?_⟩
    change (φ ⟨H (TauCeti.unitSquareHomeomorphClosedBall.symm z₀), hH_sub_V _⟩ : ℂ) =
      (φ ⟨γ t₀, hxV_in⟩ : ℂ)
    congr 2; apply Subtype.ext
    simpa only [z₀, TauCeti.unitSquareHomeomorphClosedBall.symm_apply_apply] using hHp₀
  exact mem_interior.mpr ⟨U_S, hUS_sub, hUS_open, hmid_in⟩

end Homeomorph.MappingClassGroup
