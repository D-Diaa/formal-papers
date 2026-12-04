module

public import PaperLib.Geometry.Packing.PackingAngleGeometry

/-!
# Boundary Winding and Orientation of Developing Circle Packings

This module proves that every developing circle packing `(c, r)` of a finite combinatorial
triangulation with boundary `(M, d_out)` satisfying `s v = 0` on the outer face and
`vertexAngleSum M s v = 2 * π` at all interior vertices respects the planar-map orientation
(`RespectsPlanarMapOrientation M d_out c`), has nonzero outer centers, and has pairwise distinct
outward boundary tangency directions `unitDir (c d.fst)` winding once counterclockwise around `∂𝔻`.
-/

public section

namespace PaperLib.CirclePacking

open Equiv PlanarPacking

section BoundaryWinding

private noncomputable def rotCycleAtEquiv {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : SimpleGraph.PlanarMap G) (d₀ : G.Dart) :
    Fin (Function.minimalPeriod M.rot d₀) ≃ {d : G.Dart // d.fst = d₀.fst} := by
  let _ : Finite G.Dart := SimpleGraph.PlanarMap.finite_dart M
  refine (permCycleEquiv M.rot d₀).trans
    { toFun := fun d ↦ ⟨d.1, by
        obtain ⟨m, hm⟩ := d.2
        have hinv : ∀ e : G.Dart, (M.rot⁻¹ e).fst = e.fst := fun e ↦ by
          have h1 : M.rot (M.rot⁻¹ e) = e := by
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          have := M.rot_fst (M.rot⁻¹ e)
          rw [h1] at this; exact this.symm
        have h : ∀ k : ℤ, ((M.rot ^ k) d₀).fst = d₀.fst := fun k ↦
          Int.induction_on k rfl
            (fun n ih ↦ by rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, M.rot_fst, ih])
            (fun n ih ↦ by
              rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
        rw [← hm]; exact h m⟩
      invFun := fun d ↦ ⟨d.1, M.sameCycle_of_fst_eq d₀ d.1 d.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma minimalPeriod_rot_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : SimpleGraph.PlanarMap G) (d₀ : G.Dart) :
    Function.minimalPeriod M.rot d₀ = G.degree d₀.fst := by
  classical
  let _ : Finite G.Dart := SimpleGraph.PlanarMap.finite_dart M
  let _ := Fintype.ofFinite G.Dart
  have hcard : Fintype.card {d : G.Dart // d.fst = d₀.fst} = G.degree d₀.fst := by
    rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun (d : {d : G.Dart // d.fst = d₀.fst}) ↦
          ⟨d.1.snd, (G.mem_neighborFinset d₀.fst d.1.snd).mpr (by
            have := d.1.adj; rwa [d.2] at this)⟩
        invFun := fun (u : G.neighborFinset d₀.fst) ↦
          ⟨⟨(d₀.fst, u.1), (G.mem_neighborFinset d₀.fst u.1).mp u.2⟩, rfl⟩
        left_inv := fun d ↦ Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.2.symm rfl))
        right_inv := fun _ ↦ rfl }
  have h := Fintype.card_congr (rotCycleAtEquiv M d₀)
  rw [Fintype.card_fin, hcard] at h
  exact h

/-- At every interior vertex `v` of a developing packing satisfying `vertexAngleSum M s v = 2π`,
the neighbor rays are strictly cyclically ordered by `M.rot` and their consecutive CCW angles
sum to `2π`. -/
lemma interior_rot_order_and_sum_two_pi {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.Dart]
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi)
    {v : V} (hv_int : ¬ SimpleGraph.onOuter M d_out v) :
    (∀ ⦃d d' : G.Dart⦄, d.fst = v → d'.fst = v → d' ≠ d → d' ≠ M.rot d →
      ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v) <
        ccwAngle (c d.snd - c v) (c d'.snd - c v)) ∧
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
      ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v) = 2 * Real.pi := by
  classical
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hhv_lt1 : ‖c v‖ + r v < 1 := by
    by_contra hge
    push Not at hge
    have hs0 : s v = 0 := by
      rw [← hdev.param_eq v]
      exact (diskParam_eq_zero_iff (hdev.r_pos v) (hdev.norm_add_r_le_one v)).mpr
        (le_antisymm (hdev.norm_add_r_le_one v) hge)
    have hsum0 : vertexAngleSum M s v = 0 := by
      rw [vertexAngleSum_def, tsum_fintype]
      exact Finset.sum_eq_zero fun d _ ↦ by rw [hs0]; exact hypAngle_zero_left _ _
    linarith [hs_sum v hv_int, Real.pi_pos]
  let w : ℂ := -recenterParam (c v) (r v)
  have hw : ‖w‖ < 1 := by
    rw [norm_neg]; exact norm_recenterParam_lt_one (hdev.r_pos v) hhv_lt1
  let c' : V → ℂ := fun u ↦ diskMobiusCenter 0 w (c u) (r u)
  let r' : V → ℝ := fun u ↦ diskMobiusRadius w (c u) (r u)
  have hc'v : c' v = 0 := diskMobiusCenter_neg_recenterParam (hdev.r_pos v) hhv_lt1
  have hdev' : IsDevelopingPacking M d_out s c' r' := hdev.diskMobius hT 0 hw
  have hdeg2 : 2 ≤ G.degree v := hT.isVertexConnected_two.two_le_degree_of_two v
  obtain ⟨u₀, hu₀⟩ : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  let d₀ : G.Dart := ⟨(v, u₀), (G.mem_neighborFinset v u₀).mp hu₀⟩
  let eqv : Fin (Function.minimalPeriod M.rot d₀) ≃ {d : G.Dart // d.fst = v} :=
    rotCycleAtEquiv M d₀
  have hL_ge2 : 2 ≤ Function.minimalPeriod M.rot d₀ := by
    rw [minimalPeriod_rot_eq_degree M d₀]; exact hdeg2
  have hL_pos : 0 < Function.minimalPeriod M.rot d₀ := by omega
  let ecyc : Fin (Function.minimalPeriod M.rot d₀) → G.Dart := fun i ↦ (eqv i).1
  have hfst_i : ∀ i, (ecyc i).fst = v := fun i ↦ (eqv i).2
  have hecyc_next : ∀ i : Fin (Function.minimalPeriod M.rot d₀),
      M.rot (ecyc i) = ecyc ⟨(i.1 + 1) % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hL_pos⟩ :=
    permCycleEquiv_next M.rot d₀
  have hecyc_inj : Function.Injective ecyc := fun i j hij ↦ eqv.injective (Subtype.ext hij)
  have hnot_outer : ∀ i, ¬ M.SameFace (ecyc i).symm d_out := by
    intro i hsf
    have hstep : M.SameFace (ecyc i).symm (M.facePerm (ecyc i).symm) := ⟨1, by rw [zpow_one]⟩
    exact hv_int ⟨M.facePerm (ecyc i).symm, hsf.symm.trans hstep,
      by rw [M.facePerm_fst]; exact hfst_i i⟩
  have hne0_c' : ∀ i, c' (ecyc i).snd ≠ 0 := fun i ↦ by
    have hadj : G.Adj v (ecyc i).snd := by have := (ecyc i).adj; rwa [hfst_i i] at this
    have hd := hdev'.tangent hadj
    rw [hc'v, dist_zero_left] at hd
    exact norm_ne_zero_iff.mp (by linarith [hdev'.r_pos v, hdev'.r_pos (ecyc i).snd])
  have hr'v_lt1 : r' v < 1 := by
    have hadj : G.Adj v (ecyc ⟨0, hL_pos⟩).snd := by
      have := (ecyc ⟨0, hL_pos⟩).adj; rwa [hfst_i ⟨0, hL_pos⟩] at this
    have hd := hdev'.tangent hadj
    rw [hc'v, dist_zero_left] at hd
    linarith [hdev'.norm_add_r_le_one (ecyc ⟨0, hL_pos⟩).snd, hdev'.r_pos (ecyc ⟨0, hL_pos⟩).snd]
  have hang_eq : ∀ i : Fin (Function.minimalPeriod M.rot d₀),
      ccwAngle (c' (ecyc i).snd)
        (c' (ecyc ⟨(i.1 + 1) % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hL_pos⟩).snd) =
      hypAngle (s v) (s (ecyc i).snd) (s (M.rot (ecyc i)).snd) := by
    intro i
    rw [← hecyc_next i]
    have hadj1 : G.Adj v (ecyc i).snd := by have := (ecyc i).adj; rwa [hfst_i i] at this
    have hadj2 : G.Adj v (M.rot (ecyc i)).snd := by
      have := (M.rot (ecyc i)).adj; rw [M.rot_fst, hfst_i i] at this; exact this
    have hadj12 : G.Adj (ecyc i).snd (M.rot (ecyc i)).snd :=
      (inner_adj_rot_snd hT (hnot_outer i)).1
    have hpos_i' : IsPosOrientedTriple 0 (c' (ecyc i).snd) (c' (M.rot (ecyc i)).snd) := by
      rw [← hc'v]; have := hdev'.pos_inner (ecyc i) (hnot_outer i); rwa [hfst_i i] at this
    have hang := ccwAngle_eq_hypAngle_of_origin (hdev'.r_pos v) hr'v_lt1
      (hdev'.r_pos (ecyc i).snd) (hdev'.r_pos (M.rot (ecyc i)).snd)
      (hdev'.norm_add_r_le_one (ecyc i).snd) (hdev'.norm_add_r_le_one (M.rot (ecyc i)).snd)
      (by have := hdev'.tangent hadj1; rwa [hc'v, dist_zero_left] at this)
      (by have := hdev'.tangent hadj2; rwa [hc'v, dist_zero_left] at this)
      (hdev'.tangent hadj12) hpos_i'
    rw [hang, ← hc'v, hdev'.param_eq v, hdev'.param_eq (ecyc i).snd,
      hdev'.param_eq (M.rot (ecyc i)).snd]
  have hpos_c' : ∀ i : Fin (Function.minimalPeriod M.rot d₀),
      0 < ccwAngle (c' (ecyc i).snd)
        (c' (ecyc ⟨(i.1 + 1) % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hL_pos⟩).snd) := by
    intro i
    rw [← hecyc_next i]
    have hpos_i' : IsPosOrientedTriple 0 (c' (ecyc i).snd) (c' (M.rot (ecyc i)).snd) := by
      rw [← hc'v]; have := hdev'.pos_inner (ecyc i) (hnot_outer i); rwa [hfst_i i] at this
    rw [isPosOrientedTriple_def, sub_zero, sub_zero] at hpos_i'
    exact ((im_conj_mul_pos_iff_ccwAngle_lt_pi (hne0_c' i)
      (by rw [hecyc_next i]; exact hne0_c' _)).mp hpos_i').1
  have hsum_c' :
      ∑ i : Fin (Function.minimalPeriod M.rot d₀),
        ccwAngle (c' (ecyc i).snd)
          (c' (ecyc ⟨(i.1 + 1) % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hL_pos⟩).snd) =
      2 * Real.pi := by
    have hvas := hs_sum v hv_int
    rw [vertexAngleSum_def, ← Equiv.tsum_eq eqv, tsum_fintype] at hvas
    rw [← hvas]
    exact Finset.sum_congr rfl fun i _ ↦ hang_eq i
  have ⟨hu_inj', hrot_c'⟩ := sum_ccwAngle_cycle_converse hL_ge2 (fun i ↦ c' (ecyc i).snd)
    hne0_c' hpos_c' hsum_c'
  have hne0_c : ∀ d : G.Dart, d.fst = v → c d.snd - c v ≠ 0 := fun d hd ↦ by
    have hadj : G.Adj v d.snd := by have := d.adj; rwa [hd] at this
    have ht := hdev.tangent hadj
    rw [dist_comm, dist_eq_norm] at ht
    exact norm_ne_zero_iff.mp (by linarith [hdev.r_pos v, hdev.r_pos d.snd])
  have hq_sph : ∀ d : G.Dart, d.fst = v →
      c v + (r v : ℂ) * unitDir (c d.snd - c v) ∈ Metric.sphere (c v) (r v) := fun d _ ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hdev.r_pos v).le, norm_unitDir (c d.snd - c v), mul_one]
  have hq_img : ∀ d : G.Dart, d.fst = v →
      diskMobius 0 w (c v + (r v : ℂ) * unitDir (c d.snd - c v)) =
        (r' v : ℂ) * unitDir (c' d.snd) := fun d hd ↦ by
    have hadj : G.Adj v d.snd := by have := d.adj; rwa [hd] at this
    have h := diskMobius_tangentPoint 0 hw (hdev.r_pos v) (hdev.r_pos d.snd)
      (hdev.norm_add_r_le_one v) (hdev.norm_add_r_le_one d.snd) (hdev.tangent hadj)
    change diskMobius 0 w (c v + (r v : ℂ) * unitDir (c d.snd - c v)) =
      c' v + (r' v : ℂ) * unitDir (c' d.snd - c' v) at h
    rwa [hc'v, zero_add, sub_zero] at h
  have hq_inj : Function.Injective (fun i : Fin (Function.minimalPeriod M.rot d₀) ↦
      c v + (r v : ℂ) * unitDir (c (ecyc i).snd - c v)) := fun i j hij ↦ by
    have himg := congrArg (diskMobius 0 w) hij
    rw [hq_img (ecyc i) (hfst_i i), hq_img (ecyc j) (hfst_i j)] at himg
    exact hu_inj' (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hdev'.r_pos v).ne') himg)
  have hrot_c : ∀ ⦃d d' : G.Dart⦄, d.fst = v → d'.fst = v → d' ≠ d → d' ≠ M.rot d →
      ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v) <
        ccwAngle (c d.snd - c v) (c d'.snd - c v) := by
    intro d d' hd hd' hne1 hne2
    set i := eqv.symm ⟨d, hd⟩
    set j := eqv.symm ⟨d', hd'⟩
    have hi_eq : ecyc i = d := congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hd⟩)
    have hj_eq : ecyc j = d' := congrArg Subtype.val (eqv.apply_symm_apply ⟨d', hd'⟩)
    set i1 : Fin (Function.minimalPeriod M.rot d₀) :=
      ⟨(i.1 + 1) % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hL_pos⟩
    have hi1_eq : ecyc i1 = M.rot d := by rw [← hi_eq, hecyc_next i]
    have hij : j ≠ i := fun h ↦ hne1 (by rw [← hj_eq, ← hi_eq, h])
    have hi1j : j ≠ i1 := fun h ↦ hne2 (by rw [← hj_eq, ← hi1_eq, h])
    have hi_i1 : i ≠ i1 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [i1] at hv
      by_cases hlt : i.1 + 1 < Function.minimalPeriod M.rot d₀
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : i.1 + 1 = Function.minimalPeriod M.rot d₀ := by have := i.2; omega
        rw [heq, Nat.mod_self] at hv; omega
    have hlt' : ccwAngle (c' (ecyc i).snd) (c' (ecyc i1).snd) <
        ccwAngle (c' (ecyc i).snd) (c' (ecyc j).snd) := hrot_c' i j hij hi1j
    set q₀ := c v + (r v : ℂ) * unitDir (c (ecyc i).snd - c v)
    set q₁ := c v + (r v : ℂ) * unitDir (c (ecyc i1).snd - c v)
    set q₂ := c v + (r v : ℂ) * unitDir (c (ecyc j).snd - c v)
    have hq01 : q₀ ≠ q₁ := fun h ↦ hi_i1 (hq_inj h)
    have hq02 : q₀ ≠ q₂ := fun h ↦ hij (hq_inj h).symm
    have hq12 : q₁ ≠ q₂ := fun h ↦ hi1j (hq_inj h).symm
    have hq_sph' : ∀ k : Fin (Function.minimalPeriod M.rot d₀),
        diskMobius 0 w (c v + (r v : ℂ) * unitDir (c (ecyc k).snd - c v)) ∈
          Metric.sphere (0 : ℂ) (r' v) := fun k ↦ by
      rw [hq_img (ecyc k) (hfst_i k), Metric.mem_sphere, dist_zero_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hdev'.r_pos v).le,
        norm_unitDir (c' (ecyc k).snd), mul_one]
    have hpos_q' : IsPosOrientedTriple (diskMobius 0 w q₀) (diskMobius 0 w q₁)
        (diskMobius 0 w q₂) := by
      rw [isPosOrientedTriple_iff_ccwAngle_of_sphere (hdev'.r_pos v) (hq_sph' i) (hq_sph' i1)
        (hq_sph' j) (by
          rw [hq_img _ (hfst_i i), hq_img _ (hfst_i i1)]
          exact fun h ↦ hi_i1 (hu_inj' (mul_left_cancel₀
            (Complex.ofReal_ne_zero.mpr (hdev'.r_pos v).ne') h)))
        (by
          rw [hq_img _ (hfst_i i), hq_img _ (hfst_i j)]
          exact fun h ↦ hij (hu_inj' (mul_left_cancel₀
            (Complex.ofReal_ne_zero.mpr (hdev'.r_pos v).ne') h)).symm)]
      rw [hq_img _ (hfst_i i), hq_img _ (hfst_i i1), hq_img _ (hfst_i j),
        sub_zero, sub_zero, sub_zero,
        ccwAngle_pos_smul (hdev'.r_pos v) (hdev'.r_pos v),
        ccwAngle_pos_smul (hdev'.r_pos v) (hdev'.r_pos v),
        ccwAngle_unitDir_left (hne0_c' i), ccwAngle_unitDir_right (hne0_c' i1),
        ccwAngle_unitDir_left (hne0_c' i), ccwAngle_unitDir_right (hne0_c' j)]
      exact hlt'
    have hpos_q : IsPosOrientedTriple q₀ q₁ q₂ :=
      (diskMobius_preserves_isPosOrientedTriple_sphere 0 hw (hdev.r_pos v)
        (hdev.norm_add_r_le_one v) (hq_sph _ (hfst_i i)) (hq_sph _ (hfst_i i1))
        (hq_sph _ (hfst_i j)) hq01 hq02 hq12).mp hpos_q'
    have hlt_q := (isPosOrientedTriple_iff_ccwAngle_of_sphere (hdev.r_pos v)
      (hq_sph _ (hfst_i i)) (hq_sph _ (hfst_i i1)) (hq_sph _ (hfst_i j))
      hq01 hq02).mp hpos_q
    rw [show q₀ - c v = (r v : ℂ) * unitDir (c (ecyc i).snd - c v) by dsimp only [q₀]; ring,
      show q₁ - c v = (r v : ℂ) * unitDir (c (ecyc i1).snd - c v) by dsimp only [q₁]; ring,
      show q₂ - c v = (r v : ℂ) * unitDir (c (ecyc j).snd - c v) by dsimp only [q₂]; ring,
      ccwAngle_pos_smul (hdev.r_pos v) (hdev.r_pos v),
      ccwAngle_pos_smul (hdev.r_pos v) (hdev.r_pos v),
      ccwAngle_unitDir_left (hne0_c _ (hfst_i i)),
      ccwAngle_unitDir_right (hne0_c _ (hfst_i i1)),
      ccwAngle_unitDir_left (hne0_c _ (hfst_i i)),
      ccwAngle_unitDir_right (hne0_c _ (hfst_i j)),
      hi_eq, hi1_eq, hj_eq] at hlt_q
    exact hlt_q
  refine ⟨hrot_c, ?_⟩
  have hu_inj_c : Function.Injective (fun i : Fin (Function.minimalPeriod M.rot d₀) ↦
      unitDir (c (ecyc i).snd - c v)) := fun i j hij ↦
    hq_inj (congrArg (fun z ↦ c v + (r v : ℂ) * z) hij)
  have hsum_c := (sum_ccwAngle_cycle_eq_two_pi hL_ge2 (fun i ↦ c (ecyc i).snd - c v)
    (fun i ↦ hne0_c _ (hfst_i i)) hu_inj_c (fun i j h1 h2 ↦ by
      have h := hrot_c (hfst_i i) (hfst_i j) (fun heq ↦ h1 (hecyc_inj heq))
        (by rw [hecyc_next i]; exact fun heq ↦ h2 (hecyc_inj heq))
      rwa [hecyc_next i] at h)).2
  rw [← hsum_c]
  refine Finset.sum_bij (fun (d : G.Dart) (hd : d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v))
      ↦ eqv.symm ⟨d, (Finset.mem_filter.mp hd).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := eqv.symm.injective heq
    exact congrArg Subtype.val h1
  · intro i _
    refine ⟨ecyc i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst_i i⟩, ?_⟩
    exact eqv.symm_apply_apply i
  · intro d hd
    have hfst : d.fst = v := (Finset.mem_filter.mp hd).2
    set i := eqv.symm ⟨d, hfst⟩
    have hi_eq : ecyc i = d := congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hfst⟩)
    rw [← hecyc_next i, hi_eq]

/-- At every outer vertex `v` (with unique outer dart `d_v`, `M.SameFace d_out d_v`, `d_v.fst = v`)
of a developing packing, the neighbor rays are strictly cyclically ordered by `M.rot` and the sum
of interior wedge angles at `v` satisfies
`α_v + ccwAngle (c (M.facePerm⁻¹ d_v).fst - c v) (unitDir (c v)) +
 ccwAngle (unitDir (c v)) (c (M.facePerm d_v).fst - c v) = 2 * π`. -/
lemma outer_rot_order_and_angle_sum {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.Dart]
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    [DecidablePred fun d : G.Dart ↦ M.SameFace d.symm d_out]
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    {d_v : G.Dart} (hdv : M.SameFace d_out d_v) :
    (∀ ⦃d d' : G.Dart⦄, d.fst = d_v.fst → d'.fst = d_v.fst → d' ≠ d → d' ≠ M.rot d →
      ccwAngle (c d.snd - c d_v.fst) (c (M.rot d).snd - c d_v.fst) <
        ccwAngle (c d.snd - c d_v.fst) (c d'.snd - c d_v.fst)) ∧
    (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = d_v.fst ∧ ¬ M.SameFace d.symm d_out),
      ccwAngle (c d.snd - c d_v.fst) (c (M.rot d).snd - c d_v.fst)) +
      ccwAngle (c (M.facePerm⁻¹ d_v).fst - c d_v.fst) (unitDir (c d_v.fst)) +
      ccwAngle (unitDir (c d_v.fst)) (c (M.facePerm d_v).fst - c d_v.fst) = 2 * Real.pi := by
  classical
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  set v := d_v.fst
  set L : ℕ := Function.minimalPeriod M.rot d_v
  have hb_v : ‖c v‖ + r v = 1 :=
    (diskParam_eq_zero_iff (hdev.r_pos v) (hdev.norm_add_r_le_one v)).mp
      (by rw [hdev.param_eq v]; exact hs_outer v ⟨d_v, hdv, rfl⟩)
  let eqv : Fin L ≃ {d : G.Dart // d.fst = v} := rotCycleAtEquiv M d_v
  have hL_ge2 : 2 ≤ L := by
    rw [show L = Function.minimalPeriod M.rot d_v from rfl, minimalPeriod_rot_eq_degree M d_v]
    exact hT.isVertexConnected_two.two_le_degree_of_two v
  have hL_pos : 0 < L := by omega
  let ecyc : Fin L → G.Dart := fun i ↦ (eqv i).1
  have hfst_i : ∀ i, (ecyc i).fst = v := fun i ↦ (eqv i).2
  have hecyc_next : ∀ i : Fin L,
      M.rot (ecyc i) = ecyc ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ :=
    permCycleEquiv_next M.rot d_v
  have hecyc_inj : Function.Injective ecyc := fun i j hij ↦ eqv.injective (Subtype.ext hij)
  have hlast_eq : ecyc ⟨L - 1, by omega⟩ = (M.facePerm⁻¹ d_v).symm := by
    apply M.rot.injective
    have h1 : M.rot (ecyc ⟨L - 1, by omega⟩) = d_v := by
      rw [hecyc_next ⟨L - 1, by omega⟩]
      have hmod : (L - 1 + 1) % L = 0 := by
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have h0 : (⟨((⟨L - 1, by omega⟩ : Fin L).1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
          ⟨0, hL_pos⟩ := Fin.ext hmod
      rw [h0]; exact permCycleEquiv_apply M.rot d_v ⟨0, hL_pos⟩
    have h2 : M.rot (M.facePerm⁻¹ d_v).symm = d_v := by
      have : M.facePerm (M.facePerm⁻¹ d_v) = d_v := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rwa [M.facePerm_apply] at this
    exact h1.trans h2.symm
  have hinner_iff : ∀ i : Fin L, ¬ M.SameFace (ecyc i).symm d_out ↔ i.1 < L - 1 := by
    intro i
    constructor
    · intro hnot
      by_contra hge
      have hi_eq : i = ⟨L - 1, by omega⟩ := Fin.ext (by have := i.2; change i.1 = L - 1; omega)
      rw [hi_eq, hlast_eq, SimpleGraph.Dart.symm_symm] at hnot
      exact hnot ((hdv.trans ⟨-1, by rw [zpow_neg_one]⟩).symm)
    · intro hlt hsf
      have hfp_sf : M.SameFace d_out (M.rot (ecyc i)) := by
        have hstep : M.SameFace (ecyc i).symm (M.facePerm (ecyc i).symm) := ⟨1, by rw [zpow_one]⟩
        have hfp : M.facePerm (ecyc i).symm = M.rot (ecyc i) := by
          rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm]
        rw [← hfp]
        exact hsf.symm.trans hstep
      have hrot_eq_dv : M.rot (ecyc i) = d_v :=
        (M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two (hdv.symm.trans hfp_sf)
          (by rw [M.rot_fst, hfst_i i])).symm
      rw [hecyc_next i] at hrot_eq_dv
      have hd0 : ecyc ⟨0, hL_pos⟩ = d_v := permCycleEquiv_apply M.rot d_v ⟨0, hL_pos⟩
      have hidx := congrArg Fin.val (hecyc_inj (hrot_eq_dv.trans hd0.symm))
      dsimp only at hidx
      rw [Nat.mod_eq_of_lt (by omega)] at hidx
      omega
  have hu_v_ne : unitDir (c v) ≠ 0 := unitDir_ne_zero (c v)
  have hne0_c : ∀ i, c (ecyc i).snd - c v ≠ 0 := fun i ↦ by
    have hadj : G.Adj v (ecyc i).snd := by have := (ecyc i).adj; rwa [hfst_i i] at this
    have ht := hdev.tangent hadj
    rw [dist_comm, dist_eq_norm] at ht
    exact norm_ne_zero_iff.mp (by linarith [hdev.r_pos v, hdev.r_pos (ecyc i).snd])
  let φ : Fin L → ℝ := fun i ↦ ccwAngle (unitDir (c v)) (c (ecyc i).snd - c v)
  have hφ_step : ∀ (i : ℕ) (hi : i < L - 1),
      0 < φ ⟨i, by omega⟩ ∧ φ ⟨i, by omega⟩ < φ ⟨i + 1, by omega⟩ := by
    intro i hi
    have hinner_i : ¬ M.SameFace (ecyc ⟨i, by omega⟩).symm d_out :=
      (hinner_iff ⟨i, by omega⟩).mpr hi
    have hnext_eq : M.rot (ecyc ⟨i, by omega⟩) = ecyc ⟨i + 1, by omega⟩ := by
      rw [hecyc_next ⟨i, by omega⟩]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only; omega))
    have hadj1 : G.Adj v (ecyc ⟨i, by omega⟩).snd := by
      have := (ecyc ⟨i, by omega⟩).adj; rwa [hfst_i ⟨i, by omega⟩] at this
    have hadj2 : G.Adj v (ecyc ⟨i + 1, by omega⟩).snd := by
      have := (ecyc ⟨i + 1, by omega⟩).adj; rwa [hfst_i ⟨i + 1, by omega⟩] at this
    have hadj12 : G.Adj (ecyc ⟨i, by omega⟩).snd (ecyc ⟨i + 1, by omega⟩).snd := by
      rw [← hnext_eq]; exact (inner_adj_rot_snd hT hinner_i).1
    have hpos_i : IsPosOrientedTriple (c v) (c (ecyc ⟨i, by omega⟩).snd)
        (c (ecyc ⟨i + 1, by omega⟩).snd) := by
      rw [← hnext_eq]
      have := hdev.pos_inner (ecyc ⟨i, by omega⟩) hinner_i
      rwa [hfst_i ⟨i, by omega⟩] at this
    exact ccwAngle_outer_inner_dart_lt (hdev.r_pos v) (hdev.r_pos _) (hdev.r_pos _) hb_v
      (hdev.norm_add_r_le_one _) (hdev.norm_add_r_le_one _)
      (hdev.tangent hadj1) (hdev.tangent hadj2) (hdev.tangent hadj12) hpos_i
  have hφ_mono : ∀ i j : Fin L, i.1 < j.1 → φ i < φ j := by
    intro i j hij
    rcases j with ⟨jv, hjv⟩
    dsimp only at hij
    induction jv with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with heq | hlt
      · have : i = ⟨n, by omega⟩ := Fin.ext heq
        rw [this]; exact (hφ_step n (by omega)).2
      · exact (ih (by omega) hlt).trans (hφ_step n (by omega)).2
  have hφ_pos : ∀ i, 0 < φ i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.1 with h0 | hp
    · have : i = ⟨0, hL_pos⟩ := Fin.ext h0
      rw [this]; exact (hφ_step 0 (by omega)).1
    · exact (hφ_step 0 (by omega)).1.trans (hφ_mono ⟨0, hL_pos⟩ i hp)
  have hstep_eq : ∀ (i : ℕ) (hi : i < L - 1),
      ccwAngle (c (ecyc ⟨i, by omega⟩).snd - c v) (c (ecyc ⟨i + 1, by omega⟩).snd - c v) =
        φ ⟨i + 1, by omega⟩ - φ ⟨i, by omega⟩ := fun i hi ↦
    ccwAngle_sub_eq hu_v_ne (hne0_c ⟨i, by omega⟩) (hne0_c ⟨i + 1, by omega⟩) (hφ_step i hi).2
  have hlast_step :
      ccwAngle (c (ecyc ⟨L - 1, by omega⟩).snd - c v) (c (ecyc ⟨0, hL_pos⟩).snd - c v) =
      2 * Real.pi - (φ ⟨L - 1, by omega⟩ - φ ⟨0, hL_pos⟩) :=
    ccwAngle_eq_two_pi_sub_sub hu_v_ne (hne0_c ⟨0, hL_pos⟩) (hne0_c ⟨L - 1, by omega⟩)
      (hφ_mono ⟨0, hL_pos⟩ ⟨L - 1, by omega⟩ (by dsimp only; omega))
  have htelescope :
      ∑ i ∈ Finset.range (L - 1),
        (if hi : i < L - 1 then
          ccwAngle (c (ecyc ⟨i, by omega⟩).snd - c v) (c (ecyc ⟨i + 1, by omega⟩).snd - c v)
        else 0) =
      φ ⟨L - 1, by omega⟩ - φ ⟨0, hL_pos⟩ := by
    let ψ : ℕ → ℝ := fun n ↦ if h : n < L then φ ⟨n, h⟩ else 0
    have hcongr : ∑ i ∈ Finset.range (L - 1),
        (if hi : i < L - 1 then
          ccwAngle (c (ecyc ⟨i, by omega⟩).snd - c v) (c (ecyc ⟨i + 1, by omega⟩).snd - c v)
        else 0) =
        ∑ i ∈ Finset.range (L - 1), (ψ (i + 1) - ψ i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < L - 1 := Finset.mem_range.mp hi
      have h1 : i < L := by omega
      have h2 : i + 1 < L := by omega
      simp only [hi', ↓reduceDIte, ψ, h1, h2]
      exact hstep_eq i hi'
    rw [hcongr, Finset.sum_range_sub ψ (L - 1)]
    have hlast_lt : L - 1 < L := by omega
    simp only [ψ, hlast_lt, hL_pos, ↓reduceDIte]
  have hpos_cycle : ∀ i : Fin L,
      0 < ccwAngle (c (ecyc i).snd - c v)
        (c (ecyc ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩).snd - c v) := by
    intro i
    by_cases hlt : i.1 < L - 1
    · have hfin : (⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hfin, hstep_eq i.1 hlt]; linarith [(hφ_step i.1 hlt).2]
    · have hi_eq : i = ⟨L - 1, by omega⟩ := Fin.ext (by have := i.2; change i.1 = L - 1; omega)
      have hfin : (⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
        Fin.ext (by rw [hi_eq]; change (L - 1 + 1) % L = 0; rw [show L - 1 + 1 = L by omega,
          Nat.mod_self])
      rw [hfin, hi_eq, hlast_step]
      linarith [ccwAngle_lt_two_pi (unitDir (c v)) (c (ecyc ⟨L - 1, by omega⟩).snd - c v),
        hφ_pos ⟨0, hL_pos⟩]
  have hsum_cycle :
      ∑ i : Fin L,
        ccwAngle (c (ecyc i).snd - c v)
          (c (ecyc ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩).snd - c v) = 2 * Real.pi := by
    set last : Fin L := ⟨L - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast_eq_term :
        ccwAngle (c (ecyc last).snd - c v)
          (c (ecyc ⟨(last.1 + 1) % L, Nat.mod_lt _ hL_pos⟩).snd - c v) =
        2 * Real.pi - (φ last - φ ⟨0, hL_pos⟩) := by
      have hfin : (⟨(last.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨0, hL_pos⟩ :=
        Fin.ext (by dsimp only [last]; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
      rw [hfin]; exact hlast_step
    have hrest :
        (∑ i ∈ (Finset.univ : Finset (Fin L)).erase last,
          ccwAngle (c (ecyc i).snd - c v)
            (c (ecyc ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩).snd - c v)) =
        φ last - φ ⟨0, hL_pos⟩ := by
      rw [← htelescope]
      refine Finset.sum_bij (fun (i : Fin L) _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hval_ne : i.1 ≠ L - 1 := fun h ↦ hne (Fin.ext h)
        exact Finset.mem_range.mpr (by have := i.2; omega)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        have hn' : n < L - 1 := Finset.mem_range.mp hn
        refine ⟨⟨n, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp only [last] at this; omega, Finset.mem_univ _⟩, rfl⟩
      · intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hi_lt : i.1 < L - 1 := by
          have hval_ne : i.1 ≠ L - 1 := fun h ↦ hne (Fin.ext h)
          have := i.2; omega
        have hfin : (⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        simp only [hfin, hi_lt, ↓reduceDIte]
    rw [hlast_eq_term, hrest]; ring
  have hrot_fin := (sum_ccwAngle_cycle_converse hL_ge2 (fun i ↦ c (ecyc i).snd - c v)
    hne0_c hpos_cycle hsum_cycle).2
  constructor
  · intro d d' hd hd' h1 h2
    set i := eqv.symm ⟨d, hd⟩
    set j := eqv.symm ⟨d', hd'⟩
    have hi_eq : ecyc i = d := congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hd⟩)
    have hj_eq : ecyc j = d' := congrArg Subtype.val (eqv.apply_symm_apply ⟨d', hd'⟩)
    have h := hrot_fin i j (fun heq ↦ h1 (by rw [← hj_eq, ← hi_eq, heq]))
      (fun heq ↦ h2 (by rw [← hj_eq, heq, ← hecyc_next i, hi_eq]))
    rwa [← hecyc_next i, hi_eq, hj_eq] at h
  · have hsum_filt :
        (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ ¬ M.SameFace d.symm d_out),
          ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v)) =
        φ ⟨L - 1, by omega⟩ - φ ⟨0, hL_pos⟩ := by
      rw [← htelescope]
      symm
      refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.range (L - 1))
        ↦ ecyc ⟨i, by have := Finset.mem_range.mp hi; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' : i < L - 1 := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst_i ⟨i, by omega⟩,
          (hinner_iff ⟨i, by omega⟩).mpr hi'⟩
      · intro i₁ _ i₂ _ heq
        exact congrArg Fin.val (hecyc_inj heq)
      · intro d hd
        obtain ⟨_, hfst, hnot⟩ := Finset.mem_filter.mp hd
        set j := eqv.symm ⟨d, hfst⟩
        have hj_eq : ecyc j = d := congrArg Subtype.val (eqv.apply_symm_apply ⟨d, hfst⟩)
        have hj_lt : j.1 < L - 1 := (hinner_iff j).mp (by rwa [hj_eq])
        exact ⟨j.1, Finset.mem_range.mpr hj_lt, hj_eq⟩
      · intro i hi
        have hi' : i < L - 1 := Finset.mem_range.mp hi
        have hnext : M.rot (ecyc ⟨i, by omega⟩) = ecyc ⟨i + 1, by omega⟩ := by
          rw [hecyc_next ⟨i, by omega⟩]
          congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only; omega))
        simp only [hi', ↓reduceDIte, hnext]
    have h0_snd : (ecyc ⟨0, hL_pos⟩).snd = (M.facePerm d_v).fst := by
      have hd0 : ecyc ⟨0, hL_pos⟩ = d_v := permCycleEquiv_apply M.rot d_v ⟨0, hL_pos⟩
      rw [hd0, M.facePerm_fst]
    have hlast_snd : (ecyc ⟨L - 1, by omega⟩).snd = (M.facePerm⁻¹ d_v).fst := by
      rw [hlast_eq]; rfl
    have hrev : ccwAngle (c (ecyc ⟨L - 1, by omega⟩).snd - c v) (unitDir (c v)) =
        2 * Real.pi - φ ⟨L - 1, by omega⟩ := by
      have hne : unitDir (unitDir (c v)) ≠ unitDir (c (ecyc ⟨L - 1, by omega⟩).snd - c v) := by
        intro heq
        have h0 := (ccwAngle_eq_zero_iff_unitDir_eq hu_v_ne (hne0_c ⟨L - 1, by omega⟩)).mpr heq
        linarith [hφ_pos ⟨L - 1, by omega⟩]
      exact ccwAngle_rev_eq hu_v_ne (hne0_c ⟨L - 1, by omega⟩) hne
    change (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v ∧ ¬ M.SameFace d.symm d_out),
        ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v)) +
      ccwAngle (c (M.facePerm⁻¹ d_v).fst - c v) (unitDir (c v)) +
      ccwAngle (unitDir (c v)) (c (M.facePerm d_v).fst - c v) = 2 * Real.pi
    rw [hsum_filt, ← hlast_snd, hrev, ← h0_snd]
    dsimp only [φ]
    ring

/-- **Boundary Winding and Orientation Theorem**: every developing circle packing `(c, r)` of a
finite triangulation with boundary `(M, d_out)` satisfying `s v = 0` on the outer face and
`vertexAngleSum M s v = 2 * π` at all interior vertices satisfies
`RespectsPlanarMapOrientation M d_out c`, has nonzero outer centers, and has pairwise distinct
outward boundary tangency directions `unitDir (c d.fst)` along the outer face. -/
theorem respectsPlanarMapOrientation_of_isDevelopingPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : SimpleGraph.PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    {s : V → ℝ} {c : V → ℂ} {r : V → ℝ}
    (hdev : IsDevelopingPacking M d_out s c r)
    (hs_outer : ∀ v, SimpleGraph.onOuter M d_out v → s v = 0)
    (hs_sum : ∀ v, ¬ SimpleGraph.onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) :
    RespectsPlanarMapOrientation M d_out c ∧
      (∀ d : G.Dart, M.SameFace d_out d → c d.fst ≠ 0) ∧
      (∀ ⦃d₁ d₂ : G.Dart⦄, M.SameFace d_out d₁ → M.SameFace d_out d₂ →
        unitDir (c d₁.fst) = unitDir (c d₂.fst) → d₁ = d₂) := by
  let _ := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Finite G.Dart := SimpleGraph.PlanarMap.finite_dart M
  let _ := Fintype.ofFinite G.Dart
  classical
  set m : ℕ := Function.minimalPeriod M.facePerm d_out
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (M.facePerm.injective.mem_periodicPts d_out)
  let oeqv : Fin m ≃ {d : G.Dart // M.SameFace d_out d} := permCycleEquiv M.facePerm d_out
  let ocyc : Fin m → G.Dart := fun i ↦ (oeqv i).1
  have hocyc_sf : ∀ i : Fin m, M.SameFace d_out (ocyc i) := fun i ↦ (oeqv i).2
  have hocyc_next : ∀ i : Fin m,
      M.facePerm (ocyc i) = ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ :=
    permCycleEquiv_next M.facePerm d_out
  have hocyc_inj : Function.Injective ocyc := fun i j hij ↦ oeqv.injective (Subtype.ext hij)
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hm_eq : (M.facePerm ^ m) d_out = d_out := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    rw [hm1, pow_one] at hm_eq
    have hfst : (M.facePerm d_out).fst = d_out.fst := congrArg (fun d : G.Dart ↦ d.fst) hm_eq
    rw [M.facePerm_fst] at hfst
    exact G.ne_of_adj d_out.adj hfst.symm
  -- Step 1: `rot_ccw` holds at every vertex
  have hrot_all : ∀ ⦃d d' : G.Dart⦄, d'.fst = d.fst → d' ≠ d → d' ≠ M.rot d →
      ccwAngle (c d.snd - c d.fst) (c (M.rot d).snd - c d.fst) <
        ccwAngle (c d.snd - c d.fst) (c d'.snd - c d.fst) := by
    intro d d' hfst h1 h2
    by_cases hout : SimpleGraph.onOuter M d_out d.fst
    · obtain ⟨d_v, hdv, hdv_fst⟩ := hout
      have h := (outer_rot_order_and_angle_sum hT hdev hs_outer hdv).1
      rw [hdv_fst] at h
      exact h rfl hfst h1 h2
    · exact (interior_rot_order_and_sum_two_pi hT hdev hs_sum hout).1 rfl hfst h1 h2
  -- Step 2: Outer vertices biject with `Fin m`
  let V_out : Finset V := Finset.univ.filter (fun v : V ↦ SimpleGraph.onOuter M d_out v)
  let V_int : Finset V := Finset.univ.filter (fun v : V ↦ ¬ SimpleGraph.onOuter M d_out v)
  have hcard_V : Fintype.card V = V_int.card + V_out.card := by
    rw [add_comm]
    simpa [V_out, V_int] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v : V ↦ SimpleGraph.onOuter M d_out v)).symm
  have hcard_Vout : V_out.card = m := by
    let f_out : Fin m → V_out := fun i ↦
      ⟨(ocyc i).fst, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ocyc i, hocyc_sf i, rfl⟩⟩⟩
    have hbij : Function.Bijective f_out := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · exact hocyc_inj (M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two
          ((hocyc_sf i).symm.trans (hocyc_sf j)) (congrArg Subtype.val hij))
      · obtain ⟨d, hd, hdv⟩ := (Finset.mem_filter.mp hv).2
        refine ⟨oeqv.symm ⟨d, hd⟩, Subtype.ext ?_⟩
        change (ocyc (oeqv.symm ⟨d, hd⟩)).fst = v
        have h : ocyc (oeqv.symm ⟨d, hd⟩) = d :=
          congrArg Subtype.val (oeqv.apply_symm_apply ⟨d, hd⟩)
        rw [h, hdv]
    have := Fintype.card_congr (Equiv.ofBijective f_out hbij)
    rw [Fintype.card_fin, Fintype.card_coe] at this
    exact this.symm
  -- Step 3: Euler counting `Q_in.card + 2 = 2 * V_int.card + m`
  let Q := Quotient (Perm.SameCycle.setoid M.facePerm)
  let q_out : Q := Quotient.mk _ d_out
  let Q_in : Finset Q := Finset.univ.filter (fun q : Q ↦ q ≠ q_out)
  have hcard_Q : Fintype.card Q = Q_in.card + 1 := by
    have h1 : (Finset.univ.filter (fun q : Q ↦ q = q_out)).card = 1 := by
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
      (p := fun q : Q ↦ q = q_out)
    rw [h1, Finset.card_univ] at h2
    have hq_eq : (Finset.univ.filter (fun q : Q ↦ ¬ q = q_out)).card = Q_in.card := rfl
    omega
  have hinner_orbit : ∀ e : G.Dart, ¬ M.SameFace e d_out →
      M.facePerm e ≠ e ∧ (M.facePerm ^ 2) e ≠ e ∧ M.facePerm e ≠ (M.facePerm ^ 2) e ∧
      ∀ d : G.Dart, M.SameFace e d ↔
        d = e ∨ d = M.facePerm e ∨ d = (M.facePerm ^ 2) e := by
    intro e he_not
    have h3 : (M.facePerm ^ 3) e = e := hT.inner_face_triangle he_not
    have hne1 : M.facePerm e ≠ e := fun h ↦ by
      have hfst := congrArg (fun d : G.Dart ↦ d.fst) h
      rw [M.facePerm_fst] at hfst
      exact G.ne_of_adj e.adj hfst.symm
    have hne2 : (M.facePerm ^ 2) e ≠ e := fun h ↦ hne1 (by
      calc M.facePerm e = M.facePerm ((M.facePerm ^ 2) e) := by rw [h]
        _ = (M.facePerm ^ 3) e := by rw [pow_succ' M.facePerm 2, Perm.mul_apply]
        _ = e := h3)
    have hne12 : M.facePerm e ≠ (M.facePerm ^ 2) e := fun h ↦ hne1 (M.facePerm.injective (by
      calc M.facePerm (M.facePerm e) = (M.facePerm ^ 2) e := by rw [sq, Perm.mul_apply]
        _ = M.facePerm e := h.symm))
    refine ⟨hne1, hne2, hne12, fun d ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩⟩
    · have hk_mod : (M.facePerm ^ (k % (3 : ℤ))) e = d := by
        have hdiv := Int.mul_ediv_add_emod k 3
        have hpow3 : (M.facePerm ^ ((3 : ℤ) * (k / 3))) e = e := by
          rw [zpow_mul, show (M.facePerm ^ (3 : ℤ)) = M.facePerm ^ (3 : ℕ) from rfl]
          have hfix : ∀ n : ℤ, ((M.facePerm ^ 3) ^ n) e = e := fun n ↦
            Int.induction_on n (by simp)
              (fun l ih ↦ by rw [zpow_add_one, Perm.mul_apply, h3, ih])
              (fun l ih ↦ by
                have hinv : (M.facePerm ^ 3)⁻¹ e = e := (M.facePerm ^ 3).injective (by simp [h3])
                rw [zpow_sub_one, Perm.mul_apply, hinv, ih])
          exact hfix (k / 3)
        calc (M.facePerm ^ (k % 3)) e
            = (M.facePerm ^ (k % 3)) ((M.facePerm ^ ((3 : ℤ) * (k / 3))) e) := by rw [hpow3]
          _ = (M.facePerm ^ ((3 : ℤ) * (k / 3) + k % 3)) e := by
                rw [← Perm.mul_apply, ← zpow_add, add_comm]
          _ = (M.facePerm ^ k) e := by rw [hdiv]
          _ = d := hk
      have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      have hlt3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h | h | h
      · left; rw [← hk_mod, h, zpow_zero, Perm.one_apply]
      · right; left; rw [← hk_mod, h, zpow_one]
      · right; right; rw [← hk_mod, h]; rfl
    · rintro (h | h | h)
      · rw [h]; exact M.sameFace_refl e
      · rw [h]; exact ⟨1, by rw [zpow_one]⟩
      · rw [h]; exact ⟨2, rfl⟩
  have hinner_card_fiber : ∀ q ∈ Q_in,
      (Finset.univ.filter (fun d : G.Dart ↦
        (Quotient.mk (Perm.SameCycle.setoid M.facePerm) d) = q)).card = 3 := by
    intro q hq
    have hne_out : q ≠ q_out := (Finset.mem_filter.mp hq).2
    induction q using Quotient.inductionOn with | _ e =>
    have he_not : ¬ M.SameFace e d_out := fun h ↦ hne_out (Quotient.sound h)
    obtain ⟨hne1, hne2, hne12, hiff⟩ := hinner_orbit e he_not
    have hset : Finset.univ.filter (fun d : G.Dart ↦
        (Quotient.mk (Perm.SameCycle.setoid M.facePerm) d) = ⟦e⟧) =
        {e, M.facePerm e, (M.facePerm ^ 2) e} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ (hiff d).mp (Quotient.exact h).symm,
        fun h ↦ Quotient.sound ((hiff d).mpr h).symm⟩
    have hnot1 : e ∉ ({M.facePerm e, (M.facePerm ^ 2) e} : Finset G.Dart) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1.symm, hne2.symm⟩
    have hnot2 : M.facePerm e ∉ ({(M.facePerm ^ 2) e} : Finset G.Dart) := by
      simp only [Finset.mem_singleton]
      exact hne12
    rw [hset, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  have houter_card_fiber :
      (Finset.univ.filter (fun d : G.Dart ↦
        (Quotient.mk (Perm.SameCycle.setoid M.facePerm) d) = q_out)).card = m := by
    have hset : Finset.univ.filter (fun d : G.Dart ↦
        (Quotient.mk (Perm.SameCycle.setoid M.facePerm) d) = q_out) =
        Finset.univ.filter (fun d : G.Dart ↦ M.SameFace d_out d) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, q_out]
      exact ⟨fun h ↦ (Quotient.exact h).symm, fun h ↦ Quotient.sound h.symm⟩
    rw [hset]
    have := Fintype.card_congr oeqv
    rw [Fintype.card_fin, Fintype.card_subtype] at this
    exact this.symm
  have hcard_dart : Fintype.card G.Dart = m + 3 * Q_in.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.Dart))
      (t := (Finset.univ : Finset Q))
      (f := fun d : G.Dart ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) d)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ q_out), houter_card_fiber]
    have herase : (Finset.univ : Finset Q).erase q_out = Q_in := by ext q; simp [Q_in]
    rw [herase]
    have hsum3 : ∑ q ∈ Q_in,
        (Finset.univ.filter (fun d : G.Dart ↦
          Quotient.mk (Perm.SameCycle.setoid M.facePerm) d = q)).card = 3 * Q_in.card := by
      rw [Finset.sum_congr rfl fun q hq ↦ hinner_card_fiber q hq, Finset.sum_const, smul_eq_mul,
        mul_comm]
    rw [hsum3]
  have hF_in_euler : Q_in.card + 2 = 2 * V_int.card + m := by
    have heuler := M.euler_eq_two
    have hV_orb : TauCeti.orbitCount M.rot = Fintype.card V :=
      M.orbitCount_rot_eq_card fun v ↦ by
        have hdeg : 2 ≤ G.degree v := hT.isVertexConnected_two.two_le_degree_of_two v
        have hpos_deg : 0 < (G.neighborFinset v).card := by
          rw [G.card_neighborFinset_eq_degree]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_deg
        exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
    have hE_orb : 2 * TauCeti.orbitCount G.dartSymmPerm = Fintype.card G.Dart := by
      have h := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
      rwa [Nat.card_eq_fintype_card] at h
    have hF_orb : TauCeti.orbitCount (G.dartSymmPerm * M.rot) = Q_in.card + 1 := by
      rw [TauCeti.orbitCount_mul_comm]
      change TauCeti.orbitCount M.facePerm = Q_in.card + 1
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
      exact hcard_Q
    rw [Nat.card_eq_fintype_card] at heuler
    omega
  -- Step 4: Double-count interior angles over `D_in_rev = {d | ¬ M.SameFace d.symm d_out}`
  let D_in_rev : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ ¬ M.SameFace d.symm d_out)
  let θ : G.Dart → ℝ := fun d ↦ ccwAngle (c d.snd - c d.fst) (c (M.rot d).snd - c d.fst)
  have hsum_by_face : ∑ d ∈ D_in_rev, θ d = (Q_in.card : ℝ) * Real.pi := by
    have hpart : ∑ d ∈ D_in_rev, θ d =
        ∑ q ∈ Q_in, ∑ d ∈ D_in_rev.filter
          (fun d : G.Dart ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) d.symm = q), θ d := by
      refine (Finset.sum_fiberwise_of_maps_to (fun d hd ↦ ?_) _).symm
      have hnot := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hnot (Quotient.exact h)⟩
    rw [hpart]
    have hface_pi : ∀ q ∈ Q_in,
        (∑ d ∈ D_in_rev.filter
          (fun d : G.Dart ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) d.symm = q), θ d) =
        Real.pi := by
      intro q hq
      have hne_out : q ≠ q_out := (Finset.mem_filter.mp hq).2
      induction q using Quotient.inductionOn with | _ e =>
      have he_not : ¬ M.SameFace e d_out := fun h ↦ hne_out (Quotient.sound h)
      have h3 : (M.facePerm ^ 3) e = e := hT.inner_face_triangle he_not
      obtain ⟨hne1, hne2, hne12, hiff⟩ := hinner_orbit e he_not
      let d₁ : G.Dart := e.symm
      let d₂ : G.Dart := (M.facePerm e).symm
      let d₃ : G.Dart := ((M.facePerm ^ 2) e).symm
      have hd12 : d₁ ≠ d₂ := fun h ↦ by
        have h' := congrArg SimpleGraph.Dart.symm h
        simp only [d₁, d₂, SimpleGraph.Dart.symm_symm] at h'
        exact hne1 h'.symm
      have hd13 : d₁ ≠ d₃ := fun h ↦ by
        have h' := congrArg SimpleGraph.Dart.symm h
        simp only [d₁, d₃, SimpleGraph.Dart.symm_symm] at h'
        exact hne2 h'.symm
      have hd23 : d₂ ≠ d₃ := fun h ↦ by
        have h' := congrArg SimpleGraph.Dart.symm h
        simp only [d₂, d₃, SimpleGraph.Dart.symm_symm] at h'
        exact hne12 h'
      have hset : D_in_rev.filter
          (fun d : G.Dart ↦ Quotient.mk (Perm.SameCycle.setoid M.facePerm) d.symm = ⟦e⟧) =
          {d₁, d₂, d₃} := by
        ext d
        simp only [Finset.mem_filter, D_in_rev, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro ⟨_, hq_eq⟩
          rcases (hiff d.symm).mp (Quotient.exact hq_eq).symm with h | h | h
          · left; exact (by simpa [d₁] using congrArg SimpleGraph.Dart.symm h)
          · right; left; exact (by simpa [d₂] using congrArg SimpleGraph.Dart.symm h)
          · right; right; exact (by simpa [d₃] using congrArg SimpleGraph.Dart.symm h)
        · rintro (rfl | rfl | rfl)
          · exact ⟨by simpa [d₁] using he_not, by simp [d₁]⟩
          · have hsf1 : M.SameFace (M.facePerm e) e := M.sameFace_symm ⟨1, by rw [zpow_one]⟩
            refine ⟨?_, ?_⟩
            · dsimp only [d₂]; rw [SimpleGraph.Dart.symm_symm]
              exact fun h ↦ he_not (hsf1.symm.trans h)
            · dsimp only [d₂]; rw [SimpleGraph.Dart.symm_symm]
              exact Quotient.sound hsf1
          · have hsf2 : M.SameFace ((M.facePerm ^ 2) e) e := M.sameFace_symm ⟨2, rfl⟩
            refine ⟨?_, ?_⟩
            · dsimp only [d₃]; rw [SimpleGraph.Dart.symm_symm]
              exact fun h ↦ he_not (hsf2.symm.trans h)
            · dsimp only [d₃]; rw [SimpleGraph.Dart.symm_symm]
              exact Quotient.sound hsf2
      have hnot1 : d₁ ∉ ({d₂, d₃} : Finset G.Dart) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hd12, hd13⟩
      have hnot2 : d₂ ∉ ({d₃} : Finset G.Dart) := by
        simp only [Finset.mem_singleton]; exact hd23
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
      have hrot_d1 : M.rot d₁ = M.facePerm e := by dsimp only [d₁]; rw [M.facePerm_apply]
      have hrot_d2 : M.rot d₂ = (M.facePerm ^ 2) e := by
        dsimp only [d₂]; rw [sq, Perm.mul_apply, ← M.facePerm_apply]
      have hrot_d3 : M.rot d₃ = e := by
        dsimp only [d₃]
        have : M.facePerm ((M.facePerm ^ 2) e) = e := by
          rw [← Perm.mul_apply, ← pow_succ' M.facePerm 2, h3]
        rwa [M.facePerm_apply] at this
      have hpos : IsPosOrientedTriple (c d₁.fst) (c d₁.snd) (c (M.rot d₁).snd) :=
        hdev.pos_inner d₁ (by simpa [d₁] using he_not)
      have hv1 : d₂.fst = (M.rot d₁).snd := by dsimp only [d₂]; rw [hrot_d1]; rfl
      have hv2 : d₂.snd = d₁.fst := by
        change (M.facePerm e).fst = e.snd
        exact M.facePerm_fst e
      have hv3 : (M.rot d₂).snd = d₁.snd := by
        rw [hrot_d2]
        have hfp : M.facePerm ((M.facePerm ^ 2) e) = e := by
          rw [← Perm.mul_apply, ← pow_succ' M.facePerm 2, h3]
        have hfst := congrArg (fun d : G.Dart ↦ d.fst) hfp
        rw [M.facePerm_fst] at hfst
        exact hfst
      have hw1 : d₃.fst = d₁.snd := by
        change ((M.facePerm ^ 2) e).snd = d₁.snd
        rw [← hrot_d2]; exact hv3
      have hw2 : d₃.snd = (M.rot d₁).snd := by
        change ((M.facePerm ^ 2) e).fst = (M.rot d₁).snd
        rw [sq, Perm.mul_apply, M.facePerm_fst, hrot_d1]
      have hw3 : (M.rot d₃).snd = d₁.fst := by rw [hrot_d3]; rfl
      have hsum_tri := sum_ccwAngle_triangle_eq_pi hpos
      dsimp only [θ]
      rw [hv1, hv2, hv3, hw1, hw2, hw3]
      linarith
    rw [Finset.sum_congr rfl hface_pi, Finset.sum_const, nsmul_eq_mul]
  have hsum_by_vertex : ∑ d ∈ D_in_rev, θ d =
      2 * Real.pi * (V_int.card : ℝ) +
        ∑ i : Fin m, ∑ d ∈ Finset.univ.filter
          (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out), θ d := by
    have hpart : ∑ d ∈ D_in_rev, θ d =
        ∑ v : V, ∑ d ∈ D_in_rev.filter (fun d : G.Dart ↦ d.fst = v), θ d :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hpart]
    have hsplit : (∑ v : V, ∑ d ∈ D_in_rev.filter (fun d : G.Dart ↦ d.fst = v), θ d) =
        (∑ v ∈ V_int, ∑ d ∈ D_in_rev.filter (fun d : G.Dart ↦ d.fst = v), θ d) +
        (∑ v ∈ V_out, ∑ d ∈ D_in_rev.filter (fun d : G.Dart ↦ d.fst = v), θ d) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
        (p := fun v : V ↦ SimpleGraph.onOuter M d_out v) _).symm
    rw [hsplit]
    congr 1
    · have hint_eq : ∀ v ∈ V_int,
          (∑ d ∈ D_in_rev.filter (fun d : G.Dart ↦ d.fst = v), θ d) = 2 * Real.pi := by
        intro v hv
        have hv_int : ¬ SimpleGraph.onOuter M d_out v := (Finset.mem_filter.mp hv).2
        have hfilt : D_in_rev.filter (fun d : G.Dart ↦ d.fst = v) =
            Finset.univ.filter (fun d : G.Dart ↦ d.fst = v) := by
          ext d
          simp only [Finset.mem_filter, D_in_rev, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hfst hsf
          have hstep : M.SameFace d.symm (M.facePerm d.symm) := ⟨1, by rw [zpow_one]⟩
          exact hv_int ⟨M.facePerm d.symm, hsf.symm.trans hstep, by rw [M.facePerm_fst]; exact hfst⟩
        rw [hfilt]
        have h := (interior_rot_order_and_sum_two_pi hT hdev hs_sum hv_int).2
        rw [← h]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        dsimp only [θ]; rw [(Finset.mem_filter.mp hd).2]
      rw [Finset.sum_congr rfl hint_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · symm
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ (ocyc i).fst) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ocyc i, hocyc_sf i, rfl⟩⟩
      · intro i _ j _ hfst
        exact hocyc_inj (M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two
          ((hocyc_sf i).symm.trans (hocyc_sf j)) hfst)
      · intro v hv
        obtain ⟨d, hd, hdv⟩ := (Finset.mem_filter.mp hv).2
        refine ⟨oeqv.symm ⟨d, hd⟩, Finset.mem_univ _, ?_⟩
        have h : ocyc (oeqv.symm ⟨d, hd⟩) = d :=
          congrArg Subtype.val (oeqv.apply_symm_apply ⟨d, hd⟩)
        rw [h, hdv]
      · intro i _
        congr 1; ext d; simp [D_in_rev, and_comm]
  have hsum_alpha :
      (∑ i : Fin m, ∑ d ∈ Finset.univ.filter
        (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out), θ d) =
      ((m : ℝ) - 2) * Real.pi := by
    have hcast : (Q_in.card : ℝ) + 2 = 2 * (V_int.card : ℝ) + (m : ℝ) := by
      exact_mod_cast hF_in_euler
    have hpi_eq : (Q_in.card : ℝ) * Real.pi =
        2 * Real.pi * (V_int.card : ℝ) + ((m : ℝ) - 2) * Real.pi := by
      rw [show (Q_in.card : ℝ) = 2 * (V_int.card : ℝ) + (m : ℝ) - 2 by linarith]; ring
    linarith [hsum_by_face, hsum_by_vertex, hpi_eq]
  -- Step 5: Sum `outer_rot_order_and_angle_sum` over `Fin m` and apply turning-angle identity
  have houter_eq : ∀ i : Fin m,
      (∑ d ∈ Finset.univ.filter
        (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out), θ d) +
      ccwAngle (c (M.facePerm⁻¹ (ocyc i)).fst - c (ocyc i).fst) (unitDir (c (ocyc i).fst)) +
      ccwAngle (unitDir (c (ocyc i).fst)) (c (M.facePerm (ocyc i)).fst - c (ocyc i).fst) =
      2 * Real.pi := fun i ↦ by
    have h := (outer_rot_order_and_angle_sum hT hdev hs_outer (hocyc_sf i)).2
    have hcongr :
        (∑ d ∈ Finset.univ.filter
          (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out), θ d) =
        ∑ d ∈ Finset.univ.filter
          (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out),
          ccwAngle (c d.snd - c (ocyc i).fst) (c (M.rot d).snd - c (ocyc i).fst) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      dsimp only [θ]; rw [(Finset.mem_filter.mp hd).2.1]
    rw [hcongr]; exact h
  have hsum_all_outer :
      (∑ i : Fin m, ∑ d ∈ Finset.univ.filter
        (fun d : G.Dart ↦ d.fst = (ocyc i).fst ∧ ¬ M.SameFace d.symm d_out), θ d) +
      (∑ i : Fin m, ccwAngle (c (M.facePerm⁻¹ (ocyc i)).fst - c (ocyc i).fst)
        (unitDir (c (ocyc i).fst))) +
      (∑ i : Fin m, ccwAngle (unitDir (c (ocyc i).fst))
        (c (M.facePerm (ocyc i)).fst - c (ocyc i).fst)) =
      2 * (m : ℝ) * Real.pi := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : Fin m, _ = ∑ _i : Fin m, (2 * Real.pi) :=
            Finset.sum_congr rfl fun i _ ↦ houter_eq i
      _ = (m : ℝ) * (2 * Real.pi) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 2 * (m : ℝ) * Real.pi := by ring
  let succEquiv : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
      invFun := fun i ↦ ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hi := i.2
        by_cases h : i.1 + 1 < m
        · have h1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt h
          rw [h1, show i.1 + 1 + m - 1 = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have heq : i.1 + 1 = m := by omega
          have h1 : (i.1 + 1) % m = 0 := by rw [heq, Nat.mod_self]
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hi := i.2
        by_cases h : i.1 = 0
        · have h1 : (i.1 + m - 1) % m = m - 1 := by rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self, h]
        · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
            rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]) }
  have hshift_mid :
      (∑ i : Fin m, ccwAngle (c (M.facePerm⁻¹ (ocyc i)).fst - c (ocyc i).fst)
        (unitDir (c (ocyc i).fst))) =
      ∑ i : Fin m, ccwAngle (c (ocyc i).fst - c (ocyc (succEquiv i)).fst)
        (unitDir (c (ocyc (succEquiv i)).fst)) := by
    rw [← Equiv.sum_comp succEquiv (fun i : Fin m ↦
      ccwAngle (c (M.facePerm⁻¹ (ocyc i)).fst - c (ocyc i).fst) (unitDir (c (ocyc i).fst)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprev : M.facePerm⁻¹ (ocyc (succEquiv i)) = ocyc i := by
      change M.facePerm⁻¹ (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩) = ocyc i
      rw [← hocyc_next i, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    rw [hprev]
  have hhoro_step : ∀ i : Fin m,
      unitDir (c (ocyc i).fst) ≠ unitDir (c (ocyc (succEquiv i)).fst) ∧
      ccwAngle (unitDir (c (ocyc i).fst)) (c (ocyc (succEquiv i)).fst - c (ocyc i).fst) +
        ccwAngle (c (ocyc i).fst - c (ocyc (succEquiv i)).fst)
          (unitDir (c (ocyc (succEquiv i)).fst)) =
      Real.pi + ccwAngle (unitDir (c (ocyc i).fst)) (unitDir (c (ocyc (succEquiv i)).fst)) := by
    intro i
    have hb0 : ‖c (ocyc i).fst‖ + r (ocyc i).fst = 1 :=
      (diskParam_eq_zero_iff (hdev.r_pos _) (hdev.norm_add_r_le_one _)).mp
        (by rw [hdev.param_eq]; exact hs_outer _ ⟨ocyc i, hocyc_sf i, rfl⟩)
    have hb1 : ‖c (ocyc (succEquiv i)).fst‖ + r (ocyc (succEquiv i)).fst = 1 :=
      (diskParam_eq_zero_iff (hdev.r_pos _) (hdev.norm_add_r_le_one _)).mp
        (by rw [hdev.param_eq]; exact hs_outer _ ⟨ocyc (succEquiv i), hocyc_sf _, rfl⟩)
    have hadj : G.Adj (ocyc i).fst (ocyc (succEquiv i)).fst := by
      have h1 : (ocyc (succEquiv i)).fst = (ocyc i).snd := by
        change (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).fst = (ocyc i).snd
        rw [← hocyc_next i, M.facePerm_fst]
      rw [h1]; exact (ocyc i).adj
    exact horocycle_pair_turning_angle (hdev.r_pos _) (hdev.r_pos _) hb0 hb1
      (hdev.tangent hadj)
  have hsum_outer_ccw :
      ∑ i : Fin m,
        ccwAngle (unitDir (c (ocyc i).fst))
          (unitDir (c (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).fst)) =
      2 * Real.pi := by
    have hcomb :
        (∑ i : Fin m, ccwAngle (c (M.facePerm⁻¹ (ocyc i)).fst - c (ocyc i).fst)
          (unitDir (c (ocyc i).fst))) +
        (∑ i : Fin m, ccwAngle (unitDir (c (ocyc i).fst))
          (c (M.facePerm (ocyc i)).fst - c (ocyc i).fst)) =
        (m : ℝ) * Real.pi +
          ∑ i : Fin m, ccwAngle (unitDir (c (ocyc i).fst))
            (unitDir (c (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).fst)) := by
      rw [hshift_mid, add_comm, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin m,
          ccwAngle (unitDir (c (ocyc i).fst)) (c (M.facePerm (ocyc i)).fst - c (ocyc i).fst) +
          ccwAngle (c (ocyc i).fst - c (ocyc (succEquiv i)).fst)
            (unitDir (c (ocyc (succEquiv i)).fst)) =
          Real.pi + ccwAngle (unitDir (c (ocyc i).fst))
            (unitDir (c (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).fst)) := fun i ↦ by
        rw [hocyc_next i]; exact (hhoro_step i).2
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    linarith [hsum_all_outer, hsum_alpha, hcomb]
  have hc_out_ne : ∀ i : Fin m, c (ocyc i).fst ≠ 0 := fun i ↦ by
    have hb0 : ‖c (ocyc i).fst‖ + r (ocyc i).fst = 1 :=
      (diskParam_eq_zero_iff (hdev.r_pos _) (hdev.norm_add_r_le_one _)).mp
        (by rw [hdev.param_eq]; exact hs_outer _ ⟨ocyc i, hocyc_sf i, rfl⟩)
    have ht := hdev.tangent (ocyc i).adj
    rw [dist_comm, dist_eq_norm] at ht
    have htri : ‖c (ocyc i).snd - c (ocyc i).fst‖ ≤ ‖c (ocyc i).snd‖ + ‖c (ocyc i).fst‖ := by
      simpa [sub_eq_add_neg, norm_neg] using norm_add_le (c (ocyc i).snd) (-c (ocyc i).fst)
    have hr_lt1 : r (ocyc i).fst < 1 := by
      linarith [hdev.norm_add_r_le_one (ocyc i).snd, hdev.r_pos (ocyc i).snd]
    exact norm_ne_zero_iff.mp (by linarith)
  have hu_pos_step : ∀ i : Fin m,
      0 < ccwAngle (unitDir (c (ocyc i).fst))
        (unitDir (c (ocyc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩).fst)) := fun i ↦ by
    refine lt_of_le_of_ne (ccwAngle_nonneg _ _) fun h ↦ (hhoro_step i).1 ?_
    have h0 := (ccwAngle_eq_zero_iff_unitDir_eq (unitDir_ne_zero _)
      (unitDir_ne_zero _)).mp h.symm
    rwa [unitDir_unitDir _, unitDir_unitDir _] at h0
  have ⟨hu_inj_fin, houter_fin⟩ := sum_ccwAngle_cycle_converse hm_ge2
    (fun i : Fin m ↦ unitDir (c (ocyc i).fst)) (fun i ↦ unitDir_ne_zero _)
    hu_pos_step hsum_outer_ccw
  have hu_inj : Function.Injective (fun i : Fin m ↦ unitDir (c (ocyc i).fst)) := fun i j hij ↦
    hu_inj_fin (congrArg unitDir hij)
  refine ⟨⟨hrot_all, ?_⟩, ?_, ?_⟩
  · intro d d' hd hd' h1 h2
    set i := oeqv.symm ⟨d, hd⟩
    set j := oeqv.symm ⟨d', hd'⟩
    have hi_eq : ocyc i = d := congrArg Subtype.val (oeqv.apply_symm_apply ⟨d, hd⟩)
    have hj_eq : ocyc j = d' := congrArg Subtype.val (oeqv.apply_symm_apply ⟨d', hd'⟩)
    have h := houter_fin i j (fun heq ↦ h1 (by rw [← hj_eq, ← hi_eq, heq]))
      (fun heq ↦ h2 (by rw [← hj_eq, heq, ← hocyc_next i, hi_eq]))
    rwa [← hocyc_next i, hi_eq, hj_eq] at h
  · intro d hd
    set i := oeqv.symm ⟨d, hd⟩
    have hi_eq : ocyc i = d := congrArg Subtype.val (oeqv.apply_symm_apply ⟨d, hd⟩)
    rw [← hi_eq]; exact hc_out_ne i
  · intro d₁ d₂ hd₁ hd₂ heq
    set i := oeqv.symm ⟨d₁, hd₁⟩
    set j := oeqv.symm ⟨d₂, hd₂⟩
    have hi_eq : ocyc i = d₁ := congrArg Subtype.val (oeqv.apply_symm_apply ⟨d₁, hd₁⟩)
    have hj_eq : ocyc j = d₂ := congrArg Subtype.val (oeqv.apply_symm_apply ⟨d₂, hd₂⟩)
    rw [← hi_eq, ← hj_eq] at heq ⊢
    exact congrArg ocyc (hu_inj heq)

end BoundaryWinding

end PaperLib.CirclePacking
