module

public import PaperLib.Geometry.Convex.ConeSubgroup.DualSubgroup
public import PaperLib.Geometry.Convex.ConeSubgroup.SalientCone

import Mathlib.NumberTheory.Real.Irrational

/-!
# Open- and Closed-Cone Avoidance Dualities

Duality criteria characterizing when an additive subgroup `G ≤ V` avoids the interior of a solid
closed convex cone in arbitrary finite dimension, or meets a salient solid closed convex cone
trivially in dimensions `1` and `2`, together with sharpness counterexamples in dimension `3` and
in dimension `2` without salience.

## Main declarations

- `PaperLib.ConeSubgroup.disjoint_interior_cone_iff_exists_line_intDual`,
  `PaperLib.ConeSubgroup.disjoint_interior_cone_iff_exists_mem_annihilator`: open-cone avoidance
  duality in arbitrary finite dimension.
- `PaperLib.ConeSubgroup.inter_cone_eq_singleton_zero_iff_exists_interior_line_intDual`,
  `PaperLib.ConeSubgroup.inter_cone_eq_singleton_zero_iff_exists_interior_mem_annihilator`:
  closed-cone avoidance duality for salient solid cones in dimensions `1` and `2`.
- `PaperLib.ConeSubgroup.exists_closed_subgroup_dim3_inter_nonnegOrthant_eq_zero_not_interior`,
  `PaperLib.ConeSubgroup.not_closed_cone_avoidance_dim2_without_salience`: sharpness counterexamples
  showing that neither the dimension bound `dim ≤ 2` nor the salience hypothesis can be dropped.
-/

public section

namespace PaperLib.ConeSubgroup

section OpenConeAvoidance

private lemma exists_pairing_lt_zero_of_ne_zero
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B)
    {φ : W} (hφ : φ ≠ 0) :
    ∃ v : V, B v φ < 0 := by
  have hBφ : B.flip φ ≠ 0 := fun h ↦
    hφ (hB.bijective_right.1 (h.trans (map_zero B.flip).symm))
  have hex : ∃ v : V, B v φ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hBφ (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact ⟨v, hlt⟩
  · exact ⟨-v, by simp [hgt]⟩

private lemma disjoint_span_real_interior_of_disjoint
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {C : PointedCone ℝ V} {G : AddSubgroup V}
    (hdisj : Disjoint (G : Set V) (interior (C : Set V))) :
    Disjoint (Submodule.span ℝ (G : Set V) : Set V) (interior (C : Set V)) := by
  classical
  rw [Set.disjoint_left]
  intro x hxSpan hxInt
  rw [SetLike.mem_coe, Submodule.mem_span_set] at hxSpan
  obtain ⟨c, hcSub, rfl⟩ := hxSpan
  let s : Finset V := c.support
  have hsG : ∀ i : s, (i : V) ∈ G := fun i ↦ hcSub (Finset.mem_coe.mpr i.2)
  let f : (s → ℝ) → V := fun r ↦ ∑ i : s, r i • (i : V)
  have hf_cont : Continuous f := by
    have haux : ∀ t : Finset s, Continuous (fun r : s → ℝ ↦ ∑ i ∈ t, r i • (i : V)) :=
      fun t ↦ Finset.induction_on t (by simp only [Finset.sum_empty]; fun_prop) fun a t ha ih ↦ by
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).smul continuous_const).add ih
    exact haux Finset.univ
  let r₀ : s → ℝ := fun i ↦ c i
  have hfr₀ : f r₀ = c.sum fun v a ↦ a • v :=
    Finset.sum_coe_sort s (fun v ↦ c v • v)
  have hnhds : f ⁻¹' interior (C : Set V) ∈ nhds r₀ :=
    hf_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hfr₀.symm ▸ hxInt))
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hMε : 1 < (M : ℝ) * ε := by
    have h1 : ε⁻¹ < (M : ℝ) := by
      have : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      exact hN.trans this
    calc 1 = ε⁻¹ * ε := (inv_mul_cancel₀ hεpos.ne').symm
      _ < (M : ℝ) * ε := mul_lt_mul_of_pos_right h1 hεpos
  let z : s → ℤ := fun i ↦ round ((M : ℝ) * r₀ i)
  let r₁ : s → ℝ := fun i ↦ (z i : ℝ) / (M : ℝ)
  have hr₁_ball : r₁ ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hεpos]
    intro i
    rw [Real.dist_eq]
    have hround : |(M : ℝ) * r₀ i - (z i : ℝ)| ≤ 1 / 2 := abs_sub_round ((M : ℝ) * r₀ i)
    have hdiff : r₁ i - r₀ i = ((z i : ℝ) - (M : ℝ) * r₀ i) / (M : ℝ) := by
      dsimp [r₁]; field_simp [hMne]
    rw [hdiff, abs_div, abs_of_pos hMpos, abs_sub_comm]
    rw [div_lt_iff₀ hMpos]
    linarith
  have hy_int : f r₁ ∈ interior (C : Set V) := hball hr₁_ball
  let hM : V ≃ₜ V := Homeomorph.smulOfNeZero (M : ℝ) hMne
  have hM_cone : hM '' (C : Set V) = (C : Set V) := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨(M : ℝ)⁻¹ • v, C.smul_mem (inv_nonneg.mpr hMpos.le) hv, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact C.smul_mem hMpos.le hw
    · change (M : ℝ) • ((M : ℝ)⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hMne, one_smul]
  have hMy_int : (M : ℝ) • f r₁ ∈ interior (C : Set V) := by
    have hmem : hM (f r₁) ∈ interior (hM '' (C : Set V)) := by
      rw [← hM.image_interior]
      exact ⟨f r₁, hy_int, rfl⟩
    rw [hM_cone] at hmem
    exact hmem
  have hMy_G : (M : ℝ) • f r₁ ∈ G := by
    have heq : (M : ℝ) • f r₁ = ∑ i : s, z i • (i : V) := by
      dsimp [f, r₁]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hMne, Int.cast_smul_eq_zsmul ℝ]
    rw [heq]
    exact sum_mem fun i _ ↦ G.zsmul_mem (hsG i) (z i)
  exact Set.disjoint_left.mp hdisj hMy_G hMy_int

private def spanAddCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : AddSubgroup V) (C : PointedCone ℝ V) : PointedCone ℝ V where
  carrier := { v : V | ∃ x ∈ Submodule.span ℝ (G : Set V), ∃ s ∈ (C : Set V), v = x + s }
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, C.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, s₁, hs₁, rfl⟩ ⟨x₂, hx₂, s₂, hs₂, rfl⟩
    refine ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, s₁ + s₂, C.add_mem hs₁ hs₂, ?_⟩
    abel
  smul_mem' := by
    rintro c _ ⟨x, hx, s, hs, rfl⟩
    refine ⟨(c : ℝ) • x, Submodule.smul_mem _ (c : ℝ) hx, (c : ℝ) • s, C.smul_mem c.2 hs, ?_⟩
    change (c : ℝ) • (x + s) = (c : ℝ) • x + (c : ℝ) • s
    rw [smul_add]

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
  {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ W] in
/-- **Open-cone avoidance duality**: for a closed solid convex cone `C` and an additive subgroup
`G ≤ V` under a continuous perfect pairing `B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ`, `G` avoids `interior C` if
and only if `dualCone B C` contains a nonzero element `φ` whose real line `ℝ • φ` lies in
`intDual B G`. -/
theorem disjoint_interior_cone_iff_exists_line_intDual
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (_hC : IsClosed (C : Set V)) (hSol : IsSolidCone (C : Set V))
    (G : AddSubgroup V) :
    Disjoint (G : Set V) (interior (C : Set V)) ↔
      ∃ φ ∈ dualCone B (C : Set V), φ ≠ 0 ∧ ∀ t : ℝ, t • φ ∈ intDual B G := by
  refine ⟨?_, ?_⟩
  · intro hdisj
    have hdisj_span := disjoint_span_real_interior_of_disjoint hdisj
    obtain ⟨u, hu⟩ := (nonempty_interior_iff_isSolidCone C).mpr hSol
    let K : PointedCone ℝ V := spanAddCone G C
    let U : Set V := (Homeomorph.neg V) '' interior (C : Set V)
    have hU_open : IsOpen U := (Homeomorph.neg V).isOpenMap _ isOpen_interior
    have hU_mem : -u ∈ U := ⟨u, hu, rfl⟩
    have hKU_disj : Disjoint (K : Set V) U := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxSpan, s, hsC, rfl⟩ ⟨w, hwInt, hneg_eq⟩
      have hw_eq : w = -(x + s) := by
        have h1 : -w = x + s := hneg_eq
        simpa using congrArg Neg.neg h1
      let tr : V ≃ₜ V := Homeomorph.addRight s
      have htr_sub : tr '' (C : Set V) ⊆ (C : Set V) := by
        rintro _ ⟨y, hyC, rfl⟩
        exact C.add_mem hyC hsC
      have hws_int : w + s ∈ interior (C : Set V) := by
        have h1 : tr w ∈ tr '' interior (C : Set V) := ⟨w, hwInt, rfl⟩
        rw [tr.image_interior] at h1
        exact interior_mono htr_sub h1
      have hnegx_eq : -x = w + s := by
        rw [hw_eq]
        abel
      rw [← hnegx_eq] at hws_int
      exact Set.disjoint_left.mp hdisj_span (Submodule.neg_mem _ hxSpan) hws_int
    have hcl_disj : Disjoint (closure (K : Set V)) U := hKU_disj.closure_left hU_open
    have hnot_cl : -u ∉ closure (K : Set V) :=
      Set.disjoint_right.mp hcl_disj hU_mem
    rw [← dualCone_flip_dualCone_eq_closure hB K, SetLike.mem_coe, mem_dualCone_iff] at hnot_cl
    push Not at hnot_cl
    obtain ⟨φ, hφK, hφ_neg⟩ := hnot_cl
    simp only [LinearMap.flip_apply] at hφ_neg
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hφ_neg
    have hφC : φ ∈ dualCone B (C : Set V) := by
      refine dualCone_anti B (fun s hsC ↦ ?_) hφK
      exact ⟨0, Submodule.zero_mem _, s, hsC, by simp⟩
    have hφ_ann : φ ∈ annihilator B (G : Set V) := by
      rw [mem_annihilator_iff]
      intro g hg
      have hgK : g ∈ (K : Set V) :=
        ⟨g, Submodule.subset_span hg, 0, C.zero_mem, by simp⟩
      have hngK : -g ∈ (K : Set V) :=
        ⟨-g, Submodule.neg_mem _ (Submodule.subset_span hg), 0, C.zero_mem, by simp⟩
      have h1 : 0 ≤ B g φ := (mem_dualCone_iff _ _ _).mp hφK g hgK
      have h2 : 0 ≤ B (-g) φ := (mem_dualCone_iff _ _ _).mp hφK (-g) hngK
      simp only [map_neg, LinearMap.neg_apply] at h2
      linarith
    exact ⟨φ, hφC, hφ_ne, (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mpr hφ_ann⟩
  · rintro ⟨φ, hφC, hφ_ne, hline⟩
    have hφ_ann : φ ∈ annihilator B (G : Set V) :=
      (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mp hline
    rw [Set.disjoint_left]
    intro g hgG hgInt
    obtain ⟨v, hv⟩ := exists_pairing_lt_zero_of_ne_zero hB hφ_ne
    have hnhds : (C : Set V) ∈ nhds g := mem_interior_iff_mem_nhds.mp hgInt
    have hcont : Continuous (fun t : ℝ ↦ g + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ t : ℝ in nhds 0, g + t • v ∈ (C : Set V) :=
      (hcont.tendsto' 0 g (by simp)).eventually hnhds
    obtain ⟨ε, hε0, hε⟩ := Filter.eventually_iff_exists_mem.mp hev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hε0
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
    have hstep : g + (δ / 2) • v ∈ (C : Set V) := hε (δ / 2) (hδ hmem)
    have hge : 0 ≤ B (g + (δ / 2) • v) φ := (mem_dualCone_iff _ _ _).mp hφC _ hstep
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mem_annihilator_iff.mp hφ_ann g hgG, zero_add] at hge
    have hlt : (δ / 2) * B v φ < 0 := mul_neg_of_pos_of_neg (half_pos hδpos) hv
    linarith

omit [FiniteDimensional ℝ W] in
/-- Annihilator formulation of open-cone avoidance duality: `G` avoids `interior C` if and only
if `annihilator B (G : Set V)` meets `dualCone B C \ {0}`. -/
theorem disjoint_interior_cone_iff_exists_mem_annihilator
    (hB : ContinuousPerfectPairing B)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V)) (hSol : IsSolidCone (C : Set V))
    (G : AddSubgroup V) :
    Disjoint (G : Set V) (interior (C : Set V)) ↔
      ∃ φ ∈ dualCone B (C : Set V), φ ≠ 0 ∧ φ ∈ annihilator B (G : Set V) := by
  rw [disjoint_interior_cone_iff_exists_line_intDual hB hC hSol G]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφC, hφ0, hline⟩
    exact ⟨φ, hφC, hφ0, (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mp hline⟩
  · rintro ⟨φ, hφC, hφ0, hann⟩
    exact ⟨φ, hφC, hφ0, (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mpr hann⟩

end OpenConeAvoidance

section ClosedConeAvoidanceLowDim

private lemma zero_notMem_interior_of_isSalientCone_of_finrank_pos
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
    (hdim : 0 < Module.finrank ℝ V)
    {C : PointedCone ℝ V} (hSal : IsSalientCone (C : Set V)) :
    (0 : V) ∉ interior (C : Set V) := by
  intro h0
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hnhds : (C : Set V) ∈ nhds (0 : V) := mem_interior_iff_mem_nhds.mp h0
  have hcont : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
  have hev : ∀ᶠ t : ℝ in nhds 0, t • w ∈ (C : Set V) :=
    (hcont.tendsto' 0 0 (by simp)).eventually hnhds
  obtain ⟨ε, hε0, hε⟩ := Filter.eventually_iff_exists_mem.mp hev
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hε0
  have hpos_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
  have hneg_mem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    simp [Metric.mem_ball, abs_of_pos hδpos, half_lt_self hδpos]
  have hc1 : (δ / 2) • w ∈ (C : Set V) := hε (δ / 2) (hδ hpos_mem)
  have hc2 : -((δ / 2) • w) ∈ (C : Set V) := by
    simpa [neg_smul] using hε (-(δ / 2)) (hδ hneg_mem)
  have hzero : (δ / 2) • w = 0 := (isSalientCone_def _).mp hSal _ hc1 hc2
  have hw0 : w = 0 := (smul_eq_zero.mp hzero).resolve_left (half_pos hδpos).ne'
  exact hw hw0

private lemma eq_bot_of_finrank_one_of_annihilator_ne_zero
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : ContinuousPerfectPairing B)
    (hdim : Module.finrank ℝ V = 1)
    {G : AddSubgroup V} {ψ : W} (hψ : ψ ≠ 0)
    (hann : ψ ∈ annihilator B (G : Set V)) :
    G = ⊥ := by
  have hBψ : B.flip ψ ≠ 0 := fun h ↦
    hψ (hB.bijective_right.1 (h.trans (map_zero B.flip).symm))
  have hex : ∃ v₀ : V, B v₀ ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hBψ (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  have hrange : LinearMap.range (B.flip ψ) = ⊤ := by
    rw [eq_top_iff]
    rintro r -
    refine ⟨(r * (B v₀ ψ)⁻¹) • v₀, ?_⟩
    simp [LinearMap.flip_apply, map_smul, mul_assoc, inv_mul_cancel₀ hv₀]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (B.flip ψ)) = 0 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (B.flip ψ)
    rw [hrange, finrank_top ℝ ℝ, Module.finrank_self ℝ, hdim] at hrk
    omega
  have hker_bot : LinearMap.ker (B.flip ψ) = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  rw [eq_bot_iff]
  intro g hgG
  have hg_ker : g ∈ LinearMap.ker (B.flip ψ) := by
    simp [LinearMap.mem_ker, mem_annihilator_iff.mp hann g hgG]
  rw [hker_bot, Submodule.mem_bot] at hg_ker
  exact AddSubgroup.mem_bot.mpr hg_ker

variable {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
  {B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- **Closed-cone avoidance in dimensions `1` and `2`**: for a closed, salient, full-dimensional
convex cone `C` in a `1`- or `2`-dimensional Hausdorff real TVS and an additive subgroup `G ≤ V`,
`G ∩ C = {0}` if and only if `interior (dualCone B C)` contains a point `φ` whose real line
`ℝ • φ` lies in `intDual B G`. -/
theorem inter_cone_eq_singleton_zero_iff_exists_interior_line_intDual
    (hB : ContinuousPerfectPairing B)
    (hdim : Module.finrank ℝ V = 1 ∨ Module.finrank ℝ V = 2)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V))
    (hSal : IsSalientCone (C : Set V)) (hSol : IsSolidCone (C : Set V))
    (G : AddSubgroup V) :
    (G : Set V) ∩ (C : Set V) = {0} ↔
      ∃ φ ∈ interior (dualCone B (C : Set V) : Set W), ∀ t : ℝ, t • φ ∈ intDual B G := by
  refine ⟨?_, ?_⟩
  · intro hinter
    have hdim_pos : 0 < Module.finrank ℝ V := by
      rcases hdim with h1 | h2 <;> omega
    have h0_not_int : (0 : V) ∉ interior (C : Set V) :=
      zero_notMem_interior_of_isSalientCone_of_finrank_pos hdim_pos hSal
    have hdisj : Disjoint (G : Set V) (interior (C : Set V)) := by
      rw [Set.disjoint_left]
      intro g hgG hgInt
      have hg_inter : g ∈ (G : Set V) ∩ (C : Set V) := ⟨hgG, interior_subset hgInt⟩
      rw [hinter, Set.mem_singleton_iff] at hg_inter
      exact h0_not_int (hg_inter ▸ hgInt)
    obtain ⟨ψ, hψ_dual, hψ_ne, hψ_line⟩ :=
      (disjoint_interior_cone_iff_exists_line_intDual hB hC hSol G).mp hdisj
    have hψ_ann : ψ ∈ annihilator B (G : Set V) :=
      (forall_smul_mem_intDual_iff_mem_annihilator B G ψ).mp hψ_line
    obtain ⟨φ₀, hφ₀⟩ := (nonempty_interior_dualCone_iff_isSalientCone hB hC).mpr hSal
    rcases hdim with hdim₁ | hdim₂
    · have hG_bot : G = ⊥ := eq_bot_of_finrank_one_of_annihilator_ne_zero hB hdim₁ hψ_ne hψ_ann
      refine ⟨φ₀, hφ₀, fun t ↦ ?_⟩
      simp [hG_bot]
    · obtain ⟨eV, eW, hpair, heVC, heWdual⟩ :=
        exists_planar_salient_cone_quadrant_equiv hB hdim₂ hC hSal hSol
      have hy_mem : eW ψ ∈ { y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 } :=
        heWdual ▸ ⟨ψ, hψ_dual, rfl⟩
      by_cases hpos : 0 < eW ψ 0 ∧ 0 < eW ψ 1
      · refine ⟨ψ, ?_, hψ_line⟩
        rw [interior_dualCone_eq hB hC]
        intro v hvC hv0
        have hx_mem : eV v ∈ { x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 } :=
          heVC ▸ ⟨v, hvC, rfl⟩
        have hev_ne : eV v ≠ 0 := fun h ↦ hv0 (eV.injective (h.trans (map_zero eV).symm))
        rw [hpair]
        have hcoord_pos : 0 < eV v 0 ∨ 0 < eV v 1 := by
          by_contra hnot
          push Not at hnot
          have hx0 : eV v 0 = 0 := le_antisymm hnot.1 hx_mem.1
          have hx1 : eV v 1 = 0 := le_antisymm hnot.2 hx_mem.2
          apply hev_ne
          ext i
          fin_cases i <;> simp [hx0, hx1]
        rcases hcoord_pos with hx0 | hx1
        · exact add_pos_of_pos_of_nonneg (mul_pos hx0 hpos.1) (mul_nonneg hx_mem.2 hy_mem.2)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hx_mem.1 hy_mem.1) (mul_pos hx1 hpos.2)
      · have hy_ne : eW ψ ≠ 0 := fun h ↦ hψ_ne (eW.injective (h.trans (map_zero eW).symm))
        have hG_bot : G = ⊥ := by
          rw [eq_bot_iff]
          intro g hgG
          have hpair0 : eV g 0 * eW ψ 0 + eV g 1 * eW ψ 1 = 0 := by
            rw [← hpair]
            exact mem_annihilator_iff.mp hψ_ann g hgG
          have hcoord_zero : eV g 0 = 0 ∨ eV g 1 = 0 := by
            by_cases hy0 : eW ψ 0 = 0
            · have hy1_pos : 0 < eW ψ 1 := by
                refine lt_of_le_of_ne hy_mem.2 (fun h1 ↦ hy_ne ?_)
                ext i
                fin_cases i <;> simp [hy0, h1.symm]
              rw [hy0, mul_zero, zero_add, mul_eq_zero] at hpair0
              exact Or.inr (hpair0.resolve_right hy1_pos.ne')
            · have hy0_pos : 0 < eW ψ 0 := lt_of_le_of_ne hy_mem.1 (Ne.symm hy0)
              have hy1 : eW ψ 1 = 0 := by
                by_contra hy1_ne
                exact hpos ⟨hy0_pos, lt_of_le_of_ne hy_mem.2 (Ne.symm hy1_ne)⟩
              rw [hy1, mul_zero, add_zero, mul_eq_zero] at hpair0
              exact Or.inl (hpair0.resolve_right hy0_pos.ne')
          have hmem_of_quad : ∀ u : V, 0 ≤ eV u 0 → 0 ≤ eV u 1 → u ∈ (C : Set V) := by
            intro u hu0 hu1
            have hex_u : eV u ∈ eV '' (C : Set V) := by
              rw [heVC]
              exact ⟨hu0, hu1⟩
            rcases hex_u with ⟨w, hwC, hwu⟩
            rwa [← eV.injective hwu]
          have hgC_or_neg : g ∈ (C : Set V) ∨ -g ∈ (C : Set V) := by
            rcases hcoord_zero with hg0 | hg1
            · rcases le_total 0 (eV g 1) with hg1 | hg1
              · exact Or.inl (hmem_of_quad g (by simp [hg0]) hg1)
              · refine Or.inr (hmem_of_quad (-g) ?_ ?_)
                · simp [hg0]
                · simp [hg1]
            · rcases le_total 0 (eV g 0) with hg0 | hg0
              · exact Or.inl (hmem_of_quad g hg0 (by simp [hg1]))
              · refine Or.inr (hmem_of_quad (-g) ?_ ?_)
                · simp [hg0]
                · simp [hg1]
          rcases hgC_or_neg with hgC | hngC
          · have hmem : g ∈ (G : Set V) ∩ (C : Set V) := ⟨hgG, hgC⟩
            rw [hinter, Set.mem_singleton_iff] at hmem
            exact AddSubgroup.mem_bot.mpr hmem
          · have hmem : -g ∈ (G : Set V) ∩ (C : Set V) := ⟨G.neg_mem hgG, hngC⟩
            rw [hinter, Set.mem_singleton_iff, neg_eq_zero] at hmem
            exact AddSubgroup.mem_bot.mpr hmem
        refine ⟨φ₀, hφ₀, fun t ↦ ?_⟩
        simp [hG_bot]
  · rintro ⟨φ, hφ_int, hline⟩
    rw [interior_dualCone_eq hB hC] at hφ_int
    have hφ_ann : φ ∈ annihilator B (G : Set V) :=
      (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mp hline
    ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨?_, fun hv0 ↦ ⟨hv0 ▸ G.zero_mem, hv0 ▸ C.zero_mem⟩⟩
    rintro ⟨hvG, hvC⟩
    by_contra hv0
    have h1 := hφ_int v hvC hv0
    have h2 := mem_annihilator_iff.mp hφ_ann v hvG
    linarith

/-- Annihilator formulation of closed-cone avoidance in dimensions `1` and `2`. -/
theorem inter_cone_eq_singleton_zero_iff_exists_interior_mem_annihilator
    (hB : ContinuousPerfectPairing B)
    (hdim : Module.finrank ℝ V = 1 ∨ Module.finrank ℝ V = 2)
    {C : PointedCone ℝ V} (hC : IsClosed (C : Set V))
    (hSal : IsSalientCone (C : Set V)) (hSol : IsSolidCone (C : Set V))
    (G : AddSubgroup V) :
    (G : Set V) ∩ (C : Set V) = {0} ↔
      ∃ φ ∈ interior (dualCone B (C : Set V) : Set W), φ ∈ annihilator B (G : Set V) := by
  rw [inter_cone_eq_singleton_zero_iff_exists_interior_line_intDual hB hdim hC hSal hSol G]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ_int, hline⟩
    exact ⟨φ, hφ_int, (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mp hline⟩
  · rintro ⟨φ, hφ_int, hann⟩
    exact ⟨φ, hφ_int, (forall_smul_mem_intDual_iff_mem_annihilator B G φ).mpr hann⟩

end ClosedConeAvoidanceLowDim

section SharpnessCounterexamples

private noncomputable def dim3SharpnessSubgroup : AddSubgroup (Fin 3 → ℝ) :=
  AddSubgroup.zmultiples (![0, 1, -1] : Fin 3 → ℝ) ⊔
    AddSubgroup.zmultiples (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ)

private lemma mem_dim3SharpnessSubgroup_iff (x : Fin 3 → ℝ) :
    x ∈ dim3SharpnessSubgroup ↔
      ∃ m n : ℤ,
        x = m • (![0, 1, -1] : Fin 3 → ℝ) + n • (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ) := by
  simp only [dim3SharpnessSubgroup, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩

private lemma dim3SharpnessSubgroup_coord_eq (m n : ℤ) :
    let x := m • (![0, 1, -1] : Fin 3 → ℝ) + n • (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ)
    x 0 = (n : ℝ) ∧
    x 1 = (m : ℝ) + (n : ℝ) * Real.sqrt 2 ∧
    x 2 = -((m : ℝ) + (n : ℝ) * Real.sqrt 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [zsmul_eq_mul]
  · simp [zsmul_eq_mul]
    ring

private lemma isClosed_dim3SharpnessSubgroup :
    IsClosed (dim3SharpnessSubgroup : Set (Fin 3 → ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hseq hlim
  choose m n hmn using fun k ↦ (mem_dim3SharpnessSubgroup_iff (seq k)).mp (hseq k)
  have hcoord0 : ∀ k : ℕ, seq k 0 = (n k : ℝ) := fun k ↦ by
    rw [hmn k]
    exact (dim3SharpnessSubgroup_coord_eq (m k) (n k)).1
  have hcoord1 : ∀ k : ℕ, seq k 1 = (m k : ℝ) + (n k : ℝ) * Real.sqrt 2 := fun k ↦ by
    rw [hmn k]
    exact (dim3SharpnessSubgroup_coord_eq (m k) (n k)).2.1
  have hlim0 : Filter.Tendsto (fun k ↦ (n k : ℝ)) Filter.atTop (nhds (x 0)) := by
    have h1 := (continuous_apply (0 : Fin 3)).tendsto x |>.comp hlim
    simpa [Function.comp_def, hcoord0] using h1
  have hx0_mem : x 0 ∈ Set.range (Int.cast : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim0
      (Filter.Eventually.of_forall fun k ↦ ⟨n k, rfl⟩)
  obtain ⟨n₀, hn₀⟩ := hx0_mem
  rw [← hn₀] at hlim0
  have hn_ev : ∀ᶠ k in Filter.atTop, n k = n₀ := by
    have hdist := Metric.tendsto_atTop.mp hlim0 (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop]
    obtain ⟨K, hK⟩ := hdist
    refine ⟨K, fun k hk ↦ ?_⟩
    have hlt := hK k hk
    rw [Real.dist_eq, abs_lt] at hlt
    have h1 : (n k : ℝ) < (n₀ : ℝ) + 1 := by linarith [hlt.2]
    have h2 : (n₀ : ℝ) < (n k : ℝ) + 1 := by linarith [hlt.1]
    have h1' : n k < n₀ + 1 := by exact_mod_cast h1
    have h2' : n₀ < n k + 1 := by exact_mod_cast h2
    omega
  have hlim1 :
      Filter.Tendsto (fun k ↦ (m k : ℝ)) Filter.atTop (nhds (x 1 - (n₀ : ℝ) * Real.sqrt 2)) := by
    have hseq1 : Filter.Tendsto (fun k ↦ seq k 1) Filter.atTop (nhds (x 1)) :=
      (continuous_apply (1 : Fin 3)).tendsto x |>.comp hlim
    have hsub : Filter.Tendsto (fun k ↦ seq k 1 - (n₀ : ℝ) * Real.sqrt 2) Filter.atTop
        (nhds (x 1 - (n₀ : ℝ) * Real.sqrt 2)) := hseq1.sub tendsto_const_nhds
    refine hsub.congr' ?_
    filter_upwards [hn_ev] with k hk
    rw [hcoord1 k, hk]
    ring
  have hx1_mem : x 1 - (n₀ : ℝ) * Real.sqrt 2 ∈ Set.range (Int.cast : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim1
      (Filter.Eventually.of_forall fun k ↦ ⟨m k, rfl⟩)
  obtain ⟨m₀, hm₀⟩ := hx1_mem
  rw [← hm₀] at hlim1
  have hm_ev : ∀ᶠ k in Filter.atTop, m k = m₀ := by
    have hdist := Metric.tendsto_atTop.mp hlim1 (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop]
    obtain ⟨K, hK⟩ := hdist
    refine ⟨K, fun k hk ↦ ?_⟩
    have hlt := hK k hk
    rw [Real.dist_eq, abs_lt] at hlt
    have h1 : (m k : ℝ) < (m₀ : ℝ) + 1 := by linarith [hlt.2]
    have h2 : (m₀ : ℝ) < (m k : ℝ) + 1 := by linarith [hlt.1]
    have h1' : m k < m₀ + 1 := by exact_mod_cast h1
    have h2' : m₀ < m k + 1 := by exact_mod_cast h2
    omega
  let x₀ : Fin 3 → ℝ :=
    m₀ • (![0, 1, -1] : Fin 3 → ℝ) + n₀ • (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ)
  have hseq_ev : ∀ᶠ k in Filter.atTop, x₀ = seq k := by
    filter_upwards [hm_ev, hn_ev] with k hmk hnk
    rw [hmn k, hmk, hnk]
  have hx_eq : x = x₀ := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hseq_ev)
  rw [hx_eq]
  exact (mem_dim3SharpnessSubgroup_iff x₀).mpr ⟨m₀, n₀, rfl⟩

/-- **Sharpness in dimension `3`**: in `Fin 3 → ℝ` with `dotPairing 3` and the nonnegative
orthant cone `{ x : Fin 3 → ℝ | ∀ i, 0 ≤ x i }`, the closed subgroup
`ℤ • ![0, 1, -1] + ℤ • ![1, √2, -√2]` meets the nonnegative orthant trivially at `{0}`, yet no
element `φ ∈ interior (dualCone (dotPairing 3) { x | ∀ i, 0 ≤ x i })` satisfies
`∀ t : ℝ, t • φ ∈ intDual (dotPairing 3) G`. -/
theorem exists_closed_subgroup_dim3_inter_nonnegOrthant_eq_zero_not_interior :
    ∃ G : AddSubgroup (Fin 3 → ℝ),
      IsClosed (G : Set (Fin 3 → ℝ)) ∧
      (G : Set (Fin 3 → ℝ)) ∩ { x : Fin 3 → ℝ | ∀ i, 0 ≤ x i } = {0} ∧
      ¬ ∃ φ ∈ interior (dualCone (dotPairing 3) { x : Fin 3 → ℝ | ∀ i, 0 ≤ x i } :
          Set (Fin 3 → ℝ)),
        ∀ t : ℝ, t • φ ∈ intDual (dotPairing 3) G := by
  refine ⟨dim3SharpnessSubgroup, isClosed_dim3SharpnessSubgroup, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hx0 ↦ ⟨hx0 ▸ dim3SharpnessSubgroup.zero_mem, fun i ↦ by simp [hx0]⟩⟩
    rintro ⟨hxG, hx_nonneg⟩
    obtain ⟨m, n, rfl⟩ := (mem_dim3SharpnessSubgroup_iff x).mp hxG
    have hcoords := dim3SharpnessSubgroup_coord_eq m n
    have h1 := hx_nonneg 1
    have h2 := hx_nonneg 2
    rw [hcoords.2.1] at h1
    rw [hcoords.2.2] at h2
    have hsum0 : (m : ℝ) + (n : ℝ) * Real.sqrt 2 = 0 := by linarith
    have hn0 : n = 0 := by
      by_contra hn_ne
      have hn_cast : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
      have hsqrt : Real.sqrt 2 = ((-m : ℤ) : ℝ) / (n : ℝ) := by
        rw [Int.cast_neg, eq_div_iff hn_cast]
        linarith
      exact irrational_sqrt_two.ne_rational (-m) n hsqrt
    have hm0 : m = 0 := by
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hsum0
      exact Int.cast_eq_zero.mp hsum0
    simp [hm0, hn0]
  · rintro ⟨φ, hφ_int, hline⟩
    let C₃ : PointedCone ℝ (Fin 3 → ℝ) :=
      { carrier := { x : Fin 3 → ℝ | ∀ i, 0 ≤ x i }
        zero_mem' := fun _ ↦ le_rfl
        add_mem' := fun hx hy i ↦ add_nonneg (hx i) (hy i)
        smul_mem' := fun c _ hx i ↦ mul_nonneg c.2 (hx i) }
    have hC₃_closed : IsClosed (C₃ : Set (Fin 3 → ℝ)) := by
      have heq : (C₃ : Set (Fin 3 → ℝ)) =
          ⋂ i : Fin 3, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' Set.Ici 0 := by
        ext x; simp [C₃]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have hφ_int' :
        φ ∈ interior (dualCone (dotPairing 3) (C₃ : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) :=
      hφ_int
    have hφ_strict : ∀ v ∈ (C₃ : Set (Fin 3 → ℝ)), v ≠ 0 → 0 < dotPairing 3 v φ := by
      rw [interior_dualCone_eq (continuousPerfectPairing_dotPairing 3) hC₃_closed] at hφ_int'
      exact hφ_int'
    have hφ0_pos : 0 < φ 0 := by
      have he0_mem : (Pi.single 0 1 : Fin 3 → ℝ) ∈ (C₃ : Set (Fin 3 → ℝ)) := fun i ↦ by
        simp [Pi.single_apply]
        split_ifs <;> norm_num
      have he0_ne : (Pi.single 0 1 : Fin 3 → ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp at this
      have hpos := hφ_strict (Pi.single 0 1) he0_mem he0_ne
      simpa [dotPairing_apply, Fin.sum_univ_three] using hpos
    have hφ_ann : φ ∈ annihilator (dotPairing 3) (dim3SharpnessSubgroup : Set (Fin 3 → ℝ)) :=
      (forall_smul_mem_intDual_iff_mem_annihilator
        (dotPairing 3) dim3SharpnessSubgroup φ).mp hline
    have hu₁_mem : (![0, 1, -1] : Fin 3 → ℝ) ∈ dim3SharpnessSubgroup :=
      (mem_dim3SharpnessSubgroup_iff _).mpr ⟨1, 0, by simp⟩
    have hu₂_mem : (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ) ∈ dim3SharpnessSubgroup :=
      (mem_dim3SharpnessSubgroup_iff _).mpr ⟨0, 1, by simp⟩
    have hp₁ : dotPairing 3 (![0, 1, -1] : Fin 3 → ℝ) φ = 0 :=
      mem_annihilator_iff.mp hφ_ann _ hu₁_mem
    have hp₂ : dotPairing 3 (![1, Real.sqrt 2, -Real.sqrt 2] : Fin 3 → ℝ) φ = 0 :=
      mem_annihilator_iff.mp hφ_ann _ hu₂_mem
    have hp₁' : φ 1 - φ 2 = 0 := by
      simpa [dotPairing_apply, Fin.sum_univ_three, sub_eq_add_neg] using hp₁
    have hp₂' : φ 0 + Real.sqrt 2 * φ 1 - Real.sqrt 2 * φ 2 = 0 := by
      have h2 : φ 0 + Real.sqrt 2 * φ 1 + -(Real.sqrt 2 * φ 2) = 0 := by
        simpa [dotPairing_apply, Fin.sum_univ_three] using hp₂
      linarith
    have hφ12 : φ 1 = φ 2 := by linarith
    rw [hφ12] at hp₂'
    linarith

/-- **Sharpness in dimension `2` without salience**: in `Fin 2 → ℝ` with `dotPairing 2`, the
closed half-plane cone `C = { x : Fin 2 → ℝ | 0 ≤ x 0 }` is solid and meets `⊥` at `{0}`, yet
`interior (dualCone (dotPairing 2) C) = ∅`, so closed-cone avoidance fails without salience. -/
theorem not_closed_cone_avoidance_dim2_without_salience :
    ∃ C : PointedCone ℝ (Fin 2 → ℝ),
      IsClosed (C : Set (Fin 2 → ℝ)) ∧
      IsSolidCone (C : Set (Fin 2 → ℝ)) ∧
      ((⊥ : AddSubgroup (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (C : Set (Fin 2 → ℝ)) = {0} ∧
      interior (dualCone (dotPairing 2) (C : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ∅ ∧
      ¬ ∃ φ ∈ interior (dualCone (dotPairing 2) (C : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)),
        ∀ t : ℝ, t • φ ∈ intDual (dotPairing 2) (⊥ : AddSubgroup (Fin 2 → ℝ)) := by
  let C : PointedCone ℝ (Fin 2 → ℝ) :=
    { carrier := { x : Fin 2 → ℝ | 0 ≤ x 0 }
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ add_nonneg (α := ℝ) hx hy
      smul_mem' := fun c _ hx ↦ mul_nonneg (α := ℝ) c.2 hx }
  have hC_closed : IsClosed (C : Set (Fin 2 → ℝ)) :=
    isClosed_Ici.preimage (continuous_apply 0)
  have hC_solid : IsSolidCone (C : Set (Fin 2 → ℝ)) := by
    rw [isSolidCone_def, eq_top_iff]
    rintro x -
    let u₁ : Fin 2 → ℝ := ![max (x 0) 0, x 1]
    let u₂ : Fin 2 → ℝ := ![max (-x 0) 0, 0]
    have hu₁C : u₁ ∈ (C : Set (Fin 2 → ℝ)) := le_max_right (x 0) 0
    have hu₂C : u₂ ∈ (C : Set (Fin 2 → ℝ)) := le_max_right (-x 0) 0
    have hx_eq : x = u₁ - u₂ := by
      ext i
      fin_cases i
      · simp only [u₁, u₂, Pi.sub_apply]
        change x 0 = max (x 0) 0 - max (-x 0) 0
        rcases le_total 0 (x 0) with hx0 | hx0
        · rw [max_eq_left hx0, max_eq_right (by linarith)]
          ring
        · rw [max_eq_right hx0, max_eq_left (by linarith)]
          ring
      · simp [u₁, u₂]
    rw [hx_eq]
    exact Submodule.sub_mem _ (Submodule.subset_span hu₁C) (Submodule.subset_span hu₂C)
  have hinter :
      ((⊥ : AddSubgroup (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ∩ (C : Set (Fin 2 → ℝ)) = {0} := by
    ext x
    simp [C]
  have hint_empty :
      interior (dualCone (dotPairing 2) (C : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ hφ
    rw [interior_dualCone_eq (continuousPerfectPairing_dotPairing 2) hC_closed] at hφ
    have hv₁C : (![0, 1] : Fin 2 → ℝ) ∈ (C : Set (Fin 2 → ℝ)) := by simp [C]
    have hv₂C : (![0, -1] : Fin 2 → ℝ) ∈ (C : Set (Fin 2 → ℝ)) := by simp [C]
    have hv₁_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
    have hv₂_ne : (![0, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
    have h1 := hφ ![0, 1] hv₁C hv₁_ne
    have h2 := hφ ![0, -1] hv₂C hv₂_ne
    simp only [dotPairing_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, neg_mul, zero_add] at h1 h2
    linarith
  refine ⟨C, hC_closed, hC_solid, hinter, hint_empty, ?_⟩
  rintro ⟨φ, hφ, _⟩
  rw [hint_empty] at hφ
  exact hφ

end SharpnessCounterexamples

end PaperLib.ConeSubgroup
