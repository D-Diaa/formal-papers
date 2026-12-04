module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Kaplansky
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Kaplansky's Density Theorem and Ultrastrong/Ultraweak Operator Closures

This module establishes strong-operator continuity of `cfc TauCeti.kaplanskyFun` on self-adjoint
operators without norm bounds, Kaplansky's density theorem in the strong and weak operator
topologies (for the self-adjoint unit ball, positive unit ball, positive cone, and closed unit
ball), and equality of the ultrastrong and ultraweak closures of any unital `⋆`-subalgebra
`S : StarSubalgebra ℂ (H →L[ℂ] H)` on a complex Hilbert space `H` with `S''`.

## Main declarations

- `TauCeti.continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun`,
  `TauCeti.toPointwiseConvergenceCLM_cfc_kaplanskyFun_mem_closure`: SOT continuity.
- `StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_*` and
  `StarSubalgebra.closure_image_ofCLM_inter_*`: SOT/WOT Kaplansky density for self-adjoint balls,
  positive balls, positive cones, and unit balls.
- `StarSubalgebra.closure_image_ultrastrongOfCLM`, `StarSubalgebra.closure_image_ultraweakOfCLM`,
  `VonNeumannAlgebra.isClosed_image_ultrastrongOfCLM`, and
  `VonNeumannAlgebra.isClosed_image_ultraweakOfCLM`: USOT/UWT closures and closedness.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the subspace of self-adjoint operators in the strong operator topology `H →Lₚₜ[ℂ] H`, the
continuous functional calculus map `T ↦ cfc kaplanskyFun T` is continuous without any operator-norm
bound. -/
theorem continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun :
    ContinuousOn
      (fun T : H →Lₚₜ[ℂ] H ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (cfc kaplanskyFun (T : H →L[ℂ] H)))
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        (selfAdjoint (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  rintro _ ⟨y, hy, rfl⟩
  refine tendsto_toPointwiseConvergenceCLM_cfc_kaplanskyFun ?_ hy
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  filter_upwards [eventually_mem_nhdsWithin] with T ⟨a, ha, hTa⟩
  exact hTa ▸ ha

/-- If a self-adjoint operator `a` lies in the strong-operator closure of a subset `s` of
self-adjoint operators and `cfc kaplanskyFun` maps `s` into `t`, then `cfc kaplanskyFun a` lies in
the strong-operator closure of `t`. -/
theorem toPointwiseConvergenceCLM_cfc_kaplanskyFun_mem_closure
    {s t : Set (H →L[ℂ] H)} (hs : s ⊆ selfAdjoint (H →L[ℂ] H))
    {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hmem : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H a ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' s))
    (ht : ∀ x ∈ s, cfc kaplanskyFun x ∈ t) :
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (cfc kaplanskyFun a) ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' t) :=
  ((continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun _ ⟨a, ha, rfl⟩).mono
    (Set.image_mono hs)).mem_closure hmem (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ht x hx, rfl⟩)

end TauCeti

namespace StarSubalgebra

private abbrev HTwo (H : Type*) := PiLp 2 (fun _ : Fin 2 ↦ H)

section PreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isClosed_sot_of_wot {s : Set (H →L[ℂ] H)}
    (hs : IsClosed (ContinuousLinearMapWOT.ofCLM '' s)) :
    IsClosed (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' s) := by
  convert hs.preimage ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM using 1
  ext T; obtain ⟨x, rfl⟩ : ∃ x : H →L[ℂ] H,
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H x = T := ⟨T, rfl⟩
  rw [ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image, Set.mem_preimage,
    ContinuousLinearMap.toPointwiseConvergenceCLM_apply,
    ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

private lemma wot_closure_eq_of_sot {s t : Set (H →L[ℂ] H)} (hs : Convex ℝ s)
    (hsot : closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' s) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' t) :
    closure (ContinuousLinearMapWOT.ofCLM '' s) = ContinuousLinearMapWOT.ofCLM '' t := by
  ext A; obtain ⟨x, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
  rw [← hs.toPointwiseConvergenceCLM_mem_closure_image_iff, hsot,
    ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image,
    ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

private lemma scale_inv_norm_add_one_mem_closedBall (x : H →L[ℂ] H) :
    (((‖x‖ + 1)⁻¹ : ℝ) : ℂ) • x ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
  have hr : 0 < ‖x‖ + 1 := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr]
  exact inv_mul_le_one_of_le₀ (by linarith) hr.le

private lemma norm_piLpEntry_le (T : HTwo H →L[ℂ] HTwo H) (i j : Fin 2) :
    ‖T.piLpEntry i j‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun h ↦ ?_
  let v : HTwo H := PiLp.single 2 j h
  calc ‖T.piLpEntry i j h‖ = ‖T v i‖ := by rw [ContinuousLinearMap.piLpEntry_apply]
    _ ≤ ‖T v‖ := PiLp.norm_apply_le (T v) i
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ = ‖T‖ * ‖h‖ := by rw [PiLp.norm_single (p := 2) (β := fun _ : Fin 2 ↦ H) j h]

end PreHilbert

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma coe_adjoin_starSubalgebra (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) =
      (S : Set (H →L[ℂ] H)).centralizer.centralizer :=
  VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset

private lemma smul_mem_centralizer_centralizer (S : StarSubalgebra ℂ (H →L[ℂ] H)) (c : ℂ)
    {x : H →L[ℂ] H} (hx : x ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) :
    c • x ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
  rw [← coe_adjoin_starSubalgebra S] at hx ⊢; exact SMulMemClass.smul_mem c hx

private lemma isClosed_image_ofCLM_selfAdjoint :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (selfAdjoint (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  convert isClosed_eq (X := H →WOT[ℂ] H) continuous_star continuous_id using 1
  ext A; obtain ⟨x, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
  rw [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]
  exact ContinuousLinearMapWOT.ofCLM_injective.eq_iff.symm

private lemma norm_closure_selfAdjoint_closedBall (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    ((S.topologicalClosure : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩
        Metric.closedBall 0 1) ⊆
      closure ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1) := by
  rintro x ⟨⟨hxcl, hxsa⟩, hxball⟩
  rw [StarSubalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hxcl
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hyS, hyx⟩ := hxcl (ε / 2) (half_pos hε)
  let z : H →L[ℂ] H := (2⁻¹ : ℂ) • (y + star y)
  have hzS : z ∈ S := SMulMemClass.smul_mem _ (add_mem hyS (star_mem hyS))
  have hzsa : IsSelfAdjoint z :=
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (2⁻¹ : ℂ)).smul (.add_star_self y)
  have hzx : ‖z - x‖ < ε / 2 := by
    have hrew : z - x = (2⁻¹ : ℂ) • ((y - x) + star (y - x)) := by
      simp only [z, star_sub, hxsa.star_eq]; module
    rw [hrew, norm_smul, (by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
    have hadd : ‖(y - x) + star (y - x)‖ ≤ ‖y - x‖ + ‖y - x‖ :=
      (norm_add_le _ _).trans (by rw [norm_star])
    rw [dist_eq_norm, norm_sub_rev] at hyx; linarith
  let r : ℝ := max 1 ‖z‖; have hrpos : 0 < r := zero_lt_one.trans_le (le_max_left 1 ‖z‖)
  let w : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • z
  refine ⟨w, ⟨⟨SMulMemClass.smul_mem _ hzS, (IsSelfAdjoint.all (r⁻¹ : ℝ)).smul hzsa⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hrpos]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 ‖z‖) hrpos.le
  · rw [dist_eq_norm]
    have hwz : ‖w - z‖ ≤ ‖z - x‖ := by
      by_cases hz1 : ‖z‖ ≤ 1
      · simp [w, max_eq_left hz1, r, norm_nonneg]
      · push Not at hz1
        have hsub : w - z = (((‖z‖⁻¹ - 1 : ℝ) : ℂ)) • z := by
          simp only [w, max_eq_right hz1.le, r, Complex.ofReal_sub, Complex.ofReal_one,
            sub_smul, one_smul]
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hz1.le)), neg_sub, sub_mul,
          one_mul, inv_mul_cancel₀ (by positivity)]
        rw [Metric.mem_closedBall, dist_zero_right] at hxball
        linarith [norm_sub_norm_le z x]
    have hwx : ‖x - w‖ ≤ ‖w - z‖ + ‖z - x‖ := by
      rw [norm_sub_rev]; exact norm_sub_le_norm_sub_add_norm_sub w z x
    linarith

/-- **Kaplansky's density theorem (self-adjoint contractions, SOT).** The strong-operator closure of
the self-adjoint unit ball of `S` equals the self-adjoint unit ball of `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ selfAdjoint (H →L[ℂ] H) ∩
          Metric.closedBall 0 1) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hcl : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ selfAdjoint (H →L[ℂ] H) ∩
        Metric.closedBall 0 1)) := by
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective,
      Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact ((S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
      isClosed_image_ofCLM_selfAdjoint).inter
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) 1).isClosed
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono (Set.inter_subset_inter_left _
    (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer)))
    (isClosed_sot_of_wot hcl)) ?_
  rintro _ ⟨b, ⟨⟨hb_cc, hb_sa⟩, hb_ball⟩, rfl⟩
  let A := S.topologicalClosure
  have : IsClosed (A : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure _
  have hcentA : (A : Set (H →L[ℂ] H)).centralizer = (S : Set (H →L[ℂ] H)).centralizer :=
    Set.Subset.antisymm (Set.centralizer_subset S.le_topologicalClosure) fun y hy x hx ↦
      closure_minimal (fun s hs ↦ hy s hs)
        (isClosed_eq (continuous_mul_const y) (continuous_const_mul y))
        (by rwa [StarSubalgebra.topologicalClosure_coe] at hx)
  let a : H →L[ℂ] H := cfc TauCeti.kaplanskyFunInv b
  have ha_mem : a ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    rw [← coe_adjoin_starSubalgebra S] at hb_cc ⊢
    exact cfc_mem (𝕜' := ℂ) TauCeti.kaplanskyFunInv hb_cc
  have ha_sa : IsSelfAdjoint a := cfc_predicate TauCeti.kaplanskyFunInv b
  have ha_A : q a ∈ closure (q '' ((A : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H))) := by
    rw [A.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint, hcentA]
    exact ⟨a, ⟨ha_mem, ha_sa⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hb_ball
  have hb_A : q b ∈ closure (q ''
      ((A : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) := by
    rw [← hb_sa.cfc_kaplanskyFun_cfc_kaplanskyFunInv hb_ball]
    refine TauCeti.toPointwiseConvergenceCLM_cfc_kaplanskyFun_mem_closure Set.inter_subset_right
      ha_sa ha_A fun x ⟨hxA, _⟩ ↦ ⟨⟨cfc_mem (𝕜' := ℂ) TauCeti.kaplanskyFun hxA,
        cfc_predicate TauCeti.kaplanskyFun x⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact TauCeti.norm_cfc_kaplanskyFun_le x
  exact closure_minimal ((Set.image_mono (norm_closure_selfAdjoint_closedBall S)).trans
    (image_closure_subset_closure_image q.continuous)) isClosed_closure hb_A

/-- **Kaplansky's density theorem (self-adjoint contractions, WOT).** The weak-operator closure of
the self-adjoint unit ball of `S` equals the self-adjoint unit ball of `S''`. -/
theorem closure_image_ofCLM_inter_selfAdjoint_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ selfAdjoint (H →L[ℂ] H) ∩
          Metric.closedBall 0 1) :=
  wot_closure_eq_of_sot
    (((S.toSubalgebra.toSubmodule.restrictScalars ℝ).convex.inter
      (selfAdjoint.submodule ℝ (H →L[ℂ] H)).convex).inter (convex_closedBall 0 1))
    S.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall

/-- **Kaplansky's density theorem (positive contractions, SOT).** The strong-operator closure of
the positive contractions in `S` equals the set of positive contractions in `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_nonneg_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hcl : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1)) := by
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective,
      Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact ((S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
      (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici (a := (0 : H →L[ℂ] H)))).inter
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) 1).isClosed
  refine Set.Subset.antisymm (closure_minimal (Set.image_mono (Set.inter_subset_inter_left _
    (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer)))
    (isClosed_sot_of_wot hcl)) ?_
  rintro _ ⟨b, ⟨⟨hb_cc, hb_pos⟩, hb_ball⟩, rfl⟩
  let c : H →L[ℂ] H := CFC.sqrt b
  have hc_cc : c ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
    rw [← coe_adjoin_starSubalgebra S, SetLike.mem_coe] at hb_cc ⊢
    change CFC.sqrt b ∈ VonNeumannAlgebra.adjoin (S : Set (H →L[ℂ] H))
    rw [CFC.sqrt_eq_real_sqrt b hb_pos, cfcₙ_eq_cfc]
    exact cfc_mem (𝕜' := ℂ) Real.sqrt hb_cc
  have hc_sa : IsSelfAdjoint c :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg b)).isSelfAdjoint
  have hcb : c * c = b := CFC.sqrt_mul_sqrt_self b hb_pos
  have hc_ball : c ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hb_ball ⊢
    have hsq : ‖c‖ ^ 2 ≤ 1 := by rwa [← hc_sa.norm_mul_self, hcb]
    nlinarith [norm_nonneg c]
  have hc_mem : q c ∈ closure (q ''
      ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall]
    exact ⟨c, ⟨⟨hc_cc, hc_sa⟩, hc_ball⟩, rfl⟩
  have hsq_cont : ContinuousOn
      (fun T : H →Lₚₜ[ℂ] H ↦ q (ContinuousLinearMap.comp (T : H →L[ℂ] H) (T : H →L[ℂ] H)))
      (q '' Metric.closedBall (0 : H →L[ℂ] H) 1) :=
    ContinuousLinearMap.continuousOn_pointwise_comp_of_norm_le continuousOn_id continuousOn_id
      (C := 1) (by rintro _ ⟨x, hx, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hx)
  rw [← hcb]
  refine ((hsq_cont _ ⟨c, hc_ball, rfl⟩).mono (Set.image_mono Set.inter_subset_right)).mem_closure
    hc_mem ?_
  rintro _ ⟨x, ⟨⟨hxS, hxsa⟩, hxball⟩, rfl⟩
  refine ⟨x * x, ⟨⟨S.mul_mem hxS hxS, ?_⟩, ?_⟩, rfl⟩
  · have hxs : star x * x = x * x := by rw [hxsa.star_eq]
    rw [Set.mem_ofPred_eq, ← hxs]; exact star_mul_self_nonneg x
  · rw [Metric.mem_closedBall, dist_zero_right] at hxball ⊢
    exact (norm_mul_le x x).trans (by nlinarith [norm_nonneg x])

/-- **Kaplansky's density theorem (positive contractions, WOT).** The weak-operator closure of the
positive contractions in `S` equals the set of positive contractions in `S''`. -/
theorem closure_image_ofCLM_inter_nonneg_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1) :=
  wot_closure_eq_of_sot
    (((S.toSubalgebra.toSubmodule.restrictScalars ℝ).convex.inter
      (convex_Ici (0 : H →L[ℂ] H))).inter (convex_closedBall 0 1))
    S.closure_image_toPointwiseConvergenceCLM_inter_nonneg_inter_closedBall

/-- **Kaplansky's density theorem (positive cone, SOT).** The strong-operator closure of the
positive cone of `S` equals the positive cone of `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_nonneg
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x})) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x}) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hcl : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x})) := by
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact (S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
      (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici (a := (0 : H →L[ℂ] H)))
  refine Set.Subset.antisymm (closure_minimal
    (Set.image_mono (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer))
    (isClosed_sot_of_wot hcl)) ?_
  rintro _ ⟨b, ⟨hb_cc, hb_pos⟩, rfl⟩
  let r : ℝ := ‖b‖ + 1; have hr_pos : 0 < r := by positivity
  let b' : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • b
  have hb'_mem : q b' ∈ closure (q ''
      ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x} ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_nonneg_inter_closedBall]
    exact ⟨b', ⟨⟨smul_mem_centralizer_centralizer S _ hb_cc,
      by simpa [b', Complex.coe_smul] using smul_nonneg (inv_nonneg.mpr hr_pos.le) hb_pos⟩,
      scale_inv_norm_add_one_mem_closedBall b⟩, rfl⟩
  have hrb : (r : ℂ) • q b' = q b := by
    rw [← q.map_smul]
    simp only [b', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_smul]
  rw [← hrb]
  refine map_mem_closure (f := fun T : H →Lₚₜ[ℂ] H ↦ (r : ℂ) • T)
    (continuous_const_smul (r : ℂ)) hb'_mem ?_
  rintro _ ⟨x, ⟨⟨hxS, hxpos⟩, _⟩, rfl⟩
  exact ⟨(r : ℂ) • x, ⟨SMulMemClass.smul_mem _ hxS,
    by simpa [Complex.coe_smul] using smul_nonneg hr_pos.le hxpos⟩,
    (q.map_smul (r : ℂ) x).symm⟩

/-- **Kaplansky's density theorem (positive cone, WOT).** The weak-operator closure of the positive
cone of `S` equals the positive cone of `S''`. -/
theorem closure_image_ofCLM_inter_nonneg (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x})) =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x}) :=
  wot_closure_eq_of_sot
    ((S.toSubalgebra.toSubmodule.restrictScalars ℝ).convex.inter (convex_Ici (0 : H →L[ℂ] H)))
    S.closure_image_toPointwiseConvergenceCLM_inter_nonneg

/-! #### $2 \times 2$ Amplification for General Contractions -/

private lemma piLpEntry_one_mem (S : StarSubalgebra ℂ (H →L[ℂ] H)) (i j : Fin 2) :
    (1 : HTwo H →L[ℂ] HTwo H).piLpEntry i j ∈ S := by
  have hone : (1 : HTwo H →L[ℂ] HTwo H).piLpEntry i j = if i = j then 1 else 0 := by
    simp
  rw [hone]; split_ifs; exacts [S.one_mem, S.zero_mem]

private noncomputable def matrixTwoStarSubalgebra (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (HTwo H →L[ℂ] HTwo H) where
  carrier := {T : HTwo H →L[ℂ] HTwo H | ∀ i j : Fin 2, T.piLpEntry i j ∈ S}
  mul_mem' {T U} hT hU i j := by
    have hmul : (T * U).piLpEntry i j = ∑ k : Fin 2, T.piLpEntry i k * U.piLpEntry k j := by
      ext h; rw [ContinuousLinearMap.piLpEntry_apply, mul_apply_eq_comp, T.apply_eq_sum_piLpEntry,
        sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_apply_eq_comp, U.piLpEntry_apply]
    rw [hmul]; exact sum_mem fun k _ ↦ S.mul_mem (hT i k) (hU k j)
  one_mem' := piLpEntry_one_mem S
  add_mem' {T U} hT hU i j := by
    rw [(by ext h; simp : (T + U).piLpEntry i j = T.piLpEntry i j + U.piLpEntry i j)]
    exact S.add_mem (hT i j) (hU i j)
  zero_mem' i j := by
    rw [(by ext h; simp : (0 : HTwo H →L[ℂ] HTwo H).piLpEntry i j = 0)]; exact S.zero_mem
  algebraMap_mem' c i j := by
    rw [Algebra.algebraMap_eq_smul_one,
      (by ext h; by_cases hij : i = j <;> simp [hij] :
        (c • (1 : HTwo H →L[ℂ] HTwo H)).piLpEntry i j =
          c • (1 : HTwo H →L[ℂ] HTwo H).piLpEntry i j)]
    exact SMulMemClass.smul_mem c (piLpEntry_one_mem S i j)
  star_mem' {T} hT i j := by
    rw [ContinuousLinearMap.piLpEntry_star]; exact star_mem (hT j i)

private noncomputable def matrixTwoUnit (i₀ j₀ : Fin 2) : HTwo H →L[ℂ] HTwo H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ H) i₀ ∘L PiLp.proj 2 (fun _ : Fin 2 ↦ H) j₀

private lemma matrixTwoUnit_mem (S : StarSubalgebra ℂ (H →L[ℂ] H)) (i₀ j₀ : Fin 2) :
    matrixTwoUnit (H := H) i₀ j₀ ∈ matrixTwoStarSubalgebra S := by
  intro i j
  have hent : (matrixTwoUnit (H := H) i₀ j₀).piLpEntry i j =
      if i = i₀ ∧ j = j₀ then 1 else 0 := by
    ext h; rw [ContinuousLinearMap.piLpEntry_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [matrixTwoUnit, hi, hj]
  rw [hent]; split_ifs; exacts [S.one_mem, S.zero_mem]

private noncomputable def offDiagTwo (b : H →L[ℂ] H) : HTwo H →L[ℂ] HTwo H :=
  PiLp.diagStarAlgHom ℂ H (Fin 2) b * matrixTwoUnit 0 1 +
    star (PiLp.diagStarAlgHom ℂ H (Fin 2) b * matrixTwoUnit 0 1)

private lemma offDiagTwo_apply (b : H →L[ℂ] H) (w : HTwo H) :
    offDiagTwo b w 0 = b (w 1) ∧ offDiagTwo b w 1 = (star b) (w 0) := by
  have hstar : star (matrixTwoUnit (H := H) 0 1) = matrixTwoUnit 1 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v; simp [matrixTwoUnit, PiLp.inner_apply, Fin.sum_univ_two]
  have hmul : star (PiLp.diagStarAlgHom ℂ H (Fin 2) b * matrixTwoUnit 0 1) =
      matrixTwoUnit 1 0 * PiLp.diagStarAlgHom ℂ H (Fin 2) (star b) := by
    rw [star_mul, hstar, ← map_star]
  rw [offDiagTwo, hmul]; simp [matrixTwoUnit, mul_apply_eq_comp]

private lemma norm_offDiagTwo_le_one {b : H →L[ℂ] H} (hb : ‖b‖ ≤ 1) : ‖offDiagTwo b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
    (offDiagTwo_apply b w).1, (offDiagTwo_apply b w).2]
  have h1 : ‖b (w 1)‖ ≤ ‖w 1‖ := (b.le_of_opNorm_le hb (w 1)).trans_eq (one_mul _)
  have h2 : ‖(star b) (w 0)‖ ≤ ‖w 0‖ :=
    ((star b).le_of_opNorm_le (by rwa [norm_star]) (w 0)).trans_eq (one_mul _)
  nlinarith [sq_le_sq₀ (norm_nonneg (b (w 1))) (norm_nonneg (w 1)) |>.mpr h1,
    sq_le_sq₀ (norm_nonneg ((star b) (w 0))) (norm_nonneg (w 0)) |>.mpr h2]

private lemma offDiagTwo_mem_centralizer_centralizer {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    {b : H →L[ℂ] H} (hb : b ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) :
    offDiagTwo b ∈
      (matrixTwoStarSubalgebra S : Set (HTwo H →L[ℂ] HTwo H)).centralizer.centralizer := by
  let M₂ := matrixTwoStarSubalgebra S
  have hdiag_cc : PiLp.diagStarAlgHom ℂ H (Fin 2) b ∈
      (M₂ : Set (HTwo H →L[ℂ] HTwo H)).centralizer.centralizer := by
    intro T hT
    have hent (i j : Fin 2) : T.piLpEntry i j ∈ (S : Set (H →L[ℂ] H)).centralizer := fun s hs ↦ by
      have hds : PiLp.diagStarAlgHom ℂ H (Fin 2) s ∈ M₂ := fun p q ↦ by
        rw [ContinuousLinearMap.piLpEntry_diagStarAlgHom]; split_ifs; exacts [hs, S.zero_mem]
      ext h
      simpa [mul_apply_eq_comp] using congrArg (fun w : HTwo H ↦ w i)
        (DFunLike.congr_fun (hT _ hds) (PiLp.single 2 j h))
    ext w i
    simp only [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply]
    rw [T.apply_eq_sum_piLpEntry, T.apply_eq_sum_piLpEntry, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [PiLp.diagStarAlgHom_apply] using DFunLike.congr_fun (hb _ (hent i j)) (w j)
  have hE01 : matrixTwoUnit (H := H) 0 1 ∈
      (M₂ : Set (HTwo H →L[ℂ] HTwo H)).centralizer.centralizer :=
    Set.subset_centralizer_centralizer (matrixTwoUnit_mem S 0 1)
  rw [← coe_adjoin_starSubalgebra M₂] at hdiag_cc hE01 ⊢
  exact add_mem (mul_mem hdiag_cc hE01) (star_mem (mul_mem hdiag_cc hE01))

/-- **Kaplansky's density theorem (unit ball, SOT).** The strong-operator closure of the closed
unit ball of `S` equals the closed unit ball of `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ Metric.closedBall 0 1) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  let q₂ := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (HTwo H) (HTwo H)
  have hcl : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ Metric.closedBall 0 1)) := by
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact (S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
      (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) 1).isClosed
  refine Set.Subset.antisymm (closure_minimal
    (Set.image_mono (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer))
    (isClosed_sot_of_wot hcl)) ?_
  rintro _ ⟨b, ⟨hb_cc, hb_ball⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hb_ball
  let M₂ := matrixTwoStarSubalgebra S
  have hB_mem : q₂ (offDiagTwo b) ∈ closure (q₂ '' ((M₂ : Set (HTwo H →L[ℂ] HTwo H)) ∩
      selfAdjoint (HTwo H →L[ℂ] HTwo H) ∩ Metric.closedBall 0 1)) := by
    rw [M₂.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall]
    refine ⟨offDiagTwo b, ⟨⟨offDiagTwo_mem_centralizer_centralizer hb_cc,
      .add_star_self _⟩, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_offDiagTwo_le_one hb_ball
  let f : (HTwo H →Lₚₜ[ℂ] HTwo H) → (H →Lₚₜ[ℂ] H) :=
    fun T ↦ q ((T : HTwo H →L[ℂ] HTwo H).piLpEntry 0 1)
  have hf_cont : Continuous f := by
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun h ↦ ?_
    refine ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ H) 0).continuous.comp
      (continuous_eval_const (PiLp.single (β := fun _ : Fin 2 ↦ H) 2 1 h))).congr fun T ↦ ?_
    change (T : HTwo H →L[ℂ] HTwo H) (PiLp.single 2 1 h) 0 =
      ((T : HTwo H →L[ℂ] HTwo H).piLpEntry 0 1) h
    exact ((T : HTwo H →L[ℂ] HTwo H).piLpEntry_apply 0 1 h).symm
  have hB01 : f (q₂ (offDiagTwo b)) = q b := by
    ext h; change ((offDiagTwo b).piLpEntry 0 1) h = b h
    rw [ContinuousLinearMap.piLpEntry_apply, (offDiagTwo_apply b _).1, PiLp.single_eq_same]
  rw [← hB01]
  refine map_mem_closure (f := f) hf_cont hB_mem ?_
  rintro _ ⟨T, ⟨⟨hTS, _⟩, hTball⟩, rfl⟩
  refine ⟨T.piLpEntry 0 1, ⟨hTS 0 1, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hTball ⊢
  exact (norm_piLpEntry_le T 0 1).trans hTball

/-- **Kaplansky's density theorem (unit ball, WOT).** The weak-operator closure of the closed unit
ball of `S` equals the closed unit ball of `S''`. -/
theorem closure_image_ofCLM_inter_closedBall (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ Metric.closedBall 0 1) :=
  wot_closure_eq_of_sot
    ((S.toSubalgebra.toSubmodule.restrictScalars ℝ).convex.inter (convex_closedBall 0 1))
    S.closure_image_toPointwiseConvergenceCLM_inter_closedBall

/-! #### Ultrastrong and Ultraweak Closures -/

private lemma isClosed_image_ultraweakOfCLM_centralizer (s : Set (H →L[ℂ] H)) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' s.centralizer) := by
  convert (s.isClosed_image_ofCLM_centralizer).preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT using 1
  ext ⟨x⟩; simp [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

private lemma isClosed_image_ultrastrongOfCLM_centralizer (s : Set (H →L[ℂ] H)) :
    IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' s.centralizer) := by
  convert (isClosed_image_ultraweakOfCLM_centralizer s).preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_ofUltrastrong using 1
  ext ⟨x⟩; simp

/-- The ultrastrong closure of a unital `⋆`-subalgebra `S` of bounded operators on `H` equals its
double commutant `S''`. -/
theorem closure_image_ultrastrongOfCLM (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (S : Set (H →L[ℂ] H))) =
      TauCeti.ContinuousLinearMapUltrastrong.ofCLM ''
        (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  let u := TauCeti.ContinuousLinearMapUltrastrong.ofCLM (𝕜 := ℂ) (E := H) (F := H)
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono Set.subset_centralizer_centralizer)
      (isClosed_image_ultrastrongOfCLM_centralizer _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  let r : ℝ := ‖x‖ + 1; have hr_pos : 0 < r := by positivity
  let b : H →L[ℂ] H := ((r⁻¹ : ℝ) : ℂ) • x
  have hb_ball : b ∈ Metric.closedBall (0 : H →L[ℂ] H) 1 := scale_inv_norm_add_one_mem_closedBall x
  have hb_sot : q b ∈ closure (q '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨b, ⟨smul_mem_centralizer_centralizer S _ hx, hb_ball⟩, rfl⟩
  let B_us : Set (TauCeti.ContinuousLinearMapUltrastrong ℂ H H) :=
    u '' Metric.closedBall (0 : H →L[ℂ] H) 1
  have hind : IsInducing (B_us.domRestrict fun A ↦ q A.toCLM) :=
    TauCeti.ContinuousLinearMapUltrastrong.isInducing_restrict_toPointwiseConvergenceCLM (C := 1)
      (by rintro _ ⟨a, ha, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at ha)
  let K : Set B_us := {A : B_us | A.1.toCLM ∈ (S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1}
  have hfK : (B_us.domRestrict fun A ↦ q A.toCLM) '' K =
      q '' ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1) := by
    ext T; constructor
    · rintro ⟨⟨⟨a⟩, _⟩, haK, rfl⟩; exact ⟨a, haK, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨u a, ⟨a, ha.2, rfl⟩⟩, ha, rfl⟩
  have hb_sub : (⟨u b, ⟨b, hb_ball, rfl⟩⟩ : B_us) ∈ closure K := by
    rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage, hfK]; exact hb_sot
  have hb_us : u b ∈ closure (u '' (S : Set (H →L[ℂ] H))) :=
    map_mem_closure (f := (Subtype.val : B_us → TauCeti.ContinuousLinearMapUltrastrong ℂ H H))
      continuous_subtype_val hb_sub fun A (hA : A ∈ K) ↦ ⟨A.1.toCLM, hA.1, rfl⟩
  have hrx : (r : ℂ) • u b = u x := by
    ext : 1
    simp only [u, TauCeti.ContinuousLinearMapUltrastrong.toCLM_smul, b, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
  change u x ∈ closure (u '' (S : Set (H →L[ℂ] H)))
  rw [← hrx]
  refine map_mem_closure (f := fun A : TauCeti.ContinuousLinearMapUltrastrong ℂ H H ↦ (r : ℂ) • A)
    (continuous_const_smul (r : ℂ)) hb_us ?_
  rintro _ ⟨s, hs, rfl⟩; exact ⟨(r : ℂ) • s, SMulMemClass.smul_mem _ hs, rfl⟩

/-- The ultraweak closure of a unital `⋆`-subalgebra `S` of bounded operators on `H` equals its
double commutant `S''`. -/
theorem closure_image_ultraweakOfCLM (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (S : Set (H →L[ℂ] H))) =
      TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono Set.subset_centralizer_centralizer)
      (isClosed_image_ultraweakOfCLM_centralizer _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_us : TauCeti.ContinuousLinearMapUltrastrong.ofCLM x ∈
      closure (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (S : Set (H →L[ℂ] H))) := by
    rw [S.closure_image_ultrastrongOfCLM]; exact ⟨x, hx, rfl⟩
  exact map_mem_closure
    (f := fun A : TauCeti.ContinuousLinearMapUltrastrong ℂ H H ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM A.toCLM)
    TauCeti.ContinuousLinearMapUltraweak.continuous_ofUltrastrong hx_us
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩)

/-- A unital `⋆`-subalgebra of bounded operators on `H` equals its double commutant if and only if
it is closed in the ultrastrong operator topology. -/
theorem double_commutant_iff_isClosed_image_ultrastrongOfCLM
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (S : Set (H →L[ℂ] H)).centralizer.centralizer = S ↔
      IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (S : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, S.closure_image_ultrastrongOfCLM]
  have hinj :=
    (TauCeti.ContinuousLinearMapUltrastrong.equiv (𝕜 := ℂ) (E := H) (F := H)).symm.injective
  exact (Set.image_injective.mpr hinj).eq_iff.symm

/-- A unital `⋆`-subalgebra of bounded operators on `H` equals its double commutant if and only if
it is closed in the ultraweak operator topology. -/
theorem double_commutant_iff_isClosed_image_ultraweakOfCLM
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (S : Set (H →L[ℂ] H)).centralizer.centralizer = S ↔
      IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (S : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, S.closure_image_ultraweakOfCLM]
  have hinj :=
    (TauCeti.ContinuousLinearMapUltraweak.equiv (𝕜 := ℂ) (E := H) (F := H)).symm.injective
  exact (Set.image_injective.mpr hinj).eq_iff.symm

end Hilbert

end StarSubalgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every concrete von Neumann algebra is closed in the ultrastrong operator topology. -/
theorem isClosed_image_ultrastrongOfCLM (M : VonNeumannAlgebra H) :
    IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, ← M.coe_toStarSubalgebra,
    M.toStarSubalgebra.closure_image_ultrastrongOfCLM, coe_toStarSubalgebra,
    M.centralizer_centralizer]

/-- Every concrete von Neumann algebra is closed in the ultraweak operator topology. -/
theorem isClosed_image_ultraweakOfCLM (M : VonNeumannAlgebra H) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, ← M.coe_toStarSubalgebra,
    M.toStarSubalgebra.closure_image_ultraweakOfCLM, coe_toStarSubalgebra,
    M.centralizer_centralizer]

end VonNeumannAlgebra
