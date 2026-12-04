/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import PaperLib.Probability.Concentration.TorusLogSobolev.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Probability.Density

/-!
# Weak Gradients and Heat Semigroup Smoothing on the Euclidean Torus

This module defines weak gradients `HasTorusWeakGrad` and the heat semigroup
`euclideanTorusHeatSemigroup` on `Dynamics.EuclideanTorus d`, establishing:

1. **Weak gradients**: `HasTorusWeakGrad u g` for `u ∈ L¹(euclideanTorusHaar d)` and
   `g ∈ L²(euclideanTorusHaar d)` satisfying integration by parts against all `C¹` vector fields
   `X`, together with `HasTorusWeakGrad.of_isTorusContDiff`.
2. **Periodic heat-kernel representation and $C^\infty$ smoothing**:
   `euclideanTorusHeatSemigroup t f` via convolution with `TauCeti.heatKernel t`, representation via
   `UnitAddTorus.torusHeatKernel`, and `isTorusContDiff_euclideanTorusHeatSemigroup`
   (`IsTorusContDiff ∞` for integrable `f` and `t > 0`).
3. **Approximate identity, maximum principle, and mass conservation**:
   `tendstoUniformly_euclideanTorusHeatSemigroup`, `norm_euclideanTorusHeatSemigroup_le`,
   `euclideanTorusHeatSemigroup_le_of_le`, `euclideanTorusHeatSemigroup_mem_Icc`,
   `pos_euclideanTorusHeatSemigroup_of_pos_le`, and `integral_euclideanTorusHeatSemigroup`.
4. **Weak-gradient commutation and $L^2$ convergence**:
   `torusGrad_euclideanTorusHeatSemigroup_eq` and
   `tendsto_integral_norm_sq_torusGrad_euclideanTorusHeatSemigroup_sub` as `t → 0⁺`.

## Main declarations

* `PaperLib.ProbabilityTheory.HasTorusWeakGrad`, `PaperLib.ProbabilityTheory.hasTorusWeakGrad_def`,
  `PaperLib.ProbabilityTheory.hasTorusWeakGrad_iff`,
  `PaperLib.ProbabilityTheory.HasTorusWeakGrad.of_isTorusContDiff`.
* `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup`,
  `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup_def`,
  `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup_mk`,
  `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_euclideanTorusHeatSemigroup`,
  `PaperLib.ProbabilityTheory.tendstoUniformly_euclideanTorusHeatSemigroup`,
  `PaperLib.ProbabilityTheory.norm_euclideanTorusHeatSemigroup_le`,
  `PaperLib.ProbabilityTheory.le_euclideanTorusHeatSemigroup_of_le`,
  `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup_le_of_le`,
  `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup_mem_Icc`,
  `PaperLib.ProbabilityTheory.pos_euclideanTorusHeatSemigroup_of_pos_le`,
  `PaperLib.ProbabilityTheory.integral_euclideanTorusHeatSemigroup`,
  `PaperLib.ProbabilityTheory.torusGrad_euclideanTorusHeatSemigroup_eq`,
  `PaperLib.ProbabilityTheory.tendsto_integral_norm_sq_torusGrad_euclideanTorusHeatSemigroup_sub`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

variable {d : ℕ}

/-- A function `u : Dynamics.EuclideanTorus d → ℝ` has weak gradient
`g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)` if `u ∈ L¹(euclideanTorusHaar d)`,
`g ∈ L²(euclideanTorusHaar d)`, and `∫ u · div X dμ = -∫ ⟪g, X⟫ dμ` for all `C¹` vector fields
`X`. -/
@[expose] def HasTorusWeakGrad (u : Dynamics.EuclideanTorus d → ℝ)
    (g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)) : Prop :=
  Integrable u (euclideanTorusHaar d) ∧ MemLp g 2 (euclideanTorusHaar d) ∧
    ∀ X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d), IsTorusContDiff 1 X →
      ∫ z, u z * torusDiv X z ∂euclideanTorusHaar d =
        -∫ z, inner ℝ (g z) (X z) ∂euclideanTorusHaar d

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasTorusWeakGrad`. -/
lemma hasTorusWeakGrad_def (u : Dynamics.EuclideanTorus d → ℝ)
    (g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)) :
    HasTorusWeakGrad u g =
      (Integrable u (euclideanTorusHaar d) ∧ MemLp g 2 (euclideanTorusHaar d) ∧
        ∀ X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d), IsTorusContDiff 1 X →
          ∫ z, u z * torusDiv X z ∂euclideanTorusHaar d =
            -∫ z, inner ℝ (g z) (X z) ∂euclideanTorusHaar d) := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.HasTorusWeakGrad`. -/
lemma hasTorusWeakGrad_iff (u : Dynamics.EuclideanTorus d → ℝ)
    (g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)) :
    HasTorusWeakGrad u g ↔
      Integrable u (euclideanTorusHaar d) ∧ MemLp g 2 (euclideanTorusHaar d) ∧
        ∀ X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d), IsTorusContDiff 1 X →
          ∫ z, u z * torusDiv X z ∂euclideanTorusHaar d =
            -∫ z, inner ℝ (g z) (X z) ∂euclideanTorusHaar d := Iff.rfl

/-- Every `C¹` function on `Dynamics.EuclideanTorus d` has weak gradient equal to `torusGrad u`. -/
theorem HasTorusWeakGrad.of_isTorusContDiff {u : Dynamics.EuclideanTorus d → ℝ}
    (hu : IsTorusContDiff 1 u) : HasTorusWeakGrad u (torusGrad u) :=
  ⟨hu.integrable_euclideanTorusHaar,
    (continuous_torusGrad hu).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ hX ↦ integral_mul_torusDiv_eq_neg_integral_inner_torusGrad hu hX⟩

/-- The heat semigroup on `Dynamics.EuclideanTorus d`, defined via Euclidean convolution with
`TauCeti.heatKernel t`. -/
@[expose]
def euclideanTorusHeatSemigroup (t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E)
    (z : Dynamics.EuclideanTorus d) : E :=
  (TauCeti.heatKernel t ⋆ (f ∘ Dynamics.euclideanTorusMk d)) (Quotient.out z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup`. -/
lemma euclideanTorusHeatSemigroup_def (t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E)
    (z : Dynamics.EuclideanTorus d) :
    euclideanTorusHeatSemigroup t f z =
      (TauCeti.heatKernel t ⋆ (f ∘ Dynamics.euclideanTorusMk d)) (Quotient.out z) := rfl

private lemma quotientOut_sub_mem_lattice (x : EuclideanSpace ℝ (Fin d)) :
    Quotient.out (Dynamics.euclideanTorusMk d x) - x ∈ Dynamics.euclideanIntLattice d :=
  Dynamics.euclideanTorusMk_eq_iff.mp (Quotient.out_eq (Dynamics.euclideanTorusMk d x))

/-- Unconditional lift evaluation for `PaperLib.ProbabilityTheory.euclideanTorusHeatSemigroup`. -/
@[simp, grind =]
theorem euclideanTorusHeatSemigroup_mk (t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanTorusHeatSemigroup t f (Dynamics.euclideanTorusMk d x) =
      (TauCeti.heatKernel t ⋆ (f ∘ Dynamics.euclideanTorusMk d)) x := by
  let c := Quotient.out (Dynamics.euclideanTorusMk d x) - x
  have hper := periodic_comp_euclideanTorusMk f (quotientOut_sub_mem_lattice x)
  have hxc : x + c = Quotient.out (Dynamics.euclideanTorusMk d x) := by dsimp [c]; abel
  rw [euclideanTorusHeatSemigroup_def, ← hxc, convolution_def, convolution_def]
  congr 1 with y
  have hsub : x + c - y = (x - y) + c := by abel
  simp only [ContinuousLinearMap.lsmul_apply, hsub]
  change TauCeti.heatKernel t y • (f ∘ Dynamics.euclideanTorusMk d) (x - y + c) =
    TauCeti.heatKernel t y • (f ∘ Dynamics.euclideanTorusMk d) (x - y)
  rw [hper (x - y)]

private abbrev torusHeatKernelEuc (d : ℕ) (t : ℝ) (z : Dynamics.EuclideanTorus d) : ℝ :=
  UnitAddTorus.torusHeatKernel d t (Dynamics.euclideanTorusHomeomorphUnitAddTorus d z)

private lemma continuous_torusHeatKernelEuc (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernelEuc d t) :=
  (UnitAddTorus.continuous_torusHeatKernel ht).comp
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).continuous

private lemma torusHeatKernelEuc_pos {t : ℝ} (ht : 0 < t) (z : Dynamics.EuclideanTorus d) :
    0 < torusHeatKernelEuc d t z :=
  UnitAddTorus.torusHeatKernel_pos ht _

private lemma integral_torusHeatKernelEuc (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ z, torusHeatKernelEuc d t z ∂euclideanTorusHaar d = 1 := by
  let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
  change ∫ z, UnitAddTorus.torusHeatKernel d t (e.toMeasurableEquiv z) ∂euclideanTorusHaar d = 1
  rw [(measurePreserving_euclideanTorusHomeomorphUnitAddTorus d).integral_comp'
    (f := e.toMeasurableEquiv) (UnitAddTorus.torusHeatKernel d t)]
  exact UnitAddTorus.integral_torusHeatKernel ht

private lemma integral_sub_left_torusHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E) (w : Dynamics.EuclideanTorus d) :
    ∫ z, f (w - z) ∂euclideanTorusHaar d = ∫ z, f z ∂euclideanTorusHaar d := by
  calc ∫ z, f (w - z) ∂euclideanTorusHaar d
      = ∫ z, f (-(z + (-w))) ∂euclideanTorusHaar d := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        abel_nf
    _ = ∫ z, f (-z) ∂euclideanTorusHaar d :=
        integral_add_right_euclideanTorusHaar d (fun z ↦ f (-z)) (-w)
    _ = ∫ z, f z ∂euclideanTorusHaar d := integral_neg_euclideanTorusHaar d f

private lemma torusHeatKernelEuc_mk {t : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x) =
      ∑' m : Fin d → ℤ, TauCeti.heatKernel t (x + Dynamics.euclideanIntCastHom d m) := by
  have hcoe : Dynamics.euclideanTorusHomeomorphUnitAddTorus d (Dynamics.euclideanTorusMk d x) =
      fun i ↦ (x.ofLp i : UnitAddCircle) := by
    ext i; simp [Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]
  rw [torusHeatKernelEuc, hcoe, UnitAddTorus.torusHeatKernel_coe]
  rfl

private lemma summable_heatKernel_add_euclideanIntCastHom {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : Fin d → ℤ ↦ TauCeti.heatKernel t (x + Dynamics.euclideanIntCastHom d m) := by
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
    (Dynamics.euclideanIntLattice d).toIntSubmodule
  have instDisc : DiscreteTopology L := discreteTopology_iff_isOpen_singleton.mpr fun ⟨v, hv⟩ ↦ by
    rw [isOpen_induced_iff]
    obtain ⟨U, hU, hUv⟩ := isOpen_induced_iff.mp
      (@isOpen_discrete (Dynamics.euclideanIntLattice d) _
        (Dynamics.instDiscreteTopologyEuclideanIntLattice d) {⟨v, hv⟩})
    refine ⟨U, hU, Set.ext fun ⟨w, hw⟩ ↦ ?_⟩
    have h1 := Set.ext_iff.mp hUv ⟨w, hw⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at h1 ⊢
    exact h1
  have hsum := @ZLattice.summable_exp_neg_mul_norm_add_sq _ _ _ _ L instDisc
    ((4 * t)⁻¹) (by positivity) x
  let e : (Fin d → ℤ) ≃ L := (Dynamics.euclideanIntLatticeAddEquiv d).toEquiv
  have hsum' := (hsum.comp_injective e.injective).mul_left
    ((4 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2))
  refine hsum'.congr fun m ↦ ?_
  rw [TauCeti.heatKernel_apply, div_eq_mul_inv]
  have h_eq : (e m : EuclideanSpace ℝ (Fin d)) = Dynamics.euclideanIntCastHom d m :=
    Dynamics.euclideanIntLatticeAddEquiv_apply_coe d m
  simp only [Function.comp_apply, h_eq, neg_div]
  ring_nf

private def cubeAt (d : ℕ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}

private lemma cubeAt_partition (d : ℕ) :
    (∀ m, MeasurableSet (cubeAt d m)) ∧ Pairwise (Disjoint on cubeAt d) ∧
      ⋃ m, cubeAt d m = Set.univ := by
  refine ⟨fun m ↦ ?_, fun m₁ m₂ hne ↦ ?_, ?_⟩
  · rw [show cubeAt d m = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) by ext x; simp [cubeAt]]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  · rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    have h1 : m₁ i < m₂ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₁ i).1 (hx₂ i).2
    have h2 : m₂ i < m₁ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₂ i).1 (hx₁ i).2
    omega
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x.ofLp i⌉ - 1, fun i ↦ ?_⟩
    simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith [Int.ceil_lt_add_one (x.ofLp i)], Int.le_ceil (x.ofLp i)⟩

private lemma aesm_comp_euclideanTorusMk {E : Type*} [NormedAddCommGroup E]
    {f : Dynamics.EuclideanTorus d → E} (hf : AEStronglyMeasurable f (euclideanTorusHaar d)) :
    AEStronglyMeasurable (f ∘ Dynamics.euclideanTorusMk d) volume := by
  obtain ⟨_, _, hQu⟩ := cubeAt_partition d
  have hsub : ∀ m, AEStronglyMeasurable (f ∘ Dynamics.euclideanTorusMk d)
      (volume.restrict (cubeAt d m)) := fun m ↦
    hf.comp_quasiMeasurePreserving
      (measurePreserving_euclideanTorusMk_Ioc d m).quasiMeasurePreserving
  rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))), ← hQu]
  exact aestronglyMeasurable_iUnion_iff.mpr hsub

/-- Representation of `euclideanTorusHeatSemigroup t f` as a torus integral against the periodic
heat kernel, valid for every `t > 0` and every `euclideanTorusHaar d`-integrable `f`. -/
theorem euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel {t : ℝ} (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Integrable f (euclideanTorusHaar d))
    (z : Dynamics.EuclideanTorus d) :
    euclideanTorusHeatSemigroup t f z =
      ∫ w, UnitAddTorus.torusHeatKernel d t
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus d (z - w)) • f w
          ∂euclideanTorusHaar d := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [euclideanTorusHeatSemigroup_mk]
  let φ := f ∘ Dynamics.euclideanTorusMk d
  have hφ_aesm : AEStronglyMeasurable φ volume :=
    aesm_comp_euclideanTorusMk hf.aestronglyMeasurable
  obtain ⟨M_t, hM_t⟩ :=
    (isCompact_univ : IsCompact (univ : Set (Dynamics.EuclideanTorus d))).bddAbove_image
      (continuous_torusHeatKernelEuc d ht).continuousOn
  have hM_bound : ∀ w, torusHeatKernelEuc d t w ≤ M_t := fun w ↦ hM_t ⟨w, mem_univ w, rfl⟩
  obtain ⟨hQm, hQ_disj, hQu⟩ := cubeAt_partition d
  have hshift_sum : ∀ y,
      (∑' m : Fin d → ℤ, ENNReal.ofReal
        (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)))) =
      ENNReal.ofReal (torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d (x - y))) := fun y ↦ by
    have hre : (fun m : Fin d → ℤ ↦
        ENNReal.ofReal (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)))) =
        (fun m ↦ ENNReal.ofReal (TauCeti.heatKernel t
          ((x - y) + Dynamics.euclideanIntCastHom d (-m)))) := by
      ext m; congr 2; simp [map_neg]; abel
    have hneg_tsum :
        (∑' m : Fin d → ℤ, ENNReal.ofReal
          (TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d (-m)))) =
        ∑' m : Fin d → ℤ, ENNReal.ofReal
          (TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d m)) :=
      (Equiv.neg (Fin d → ℤ)).tsum_eq (fun m ↦ ENNReal.ofReal
        (TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d m)))
    rw [hre, hneg_tsum,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (TauCeti.heatKernel_pos ht _).le)
        (summable_heatKernel_add_euclideanIntCastHom ht (x - y)),
      torusHeatKernelEuc_mk]
  have hpre_Q (m : Fin d → ℤ) :
      (fun y ↦ y + Dynamics.euclideanIntCastHom d m) ⁻¹' cubeAt d m = cubeAt d 0 := by
    ext y
    simp only [mem_preimage, cubeAt, mem_ofPred_eq, PiLp.add_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, Dynamics.euclideanIntCastHom_apply, mem_Ioc]
    exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩
  have hF_int : Integrable (fun y ↦ TauCeti.heatKernel t (x - y) • φ y) volume := by
    refine ⟨((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hφ_aesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ y, ‖TauCeti.heatKernel t (x - y) • φ y‖ₑ ∂volume
        = ∑' m : Fin d → ℤ, ∫⁻ y in cubeAt d m,
            ‖TauCeti.heatKernel t (x - y) • φ y‖ₑ ∂volume := by
          rw [← lintegral_iUnion hQm hQ_disj, hQu, Measure.restrict_univ]
      _ = ∑' m : Fin d → ℤ, ∫⁻ y in cubeAt d 0,
            ENNReal.ofReal (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m))) *
              ‖φ y‖ₑ ∂volume := by
          refine tsum_congr fun m ↦ ?_
          have hmp := (measurePreserving_add_right volume
            (Dynamics.euclideanIntCastHom d m)).setLIntegral_comp_preimage_emb
            (Homeomorph.addRight (Dynamics.euclideanIntCastHom d m)).measurableEmbedding
            (fun y ↦ ‖TauCeti.heatKernel t (x - y) • φ y‖ₑ) (cubeAt d m)
          rw [hpre_Q m] at hmp
          rw [← hmp]
          refine setLIntegral_congr_fun (hQm 0) fun y _ ↦ ?_
          rw [eNorm_smul, Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos ht _).le]
          congr 2
          exact periodic_comp_euclideanTorusMk f
            (Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m) y
      _ = ∫⁻ y in cubeAt d 0,
            (∑' m : Fin d → ℤ, ENNReal.ofReal
              (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)))) *
              ‖φ y‖ₑ ∂volume := by
          have h_tsum := lintegral_tsum (μ := volume.restrict (cubeAt d 0))
            (f := fun m y ↦ ENNReal.ofReal
              (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m))) * ‖φ y‖ₑ)
            fun m ↦ (ENNReal.measurable_ofReal.comp
              ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.measurable.comp
                (continuous_const.sub
                  (continuous_id.add continuous_const)).measurable)).aemeasurable.mul
              hφ_aesm.restrict.eNorm
          rw [← h_tsum]
          exact setLIntegral_congr_fun (hQm 0) fun y _ ↦ ENNReal.tsum_mul_right
      _ ≤ ∫⁻ y in cubeAt d 0, ENNReal.ofReal M_t * ‖φ y‖ₑ ∂volume := by
          refine setLIntegral_mono' (hQm 0) fun y _ ↦ ?_
          rw [hshift_sum y]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hM_bound _)) (by simp)
      _ = ENNReal.ofReal M_t * ∫⁻ z, ‖f z‖ₑ ∂euclideanTorusHaar d := by
          have hcube0 : cubeAt d 0 = {x : EuclideanSpace ℝ (Fin d) | ∀ i,
              x.ofLp i ∈ Ioc ((0 : Fin d → ℤ) i : ℝ) (((0 : Fin d → ℤ) i : ℝ) + 1)} := by
            ext x; simp [cubeAt]
          have hmap := (measurePreserving_euclideanTorusMk_Ioc d 0).map_eq
          have h_lint : ∫⁻ y in cubeAt d 0, ‖φ y‖ₑ ∂volume =
              ∫⁻ z, ‖f z‖ₑ ∂euclideanTorusHaar d := by
            rw [hcube0]
            conv_rhs => rw [← hmap]
            rw [lintegral_map' (by rw [hmap]; exact hf.aestronglyMeasurable.eNorm)
              (Dynamics.continuous_euclideanTorusMk d).aemeasurable]
            rfl
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h_lint]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  have hconv_eq : (TauCeti.heatKernel t ⋆ φ) x =
      ∫ y, TauCeti.heatKernel t (x - y) • φ y ∂volume := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    simpa [sub_sub_cancel] using (integral_sub_left_eq_self
      (fun y ↦ TauCeti.heatKernel t y • φ (x - y)) volume x).symm
  have hunit_eq : ∀ m : Fin d → ℤ,
      ∫ y in cubeAt d m, TauCeti.heatKernel t (x - y) • φ y ∂volume =
        ∫ y in cubeAt d 0,
          TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) • φ y ∂volume := by
    intro m
    have hmp := (measurePreserving_add_right volume
      (Dynamics.euclideanIntCastHom d m)).setIntegral_preimage_emb
      (Homeomorph.addRight (Dynamics.euclideanIntCastHom d m)).measurableEmbedding
      (fun y ↦ TauCeti.heatKernel t (x - y) • φ y) (cubeAt d m)
    rw [hpre_Q m] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun (hQm 0) fun y _ ↦ ?_
    congr 1
    exact periodic_comp_euclideanTorusMk f
      (Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m) y
  have hnorm_sum : Summable fun m : Fin d → ℤ ↦
      ∫ y in cubeAt d 0,
        ‖TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) • φ y‖ ∂volume := by
    have hsum_i := hasSum_integral_iUnion hQm hQ_disj (by rw [hQu]; exact hF_int.norm.integrableOn)
    refine hsum_i.summable.congr fun m ↦ ?_
    have hmp := (measurePreserving_add_right volume
      (Dynamics.euclideanIntCastHom d m)).setIntegral_preimage_emb
      (Homeomorph.addRight (Dynamics.euclideanIntCastHom d m)).measurableEmbedding
      (fun y ↦ ‖TauCeti.heatKernel t (x - y) • φ y‖) (cubeAt d m)
    rw [hpre_Q m] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun (hQm 0) fun y _ ↦ ?_
    congr 2
    exact periodic_comp_euclideanTorusMk f
      (Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m) y
  have hterm_int : ∀ m : Fin d → ℤ,
      IntegrableOn (fun y ↦ TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) •
        φ y) (cubeAt d 0) volume := fun m ↦ by
    have hmp := (measurePreserving_add_right volume
      (Dynamics.euclideanIntCastHom d m)).integrableOn_comp_preimage
      (Homeomorph.addRight (Dynamics.euclideanIntCastHom d m)).measurableEmbedding
      (s := cubeAt d m) (f := fun y ↦ TauCeti.heatKernel t (x - y) • φ y)
    rw [hpre_Q m] at hmp
    refine (hmp.mpr hF_int.integrableOn).congr_fun (fun y _ ↦ ?_) (hQm 0)
    change TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) •
        (f ∘ Dynamics.euclideanTorusMk d) (y + Dynamics.euclideanIntCastHom d m) =
      TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) •
        (f ∘ Dynamics.euclideanTorusMk d) y
    rw [periodic_comp_euclideanTorusMk f
      (Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m) y]
  rw [hconv_eq, ← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    ← hQu, integral_iUnion hQm hQ_disj (by rw [hQu]; exact hF_int.integrableOn)]
  simp_rw [hunit_eq]
  rw [integral_tsum_of_summable_integral_norm hterm_int hnorm_sum]
  have hsum_pt : ∀ y,
      (∑' m : Fin d → ℤ,
        TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) • φ y) =
      torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - Dynamics.euclideanTorusMk d y) •
        f (Dynamics.euclideanTorusMk d y) := fun y ↦ by
    have hsm : Summable fun m : Fin d → ℤ ↦
        TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m)) := by
      have hre : (fun m : Fin d → ℤ ↦
          TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m))) =
          (fun m ↦ TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d (-m))) := by
        ext m; congr 1; simp [map_neg]; abel
      rw [hre]
      exact (summable_heatKernel_add_euclideanIntCastHom ht (x - y)).comp_injective
        neg_injective
    let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (φ y)
    change ∑' m, L (TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m))) = _
    rw [← L.map_tsum hsm]
    have hre2 : (fun m : Fin d → ℤ ↦
        TauCeti.heatKernel t (x - (y + Dynamics.euclideanIntCastHom d m))) =
        (fun m ↦ TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d (-m))) := by
      ext m; congr 1; simp [map_neg]; abel
    have hneg_tsum :
        (∑' m : Fin d → ℤ,
          TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d (-m))) =
        ∑' m : Fin d → ℤ,
          TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d m) :=
      (Equiv.neg (Fin d → ℤ)).tsum_eq
        (fun m ↦ TauCeti.heatKernel t ((x - y) + Dynamics.euclideanIntCastHom d m))
    rw [hre2, hneg_tsum, ← torusHeatKernelEuc_mk, map_sub]
    rfl
  simp_rw [hsum_pt]
  have hcube0 : cubeAt d 0 = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Ioc (0 : ℝ) 1} := by
    ext x; simp [cubeAt]
  have heuc := integral_euclideanTorusHaar_eq_setIntegral_Ioc d
    (fun w ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - w) • f w)
  rw [hcube0, ← heuc]

private lemma contDiff_torusHeatKernelEuc_comp_mk {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin d) ↦
      torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y)) = fun x ↦
      UnitAddTorus.torusHeatKernel d t (fun i ↦ (x.ofLp i : UnitAddCircle)) := by
    ext x
    exact congrArg (fun u ↦ UnitAddTorus.torusHeatKernel d t u)
      (funext (Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk d x))
  rw [heq]
  exact UnitAddTorus.contDiff_torusHeatKernel_coe ht

private lemma contDiff_integral_periodic_clm.{u} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Integrable f (euclideanTorusHaar d)) :
    ∀ (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (K : EuclideanSpace ℝ (Fin d) → (E →L[ℝ] F)),
      ContDiff ℝ ∞ K →
      (∀ v ∈ Dynamics.euclideanIntLattice d, Function.Periodic K v) →
      ContDiff ℝ (m : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ w, K (x - Quotient.out w) (f w) ∂euclideanTorusHaar d) := by
  have hK_props : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (K : EuclideanSpace ℝ (Fin d) → (E →L[ℝ] F)),
      ContDiff ℝ ∞ K →
      (∀ v ∈ Dynamics.euclideanIntLattice d, Function.Periodic K v) →
      (∃ M ≥ 0, ∀ u, ‖K u‖ ≤ M) ∧
        ∀ x, Integrable (fun w ↦ K (x - Quotient.out w) (f w)) (euclideanTorusHaar d) := by
    intro F _ _ K hK_cd hK_per
    let g : Dynamics.EuclideanTorus d → (E →L[ℝ] F) := fun z ↦ K (Quotient.out z)
    have hg_mk : ∀ u, g (Dynamics.euclideanTorusMk d u) = K u := fun u ↦ by
      have h := hK_per _ (quotientOut_sub_mem_lattice u) u
      simpa [g, add_sub_cancel] using h
    have hg_cont : Continuous g :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr <| by
        change Continuous fun u ↦ g (Dynamics.euclideanTorusMk d u)
        simp_rw [hg_mk]
        exact hK_cd.continuous
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hg_cont.norm.continuousOn
    let M := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM : ∀ u, ‖K u‖ ≤ M := fun u ↦ by
      rw [← hg_mk u]
      exact (hM₀ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)
    refine ⟨⟨M, hM_nn, hM⟩, fun x ↦ ?_⟩
    have hKx_eq : (fun w : Dynamics.EuclideanTorus d ↦ K (x - Quotient.out w)) =
        fun w ↦ g (Dynamics.euclideanTorusMk d x - w) := funext fun w ↦ by
      have hsub : (x - Quotient.out w) - Quotient.out (Dynamics.euclideanTorusMk d x - w) ∈
          Dynamics.euclideanIntLattice d := by
        apply Dynamics.euclideanTorusMk_eq_iff.mp
        simp only [Dynamics.euclideanTorusMk_apply, map_sub]
        rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
      have h := hK_per _ hsub (Quotient.out (Dynamics.euclideanTorusMk d x - w))
      simpa [g, sub_add_cancel] using h
    have hKx_cont : Continuous fun w : Dynamics.EuclideanTorus d ↦ K (x - Quotient.out w) := by
      rw [hKx_eq]
      exact hg_cont.comp
        (continuous_const.sub (continuous_id : Continuous (id : Dynamics.EuclideanTorus d →
          Dynamics.EuclideanTorus d)))
    refine (hf.norm.const_mul M).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hKx_cont.aestronglyMeasurable.prodMk hf.aestronglyMeasurable))
      (.of_forall fun w ↦ ?_)
    exact (K (x - Quotient.out w)).le_opNorm (f w) |>.trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg (f w)))
  intro m
  induction m with
  | zero =>
    intro F _ _ K hK_cd hK_per
    obtain ⟨⟨M, _, hM⟩, hint⟩ := hK_props K hK_cd hK_per
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun x₀ ↦
      continuousAt_of_dominated (bound := fun w ↦ M * ‖f w‖)
        (.of_forall fun x ↦ (hint x).aestronglyMeasurable)
        (.of_forall fun x ↦ .of_forall fun w ↦
          (K (x - Quotient.out w)).le_opNorm (f w) |>.trans
            (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg (f w))))
        (hf.norm.const_mul M)
        (.of_forall fun w ↦
          ((ContinuousLinearMap.apply ℝ F (f w)).continuous.comp
            (hK_cd.continuous.comp (continuous_id.sub continuous_const))).continuousAt)
  | succ m ih =>
    intro F _ _ K hK_cd hK_per
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    let K' : EuclideanSpace ℝ (Fin d) → (E →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] F)) :=
      fun u ↦ (fderiv ℝ K u).flip
    have hflip_cd : ContDiff ℝ ∞
        (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] (E →L[ℝ] F) ↦ L.flip) :=
      IsBoundedLinearMap.contDiff
        ⟨⟨fun _ _ ↦ by ext; rfl, fun _ _ ↦ by ext; rfl⟩, 1, zero_lt_one, fun _ ↦ by simp⟩
    have hK'_cd : ContDiff ℝ ∞ K' :=
      hflip_cd.comp (hK_cd.fderiv_right (m := ∞) (by simp))
    have hK'_per : ∀ v ∈ Dynamics.euclideanIntLattice d, Function.Periodic K' v := fun v hv u ↦ by
      simp only [K', (hK_per v hv).fderiv u]
    obtain ⟨_, hint⟩ := hK_props K hK_cd hK_per
    obtain ⟨⟨M₁, _, hM₁⟩, hint'⟩ := hK_props K' hK'_cd hK'_per
    have hderiv : ∀ x, HasFDerivAt
        (fun z ↦ ∫ w, K (z - Quotient.out w) (f w) ∂euclideanTorusHaar d)
        (∫ w, K' (x - Quotient.out w) (f w) ∂euclideanTorusHaar d) x := fun x ↦ by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := euclideanTorusHaar d)
        (x₀ := x) univ_mem
        (.of_forall fun z ↦ (hint z).aestronglyMeasurable)
        (hint x)
        (hint' x).aestronglyMeasurable
        (.of_forall fun w z _ ↦
          (K' (z - Quotient.out w)).le_opNorm (f w) |>.trans
            (mul_le_mul_of_nonneg_right (hM₁ _) (norm_nonneg (f w))))
        (hf.norm.const_mul M₁)
        (.of_forall fun w z _ ↦ ?_)
      have hKd := ((hK_cd.differentiable (by simp)) (z - Quotient.out w)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const (Quotient.out w))
      have hL := (ContinuousLinearMap.apply ℝ F (f w)).hasFDerivAt.comp z hKd
      refine hL.congr_fderiv ?_
      ext v
      simp [K']
    refine ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have heq : (fderiv ℝ fun z ↦ ∫ w, K (z - Quotient.out w) (f w) ∂euclideanTorusHaar d) =
        fun x ↦ ∫ w, K' (x - Quotient.out w) (f w) ∂euclideanTorusHaar d :=
      funext fun x ↦ (hderiv x).fderiv
    rw [heq]
    exact ih K' hK'_cd hK'_per

/-- **Heat semigroup smoothing**: for every `t > 0` and every `euclideanTorusHaar d`-integrable
`f : Dynamics.EuclideanTorus d → E`, `euclideanTorusHeatSemigroup t f` is `C^∞`
(`IsTorusContDiff ∞`). -/
theorem isTorusContDiff_euclideanTorusHeatSemigroup {t : ℝ} (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Integrable f (euclideanTorusHaar d)) :
    IsTorusContDiff ∞ (euclideanTorusHeatSemigroup t f) := by
  rw [isTorusContDiff_iff, contDiff_infty]
  intro m
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y)
  let K : EuclideanSpace ℝ (Fin d) → (E →L[ℝ] E) :=
    fun y ↦ ContinuousLinearMap.lsmul ℝ ℝ (ψ y)
  have hK_cd : ContDiff ℝ ∞ K :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).contDiff.comp (contDiff_torusHeatKernelEuc_comp_mk ht)
  have hK_per : ∀ v ∈ Dynamics.euclideanIntLattice d, Function.Periodic K v := fun v hv y ↦ by
    exact congrArg (ContinuousLinearMap.lsmul ℝ ℝ)
      (periodic_comp_euclideanTorusMk (torusHeatKernelEuc d t) hv y)
  have heq : (euclideanTorusHeatSemigroup t f ∘ Dynamics.euclideanTorusMk d) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ w, K (x - Quotient.out w) (f w) ∂euclideanTorusHaar d := by
    ext x
    rw [Function.comp_apply, euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hf]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hmk : Dynamics.euclideanTorusMk d (x - Quotient.out w) =
        Dynamics.euclideanTorusMk d x - w := by
      simp_rw [map_sub, Dynamics.euclideanTorusMk_apply, QuotientAddGroup.out_eq']
    simp [K, ψ, hmk, torusHeatKernelEuc, euclideanTorusHomeomorphUnitAddTorus_sub]
  rw [heq]
  exact contDiff_integral_periodic_clm hf m K hK_cd hK_per

/-- **Uniform convergence of the torus heat semigroup**: for continuous
`f : Dynamics.EuclideanTorus d → E`, `euclideanTorusHeatSemigroup t f → f` uniformly as `t → 0⁺`. -/
theorem tendstoUniformly_euclideanTorusHeatSemigroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Continuous f) :
    TendstoUniformly (fun t ↦ euclideanTorusHeatSemigroup t f) f (𝓝[>] 0) := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) E :=
    { toFun := f ∘ Dynamics.euclideanTorusMk d
      continuous_toFun := hf.comp (Dynamics.continuous_euclideanTorusMk d)
      map_bounded' := ⟨2 * max M 0, fun x y ↦ by
        rw [dist_eq_norm]
        calc ‖f (Dynamics.euclideanTorusMk d x) - f (Dynamics.euclideanTorusMk d y)‖
            ≤ ‖f (Dynamics.euclideanTorusMk d x)‖ + ‖f (Dynamics.euclideanTorusMk d y)‖ :=
              norm_sub_le _ _
          _ ≤ max M 0 + max M 0 := add_le_add
              ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _))
              ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _))
          _ = 2 * max M 0 := by ring⟩ }
  have hmk_uc : UniformContinuous (Dynamics.euclideanTorusMk d) := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, Dynamics.euclideanTorusMk_apply]
    exact lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm (by simpa [dist_eq_norm] using hxy)
  have hg_uc : UniformContinuous g :=
    (CompactSpace.uniformContinuous_of_continuous hf).comp hmk_uc
  have htend := TauCeti.tendstoUniformly_heatKernel_convolution g hg_uc
  rw [Metric.tendstoUniformly_iff] at htend ⊢
  intro ε hε
  filter_upwards [htend ε hε] with t ht z
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [euclideanTorusHeatSemigroup_mk]
  exact ht x

/-- Norm bound for `euclideanTorusHeatSemigroup`: if `‖f z‖ ≤ M` everywhere, then
`‖euclideanTorusHeatSemigroup t f z‖ ≤ M` for `t > 0`. -/
theorem norm_euclideanTorusHeatSemigroup_le {t : ℝ} (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Dynamics.EuclideanTorus d → E} {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M)
    (z : Dynamics.EuclideanTorus d) :
    ‖euclideanTorusHeatSemigroup t f z‖ ≤ M := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [euclideanTorusHeatSemigroup_mk]
  exact TauCeti.norm_heatKernel_convolution_le ht (.of_forall fun y ↦ hM _) x

/-- Lower comparison bound for `euclideanTorusHeatSemigroup`: if `a ≤ f z` everywhere, then
`a ≤ euclideanTorusHeatSemigroup t f z` for `t > 0`. -/
theorem le_euclideanTorusHeatSemigroup_of_le {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus d → ℝ} (hf : Integrable f (euclideanTorusHaar d))
    {a : ℝ} (ha : ∀ z, a ≤ f z) (z : Dynamics.EuclideanTorus d) :
    a ≤ euclideanTorusHeatSemigroup t f z := by
  rw [euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hf]
  have hK_cont := continuous_torusHeatKernelEuc d ht
  have hK_int : Integrable (fun w ↦ torusHeatKernelEuc d t (z - w) * a) (euclideanTorusHaar d) :=
    ((hK_cont.comp (continuous_const.sub continuous_id)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf_int : Integrable (fun w ↦ torusHeatKernelEuc d t (z - w) * f w)
      (euclideanTorusHaar d) := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
    refine (hf.norm.const_mul (max M 0)).mono'
      ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusHeatKernelEuc_pos ht _)]
    exact mul_le_mul ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
      (abs_nonneg _) (by positivity)
  calc a = (∫ w, torusHeatKernelEuc d t (z - w) ∂euclideanTorusHaar d) * a := by
        rw [integral_sub_left_torusHaar, integral_torusHeatKernelEuc d ht, one_mul]
    _ = ∫ w, torusHeatKernelEuc d t (z - w) * a ∂euclideanTorusHaar d :=
        (integral_mul_const a _).symm
    _ ≤ ∫ w, torusHeatKernelEuc d t (z - w) * f w ∂euclideanTorusHaar d :=
        integral_mono hK_int hf_int fun w ↦
          mul_le_mul_of_nonneg_left (ha w) (torusHeatKernelEuc_pos ht _).le

/-- Upper comparison bound for `euclideanTorusHeatSemigroup`: if `f z ≤ b` everywhere, then
`euclideanTorusHeatSemigroup t f z ≤ b` for `t > 0`. -/
theorem euclideanTorusHeatSemigroup_le_of_le {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus d → ℝ} (hf : Integrable f (euclideanTorusHaar d))
    {b : ℝ} (hb : ∀ z, f z ≤ b) (z : Dynamics.EuclideanTorus d) :
    euclideanTorusHeatSemigroup t f z ≤ b := by
  have h := le_euclideanTorusHeatSemigroup_of_le ht hf.neg (fun w ↦ neg_le_neg (hb w)) z
  have hneg : euclideanTorusHeatSemigroup t (-f) z = -euclideanTorusHeatSemigroup t f z := by
    obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
    rw [euclideanTorusHeatSemigroup_mk, euclideanTorusHeatSemigroup_mk, convolution_def,
      convolution_def, ← integral_neg]
    congr 1 with y
    simp [ContinuousLinearMap.lsmul_apply]
  linarith

/-- Interval preservation for `euclideanTorusHeatSemigroup`: if `f z ∈ Set.Icc a b` everywhere, then
`euclideanTorusHeatSemigroup t f z ∈ Set.Icc a b` for `t > 0`. -/
theorem euclideanTorusHeatSemigroup_mem_Icc {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus d → ℝ} (hf : Integrable f (euclideanTorusHaar d))
    {a b : ℝ} (hab : ∀ z, f z ∈ Icc a b) (z : Dynamics.EuclideanTorus d) :
    euclideanTorusHeatSemigroup t f z ∈ Icc a b :=
  ⟨le_euclideanTorusHeatSemigroup_of_le ht hf (fun w ↦ (hab w).1) z,
    euclideanTorusHeatSemigroup_le_of_le ht hf (fun w ↦ (hab w).2) z⟩

/-- Strict positivity preservation for `euclideanTorusHeatSemigroup`: if `0 < c` and `c ≤ f z`
everywhere, then `0 < euclideanTorusHeatSemigroup t f z` for `t > 0`. -/
theorem pos_euclideanTorusHeatSemigroup_of_pos_le {t : ℝ} (ht : 0 < t)
    {f : Dynamics.EuclideanTorus d → ℝ} (hf : Integrable f (euclideanTorusHaar d))
    {c : ℝ} (hc : 0 < c) (hcf : ∀ z, c ≤ f z) (z : Dynamics.EuclideanTorus d) :
    0 < euclideanTorusHeatSemigroup t f z :=
  lt_of_lt_of_le hc (le_euclideanTorusHeatSemigroup_of_le ht hf hcf z)

/-- Mass conservation for `euclideanTorusHeatSemigroup` against `euclideanTorusHaar d`. -/
theorem integral_euclideanTorusHeatSemigroup {t : ℝ} (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Dynamics.EuclideanTorus d → E} (hf : Integrable f (euclideanTorusHaar d)) :
    ∫ z, euclideanTorusHeatSemigroup t f z ∂euclideanTorusHaar d =
      ∫ z, f z ∂euclideanTorusHaar d := by
  simp_rw [fun z ↦ euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hf z]
  have hK_cont := continuous_torusHeatKernelEuc d ht
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
  have hprod : Integrable
      (Function.uncurry fun z w ↦ torusHeatKernelEuc d t (z - w) • f w)
      ((euclideanTorusHaar d).prod (euclideanTorusHaar d)) := by
    refine ((hf.comp_snd (μ := euclideanTorusHaar d)).norm.const_mul (max M 0)).mono' ?_ ?_
    · exact ((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).smul
        hf.aestronglyMeasurable.comp_snd
    · refine .of_forall fun p ↦ ?_
      rw [Function.uncurry_apply_pair, norm_smul,
        Real.norm_of_nonneg (torusHeatKernelEuc_pos ht _).le]
      exact mul_le_mul ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
        (norm_nonneg _) (by positivity)
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [integral_smul_const]
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_euclideanTorusHaar d
    (fun z ↦ torusHeatKernelEuc d t z) (-w), integral_torusHeatKernelEuc d ht, one_smul]

/-- **Commutation of `torusGrad` and `euclideanTorusHeatSemigroup` on weak gradients**: if
`HasTorusWeakGrad u g`, then
`torusGrad (euclideanTorusHeatSemigroup t u) z = euclideanTorusHeatSemigroup t g z`
for all `t > 0` and all `z : Dynamics.EuclideanTorus d`. -/
theorem torusGrad_euclideanTorusHeatSemigroup_eq {t : ℝ} (ht : 0 < t)
    {u : Dynamics.EuclideanTorus d → ℝ}
    {g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (h : HasTorusWeakGrad u g) (z : Dynamics.EuclideanTorus d) :
    torusGrad (euclideanTorusHeatSemigroup t u) z = euclideanTorusHeatSemigroup t g z := by
  obtain ⟨hu_int, hg_mem, hIBP⟩ := h
  have hg_int : Integrable g (euclideanTorusHaar d) := hg_mem.integrable one_le_two
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  refine ext_inner_right ℝ fun v ↦ ?_
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_torusHeatKernelEuc_comp_mk ht
  have hψ_cont_fd : Continuous fun y ↦ fderiv ℝ ψ y := hψ_cd.continuous_fderiv (by simp)
  have hψ_per_fd : ∀ y c, c ∈ Dynamics.euclideanIntLattice d →
      fderiv ℝ ψ (y + c) = fderiv ℝ ψ y := fun y c hc ↦
    (periodic_comp_euclideanTorusMk (torusHeatKernelEuc d t) hc).fderiv y
  have hgrad_fd : ∀ y, fderiv ℝ ψ y = fderiv ℝ ψ (Quotient.out (Dynamics.euclideanTorusMk d y)) :=
    fun y ↦ by
      have hc := quotientOut_sub_mem_lattice y
      simpa [add_sub_cancel] using (hψ_per_fd y _ hc).symm
  let F : Dynamics.EuclideanTorus d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun w ↦ fderiv ℝ ψ (Quotient.out w)
  have hF_mk : ∀ y, F (Dynamics.euclideanTorusMk d y) = fderiv ℝ ψ y := fun y ↦
    (hgrad_fd y).symm
  have hF_cont : Continuous F := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun y ↦ F (Dynamics.euclideanTorusMk d y)
    simp_rw [hF_mk]
    exact hψ_cont_fd
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.bddAbove_image hF_cont.norm.continuousOn
  have h_ut_eq : (euclideanTorusHeatSemigroup t u ∘ Dynamics.euclideanTorusMk d) =
      fun y ↦ ∫ w, u w * torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y - w)
        ∂euclideanTorusHaar d := by
    ext y
    rw [Function.comp_apply, euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hu_int]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change UnitAddTorus.torusHeatKernel d t
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus d (Dynamics.euclideanTorusMk d y - w)) •
        u w = u w * torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y - w)
    rw [smul_eq_mul, mul_comm]
  have hF_int : Integrable (fun w ↦ u w • F (Dynamics.euclideanTorusMk d x - w))
      (euclideanTorusHaar d) := by
    refine (hu_int.norm.const_mul (max M₁ 0)).mono'
      (hu_int.aestronglyMeasurable.smul
        ((hF_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (.of_forall fun w ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul ((hM₁ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
      (norm_nonneg (u w)) (by positivity)
  have h_int_eq : ∀ y w, torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y - w) =
      ψ (y - Quotient.out w) := fun y w ↦ by
    dsimp [ψ]
    simp_rw [map_sub, Dynamics.euclideanTorusMk_apply, QuotientAddGroup.out_eq']
  have hdiff : HasFDerivAt (euclideanTorusHeatSemigroup t u ∘ Dynamics.euclideanTorusMk d)
      (∫ w, u w • F (Dynamics.euclideanTorusMk d x - w) ∂euclideanTorusHaar d) x := by
    rw [h_ut_eq]
    have hK_cont := continuous_torusHeatKernelEuc d ht
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
    have hint_k_u : ∀ y, Integrable
        (fun w ↦ u w * torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d y - w))
        (euclideanTorusHaar d) := fun y ↦
      (hu_int.norm.const_mul (max M₀ 0)).mono'
        (hu_int.aestronglyMeasurable.mul
          (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusHeatKernelEuc_pos ht _), mul_comm]
          exact mul_le_mul ((hM₀ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
            (abs_nonneg (u w)) (by positivity))
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := euclideanTorusHaar d)
      (F' := fun y w ↦ u w • F (Dynamics.euclideanTorusMk d y - w))
      (x₀ := x) univ_mem
      (.of_forall fun y ↦ (hint_k_u y).aestronglyMeasurable)
      (hint_k_u x)
      hF_int.aestronglyMeasurable
      (.of_forall fun w y _ ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul ((hM₁ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
          (norm_nonneg (u w)) (by positivity))
      (hu_int.norm.const_mul (max M₁ 0))
      (.of_forall fun w y _ ↦ by
        have h1 : HasFDerivAt (fun z ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d z - w))
            (F (Dynamics.euclideanTorusMk d y - w)) y := by
          have hsub : y - Quotient.out w - Quotient.out (Dynamics.euclideanTorusMk d y - w) ∈
              Dynamics.euclideanIntLattice d := by
            apply Dynamics.euclideanTorusMk_eq_iff.mp
            simp only [Dynamics.euclideanTorusMk_apply, map_sub]
            rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
          have hfeq : (fun z ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d z - w)) =
              fun z ↦ ψ (z - Quotient.out w) := funext fun z ↦ h_int_eq z w
          rw [hfeq]
          have h2 : HasFDerivAt (fun z ↦ ψ (z - Quotient.out w))
              (fderiv ℝ ψ (y - Quotient.out w)) y := by
            have hc := ((hψ_cd.differentiable (by simp)
              (y - Quotient.out w)).hasFDerivAt.comp y
              ((hasFDerivAt_id y).sub_const (Quotient.out w)))
            refine hc.congr_fderiv ?_
            ext u'; simp
          have h3 : fderiv ℝ ψ (y - Quotient.out w) = F (Dynamics.euclideanTorusMk d y - w) := by
            dsimp [F]
            simpa [sub_add_cancel] using hψ_per_fd
              (Quotient.out (Dynamics.euclideanTorusMk d y - w)) _ hsub
          rwa [h3] at h2
        simpa [smul_eq_mul] using h1.const_mul (u w))
  let X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - w) • v
  have hX_cd : IsTorusContDiff 1 X :=
    ((isTorusContDiff_iff 1
      (fun w ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - w))).mpr
      (by
        have hfun : (fun w ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - w)) ∘
            Dynamics.euclideanTorusMk d = fun y ↦ ψ (x - y) := by
          ext y
          simp only [Function.comp_apply, ψ, map_sub]
        rw [hfun]
        exact (hψ_cd.of_le (by simp)).comp (contDiff_const.sub contDiff_id))).smul
      (isTorusContDiff_const 1 v)
  have hdiv_X : ∀ w, torusDiv X w = -F (Dynamics.euclideanTorusMk d x - w) v := fun w ↦ by
    have hK_cd : IsTorusContDiff 1
        (fun z ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - z)) := by
      rw [isTorusContDiff_iff]
      have hfun : (fun z ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - z)) ∘
          Dynamics.euclideanTorusMk d = fun y ↦ ψ (x - y) := by
        ext y; simp [ψ, map_sub]
      rw [hfun]
      exact (hψ_cd.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
    rw [torusDiv_smul hK_cd (isTorusContDiff_const 1 v), torusDiv_const_zero_helper v,
      mul_zero, zero_add]
    obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk d w
    rw [torusGrad_mk, inner_gradient_left]
    have hfun : (fun z ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - z)) ∘
        Dynamics.euclideanTorusMk d = fun q ↦ ψ (x - q) := by
      ext q; simp [ψ, map_sub]
    rw [hfun]
    have hd : HasFDerivAt (fun q ↦ ψ (x - q)) (-(fderiv ℝ ψ (x - y))) y := by
      have hc := ((hψ_cd.differentiable (by simp) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
      refine hc.congr_fderiv ?_
      ext u
      simp
    rw [hd.fderiv, neg_apply, ← hF_mk (x - y), map_sub]
  have hIBP_X := hIBP X hX_cd
  simp_rw [hdiv_X] at hIBP_X
  have hlhs :
      inner ℝ (torusGrad (euclideanTorusHeatSemigroup t u) (Dynamics.euclideanTorusMk d x)) v =
        ∫ w, u w * F (Dynamics.euclideanTorusMk d x - w) v ∂euclideanTorusHaar d := by
    rw [torusGrad_mk, inner_gradient_left, hdiff.fderiv,
      ContinuousLinearMap.integral_apply hF_int]
    rfl
  have hrhs : inner ℝ (euclideanTorusHeatSemigroup t g (Dynamics.euclideanTorusMk d x)) v =
      ∫ w, inner ℝ (g w) (X w) ∂euclideanTorusHaar d := by
    rw [euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hg_int]
    have hK_cont := continuous_torusHeatKernelEuc d ht
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
    have hint_g : Integrable (fun w ↦ torusHeatKernelEuc d t (Dynamics.euclideanTorusMk d x - w) •
        g w) (euclideanTorusHaar d) := by
      refine (hg_int.norm.const_mul (max M₀ 0)).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hg_int.aestronglyMeasurable) (.of_forall fun w ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (torusHeatKernelEuc_pos ht _).le]
      exact mul_le_mul ((hM₀ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
        (norm_nonneg _) (by positivity)
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v,
      ← (innerSL ℝ v).integral_comp_comm hint_g]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_comm, real_inner_smul_right, X]
  rw [hlhs, hrhs]
  have hneg : ∫ w, u w * (-F (Dynamics.euclideanTorusMk d x - w) v) ∂euclideanTorusHaar d =
      -(∫ w, u w * F (Dynamics.euclideanTorusMk d x - w) v ∂euclideanTorusHaar d) := by
    simp_rw [mul_neg, integral_neg]
  rw [hneg] at hIBP_X
  exact neg_inj.mp hIBP_X
where
  torusDiv_const_zero_helper (v : EuclideanSpace ℝ (Fin d)) (w : Dynamics.EuclideanTorus d) :
      torusDiv (fun _ ↦ v) w = 0 := by
    obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk d w
    have hconst : (fun _ : Dynamics.EuclideanTorus d ↦ v) ∘ Dynamics.euclideanTorusMk d =
        fun _ ↦ v := rfl
    rw [torusDiv_mk, hconst]
    simp only [fderiv_const_apply, zero_apply, PiLp.zero_apply, Finset.sum_const_zero]

private lemma euclideanTorusHeatSemigroup_l2_norm_sq_le {t : ℝ} (ht : 0 < t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Dynamics.EuclideanTorus d → E} (hh : MemLp h 2 (euclideanTorusHaar d)) :
    ∫ z, ‖euclideanTorusHeatSemigroup t h z‖ ^ 2 ∂euclideanTorusHaar d ≤
      ∫ z, ‖h z‖ ^ 2 ∂euclideanTorusHaar d := by
  have hh_int : Integrable h (euclideanTorusHaar d) := hh.integrable one_le_two
  have hK_cont := continuous_torusHeatKernelEuc d ht
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
  have hpt : ∀ z, ‖euclideanTorusHeatSemigroup t h z‖ ^ 2 ≤
      ∫ w, torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2 ∂euclideanTorusHaar d := fun z ↦ by
    rw [euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht hh_int z]
    let μz : Measure (Dynamics.EuclideanTorus d) :=
      (euclideanTorusHaar d).withDensity fun w ↦ ENNReal.ofReal (torusHeatKernelEuc d t (z - w))
    have hK_nonneg : ∀ᵐ w ∂euclideanTorusHaar d, 0 ≤ torusHeatKernelEuc d t (z - w) :=
      .of_forall fun w ↦ (torusHeatKernelEuc_pos ht _).le
    have hK_meas : Continuous fun w ↦ torusHeatKernelEuc d t (z - w) :=
      hK_cont.comp (continuous_const.sub continuous_id)
    have hμz_prob : IsProbabilityMeasure μz := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (hK_meas.integrable_of_hasCompactSupport (.of_compactSpace _)) hK_nonneg,
        integral_sub_left_torusHaar, integral_torusHeatKernelEuc d ht, ENNReal.ofReal_one]⟩
    have hnorm_mem : MemLp (fun w ↦ ‖h w‖) 2 μz := by
      have h2 := (memLp_two_iff_integrable_sq hh_int.aestronglyMeasurable.norm).mp hh.norm
      rw [memLp_two_iff_integrable_sq
        (hh_int.aestronglyMeasurable.norm.mono_ac (withDensity_absolutelyContinuous _ _)),
        TauCeti.Probability.integrable_withDensity_ofReal_iff hK_meas.aemeasurable hK_nonneg]
      refine (h2.const_mul (max M 0)).mono'
        (hK_meas.aestronglyMeasurable.smul (hh_int.aestronglyMeasurable.norm.pow 2))
        (.of_forall fun w ↦ ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (torusHeatKernelEuc_pos ht _),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
        (sq_nonneg _) (by positivity)
    have hvar : 0 ≤ ∫ w, ‖h w‖ ^ 2 ∂μz - (∫ w, ‖h w‖ ∂μz) ^ 2 := by
      have hvn := variance_nonneg (fun w ↦ ‖h w‖) μz
      rw [variance_eq_sub hnorm_mem] at hvn
      exact hvn
    have hint_norm : ‖∫ w, torusHeatKernelEuc d t (z - w) • h w ∂euclideanTorusHaar d‖ ≤
        ∫ w, ‖h w‖ ∂μz := by
      rw [TauCeti.Probability.integral_withDensity_ofReal hK_meas.aemeasurable hK_nonneg]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (torusHeatKernelEuc_pos ht _).le, smul_eq_mul]
    have hsq1 : ‖∫ w, torusHeatKernelEuc d t (z - w) • h w ∂euclideanTorusHaar d‖ ^ 2 ≤
        (∫ w, ‖h w‖ ∂μz) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hint_norm 2
    have heq2 : ∫ w, ‖h w‖ ^ 2 ∂μz =
        ∫ w, torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2 ∂euclideanTorusHaar d := by
      rw [TauCeti.Probability.integral_withDensity_ofReal hK_meas.aemeasurable hK_nonneg]
      rfl
    change ‖∫ w, torusHeatKernelEuc d t (z - w) • h w ∂euclideanTorusHaar d‖ ^ 2 ≤
      ∫ w, torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2 ∂euclideanTorusHaar d
    linarith
  have hprod : Integrable
      (Function.uncurry fun z w ↦ torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2)
      ((euclideanTorusHaar d).prod (euclideanTorusHaar d)) := by
    refine (((hh.norm.integrable_sq).comp_snd (μ := euclideanTorusHaar d)).const_mul
        (max M 0)).mono'
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        hh.norm.integrable_sq.aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
      abs_of_pos (torusHeatKernelEuc_pos ht _), abs_of_nonneg (sq_nonneg ‖h p.2‖)]
    exact mul_le_mul ((hM ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
      (sq_nonneg _) (by positivity)
  have hS_int : Integrable (fun z ↦ ‖euclideanTorusHeatSemigroup t h z‖ ^ 2)
      (euclideanTorusHaar d) := by
    have hcd := isTorusContDiff_euclideanTorusHeatSemigroup ht hh_int
    exact ((hcd.continuous.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ∫ z, ‖euclideanTorusHeatSemigroup t h z‖ ^ 2 ∂euclideanTorusHaar d
      ≤ ∫ z, ∫ w, torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2 ∂euclideanTorusHaar d
          ∂euclideanTorusHaar d :=
        integral_mono hS_int hprod.integral_prod_left hpt
    _ = ∫ w, ∫ z, torusHeatKernelEuc d t (z - w) * ‖h w‖ ^ 2 ∂euclideanTorusHaar d
          ∂euclideanTorusHaar d := integral_integral_swap hprod
    _ = ∫ w, ‖h w‖ ^ 2 ∂euclideanTorusHaar d := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        rw [integral_mul_const]
        simp_rw [sub_eq_add_neg]
        rw [integral_add_right_euclideanTorusHaar d
          (fun z ↦ torusHeatKernelEuc d t z) (-w), integral_torusHeatKernelEuc d ht, one_mul]

/-- **$L^2$ convergence of regularized gradients**: if `HasTorusWeakGrad u g`, then
`torusGrad (euclideanTorusHeatSemigroup t u) → g` in `L²(euclideanTorusHaar d)` as `t → 0⁺`. -/
theorem tendsto_integral_norm_sq_torusGrad_euclideanTorusHeatSemigroup_sub
    {u : Dynamics.EuclideanTorus d → ℝ}
    {g : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (h : HasTorusWeakGrad u g) :
    Tendsto (fun t ↦ ∫ z, ‖torusGrad (euclideanTorusHeatSemigroup t u) z - g z‖ ^ 2
        ∂euclideanTorusHaar d) (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun t ↦ ∫ z, ‖torusGrad (euclideanTorusHeatSemigroup t u) z - g z‖ ^ 2
        ∂euclideanTorusHaar d) =ᶠ[𝓝[>] 0]
      fun t ↦ ∫ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 ∂euclideanTorusHaar d :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [torusGrad_euclideanTorusHeatSemigroup_eq ht h z]
  rw [tendsto_congr' hcongr, Metric.tendsto_nhds]
  intro ε hε
  have hg_mem : MemLp g (ENNReal.ofReal 2) (euclideanTorusHaar d) := by
    simpa [ENNReal.ofReal_ofNat] using h.2.1
  obtain ⟨φ, hφ_l2, _⟩ := hg_mem.exists_boundedContinuous_integral_rpow_sub_le
    zero_lt_two (ε := ε / 24) (by positivity)
  have hφ_int : Integrable (⇑φ) (euclideanTorusHaar d) :=
    φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_int : Integrable g (euclideanTorusHaar d) := h.2.1.integrable one_le_two
  have hdiff_mem : MemLp (fun z ↦ g z - φ z) 2 (euclideanTorusHaar d) :=
    h.2.1.sub (φ.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
  have hφ_l2' : ∫ z, ‖g z - φ z‖ ^ 2 ∂euclideanTorusHaar d ≤ ε / 24 := by
    simpa only [Real.rpow_two] using hφ_l2
  have htend_φ := Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_euclideanTorusHeatSemigroup (d := d) φ.continuous)
    (√(ε / 6)) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [htend_φ, self_mem_nhdsWithin] with t ht_unif (ht_pos : 0 < t)
  have hlin : ∀ z, euclideanTorusHeatSemigroup t g z - g z =
      euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z +
        (euclideanTorusHeatSemigroup t (⇑φ) z - φ z) + (φ z - g z) := fun z ↦ by
    rw [euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht_pos hg_int,
      euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht_pos hφ_int,
      euclideanTorusHeatSemigroup_eq_integral_torusHeatKernel ht_pos (f := fun w ↦ g w - φ w)
        (hg_int.sub hφ_int)]
    have hK_cont := continuous_torusHeatKernelEuc d ht_pos
    obtain ⟨M₀, hM₀⟩ := isCompact_univ.bddAbove_image hK_cont.continuousOn
    have hint_g : Integrable (fun w ↦ torusHeatKernelEuc d t (z - w) • g w)
        (euclideanTorusHaar d) :=
      (hg_int.norm.const_mul (max M₀ 0)).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hg_int.aestronglyMeasurable) (.of_forall fun w ↦ by
            rw [norm_smul, Real.norm_of_nonneg (torusHeatKernelEuc_pos ht_pos _).le]
            exact mul_le_mul ((hM₀ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
              (norm_nonneg _) (by positivity))
    have hint_φ : Integrable (fun w ↦ torusHeatKernelEuc d t (z - w) • φ w)
        (euclideanTorusHaar d) :=
      (hφ_int.norm.const_mul (max M₀ 0)).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hφ_int.aestronglyMeasurable) (.of_forall fun w ↦ by
            rw [norm_smul, Real.norm_of_nonneg (torusHeatKernelEuc_pos ht_pos _).le]
            exact mul_le_mul ((hM₀ ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _)) le_rfl
              (norm_nonneg _) (by positivity))
    have hsub_int : ∫ w, torusHeatKernelEuc d t (z - w) • (g w - φ w) ∂euclideanTorusHaar d =
        (∫ w, torusHeatKernelEuc d t (z - w) • g w ∂euclideanTorusHaar d) -
          ∫ w, torusHeatKernelEuc d t (z - w) • φ w ∂euclideanTorusHaar d := by
      simp_rw [smul_sub]
      exact integral_sub hint_g hint_φ
    rw [hsub_int]
    abel
  have hpt_sq : ∀ z, ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2 ≤
      3 * ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ ^ 2 +
        3 * ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2 + 3 * ‖g z - φ z‖ ^ 2 := fun z ↦ by
    rw [hlin z]
    have htri : ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z +
        (euclideanTorusHeatSemigroup t (⇑φ) z - φ z) + (φ z - g z)‖ ≤
        ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ +
          ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ + ‖g z - φ z‖ := by
      calc _ ≤ ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z +
              (euclideanTorusHeatSemigroup t (⇑φ) z - φ z)‖ + ‖φ z - g z‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) (by rw [norm_sub_rev])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ -
        ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖),
      sq_nonneg (‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ - ‖g z - φ z‖),
      sq_nonneg (‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ - ‖g z - φ z‖)]
  have h_tg_mem : MemLp (euclideanTorusHeatSemigroup t g) 2 (euclideanTorusHaar d) :=
    (isTorusContDiff_euclideanTorusHeatSemigroup ht_pos
      hg_int).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h_lhs_int : Integrable (fun z ↦ ‖euclideanTorusHeatSemigroup t g z - g z‖ ^ 2)
      (euclideanTorusHaar d) :=
    (h_tg_mem.sub h.2.1).norm.integrable_sq
  have h1_int : Integrable (fun z ↦ 3 * ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ ^ 2)
      (euclideanTorusHaar d) :=
    (((isTorusContDiff_euclideanTorusHeatSemigroup ht_pos
      (hg_int.sub hφ_int)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul 3
  have h2_int : Integrable (fun z ↦ 3 * ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2)
      (euclideanTorusHaar d) :=
    ((((isTorusContDiff_euclideanTorusHeatSemigroup ht_pos hφ_int).continuous.sub
      φ.continuous).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul 3
  have h3_int : Integrable (fun z ↦ 3 * ‖g z - φ z‖ ^ 2) (euclideanTorusHaar d) :=
    hdiff_mem.norm.integrable_sq.const_mul 3
  have h12_int : Integrable (fun z ↦ 3 * ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ ^ 2 +
      3 * ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2) (euclideanTorusHaar d) :=
    h1_int.add h2_int
  have h_sum_int : Integrable (fun z ↦
      3 * ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ ^ 2 +
      3 * ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2 + 3 * ‖g z - φ z‖ ^ 2)
      (euclideanTorusHaar d) :=
    h12_int.add h3_int
  have h_int_mono := integral_mono h_lhs_int h_sum_int hpt_sq
  rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
    integral_const_mul, integral_const_mul, integral_const_mul] at h_int_mono
  have h_term1 :
      ∫ z, ‖euclideanTorusHeatSemigroup t (fun w ↦ g w - φ w) z‖ ^ 2 ∂euclideanTorusHaar d ≤
        ε / 24 :=
    (euclideanTorusHeatSemigroup_l2_norm_sq_le ht_pos hdiff_mem).trans hφ_l2'
  have h_term2 :
      ∫ z, ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2 ∂euclideanTorusHaar d ≤ ε / 6 := by
    have hpt2 : ∀ z, ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2 ≤ ε / 6 := fun z ↦ by
      have hlt := ht_unif z
      rw [dist_comm, dist_eq_norm] at hlt
      calc ‖euclideanTorusHeatSemigroup t (⇑φ) z - φ z‖ ^ 2 ≤ (√(ε / 6)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
        _ = ε / 6 := Real.sq_sqrt (by positivity)
    exact (integral_mono (h2_int.div_const 3 |>.congr (.of_forall fun _ ↦ by ring))
      (integrable_const _) hpt2).trans_eq (by simp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

end PaperLib.ProbabilityTheory
