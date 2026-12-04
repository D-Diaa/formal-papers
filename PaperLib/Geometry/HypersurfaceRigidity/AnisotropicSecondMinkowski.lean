module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicMinkowski

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Second Anisotropic Minkowski Identity and Inward Wulff Contact

Proves the second anisotropic Minkowski integral identity
`n * anisotropicPerimeter n F Ω ν = ∫_{x ∈ frontier Ω} HF(x) ⟪x, ν(x)⟫ dμHE[n](x)`
on any `IsC2BoundedOpen` domain `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) via smooth bump convolution of a global
`C^1` Cahn–Hoffman extension, together with inward Wulff contact surjectivity
`exists_inward_wulff_contact` on connected `C^2` bounded domains of constant positive anisotropic
mean curvature.

## Main declarations

* `HypersurfaceRigidity.second_anisotropic_minkowski_c2BoundedOpen`:
  second anisotropic Minkowski identity on `C^2` bounded nonempty open sets in `ℝ^{n+1}` (`1 ≤ n`).
* `HypersurfaceRigidity.exists_inward_wulff_contact`:
  every interior point `z ∈ Ω` is realized as `x - s • Ξ x` (`0 < s ≤ n / c`) by a maximal
  inscribed open Wulff shape touching `frontier Ω` at `x`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private noncomputable def coordDiv {n : ℕ} (Ξ : Euc[n + 1] → Euc[n + 1]) (y : Euc[n + 1]) : ℝ :=
  ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ Ξ y e[i]) e[i]

private noncomputable def skewFlux {n : ℕ} (Ξ : Euc[n + 1] → Euc[n + 1]) (y : Euc[n + 1]) :
    Euc[n + 1] :=
  (n : ℝ) • Ξ y + fderiv ℝ Ξ y y - coordDiv Ξ y • y

private lemma contDiff_skewFlux {n : ℕ} {Ξ : Euc[n + 1] → Euc[n + 1]} (hΞ : ContDiff ℝ 2 Ξ) :
    ContDiff ℝ 1 (skewFlux Ξ) := by
  unfold skewFlux
  have hΞ1 : ContDiff ℝ 1 Ξ := hΞ.of_le one_le_two
  have hfΞ_cd : ContDiff ℝ 1 (fderiv ℝ Ξ) := hΞ.fderiv_right (le_of_eq one_add_one_eq_two)
  have hdiv_cd : ContDiff ℝ 1 (coordDiv Ξ) :=
    ContDiff.sum fun i _ ↦
      (hfΞ_cd.clm_apply (contDiff_const (c := (e[i] : Euc[n + 1])))).inner ℝ
        (contDiff_const (c := (e[i] : Euc[n + 1])))
  exact ((hΞ1.const_smul (n : ℝ)).add (hfΞ_cd.clm_apply contDiff_id)).sub
    (hdiv_cd.smul contDiff_id)

/-- Pointwise vanishing divergence of the smooth skew-flux field
`skewFlux Ξ y = n • Ξ y + DΞ(y)(y) - (coordDiv Ξ y) • y` for any `Ξ ∈ C^2(ℝ^{n+1}, ℝ^{n+1})`. -/
private lemma div_skewFlux_eq_zero {n : ℕ} {Ξ : Euc[n + 1] → Euc[n + 1]}
    (hΞ : ContDiff ℝ 2 Ξ) (x : Euc[n + 1]) :
    ∑ j : Fin (n + 1), inner ℝ (fderiv ℝ (skewFlux Ξ) x e[j]) e[j] = 0 := by
  have hΞ1 : ContDiff ℝ 1 Ξ := hΞ.of_le one_le_two
  have hfΞ_cd : ContDiff ℝ 1 (fderiv ℝ Ξ) := hΞ.fderiv_right (le_of_eq one_add_one_eq_two)
  have hfΞ_diff : DifferentiableAt ℝ (fderiv ℝ Ξ) x := hfΞ_cd.differentiable one_ne_zero x
  have hdiv_cd : ContDiff ℝ 1 (coordDiv Ξ) :=
    ContDiff.sum fun i _ ↦
      (hfΞ_cd.clm_apply (contDiff_const (c := (e[i] : Euc[n + 1])))).inner ℝ
        (contDiff_const (c := (e[i] : Euc[n + 1])))
  have hdiv_diff : DifferentiableAt ℝ (coordDiv Ξ) x := hdiv_cd.differentiable one_ne_zero x
  have hd_smul : HasFDerivAt (fun y ↦ (n : ℝ) • Ξ y) ((n : ℝ) • fderiv ℝ Ξ x) x :=
    (hΞ1.differentiable one_ne_zero x).hasFDerivAt.const_smul (n : ℝ)
  have hd_app : HasFDerivAt (fun y ↦ fderiv ℝ Ξ y y)
      ((fderiv ℝ (fderiv ℝ Ξ) x).flip x + fderiv ℝ Ξ x) x := by
    refine (hfΞ_diff.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv ?_
    ext w; simp [add_comm]
  have hd_div_id : HasFDerivAt (fun y ↦ coordDiv Ξ y • y)
      ((fderiv ℝ (coordDiv Ξ) x).smulRight x +
        coordDiv Ξ x • ContinuousLinearMap.id ℝ Euc[n + 1]) x := by
    refine (hdiv_diff.hasFDerivAt.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext w; simp [add_comm]
  have hd_Z : HasFDerivAt (skewFlux Ξ)
      (((n : ℝ) • fderiv ℝ Ξ x + ((fderiv ℝ (fderiv ℝ Ξ) x).flip x + fderiv ℝ Ξ x)) -
        ((fderiv ℝ (coordDiv Ξ) x).smulRight x +
          coordDiv Ξ x • ContinuousLinearMap.id ℝ Euc[n + 1])) x :=
    (hd_smul.add hd_app).sub hd_div_id
  rw [hd_Z.fderiv]
  have hd_div_at : ∀ j : Fin (n + 1),
      fderiv ℝ (coordDiv Ξ) x e[j] =
        ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ (fderiv ℝ Ξ) x e[j] e[i]) e[i] := fun j ↦ by
    have hterm_diff : ∀ i : Fin (n + 1),
        DifferentiableAt ℝ (fun y ↦ inner ℝ (fderiv ℝ Ξ y e[i]) e[i]) x := fun i ↦
      (hfΞ_diff.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
    have hsum_fd : fderiv ℝ (coordDiv Ξ) x =
        ∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ Ξ y e[i]) e[i]) x := by
      unfold coordDiv
      exact fderiv_fun_sum fun i _ ↦ hterm_diff i
    rw [hsum_fd, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_inner_apply ℝ (hfΞ_diff.clm_apply (differentiableAt_const _))
      (differentiableAt_const _) e[j]]
    have hc0 : fderiv ℝ (fun _ : Euc[n + 1] ↦ (e[i] : Euc[n + 1])) x e[j] = 0 := by simp
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ Ξ y e[i]) x e[j] =
        fderiv ℝ (fderiv ℝ Ξ) x e[j] e[i] := by
      have h1 := (hfΞ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const e[i] x)).fderiv
      rw [h1]; simp
    rw [hc0, inner_zero_right, zero_add, hclm]
  have hsymm_Ξ : IsSymmSndFDerivAt ℝ Ξ x := hΞ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hx_rep : x = ∑ i : Fin (n + 1), inner ℝ x e[i] • e[i] := by
    ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  have happ_sum : ∀ j : Fin (n + 1),
      inner ℝ (fderiv ℝ (fderiv ℝ Ξ) x e[j] x) e[j] =
        ∑ i : Fin (n + 1),
          inner ℝ x e[i] * inner ℝ (fderiv ℝ (fderiv ℝ Ξ) x e[j] e[i]) e[j] := fun j ↦ by
    have h1 : fderiv ℝ (fderiv ℝ Ξ) x e[j] x =
        fderiv ℝ (fderiv ℝ Ξ) x e[j] (∑ i : Fin (n + 1), inner ℝ x e[i] • e[i]) :=
      congrArg (fderiv ℝ (fderiv ℝ Ξ) x e[j]) hx_rep
    rw [h1, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
  have h2nd_cancel :
      (∑ j : Fin (n + 1), inner ℝ (fderiv ℝ (fderiv ℝ Ξ) x e[j] x) e[j]) =
        ∑ j : Fin (n + 1), fderiv ℝ (coordDiv Ξ) x e[j] * inner ℝ x e[j] := by
    rw [Finset.sum_congr rfl fun j _ ↦ happ_sum j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_div_at i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm_Ξ.eq e[j] e[i], mul_comm]
  have hterm_Z : ∀ j : Fin (n + 1),
      inner ℝ ((((n : ℝ) • fderiv ℝ Ξ x + ((fderiv ℝ (fderiv ℝ Ξ) x).flip x + fderiv ℝ Ξ x)) -
        ((fderiv ℝ (coordDiv Ξ) x).smulRight x +
          coordDiv Ξ x • ContinuousLinearMap.id ℝ Euc[n + 1])) e[j]) e[j] =
      ((n : ℝ) + 1) * inner ℝ (fderiv ℝ Ξ x e[j]) e[j] - coordDiv Ξ x +
        (inner ℝ (fderiv ℝ (fderiv ℝ Ξ) x e[j] x) e[j] -
          fderiv ℝ (coordDiv Ξ) x e[j] * inner ℝ x e[j]) := fun j ↦ by
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_add_left, real_inner_smul_left]
    have he1 : inner ℝ (e[j] : Euc[n + 1]) e[j] = 1 := by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_single]; simp
    rw [he1]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_Z j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2nd_cancel, sub_self, add_zero]
  unfold coordDiv
  push_cast
  ring

private lemma tendsto_sum_fin {m : ℕ} {f : Fin m → ℕ → ℝ} {g : Fin m → ℝ}
    (h : ∀ i : Fin m, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k : ℕ ↦ ∑ i : Fin m, f i k) atTop (𝓝 (∑ i : Fin m, g i)) := by
  suffices ∀ s : Finset (Fin m),
      Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).add ih

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {m : ℕ} {f : Fin m → X → ℝ}
    (h : ∀ i : Fin m, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i : Fin m, f i x) := by
  suffices ∀ s : Finset (Fin m), Continuous (fun x : X ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a).add ih

/-- **Second Anisotropic Minkowski Identity**: for `1 ≤ n`, any uniformly convex anisotropic norm
`F`, and any `C^2` bounded nonempty open set `Ω ⊆ ℝ^{n+1}` with anisotropic mean curvature `HF`,
`n * anisotropicPerimeter n F Ω ν = ∫_{x ∈ frontier Ω} HF(x) ⟪x, ν(x)⟫ dμHE[n](x)`. -/
theorem second_anisotropic_minkowski_c2BoundedOpen {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) :
    (n : ℝ) * anisotropicPerimeter n F Ω ν =
      ∫ x in frontier Ω, HF x * inner ℝ x (ν x) ∂μHE[n] := by
  obtain ⟨Ξ, _, hΞ_cd, hΞ_cs, -, -, hΞ_fr, hHF_eq⟩ :=
    exists_global_cahnHoffman_extension hconv hΩ hMC
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Euc[n + 1])
  let Lclm := ContinuousLinearMap.lsmul ℝ ℝ (E := Euc[n + 1] →L[ℝ] Euc[n + 1])
  let bumpSeq : ℕ → ContDiffBump (0 : Euc[n + 1]) := fun k ↦
    ⟨(2 * ((k : ℝ) + 1))⁻¹, ((k : ℝ) + 1)⁻¹, by positivity,
      inv_strictAnti₀ (by positivity) (by linarith)⟩
  let Ξseq : ℕ → Euc[n + 1] → Euc[n + 1] := fun k ↦
    (bumpSeq k).normed volume ⋆[L, volume] Ξ
  have hrOut_tendsto : Tendsto (fun k : ℕ ↦ (bumpSeq k).rOut) atTop (𝓝 0) := by
    simpa [bumpSeq, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hΞ_loc : LocallyIntegrable Ξ volume := hΞ_cd.continuous.locallyIntegrable
  have hfΞ_cont : Continuous (fderiv ℝ Ξ) := hΞ_cd.continuous_fderiv one_ne_zero
  have hΞseq_smooth : ∀ k : ℕ, ContDiff ℝ 2 (Ξseq k) := fun k ↦
    (bumpSeq k).hasCompactSupport_normed.contDiff_convolution_left (n := 2) L
      (bumpSeq k).contDiff_normed hΞ_loc
  have hlsmul_eq : L.precompR Euc[n + 1] = Lclm := by
    ext c T v; rfl
  have hfderiv_Ξseq : ∀ (k : ℕ) (x : Euc[n + 1]),
      fderiv ℝ (Ξseq k) x = ((bumpSeq k).normed volume ⋆[Lclm, volume] fderiv ℝ Ξ) x :=
    fun k x ↦ by
      have hnormed_loc : LocallyIntegrable ((bumpSeq k).normed volume) volume :=
        (bumpSeq k).continuous_normed.locallyIntegrable
      have hd := (hΞ_cs.hasFDerivAt_convolution_right L hnormed_loc hΞ_cd x).fderiv
      rw [hd, hlsmul_eq]
  let Z : Euc[n + 1] → Euc[n + 1] := skewFlux Ξ
  let Zk : ℕ → Euc[n + 1] → Euc[n + 1] := fun k ↦ skewFlux (Ξseq k)
  have hZk_int0 : ∀ k : ℕ, ∫ x in frontier Ω, inner ℝ (Zk k x) (ν x) ∂μHE[n] = 0 := fun k ↦ by
    have hgg := gaussGreen_c2BoundedOpen hn hΩ hMC.1 (contDiff_skewFlux (hΞseq_smooth k))
    simp_rw [div_skewFlux_eq_zero (hΞseq_smooth k), integral_zero] at hgg
    exact hgg.symm
  obtain ⟨M₀, hM₀⟩ := hΞ_cs.exists_bound_of_continuous hΞ_cd.continuous
  obtain ⟨M₁, hM₁⟩ := (hΞ_cs.fderiv ℝ).exists_bound_of_continuous hfΞ_cont
  have hΞk_bound : ∀ (k : ℕ) (x : Euc[n + 1]), ‖Ξseq k x‖ ≤ 3 * (|M₀| + 1) := fun k x ↦ by
    have hdist : dist (Ξseq k x) (Ξ x) ≤ 2 * (|M₀| + 1) :=
      (bumpSeq k).dist_normed_convolution_le hΞ_cd.continuous.aestronglyMeasurable fun y _ ↦ by
        rw [dist_eq_norm]
        calc ‖Ξ y - Ξ x‖ ≤ ‖Ξ y‖ + ‖Ξ x‖ := norm_sub_le _ _
          _ ≤ M₀ + M₀ := add_le_add (hM₀ y) (hM₀ x)
          _ ≤ 2 * (|M₀| + 1) := by linarith [le_abs_self M₀]
    rw [dist_eq_norm] at hdist
    calc ‖Ξseq k x‖ = ‖(Ξseq k x - Ξ x) + Ξ x‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ξseq k x - Ξ x‖ + ‖Ξ x‖ := norm_add_le _ _
      _ ≤ 2 * (|M₀| + 1) + M₀ := add_le_add hdist (hM₀ x)
      _ ≤ 3 * (|M₀| + 1) := by linarith [le_abs_self M₀]
  have hfΞk_bound : ∀ (k : ℕ) (x : Euc[n + 1]), ‖fderiv ℝ (Ξseq k) x‖ ≤ 3 * (|M₁| + 1) :=
    fun k x ↦ by
      rw [hfderiv_Ξseq k x]
      set conv_x := ((bumpSeq k).normed volume ⋆[Lclm, volume] fderiv ℝ Ξ) x
      have hdist : dist conv_x (fderiv ℝ Ξ x) ≤ 2 * (|M₁| + 1) :=
        (bumpSeq k).dist_normed_convolution_le hfΞ_cont.aestronglyMeasurable fun y _ ↦ by
          rw [dist_eq_norm]
          calc ‖fderiv ℝ Ξ y - fderiv ℝ Ξ x‖ ≤ ‖fderiv ℝ Ξ y‖ + ‖fderiv ℝ Ξ x‖ := norm_sub_le _ _
            _ ≤ M₁ + M₁ := add_le_add (hM₁ y) (hM₁ x)
            _ ≤ 2 * (|M₁| + 1) := by linarith [le_abs_self M₁]
      rw [dist_eq_norm] at hdist
      calc ‖conv_x‖ = ‖(conv_x - fderiv ℝ Ξ x) + fderiv ℝ Ξ x‖ := by rw [sub_add_cancel]
        _ ≤ ‖conv_x - fderiv ℝ Ξ x‖ + ‖fderiv ℝ Ξ x‖ := norm_add_le _ _
        _ ≤ 2 * (|M₁| + 1) + M₁ := add_le_add hdist (hM₁ x)
        _ ≤ 3 * (|M₁| + 1) := by linarith [le_abs_self M₁]
  obtain ⟨Rₓ, hRₓ⟩ := hΩ.isCompact_frontier.isBounded.subset_closedBall (0 : Euc[n + 1])
  let Bnd : ℝ := (n : ℝ) * (3 * (|M₀| + 1)) +
    (3 * (|M₁| + 1)) * (|Rₓ| + 1) * (1 + ((n : ℝ) + 1))
  obtain ⟨Next, hNext_cd, _, hNext_eq⟩ := exists_global_c1_outwardNormal hΩ hMC.1
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ inner ℝ (Zk k x) (ν x))
      (μHE[n].restrict (frontier Ω)) := fun k ↦ by
    have hcont : Continuous (fun x ↦ inner ℝ (Zk k x) (Next x)) :=
      (contDiff_skewFlux (hΞseq_smooth k)).continuous.inner hNext_cd.continuous
    refine hcont.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    rw [hNext_eq x hx]
  have hdom_k : ∀ k : ℕ, ∀ᵐ x ∂μHE[n].restrict (frontier Ω),
      ‖inner ℝ (Zk k x) (ν x)‖ ≤ Bnd := fun k ↦ by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx).1
    have hxR : ‖x‖ ≤ |Rₓ| + 1 := by
      have hb := mem_closedBall_zero_iff.mp (hRₓ hx)
      linarith [le_abs_self Rₓ]
    have hdiv_le : |coordDiv (Ξseq k) x| ≤ ((n : ℝ) + 1) * (3 * (|M₁| + 1)) := by
      unfold coordDiv
      calc |∑ i : Fin (n + 1), inner ℝ (fderiv ℝ (Ξseq k) x e[i]) e[i]|
          ≤ ∑ i : Fin (n + 1), |inner ℝ (fderiv ℝ (Ξseq k) x e[i]) e[i]| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), 3 * (|M₁| + 1) := Finset.sum_le_sum fun i _ ↦ by
            have he1 : ‖(e[i] : Euc[n + 1])‖ = 1 := by simp [PiLp.norm_single]
            calc |inner ℝ (fderiv ℝ (Ξseq k) x e[i]) e[i]|
                ≤ ‖fderiv ℝ (Ξseq k) x e[i]‖ * ‖(e[i] : Euc[n + 1])‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖fderiv ℝ (Ξseq k) x‖ * 1) * 1 := by
                    rw [he1]; gcongr; simpa [he1] using (fderiv ℝ (Ξseq k) x).le_opNorm e[i]
              _ ≤ 3 * (|M₁| + 1) := by simpa using hfΞk_bound k x
        _ = ((n : ℝ) + 1) * (3 * (|M₁| + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    rw [Real.norm_eq_abs]
    calc |inner ℝ (Zk k x) (ν x)| ≤ ‖Zk k x‖ * ‖ν x‖ := abs_real_inner_le_norm _ _
      _ = ‖Zk k x‖ := by rw [hν1, mul_one]
      _ ≤ ‖(n : ℝ) • Ξseq k x‖ + ‖fderiv ℝ (Ξseq k) x x‖ + ‖coordDiv (Ξseq k) x • x‖ := by
            dsimp [Zk, skewFlux]
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (n : ℝ) * (3 * (|M₀| + 1)) + (3 * (|M₁| + 1)) * (|Rₓ| + 1) +
            (((n : ℝ) + 1) * (3 * (|M₁| + 1))) * (|Rₓ| + 1) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
              exact mul_le_mul_of_nonneg_left (hΞk_bound k x) (Nat.cast_nonneg n)
            · exact ((fderiv ℝ (Ξseq k) x).le_opNorm x).trans
                (mul_le_mul (hfΞk_bound k x) hxR (norm_nonneg x) (by positivity))
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul hdiv_le hxR (norm_nonneg x) (by positivity)
      _ = Bnd := by dsimp [Bnd]; ring
  have hlim_pt : ∀ᵐ x ∂μHE[n].restrict (frontier Ω),
      Tendsto (fun k : ℕ ↦ inner ℝ (Zk k x) (ν x)) atTop (𝓝 (inner ℝ (Z x) (ν x))) := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x _
    have ht1 : Tendsto (fun k : ℕ ↦ Ξseq k x) atTop (𝓝 (Ξ x)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous hrOut_tendsto hΞ_cd.continuous x
    have ht2 : Tendsto (fun k : ℕ ↦ fderiv ℝ (Ξseq k) x) atTop (𝓝 (fderiv ℝ Ξ x)) := by
      simp_rw [hfderiv_Ξseq]
      exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut_tendsto hfΞ_cont x
    have ht_app : ∀ v : Euc[n + 1],
        Tendsto (fun k : ℕ ↦ fderiv ℝ (Ξseq k) x v) atTop (𝓝 (fderiv ℝ Ξ x v)) := fun v ↦
      ((ContinuousLinearMap.apply ℝ Euc[n + 1] v).continuous.tendsto _).comp ht2
    have ht_div : Tendsto (fun k : ℕ ↦ coordDiv (Ξseq k) x) atTop (𝓝 (coordDiv Ξ x)) :=
      tendsto_sum_fin fun i ↦ (ht_app e[i]).inner tendsto_const_nhds
    exact (((tendsto_const_nhds.smul ht1).add (ht_app x)).sub
      (ht_div.smul tendsto_const_nhds)).inner tendsto_const_nhds
  have hint_Bnd : IntegrableOn (fun _ : Euc[n + 1] ↦ Bnd) (frontier Ω) μHE[n] :=
    integrableOn_const (hs := hΩ.measure_frontier_lt_top.ne)
  have htend_int := tendsto_integral_of_dominated_convergence (fun _ ↦ Bnd)
    hmeas_k hint_Bnd hdom_k hlim_pt
  have hZ_int0 : ∫ x in frontier Ω, inner ℝ (Z x) (ν x) ∂μHE[n] = 0 :=
    tendsto_nhds_unique htend_int (by simp_rw [hZk_int0]; exact tendsto_const_nhds)
  have hZ_on_fr : ∀ x ∈ frontier Ω,
      inner ℝ (Z x) (ν x) = (n : ℝ) * F (ν x) - HF x * inner ℝ x (ν x) := fun x hx ↦ by
    have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx).1
    have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
    let xT : Euc[n + 1] := x - inner ℝ (ν x) x • ν x
    have hxT_mem : xT ∈ (ℝ ∙ ν x)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν1, one_pow, mul_one,
        real_inner_comm, sub_self]
    have hfxT_mem : fderiv ℝ Ξ x xT ∈ (ℝ ∙ ν x)ᗮ :=
      fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx isOpen_univ (mem_univ x)
        hΞ_cd.contDiffOn (fun y hy ↦ hΞ_fr y hy.2) xT hxT_mem
    have hfxT_orth : inner ℝ (fderiv ℝ Ξ x xT) (ν x) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hfxT_mem
    have hx_split : x = inner ℝ x (ν x) • ν x + xT := by
      dsimp [xT]; rw [real_inner_comm (ν x) x]; abel
    have hfx_eq : fderiv ℝ Ξ x x = inner ℝ x (ν x) • fderiv ℝ Ξ x (ν x) + fderiv ℝ Ξ x xT := by
      conv_lhs => arg 2; rw [hx_split]
      rw [map_add, map_smul]
    have hfx_inner : inner ℝ (fderiv ℝ Ξ x x) (ν x) =
        inner ℝ x (ν x) * inner ℝ (fderiv ℝ Ξ x (ν x)) (ν x) := by
      rw [hfx_eq, inner_add_left, real_inner_smul_left, hfxT_orth, add_zero]
    have hΞ_inner : inner ℝ (Ξ x) (ν x) = F (ν x) := by
      rw [hΞ_fr x hx]
      exact inner_gradient_anisotropicNorm_self hF hconv hν_ne
    dsimp [Z, skewFlux]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hΞ_inner, hfx_inner, hHF_eq x hx]
    unfold coordDiv
    ring
  have : IsFiniteMeasure (μHE[n].restrict (frontier Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_frontier_lt_top⟩
  have hint_F : IntegrableOn (fun x ↦ (n : ℝ) * F (ν x)) (frontier Ω) μHE[n] := by
    have hcont : Continuous (fun x ↦ (n : ℝ) * F (Next x)) :=
      continuous_const.mul (hF.continuous.comp hNext_cd.continuous)
    obtain ⟨C, hC⟩ := hΩ.isCompact_frontier.exists_bound_of_continuousOn hcont.continuousOn
    have hint0 : IntegrableOn (fun x ↦ (n : ℝ) * F (Next x)) (frontier Ω) μHE[n] :=
      Integrable.of_bound hcont.aestronglyMeasurable C (by
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
        exact hC x hx)
    exact hint0.congr_fun (fun x hx ↦ by dsimp; rw [hNext_eq x hx]) isClosed_frontier.measurableSet
  have hint_HFx : IntegrableOn (fun x ↦ HF x * inner ℝ x (ν x)) (frontier Ω) μHE[n] := by
    let HF_ext : Euc[n + 1] → ℝ := fun x ↦
      (coordDiv Ξ x - inner ℝ (fderiv ℝ Ξ x (Next x)) (Next x)) * inner ℝ x (Next x)
    have hdiv_cont : Continuous (coordDiv Ξ) :=
      continuous_sum_fin fun i ↦
        (hfΞ_cont.clm_apply continuous_const).inner continuous_const
    have hcont : Continuous HF_ext :=
      (hdiv_cont.sub
        ((hfΞ_cont.clm_apply hNext_cd.continuous).inner hNext_cd.continuous)).mul
          (continuous_id.inner hNext_cd.continuous)
    obtain ⟨C, hC⟩ := hΩ.isCompact_frontier.exists_bound_of_continuousOn hcont.continuousOn
    have hint0 : IntegrableOn HF_ext (frontier Ω) μHE[n] :=
      Integrable.of_bound hcont.aestronglyMeasurable C (by
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
        exact hC x hx)
    exact hint0.congr_fun
      (fun x hx ↦ by dsimp [HF_ext, coordDiv]; rw [hNext_eq x hx, ← hHF_eq x hx])
      isClosed_frontier.measurableSet
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet hZ_on_fr,
    integral_sub hint_F hint_HFx, sub_eq_zero] at hZ_int0
  rw [anisotropicPerimeter_def, ← integral_const_mul]
  exact hZ_int0

private lemma convex_openWulff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F) (x₀ : E) (t : ℝ) :
    Convex ℝ {x : E | dualNorm F (x - x₀) < t} := by
  have hF₀ : IsAnisotropicNorm (dualNorm F) := isAnisotropicNorm_dualNorm hF
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]; conv_lhs => rw [← h1]
    abel
  rw [hsub]
  calc dualNorm F (a • (x - x₀) + b • (y - x₀))
      ≤ dualNorm F (a • (x - x₀)) + dualNorm F (b • (y - x₀)) := hF₀.map_add_le _ _
    _ = a * dualNorm F (x - x₀) + b * dualNorm F (y - x₀) := by
        rw [hF₀.map_smul_of_nonneg ha, hF₀.map_smul_of_nonneg hb]
    _ < t := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simp [hy]
        · have h1 : a * dualNorm F (x - x₀) < a * t := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * dualNorm F (y - x₀) ≤ b * t := mul_le_mul_of_nonneg_left hy.le hb
          linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]

private lemma subset_of_isPreconnected_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {W Ω : Set E} (hΩ : IsOpen Ω) (hW : IsPreconnected W) (hne : (W ∩ Ω).Nonempty)
    (hdisj : Disjoint W (frontier Ω)) : W ⊆ Ω := by
  have hsub : W ⊆ Ω ∪ (closure Ω)ᶜ := fun y hyW ↦ by
    by_cases hyΩ : y ∈ Ω
    · exact Or.inl hyΩ
    · refine Or.inr fun hycl ↦ disjoint_left.mp hdisj hyW ⟨hycl, ?_⟩
      rwa [hΩ.interior_eq]
  exact hW.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun z hz hzc ↦ hzc (subset_closure hz)) hsub hne

private lemma unitNormal_eq_of_halfspace_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hle : ∀ w : E, inner ℝ u₁ w < 0 → inner ℝ u₂ w ≤ 0) : u₂ = u₁ := by
  have horth : ∀ v : E, inner ℝ u₁ v = 0 → inner ℝ u₂ v = 0 := fun v hv ↦ by
    have hnonpos : ∀ z : E, inner ℝ u₁ z = 0 → inner ℝ u₂ z ≤ 0 := fun z hz ↦ by
      by_contra hpos
      push Not at hpos
      let ε : ℝ := inner ℝ u₂ z / 2
      have hε : 0 < ε := half_pos hpos
      have hlt1 : inner ℝ u₁ (z - ε • u₁) < 0 := by
        rw [inner_sub_right, hz, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁,
          one_pow, mul_one, zero_sub, neg_lt_zero]
        exact hε
      have hle2 := hle (z - ε • u₁) hlt1
      have hcs : inner ℝ u₂ u₁ ≤ 1 := by
        calc inner ℝ u₂ u₁ ≤ ‖u₂‖ * ‖u₁‖ := real_inner_le_norm u₂ u₁
          _ = 1 := by rw [hu₂, hu₁, mul_one]
      rw [inner_sub_right, real_inner_smul_right] at hle2
      have h2ε : inner ℝ u₂ z = 2 * ε := by dsimp [ε]; ring
      nlinarith
    exact le_antisymm (hnonpos v hv) (by simpa [inner_neg_right] using hnonpos (-v) (by simp [hv]))
  have hv0 : inner ℝ u₁ (u₂ - inner ℝ u₁ u₂ • u₁) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁,
      one_pow, mul_one, sub_self]
  have hu2_v := horth _ hv0
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu₂, one_pow,
    real_inner_smul_right, real_inner_comm u₁ u₂] at hu2_v
  have hnn : 0 ≤ inner ℝ u₁ u₂ := by
    have h1 := hle (-u₁) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hu₁]; norm_num)
    rw [inner_neg_right, real_inner_comm] at h1
    linarith
  have h1_prod : inner ℝ u₁ u₂ = 1 := by nlinarith
  have hnorm_diff : ‖u₂ - u₁‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hu₂, hu₁, real_inner_comm u₁ u₂, h1_prod]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))

/-- **Inward Wulff Contact Representation**: for `1 ≤ n`, on any connected `C^2` bounded domain
`Ω ⊆ ℝ^{n+1}` with constant positive anisotropic mean curvature `c > 0`, every interior point
`z ∈ Ω` is realized as `z = x - s • Ξ x` for some `x ∈ frontier Ω` and `s ∈ (0, n / c]` such that
`{w | dualNorm F (w - (x - s • Ξ x)) < s} ⊆ Ω`. -/
theorem exists_inward_wulff_contact {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω)
    {ν Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF)
    (hΞ_cd : ContDiff ℝ 1 Ξ) (hΞ_fr : ∀ x ∈ frontier Ω, Ξ x = gradient F (ν x))
    {c : ℝ} (hc_pos : 0 < c) (hconst : ∀ x ∈ frontier Ω, HF x = c)
    (hne_fr : (frontier Ω).Nonempty) {z : Euc[n + 1]} (hz : z ∈ Ω) :
    ∃ x ∈ frontier Ω, ∃ s ∈ Ioc (0 : ℝ) ((n : ℝ) / c),
      (∀ y ∈ Ωᶜ, s ≤ dualNorm F (y - (x - s • Ξ x))) ∧ x - s • Ξ x = z := by
  have hΩo : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  have hFstar := isAnisotropicNorm_dualNorm hF
  obtain ⟨x, hx_fr, hx_min⟩ :=
    hΩo.isCompact_frontier.exists_isMinOn (f := fun y ↦ dualNorm F (y - z)) hne_fr
      (hFstar.continuous.comp (continuous_id.sub (continuous_const (y := z)))).continuousOn
  let s : ℝ := dualNorm F (x - z)
  have hxz : x - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    subst h
    exact hx_fr.2 (hΩ.1.interior_eq.symm ▸ hz)
  have hs_pos : 0 < s := hFstar.pos_of_ne_zero hxz
  let Wz : Set Euc[n + 1] := {w | dualNorm F (w - z) < s}
  have hWz_sub : Wz ⊆ Ω := by
    refine subset_of_isPreconnected_disjoint_frontier hΩ.1
      (convex_openWulff hF z s).isPreconnected ⟨z, ?_, hz⟩ ?_
    · change dualNorm F (z - z) < s
      simpa using hs_pos
    · refine disjoint_left.mpr fun y hyW hyfr ↦ ?_
      have hle : s ≤ dualNorm F (y - z) := hx_min hyfr
      have hlt : dualNorm F (y - z) < s := hyW
      linarith
  -- Align `ν x` with the unit dual-norm gradient at `x - z`.
  let u₀ : Euc[n + 1] := gradient (dualNorm F) (x - z)
  have hu₀_F : F u₀ = 1 := anisotropicNorm_gradient_dualNorm hF hconv hxz
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, hF.map_zero] at hu₀_F; norm_num at hu₀_F
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let g₁ : Euc[n + 1] := ‖u₀‖⁻¹ • u₀
  have hg₁_norm : ‖g₁‖ = 1 := by
    dsimp [g₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₀_pos), inv_mul_cancel₀ hu₀_pos.ne']
  rcases hMC.1 x hx_fr with ⟨hν1, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hgφ_ne, hν_eq⟩
  have hgφ_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgφ_ne
  have hdu_fd : HasFDerivAt (fun y : Euc[n + 1] ↦ dualNorm F (y - z))
      (InnerProductSpace.toDual ℝ Euc[n + 1] u₀) x := by
    have hd1 : HasFDerivAt (dualNorm F) (InnerProductSpace.toDual ℝ Euc[n + 1] u₀) (x - z) :=
      hasGradientAt_iff_hasFDerivAt.mp
        (((contDiffOn_dualNorm hF hconv).contDiffAt
          (isOpen_compl_singleton.mem_nhds hxz)).differentiableAt (by norm_num)).hasGradientAt
    exact (hd1.comp x ((hasFDerivAt_id x).sub_const z)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  have hhalf : ∀ w : Euc[n + 1], inner ℝ g₁ w < 0 → inner ℝ (ν x) w ≤ 0 := fun w hw ↦ by
    have huw : inner ℝ u₀ w < 0 := by
      dsimp [g₁] at hw; rw [real_inner_smul_left] at hw
      by_contra hge; push Not at hge
      exact (not_le_of_gt hw) (mul_nonneg (inv_nonneg.mpr hu₀_pos.le) hge)
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • w) w 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
    have hd_du : HasDerivAt (fun r : ℝ ↦ dualNorm F ((x + r • w) - z)) (inner ℝ u₀ w) 0 := by
      let ψ_du : Euc[n + 1] → ℝ := fun y ↦ dualNorm F (y - z)
      have hfd0 : HasFDerivAt ψ_du
          (InnerProductSpace.toDual ℝ Euc[n + 1] u₀) (x + (0 : ℝ) • w) := by
        simpa [ψ_du] using hdu_fd
      have hc := HasFDerivAt.comp_hasDerivAt 0 hfd0 hlin
      exact hc.congr_deriv InnerProductSpace.toDual_apply_apply
    have hd_φ : HasDerivAt (fun r : ℝ ↦ φ (x + r • w)) (inner ℝ (gradient φ x) w) 0 := by
      have hfd0 : HasFDerivAt φ
          (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) (x + (0 : ℝ) • w) := by
        simpa using hφ_fd
      have hc : HasDerivAt (fun r : ℝ ↦ φ (x + r • w))
          ((InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) w) 0 :=
        hfd0.comp_hasDerivAt 0 hlin
      exact hc.congr_deriv InnerProductSpace.toDual_apply_apply
    have ht_du := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_du.hasDerivWithinAt
    have ht_φ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_φ.hasDerivWithinAt
    have hφx0 : φ (x + (0 : ℝ) • w) = 0 := by simp [(hφfr x hxU).mp hx_fr]
    have hdu0 : dualNorm F ((x + (0 : ℝ) • w) - z) = s := by simp [s]
    have hev_φ : ∀ᶠ r in 𝓝[>] (0 : ℝ), slope (fun r' ↦ φ (x + r' • w)) 0 r ≤ 0 := by
      have hcont_lin : ContinuousAt (fun r : ℝ ↦ x + r • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hU_nhds : (fun r : ℝ ↦ x + r • w) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        hcont_lin.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
      filter_upwards [ht_du.eventually (gt_mem_nhds huw), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hU_nhds] with r hr_du hr_pos hr_U
      rw [slope_def_field, hdu0, sub_zero, div_lt_iff₀ hr_pos, zero_mul, sub_lt_iff_lt_add,
        zero_add] at hr_du
      have hmem_Ω : x + r • w ∈ Ω := hWz_sub hr_du
      have hφ_lt : φ (x + r • w) < 0 := (hφΩ _ hr_U).mp hmem_Ω
      rw [slope_def_field, hφx0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hφ_lt.le hr_pos.le
    have hle_grad : inner ℝ (gradient φ x) w ≤ 0 := le_of_tendsto ht_φ hev_φ
    rw [hν_eq, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hgφ_pos.le) hle_grad
  have hν_eq_g₁ : ν x = g₁ := unitNormal_eq_of_halfspace_le hg₁_norm hν1 hhalf
  have hCH_eq : gradient F (ν x) = s⁻¹ • (x - z) := by
    rw [hν_eq_g₁]
    dsimp [g₁, u₀]
    rw [gradient_anisotropicNorm_smul_pos hF hconv hu₀_ne (inv_pos.mpr hu₀_pos),
      gradient_F_gradient_dualNorm hF hconv hxz]
  have hcenter_eq : x - s • Ξ x = z := by
    rw [hΞ_fr x hx_fr, hCH_eq, smul_inv_smul₀ hs_pos.ne' (x - z), sub_sub_cancel]
  have hinsc : {w : Euc[n + 1] | dualNorm F (w - (x - s • gradient F (ν x))) < s} ⊆ Ω := by
    have h1 : x - s • gradient F (ν x) = z := by rw [← hΞ_fr x hx_fr]; exact hcenter_eq
    simpa [h1] using hWz_sub
  have hsHF_le : s * HF x ≤ (n : ℝ) :=
    (inscribed_wulff_det_bound hn hF hconv hMC hx_fr isOpen_univ (mem_univ x) hΞ_cd.contDiffOn
      (fun w hw ↦ hΞ_fr w hw.2) hs_pos hinsc).1
  rw [hconst x hx_fr] at hsHF_le
  have hs_le : s ≤ (n : ℝ) / c := (le_div_iff₀ hc_pos).mpr hsHF_le
  refine ⟨x, hx_fr, s, ⟨hs_pos, hs_le⟩, fun y hyc ↦ ?_, hcenter_eq⟩
  rw [hcenter_eq]
  by_contra hlt
  push Not at hlt
  exact hyc (hWz_sub hlt)

end HypersurfaceRigidity
