/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.BallRobinSchauder
public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Casimir Spectral Regularity and Smooth Harmonic Robin Bootstrap on the Unit Ball

Lifts rotational Hölder regularity `IsSphereRotHolder m k` on `S^m` (`1 ≤ m`) to
`ConformalGeometry.SphereSobolevH` via the $\mathfrak{so}(m+1)$ Casimir identity, proves uniform
ambient harmonic-polynomial derivative bounds for all `1 ≤ m`, and sums degree-cutoff harmonic
projections to construct `F ∈ C^∞(ℝ^{m+1})` solving the nonlinear Robin problem for `u₁`.

## Main declarations
* `PaperLib.PDE.sum_planarRotGen_sq`, `PaperLib.PDE.exists_sphereSobolevH_of_isSphereRotHolder`
* `PaperLib.PDE.exists_norm_iteratedFDeriv_eval_le_of_one_le`
* `PaperLib.PDE.exists_smooth_harmonic_robin_of_weak_solution`
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PaperLib.PDE

/-! ### 1. Casimir Operator on Homogeneous Harmonic Polynomials -/

/-- Sum of squares of planar rotation generators on `ℝ^{m+1}`:
`∑ i, ∑ j, planarRotGen i j (planarRotGen i j x) = -(2 * m) • x`. -/
theorem sum_planarRotGen_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      planarRotGen i j (planarRotGen i j x)) = -(2 * (m : ℝ)) • x := by
  ext k
  change EuclideanSpace.proj k (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    planarRotGen i j (planarRotGen i j x)) = EuclideanSpace.proj k (-(2 * (m : ℝ)) • x)
  simp only [map_sum, map_smul, EuclideanSpace.coe_proj, smul_eq_mul]
  have hterm (i j : Fin (m + 1)) : (planarRotGen i j (planarRotGen i j x)) k =
      (if i = k then if j = k then 0 else -x k else 0) +
        (if j = k then if i = k then 0 else -x k else 0) := by
    simp only [planarRotGen_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs <;> subst_vars <;> first | contradiction | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if i = k then if j = k then (0 : ℝ) else -x k else 0)) = -(m : ℝ) * x k := by
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]
    simp only [↓reduceIte]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun j hj ↦ (by simp [(Finset.mem_erase.mp hj).1] :
      (if j = k then (0 : ℝ) else -x k) = -x k), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if j = k then if i = k then (0 : ℝ) else -x k else 0)) = -(m : ℝ) * x k := by
    rw [Finset.sum_comm]; exact h1
  rw [h1, h2]; ring

private lemma sum_bilinear_planarRotGen {m : ℕ}
    (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (hB : ∀ u w, B u w = B w u) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B (planarRotGen i j x) (planarRotGen i j x)) =
      2 * ‖x‖ ^ 2 * (∑ i : Fin (m + 1),
        B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) - 2 * B x x := by
  let e : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦ EuclideanSpace.single i 1
  have hx_sum : (∑ i : Fin (m + 1), x i • e i) = x := by
    simpa [e] using (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr x
  have hexp (i j : Fin (m + 1)) : B (planarRotGen i j x) (planarRotGen i j x) =
      (x j) ^ 2 * B (e i) (e i) + (x i) ^ 2 * B (e j) (e j) - 2 * (x i * x j * B (e i) (e j)) := by
    change B (x j • e i - x i • e j) (x j • e i - x i • e j) = _
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]; rw [hB (e j) (e i)]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (x j) ^ 2 * B (e i) (e i)) =
      ‖x‖ ^ 2 * ∑ i : Fin (m + 1), B (e i) (e i) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
  have hs2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (x i) ^ 2 * B (e j) (e j)) =
      ‖x‖ ^ 2 * ∑ j : Fin (m + 1), B (e j) (e j) := by rw [Finset.sum_comm]; exact hs1
  have hs3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), 2 * (x i * x j * B (e i) (e j))) =
      2 * B x x := by
    conv_rhs => rw [← hx_sum]
    simp_rw [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB (e j) (e i)]; ring
  rw [hs1, hs2, hs3]; ring

private lemma euler_fderiv_eval {m d : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsHomogeneous d) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ MvPolynomial.eval y p) z z =
      (d : ℝ) * MvPolynomial.eval z p := by
  let VP : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ MvPolynomial.eval y p
  have hVP : ContDiff ℝ ∞ VP :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap p).contDiff
  have hVP_diff : DifferentiableAt ℝ VP ((1 : ℝ) • z) :=
    ((hVP.of_le (by simp)).differentiable one_ne_zero) _
  have hd1 : HasDerivAt (VP ∘ fun t : ℝ ↦ t • z) (fderiv ℝ VP z z) 1 :=
    (hVP_diff.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id' (1 : ℝ)).smul_const z)).congr_deriv (by rw [one_smul])
  have hscale : (VP ∘ fun t : ℝ ↦ t • z) = fun t : ℝ ↦ t ^ d * VP z :=
    funext fun t ↦ hp.eval_smul t (fun r ↦ z r)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ d * VP z) ((d : ℝ) * VP z) 1 := by
    convert (hasDerivAt_pow d (1 : ℝ)).mul_const (VP z) using 1; rw [one_pow, mul_one]
  rw [hscale] at hd1; exact hd1.unique hd2

private lemma euler_snd_fderiv_eval {m d : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsHomogeneous d) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ MvPolynomial.eval y p)) z z z =
      (d : ℝ) * ((d : ℝ) - 1) * MvPolynomial.eval z p := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let VP : E → ℝ := fun y ↦ MvPolynomial.eval y p
  have hVP : ContDiff ℝ ∞ VP :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap p).contDiff
  let Φ : E → ℝ := fun y ↦ fderiv ℝ VP y y
  have hΦ_eq : Φ = fun y ↦ (d : ℝ) * VP y := funext (euler_fderiv_eval hp)
  have hfd1 : HasFDerivAt Φ
      ((fderiv ℝ VP z).comp (ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ (fderiv ℝ VP) z).flip (id z)) z :=
    ((hVP.contDiffAt (x := z)).hasFDerivAt_fderiv (by simp)).clm_apply (hasFDerivAt_id z)
  have hfd2 : HasFDerivAt Φ ((d : ℝ) • fderiv ℝ VP z) z := by
    rw [hΦ_eq]
    exact (((hVP.of_le (by simp)).differentiable one_ne_zero) z).hasFDerivAt.const_mul (d : ℝ)
  have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L z) (hfd1.unique hfd2)
  simp only [add_apply, ContinuousLinearMap.flip_apply, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul] at heq
  have hev : fderiv ℝ VP z z = (d : ℝ) * VP z := euler_fderiv_eval hp z
  rw [hev] at heq; dsimp [VP] at heq; linear_combination heq

private def rotLie₁ {m : ℕ} (i j : Fin (m + 1))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  fderiv ℝ f z (planarRotGen i j z)

private lemma contDiff_rotLie₁ {m : ℕ} (i j : Fin (m + 1))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rotLie₁ i j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (planarRotGen i j).contDiff

private lemma sum_rotLie₂_harmonic_on_sphere {m d : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      rotLie₁ i j (rotLie₁ i j
        (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ MvPolynomial.eval y p)) x) =
      -2 * (d : ℝ) * ((d : ℝ) + (m : ℝ) - 1) * MvPolynomial.eval (x : _) p := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let VP : E → ℝ := fun y ↦ MvPolynomial.eval y p
  obtain ⟨hphom, hpΔ⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  have hVP : ContDiff ℝ ∞ VP :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap p).contDiff
  have hlie2 (i j : Fin (m + 1)) :
      rotLie₁ i j (rotLie₁ i j VP) x =
        fderiv ℝ (fderiv ℝ VP) x (planarRotGen i j x) (planarRotGen i j x) +
          fderiv ℝ VP x (planarRotGen i j (planarRotGen i j x)) := by
    have hfd : HasFDerivAt (rotLie₁ i j VP)
        ((fderiv ℝ VP x).comp (planarRotGen i j) +
          (fderiv ℝ (fderiv ℝ VP) x).flip (planarRotGen i j x)) x :=
      ((hVP.contDiffAt (x := (x : E))).hasFDerivAt_fderiv (by simp)).clm_apply
        (planarRotGen i j).hasFDerivAt
    have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L (planarRotGen i j x)) hfd.fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h1
    exact h1.trans (add_comm _ _)
  change (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), rotLie₁ i j (rotLie₁ i j VP) x) = _
  simp_rw [hlie2, Finset.sum_add_distrib]
  have hsymm : ∀ u w : E, fderiv ℝ (fderiv ℝ VP) x u w = fderiv ℝ (fderiv ℝ VP) x w u :=
    fun u w ↦ ((hVP.contDiffAt (x := (x : E))).isSymmSndFDerivAt (by simp)).eq u w
  have htrace : (∑ i : Fin (m + 1),
      fderiv ℝ (fderiv ℝ VP) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = 0 := by
    have hlap : Δ VP x = 0 := by
      change Δ (fun y : E ↦ MvPolynomial.eval y p) x = 0
      rw [congrFun (MvPolynomial.laplacian_eval_euclidean p) x, hpΔ, map_zero]
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
      ((hVP.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)] at hlap
    have hterm (i : Fin (m + 1)) :
        fderiv ℝ (fun y ↦ fderiv ℝ VP y (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) x
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
          fderiv ℝ (fderiv ℝ VP) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      have hd := (hVP.contDiffAt (x := (x : E))).hasFDerivAt_fderiv_apply (by simp)
        (EuclideanSpace.single i 1)
      simpa [EuclideanSpace.basisFun_apply] using
        congrArg (fun L : E →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hd.fderiv
    rwa [Finset.sum_congr rfl fun i _ ↦ hterm i] at hlap
  have hs1 := sum_bilinear_planarRotGen (fderiv ℝ (fderiv ℝ VP) x) hsymm (x : E)
  rw [norm_eq_of_mem_sphere x, htrace, euler_snd_fderiv_eval hphom x] at hs1
  have hs2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      fderiv ℝ VP x (planarRotGen i j (planarRotGen i j x))) =
      -(2 * (m : ℝ)) * ((d : ℝ) * VP x) := by
    simp_rw [← map_sum]
    rw [sum_planarRotGen_sq, map_smul, smul_eq_mul, euler_fderiv_eval hphom x]
  rw [hs1, hs2]; dsimp [VP]; ring

/-! ### 2. Rotational Integration by Parts and `H^s(S^m)` Lift -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_rotSphere_eq {m : ℕ} (i j : Fin (m + 1)) (θ : ℝ)
    (F : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) :
    ∫ x, F (rotSphere i j θ x) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∫ x, F x ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Q := planarRotMap i j θ
  have hsub : rotSphere i j θ = Subtype.map Q (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [Q.norm_map, hx]) :=
    funext fun x ↦ Subtype.ext (coe_rotSphere i j θ x)
  have hpres : (volume : Measure E).toSphere.map (rotSphere i j θ) =
      (volume : Measure E).toSphere := by
    rw [hsub, LinearIsometryEquiv.map_toSphere Q volume, Q.measurePreserving.map_eq]
  have hmeas_rot (α : ℝ) : Measurable (rotSphere i j α) := by
    have heq : rotSphere i j α = fun x : sphere (0 : E) 1 ↦ ⟨planarRotMap i j α x, by simp⟩ :=
      funext fun x ↦ Subtype.ext (coe_rotSphere i j α x)
    rw [heq]; exact ((planarRotMap i j α).continuous.comp continuous_subtype_val).subtype_mk _
      |>.measurable
  have hemb : MeasurableEmbedding (rotSphere i j θ) := by
    refine ⟨fun a b hab ↦ Subtype.ext (Q.injective (by
        simpa only [coe_rotSphere] using congrArg Subtype.val hab)), hmeas_rot θ, fun s hs ↦ ?_⟩
    have hinv : rotSphere i j θ '' s = rotSphere i j (-θ) ⁻¹' s := by
      ext y; simp only [mem_image, mem_preimage]
      refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨rotSphere i j (-θ) y, hy, Subtype.ext ?_⟩⟩
      · rw [← hzy]; convert hz using 1; apply Subtype.ext
        rw [coe_rotSphere, coe_rotSphere, ← planarRotMap_add, neg_add_cancel, planarRotMap_zero]
        rfl
      · rw [coe_rotSphere, coe_rotSphere, ← planarRotMap_add, add_neg_cancel, planarRotMap_zero]
        rfl
    rw [hinv]; exact hmeas_rot (-θ) hs
  conv_rhs => rw [← hpres]
  exact (hemb.integral_map F).symm

private lemma integral_mul_rot_deriv_eq_neg {m : ℕ} (i j : Fin (m + 1))
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {h dh : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh_cont : Continuous h) (hdh_cont : Continuous dh)
    (hderiv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      HasDerivAt (fun θ : ℝ ↦ h (rotSphere i j θ x)) (dh x) 0) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ψ x * dh x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      -∫ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, rotLie₁ i j ψ x * h x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1)); let σ := (volume : Measure E).toSphere
  have hcont_rot (α : ℝ) : Continuous (rotSphere i j α) :=
    ((planarRotMap i j α).continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by simp
  obtain ⟨M_h, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh_cont.continuousOn
  obtain ⟨M_dh, hMdh⟩ := isCompact_univ.exists_bound_of_continuousOn hdh_cont.continuousOn
  obtain ⟨M_ψ, hMψ⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨M_dψ, hMdψ⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).continuousOn
  let θ_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hθ_pos (n : ℕ) : 0 < θ_seq n := by dsimp [θ_seq]; positivity
  have hθ_tend0 : Tendsto θ_seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hθ_tend : Tendsto θ_seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ_tend0, Eventually.of_forall fun n ↦ (hθ_pos n).ne'⟩
  let F_lhs : ℕ → sphere (0 : E) 1 → ℝ := fun n x ↦
    ψ x * ((θ_seq n)⁻¹ * (h (rotSphere i j (θ_seq n) x) - h x))
  let F_rhs : ℕ → sphere (0 : E) 1 → ℝ := fun n x ↦
    ((θ_seq n)⁻¹ * (ψ (planarRotMap i j (-θ_seq n) x) - ψ x)) * h x
  have h_eq_n (n : ℕ) : ∫ x, F_lhs n x ∂σ = ∫ x, F_rhs n x ∂σ := by
    have h1 : ∫ x, ψ x * h (rotSphere i j (θ_seq n) x) ∂σ =
        ∫ x, ψ (planarRotMap i j (-θ_seq n) x) * h x ∂σ := by
      conv_rhs => rw [← integral_rotSphere_eq i j (θ_seq n)
        (fun y ↦ ψ (planarRotMap i j (-θ_seq n) y) * h y)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hc : planarRotMap i j (-θ_seq n) (rotSphere i j (θ_seq n) x) = (x : E) := by
        change planarRotMap i j (-θ_seq n) (planarRotMap i j (θ_seq n) x) = x
        rw [← planarRotMap_add, neg_add_cancel, planarRotMap_zero]; rfl
      dsimp only; rw [hc]
    have hint_rot : Integrable (fun x : sphere (0 : E) 1 ↦ ψ x * h (rotSphere i j (θ_seq n) x)) σ :=
      ((hψ.continuous.comp continuous_subtype_val).mul
        (hh_cont.comp (hcont_rot (θ_seq n)))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_ψh : Integrable (fun x : sphere (0 : E) 1 ↦ ψ x * h x) σ :=
      ((hψ.continuous.comp continuous_subtype_val).mul hh_cont
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_ψneg : Integrable (fun x : sphere (0 : E) 1 ↦
        ψ (planarRotMap i j (-θ_seq n) x) * h x) σ :=
      ((hψ.continuous.comp ((planarRotMap i j (-θ_seq n)).continuous.comp continuous_subtype_val)
        ).mul hh_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hl : ∫ x, F_lhs n x ∂σ =
        (θ_seq n)⁻¹ * (∫ x, ψ x * h (rotSphere i j (θ_seq n) x) ∂σ - ∫ x, ψ x * h x ∂σ) := by
      rw [← integral_sub hint_rot hint_ψh, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [F_lhs]; ring)
    have hr : ∫ x, F_rhs n x ∂σ =
        (θ_seq n)⁻¹ * (∫ x, ψ (planarRotMap i j (-θ_seq n) x) * h x ∂σ - ∫ x, ψ x * h x ∂σ) := by
      rw [← integral_sub hint_ψneg hint_ψh, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [F_rhs]; ring)
    rw [hl, hr, h1]
  have hlim_lhs : Tendsto (fun n ↦ ∫ x, F_lhs n x ∂σ) atTop
      (𝓝 (∫ x : sphere (0 : E) 1, ψ x * dh x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M_ψ 0 * max M_dh 0)
      (fun n ↦ ((hψ.continuous.comp continuous_subtype_val).mul
        (continuous_const.mul ((hh_cont.comp (hcont_rot (θ_seq n))
          ).sub hh_cont))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := max M_dh 0)
        (f := fun τ : ℝ ↦ h (rotSphere i j τ x))
        (fun τ _ ↦ (hasDerivAt_rotSphere_of_one hderiv τ x).hasDerivWithinAt)
        (fun τ _ ↦ (hMdh (rotSphere i j τ x) (mem_univ _)).trans (le_max_left M_dh 0))
        (convex_Icc 0 (θ_seq n)) (left_mem_Icc.mpr (hθ_pos n).le) (right_mem_Icc.mpr (hθ_pos n).le)
      rw [rotSphere_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
        abs_of_pos (hθ_pos n)] at hmvt
      have hquot : |(θ_seq n)⁻¹ * (h (rotSphere i j (θ_seq n) x) - h x)| ≤ max M_dh 0 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hθ_pos n))]
        exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (hθ_pos n).le)).trans_eq
          (by field_simp [(hθ_pos n).ne'])
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs (ψ x) ▸ hMψ x (sphere_subset_closedBall x.2)).trans
        (le_max_left M_ψ 0)) hquot (abs_nonneg _) (le_max_right M_ψ 0)
    · have hslope := (hderiv x).tendsto_slope_zero.comp hθ_tend
      exact tendsto_const_nhds.mul (hslope.congr fun n ↦ by simp [rotSphere_zero])
  have hcurve_neg (x : sphere (0 : E) 1) (τ : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ψ (planarRotMap i j (-s) x))
        (-rotLie₁ i j ψ (planarRotMap i j (-τ) x)) τ :=
    (((hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (-τ)
      (hasDerivAt_planarRotMap m i j (-τ) (x : E))).comp τ (hasDerivAt_id' τ).neg).congr_deriv
      (by dsimp [rotLie₁]; ring)
  have hlim_rhs : Tendsto (fun n ↦ ∫ x, F_rhs n x ∂σ) atTop
      (𝓝 (∫ x : sphere (0 : E) 1, -rotLie₁ i j ψ x * h x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M_dψ 0 * max M_h 0)
      (fun n ↦ ((continuous_const.mul ((hψ.continuous.comp
          ((planarRotMap i j (-θ_seq n)).continuous.comp continuous_subtype_val)).sub
          (hψ.continuous.comp continuous_subtype_val))).mul hh_cont).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := max M_dψ 0)
        (f := fun τ : ℝ ↦ ψ (planarRotMap i j (-τ) x))
        (fun τ _ ↦ (hcurve_neg x τ).hasDerivWithinAt)
        (fun τ _ ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          have hz_mem : planarRotMap i j (-τ) (x : E) ∈ closedBall (0 : E) 1 := by
            rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere x]
          have hrg : ‖planarRotGen i j (planarRotMap i j (-τ) (x : E))‖ ≤ 1 :=
            (norm_planarRotGen_apply_le i j _).trans_eq
              (((planarRotMap i j (-τ)).norm_map x).trans (norm_eq_of_mem_sphere x))
          exact ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hrg (norm_nonneg _))).trans
            (by simpa only [mul_one] using (hMdψ _ hz_mem).trans (le_max_left M_dψ 0)))
        (convex_Icc 0 (θ_seq n)) (left_mem_Icc.mpr (hθ_pos n).le) (right_mem_Icc.mpr (hθ_pos n).le)
      have h0 : planarRotMap i j (-(0 : ℝ)) (x : E) = x := by simp
      rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos (hθ_pos n)] at hmvt
      have hquot : |(θ_seq n)⁻¹ * (ψ (planarRotMap i j (-θ_seq n) x) - ψ x)| ≤ max M_dψ 0 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hθ_pos n))]
        exact (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (hθ_pos n).le)).trans_eq
          (by field_simp [(hθ_pos n).ne'])
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hquot ((Real.norm_eq_abs (h x) ▸ hMh x (mem_univ x)).trans
        (le_max_left M_h 0)) (abs_nonneg _) (le_max_right M_dψ 0)
    · have h0 : HasDerivAt (fun s : ℝ ↦ ψ (planarRotMap i j (-s) x)) (-rotLie₁ i j ψ x) 0 := by
        simpa using hcurve_neg x 0
      have hsl : Tendsto (fun n ↦ (θ_seq n)⁻¹ * (ψ (planarRotMap i j (-θ_seq n) x) - ψ x))
          atTop (𝓝 (-rotLie₁ i j ψ x)) :=
        (h0.tendsto_slope_zero.comp hθ_tend).congr fun n ↦ by simp [smul_eq_mul]
      exact hsl.mul tendsto_const_nhds
  rw [tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (h_eq_n n).symm), ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma isSphereRotHolder_sum_finset {ι : Type*} {m k : ℕ} (s : Finset ι)
    {f : ι → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf : ∀ i ∈ s, IsSphereRotHolder m k (f i)) :
    IsSphereRotHolder m k (fun x ↦ ∑ i ∈ s, f i x) := by
  have h0 : ∀ r, IsSphereRotHolder m r
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ (0 : ℝ)) := fun r ↦ by
    induction r with
    | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
    | succ r ihr => exact ⟨⟨0, le_rfl, fun _ _ ↦ by simp⟩,
        fun _ _ ↦ ⟨fun _ ↦ 0, ihr, fun _ ↦ hasDerivAt_const 0 0⟩⟩
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0 k
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact IsSphereRotHolder.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_casimir_step_of_isSphereRotHolder {m k : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ} (hh : IsSphereRotHolder m (k + 2) h) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (hg : IsSphereRotHolder m k g),
      ∀ idx : ConformalGeometry.SphereHarmonicIdx m,
        ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2
            (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
            ⟨g, IsSphereRotHolder.continuous hg⟩) idx =
          (1 + (idx.1 : ℝ) * ((idx.1 : ℝ) + (m : ℝ) - 1)) *
            ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2
              (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
              ⟨h, IsSphereRotHolder.continuous (k := k + 2) hh⟩) idx := by
  let E := EuclideanSpace ℝ (Fin (m + 1)); let σ := (volume : Measure E).toSphere
  have hh_cont : Continuous h := IsSphereRotHolder.continuous (k := k + 2) hh
  choose d1 hd1_reg hd1_deriv using fun i j : Fin (m + 1) ↦ hh.2 i j
  choose d2 hd2_reg hd2_deriv using fun i j : Fin (m + 1) ↦ (hd1_reg i j).2 i j
  have hsum_reg : IsSphereRotHolder m k
      (fun x : sphere (0 : E) 1 ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d2 i j x) :=
    isSphereRotHolder_sum_finset _ fun i _ ↦ isSphereRotHolder_sum_finset _ fun j _ ↦ hd2_reg i j
  let g : sphere (0 : E) 1 → ℝ :=
    fun x ↦ h x + (-1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d2 i j x
  have hg_reg : IsSphereRotHolder m k g :=
    IsSphereRotHolder.add (IsSphereRotHolder.mono (by omega : k ≤ k + 2) hh)
      (IsSphereRotHolder.const_mul (-1 / 2) hsum_reg)
  refine ⟨g, hg_reg, fun idx ↦ ?_⟩
  rcases MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx with
    ⟨Y, hY_mem, hY_lp⟩
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY_mem with ⟨P, hP, rfl⟩
  let VP : E → ℝ := fun y ↦ MvPolynomial.eval y P
  have hVP : ContDiff ℝ ∞ VP := (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap P).contDiff
  have hcoeff (f : C(sphere (0 : E) 1, ℝ)) :
      ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ f) idx =
        ∫ x, VP x * f x ∂σ := by
    rw [ConformalGeometry.sphereHarmonicCoeff_eq_inner, ← hY_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(MvPolynomial.sphereEval P).coeFn_toLp (p := 2) (𝕜 := ℝ) σ,
      f.coeFn_toLp (p := 2) (𝕜 := ℝ) σ] with x hx1 hx2
    change ⟪(ContinuousMap.toLp 2 σ ℝ _) x, (ContinuousMap.toLp 2 σ ℝ f) x⟫_ℝ = _
    rw [hx1, hx2, MvPolynomial.sphereEval_apply]; simp [VP, mul_comm]
  rw [hcoeff ⟨g, IsSphereRotHolder.continuous hg_reg⟩, hcoeff ⟨h, hh_cont⟩]
  have hibp2 (i j : Fin (m + 1)) : ∫ x : sphere (0 : E) 1, VP x * d2 i j x ∂σ =
      ∫ x : sphere (0 : E) 1, rotLie₁ i j (rotLie₁ i j VP) x * h x ∂σ := by
    rw [integral_mul_rot_deriv_eq_neg i j (hVP.of_le (by simp))
      (IsSphereRotHolder.continuous (k := k + 1) (hd1_reg i j))
      (IsSphereRotHolder.continuous (hd2_reg i j)) (hd2_deriv i j),
      integral_mul_rot_deriv_eq_neg i j ((contDiff_rotLie₁ i j hVP).of_le (by simp))
        hh_cont (IsSphereRotHolder.continuous (k := k + 1) (hd1_reg i j)) (hd1_deriv i j), neg_neg]
  have hint_h : Integrable (fun x : sphere (0 : E) 1 ↦ VP x * h x) σ :=
    ((hVP.continuous.comp continuous_subtype_val).mul hh_cont
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_d2 (i j : Fin (m + 1)) : Integrable (fun x : sphere (0 : E) 1 ↦ VP x * d2 i j x) σ :=
    ((hVP.continuous.comp continuous_subtype_val).mul (IsSphereRotHolder.continuous (hd2_reg i j))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_lie2 (i j : Fin (m + 1)) :
      Integrable (fun x : sphere (0 : E) 1 ↦ rotLie₁ i j (rotLie₁ i j VP) x * h x) σ :=
    (((contDiff_rotLie₁ i j (contDiff_rotLie₁ i j hVP)).continuous.comp continuous_subtype_val
      ).mul hh_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_d2_int :
      ∫ x : sphere (0 : E) 1, VP x * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d2 i j x) ∂σ =
        -2 * (idx.1 : ℝ) * ((idx.1 : ℝ) + (m : ℝ) - 1) * ∫ x : sphere (0 : E) 1, VP x * h x ∂σ := by
    simp_rw [Finset.mul_sum]
    rw [integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_d2 i j]
    have h1 : (∑ i : Fin (m + 1), ∫ x, ∑ j : Fin (m + 1), VP x * d2 i j x ∂σ) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x, rotLie₁ i j (rotLie₁ i j VP) x * h x ∂σ :=
      Finset.sum_congr rfl fun i _ ↦ (integral_sum_finset _ fun j _ ↦ hint_d2 i j).trans
        (Finset.sum_congr rfl fun j _ ↦ hibp2 i j)
    have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∫ x, rotLie₁ i j (rotLie₁ i j VP) x * h x ∂σ) =
        ∑ i : Fin (m + 1), ∫ x, ∑ j : Fin (m + 1), rotLie₁ i j (rotLie₁ i j VP) x * h x ∂σ :=
      Finset.sum_congr rfl fun i _ ↦ (integral_sum_finset _ fun j _ ↦ hint_lie2 i j).symm
    rw [h1, h2, ← integral_sum_finset _ fun i _ ↦
        integrable_sum_finset _ fun j _ ↦ hint_lie2 i j, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp_rw [← Finset.sum_mul]; rw [sum_rotLie₂_harmonic_on_sphere hP x]; dsimp [VP]; ring
  have hg_split : (fun x : sphere (0 : E) 1 ↦ VP x * g x) = fun x : sphere (0 : E) 1 ↦
      VP x * h x + (-1 / 2 : ℝ) * (VP x * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d2 i j x) := by
    ext x; dsimp [g]; ring
  have hint_sum : Integrable (fun x : sphere (0 : E) 1 ↦
      VP x * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), d2 i j x) σ := by
    simp_rw [Finset.mul_sum]
    exact integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_d2 i j
  change ∫ x, VP x * g x ∂σ = _
  rw [hg_split, integral_add hint_h (hint_sum.const_mul (-1 / 2)), integral_const_mul, hsum_d2_int]
  dsimp only [ContinuousMap.coe_mk]; ring

/-- **Casimir rotational-to-Sobolev lift**: for every `m, s : ℕ`, if
`IsSphereRotHolder m (2 * s) h`, then `h` defines an element of `SphereSobolevH s m`. -/
theorem exists_sphereSobolevH_of_isSphereRotHolder {m s : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : IsSphereRotHolder m (2 * s) h) :
    ∃ u : ConformalGeometry.SphereSobolevH s m,
      u.toLp = ContinuousMap.toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
        ⟨h, IsSphereRotHolder.continuous (k := 2 * s) hh⟩ := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  induction s generalizing h with
  | zero =>
    let fh := ContinuousMap.toLp 2 σ ℝ ⟨h, IsSphereRotHolder.continuous (k := 0) hh⟩
    exact ⟨⟨fh, by
      simpa only [ConformalGeometry.sphereSobolevWeight_zero_left, one_mul] using
        ConformalGeometry.summable_sq_sphereHarmonicCoeff m fh⟩, rfl⟩
  | succ s ih =>
    obtain ⟨g, hg_reg, hg_coeff⟩ := exists_casimir_step_of_isSphereRotHolder (k := 2 * s) hh
    obtain ⟨u_g, hu_g⟩ := ih hg_reg
    let fh := ContinuousMap.toLp 2 σ ℝ ⟨h, IsSphereRotHolder.continuous (k := 2 * (s + 1)) hh⟩
    refine ⟨⟨fh, Summable.of_nonneg_of_le
      (fun idx ↦ mul_nonneg (ConformalGeometry.sphereSobolevWeight_pos (s + 1) m idx.1).le
        (sq_nonneg _)) (fun idx ↦ ?_) u_g.summable_weight⟩, rfl⟩
    have hc := hg_coeff idx; rw [← hu_g] at hc
    have hw1 : 1 ≤ 1 + (idx.1 : ℝ) * ((idx.1 : ℝ) + (m : ℝ) - 1) := by
      simpa [ConformalGeometry.sphereSobolevWeight_def] using
        ConformalGeometry.one_le_sphereSobolevWeight 1 m idx.1
    rw [ConformalGeometry.sphereSobolevWeight_succ_left]
    have hle : (1 + (idx.1 : ℝ) * ((idx.1 : ℝ) + (m : ℝ) - 1)) ≤
        (1 + (idx.1 : ℝ) * ((idx.1 : ℝ) + (m : ℝ) - 1)) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (ConformalGeometry.sphereSobolevWeight_pos s m idx.1).le)
      (sq_nonneg _)).trans_eq (by rw [hc]; ring)

/-! ### 3. All-Dimension Harmonic Polynomial Bounds (`1 ≤ m`) and Smooth Cutoff Series -/

private lemma finrank_harmonicSubmodule_fin_two_le (d : ℕ) :
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ d) : ℝ) ≤ 2 := by
  by_cases hd1 : d ≤ 1
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one hd1, Fintype.card_fin]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl <;> norm_num
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 2 := ⟨d - 2, by omega⟩
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hmc (r : ℕ) : (2 : ℕ).multichoose r = r + 1 := by
      rw [Nat.multichoose_eq, show 2 + r - 1 = r + 1 by omega, Nat.choose_succ_self_right]
    rw [hmc (e + 2), hmc e, show e + 2 + 1 - (e + 1) = 2 by omega]
    norm_num

private def embedFin2To3 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

private def projFin3To2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

private lemma norm_embedFin2To3_eq (y : EuclideanSpace ℝ (Fin 2)) : ‖embedFin2To3 y‖ = ‖y‖ := by
  have hsq : ‖embedFin2To3 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [embedFin2To3]
  nlinarith [norm_nonneg (embedFin2To3 y), norm_nonneg y]

private lemma opNorm_embedFin2To3_le : ‖embedFin2To3‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by rw [one_mul, norm_embedFin2To3_eq]

private lemma norm_projFin3To2_le (z : EuclideanSpace ℝ (Fin 3)) : ‖projFin3To2 z‖ ≤ ‖z‖ := by
  have hsq : ‖projFin3To2 z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    rw [show (projFin3To2 z) 0 = z 0 by simp [projFin3To2],
        show (projFin3To2 z) 1 = z 1 by simp [projFin3To2]]
    linarith [sq_nonneg ‖z 2‖]
  nlinarith [norm_nonneg (projFin3To2 z), norm_nonneg z]

private lemma projFin3To2_embedFin2To3 (y : EuclideanSpace ℝ (Fin 2)) :
    projFin3To2 (embedFin2To3 y) = y := by ext i; fin_cases i <;> simp [projFin3To2, embedFin2To3]

private lemma eval_rename_castSucc_eq (p : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval z (MvPolynomial.rename Fin.castSucc p) =
      MvPolynomial.eval (projFin3To2 z) p := by
  rw [MvPolynomial.eval_rename]; refine congrArg (MvPolynomial.eval · p) (funext fun i ↦ ?_)
  fin_cases i <;> simp [projFin3To2]

private lemma rename_castSucc_mem_harmonicSubmodule {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ d) :
    MvPolynomial.rename Fin.castSucc p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d := by
  obtain ⟨hphom, hpΔ⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨?_, ?_⟩
  · rw [← MvPolynomial.homogeneousComponent_eq_self hphom,
      MvPolynomial.rename_homogeneousComponent]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d _
  · rw [← MvPolynomial.harmonicOnNhd_eval_euclidean_iff]
    let VP : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ MvPolynomial.eval y p
    have hVP : ContDiff ℝ ∞ VP :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap p).contDiff
    have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval z (MvPolynomial.rename Fin.castSucc p)) = VP ∘ projFin3To2 :=
      funext (eval_rename_castSucc_eq p)
    rw [heq]
    intro x _
    refine ⟨((hVP.comp projFin3To2.contDiff).of_le (by simp)).contDiffAt,
      Eventually.of_forall fun z ↦ ?_⟩
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
      (((hVP.comp projFin3To2.contDiff).contDiffAt.fderiv_right (m := 1) (by simp)
        ).differentiableAt one_ne_zero)]
    have h2 (k : Fin 3) :
        fderiv ℝ (fun w ↦ fderiv ℝ (VP ∘ projFin3To2) w (EuclideanSpace.basisFun (Fin 3) ℝ k)) z
          (EuclideanSpace.basisFun (Fin 3) ℝ k) =
          fderiv ℝ (fderiv ℝ VP) (projFin3To2 z)
            (projFin3To2 (EuclideanSpace.single k 1))
            (projFin3To2 (EuclideanSpace.single k 1)) := by
      have h1 := TauCeti.fderiv_fderiv_comp_apply
        ((hVP.contDiffAt (x := projFin3To2 z)).of_le (by simp))
        projFin3To2.contDiff.contDiffAt
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      have hlin2 : fderiv ℝ (fderiv ℝ projFin3To2) z = 0 := by
        rw [show fderiv ℝ ⇑projFin3To2 = fun _ ↦ projFin3To2 from funext fun _ ↦ projFin3To2.fderiv]
        exact fderiv_const_apply projFin3To2
      rw [projFin3To2.fderiv, hlin2] at h1
      have hclm := ((hVP.comp projFin3To2.contDiff).contDiffAt (x := z)).hasFDerivAt_fderiv_apply
        (by simp) (EuclideanSpace.single k 1)
      have hlhs : fderiv ℝ (fun w ↦ fderiv ℝ (VP ∘ projFin3To2) w
          (EuclideanSpace.basisFun (Fin 3) ℝ k)) z (EuclideanSpace.basisFun (Fin 3) ℝ k) =
          fderiv ℝ (fderiv ℝ (VP ∘ projFin3To2)) z (EuclideanSpace.single k 1)
            (EuclideanSpace.single k 1) := by
        simpa [EuclideanSpace.basisFun_apply] using
          congrArg (fun L ↦ L (EuclideanSpace.single k 1)) hclm.fderiv
      rw [hlhs, h1]; simp
    simp_rw [h2]; rw [Fin.sum_univ_three]
    rw [show projFin3To2 (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 by
          ext i; fin_cases i <;> simp [projFin3To2],
        show projFin3To2 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 by
          ext i; fin_cases i <;> simp [projFin3To2],
        show projFin3To2 (EuclideanSpace.single 2 1) = 0 by
          ext i; fin_cases i <;> simp [projFin3To2]]
    simp only [map_zero, add_zero]
    have hlap2 : Δ VP (projFin3To2 z) = 0 := by
      change Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y p) (projFin3To2 z) = 0
      rw [congrFun (MvPolynomial.laplacian_eval_euclidean p) (projFin3To2 z), hpΔ, map_zero]
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hVP.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero),
      Fin.sum_univ_two] at hlap2
    have ht2 (i : Fin 2) :
        fderiv ℝ (fun y ↦ fderiv ℝ VP y (EuclideanSpace.basisFun (Fin 2) ℝ i)) (projFin3To2 z)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) =
          fderiv ℝ (fderiv ℝ VP) (projFin3To2 z) (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) := by
      have hd := (hVP.contDiffAt (x := projFin3To2 z)).hasFDerivAt_fderiv_apply (by simp)
        (EuclideanSpace.single i 1)
      simpa [EuclideanSpace.basisFun_apply] using
        congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hd.fderiv
    simpa only [ht2, Pi.zero_apply] using hlap2

/-- **Uniform ambient derivative bound for homogeneous harmonic polynomials on `closedBall 0 1` in
all dimensions `1 ≤ m`**: for every `k : ℕ`, there exists `C > 0` such that for all `d`, all
`p ∈ harmonicSubmodule (Fin (m + 1)) ℝ d`, all `j ≤ k`, and all `y ∈ closedBall 0 1`,
`‖iteratedFDeriv ℝ j (eval · p) y‖ ≤ C * ((d : ℝ) + 1) ^ (k + m) * ‖toLp (sphereEval p)‖`. -/
theorem exists_norm_iteratedFDeriv_eval_le_of_one_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) {p : MvPolynomial (Fin (m + 1)) ℝ},
      p ∈ MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d →
      ∀ j ≤ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ MvPolynomial.eval z p) y‖ ≤
          C * ((d : ℝ) + 1) ^ (k + m) * ‖ContinuousMap.toLp 2
            (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
            (MvPolynomial.sphereEval p)‖ := by
  by_cases hm2 : 2 ≤ m
  · obtain ⟨C₂, hC₂, hbound⟩ :=
      ConformalGeometry.exists_norm_iteratedFDeriv_eval_le_of_mem_harmonicSubmodule hm2 k
    refine ⟨C₂, hC₂, fun d p hp j hj y hy ↦ (hbound d hp j hj y hy).trans ?_⟩
    have hsqrt_le : Real.sqrt (((d : ℝ) + 1) ^ (2 * k + m - 1)) ≤ ((d : ℝ) + 1) ^ (k + m) :=
      (Real.sqrt_le_sqrt ((pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
        (by omega : 2 * k + m - 1 ≤ (k + m) * 2)).trans_eq (pow_mul _ _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    gcongr
  · obtain rfl : m = 1 := by omega
    obtain ⟨C₂, hC₂, hbound₂⟩ :=
      ConformalGeometry.exists_norm_iteratedFDeriv_eval_le_of_mem_harmonicSubmodule (n := 2)
        le_rfl k
    have hvol1 := TauCeti.roundSphereVolume_pos 1; have hvol2 := TauCeti.roundSphereVolume_pos 2
    let K_lift : ℝ := Real.sqrt (2 * TauCeti.roundSphereVolume 2 / TauCeti.roundSphereVolume 1)
    refine ⟨C₂ * K_lift, mul_pos hC₂ (Real.sqrt_pos.mpr (by positivity)), fun d p hp j hj y hy ↦ ?_⟩
    let q : MvPolynomial (Fin 3) ℝ := MvPolynomial.rename Fin.castSucc p
    have hq_mem : q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d :=
      rename_castSucc_mem_harmonicSubmodule hp
    have hy_emb : embedFin2To3 y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall_zero_iff, norm_embedFin2To3_eq]; exact mem_closedBall_zero_iff.mp hy
    have hcomp_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval z p) =
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w q) ∘ embedFin2To3 := by
      ext z; simp [q, eval_rename_castSucc_eq, projFin3To2_embedFin2To3]
    have hVQ_cd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w q) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap q).contDiff
    have hnorm_comp :
        ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval z p) y‖ ≤
          ‖iteratedFDeriv ℝ j (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w q)
            (embedFin2To3 y)‖ := by
      rw [hcomp_eq, embedFin2To3.iteratedFDeriv_comp_right (hVQ_cd.of_le (by simp)) y le_rfl]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin j, ‖embedFin2To3‖) ≤ 1 := by
        rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) opNorm_embedFin2To3_le
      exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)
    have hphom : p.IsHomogeneous d := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
    have hsup_le (w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ ≤ 1) :
        |MvPolynomial.eval w p| ≤ ‖MvPolynomial.sphereEval p‖ := by
      rcases eq_or_ne w 0 with rfl | hw_ne
      · let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩
        have h0 : MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 2)) p =
            (0 : ℝ) ^ d * MvPolynomial.sphereEval p u₀ := by
          rw [MvPolynomial.sphereEval_apply]
          simpa using hphom.eval_smul 0 (fun r ↦ (u₀ : EuclideanSpace ℝ (Fin 2)) r)
        have h0pow : |(0 : ℝ) ^ d| ≤ 1 := by rcases d with _ | d <;> simp
        rw [h0, abs_mul]
        exact (mul_le_mul h0pow (ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval p) u₀)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨‖w‖⁻¹ • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']⟩
        have hw_eq : w.ofLp = ‖w‖ • (u : EuclideanSpace ℝ (Fin 2)).ofLp := by
          ext r; simp [u, mul_inv_cancel_left₀ hw_pos.ne']
        rw [hw_eq, hphom.eval_smul, abs_mul, abs_pow, abs_of_pos hw_pos,
          ← MvPolynomial.sphereEval_apply]
        exact (mul_le_mul (pow_le_one₀ hw_pos.le hw)
          (ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval p) u)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    let σ₁ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    let σ₂ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    have hl2_lift : ‖ContinuousMap.toLp 2 σ₂ ℝ (MvPolynomial.sphereEval q)‖ ≤
        K_lift * ‖ContinuousMap.toLp 2 σ₁ ℝ (MvPolynomial.sphereEval p)‖ := by
      let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 2) d :=
        ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
      have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp d Y
      let ν₁ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      have hint (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsFiniteMeasure μ] :
          ‖ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval p)‖ ^ 2 =
            ∫ x, (MvPolynomial.sphereEval p x) ^ 2 ∂μ :=
        (real_inner_self_eq_norm_sq _).symm.trans ((L2.inner_def _ _).trans (integral_congr_ae
          (((MvPolynomial.sphereEval p).coeFn_toLp (p := 2) (𝕜 := ℝ) μ).mono
            fun x hx ↦ by dsimp only; rw [hx]; simp [sq])))
      have hnu_sq : ‖ContinuousMap.toLp 2 ν₁ ℝ (MvPolynomial.sphereEval p)‖ ^ 2 =
          ‖ContinuousMap.toLp 2 σ₁ ℝ (MvPolynomial.sphereEval p)‖ ^ 2 /
            TauCeti.roundSphereVolume 1 := by
        rw [hint ν₁, hint σ₁]; dsimp [σ₁]
        rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure 1,
          integral_smul_measure, ENNReal.toReal_ofReal hvol1.le, smul_eq_mul,
          mul_div_cancel_left₀ _ hvol1.ne']
      have hsup_p : ‖MvPolynomial.sphereEval p‖ ≤ Real.sqrt (2 / TauCeti.roundSphereVolume 1) *
          ‖ContinuousMap.toLp 2 σ₁ ℝ (MvPolynomial.sphereEval p)‖ := by
        have hnu_eq : ‖ContinuousMap.toLp 2 ν₁ ℝ (MvPolynomial.sphereEval p)‖ =
            ‖ContinuousMap.toLp 2 σ₁ ℝ (MvPolynomial.sphereEval p)‖ /
              Real.sqrt (TauCeti.roundSphereVolume 1) := by
          rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2 ν₁ ℝ _)), hnu_sq,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        change ‖MvPolynomial.sphereEval p‖ ≤ _ at hnik; rw [hnu_eq] at hnik
        exact (hnik.trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (finrank_harmonicSubmodule_fin_two_le d)) (by positivity))).trans_eq
          (by rw [Real.sqrt_div zero_le_two]; ring)
      have hq_sq : ‖ContinuousMap.toLp 2 σ₂ ℝ (MvPolynomial.sphereEval q)‖ ^ 2 ≤
          TauCeti.roundSphereVolume 2 * ‖MvPolynomial.sphereEval p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h0 : ∫ z, ⟪(ContinuousMap.toLp 2 σ₂ ℝ (MvPolynomial.sphereEval q)) z,
            (ContinuousMap.toLp 2 σ₂ ℝ (MvPolynomial.sphereEval q)) z⟫_ℝ ∂σ₂ =
            ∫ z, (MvPolynomial.sphereEval q z) ^ 2 ∂σ₂ :=
          integral_congr_ae (((MvPolynomial.sphereEval q).coeFn_toLp (p := 2) (𝕜 := ℝ) σ₂).mono
            fun z hz ↦ by dsimp only; rw [hz]; simp [sq])
        rw [h0]
        have hmono := integral_mono (((MvPolynomial.sphereEval q).continuous.pow 2
            ).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
          (μ := σ₂) (g := fun _ ↦ ‖MvPolynomial.sphereEval p‖ ^ 2) fun z ↦ by
            dsimp only [Pi.pow_apply]
            rw [MvPolynomial.sphereEval_apply, eval_rename_castSucc_eq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hsup_le _ ((norm_projFin3To2_le z).trans_eq (norm_eq_of_mem_sphere z))) 2
        dsimp only [Pi.pow_apply, σ₂] at hmono
        rw [integral_const, smul_eq_mul, MvPolynomial.toSphere_volume_fin_succ_real_univ 2] at hmono
        exact hmono
      have hq_le : ‖ContinuousMap.toLp 2 σ₂ ℝ (MvPolynomial.sphereEval q)‖ ≤
          Real.sqrt (TauCeti.roundSphereVolume 2) * ‖MvPolynomial.sphereEval p‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2 σ₂ ℝ _))]
        exact (Real.sqrt_le_sqrt hq_sq).trans_eq
          (by rw [Real.sqrt_mul hvol2.le, Real.sqrt_sq (norm_nonneg _)])
      exact (hq_le.trans (mul_le_mul_of_nonneg_left hsup_p (Real.sqrt_nonneg _))).trans_eq
        (by dsimp [K_lift]; rw [← mul_assoc, ← Real.sqrt_mul hvol2.le]; congr 2; ring)
    have hsqrt_le : Real.sqrt (((d : ℝ) + 1) ^ (2 * k + 2 - 1)) ≤ ((d : ℝ) + 1) ^ (k + 1) :=
      (Real.sqrt_le_sqrt ((pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
        (by omega : 2 * k + 2 - 1 ≤ (k + 1) * 2)).trans_eq (pow_mul _ _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (hnorm_comp.trans (hbound₂ d hq_mem j hj (embedFin2To3 y) hy_emb)).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hC₂.le) hl2_lift (norm_nonneg _)
        (by positivity)).trans_eq (by ring))

private def cutoffBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def etaCutoff (t : ℝ) : ℝ := if t ≤ 0 then 1 else cutoffBump0 t

private lemma etaCutoff_of_lt_half {t : ℝ} (ht : t < 1 / 2) : etaCutoff t = 1 := by
  dsimp [etaCutoff]; split_ifs with hle; · rfl
  · exact cutoffBump0.one_of_mem_closedBall (by
      change t ∈ closedBall (0 : ℝ) (1 / 2)
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (not_le.mp hle)]; exact ht.le)

private lemma etaCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : etaCutoff t = 0 := by
  dsimp [etaCutoff]; split_ifs with hle; · linarith
  · exact cutoffBump0.zero_of_le_dist (by
      change (1 : ℝ) ≤ dist t 0
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < t)]; exact ht)

private lemma contDiff_etaCutoff : ContDiff ℝ ∞ etaCutoff := by
  rw [contDiff_iff_contDiffAt]; intro t; by_cases ht : t < 1 / 2
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ etaCutoff_of_lt_half hs)
  · push Not at ht
    have hev : etaCutoff =ᶠ[𝓝 t] cutoffBump0 := by
      filter_upwards [Ioi_mem_nhds (by linarith : (0 : ℝ) < t)] with s hs
      dsimp [etaCutoff]; simp [not_le_of_gt hs]
    exact cutoffBump0.contDiffAt.congr_of_eventuallyEq hev

private lemma exists_bound_iteratedFDeriv_etaCutoff (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j ≤ k, ∀ t : ℝ, ‖iteratedFDeriv ℝ j etaCutoff t‖ ≤ A := by
  obtain ⟨A₀, hA₀_nn, hA₀⟩ :=
    (contDiff_etaCutoff.of_le (by simp)).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) (subset_univ _) (n := k)
  refine ⟨A₀ + 1, by linarith, fun j hj t ↦ ?_⟩
  by_cases ht1 : t < -1
  · have hev : etaCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht1)
        fun _ hs ↦ etaCutoff_of_lt_half (by linarith [mem_Iio.mp hs])
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]; rcases j with _ | j
    · simp [norm_iteratedFDeriv_zero, hA₀_nn]
    · rw [iteratedFDeriv_succ_eq_comp_right,
        show fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) = 0 from funext fun _ ↦ fderiv_const_apply 1,
        iteratedFDeriv_zero]
      simp [show (0 : ℝ) ≤ A₀ + 1 by positivity]
  · by_cases ht2 : 2 < t
    · have hev : etaCutoff =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht2)
          fun _ hs ↦ etaCutoff_of_one_le (by linarith [mem_Ioi.mp hs])
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      linarith
    · exact (hA₀ j hj t ⟨by linarith, by linarith⟩).trans (by linarith)

private def degBasisHarmAll (m : ℕ) (idx : ConformalGeometry.SphereHarmonicIdx m) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (m + 1)) idx.1 :=
  ⟨(MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx).choose,
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx).choose_spec.1⟩

private lemma toLp_degBasisHarmAll (m : ℕ) (idx : ConformalGeometry.SphereHarmonicIdx m) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
        (degBasisHarmAll m idx).1 =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)) idx :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (m + 1)) idx).choose_spec.2

private def degProjHarmAll (m d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (m + 1)) d :=
  ∑ j : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d)),
    ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩ • degBasisHarmAll m ⟨d, j⟩

private lemma toLp_degProjHarmAll (m d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
        (degProjHarmAll m d f).1 =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d)),
        ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩ •
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)) ⟨d, j⟩ := by
  simp only [degProjHarmAll, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    toLp_degBasisHarmAll]

private lemma norm_toLp_degProjHarmAll_sq (m d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
        (degProjHarmAll m d f).1‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d)),
        (ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩) ^ 2 := by
  rw [toLp_degProjHarmAll, ← real_inner_self_eq_norm_sq, sum_inner]
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  have hterm (r : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d))) :
      ⟪ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩ • b ⟨d, j⟩,
        ConformalGeometry.sphereHarmonicCoeff m f ⟨d, r⟩ • b ⟨d, r⟩⟫_ℝ =
        if j = r then (ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩) ^ 2 else 0 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hjr : j = r
    · subst hjr; rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one, ← sq]; simp
    · have hne : (⟨d, j⟩ : ConformalGeometry.SphereHarmonicIdx m) ≠ ⟨d, r⟩ :=
        fun h ↦ hjr (eq_of_heq (Sigma.mk.inj h).2)
      rw [b.orthonormal.2 hne, mul_zero, mul_zero]; simp [hjr]
  change ∑ r, ⟪ConformalGeometry.sphereHarmonicCoeff m f ⟨d, j⟩ • b ⟨d, j⟩,
    ConformalGeometry.sphereHarmonicCoeff m f ⟨d, r⟩ • b ⟨d, r⟩⟫_ℝ = _
  simp_rw [hterm]
  rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [Ne.symm hrj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-! ### 4. Full Smooth Harmonic Robin Solution and Identification with `u₁` -/

private lemma mul_le_div_add_mul_sq {A w r : ℝ} (hw : 0 < w) :
    A * r ≤ A ^ 2 / w + w * r ^ 2 := by
  have h1 : 0 ≤ (A / Real.sqrt w - Real.sqrt w * r) ^ 2 := sq_nonneg _
  have h2 : (A / Real.sqrt w) ^ 2 = A ^ 2 / w := by rw [div_pow, Real.sq_sqrt hw.le]
  have h3 : (Real.sqrt w * r) ^ 2 = w * r ^ 2 := by rw [mul_pow, Real.sq_sqrt hw.le]
  have h4 : (A / Real.sqrt w) * (Real.sqrt w * r) = A * r := by
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw).ne']
  have hnn : 0 ≤ A ^ 2 / w + w * r ^ 2 :=
    add_nonneg (div_nonneg (sq_nonneg A) hw.le) (mul_nonneg hw.le (sq_nonneg r))
  linarith [show (A / Real.sqrt w - Real.sqrt w * r) ^ 2 =
    (A / Real.sqrt w) ^ 2 + (Real.sqrt w * r) ^ 2 - 2 * ((A / Real.sqrt w) * (Real.sqrt w * r))
    by ring]

private lemma sphereHarmonicCoeff_smul_degProjHarmAll (m d : ℕ) (c : ℝ)
    (v_lp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (idx : ConformalGeometry.SphereHarmonicIdx m) :
    ConformalGeometry.sphereHarmonicCoeff m
        (c • ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere ℝ
          (degProjHarmAll m d v_lp).1) idx =
      if d = idx.1 then c * ConformalGeometry.sphereHarmonicCoeff m v_lp idx else 0 := by
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))
  rw [ConformalGeometry.sphereHarmonicCoeff_smul, toLp_degProjHarmAll,
    ConformalGeometry.sphereHarmonicCoeff_eq_inner, inner_sum]
  have horth (j : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d))) :
      ⟪b idx, ConformalGeometry.sphereHarmonicCoeff m v_lp ⟨d, j⟩ • b ⟨d, j⟩⟫_ℝ =
        if (⟨d, j⟩ : ConformalGeometry.SphereHarmonicIdx m) = idx then
          ConformalGeometry.sphereHarmonicCoeff m v_lp ⟨d, j⟩ else 0 := by
    rw [real_inner_smul_right]
    by_cases hji : (⟨d, j⟩ : ConformalGeometry.SphereHarmonicIdx m) = idx
    · rw [← hji, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]; simp
    · rw [b.orthonormal.2 (Ne.symm hji), mul_zero]; simp [hji]
  change c * ∑ j, ⟪b idx, ConformalGeometry.sphereHarmonicCoeff m v_lp ⟨d, j⟩ • b ⟨d, j⟩⟫_ℝ = _
  simp_rw [horth]
  rcases idx with ⟨d₀, j₀⟩
  by_cases hd : d = d₀
  · subst hd
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [Finset.sum_eq_zero fun j _ ↦ by simp [hd], mul_zero]; simp [hd]

private lemma exists_cutoff_harmonic_term_bound {m : ℕ} (hm : 1 ≤ m)
    {v_lp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere}
    (hv_sob : ∀ s : ℕ, ∃ u_s : ConformalGeometry.SphereSobolevH s m, u_s.toLp = v_lp)
    {poly : ℕ → MvPolynomial (Fin (m + 1)) ℝ}
    (hpoly_mem : ∀ d, poly d ∈ MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d)
    (hpoly_eval : ∀ d, MvPolynomial.sphereEval (poly d) = (degProjHarmAll m d v_lp).1) (k : ℕ) :
    ∃ b_k : ℕ → ℝ, Summable b_k ∧ ∀ j ≤ k, ∀ d : ℕ, ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ MvPolynomial.eval z (poly d) *
        etaCutoff (((d : ℝ) + 1) * (‖z‖ ^ 2 - 1))) x‖ ≤ b_k d := by
  let E := EuclideanSpace ℝ (Fin (m + 1)); let σ := (volume : Measure E).toSphere
  have hpoly_pair (d : ℕ) := MvPolynomial.mem_harmonicSubmodule_iff.mp (hpoly_mem d)
  let gPoly : ℕ → E → ℝ := fun d x ↦ MvPolynomial.eval x (poly d)
  let q₀ : E → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have hq₀_cd : ContDiff ℝ ∞ q₀ := (contDiff_norm_sq ℝ).sub contDiff_const
  let chi : ℕ → E → ℝ := fun d x ↦ etaCutoff (((d : ℝ) + 1) * q₀ x)
  obtain ⟨C_p, hCp_pos, hpoly_bd⟩ := exists_norm_iteratedFDeriv_eval_le_of_one_le hm k
  obtain ⟨A_η, hAη1, hAη⟩ := exists_bound_iteratedFDeriv_etaCutoff k
  obtain ⟨B_q0, hBq0_nn, hBq0⟩ :=
    (hq₀_cd.of_le (by simp)).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ (isCompact_closedBall (0 : E) 2) (subset_univ _) (n := k)
  set B_q : ℝ := B_q0 + 1; have hBq1 : 1 ≤ B_q := by dsimp [B_q]; linarith
  set C_chi : ℝ := (Nat.factorial k : ℝ) * A_η * B_q ^ k
  have hCchi_pos : 0 < C_chi := by dsimp [C_chi]; positivity
  have hchi_bd (d j : ℕ) (hj : j ≤ k) (x : E) :
      ‖iteratedFDeriv ℝ j (chi d) x‖ ≤ C_chi * ((d : ℝ) + 1) ^ k := by
    by_cases hx2 : ‖x‖ ≤ 2
    · let φ_d : E → ℝ := fun z ↦ ((d : ℝ) + 1) * q₀ z
      have hD_φ : ∀ i, 1 ≤ i → i ≤ j →
          ‖iteratedFDeriv ℝ i φ_d x‖ ≤ (((d : ℝ) + 1) * B_q) ^ i := fun i hi1 hij ↦ by
        have hsm : φ_d = ((d : ℝ) + 1) • q₀ := by ext z; simp [φ_d]
        rw [hsm, iteratedFDeriv_const_smul_apply (hq₀_cd.contDiffAt.of_le (by simp)), norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
        have h1 : ((d : ℝ) + 1) * ‖iteratedFDeriv ℝ i q₀ x‖ ≤ ((d : ℝ) + 1) * B_q :=
          mul_le_mul_of_nonneg_left ((hBq0 i (hij.trans hj) x
            (mem_closedBall_zero_iff.mpr hx2)).trans (by dsimp [B_q]; linarith)) (by positivity)
        have hdB1 : 1 ≤ ((d : ℝ) + 1) * B_q :=
          one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hBq1
        exact h1.trans (by simpa only [pow_one] using pow_le_pow_right₀ hdB1 hi1)
      have hcomp := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
        (f := φ_d) (g := etaCutoff) (C := A_η) (D := ((d : ℝ) + 1) * B_q)
        (contDiff_etaCutoff.contDiffAt.of_le (by simp))
        ((contDiff_const.mul hq₀_cd).contDiffAt.of_le (by simp))
        (fun i hi ↦ hAη i (hi.trans hj) _) hD_φ
      have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial k : ℝ) :=
        by exact_mod_cast Nat.factorial_le hj
      have hpow : (((d : ℝ) + 1) * B_q) ^ j ≤ B_q ^ k * ((d : ℝ) + 1) ^ k := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul (pow_le_pow_right₀ hBq1 hj)
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hj)
          (by positivity) (by positivity)
      exact hcomp.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow
        (by positivity) (by positivity)).trans_eq (by dsimp [C_chi]; ring))
    · push Not at hx2
      have hev : chi d =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx2] with y hy
        have hgt : (2 : ℝ) < ‖y‖ := hy
        have hq_ge : 1 ≤ q₀ y := by
          dsimp [q₀]; linarith [pow_le_pow_left₀ zero_le_two hgt.le 2]
        exact etaCutoff_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) hq_ge)
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  let R_d : ℕ → ℝ := fun d ↦ Real.sqrt (1 + 1 / ((d : ℝ) + 1))
  have hR_ge1 (d : ℕ) : 1 ≤ R_d d := by
    dsimp [R_d]; conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) by positivity])
  have htsupp_chi (d : ℕ) : tsupport (chi d) ⊆ closedBall (0 : E) (R_d d) := by
    intro y hy; rw [mem_closedBall_zero_iff]; by_contra hnot; push Not at hnot
    have hev : chi d =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnot] with z hz
      have hgt : R_d d < ‖z‖ := hz
      have hsq : 1 + 1 / ((d : ℝ) + 1) < ‖z‖ ^ 2 := by
        have := sq_lt_sq₀ (by positivity : 0 ≤ R_d d) (norm_nonneg z) |>.mpr hgt
        rwa [Real.sq_sqrt (by positivity)] at this
      have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hdiv : 1 / ((d : ℝ) + 1) < q₀ z := by dsimp [q₀]; linarith
      exact etaCutoff_of_one_le (by linarith [(div_lt_iff₀ hd_pos).mp hdiv])
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hy
  have hg_bd_Rd (d j : ℕ) (hj : j ≤ k) (y : E) (hy : y ∈ closedBall (0 : E) (R_d d)) :
      ‖iteratedFDeriv ℝ j (gPoly d) y‖ ≤ Real.exp 1 * C_p * ((d : ℝ) + 1) ^ (k + m) *
          ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖ := by
    have hR_pos : 0 < R_d d := zero_lt_one.trans_le (hR_ge1 d)
    let L : E →L[ℝ] E := (R_d d)⁻¹ • ContinuousLinearMap.id ℝ E
    have hL_norm : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z ↦ by
      rw [one_mul]; dsimp [L]
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg z) (inv_le_one_of_one_le₀ (hR_ge1 d))
    have hhom : gPoly d = (R_d d) ^ d • (gPoly d ∘ L) := by
      ext z; dsimp [gPoly, L, Pi.smul_apply]
      have h1 := (hpoly_pair d).1.eval_smul (R_d d) (fun r ↦ ((R_d d)⁻¹ • z) r)
      have h2 : (R_d d • fun r ↦ ((R_d d)⁻¹ • z) r) = fun r ↦ z r :=
        funext fun r ↦ mul_inv_cancel_left₀ hR_pos.ne' (z r)
      rw [h2] at h1; simpa [smul_eq_mul] using h1
    have hg_cd : ContDiff ℝ ∞ (gPoly d) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap (poly d)).contDiff
    conv_lhs => rw [hhom]
    rw [iteratedFDeriv_const_smul_apply ((hg_cd.comp L.contDiff).contDiffAt.of_le (by simp)),
      L.iteratedFDeriv_comp_right (hg_cd.of_le (by simp)) y le_rfl, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hR_pos.le d)]
    have hcomp_le : ‖(iteratedFDeriv ℝ j (gPoly d) (L y)).compContinuousLinearMap fun _ ↦ L‖ ≤
        ‖iteratedFDeriv ℝ j (gPoly d) ((R_d d)⁻¹ • y)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
        rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL_norm
      exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _)
    have hR_pow_exp : (R_d d) ^ d ≤ Real.exp 1 := by
      have hsq_exp : R_d d ≤ Real.exp (1 / ((d : ℝ) + 1)) :=
        (le_self_pow₀ (hR_ge1 d) (by norm_num : 2 ≠ 0)).trans (by
          dsimp [R_d]; rw [Real.sq_sqrt (by positivity), add_comm]; exact Real.add_one_le_exp _)
      have hdiv_le : (d : ℝ) * (1 / ((d : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div]
        exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
      exact (pow_le_pow_left₀ hR_pos.le hsq_exp d).trans
        ((Real.exp_nat_mul _ _).symm.le.trans (Real.exp_le_exp.mpr hdiv_le))
    have hy_unit : (R_d d)⁻¹ • y ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      exact (inv_mul_le_iff₀ hR_pos).mpr (by rw [mul_one]; exact mem_closedBall_zero_iff.mp hy)
    have hbase := hpoly_bd d (hpoly_mem d) j hj ((R_d d)⁻¹ • y) hy_unit
    rw [hpoly_eval d] at hbase
    exact (mul_le_mul hR_pow_exp (hcomp_le.trans hbase)
      (norm_nonneg _) (Real.exp_pos 1).le).trans_eq (by ring)
  let s_k : ℕ := 2 * k + m + 1; obtain ⟨u_sk, hu_sk⟩ := hv_sob s_k
  set M_k : ℝ := (2 : ℝ) ^ k * (Real.exp 1 * C_p) * C_chi
  have hMk_pos : 0 < M_k := by dsimp [M_k]; positivity
  let b_k : ℕ → ℝ := fun d ↦
    M_k * ((((d : ℝ) + 1) ^ (4 * k + 2 * m) / ConformalGeometry.sphereSobolevWeight s_k m d) +
      ConformalGeometry.sphereSobolevWeight s_k m d *
        ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖ ^ 2)
  have hbk_summ : Summable b_k := by
    have hs1 : Summable (fun d : ℕ ↦ ((d : ℝ) + 1) ^ (4 * k + 2 * m) /
        ConformalGeometry.sphereSobolevWeight s_k m d) := by
      have hbase : Summable (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1) ^ 2) :=
        ((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr fun d ↦ by
          push_cast; rfl
      refine Summable.of_nonneg_of_le (fun d ↦ div_nonneg (by positivity)
          (ConformalGeometry.sphereSobolevWeight_pos s_k m d).le)
        (fun d ↦ ?_) (hbase.mul_left ((2 : ℝ) ^ s_k))
      have hw := ConformalGeometry.pow_le_two_pow_mul_sphereSobolevWeight hm s_k d
      have hsplit : ((d : ℝ) + 1) ^ (4 * k + 2 * m) * ((d : ℝ) + 1) ^ 2 =
          ((d : ℝ) + 1) ^ (2 * s_k) := by rw [← pow_add]; congr 1; dsimp [s_k]; omega
      rw [div_le_iff₀ (ConformalGeometry.sphereSobolevWeight_pos s_k m d)]
      have hden : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
      exact (by rw [← hsplit]; field_simp [hden.ne'] :
        ((d : ℝ) + 1) ^ (4 * k + 2 * m) =
          (1 / ((d : ℝ) + 1) ^ 2) * ((d : ℝ) + 1) ^ (2 * s_k)).trans_le
        ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring))
    have hs2 : Summable (fun d : ℕ ↦ ConformalGeometry.sphereSobolevWeight s_k m d *
        ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖ ^ 2) :=
      (u_sk.summable_weight.sigma' fun _ ↦ (hasSum_fintype _).summable).congr fun d ↦ by
        rw [tsum_fintype]; dsimp only
        rw [← Finset.mul_sum, hu_sk, norm_toLp_degProjHarmAll_sq]
    exact (hs1.add hs2).mul_left M_k
  refine ⟨b_k, hbk_summ, fun j hj d x ↦ ?_⟩
  have hprod := TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset
    (f := gPoly d) (g := chi d) (K := closedBall (0 : E) (R_d d)) (W := univ)
    isOpen_univ (subset_univ _)
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap (poly d)
      ).contDiff.contDiffOn.of_le (by simp : ((k : ℕ∞) : ℕ∞ω) ≤ ∞))
    ((contDiff_etaCutoff.comp (contDiff_const.mul hq₀_cd)).of_le
      (by simp : ((k : ℕ∞) : ℕ∞ω) ≤ ∞))
    (htsupp_chi d) (N := (k : ℕ∞)) (by exact_mod_cast hj) (by positivity)
    (fun i hi y hy ↦ hg_bd_Rd d i (hi.trans hj) y hy)
    (fun i hi y ↦ hchi_bd d i (hi.trans hj) y) x
  have h2pow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hj
  have hstep1 : (2 : ℝ) ^ j * (Real.exp 1 * C_p * ((d : ℝ) + 1) ^ (k + m) *
        ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖) *
      (C_chi * ((d : ℝ) + 1) ^ k) ≤
      M_k * (((d : ℝ) + 1) ^ (2 * k + m) *
        ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2pow (by positivity)) (by positivity)).trans_eq ?_
    have hexp : ((d : ℝ) + 1) ^ (k + m) * ((d : ℝ) + 1) ^ k = ((d : ℝ) + 1) ^ (2 * k + m) := by
      rw [← pow_add]; congr 1; omega
    dsimp [M_k]; linear_combination ((2 : ℝ) ^ k * Real.exp 1 * C_p * C_chi *
      ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖) * hexp
  have hamgm : ((d : ℝ) + 1) ^ (2 * k + m) *
        ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖ ≤
      (((d : ℝ) + 1) ^ (4 * k + 2 * m) / ConformalGeometry.sphereSobolevWeight s_k m d) +
        ConformalGeometry.sphereSobolevWeight s_k m d *
          ‖ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1‖ ^ 2 := by
    rw [show ((d : ℝ) + 1) ^ (4 * k + 2 * m) = (((d : ℝ) + 1) ^ (2 * k + m)) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    exact mul_le_div_add_mul_sq (ConformalGeometry.sphereSobolevWeight_pos s_k m d)
  exact hprod.trans (hstep1.trans (mul_le_mul_of_nonneg_left hamgm hMk_pos.le))

private lemma exists_smooth_harmonic_robin_of_pos_fixedPoint {m : ℕ} (hm : 1 ≤ m) {q lam ε₀ : ℝ}
    (hlam : 0 < lam) (hε₀_pos : 0 < ε₀)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_ge : ∀ z, ε₀ ≤ v z)
    (hv_fp : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      v z = radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ F ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < F x) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ F x = 0) ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, F z = v z) ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ⟪∇ F z, (z : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ + lam * F z = (F z) ^ q) := by
  let E := EuclideanSpace ℝ (Fin (m + 1)); let σ := (volume : Measure E).toSphere
  have hv_rot : ∀ r : ℕ, IsSphereRotHolder m r v :=
    forall_isSphereRotHolder_of_pos_fixedPoint hlam hε₀_pos hv_cont hv_ge hv_fp
  let vCont : C(sphere (0 : E) 1, ℝ) := ⟨v, hv_cont⟩
  let v_lp : Lp ℝ 2 σ := ContinuousMap.toLp 2 σ ℝ vCont
  have hv_sob : ∀ s : ℕ, ∃ u_s : ConformalGeometry.SphereSobolevH s m, u_s.toLp = v_lp :=
    fun s ↦ exists_sphereSobolevH_of_isSphereRotHolder (hv_rot (2 * s))
  let poly : ℕ → MvPolynomial (Fin (m + 1)) ℝ := fun d ↦
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (degProjHarmAll m d v_lp).2).choose
  have hpoly_mem (d : ℕ) : poly d ∈ MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ d :=
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (degProjHarmAll m d v_lp).2).choose_spec.1
  have hpoly_pair (d : ℕ) := MvPolynomial.mem_harmonicSubmodule_iff.mp (hpoly_mem d)
  have hpoly_eval (d : ℕ) : MvPolynomial.sphereEval (poly d) = (degProjHarmAll m d v_lp).1 :=
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (degProjHarmAll m d v_lp).2).choose_spec.2
  let gPoly : ℕ → E → ℝ := fun d x ↦ MvPolynomial.eval x (poly d)
  let q₀ : E → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have hq₀_cd : ContDiff ℝ ∞ q₀ := (contDiff_norm_sq ℝ).sub contDiff_const
  let chi : ℕ → E → ℝ := fun d x ↦ etaCutoff (((d : ℝ) + 1) * q₀ x)
  let term : ℕ → E → ℝ := fun d x ↦ gPoly d x * chi d x
  let F : E → ℝ := fun x ↦ ∑' d : ℕ, term d x
  have hterm_cd (d : ℕ) : ContDiff ℝ ∞ (term d) :=
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap (poly d)).contDiff).mul
      (contDiff_etaCutoff.comp (contDiff_const.mul hq₀_cd))
  choose b_bound hb_summ hb_le using
    exists_cutoff_harmonic_term_bound hm hv_sob hpoly_mem hpoly_eval
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_infty.mpr fun k ↦
    contDiff_tsum (fun d ↦ (hterm_cd d).of_le (by simp)) (fun _ _ ↦ hb_summ k)
      (fun j d x hj ↦ hb_le k j (WithTop.coe_le_coe.mp hj) d x)
  have hterm_eq_on_closedBall :
      ∀ x ∈ closedBall (0 : E) 1, ∀ d : ℕ, term d =ᶠ[𝓝 x] gPoly d := fun x hx d ↦ by
    have hq_le : q₀ x ≤ 0 :=
      sub_nonpos.mpr (pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx))
    have hx_lt : ((d : ℝ) + 1) * q₀ x < 1 / 2 :=
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq_le).trans_lt (by norm_num)
    filter_upwards [(isOpen_lt (continuous_const.mul hq₀_cd.continuous) continuous_const).mem_nhds
      hx_lt] with z hz
    have hz' : ((d : ℝ) + 1) * q₀ z < 1 / 2 := hz
    dsimp [term, chi]; rw [etaCutoff_of_lt_half hz', mul_one]
  have hF_lap : ∀ x ∈ closedBall (0 : E) 1, Δ F x = 0 := fun x hx ↦ by
    have hit2 : iteratedFDeriv ℝ 2 F x = ∑' d : ℕ, iteratedFDeriv ℝ 2 (term d) x :=
      iteratedFDeriv_tsum_apply (N := (2 : ℕ∞)) (fun d ↦ (hterm_cd d).of_le (by simp))
        (fun _ _ ↦ hb_summ 2) (fun j d z hj ↦ hb_le 2 j (WithTop.coe_le_coe.mp hj) d z) le_rfl x
    let L_tr : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
    have hsumm2 : Summable (fun d : ℕ ↦ iteratedFDeriv ℝ 2 (term d) x) :=
      Summable.of_norm_bounded (hb_summ 2) (fun d ↦ hb_le 2 2 le_rfl d x)
    rw [TauCeti.laplacian_eq_traceL_iteratedFDeriv F x, hit2, L_tr.map_tsum hsumm2]
    refine (tsum_congr fun d ↦ ?_).trans tsum_zero
    change L_tr (iteratedFDeriv ℝ 2 (term d) x) = 0
    rw [← TauCeti.laplacian_eq_traceL_iteratedFDeriv (term d) x,
      (laplacian_congr_nhds (hterm_eq_on_closedBall x hx d)).self_of_nhds]
    change Δ (fun z : E ↦ MvPolynomial.eval z (poly d)) x = 0
    rw [congrFun (MvPolynomial.laplacian_eval_euclidean (poly d)) x, (hpoly_pair d).2, map_zero]
  have hF_eq_v : ∀ z : sphere (0 : E) 1, F z = v z := by
    have hnorm_le (d : ℕ) : ‖(degProjHarmAll m d v_lp).1‖ ≤ b_bound 0 d := by
      refine (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hb_le 0 0 le_rfl d 0))).mpr
        fun z ↦ ?_
      have h0 := hb_le 0 0 le_rfl d (z : E); rw [norm_iteratedFDeriv_zero] at h0
      have htz : term d (z : E) = (degProjHarmAll m d v_lp).1 z := by
        rw [(hterm_eq_on_closedBall z (sphere_subset_closedBall z.2) d).self_of_nhds]
        dsimp [gPoly]; rw [← MvPolynomial.sphereEval_apply, hpoly_eval d]
      exact htz ▸ h0
    have hsumm_C : Summable (fun d : ℕ ↦ (degProjHarmAll m d v_lp).1) :=
      Summable.of_norm_bounded (hb_summ 0) hnorm_le
    let F_sph : C(sphere (0 : E) 1, ℝ) := ⟨fun z ↦ F z,
      hF_smooth.continuous.comp continuous_subtype_val⟩
    have hFsph_tsum : F_sph = ∑' d : ℕ, (degProjHarmAll m d v_lp).1 := by
      ext z; change F z = ContinuousMap.evalCLM ℝ z _
      rw [← (hsumm_C.hasSum.map (ContinuousMap.evalCLM ℝ z)
        (ContinuousMap.evalCLM ℝ z).continuous).tsum_eq]
      refine tsum_congr fun d ↦ ?_; simp only [Function.comp_apply, ContinuousMap.evalCLM_apply]
      rw [(hterm_eq_on_closedBall z (sphere_subset_closedBall z.2) d).self_of_nhds]
      dsimp [gPoly]; rw [← MvPolynomial.sphereEval_apply, hpoly_eval d]
    have htoLp_eq : ContinuousMap.toLp 2 σ ℝ F_sph = v_lp := by
      let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))
      have h1 : HasSum (fun d : ℕ ↦ ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d)),
            ConformalGeometry.sphereHarmonicCoeff m v_lp ⟨d, j⟩ • b ⟨d, j⟩)
          (ContinuousMap.toLp 2 σ ℝ F_sph) := by
        rw [hFsph_tsum]
        exact (hsumm_C.hasSum.map (ContinuousMap.toLp 2 σ ℝ)
          (ContinuousMap.toLp 2 σ ℝ).continuous).congr_fun fun d ↦
            (toLp_degProjHarmAll m d v_lp).symm
      have h2 : HasSum (fun d : ℕ ↦ ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (m + 1)) d)),
            ConformalGeometry.sphereHarmonicCoeff m v_lp ⟨d, j⟩ • b ⟨d, j⟩) v_lp := by
        simpa only [ConformalGeometry.sphereHarmonicCoeff_def] using
          (b.hasSum_repr v_lp).sigma fun _ ↦ hasSum_fintype _
      exact h1.unique h2
    have hcont_eq : F_sph = vCont :=
      open MvPolynomial in ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) σ htoLp_eq
    exact fun z ↦ congrArg (fun f : C(sphere (0 : E) 1, ℝ) ↦ f z) hcont_eq
  have hF_robin : ∀ z : sphere (0 : E) 1, ⟪∇ F z, (z : E)⟫_ℝ + lam * F z = (F z) ^ q := by
    let w_bd : C(sphere (0 : E) 1, ℝ) := ⟨fun z ↦ ⟪∇ F z, (z : E)⟫_ℝ + lam * F z,
      (Continuous.inner ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (((hF_smooth.of_le (by simp)).continuous_fderiv one_ne_zero).comp continuous_subtype_val))
        continuous_subtype_val).add
        (continuous_const.mul (hF_smooth.continuous.comp continuous_subtype_val))⟩
    let vqCont : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun z ↦ (v z) ^ q, hv_cont.rpow_const fun z ↦ Or.inl (lt_of_lt_of_le hε₀_pos (hv_ge z)).ne'⟩
    have hsumm_d : Summable (fun d : ℕ ↦ ((d : ℝ) + lam) • (degProjHarmAll m d v_lp).1) := by
      refine Summable.of_norm_bounded ((hb_summ 1).add ((hb_summ 0).mul_left lam)) fun d ↦ ?_
      refine ContinuousMap.norm_le _ (add_nonneg ((norm_nonneg _).trans (hb_le 1 1 le_rfl d 0))
        (mul_nonneg hlam.le ((norm_nonneg _).trans (hb_le 0 0 le_rfl d 0)))) |>.mpr fun z ↦ ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      have htz := hterm_eq_on_closedBall z (sphere_subset_closedBall z.2) d
      have hd_val : (d : ℝ) * (degProjHarmAll m d v_lp).1 z = fderiv ℝ (term d) z z := by
        rw [htz.fderiv_eq, euler_fderiv_eval (hpoly_pair d).1 z]
        dsimp [gPoly]; rw [← MvPolynomial.sphereEval_apply, hpoly_eval d]
      have h0_val : (degProjHarmAll m d v_lp).1 z = term d z := by
        rw [htz.self_of_nhds]; dsimp [gPoly]; rw [← MvPolynomial.sphereEval_apply, hpoly_eval d]
      rw [Real.norm_eq_abs, add_mul, hd_val, h0_val]
      have hf1 : |fderiv ℝ (term d) z z| ≤ b_bound 1 d :=
        (ContinuousLinearMap.le_opNorm _ _).trans ((by
          rw [norm_eq_of_mem_sphere z, mul_one, ← norm_iteratedFDeriv_one] :
          ‖fderiv ℝ (term d) z‖ * ‖(z : E)‖ = ‖iteratedFDeriv ℝ 1 (term d) z‖).trans_le
            (hb_le 1 1 le_rfl d z))
      have hf0 : |lam * term d z| ≤ lam * b_bound 0 d := by
        rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs (term d z) ▸ norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := term d) (x := z) ▸
            hb_le 0 0 le_rfl d z) hlam.le
      exact (abs_add_le _ _).trans (add_le_add hf1 hf0)
    have hw_tsum : w_bd = ∑' d : ℕ, ((d : ℝ) + lam) • (degProjHarmAll m d v_lp).1 := by
      ext z; change ⟪∇ F z, (z : E)⟫_ℝ + lam * F z = ContinuousMap.evalCLM ℝ z _
      rw [← (hsumm_d.hasSum.map (ContinuousMap.evalCLM ℝ z)
        (ContinuousMap.evalCLM ℝ z).continuous).tsum_eq]
      have hfderiv_F : fderiv ℝ F z = ∑' d : ℕ, fderiv ℝ (term d) z :=
        fderiv_tsum_apply (hu := hb_summ 1) (fun d ↦ ((hterm_cd d).of_le (by simp)).differentiable
            one_ne_zero)
          (fun d y ↦ by rw [← norm_iteratedFDeriv_one]; exact hb_le 1 1 le_rfl d y)
          (Summable.of_norm_bounded (hb_summ 0) fun d ↦
            norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := term d) (x := (0 : E)) ▸ hb_le 0 0 le_rfl d 0) z
      have hsumm_fd : Summable (fun d : ℕ ↦ fderiv ℝ (term d) z) :=
        Summable.of_norm_bounded (hb_summ 1) fun d ↦ by
          rw [← norm_iteratedFDeriv_one]; exact hb_le 1 1 le_rfl d z
      have hsumm_t0 : Summable (fun d : ℕ ↦ term d z) :=
        Summable.of_norm_bounded (hb_summ 0) fun d ↦
          norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := term d) (x := (z : E)) ▸ hb_le 0 0 le_rfl d z
      rw [inner_gradient_left, hfderiv_F]
      change (ContinuousLinearMap.apply ℝ ℝ (z : E)) (∑' d : ℕ, fderiv ℝ (term d) z) +
        lam * ∑' d : ℕ, term d z = _
      rw [(ContinuousLinearMap.apply ℝ ℝ (z : E)).map_tsum hsumm_fd,
        ← hsumm_t0.tsum_mul_left lam,
        ← (((ContinuousLinearMap.apply ℝ ℝ (z : E)).hasSum hsumm_fd.hasSum).summable).tsum_add
          (hsumm_t0.mul_left lam)]
      refine tsum_congr fun d ↦ ?_
      have htz := hterm_eq_on_closedBall z (sphere_subset_closedBall z.2) d
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousMap.evalCLM_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [htz.fderiv_eq, htz.self_of_nhds, euler_fderiv_eval (hpoly_pair d).1 z]
      dsimp [gPoly]; rw [← MvPolynomial.sphereEval_apply, hpoly_eval d]; ring
    have htoLp_w : ContinuousMap.toLp 2 σ ℝ w_bd = ContinuousMap.toLp 2 σ ℝ vqCont := by
      refine ConformalGeometry.ext_sphereHarmonicCoeff fun idx ↦ ?_
      let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))
      let L_idx : C(sphere (0 : E) 1, ℝ) →L[ℝ] ℝ :=
        (innerSL ℝ (b idx)).comp (ContinuousMap.toLp 2 σ ℝ)
      have hL_apply (g : C(sphere (0 : E) 1, ℝ)) :
          L_idx g = ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ g) idx :=
        (ConformalGeometry.sphereHarmonicCoeff_eq_inner m (ContinuousMap.toLp 2 σ ℝ g) idx).symm
      have h1 : HasSum (fun d : ℕ ↦ ConformalGeometry.sphereHarmonicCoeff m
            (((d : ℝ) + lam) • ContinuousMap.toLp 2 σ ℝ (degProjHarmAll m d v_lp).1) idx)
          (ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ w_bd) idx) := by
        rw [hw_tsum, ← hL_apply]
        exact (hsumm_d.hasSum.map L_idx L_idx.continuous).congr_fun fun d ↦ by
          dsimp only [Function.comp_apply]; rw [hL_apply, map_smul]
      have hcoeff_w : ConformalGeometry.sphereHarmonicCoeff m (ContinuousMap.toLp 2 σ ℝ w_bd) idx =
          ((idx.1 : ℝ) + lam) * ConformalGeometry.sphereHarmonicCoeff m v_lp idx :=
        h1.unique ((hasSum_ite_eq idx.1
          (((idx.1 : ℝ) + lam) * ConformalGeometry.sphereHarmonicCoeff m v_lp idx)).congr_fun
          fun d ↦ by
            rw [sphereHarmonicCoeff_smul_degProjHarmAll]
            by_cases hd : d = idx.1 <;> simp [hd])
      obtain ⟨Mq, hMq⟩ := isCompact_univ.exists_bound_of_continuousOn vqCont.continuous.continuousOn
      have hvq_meas : AEStronglyMeasurable (fun y : sphere (0 : E) 1 ↦ (v y) ^ q) σ :=
        vqCont.continuous.aestronglyMeasurable
      have hvq_le : ∀ y : sphere (0 : E) 1, |(v y) ^ q| ≤ Mq := fun y ↦
        Real.norm_eq_abs ((v y) ^ q) ▸ hMq y (mem_univ y)
      have hfp_c : vCont = ⟨fun z ↦ radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z,
          (continuousOn_radialPoissonRobin hlam
            (vqCont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hvq_le
            ).comp_continuous continuous_subtype_val fun z ↦ sphere_subset_closedBall z.2⟩ :=
        ContinuousMap.ext hv_fp
      have hspec := sphereHarmonicCoeff_radialPoissonRobin hlam hvq_meas hvq_le idx
      have hv_lp_eq : v_lp = ContinuousMap.toLp 2 σ ℝ
          ⟨fun z ↦ radialPoissonRobin m lam (fun y ↦ (v y) ^ q) z, _⟩ :=
        congrArg (ContinuousMap.toLp 2 σ ℝ) hfp_c
      let hmem_vq : MemLp (fun y : sphere (0 : E) 1 ↦ (v y) ^ q) 2 σ :=
        MemLp.of_bound hvq_meas Mq
          (ae_of_all _ fun y ↦ Real.norm_eq_abs ((v y) ^ q) ▸ hvq_le y)
      have hvq_lp_eq : hmem_vq.toLp _ = ContinuousMap.toLp 2 σ ℝ vqCont :=
        Lp.ext (hmem_vq.coeFn_toLp.trans (vqCont.coeFn_toLp (p := 2) (𝕜 := ℝ) σ).symm)
      rw [hcoeff_w, hv_lp_eq, hspec, hvq_lp_eq]
    have hw_eq : w_bd = vqCont :=
      open MvPolynomial in ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) σ htoLp_w
    intro z
    have hz : w_bd z = vqCont z := congrArg (fun f : C(sphere (0 : E) 1, ℝ) ↦ f z) hw_eq
    change ⟪∇ F z, (z : E)⟫_ℝ + lam * F z = (v z) ^ q at hz
    rwa [← hF_eq_v z] at hz
  have hF_pos : ∀ x ∈ closedBall (0 : E) 1, 0 < F x := by
    rw [← ball_union_sphere]; rintro x (hx_ball | hx_sph)
    · have hF_harm : HarmonicOnNhd F (ball (0 : E) 1) := fun y hy ↦
        ⟨(hF_smooth.of_le (by simp)).contDiffAt,
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hy)
            fun w hw ↦ hF_lap w (ball_subset_closedBall hw)⟩
      have hrep := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (Nat.succ_ne_zero m)
        hF_smooth.continuous.continuousOn hF_harm hx_ball
      rw [hrep, show (fun y : sphere (0 : E) 1 ↦ F y) = v from funext hF_eq_v]
      have hnorm_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball
      have hmono := TauCeti.ballPoissonIntegral_mono (integrable_const ε₀)
        (hv_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) hv_ge hnorm_lt
      rw [TauCeti.ballPoissonIntegral_const (Nat.succ_ne_zero m) hnorm_lt ε₀] at hmono
      exact hε₀_pos.trans_le hmono
    · rw [hF_eq_v ⟨x, hx_sph⟩]; exact hε₀_pos.trans_le (hv_ge ⟨x, hx_sph⟩)
  exact ⟨F, hF_smooth, hF_pos, hF_lap, hF_eq_v, hF_robin⟩

private lemma robin_surface_integral_eq {m : ℕ} {q lam : ℝ}
    {F f_u f_φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF_smooth : ContDiff ℝ ∞ F)
    (hF_robin : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ⟪∇ F z, (z : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ + lam * F z = (F z) ^ q)
    (htr_u : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, f_u y = F y)
    (hint1 : Integrable f_φ (PaperLib.Sobolev.ballSurfMeas m)) :
    (∫ y, f_φ y * ⟪∇ F y, y⟫_ℝ ∂PaperLib.Sobolev.ballSurfMeas m) +
        lam * (∫ y, F y * f_φ y ∂PaperLib.Sobolev.ballSurfMeas m) =
      ∫ y, (f_u y) ^ q * f_φ y ∂PaperLib.Sobolev.ballSurfMeas m := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have _ := PaperLib.Sobolev.isFiniteMeasure_ballSurfMeas m
  have hgradF_cont : Continuous (fun y : E ↦ ⟪∇ F y, y⟫_ℝ) :=
    Continuous.inner ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hF_smooth.of_le (by simp)).continuous_fderiv one_ne_zero)) continuous_id
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hgradF_cont.continuousOn
  have hint_grad : Integrable (fun y ↦ f_φ y * ⟪∇ F y, y⟫_ℝ) (PaperLib.Sobolev.ballSurfMeas m) :=
    (hint1.bdd_mul hgradF_cont.aestronglyMeasurable ((ae_ballSurfMeas_iff_toSphere m).mpr
      (ae_of_all _ fun z ↦ hMg z (sphere_subset_closedBall z.2)))).congr
      (ae_of_all _ fun y ↦ mul_comm (⟪∇ F y, y⟫_ℝ) (f_φ y))
  obtain ⟨MF, hMF⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hF_smooth.continuous.continuousOn
  have hint_Fφ : Integrable (fun y ↦ F y * f_φ y) (PaperLib.Sobolev.ballSurfMeas m) :=
    hint1.bdd_mul hF_smooth.continuous.aestronglyMeasurable ((ae_ballSurfMeas_iff_toSphere m).mpr
      (ae_of_all _ fun z ↦ hMF z (sphere_subset_closedBall z.2)))
  rw [← integral_const_mul lam, ← integral_add hint_grad (hint_Fφ.const_mul lam)]
  have hsphere_ae : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, y ∈ sphere (0 : E) 1 := by
    rw [PaperLib.Sobolev.ballSurfMeas_eq_restrict_sphere]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  refine integral_congr_ae ?_; filter_upwards [hsphere_ae, htr_u] with y hy_sph hy_tr
  have hrob := hF_robin ⟨y, hy_sph⟩; dsimp at hrob ⊢; rw [hy_tr, ← hrob]; ring

private lemma inner_add_neg_one_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c : V) : ⟪a + (-1 : ℝ) • b, c⟫_ℝ = ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ := by
  rw [inner_add_left, real_inner_smul_left]; ring

private lemma robin_diff_eq_zero {B gF gu tF tu lam : ℝ}
    (h1 : B = (gF - gu) + lam * (tF - tu)) (heq : gF + lam * tF = gu + lam * tu) : B = 0 := by
  linarith

private lemma norm_eq_zero_of_coercive {c r B : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hcoer : c * r * r ≤ B) (hB : B = 0) : r = 0 := by
  by_contra hne; have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
  linarith [mul_pos (mul_pos hc hr_pos) hr_pos]

/-- **Smooth harmonic Robin bootstrap on the closed unit ball**: every bounded nonnegative weak
solution `u₁ ∈ W^{1,2}(unitBallOpen m)` with positive boundary `L^{q+1}` integral is represented by
`F ∈ C^∞(ℝ^{m+1})` positive and harmonic on `closedBall 0 1` solving `⟪∇ F, z⟫ + lam * F = F^q`. -/
theorem exists_smooth_harmonic_robin_of_weak_solution {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    (hq1 : 1 < q) (hlam : 0 < lam)
    {u₁ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2} {K_star : ℝ} (hK_pos : 0 < K_star)
    (hf_nn : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, 0 ≤ PaperLib.Sobolev.ballTraceL2 m u₁ y)
    (hf_le : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, PaperLib.Sobolev.ballTraceL2 m u₁ y ≤ K_star)
    (hf_pos : 0 < ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ (q + 1)
      ∂PaperLib.Sobolev.ballSurfMeas m)
    (hel : ∀ φ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      PaperLib.Sobolev.ballRobinForm m lam u₁ φ =
        ∫ y, (PaperLib.Sobolev.ballTraceL2 m u₁ y) ^ q *
          (PaperLib.Sobolev.ballTraceL2 m φ y) ∂PaperLib.Sobolev.ballSurfMeas m) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < F x) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, Δ F x = 0) ∧
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ⟪∇ F z, (z : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ + lam * F z = (F z) ^ q) ∧
      (W1p.value u₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
          (PaperLib.Sobolev.unitBallOpen m : Set _)] F) ∧
      (W1p.gradient u₁ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
          (PaperLib.Sobolev.unitBallOpen m : Set _)] ∇ F) ∧
      (∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m, PaperLib.Sobolev.ballTraceL2 m u₁ y = F y) := by
  refine Exists.elim
    (exists_continuous_pos_fixedPoint_of_weak_robin hq1 hlam hK_pos hf_nn hf_le hf_pos hel)
    fun v hv_ex1 ↦ Exists.elim hv_ex1 fun ε₀ hv_rest ↦ ?_
  have hv_fp := hv_rest.2.2.2.2.1; have htr_u₁_eq := hv_rest.2.2.2.2.2
  refine Exists.elim (exists_smooth_harmonic_robin_of_pos_fixedPoint hm hlam hv_rest.1
    hv_rest.2.1 hv_rest.2.2.1 hv_fp) fun F hF_rest ↦ ?_
  have hF_smooth := hF_rest.1; have hF_pos := hF_rest.2.1; have hF_lap := hF_rest.2.2.1
  have hF_eq_v := hF_rest.2.2.2.1; have hF_robin := hF_rest.2.2.2.2
  refine Exists.elim
    (exists_w1p_and_inner_gradient_eq_boundary_of_harmonic m (hF_smooth.of_le (by simp)) hF_lap)
    fun F_W hFW_rest ↦ ?_
  have hFW_val := hFW_rest.1; have hFW_grad := hFW_rest.2.1
  have hFW_tr := hFW_rest.2.2.1; have hFW_green := hFW_rest.2.2.2
  have htr_u₁_F : ∀ᵐ y ∂PaperLib.Sobolev.ballSurfMeas m,
      PaperLib.Sobolev.ballTraceL2 m u₁ y = F y :=
    (ae_ballSurfMeas_iff_toSphere m).mpr (((ae_ballSurfMeas_iff_toSphere m).mp htr_u₁_eq).mono
      fun z hz ↦ hz.trans ((hv_fp z).symm.trans (hF_eq_v z).symm))
  have hFW_el : ∀ φ : W1p volume (PaperLib.Sobolev.unitBallOpen m) 2,
      PaperLib.Sobolev.ballRobinForm m lam F_W φ =
        PaperLib.Sobolev.ballRobinForm m lam u₁ φ := fun φ ↦ by
    have hg_eq : ⟪W1p.gradient F_W, W1p.gradient φ⟫_ℝ =
        ∫ y, PaperLib.Sobolev.ballTraceL2 m φ y * ⟪∇ F y, y⟫_ℝ ∂PaperLib.Sobolev.ballSurfMeas m :=
      (real_inner_comm (W1p.gradient φ) (W1p.gradient F_W)).trans (hFW_green φ)
    have hl2 : ⟪PaperLib.Sobolev.ballTraceL2 m F_W, PaperLib.Sobolev.ballTraceL2 m φ⟫_ℝ =
        ∫ y, F y * PaperLib.Sobolev.ballTraceL2 m φ y ∂PaperLib.Sobolev.ballSurfMeas m :=
      (L2.inner_def (PaperLib.Sobolev.ballTraceL2 m F_W)
        (PaperLib.Sobolev.ballTraceL2 m φ)).trans (integral_congr_ae (hFW_tr.mono fun y hy ↦
          (congrArg (⟪·, (PaperLib.Sobolev.ballTraceL2 m φ) y⟫_ℝ) hy).trans
            (by simp only [RCLike.inner_apply, conj_trivial, mul_comm])))
    have _ := PaperLib.Sobolev.isFiniteMeasure_ballSurfMeas m
    have hint1 := (Lp.memLp (PaperLib.Sobolev.ballTraceL2 m φ)).integrable one_le_two
    exact (PaperLib.Sobolev.ballRobinForm_apply m lam F_W φ).trans
      ((congrArg₂ (· + ·) hg_eq (congrArg (lam * ·) hl2)).trans
        ((robin_surface_integral_eq hF_smooth hF_robin htr_u₁_F hint1).trans (hel φ).symm))
  have hFW_eq_u₁ : F_W = u₁ := by
    refine Exists.elim (PaperLib.Sobolev.isCoercive_ballRobinForm m hlam) fun c_coer hc_pair ↦ ?_
    let δ := F_W + (-1 : ℝ) • u₁
    have hg : W1p.gradient δ = W1p.gradient F_W + (-1 : ℝ) • W1p.gradient u₁ :=
      (W1p.gradient_add F_W _).trans
        (congrArg (W1p.gradient F_W + ·) (W1p.gradient_smul (-1 : ℝ) u₁))
    have ht : PaperLib.Sobolev.ballTraceL2 m δ =
        PaperLib.Sobolev.ballTraceL2 m F_W + (-1 : ℝ) • PaperLib.Sobolev.ballTraceL2 m u₁ :=
      ((PaperLib.Sobolev.ballTraceL2 m).toLinearMap.map_add F_W ((-1 : ℝ) • u₁)).trans
        (congrArg (PaperLib.Sobolev.ballTraceL2 m F_W + ·)
          ((PaperLib.Sobolev.ballTraceL2 m).toLinearMap.map_smul (-1 : ℝ) u₁))
    have h1 := (PaperLib.Sobolev.ballRobinForm_apply m lam δ δ).trans
      (congrArg₂ (· + ·)
        ((congrArg (⟪·, W1p.gradient δ⟫_ℝ) hg).trans (inner_add_neg_one_smul _ _ _))
        (congrArg (lam * ·) ((congrArg (⟪·, PaperLib.Sobolev.ballTraceL2 m δ⟫_ℝ) ht).trans
          (inner_add_neg_one_smul _ _ _))))
    have h0 : PaperLib.Sobolev.ballRobinForm m lam δ δ = 0 :=
      robin_diff_eq_zero h1 ((PaperLib.Sobolev.ballRobinForm_apply m lam F_W δ).symm.trans
        ((hFW_el δ).trans (PaperLib.Sobolev.ballRobinForm_apply m lam u₁ δ)))
    have hδ0 : δ = 0 := norm_eq_zero.mp
      (norm_eq_zero_of_coercive hc_pair.1 (norm_nonneg δ) (hc_pair.2 δ) h0)
    exact Subtype.ext (by
      have hv : F_W.1 + (-1 : ℝ) • u₁.1 = 0 := congrArg Subtype.val hδ0
      rwa [neg_one_smul, add_neg_eq_zero] at hv)
  exact ⟨F, hF_smooth, hF_pos, hF_lap, hF_robin,
    hFW_eq_u₁ ▸ hFW_val, hFW_eq_u₁ ▸ hFW_grad, htr_u₁_F⟩

end PaperLib.PDE

end
