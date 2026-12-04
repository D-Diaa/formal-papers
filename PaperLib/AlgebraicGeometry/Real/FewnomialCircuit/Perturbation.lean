module

public import PaperLib.AlgebraicGeometry.Real.FewnomialCircuit.GaleDuality
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Rat

/-!
# Perturbation Stability, Rational Approximation, and Polynomial Circuit Realization

This module develops inverse-function-theorem perturbation stability for non-degenerate positive
solutions of fewnomial systems, exact cardinality stability at Bihan's sharp bound $n + 1$,
sign-preserving rational approximation of bounded integer linear combinations, genuine
multivariate polynomial circuit realizations, and non-vacuity witnesses for `galeNondegenerateSet`
on top of `PaperLib.AlgebraicGeometry.Real.FewnomialCircuit.GaleDuality`.

## Main declarations

* `Fewnomial.exists_delta_isNondegeneratePosSol_of_injective`: local persistence of any finite
  family of distinct non-degenerate positive solutions under small perturbations of $(c, w)$.
* `Fewnomial.exists_delta_ncard_isNondegeneratePosSol_eq`: exact cardinality stability at Bihan's
  sharp bound $n + 1$.
* `Fewnomial.exists_rat_approx_preserving_bounded_int_comb`: simultaneous rational approximation
  preserving exact `Real.sign` on all $B$-bounded integer linear combinations.
* `Fewnomial.mvPolyCircuitSystem`, `Fewnomial.eval_mvPolyCircuitSystem`: genuine multivariate
  polynomial system associated to a natural-exponent circuit.
* `Fewnomial.exists_int_and_nat_circuit_mvPoly_ncard_eq`: integer and natural-exponent polynomial
  circuit realization preserving all $B$-bounded integer linear combination signs and attaining
  exactly $n + 1$ non-degenerate positive solutions.
* `Fewnomial.exists_galeNondegenerateSet_witnesses`: positive and negative non-vacuity witnesses
  for `galeNondegenerateSet` at $n = 2$.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Fewnomial

/-! ### Perturbation Stability and Polynomial Circuit Realization -/

section PerturbationAndRealization

variable {n : ℕ}

private lemma contDiff_evalSystem_expVec {ι : Type*} [Fintype ι] :
    ContDiff ℝ 1 (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦
      (p.1, evalSystem p.1.1 p.1.2 (expVec p.2))) := by
  refine contDiff_fst.prodMk ?_
  rw [contDiff_pi]
  intro i
  have heq : (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦
      evalSystem p.1.1 p.1.2 (expVec p.2) i) =
      fun p ↦ ∑ k : ι, p.1.1 i k * Real.exp (∑ j : Fin n, p.1.2 k j * p.2 j) := by
    ext p; simp only [evalSystem_apply, realMonomial_expVec]
  rw [heq]
  refine ContDiff.sum fun k _ ↦ ?_
  have hc : ContDiff ℝ 1
      (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1.1 i k) :=
    (contDiff_apply_apply (𝕜 := ℝ) i k).comp (contDiff_fst.comp contDiff_fst)
  have hexp : ContDiff ℝ 1 (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦
      Real.exp (∑ j : Fin n, p.1.2 k j * p.2 j)) := by
    refine Real.contDiff_exp.comp (ContDiff.sum fun j _ ↦ ?_)
    have hw : ContDiff ℝ 1
        (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1.2 k j) :=
      (contDiff_apply_apply (𝕜 := ℝ) k j).comp (contDiff_snd.comp contDiff_fst)
    have hu : ContDiff ℝ 1
        (fun p : ((Fin n → ι → ℝ) × (ι → Fin n → ℝ)) × (Fin n → ℝ) ↦ p.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd
    exact hw.mul hu
  exact hc.mul hexp

private lemma continuousAt_finset_sum_real {X α : Type*} [TopologicalSpace X] {x : X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ k ∈ s, ContinuousAt (f k) x) :
    ContinuousAt (fun y ↦ ∑ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exists_delta_single_isNondegeneratePosSol {ι : Type*} [Fintype ι]
    {c : Fin n → ι → ℝ} {w : ι → Fin n → ℝ} {z₀ : Fin n → ℝ}
    (hz₀ : IsNondegeneratePosSol c w z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c' : Fin n → ι → ℝ) (w' : ι → Fin n → ℝ),
      (∀ i k, |c' i k - c i k| < δ) →
      (∀ k j, |w' k j - w k j| < δ) →
      ∃ z' : Fin n → ℝ, IsNondegeneratePosSol c' w' z' ∧ ∀ j, |z' j - z₀ j| < ε := by
  let P := (Fin n → ι → ℝ) × (ι → Fin n → ℝ)
  let Φ : P × (Fin n → ℝ) → P × (Fin n → ℝ) := fun p ↦ (p.1, evalSystem p.1.1 p.1.2 (expVec p.2))
  let θ₀ : P := (c, w)
  let u₀ : Fin n → ℝ := logVec z₀
  have hz₀_pos : IsPositiveVec z₀ := (isNondegeneratePosSol_iff.mp hz₀).1
  have hΦ_smooth : ContDiff ℝ 1 Φ := contDiff_evalSystem_expVec
  have hΦ_diff : DifferentiableAt ℝ Φ (θ₀, u₀) :=
    (hΦ_smooth.differentiable one_ne_zero).differentiableAt
  let DΦ : (P × (Fin n → ℝ)) →L[ℝ] (P × (Fin n → ℝ)) := fderiv ℝ Φ (θ₀, u₀)
  have hDΦ : HasFDerivAt Φ DΦ (θ₀, u₀) := hΦ_diff.hasFDerivAt
  have hDΦ_fst : ∀ v : P × (Fin n → ℝ), (DΦ v).1 = v.1 := fun v ↦ by
    have h1 : HasFDerivAt (fun p : P × (Fin n → ℝ) ↦ (Φ p).1)
        ((ContinuousLinearMap.fst ℝ P (Fin n → ℝ)).comp DΦ) (θ₀, u₀) :=
      ((ContinuousLinearMap.fst ℝ P (Fin n → ℝ)).hasFDerivAt (x := Φ (θ₀, u₀))).comp (θ₀, u₀) hDΦ
    have h2 : HasFDerivAt (fun p : P × (Fin n → ℝ) ↦ p.1)
        (ContinuousLinearMap.fst ℝ P (Fin n → ℝ)) (θ₀, u₀) := hasFDerivAt_fst
    exact congrArg (fun f ↦ f v) (h1.unique h2)
  have hDΦ_snd_zero : ∀ du : Fin n → ℝ,
      (DΦ (0, du)).2 = logJacobianMatrix c w u₀ *ᵥ du := fun du ↦ by
    let incl : (Fin n → ℝ) → P × (Fin n → ℝ) := fun u ↦ (θ₀, u)
    have hincl : HasFDerivAt incl (ContinuousLinearMap.inr ℝ P (Fin n → ℝ)) u₀ :=
      (hasFDerivAt_const θ₀ u₀).prodMk (hasFDerivAt_id u₀)
    have hcomp : HasFDerivAt (fun u ↦ (Φ (incl u)).2)
        ((ContinuousLinearMap.snd ℝ P (Fin n → ℝ)).comp
          (DΦ.comp (ContinuousLinearMap.inr ℝ P (Fin n → ℝ)))) u₀ :=
      ((ContinuousLinearMap.snd ℝ P (Fin n → ℝ)).hasFDerivAt (x := Φ (incl u₀))).comp u₀
        (hDΦ.comp u₀ hincl)
    have hdirect : HasFDerivAt (fun u ↦ evalSystem c w (expVec u))
        (Matrix.mulVecLin (logJacobianMatrix c w u₀)).toContinuousLinearMap u₀ :=
      hasFDerivAt_evalSystem_expVec c w u₀
    have heq := hcomp.unique hdirect
    simpa [LinearMap.toContinuousLinearMap] using congrArg (fun f ↦ f du) heq
  have hDΦ_inj : Function.Injective DΦ := by
    change Function.Injective DΦ.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_zero : DΦ v = 0 := hv
    have hv1 : v.1 = 0 := by rw [← hDΦ_fst v, hv_zero]; rfl
    have hv_eq : v = (0, v.2) := Prod.ext hv1 rfl
    have hv2 : logJacobianMatrix c w u₀ *ᵥ v.2 = 0 := by
      rw [← hDΦ_snd_zero v.2, ← hv_eq, hv_zero]; rfl
    have hdet : (logJacobianMatrix c w u₀).det ≠ 0 :=
      (isNondegeneratePosSol_iff_logJacobianMatrix.mp hz₀).2.2
    have hmul_inj : Function.Injective (logJacobianMatrix c w u₀).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hv2_zero : v.2 = 0 := hmul_inj (hv2.trans (Matrix.mulVec_zero _).symm)
    exact Prod.ext hv1 hv2_zero
  have hDΦ_bij : Function.Bijective DΦ :=
    ⟨hDΦ_inj, LinearMap.injective_iff_surjective.mp hDΦ_inj⟩
  let eDΦ : (P × (Fin n → ℝ)) ≃L[ℝ] (P × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective DΦ.toLinearMap hDΦ_bij).toContinuousLinearEquiv
  have hDΦ_equiv : HasFDerivAt Φ (eDΦ : (P × (Fin n → ℝ)) →L[ℝ] (P × (Fin n → ℝ))) (θ₀, u₀) := by
    have heq : (eDΦ : (P × (Fin n → ℝ)) →L[ℝ] (P × (Fin n → ℝ))) = DΦ :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rwa [heq]
  let H := (hΦ_smooth.contDiffAt (x := (θ₀, u₀))).toOpenPartialHomeomorph Φ hDΦ_equiv one_ne_zero
  have hΦ_val : Φ (θ₀, u₀) = (θ₀, 0) := by
    refine Prod.ext rfl ?_
    simp only [Φ, θ₀, u₀, expVec_logVec hz₀_pos, (isNondegeneratePosSol_iff.mp hz₀).2.1]
  have htgt_mem : (θ₀, (0 : Fin n → ℝ)) ∈ H.target := by
    rw [← hΦ_val]
    exact (hΦ_smooth.contDiffAt).image_mem_toOpenPartialHomeomorph_target hDΦ_equiv one_ne_zero
  have hsrc_mem : (θ₀, u₀) ∈ H.source :=
    (hΦ_smooth.contDiffAt).mem_toOpenPartialHomeomorph_source hDΦ_equiv one_ne_zero
  have hsymm_val : H.symm (θ₀, 0) = (θ₀, u₀) := by
    rw [← hΦ_val]
    exact H.left_inv hsrc_mem
  let u_map : P → Fin n → ℝ := fun θ ↦ (H.symm (θ, 0)).2
  have hu_cont : ContinuousAt u_map θ₀ := by
    have h1 : ContinuousAt (fun θ : P ↦ (θ, (0 : Fin n → ℝ))) θ₀ :=
      continuousAt_id.prodMk continuousAt_const
    have h2 : ContinuousAt (fun θ : P ↦ H.symm (θ, (0 : Fin n → ℝ))) θ₀ :=
      (H.continuousAt_symm htgt_mem).comp (f := fun θ : P ↦ (θ, (0 : Fin n → ℝ))) h1
    exact continuousAt_snd.comp h2
  have hexp_cont : ContinuousAt (fun θ : P ↦ expVec (u_map θ)) θ₀ := by
    have he : Continuous (expVec (n := n)) :=
      continuous_pi fun j ↦ Real.continuous_exp.comp (continuous_apply j)
    exact he.continuousAt.comp hu_cont
  have hdet_cont : ContinuousAt (fun θ : P ↦ (logJacobianMatrix θ.1 θ.2 (u_map θ)).det) θ₀ := by
    have hmat : ContinuousAt (fun θ : P ↦ logJacobianMatrix θ.1 θ.2 (u_map θ)) θ₀ := by
      refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
      simp only [logJacobianMatrix_apply, realMonomial_expVec]
      refine continuousAt_finset_sum_real Finset.univ fun k _ ↦ ?_
      have hc : ContinuousAt (fun θ : P ↦ θ.1 i k) θ₀ :=
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).continuousAt
      have hw : ContinuousAt (fun θ : P ↦ θ.2 k j) θ₀ :=
        ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd)).continuousAt
      have hex : ContinuousAt (fun θ : P ↦ Real.exp (∑ m : Fin n, θ.2 k m * u_map θ m)) θ₀ := by
        refine Real.continuous_exp.continuousAt.comp
          (continuousAt_finset_sum_real Finset.univ fun m _ ↦ ?_)
        exact (((continuous_apply m).comp
          ((continuous_apply k).comp continuous_snd)).continuousAt).mul
          ((continuous_apply m).continuousAt.comp hu_cont)
      exact (hc.mul hw).mul hex
    exact continuous_id.matrix_det.continuousAt.comp hmat
  have hu₀_eq : u_map θ₀ = u₀ := by simp [u_map, hsymm_val]
  have hdet₀_ne : (logJacobianMatrix θ₀.1 θ₀.2 (u_map θ₀)).det ≠ 0 := by
    rw [hu₀_eq]
    exact (isNondegeneratePosSol_iff_logJacobianMatrix.mp hz₀).2.2
  have hnhds_tgt : ∀ᶠ θ in nhds θ₀, (θ, (0 : Fin n → ℝ)) ∈ H.target :=
    (continuousAt_id.prodMk continuousAt_const).eventually (H.open_target.mem_nhds htgt_mem)
  have hnhds_det : ∀ᶠ θ in nhds θ₀, (logJacobianMatrix θ.1 θ.2 (u_map θ)).det ≠ 0 :=
    hdet_cont.eventually (isOpen_ne.mem_nhds hdet₀_ne)
  have hnhds_close : ∀ᶠ θ in nhds θ₀, dist (expVec (u_map θ)) (expVec (u_map θ₀)) < ε :=
    hexp_cont.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hnhds_tgt.and (hnhds_det.and hnhds_close))
  refine ⟨δ, hδ_pos, fun c' w' hc' hw' ↦ ?_⟩
  have hdist : dist (c', w') θ₀ < δ := by
    rw [Prod.dist_eq]
    refine max_lt ((dist_pi_lt_iff hδ_pos).mpr fun i ↦ (dist_pi_lt_iff hδ_pos).mpr fun k ↦ ?_)
      ((dist_pi_lt_iff hδ_pos).mpr fun k ↦ (dist_pi_lt_iff hδ_pos).mpr fun j ↦ ?_)
    · rw [Real.dist_eq]; exact hc' i k
    · rw [Real.dist_eq]; exact hw' k j
  obtain ⟨htgt, hdet_ne, hclose⟩ := hδ_ball hdist
  have hH_eq : Φ (H.symm ((c', w'), 0)) = ((c', w'), 0) := H.right_inv htgt
  have hfst_eq : (H.symm ((c', w'), 0)).1 = (c', w') := congrArg Prod.fst hH_eq
  have hsnd_eq : evalSystem c' w' (expVec (u_map (c', w'))) = 0 := by
    have h2 := congrArg Prod.snd hH_eq
    dsimp only [Φ] at h2
    rwa [hfst_eq] at h2
  refine ⟨expVec (u_map (c', w')), ?_, fun j ↦ ?_⟩
  · rw [isNondegeneratePosSol_iff_logJacobianMatrix, logVec_expVec]
    exact ⟨isPositiveVec_expVec _, hsnd_eq, hdet_ne⟩
  · have hj := (dist_le_pi_dist _ _ j).trans_lt hclose
    rw [hu₀_eq, expVec_logVec hz₀_pos, Real.dist_eq] at hj
    exact hj

/-- Perturbation stability for $m$ distinct non-degenerate positive solutions: small perturbations
of $(c, w)$ preserve all $m$ distinct non-degenerate positive solutions within any prescribed
tolerance $\varepsilon > 0$. -/
theorem exists_delta_isNondegeneratePosSol_of_injective {ι : Type*} [Fintype ι] {m : ℕ}
    {c : Fin n → ι → ℝ} {w : ι → Fin n → ℝ} {z : Fin m → Fin n → ℝ}
    (hz_inj : Function.Injective z) (hz_sol : ∀ r : Fin m, IsNondegeneratePosSol c w (z r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c' : Fin n → ι → ℝ) (w' : ι → Fin n → ℝ),
      (∀ i k, |c' i k - c i k| < δ) →
      (∀ k j, |w' k j - w k j| < δ) →
      ∃ z' : Fin m → Fin n → ℝ,
        Function.Injective z' ∧
        (∀ r : Fin m, IsNondegeneratePosSol c' w' (z' r)) ∧
        (∀ r j, |z' r j - z r j| < ε) := by
  have hsep : ∀ r : Fin m, ∃ η > 0, η ≤ ε ∧
      ∀ s : Fin m, s ≠ r → 2 * η ≤ dist (z r) (z s) := fun r ↦ by
    let others : Finset (Fin m) := Finset.univ.erase r
    by_cases ho : others.Nonempty
    · let dmin : ℝ := others.inf' ho fun s ↦ dist (z r) (z s)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro s hs
        exact dist_pos.mpr fun h ↦ (Finset.mem_erase.mp hs).1 (hz_inj h.symm)
      refine ⟨min ε (dmin / 2), lt_min hε (half_pos hdmin_pos), min_le_left _ _, fun s hsr ↦ ?_⟩
      have hs_mem : s ∈ others := Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
      have hle : dmin ≤ dist (z r) (z s) := Finset.inf'_le _ hs_mem
      have hmin : min ε (dmin / 2) ≤ dmin / 2 := min_le_right _ _
      linarith
    · refine ⟨ε, hε, le_rfl, fun s hsr ↦ ?_⟩
      exact (ho ⟨s, Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩⟩).elim
  choose η hη_pos hη_le hη_sep using hsep
  have hsingle : ∀ r : Fin m, ∃ δr > 0, ∀ (c' : Fin n → ι → ℝ) (w' : ι → Fin n → ℝ),
      (∀ i k, |c' i k - c i k| < δr) →
      (∀ k j, |w' k j - w k j| < δr) →
      ∃ z' : Fin n → ℝ, IsNondegeneratePosSol c' w' z' ∧ ∀ j, |z' j - z r j| < η r := fun r ↦
    exists_delta_single_isNondegeneratePosSol (hz_sol r) (hη_pos r)
  choose δr hδr_pos hδr using hsingle
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun r ↦ Fin.elim0 r,
      fun r ↦ Fin.elim0 r⟩⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δr
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hδr_pos r
    refine ⟨δ, hδ_pos, fun c' w' hc' hw' ↦ ?_⟩
    have hsol' : ∀ r : Fin m,
        ∃ z' : Fin n → ℝ, IsNondegeneratePosSol c' w' z' ∧ ∀ j, |z' j - z r j| < η r := fun r ↦
      hδr r c' w'
        (fun i k ↦ (hc' i k).trans_le (Finset.inf'_le δr (Finset.mem_univ r)))
        (fun k j ↦ (hw' k j).trans_le (Finset.inf'_le δr (Finset.mem_univ r)))
    choose z' hz'_sol hz'_close using hsol'
    have hz'_inj : Function.Injective z' := fun r s hrs ↦ by
      by_contra hne_rs
      have hdist_r : dist (z' r) (z r) < η r :=
        (dist_pi_lt_iff (hη_pos r)).mpr fun j ↦ by rw [Real.dist_eq]; exact hz'_close r j
      have hdist_s : dist (z' s) (z s) < η s :=
        (dist_pi_lt_iff (hη_pos s)).mpr fun j ↦ by rw [Real.dist_eq]; exact hz'_close s j
      have htri : dist (z r) (z s) ≤ dist (z r) (z' r) + dist (z' s) (z s) := by
        rw [← hrs]; exact dist_triangle _ _ _
      rw [dist_comm (z r) (z' r)] at htri
      have h1 := hη_sep r s (Ne.symm hne_rs)
      have h2 := hη_sep s r hne_rs
      rw [dist_comm] at h2
      linarith
    exact ⟨z', hz'_inj, hz'_sol, fun r j ↦ (hz'_close r j).trans_le (hη_le r)⟩

/-- Exact cardinality stability at Bihan's sharp bound: if $(c, w)$ has $n + 1$ non-degenerate
positive solutions, then every sufficiently close $(c', w')$ also has exactly $n + 1$
non-degenerate positive solutions. -/
theorem exists_delta_ncard_isNondegeneratePosSol_eq {c : Fin n → Fin (n + 2) → ℝ}
    {w : Fin (n + 2) → Fin n → ℝ}
    (hcard : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.ncard = n + 1) :
    ∃ δ > 0, ∀ (c' : Fin n → Fin (n + 2) → ℝ) (w' : Fin (n + 2) → Fin n → ℝ),
      (∀ i k, |c' i k - c i k| < δ) →
      (∀ k j, |w' k j - w k j| < δ) →
      {z : Fin n → ℝ | IsNondegeneratePosSol c' w' z}.ncard = n + 1 := by
  have hfin := finite_setOf_isNondegeneratePosSol c w
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  let e : Fin (n + 1) ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let z : Fin (n + 1) → Fin n → ℝ := fun r ↦ (e r).1
  have hz_inj : Function.Injective z := fun a b h ↦ e.injective (Subtype.ext h)
  have hz_sol : ∀ r, IsNondegeneratePosSol c w (z r) := fun r ↦ by
    have : (e r).1 ∈ hfin.toFinset := (e r).2
    simpa using this
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_isNondegeneratePosSol_of_injective hz_inj hz_sol zero_lt_one
  refine ⟨δ, hδ_pos, fun c' w' hc' hw' ↦ ?_⟩
  obtain ⟨z', hz'_inj, hz'_sol, _⟩ := hδ c' w' hc' hw'
  have hle : {z : Fin n → ℝ | IsNondegeneratePosSol c' w' z}.ncard ≤ n + 1 :=
    ncard_setOf_isNondegeneratePosSol_le c' w'
  have hge : n + 1 ≤ {z : Fin n → ℝ | IsNondegeneratePosSol c' w' z}.ncard := by
    have hsub : Set.range z' ⊆ {z : Fin n → ℝ | IsNondegeneratePosSol c' w' z} := by
      rintro _ ⟨r, rfl⟩; exact hz'_sol r
    have hrange_card : (Set.range z').ncard = n + 1 := by
      rw [Set.ncard_range_of_injective hz'_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hrange_card]
    exact Set.ncard_le_ncard hsub (finite_setOf_isNondegeneratePosSol c' w')
  exact le_antisymm hle hge

/-- Simultaneous rational approximation preserving the exact sign (`Real.sign`) of every
$B$-bounded integer linear combination of a finite real family $\mu : \iota \to \mathbb{R}$. -/
theorem exists_rat_approx_preserving_bounded_int_comb {ι : Type*} [Fintype ι] (B : ℕ)
    (μ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ι → ℚ,
      (∀ k : ι, |(q k : ℝ) - μ k| < ε) ∧
      (∀ β : ι → ℤ, (∀ k : ι, |β k| ≤ (B : ℤ)) →
        Real.sign (∑ k : ι, (β k : ℝ) * (q k : ℝ)) = Real.sign (∑ k : ι, (β k : ℝ) * μ k)) := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range μ)
  have hfin_V : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range μ)
  let b := Module.Basis.ofVectorSpace ℚ V
  cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex ℚ V)
  let α : ι → Module.Basis.ofVectorSpaceIndex ℚ V → ℚ :=
    fun k r ↦ b.repr ⟨μ k, Submodule.subset_span (Set.mem_range_self k)⟩ r
  have hμ_repr : ∀ k : ι, μ k = ∑ r, (α k r : ℝ) * (b r : ℝ) := fun k ↦ by
    have h := b.sum_repr ⟨μ k, Submodule.subset_span (Set.mem_range_self k)⟩
    have hval := congrArg (fun v : V ↦ (v : ℝ)) h
    rw [Submodule.coe_sum] at hval
    have hterm : ∀ r, (((b.repr ⟨μ k, Submodule.subset_span (Set.mem_range_self k)⟩ r • b r : V) :
        ℝ)) = (α k r : ℝ) * (b r : ℝ) := fun r ↦ by
      change (α k r : ℚ) • (b r : ℝ) = _
      exact Rat.smul_def _ _
    simp_rw [hterm] at hval
    exact hval.symm
  let S : Finset (ι → ℤ) :=
    (Finset.univ.pi fun _ : ι ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)).map
      ⟨fun f k ↦ f k (Finset.mem_univ k), fun f g h ↦ by ext k _; exact congrFun h k⟩
  have hS_mem : ∀ β : ι → ℤ, (∀ k, |β k| ≤ (B : ℤ)) → β ∈ S := fun β hβ ↦ by
    rw [Finset.mem_map]
    refine ⟨fun k _ ↦ β k, Finset.mem_pi.mpr fun k _ ↦ ?_, by ext k; rfl⟩
    rw [Finset.mem_Icc]
    exact abs_le.mp (hβ k)
  let M : ℝ := 1 + (∑ k : ι, ∑ r, |(α k r : ℝ)|) +
    ∑ β ∈ S, ∑ k : ι, ∑ r, |(β k : ℝ) * (α k r : ℝ)|
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ k : ι, ∑ r, |(α k r : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑ β ∈ S, ∑ k : ι, ∑ r, |(β k : ℝ) * (α k r : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        abs_nonneg _
    linarith
  let S_nz : Finset (ι → ℤ) := S.filter fun β ↦ ∑ k : ι, (β k : ℝ) * μ k ≠ 0
  let m_min : ℝ := if h : S_nz.Nonempty then
    min ε (S_nz.inf' h fun β ↦ |∑ k : ι, (β k : ℝ) * μ k|) else ε
  have hm_pos : 0 < m_min := by
    dsimp only [m_min]
    split_ifs with h
    · refine lt_min hε ((Finset.lt_inf'_iff h).mpr fun β hβ ↦ ?_)
      exact abs_pos.mpr (Finset.mem_filter.mp hβ).2
    · exact hε
  let η : ℝ := m_min / M
  have hη_pos : 0 < η := div_pos hm_pos hM_pos
  have hrat_b : ∀ r, ∃ t : ℚ, |(t : ℝ) - (b r : ℝ)| < η := fun r ↦ by
    obtain ⟨t, h1, h2⟩ :=
      exists_rat_btwn (sub_lt_self (b r : ℝ) hη_pos |>.trans (lt_add_of_pos_right _ hη_pos))
    exact ⟨t, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose t ht using hrat_b
  let q : ι → ℚ := fun k ↦ ∑ r, α k r * t r
  refine ⟨q, fun k ↦ ?_, fun β hβ ↦ ?_⟩
  · have hdiff : (q k : ℝ) - μ k = ∑ r, (α k r : ℝ) * ((t r : ℝ) - (b r : ℝ)) := by
      rw [hμ_repr k]
      simp only [q, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    calc |∑ r, (α k r : ℝ) * ((t r : ℝ) - (b r : ℝ))|
        ≤ ∑ r, |(α k r : ℝ) * ((t r : ℝ) - (b r : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, |(α k r : ℝ)| * η := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht r).le (abs_nonneg _)
      _ = (∑ r, |(α k r : ℝ)|) * η := (Finset.sum_mul _ _ _).symm
      _ < M * η := by
          refine mul_lt_mul_of_pos_right ?_ hη_pos
          have hk_le : (∑ r, |(α k r : ℝ)|) ≤ ∑ k' : ι, ∑ r, |(α k' r : ℝ)| :=
            Finset.single_le_sum (f := fun k' : ι ↦ ∑ r, |(α k' r : ℝ)|)
              (fun k' _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _) (Finset.mem_univ k)
          have h2 : 0 ≤ ∑ β ∈ S, ∑ k' : ι, ∑ r, |(β k' : ℝ) * (α k' r : ℝ)| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp only [M]; linarith
      _ = m_min := mul_div_cancel₀ _ hM_pos.ne'
      _ ≤ ε := by dsimp only [m_min]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  · by_cases hzero : ∑ k : ι, (β k : ℝ) * μ k = 0
    · have hcoeff0 : ∀ r, (∑ k : ι, (β k : ℚ) * α k r) = 0 := by
        have hV0 : (∑ k : ι, (β k : ℚ) • (⟨μ k, Submodule.subset_span (Set.mem_range_self k)⟩ : V))
            = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          have hterm : ∀ k : ι,
              (((β k : ℚ) • (⟨μ k, Submodule.subset_span (Set.mem_range_self k)⟩ : V) : V) : ℝ) =
                (β k : ℝ) * μ k := fun k ↦ by
            change (β k : ℚ) • μ k = _
            rw [Rat.smul_def, Rat.cast_intCast]
          simp_rw [hterm]
          exact hzero
        intro r
        have hr := congrArg (b.coord r) hV0
        simp only [map_sum, map_smul, map_zero, smul_eq_mul, Module.Basis.coord_apply] at hr
        exact hr
      have hq0 : ∑ k : ι, (β k : ℝ) * (q k : ℝ) = 0 := by
        have hq_rat : (∑ k : ι, (β k : ℚ) * q k) = 0 := by
          calc ∑ k : ι, (β k : ℚ) * q k
              = ∑ k : ι, ∑ r, (β k : ℚ) * α k r * t r := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [q, Finset.mul_sum, mul_assoc]
            _ = ∑ r, (∑ k : ι, (β k : ℚ) * α k r) * t r := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
            _ = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hcoeff0 r, zero_mul]
        have hcast := congrArg (Rat.cast (K := ℝ)) hq_rat
        simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcast
      rw [hzero, hq0]
    · have hβ_nz : β ∈ S_nz := Finset.mem_filter.mpr ⟨hS_mem β hβ, hzero⟩
      have hdiff_lt : |(∑ k : ι, (β k : ℝ) * (q k : ℝ)) - (∑ k : ι, (β k : ℝ) * μ k)| <
          |∑ k : ι, (β k : ℝ) * μ k| := by
        have hdiff : (∑ k : ι, (β k : ℝ) * (q k : ℝ)) - (∑ k : ι, (β k : ℝ) * μ k) =
            ∑ k : ι, ∑ r, ((β k : ℝ) * (α k r : ℝ)) * ((t r : ℝ) - (b r : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_sub, hμ_repr k]
          simp only [q, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib, mul_sub,
            Finset.mul_sum, mul_assoc]
        rw [hdiff]
        calc |∑ k : ι, ∑ r, ((β k : ℝ) * (α k r : ℝ)) * ((t r : ℝ) - (b r : ℝ))|
            ≤ ∑ k : ι, |∑ r, ((β k : ℝ) * (α k r : ℝ)) * ((t r : ℝ) - (b r : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : ι, ∑ r, |((β k : ℝ) * (α k r : ℝ)) * ((t r : ℝ) - (b r : ℝ))| :=
              Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : ι, ∑ r, |(β k : ℝ) * (α k r : ℝ)| * η :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht r).le (abs_nonneg _)
          _ = (∑ k : ι, ∑ r, |(β k : ℝ) * (α k r : ℝ)|) * η := by
              simp_rw [← Finset.sum_mul]
          _ < M * η := by
              refine mul_lt_mul_of_pos_right ?_ hη_pos
              have hβ_le : (∑ k : ι, ∑ r, |(β k : ℝ) * (α k r : ℝ)|) ≤
                  ∑ β' ∈ S, ∑ k : ι, ∑ r, |(β' k : ℝ) * (α k r : ℝ)| :=
                Finset.single_le_sum (f := fun β' ↦ ∑ k : ι, ∑ r, |(β' k : ℝ) * (α k r : ℝ)|)
                  (fun β' _ ↦ Finset.sum_nonneg fun k _ ↦
                    Finset.sum_nonneg fun r _ ↦ abs_nonneg _)
                  (hS_mem β hβ)
              have h1 : 0 ≤ ∑ k : ι, ∑ r, |(α k r : ℝ)| :=
                Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _
              dsimp only [M]; linarith
          _ = m_min := mul_div_cancel₀ _ hM_pos.ne'
          _ ≤ |∑ k : ι, (β k : ℝ) * μ k| := by
              have hne : S_nz.Nonempty := ⟨β, hβ_nz⟩
              simp only [m_min, hne, ↓reduceDIte]
              exact (min_le_right _ _).trans (Finset.inf'_le _ hβ_nz)
      rcases lt_or_gt_of_ne hzero with hneg | hpos
      · have hq_neg : ∑ k : ι, (β k : ℝ) * (q k : ℝ) < 0 := by
          rw [abs_of_neg hneg] at hdiff_lt
          linarith [(abs_lt.mp hdiff_lt).2]
        rw [Real.sign_of_neg hq_neg, Real.sign_of_neg hneg]
      · have hq_pos : 0 < ∑ k : ι, (β k : ℝ) * (q k : ℝ) := by
          rw [abs_of_pos hpos] at hdiff_lt
          linarith [(abs_lt.mp hdiff_lt).1]
        rw [Real.sign_of_pos hq_pos, Real.sign_of_pos hpos]

/-- The genuine multivariate polynomial system
$P_i(X) = \sum_k c_{i, k} X^{w^{\mathrm{nat}}_k} \in \mathbb{R}[X_1, \dots, X_n]$ associated to a
natural-exponent fewnomial system $(c, w^{\mathrm{nat}})$. -/
noncomputable def mvPolyCircuitSystem {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w_nat : ι → Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ k : ι, MvPolynomial.C (c i k) *
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (w_nat k)) 1

lemma mvPolyCircuitSystem_def {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w_nat : ι → Fin n → ℕ) :
    mvPolyCircuitSystem c w_nat = fun i ↦
      ∑ k : ι, MvPolynomial.C (c i k) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (w_nat k)) 1 := rfl

/-- Evaluating `mvPolyCircuitSystem c w_nat` at $z \in \mathbb{R}^n$ agrees with `evalSystem`. -/
@[simp, grind =]
theorem eval_mvPolyCircuitSystem {ι : Type*} [Fintype ι] (c : Fin n → ι → ℝ)
    (w_nat : ι → Fin n → ℕ) (z : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.eval z (mvPolyCircuitSystem c w_nat i) =
      evalSystem c (fun k j ↦ (w_nat k j : ℝ)) z i := by
  simp only [mvPolyCircuitSystem, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_monomial, one_mul, evalSystem_apply, realMonomial_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (c i k * ·) ?_
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Integer and natural-exponent polynomial circuit realization from any real system attaining
Bihan's sharp bound: for $1 \le n$ and any bound $B \in \mathbb{N}$, there exist an affine circuit
$w^{\mathrm{int}} : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{Z}$ preserving signs
of all $B$-bounded integer linear combinations of $w$ and a translated natural-exponent circuit
$w^{\mathrm{nat}} : \mathrm{Fin}\, (n + 2) \to \mathrm{Fin}\, n \to \mathbb{N}$ whose genuine
multivariate polynomial system `mvPolyCircuitSystem c w_nat` has exactly $n + 1$ non-degenerate
positive solutions. -/
theorem exists_int_and_nat_circuit_mvPoly_ncard_eq (hn : 1 ≤ n) (B : ℕ)
    {c : Fin n → Fin (n + 2) → ℝ} {w : Fin (n + 2) → Fin n → ℝ}
    (hcard : {z : Fin n → ℝ | IsNondegeneratePosSol c w z}.ncard = n + 1) :
    ∃ (w_int : Fin (n + 2) → Fin n → ℤ) (w_nat : Fin (n + 2) → Fin n → ℕ)
      (shift : Fin n → ℤ),
      IsAffineCircuit (fun k j ↦ (w_int k j : ℝ)) ∧
      (∀ β : Fin (n + 2) × Fin n → ℤ, (∀ p, |β p| ≤ (B : ℤ)) →
        Real.sign (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * (w_int p.1 p.2 : ℝ)) =
          Real.sign (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * w p.1 p.2)) ∧
      (∀ k j, (w_nat k j : ℤ) = w_int k j + shift j) ∧
      IsAffineCircuit (fun k j ↦ (w_nat k j : ℝ)) ∧
      {z : Fin n → ℝ | IsNondegeneratePosSol c (fun k j ↦ (w_nat k j : ℝ)) z}.ncard = n + 1 ∧
      ∀ z : Fin n → ℝ, ∀ i : Fin n,
        MvPolynomial.eval z (mvPolyCircuitSystem c w_nat i) =
          evalSystem c (fun k j ↦ (w_nat k j : ℝ)) z i := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_ncard_isNondegeneratePosSol_eq hcard
  obtain ⟨q, hq_close, hq_sign⟩ :=
    exists_rat_approx_preserving_bounded_int_comb B (fun p : Fin (n + 2) × Fin n ↦ w p.1 p.2) hδ_pos
  let w_rat : Fin (n + 2) → Fin n → ℝ := fun k j ↦ (q (k, j) : ℝ)
  have hcard_rat : {z : Fin n → ℝ | IsNondegeneratePosSol c w_rat z}.ncard = n + 1 :=
    hδ c w_rat (fun i k ↦ by simpa using hδ_pos) (fun k j ↦ hq_close (k, j))
  let D : ℕ := ∏ p : Fin (n + 2) × Fin n, (q p).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (q p).pos
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  let w_int : Fin (n + 2) → Fin n → ℤ :=
    fun k j ↦ (q (k, j)).num * ((D / (q (k, j)).den : ℕ) : ℤ)
  have hw_int_cast : ∀ k j, (w_int k j : ℝ) = (D : ℝ) * (q (k, j) : ℝ) := fun k j ↦ by
    have hdvd : (q (k, j)).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (k, j))
    have hD_eq : (D : ℝ) = ((q (k, j)).den : ℝ) * ((D / (q (k, j)).den : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hq_eq : (q (k, j) : ℝ) = ((q (k, j)).num : ℝ) / ((q (k, j)).den : ℝ) :=
      Rat.cast_def (q (k, j))
    have hden_ne : ((q (k, j)).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q (k, j)).pos.ne'
    simp only [w_int, Int.cast_mul, Int.cast_natCast, hD_eq, hq_eq]
    field_simp [hden_ne]
  have hw_int_smul : (fun k j ↦ (w_int k j : ℝ)) = (D : ℝ) • w_rat := by
    ext k j; simp [hw_int_cast, w_rat]
  have hcard_int :
      {z : Fin n → ℝ | IsNondegeneratePosSol c (fun k j ↦ (w_int k j : ℝ)) z}.ncard = n + 1 := by
    rw [hw_int_smul]
    let e : ({z : Fin n → ℝ | IsNondegeneratePosSol c ((D : ℝ) • w_rat) z} : Set (Fin n → ℝ)) ≃
        ({z : Fin n → ℝ | IsNondegeneratePosSol c w_rat z} : Set (Fin n → ℝ)) :=
      nondegeneratePosSolSmulEquiv c w_rat hD_pos_real.ne'
    rw [ncard_eq_of_subtype_equiv e, hcard_rat]
  have hw_int_circ : IsAffineCircuit (fun k j ↦ (w_int k j : ℝ)) :=
    isAffineCircuit_of_ncard_isNondegeneratePosSol_eq hn hcard_int
  have hsign_int : ∀ β : Fin (n + 2) × Fin n → ℤ, (∀ p, |β p| ≤ (B : ℤ)) →
      Real.sign (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * (w_int p.1 p.2 : ℝ)) =
        Real.sign (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * w p.1 p.2) := fun β hβ ↦ by
    have hmul : (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * (w_int p.1 p.2 : ℝ)) =
        (D : ℝ) * ∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * (q p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [hw_int_cast]; ring
    rw [hmul, ← hq_sign β hβ]
    rcases lt_trichotomy (∑ p : Fin (n + 2) × Fin n, (β p : ℝ) * (q p : ℝ)) 0 with
      hlt | heq0 | hgt
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hD_pos_real hlt), Real.sign_of_neg hlt]
    · rw [heq0, mul_zero]
    · rw [Real.sign_of_pos (mul_pos hD_pos_real hgt), Real.sign_of_pos hgt]
  let shift : Fin n → ℤ := fun j ↦ ∑ m : Fin (n + 2), |w_int m j|
  have hnonneg : ∀ k j, 0 ≤ w_int k j + shift j := fun k j ↦ by
    have hle : |w_int k j| ≤ shift j :=
      Finset.single_le_sum (fun m _ ↦ abs_nonneg (w_int m j)) (Finset.mem_univ k)
    have hneg : -w_int k j ≤ |w_int k j| := neg_le_abs (w_int k j)
    linarith
  let w_nat : Fin (n + 2) → Fin n → ℕ := fun k j ↦ (w_int k j + shift j).toNat
  have hw_nat_eq : ∀ k j, (w_nat k j : ℤ) = w_int k j + shift j := fun k j ↦
    Int.toNat_of_nonneg (hnonneg k j)
  have hw_nat_real : (fun k j ↦ (w_nat k j : ℝ)) =
      fun k ↦ (fun m j ↦ (w_int m j : ℝ)) k + (fun j ↦ (shift j : ℝ)) := by
    ext k j
    have h1 := congrArg (Int.cast (R := ℝ)) (hw_nat_eq k j)
    simpa using h1
  have hcard_nat :
      {z : Fin n → ℝ | IsNondegeneratePosSol c (fun k j ↦ (w_nat k j : ℝ)) z}.ncard = n + 1 := by
    rw [hw_nat_real]
    have heq : {z : Fin n → ℝ |
        IsNondegeneratePosSol c
          (fun k ↦ (fun m j ↦ (w_int m j : ℝ)) k + fun j ↦ (shift j : ℝ)) z} =
        {z : Fin n → ℝ | IsNondegeneratePosSol c (fun k j ↦ (w_int k j : ℝ)) z} := by
      ext z; exact isNondegeneratePosSol_add_const_iff c (fun m j ↦ (w_int m j : ℝ))
        (fun j ↦ (shift j : ℝ)) z
    rw [heq, hcard_int]
  have hw_nat_circ : IsAffineCircuit (fun k j ↦ (w_nat k j : ℝ)) :=
    isAffineCircuit_of_ncard_isNondegeneratePosSol_eq hn hcard_nat
  exact ⟨w_int, w_nat, shift, hw_int_circ, hsign_int, hw_nat_eq, hw_nat_circ, hcard_nat,
    fun z i ↦ eval_mvPolyCircuitSystem c w_nat z i⟩

end PerturbationAndRealization

/-! ### Gale Non-Degenerate Solution Witnesses ($n = 2$) -/

section GaleWitnesses

/-- Positive and negative witnesses for `galeNondegenerateSet` at $n = 2$. -/
theorem exists_galeNondegenerateSet_witnesses :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (a b lam : Fin n → ℝ) (lam_last y₁ y₂ : ℝ),
      y₁ ∈ galeNondegenerateSet a b lam lam_last ∧
      y₂ ∉ galeNondegenerateSet a b lam lam_last := by
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → ℝ := ![1, 1]
  let lam : Fin 2 → ℝ := ![1, -1]
  have hch : (1 : ℝ) ∈ posChamber a b :=
    ⟨zero_lt_one, fun i ↦ by fin_cases i <;> norm_num [a, b]⟩
  have hmaster : galeMaster a b lam 1 1 = 1 := by
    rw [galeMaster_apply, Fin.prod_univ_two]
    norm_num [a, b, lam]
  have hpoly : (galeDerivPoly a b lam 1).eval 1 ≠ 0 := by
    rw [eval_galeDerivPoly, Fin.prod_univ_two, Fin.sum_univ_two]
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h0, h1]
    norm_num [a, b, lam]
  have hderiv : deriv (galeMaster a b lam 1) 1 ≠ 0 :=
    mt (deriv_galeMaster_eq_zero_iff a b lam 1 hch).mp hpoly
  refine ⟨2, inferInstance, a, b, lam, 1, 1, 0, ⟨hch, hmaster, hderiv⟩, ?_⟩
  intro h0
  exact zero_notMem_posChamber a b h0.1

end GaleWitnesses

end Fewnomial
