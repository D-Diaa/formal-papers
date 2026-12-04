/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sInteriorPde

import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Instances.Matrix

/-!
# Interior `W^{4,s}` (`s > n`) A Priori Regularity for Monge–Ampère

Using the twice-differentiated interior PDE from `W4sInteriorPde`, proves
`exists_lpNorm_iteratedFDeriv_four_compact_bound_sb`: uniform interior `L^s(K)` bound on `D⁴ u`
for classical convex `C⁴` solutions of `mongeAmpereDet u = g` on any compact subset `K ⊆ Ω`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ## Section 1: Pointwise `D³(∂_p u)` and finite-sum continuity helpers -/

section Helpers

/-- Pointwise bound on `|D²(∂_p u)(y)(e_i, e_j)|` in terms of `‖D³ u‖`. -/
theorem abs_fderiv_fderiv_vp_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {M3 : ℝ} (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (p i j : Fin n) :
    let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let vp : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z ep
    |fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ M3 := by
  intro ep vp
  have h := hasDerivAt_snd_partial_eq_gen hΩ hu hy p i j
  have hγ0 : y + (0 : ℝ) • ep = y := by simp
  have h2_eq : ∀ z, fderiv ℝ (fderiv ℝ u) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
    fun z ↦ by simp [iteratedFDeriv_two_apply]
  have h3 : fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 3 u y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    have h' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (y + t • ep)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (iteratedFDeriv ℝ 3 u y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1])
        0 := by
      simp_rw [h2_eq]
      have hu2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 u) y := by
        have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) u y := by
          simpa using hu.contDiffAt (hΩ.mem_nhds hy)
        exact h3c.iteratedFDeriv_right (m := 1) le_rfl
      have hfd := (hu2_cd.differentiableAt one_ne_zero).hasFDerivAt
      let ev2 : ContinuousMultilinearMap ℝ
          (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
      have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 u)
          (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) (y + (0 : ℝ) • ep) := by
        rw [hγ0]; exact ev2.hasFDerivAt.comp y hfd
      have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
      refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      rw [iteratedFDeriv_succ_apply_left]
      have htail : Fin.tail ![ep, EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] =
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] := rfl
      change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) ep = _
      simp [ev2, htail]
    exact h.unique h'
  rw [h3]
  calc |iteratedFDeriv ℝ 3 u y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 3 u y‖ * ∏ k : Fin 3,
          ‖![ep, EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] k‖ :=
        (iteratedFDeriv ℝ 3 u y).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 3 u y‖ := by simp [ep, Fin.prod_univ_three, PiLp.norm_single]
    _ ≤ M3 := hu3 y hy

/-- `ContinuousOn` for finite sums of continuous-on functions. -/
theorem continuousOn_sum_sb {X ι : Type*} [TopologicalSpace X] {S : Set X}
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) S := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have h_eq :
          (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ## Section 2: Uniform interior `L^s(K)` a priori bound for `D⁴ u` -/

section UniformBound

private lemma f_rhs_lpNorm_le_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hball : closedBall x₀ R ⊆ Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    {M2 M3 K_g2s : ℝ} (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3) (hKg2s : 0 ≤ K_g2s)
    (hu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    (hg2s : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s)
    (p q : Fin n) :
    let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vp : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z ep
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z eq_
    let f_rhs : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y eq_ -
        ∑ i : Fin n, ∑ j : Fin n,
          (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
            Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
              (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace *
            fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    lpNorm f_rhs s (volume.restrict (ball x₀ R)) ≤
      K_g2s +
        ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * M3) *
          (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ := by
  intro ep eq_ vp vq f_rhs
  have hball_Ω : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  have hvp_cd : ContDiffOn ℝ 3 vp Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
  have hvq_cd : ContDiffOn ℝ 3 vq Ω :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
  let g1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y eq_
  let g2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    -∑ i : Fin n, ∑ j : Fin n,
      (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
        Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
          (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace *
        fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hf_split : f_rhs = g1 + g2 := by
    ext y; simp [f_rhs, g1, g2, sub_eq_add_neg]
  have hg1_cd : ContDiffOn ℝ 0 g1 Ω :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num))).fderiv_of_isOpen (m := 0) hΩ
          (by norm_num))
  have hg1_meas : AEStronglyMeasurable g1 (volume.restrict (ball x₀ R)) :=
    (hg1_cd.continuousOn.mono hball_Ω).aestronglyMeasurable measurableSet_ball
  have hg1_eq : ∀ y ∈ Ω, g1 y = iteratedFDeriv ℝ 2 g y ![eq_, ep] := fun y hy ↦ by
    have hg2 := (hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have hg1_fd : fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y =
        (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ g) y) :=
      ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp y
        (hg2.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    simp only [g1, hg1_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      iteratedFDeriv_two_apply]
    rfl
  have hg1_e : eLpNorm g1 s (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal K_g2s := by
    have hle : ∀ᵐ y ∂volume.restrict (ball x₀ R),
        ‖g1 y‖ ≤ ‖iteratedFDeriv ℝ 2 g y‖ :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [hg1_eq y (hball_Ω hy), Real.norm_eq_abs]
        calc |iteratedFDeriv ℝ 2 g y ![eq_, ep]|
            ≤ ‖iteratedFDeriv ℝ 2 g y‖ * ∏ k : Fin 2, ‖![eq_, ep] k‖ :=
              (iteratedFDeriv ℝ 2 g y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 g y‖ := by
              simp [eq_, ep, Fin.prod_univ_two, PiLp.norm_single]
    have h1 : eLpNorm g1 s (volume.restrict (ball x₀ R)) ≤
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict (ball x₀ R)) :=
      eLpNorm_mono_ae hg1_meas hle
    have h2 : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict (ball x₀ R)) ≤
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hball_Ω le_rfl)
    exact h1.trans (h2.trans hg2s)
  have hg1_ne : eLpNorm g1 s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg1_e
  have hg1_lp : lpNorm g1 s (volume.restrict (ball x₀ R)) ≤ K_g2s :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg1_e).trans_eq (ENNReal.toReal_ofReal hKg2s)
  have hhess_c := continuousOn_mongeAmpereHessian hΩ (hu.of_le (by norm_num))
  have hvq2_c : ∀ r c : Fin n, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ vq) y
      (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) Ω := fun r c ↦ by
    have hfd := hvq_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single c (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single r (1 : ℝ))).continuous.comp_continuousOn
        (hfd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)))
  have hvp2_c : ∀ i j : Fin n, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ vp) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
    have hfd := hvp_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        (hfd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)))
  have hg2_cont : ContinuousOn g2 Ω := by
    refine (continuousOn_sum_sb Finset.univ fun i _ ↦
      continuousOn_sum_sb Finset.univ fun j _ ↦ ?_).neg
    refine ContinuousOn.mul ?_ (hvp2_c i j)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine continuousOn_sum_sb Finset.univ fun r _ ↦
      continuousOn_sum_sb Finset.univ fun c _ ↦ ContinuousOn.mul ?_ ?_
    · have hupd : ContinuousOn (fun y ↦
          ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate) Ω := by
        refine (Continuous.matrix_adjugate continuous_id).comp_continuousOn ?_
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_matrix fun a b ↦ ?_
        by_cases ha : a = j
        · have h_eq : (fun y : Ω ↦
              ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b) =
              fun _ ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) b := by
            ext y; simp [Matrix.updateRow_apply, ha]
          change Continuous (fun y : Ω ↦
            ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b)
          rw [h_eq]; exact continuous_const
        · have h_eq : (fun y : Ω ↦
              ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b) =
              fun y : Ω ↦ mongeAmpereHessian u y a b := by
            ext y; simp [Matrix.updateRow_apply, ha]
          change Continuous (fun y : Ω ↦
            ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b)
          rw [h_eq]
          exact (continuous_id.matrix_elem a b).comp
            (continuousOn_iff_continuous_domRestrict.1 hhess_c)
      exact (continuous_id.matrix_elem r c).comp_continuousOn hupd
    · by_cases hc : c = j
      · simp [hc, continuousOn_const]
      · simpa [hc] using hvq2_c c r
  have hg2_meas : AEStronglyMeasurable g2 (volume.restrict (ball x₀ R)) :=
    (hg2_cont.mono hball_Ω).aestronglyMeasurable measurableSet_ball
  let M_lin : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * M3
  have hg2_bnd : ∀ y ∈ ball x₀ R, |g2 y| ≤ M_lin := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hball_Ω hy
    dsimp only [g2]
    rw [abs_neg]
    calc |∑ i : Fin n, ∑ j : Fin n,
            (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
              Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
                (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace *
              fderiv ℝ (fderiv ℝ vp) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            |(((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
              Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
                (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace *
              fderiv ℝ (fderiv ℝ vp) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
            ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * M3 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hC' := mongeAmpereCofactor_deriv_abs_le hΩ (hu.of_le (by norm_num)) hM2 hM3
            hu2 hu3 hyΩ i j q
          have hvp_bnd := abs_fderiv_fderiv_vp_le hΩ (hu.of_le (by norm_num)) hu3 hyΩ p i j
          exact mul_le_mul hC' hvp_bnd (abs_nonneg _) (by positivity)
      _ = M_lin := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            M_lin]; ring
  have hg2_lp : lpNorm g2 s (volume.restrict (ball x₀ R)) ≤
      M_lin * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ :=
    lpNorm_const_le_of_measure_ball Fact.out hs_top (by positivity) hg2_meas hg2_bnd
  have hg2_ne : eLpNorm g2 s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
    (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) (hg2_cont.mono hball)
      (isCompact_closedBall x₀ R) measurableSet_ball ball_subset_closedBall s).eLpNorm_ne_top
  have hadd_e : eLpNorm f_rhs s (volume.restrict (ball x₀ R)) ≤
      eLpNorm g1 s (volume.restrict (ball x₀ R)) +
        eLpNorm g2 s (volume.restrict (ball x₀ R)) := by
    rw [hf_split]
    exact eLpNorm_add_le Fact.out
  calc lpNorm f_rhs s (volume.restrict (ball x₀ R))
      ≤ (eLpNorm g1 s (volume.restrict (ball x₀ R)) +
          eLpNorm g2 s (volume.restrict (ball x₀ R))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg1_ne, hg2_ne⟩) hadd_e
    _ = lpNorm g1 s (volume.restrict (ball x₀ R)) +
          lpNorm g2 s (volume.restrict (ball x₀ R)) := ENNReal.toReal_add hg1_ne hg2_ne
    _ ≤ K_g2s + M_lin * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ :=
        add_le_add hg1_lp hg2_lp

private lemma ball_vpq_lpNorm_le_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {C_ell : ℝ≥0} {δ_ell : ℝ}
    (h_ell : ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
        {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}, r < R →
        ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
          {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {c : EuclideanSpace ℝ (Fin n) → ℝ} {ε Λ β γ : ℝ},
          AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
          ε ≤ δ_ell * lam →
          (∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n, |a x i j - A i j| ≤ ε) →
          (∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n, |a x i j| ≤ Λ) →
          AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
          (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
          AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
          (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
          ∀ (u : Wkp volume Omega s 2) (f : EuclideanSpace ℝ (Fin n) → ℝ),
            (∀ᵐ x ∂volume.restrict (ball x₀ R),
              ∑ i : Fin n, ∑ j : Fin n, a x i j *
                ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ +
                ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
                c x * Wkp.value 2 u x = f x) →
            (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) s (volume.restrict (ball x₀ r)) ≤
              (C_ell : ℝ) *
                ((R ^ 2 / lam) * lpNorm f s (volume.restrict (ball x₀ R)) +
                  (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 *
                    lpNorm (Wkp.value 2 u) s (volume.restrict (ball x₀ R))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR_pos : 0 < R)
    (hball : closedBall x₀ R ⊆ Ω)
    {M2 M3 lam_cof Λ K_g2s : ℝ}
    (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3) (hlam_cof : 0 < lam_cof) (hKg2s : 0 ≤ K_g2s)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    (hg2s : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s)
    (hA_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_cof * ‖ξ‖ ^ 2 ≤ (mongeAmpereCofactor u x₀).toQuadraticForm' ξ)
    (ha_meas : AEStronglyMeasurable (mongeAmpereCofactor u) (volume.restrict (ball x₀ R)))
    (ha_osc : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n,
      |mongeAmpereCofactor u x i j - mongeAmpereCofactor u x₀ i j| ≤ δ_ell * lam_cof)
    (ha_bnd : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n, |mongeAmpereCofactor u x i j| ≤ Λ)
    (p q : Fin n) :
    let M_lin : ℝ :=
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * M3
    let V_R : ℝ := (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹
    let F_bnd : ℝ := K_g2s + M_lin * V_R
    let Z_bnd : ℝ := M2 * V_R
    let M_pq : ℝ := (C_ell : ℝ) *
      ((R ^ 2 / lam_cof) * F_bnd + (1 + Λ / lam_cof) ^ 2 * Z_bnd) / (R / 2) ^ 2
    lpNorm (iteratedFDeriv ℝ 2 (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)))
      s (volume.restrict (ball x₀ (R / 2))) ≤ M_pq := by
  intro M_lin V_R F_bnd Z_bnd M_pq
  have hsub0 : (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) w
        (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) =
      fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) := by
    ext z; simp
  rw [hsub0]
  have hball_Ω : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  have hrR : R / 2 < R := by linarith
  have hball_half : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball hrR.le
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let vp : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z ep
  let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z eq_
  let vpq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ vp z eq_
  have hvp_cd : ContDiffOn ℝ 3 vp Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
  have hvpq_cd : ContDiffOn ℝ 2 vpq Ω :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hvp_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num))
  let Omega' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
  have hV_ex : ∃ V : Wkp volume Omega' s 2,
      (Wkp.value 2 V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (ball x₀ R)] vpq :=
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 hΩ hvpq_cd
      (isCompact_closedBall x₀ R) ball_subset_closedBall hball
  obtain ⟨V, hV⟩ := hV_ex
  have hV_grad :
      (Wkp.iteratedGradient 1 V :
          EuclideanSpace ℝ (Fin n) → IteratedGradient (EuclideanSpace ℝ (Fin n)) 1) =ᵐ[
        volume.restrict (ball x₀ R)] iteratedGradientChain vpq 1 :=
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 V (hvpq_cd.mono hball_Ω) hV
  let f_rhs : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y eq_ -
      ∑ i : Fin n, ∑ j : Fin n,
        (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
          Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace *
          fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hpde_ae : ∀ᵐ y ∂volume.restrict (ball x₀ R),
      ∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u y i j *
        ⟪Wkp.iteratedGradient 1 V y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin n)),
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 V) y⟫_ℝ +
        (0 : ℝ) * Wkp.value 2 V y = f_rhs y := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hV_grad] with y hy hgy
    have hyΩ : y ∈ Ω := hball_Ω hy
    simp only [inner_zero_left, zero_mul, add_zero]
    have hinner : ∀ i j : Fin n,
        ⟪Wkp.iteratedGradient 1 V y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ =
        fderiv ℝ (fderiv ℝ vpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      rw [hgy]
      exact snd_partial_inner_iteratedGradientChain hΩ hvpq_cd hyΩ i j
    simp_rw [hinner]
    exact mongeAmpere_twice_differentiated_interior_pde hΩ hu hg hdet hyΩ p q
  have h_ell_res := h_ell (A := mongeAmpereCofactor u x₀) hlam_cof hA_quad
    (Omega := Omega') (x₀ := x₀) (r := R / 2) (R := R) hrR Subset.rfl
    (a := mongeAmpereCofactor u) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
    (ε := δ_ell * lam_cof) (Λ := Λ) (β := 0) (γ := 0)
    ha_meas le_rfl ha_osc ha_bnd aestronglyMeasurable_const
    (Eventually.of_forall fun _ _ ↦ by simp) aestronglyMeasurable_const
    (Eventually.of_forall fun _ _ ↦ by simp) V f_rhs hpde_ae
  have hV_lp_eq : lpNorm (iteratedFDeriv ℝ 2 vpq) s (volume.restrict (ball x₀ (R / 2))) =
      lpNorm (Wkp.iteratedGradient 1 V) s (volume.restrict (ball x₀ (R / 2))) := by
    have hgrad_half : (Wkp.iteratedGradient 1 V :
          EuclideanSpace ℝ (Fin n) → IteratedGradient (EuclideanSpace ℝ (Fin n)) 1) =ᵐ[
        volume.restrict (ball x₀ (R / 2))] iteratedGradientChain vpq 1 :=
      ae_mono (Measure.restrict_mono hball_half le_rfl) hV_grad
    have hnorm_ae : ∀ᵐ z ∂volume.restrict (ball x₀ (R / 2)),
        ‖iteratedFDeriv ℝ 2 vpq z‖ = ‖Wkp.iteratedGradient 1 V z‖ :=
      hgrad_half.mono fun z hz ↦ by rw [hz, norm_iteratedGradientChain vpq 1 z]
    have h1_meas :
        AEStronglyMeasurable (iteratedFDeriv ℝ 2 vpq) (volume.restrict (ball x₀ (R / 2))) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hvpq_cd hΩ (by simp)).mono
        (hball_half.trans hball_Ω)).aestronglyMeasurable measurableSet_ball
    have h2_meas : AEStronglyMeasurable (Wkp.iteratedGradient 1 V)
        (volume.restrict (ball x₀ (R / 2))) :=
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 V)).mono_measure
        (Measure.restrict_mono hball_half le_rfl)
    refine congrArg ENNReal.toReal ?_
    rw [← eLpNorm_norm _ h1_meas, eLpNorm_congr_ae hnorm_ae, eLpNorm_norm _ h2_meas]
  have hval_lp : lpNorm (Wkp.value 2 V) s (volume.restrict (ball x₀ R)) ≤ Z_bnd := by
    have h_eq : lpNorm (Wkp.value 2 V) s (volume.restrict (ball x₀ R)) =
        lpNorm vpq s (volume.restrict (ball x₀ R)) :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hV)
    rw [h_eq]
    have hvpq_meas : AEStronglyMeasurable vpq (volume.restrict (ball x₀ R)) :=
      (hvpq_cd.continuousOn.mono hball_Ω).aestronglyMeasurable measurableSet_ball
    refine lpNorm_const_le_of_measure_ball Fact.out hs_top (by positivity) hvpq_meas fun z hz ↦ ?_
    have hzΩ : z ∈ Ω := hball_Ω hz
    have heq : vpq z = iteratedFDeriv ℝ 2 u z ![eq_, ep] := by
      have hfd := (hu.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hzΩ)
      have h1 : fderiv ℝ vp z =
          (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ u) z) := by
        have hd := (hfd.differentiableAt one_ne_zero).hasFDerivAt
        exact ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp z hd).fderiv
      simp only [vpq, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        iteratedFDeriv_two_apply]
      rfl
    rw [heq]
    calc |iteratedFDeriv ℝ 2 u z ![eq_, ep]|
        ≤ ‖iteratedFDeriv ℝ 2 u z‖ * ∏ k : Fin 2, ‖![eq_, ep] k‖ :=
          (iteratedFDeriv ℝ 2 u z).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u z‖ := by simp [eq_, ep, Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ M2 := hu2 z hzΩ
  have hf_lp : lpNorm f_rhs s (volume.restrict (ball x₀ R)) ≤ F_bnd :=
    f_rhs_lpNorm_le_sb hΩ hs_top hball hu hg hM2 hM3 hKg2s hu2 hu3 hg2s p q
  rw [hV_lp_eq]
  have hdiv : 0 < (R / 2) ^ 2 := by positivity
  rw [le_div_iff₀' hdiv]
  have h_ell_res' :
      (R / 2) ^ 2 * lpNorm (Wkp.iteratedGradient 1 V) s (volume.restrict (ball x₀ (R / 2))) ≤
        (C_ell : ℝ) * ((R ^ 2 / lam_cof) * lpNorm f_rhs s (volume.restrict (ball x₀ R)) +
          (1 + Λ / lam_cof) ^ 2 * lpNorm (Wkp.value 2 V) s (volume.restrict (ball x₀ R))) := by
    simpa only [show R - R / 2 = R / 2 by ring, zero_mul, add_zero] using h_ell_res
  exact h_ell_res'.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hf_lp (by positivity))
    (mul_le_mul_of_nonneg_left hval_lp (by positivity))) C_ell.coe_nonneg)

private lemma exists_ball_lpNorm_iteratedFDeriv_four_le_sb {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {θ : ℝ≥0} (hθ : 0 < θ)
    {M2 K2 M3 c_g C_g lam_H Lam_H K_g2s : ℝ}
    (hM2 : 1 ≤ M2) (hK2 : 0 ≤ K2) (hM3 : 0 ≤ M3)
    (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hlamH : 0 < lam_H) (hlamLam : lam_H ≤ Lam_H)
    (hKg2s : 0 ≤ K_g2s) :
    ∃ R₀ > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}, 0 < R → R ≤ R₀ →
      closedBall x₀ R ⊆ Ω →
      ∃ M_ball ≥ 0, ∀ {u g : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2) →
        (∀ x ∈ Ω, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
          K2 * dist x y ^ (θ : ℝ)) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
        lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (ball x₀ (R / 2))) ≤ M_ball := by
  obtain ⟨C_ell, δ_ell, hδ_ell, h_ell⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq (n := n)
      hs hs_top
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlamH hlamLam
  let lam_cof : ℝ := c_g * Lam_H⁻¹
  have hlam_cof : 0 < lam_cof := mul_pos hc_g (inv_pos.2 hLam_pos)
  let C_osc : ℝ := (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * K2 + 1
  have hC_osc : 0 < C_osc := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.2 hn).le)
      (pow_nonneg (zero_le_one.trans hM2) _)) hK2) one_pos
  let R₀ : ℝ := (δ_ell * lam_cof / C_osc) ^ ((θ : ℝ)⁻¹)
  have hR₀ : 0 < R₀ := Real.rpow_pos_of_pos (div_pos (mul_pos hδ_ell hlam_cof) hC_osc) _
  refine ⟨R₀, hR₀, fun {x₀ R} hR_pos hR_le hball ↦ ?_⟩
  let Λ : ℝ := (Nat.factorial n : ℝ) * M2 ^ n
  let M_lin : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * M3
  let V_R : ℝ := (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹
  let F_bnd : ℝ := K_g2s + M_lin * V_R
  let Z_bnd : ℝ := M2 * V_R
  let M_pq : ℝ := (C_ell : ℝ) * ((R ^ 2 / lam_cof) * F_bnd + (1 + Λ / lam_cof) ^ 2 * Z_bnd) /
    (R / 2) ^ 2
  refine ⟨(n : ℝ) ^ 4 * M_pq, by positivity,
    fun {u g} hu hg hg_bnd hdet hu_ell hu2 hhol2 hu3 hg2s ↦ ?_⟩
  have hball_Ω : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  have hrR : R / 2 < R := by linarith
  have hcof_ell := uniformlyEllipticOn_cofactor_of_hessian hΩ (hu.of_le (by norm_num)) hu_ell hc_g
    hcC hg_bnd hdet
  have hA_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_cof * ‖ξ‖ ^ 2 ≤ (mongeAmpereCofactor u x₀).toQuadraticForm' ξ :=
    hcof_ell.lower_bound (hball (mem_closedBall_self hR_pos.le))
  have hosc_R : C_osc * R ^ (θ : ℝ) ≤ δ_ell * lam_cof := by
    have h1 : R ^ (θ : ℝ) ≤ R₀ ^ (θ : ℝ) :=
      Real.rpow_le_rpow hR_pos.le hR_le (NNReal.coe_nonneg θ)
    have h2 : R₀ ^ (θ : ℝ) = δ_ell * lam_cof / C_osc := by
      simp only [R₀]
      rw [← Real.rpow_mul (div_pos (mul_pos hδ_ell hlam_cof) hC_osc).le,
        inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hθ.ne'), Real.rpow_one]
    calc C_osc * R ^ (θ : ℝ)
        ≤ C_osc * R₀ ^ (θ : ℝ) := mul_le_mul_of_nonneg_left h1 hC_osc.le
      _ = δ_ell * lam_cof := by rw [h2]; field_simp [hC_osc.ne']
  have ha_meas : AEStronglyMeasurable (mongeAmpereCofactor u) (volume.restrict (ball x₀ R)) :=
    ((continuousOn_mongeAmpereCofactor hΩ (hu.of_le (by norm_num))).mono
      hball_Ω).aestronglyMeasurable measurableSet_ball
  have ha_osc : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n,
      |mongeAmpereCofactor u x i j - mongeAmpereCofactor u x₀ i j| ≤ δ_ell * lam_cof :=
    Eventually.of_forall fun x hx i j ↦ by
      have hxΩ : x ∈ Ω := hball_Ω hx
      have hx₀Ω : x₀ ∈ Ω := hball (mem_closedBall_self hR_pos.le)
      have hdist : dist x x₀ ^ (θ : ℝ) ≤ R ^ (θ : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (mem_ball.1 hx).le (NNReal.coe_nonneg θ)
      calc |mongeAmpereCofactor u x i j - mongeAmpereCofactor u x₀ i j|
          ≤ (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) *
              (K2 * dist x x₀ ^ (θ : ℝ)) :=
            mongeAmpereCofactor_abs_sub_le_of_holder hM2 hu2 hhol2 hxΩ hx₀Ω i j
        _ ≤ C_osc * dist x x₀ ^ (θ : ℝ) := by
            have h0 : 0 ≤ dist x x₀ ^ (θ : ℝ) := by positivity
            have hle : (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * K2 ≤ C_osc := by
              dsimp [C_osc]; linarith
            nlinarith
        _ ≤ C_osc * R ^ (θ : ℝ) := mul_le_mul_of_nonneg_left hdist hC_osc.le
        _ ≤ δ_ell * lam_cof := hosc_R
  have ha_bnd : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n,
      |mongeAmpereCofactor u x i j| ≤ Λ :=
    Eventually.of_forall fun x hx i j ↦ by
      rw [mongeAmpereCofactor_def]
      refine abs_adjugate_le_of_entry_le hM2 (fun r c ↦ ?_) i j
      rw [mongeAmpereHessian_apply]
      have heq : fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
          iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
        simp [iteratedFDeriv_two_apply]
      rw [heq]
      calc |iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
          ≤ ‖iteratedFDeriv ℝ 2 u x‖ * ∏ k : Fin 2,
              ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
            (iteratedFDeriv ℝ 2 u x).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 u x‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
        _ ≤ M2 := hu2 x (hball_Ω hx)
  have hlp := lpNorm_sub_ball_le_sum_iteratedGradient_sb hΩ measurableSet_ball
    (isCompact_closedBall x₀ (R / 2)) ball_subset_closedBall
    ((closedBall_subset_closedBall hrR.le).trans hball) hu (contDiffOn_const (c := 0))
    (by positivity) (fun p q ↦ ball_vpq_lpNorm_le_sb hΩ hs_top h_ell hR_pos hball hM2 hM3
      hlam_cof hKg2s hu hg hdet hu2 hu3 hg2s hA_quad ha_meas ha_osc ha_bnd p q)
  have hsub_u : u - (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = u := by
    ext z; simp
  rwa [hsub_u] at hlp

/-- **Uniform interior `W^{4,s}(K)` (`s > n`) a priori bound** for classical convex `C⁴` solutions
of `mongeAmpereDet u = g` on any compact subset `K ⊆ Ω`. -/
theorem exists_lpNorm_iteratedFDeriv_four_compact_bound_sb {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {θ : ℝ≥0} (hθ : 0 < θ)
    {M2 K2 M3 c_g C_g lam_H Lam_H K_g2s : ℝ}
    (hM2 : 1 ≤ M2) (hK2 : 0 ≤ K2) (hM3 : 0 ≤ M3)
    (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hlamH : 0 < lam_H) (hlamLam : lam_H ≤ Lam_H)
    (hKg2s : 0 ≤ K_g2s)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ M_K ≥ 0, ∀ {u g : EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
      (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
      (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
        K2 * dist x y ^ (θ : ℝ)) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3) →
      eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
      lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict K) ≤ M_K := by
  obtain ⟨R₀, hR₀, hball⟩ := exists_ball_lpNorm_iteratedFDeriv_four_le_sb hn hΩ hs hs_top
    hθ hM2 hK2 hM3 hc_g hcC hlamH hlamLam hKg2s
  have hrad : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0,
      x ∈ Ω → r ≤ R₀ ∧ closedBall x r ⊆ Ω := fun x ↦ by
    rcases Classical.em (x ∈ Ω) with hx | hx
    · obtain ⟨δ, hδ, hd_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
      refine ⟨min (δ / 2) R₀, lt_min (half_pos hδ) hR₀, fun _ ↦
        ⟨min_le_right _ _, (closedBall_subset_ball
          (by linarith [min_le_left (δ / 2) R₀, hδ])).trans hd_sub⟩⟩
    · exact ⟨1, one_pos, fun hx' ↦ absurd hx' hx⟩
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (hrad x).choose
  have hr_pos : ∀ x, 0 < r x := fun x ↦ (hrad x).choose_spec.1
  have hr_spec : ∀ x ∈ Ω, r x ≤ R₀ ∧ closedBall x (r x) ⊆ Ω := fun x hx ↦
    (hrad x).choose_spec.2 hx
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (half_pos (hr_pos x))))
  have hm_ex : ∀ x : EuclideanSpace ℝ (Fin n), ∃ m ≥ 0, ∀ hx : x ∈ Ω,
      ∀ {u g : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
        (∀ z ∈ Ω, c_g ≤ g z ∧ g z ≤ C_g) →
        (∀ z ∈ Ω, mongeAmpereDet u z = g z) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ z ∈ Ω, ‖iteratedFDeriv ℝ 2 u z‖ ≤ M2) →
        (∀ z ∈ Ω, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u z - iteratedFDeriv ℝ 2 u y‖ ≤
          K2 * dist z y ^ (θ : ℝ)) →
        (∀ z ∈ Ω, ‖iteratedFDeriv ℝ 3 u z‖ ≤ M3) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
        lpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (ball x (r x / 2))) ≤ m := fun x ↦ by
    rcases Classical.em (x ∈ Ω) with hx | hx
    · obtain ⟨m, hm0, hm⟩ := hball (hr_pos x) (hr_spec x hx).1 (hr_spec x hx).2
      exact ⟨m, hm0, fun _ ↦ hm⟩
    · exact ⟨0, le_rfl, fun hx' ↦ absurd hx' hx⟩
  let M_i : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (hm_ex x).choose
  have hM_i_nn : ∀ x, 0 ≤ M_i x := fun x ↦ (hm_ex x).choose_spec.1
  let ts : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
  have hts_sub : ∀ x ∈ ts, x ∈ K := fun x hx ↦ ht_sub (ht_fin.mem_toFinset.1 hx)
  have hts_cov : K ⊆ ⋃ x ∈ ts, ball x (r x / 2) := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht_cov hz)
    exact mem_iUnion₂.2 ⟨x, ht_fin.mem_toFinset.2 hx, hzx⟩
  refine ⟨∑ x ∈ ts, M_i x, Finset.sum_nonneg fun x _ ↦ hM_i_nn x,
    fun {u g} hu hg hg_bnd hdet hu_ell hu2 hhol2 hu3 hg2s ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 u) (volume.restrict K) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by simp)).mono hK_sub).aestronglyMeasurable
      hK.measurableSet
  have hmeas_B : ∀ x ∈ ts,
      AEStronglyMeasurable (iteratedFDeriv ℝ 4 u) (volume.restrict (ball x (r x / 2))) :=
    fun x hx ↦
      ((ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by simp)).mono
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall
          (by linarith [hr_pos x])).trans
            (hr_spec x (hK_sub (hts_sub x hx))).2))).aestronglyMeasurable measurableSet_ball
  have hfin : ∀ x ∈ ts,
      eLpNorm (iteratedFDeriv ℝ 4 u) s (volume.restrict (ball x (r x / 2))) ≠ ⊤ :=
    fun x hx ↦ by
      have hxΩ : x ∈ Ω := hK_sub (hts_sub x hx)
      have hsub_cl : ball x (r x / 2) ⊆ closedBall x (r x) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr_pos x]))
      exact (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        ((ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by simp)).mono (hr_spec x hxΩ).2)
        (isCompact_closedBall x (r x)) measurableSet_ball hsub_cl s).eLpNorm_ne_top
  refine (lpNorm_le_sum_of_subset_biUnion hK.measurableSet (fun _ _ ↦ measurableSet_ball)
    hts_cov hmeas hmeas_B hfin).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  exact (hm_ex x).choose_spec.2 (hK_sub (hts_sub x hx)) hu hg hg_bnd hdet hu_ell hu2 hhol2 hu3
    hg2s

end UniformBound

end TauCeti.PDE

end
