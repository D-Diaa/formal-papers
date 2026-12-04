/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.NekhoroshevGeometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Low-dimensional Nekhoroshev stability and global ODE reductions

This module provides the dynamical reductions and low-dimensional base cases for
`Dynamics.nekhoroshev_exponential_stability`:

1. `Dynamics.nekhoroshev_of_empty` and `Dynamics.empty_of_isEmpty_of_isSteepOn`: vacuous cases
   $K = \emptyset$ and $|\iota| = 0$.
2. `Dynamics.nekhoroshev_of_forward_confinement`: deduces both two-sided confinement on $[-T, T]$
   and orbit existence on $[-T_*, T_*]$ from forward-time confinement on $[0, T]$, using time
   reversal $(-h, -f)$ and a radial-retraction global ODE extension (`ODE.globalSolution`).
3. `Dynamics.nekhoroshev_dim_one`: permanent $O(|\varepsilon|)$ action confinement in dimension
   $|\iota| = 1$ via conservation of energy and monotonicity of $h$.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Real

namespace Dynamics

section Reductions

/-- Trivial Nekhoroshev stability when $K = \emptyset$. -/
theorem nekhoroshev_of_empty {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ (∅ : Set (EuclideanSpace ℝ ι)),
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ (∅ : Set (EuclideanSpace ℝ ι)) →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) :=
  ⟨1, 1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ _ _ ↦ ⟨fun _ _ hI ↦ hI.elim, fun _ _ _ _ hI _ _ _ ↦ hI.elim⟩⟩

/-- When `IsEmpty ι`, any steep compact set $K$ is empty (since $\nabla h = 0$ contradicts
$g_0 \le \|\nabla h\|$). -/
theorem empty_of_isEmpty_of_isSteepOn {ι : Type*} [Fintype ι] [IsEmpty ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hKU : K ⊆ U)
    {h : EuclideanSpace ℝ ι → ℝ} {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α) :
    K = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro I hI
  have hge := (hsteep.2.2.2.2.1 I (hKU hI)).1
  have hzero : gradient h I = 0 := Subsingleton.elim _ _
  rw [hzero, norm_zero] at hge
  linarith [hsteep.1]

/-- For a compact set $K$ inside an open set $U$ of a metric space, there is $r > 0$ such that
$\mathrm{cthickening}\,r\,K \subseteq U$. -/
theorem exists_pos_cthickening_subset {E : Type*} [PseudoMetricSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.cthickening r K ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r / 2, half_pos hr_pos,
    (Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) K).trans hr_sub⟩

/-- A closed thickening of a compact set in a proper metric space is compact. -/
private lemma isCompact_cthickening_of_isCompact {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {K : Set E} (hK : IsCompact K) (r : ℝ) : IsCompact (Metric.cthickening r K) :=
  Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
    (hK.isBounded.cthickening)

private lemma gradient_neg_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (h : V → ℝ) (x : V) :
    gradient (-h) x = -gradient h x := by
  simp only [gradient, fderiv_neg, map_neg]

private lemma hamiltonianVectorField_perturbed_periodic {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (ε : ℝ)
    {θ I : EuclideanSpace ℝ ι} (hI : I ∈ D) (k : ι → ℤ) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (perturbedHamiltonian h f ε) (θ + twoPiLatticeVec k, I) =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (perturbedHamiltonian h f ε) (θ, I) := by
  let T : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun p ↦ (p.1 + twoPiLatticeVec k, p.2)
  have hT_eq : (perturbedHamiltonian h f ε ∘ T) =ᶠ[𝓝 (θ, I)]
      perturbedHamiltonian h f ε := by
    filter_upwards [(isOpen_univ.prod hD).mem_nhds ⟨Set.mem_univ θ, hI⟩] with p hp
    change h p.2 + ε * f (p.1 + twoPiLatticeVec k, p.2) = h p.2 + ε * f p
    rw [hf_per p.1 p.2 hp.2 k]
  have hT_fderiv : HasFDerivAt T (ContinuousLinearMap.id ℝ _) (θ, I) := by
    have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        p.1 + twoPiLatticeVec k) (ContinuousLinearMap.fst ℝ _ _) (θ, I) :=
      hasFDerivAt_fst.add_const (twoPiLatticeVec k)
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2)
        (ContinuousLinearMap.snd ℝ _ _) (θ, I) := hasFDerivAt_snd
    simpa only [ContinuousLinearMap.fst_prod_snd] using h1.prodMk h2
  have hfderiv_eq :
      fderiv ℝ (perturbedHamiltonian h f ε) (θ + twoPiLatticeVec k, I) =
        fderiv ℝ (perturbedHamiltonian h f ε) (θ, I) := by
    by_cases hd : DifferentiableAt ℝ (perturbedHamiltonian h f ε) (θ, I)
    · have hcomp : HasFDerivAt (perturbedHamiltonian h f ε ∘ T)
          (fderiv ℝ (perturbedHamiltonian h f ε) (θ, I)) (θ, I) :=
        hd.hasFDerivAt.congr_of_eventuallyEq hT_eq
      let T_inv : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
          EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun q ↦ (q.1 + twoPiLatticeVec (-k), q.2)
      have hT_inv : (perturbedHamiltonian h f ε ∘ T_inv) =ᶠ[𝓝 (θ + twoPiLatticeVec k, I)]
          perturbedHamiltonian h f ε := by
        filter_upwards [(isOpen_univ.prod hD).mem_nhds ⟨Set.mem_univ _, hI⟩] with q hq
        change h q.2 + ε * f (q.1 + twoPiLatticeVec (-k), q.2) = h q.2 + ε * f q
        rw [hf_per q.1 q.2 hq.2 (-k)]
      have hhd : DifferentiableAt ℝ (perturbedHamiltonian h f ε)
          (θ + twoPiLatticeVec k, I) := by
        have hback : T_inv (θ + twoPiLatticeVec k, I) = (θ, I) := by
          ext i
          · simp [T_inv]
          · rfl
        have hT_inv_diff : DifferentiableAt ℝ T_inv (θ + twoPiLatticeVec k, I) :=
          (differentiableAt_fst.add_const _).prodMk differentiableAt_snd
        have hd' : DifferentiableAt ℝ (perturbedHamiltonian h f ε)
            (T_inv (θ + twoPiLatticeVec k, I)) := by rwa [hback]
        exact (hd'.comp _ hT_inv_diff).congr_of_eventuallyEq hT_inv.symm
      have hchain : HasFDerivAt (perturbedHamiltonian h f ε ∘ T)
          ((fderiv ℝ (perturbedHamiltonian h f ε) (T (θ, I))).comp
            (ContinuousLinearMap.id ℝ _)) (θ, I) :=
        hhd.hasFDerivAt.comp (θ, I) hT_fderiv
      simpa [T] using (hchain.unique hcomp)
    · have hnot : ¬ DifferentiableAt ℝ (perturbedHamiltonian h f ε)
          (θ + twoPiLatticeVec k, I) := by
        intro hhd
        have hcomp : DifferentiableAt ℝ (perturbedHamiltonian h f ε ∘ T) (θ, I) :=
          hhd.comp (θ, I) hT_fderiv.differentiableAt
        exact hd (hcomp.congr_of_eventuallyEq hT_eq.symm)
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hd]
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_def, hfderiv_eq]

private lemma exists_twoPiLatticeVec_mem_cube {ι : Type*} (θ : EuclideanSpace ℝ ι) :
    ∃ k : ι → ℤ, ∀ i : ι, (θ + twoPiLatticeVec k).ofLp i ∈ Set.Icc 0 (2 * π) := by
  let k : ι → ℤ := fun i ↦ -⌊θ.ofLp i / (2 * π)⌋
  refine ⟨k, fun i ↦ ?_⟩
  have h2pi : 0 < 2 * π := by positivity
  simp only [PiLp.add_apply, twoPiLatticeVec_ofLp, k, Int.cast_neg]
  have hlo : (⌊θ.ofLp i / (2 * π)⌋ : ℝ) ≤ θ.ofLp i / (2 * π) := Int.floor_le _
  have hhi : θ.ofLp i / (2 * π) < (⌊θ.ofLp i / (2 * π)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have h1 := (le_div_iff₀ h2pi).mp hlo
    linarith
  · have h2 := (div_lt_iff₀ h2pi).mp hhi
    linarith

private lemma exists_lipschitzOnWith_perturbedVectorField {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    (ε : ℝ) {I₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall I₀ r ⊆ D) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
        (perturbedHamiltonian h f ε))
      (Set.univ ×ˢ Metric.closedBall I₀ r) := by
  let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
    (perturbedHamiltonian h f ε)
  have hH_an : AnalyticOnNhd ℝ (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) := by
    intro p hp
    have hh_comp : AnalyticAt ℝ (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ h q.2) p :=
      (hh p.2 hp.2).comp analyticAt_snd
    have hf_mul : AnalyticAt ℝ (fun q ↦ ε * f q) p :=
      analyticAt_const.mul (hf_an p hp)
    exact hh_comp.add hf_mul
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hH_c2 : ContDiffOn ℝ 2 (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) :=
    hH_an.contDiffOn_of_completeSpace.of_le le_top
  have hX_c1 : ContDiffOn ℝ 1 X (Set.univ ×ˢ D) := by
    have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (perturbedHamiltonian h f ε)) (Set.univ ×ˢ D) :=
      hH_c2.fderiv_of_isOpen hopen (by norm_num)
    let J := (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ ι)).toBilinForm.toContinuousBilinearMap.inverse
    have hinv : ContDiff ℝ 1 J := ContinuousLinearMap.contDiff _
    have hX_eq : X = J ∘ fderiv ℝ (perturbedHamiltonian h f ε) :=
      funext (TauCeti.stdSymplecticForm.hamiltonianVectorField_def (perturbedHamiltonian h f ε))
    rw [hX_eq]
    exact hinv.comp_contDiffOn hfderiv_c1
  have hX_diff : ∀ p ∈ Set.univ ×ˢ D, DifferentiableAt ℝ X p := fun p hp ↦
    (hX_c1 p hp).differentiableWithinAt one_ne_zero |>.differentiableAt (hopen.mem_nhds hp)
  have hfderiv_cont : ContinuousOn (fderiv ℝ X) (Set.univ ×ˢ D) :=
    (hX_c1.fderiv_of_isOpen (m := 0) hopen (by norm_num)).continuousOn
  let cube : Set (EuclideanSpace ℝ ι) :=
    (WithLp.equiv 2 (ι → ℝ)) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc 0 (2 * π))
  have hcube_compact : IsCompact cube :=
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hbox_compact : IsCompact (cube ×ˢ Metric.closedBall I₀ r) :=
    hcube_compact.prod (isCompact_closedBall I₀ r)
  have hbox_sub : cube ×ˢ Metric.closedBall I₀ r ⊆ Set.univ ×ˢ D :=
    Set.prod_mono (Set.subset_univ _) hball
  obtain ⟨M, hM⟩ := hbox_compact.exists_bound_of_continuousOn
    (hfderiv_cont.mono hbox_sub)
  let L : ℝ≥0 := Real.toNNReal (max M 0)
  refine ⟨L, ?_⟩
  have hconv : Convex ℝ ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ Metric.closedBall I₀ r) :=
    convex_univ.prod (convex_closedBall I₀ r)
  refine hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le
    (fun p hp ↦ (hX_diff p (Set.prod_mono (Set.subset_univ _) hball hp)).differentiableWithinAt) ?_
  intro p hp
  have hpD : p ∈ Set.univ ×ˢ D := Set.prod_mono (Set.subset_univ _) hball hp
  have hfw : fderivWithin ℝ X (Set.univ ×ˢ Metric.closedBall I₀ r) p = fderiv ℝ X p := by
    have huniq : UniqueDiffWithinAt ℝ (Set.univ ×ˢ Metric.closedBall I₀ r) p :=
      uniqueDiffOn_convex hconv (by
        rw [interior_prod_eq, interior_univ]
        exact ⟨(p.1, I₀), Set.mem_univ _, by
          rw [interior_closedBall I₀ hr.ne']
          exact Metric.mem_ball_self hr⟩) p hp
    exact (hX_diff p hpD).hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq
  rw [hfw]
  obtain ⟨k, hk⟩ := exists_twoPiLatticeVec_mem_cube p.1
  let q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (p.1 + twoPiLatticeVec k, p.2)
  have hq_box : q ∈ cube ×ˢ Metric.closedBall I₀ r := ⟨fun i _ ↦ hk i, hp.2⟩
  have hqD : q ∈ Set.univ ×ˢ D := hbox_sub hq_box
  have hshift_eq : fderiv ℝ X p = fderiv ℝ X q := by
    let v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (twoPiLatticeVec k, 0)
    have hqp : p + v = q := Prod.ext rfl (add_zero p.2)
    have hev : (fun z ↦ X (z + v)) =ᶠ[𝓝 p] X := by
      filter_upwards [hopen.mem_nhds hpD] with z hz
      have hzv : z + v = (z.1 + twoPiLatticeVec k, z.2) := Prod.ext rfl (add_zero z.2)
      rw [hzv]
      exact hamiltonianVectorField_perturbed_periodic hD hf_per ε hz.2 k
    rw [← hqp, ← fderiv_comp_add_right v]
    exact hev.symm.fderiv_eq
  rw [hshift_eq, ← NNReal.coe_le_coe, coe_nnNorm]
  calc
    ‖fderiv ℝ X q‖ ≤ M := hM q hq_box
    _ ≤ max M 0 := le_max_left _ _
    _ = (L : ℝ) := (Real.coe_toNNReal _ (le_max_right _ _)).symm

private lemma exists_global_solution_of_ball {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    (ε : ℝ) (θ₀ I₀ : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall I₀ r ⊆ D) :
    ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      γ 0 = (θ₀, I₀) ∧
      Continuous γ ∧
      ∀ t : ℝ, (γ t).2 ∈ Metric.closedBall I₀ r →
        HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
            (perturbedHamiltonian h f ε) (γ t)) t := by
  let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
    (perturbedHamiltonian h f ε)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_perturbedVectorField hD hh hf_per hf_an ε hr hball
  let retr : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun p ↦ (p.1, TauCeti.centeredRadialRetraction I₀ r p.2)
  have hretr_lip : LipschitzWith 2 retr := by
    intro p q
    have h1 : edist p.1 q.1 ≤ 2 * edist p q := by
      calc
        edist p.1 q.1 = 1 * edist p.1 q.1 := (one_mul _).symm
        _ ≤ (2 : ℝ≥0) * edist p q := by
          gcongr
          · norm_num
          · exact le_max_left _ _
    have h2 : edist (TauCeti.centeredRadialRetraction I₀ r p.2)
        (TauCeti.centeredRadialRetraction I₀ r q.2) ≤ 2 * edist p q := by
      calc
        edist (TauCeti.centeredRadialRetraction I₀ r p.2)
            (TauCeti.centeredRadialRetraction I₀ r q.2)
            ≤ (2 : ℝ≥0) * edist p.2 q.2 :=
          TauCeti.lipschitzWith_centeredRadialRetraction (x₀ := I₀) hr.le p.2 q.2
        _ ≤ (2 : ℝ≥0) * edist p q := by
          gcongr
          exact le_max_right _ _
    exact max_le h1 h2
  have hretr_maps : ∀ p, retr p ∈ Set.univ ×ˢ Metric.closedBall I₀ r := fun p ↦ by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, TauCeti.dist_centeredRadialRetraction hr.le]
    exact min_le_right _ _
  let Xtilde : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := X ∘ retr
  have hXtilde_lip : LipschitzWith (L * 2) Xtilde := by
    intro p q
    calc
      edist (X (retr p)) (X (retr q)) ≤ (L : ENNReal) * edist (retr p) (retr q) :=
        hL (hretr_maps p) (hretr_maps q)
      _ ≤ (L : ENNReal) * ((2 : ℝ≥0) * edist p q) := by
        gcongr
        exact hretr_lip p q
      _ = ((L * 2 : ℝ≥0) : ENNReal) * edist p q := by
        rw [ENNReal.coe_mul, mul_assoc]
  let γ := ODE.globalSolution Xtilde hXtilde_lip (θ₀, I₀)
  refine ⟨γ, ODE.globalSolution_zero _ _ _, ODE.continuous_globalSolution_apply _ _ _, ?_⟩
  intro t ht
  have hd := ODE.hasDerivAt_globalSolution Xtilde hXtilde_lip (θ₀, I₀) t
  have hret_eq : retr (γ t) = γ t := by
    refine Prod.ext rfl ?_
    exact TauCeti.centeredRadialRetraction_of_mem_closedBall ht
  change HasDerivAt γ (X (γ t)) t
  rw [← hret_eq]
  exact hd

/-- `Dynamics.IsSteepOn` is preserved under negating $h$. -/
theorem IsSteepOn.neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {h : V → ℝ} {D U : Set V} {g₀ C δ α : ℝ}
    (hs : IsSteepOn h D U g₀ C δ α) :
    IsSteepOn (-h) D U g₀ C δ α := by
  rcases hs with ⟨hg₀, hC, hδ, hα, hball, hsteep⟩
  refine ⟨hg₀, hC, hδ, hα, fun I hI ↦ ?_, fun I hI Λ hbot htop horth η hη ↦ ?_⟩
  · refine ⟨?_, (hball I hI).2.1, fun y hy ↦ ((hball I hI).2.2 y hy).neg⟩
    rw [gradient_neg_apply, norm_neg]
    exact (hball I hI).1
  · have horth' : ∀ v ∈ Λ, ⟪gradient h I, v⟫_ℝ = 0 := fun v hv ↦ by
      have h0 := horth v hv
      rw [gradient_neg_apply, inner_neg_left, neg_eq_zero] at h0
      exact h0
    obtain ⟨ξ, hξ, hbd⟩ := hsteep I hI Λ hbot htop horth' η hη
    refine ⟨ξ, hξ, fun w hw hwn ↦ ?_⟩
    rw [gradient_neg_apply, map_neg, norm_neg]
    exact hbd w hw hwn

/-- `Dynamics.IsAnglePeriodicOn` is preserved under negating $f$. -/
lemma isAnglePeriodicOn_neg {ι : Type*} {D : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : IsAnglePeriodicOn f D) :
    IsAnglePeriodicOn (-f) D := fun θ I hI k ↦ by
  simp [hf θ I hI k]

/-- Symmetry and global ODE reduction: if forward-time confinement on $[0, T]$ inside $D$ holds
for every steep real-analytic pair $(h, f)$, then both two-sided confinement on $[-T, T]$ and
existence of integral curves on $[-T_*, T_*]$ hold. -/
theorem nekhoroshev_of_forward_confinement {ι : Type*} [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    (hforward : ∀ (h' : EuclideanSpace ℝ ι → ℝ), AnalyticOnNhd ℝ h' D →
      IsSteepOn h' D U g₀ C δ α →
      ∀ (f' : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ),
      IsAnglePeriodicOn f' D → AnalyticOnNhd ℝ f' (Set.univ ×ˢ D) →
      ∃ a b c T₀ R₀ ε₀ : ℝ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
          ∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
            ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
              (γ 0).2 ∈ K →
              (∀ t ∈ Set.Icc 0 T,
                (γ t).2 ∈ D ∧
                HasDerivAt γ
                  ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                    (perturbedHamiltonian h' f' ε) (γ t)) t) →
              ∀ t ∈ Set.Icc 0 T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) := by
  obtain ⟨r_U, hr_U, hthick_U⟩ := exists_pos_cthickening_subset hK hU hKU
  obtain ⟨a₁, b₁, c₁, T₁, R₁, ε₁, ha₁, hb₁, hc₁, hT₁, hR₁, hε₁, hf₁⟩ :=
    hforward h hh hsteep f hf_per hf_an
  obtain ⟨a₂, b₂, c₂, T₂, R₂, ε₂, ha₂, hb₂, hc₂, hT₂, hR₂, hε₂, hf₂⟩ :=
    hforward (-h) hh.neg hsteep.neg (-f) (isAnglePeriodicOn_neg hf_per) hf_an.neg
  let a : ℝ := min a₁ a₂
  let b : ℝ := min b₁ b₂
  let c : ℝ := min c₁ c₂
  let T₀ : ℝ := min T₁ T₂
  let R₀ : ℝ := max R₁ R₂
  have ha : 0 < a := lt_min ha₁ ha₂
  have hb : 0 < b := lt_min hb₁ hb₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hT₀ : 0 < T₀ := lt_min hT₁ hT₂
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hR₁ (le_max_left _ _)
  let ε_ball : ℝ := (r_U / (2 * R₀)) ^ (1 / b)
  have hε_ball : 0 < ε_ball := Real.rpow_pos_of_pos (by positivity) _
  let ε₀ : ℝ := min (min ε₁ ε₂) (min 1 ε_ball)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min zero_lt_one hε_ball)
  refine ⟨a, b, c, T₀, R₀, ε₀, ha, hb, hc, hT₀, hR₀, hε₀, ?_⟩
  intro ε hε_pos hε_lt
  have hε_lt_1 : |ε| < 1 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_ε₁ : |ε| < ε₁ := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_ε₂ : |ε| < ε₂ := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_ball : |ε| < ε_ball := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hRε_lt : R₀ * |ε| ^ b < r_U / 2 := by
    have hpow : |ε| ^ b < ε_ball ^ b := Real.rpow_lt_rpow hε_pos.le hε_lt_ball hb
    have heq : ε_ball ^ b = r_U / (2 * R₀) := by
      dsimp only [ε_ball]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb.ne', Real.rpow_one]
    rw [heq] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow hR₀
    have hcancel : R₀ * (r_U / (2 * R₀)) = r_U / 2 := by field_simp
    linarith
  have hT_le_1 : T₀ * Real.exp (c * |ε| ^ (-a)) ≤ T₁ * Real.exp (c₁ * |ε| ^ (-a₁)) := by
    have hexp : |ε| ^ (-a) ≤ |ε| ^ (-a₁) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_1.le (neg_le_neg (min_le_left _ _))
    exact mul_le_mul (min_le_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul (min_le_left _ _) hexp
        (Real.rpow_pos_of_pos hε_pos _).le hc₁.le))
      (Real.exp_pos _).le hT₁.le
  have hT_le_2 : T₀ * Real.exp (c * |ε| ^ (-a)) ≤ T₂ * Real.exp (c₂ * |ε| ^ (-a₂)) := by
    have hexp : |ε| ^ (-a) ≤ |ε| ^ (-a₂) :=
      Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_1.le (neg_le_neg (min_le_right _ _))
    exact mul_le_mul (min_le_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul (min_le_right _ _) hexp
        (Real.rpow_pos_of_pos hε_pos _).le hc₂.le))
      (Real.exp_pos _).le hT₂.le
  have hR_le_1 : R₁ * |ε| ^ b₁ ≤ R₀ * |ε| ^ b :=
    mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_1.le (min_le_left _ _))
      (Real.rpow_pos_of_pos hε_pos _).le hR₀.le
  have hR_le_2 : R₂ * |ε| ^ b₂ ≤ R₀ * |ε| ^ b :=
    mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt_1.le (min_le_right _ _))
      (Real.rpow_pos_of_pos hε_pos _).le hR₀.le
  have hconf : ∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
      ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (γ 0).2 ∈ K →
        (∀ t ∈ Set.Icc (-T) T,
          (γ t).2 ∈ D ∧
          HasDerivAt γ
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian h f ε) (γ t)) t) →
        ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b := by
    intro T hT hT_le γ hγ0 hγ t ht
    rcases le_total 0 t with ht0 | ht0
    · exact (hf₁ ε hε_pos hε_lt_ε₁ T hT (hT_le.trans hT_le_1) γ hγ0
        (fun s hs ↦ hγ s ⟨by linarith [hs.1], hs.2⟩) t ⟨ht0, ht.2⟩).trans hR_le_1
    · let γ_rev : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun s ↦ γ (-s)
      have hpert_neg : perturbedHamiltonian (-h) (-f) ε = -(perturbedHamiltonian h f ε) := by
        ext p
        simp only [perturbedHamiltonian_def, Pi.neg_apply]
        ring
      have hγ_rev : ∀ s ∈ Set.Icc 0 T,
          (γ_rev s).2 ∈ D ∧
          HasDerivAt γ_rev
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian (-h) (-f) ε) (γ_rev s)) s := by
        intro s hs
        have hms : -s ∈ Set.Icc (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        refine ⟨(hγ (-s) hms).1, ?_⟩
        rw [hpert_neg, TauCeti.SymplecticForm.hamiltonianVectorField_neg]
        have h1 := (hasFDerivAt_fst.comp_hasDerivAt (-s) (hγ (-s) hms).2).scomp s
          (hasDerivAt_neg s)
        have h2 := (hasFDerivAt_snd.comp_hasDerivAt (-s) (hγ (-s) hms).2).scomp s
          (hasDerivAt_neg s)
        have hprod := HasDerivAt.prodMk h1 h2
        rw [neg_one_smul, neg_one_smul] at hprod
        have hneg_eq :
            (-(TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ (-s))).1 =
            -((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ (-s))).1 := rfl
        have hpair :
            (-((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ (-s))).1,
              -((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ (-s))).2) =
            -((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ (-s))) :=
          Prod.ext hneg_eq.symm rfl
        simpa [γ_rev, hpair] using hprod
      have hres := hf₂ ε hε_pos hε_lt_ε₂ T hT (hT_le.trans hT_le_2) γ_rev
        (by simpa [γ_rev] using hγ0) hγ_rev (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa [γ_rev] using hres.trans hR_le_2
  refine ⟨?_, hconf⟩
  intro θ₀ I₀ hI₀
  have hball_D : Metric.closedBall I₀ r_U ⊆ D :=
    (Metric.closedBall_subset_cthickening hI₀ r_U).trans (hthick_U.trans hUD)
  obtain ⟨γ, hγ0, hγ_cont, hγ_deriv⟩ :=
    exists_global_solution_of_ball hD hh hf_per hf_an ε θ₀ I₀ hr_U hball_D
  let T_star : ℝ := T₀ * Real.exp (c * |ε| ^ (-a))
  have hT_star_pos : 0 < T_star := mul_pos hT₀ (Real.exp_pos _)
  have hstay : ∀ t ∈ Set.Icc (-T_star) T_star, ‖(γ t).2 - I₀‖ < r_U := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad, hbad_ge⟩ := hnot
    let φ : ℝ → ℝ := fun s ↦ max ‖(γ s).2 - I₀‖ ‖(γ (-s)).2 - I₀‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T_star) :=
      ((((continuous_snd.comp hγ_cont).sub continuous_const).norm).max
        (((continuous_snd.comp (hγ_cont.comp continuous_neg)).sub
          continuous_const).norm)).continuousOn
    have hφ_reach : ∃ s ∈ Set.Icc 0 T_star, r_U ≤ φ s := by
      rcases le_total 0 t_bad with h0 | h0
      · exact ⟨t_bad, ⟨h0, ht_bad.2⟩, hbad_ge.trans (le_max_left _ _)⟩
      · exact ⟨-t_bad, ⟨by linarith, by linarith [ht_bad.1]⟩,
          (by simpa using hbad_ge : r_U ≤ ‖(γ (-(-t_bad))).2 - I₀‖).trans (le_max_right _ _)⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq, hle_rU⟩ := exists_first_ge_time hφ_cont
      (by simpa [φ, hγ0, sub_self, norm_zero] using hr_U) hφ_reach
    have hode_t₁ : ∀ s ∈ Set.Icc (-t₁) t₁,
        (γ s).2 ∈ D ∧
        HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
            (perturbedHamiltonian h f ε) (γ s)) s := by
      intro s hs
      have hmem : (γ s).2 ∈ Metric.closedBall I₀ r_U := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        rcases le_total 0 s with h0 | h0
        · exact (le_max_left _ _).trans (hle_rU s ⟨h0, hs.2⟩)
        · have hms : -s ∈ Set.Icc 0 t₁ := ⟨by linarith, by linarith [hs.1]⟩
          have h1 := (le_max_right ‖(γ (-s)).2 - I₀‖ ‖(γ (-(-s))).2 - I₀‖).trans (hle_rU (-s) hms)
          simpa using h1
      exact ⟨hball_D hmem, hγ_deriv s hmem⟩
    have hbd := hconf t₁ ht₁_mem.1 ht₁_mem.2 γ (by simpa [hγ0] using hI₀) hode_t₁
    have h1 := hbd t₁ ⟨by linarith [ht₁_mem.1], le_rfl⟩
    have h2 := hbd (-t₁) ⟨le_rfl, by linarith [ht₁_mem.1]⟩
    rw [hγ0] at h1 h2
    have hmax : φ t₁ ≤ R₀ * |ε| ^ b := max_le h1 h2
    linarith
  have hode_all : ∀ t ∈ Set.Icc (-T_star) T_star,
      (γ t).2 ∈ D ∧
      HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
          (perturbedHamiltonian h f ε) (γ t)) t := by
    intro t ht
    have hmem : (γ t).2 ∈ Metric.closedBall I₀ r_U := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hstay t ht).le
    exact ⟨hball_D hmem, hγ_deriv t hmem⟩
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hode_all t ht).1, (hode_all t ht).2, ?_⟩⟩
  have hres := hconf T_star hT_star_pos.le le_rfl γ (by simpa [hγ0] using hI₀) hode_all t ht
  simpa [hγ0] using hres

/-- Dimension-$1$ Nekhoroshev stability via energy conservation and monotonicity of $h$. -/
theorem nekhoroshev_dim_one {ι : Type*} [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    (hcard : Fintype.card ι = 1)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) := by
  refine nekhoroshev_of_forward_confinement hD hU hK hKU hUD hh hsteep hf_per hf_an ?_
  intro h' hh' hsteep' f' hf'_per hf'_an
  obtain ⟨r_U, hr_U, hthick_U⟩ := exists_pos_cthickening_subset hK hU hKU
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have huniq : ∀ i : ι, i = i₀ := fun i ↦ (Fintype.card_le_one_iff.mp hcard.le) i i₀
  have hnorm_eq : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = |x.ofLp i₀| := by
    intro x
    have hsq : ‖x‖ ^ 2 = |x.ofLp i₀| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; exact (hb (huniq b)).elim
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    nlinarith [norm_nonneg x, abs_nonneg (x.ofLp i₀)]
  let cube : Set (EuclideanSpace ℝ ι) :=
    (WithLp.equiv 2 (ι → ℝ)) ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc 0 (2 * π))
  have hcube_compact : IsCompact cube :=
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hthick_compact : IsCompact (Metric.cthickening r_U K) :=
    isCompact_cthickening_of_isCompact hK r_U
  have hbox_sub : cube ×ˢ Metric.cthickening r_U K ⊆ Set.univ ×ˢ D :=
    Set.prod_mono (Set.subset_univ _) (hthick_U.trans hUD)
  obtain ⟨E₀, hE₀_bd⟩ := (hcube_compact.prod hthick_compact).exists_bound_of_continuousOn
    (hf'_an.continuousOn.mono hbox_sub)
  let E : ℝ := max E₀ 1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf'_bd : ∀ θ : EuclideanSpace ℝ ι, ∀ I ∈ Metric.cthickening r_U K, |f' (θ, I)| ≤ E := by
    intro θ I hI
    obtain ⟨k, hk⟩ := exists_twoPiLatticeVec_mem_cube θ
    have heq : f' (θ + twoPiLatticeVec k, I) = f' (θ, I) := hf'_per θ I (hUD (hthick_U hI)) k
    rw [← heq]
    have hmem : (θ + twoPiLatticeVec k, I) ∈ cube ×ˢ Metric.cthickening r_U K :=
      ⟨fun i _ ↦ hk i, hI⟩
    calc
      |f' (θ + twoPiLatticeVec k, I)| = ‖f' (θ + twoPiLatticeVec k, I)‖ := (Real.norm_eq_abs _).symm
      _ ≤ E₀ := hE₀_bd _ hmem
      _ ≤ E := le_max_left _ _
  have hg₀ : 0 < g₀ := hsteep'.1
  let R₀ : ℝ := 2 * E / g₀ + 1
  have hR₀ : 0 < R₀ := by positivity
  let ε₀ : ℝ := min 1 (r_U / (2 * R₀))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨1, 1, 1, 1, R₀, ε₀, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, hR₀, hε₀, ?_⟩
  intro ε hε_pos hε_lt T hT _ γ hγ0 hγ t ht
  rw [Real.rpow_one]
  have hmono_h' : ∀ I ∈ Metric.closedBall (γ 0).2 r_U,
      g₀ * ‖I - (γ 0).2‖ ≤ |h' I - h' (γ 0).2| := by
    intro I hI
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (γ 0).2 + s • (I - (γ 0).2) ∈ Metric.closedBall (γ 0).2 r_U := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      have hI' : ‖I - (γ 0).2‖ ≤ r_U := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hI
      nlinarith [hs.2, norm_nonneg (I - (γ 0).2)]
    let g : ℝ → ℝ := fun s ↦ h' ((γ 0).2 + s • (I - (γ 0).2))
    let g' : ℝ → ℝ := fun s ↦ ⟪gradient h' ((γ 0).2 + s • (I - (γ 0).2)), I - (γ 0).2⟫_ℝ
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
      intro s hs
      have hmemD : (γ 0).2 + s • (I - (γ 0).2) ∈ D :=
        hUD (hthick_U (Metric.closedBall_subset_cthickening hγ0 r_U (hseg s hs)))
      have hfd : HasFDerivAt h' (innerSL ℝ (gradient h' ((γ 0).2 + s • (I - (γ 0).2))))
          ((γ 0).2 + s • (I - (γ 0).2)) :=
        (hasGradientAt_iff_hasFDerivAt ..).mp (hh' _ hmemD).differentiableAt.hasGradientAt
      have hline : HasDerivAt (fun s : ℝ ↦ (γ 0).2 + s • (I - (γ 0).2)) (I - (γ 0).2) s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (I - (γ 0).2)).const_add _
      exact hfd.comp_hasDerivAt s hline
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_deriv s ⟨hs.1.le, hs.2.le⟩)
    have hslope_eq : h' I - h' (γ 0).2 = g' c := by
      have : (g 1 - g 0) / (1 - 0) = h' I - h' (γ 0).2 := by simp [g]
      linarith
    rw [hslope_eq]
    have hc_mem : (γ 0).2 + c • (I - (γ 0).2) ∈ U :=
      hthick_U (Metric.closedBall_subset_cthickening hγ0 r_U (hseg c ⟨hc.1.le, hc.2.le⟩))
    have hgrad_ge : g₀ ≤ ‖gradient h' ((γ 0).2 + c • (I - (γ 0).2))‖ :=
      (hsteep'.2.2.2.2.1 _ hc_mem).1
    have hinner_eq : |g' c| = ‖gradient h' ((γ 0).2 + c • (I - (γ 0).2))‖ * ‖I - (γ 0).2‖ := by
      dsimp only [g']
      rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
      · simp only [RCLike.inner_apply, conj_trivial, abs_mul, hnorm_eq, mul_comm]
      · intro b _ hb; exact (hb (huniq b)).elim
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    rw [hinner_eq]
    exact mul_le_mul_of_nonneg_right hgrad_ge (norm_nonneg _)
  have hRε_lt : R₀ * |ε| < r_U := by
    have h1 : |ε| < r_U / (2 * R₀) := hε_lt.trans_le (min_le_right _ _)
    have h2 : R₀ * |ε| < r_U / 2 := by
      have hmul := mul_lt_mul_of_pos_left h1 hR₀
      have hcancel : R₀ * (r_U / (2 * R₀)) = r_U / 2 := by field_simp
      linarith
    linarith
  have henergy_at : ∀ s ∈ Set.Icc 0 T,
      perturbedHamiltonian h' f' ε (γ s) = perturbedHamiltonian h' f' ε (γ 0) := by
    intro s hs
    exact (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      |>.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      isPreconnected_Icc
      (fun u hu ↦ (hγ u hu).2.hasDerivWithinAt)
      (fun u hu ↦ by
        have huD := (hγ u hu).1
        exact ((hh' _ huD).comp analyticAt_snd).differentiableAt.add
          ((hf'_an _ ⟨Set.mem_univ _, huD⟩).differentiableAt.const_mul ε))
      ⟨le_rfl, hT⟩ hs
  have hbound_of_ball : ∀ s ∈ Set.Icc 0 T, (γ s).2 ∈ Metric.closedBall (γ 0).2 r_U →
      ‖(γ s).2 - (γ 0).2‖ ≤ R₀ * |ε| := by
    intro s hs hs_ball
    have henergy := henergy_at s hs
    have hdiff_h : |h' (γ s).2 - h' (γ 0).2| ≤ 2 * E * |ε| := by
      have heq : h' (γ s).2 - h' (γ 0).2 = ε * (f' (γ 0) - f' (γ s)) := by
        simp only [perturbedHamiltonian_def] at henergy
        linarith
      rw [heq, abs_mul]
      have h0_th : (γ 0).2 ∈ Metric.cthickening r_U K := Metric.self_subset_cthickening (E := K) hγ0
      have hs_th : (γ s).2 ∈ Metric.cthickening r_U K :=
        Metric.closedBall_subset_cthickening hγ0 r_U hs_ball
      have hf_diff : |f' (γ 0) - f' (γ s)| ≤ 2 * E := by
        calc
          |f' (γ 0) - f' (γ s)| ≤ |f' (γ 0)| + |f' (γ s)| := abs_sub _ _
          _ ≤ E + E := add_le_add (hf'_bd _ _ h0_th) (hf'_bd _ _ hs_th)
          _ = 2 * E := by ring
      calc
        |ε| * |f' (γ 0) - f' (γ s)| ≤ |ε| * (2 * E) :=
          mul_le_mul_of_nonneg_left hf_diff (abs_nonneg _)
        _ = 2 * E * |ε| := mul_comm _ _
    have hlow := hmono_h' (γ s).2 hs_ball
    have hdiv : ‖(γ s).2 - (γ 0).2‖ ≤ (2 * E / g₀) * |ε| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hg₀]
      linarith
    dsimp only [R₀]
    nlinarith [hε_pos]
  have hstay : ∀ s ∈ Set.Icc 0 T, ‖(γ s).2 - (γ 0).2‖ < r_U := by
    by_contra hnot
    push Not at hnot
    have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun s hs ↦
      (hγ s hs).2.continuousAt.continuousWithinAt
    have hcont_n : ContinuousOn (fun s ↦ ‖(γ s).2 - (γ 0).2‖) (Set.Icc 0 T) :=
      ((continuous_snd.comp_continuousOn hγ_cont).sub continuousOn_const).norm
    obtain ⟨t₁, ht₁_mem, ht₁_eq, _⟩ := exists_first_ge_time hcont_n
      (by simpa [sub_self, norm_zero] using hr_U) hnot
    have hbd := hbound_of_ball t₁ ht₁_mem (by rw [Metric.mem_closedBall, dist_eq_norm, ht₁_eq])
    linarith
  exact hbound_of_ball t ht (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hstay t ht).le)

end Reductions

end Dynamics
