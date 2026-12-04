/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinMaskSymbol

import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.BundleSmoothness
import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.RadialEquivariance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic

/-!
# Conjugated Spin Laplacian Getzler Rescaling

Expands the synchronous connection 1-form in Clifford generators and proves
`hasSpinGetzlerSymbol_spinConjLaplacianEnd`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset MeasureTheory Module Set
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

open TauCeti PaperLib

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinClifford spinCliffordℝ_apply
  contMDiffAt_spinClifford_apply contMDiffOn_spinClifford_apply spinCliffordMask spinCov
  isMetricCompatible_spinCov spinCov_leibniz_spinClifford spinCov_curvatureTensor)

/-! ### 4. Synchronous connection 1-form symbol and `spinConjLaplacianEnd` rescaling -/

section MinimalNormalHelper

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma hasRadialFrameCover_TM_of_isNormalDomain {k : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {v : TangentSpace I x₀} (hv : v ∈ Metric.ball 0 r) :
    HasRadialFrameCover I E (TangentSpace I) x₀ v := by
  have hdim : Module.finrank ℝ E = 4 * (k + 1) := by
    rw [← TauCeti.finrank_tangentSpace (I := I) x₀, Module.finrank_eq_card_basis b.toBasis,
      Fintype.card_fin]
  let e : Fin (Module.finrank ℝ E) ≃ Fin (4 * (k + 1)) := finCongr hdim
  let W := riemannianExp I M x₀ '' Metric.ball 0 r
  let u : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x :=
    fun a q ↦ normalOrthonormalFrame I M x₀ (Metric.ball 0 r) b (e a) q
  have hloc := h.isLocalFrameOn_normalOrthonormalFrame b
  have hu : IsLocalFrameOn I E ∞ u W := by
    refine ⟨fun hx ↦ (hloc.linearIndependent hx).comp e e.injective, fun {x} hx ↦ ?_,
      fun i ↦ hloc.contMDiffOn (e i)⟩
    change ⊤ ≤ Submodule.span ℝ (Set.range
      ((fun i ↦ normalOrthonormalFrame I M x₀ (Metric.ball 0 r) b i x) ∘ e))
    rw [e.surjective.range_comp]
    exact hloc.generating hx
  exact hasRadialFrameCover_of_subset h.isOpen_image hu
    (fun x hx ↦ (h.orthonormal_normalOrthonormalFrame b hx).comp e e.injective)
    h.subset_expDomain Set.Subset.rfl hv

end MinimalNormalHelper

section SpinLaplacianRescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fpos, Spos⟯ Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮I, M; ℝ⟯
    Cₛ^∞⟮I; Fneg, Sneg⟯ Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private lemma spinCov_leibniz_spinClifford_on (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (W : Set M) (hW : IsOpen W)
    (Y : Π x : M, TangentSpace I x) (σ : Π x : M, SpinSpace P x)
    (hY : CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)))
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (σ x)) W)
    (x : M) (hx : x ∈ W) (X : TangentSpace I x) :
    spinCov P S (fun y ↦ spinClifford P y (Y y) (σ y)) x X =
      spinClifford P x (leviCivitaConnection I M Y x X) (σ x) +
        spinClifford P x (Y x) (spinCov P S σ x X) := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hW.mem_nhds hx)
  let Y' : Π y : M, TangentSpace I y := fun y ↦ ρ y • Y y
  let σ' : Π y : M, SpinSpace P y := fun y ↦ ρ y • σ y
  have hY'_cd : CMDiff ∞ (T% Y') := fun y ↦ by
    by_cases hy : y ∈ W
    · exact ρ.contMDiff.contMDiffAt.smul_section (hY.contMDiffAt (hW.mem_nhds hy))
    · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
      have hz : ∀ᶠ z in 𝓝 y, TotalSpace.mk' E (E := TangentSpace I) z (Y' z) =
          TotalSpace.mk' E (E := TangentSpace I) z 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [Y', image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hz
  have hσ'_cd : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ' y)) := fun y ↦ by
    by_cases hy : y ∈ W
    · exact ρ.contMDiff.contMDiffAt.smul_section (hσ.contMDiffAt (hW.mem_nhds hy))
    · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
      have hz : ∀ᶠ z in 𝓝 y, TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ' z) =
          TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [σ', image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hz
  have hY_ev : ∀ᶠ y in 𝓝 x, Y' y = Y y :=
    ρ.eventuallyEq_one.mono fun y hy ↦ by dsimp only [Y']; rw [hy, Pi.one_apply, one_smul]
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ' y = σ y :=
    ρ.eventuallyEq_one.mono fun y hy ↦ by dsimp only [σ']; rw [hy, Pi.one_apply, one_smul]
  have hC_ev : ∀ᶠ y in 𝓝 x,
      spinClifford P y (Y' y) (σ' y) = spinClifford P y (Y y) (σ y) :=
    (hY_ev.and hσ_ev).mono fun y ⟨h1, h2⟩ ↦ by rw [h1, h2]
  have hC_cd : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
        (spinClifford P y (Y y) (σ y))) x :=
    contMDiffAt_spinClifford_apply P (hY.contMDiffAt (hW.mem_nhds hx))
      (hσ.contMDiffAt (hW.mem_nhds hx))
  have hC'_cd : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
        (spinClifford P y (Y' y) (σ' y))) x :=
    contMDiffAt_spinClifford_apply P (hY'_cd x) (hσ'_cd x)
  have h1 := (spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hC_cd.mdifferentiableAt (by simp)) (hC'_cd.mdifferentiableAt (by simp))
    Filter.univ_mem (hC_ev.mono fun _ h ↦ h.symm)
  have h2 := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hY'_cd x).mdifferentiableAt (by simp)) Filter.univ_mem (hY_ev.mono fun _ h ↦ h.symm)
  have h3 := (spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hσ.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hσ'_cd x).mdifferentiableAt (by simp)) Filter.univ_mem (hσ_ev.mono fun _ h ↦ h.symm)
  have hl := spinCov_leibniz_spinClifford P S hY'_cd hσ'_cd x X
  have hY0 : Y' x = Y x := hY_ev.self_of_nhds
  have hσ0 : σ' x = σ x := hσ_ev.self_of_nhds
  rw [hY0, hσ0] at hl
  rw [h1, h2, h3]
  exact hl

section BoundarylessSpin

variable [I.Boundaryless]

private lemma spinSynchronousConnForm_coeff_eq_zero_of_card_ne (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hy : y ∈ Metric.ball 0 r)
    {I₀ : Finset (Fin (4 * (k + 1)))} (hcard : I₀.card ≠ 2) :
    spinCliffCoeff P x₀ b (spinMaskOfFinset I₀)
      (spinSynchronousConnForm P S h hcov_ball b i y) = 0 := by
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) := Module.Finite.trans ℂ (SpinSpace P x₀)
  let _ : CompleteSpace (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    FiniteDimensional.completeSpace ℝ (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀)
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  let L : (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) →L[ℝ] ℂ :=
    spinCliffCoeffCLM P x₀ b (spinMaskOfFinset I₀)
  let F : ℝ → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) := fun t ↦
    ∑ p : Fin (4 * (k + 1)), (t * y p) •
      synchronousConjugatedCurvature (spinCov P S) (isMetricCompatible_spinCov P S) x₀ b (t • y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b p) (normalMap I M x₀ b (t • y)))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b (t • y)))
  have hint : IntervalIntegrable F volume (0 : ℝ) 1 := by
    let cov := spinCov P S
    let hcov := isMetricCompatible_spinCov P S
    let Γ : Fin (4 * (k + 1)) → EuclideanSpace ℝ (Fin (4 * (k + 1))) →
        (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
      fun j z ↦ synchronousConnForm cov hcov x₀ r b j z
    have hΓ_cd : ∀ j, ContDiffOn ℝ ∞ (Γ j) (Metric.ball 0 r) := fun j ↦
      contDiffOn_synchronousConnForm cov hcov h hcov_ball b j
    let G : EuclideanSpace ℝ (Fin (4 * (k + 1))) → Fin (4 * (k + 1)) →
        (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) := fun z p ↦
      fderiv ℝ (Γ i) z (EuclideanSpace.single p 1) -
        fderiv ℝ (Γ p) z (EuclideanSpace.single i 1) +
        (Γ p z * Γ i z - Γ i z * Γ p z)
    have hG_cont : ∀ p, ContinuousOn (fun z ↦ G z p) (Metric.ball 0 r) := fun p ↦ by
      have hd1 : ContDiffOn ℝ ∞
          (fun z ↦ fderiv ℝ (Γ i) z (EuclideanSpace.single p 1)) (Metric.ball 0 r) :=
        ((hΓ_cd i).fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
          contDiffOn_const
      have hd2 : ContDiffOn ℝ ∞
          (fun z ↦ fderiv ℝ (Γ p) z (EuclideanSpace.single i 1)) (Metric.ball 0 r) :=
        ((hΓ_cd p).fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
          contDiffOn_const
      have hmul1 : ContDiffOn ℝ ∞ (fun z ↦ Γ p z * Γ i z) (Metric.ball 0 r) :=
        ((contDiffOn_const (c := ContinuousLinearMap.compL ℝ (SpinSpace P x₀)
          (SpinSpace P x₀) (SpinSpace P x₀))).clm_apply (hΓ_cd p)).clm_apply (hΓ_cd i)
      have hmul2 : ContDiffOn ℝ ∞ (fun z ↦ Γ i z * Γ p z) (Metric.ball 0 r) :=
        ((contDiffOn_const (c := ContinuousLinearMap.compL ℝ (SpinSpace P x₀)
          (SpinSpace P x₀) (SpinSpace P x₀))).clm_apply (hΓ_cd i)).clm_apply (hΓ_cd p)
      exact ((hd1.sub hd2).add (hmul1.sub hmul2)).continuousOn
    have hball_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → t • y ∈ Metric.ball 0 r := by
      intro t ht'
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1) := by
      have heq :
          Set.EqOn F (fun t ↦ ∑ p, (t * y p) • G (t • y) p) (Set.uIcc (0 : ℝ) 1) := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 1
        exact (synchronousConnForm_curvature_eq cov hcov h hcov_ball b
          (hball_mem ht') p i).symm
      refine ContinuousOn.congr (continuousOn_finsetSum _ fun p _ ↦ ?_) heq
      exact (continuousOn_id.mul continuousOn_const).smul
        ((hG_cont p).comp (continuousOn_id.smul continuousOn_const) fun t ht ↦
          hball_mem (by simpa [Set.uIcc_of_le zero_le_one] using ht))
    exact hF_cont.intervalIntegrable
  have hs := synchronousConnForm_eq_intervalIntegral_sum (spinCov P S)
    (isMetricCompatible_spinCov P S) h hcov_ball b hy i
  have hLs := congrArg L hs
  rw [← L.intervalIntegral_comp_comm hint] at hLs
  have hLHS : L (synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y) =
      spinCliffCoeff P x₀ b (spinMaskOfFinset I₀)
        (spinSynchronousConnForm P S h hcov_ball b i y) := by
    rw [← spinCliffCoeffCLM_apply P x₀ b (spinMaskOfFinset I₀)]
    congr 1
    ext w
    exact (spinSynchronousConnForm_apply P S h hcov_ball b i hy w).symm
  rw [hLHS] at hLs
  rw [hLs, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun t ht ↦ ?_,
    intervalIntegral.integral_zero]
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  have hty : t • y ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans_lt
      (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  dsimp only [F]
  rw [map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_smul, smul_eq_zero]
  right
  let z := t • y
  let v_z : TangentSpace I x₀ := ∑ j, z j • b j
  have hv_z_eq : v_z = b.repr.symm z := by
    dsimp only [v_z]; rw [← b.sum_repr_symm z]
  have hv_z : v_z ∈ Metric.ball 0 r := by
    rw [hv_z_eq]
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hty
  let hcov_TM := hasRadialFrameCover_TM_of_isNormalDomain h b hv_z
  let hcov_S := hcov_ball v_z hv_z
  let q := riemannianExp I M x₀ v_z
  have hmc_lc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let τ_TM := radialParallelBundle (F := E) (V := TangentSpace I)
    (leviCivitaConnection I M) hmc_lc x₀ v_z
  let τ_S := spinParallel P S x₀ v_z
  let e_q : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I q) := b.map τ_TM
  let X := normalCoordinateField I M x₀ (Metric.ball 0 r) (b p) (normalMap I M x₀ b z)
  let Y := normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b z)
  let c_spin : ∀ x : M, TangentSpace I x →ₗ[ℝ] (SpinSpace P x →ₗ[ℝ] SpinSpace P x) :=
    fun x ↦
      { toFun := fun v ↦ (spinClifford P x v).toLinearMap.restrictScalars ℝ
        map_add' := fun u v ↦ by ext s; simp [map_add]
        map_smul' := fun r v ↦ by ext s; simp [map_smul] }
  have hc_smooth : ∀ (W : Set M), IsOpen W →
      ∀ (Y' : Π x, TangentSpace I x) (σ' : Π x, SpinSpace P x),
        CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y' x) : TangentBundle I M)) →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (σ' x)) W →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x
            (c_spin x (Y' x) (σ' x))) W :=
    fun W hW Y' σ' hY' hσ' ↦ contMDiffOn_spinClifford_apply P hW hY' hσ'
  have hc_leibniz : ∀ (W : Set M), IsOpen W →
      ∀ (Y' : Π x, TangentSpace I x) (σ' : Π x, SpinSpace P x),
        CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y' x) : TangentBundle I M)) →
        ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (σ' x)) W →
        ∀ x ∈ W, ∀ Z : TangentSpace I x,
          spinCov P S (fun y ↦ c_spin y (Y' y) (σ' y)) x Z =
            c_spin x (leviCivitaConnection I M Y' x Z) (σ' x) +
              c_spin x (Y' x) (spinCov P S σ' x Z) :=
    fun W hW Y' σ' hY' hσ' x hx Z ↦
      spinCov_leibniz_spinClifford_on P S W hW Y' σ' hY' hσ' x hx Z
  let R : Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → ℝ := fun r' s' ↦
    ⟪(leviCivitaConnection I M).curvatureTensor q X Y (e_q r'), e_q s'⟫_ℝ
  let curOp : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
    (1 / 4 : ℝ) • ∑ r' : Fin (4 * (k + 1)), ∑ s' : Fin (4 * (k + 1)),
      R r' s' • (spinClifford P x₀ (b r') * spinClifford P x₀ (b s'))
  have hcur_eq : synchronousConjugatedCurvature (spinCov P S) (isMetricCompatible_spinCov P S)
      x₀ b z X Y = curOp.restrictScalars ℝ := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [synchronousConjugatedCurvature_apply]
    change τ_S.symm ((spinCov P S).curvatureTensor q X Y (τ_S w)) = curOp w
    rw [spinCov_curvatureTensor P S q e_q X Y]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      spinCliffordℝ_apply, map_smul, map_sum, curOp, smul_apply, sum_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    congr 1
    have hint1 := radialParallelBundle_symm_intertwine_clifford (spinCov P S)
      (isMetricCompatible_spinCov P S) c_spin hc_smooth hc_leibniz x₀ v_z hcov_TM hcov_S
      (e_q r') (c_spin q (e_q s') (τ_S w))
    have hint2 := radialParallelBundle_symm_intertwine_clifford (spinCov P S)
      (isMetricCompatible_spinCov P S) c_spin hc_smooth hc_leibniz x₀ v_z hcov_TM hcov_S
      (e_q s') (τ_S w)
    have he1 : τ_TM.symm (e_q r') = b r' := by
      simp [e_q, OrthonormalBasis.map_apply, τ_TM]
    have he2 : τ_TM.symm (e_q s') = b s' := by
      simp [e_q, OrthonormalBasis.map_apply, τ_TM]
    change (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S) x₀ v_z).symm
        (c_spin q (e_q r') (c_spin q (e_q s') (τ_S w))) = _
    dsimp only [q, τ_S] at hint1 hint2 ⊢
    rw [hint1, hint2, he1, he2]
    change (c_spin x₀ (b r')) ((c_spin x₀ (b s')) (τ_S.symm (τ_S w))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    simp [c_spin]
  have hrestrict_sum : ∀ (s : Finset (Fin (4 * (k + 1))))
      (f : Fin (4 * (k + 1)) → SpinSpace P x₀ →L[ℂ] SpinSpace P x₀),
      (∑ x ∈ s, f x).restrictScalars ℝ = ∑ x ∈ s, (f x).restrictScalars ℝ := by
    intro s f; ext v; simp [sum_apply]
  rw [hcur_eq, spinCliffCoeffCLM_apply]
  dsimp only [curOp]
  rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_smul, map_smul,
    hrestrict_sum, map_sum]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun r' _ ↦ ?_))
  rw [hrestrict_sum, map_sum]
  refine Finset.sum_eq_zero fun s' _ ↦ ?_
  rw [ContinuousLinearMap.restrictScalars_smul, map_smul, spinCliffCoeffCLM_apply]
  by_cases hrs : r' = s'
  · subst hrs
    have hR0 : R r' r' = 0 := by
      dsimp only [R]
      have ha := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
        (cov := leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M))
        q X Y (e_q r') (e_q r')
      have ha_eq :
          (leviCivitaConnection I M).riemannCurvatureTensor q X Y (e_q r') (e_q r') =
            ⟪(leviCivitaConnection I M).curvatureTensor q X Y (e_q r'), e_q r'⟫_ℝ :=
        CovariantDerivative.riemannCurvatureTensor_apply _ q X Y (e_q r') (e_q r')
      linarith [ha, ha_eq]
    simp [hR0]
  · rw [← spinCliffordMask_finset_singleton P x₀ b s',
      spinClifford_mul_spinCliffordMask_finset P x₀ b.orthonormal r' {s'}]
    have hr_not : r' ∉ ({s'} : Finset (Fin (4 * (k + 1)))) := by simp [hrs]
    simp only [hr_not, ↓reduceIte]
    rw [spinCliffCoeff_smul_real, spinCliffCoeff_spinCliffordMask_finset]
    have hne : I₀ ≠ insert r' {s'} := by
      intro heq
      have hc : (insert r' ({s'} : Finset (Fin (4 * (k + 1))))).card = 2 := by
        rw [Finset.card_insert_of_notMem hr_not, Finset.card_singleton]
      exact hcard (heq ▸ hc)
    simp [hne]

private lemma spinSynchronousConnForm_eq_sum_pairs (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hy : y ∈ Metric.ball 0 r) :
    spinSynchronousConnForm P S h hcov_ball b i y =
      ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
        spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
          (spinSynchronousConnForm P S h hcov_ball b i y) •
          (spinClifford P x₀ (b p) * spinClifford P x₀ (b q)) := by
  let Γ := spinSynchronousConnForm P S h hcov_ball b i y
  let RHS : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
    ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
      spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q}) Γ •
        (spinClifford P x₀ (b p) * spinClifford P x₀ (b q))
  have hcoeff : ∀ J : Finset (Fin (4 * (k + 1))),
      spinCliffCoeff P x₀ b (spinMaskOfFinset J) Γ =
        spinCliffCoeff P x₀ b (spinMaskOfFinset J) RHS := by
    intro J
    have hRHS_lin : spinCliffCoeff P x₀ b (spinMaskOfFinset J) RHS =
        ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
          spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q}) Γ *
            spinCliffCoeff P x₀ b (spinMaskOfFinset J)
              (spinClifford P x₀ (b p) * spinClifford P x₀ (b q)) := by
      dsimp only [RHS]
      rw [spinCliffCoeff_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [spinCliffCoeff_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [spinCliffCoeff_smul_complex]
    rw [hRHS_lin]
    by_cases hJ : J.card = 2
    · obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp hJ
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b']
          · rw [← spinCliffordMask_finset_pair P x₀ b hlt,
              spinCliffCoeff_spinCliffordMask_finset]
            simp only [↓reduceIte, mul_one]
          · intro q hq hne
            have hpq : a < q := Finset.mem_Ioi.mp hq
            rw [← spinCliffordMask_finset_pair P x₀ b hpq,
              spinCliffCoeff_spinCliffordMask_finset]
            have hne' : ({a, b'} : Finset _) ≠ {a, q} := by
              intro heq
              have hbmem : q ∈ ({a, b'} : Finset _) :=
                heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
              rcases hbmem with rfl | rfl
              · exact lt_irrefl _ hpq
              · exact hne rfl
            simp [hne']
          · intro hmem; exact False.elim (hmem (Finset.mem_Ioi.mpr hlt))
        · intro p _ hpa
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hpq : p < q := Finset.mem_Ioi.mp hq
          rw [← spinCliffordMask_finset_pair P x₀ b hpq, spinCliffCoeff_spinCliffordMask_finset]
          have hne' : ({a, b'} : Finset _) ≠ {p, q} := by
            intro heq
            have hpm : p ∈ ({a, b'} : Finset _) := heq ▸ Finset.mem_insert_self p _
            have hqm : q ∈ ({a, b'} : Finset _) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpm hqm
            rcases hpm with rfl | rfl
            · exact hpa rfl
            · rcases hqm with rfl | rfl
              · exact lt_asymm hlt hpq
              · exact lt_irrefl _ hpq
          simp [hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
      · have hpair : ({a, b'} : Finset _) = {b', a} := Finset.pair_comm a b'
        rw [hpair]
        rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single a]
          · rw [← spinCliffordMask_finset_pair P x₀ b hgt,
              spinCliffCoeff_spinCliffordMask_finset]
            simp only [↓reduceIte, mul_one]
          · intro q hq hne
            have hpq : b' < q := Finset.mem_Ioi.mp hq
            rw [← spinCliffordMask_finset_pair P x₀ b hpq,
              spinCliffCoeff_spinCliffordMask_finset]
            have hne' : ({b', a} : Finset _) ≠ {b', q} := by
              intro heq
              have hqm : q ∈ ({b', a} : Finset _) :=
                heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
              rcases hqm with rfl | rfl
              · exact lt_irrefl _ hpq
              · exact hne rfl
            simp [hne']
          · intro hmem; exact False.elim (hmem (Finset.mem_Ioi.mpr hgt))
        · intro p _ hpb
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hpq : p < q := Finset.mem_Ioi.mp hq
          rw [← spinCliffordMask_finset_pair P x₀ b hpq, spinCliffCoeff_spinCliffordMask_finset]
          have hne' : ({b', a} : Finset _) ≠ {p, q} := by
            intro heq
            have hpm : p ∈ ({b', a} : Finset _) := heq ▸ Finset.mem_insert_self p _
            have hqm : q ∈ ({b', a} : Finset _) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpm hqm
            rcases hpm with rfl | rfl
            · exact hpb rfl
            · rcases hqm with rfl | rfl
              · exact lt_asymm hgt hpq
              · exact lt_irrefl _ hpq
          simp [hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b'))
    · rw [spinSynchronousConnForm_coeff_eq_zero_of_card_ne P S h hcov_ball b i hy hJ]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      have hpq : p < q := Finset.mem_Ioi.mp hq
      rw [← spinCliffordMask_finset_pair P x₀ b hpq, spinCliffCoeff_spinCliffordMask_finset]
      have hne : J ≠ {p, q} := fun heq ↦ hJ (by rw [heq, Finset.card_pair hpq.ne])
      simp [hne]
  change Γ = RHS
  rw [← spinCliffCoeff_sum_repr P x₀ b Γ, ← spinCliffCoeff_sum_repr P x₀ b RHS]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [hcoeff J]

private lemma fderiv_spinCliffCoeff_spinSynchronousConnForm_zero (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i c : Fin (4 * (k + 1))) {p q : Fin (4 * (k + 1))} (hpq : p < q) :
    fderiv ℝ (fun v ↦ spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
      (spinSynchronousConnForm P S h hcov_ball b i (b.repr v))) 0 (b c) =
      (((1 / 4 : ℝ) *
        ⟪(leviCivitaConnection I M).curvatureTensor x₀ (b c) (b i) (b p), b q⟫_ℝ : ℝ) :
        ℂ) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  have h0y :
      (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  let L := spinCliffCoeffCLM P x₀ b (spinMaskOfFinset {p, q})
  let ΓS :
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    fun y ↦ (spinSynchronousConnForm P S h hcov_ball b i y).restrictScalars ℝ
  let ΓC :
      EuclideanSpace ℝ (Fin (4 * (k + 1))) → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    fun y ↦ synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y
  have hΓ_ev : ΓS =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin (4 * (k + 1))))] ΓC := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0y] with y hy
    ext w; exact spinSynchronousConnForm_apply P S h hcov_ball b i hy w
  have hΓ_diff : DifferentiableAt ℝ ΓS 0 :=
    (((contDiffOn_spinSynchronousConnForm P S h hcov_ball b i).differentiableOn
      (by simp) 0 h0y).differentiableAt (Metric.isOpen_ball.mem_nhds h0y))
  have hcomp_fn : (fun v ↦ spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
      (spinSynchronousConnForm P S h hcov_ball b i (b.repr v))) =
      fun v ↦ L (ΓS (b.repr v)) := by
    ext v; exact (spinCliffCoeffCLM_apply P x₀ b (spinMaskOfFinset {p, q}) _).symm
  rw [hcomp_fn]
  have hL_fderiv : HasFDerivAt (fun v ↦ L (ΓS (b.repr v)))
      ((L.comp (fderiv ℝ ΓS 0)).comp
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap) 0 := by
    have hL0 : HasFDerivAt (fun y ↦ L (ΓS y)) (L.comp (fderiv ℝ ΓS 0))
        (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      L.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) hΓ_diff.hasFDerivAt
    have hL1 : HasFDerivAt (fun y ↦ L (ΓS y)) (L.comp (fderiv ℝ ΓS 0)) (b.repr 0) := by
      rw [map_zero]
      exact hL0
    exact hL1.comp (0 : TangentSpace I x₀)
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hL_fderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [LinearIsometryEquiv.coe_coe, b.repr_self, hΓ_ev.fderiv_eq,
    fderiv_synchronousConnForm_zero (spinCov P S)
    (isMetricCompatible_spinCov P S) h hcov_ball b i c, map_smul]
  have hcurv : L ((spinCov P S).curvatureTensorCLM x₀ (b c) (b i)) =
      (((1 / 2 : ℝ) *
        ⟪(leviCivitaConnection I M).curvatureTensor x₀ (b c) (b i) (b p), b q⟫_ℝ : ℝ) :
        ℂ) := by
    let R0 : Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → ℝ := fun r' s' ↦
      ⟪(leviCivitaConnection I M).curvatureTensor x₀ (b c) (b i) (b r'), b s'⟫_ℝ
    have hcurv_eq : (spinCov P S).curvatureTensorCLM x₀ (b c) (b i) =
        ((1 / 4 : ℝ) • ∑ r' : Fin (4 * (k + 1)), ∑ s' : Fin (4 * (k + 1)),
          R0 r' s' •
            (spinClifford P x₀ (b r') * spinClifford P x₀ (b s'))).restrictScalars ℝ := by
      ext w
      rw [CovariantDerivative.curvatureTensorCLM_apply]
      rw [spinCov_curvatureTensor P S x₀ b (b c) (b i)]
      simp only [smul_apply, sum_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rfl
    have hrestrict_sum : ∀ (s : Finset (Fin (4 * (k + 1))))
        (f : Fin (4 * (k + 1)) → SpinSpace P x₀ →L[ℂ] SpinSpace P x₀),
        (∑ x ∈ s, f x).restrictScalars ℝ = ∑ x ∈ s, (f x).restrictScalars ℝ := by
      intro s f; ext v; simp [sum_apply]
    dsimp only [L]
    rw [hcurv_eq, ContinuousLinearMap.restrictScalars_smul, map_smul,
      hrestrict_sum, map_sum]
    simp_rw [hrestrict_sum, map_sum, ContinuousLinearMap.restrictScalars_smul, map_smul,
      spinCliffCoeffCLM_apply]
    have hR0_skew : ∀ r' s', R0 r' s' = -R0 s' r' := fun r' s' ↦ by
      simpa only [R0, CovariantDerivative.riemannCurvatureTensor_apply] using
        CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
          (cov := leviCivitaConnection I M)
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M))
          x₀ (b c) (b i) (b r') (b s')
    have hterm : ∀ r' s' : Fin (4 * (k + 1)),
        R0 r' s' • spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
          (spinClifford P x₀ (b r') * spinClifford P x₀ (b s')) =
          if r' = p ∧ s' = q then ((R0 p q : ℝ) : ℂ)
          else if r' = q ∧ s' = p then ((R0 p q : ℝ) : ℂ) else 0 := by
      intro r' s'
      rcases lt_trichotomy r' s' with hlt | rfl | hgt
      · rw [← spinCliffordMask_finset_pair P x₀ b hlt, spinCliffCoeff_spinCliffordMask_finset]
        by_cases heq : r' = p ∧ s' = q
        · rcases heq with ⟨hr', hs'⟩
          rw [hr', hs']
          simp [Complex.real_smul]
        · have hne : ({p, q} : Finset _) ≠ {r', s'} := by
            intro hset
            have hp_mem : r' ∈ ({p, q} : Finset _) := hset ▸ Finset.mem_insert_self r' _
            have hq_mem : s' ∈ ({p, q} : Finset _) :=
              hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
            rcases hp_mem with hp | hp <;> rcases hq_mem with hq | hq
            · exact hlt.ne (hp.trans hq.symm)
            · exact heq ⟨hp, hq⟩
            · exact lt_asymm hpq (hp ▸ hq ▸ hlt)
            · exact hlt.ne (hp.trans hq.symm)
          have hf2 : ¬(r' = q ∧ s' = p) := fun h ↦ lt_asymm hpq (h.1 ▸ h.2 ▸ hlt)
          simp [hne, heq, hf2]
      · have h0 : R0 r' r' = 0 := by linarith [hR0_skew r' r']
        have hf1 : ¬(r' = p ∧ r' = q) := fun h ↦ hpq.ne (h.1.symm.trans h.2)
        have hf2 : ¬(r' = q ∧ r' = p) := fun h ↦ hpq.ne (h.2.symm.trans h.1)
        simp [h0, hf1, hf2]
      · have hanti : spinClifford P x₀ (b r') * spinClifford P x₀ (b s') =
            -(spinClifford P x₀ (b s') * spinClifford P x₀ (b r')) :=
          chiralClifford_anticomm_of_ortho hD x₀ (b.orthonormal.2 hgt.ne')
        rw [hanti, ← spinCliffordMask_finset_pair P x₀ b hgt,
          show spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
              (-(spinCliffordMask P x₀ b (spinMaskOfFinset {s', r'}))) =
            -spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
              (spinCliffordMask P x₀ b (spinMaskOfFinset {s', r'})) from by
            rw [← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_neg, map_neg,
              spinCliffCoeffCLM_apply],
          spinCliffCoeff_spinCliffordMask_finset]
        by_cases heq : r' = q ∧ s' = p
        · rcases heq with ⟨hr', hs'⟩
          rw [hr', hs']
          have hf1 : ¬(q = p ∧ p = q) := fun h ↦ hpq.ne h.2
          simp [hf1, hR0_skew q p, Complex.real_smul]
        · have hne : ({p, q} : Finset _) ≠ {s', r'} := by
            intro hset
            have hs_mem : s' ∈ ({p, q} : Finset _) := hset ▸ Finset.mem_insert_self s' _
            have hr_mem : r' ∈ ({p, q} : Finset _) :=
              hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r')
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem hr_mem
            rcases hs_mem with hs | hs <;> rcases hr_mem with hr | hr
            · exact hgt.ne (hs.trans hr.symm)
            · exact heq ⟨hr, hs⟩
            · exact lt_asymm hpq (hr ▸ hs ▸ hgt)
            · exact hgt.ne (hs.trans hr.symm)
          have hf1 : ¬(r' = p ∧ s' = q) := fun h ↦ lt_asymm hpq (h.1 ▸ h.2 ▸ hgt)
          simp [hne, hf1, heq]
    simp_rw [hterm]
    have hsum1 : (∑ r' : Fin (4 * (k + 1)), ∑ s' : Fin (4 * (k + 1)),
        if r' = p ∧ s' = q then ((R0 p q : ℝ) : ℂ)
        else if r' = q ∧ s' = p then ((R0 p q : ℝ) : ℂ) else 0) =
        ((R0 p q : ℝ) : ℂ) + ((R0 p q : ℝ) : ℂ) := by
      have hsub : ∀ r' s' : Fin (4 * (k + 1)),
          (if r' = p ∧ s' = q then ((R0 p q : ℝ) : ℂ)
            else if r' = q ∧ s' = p then ((R0 p q : ℝ) : ℂ) else 0) =
          (if r' = p ∧ s' = q then ((R0 p q : ℝ) : ℂ) else 0) +
            (if r' = q ∧ s' = p then ((R0 p q : ℝ) : ℂ) else 0) := by
        intro r' s'
        by_cases h1 : r' = p ∧ s' = q
        · rcases h1 with ⟨rfl, rfl⟩; simp [hpq.ne]
        · simp [h1]
      simp_rw [hsub, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single p]
        · simp
        · intro r' _ hr'; exact Finset.sum_eq_zero fun s' _ ↦ by simp [hr']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ p))
      · rw [Finset.sum_eq_single q]
        · simp
        · intro r' _ hr'; exact Finset.sum_eq_zero fun s' _ ↦ by simp [hr']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ q))
    rw [hsum1, Complex.real_smul]
    push_cast [R0]; ring
  rw [hcurv, Complex.real_smul]
  push_cast; ring

private lemma spinExtSymMul_diag {n : ℕ} (p : Fin n)
    (S : Finset (Fin n) → (Fin n → ℝ) → ℂ) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinExtSymMul p (spinExtSymMul p S) I x = 0 := by
  simp [spinExtSymMul_def]

private lemma spinExtSymMul_skew {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (S : Finset (Fin n) → (Fin n → ℝ) → ℂ) (I : Finset (Fin n)) (x : Fin n → ℝ) :
    spinExtSymMul q (spinExtSymMul p S) I x =
      -spinExtSymMul p (spinExtSymMul q S) I x := by
  simp only [spinExtSymMul_def, Finset.mem_erase]
  by_cases hp : p ∈ I <;> by_cases hq : q ∈ I
  · simp only [hpq, hpq.symm, ne_eq, not_false_eq_true, true_and, hp, hq, ↓reduceIte]
    rw [Finset.erase_right_comm]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hs1 : signLt p (I.erase q) = signLt p I := by
        simp only [signLt_def]
        congr 2; ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hj⟩, hjp⟩ ↦ ⟨hj, hjp⟩,
          fun ⟨hj, hjp⟩ ↦ ⟨⟨(hjp.trans hlt).ne, hj⟩, hjp⟩⟩
      have hs2 : (I.filter (· < q)).card = ((I.erase p).filter (· < q)).card + 1 := by
        have hins : insert p ((I.erase p).filter (· < q)) = I.filter (· < q) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
          exact ⟨by
              rintro (rfl | ⟨⟨_, hj⟩, hjq⟩)
              · exact ⟨hp, hlt⟩
              · exact ⟨hj, hjq⟩,
            fun ⟨hj, hjq⟩ ↦ by
              by_cases hjp : j = p
              · exact Or.inl hjp
              · exact Or.inr ⟨⟨hjp, hj⟩, hjq⟩⟩
        rw [← hins, Finset.card_insert_of_notMem (by simp)]
      have hsign2 : signLt q (I.erase p) = -signLt q I := by
        simp only [signLt_def, hs2, pow_succ]; ring
      rw [hs1, hsign2]; push_cast; ring
    · have hs1 : signLt q (I.erase p) = signLt q I := by
        simp only [signLt_def]
        congr 2; ext j
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hj⟩, hjq⟩ ↦ ⟨hj, hjq⟩,
          fun ⟨hj, hjq⟩ ↦ ⟨⟨(hjq.trans hgt).ne, hj⟩, hjq⟩⟩
      have hs2 : (I.filter (· < p)).card = ((I.erase q).filter (· < p)).card + 1 := by
        have hins : insert q ((I.erase q).filter (· < p)) = I.filter (· < p) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
          exact ⟨by
              rintro (rfl | ⟨⟨_, hj⟩, hjp⟩)
              · exact ⟨hq, hgt⟩
              · exact ⟨hj, hjp⟩,
            fun ⟨hj, hjp⟩ ↦ by
              by_cases hjq : j = q
              · exact Or.inl hjq
              · exact Or.inr ⟨⟨hjq, hj⟩, hjp⟩⟩
        rw [← hins, Finset.card_insert_of_notMem (by simp)]
      have hsign2 : signLt p (I.erase q) = -signLt p I := by
        simp only [signLt_def, hs2, pow_succ]; ring
      rw [hs1, hsign2]; push_cast; ring
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- **Getzler rescaling of `spinSyncCovDeriv`**: raises weight by `1` and acts on scalar
polynomial symbols as `covDerivOp (curvatureEvenMatrix x₀ b) i`. -/
theorem hasSpinGetzlerSymbol_spinSyncCovDeriv (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {w : ℕ} (i : Fin (4 * (k + 1)))
    {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT_cd : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r))
    {Q : MvPolynomial (Fin (4 * (k + 1))) (EvenExterior (4 * (k + 1)))}
    (hT : HasSpinGetzlerSymbol P x₀ b r w T (spinPolySymbol Q)) :
    HasSpinGetzlerSymbol P x₀ b r (w + 1)
      (spinSyncCovDeriv P S h hcov_ball b i T)
      (spinPolySymbol (covDerivOp (curvatureEvenMatrix x₀ b) i Q)) := by
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  have hderiv := hasSpinGetzlerSymbol_fderiv_basis hr i hT_cd hT
  let α : Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → TangentSpace I x₀ → ℂ := fun p q v ↦
    spinCliffCoeff P x₀ b (spinMaskOfFinset {p, q})
      (spinSynchronousConnForm P S h hcov_ball b i (b.repr v))
  have hα_cd : ∀ p q, ContDiffOn ℝ ∞ (α p q) (Metric.ball 0 r) := fun p q ↦ by
    have hΓ : ContDiffOn ℝ ∞
        (fun v ↦ (spinSynchronousConnForm P S h hcov_ball b i (b.repr v)).restrictScalars ℝ)
        (Metric.ball 0 r) :=
      (contDiffOn_spinSynchronousConnForm P S h hcov_ball b i).comp
        b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ by
        simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
    exact (contDiffOn_spinCliffCoeff_iff P x₀ b).mp hΓ (spinMaskOfFinset {p, q})
  have hα0 : ∀ p q, α p q 0 = 0 := fun p q ↦ by
    dsimp only [α]
    rw [map_zero]
    have hzero : spinSynchronousConnForm P S h hcov_ball b i 0 = 0 := by
      ext w
      rw [spinSynchronousConnForm_apply P S h hcov_ball b i (Metric.mem_ball_self hr) w,
        synchronousConnForm_zero (spinCov P S) (isMetricCompatible_spinCov P S) h hcov_ball b i]
      rfl
    rw [hzero, ← spinCliffCoeffCLM_apply, ContinuousLinearMap.restrictScalars_zero, map_zero]
  have hconn := hasSpinGetzlerSymbol_sum Finset.univ fun p _ ↦
    hasSpinGetzlerSymbol_sum (Finset.Ioi p) fun q _ ↦
      hasSpinGetzlerSymbol_hadamard_clifford_mul_clifford hr (hα_cd p q) (hα0 p q) p q hT
  have hfun_eq : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
      spinCLMDeriv P x₀ T v (b i) +
        ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
          α p q v • (spinClifford P x₀ (b p) * spinClifford P x₀ (b q) * T v) =
      spinSyncCovDeriv P S h hcov_ball b i T v := by
    intro v hv
    rw [spinSyncCovDeriv_def]
    congr 1
    have hvy : b.repr v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) r := by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
    rw [spinSynchronousConnForm_eq_sum_pairs P S h hcov_ball b i hvy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_mul_assoc]
  refine hasSpinGetzlerSymbol_congr_fun
    (hasSpinGetzlerSymbol_congr_symbol (hasSpinGetzlerSymbol_add hderiv hconn) fun I₀ x ↦ ?_)
    hfun_eq
  let R :
      Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → ℝ :=
    fun p q a c ↦ ⟪(leviCivitaConnection I M).curvatureTensor x₀ (b p) (b q) (b c), b a⟫_ℝ
  have hΩ : ∀ a c : Fin (4 * (k + 1)),
      ((curvatureEvenMatrix x₀ b a c : EvenExterior (4 * (k + 1))) :
        ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ)) =
        (1 / 2 : ℝ) • ∑ p : Fin (4 * (k + 1)), ∑ q : Fin (4 * (k + 1)),
          R p q a c • (extGen (4 * (k + 1)) p * extGen (4 * (k + 1)) q) := by
    intro a c
    have hval := congrFun (congrFun (curvatureEvenMatrix_val x₀ b) a) c
    simp only [Matrix.map_apply] at hval
    change (EvenExterior (4 * (k + 1))).val (curvatureEvenMatrix x₀ b a c) = _
    rw [hval, curvatureTwoFormMatrix_apply]
    dsimp only [R]
    simp only [extGen_def]
  rw [spinPolySymbol_covDerivOp R (curvatureEvenMatrix x₀ b) hΩ Q i I₀ x]
  congr 1
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I)
    (M := M)).torsion
  have hR_rel : ∀ c p q : Fin (4 * (k + 1)),
      ⟪(leviCivitaConnection I M).curvatureTensor x₀ (b c) (b i) (b p), b q⟫_ℝ =
        R p q i c := by
    intro c p q
    let lc := leviCivitaConnection I M
    have ha0 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (cov := lc) hmc x₀ (b c) (b i) (b p) (b q)
    have hswap := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (cov := lc) hmc htor x₀ (b c) (b i) (b q) (b p)
    have ha1 := lc.riemannCurvatureTensor_antisymm_first x₀ (b q) (b p) (b c) (b i)
    simp only [R, CovariantDerivative.riemannCurvatureTensor_apply] at ha0 hswap ha1 ⊢
    linarith
  have hfd_eval : ∀ p q : Fin (4 * (k + 1)), p < q →
      fderiv ℝ (α p q) 0 (coordVec b x) =
        ∑ c : Fin (4 * (k + 1)),
          (((1 / 4 : ℝ) * x c * R p q i c : ℝ) : ℂ) := by
    intro p q hpq
    rw [coordVec_def, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, fderiv_spinCliffCoeff_spinSynchronousConnForm_zero P S h hcov_ball b i c hpq,
      hR_rel c p q, Complex.real_smul]
    push_cast; ring
  have hLHS_sum :
      (∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
        fderiv ℝ (α p q) 0 (coordVec b x) *
          spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x) =
      ∑ c : Fin (4 * (k + 1)), (x c : ℂ) *
        ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
          ((1 / 4 : ℝ) * R p q i c : ℂ) *
            spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x := by
    have heq1 : ∀ p : Fin (4 * (k + 1)),
        (∑ q ∈ Finset.Ioi p, fderiv ℝ (α p q) 0 (coordVec b x) *
          spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x) =
        ∑ q ∈ Finset.Ioi p, ∑ c : Fin (4 * (k + 1)),
          (x c : ℂ) * (((1 / 4 : ℝ) * R p q i c : ℂ) *
            spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x) := by
      intro p
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [hfd_eval p q (Finset.mem_Ioi.mp hq), Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      push_cast; ring
    simp_rw [heq1, Finset.sum_comm (s := Finset.Ioi _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hLHS_sum]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hRHS_split :
      (∑ p : Fin (4 * (k + 1)), ∑ q : Fin (4 * (k + 1)),
        (R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x) =
      (2 : ℂ) * ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
        (R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x := by
    let F : Fin (4 * (k + 1)) → Fin (4 * (k + 1)) → ℂ := fun p q ↦
      (R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x
    have hsplit : ∀ p : Fin (4 * (k + 1)),
        (∑ q : Fin (4 * (k + 1)), F p q) =
          (∑ q ∈ Finset.Iio p, F p q) + (∑ q ∈ Finset.Ioi p, F p q) := fun p ↦ by
      have huniv : (Finset.univ : Finset (Fin (4 * (k + 1)))) =
          insert p (Finset.Iio p ∪ Finset.Ioi p) := by
        ext q
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy q p with h1 | rfl | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h3)
      have hdisj : Disjoint (Finset.Iio p) (Finset.Ioi p) :=
        Finset.disjoint_left.mpr fun q h1 h2 ↦
          lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
      have hnot : p ∉ Finset.Iio p ∪ Finset.Ioi p := by simp
      rw [huniv, Finset.sum_insert hnot, Finset.sum_union hdisj]
      have hFpp : F p p = 0 := by simp [F, spinExtSymMul_diag]
      rw [hFpp, zero_add]
    have hswap : (∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Iio p, F p q) =
        ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p, F p q := by
      have h1 : ∀ p, (∑ q ∈ Finset.Iio p, F p q) = ∑ q, if q < p then F p q else 0 :=
        fun p ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      have h2 : ∀ p, (∑ q ∈ Finset.Ioi p, F p q) = ∑ q, if p < q then F p q else 0 :=
        fun p ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hqp : q < p
      · simp only [hqp, ↓reduceIte, F]
        have hR_skew : R p q i c = -R q p i c := by
          dsimp only [R]
          rw [← CovariantDerivative.riemannCurvatureTensor_apply,
            ← CovariantDerivative.riemannCurvatureTensor_apply]
          exact (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first
            x₀ (b p) (b q) (b c) (b i)
        rw [hR_skew, spinExtSymMul_skew hqp.ne']
        push_cast; ring
      · simp only [hqp, ↓reduceIte]
    change (∑ p, ∑ q, F p q) = (2 : ℂ) * ∑ p, ∑ q ∈ Finset.Ioi p, F p q
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hswap, two_mul]
  have hLHS_fact :
      (∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
        (x c : ℂ) * ((1 / 4 : ℂ) * (R p q i c : ℂ) *
          spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x)) =
      ((x c : ℂ) * (1 / 4 : ℂ)) *
        ∑ p : Fin (4 * (k + 1)), ∑ q ∈ Finset.Ioi p,
          (R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hRHS_fact :
      (∑ p : Fin (4 * (k + 1)), ∑ q : Fin (4 * (k + 1)),
        (1 / 4 : ℂ) * ((x c : ℂ) * ((1 / 2 : ℂ) *
          ((R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x)))) =
      ((1 / 4 : ℂ) * (x c : ℂ) * (1 / 2 : ℂ)) *
        ∑ p : Fin (4 * (k + 1)), ∑ q : Fin (4 * (k + 1)),
          (R p q i c : ℂ) * spinExtSymMul p (spinExtSymMul q (spinPolySymbol Q)) I₀ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hLHS_fact, hRHS_fact, hRHS_split]
  ring

/-- **Main Spin Getzler rescaling theorem**: `spinConjLaplacianEnd` raises Getzler weight by `2`
and acts on scalar polynomial symbols as `oscOp (curvatureEvenMatrix x₀ b)`. -/
theorem hasSpinGetzlerSymbol_spinConjLaplacianEnd (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {w : ℕ} {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT_cd : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r))
    {Q : MvPolynomial (Fin (4 * (k + 1))) (EvenExterior (4 * (k + 1)))}
    (hT : HasSpinGetzlerSymbol P x₀ b r w T (spinPolySymbol Q)) :
    HasSpinGetzlerSymbol P x₀ b r (w + 2)
      (spinConjLaplacianEnd P S h hcov_ball b T)
      (spinPolySymbol (oscOp (curvatureEvenMatrix x₀ b) Q)) := by
  let Ω := curvatureEvenMatrix x₀ b
  let jSqrt : TangentSpace I x₀ → ℝ := fun v ↦
    Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v)
  let ψ : TangentSpace I x₀ → ℝ := fun v ↦ (jSqrt v)⁻¹
  let S₀ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :=
    fun v ↦ ψ v • T v
  have hjSqrt_cd : ContDiffOn ℝ ∞ jSqrt (Metric.ball 0 r) := fun v hv ↦
    (Real.contDiffAt_sqrt
      (riemannianJacobian_riemannianExp_pos h b hv).ne').comp_contDiffWithinAt
      v (contDiffOn_riemannianJacobian_riemannianExp h b v hv)
  have hjSqrt0 : jSqrt 0 = 1 := by simp [jSqrt]
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r) := fun v hv ↦
    (hjSqrt_cd v hv).inv
      (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b hv)).ne'
  have hψ0 : ψ 0 = 1 := by simp [ψ, hjSqrt0]
  have hS₀_cd : ContDiffOn ℝ ∞ (fun v ↦ (S₀ v).restrictScalars ℝ) (Metric.ball 0 r) :=
    hψ_cd.smul hT_cd
  have hS₀ : HasSpinGetzlerSymbol P x₀ b r w S₀ (spinPolySymbol Q) :=
    hasSpinGetzlerSymbol_congr_symbol (hasSpinGetzlerSymbol_mul_scalar hψ_cd hT)
      fun I x ↦ by rw [hψ0, Complex.real_smul, Complex.ofReal_one, one_mul]
  have hGinv_cd : ∀ i j, ContDiffOn ℝ ∞
      (fun v ↦ normalInvMetricMatrix I M x₀ b (b.repr v) i j) (Metric.ball 0 r) := fun i j ↦
    (contDiffOn_normalInvMetricMatrix_entry h b i j).comp
      b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hChr_cd : ∀ i j c, ContDiffOn ℝ ∞
      (fun v ↦ normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v))
      (Metric.ball 0 r) := fun i j c ↦
    (contDiffOn_normalChristoffel h b i j c).comp
      b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hscal_cd : ContDiffOn ℝ ∞
      (fun v ↦ (1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
        (riemannianExp I M x₀ v)) (Metric.ball 0 r) := by
    refine contDiffOn_const.mul ?_
    rw [← contMDiffOn_iff_contDiffOn]
    exact (leviCivitaConnection I M).contMDiff_scalarCurvature.comp_contMDiffOn
      ((contMDiffOn_riemannianExp x₀).mono h.subset_expDomain)
  have hD : ∀ c, ContDiffOn ℝ ∞
      (fun v ↦ (spinSyncCovDeriv P S h hcov_ball b c S₀ v).restrictScalars ℝ)
      (Metric.ball 0 r) :=
    fun c ↦ contDiffOn_spinSyncCovDeriv P S h hcov_ball b c hS₀_cd
  have hD_sym : ∀ c, HasSpinGetzlerSymbol P x₀ b r (w + 1)
      (spinSyncCovDeriv P S h hcov_ball b c S₀)
      (spinPolySymbol (covDerivOp Ω c Q)) :=
    fun c ↦ hasSpinGetzlerSymbol_spinSyncCovDeriv P S h hcov_ball b c hS₀_cd hS₀
  have hrough : HasSpinGetzlerSymbol P x₀ b r (w + 2)
      (fun v ↦ -(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        normalInvMetricMatrix I M x₀ b (b.repr v) i j •
          (spinSyncCovDeriv P S h hcov_ball b i
              (spinSyncCovDeriv P S h hcov_ball b j S₀) v -
            ∑ c : Fin (4 * (k + 1)),
              normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v) •
                spinSyncCovDeriv P S h hcov_ball b c S₀ v)))
      (spinPolySymbol (oscOp Ω Q)) := by
    have hterm : ∀ i j : Fin (4 * (k + 1)),
        HasSpinGetzlerSymbol P x₀ b r (w + 2)
          (fun v ↦ normalInvMetricMatrix I M x₀ b (b.repr v) i j •
            (spinSyncCovDeriv P S h hcov_ball b i
                (spinSyncCovDeriv P S h hcov_ball b j S₀) v -
              ∑ c : Fin (4 * (k + 1)),
                normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v) •
                  spinSyncCovDeriv P S h hcov_ball b c S₀ v))
          (fun I₀ x ↦ (if i = j then 1 else 0) •
            spinPolySymbol (covDerivOp Ω i (covDerivOp Ω j Q)) I₀ x) := fun i j ↦ by
      have h1 := hasSpinGetzlerSymbol_spinSyncCovDeriv P S h hcov_ball b i (hD j) (hD_sym j)
      have h2 := hasSpinGetzlerSymbol_bump (d := 1) le_rfl
        (hasSpinGetzlerSymbol_sum Finset.univ fun c _ ↦
          hasSpinGetzlerSymbol_mul_scalar (hChr_cd i j c) (hD_sym c))
      have hsub := hasSpinGetzlerSymbol_congr_symbol (hasSpinGetzlerSymbol_sub h1 h2)
        fun I₀ x ↦ sub_zero _
      have hmul := hasSpinGetzlerSymbol_mul_scalar (hGinv_cd i j) hsub
      refine hasSpinGetzlerSymbol_congr_symbol hmul fun I₀ x ↦ ?_
      dsimp only [Ω]
      rw [map_zero, normalInvMetricMatrix_zero, Matrix.one_apply]
      split_ifs <;> simp
    have hneg := hasSpinGetzlerSymbol_neg
      (hasSpinGetzlerSymbol_sum Finset.univ fun i _ ↦
        hasSpinGetzlerSymbol_sum Finset.univ fun j _ ↦ hterm i j)
    refine hasSpinGetzlerSymbol_congr_symbol hneg fun I₀ x ↦ ?_
    have hosc_def :
        oscOp Ω Q = -∑ i : Fin (4 * (k + 1)), covDerivOp Ω i (covDerivOp Ω i Q) := rfl
    rw [hosc_def, spinPolySymbol_neg, spinPolySymbol_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  have hscal : HasSpinGetzlerSymbol P x₀ b r (w + 2)
      (fun v ↦ ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
        (riemannianExp I M x₀ v)) • S₀ v)
      (fun _ _ ↦ 0) :=
    hasSpinGetzlerSymbol_bump (d := 2) (by omega)
      (hasSpinGetzlerSymbol_mul_scalar hscal_cd hS₀)
  have htotal := hasSpinGetzlerSymbol_mul_scalar hjSqrt_cd
    (hasSpinGetzlerSymbol_add hrough hscal)
  refine hasSpinGetzlerSymbol_congr_symbol htotal fun I₀ x ↦ ?_
  rw [hjSqrt0, Complex.real_smul, Complex.ofReal_one, one_mul, add_zero]

end BoundarylessSpin

end SpinLaplacianRescaling

end IndexTheory

end
