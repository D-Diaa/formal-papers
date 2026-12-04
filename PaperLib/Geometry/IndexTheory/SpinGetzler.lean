/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.GetzlerRescaling
public import PaperLib.Geometry.IndexTheory.SpinConjugation

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Spin Getzler Symbol Calculus and Local Index Evaluation

Establishes the `ℂ`-linearity of radial parallel transport `spinParallel` and the synchronous
connection 1-form on `SpinSpace P`, expresses `spinConjLaplacian` in normal coordinates in terms of
`normalInvMetricMatrix`, `normalChristoffel`, `normalCoordVolDensity`, and `synchronousConnForm`,
develops the smooth Getzler symbol calculus `HasSpinGetzlerSymbol` on `SpinSpace P x₀ →L[ℂ]
SpinSpace P x₀`, constructs the untwisted spin heat transport coefficients `spinTransportCoeff`,
identifies their Getzler symbols with `mehlerQ (k + 1) (curvatureEvenMatrix x₀ b)`, and evaluates
their Berezin supertrace at `0` to obtain `aHatDensity`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset MeasureTheory Module Set
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinProdInner spinProdInner_apply spinSpace_inner_eq
  contMDiff_spinProdInner spinCliffordMask spinCov isMetricCompatible_spinCov spinCov_complex_smul
  spinLaplacianFun spinLaplacianFun_congr_of_eventuallyEq spinLaplacianFun_eq_roughLaplacian_add)

/-! ### 1. Complex linearity of spin parallel transport and synchronous connection 1-form -/

section SpinParallelComplex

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

/-- Fiberwise `ℂ`-linearity of `spinCov P S` at any `MDifferentiableAt` point. -/
theorem spinCov_smul_I_mdiffAt (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (σ : Π y : M, SpinSpace P y) (x : M)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)) x)
    (X : TangentSpace I x) :
    spinCov P S (fun y ↦ Complex.I • σ y) x X = Complex.I • spinCov P S σ x X := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : IsContMDiffRiemannianBundle I ∞ (Fpos × Fneg) (SpinSpace P) := inferInstance
  obtain ⟨U, hU_open, hxU, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := Fpos × Fneg)
      (V := SpinSpace P) x
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU_open.mem_nhds hxU)
  let d := Module.finrank ℝ (Fpos × Fneg)
  let ug : Fin d → Π y : M, SpinSpace P y := fun i y ↦ ρ y • u i y
  have hug_cd : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (ug i y)) := fun i y ↦ by
    by_cases hy : y ∈ U
    · exact ρ.contMDiff.contMDiffAt.smul_section (hu_frame.contMDiffAt hU_open hy i)
    · have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
      have hzero : ∀ᶠ z in 𝓝 y, TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (ug i z) =
          TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [ug, image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hI_diff := contMDiff_spinProdInner P
  let c : Fin d → M → ℝ := fun i y ↦ ⟪ug i y, σ y⟫_ℝ
  have hc_md : ∀ i, MDifferentiableAt I 𝓘(ℝ) (c i) x := fun i ↦ by
    let _ : ∀ z, ContinuousAdd (SpinSpace P z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    let _ : ∀ z, ContinuousSMul ℝ (SpinSpace P z →L[ℝ] ℝ) := fun _ ↦ inferInstance
    have hB : MDifferentiableAt I
        (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
          (E := fun z ↦ SpinSpace P z →L[ℝ] SpinSpace P z →L[ℝ] ℝ)
          y (spinProdInner P y)) x :=
      (hI_diff x).mdifferentiableAt (by simp)
    have hu_md := ((hug_cd i x).mdifferentiableAt (by simp))
    simpa only [c, spinProdInner_apply, spinSpace_inner_eq, mdifferentiableAt_section,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using
      (hB.clm_bundle_apply hu_md).clm_bundle_apply hσ
  have hsmulI_diff : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
      (fun z : M ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
        (E := fun z : M ↦ SpinSpace P z →L[ℝ] SpinSpace P z) z
        (Complex.smulIEquiv (SpinSpace P z) : SpinSpace P z →L[ℝ] SpinSpace P z)) :=
    contMDiff_smulIEquiv_bundle
  have hIσ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (Complex.I • σ y)) x := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
      ((hsmulI_diff x).mdifferentiableAt (by simp)).clm_bundle_apply hσ
  have hIug_cd : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
        (Complex.I • ug i y)) := fun i y ↦ by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
      (hsmulI_diff y).clm_bundle_apply (hug_cd i y)
  let σloc : Π y : M, SpinSpace P y := fun y ↦ ∑ i : Fin d, c i y • ug i y
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ y = σloc y := by
    filter_upwards [hU_open.mem_nhds hxU, ρ.eventuallyEq_one] with y hyU hρy
    have hbu : ∀ i, ug i y = u i y := fun i ↦ by
      dsimp only [ug]; rw [hρy, Pi.one_apply, one_smul]
    let b := bundleFrameOrthonormalBasis hu_frame hu_orth hyU
    have hsum := (b.sum_repr (σ y)).symm
    dsimp only [σloc]
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [OrthonormalBasis.repr_apply_apply, b, bundleFrameOrthonormalBasis_apply, c, hbu i]
  have hIσ_ev :
      ∀ᶠ y in 𝓝 x, Complex.I • σ y = ∑ i : Fin d, c i y • (Complex.I • ug i y) :=
    hσ_ev.mono fun y hy ↦ by
      rw [hy, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm Complex.I (c i y) (ug i y)
  have hσloc_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σloc y)) x :=
    MDifferentiableAt.sum_section fun i _ ↦
      (hc_md i).smul_section ((hug_cd i x).mdifferentiableAt (by simp))
  have hIσloc_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
        (∑ i : Fin d, c i y • (Complex.I • ug i y))) x :=
    MDifferentiableAt.sum_section fun i _ ↦
      (hc_md i).smul_section ((hIug_cd i x).mdifferentiableAt (by simp))
  have hcov1 := (spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hσ hσloc_md Filter.univ_mem hσ_ev
  have hcov2 := (spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hIσ_md hIσloc_md Filter.univ_mem hIσ_ev
  have hsum1 := TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
    (τ := fun i y ↦ c i y • ug i y) (spinCov P S).isCovariantDerivativeOnUniv (Set.mem_univ x)
    fun i _ ↦ (hc_md i).smul_section ((hug_cd i x).mdifferentiableAt (by simp))
  have hsum2 := TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
    (τ := fun i y ↦ c i y • (Complex.I • ug i y)) (spinCov P S).isCovariantDerivativeOnUniv
    (Set.mem_univ x) fun i _ ↦ (hc_md i).smul_section ((hIug_cd i x).mdifferentiableAt (by simp))
  have hsum1' : spinCov P S σloc x = ∑ i : Fin d, spinCov P S (c i • ug i) x := by
    convert hsum1 using 2; exact funext fun y ↦ by dsimp only [σloc]; rw [Finset.sum_apply]
  have hsum2' : spinCov P S (fun y ↦ ∑ i : Fin d, c i y • (Complex.I • ug i y)) x =
      ∑ i : Fin d, spinCov P S (fun y ↦ c i y • (Complex.I • ug i y)) x := by
    convert hsum2 using 2; exact funext fun y ↦ by rw [Finset.sum_apply]
  rw [hcov2, hsum2', sum_apply, hcov1, hsum1', sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hl1X := congrArg (fun φ : TangentSpace I x →L[ℝ] SpinSpace P x ↦ φ X)
    ((spinCov P S).isCovariantDerivativeOnUniv.leibniz
      ((hug_cd i x).mdifferentiableAt (by simp)) (hc_md i) (Set.mem_univ x))
  have hl2X := congrArg (fun φ : TangentSpace I x →L[ℝ] SpinSpace P x ↦ φ X)
    ((spinCov P S).isCovariantDerivativeOnUniv.leibniz
      ((hIug_cd i x).mdifferentiableAt (by simp)) (hc_md i) (Set.mem_univ x))
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply] at hl1X hl2X
  change spinCov P S (fun y ↦ (c i • fun z ↦ Complex.I • ug i z) y) x X =
    Complex.I • spinCov P S (fun y ↦ (c i • ug i) y) x X
  rw [hl1X, hl2X, spinCov_complex_smul P S Complex.I (hug_cd i) x X, smul_add,
    smul_comm Complex.I (mvfderiv I (c i) x X) (ug i x), smul_comm Complex.I (c i x)]

private lemma complex_smul_decomp {V : Type*} [AddCommMonoid V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] (c : ℂ) (w : V) :
    c • w = c.re • w + c.im • (Complex.I • w) := by
  calc c • w = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
    _ = (c.re : ℂ) • w + ((c.im : ℂ) * Complex.I) • w := add_smul _ _ _
    _ = c.re • w + c.im • (Complex.I • w) := by
      rw [mul_smul]
      change (algebraMap ℝ ℂ c.re) • w + (algebraMap ℝ ℂ c.im) • (Complex.I • w) = _
      rw [algebraMap_smul, algebraMap_smul]

/-- `spinParallel` commutes with complex scalar multiplication `c • ·` on normal balls. -/
theorem spinParallel_complex_smul [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {v : TangentSpace I x₀}
    (hcover : HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (c : ℂ) (w : SpinSpace P x₀) :
    spinParallel P S x₀ v (c • w) = c • spinParallel P S x₀ v w := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : IsContMDiffRiemannianBundle I ∞ (Fpos × Fneg) (SpinSpace P) := inferInstance
  let _ : (spinCov P S).ContMDiffCovariantDerivative ∞ := inferInstance
  have hI : spinParallel P S x₀ v (Complex.I • w) =
      Complex.I • spinParallel P S x₀ v w := by
    rw [hasRadialFrameCover_def] at hcover
    obtain ⟨W, u, hW, hu, hu_orth, hray⟩ := hcover
    let cov := spinCov P S
    let hcov := isMetricCompatible_spinCov P S
    let b₀ := bundleFrameOrthonormalBasis hu hu_orth (mem_of_radialRay_zero hray)
    let d := Module.finrank ℝ (Fpos × Fneg)
    let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
    let ψ_w := fun s ↦ frameRadialPropagator cov hW hu x₀ v hray s (b₀.repr w)
    let P_w := fun s hs ↦ frameRadialParallel cov hcov hW hu hu_orth x₀ v hray s hs w
    let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm
      (fun a ↦ ∑ b : Fin d, ψ_w s b * ⟪u a (γ s), Complex.I • u b (γ s)⟫_ℝ)
    have hP_sum (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        Complex.I • P_w s hs = ∑ b : Fin d, ψ_w s b • (Complex.I • u b (γ s)) := by
      dsimp only [P_w]
      rw [eq_sum_frame_of_inner_eq hu hu_orth (hray s hs).2 _ _
          (inner_frameRadialParallel_frame cov hcov hW hu hu_orth x₀ v hray s hs w),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ smul_comm Complex.I _ (u b (γ s))
    have hy_inner (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin d) :
        y s a = ⟪u a (γ s), Complex.I • P_w s hs⟫_ℝ := by
      change (∑ b : Fin d, ψ_w s b * ⟪u a (γ s), Complex.I • u b (γ s)⟫_ℝ) = _
      rw [hP_sum s hs, inner_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (real_inner_smul_right _ _ _).symm
    have hI_diff : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
        (fun z : M ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
          (E := fun z : M ↦ SpinSpace P z →L[ℝ] SpinSpace P z) z
          (Complex.smulIEquiv (SpinSpace P z) : SpinSpace P z →L[ℝ] SpinSpace P z)) :=
      contMDiff_smulIEquiv_bundle
    have hy_deriv := frame_linear_comb_hasDerivAt cov hcov hW hu hu_orth x₀ v hray ψ_w
      (fun s b k ↦ bundleFrameConnCoeff cov u b k (γ s)
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (s • v) v))
      (fun s hs b ↦ by
        simpa only [neg_apply, PiLp.neg_apply, bundleFrameConnOp_apply_coord,
          EuclideanSpace.basisFun_inner, inner_zero_left, add_zero] using
          (hasDerivAt_const s (EuclideanSpace.basisFun (Fin d) ℝ b)).inner ℝ
            (hasDerivAt_frameRadialPropagator_apply cov hW hu x₀ v hray (b₀.repr w) hs))
      (fun s hs b ↦ by
        have hmb : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
            (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x
              (Complex.I • u b x)) (γ s) := by
          simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using
            ((hI_diff (γ s)).mdifferentiableAt (by simp)).clm_bundle_apply
              ((hu.contMDiffAt hW (hray s hs).2 b).mdifferentiableAt (by simp))
        exact hmb)
      (fun s hs k ↦ by
        rw [spinCov_smul_I_mdiffAt P S (u k) (γ s)
            ((hu.contMDiffAt hW (hray s hs).2 k).mdifferentiableAt (by simp)),
          cov_frame_eq_sum cov hu hu_orth (hray s hs).2 _ k, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ smul_comm Complex.I _ (u b (γ s)))
      y (fun _ _ ↦ rfl) (fun s hs ↦ Complex.I • P_w s hs)
      (fun s hs ↦ eq_sum_frame_of_inner_eq hu hu_orth (hray s hs).2 _ _
        fun l ↦ (hy_inner s hs l).symm) hP_sum
    have h_heq : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) {z₁ : SpinSpace P q₁} {z₂ : SpinSpace P q₂},
        HEq z₁ z₂ → HEq (Complex.I • z₁) (Complex.I • z₂) := by
      intro q₁ q₂ hq z₁ z₂ hz; subst hq; rw [eq_of_heq hz]
    have hinner_eq : ∀ {a : Fin d} {q₁ q₂ : M} (hq : q₁ = q₂)
        {z₁ : SpinSpace P q₁} {z₂ : SpinSpace P q₂},
        HEq z₁ z₂ → ⟪u a q₁, z₁⟫_ℝ = ⟪u a q₂, z₂⟫_ℝ := by
      intro _ q₁ q₂ hq z₁ z₂ hz; subst hq; rw [eq_of_heq hz]
    have hfr_eq := frameRadialParallel_eq_of_frame_curve cov hcov hW hu hu_orth x₀ v hray
      (fun s hs ↦ Complex.I • P_w s hs) y hy_inner hy_deriv (Complex.I • w) (fun a ↦ by
        refine (hy_inner 0 ⟨le_rfl, zero_le_one⟩ a).trans ?_
        have hP0 := frameRadialParallel_zero_totalSpace cov hcov hW hu hu_orth x₀ v hray w
        obtain ⟨hq, hz⟩ := Bundle.TotalSpace.ext_iff.mp hP0
        dsimp only at hq hz
        have hmkI : TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) (γ 0)
              (Complex.I • P_w 0 ⟨le_rfl, zero_le_one⟩) =
            TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x₀ (Complex.I • w) :=
          Bundle.TotalSpace.ext_iff.mpr ⟨hq, h_heq hq hz⟩
        obtain ⟨hq', hz'⟩ := Bundle.TotalSpace.ext_iff.mp hmkI
        dsimp only at hq' hz'
        exact hinner_eq hq' hz') ⟨zero_le_one, le_rfl⟩
    have hmk_rhs := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel
      cov hcov hW hu hu_orth x₀ v hray w
    have hmk_lhs := totalSpace_mk_radialParallelBundle_eq_frameRadialParallel
      cov hcov hW hu hu_orth x₀ v hray (Complex.I • w)
    have hmk_I : TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) (riemannianExp I M x₀ v)
          (Complex.I • radialParallelBundle cov hcov x₀ v w) =
        TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) (γ 1)
          (Complex.I • P_w 1 ⟨zero_le_one, le_rfl⟩) := by
      obtain ⟨hq, hz⟩ := Bundle.TotalSpace.ext_iff.mp hmk_rhs
      dsimp only at hq hz; exact Bundle.TotalSpace.ext_iff.mpr ⟨hq, h_heq hq hz⟩
    exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp
      (hmk_lhs.trans ((congrArg (TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) _) hfr_eq).trans
        hmk_I.symm))).2
  rw [complex_smul_decomp c w, map_add, map_smul, map_smul, hI,
    ← complex_smul_decomp c (spinParallel P S x₀ v w)]

/-- `(spinParallel ...).symm` commutes with complex scalar multiplication `c • ·`. -/
theorem spinParallel_symm_complex_smul [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {v : TangentSpace I x₀}
    (hcover : HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (c : ℂ) (w : SpinSpace P (riemannianExp I M x₀ v)) :
    (spinParallel P S x₀ v).symm (c • w) = c • (spinParallel P S x₀ v).symm w := by
  apply (spinParallel P S x₀ v).injective
  rw [LinearIsometryEquiv.apply_symm_apply, spinParallel_complex_smul P S hcover c _,
    LinearIsometryEquiv.apply_symm_apply]

/-- `synchronousConnForm` for `spinCov P S` commutes with complex scalar multiplication on
`Metric.ball 0 r`. -/
theorem synchronousConnForm_spinCov_complex_smul [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hy : y ∈ Metric.ball 0 r) (c : ℂ) (w : SpinSpace P x₀) :
    synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y (c • w) =
      c • synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y w := by
  have hmem : (∑ j, y j • b j) ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [b.sum_repr_symm]
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  have hcover := hcov_ball _ hmem
  have hpar : ∀ z ∈ riemannianExp I M x₀ '' Metric.ball 0 r,
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r (c • w) z =
        c • radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w z := by
    rintro z ⟨v', hv', rfl⟩
    rw [radialParallelSection_riemannianExp (spinCov P S) (isMetricCompatible_spinCov P S) h _ hv',
      radialParallelSection_riemannianExp (spinCov P S) (isMetricCompatible_spinCov P S) h _ hv']
    exact spinParallel_complex_smul P S (hcov_ball v' hv') c w
  let W := riemannianExp I M x₀ '' Metric.ball 0 r
  have hW : IsOpen W := h.isOpen_image
  have hq : normalMap I M x₀ b y ∈ W := by
    rw [normalMap_eq_riemannianExp_repr_symm]
    exact mem_image_of_mem _ (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy)
  have hcd := contMDiffOn_radialParallelBundle_section (spinCov P S)
    (isMetricCompatible_spinCov P S) h hcov_ball w
  have hcd_c := contMDiffOn_radialParallelBundle_section (spinCov P S)
    (isMetricCompatible_spinCov P S) h hcov_ball (c • w)
  have hev : ∀ᶠ z in 𝓝 (normalMap I M x₀ b y),
      radialParallelSection (spinCov P S)
        (isMetricCompatible_spinCov P S) r (c • w) z =
        c • radialParallelSection (spinCov P S)
          (isMetricCompatible_spinCov P S) r w z :=
    Filter.eventually_of_mem (hW.mem_nhds hq) hpar
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  have hI_diff : ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg))) ∞
      (fun z : M ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg))
        (E := fun z : M ↦ SpinSpace P z →L[ℝ] SpinSpace P z) z
        (Complex.smulIEquiv (SpinSpace P z) : SpinSpace P z →L[ℝ] SpinSpace P z)) :=
    contMDiff_smulIEquiv_bundle
  have hre_fn : (fun z ↦ c • radialParallelSection (spinCov P S)
      (isMetricCompatible_spinCov P S) r w z) =
      fun z ↦ c.re • radialParallelSection (spinCov P S)
          (isMetricCompatible_spinCov P S) r w z +
        c.im • (Complex.I • radialParallelSection (spinCov P S)
          (isMetricCompatible_spinCov P S) r w z) :=
    funext fun z ↦ complex_smul_decomp c _
  have hsmul_md : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (c • radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w z))
      (normalMap I M x₀ b y) := by
    have h1 := ((contMDiffAt_const (c := c.re)).smul_section
      (hcd.contMDiffAt (hW.mem_nhds hq))).mdifferentiableAt (by simp)
    have hI := ((hI_diff (normalMap I M x₀ b y)).mdifferentiableAt (by simp)).clm_bundle_apply
      ((hcd.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))
    have h2 : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (c.im • (Complex.I • radialParallelSection (spinCov P S)
            (isMetricCompatible_spinCov P S) r w z))) (normalMap I M x₀ b y) :=
      (mdifferentiableAt_const (c := c.im)).smul_section (by
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using hI)
    have hsmul_eq :
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (c • radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w z)) =
        fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (c.re • radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w z +
            c.im • (Complex.I • radialParallelSection (spinCov P S)
              (isMetricCompatible_spinCov P S) r w z)) :=
      funext fun z ↦
        congrArg (TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z) (congrFun hre_fn z)
    rw [hsmul_eq]; exact mdifferentiableAt_add_section h1 h2
  have hcov_eq := (spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hcd_c.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)) hsmul_md Filter.univ_mem hev
  have hcov_lin : spinCov P S (fun z ↦ c • radialParallelSection (spinCov P S)
        (isMetricCompatible_spinCov P S) r w z) (normalMap I M x₀ b y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y)) =
      c • spinCov P S (radialParallelSection (spinCov P S)
        (isMetricCompatible_spinCov P S) r w) (normalMap I M x₀ b y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y)) := by
    have hmd_w := (hcd.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
    have hI_w :=
      ((hI_diff (normalMap I M x₀ b y)).mdifferentiableAt (by simp)).clm_bundle_apply hmd_w
    have hmd_Iw : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (Complex.I • radialParallelSection (spinCov P S)
            (isMetricCompatible_spinCov P S) r w z)) (normalMap I M x₀ b y) := by
      simpa only [ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply] using hI_w
    let t : Fin 2 → Π z : M, SpinSpace P z := ![
      c.re • radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w,
      c.im • fun z' ↦ Complex.I • radialParallelSection (spinCov P S)
        (isMetricCompatible_spinCov P S) r w z']
    have h1 : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (t 0 z))
        (normalMap I M x₀ b y) := (mdifferentiableAt_const (c := c.re)).smul_section hmd_w
    have h2 : MDifferentiableAt I (I.prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (t 1 z))
        (normalMap I M x₀ b y) := (mdifferentiableAt_const (c := c.im)).smul_section hmd_Iw
    have hsum := TauCeti.Manifold.covariantDerivative_sum (s := (Finset.univ : Finset (Fin 2)))
      (τ := t) (spinCov P S).isCovariantDerivativeOnUniv (Set.mem_univ (normalMap I M x₀ b y))
      (fun j _ ↦ by fin_cases j <;> assumption)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    have hl1 := (spinCov P S).covariantDerivative_smul_section_apply
      (mdifferentiableAt_const (c := c.re)) hmd_w
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y))
    have hl2 := (spinCov P S).covariantDerivative_smul_section_apply
      (mdifferentiableAt_const (c := c.im)) hmd_Iw
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y))
    simp only [mvfderiv_const, zero_apply, zero_smul, add_zero] at hl1 hl2
    rw [hre_fn]
    change spinCov P S (t 0 + t 1) _ _ = _
    rw [hsum, add_apply]
    change spinCov P S (c.re • radialParallelSection (spinCov P S)
          (isMetricCompatible_spinCov P S) r w) _ _ +
        spinCov P S (c.im • fun z' ↦ Complex.I • radialParallelSection (spinCov P S)
          (isMetricCompatible_spinCov P S) r w z') _ _ = _
    erw [hl1, hl2]; rw [spinCov_smul_I_mdiffAt P S _ _ hmd_w]
    exact (complex_smul_decomp c (spinCov P S
      (radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r w)
      (normalMap I M x₀ b y)
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y)))).symm
  rw [synchronousConnForm_apply (spinCov P S) (isMetricCompatible_spinCov P S) h hcov_ball b i hy w,
    synchronousConnForm_apply (spinCov P S) (isMetricCompatible_spinCov P S) h hcov_ball b i hy
      (c • w), hcov_eq, hcov_lin]
  exact spinParallel_symm_complex_smul P S hcover c _

/-- The spin synchronous connection 1-form packaged as a `ℂ`-linear continuous operator on
`SpinSpace P x₀`. -/
def spinSynchronousConnForm [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) (y : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
  @dite _ (y ∈ Metric.ball 0 r) (Classical.propDecidable _)
    (fun hy ↦
      let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
      let Γ := synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y
      { toLinearMap :=
          { toFun := Γ
            map_add' := Γ.map_add
            map_smul' := synchronousConnForm_spinCov_complex_smul P S h hcov_ball b i hy }
        cont := Γ.continuous })
    (fun _ ↦ 0)

theorem spinSynchronousConnForm_apply [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hy : y ∈ Metric.ball 0 r) (w : SpinSpace P x₀) :
    spinSynchronousConnForm P S h hcov_ball b i y w =
      synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y w := by
  dsimp only [spinSynchronousConnForm]
  split_ifs
  rfl

theorem contDiffOn_spinSynchronousConnForm [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1))) :
    ContDiffOn ℝ ∞
      (fun y ↦ (spinSynchronousConnForm P S h hcov_ball b i y).restrictScalars ℝ)
      (Metric.ball 0 r) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  refine (contDiffOn_synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S)
    h hcov_ball b i).congr fun y hy ↦ ?_
  ext w
  exact spinSynchronousConnForm_apply P S h hcov_ball b i hy w

end SpinParallelComplex

/-! ### 2. `spinCliffCoeff`, real-vs-complex trace, and `spinConjLaplacianEnd` -/

section TraceAndEndomorphismCalculus

private lemma real_linearIndependent_complex_basis {ι W : Type*} [Finite ι]
    [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    (e : Module.Basis ι ℂ W) :
    LinearIndependent ℝ (Sum.elim (fun i ↦ e i) (fun i ↦ Complex.I • e i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hgC : ∑ i : ι, (⟨g (Sum.inl i), g (Sum.inr i)⟩ : ℂ) • e i = 0 := by
    have hsplit := Fintype.sum_sum_type
      (fun x : ι ⊕ ι ↦ g x • Sum.elim (fun i ↦ e i) (fun i ↦ Complex.I • e i) x)
    simp only [Sum.elim_inl, Sum.elim_inr] at hsplit
    rw [hsplit] at hg
    rw [← hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact complex_smul_decomp ⟨g (Sum.inl i), g (Sum.inr i)⟩ (e i)
  have hzero := (Fintype.linearIndependent_iff.mp e.linearIndependent) _ hgC
  rintro (i | i)
  · exact congrArg Complex.re (hzero i)
  · exact congrArg Complex.im (hzero i)

private lemma real_span_complex_basis {ι W : Type*} [Finite ι]
    [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    (e : Module.Basis ι ℂ W) :
    ⊤ ≤ Submodule.span ℝ
      (Set.range (Sum.elim (fun i ↦ e i) (fun i ↦ Complex.I • e i))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro w _
  have hw := (e.sum_repr w).symm
  rw [hw]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [complex_smul_decomp (e.repr w i) (e i)]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

private lemma real_trace_eq_two_re_complex_trace {W : Type*}
    [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [FiniteDimensional ℂ W] (M : Module.End ℂ W) :
    LinearMap.trace ℝ W (M.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ W M).re := by
  classical
  let e := Module.Free.chooseBasis ℂ W
  let eR : Module.Basis (Module.Free.ChooseBasisIndex ℂ W ⊕ Module.Free.ChooseBasisIndex ℂ W)
      ℝ W :=
    Module.Basis.mk (real_linearIndependent_complex_basis e) (real_span_complex_basis e)
  have heR_inl : ∀ i, eR (Sum.inl i) = e i := fun i ↦ by simp [eR]
  have heR_inr : ∀ i, eR (Sum.inr i) = Complex.I • e i := fun i ↦ by simp [eR]
  have hrepr_sum : ∀ (a : Module.Free.ChooseBasisIndex ℂ W → ℂ) (i),
      eR.repr (∑ j, a j • e j) (Sum.inl i) = (a i).re ∧
      eR.repr (∑ j, a j • e j) (Sum.inr i) = (a i).im := by
    intro a i
    have heq : (∑ j, a j • e j) =
        ∑ j, ((a j).re • eR (Sum.inl j) + (a j).im • eR (Sum.inr j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heR_inl, heR_inr]; exact complex_smul_decomp (a j) (e j)
    have finsupp_sum_apply : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℂ W))
        (f : Module.Free.ChooseBasisIndex ℂ W →
          (Module.Free.ChooseBasisIndex ℂ W ⊕ Module.Free.ChooseBasisIndex ℂ W →₀ ℝ))
        (z), (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
      intro s f z; induction s using Finset.cons_induction <;> simp
    rw [heq, map_sum]
    simp only [map_add, map_smul, Module.Basis.repr_self, finsupp_sum_apply,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    constructor <;> simp
  rw [LinearMap.trace_eq_matrix_trace ℝ eR, LinearMap.trace_eq_matrix_trace ℂ e]
  simp only [Matrix.trace, Fintype.sum_sum_type, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.restrictScalars_apply, Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hMi : M (e i) = ∑ j, e.repr (M (e i)) j • e j := (e.sum_repr (M (e i))).symm
  have hMIi : M (Complex.I • e i) = ∑ j, (Complex.I * e.repr (M (e i)) j) • e j := by
    rw [map_smul]; nth_rw 1 [hMi]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_smul ..).symm
  have h1 := (hrepr_sum (fun j ↦ e.repr (M (e i)) j) i).1
  have h2 := (hrepr_sum (fun j ↦ Complex.I * e.repr (M (e i)) j) i).2
  rw [heR_inl]; conv_lhs => rw [hMi, h1]
  rw [heR_inr]; conv_lhs => rw [hMIi, h2]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul]; ring

/-- Continuous `ℝ`-linear map recovering `LinearMap.trace ℂ W M`
from `M.restrictScalars ℝ`. -/
def traceComplexCLM (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [Module ℂ W] [IsScalarTower ℝ ℂ W] [ContinuousSMul ℂ W] [FiniteDimensional ℂ W] :
    (W →L[ℝ] W) →L[ℝ] ℂ :=
  let _ : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let Iop : W →L[ℝ] W := Complex.smulIEquiv W
  let trL : (W →L[ℝ] W) →ₗ[ℝ] ℂ :=
    { toFun := fun T ↦
        ⟨(1 / 2 : ℝ) * LinearMap.trace ℝ W T.toLinearMap,
         -(1 / 2 : ℝ) * LinearMap.trace ℝ W (Iop.comp T).toLinearMap⟩
      map_add' := fun _ _ ↦ by
        apply Complex.ext <;> simp [ContinuousLinearMap.comp_add, map_add] <;> ring
      map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp [map_smul] <;> ring }
  LinearMap.toContinuousLinearMap trL

theorem traceComplexCLM_restrictScalars {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W] [ContinuousSMul ℂ W]
    [FiniteDimensional ℂ W] (M : W →L[ℂ] W) :
    traceComplexCLM W (M.restrictScalars ℝ) = LinearMap.trace ℂ W M.toLinearMap := by
  have hI : ((Complex.smulIEquiv W : W →L[ℝ] W).comp (M.restrictScalars ℝ)).toLinearMap =
      (Complex.I • M.toLinearMap).restrictScalars ℝ := by ext w; simp [Complex.smulIEquiv_apply]
  apply Complex.ext
  · change (1 / 2 : ℝ) * LinearMap.trace ℝ W (M.toLinearMap.restrictScalars ℝ) = _
    rw [real_trace_eq_two_re_complex_trace M.toLinearMap]; ring
  · change -(1 / 2 : ℝ) * LinearMap.trace ℝ W
      ((Complex.smulIEquiv W : W →L[ℝ] W).comp (M.restrictScalars ℝ)).toLinearMap = _
    rw [hI, real_trace_eq_two_re_complex_trace (Complex.I • M.toLinearMap),
      LinearMap.map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

private lemma contDiffOn_jSqrt {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)) :
    ContDiffOn ℝ ∞
      (fun w ↦ Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) w))
      (Metric.ball 0 r) := fun v hv ↦
  (Real.contDiffAt_sqrt (riemannianJacobian_riemannianExp_pos h b hv).ne').comp_contDiffWithinAt
    v (contDiffOn_riemannianJacobian_riemannianExp h b v hv)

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

/-- Clifford-mask expansion coefficient of a `ℂ`-linear endomorphism of `SpinSpace P x₀`. -/
def spinCliffCoeff (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) : ℂ :=
  (chiralCliffordMaskBasis hD x₀ b.orthonormal).repr T.toLinearMap f

theorem spinCliffCoeff_eq_trace (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeff P x₀ b f T =
      (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x₀)
          ((chiralCliffordMaskInv hD x₀ b.orthonormal f).comp T).toLinearMap := by
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x₀
  have hT := chiralCliffordMaskBasis_sum_repr hD x₀ b.orthonormal T
  have hmul : (chiralCliffordMaskInv hD x₀ b.orthonormal f).comp T =
      ∑ g : Fin (4 * (k + 1)) → Bool, spinCliffCoeff P x₀ b g T •
        (chiralCliffordMaskInv hD x₀ b.orthonormal f * chiralCliffordMask hD x₀ b g) := by
    conv_lhs => rw [← hT]
    change chiralCliffordMaskInv hD x₀ b.orthonormal f * ∑ g, _ = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_smul_comm]; rfl
  have htr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x₀)
        ((chiralCliffordMaskInv hD x₀ b.orthonormal f).comp T).toLinearMap =
      spinCliffCoeff P x₀ b f T * (2 : ℂ) ^ (2 * (k + 1)) := by
    rw [hmul, ContinuousLinearMap.toLinearMap_sum, map_sum, Finset.sum_eq_single f]
    · rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul,
        chiralCliffordMaskInv_mul_self]
      change _ * LinearMap.trace ℂ _ LinearMap.id = _
      rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x₀]
      norm_cast
    · intro g _ hgf
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul,
        trace_chiralCliffordMaskInv_mul_of_ne hD x₀ b.orthonormal hgf, mul_zero]
    · exact fun hf_mem ↦ False.elim (hf_mem (Finset.mem_univ f))
  rw [htr, mul_comm (spinCliffCoeff P x₀ b f T), ← mul_assoc, zpow_neg,
    show (2 : ℂ) ^ (2 * (k + 1) : ℤ) = (2 : ℂ) ^ (2 * (k + 1)) by norm_cast,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

/-- Continuous `ℝ`-linear map extracting `spinCliffCoeff P x₀ b f T` from
`T.restrictScalars ℝ`. -/
def spinCliffCoeffCLM (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) :
    (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) →L[ℝ] ℂ :=
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) := Module.Finite.trans ℂ (SpinSpace P x₀)
  let _ : FiniteDimensional ℝ (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    inferInstance
  let invR : SpinSpace P x₀ →L[ℝ] SpinSpace P x₀ :=
    (chiralCliffordMaskInv hD x₀ b.orthonormal f).restrictScalars ℝ
  let c : ℂ := (2 : ℂ) ^ (-(2 * (k + 1) : ℤ))
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ c * traceComplexCLM (SpinSpace P x₀) (invR.comp T)
      map_add' := fun T₁ T₂ ↦ by simp [ContinuousLinearMap.comp_add, mul_add]
      map_smul' := fun r T ↦ by
        simp only [ContinuousLinearMap.comp_smul, map_smul, RingHom.id_apply, Complex.real_smul]
        ring }

theorem spinCliffCoeffCLM_apply (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool) (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    spinCliffCoeffCLM P x₀ b f (T.restrictScalars ℝ) = spinCliffCoeff P x₀ b f T := by
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  rw [spinCliffCoeff_eq_trace]
  change (2 : ℂ) ^ (-(2 * (k + 1) : ℤ)) * traceComplexCLM (SpinSpace P x₀)
    (((chiralCliffordMaskInv hD x₀ b.orthonormal f).restrictScalars ℝ).comp
      (T.restrictScalars ℝ)) = _
  let A : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
    (chiralCliffordMaskInv hD x₀ b.orthonormal f).comp T
  have hcomp : ((chiralCliffordMaskInv hD x₀ b.orthonormal f).restrictScalars ℝ).comp
        (T.restrictScalars ℝ) = A.restrictScalars ℝ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hcomp, traceComplexCLM_restrictScalars A]
  rfl

theorem contDiffOn_spinCliffCoeff_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {T : V → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)} {s : Set V} :
    ContDiffOn ℝ ∞ (fun y ↦ (T y).restrictScalars ℝ) s ↔
      ∀ f : Fin (4 * (k + 1)) → Bool,
        ContDiffOn ℝ ∞ (fun y ↦ spinCliffCoeff P x₀ b f (T y)) s := by
  constructor
  · intro hT f
    have h1 := (spinCliffCoeffCLM P x₀ b f).contDiff.comp_contDiffOn hT
    exact h1.congr fun y _ ↦ (spinCliffCoeffCLM_apply P x₀ b f (T y)).symm
  · intro hf
    have heq : (fun y ↦ (T y).restrictScalars ℝ) = fun y ↦ ∑ f : Fin (4 * (k + 1)) → Bool,
        ((spinCliffCoeff P x₀ b f (T y)).re •
            (spinCliffordMask P x₀ b f).restrictScalars ℝ +
          (spinCliffCoeff P x₀ b f (T y)).im •
            (Complex.I • spinCliffordMask P x₀ b f).restrictScalars ℝ) := by
      refine funext fun y ↦ ContinuousLinearMap.ext fun w ↦ ?_
      have hT' : (∑ f, spinCliffCoeff P x₀ b f (T y) • spinCliffordMask P x₀ b f) = T y :=
        chiralCliffordMaskBasis_sum_repr hD x₀ b.orthonormal (T y)
      have hTw : (T y) w =
          ∑ f, spinCliffCoeff P x₀ b f (T y) • spinCliffordMask P x₀ b f w := by
        calc (T y) w =
              (∑ f, spinCliffCoeff P x₀ b f (T y) • spinCliffordMask P x₀ b f) w := by
                rw [hT']
          _ = ∑ f, spinCliffCoeff P x₀ b f (T y) • spinCliffordMask P x₀ b f w := by simp
      have hsumR : (∑ f : Fin (4 * (k + 1)) → Bool,
          ((spinCliffCoeff P x₀ b f (T y)).re •
              (spinCliffordMask P x₀ b f).restrictScalars ℝ +
            (spinCliffCoeff P x₀ b f (T y)).im •
              (Complex.I • spinCliffordMask P x₀ b f).restrictScalars ℝ)) w =
          ∑ f : Fin (4 * (k + 1)) → Bool,
            ((spinCliffCoeff P x₀ b f (T y)).re • spinCliffordMask P x₀ b f w +
              (spinCliffCoeff P x₀ b f (T y)).im •
                (Complex.I • spinCliffordMask P x₀ b f w)) := by simp
      change (T y) w = _
      rw [hTw, hsumR]
      exact Finset.sum_congr rfl fun f _ ↦ complex_smul_decomp _ _
    rw [heq]
    refine ContDiffOn.sum fun f _ ↦ ?_
    exact ((Complex.reCLM.contDiff.comp_contDiffOn (hf f)).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn (hf f)).smul contDiffOn_const)

private lemma fderiv_restrictScalars_comm_I {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] [ContinuousSMul ℂ W]
    (T : V → (W →L[ℂ] W)) (y v : V) (w : W) :
    fderiv ℝ (fun z ↦ (T z).restrictScalars ℝ) y v (Complex.I • w) =
      Complex.I • fderiv ℝ (fun z ↦ (T z).restrictScalars ℝ) y v w := by
  let TR : V → (W →L[ℝ] W) := fun z ↦ (T z).restrictScalars ℝ
  by_cases hdiff : DifferentiableAt ℝ TR y
  · let Iop : W →L[ℝ] W := Complex.smulIEquiv W
    let postI : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.compL ℝ W W W Iop
    let preI : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ W W W).flip Iop
    have hcomp_eq : (fun z ↦ preI (TR z)) = (fun z ↦ postI (TR z)) := by
      refine funext fun z ↦ ContinuousLinearMap.ext fun w' ↦ ?_
      dsimp only [preI, postI, Iop]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
      exact map_smul (T z) Complex.I w'
    have h1 := (preI.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    have h2 := (postI.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    have heq := congrArg (fun L : V →L[ℝ] (W →L[ℝ] W) ↦ L v w)
      ((h1.symm.trans (congrFun (congrArg (fderiv ℝ) hcomp_eq) y)).trans h2)
    simpa [preI, postI, Iop, Complex.smulIEquiv_apply] using heq
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

/-- Fréchet derivative of a `ℂ`-linear endomorphism field `T : V → (SpinSpace P x₀ →L[ℂ]
SpinSpace P x₀)`. -/
def spinCLMDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpinHermitianPair hD) (x₀ : M)
    (T : V → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)) (y v : V) :
    SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
  let d := fderiv ℝ (fun z ↦ (T z).restrictScalars ℝ) y v
  { toLinearMap :=
      { toFun := d
        map_add' := d.map_add
        map_smul' := fun c w ↦ by
          rw [complex_smul_decomp c w, map_add, map_smul, map_smul,
            fderiv_restrictScalars_comm_I T y v w, ← complex_smul_decomp]
          rfl }
    cont := d.continuous }

@[simp]
theorem spinCLMDeriv_restrictScalars {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpinHermitianPair hD) (x₀ : M)
    (T : V → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)) (y v : V) :
    (spinCLMDeriv P x₀ T y v).restrictScalars ℝ =
      fderiv ℝ (fun z ↦ (T z).restrictScalars ℝ) y v := rfl

theorem spinCLMDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpinHermitianPair hD) (x₀ : M)
    {T : V → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)} {y : V}
    (hT : DifferentiableAt ℝ (fun z ↦ (T z).restrictScalars ℝ) y)
    (v : V) (w : SpinSpace P x₀) :
    spinCLMDeriv P x₀ T y v w = fderiv ℝ (fun z ↦ T z w) y v := by
  let ev : (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) →L[ℝ] SpinSpace P x₀ :=
    ContinuousLinearMap.apply ℝ (SpinSpace P x₀) w
  have hfn : (ev ∘ fun z ↦ (T z).restrictScalars ℝ) = fun z ↦ T z w := rfl
  have hev := (ev.hasFDerivAt.comp y hT.hasFDerivAt).fderiv
  rw [hfn] at hev
  have := congrArg (fun φ : V →L[ℝ] SpinSpace P x₀ ↦ φ v) hev
  simpa [spinCLMDeriv, ev] using this.symm

theorem contDiffOn_spinCLMDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpinHermitianPair hD) (x₀ : M)
    {T : V → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)} {s : Set V} (hs : IsOpen s)
    (hT : ContDiffOn ℝ ∞ (fun z ↦ (T z).restrictScalars ℝ) s)
    {v : V → V} (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun z ↦ (spinCLMDeriv P x₀ T z (v z)).restrictScalars ℝ) s :=
  (hT.fderiv_of_isOpen hs (by simp)).clm_apply hv

private lemma intervalIntegral_restrictScalars_comm_I {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] [ContinuousSMul ℂ W] [FiniteDimensional ℂ W]
    (F : ℝ → (W →L[ℂ] W)) (a b : ℝ) (w : W) :
    (∫ s in a..b, (F s).restrictScalars ℝ) (Complex.I • w) =
      Complex.I • (∫ s in a..b, (F s).restrictScalars ℝ) w := by
  let _ : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let _ : CompleteSpace (W →L[ℝ] W) := FiniteDimensional.completeSpace ℝ (W →L[ℝ] W)
  by_cases hint : IntervalIntegrable (fun s ↦ (F s).restrictScalars ℝ) volume a b
  · let Iop : W →L[ℝ] W := Complex.smulIEquiv W
    let postI : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.compL ℝ W W W Iop
    let preI : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ W W W).flip Iop
    have h1 := preI.intervalIntegral_comp_comm hint
    have h2 := postI.intervalIntegral_comp_comm hint
    have heq : (fun s ↦ preI ((F s).restrictScalars ℝ)) =
        fun s ↦ postI ((F s).restrictScalars ℝ) := by
      refine funext fun s ↦ ContinuousLinearMap.ext fun w' ↦ ?_
      dsimp only [preI, postI, Iop]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
      exact map_smul (F s) Complex.I w'
    rw [heq] at h1
    have h3 := congrArg (fun L : W →L[ℝ] W ↦ L w) (h1.symm.trans h2)
    simpa [preI, postI, Iop, Complex.smulIEquiv_apply] using h3
  · rw [intervalIntegral.integral_undef hint, zero_apply, zero_apply, smul_zero]

/-- Interval integral of a `ℂ`-linear endomorphism-valued function on `SpinSpace P x₀`. -/
def spinCLMIntegral (P : SpinHermitianPair hD) (x₀ : M)
    (F : ℝ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)) (a b : ℝ) :
    SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  let intR := ∫ s in a..b, (F s).restrictScalars ℝ
  { toLinearMap :=
      { toFun := intR
        map_add' := intR.map_add
        map_smul' := fun c w ↦ by
          rw [complex_smul_decomp c w, map_add, map_smul, map_smul,
            intervalIntegral_restrictScalars_comm_I F a b w, ← complex_smul_decomp]
          rfl }
    cont := intR.continuous }

@[simp]
theorem spinCLMIntegral_restrictScalars (P : SpinHermitianPair hD) (x₀ : M)
    (F : ℝ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)) (a b : ℝ) :
    (spinCLMIntegral P x₀ F a b).restrictScalars ℝ =
      ∫ s in a..b, (F s).restrictScalars ℝ := rfl

theorem spinCliffCoeff_spinCLMIntegral (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (f : Fin (4 * (k + 1)) → Bool)
    {F : ℝ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)} {a c : ℝ}
    (hF : IntervalIntegrable (fun s ↦ (F s).restrictScalars ℝ) volume a c) :
    spinCliffCoeff P x₀ b f (spinCLMIntegral P x₀ F a c) =
      ∫ s in a..c, spinCliffCoeff P x₀ b f (F s) := by
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
    Module.Finite.trans ℂ (SpinSpace P x₀)
  let _ : CompleteSpace (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    FiniteDimensional.completeSpace ℝ (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀)
  rw [← spinCliffCoeffCLM_apply P x₀ b f (spinCLMIntegral P x₀ F a c),
    spinCLMIntegral_restrictScalars,
    ← (spinCliffCoeffCLM P x₀ b f).intervalIntegral_comp_comm hF]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact spinCliffCoeffCLM_apply P x₀ b f (F s)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Normal-coordinate formula for `roughLaplacian`:
`roughLaplacian cov lc σ q = -∑ i j, g^{ij}(y) • ∇²σ(q)(∂_i, ∂_j)`. -/
theorem roughLaplacian_eq_sum_normalInvMetricMatrix [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞]
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (σ : Π z : M, V z) {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hy : y ∈ Metric.ball 0 r) :
    let q := normalMap I M x₀ e y
    let X : Fin (4 * (k + 1)) → TangentSpace I q :=
      fun i ↦ normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) q
    cov.roughLaplacian covT σ q =
      -∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        normalInvMetricMatrix I M x₀ e y i j •
          cov.secondCovariantDerivative covT σ q (X i) (X j) := by
  intro q X
  have hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r := by
    rw [show q = riemannianExp I M x₀ (e.repr.symm y) from
      normalMap_eq_riemannianExp_repr_symm ..]
    exact mem_image_of_mem _ (by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy)
  have hli : LinearIndependent ℝ X :=
    h.linearIndependent_normalCoordinateField e.orthonormal.linearIndependent hq
  have hspan : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    have hcard : Module.finrank ℝ (TangentSpace I q) = 4 * (k + 1) := by
      change Module.finrank ℝ E = 4 * (k + 1)
      rw [show Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I x₀) from rfl,
        Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]
    rw [Fintype.card_fin, hcard]
  let B : Module.Basis (Fin (4 * (k + 1))) ℝ (TangentSpace I q) := Module.Basis.mk hli hspan.ge
  have hB : ⇑B = X := funext fun i ↦ Module.Basis.mk_apply hli hspan.ge i
  have hgram : Matrix.gram ℝ B = normalMetricMatrix I M x₀ e y := by
    ext i j
    rw [Matrix.gram_apply, hB]
    dsimp only [X, q]
    rw [normalCoordinateField_normalMap h e hy i, normalCoordinateField_normalMap h e hy j,
      normalMetricMatrix_apply]
  have hinv : (Matrix.gram ℝ B)⁻¹ = normalInvMetricMatrix I M x₀ e y :=
    Matrix.inv_eq_left_inv (hgram ▸ normalInvMetricMatrix_mul_normalMetricMatrix h e hy)
  let _ : FiniteDimensional ℝ (V q) := VectorBundle.finiteDimensional ℝ F V q
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [inner_neg_right]
  let Bw : TangentSpace I q →ₗ[ℝ] TangentSpace I q →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪w, cov.secondCovariantDerivative covT σ q u v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun c v ↦ by simp [map_smul, real_inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp [map_add, inner_add_right]
      map_smul' := fun c u ↦ by
        ext v
        simp [map_smul, real_inner_smul_right] }
  let bq := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hlhs : ⟪w, cov.roughLaplacian covT σ q⟫_ℝ = -TauCeti.bilinFormTrace Bw := by
    rw [cov.roughLaplacian_eq_sum covT σ q bq, inner_neg_right, inner_sum,
      TauCeti.bilinFormTrace_eq_sum _ bq]
    rfl
  rw [hlhs, TauCeti.bilinFormTrace_eq_sum_inv_gram Bw B, hinv, hB]
  congr 1
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Bw, real_inner_smul_right]

/-- Synchronous-gauge covariant derivative along the `i`-th normal coordinate direction
on `SpinSpace P x₀ →L[ℂ] SpinSpace P x₀`-valued maps on `TangentSpace I x₀`. -/
def spinSyncCovDeriv [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1)))
    (T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (v : TangentSpace I x₀) : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
  spinCLMDeriv P x₀ T v (b i) +
    spinSynchronousConnForm P S h hcov_ball b i (b.repr v) * T v

theorem spinSyncCovDeriv_def [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1)))
    (T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (v : TangentSpace I x₀) :
    spinSyncCovDeriv P S h hcov_ball b i T v =
      spinCLMDeriv P x₀ T v (b i) +
        spinSynchronousConnForm P S h hcov_ball b i (b.repr v) * T v := rfl

theorem contDiffOn_spinSyncCovDeriv [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (i : Fin (4 * (k + 1)))
    {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r)) :
    ContDiffOn ℝ ∞
      (fun v ↦ (spinSyncCovDeriv P S h hcov_ball b i T v).restrictScalars ℝ)
      (Metric.ball 0 r) := by
  have h1 : ContDiffOn ℝ ∞ (fun v ↦ (spinCLMDeriv P x₀ T v (b i)).restrictScalars ℝ)
      (Metric.ball 0 r) :=
    contDiffOn_spinCLMDeriv P x₀ Metric.isOpen_ball hT contDiffOn_const
  have hΓ : ContDiffOn ℝ ∞
      (fun v ↦ (spinSynchronousConnForm P S h hcov_ball b i (b.repr v)).restrictScalars ℝ)
      (Metric.ball 0 r) := by
    refine (contDiffOn_spinSynchronousConnForm P S h hcov_ball b i).comp
      b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ ?_
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hmul : ContDiffOn ℝ ∞
      (fun v ↦ (spinSynchronousConnForm P S h hcov_ball b i (b.repr v) * T v).restrictScalars ℝ)
      (Metric.ball 0 r) := by
    let compCLM :=
      ContinuousLinearMap.compL ℝ (SpinSpace P x₀) (SpinSpace P x₀) (SpinSpace P x₀)
    have hcomp :
        (fun v ↦
            (spinSynchronousConnForm P S h hcov_ball b i (b.repr v) * T v).restrictScalars ℝ) =
          fun v ↦ compCLM
            ((spinSynchronousConnForm P S h hcov_ball b i (b.repr v)).restrictScalars ℝ)
            ((T v).restrictScalars ℝ) := by ext v w; rfl
    rw [hcomp]
    exact ((contDiffOn_const (c := compCLM)).clm_apply hΓ).clm_apply hT
  exact h1.add hmul

private lemma spinSyncCovDeriv_pullback [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r))
    (w₀ : SpinSpace P x₀)
    {σ : Π z : M, SpinSpace P z}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ z))
      (riemannianExp I M x₀ '' Metric.ball 0 r))
    (hσ_eq : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) r,
      (spinParallel P S x₀ (∑ j, z j • b j)).symm (σ (normalMap I M x₀ b z)) =
        T (b.repr.symm z) w₀)
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r)
    (i : Fin (4 * (k + 1))) :
    (spinParallel P S x₀ (∑ j, y j • b j)).symm
        (spinCov P S σ (normalMap I M x₀ b y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (normalMap I M x₀ b y))) =
      spinSyncCovDeriv P S h hcov_ball b i T (b.repr.symm y) w₀ := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  have hp := synchronousConnForm_cov_pullback (spinCov P S) (isMetricCompatible_spinCov P S)
    h hcov_ball b hσ hy i
  dsimp only at hp
  have hs_ev :
      (fun z : EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S)
          x₀ (∑ j, z j • b j)).symm (σ (normalMap I M x₀ b z))) =ᶠ[𝓝 y]
      fun z ↦ T (b.repr.symm z) w₀ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ hσ_eq z hz
  have hvy : b.repr.symm y ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  have hT_diff : DifferentiableAt ℝ (fun v ↦ (T v).restrictScalars ℝ) (b.repr.symm y) :=
    ((hT.differentiableOn (by simp)) _ hvy).differentiableAt (Metric.isOpen_ball.mem_nhds hvy)
  have hTw_diff : DifferentiableAt ℝ (fun v ↦ T v w₀) (b.repr.symm y) :=
    (ContinuousLinearMap.apply ℝ (SpinSpace P x₀) w₀).differentiableAt.comp _ hT_diff
  have hcomp := (hTw_diff.hasFDerivAt.comp y
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hb_single :
      (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (EuclideanSpace.single i (1 : ℝ)) = b i :=
    b.repr_symm_single i
  have hfd : fderiv ℝ (fun z ↦ T (b.repr.symm z) w₀) y (EuclideanSpace.single i (1 : ℝ)) =
      spinCLMDeriv P x₀ T (b.repr.symm y) (b i) w₀ := by
    change
      fderiv ℝ ((fun v ↦ T v w₀) ∘ b.repr.symm) y (EuclideanSpace.single i (1 : ℝ)) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hb_single,
      spinCLMDeriv_apply P x₀ hT_diff (b i) w₀]
  change (spinParallel P S x₀ (∑ j, y j • b j)).symm _ = _ +
    synchronousConnForm (spinCov P S) (isMetricCompatible_spinCov P S) x₀ r b i y
      ((spinParallel P S x₀ (∑ j, y j • b j)).symm (σ (normalMap I M x₀ b y))) at hp
  rw [hs_ev.fderiv_eq, hσ_eq y hy, hfd,
    ← spinSynchronousConnForm_apply P S h hcov_ball b i hy (T (b.repr.symm y) w₀)] at hp
  have hrhs : spinSyncCovDeriv P S h hcov_ball b i T (b.repr.symm y) w₀ =
      spinCLMDeriv P x₀ T (b.repr.symm y) (b i) w₀ +
        spinSynchronousConnForm P S h hcov_ball b i y (T (b.repr.symm y) w₀) := by
    simp only [spinSyncCovDeriv_def, add_apply, mul_apply_eq_comp,
      LinearIsometryEquiv.apply_symm_apply]
  exact hp.trans hrhs.symm

/-- Conjugated spin Laplacian endomorphism operator on
`T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)`. -/
def spinConjLaplacianEnd [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (v : TangentSpace I x₀) : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ :=
  let y := b.repr v
  let q := riemannianExp I M x₀ v
  let jSqrt : TangentSpace I x₀ → ℝ := fun w ↦
    Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) w)
  let S₀ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :=
    fun w ↦ (jSqrt w)⁻¹ • T w
  let D := spinSyncCovDeriv P S h hcov_ball b
  jSqrt v •
    (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        normalInvMetricMatrix I M x₀ b y i j •
          (D i (D j S₀) v -
            ∑ c : Fin (4 * (k + 1)),
              normalChristoffel I M x₀ (Metric.ball 0 r) b i j c y • D c S₀ v)) +
      ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature q) • S₀ v)

theorem spinConjLaplacianEnd_def [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀))
    (v : TangentSpace I x₀) :
    spinConjLaplacianEnd P S h hcov_ball b T v =
      Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) v) •
        (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
            normalInvMetricMatrix I M x₀ b (b.repr v) i j •
              (spinSyncCovDeriv P S h hcov_ball b i
                  (spinSyncCovDeriv P S h hcov_ball b j
                    (fun w ↦ (Real.sqrt (riemannianJacobian (I := I) b.toBasis
                      (riemannianExp I M x₀) w))⁻¹ • T w)) v -
                ∑ c : Fin (4 * (k + 1)),
                  normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v) •
                    spinSyncCovDeriv P S h hcov_ball b c
                      (fun w ↦ (Real.sqrt (riemannianJacobian (I := I) b.toBasis
                        (riemannianExp I M x₀) w))⁻¹ • T w) v)) +
          ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
            (riemannianExp I M x₀ v)) •
            ((Real.sqrt (riemannianJacobian (I := I) b.toBasis
              (riemannianExp I M x₀) v))⁻¹ • T v)) := rfl

theorem contDiffOn_spinConjLaplacianEnd [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r)) :
    ContDiffOn ℝ ∞
      (fun v ↦ (spinConjLaplacianEnd P S h hcov_ball b T v).restrictScalars ℝ)
      (Metric.ball 0 r) := by
  let jSqrt : TangentSpace I x₀ → ℝ := fun w ↦
    Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) w)
  have hjSqrt : ContDiffOn ℝ ∞ jSqrt (Metric.ball 0 r) := contDiffOn_jSqrt h b
  have hψ : ContDiffOn ℝ ∞ (fun w ↦ (jSqrt w)⁻¹) (Metric.ball 0 r) := fun v hv ↦
    (hjSqrt v hv).inv (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b hv)).ne'
  let S₀ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :=
    fun w ↦ (jSqrt w)⁻¹ • T w
  have hS₀ : ContDiffOn ℝ ∞ (fun w ↦ (S₀ w).restrictScalars ℝ) (Metric.ball 0 r) := hψ.smul hT
  have hD : ∀ c, ContDiffOn ℝ ∞
      (fun w ↦ (spinSyncCovDeriv P S h hcov_ball b c S₀ w).restrictScalars ℝ)
      (Metric.ball 0 r) := fun c ↦ contDiffOn_spinSyncCovDeriv P S h hcov_ball b c hS₀
  have hDD : ∀ i j, ContDiffOn ℝ ∞
      (fun w ↦ (spinSyncCovDeriv P S h hcov_ball b i
        (spinSyncCovDeriv P S h hcov_ball b j S₀) w).restrictScalars ℝ) (Metric.ball 0 r) :=
    fun i j ↦ contDiffOn_spinSyncCovDeriv P S h hcov_ball b i (hD j)
  have hGinv : ∀ i j, ContDiffOn ℝ ∞
      (fun w ↦ normalInvMetricMatrix I M x₀ b (b.repr w) i j) (Metric.ball 0 r) := fun i j ↦
    (contDiffOn_normalInvMetricMatrix_entry h b i j).comp
      b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hChr : ∀ i j c, ContDiffOn ℝ ∞
      (fun w ↦ normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr w))
      (Metric.ball 0 r) := fun i j c ↦
    (contDiffOn_normalChristoffel h b i j c).comp
      b.repr.toContinuousLinearEquiv.contDiff.contDiffOn fun v hv ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hscal : ContDiffOn ℝ ∞
      (fun w ↦ (1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
        (riemannianExp I M x₀ w)) (Metric.ball 0 r) := by
    refine contDiffOn_const.mul ?_
    rw [← contMDiffOn_iff_contDiffOn]
    exact (leviCivitaConnection I M).contMDiff_scalarCurvature.comp_contMDiffOn
      ((contMDiffOn_riemannianExp x₀).mono h.subset_expDomain)
  have hmain : ContDiffOn ℝ ∞ (fun v ↦
      (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
          normalInvMetricMatrix I M x₀ b (b.repr v) i j •
            ((spinSyncCovDeriv P S h hcov_ball b i
              (spinSyncCovDeriv P S h hcov_ball b j S₀) v).restrictScalars ℝ -
              ∑ c : Fin (4 * (k + 1)),
                normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v) •
                  (spinSyncCovDeriv P S h hcov_ball b c S₀ v).restrictScalars ℝ)) +
        ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
          (riemannianExp I M x₀ v)) • (S₀ v).restrictScalars ℝ)) (Metric.ball 0 r) := by
    refine (ContDiffOn.neg (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_)).add
      (hscal.smul hS₀)
    exact (hGinv i j).smul ((hDD i j).sub (ContDiffOn.sum fun c _ ↦ (hChr i j c).smul (hD c)))
  have heq : (fun v ↦ (spinConjLaplacianEnd P S h hcov_ball b T v).restrictScalars ℝ) =
      fun v ↦ jSqrt v •
        (-(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
            normalInvMetricMatrix I M x₀ b (b.repr v) i j •
              ((spinSyncCovDeriv P S h hcov_ball b i
                (spinSyncCovDeriv P S h hcov_ball b j S₀) v).restrictScalars ℝ -
                ∑ c : Fin (4 * (k + 1)),
                  normalChristoffel I M x₀ (Metric.ball 0 r) b i j c (b.repr v) •
                    (spinSyncCovDeriv P S h hcov_ball b c S₀ v).restrictScalars ℝ)) +
          ((1 / 4 : ℝ) * (leviCivitaConnection I M).scalarCurvature
            (riemannianExp I M x₀ v)) • (S₀ v).restrictScalars ℝ) := by
    ext v w
    simp [spinConjLaplacianEnd_def, jSqrt, S₀]
  rw [heq]
  exact hjSqrt.smul hmain

/-- On `Metric.ball 0 r`, `spinConjLaplacianEnd` computes `spinConjLaplacian` pointwise. -/
theorem spinConjLaplacianEnd_apply [I.Boundaryless] (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    {T : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)}
    (hT : ContDiffOn ℝ ∞ (fun v ↦ (T v).restrictScalars ℝ) (Metric.ball 0 r))
    (w₀ : SpinSpace P x₀) {v : TangentSpace I x₀} (hv : v ∈ Metric.ball 0 r) :
    spinConjLaplacianEnd P S h hcov_ball b T v w₀ =
      spinConjLaplacian P S x₀ r b (fun z ↦ T (b.repr.symm z) w₀) (b.repr v) := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let lc := leviCivitaConnection I M
  let V := riemannianExp I M x₀ '' Metric.ball (0 : TangentSpace I x₀) r
  have hV : IsOpen V := h.isOpen_image
  let y := b.repr v
  have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) r := by
    simpa only [y, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  have hv_sum : (∑ j, y j • b j) = v := b.sum_repr_symm y |>.trans (b.repr.symm_apply_apply v)
  let q := riemannianExp I M x₀ v
  have hqv : normalMap I M x₀ b y = q := by
    rw [normalMap_eq_riemannianExp_repr_symm]; dsimp only [y, q]; rw [b.repr.symm_apply_apply]
  have hqV : q ∈ V := ⟨v, hv, rfl⟩
  let jSqrt : TangentSpace I x₀ → ℝ := fun w ↦
    Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) w)
  have hjSqrt_cd : ContDiffOn ℝ ∞ jSqrt (Metric.ball 0 r) := contDiffOn_jSqrt h b
  have hψ_cd : ContDiffOn ℝ ∞ (fun w ↦ (jSqrt w)⁻¹) (Metric.ball 0 r) := fun w hw ↦
    (hjSqrt_cd w hw).inv (Real.sqrt_pos.mpr (riemannianJacobian_riemannianExp_pos h b hw)).ne'
  let S₀ : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :=
    fun w ↦ (jSqrt w)⁻¹ • T w
  have hS₀_cd : ContDiffOn ℝ ∞ (fun w ↦ (S₀ w).restrictScalars ℝ) (Metric.ball 0 r) :=
    hψ_cd.smul hT
  let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun z ↦ b.repr (riemannianLog I M x₀ (Metric.ball 0 r) z)
  let u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀ := fun z ↦ T (b.repr.symm z) w₀
  have hu_cd : ContDiffOn ℝ ∞ u (Metric.ball 0 r) := by
    have h1 : ContDiffOn ℝ ∞
        (fun z ↦ (T (b.repr.symm z)).restrictScalars ℝ) (Metric.ball 0 r) :=
      hT.comp b.repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun z hz ↦ by
        simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
    exact (ContinuousLinearMap.apply ℝ (SpinSpace P x₀) w₀).contDiff.comp_contDiffOn h1
  let σ : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r (u (logE z)) z
  have hlogE_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞ logE V :=
    b.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog
  have hlogE_mem : ∀ z ∈ V, logE z ∈ Metric.ball 0 r := fun z hz ↦ by
    simpa only [logE, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
      riemannianLog_mem hz
  have hψM_cd : ContMDiffOn I 𝓘(ℝ) ∞ (normalVolInvSqrt x₀ (Metric.ball 0 r) b) V :=
    TauCeti.contMDiffOn_normalVolInvSqrt h b
  have hσ_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ z)) V := by
    let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
      VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x₀
    let b₀ := stdOrthonormalBasis ℝ (SpinSpace P x₀)
    let d := Module.finrank ℝ (SpinSpace P x₀)
    have hpar_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
            (u (logE z)) z)) V := by
      have hsum_cd : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
            (∑ a : Fin d, ⟪b₀ a, u (logE z)⟫_ℝ •
              radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
                (b₀ a) z)) V := by
        refine ContMDiffOn.sum_section fun a _ z hz ↦ ?_
        have h_cd : ContMDiffOn I 𝓘(ℝ, SpinSpace P x₀) ∞ (u ∘ logE) V :=
          hu_cd.contMDiffOn.comp hlogE_cd hlogE_mem
        have hc : ContMDiffWithinAt I 𝓘(ℝ) ∞ (fun w ↦ ⟪b₀ a, u (logE w)⟫_ℝ) V z :=
          ((innerSL ℝ (b₀ a)).contDiff.contMDiff.contMDiffAt).comp_contMDiffWithinAt z
            (h_cd z hz)
        exact hc.smul_section ((contMDiffOn_radialParallelBundle_section (spinCov P S)
          (isMetricCompatible_spinCov P S) h hcov_ball (b₀ a)) z hz)
      refine hsum_cd.congr fun z hz ↦ ?_
      obtain ⟨v', hv', rfl⟩ := hz; congr 1
      have hrep : u (logE (riemannianExp I M x₀ v')) =
          ∑ a : Fin d, ⟪b₀ a, u (logE (riemannianExp I M x₀ v'))⟫_ℝ • b₀ a := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr _).symm
      simp_rw [radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hv']
      conv_lhs => rw [hrep, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
    exact fun z hz ↦ (hψM_cd z hz).smul_section (hpar_cd z hz)
  have hσ_pull : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) r,
      (spinParallel P S x₀ (∑ j, z j • b j)).symm (σ (normalMap I M x₀ b z)) =
        S₀ (b.repr.symm z) w₀ := by
    intro z hz
    have hzb : b.repr.symm z ∈ Metric.ball (0 : TangentSpace I x₀) r := by
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hz
    have hlogz : logE (normalMap I M x₀ b z) = z := by
      rw [normalMap_eq_riemannianExp_repr_symm]; dsimp only [logE]
      rw [h.riemannianLog_riemannianExp hzb, b.repr.apply_symm_apply]
    have hψz : normalVolInvSqrt x₀ (Metric.ball 0 r) b (normalMap I M x₀ b z) =
        (jSqrt (b.repr.symm z))⁻¹ := by
      rw [normalMap_eq_riemannianExp_repr_symm]
      simp only [normalVolInvSqrt_def, normalVolDensity_def, jSqrt]
      rw [h.riemannianLog_riemannianExp hzb]
    have hparz := radialParallelSection_normalMap (spinCov P S)
      (isMetricCompatible_spinCov P S) h b (u (logE (normalMap I M x₀ b z))) hz
    dsimp only [σ]; simp only [normalMap_def] at hlogz hψz hparz ⊢
    change (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S)
        x₀ (∑ j, z j • b j)).symm
      (normalVolInvSqrt x₀ (Metric.ball 0 r) b (riemannianExp I M x₀ (∑ j, z j • b j)) •
        radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
          (u (logE (riemannianExp I M x₀ (∑ j, z j • b j))))
          (riemannianExp I M x₀ (∑ j, z j • b j))) = _
    rw [map_smul, hparz, LinearIsometryEquiv.symm_apply_apply, hlogz, hψz]; simp [u, S₀]
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) q).mem_iff.mp (hV.mem_nhds hqV)
  let τ : Π z : M, SpinSpace P z := fun z ↦ ρ z • σ z
  have hτ_cd : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (τ z)) := fun z ↦ by
    by_cases hz : z ∈ V
    · exact ρ.contMDiff.contMDiffAt.smul_section (hσ_cd.contMDiffAt (hV.mem_nhds hz))
    · have hnot : z ∉ tsupport (ρ : M → ℝ) := fun hm ↦ hz (hρ_supp hm)
      have hzero : ∀ᶠ w in 𝓝 z, TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) w (τ w) =
          TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) w 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        simp [τ, image_eq_zero_of_notMem_tsupport hw]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hτ_eq : ∀ᶠ z in 𝓝 q, τ z = σ z :=
    ρ.eventuallyEq_one.mono fun z hz ↦ by dsimp only [τ]; rw [hz, Pi.one_apply, one_smul]
  obtain ⟨W, hW_sub, hW_open, hqW⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hV.mem_nhds hqV) hτ_eq)
  have hlap_congr : spinLaplacianFun P S σ q = spinLaplacianFun P S τ q :=
    spinLaplacianFun_congr_of_eventuallyEq P S hW_open
      (hσ_cd.mono (hW_sub.trans Set.inter_subset_left)) hτ_cd.contMDiffOn hqW
      fun _ hz ↦ (hW_sub hz).2.symm
  have hX_cut : ∀ j : Fin (4 * (k + 1)),
      CMDiff ∞ (T% (fun z ↦ ρ z • normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z)) ∧
      (fun z ↦ ρ z • normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z) =ᶠ[𝓝 q]
        normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) := by
    intro j
    refine ⟨fun z ↦ ?_,
      ρ.eventuallyEq_one.mono fun z hz ↦ by dsimp only; rw [hz, Pi.one_apply, one_smul]⟩
    by_cases hz : z ∈ V
    · exact ρ.contMDiff.contMDiffAt.smul_section
        ((h.contMDiffOn_normalCoordinateField (b j)).contMDiffAt (hV.mem_nhds hz))
    · have hnot : z ∉ tsupport (ρ : M → ℝ) := fun hm ↦ hz (hρ_supp hm)
      have hzero : ∀ᶠ w in 𝓝 z, TotalSpace.mk' E (E := TangentSpace I) w
            (ρ w • normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) w) =
          TotalSpace.mk' E (E := TangentSpace I) w 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hcov_σ_cd : ∀ j : Fin (4 * (k + 1)),
      ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (spinCov P S σ z (normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z))) V := by
    intro j
    have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen
      (F := Fpos × Fneg) (n := (⊤ : ℕ∞)) (spinCov P S) hV
    exact (hcovOn.contMDiff hσ_cd).clm_bundle_apply (h.contMDiffOn_normalCoordinateField (b j))
  have hsec_pull : ∀ i j : Fin (4 * (k + 1)),
      (spinParallel P S x₀ v).symm
          ((spinCov P S).secondCovariantDerivative lc τ q
            (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) q)
            (normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) q)) =
        spinSyncCovDeriv P S h hcov_ball b i
            (spinSyncCovDeriv P S h hcov_ball b j S₀) v w₀ -
          ∑ c : Fin (4 * (k + 1)),
            normalChristoffel I M x₀ (Metric.ball 0 r) b i j c y •
              spinSyncCovDeriv P S h hcov_ball b c S₀ v w₀ := by
    intro i j
    let Xj_cut := fun z ↦ ρ z • normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z
    have hXjq : Xj_cut q = normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) q :=
      (hX_cut j).2.self_of_nhds
    rw [← hXjq, (spinCov P S).secondCovariantDerivative_apply lc hτ_cd q (hX_cut j).1
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) q), map_sub]
    have h1_ev : ∀ᶠ z in 𝓝 q, spinCov P S τ z (Xj_cut z) =
        spinCov P S σ z (normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z) := by
      filter_upwards [hW_open.mem_nhds hqW, (hX_cut j).2] with z hzW hXz
      have hτz_ev : ∀ᶠ w in 𝓝 z, τ w = σ w :=
        Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun _ hw ↦ (hW_sub hw).2
      have h1md := (hτ_cd z).mdifferentiableAt (by simp)
      have h2md := (hσ_cd.contMDiffAt (hV.mem_nhds (hW_sub hzW).1)).mdifferentiableAt (by simp)
      dsimp only [Xj_cut] at *; rw [(spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        h1md h2md Filter.univ_mem hτz_ev, hXz]
    have hcov_τ_cd : ContMDiff I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (spinCov P S τ z (Xj_cut z))) :=
      (spinCov P S).contMDiff_apply (hX_cut j).1 hτ_cd
    have hterm1 : (spinParallel P S x₀ v).symm
          (spinCov P S (fun z ↦ spinCov P S τ z (Xj_cut z)) q
            (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) q)) =
        spinSyncCovDeriv P S h hcov_ball b i
          (spinSyncCovDeriv P S h hcov_ball b j S₀) v w₀ := by
      have hcov_md1 := (hcov_τ_cd q).mdifferentiableAt (by simp)
      have hcov_md2 := ((hcov_σ_cd j).contMDiffAt (hV.mem_nhds hqV)).mdifferentiableAt (by simp)
      rw [(spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hcov_md1 hcov_md2 Filter.univ_mem h1_ev]
      have hpull2 := spinSyncCovDeriv_pullback P S h hcov_ball b (hD := hD)
        (contDiffOn_spinSyncCovDeriv P S h hcov_ball b j hS₀_cd) w₀ (hcov_σ_cd j)
        (fun z hz ↦ spinSyncCovDeriv_pullback P S h hcov_ball b hS₀_cd w₀ hσ_cd hσ_pull hz j) hy i
      simp only [normalMap_def] at hpull2; rw [b.repr.symm_apply_apply] at hpull2
      change (fun u : TangentSpace I x₀ ↦ (spinParallel P S x₀ u).symm
        (spinCov P S
          (fun z ↦ spinCov P S σ z (normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) z))
          (riemannianExp I M x₀ u)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) (riemannianExp I M x₀ u))) =
        spinSyncCovDeriv P S h hcov_ball b i
          (spinSyncCovDeriv P S h hcov_ball b j S₀) v w₀) (∑ j, y j • b j) at hpull2
      rwa [hv_sum] at hpull2
    have hterm2 : (spinParallel P S x₀ v).symm (spinCov P S τ q (lc Xj_cut q
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) q))) =
        ∑ c : Fin (4 * (k + 1)), normalChristoffel I M x₀ (Metric.ball 0 r) b i j c y •
            spinSyncCovDeriv P S h hcov_ball b c S₀ v w₀ := by
      have hτ_md := (hτ_cd q).mdifferentiableAt (by simp)
      have hσ_md := (hσ_cd.contMDiffAt (hV.mem_nhds hqV)).mdifferentiableAt (by simp)
      rw [(spinCov P S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hτ_md hσ_md Filter.univ_mem hτ_eq]
      have hX_md1 := ((hX_cut j).1 q).mdifferentiableAt (by simp)
      have hX_md2 := ((h.contMDiffOn_normalCoordinateField (b j)).contMDiffAt
        (hV.mem_nhds hqV)).mdifferentiableAt (by simp)
      have hlc := leviCivitaConnection_normalCoordinateField_eq_sum_normalChristoffel h b hy i j
      rw [hqv] at hlc; rw [lc.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hX_md1 hX_md2 Filter.univ_mem (hX_cut j).2, hlc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, map_smul]; congr 1
      have hpc := spinSyncCovDeriv_pullback P S h hcov_ball b hS₀_cd w₀ hσ_cd hσ_pull hy c
      simp only [normalMap_def] at hpc; rw [b.repr.symm_apply_apply] at hpc
      change (fun u : TangentSpace I x₀ ↦ (spinParallel P S x₀ u).symm
        (spinCov P S σ (riemannianExp I M x₀ u)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (b c) (riemannianExp I M x₀ u))) =
        spinSyncCovDeriv P S h hcov_ball b c S₀ v w₀) (∑ j, y j • b j) at hpc
      rwa [hv_sum] at hpc
    rw [hterm1, hterm2]
  have hrough : (spinParallel P S x₀ v).symm ((spinCov P S).roughLaplacian lc τ q) =
      -(∑ i : Fin (4 * (k + 1)), ∑ j : Fin (4 * (k + 1)),
        normalInvMetricMatrix I M x₀ b y i j •
          (spinSyncCovDeriv P S h hcov_ball b i (spinSyncCovDeriv P S h hcov_ball b j S₀) v w₀ -
            ∑ c : Fin (4 * (k + 1)), normalChristoffel I M x₀ (Metric.ball 0 r) b i j c y •
                spinSyncCovDeriv P S h hcov_ball b c S₀ v w₀)) := by
    have hrl := roughLaplacian_eq_sum_normalInvMetricMatrix (spinCov P S) lc h b τ hy
    rw [hqv] at hrl; rw [hrl]
    change (spinParallel P S x₀ v).symm (-∑ i, ∑ j, normalInvMetricMatrix I M x₀ b y i j •
      (spinCov P S).secondCovariantDerivative lc τ q
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b i) q)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (b j) q)) = _
    rw [map_neg, map_sum]; refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hsec_pull i j]
  have hτq : (spinParallel P S x₀ v).symm (τ q) = S₀ v w₀ := by
    rw [hτ_eq.self_of_nhds]; have hq0 := hσ_pull y hy
    simp only [normalMap_def] at hq0; rw [b.repr.symm_apply_apply] at hq0
    change (fun u : TangentSpace I x₀ ↦
      (spinParallel P S x₀ u).symm (σ (riemannianExp I M x₀ u)) = S₀ v w₀) (∑ j, y j • b j) at hq0
    rwa [hv_sum] at hq0
  have hconj_eq : spinConjLaplacian P S x₀ r b u y =
      jSqrt v • (spinParallel P S x₀ v).symm (spinLaplacianFun P S σ q) := by
    change (fun u : TangentSpace I x₀ ↦
      Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M x₀) u) •
        (spinParallel P S x₀ u).symm (spinLaplacianFun P S σ (riemannianExp I M x₀ u)))
      (∑ j, y j • b j) = _
    rw [hv_sum]
  rw [hconj_eq, hlap_congr, spinLaplacianFun_eq_roughLaplacian_add P S hτ_cd q,
    map_add, map_smul, hrough, hτq]
  simp only [spinConjLaplacianEnd_def, jSqrt, S₀, y, q, smul_apply, add_apply, neg_apply,
    sub_apply, sum_apply]

end TraceAndEndomorphismCalculus

end IndexTheory
