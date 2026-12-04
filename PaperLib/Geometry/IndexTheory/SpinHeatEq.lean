/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinParametrix

/-!
# Exact Heat Equation for the Chiral Spin Heat Parametrix

Establishes linearity and locality of `spinLaplacianFun`, linearity and congruence of
`spinConjLaplacian`, and the exact pointwise heat equation
`(∂_t + D²) spinParametrix C N t x y v_y = spinParametrixRemainder C N t x y v_y`
for all `t > 0` on a closed oriented smooth Riemannian `4(k + 1)`-manifold.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset Module Set TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat Topology

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCov isMetricCompatible_spinCov
  spinLaplacianFun spinLaplacianFun_congr_of_eventuallyEq spinLaplacianFun_eq_roughLaplacian_add)

private lemma mem_ball_sum_repr_symm_tangent {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {k : ℕ} {x₀ : M} {r : ℝ}
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r) :
    ∑ j, y j • b j ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r := by
  have hsum : (∑ j, y j • b j) = b.repr.symm y := by simpa using b.sum_repr_symm y
  rw [hsum, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  simpa [Metric.mem_ball, dist_zero_right] using hy

private lemma riemannianExp_sum_mem_image {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {k : ℕ} {x₀ : M} {r : ℝ}
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r) :
    riemannianExp 𝓘(ℝ, E) M x₀ (∑ j, y j • b j) ∈
      riemannianExp 𝓘(ℝ, E) M x₀ '' Metric.ball 0 r :=
  ⟨∑ j, y j • b j, mem_ball_sum_repr_symm_tangent b hy, rfl⟩

/-! ### 1. Linearity and locality of `spinLaplacianFun` -/

section SpinLaplacianProps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

@[simp]
theorem spinLaplacianFun_zero (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (x : M) :
    spinLaplacianFun P S (0 : Π y : M, SpinSpace P y) x = 0 := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have h0 : IsSmoothSpinor P ∞ (0 : Π y : M, SpinSpace P y) :=
    contMDiff_zeroSection _ _
  rw [spinLaplacianFun_eq_roughLaplacian_add P S h0 x,
    (spinCov P S).roughLaplacian_zero (leviCivitaConnection 𝓘(ℝ, E) M) x,
    Pi.zero_apply, smul_zero, add_zero]

theorem spinLaplacianFun_eq_zero_of_eventuallyEq_zero (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {σ : Π y : M, SpinSpace P y}
    {U : Set M} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y)) U)
    {x : M} (hx : x ∈ U) (h : ∀ y ∈ U, σ y = 0) :
    spinLaplacianFun P S σ x = 0 := by
  have h0 : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y : M ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
        ((0 : Π z : M, SpinSpace P z) y)) U :=
    (contMDiff_zeroSection _ _).contMDiffOn
  rw [spinLaplacianFun_congr_of_eventuallyEq P S hU hσ h0 hx h, spinLaplacianFun_zero]

theorem spinLaplacianFun_add (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π y : M, SpinSpace P y}
    (hσ₁ : IsSmoothSpinor P ∞ σ₁) (hσ₂ : IsSmoothSpinor P ∞ σ₂) (x : M) :
    spinLaplacianFun P S (fun y ↦ σ₁ y + σ₂ y) x =
      spinLaplacianFun P S σ₁ x + spinLaplacianFun P S σ₂ x := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have h12 : IsSmoothSpinor P ∞ (σ₁ + σ₂) := fun y ↦ (hσ₁ y).add_section (hσ₂ y)
  change spinLaplacianFun P S (σ₁ + σ₂) x = _
  rw [spinLaplacianFun_eq_roughLaplacian_add P S h12 x,
    spinLaplacianFun_eq_roughLaplacian_add P S hσ₁ x,
    spinLaplacianFun_eq_roughLaplacian_add P S hσ₂ x,
    (spinCov P S).roughLaplacian_add (leviCivitaConnection 𝓘(ℝ, E) M) hσ₁ hσ₂ x,
    Pi.add_apply, smul_add]
  abel

theorem spinLaplacianFun_smul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π y : M, SpinSpace P y} (hσ : IsSmoothSpinor P ∞ σ) (c : ℝ) (x : M) :
    spinLaplacianFun P S (fun y ↦ c • σ y) x = c • spinLaplacianFun P S σ x := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  have hc : IsSmoothSpinor P ∞ (c • σ) := fun y ↦
    (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := c)).smul_section (hσ y)
  change spinLaplacianFun P S (c • σ) x = _
  rw [spinLaplacianFun_eq_roughLaplacian_add P S hc x,
    spinLaplacianFun_eq_roughLaplacian_add P S hσ x,
    (spinCov P S).roughLaplacian_const_smul (leviCivitaConnection 𝓘(ℝ, E) M) c x,
    Pi.smul_apply, smul_add, smul_comm]

theorem spinLaplacianFun_sum {ι : Type*} (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) (s : Finset ι)
    (σ : ι → Π y : M, SpinSpace P y) (hσ : ∀ i ∈ s, IsSmoothSpinor P ∞ (σ i)) (x : M) :
    spinLaplacianFun P S (fun y ↦ ∑ i ∈ s, σ i y) x =
      ∑ i ∈ s, spinLaplacianFun P S (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact spinLaplacianFun_zero P S x
  | insert a s ha ih =>
    have hEq : (fun y ↦ ∑ i ∈ insert a s, σ i y) = fun y ↦ σ a y + ∑ i ∈ s, σ i y :=
      funext fun y ↦ Finset.sum_insert ha
    have hsum_sm : IsSmoothSpinor P ∞ (fun y ↦ ∑ i ∈ s, σ i y) := fun y ↦ by
      have hsub : (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
            (∑ i ∈ s, σ i z)) =
          fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
            ((∑ i ∈ s, σ i) z) := by
        funext z; simp
      exact ContMDiffAt.sum_section fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi) y
    rw [hEq, Finset.sum_insert ha,
      spinLaplacianFun_add P S (hσ a (Finset.mem_insert_self a s)) hsum_sm x,
      ih fun i hi ↦ hσ i (Finset.mem_insert_of_mem hi)]

end SpinLaplacianProps

/-! ### 2. Linearity and congruence of `spinConjLaplacian` -/

section SpinConjLaplacianProps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

private theorem contMDiffOn_spinConjSection (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain 𝓘(ℝ, E) M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r,
        HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 r)) :
    let V := riemannianExp 𝓘(ℝ, E) M x₀ '' Metric.ball 0 r
    let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
      fun z ↦ b.repr (riemannianLog 𝓘(ℝ, E) M x₀ (Metric.ball 0 r) z)
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
            (u (logE z)) z)) V := by
  intro V logE
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x₀
  let b₀ := stdOrthonormalBasis ℝ (SpinSpace P x₀)
  let d := Module.finrank ℝ (SpinSpace P x₀)
  have hlogE_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1)))) ∞ logE V :=
    b.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      h.contMDiffOn_riemannianLog
  have hlogE_mem : ∀ z ∈ V, logE z ∈ Metric.ball 0 r := fun z hz ↦ by
    simpa only [logE, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
      riemannianLog_mem hz
  have hpar_cd : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
        (radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
          (u (logE z)) z)) V := by
    have hsum_cd : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (∑ a : Fin d, ⟪b₀ a, u (logE z)⟫_ℝ •
            radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
              (b₀ a) z)) V := by
      refine ContMDiffOn.sum_section fun a _ z hz ↦ ?_
      have h_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinSpace P x₀) ∞ (u ∘ logE) V :=
        hu.contMDiffOn.comp hlogE_cd hlogE_mem
      have hc : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun w ↦ ⟪b₀ a, u (logE w)⟫_ℝ) V z :=
        ((innerSL ℝ (b₀ a)).contDiff.contMDiff.contMDiffAt).comp_contMDiffWithinAt z (h_cd z hz)
      exact hc.smul_section ((contMDiffOn_radialParallelBundle_section (spinCov P S)
        (isMetricCompatible_spinCov P S) h hcov_ball (b₀ a)) z hz)
    refine hsum_cd.congr fun z hz ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hz
    congr 1
    have hrep : u (logE (riemannianExp 𝓘(ℝ, E) M x₀ v)) =
        ∑ a : Fin d, ⟪b₀ a, u (logE (riemannianExp 𝓘(ℝ, E) M x₀ v))⟫_ℝ • b₀ a := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr _).symm
    simp_rw [radialParallelSection_riemannianExp (spinCov P S)
      (isMetricCompatible_spinCov P S) h _ hv]
    conv_lhs => rw [hrep, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  have hψ_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (normalVolInvSqrt x₀ (Metric.ball 0 r) b) V :=
    TauCeti.contMDiffOn_normalVolInvSqrt h b
  exact fun z hz ↦ (hψ_cd z hz).smul_section (hpar_cd z hz)

private theorem exists_local_cutoff_spin_pair (P : SpinHermitianPair hD)
    {V : Set M} (hV : IsOpen V) {q : M} (hq : q ∈ V)
    {σ₁ σ₂ : Π z : M, SpinSpace P z}
    (hσ₁ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ₁ z)) V)
    (hσ₂ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ₂ z)) V) :
    ∃ (W : Set M) (τ₁ τ₂ : Π z : M, SpinSpace P z),
      IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧
      IsSmoothSpinor P ∞ τ₁ ∧ IsSmoothSpinor P ∞ τ₂ ∧
      (∀ z ∈ W, τ₁ z = σ₁ z) ∧ (∀ z ∈ W, τ₂ z = σ₂ z) := by
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) q).mem_iff.mp (hV.mem_nhds hq)
  let τ₁ : Π z : M, SpinSpace P z := fun z ↦ ρ z • σ₁ z
  let τ₂ : Π z : M, SpinSpace P z := fun z ↦ ρ z • σ₂ z
  have hτ_cd : ∀ {σ : Π z : M, SpinSpace P z},
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ z)) V →
      IsSmoothSpinor P ∞ (fun z ↦ ρ z • σ z) := fun {σ} hσ z ↦ by
    by_cases hz : z ∈ V
    · exact ρ.contMDiff.contMDiffAt.smul_section (hσ.contMDiffAt (hV.mem_nhds hz))
    · have hnot : z ∉ tsupport (ρ : M → ℝ) := fun h ↦ hz (hρ_supp h)
      have hzero : ∀ᶠ w in 𝓝 z,
          TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) w (ρ w • σ w) =
            TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) w 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hev : ∀ᶠ z in 𝓝 q, z ∈ V ∧ τ₁ z = σ₁ z ∧ τ₂ z = σ₂ z := by
    filter_upwards [hV.mem_nhds hq, ρ.eventuallyEq_one] with z hz hρz
    refine ⟨hz, ?_, ?_⟩
    · dsimp only [τ₁]; rw [hρz, Pi.one_apply, one_smul]
    · dsimp only [τ₂]; rw [hρz, Pi.one_apply, one_smul]
  obtain ⟨W, hW_sub, hW_open, hqW⟩ := mem_nhds_iff.mp hev
  exact ⟨W, τ₁, τ₂, hW_open, hqW, fun _ hz ↦ (hW_sub hz).1, hτ_cd hσ₁, hτ_cd hσ₂,
    fun _ hz ↦ (hW_sub hz).2.1, fun _ hz ↦ (hW_sub hz).2.2⟩

theorem spinConjLaplacian_congr (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain 𝓘(ℝ, E) M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r,
        HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {u₁ u₂ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Metric.ball 0 r))
    (hu₂ : ContDiffOn ℝ ∞ u₂ (Metric.ball 0 r))
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r)
    (heq : u₁ =ᶠ[𝓝 y] u₂) :
    spinConjLaplacian P S x₀ r b u₁ y = spinConjLaplacian P S x₀ r b u₂ y := by
  let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun z ↦ b.repr (riemannianLog 𝓘(ℝ, E) M x₀ (Metric.ball 0 r) z)
  let q := riemannianExp 𝓘(ℝ, E) M x₀ (∑ j, y j • b j)
  have hqV := riemannianExp_sum_mem_image b hy
  have hlogE_at : ContinuousAt logE q :=
    (b.repr.continuous.continuousAt).comp
      (h.contMDiffOn_riemannianLog.continuousOn.continuousAt (h.isOpen_image.mem_nhds hqV))
  have hlog_q : logE q = y := by
    dsimp only [logE, q]
    rw [h.riemannianLog_riemannianExp (mem_ball_sum_repr_symm_tangent b hy)]
    have hsum : (∑ j, y j • b j) = b.repr.symm y := by
      simpa using b.sum_repr_symm y
    rw [hsum, b.repr.apply_symm_apply]
  have hev_log : ∀ᶠ z in 𝓝 q, u₁ (logE z) = u₂ (logE z) := by
    rw [← hlog_q] at heq
    exact hlogE_at.eventually heq
  obtain ⟨W, hW_sub, hW_open, hqW⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (h.isOpen_image.mem_nhds hqV) hev_log)
  have hcd₁ := contMDiffOn_spinConjSection P S h hcov_ball b hu₁
  have hcd₂ := contMDiffOn_spinConjSection P S h hcov_ball b hu₂
  simp only [spinConjLaplacian_def, normalMap_def]
  congr 2
  refine spinLaplacianFun_congr_of_eventuallyEq P S hW_open
    (hcd₁.mono (hW_sub.trans Set.inter_subset_left))
    (hcd₂.mono (hW_sub.trans Set.inter_subset_left)) hqW fun z hz ↦ ?_
  dsimp only
  rw [(hW_sub hz).2]

theorem spinConjLaplacian_const_smul (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain 𝓘(ℝ, E) M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r,
        HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 r)) (c : ℝ)
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r) :
    spinConjLaplacian P S x₀ r b (fun z ↦ c • u z) y =
      c • spinConjLaplacian P S x₀ r b u y := by
  let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun z ↦ b.repr (riemannianLog 𝓘(ℝ, E) M x₀ (Metric.ball 0 r) z)
  let q := riemannianExp 𝓘(ℝ, E) M x₀ (∑ j, y j • b j)
  have hqV := riemannianExp_sum_mem_image b hy
  let σ : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r (u (logE z)) z
  let σc : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
        (c • u (logE z)) z
  have hσ_cd := contMDiffOn_spinConjSection P S h hcov_ball b hu
  have hσc_cd := contMDiffOn_spinConjSection P S h hcov_ball b (hu.const_smul c)
  obtain ⟨W, τ, τc, hW_open, hqW, hWV, hτ_sm, hτc_sm, hτσ, hτcσ⟩ :=
    exists_local_cutoff_spin_pair P h.isOpen_image hqV hσ_cd hσc_cd
  have heq_W : ∀ z ∈ W, τc z = c • τ z := fun z hz ↦ by
    rw [hτcσ z hz, hτσ z hz]
    obtain ⟨vz, hvz, rfl⟩ := hWV hz
    dsimp only [σ, σc]
    rw [radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hvz,
      radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hvz,
      map_smul, smul_comm]
  have hcτ_sm : IsSmoothSpinor P ∞ (fun z ↦ c • τ z) := fun z ↦
    (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := c)).smul_section (hτ_sm z)
  have hlap_eq : spinLaplacianFun P S σc q = c • spinLaplacianFun P S σ q := by
    calc spinLaplacianFun P S σc q
        = spinLaplacianFun P S τc q :=
          spinLaplacianFun_congr_of_eventuallyEq P S hW_open (hσc_cd.mono hWV)
            hτc_sm.contMDiffOn hqW fun z hz ↦ (hτcσ z hz).symm
      _ = spinLaplacianFun P S (fun z ↦ c • τ z) q :=
          spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτc_sm.contMDiffOn
            hcτ_sm.contMDiffOn hqW heq_W
      _ = c • spinLaplacianFun P S τ q := spinLaplacianFun_smul P S hτ_sm c q
      _ = c • spinLaplacianFun P S σ q := by
          rw [spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτ_sm.contMDiffOn
            (hσ_cd.mono hWV) hqW hτσ]
  simp only [spinConjLaplacian_def, normalMap_def]
  rw [hlap_eq, map_smul, smul_comm]

theorem spinConjLaplacian_add (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain 𝓘(ℝ, E) M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r,
        HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    {u₁ u₂ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀}
    (hu₁ : ContDiffOn ℝ ∞ u₁ (Metric.ball 0 r))
    (hu₂ : ContDiffOn ℝ ∞ u₂ (Metric.ball 0 r))
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r) :
    spinConjLaplacian P S x₀ r b (fun z ↦ u₁ z + u₂ z) y =
      spinConjLaplacian P S x₀ r b u₁ y + spinConjLaplacian P S x₀ r b u₂ y := by
  let logE : M → EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun z ↦ b.repr (riemannianLog 𝓘(ℝ, E) M x₀ (Metric.ball 0 r) z)
  let q := riemannianExp 𝓘(ℝ, E) M x₀ (∑ j, y j • b j)
  have hqV := riemannianExp_sum_mem_image b hy
  let σ₁ : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r (u₁ (logE z)) z
  let σ₂ : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r (u₂ (logE z)) z
  let σ₁₂ : Π z : M, SpinSpace P z := fun z ↦
    normalVolInvSqrt x₀ (Metric.ball 0 r) b z •
      radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) r
        (u₁ (logE z) + u₂ (logE z)) z
  have hσ₁_cd := contMDiffOn_spinConjSection P S h hcov_ball b hu₁
  have hσ₂_cd := contMDiffOn_spinConjSection P S h hcov_ball b hu₂
  have hσ₁₂_cd := contMDiffOn_spinConjSection P S h hcov_ball b (hu₁.add hu₂)
  obtain ⟨W, τ₁, τ₂, hW_open, hqW, hWV, hτ₁_sm, hτ₂_sm, hτ₁σ, hτ₂σ⟩ :=
    exists_local_cutoff_spin_pair P h.isOpen_image hqV hσ₁_cd hσ₂_cd
  have hτ₁₂_sm : IsSmoothSpinor P ∞ (fun z ↦ τ₁ z + τ₂ z) := fun z ↦
    (hτ₁_sm z).add_section (hτ₂_sm z)
  have heq_W : ∀ z ∈ W, σ₁₂ z = τ₁ z + τ₂ z := fun z hz ↦ by
    rw [hτ₁σ z hz, hτ₂σ z hz]
    obtain ⟨vz, hvz, rfl⟩ := hWV hz
    dsimp only [σ₁, σ₂, σ₁₂]
    rw [radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hvz,
      radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hvz,
      radialParallelSection_riemannianExp (spinCov P S)
        (isMetricCompatible_spinCov P S) h _ hvz,
      map_add, smul_add]
  have hlap_eq : spinLaplacianFun P S σ₁₂ q =
      spinLaplacianFun P S σ₁ q + spinLaplacianFun P S σ₂ q := by
    calc spinLaplacianFun P S σ₁₂ q
        = spinLaplacianFun P S (fun z ↦ τ₁ z + τ₂ z) q :=
          spinLaplacianFun_congr_of_eventuallyEq P S hW_open (hσ₁₂_cd.mono hWV)
            hτ₁₂_sm.contMDiffOn hqW heq_W
      _ = spinLaplacianFun P S τ₁ q + spinLaplacianFun P S τ₂ q :=
          spinLaplacianFun_add P S hτ₁_sm hτ₂_sm q
      _ = spinLaplacianFun P S σ₁ q + spinLaplacianFun P S σ₂ q := by
          rw [spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτ₁_sm.contMDiffOn
              (hσ₁_cd.mono hWV) hqW hτ₁σ,
            spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτ₂_sm.contMDiffOn
              (hσ₂_cd.mono hWV) hqW hτ₂σ]
  simp only [spinConjLaplacian_def, normalMap_def]
  rw [hlap_eq, map_add, smul_add]

theorem spinConjLaplacian_sum {ι : Type*} (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain 𝓘(ℝ, E) M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) x₀) r,
        HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P x₀)
    (hu : ∀ j ∈ s, ContDiffOn ℝ ∞ (u j) (Metric.ball 0 r))
    {y : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hy : y ∈ Metric.ball 0 r) :
    spinConjLaplacian P S x₀ r b (fun z ↦ ∑ j ∈ s, u j z) y =
      ∑ j ∈ s, spinConjLaplacian P S x₀ r b (u j) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := spinConjLaplacian_const_smul P S h hcov_ball b
      (contDiffOn_const (c := (0 : SpinSpace P x₀))) 0 hy
    simpa using h0
  | insert a s ha ih =>
    have hEq : (fun z ↦ ∑ j ∈ insert a s, u j z) = fun z ↦ u a z + ∑ j ∈ s, u j z :=
      funext fun z ↦ Finset.sum_insert ha
    have hsum_cd : ContDiffOn ℝ ∞ (fun z ↦ ∑ j ∈ s, u j z) (Metric.ball 0 r) :=
      ContDiffOn.sum fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    rw [hEq, Finset.sum_insert ha,
      spinConjLaplacian_add P S h hcov_ball b (hu a (Finset.mem_insert_self a s)) hsum_cd hy,
      ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)]

end SpinConjLaplacianProps

/-! ### 3. Exact heat equation `(∂_t + D²) spinParametrix C N = spinParametrixRemainder C N` -/

section SpinHeatEquation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- **Exact heat equation for each local spin parametrix term**:
`(∂_t + D_x²) spinParametrixTerm C i N t x y v_y = spinParametrixRemainderTerm C i N t x y v_y`
for all `t > 0`, `x, y : M`, and `v_y : SpinSpace P y`. -/
theorem hasDerivAt_spinParametrixTerm_add_spinLaplacianFun {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) (v_y : SpinSpace P y) :
    ∃ dt : SpinSpace P x,
      HasDerivAt (fun s ↦ spinParametrixTerm C i N s x y v_y) dt t ∧
      dt + spinLaplacianFun P S (fun z ↦ spinParametrixTerm C i N t z y v_y) x =
        spinParametrixRemainderTerm C i N t x y v_y := by
  classical
  by_cases hmem : (x, y) ∈ C.normCover.paramSupport i
  · let Q := C.patch i
    have hdom : (y, x) ∈ Q.norm.dom := C.normCover.paramSupport_subset_swap_dom i hmem
    have hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp hdom).1
    let hy_fr := Q.norm.baseSet_subset_frameSet hy
    let h := Q.norm.normalDomain y hy
    let hcov_ball := fun w hw ↦ Q.hasRadialFrameCover (v := w) hy hw
    let e_y := Q.norm.frameBasisAt hy_fr
    let U : Set (TangentSpace 𝓘(ℝ, E) y) := Metric.ball 0 Q.norm.radius
    let V : Set M := riemannianExp 𝓘(ℝ, E) M y '' U
    have hdom2 : ∃ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius,
        riemannianExp 𝓘(ℝ, E) M y v = x :=
      ((Q.norm.mem_dom_iff (y, x)).mp hdom).2
    obtain ⟨v, hv, hxv⟩ := hdom2
    subst x
    let x : M := riemannianExp 𝓘(ℝ, E) M y v
    have hxv : riemannianExp 𝓘(ℝ, E) M y v = x := rfl
    have hxV : x ∈ V := mem_image_of_mem _ hv
    let ξ : EuclideanSpace ℝ (Fin (4 * (k + 1))) := e_y.repr v
    have hξ : ξ ∈ Metric.ball 0 Q.norm.radius := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [U, Metric.mem_ball, dist_zero_right] using hv
    let χ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ := fun ζ ↦ C.cutoff i ζ
    let T_E : ℕ → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P y :=
      fun m ζ ↦ spinTransportCoeff P S h hcov_ball e_y m (e_y.repr.symm ζ) v_y
    let u : ℝ → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinSpace P y :=
      fun s ζ ↦ χ ζ • ∑ m ∈ Finset.range (N + 1), (s ^ m) • T_E m ζ
    have hχ_cd : ContDiff ℝ ∞ χ := (C.cutoff i).contDiff
    have hTE_cd : ∀ m : ℕ, ContDiffOn ℝ ∞ (T_E m) (Metric.ball 0 Q.norm.radius) := fun m ↦ by
      have h1 : ContDiffOn ℝ ∞
          (fun w ↦ (spinTransportCoeff P S h hcov_ball e_y m w).restrictScalars ℝ) U :=
        contDiffOn_spinTransportCoeff P S h hcov_ball e_y m
      have h2 : ContDiffOn ℝ ∞
          (fun ζ ↦ (spinTransportCoeff P S h hcov_ball e_y m (e_y.repr.symm ζ)).restrictScalars ℝ)
          (Metric.ball 0 Q.norm.radius) :=
        h1.comp e_y.repr.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun ζ hζ ↦ by
          simpa [U, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hζ
      exact (ContinuousLinearMap.apply ℝ (SpinSpace P y) v_y).contDiff.comp_contDiffOn h2
    have hu_space : ContDiffOn ℝ ∞ (u t) (Metric.ball 0 Q.norm.radius) :=
      hχ_cd.contDiffOn.smul (ContDiffOn.sum fun m _ ↦
        (contDiffOn_const (c := t ^ m)).smul (hTE_cd m))
    let u' : SpinSpace P y :=
      χ ξ • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ
    have hu_time : HasDerivAt (fun s ↦ u s ξ) u' t := by
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 1), (s ^ m) • T_E m ξ)
          (∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ) t := by
        have h1 := HasDerivAt.fun_sum (u := Finset.range (N + 1))
          (A := fun m s ↦ (s ^ m) • T_E m ξ)
          (A' := fun m ↦ ((m : ℝ) * t ^ (m - 1)) • T_E m ξ)
          fun m _ ↦ (hasDerivAt_pow m t).smul_const (T_E m ξ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul]
      exact hsum.const_smul (χ ξ)
    obtain ⟨hdt_raw, hpde_raw⟩ := spinLaplacian_gaussian_mul P S Q.norm.radius_pos
      h hcov_ball e_y ht hξ hu_space hu_time
    have hsum_v : (∑ j, ξ j • e_y j) = v := by
      simpa [ξ] using e_y.sum_repr_symm ξ |>.trans (e_y.repr.symm_apply_apply v)
    have hdt_v : ∀ {v' : TangentSpace 𝓘(ℝ, E) y}, v' = v →
        HasDerivAt
          (fun s ↦ normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y v') •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
              spinParallel P S y v' (u s ξ))
          ((normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v') *
              (-(2 * ((k + 1 : ℕ) : ℝ)) / t +
                normalDistSq y U (riemannianExp 𝓘(ℝ, E) M y v') / (4 * t ^ 2))) •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
              spinParallel P S y v' (u t ξ) +
          normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v') •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
              spinParallel P S y v' u') t →
        HasDerivAt
          (fun s ↦ normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y v) •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
              spinParallel P S y v (u s ξ))
          ((normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) *
              (-(2 * ((k + 1 : ℕ) : ℝ)) / t +
                normalDistSq y U (riemannianExp 𝓘(ℝ, E) M y v) / (4 * t ^ 2))) •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
              spinParallel P S y v (u t ξ) +
          normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) •
            normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
              spinParallel P S y v u') t := by
      rintro _ rfl h'; exact h'
    replace hdt_raw := hdt_v hsum_v (by dsimp only [normalMap_def] at hdt_raw; exact hdt_raw)
    have hpde_v : ∀ {v' : TangentSpace 𝓘(ℝ, E) y}, v' = v →
        (normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v') *
            (-(2 * ((k + 1 : ℕ) : ℝ)) / t +
              normalDistSq y U (riemannianExp 𝓘(ℝ, E) M y v') / (4 * t ^ 2))) •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
            spinParallel P S y v' (u t ξ) +
        normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v') •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
            spinParallel P S y v' u' +
        spinLaplacianFun P S
          (fun z ↦ normalHeatGaussian (k + 1) y U t z • normalVolInvSqrt y U e_y z •
            radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) Q.norm.radius
              (u t (e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z))) z)
          (riemannianExp 𝓘(ℝ, E) M y v') =
        normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v') •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v') •
            spinParallel P S y v'
              (u' + t⁻¹ • fderiv ℝ (u t) ξ ξ +
                spinConjLaplacian P S y Q.norm.radius e_y (u t) ξ) →
        (normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) *
            (-(2 * ((k + 1 : ℕ) : ℝ)) / t +
              normalDistSq y U (riemannianExp 𝓘(ℝ, E) M y v) / (4 * t ^ 2))) •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
            spinParallel P S y v (u t ξ) +
        normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
            spinParallel P S y v u' +
        spinLaplacianFun P S
          (fun z ↦ normalHeatGaussian (k + 1) y U t z • normalVolInvSqrt y U e_y z •
            radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) Q.norm.radius
              (u t (e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z))) z)
          (riemannianExp 𝓘(ℝ, E) M y v) =
        normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y v) •
          normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y v) •
            spinParallel P S y v
              (u' + t⁻¹ • fderiv ℝ (u t) ξ ξ +
                spinConjLaplacian P S y Q.norm.radius e_y (u t) ξ) := by
      rintro _ rfl h'; exact h'
    replace hpde_raw := hpde_v hsum_v (by dsimp only [normalMap_def] at hpde_raw; exact hpde_raw)
    let σ_raw : Π z : M, SpinSpace P z := fun z ↦
      normalHeatGaussian (k + 1) y U t z •
        normalVolInvSqrt y U e_y z •
          radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S) Q.norm.radius
            (u t (e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z))) z
    have hterm_eq : ∀ s : ℝ, 0 < s → ∀ z ∈ V,
        spinParametrixTerm C i N s z y v_y =
          C.pou i y •
            (normalHeatGaussian (k + 1) y U s z •
              normalVolInvSqrt y U e_y z •
                radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S)
                  Q.norm.radius (u s (e_y.repr (riemannianLog 𝓘(ℝ, E) M y U z))) z) := by
      intro s hs z hz
      obtain ⟨vz, hvz, rfl⟩ := hz
      have hdom_z : (y, riemannianExp 𝓘(ℝ, E) M y vz) ∈ Q.norm.dom :=
        (Q.norm.mem_dom_iff _).mpr ⟨hy, vz, hvz, rfl⟩
      have hrad := spinParametrixTerm_eq_radial C i N hs hdom_z
      have hrlog : riemannianLog 𝓘(ℝ, E) M y U (riemannianExp 𝓘(ℝ, E) M y vz) = vz :=
        h.riemannianLog_riemannianExp hvz
      have hrad_v : ∀ {v' : TangentSpace 𝓘(ℝ, E) y} {hv' : v' ∈ U}, v' = vz →
          spinParametrixTerm C i N s (riemannianExp 𝓘(ℝ, E) M y vz) y ≍
            ((C.pou i y * normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y vz) *
                normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y vz)) •
              ((spinParallelCLM P S y v' (hcov_ball v' hv')).comp
                (C.cutoff i (Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y vz)) •
                  ∑ m ∈ Finset.range (N + 1),
                    (s ^ m) • spinTransportCoeff P S h hcov_ball e_y m v'))) →
          spinParametrixTerm C i N s (riemannianExp 𝓘(ℝ, E) M y vz) y =
            ((C.pou i y * normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y vz) *
                normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y vz)) •
              ((spinParallelCLM P S y vz (Q.hasRadialFrameCover hy hvz)).comp
                (C.cutoff i (Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y vz)) •
                  ∑ m ∈ Finset.range (N + 1),
                    (s ^ m) • spinTransportCoeff P S h hcov_ball e_y m vz))) := by
        rintro _ _ rfl hrad_in
        exact eq_of_heq hrad_in
      have hlogz : Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y vz) = e_y.repr vz := by
        rw [Q.norm.logMap_eq y hy vz hvz, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
      have hpar_eq : radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S)
            Q.norm.radius (u s (e_y.repr vz)) (riemannianExp 𝓘(ℝ, E) M y vz) =
          spinParallel P S y vz (u s (e_y.repr vz)) := by
        simpa only [spinParallel_def] using radialParallelSection_riemannianExp
          (spinCov P S) (isMetricCompatible_spinCov P S) h _ hvz
      have hEq_rhs :
          ((C.pou i y * normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y vz) *
              normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y vz)) •
            ((spinParallelCLM P S y vz (Q.hasRadialFrameCover hy hvz)).comp
              (C.cutoff i (Q.norm.logMap (y, riemannianExp 𝓘(ℝ, E) M y vz)) •
                ∑ m ∈ Finset.range (N + 1),
                  (s ^ m) • spinTransportCoeff P S h hcov_ball e_y m vz))) v_y =
            C.pou i y •
              (normalHeatGaussian (k + 1) y U s (riemannianExp 𝓘(ℝ, E) M y vz) •
                normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y vz) •
                  radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S)
                    Q.norm.radius (u s (e_y.repr vz)) (riemannianExp 𝓘(ℝ, E) M y vz)) := by
        rw [smul_apply, ContinuousLinearMap.comp_apply, spinParallelCLM_apply, hlogz]
        have hu_s : (C.cutoff i (e_y.repr vz) • ∑ m ∈ Finset.range (N + 1),
              (s ^ m) • spinTransportCoeff P S h hcov_ball e_y m vz) v_y =
            u s (e_y.repr vz) := by
          simp only [u, χ, T_E, smul_apply, Finset.sum_apply, FunLike.coe_sum,
            e_y.repr.symm_apply_apply]
        rw [hu_s, ← hpar_eq, smul_smul, smul_smul, mul_assoc]
      have hterm_val := congrArg (fun F ↦ F v_y)
        (@hrad_v _ (riemannianLog_mem (mem_image_of_mem _ hvz)) hrlog hrad)
      rw [hterm_val, hrlog]
      simpa only [hrlog] using hEq_rhs
    set dt_raw : SpinSpace P x :=
      (normalHeatGaussian (k + 1) y U t x *
          (-(2 * ((k + 1 : ℕ) : ℝ)) / t + normalDistSq y U x / (4 * t ^ 2))) •
        (normalVolInvSqrt y U e_y x • spinParallel P S y v (u t ξ)) +
      normalHeatGaussian (k + 1) y U t x • (normalVolInvSqrt y U e_y x • spinParallel P S y v u')
    refine ⟨C.pou i y • dt_raw, ?_, ?_⟩
    · refine (hdt_raw.const_smul (C.pou i y)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hterm_eq s hs x hxV]
      have hrlog_x : riemannianLog 𝓘(ℝ, E) M y U x = v := by
        rw [← hxv]; exact h.riemannianLog_riemannianExp hv
      have hpar_x : radialParallelSection (spinCov P S) (isMetricCompatible_spinCov P S)
            Q.norm.radius (u s (e_y.repr v)) x =
          spinParallel P S y v (u s ξ) :=
        radialParallelSection_riemannianExp (spinCov P S)
          (isMetricCompatible_spinCov P S) h _ hv
      rw [hrlog_x, hpar_x]
      dsimp only [x]
      simp only [Pi.smul_apply]
    · have hσ_cd : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ_raw z)) V := by
        have h1 := contMDiffOn_spinConjSection P S h hcov_ball e_y hu_space
        exact fun z hz ↦ ((contMDiffOn_normalHeatGaussian (k + 1) h t) z hz).smul_section (h1 z hz)
      have hterm_sm : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
            (spinParametrixTerm C i N t z y v_y)) V :=
        (isSmoothSpinor_spinParametrixTerm C i N ht y v_y).contMDiffOn
      obtain ⟨W, τ, τ', hW_open, hqW, hWV, hτ_sm, hτ'_sm, hτσ, hτ'σ⟩ :=
        exists_local_cutoff_spin_pair P h.isOpen_image hxV hσ_cd hterm_sm
      have heq_W : ∀ z ∈ W, τ' z = C.pou i y • τ z := fun z hz ↦ by
        rw [hτ'σ z hz, hτσ z hz, hterm_eq t ht z (hWV hz)]
      have hcτ_sm : IsSmoothSpinor P ∞ (fun z ↦ C.pou i y • τ z) := fun z ↦
        (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := C.pou i y)).smul_section (hτ_sm z)
      have hlap_x : spinLaplacianFun P S (fun z ↦ spinParametrixTerm C i N t z y v_y) x =
          C.pou i y • spinLaplacianFun P S σ_raw x := by
        calc spinLaplacianFun P S (fun z ↦ spinParametrixTerm C i N t z y v_y) x
            = spinLaplacianFun P S τ' x :=
              spinLaplacianFun_congr_of_eventuallyEq P S hW_open (hterm_sm.mono hWV)
                hτ'_sm.contMDiffOn hqW fun z hz ↦ (hτ'σ z hz).symm
          _ = spinLaplacianFun P S (fun z ↦ C.pou i y • τ z) x :=
              spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτ'_sm.contMDiffOn
                hcτ_sm.contMDiffOn hqW heq_W
          _ = C.pou i y • spinLaplacianFun P S τ x := spinLaplacianFun_smul P S hτ_sm _ x
          _ = C.pou i y • spinLaplacianFun P S σ_raw x := by
              rw [spinLaplacianFun_congr_of_eventuallyEq P S hW_open hτ_sm.contMDiffOn
                (hσ_cd.mono hWV) hqW hτσ]
      rw [hlap_x, ← smul_add, hpde_raw]
      -- Compute `u' + t⁻¹ • fderiv ℝ (u t) ξ ξ + spinConjLaplacian ...`.
      have hfd_u : fderiv ℝ (u t) ξ ξ =
          fderiv ℝ χ ξ ξ • (∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ξ) +
          χ ξ • ∑ m ∈ Finset.range N, (t ^ (m + 1)) • fderiv ℝ (T_E (m + 1)) ξ ξ := by
        have hχd : HasFDerivAt χ (fderiv ℝ χ ξ) ξ :=
          (hχ_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        have hTEd : ∀ m : ℕ, HasFDerivAt (T_E m) (fderiv ℝ (T_E m) ξ) ξ := fun m ↦
          (((hTE_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt
            (by simp)).hasFDerivAt
        have hsumd : HasFDerivAt (fun ζ ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ζ)
            (∑ m ∈ Finset.range (N + 1), (t ^ m) • fderiv ℝ (T_E m) ξ) ξ :=
          HasFDerivAt.fun_sum fun m _ ↦ (hTEd m).const_smul (t ^ m)
        have hprod := hχd.smul hsumd
        rw [show u t = χ • fun ζ ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ζ from rfl,
          hprod.fderiv]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, FunLike.coe_sum, Finset.sum_apply]
        rw [add_comm]
        congr 1; congr 1
        rw [Finset.sum_range_succ']
        have hT0 : fderiv ℝ (T_E 0) ξ = 0 := by
          have hEq : T_E 0 = fun _ ↦ v_y := funext fun ζ ↦ by simp [T_E]
          simp [hEq]
        simp [hT0]
      have ht_inv_fd : t⁻¹ • fderiv ℝ (u t) ξ ξ =
          (t⁻¹ * fderiv ℝ χ ξ ξ) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ξ) +
          χ ξ • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (T_E (m + 1)) ξ ξ := by
        rw [hfd_u, smul_add, smul_smul, smul_comm t⁻¹ (χ ξ)]
        congr 2
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      have hL_u : spinConjLaplacian P S y Q.norm.radius e_y (u t) ξ =
          χ ξ • ∑ m ∈ Finset.range N,
              (t ^ m) • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ +
            (t ^ N * χ ξ) • spinConjLaplacian P S y Q.norm.radius e_y (T_E N) ξ +
            ∑ m ∈ Finset.range (N + 1), (t ^ m) •
              (spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ -
                χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ) := by
        have hu_rew : u t = fun ζ ↦ ∑ m ∈ Finset.range (N + 1), (t ^ m) • (χ ζ • T_E m ζ) :=
          funext fun ζ ↦ by simp only [u, Finset.smul_sum, smul_comm (χ ζ)]
        have hcd_m : ∀ m ∈ Finset.range (N + 1),
            ContDiffOn ℝ ∞ (fun ζ ↦ (t ^ m) • (χ ζ • T_E m ζ)) (Metric.ball 0 Q.norm.radius) :=
          fun m _ ↦ (contDiffOn_const (c := t ^ m)).smul (hχ_cd.contDiffOn.smul (hTE_cd m))
        rw [hu_rew, spinConjLaplacian_sum P S h hcov_ball e_y (Finset.range (N + 1))
          (fun m ζ ↦ (t ^ m) • (χ ζ • T_E m ζ)) hcd_m hξ]
        have hlin : ∀ m ∈ Finset.range (N + 1),
            spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ (t ^ m) • (χ ζ • T_E m ζ)) ξ =
              (t ^ m) • spinConjLaplacian P S y Q.norm.radius e_y
                (fun ζ ↦ χ ζ • T_E m ζ) ξ := fun m _ ↦
          spinConjLaplacian_const_smul P S h hcov_ball e_y
            (hχ_cd.contDiffOn.smul (hTE_cd m)) (t ^ m) hξ
        rw [Finset.sum_congr rfl hlin]
        have hsplit : ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ =
            ∑ m ∈ Finset.range (N + 1),
              ((t ^ m) • (χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ) +
                (t ^ m) • (spinConjLaplacian P S y Q.norm.radius e_y
                    (fun ζ ↦ χ ζ • T_E m ζ) ξ -
                  χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← smul_add, add_sub_cancel]
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_range_succ]
        simp only [Finset.smul_sum, smul_comm (χ ξ), smul_smul]
      have hL_TE : ∀ m : ℕ,
          spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ =
            spinConjLaplacianEnd P S h hcov_ball e_y
              (spinTransportCoeff P S h hcov_ball e_y m) v v_y := fun m ↦ by
        have hEq := spinConjLaplacianEnd_apply P S h hcov_ball e_y
          (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m) v_y hv
        simpa only [ξ] using hEq.symm
      have hL_χTE : ∀ m : ℕ,
          spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ =
            spinConjLaplacianEnd P S h hcov_ball e_y
              (fun w ↦ χ (e_y.repr w) • spinTransportCoeff P S h hcov_ball e_y m w) v v_y :=
        fun m ↦ by
          have hT_cd : ContDiffOn ℝ ∞ (fun w ↦ (χ (e_y.repr w) •
                spinTransportCoeff P S h hcov_ball e_y m w).restrictScalars ℝ) U :=
            (hχ_cd.comp e_y.repr.contDiff).contDiffOn.smul
              (contDiffOn_spinTransportCoeff P S h hcov_ball e_y m)
          have hEq := spinConjLaplacianEnd_apply P S h hcov_ball e_y hT_cd v_y hv
          have hu_eq : (fun ζ ↦ (χ (e_y.repr (e_y.repr.symm ζ)) •
              spinTransportCoeff P S h hcov_ball e_y m (e_y.repr.symm ζ)) v_y) =
              fun ζ ↦ χ ζ • T_E m ζ := by
            funext ζ; simp [T_E]
          rw [hu_eq] at hEq
          simpa only [ξ] using hEq.symm
      have htele : ∀ m ∈ Finset.range N,
          ((m + 1 : ℕ) : ℝ) • T_E (m + 1) ξ + fderiv ℝ (T_E (m + 1)) ξ ξ +
            spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ = 0 := fun m _ ↦ by
        have hpde := spinTransportCoeff_pde P S h hcov_ball e_y m hv
        have hT_cd := contDiffOn_spinTransportCoeff P S h hcov_ball e_y (m + 1)
        have hT_diff : DifferentiableAt ℝ
            (fun w ↦ (spinTransportCoeff P S h hcov_ball e_y (m + 1) w).restrictScalars ℝ) v :=
          (hT_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
        have hfd_T : fderiv ℝ (T_E (m + 1)) ξ ξ =
            (fderiv ℝ (fun w ↦ (spinTransportCoeff P S h hcov_ball e_y (m + 1) w).restrictScalars
              ℝ) v v) v_y := by
          let ev : (SpinSpace P y →L[ℝ] SpinSpace P y) →L[ℝ] SpinSpace P y :=
            ContinuousLinearMap.apply ℝ (SpinSpace P y) v_y
          have h1 : fderiv ℝ (fun w ↦ spinTransportCoeff P S h hcov_ball e_y (m + 1) w v_y) v v =
              (fderiv ℝ (fun w ↦ (spinTransportCoeff P S h hcov_ball e_y
                (m + 1) w).restrictScalars ℝ) v v) v_y := by
            have hcomp := (ev.hasFDerivAt.comp v hT_diff.hasFDerivAt).fderiv
            exact congrArg (fun L ↦ L v) hcomp
          have h2 : fderiv ℝ (T_E (m + 1)) ξ ξ =
              fderiv ℝ (fun w ↦ spinTransportCoeff P S h hcov_ball e_y (m + 1) w v_y) v v := by
            have hdiff_E : DifferentiableAt ℝ (T_E (m + 1)) ξ :=
              ((hTE_cd (m + 1)).contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).differentiableAt
                (by simp)
            have hcomp2 := (hdiff_E.hasFDerivAt.comp v
              e_y.repr.toContinuousLinearEquiv.hasFDerivAt).fderiv
            have hEq_fun : T_E (m + 1) ∘ e_y.repr.toContinuousLinearEquiv =
                fun w ↦ spinTransportCoeff P S h hcov_ball e_y (m + 1) w v_y := by
              funext w; simp [T_E]
            change fderiv ℝ (T_E (m + 1) ∘ e_y.repr.toContinuousLinearEquiv) v =
              fderiv ℝ (T_E (m + 1)) ξ ∘SL
                e_y.repr.toContinuousLinearEquiv.toContinuousLinearMap at hcomp2
            rw [hEq_fun] at hcomp2
            have hcomp_app := congrArg
              (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] SpinSpace P y ↦ L v) hcomp2
            simp only [ContinuousLinearMap.comp_apply] at hcomp_app
            exact hcomp_app.symm
          exact h2.trans h1
        have happ := congrArg
          (fun T : SpinSpace P y →L[ℝ] SpinSpace P y ↦ T v_y) hpde
        simp only [add_apply, smul_apply, neg_apply,
          ContinuousLinearMap.coe_restrictScalars'] at happ
        rw [hfd_T, hL_TE m]
        have hTv : T_E (m + 1) ξ = spinTransportCoeff P S h hcov_ball e_y (m + 1) v v_y := by
          simp [T_E, ξ]
        rw [hTv, happ, neg_add_cancel]
      have hrem_poly :
          u' + t⁻¹ • fderiv ℝ (u t) ξ ξ + spinConjLaplacian P S y Q.norm.radius e_y (u t) ξ =
            ((t ^ N * χ ξ) • spinConjLaplacianEnd P S h hcov_ball e_y
                (spinTransportCoeff P S h hcov_ball e_y N) v +
              (t⁻¹ * fderiv ℝ (fun ζ ↦ χ ζ) ξ ξ) •
                ∑ m ∈ Finset.range (N + 1),
                  (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m v +
              ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                (spinConjLaplacianEnd P S h hcov_ball e_y
                  (fun w ↦ χ (e_y.repr w) • spinTransportCoeff P S h hcov_ball e_y m w) v -
                  χ ξ • spinConjLaplacianEnd P S h hcov_ball e_y
                    (spinTransportCoeff P S h hcov_ball e_y m) v)) v_y := by
        rw [ht_inv_fd, hL_u]
        have hzero :
            χ ξ • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ +
              χ ξ • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (T_E (m + 1)) ξ ξ +
              χ ξ • ∑ m ∈ Finset.range N, (t ^ m) •
                spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ = 0 := by
          rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          have h0 : ∑ m ∈ Finset.range N,
              (((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ +
                (t ^ m) • fderiv ℝ (T_E (m + 1)) ξ ξ +
                (t ^ m) • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              rw [smul_comm ((m + 1 : ℕ) : ℝ) (t ^ m), ← smul_add, ← smul_add, htele m hm,
                smul_zero]
          rw [h0, smul_zero]
        have hcancel :
            u' +
              ((t⁻¹ * fderiv ℝ χ ξ ξ) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ξ) +
                χ ξ • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (T_E (m + 1)) ξ ξ) +
              (χ ξ • ∑ m ∈ Finset.range N,
                  (t ^ m) • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ +
                (t ^ N * χ ξ) • spinConjLaplacian P S y Q.norm.radius e_y (T_E N) ξ +
                ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                  (spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ -
                    χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ)) =
              (t ^ N * χ ξ) • spinConjLaplacian P S y Q.norm.radius e_y (T_E N) ξ +
                (t⁻¹ * fderiv ℝ χ ξ ξ) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ξ) +
                ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                  (spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ -
                    χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ) := by
          have hu'_def : u' = χ ξ • ∑ m ∈ Finset.range N,
              ((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ := rfl
          rw [hu'_def]
          calc _ =
                (χ ξ • ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) • (t ^ m) • T_E (m + 1) ξ +
                  χ ξ • ∑ m ∈ Finset.range N, (t ^ m) • fderiv ℝ (T_E (m + 1)) ξ ξ +
                  χ ξ • ∑ m ∈ Finset.range N, (t ^ m) •
                    spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ) +
                ((t ^ N * χ ξ) • spinConjLaplacian P S y Q.norm.radius e_y (T_E N) ξ +
                  (t⁻¹ * fderiv ℝ χ ξ ξ) • (∑ m ∈ Finset.range (N + 1), (t ^ m) • T_E m ξ) +
                  ∑ m ∈ Finset.range (N + 1), (t ^ m) •
                    (spinConjLaplacian P S y Q.norm.radius e_y (fun ζ ↦ χ ζ • T_E m ζ) ξ -
                      χ ξ • spinConjLaplacian P S y Q.norm.radius e_y (T_E m) ξ)) := by abel
            _ = _ := by rw [hzero, zero_add]
        rw [hcancel]
        have hTv_m : ∀ m : ℕ, T_E m ξ = spinTransportCoeff P S h hcov_ball e_y m v v_y :=
          fun m ↦ by simp [T_E, ξ]
        simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
          hL_TE, hL_χTE, hTv_m]
      have hcoord := localSpinRemainderFrameEnd_eq_coord C i N ht hy hξ
      have hlog : Q.norm.logMap (y, x) = ξ := by
        rw [← hxv, Q.norm.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
      have hv_symm : e_y.repr.symm ξ = v := e_y.repr.symm_apply_apply v
      let Bfn : TangentSpace 𝓘(ℝ, E) y → (SpinSpace P y →L[ℂ] SpinSpace P y) := fun w ↦
        (t ^ N * χ ξ) • spinConjLaplacianEnd P S h hcov_ball e_y
            (spinTransportCoeff P S h hcov_ball e_y N) w +
          (t⁻¹ * fderiv ℝ (fun ζ ↦ χ ζ) ξ ξ) •
            ∑ m ∈ Finset.range (N + 1),
              (t ^ m) • spinTransportCoeff P S h hcov_ball e_y m w +
          ∑ m ∈ Finset.range (N + 1), (t ^ m) •
            (spinConjLaplacianEnd P S h hcov_ball e_y
              (fun w' ↦ χ (e_y.repr w') • spinTransportCoeff P S h hcov_ball e_y m w') w -
              χ ξ • spinConjLaplacianEnd P S h hcov_ball e_y
                (spinTransportCoeff P S h hcov_ball e_y m) w)
      have hcast : ∀ {w₂ : TangentSpace 𝓘(ℝ, E) y} (_hw : v = w₂) (hw₂ : w₂ ∈ U),
          localSpinRemainderFrameEnd C i N t (Q.norm.chartToV y, ξ) =
            spinFrameKernelCoord Q Q (Q.norm.exp_mapsTo y hy w₂ hw₂) hy_fr
              ((normalHeatGaussian (k + 1) y U t (riemannianExp 𝓘(ℝ, E) M y w₂) *
                  normalVolInvSqrt y U e_y (riemannianExp 𝓘(ℝ, E) M y w₂)) •
                ((spinParallelCLM P S y w₂ (Q.hasRadialFrameCover hy hw₂)).comp (Bfn w₂))) →
          spinFrameToKernel Q Q (Q.norm.snd_mem_frameSet_of_mem_dom hdom) hy_fr
            (localSpinRemainderFrameEnd C i N t (Q.norm.chartToV y, ξ)) v_y =
          ((normalHeatGaussian (k + 1) y U t x * normalVolInvSqrt y U e_y x) •
            ((spinParallelCLM P S y v (Q.hasRadialFrameCover hy hv)).comp (Bfn v))) v_y := by
        rintro _ rfl hw₂ hA
        rw [hA, spinFrameToKernel_spinFrameKernelCoord]
      have hrem_eq := hcast hv_symm.symm (by
          rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
          simpa [Metric.mem_ball, dist_zero_right] using hξ) hcoord
      rw [spinParametrixRemainderTerm_of_mem_dom C i N t hdom, smul_apply, hlog, hrem_eq,
        hrem_poly]
      simp only [Bfn, smul_apply, ContinuousLinearMap.comp_apply, spinParallelCLM_apply]
      simp only [smul_smul]
      congr 1
  · refine ⟨0, ?_, ?_⟩
    · have h0 : (fun s ↦ spinParametrixTerm C i N s x y v_y) = fun _ ↦ 0 := funext fun s ↦ by
        rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N s hmem, zero_apply]
      rw [h0]
      exact hasDerivAt_const t 0
    · have hopen : IsOpen {z : M | (z, y) ∉ C.normCover.paramSupport i} :=
        (C.normCover.isClosed_paramSupport i).isOpen_compl.preimage
          (continuous_id.prodMk continuous_const)
      have hlap0 : spinLaplacianFun P S (fun z ↦ spinParametrixTerm C i N t z y v_y) x = 0 :=
        spinLaplacianFun_eq_zero_of_eventuallyEq_zero P S hopen
          (isSmoothSpinor_spinParametrixTerm C i N ht y v_y).contMDiffOn hmem fun z hz ↦ by
            rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz, zero_apply]
      rw [zero_add, hlap0,
        spinParametrixRemainderTerm_eq_zero_of_not_mem_paramSupport C i N t hmem, zero_apply]

/-- **Global exact heat equation for the order-`N` spin parametrix**:
`(∂_t + D_x²) spinParametrix C N t x y v_y = spinParametrixRemainder C N t x y v_y`
for all `t > 0`, `x, y : M`, and `v_y : SpinSpace P y`. -/
theorem hasDerivAt_spinParametrix_add_spinLaplacianFun {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : M) (v_y : SpinSpace P y) :
    ∃ dt : SpinSpace P x,
      HasDerivAt (fun s ↦ spinParametrix C N s x y v_y) dt t ∧
      dt + spinLaplacianFun P S (fun z ↦ spinParametrix C N t z y v_y) x =
        spinParametrixRemainder C N t x y v_y := by
  classical
  choose dt_i hdt_i hpde_i using fun i : Fin C.numPatches ↦
    hasDerivAt_spinParametrixTerm_add_spinLaplacianFun C i N ht x y v_y
  refine ⟨∑ i : Fin C.numPatches, dt_i i, ?_, ?_⟩
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s ↦ spinParametrixTerm C i N s x y v_y) (A' := dt_i) fun i _ ↦ hdt_i i
    have hEq : (fun s ↦ ∑ i : Fin C.numPatches, spinParametrixTerm C i N s x y v_y) =
        fun s ↦ spinParametrix C N s x y v_y := funext fun s ↦ by
      rw [spinParametrix_def, FunLike.coe_sum, Finset.sum_apply]
    rwa [hEq] at hsum
  · have hfun : (fun z ↦ spinParametrix C N t z y v_y) =
        fun z ↦ ∑ i : Fin C.numPatches, spinParametrixTerm C i N t z y v_y :=
      funext fun z ↦ by rw [spinParametrix_def, FunLike.coe_sum, Finset.sum_apply]
    rw [hfun, spinLaplacianFun_sum P S Finset.univ
        (fun i z ↦ spinParametrixTerm C i N t z y v_y)
        (fun i _ ↦ isSmoothSpinor_spinParametrixTerm C i N ht y v_y) x,
      ← Finset.sum_add_distrib]
    simp_rw [hpde_i]
    rw [spinParametrixRemainder_def, FunLike.coe_sum, Finset.sum_apply]

end SpinHeatEquation

end IndexTheory

end
