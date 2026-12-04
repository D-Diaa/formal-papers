/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.MehlerKernel
public import PaperLib.Geometry.IndexTheory.SpinSymbol

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Spin Heat Transport Coefficients and Local Atiyah–Singer `Â`-Genus Theorem

Constructs the spin heat transport coefficients `spinTransportCoeff` recursively via Getzler
normal-coordinate synchronous conjugation, proves smoothness (`contDiffOn_spinTransportCoeff`) and
the radial transport PDE (`spinTransportCoeff_pde`), identifies their Getzler symbols with
`mehlerQ (k + 1) (curvatureEvenMatrix x₀ b)` (`hasSpinGetzlerSymbol_spinTransportCoeff`), and
evaluates the Berezin supertrace at `0` to obtain `aHatDensity`
(`trace_spinChirality_spinTransportCoeff_zero_top`).
-/

@[expose] public section

noncomputable section

open Bundle Finset Filter MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

open TauCeti PaperLib

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCliffordMask
  trace_spinGrading_comp_spinCliffordMask)

section SpinTransportSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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

/-! ### 1. Chirality supertrace via top Clifford mask coefficient -/

omit [I.Boundaryless] in
/-- The chirality supertrace `tr(τ ∘ T)` equals `(-1)^(k+1) * 2^(2*(k+1))` times the top
Clifford mask coefficient of `T` in any positively oriented orthonormal basis. -/
theorem trace_spinChirality_comp_eq_spinCliffCoeff_univ (P : SpinHermitianPair hD) (x₀ : M)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (hb : riemannianVolumeForm o x₀ b = 1)
    (T : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀) :
    LinearMap.trace ℂ (SpinSpace P x₀) ((spinChirality hD x₀).comp T).toLinearMap =
      (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k + 1)) *
        spinCliffCoeff P x₀ b (spinMaskOfFinset Finset.univ) T := by
  let _ : FiniteDimensional ℂ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x₀
  let τ : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ := spinChirality hD x₀
  have hcomp :
      (τ.comp T).toLinearMap =
      ∑ J : Finset (Fin (4 * (k + 1))),
        spinCliffCoeff P x₀ b (spinMaskOfFinset J) T •
          (τ.comp (spinCliffordMask P x₀ b (spinMaskOfFinset J))).toLinearMap := by
    apply LinearMap.ext; intro v
    have hrepr : T v = ∑ J : Finset (Fin (4 * (k + 1))),
        spinCliffCoeff P x₀ b (spinMaskOfFinset J) T •
          spinCliffordMask P x₀ b (spinMaskOfFinset J) v := by
      have hs := congrArg (fun f : SpinSpace P x₀ →L[ℂ] SpinSpace P x₀ ↦ f v)
        (spinCliffCoeff_sum_repr P x₀ b T)
      simpa only [sum_apply, smul_apply] using hs.symm
    change τ (T v) =
      (∑ J : Finset (Fin (4 * (k + 1))),
        spinCliffCoeff P x₀ b (spinMaskOfFinset J) T •
          (τ.comp (spinCliffordMask P x₀ b (spinMaskOfFinset J))).toLinearMap) v
    rw [hrepr, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    rfl
  have htr : ∀ J : Finset (Fin (4 * (k + 1))),
      LinearMap.trace ℂ (SpinSpace P x₀)
        (τ.comp (spinCliffordMask P x₀ b (spinMaskOfFinset J))).toLinearMap =
      if spinMaskOfFinset J = fun _ ↦ true then (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k + 1))
      else 0 := fun J ↦
    trace_spinGrading_comp_spinCliffordMask P x₀ b hb (spinMaskOfFinset J)
  change LinearMap.trace ℂ (SpinSpace P x₀) (τ.comp T).toLinearMap = _
  rw [hcomp, map_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_smul, smul_eq_mul, htr Finset.univ]
    have huniv : spinMaskOfFinset (Finset.univ : Finset (Fin (4 * (k + 1)))) = fun _ ↦ true :=
      spinMaskOfFinset_univ (4 * (k + 1))
    simp only [huniv, ↓reduceIte]
    ring
  · intro J _ hJ
    rw [map_smul, smul_eq_mul, htr J]
    have hne : spinMaskOfFinset J ≠ fun _ ↦ true := by
      intro hEq
      have huniv : (fun _ : Fin (4 * (k + 1)) ↦ true) = spinMaskOfFinset Finset.univ :=
        (spinMaskOfFinset_univ (4 * (k + 1))).symm
      rw [huniv] at hEq
      exact hJ (spinMaskOfFinset_injective.mp hEq)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### 2. Spin heat transport coefficients `spinTransportCoeff` -/

/-- Spin heat transport coefficients `Φ_m : T_{x₀} M → End_ℂ(SpinSpace P x₀)` in normal
coordinates and the radially parallel unitary spin frame:
`Φ_0(v) = 1`, `Φ_{m+1}(v) = -∫_0^1 s^m (spinConjLaplacianEnd Φ_m)(s • v) ds`. -/
def spinTransportCoeff (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)) :
    ℕ → TangentSpace I x₀ → (SpinSpace P x₀ →L[ℂ] SpinSpace P x₀)
  | 0, _ => 1
  | m + 1, v =>
      -spinCLMIntegral P x₀
        (fun s ↦ (s ^ m) •
          spinConjLaplacianEnd P S h hcov_ball b
            (spinTransportCoeff P S h hcov_ball b m) (s • v))
        0 1

@[simp]
theorem spinTransportCoeff_zero (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (v : TangentSpace I x₀) :
    spinTransportCoeff P S h hcov_ball b 0 v = 1 :=
  rfl

theorem spinTransportCoeff_succ (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (m : ℕ) (v : TangentSpace I x₀) :
    spinTransportCoeff P S h hcov_ball b (m + 1) v =
      -spinCLMIntegral P x₀
        (fun s ↦ (s ^ m) •
          spinConjLaplacianEnd P S h hcov_ball b
            (spinTransportCoeff P S h hcov_ball b m) (s • v))
        0 1 :=
  rfl

/-- Every spin transport coefficient `Φ_m` is `C^∞` on `Metric.ball 0 r`. -/
theorem contDiffOn_spinTransportCoeff (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)) (m : ℕ) :
    ContDiffOn ℝ ∞
      (fun v ↦ (spinTransportCoeff P S h hcov_ball b m v).restrictScalars ℝ)
      (Metric.ball 0 r) := by
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x₀
  induction m with
  | zero =>
    exact (contDiffOn_const (c := (1 : SpinSpace P x₀ →L[ℝ] SpinSpace P x₀))).congr
      fun _ _ ↦ rfl
  | succ m ih =>
    have hL := contDiffOn_spinConjLaplacianEnd P S h hcov_ball b ih
    let G : TangentSpace I x₀ → ℝ → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
      fun v s ↦ (s ^ m) •
        (spinConjLaplacianEnd P S h hcov_ball b
          (spinTransportCoeff P S h hcov_ball b m) (s • v)).restrictScalars ℝ
    have hG : ContDiffOn ℝ ∞ G.uncurry ((Metric.ball (0 : TangentSpace I x₀) r) ×ˢ
        Set.uIcc (0 : ℝ) 1) := by
      refine (contDiffOn_snd.pow m).smul (hL.comp (contDiffOn_snd.smul contDiffOn_fst) ?_)
      rintro ⟨v, s⟩ ⟨hv, hs⟩
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      simp only [Metric.mem_ball, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans_lt hv
    have hEq : (fun v ↦ (spinTransportCoeff P S h hcov_ball b (m + 1) v).restrictScalars ℝ) =
        fun v ↦ -∫ s in (0 : ℝ)..1, G v s := by
      ext v w
      rw [spinTransportCoeff_succ]
      change (-((spinCLMIntegral P x₀ _ 0 1).restrictScalars ℝ)) w =
        (-∫ s in (0 : ℝ)..1, G v s) w
      rw [neg_apply, neg_apply, spinCLMIntegral_restrictScalars]
      simp [G]
    rw [hEq]
    exact (hG.parametric_intervalIntegral Metric.isOpen_ball).neg

/-- **Exact radial spin transport PDE**:
`(m + 1) • Φ_{m + 1}(v) + fderiv ℝ Φ_{m + 1} v v = -spinConjLaplacianEnd Φ_m v`. -/
theorem spinTransportCoeff_pde (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (m : ℕ) {v : TangentSpace I x₀} (hv : v ∈ Metric.ball 0 r) :
    ((m + 1 : ℕ) : ℝ) • (spinTransportCoeff P S h hcov_ball b (m + 1) v).restrictScalars ℝ +
        fderiv ℝ (fun w ↦ (spinTransportCoeff P S h hcov_ball b (m + 1) w).restrictScalars ℝ)
          v v =
      -(spinConjLaplacianEnd P S h hcov_ball b
        (spinTransportCoeff P S h hcov_ball b m) v).restrictScalars ℝ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x₀) :=
    VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (SpinSpace P) x₀
  let _ : CompleteSpace (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    FiniteDimensional.completeSpace ℝ (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀)
  let F : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) := fun w ↦
    (spinConjLaplacianEnd P S h hcov_ball b
      (spinTransportCoeff P S h hcov_ball b m) w).restrictScalars ℝ
  let G : TangentSpace I x₀ → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) := fun w ↦
    (spinTransportCoeff P S h hcov_ball b (m + 1) w).restrictScalars ℝ
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r) :=
    contDiffOn_spinConjLaplacianEnd P S h hcov_ball b
      (contDiffOn_spinTransportCoeff P S h hcov_ball b m)
  have hG_cd : ContDiffOn ℝ ∞ G (Metric.ball 0 r) :=
    contDiffOn_spinTransportCoeff P S h hcov_ball b (m + 1)
  let φ : ℝ → (SpinSpace P x₀ →L[ℝ] SpinSpace P x₀) :=
    fun s ↦ (s ^ (m + 1)) • G (s • v)
  have hder1 : HasDerivAt φ (((m + 1 : ℕ) : ℝ) • G v + fderiv ℝ G v v) 1 := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hGd : HasFDerivAt G (fderiv ℝ G v) ((1 : ℝ) • v) := by
      simpa using ((hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt
        (by simp)).hasFDerivAt
    have hprod := (hasDerivAt_pow (m + 1) (1 : ℝ)).smul (hGd.comp_hasDerivAt 1 hline)
    refine hprod.congr_deriv ?_
    simp [add_comm]
  have hopen : IsOpen {s : ℝ | 0 < s ∧ s • v ∈ Metric.ball (0 : TangentSpace I x₀) r} :=
    isOpen_Ioi.inter (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const))
  have h1mem : (1 : ℝ) ∈
      {s : ℝ | 0 < s ∧ s • v ∈ Metric.ball (0 : TangentSpace I x₀) r} :=
    ⟨zero_lt_one, by simpa using hv⟩
  have hφ_eq : φ =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ -∫ u in (0 : ℝ)..s, (u ^ m) • F (u • v) := by
    filter_upwards [hopen.mem_nhds h1mem] with s hs
    have hspos : 0 < s := hs.1
    have hsub_int : ∫ t in (0 : ℝ)..1, ((t * s) ^ m) • F ((t * s) • v) =
        s⁻¹ • ∫ u in (0 : ℝ)..s, (u ^ m) • F (u • v) := by
      simpa [zero_mul, one_mul] using intervalIntegral.integral_comp_mul_right
        (fun u : ℝ ↦ (u ^ m) • F (u • v)) hspos.ne' (a := (0 : ℝ)) (b := 1)
    have hGs : G (s • v) = -∫ t in (0 : ℝ)..1, (t ^ m) • F (t • (s • v)) := by
      ext w
      dsimp only [G]
      rw [spinTransportCoeff_succ]
      change (-((spinCLMIntegral P x₀ _ 0 1).restrictScalars ℝ)) w = _
      rw [neg_apply, neg_apply, spinCLMIntegral_restrictScalars]
      simp [F]
    dsimp only [φ]
    rw [hGs, smul_neg]
    congr 1
    rw [pow_succ, mul_comm (s ^ m), mul_smul, ← intervalIntegral.integral_smul]
    have hinside : (fun t : ℝ ↦ (s ^ m) • ((t ^ m) • F (t • (s • v)))) =
        fun t ↦ ((t * s) ^ m) • F ((t * s) • v) := by
      ext t; rw [smul_smul, smul_smul, mul_pow, mul_comm (s ^ m)]
    rw [hinside, hsub_int, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hder2 : HasDerivAt (fun s ↦ -∫ u in (0 : ℝ)..s, (u ^ m) • F (u • v)) (-F v) 1 := by
    have hcont_on : ContinuousOn (fun u : ℝ ↦ (u ^ m) • F (u • v))
        {s : ℝ | 0 < s ∧ s • v ∈ Metric.ball (0 : TangentSpace I x₀) r} :=
      (continuousOn_id.pow m).smul (hF_cd.continuousOn.comp
        (continuousOn_id.smul continuousOn_const) fun _ hu ↦ hu.2)
    have hcont_at : ContinuousAt (fun u : ℝ ↦ (u ^ m) • F (u • v)) 1 :=
      hcont_on.continuousAt (hopen.mem_nhds h1mem)
    have hmeas : StronglyMeasurableAtFilter
        (fun u : ℝ ↦ (u ^ m) • F (u • v)) (𝓝 1) volume :=
      hcont_on.stronglyMeasurableAtFilter hopen 1 h1mem
    have hint_near : ∀ᶠ s in 𝓝 (1 : ℝ),
        IntervalIntegrable (fun u : ℝ ↦ (u ^ m) • F (u • v)) volume 0 s := by
      filter_upwards [hopen.mem_nhds h1mem] with s hs
      refine ((continuousOn_id.pow m).smul (hF_cd.continuousOn.comp
        (continuousOn_id.smul continuousOn_const) fun u hu ↦ ?_)).intervalIntegrable
      have hu0s : 0 ≤ u ∧ u ≤ s := by simpa [Set.uIcc_of_le hs.1.le] using hu
      have hsv : ‖s • v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hs.2
      change u • v ∈ Metric.ball (0 : TangentSpace I x₀) r
      simp only [Metric.mem_ball, dist_zero_right]
      rw [norm_smul, Real.norm_of_nonneg hu0s.1]
      rw [norm_smul, Real.norm_of_nonneg hs.1.le] at hsv
      exact (mul_le_mul_of_nonneg_right hu0s.2 (norm_nonneg v)).trans_lt hsv
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hint_near.self_of_nhds) hmeas hcont_at
    simpa [one_pow, one_smul] using hftc.fun_neg
  exact hder1.unique (hder2.congr_of_eventuallyEq hφ_eq)

/-! ### 3. Getzler symbol of `spinTransportCoeff` and local `Â`-genus theorem -/

private lemma spinPolySymbol_eq_readout {n : ℕ} (I₀ : Finset (Fin n)) (x : Fin n → ℝ)
    (Q : MvPolynomial (Fin n) (EvenExterior n)) :
    let L : EvenExterior n →ₗ[ℝ] ℂ :=
      { toFun := fun r ↦ ((extCoord n I₀ (r : ExteriorAlgebra ℝ (Fin n → ℝ)) : ℝ) : ℂ)
        map_add' := fun a b ↦ by simp [map_add]
        map_smul' := fun c a ↦ by simp [map_smul, Complex.real_smul] }
    spinPolySymbol Q I₀ x = L (evalVec x Q) :=
  rfl

/-- **Getzler symbol of `spinTransportCoeff`**: `Φ_m` has Getzler symbol
`(mehlerQ (k + 1) Ω).coeff m` at weight `2 * m`. -/
theorem hasSpinGetzlerSymbol_spinTransportCoeff (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀)) (m : ℕ) :
    HasSpinGetzlerSymbol P x₀ b r (2 * m)
      (spinTransportCoeff P S h hcov_ball b m)
      (spinPolySymbol ((mehlerQ (k + 1) (curvatureEvenMatrix x₀ b)).coeff m)) := by
  let Ω := curvatureEvenMatrix x₀ b
  have hskew : Ωᵀ = -Ω := curvatureEvenMatrix_skew x₀ b
  have hdeg : ∀ r' s',
      (Ω r' s' : ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ)) ∈
        ⋀[ℝ]^2 (Fin (4 * (k + 1)) → ℝ) :=
    curvatureEvenMatrix_mem_two x₀ b
  induction m with
  | zero =>
    have hsym : spinPolySymbol (1 : MvPolynomial (Fin (4 * (k + 1))) (EvenExterior (4 * (k + 1)))) =
        fun I x ↦ if I = ∅ then 1 else 0 :=
      funext fun I ↦ funext fun x ↦ spinPolySymbol_one I x
    rw [Nat.mul_zero, mehlerQ_coeff_zero (k + 1) Ω hdeg, hsym]
    exact hasSpinGetzlerSymbol_one P x₀ b r
  | succ m ih =>
    have hL := hasSpinGetzlerSymbol_spinConjLaplacianEnd P S h hcov_ball b
      (contDiffOn_spinTransportCoeff P S h hcov_ball b m) ih
    have hL_cd := contDiffOn_spinConjLaplacianEnd P S h hcov_ball b
      (contDiffOn_spinTransportCoeff P S h hcov_ball b m)
    intro I₀
    obtain ⟨H, hH_cd, hH_eq, hH_zero⟩ := hL I₀
    let g : ℝ × (Fin (4 * (k + 1)) → ℝ) → ℂ := fun q ↦
      -∫ s in (0 : ℝ)..1, (s ^ m) • H (q.1, s • q.2)
    have hg_cd : ContDiffOn ℝ ∞ g (getzlerDom b r) := by
      let G : (ℝ × (Fin (4 * (k + 1)) → ℝ)) → ℝ → ℂ := fun q s ↦
        (s ^ m) • H (q.1, s • q.2)
      have hG : ContDiffOn ℝ ∞ G.uncurry ((getzlerDom b r) ×ˢ Set.uIcc (0 : ℝ) 1) := by
        refine (contDiffOn_snd.pow m).smul (hH_cd.comp
          (((contDiff_fst.comp contDiff_fst).prodMk
            (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))).contDiffOn) ?_)
        rintro ⟨⟨u, x⟩, s⟩ ⟨hq, hs⟩
        exact mem_getzlerDom_smul_right b hq hs
      exact (hG.parametric_intervalIntegral (isOpen_getzlerDom b r)).neg
    refine ⟨g, hg_cd, fun u x hq ↦ ?_, fun x ↦ ?_⟩
    · have hint : IntervalIntegrable (fun s : ℝ ↦
          ((s ^ m) • spinConjLaplacianEnd P S h hcov_ball b
            (spinTransportCoeff P S h hcov_ball b m)
            (s • coordVec b (u • x))).restrictScalars ℝ) volume (0 : ℝ) 1 := by
        refine ((continuousOn_id.pow m).smul (hL_cd.continuousOn.comp
          (continuousOn_id.smul continuousOn_const) fun s hs ↦ ?_)).intervalIntegrable
        have hmem := mem_getzlerDom_smul_right b hq hs
        rw [getzlerDom_def, Set.mem_ofPred_eq] at hmem
        change s • coordVec b (u • x) ∈ Metric.ball (0 : TangentSpace I x₀) r
        rw [← coordVec_smul, smul_comm]
        exact hmem
      rw [spinTransportCoeff_succ, ← spinCliffCoeffCLM_apply,
        ContinuousLinearMap.restrictScalars_neg, map_neg, spinCliffCoeffCLM_apply,
        spinCliffCoeff_spinCLMIntegral P x₀ b (spinMaskOfFinset I₀) hint,
        smul_neg]
      dsimp only [g]
      simp_rw [smul_neg, ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hqs := mem_getzlerDom_smul_right b hq hs
      have harg : s • coordVec b (u • x) = coordVec b (u • (s • x)) := by
        rw [← coordVec_smul, smul_comm s u x]
      rw [spinCliffCoeff_smul_real, harg, smul_comm (u ^ (2 * (m + 1))) (s ^ m),
        show 2 * (m + 1) = 2 * m + 2 by omega, hH_eq u (s • x) hqs,
        smul_comm (s ^ m) (u ^ I₀.card)]
    · dsimp only [g]
      simp_rw [hH_zero]
      let L : EvenExterior (4 * (k + 1)) →ₗ[ℝ] ℂ :=
        { toFun := fun r' ↦
            ((extCoord (4 * (k + 1)) I₀ (r' : ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ)) :
              ℝ) : ℂ)
          map_add' := fun a b' ↦ by simp [map_add]
          map_smul' := fun c a ↦ by simp [map_smul, Complex.real_smul] }
      have hrad := radial_integral_mehlerQ (k + 1) Ω hskew hdeg L x (Nat.succ_pos m)
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel,
        spinPolySymbol_eq_readout, Ω] using hrad.symm

/-- **Local vanishing below top order**: for `m < 2 * (k + 1)`, `tr(τ ∘ Φ_m(0)) = 0`. -/
theorem trace_spinChirality_spinTransportCoeff_zero_of_lt (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (hb : riemannianVolumeForm o x₀ b = 1) {m : ℕ} (hm : m < 2 * (k + 1)) :
    LinearMap.trace ℂ (SpinSpace P x₀)
        ((spinChirality hD x₀).comp (spinTransportCoeff P S h hcov_ball b m 0)).toLinearMap =
      0 := by
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  rw [trace_spinChirality_comp_eq_spinCliffCoeff_univ P x₀ b hb,
    hasSpinGetzlerSymbol_spinCliffCoeff_univ_zero_of_lt hr (by omega)
      (hasSpinGetzlerSymbol_spinTransportCoeff P S h hcov_ball b m),
    mul_zero]

/-- **Local Atiyah–Singer `Â`-genus theorem (spin heat transport form)**:
`(4π)^{-2(k+1)} tr(τ ∘ Φ_{2(k+1)}(0)) = aHatDensity I M (k + 1) hdim o x₀`. -/
theorem trace_spinChirality_spinTransportCoeff_zero_top (P : SpinHermitianPair hD)
    (S : SpinCliffordConnection hD P) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball :
      ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
        HasRadialFrameCover I (Fpos × Fneg) (SpinSpace P) x₀ v)
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (b : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x₀))
    (hb : riemannianVolumeForm o x₀ b = 1) :
    (((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ : ℂ) *
        LinearMap.trace ℂ (SpinSpace P x₀)
          ((spinChirality hD x₀).comp
            (spinTransportCoeff P S h hcov_ball b (2 * (k + 1)) 0)).toLinearMap =
      ((aHatDensity I M (k + 1) hdim o x₀ : ℝ) : ℂ) := by
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  let Ω := curvatureEvenMatrix x₀ b
  have hdeg : ∀ r' s',
      (Ω r' s' : ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ)) ∈
        ⋀[ℝ]^2 (Fin (4 * (k + 1)) → ℝ) :=
    curvatureEvenMatrix_mem_two x₀ b
  rw [trace_spinChirality_comp_eq_spinCliffCoeff_univ P x₀ b hb,
    hasSpinGetzlerSymbol_spinCliffCoeff_univ_zero_of_eq hr
      (by simpa [show 2 * (2 * (k + 1)) = 4 * (k + 1) by omega] using
        hasSpinGetzlerSymbol_spinTransportCoeff P S h hcov_ball b (2 * (k + 1))),
    spinPolySymbol_def, evalVec_zero, extCoord_univ]
  have htop := mehlerQ_top_eval_zero (k + 1) Ω hdeg
  rw [curvatureEvenMatrix_val,
    ← chernWeilGenusDensity_eq_of_posOrthonormalBasis I M (k + 1) hdim o (aHatSeries ℚ)
      x₀ b hb,
    ← aHatDensity_def] at htop
  rw [← htop]
  push_cast
  have h4pi : (4 * Real.pi : ℂ) ^ (2 * (k + 1)) =
      (2 : ℂ) ^ (2 * (k + 1)) * ((2 : ℂ) * Real.pi) ^ (2 * (k + 1)) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h4pi, mul_inv]
  have h2ne : (2 : ℂ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (((2 : ℂ) ^ (2 * (k + 1)))⁻¹ * (((2 : ℂ) * Real.pi) ^ (2 * (k + 1)))⁻¹) *
        ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k + 1)) *
          ((topExteriorCoeff (4 * (k + 1))
            (((MvPolynomial.constantCoeff ((mehlerQ (k + 1) Ω).coeff (2 * (k + 1))) :
              EvenExterior (4 * (k + 1))) :
                ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ))) : ℝ) : ℂ)) =
      (((2 : ℂ) ^ (2 * (k + 1)))⁻¹ * (2 : ℂ) ^ (2 * (k + 1))) *
        (((-1 : ℂ) ^ (k + 1) / ((2 : ℂ) * Real.pi) ^ (2 * (k + 1))) *
          ((topExteriorCoeff (4 * (k + 1))
            (((MvPolynomial.constantCoeff ((mehlerQ (k + 1) Ω).coeff (2 * (k + 1))) :
              EvenExterior (4 * (k + 1))) :
                ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ))) : ℝ) : ℂ)) := by
      rw [div_eq_mul_inv]; ring
    _ = ((-1 : ℂ) ^ (k + 1) / ((2 : ℂ) * Real.pi) ^ (2 * (k + 1))) *
          ((topExteriorCoeff (4 * (k + 1))
            (((MvPolynomial.constantCoeff ((mehlerQ (k + 1) Ω).coeff (2 * (k + 1))) :
              EvenExterior (4 * (k + 1))) :
                ExteriorAlgebra ℝ (Fin (4 * (k + 1)) → ℝ))) : ℝ) : ℂ) := by
      rw [inv_mul_cancel₀ h2ne, one_mul]

end SpinTransportSection

end IndexTheory

end
