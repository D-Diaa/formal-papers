module

public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckEntropy
import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckEvolution
import PaperLib.Probability.HypoellipticDiffusion.LangevinNessProof

/-!
# Stationary Non-Equilibrium States and Fokker–Planck Evolutions for Hypoelliptic Langevin Chains

This module develops finite-dissipation initial densities, (under standard Lean axioms) isothermal
equilibrium theory
for linear-bulk boundary-driven Langevin–Hamiltonian diffusions, (under standard Lean axioms)
base-case witnesses and
hypothesis-sharpness counterexamples (failure of uniqueness without hypoellipticity on the
decoupled three-site chain and failure of smooth Fokker–Planck evolution under an admissible
infinite-Fisher oscillatory initial density), the canonical Bernardin–Olla stationary NESS
`megatheorem` pillar, the (under standard Lean axioms) Letizia–Olla smooth Fokker–Planck evolution
theorem, and their
standard consequences (all in `namespace ProbabilityTheory`).

## Main declarations

- Finite-dissipation initial densities: `IsFiniteDissipationInitialDensity`,
  `isFiniteDissipationInitialDensity_const_one`,
  `isFiniteDissipationInitialDensity_twoBathForcedDensity`,
  `not_isFiniteDissipationInitialDensity_zero`.
- Linear-bulk isothermal theory: `isLinearMap_twoBathLangevin_A₀`,
  `isLinearMap_threeSiteHarmonicDrift`, `isLinearMap_decoupledThreeSiteLangevin_A₀`,
  `BoundaryLangevinDiffusion.isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear`,
  `BoundaryLangevinDiffusion.isFokkerPlanckLangevinEvolution_gaussianRefMeasure_of_isLinear`.
- Base cases and sharpness witnesses (under standard Lean axioms):
  `exists_stationaryLangevinNESS_twoBath_forced`,
  `exists_stationaryLangevinNESS_threeSiteHarmonic_equilibrium`,
  `exists_fokkerPlanckEvolution_twoBath_forced`,
  `exists_fokkerPlanckEvolution_threeSiteHarmonic_equilibrium`, `decoupledShiftedMeasure`,
  `isGeneratorStationaryMeasure_decoupledThreeSite_shifted`,
  `decoupledShiftedMeasure_ne_gaussianRefMeasure`,
  `not_exists_unique_isGeneratorStationaryMeasure_decoupledThreeSite`, `oscillatoryProfile`,
  `oscillatoryNormConst`, `oscillatoryInitialDensity`,
  `isAdmissibleInitialDensity_oscillatoryInitialDensity`,
  `not_isFiniteDissipationInitialDensity_oscillatoryInitialDensity`,
  `not_exists_fokkerPlanckEvolution_oscillatoryInitialDensity`,
  `not_exists_fokkerPlanckEvolution_zero_initial`.
- Canonical `megatheorem` pillar: `BoundaryLangevinDiffusion.exists_unique_stationaryNESS`.
- standard Lean axioms Fokker–Planck evolution theorem and corollaries:
  `BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution`,
  `BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_const_one`,
  `BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_lyapunov`.
- `@[megatheorem_corollary]` consequences: `BoundaryLangevinDiffusion.exists_stationaryNESS`,
  `BoundaryLangevinDiffusion.unique_isGeneratorStationaryMeasure`,
  `BoundaryLangevinDiffusion.eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_of_eq_temp`,
  `eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_twoBath_equilibrium`,
  `eq_twoBathForcedMeasure_of_isGeneratorStationaryMeasure_twoBath_forced`,
  `eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_threeSiteHarmonic_equilibrium`,
  `BoundaryLangevinDiffusion.exists_stationaryNESS_totalDissipation_eq_zero`,
  `BoundaryLangevinDiffusion.exists_stationaryNESS_absolutelyContinuous_volume`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ProbabilityTheory

universe u v

/-! ### Section 1: Finite-Dissipation Initial Densities and Linear-Bulk Isothermal Theory -/

section FiniteDissipationInitialDensities

/-- Admissible smooth strictly positive initial density $f_0$ relative to
`gaussianRefMeasure ι B.TPlus` whose right-bath Fisher, bulk Dirichlet, and left-bath tilted
Fisher dissipation integrands are all integrable. -/
def IsFiniteDissipationInitialDensity {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) : Prop :=
  IsAdmissibleInitialDensity B.TPlus f₀ ∧
    Integrable (fun x ↦ (coordPartial B.iPlus f₀ x) ^ 2 / f₀ x) (gaussianRefMeasure ι B.TPlus) ∧
    (∀ k : κ, Integrable (fun x ↦ (vecFieldAct (B.X k) f₀ x) ^ 2 / f₀ x)
      (gaussianRefMeasure ι B.TPlus)) ∧
    Integrable (fun x ↦
      (coordPartial B.iMinus (fun y ↦ f₀ y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        (f₀ x / gaussianRefRatio ι B.TMinus B.TPlus x)) (gaussianRefMeasure ι B.TMinus)

/-- Definitional characterization of `ProbabilityTheory.IsFiniteDissipationInitialDensity`. -/
@[simp, grind =] lemma isFiniteDissipationInitialDensity_iff {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ) (f₀ : (ι → ℝ) → ℝ) :
    IsFiniteDissipationInitialDensity B f₀ ↔ IsAdmissibleInitialDensity B.TPlus f₀ ∧
      Integrable (fun x ↦ (coordPartial B.iPlus f₀ x) ^ 2 / f₀ x) (gaussianRefMeasure ι B.TPlus) ∧
      (∀ k : κ, Integrable (fun x ↦ (vecFieldAct (B.X k) f₀ x) ^ 2 / f₀ x)
        (gaussianRefMeasure ι B.TPlus)) ∧
      Integrable (fun x ↦
        (coordPartial B.iMinus (fun y ↦ f₀ y / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
          (f₀ x / gaussianRefRatio ι B.TMinus B.TPlus x)) (gaussianRefMeasure ι B.TMinus) := Iff.rfl

/-- Every finite-dissipation initial density satisfies `IsAdmissibleInitialDensity B.TPlus`. -/
lemma IsFiniteDissipationInitialDensity.isAdmissibleInitialDensity {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] {B : BoundaryLangevinDiffusion ι κ} {f₀ : (ι → ℝ) → ℝ}
    (hf₀ : IsFiniteDissipationInitialDensity B f₀) : IsAdmissibleInitialDensity B.TPlus f₀ := hf₀.1

/-- Along any `IsFokkerPlanckLangevinEvolution`, `f 0` satisfies
`IsFiniteDissipationInitialDensity B`. -/
theorem IsFokkerPlanckLangevinEvolution.isFiniteDissipationInitialDensity_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {B : BoundaryLangevinDiffusion ι κ}
    {μ : ℝ → Measure (ι → ℝ)} {f : ℝ → (ι → ℝ) → ℝ}
    (hevol : IsFokkerPlanckLangevinEvolution B μ f) : IsFiniteDissipationInitialDensity B (f 0) :=
  ⟨hevol.isAdmissibleInitialDensity_zero, hevol.2.2.1.1 0 le_rfl,
    fun k ↦ hevol.2.2.2.1 k 0 le_rfl, hevol.2.2.2.2.1.1 0 le_rfl⟩

/-- Every smooth stationary NESS density $f_{\mathrm{ss}}$ with $f_{\mathrm{ss}} \log
f_{\mathrm{ss}} \in L^1(\nu_{T_+})$ satisfies `IsFiniteDissipationInitialDensity B`. -/
theorem IsStationaryLangevinNESS.isFiniteDissipationInitialDensity {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {B : BoundaryLangevinDiffusion ι κ} {μ_ss : Measure (ι → ℝ)}
    {f_ss : (ι → ℝ) → ℝ} (hss : IsStationaryLangevinNESS B μ_ss f_ss)
    (hflog : Integrable (fun x ↦ f_ss x * Real.log (f_ss x)) (gaussianRefMeasure ι B.TPlus)) :
    IsFiniteDissipationInitialDensity B f_ss := by
  rcases (isStationaryLangevinNESS_iff B μ_ss f_ss).mp hss with
    ⟨_, hfs, hfpos, hmass, _, hpoly, hfish, hbulk, htilt, _⟩
  exact ⟨⟨hfs, hfpos, hmass, fun hGc hGp ↦ (hpoly hGc hGp).2.1, hflog⟩, hfish, hbulk, htilt⟩

private lemma halfSumSq_update {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι)
    (t : ℝ) : halfSumSq (Function.update x i t) =
      halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2 := by
  have hsum : ∑ j : ι, (Function.update x i t j) ^ 2 = (∑ j : ι, (x j) ^ 2) - (x i) ^ 2 + t ^ 2 :=
    by
    have h1 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (Function.update x i t j) ^ 2)
      (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun j : ι ↦ (x j) ^ 2) (Finset.mem_univ i)
    have her : ∑ j ∈ Finset.univ.erase i, (Function.update x i t j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, her] at h1; linarith
  simp only [halfSumSq_apply, hsum]; ring

private lemma coordPartial_inv_gaussianRefRatio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {TMinus TPlus : ℝ≥0} (hTm : TMinus ≠ 0) (hTp : TPlus ≠ 0) (i : ι) (x : ι → ℝ) :
    coordPartial i (fun y ↦ (1 : ℝ) / gaussianRefRatio ι TMinus TPlus y) x =
      ((TMinus : ℝ)⁻¹ - (TPlus : ℝ)⁻¹) * x i * ((1 : ℝ) / gaussianRefRatio ι TMinus TPlus x) := by
  set a : ℝ := (TMinus : ℝ)⁻¹ - (TPlus : ℝ)⁻¹
  set c : ℝ := (2 * Real.pi * (TPlus : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2) /
      (2 * Real.pi * (TMinus : ℝ)) ^ (-(Fintype.card ι : ℝ) / 2)
  have hq : ∀ y : ι → ℝ, (1 : ℝ) / gaussianRefRatio ι TMinus TPlus y =
      c * Real.exp (a * halfSumSq y) := fun y ↦ by
    rw [gaussianRefRatio_apply, one_div_div, gaussianRefDensity_eq_exp_halfSumSq hTp y,
      gaussianRefDensity_eq_exp_halfSumSq hTm y, mul_div_mul_comm, ← Real.exp_sub]
    congr 1; congr 1; dsimp only [a]; ring
  rw [coordPartial_eq_deriv_update, hq x, show (fun t : ℝ ↦ (1 : ℝ) /
      gaussianRefRatio ι TMinus TPlus (Function.update x i t)) =
      fun t : ℝ ↦ c * Real.exp (a * (halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2))
      from funext fun t ↦ by rw [hq, halfSumSq_update]]
  have hd_arg : HasDerivAt
      (fun t : ℝ ↦ a * (halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * t ^ 2))
      (a * x i) (x i) :=
    ((((by simpa using hasDerivAt_pow 2 (x i) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i)
      ).const_mul (1 / 2 : ℝ)).const_add (halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2)
      ).const_mul a).congr_deriv (by ring)
  exact ((hd_arg.exp.const_mul c).congr_deriv (by
    rw [show halfSumSq x - (1 / 2 : ℝ) * (x i) ^ 2 + (1 / 2 : ℝ) * (x i) ^ 2 = halfSumSq x by ring]
    ring) : HasDerivAt _ (a * x i * (c * Real.exp (a * halfSumSq x))) (x i)).deriv

/-- For every `B : BoundaryLangevinDiffusion ι κ` (even when $T_- \ne T_+$), the constant unit
density $f_0 \equiv 1$ satisfies `IsFiniteDissipationInitialDensity B`. -/
theorem isFiniteDissipationInitialDensity_const_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : IsFiniteDissipationInitialDensity B (fun _ ↦ 1) := by
  refine ⟨isAdmissibleInitialDensity_const_one B.TPlus, by simp, fun _ ↦ by simp, ?_⟩
  rw [integrable_gaussianRefMeasure_iff_mul_ratio B.TMinus_ne_zero B.TPlus_ne_zero]
  set a : ℝ := (B.TMinus : ℝ)⁻¹ - (B.TPlus : ℝ)⁻¹
  have hpt : (fun x : ι → ℝ ↦
      (coordPartial B.iMinus (fun y ↦ (1 : ℝ) / gaussianRefRatio ι B.TMinus B.TPlus y) x) ^ 2 /
        ((1 : ℝ) / gaussianRefRatio ι B.TMinus B.TPlus x) * gaussianRefRatio ι B.TMinus B.TPlus x)
      = fun x : ι → ℝ ↦ a ^ 2 * (x B.iMinus) ^ 2 := funext fun x ↦ by
    rw [coordPartial_inv_gaussianRefRatio B.TMinus_ne_zero B.TPlus_ne_zero B.iMinus x]
    have hr0 := (gaussianRefRatio_pos B.TMinus_ne_zero B.TPlus_ne_zero x).ne'
    dsimp only [a]; field_simp
  rw [hpt]
  exact (integrable_gaussianRefMeasure_of_hasPolynomialGrowth B.TPlus
    (isAdmissibleObservable_eval_sq B.iMinus).contDiff.continuous
    (isAdmissibleObservable_eval_sq B.iMinus).hasPolynomialGrowth).const_mul (a ^ 2)

/-- Non-constant positive witness: `twoBathForcedDensity T τ₀` has finite dissipation for the
forced two-bath diffusion. -/
theorem isFiniteDissipationInitialDensity_twoBathForcedDensity (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    IsFiniteDissipationInitialDensity (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const)
      (twoBathForcedDensity T τ₀) :=
  (isFokkerPlanckLangevinEvolution_twoBath_forced T τ₀).isFiniteDissipationInitialDensity_zero

/-- The identically zero function fails `IsFiniteDissipationInitialDensity` for every `B`. -/
theorem not_isFiniteDissipationInitialDensity_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : ¬ IsFiniteDissipationInitialDensity B 0 := fun h ↦
  not_isAdmissibleInitialDensity_zero B.TPlus h.isAdmissibleInitialDensity

end FiniteDissipationInitialDensities

section LinearBulkIsothermalTheory

/-- The unforced drift of `twoBathLangevin` is $\mathbb{R}$-linear. -/
theorem isLinearMap_twoBathLangevin_A₀ (TMinus TPlus : ℝ≥0) [NeZero TMinus] [NeZero TPlus]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    IsLinearMap ℝ (twoBathLangevin TMinus TPlus τExt hτ).A₀ :=
  ⟨fun _ _ ↦ (add_zero 0).symm, fun _ _ ↦ (smul_zero _).symm⟩

/-- The coupled three-site harmonic drift `threeSiteHarmonicDrift` is $\mathbb{R}$-linear. -/
theorem isLinearMap_threeSiteHarmonicDrift : IsLinearMap ℝ threeSiteHarmonicDrift :=
  ⟨fun x y ↦ by ext i; fin_cases i <;> simp [threeSiteHarmonicDrift_apply, sub_add_sub_comm,
      neg_add_rev, add_comm],
   fun c x ↦ by ext i; fin_cases i <;> simp [threeSiteHarmonicDrift_apply, mul_sub]⟩

/-- The unforced drift of `decoupledThreeSiteLangevin` is $\mathbb{R}$-linear. -/
theorem isLinearMap_decoupledThreeSiteLangevin_A₀ (TMinus TPlus : ℝ≥0) [NeZero TMinus]
    [NeZero TPlus] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) :
    IsLinearMap ℝ (decoupledThreeSiteLangevin TMinus TPlus τExt hτ).A₀ :=
  ⟨fun _ _ ↦ (add_zero 0).symm, fun _ _ ↦ (smul_zero _).symm⟩

private lemma linear_skew_matrix_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0) (i j : ι) :
    M (Pi.single i 1) j = -M (Pi.single j 1) i := by
  have hdiag : ∀ k : ι, M (Pi.single k 1) k = 0 := fun k ↦ by
    simpa [Pi.single_apply] using hM_skew (Pi.single k 1)
  have h := hM_skew (Pi.single i 1 + Pi.single j 1)
  rw [hM_lin.map_add] at h; simp only [Pi.add_apply] at h
  have hsum : ∀ u v : ι → ℝ,
      ∑ k : ι, ((Pi.single i (1 : ℝ) : ι → ℝ) k + (Pi.single j (1 : ℝ) : ι → ℝ) k) *
        (u k + v k) = u i + v i + (u j + v j) := fun u v ↦ by
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, hdiag i, hdiag j] at h; linarith

private lemma linear_vecFieldAct_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (ι → ℝ) → (ι → ℝ)} (hM_lin : IsLinearMap ℝ M)
    {H : (ι → ℝ) → ℝ} {x : ι → ℝ} (hH : DifferentiableAt ℝ H x) :
    vecFieldAct M H x =
      ∑ i : ι, ∑ j : ι, M (Pi.single j 1) i * (x j * coordPartial i H x) := by
  have hpi : ∀ y : ι → ℝ, y = ∑ j : ι, y j • Pi.single j (1 : ℝ) := fun y ↦ by
    ext k; simp [Pi.single_apply]
  have hMx : M x = ∑ j : ι, x j • M (Pi.single j 1) := by
    conv_lhs => rw [hpi x]
    change (IsLinearMap.mk' M hM_lin) (∑ j : ι, x j • Pi.single j (1 : ℝ)) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hM_lin.map_smul (x j) (Pi.single j 1)
  have hMxi : ∀ i : ι, M x i = ∑ j : ι, x j * M (Pi.single j 1) i := fun i ↦ by
    rw [hMx, Finset.sum_apply]; rfl
  rw [vecFieldAct_eq_fderiv M hH]; conv_lhs => rw [hpi (M x)]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← hH.lineDeriv_eq_fderiv, ← coordPartial_apply, hMxi i,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_and_integral_skewLinear_vecFieldAct_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ℝ≥0} (hT : T ≠ 0) {M : (ι → ℝ) → (ι → ℝ)}
    (hM_lin : IsLinearMap ℝ M) (hM_skew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0)
    {H : (ι → ℝ) → ℝ} (hH_smooth : ContDiff ℝ ∞ H) (hH_poly : HasPolynomialGrowth H)
    (hH_cp : ∀ i : ι, HasPolynomialGrowth (coordPartial i H)) :
    Integrable (vecFieldAct M H) (gaussianRefMeasure ι T) ∧
      ∫ x, vecFieldAct M H x ∂(gaussianRefMeasure ι T) = 0 := by
  have hdH : Differentiable ℝ H := hH_smooth.differentiable (by simp)
  have hexp : vecFieldAct M H =
      fun x ↦ ∑ i : ι, ∑ j : ι, M (Pi.single j 1) i * (x j * coordPartial i H x) :=
    funext fun x ↦ linear_vecFieldAct_expand hM_lin (hdH x)
  have hterm_int : ∀ i j : ι,
      Integrable (fun x : ι → ℝ ↦ x j * coordPartial i H x) (gaussianRefMeasure ι T) :=
    fun i j ↦ integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
      ((continuous_apply j).fun_mul (contDiff_coordPartial i hH_smooth).continuous)
      ((hH_cp i).eval_mul j)
  have hint_inner : ∀ i : ι,
      Integrable (fun x : ι → ℝ ↦ ∑ j : ι, M (Pi.single j 1) i * (x j * coordPartial i H x))
        (gaussianRefMeasure ι T) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hterm_int i j).const_mul _
  refine ⟨hexp ▸ integrable_finsetSum Finset.univ fun i _ ↦ hint_inner i, ?_⟩
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  have hinner_eq : ∀ i : ι,
      ∫ x, (∑ j : ι, M (Pi.single j 1) i * (x j * coordPartial i H x)) ∂(gaussianRefMeasure ι T) =
        ∑ j : ι, M (Pi.single j 1) i * ∫ x, x j * coordPartial i H x ∂(gaussianRefMeasure ι T) :=
    fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hterm_int i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  simp_rw [hinner_eq]
  have hsymm : ∀ i j : ι, ∫ x, x j * coordPartial i H x ∂(gaussianRefMeasure ι T) =
      ∫ x, x i * coordPartial j H x ∂(gaussianRefMeasure ι T) := fun i j ↦ by
    by_cases hij : j = i
    · subst hij; rfl
    · have hstein : ∀ {a b : ι}, b ≠ a →
          ∫ x, x b * coordPartial a H x ∂(gaussianRefMeasure ι T) =
            (T : ℝ)⁻¹ * ∫ x, x a * (x b * H x) ∂(gaussianRefMeasure ι T) := fun {a b} hba ↦ by
        have hab_int := integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
          ((continuous_apply a).mul ((continuous_apply b).mul hH_smooth.continuous))
          ((hH_poly.eval_mul b).eval_mul a)
        have hcp : coordPartial a (fun x : ι → ℝ ↦ x b * H x) = fun x ↦ x b * coordPartial a H x :=
          coordPartial_mul_of_left_zero a (fun _ ↦ by simp [Function.update_of_ne hba])
            (fun x ↦ hdH.comp (differentiable_update_coord x a))
            (fun _ ↦ by simp [coordPartial_eval, hba])
        have hibp := integral_coordPartial_of_differentiable a hT
          ((differentiable_apply b).fun_mul hdH) (by rw [hcp]; exact hterm_int a b) hab_int
        rwa [hcp] at hibp
      rw [hstein hij, hstein (Ne.symm hij)]
      congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_left_comm (x i) (x j) (H x))
  set S : ℝ := ∑ i : ι, ∑ j : ι, M (Pi.single j 1) i *
      ∫ x, x j * coordPartial i H x ∂(gaussianRefMeasure ι T)
  have hS_neg : S = -S := by
    dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linear_skew_matrix_antisymm hM_lin hM_skew i j, hsymm j i]; ring
  linarith

private lemma hasPolynomialGrowth_vecFieldAct_of_poly {ι : Type*} [Fintype ι]
    {V : (ι → ℝ) → (ι → ℝ)} {F : (ι → ℝ) → ℝ} (hV : HasPolynomialGrowth V)
    (hF : IsAdmissibleObservable F) : HasPolynomialGrowth (vecFieldAct V F) := by
  rw [← hasPolynomialGrowth_norm_iff] at hV; rcases hF with ⟨hcF, _, hd1F, _⟩
  refine HasPolynomialGrowth.of_le (hd1F.mul hV) fun x ↦ ?_
  rw [vecFieldAct_eq_fderiv V ((hcF.differentiable (by simp)) x)]
  exact (fderiv ℝ F x).le_opNorm (V x)

private lemma hasPolynomialGrowth_coordPartial_vecFieldAct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : (ι → ℝ) → (ι → ℝ)} {F : (ι → ℝ) → ℝ} (hcV : ContDiff ℝ ∞ V)
    (hV : HasPolynomialGrowth V) (hdV : HasPolynomialGrowth (fderiv ℝ V))
    (hF : IsAdmissibleObservable F) (m : ι) :
    HasPolynomialGrowth (coordPartial m (vecFieldAct V F)) := by
  rw [← hasPolynomialGrowth_norm_iff] at hV hdV; rcases hF with ⟨hcF, _, hd1F, hd2F⟩
  have hdfF : Differentiable ℝ (fderiv ℝ F) :=
    (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hdfV : Differentiable ℝ V := hcV.differentiable (by simp)
  have hVF_eq : vecFieldAct V F = fun y ↦ fderiv ℝ F y (V y) :=
    funext fun y ↦ vecFieldAct_eq_fderiv V ((hcF.differentiable (by simp)) y)
  let e : ι → ℝ := Pi.single m 1
  have he_norm : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    by_cases h : j = m <;> simp [e, h]
  refine HasPolynomialGrowth.of_le ((hd1F.mul hdV).add (hd2F.mul hV)) fun x ↦ ?_
  rw [coordPartial_apply, hVF_eq, ((hdfF x).clm_apply (hdfV x)).lineDeriv_eq_fderiv,
    fderiv_clm_apply (hdfF x) (hdfV x)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hb1 : |fderiv ℝ F x (fderiv ℝ V x e)| ≤ ‖fderiv ℝ F x‖ * ‖fderiv ℝ V x‖ :=
    ((fderiv ℝ F x).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (((fderiv ℝ V x).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he_norm))
      (norm_nonneg _)
  have hb2 : |fderiv ℝ (fderiv ℝ F) x e (V x)| ≤ ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖V x‖ :=
    ((fderiv ℝ (fderiv ℝ F) x e).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ F) x).le_opNorm e).trans
        (mul_le_of_le_one_right (norm_nonneg _) he_norm)) (norm_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

/-- General (under standard Lean axioms) isothermal equilibrium theorem for linear-bulk diffusions:
whenever
`B : BoundaryLangevinDiffusion ι κ` has $\mathbb{R}$-linear drift $A_0$ and bulk fields $X_k$
with equal bath temperatures $T_- = T_+$ and vanishing boundary force $\tau_{\mathrm{ext}}(0) = 0$,
the homogeneous Gaussian reference state $(\nu_{T_+}, 1)$ is a smooth stationary NESS. -/
theorem BoundaryLangevinDiffusion.isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hT : B.TMinus = B.TPlus) (hτ : B.τExt 0 = 0) :
    IsStationaryLangevinNESS B (gaussianRefMeasure ι B.TPlus) (fun _ ↦ 1) := by
  refine isStationaryLangevinNESS_unit_of_integral_generatorAt_eq_zero B hT hτ fun {F} hF ↦ ?_
  have hdr_eq : B.driftAt 0 = B.A₀ := funext fun x ↦ by
    simp [BoundaryLangevinDiffusion.driftAt_apply, hτ]
  obtain ⟨hiA, hzA⟩ := integrable_and_integral_skewLinear_vecFieldAct_eq_zero B.TPlus_ne_zero
    hA₀ B.sum_mul_A₀_eq_zero hF.contDiff hF.hasPolynomialGrowth
    (fun i ↦ (hF.coordPartial_contDiff_and_poly i).2.1)
  have hXk : ∀ k : κ,
      Integrable (vecFieldAct (B.X k) (vecFieldAct (B.X k) F)) (gaussianRefMeasure ι B.TPlus) ∧
      ∫ x, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x ∂(gaussianRefMeasure ι B.TPlus) = 0 :=
    fun k ↦ integrable_and_integral_skewLinear_vecFieldAct_eq_zero B.TPlus_ne_zero
      (hX k) (B.sum_mul_X_eq_zero k) (contDiff_vecFieldAct (B.contDiff_X k) hF.contDiff)
      (hasPolynomialGrowth_vecFieldAct_of_poly (B.polyGrowth_X k) hF)
      (hasPolynomialGrowth_coordPartial_vecFieldAct (B.contDiff_X k) (B.polyGrowth_X k)
        (B.polyGrowth_fderiv_X k) hF)
  have hi_bulk : Integrable (fun x ↦ ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x)
      (gaussianRefMeasure ι B.TPlus) := integrable_finsetSum Finset.univ fun k _ ↦ (hXk k).1
  have hz_bulk : ∫ x, (∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x)
      ∂(gaussianRefMeasure ι B.TPlus) = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hXk k).1]
    exact Finset.sum_eq_zero fun k _ ↦ (hXk k).2
  obtain ⟨hi_m, hz_m⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero B.iMinus B.TPlus hF
  obtain ⟨hi_p, hz_p⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero B.iPlus B.TPlus hF
  have hgen_eq : ∀ x : ι → ℝ, B.generatorAt 0 F x = B.scale * ((vecFieldAct B.A₀ F x +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x) +
      (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TPlus F x +
        coordOrnsteinUhlenbeck B.iPlus B.TPlus F x)) := fun x ↦ by
    rw [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hdr_eq, hT]
  have hi1 : Integrable (fun x ↦ vecFieldAct B.A₀ F x +
      (B.γ / 2) * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) F) x)
      (gaussianRefMeasure ι B.TPlus) := hiA.add (hi_bulk.const_mul (B.γ / 2))
  have hi2 : Integrable (fun x ↦ (B.γTilde / 2) * (coordOrnsteinUhlenbeck B.iMinus B.TPlus F x +
      coordOrnsteinUhlenbeck B.iPlus B.TPlus F x))
      (gaussianRefMeasure ι B.TPlus) := (hi_m.add hi_p).const_mul (B.γTilde / 2)
  simp_rw [hgen_eq]
  rw [integral_const_mul, integral_add hi1 hi2, integral_add hiA (hi_bulk.const_mul (B.γ / 2)),
    integral_const_mul, integral_const_mul, integral_add hi_m hi_p, hzA, hz_bulk, hz_m, hz_p]; ring

/-- General (under standard Lean axioms) isothermal Fokker–Planck evolution theorem for linear-bulk
diffusions:
whenever `B : BoundaryLangevinDiffusion ι κ` has $\mathbb{R}$-linear drift $A_0$ and bulk fields
$X_k$ with $T_- = T_+$ and $\tau_{\mathrm{ext}}(t) = 0$ for all $t \ge 0$, the constant Gaussian
family $(\nu_{T_+}, 1)_{t \ge 0}$ is a smooth Fokker–Planck density evolution. -/
theorem BoundaryLangevinDiffusion.isFokkerPlanckLangevinEvolution_gaussianRefMeasure_of_isLinear
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hT : B.TMinus = B.TPlus) (hτ : ∀ t ≥ 0, B.τExt t = 0) :
    IsFokkerPlanckLangevinEvolution B (fun _ ↦ gaussianRefMeasure ι B.TPlus) (fun _ _ ↦ 1) :=
  (B.isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear hA₀ hX hT
    (hτ 0 le_rfl)).isFokkerPlanckLangevinEvolution_const
    (fun t ht ↦ (hτ t ht).trans (hτ 0 le_rfl).symm) (by simp)
    (by rw [(B.totalDissipation_one_eq_zero hT).1, hT, hτ 0 le_rfl]; simp)

end LinearBulkIsothermalTheory

/-! ### Section 2: Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms) for stationary NESS existence: forced two-bath diffusion
at equal bath
temperatures $T > 0$ and arbitrary constant boundary forcing $\tau_0 \in \mathbb{R}$. -/
theorem exists_stationaryLangevinNESS_twoBath_forced (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    ∃ (μ_ss : Measure (Fin 2 → ℝ)) (f_ss : (Fin 2 → ℝ) → ℝ),
      IsStationaryLangevinNESS (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const) μ_ss f_ss :=
  ⟨twoBathForcedMeasure T τ₀, twoBathForcedDensity T τ₀,
    isStationaryLangevinNESS_twoBath_forced T τ₀⟩

/-- Base case (under standard Lean axioms) for stationary NESS existence on a step-$1$ non-elliptic
hypoelliptic chain:
isothermal unforced three-site coupled harmonic chain `threeSiteHarmonicLangevin`. -/
theorem exists_stationaryLangevinNESS_threeSiteHarmonic_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0) :
    ∃ (μ_ss : Measure (Fin 3 → ℝ)) (f_ss : (Fin 3 → ℝ) → ℝ),
      IsStationaryLangevinNESS (threeSiteHarmonicLangevin T T τExt hτ) μ_ss f_ss :=
  ⟨gaussianRefMeasure (Fin 3) T, fun _ ↦ 1,
    isStationaryLangevinNESS_threeSiteHarmonic_equilibrium T τExt hτ hτ0⟩

/-- Base case (under standard Lean axioms) for smooth Fokker–Planck evolution existence: forced
two-bath diffusion
starting from the shifted-Gaussian density `twoBathForcedDensity T τ₀`. -/
theorem exists_fokkerPlanckEvolution_twoBath_forced (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) :
    ∃ (μ : ℝ → Measure (Fin 2 → ℝ)) (f : ℝ → (Fin 2 → ℝ) → ℝ),
      f 0 = twoBathForcedDensity T τ₀ ∧
        IsFokkerPlanckLangevinEvolution (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const) μ f :=
  ⟨fun _ ↦ twoBathForcedMeasure T τ₀, fun _ ↦ twoBathForcedDensity T τ₀, rfl,
    isFokkerPlanckLangevinEvolution_twoBath_forced T τ₀⟩

/-- Base case (under standard Lean axioms) for smooth Fokker–Planck evolution existence on a
  step-$1$
non-elliptic
hypoelliptic chain: isothermal unforced three-site coupled harmonic chain starting from $f_0 \equiv
1$. -/
theorem exists_fokkerPlanckEvolution_threeSiteHarmonic_equilibrium (T : ℝ≥0) [NeZero T]
    (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : ∀ t ≥ 0, τExt t = 0) :
    ∃ (μ : ℝ → Measure (Fin 3 → ℝ)) (f : ℝ → (Fin 3 → ℝ) → ℝ),
      f 0 = (fun _ ↦ 1) ∧
        IsFokkerPlanckLangevinEvolution (threeSiteHarmonicLangevin T T τExt hτ) μ f :=
  ⟨fun _ ↦ gaussianRefMeasure (Fin 3) T, fun _ _ ↦ 1, rfl,
    isFokkerPlanckLangevinEvolution_threeSiteHarmonic_const T τExt hτ hτ0⟩

/-- Shifted Gaussian probability measure $\mathcal{N}(0, T) \otimes \mathcal{N}(a, T) \otimes
\mathcal{N}(0, T)$ on $\mathrm{Fin}\,3 \to \mathbb{R}$, translating the decoupled middle
coordinate by $a \in \mathbb{R}$. -/
noncomputable def decoupledShiftedMeasure (T : ℝ≥0) (a : ℝ) : Measure (Fin 3 → ℝ) :=
  (gaussianRefMeasure (Fin 3) T).map (MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ))

/-- Evaluation of `ProbabilityTheory.decoupledShiftedMeasure` on a set `s`. -/
@[simp, grind =] lemma decoupledShiftedMeasure_apply (T : ℝ≥0) (a : ℝ) (s : Set (Fin 3 → ℝ)) :
    decoupledShiftedMeasure T a s =
      gaussianRefMeasure (Fin 3) T (MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ) ⁻¹' s) :=
  (MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ)).map_apply s

/-- Definitional equation for `ProbabilityTheory.decoupledShiftedMeasure` as a translated Gaussian
product measure. -/
lemma decoupledShiftedMeasure_def (T : ℝ≥0) (a : ℝ) : decoupledShiftedMeasure T a =
    (gaussianRefMeasure (Fin 3) T).map (MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ)) := rfl

/-- Every middle-coordinate shift `decoupledShiftedMeasure T a` ($a \in \mathbb{R}$) is a
generator-stationary probability measure of the isothermal unforced decoupled three-site chain. -/
theorem isGeneratorStationaryMeasure_decoupledThreeSite_shifted (T : ℝ≥0) [NeZero T] (a : ℝ) :
    IsGeneratorStationaryMeasure (decoupledThreeSiteLangevin T T (fun _ ↦ 0) contDiff_const)
      (decoupledShiftedMeasure T a) := by
  let B := decoupledThreeSiteLangevin T T (fun _ ↦ 0) contDiff_const
  let e := MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ)
  refine ⟨⟨by rw [decoupledShiftedMeasure_apply, Set.preimage_univ, measure_univ]⟩, fun {F} hF ↦ ?_⟩
  let F_shift : (Fin 3 → ℝ) → ℝ := fun x ↦ F (x + ![0, a, 0])
  have hFs : IsAdmissibleObservable F_shift := hF.comp_add_right ![0, a, 0]
  obtain ⟨hi0, hz0⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (0 : Fin 3) T hFs
  obtain ⟨hi2, hz2⟩ := integrable_and_integral_coordOrnsteinUhlenbeck_eq_zero (2 : Fin 3) T hFs
  have hgen_shift : ∀ x : Fin 3 → ℝ, B.generatorAt 0 F (e x) =
      coordOrnsteinUhlenbeck 0 T F_shift x + coordOrnsteinUhlenbeck 2 T F_shift x := fun x ↦ by
    have hdr0 : B.driftAt 0 (e x) = 0 := by ext i; simp [B, BoundaryLangevinDiffusion.driftAt_apply]
    have hv0 : vecFieldAct (B.driftAt 0) F (e x) = 0 := by
      rw [vecFieldAct_eq_fderiv _ ((hF.contDiff.differentiable (by simp)) (e x)), hdr0, map_zero]
    have hcp2 : ∀ i : Fin 3, coordPartial i (coordPartial i F_shift) x =
        coordPartial i (coordPartial i F) (e x) := fun i ↦ by
      rw [show coordPartial i F_shift = fun z ↦ coordPartial i F (z + ![0, a, 0]) from
        funext fun z ↦ coordPartial_comp_add_right ![0, a, 0] i F z]
      exact coordPartial_comp_add_right ![0, a, 0] i (coordPartial i F) x
    have he0 : (e x) 0 = x 0 := add_zero (x 0); have he2 : (e x) 2 = x 2 := add_zero (x 2)
    have hcp1 : ∀ i : Fin 3, coordPartial i F_shift x = coordPartial i F (e x) := fun i ↦
      coordPartial_comp_add_right ![0, a, 0] i F x
    simp only [BoundaryLangevinDiffusion.generatorAt_apply,
      BoundaryLangevinDiffusion.unscaledGeneratorAt_apply, hv0, B, decoupledThreeSiteLangevin_scale,
      decoupledThreeSiteLangevin_γ, decoupledThreeSiteLangevin_γTilde,
      decoupledThreeSiteLangevin_TMinus, decoupledThreeSiteLangevin_TPlus,
      decoupledThreeSiteLangevin_iMinus, decoupledThreeSiteLangevin_iPlus, Fintype.sum_empty,
      coordOrnsteinUhlenbeck_apply, he0, he2, hcp1 0, hcp1 2, hcp2 0, hcp2 2]; ring
  have hgen_cont := B.continuous_generatorAt 0 hF.contDiff
  refine ⟨?_, ?_⟩
  · rw [decoupledShiftedMeasure_def]
    exact (integrable_map_measure hgen_cont.aestronglyMeasurable e.measurable.aemeasurable).mpr
      ((funext hgen_shift : (B.generatorAt 0 F) ∘ e = _) ▸ hi0.add hi2)
  · rw [decoupledShiftedMeasure_def,
      integral_map e.measurable.aemeasurable hgen_cont.aestronglyMeasurable]
    simp_rw [hgen_shift]; rw [integral_add hi0 hi2, hz0, hz2, add_zero]

/-- For every $a \ne 0$, `decoupledShiftedMeasure T a` is distinct from
`gaussianRefMeasure (Fin 3) T` (their middle-coordinate means are $a$ and $0$). -/
theorem decoupledShiftedMeasure_ne_gaussianRefMeasure (T : ℝ≥0) {a : ℝ} (ha : a ≠ 0) :
    decoupledShiftedMeasure T a ≠ gaussianRefMeasure (Fin 3) T := by
  intro hEq
  let e := MeasurableEquiv.addRight (![0, a, 0] : Fin 3 → ℝ)
  have hev := isAdmissibleObservable_eval (1 : Fin 3)
  have hmean : ∫ x, x 1 ∂(decoupledShiftedMeasure T a) = a := by
    rw [decoupledShiftedMeasure_def,
      integral_map e.measurable.aemeasurable (measurable_pi_apply (1 : Fin 3)).aestronglyMeasurable,
      show (fun x : Fin 3 → ℝ ↦ (e x) 1) = fun x ↦ x 1 + a from rfl,
      integral_add (integrable_gaussianRefMeasure_of_hasPolynomialGrowth T
        hev.contDiff.continuous hev.hasPolynomialGrowth) (integrable_const a),
      integral_eval_gaussianRefMeasure, integral_const, probReal_univ, smul_eq_mul]; ring
  rw [hEq, integral_eval_gaussianRefMeasure] at hmean; exact ha hmean.symm

/-- Hypothesis sharpness of `[B.IsHypoelliptic]` for uniqueness of stationary measures: on the
linear-bulk non-hypoelliptic chain `decoupledThreeSiteLangevin 1 1 0`, there is no unique
generator-stationary probability measure. -/
theorem not_exists_unique_isGeneratorStationaryMeasure_decoupledThreeSite :
    ¬ ∃ μ_ss : Measure (Fin 3 → ℝ),
      IsGeneratorStationaryMeasure (decoupledThreeSiteLangevin 1 1 (fun _ ↦ 0) contDiff_const)
        μ_ss ∧
      ∀ ν : Measure (Fin 3 → ℝ),
        IsGeneratorStationaryMeasure (decoupledThreeSiteLangevin 1 1 (fun _ ↦ 0) contDiff_const)
          ν → ν = μ_ss := by
  rintro ⟨μ_ss, _, huniq⟩
  have h0 := ((decoupledThreeSiteLangevin 1 1 (fun _ ↦ 0)
    contDiff_const).isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear
    (isLinearMap_decoupledThreeSiteLangevin_A₀ 1 1 (fun _ ↦ 0) contDiff_const)
    (fun k ↦ k.elim) rfl rfl).isGeneratorStationaryMeasure
  exact decoupledShiftedMeasure_ne_gaussianRefMeasure 1 one_ne_zero
    ((huniq _ (isGeneratorStationaryMeasure_decoupledThreeSite_shifted 1 1)).trans
      (huniq _ h0).symm)

/-- Smooth bounded strictly positive oscillatory one-dimensional profile
$p(u) = 2 + \sin(\exp(u^2))$ whose derivative grows super-exponentially. -/
noncomputable def oscillatoryProfile (u : ℝ) : ℝ := 2 + Real.sin (Real.exp (u ^ 2))

/-- Pointwise evaluation of `ProbabilityTheory.oscillatoryProfile`. -/
@[simp, grind =] lemma oscillatoryProfile_apply (u : ℝ) :
    oscillatoryProfile u = 2 + Real.sin (Real.exp (u ^ 2)) := rfl

/-- Function-level definitional equation for `ProbabilityTheory.oscillatoryProfile`. -/
lemma oscillatoryProfile_def :
    oscillatoryProfile = fun u : ℝ ↦ 2 + Real.sin (Real.exp (u ^ 2)) := rfl

/-- Normalization constant $Z_{\mathrm{osc}} = \int_{\mathbb{R}} (2 + \sin(\exp(u^2))) \,
d\mathcal{N}(0, 1)(u)$ of `oscillatoryProfile`. -/
noncomputable def oscillatoryNormConst : ℝ := ∫ u : ℝ, oscillatoryProfile u ∂(gaussianReal 0 1)

/-- Definitional equation for `ProbabilityTheory.oscillatoryNormConst`. -/
lemma oscillatoryNormConst_def :
    oscillatoryNormConst = ∫ u : ℝ, oscillatoryProfile u ∂(gaussianReal 0 1) := rfl

/-- Bounded smooth strictly positive unit-mass initial density
$f_{\mathrm{osc}}(x_0, x_1) = p(x_1) / Z_{\mathrm{osc}}$ on $\mathrm{Fin}\,2 \to \mathbb{R}$
having finite relative entropy but infinite right-bath Fisher information under $\nu_1$. -/
noncomputable def oscillatoryInitialDensity (x : Fin 2 → ℝ) : ℝ :=
  oscillatoryProfile (x 1) / oscillatoryNormConst

/-- Pointwise evaluation of `ProbabilityTheory.oscillatoryInitialDensity`. -/
@[simp, grind =] lemma oscillatoryInitialDensity_apply (x : Fin 2 → ℝ) :
    oscillatoryInitialDensity x = oscillatoryProfile (x 1) / oscillatoryNormConst := rfl

/-- Function-level definitional equation for `ProbabilityTheory.oscillatoryInitialDensity`. -/
lemma oscillatoryInitialDensity_def : oscillatoryInitialDensity =
    fun x : Fin 2 → ℝ ↦ oscillatoryProfile (x 1) / oscillatoryNormConst := rfl

private lemma contDiff_oscillatoryProfile : ContDiff ℝ ∞ oscillatoryProfile :=
  contDiff_const.add (Real.contDiff_sin.comp (Real.contDiff_exp.comp (contDiff_id.pow 2)))

private lemma oscillatoryProfile_ge_one (u : ℝ) : 1 ≤ oscillatoryProfile u := by
  rw [oscillatoryProfile_apply]; linarith [Real.neg_one_le_sin (Real.exp (u ^ 2))]

private lemma oscillatoryProfile_le_three (u : ℝ) : oscillatoryProfile u ≤ 3 := by
  rw [oscillatoryProfile_apply]; linarith [Real.sin_le_one (Real.exp (u ^ 2))]

private lemma integrable_oscillatoryProfile : Integrable oscillatoryProfile (gaussianReal 0 1) :=
  Integrable.of_bound contDiff_oscillatoryProfile.continuous.aestronglyMeasurable 3
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [oscillatoryProfile_ge_one u])]
      exact oscillatoryProfile_le_three u)

private lemma oscillatoryNormConst_ge_one : 1 ≤ oscillatoryNormConst := by
  simpa [oscillatoryNormConst_def] using
    integral_mono (integrable_const (1 : ℝ)) integrable_oscillatoryProfile oscillatoryProfile_ge_one

private lemma oscillatoryNormConst_le_three : oscillatoryNormConst ≤ 3 := by
  simpa [oscillatoryNormConst_def] using
    integral_mono integrable_oscillatoryProfile (integrable_const (3 : ℝ))
      oscillatoryProfile_le_three

private lemma oscillatoryNormConst_pos : 0 < oscillatoryNormConst :=
  lt_of_lt_of_le zero_lt_one oscillatoryNormConst_ge_one

/-- `oscillatoryInitialDensity` satisfies `IsAdmissibleInitialDensity 1` (smooth, strictly
positive, unit-mass, finite polynomial moments, and finite relative entropy). -/
theorem isAdmissibleInitialDensity_oscillatoryInitialDensity :
    IsAdmissibleInitialDensity 1 oscillatoryInitialDensity := by
  have hC_pos := oscillatoryNormConst_pos
  have hC_ge1 := oscillatoryNormConst_ge_one; have hC_le3 := oscillatoryNormConst_le_three
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hsmooth : ContDiff ℝ ∞ oscillatoryInitialDensity :=
    (contDiff_oscillatoryProfile.comp p1.contDiff).div_const oscillatoryNormConst
  have hpos : ∀ x : Fin 2 → ℝ, 0 < oscillatoryInitialDensity x := fun x ↦
    div_pos (lt_of_lt_of_le zero_lt_one (oscillatoryProfile_ge_one (x 1))) hC_pos
  have hle3 : ∀ x : Fin 2 → ℝ, oscillatoryInitialDensity x ≤ 3 := fun x ↦
    (div_le_iff₀ hC_pos).mpr (by linarith [oscillatoryProfile_le_three (x 1)])
  have hge_third : ∀ x : Fin 2 → ℝ, (3 : ℝ)⁻¹ ≤ oscillatoryInitialDensity x := fun x ↦
    (le_div_iff₀ hC_pos).mpr (by linarith [oscillatoryProfile_ge_one (x 1)])
  have hmass : ∫ x, oscillatoryInitialDensity x ∂(gaussianRefMeasure (Fin 2) 1) = 1 := by
    have hlaw := hasLaw_eval_gaussianRefMeasure (ι := Fin 2) 1 1
    have hmap := integral_map hlaw.aemeasurable
      contDiff_oscillatoryProfile.continuous.aestronglyMeasurable
    rw [hlaw.map_eq, ← oscillatoryNormConst_def] at hmap
    simp_rw [oscillatoryInitialDensity_apply]; rw [integral_div, hmap.symm, div_self hC_pos.ne']
  refine ⟨hsmooth, hpos, hmass, fun hGc hGp ↦ ?_, ?_⟩
  · refine ((integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 hGc hGp).norm.const_mul 3
      ).mono' (hGc.mul hsmooth.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hpos x).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hle3 x) (norm_nonneg _)
  · refine Integrable.of_bound
      (hsmooth.continuous.mul (hsmooth.continuous.log fun x ↦ (hpos x).ne')).aestronglyMeasurable
      (3 * Real.log 3) (ae_of_all _ fun x ↦ ?_)
    have hlog_lb : -Real.log 3 ≤ Real.log (oscillatoryInitialDensity x) :=
      Real.log_inv 3 ▸ Real.log_le_log (by positivity) (hge_third x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos x).le]
    exact mul_le_mul (hle3 x) (abs_le.mpr ⟨hlog_lb, Real.log_le_log (hpos x) (hle3 x)⟩)
      (abs_nonneg _) (by positivity)

private lemma coordPartial_one_oscillatoryInitialDensity (x : Fin 2 → ℝ) :
    coordPartial (1 : Fin 2) oscillatoryInitialDensity x =
      (2 * x 1 * Real.exp ((x 1) ^ 2) * Real.cos (Real.exp ((x 1) ^ 2))) /
        oscillatoryNormConst := by
  have hd : HasDerivAt oscillatoryProfile
      (2 * x 1 * Real.exp ((x 1) ^ 2) * Real.cos (Real.exp ((x 1) ^ 2))) (x 1) :=
    ((((by simpa using hasDerivAt_pow 2 (x 1) :
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x 1) (x 1)).exp).sin).const_add (2 : ℝ)).congr_deriv
      (by ring)
  rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ oscillatoryInitialDensity
      (Function.update x 1 t)) = fun t ↦ oscillatoryProfile t / oscillatoryNormConst from
      funext fun t ↦ by simp [oscillatoryInitialDensity_apply]]
  exact (hd.div_const oscillatoryNormConst).deriv

private lemma oscillatoryFisher_lower_bound {n : ℕ} {u : ℝ} (hu1 : 1 ≤ u)
    (hlo : 2 * Real.pi * (n : ℝ) - Real.pi / 3 ≤ Real.exp (u ^ 2))
    (hhi : Real.exp (u ^ 2) ≤ 2 * Real.pi * (n : ℝ) + Real.pi / 3) :
    (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ / 18 *
        Real.sqrt (2 * Real.pi * (n : ℝ) - Real.pi / 3) * (2 * u * Real.exp (u ^ 2)) ≤
      (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
        (oscillatoryNormConst * oscillatoryProfile u) * gaussianPDFReal 0 1 u := by
  have hθ_abs : |Real.exp (u ^ 2) - (n : ℕ) * (2 * Real.pi)| ≤ Real.pi / 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_eq : Real.cos (Real.exp (u ^ 2)) =
      Real.cos (Real.exp (u ^ 2) - (n : ℕ) * (2 * Real.pi)) := by
    symm; rw [← Real.cos_add_nat_mul_two_pi _ n]; congr 1; ring
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.exp (u ^ 2)) := by
    rw [hcos_eq, ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hθ_abs
  have hcos_sq : (1 / 4 : ℝ) ≤ (Real.cos (Real.exp (u ^ 2))) ^ 2 := by
    have := mul_le_mul hcos_ge hcos_ge (by norm_num) (by linarith)
    linarith [sq (Real.cos (Real.exp (u ^ 2)))]
  have hden_pos : 0 < oscillatoryNormConst * oscillatoryProfile u :=
    mul_pos oscillatoryNormConst_pos (lt_of_lt_of_le zero_lt_one (oscillatoryProfile_ge_one u))
  have hden_le : oscillatoryNormConst * oscillatoryProfile u ≤ 9 := by
    have := mul_le_mul oscillatoryNormConst_le_three (oscillatoryProfile_le_three u)
      (by linarith [oscillatoryProfile_ge_one u]) (by norm_num); linarith
  have hsqrt_le : Real.sqrt (2 * Real.pi * (n : ℝ) - Real.pi / 3) ≤ Real.exp (u ^ 2 / 2) := by
    rw [Real.sqrt_le_iff]; refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (u ^ 2 / 2) = u ^ 2 by push_cast; ring]; exact hlo
  have hquot : (1 / 9 : ℝ) * u ^ 2 * Real.exp (2 * u ^ 2) ≤
      (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
        (oscillatoryNormConst * oscillatoryProfile u) := by
    rw [le_div_iff₀ hden_pos, show (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 =
        4 * u ^ 2 * Real.exp (2 * u ^ 2) * (Real.cos (Real.exp (u ^ 2))) ^ 2 by
      rw [show (2 : ℝ) * u ^ 2 = u ^ 2 + u ^ 2 by ring, Real.exp_add]; ring]
    calc (1 / 9 : ℝ) * u ^ 2 * Real.exp (2 * u ^ 2) * (oscillatoryNormConst * oscillatoryProfile u)
        ≤ (1 / 9 : ℝ) * u ^ 2 * Real.exp (2 * u ^ 2) * 9 :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 4 * u ^ 2 * Real.exp (2 * u ^ 2) * (1 / 4 : ℝ) := by ring
      _ ≤ 4 * u ^ 2 * Real.exp (2 * u ^ 2) * (Real.cos (Real.exp (u ^ 2))) ^ 2 :=
          mul_le_mul_of_nonneg_left hcos_sq (by positivity)
  have hpdf : gaussianPDFReal 0 1 u =
      (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(u ^ 2) / 2) := by
    rw [gaussianPDFReal, sub_zero]; simp
  have hexp_split : Real.exp (2 * u ^ 2) * Real.exp (-(u ^ 2) / 2) =
      Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hu_exp : Real.sqrt (2 * Real.pi * (n : ℝ) - Real.pi / 3) ≤ u * Real.exp (u ^ 2 / 2) :=
    hsqrt_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le hu1)
  calc (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ / 18 *
        Real.sqrt (2 * Real.pi * (n : ℝ) - Real.pi / 3) * (2 * u * Real.exp (u ^ 2))
      ≤ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ / 18 * (u * Real.exp (u ^ 2 / 2)) *
          (2 * u * Real.exp (u ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_exp (by positivity)) (by positivity)
    _ = ((1 / 9 : ℝ) * u ^ 2 * Real.exp (2 * u ^ 2)) * gaussianPDFReal 0 1 u := by
        rw [hpdf]; calc _ = ((1 / 9 : ℝ) * u ^ 2 * (Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2))) *
              (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by ring
          _ = _ := by rw [← hexp_split]; ring
    _ ≤ (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
          (oscillatoryNormConst * oscillatoryProfile u) * gaussianPDFReal 0 1 u :=
        mul_le_mul_of_nonneg_right hquot (gaussianPDFReal_nonneg 0 1 u)

private lemma not_integrable_oscillatoryFisher :
    ¬ Integrable (fun u : ℝ ↦
        (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
          (oscillatoryNormConst * oscillatoryProfile u)) (gaussianReal 0 1) := by
  intro hg_int
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg_int
  let h : ℝ → ℝ := fun u ↦ (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
      (oscillatoryNormConst * oscillatoryProfile u) * gaussianPDFReal 0 1 u
  have hh_int : Integrable h volume :=
    hg_int.congr (ae_of_all _ fun u ↦ by dsimp only [h]; rw [toReal_gaussianPDF, mul_comm])
  have hh_nn : ∀ u : ℝ, 0 ≤ h u := fun u ↦ mul_nonneg (div_nonneg (sq_nonneg _)
    (mul_nonneg oscillatoryNormConst_pos.le (by linarith [oscillatoryProfile_ge_one u])))
    (gaussianPDFReal_nonneg 0 1 u)
  let c : ℝ := (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ / 18
  let K : ℝ := c * (2 * Real.pi / 3); have hK_pos : 0 < K := by positivity
  let M : ℝ := max 0 ((∫ u, h u) / K) + 1
  have hM_pos : 0 < M := by linarith [le_max_left 0 ((∫ u, h u) / K)]
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((max (Real.exp 1) (M ^ 2) + Real.pi / 3) / (2 * Real.pi))
  have hL_gt : max (Real.exp 1) (M ^ 2) < 2 * Real.pi * (n : ℝ) - Real.pi / 3 := by
    have := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hn_gt; linarith
  let L : ℝ := 2 * Real.pi * (n : ℝ) - Real.pi / 3; let R : ℝ := 2 * Real.pi * (n : ℝ) + Real.pi / 3
  have hL_ge_e : Real.exp 1 ≤ L := (le_max_left _ _).trans hL_gt.le
  have hL_pos : 0 < L := (Real.exp_pos 1).trans_le hL_ge_e
  have hLR : L < R := by dsimp only [L, R]; linarith [Real.pi_pos]
  have hR_pos : 0 < R := hL_pos.trans hLR
  have hlogL_ge1 : 1 ≤ Real.log L :=
    (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hL_ge_e
  let a : ℝ := Real.sqrt (Real.log L); let b : ℝ := Real.sqrt (Real.log R)
  have ha_ge1 : 1 ≤ a := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hlogL_ge1
  have hab : a ≤ b := Real.sqrt_le_sqrt (Real.log_le_log hL_pos hLR.le)
  have hexp_a : Real.exp (a ^ 2) = L := by rw [Real.sq_sqrt (by linarith), Real.exp_log hL_pos]
  have hexp_b : Real.exp (b ^ 2) = R := by
    rw [Real.sq_sqrt (by linarith [Real.log_le_log hL_pos hLR.le]), Real.exp_log hR_pos]
  have hpt : ∀ u ∈ Icc a b, c * Real.sqrt L * (2 * u * Real.exp (u ^ 2)) ≤ h u := fun u hu ↦
    oscillatoryFisher_lower_bound (ha_ge1.trans hu.1)
      (hexp_a.symm.trans_le (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) hu.1 2)))
      ((Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2)).trans_eq hexp_b)
  have hcont : Continuous (fun u : ℝ ↦ 2 * u * Real.exp (u ^ 2)) :=
    (continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_pow 2))
  have hftc : ∫ u in a..b, c * Real.sqrt L * (2 * u * Real.exp (u ^ 2)) = K * Real.sqrt L := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.exp (t ^ 2))
        (fun u _ ↦ ((by simpa using hasDerivAt_pow 2 u :
          HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u).exp).congr_deriv (by ring))
        (hcont.intervalIntegrable a b), hexp_b, hexp_a]
    dsimp only [K, L, R]; ring
  have hle_int : K * Real.sqrt L ≤ ∫ u, h u := by
    rw [← hftc]
    refine (intervalIntegral.integral_mono_on hab ((continuous_const.mul hcont).intervalIntegrable
      a b) hh_int.intervalIntegrable hpt).trans ?_
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact setIntegral_le_integral hh_int (ae_of_all _ hh_nn)
  have hsqrt_gt : M < Real.sqrt L :=
    (Real.lt_sqrt hM_pos.le).mpr ((le_max_right _ _).trans_lt hL_gt)
  have hM_gt : (∫ u, h u) / K < M := by linarith [le_max_right 0 ((∫ u, h u) / K)]
  have hlt : ∫ u, h u < K * Real.sqrt L := by
    rw [← mul_div_cancel₀ (∫ u, h u) hK_pos.ne']
    exact mul_lt_mul_of_pos_left (hM_gt.trans hsqrt_gt) hK_pos
  linarith

/-- Hypothesis sharpness of `IsFiniteDissipationInitialDensity`: although
`oscillatoryInitialDensity` satisfies `IsAdmissibleInitialDensity 1`, its right-bath Fisher
information diverges, so it fails `IsFiniteDissipationInitialDensity` on `twoBathLangevin 1 1 0`.
-/
theorem not_isFiniteDissipationInitialDensity_oscillatoryInitialDensity :
    ¬ IsFiniteDissipationInitialDensity (twoBathLangevin 1 1 (fun _ ↦ 0) contDiff_const)
      oscillatoryInitialDensity := by
  intro hfd
  have hfish := hfd.2.1; simp only [twoBathLangevin_iPlus, twoBathLangevin_TPlus] at hfish
  have hlaw := hasLaw_eval_gaussianRefMeasure (ι := Fin 2) 1 1
  let g : ℝ → ℝ := fun u ↦ (2 * u * Real.exp (u ^ 2) * Real.cos (Real.exp (u ^ 2))) ^ 2 /
      (oscillatoryNormConst * oscillatoryProfile u)
  have hpt : (fun x : Fin 2 → ℝ ↦
      (coordPartial 1 oscillatoryInitialDensity x) ^ 2 / oscillatoryInitialDensity x) =
      g ∘ (fun x : Fin 2 → ℝ ↦ x 1) := by
    ext x; simp only [Function.comp_apply, coordPartial_one_oscillatoryInitialDensity,
      oscillatoryInitialDensity_apply, g]
    have hC0 : oscillatoryNormConst ≠ 0 := oscillatoryNormConst_pos.ne'; field_simp
  have hg_cont : Continuous g :=
    ((((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_pow 2))).mul
      (Real.continuous_cos.comp (Real.continuous_exp.comp (continuous_pow 2)))).pow 2).div
      (continuous_const.mul contDiff_oscillatoryProfile.continuous) fun u ↦
      (mul_pos oscillatoryNormConst_pos
        (lt_of_lt_of_le zero_lt_one (oscillatoryProfile_ge_one u))).ne'
  exact not_integrable_oscillatoryFisher (by
    rw [← hlaw.map_eq]
    exact (integrable_map_measure hg_cont.aestronglyMeasurable hlaw.aemeasurable).mpr (hpt ▸ hfish))

/-- Hypothesis sharpness of `IsFiniteDissipationInitialDensity` for smooth Fokker–Planck
evolutions: no smooth evolution on `twoBathLangevin 1 1 0` starts from `oscillatoryInitialDensity`.
-/
theorem not_exists_fokkerPlanckEvolution_oscillatoryInitialDensity :
    ¬ ∃ (μ : ℝ → Measure (Fin 2 → ℝ)) (f : ℝ → (Fin 2 → ℝ) → ℝ),
      f 0 = oscillatoryInitialDensity ∧
        IsFokkerPlanckLangevinEvolution (twoBathLangevin 1 1 (fun _ ↦ 0) contDiff_const) μ f := by
  rintro ⟨μ, f, hf0, hevol⟩
  exact not_isFiniteDissipationInitialDensity_oscillatoryInitialDensity
    (hf0 ▸ hevol.isFiniteDissipationInitialDensity_zero)

/-- Zero-initial-density obstruction: no smooth Fokker–Planck evolution starts from $f(0) = 0$. -/
theorem not_exists_fokkerPlanckEvolution_zero_initial {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (B : BoundaryLangevinDiffusion ι κ) :
    ¬ ∃ (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ),
      f 0 = 0 ∧ IsFokkerPlanckLangevinEvolution B μ f := by
  rintro ⟨μ, f, hf0, hevol⟩; exact not_isFokkerPlanckLangevinEvolution_of_zero_initial B μ hf0 hevol

end BaseCasesAndSharpness

/-! ### Section 3: Canonical Stationary NESS and Fokker–Planck Evolution Megatheorems -/

section LangevinNESSPillars

/-- **Existence and uniqueness of smooth stationary NESS for hypoelliptic linear-bulk Langevin
chains** (Bernardin–Olla 2005, *J. Stat. Phys.* 121, 271–289, Appendix A; Bernardin–Olla 2011,
*J. Stat. Phys.* 145, 1224–1255, Section 3; Hörmander 1967, *Acta Math.* 119, Theorem 1.1;
`\label{thm:bernardin_olla_stationary_ness}`): every parabolic-hypoelliptic boundary-driven Langevin
diffusion with $\mathbb{R}$-linear conservative drift $A_0$ and bulk fields $X_k$ admits a unique
generator-stationary probability measure $\mu_{\mathrm{ss}}$, which is realized by a smooth
strictly positive NESS density $f_{\mathrm{ss}}$ relative to `gaussianRefMeasure ι B.TPlus`
satisfying the stationary entropy-production balance. -/
theorem BoundaryLangevinDiffusion.exists_unique_stationaryNESS
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ),
      IsStationaryLangevinNESS B μ_ss f_ss ∧
      ∀ ν : Measure (ι → ℝ), IsGeneratorStationaryMeasure B ν → ν = μ_ss :=
  B.exists_unique_stationaryNESS_proof hA₀ hX

/-- **Existence of smooth Fokker–Planck density evolutions for hypoelliptic linear-bulk Langevin
chains** (Letizia–Olla 2017, *Ann. Probab.* 45, 3987–4018, Proposition 4.1 & Appendix D;
Hörmander 1967, *Acta Math.* 119, Theorem 1.1; `\label{thm:letizia_olla_fokker_planck_evolution}`):
for every parabolic-hypoelliptic boundary-driven Langevin diffusion with $\mathbb{R}$-linear
conservative drift $A_0$ and bulk fields $X_k$ and every finite-dissipation initial density $f_0$,
there exists a smooth Fokker–Planck density evolution $(\mu_t, f_t)_{t \ge 0}$ with $f_0 = f(0)$
satisfying the integrated Dynkin identity and finite-horizon relative-entropy dissipation balance.
-/
theorem BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution
    {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsFiniteDissipationInitialDensity B f₀) :
    ∃ (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ),
      f 0 = f₀ ∧ IsFokkerPlanckLangevinEvolution B μ f :=
  B.exists_fokkerPlanckEvolution_of_initial hA₀ hX hf₀.1 hf₀.2.1 hf₀.2.2.1 hf₀.2.2.2

end LangevinNESSPillars

/-! ### Section 4: Standard Corollaries of the Stationary NESS and Fokker–Planck Pillars -/

section LangevinNESSCorollaries

variable {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Existence of a smooth stationary NESS $(\mu_{\mathrm{ss}}, f_{\mathrm{ss}})$ for any
hypoelliptic linear-bulk `BoundaryLangevinDiffusion`. -/
theorem BoundaryLangevinDiffusion.exists_stationaryNESS (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ), IsStationaryLangevinNESS B μ_ss f_ss := by
  obtain ⟨μ_ss, f_ss, hss, _⟩ := B.exists_unique_stationaryNESS hA₀ hX; exact ⟨μ_ss, f_ss, hss⟩

/-- Uniqueness of generator-stationary probability measures for any hypoelliptic linear-bulk
`BoundaryLangevinDiffusion`. -/
theorem BoundaryLangevinDiffusion.unique_isGeneratorStationaryMeasure
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {ν₁ ν₂ : Measure (ι → ℝ)}
    (hν₁ : IsGeneratorStationaryMeasure B ν₁) (hν₂ : IsGeneratorStationaryMeasure B ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨μ_ss, _, _, huniq⟩ := B.exists_unique_stationaryNESS hA₀ hX
  exact (huniq ν₁ hν₁).trans (huniq ν₂ hν₂).symm

/-- For any isothermal unforced hypoelliptic linear-bulk `BoundaryLangevinDiffusion`, every
generator-stationary probability measure equals `gaussianRefMeasure ι B.TPlus`. -/
theorem BoundaryLangevinDiffusion.eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_of_eq_temp
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hT : B.TMinus = B.TPlus) (hτ : B.τExt 0 = 0)
    {ν : Measure (ι → ℝ)} (hν : IsGeneratorStationaryMeasure B ν) :
    ν = gaussianRefMeasure ι B.TPlus :=
  B.unique_isGeneratorStationaryMeasure hA₀ hX hν
    (B.isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear hA₀ hX hT
      hτ).isGeneratorStationaryMeasure

/-- For any isothermal unforced hypoelliptic linear-bulk `BoundaryLangevinDiffusion`, the
stationary NESS has vanishing total dissipation and boundary Fisher information. -/
theorem BoundaryLangevinDiffusion.exists_stationaryNESS_totalDissipation_eq_zero
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hT : B.TMinus = B.TPlus) (hτ : B.τExt 0 = 0) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ),
      IsStationaryLangevinNESS B μ_ss f_ss ∧ B.totalDissipation f_ss = 0 ∧
      coordFisherInfo B.iPlus (gaussianRefMeasure ι B.TPlus) f_ss = 0 ∧
      tiltedCoordFisherInfo B.iMinus B.TMinus B.TPlus f_ss = 0 := by
  obtain ⟨hdiss, hip, him⟩ := B.totalDissipation_one_eq_zero hT
  exact ⟨gaussianRefMeasure ι B.TPlus, fun _ ↦ 1,
    B.isStationaryLangevinNESS_gaussianRefMeasure_of_isLinear hA₀ hX hT hτ, hdiss, hip, him⟩

/-- For any hypoelliptic linear-bulk `BoundaryLangevinDiffusion`, the stationary NESS measure
$\mu_{\mathrm{ss}}$ satisfies $\mu_{\mathrm{ss}} \ll \mathrm{volume}$ and
`NullSingletonClass μ_ss`. -/
theorem BoundaryLangevinDiffusion.exists_stationaryNESS_absolutelyContinuous_volume
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (μ_ss : Measure (ι → ℝ)) (f_ss : (ι → ℝ) → ℝ),
      IsStationaryLangevinNESS B μ_ss f_ss ∧
      μ_ss ≪ (volume : Measure (ι → ℝ)) ∧ NullSingletonClass μ_ss := by
  obtain ⟨μ_ss, f_ss, hss⟩ := B.exists_stationaryNESS hA₀ hX
  have hwd := ((isStationaryLangevinNESS_iff B μ_ss f_ss).mp hss).2.2.2.2.1
  have hμ_vol : μ_ss ≪ (volume : Measure (ι → ℝ)) :=
    (hwd ▸ withDensity_absolutelyContinuous _ _).trans
      ((gaussianRefMeasure_eq_withDensity (ι := ι) B.TPlus_ne_zero) ▸
        withDensity_absolutelyContinuous _ _)
  have hnull : NullSingletonClass μ_ss := ⟨fun x ↦ hμ_vol <|
    (Measure.pi_singleton (fun _ : ι ↦ (volume : Measure ℝ)) x).trans
      (Finset.prod_eq_zero (Finset.mem_univ B.iMinus) (by simp))⟩
  exact ⟨μ_ss, f_ss, hss, hμ_vol, hnull⟩

/-- For any hypoelliptic linear-bulk `BoundaryLangevinDiffusion` (including non-equilibrium
$T_- \ne T_+$ and time-dependent forcing $\tau_{\mathrm{ext}}$), there exists a smooth
Fokker–Planck evolution starting from $f_0 \equiv 1$. -/
theorem BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_const_one
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ),
      f 0 = (fun _ ↦ 1) ∧ IsFokkerPlanckLangevinEvolution B μ f :=
  B.exists_fokkerPlanckEvolution hA₀ hX (isFiniteDissipationInitialDensity_const_one B)

/-- For any isothermal unforced hypoelliptic linear-bulk `BoundaryLangevinDiffusion` and every
finite-dissipation initial density $f_0$, there exists a smooth Fokker–Planck evolution starting
from $f_0$ with nonincreasing relative entropy, integrated dissipation bound
$\int_0^t \mathcal{E}_{\mathrm{diss}}(f_u) \, du \le \frac{2}{\alpha_{\mathrm{scale}}}
H_{\nu_{T_+}}(f_0)$, and uniform Kipnis–Landim quadratic-energy bound
$\int \mathcal{Q}(x) \, d\mu_t(x) \le T_+ |\iota| \log 2 + 2 T_+ H_{\nu_{T_+}}(f_0)$. -/
theorem BoundaryLangevinDiffusion.exists_fokkerPlanckEvolution_lyapunov
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (hT : B.TMinus = B.TPlus) (hτ : ∀ u ≥ 0, B.τExt u = 0)
    {f₀ : (ι → ℝ) → ℝ} (hf₀ : IsFiniteDissipationInitialDensity B f₀) :
    ∃ (μ : ℝ → Measure (ι → ℝ)) (f : ℝ → (ι → ℝ) → ℝ),
      f 0 = f₀ ∧ IsFokkerPlanckLangevinEvolution B μ f ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
        relativeEntropy (gaussianRefMeasure ι B.TPlus) (f t) ≤
          relativeEntropy (gaussianRefMeasure ι B.TPlus) (f s)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫ u in Icc 0 t, B.totalDissipation (f u) ≤
          (2 / B.scale) * relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫ x, halfSumSq x ∂(μ t) ≤
          (B.TPlus : ℝ) * (Fintype.card ι : ℝ) * Real.log 2 +
            2 * (B.TPlus : ℝ) * relativeEntropy (gaussianRefMeasure ι B.TPlus) f₀) := by
  obtain ⟨μ, f, hf0, hevol⟩ := B.exists_fokkerPlanckEvolution hA₀ hX hf₀
  refine ⟨μ, f, hf0, hevol,
    fun _ _ hs hst ↦ hevol.relativeEntropy_le_of_eq_temp hT hτ hs hst,
    fun _ ht ↦ hf0 ▸ hevol.integral_totalDissipation_le_of_eq_temp hT hτ ht, fun t ht ↦ ?_⟩
  have hrel := hf0 ▸ hevol.relativeEntropy_le_of_eq_temp hT hτ le_rfl ht
  exact (hevol.integral_halfSumSq_le ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hrel (show (0 : ℝ) ≤ 2 * (B.TPlus : ℝ) by
      positivity)) _)

end LangevinNESSCorollaries

section ConcreteLangevinNESSCorollaries

/-- On the isothermal unforced two-bath diffusion `twoBathLangevin T T τExt hτ`, the unique
generator-stationary probability measure is `gaussianRefMeasure (Fin 2) T`. -/
theorem eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_twoBath_equilibrium
    (T : ℝ≥0) [NeZero T] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0)
    {ν : Measure (Fin 2 → ℝ)} (hν : IsGeneratorStationaryMeasure (twoBathLangevin T T τExt hτ) ν) :
    ν = gaussianRefMeasure (Fin 2) T :=
  (twoBathLangevin T T τExt hτ).eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_of_eq_temp
    (isLinearMap_twoBathLangevin_A₀ T T τExt hτ) (fun k ↦ k.elim) rfl hτ0 hν

/-- On the constant-forced isothermal two-bath diffusion `twoBathLangevin T T (fun _ ↦ τ₀)`, the
unique generator-stationary probability measure is `twoBathForcedMeasure T τ₀`. -/
theorem eq_twoBathForcedMeasure_of_isGeneratorStationaryMeasure_twoBath_forced
    (T : ℝ≥0) [NeZero T] (τ₀ : ℝ) {ν : Measure (Fin 2 → ℝ)}
    (hν : IsGeneratorStationaryMeasure (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const) ν) :
    ν = twoBathForcedMeasure T τ₀ :=
  (twoBathLangevin T T (fun _ ↦ τ₀) contDiff_const).unique_isGeneratorStationaryMeasure
    (isLinearMap_twoBathLangevin_A₀ T T (fun _ ↦ τ₀) contDiff_const) (fun k ↦ k.elim) hν
    (isStationaryLangevinNESS_twoBath_forced T τ₀).isGeneratorStationaryMeasure

/-- On the isothermal unforced step-$1$ hypoelliptic three-site coupled harmonic chain
`threeSiteHarmonicLangevin T T τExt hτ`, the unique generator-stationary probability measure is
`gaussianRefMeasure (Fin 3) T`. -/
theorem eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_threeSiteHarmonic_equilibrium
    (T : ℝ≥0) [NeZero T] (τExt : ℝ → ℝ) (hτ : ContDiff ℝ 1 τExt) (hτ0 : τExt 0 = 0)
    {ν : Measure (Fin 3 → ℝ)}
    (hν : IsGeneratorStationaryMeasure (threeSiteHarmonicLangevin T T τExt hτ) ν) :
    ν = gaussianRefMeasure (Fin 3) T :=
  (threeSiteHarmonicLangevin T T τExt
    hτ).eq_gaussianRefMeasure_of_isGeneratorStationaryMeasure_of_eq_temp
    isLinearMap_threeSiteHarmonicDrift (fun k ↦ k.elim) rfl hτ0 hν

end ConcreteLangevinNESSCorollaries

end ProbabilityTheory
