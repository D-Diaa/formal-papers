module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.ArchimedeanWeilDistribution
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.BruhatTestSpace
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.HeckeZeroDensity
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.LocalWeilDistribution
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.MellinDecay
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.StrongDualConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Explicit-Formula Continuous Functionals and Strong-Dual Convergence on `IdelicBruhatSpace`

Constructs every linear functional appearing in the idelic explicit formula on the Bruhat–Schwartz
test space `IdelicBruhatSpace K` as an element of `StrongDual ℂ (IdelicBruhatSpace K)`, and proves
unconditional strong-dual convergence of both sides of the explicit formula:

1. Norm-twist topological automorphism `normPowMulCLM` on `IdelicBruhatSpace K`, global Mellin
   functionals `mellinFunctional` (with norm-twist compatibility `mellinFunctional_normPowMulCLM`),
   and pole functionals `poleFunctional`.
2. Non-Archimedean local Weil functionals `nonArchWeilFunctional` (with finite support on every
   `φ : IdelicBruhatSpace K` and unconditional strong-dual summability
   `hasSum_strongDual_nonArchWeilFunctional`).
3. Archimedean local Weil functionals `archWeilFunctional` (together with the canonical local
   cutoff `bruhatArchCutoff`).
4. Uniform rapid vertical-strip decay `exists_strip_rapid_decay_stageIncl`, **Lemma B.4.4.9** on
   `IdelicBruhatSpace K` (`summable_norm_mellinFunctional_finiteOrderHeckeZeroSet` and
   `hasSum_strongDual_mellinFunctional_finiteOrderHeckeZeroSet`), and the strong-dual explicit
   formula upgrade `strongDual_explicitFormula_convergence_of_pointwise_eq`.
5. Non-degenerate intended-domain witness `witness_bruhatTestSpace_rat` over `ℚ`.

## Main declarations

* `NumberTheory.HeckeAnalytic.normPowMulCLM`,
  `NumberTheory.HeckeAnalytic.mellinFunctional`, `NumberTheory.HeckeAnalytic.poleFunctional`.
* `NumberTheory.HeckeAnalytic.nonArchWeilNormFactor`,
  `NumberTheory.HeckeAnalytic.nonArchWeilFunctional`.
* `NumberTheory.HeckeAnalytic.bruhatArchCutoff`, `NumberTheory.HeckeAnalytic.archWeilFunctional`.
* `NumberTheory.HeckeAnalytic.exists_strip_rapid_decay_stageIncl`,
  `NumberTheory.HeckeAnalytic.summable_norm_mellinFunctional_finiteOrderHeckeZeroSet`,
  `NumberTheory.HeckeAnalytic.hasSum_strongDual_mellinFunctional_finiteOrderHeckeZeroSet`.
* `NumberTheory.HeckeAnalytic.finite_support_nonArchWeilFunctional`,
  `NumberTheory.HeckeAnalytic.hasSum_strongDual_nonArchWeilFunctional`.
* `NumberTheory.HeckeAnalytic.strongDual_explicitFormula_convergence_of_pointwise_eq`.
* `NumberTheory.HeckeAnalytic.witnessBruhatRat`,
  `NumberTheory.HeckeAnalytic.witness_bruhatTestSpace_rat`.
-/

public section
noncomputable section

open Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField Real Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators ContDiff Distributions NNReal ENNReal NumberField

namespace NumberTheory.HeckeAnalytic

/-! ### 0. Norm-Twist Topological Automorphism on `IdelicBruhatSpace` -/

section NormPowMul

/-- Multiplication by `‖·‖_K ^ a` as a continuous `ℂ`-linear automorphism of `IdelicBruhatSpace K`.
-/
def normPowMulCLM (K : Type*) [Field K] [NumberField K] (a : ℝ) :
    IdelicBruhatSpace K →L[ℂ] IdelicBruhatSpace K :=
  let gFun : ℝ → ℂ := fun u ↦ (Real.exp (a * u) : ℂ)
  have hg : ContDiff ℝ ∞ gFun :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let mulR (R : ℕ) : 𝓓_{closedIccCompacts R}(ℝ, ℂ) →L[ℂ] 𝓓_{closedIccCompacts R}(ℝ, ℂ) :=
    ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hg
  let mulStage (𝔪 : Modulus K) (R : ℕ) : RayClassStage K 𝔪 R →L[ℂ] RayClassStage K 𝔪 R :=
    ContinuousLinearMap.pi fun r ↦ mulR R ∘L ContinuousLinearMap.proj (R := ℂ) r
  let toLM : IdelicBruhatSpace K →ₗ[ℂ] IdelicBruhatSpace K :=
    { toFun := fun φ ↦ .mk
        (fun c ↦ φ c * ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ)) <| by
          obtain ⟨𝔪, R, ψ, hψ⟩ := φ.exists_stageIncl_eq
          refine ⟨𝔪, R, mulStage 𝔪 R ψ, ?_⟩
          ext c
          have hexp : ((ideleClassNorm c : ℝ≥0) : ℝ) ^ a =
              Real.exp (a * logPosReal (ideleClassNorm c)) :=
            rpow_eq_exp_mul_logPosReal (ideleClassNorm c) a
          change ((mulStage 𝔪 R ψ (rayClassQuotient 𝔪 c)) (logPosReal (ideleClassNorm c))) =
            φ c * ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ)
          have hmul : (mulStage 𝔪 R ψ (rayClassQuotient 𝔪 c)) (logPosReal (ideleClassNorm c)) =
              ψ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c)) *
                gFun (logPosReal (ideleClassNorm c)) := rfl
          rw [hmul, ← hψ, stageIncl_apply]
          simp only [gFun, ← hexp]
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
  TauCeti.FinalLocallyConvexTopology.lift _ toLM fun ⟨𝔪, R⟩ ↦ by
    have heq : (toLM ∘ₗ (stageIncl K 𝔪 R) : RayClassStage K 𝔪 R → IdelicBruhatSpace K) =
        stageIncl K 𝔪 R ∘ mulStage 𝔪 R := by
      ext ψ c
      have hexp : ((ideleClassNorm c : ℝ≥0) : ℝ) ^ a =
          Real.exp (a * logPosReal (ideleClassNorm c)) :=
        rpow_eq_exp_mul_logPosReal (ideleClassNorm c) a
      change (toLM (stageIncl K 𝔪 R ψ)) c = (stageIncl K 𝔪 R (mulStage 𝔪 R ψ)) c
      simp only [toLM, LinearMap.coe_mk, AddHom.coe_mk, IdelicBruhatSpace.coe_mk, stageIncl_apply]
      have hmul : (mulStage 𝔪 R ψ (rayClassQuotient 𝔪 c)) (logPosReal (ideleClassNorm c)) =
          ψ (rayClassQuotient 𝔪 c) (logPosReal (ideleClassNorm c)) *
            gFun (logPosReal (ideleClassNorm c)) := rfl
      rw [hmul]
      simp only [gFun, ← hexp]
    change Continuous (toLM ∘ stageIncl K 𝔪 R)
    rw [show (toLM ∘ stageIncl K 𝔪 R : RayClassStage K 𝔪 R → IdelicBruhatSpace K) =
        stageIncl K 𝔪 R ∘ mulStage 𝔪 R from heq]
    exact (IdelicBruhatSpace.stageInclCLM K 𝔪 R).continuous.comp (mulStage 𝔪 R).continuous

@[simp] theorem normPowMulCLM_apply {K : Type*} [Field K] [NumberField K] (a : ℝ)
    (φ : IdelicBruhatSpace K) (c : IdeleClassGroup (𝓞 K) K) :
    normPowMulCLM K a φ c = φ c * ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) :=
  congrArg (fun ψ : IdelicBruhatSpace K ↦ ψ c)
    (TauCeti.FinalLocallyConvexTopology.lift_apply (𝕜 := ℂ) _ _ _ φ)

@[simp] theorem normPowMulCLM_comp_neg {K : Type*} [Field K] [NumberField K] (a : ℝ)
    (φ : IdelicBruhatSpace K) :
    normPowMulCLM K (-a) (normPowMulCLM K a φ) = φ := by
  ext c
  have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
  simp only [normPowMulCLM_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
    add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, mul_one]

end NormPowMul

/-! ### 1. Explicit-Formula Continuous Linear Functionals in `StrongDual ℂ` -/

section DualFunctionals

/-! #### 1.1 Global Mellin and Pole Functionals -/

section MellinFunctionals

variable {K : Type*} [Field K] [NumberField K]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]

private lemma integrable_bruhat_mul_char (φ : IdelicBruhatSpace K) (c : HeckeCharacter K) :
    Integrable (fun g ↦ φ g * (c g : ℂ)) μ :=
  (φ.continuous_coe.mul (Units.continuous_val.comp c.continuous)).integrable_of_hasCompactSupport
    φ.hasCompactSupport_coe.mul_right

/-- Global Mellin transform `φ ↦ ∫_{C_K} φ(g) c(g) dμ(g)` as an element of
`StrongDual ℂ (IdelicBruhatSpace K)`. -/
def mellinFunctional (c : HeckeCharacter K) : StrongDual ℂ (IdelicBruhatSpace K) :=
  let toLM : IdelicBruhatSpace K →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ modulatedMellin μ (φ : IdeleClassGroup (𝓞 K) K → ℂ) c
      map_add' := fun φ₁ φ₂ ↦ by
        have hsum : (⇑(φ₁ + φ₂) : IdeleClassGroup (𝓞 K) K → ℂ) = ⇑φ₁ + ⇑φ₂ := rfl
        rw [hsum, modulatedMellin_add μ c (integrable_bruhat_mul_char μ φ₁ c)
          (integrable_bruhat_mul_char μ φ₂ c)]
      map_smul' := fun a φ ↦ by
        have hsm : (⇑(a • φ) : IdeleClassGroup (𝓞 K) K → ℂ) = a • ⇑φ := rfl
        rw [hsm, modulatedMellin_smul, RingHom.id_apply, smul_eq_mul] }
  TauCeti.FinalLocallyConvexTopology.lift _ toLM fun ⟨𝔪, R⟩ ↦ by
    classical
    change Continuous (toLM.comp (stageIncl K 𝔪 R))
    refine continuous_on_rayClassStage_of_seminorm_bound 𝔪 R (toLM.comp (stageIncl K 𝔪 R))
      fun r ↦ ?_
    let Ksupp := IdelicBruhatSpace.normBandCompact K R
    have hK_comp : IsCompact Ksupp := IdelicBruhatSpace.isCompact_normBandCompact K R
    have hμK_lt : μ Ksupp < (⊤ : ℝ≥0∞) := hK_comp.measure_lt_top
    obtain ⟨Mc, hMc⟩ := (hK_comp.image (Units.continuous_val.comp c.continuous).norm).bddAbove
    let C := (μ Ksupp).toReal * max Mc 0
    refine ⟨{0}, C, by positivity, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton]
    change ‖modulatedMellin μ (stageIncl K 𝔪 R (Pi.single r f) :
        IdeleClassGroup (𝓞 K) K → ℂ) c‖ ≤ C * N[ℂ]_{closedIccCompacts R, 0} f
    have hsupp : tsupport (stageIncl K 𝔪 R (Pi.single r f) : IdeleClassGroup (𝓞 K) K → ℂ) ⊆
        Ksupp :=
      IdelicBruhatSpace.tsupport_stageIncl_subset 𝔪 R (Pi.single r f)
    have hint_eq : modulatedMellin μ (stageIncl K 𝔪 R (Pi.single r f) :
        IdeleClassGroup (𝓞 K) K → ℂ) c =
        ∫ g in Ksupp, stageIncl K 𝔪 R (Pi.single r f) g * (c g : ℂ) ∂μ := by
      rw [modulatedMellin_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro g hg
      have hg' : stageIncl K 𝔪 R (Pi.single r f) g = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hg (hsupp h)
      simp [hg']
    rw [hint_eq]
    have hpt : ∀ g ∈ Ksupp, ‖stageIncl K 𝔪 R (Pi.single r f) g * (c g : ℂ)‖ ≤
        max Mc 0 * N[ℂ]_{closedIccCompacts R, 0} f := by
      intro g hg
      rw [norm_mul, mul_comm]
      refine mul_le_mul ((hMc ⟨g, hg, rfl⟩).trans (le_max_left _ _)) ?_
        (norm_nonneg _) (le_max_right _ _)
      by_cases hgr : rayClassQuotient 𝔪 g = r
      · simp only [stageIncl_apply, hgr, Pi.single_eq_same]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
      · simp [stageIncl_apply, Pi.single_eq_of_ne hgr]
    exact (norm_setIntegral_le_of_norm_le_const hμK_lt hpt).trans_eq
      (by simp [C, Measure.real]; ring)

@[simp] theorem mellinFunctional_apply (c : HeckeCharacter K) (φ : IdelicBruhatSpace K) :
    mellinFunctional μ c φ = modulatedMellin μ (φ : IdeleClassGroup (𝓞 K) K → ℂ) c :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ

theorem mellinFunctional_normPowMulCLM (c : HeckeCharacter K) (a : ℝ) (φ : IdelicBruhatSpace K) :
    mellinFunctional μ c (normPowMulCLM K a φ) =
      mellinFunctional μ (c * HeckeCharacter.normPow K (a : ℂ)) φ := by
  simp only [mellinFunctional_apply, modulatedMellin_def, normPowMulCLM_apply,
    ContinuousMonoidHom.mul_apply, Units.val_mul, HeckeCharacter.normPow_apply]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [Complex.ofReal_cpow (coe_ideleClassNorm_pos g).le]
  ring

/-- Pole term functional `φ ↦ vol⁻¹ * ∫_{C_K} φ(g) |g|^s dμ(g)` (in particular `s = ± 1/2`) as
an element of `StrongDual ℂ (IdelicBruhatSpace K)`. -/
def poleFunctional (vol : ℝ) (s : ℂ) : StrongDual ℂ (IdelicBruhatSpace K) :=
  ((vol : ℂ)⁻¹) • mellinFunctional μ (HeckeCharacter.normPow K s)

@[simp] theorem poleFunctional_apply (vol : ℝ) (s : ℂ) (φ : IdelicBruhatSpace K) :
    poleFunctional μ vol s φ =
      (vol : ℂ)⁻¹ * modulatedMellin μ (φ : IdeleClassGroup (𝓞 K) K → ℂ)
        (HeckeCharacter.normPow K s) := by
  simp [poleFunctional, mellinFunctional_apply]

end MellinFunctionals

/-! #### 1.2 Non-Archimedean Local Weil Functionals -/

section NonArchWeilFunctional

variable {K : Type*} [Field K] [NumberField K]

/-- Normalization factor `log q_v / μ_v(𝒪_vˣ)` for the non-Archimedean local Weil distribution. -/
def nonArchWeilNormFactor (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] (μ_v : Measure (v.adicCompletion K)ˣ) : ℂ :=
  ((Real.log (v.asIdeal.absNorm : ℝ) /
    (μ_v (localUnits v : Set (v.adicCompletion K)ˣ)).toReal : ℝ) : ℂ)

private lemma ofAdicCompletion_mem_rayClassCompactSubgroup_of_mem_unitFiltration
    (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) {h : (v.adicCompletion K)ˣ}
    (hh : h ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v)) :
    IdeleClassGroup.ofAdicCompletion (𝓞 K) K v h ∈ rayClassCompactSubgroup K 𝔪 := by
  rw [mem_rayClassCompactSubgroup_iff]
  refine ⟨mem_raySubgroup_iff.mpr ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v h,
      ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hh, rfl⟩,
    Units.ext <| NNReal.eq ?_⟩
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion, Units.val_one, NNReal.coe_one]
  refine (mem_localUnits_iff_norm_eq_one v h).mp ?_
  rw [mem_localUnits_iff_valued_eq_one]
  exact ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp hh).1

private lemma bruhat_comp_ofAdicCompletion_invariant (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ)
    {h : (v.adicCompletion K)ˣ}
    (hh : h ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v)) :
    (stageIncl K 𝔪 R ψ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) (u * h) =
      (stageIncl K 𝔪 R ψ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) u := by
  simp only [Function.comp_apply, map_mul]
  exact IdelicBruhatSpace.stageIncl_invariant 𝔪 R ψ _
    (ofAdicCompletion_mem_rayClassCompactSubgroup_of_mem_unitFiltration 𝔪 v hh)

private lemma isLocallyConstant_bruhat_comp_ofAdicCompletion (φ : IdelicBruhatSpace K)
    (v : HeightOneSpectrum (𝓞 K)) :
    IsLocallyConstant (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) := by
  obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
  intro S
  refine isOpen_iff_mem_nhds.mpr fun u hu ↦ ?_
  let U : Set (v.adicCompletion K)ˣ :=
    (TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v) : Set (v.adicCompletion K)ˣ)
  have hU_nhds : (u * ·) '' U ∈ 𝓝 u :=
    ((Homeomorph.mulLeft u).isOpenMap _
      (TauCeti.isOpen_unitFiltration (𝔪.exponent v))).mem_nhds
      ⟨1, (TauCeti.unitFiltration _ _).one_mem, mul_one u⟩
  refine Filter.mem_of_superset hU_nhds fun x ⟨h, hh, hux⟩ ↦ ?_
  change (stageIncl K 𝔪 R ψ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) x ∈ S
  rw [← hux, bruhat_comp_ofAdicCompletion_invariant 𝔪 R ψ v u hh]
  exact hu

/-- Non-Archimedean local Weil distribution
`φ ↦ (log q_v / μ_v(𝒪_vˣ)) * nonArchWeilPV v μ_v (φ ∘ ofAdicCompletion v)`
as an element of `StrongDual ℂ (IdelicBruhatSpace K)`. -/
def nonArchWeilFunctional (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ_v : Measure (v.adicCompletion K)ˣ) [μ_v.IsHaarMeasure] :
    StrongDual ℂ (IdelicBruhatSpace K) :=
  let toLM : IdelicBruhatSpace K →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦
        nonArchWeilNormFactor v μ_v *
          nonArchWeilPV v μ_v (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)
      map_add' := fun φ₁ φ₂ ↦ by
        have h1_lc := isLocallyConstant_bruhat_comp_ofAdicCompletion φ₁ v
        have h2_lc := isLocallyConstant_bruhat_comp_ofAdicCompletion φ₂ v
        have h1_cs := hasCompactSupport_comp_ofAdicCompletion v φ₁.hasCompactSupport_coe
        have h2_cs := hasCompactSupport_comp_ofAdicCompletion v φ₂.hasCompactSupport_coe
        have hsum : (⇑(φ₁ + φ₂) ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) =
            (⇑φ₁ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) +
              (⇑φ₂ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) := rfl
        rw [hsum, nonArchWeilPV_add v μ_v h1_lc h1_cs h2_lc h2_cs, mul_add]
      map_smul' := fun a φ ↦ by
        have hsm : (⇑(a • φ) ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) =
            a • (⇑φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) := rfl
        rw [hsm, nonArchWeilPV_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  TauCeti.FinalLocallyConvexTopology.lift _ toLM fun ⟨𝔪, R⟩ ↦ by
    classical
    change Continuous (toLM.comp (stageIncl K 𝔪 R))
    refine continuous_on_rayClassStage_of_seminorm_bound 𝔪 R (toLM.comp (stageIncl K 𝔪 R))
      fun r ↦ ?_
    let K_mu := (μ_v (localUnits v : Set (v.adicCompletion K)ˣ)).toReal
    let Cpv := K_mu * (2 * (v.asIdeal.absNorm : ℝ) ^ 𝔪.exponent v +
      2 / ((v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) - 1))
    let C := ‖nonArchWeilNormFactor v μ_v‖ * Cpv
    have hC_nn : 0 ≤ C := by
      have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := one_lt_absNorm_real v
      have hqh : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_lt_rpow hq (by norm_num)
      have hsub : 0 < (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) - 1 := sub_pos.mpr hqh
      have hKmu : 0 ≤ K_mu := ENNReal.toReal_nonneg
      have hCpv : 0 ≤ Cpv := mul_nonneg hKmu (by positivity)
      exact mul_nonneg (norm_nonneg _) hCpv
    refine ⟨{0}, C, hC_nn, fun f ↦ ?_⟩
    simp only [Finset.sup_singleton, LinearMap.comp_apply, toLM, LinearMap.coe_mk, AddHom.coe_mk]
    let φv := stageIncl K 𝔪 R (Pi.single r f) ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v
    have hsupp : Function.support φv ⊆ {u : (v.adicCompletion K)ˣ |
        Real.exp (-(R : ℝ)) ≤ ‖(u : v.adicCompletion K)‖ ∧
        ‖(u : v.adicCompletion K)‖ ≤ Real.exp (R : ℝ)} := by
      intro u hu
      have hmem : logPosReal (ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u)) ∈
          closedIccCompacts R := by
        by_contra hnot
        apply hu
        simp only [φv, Function.comp_apply, stageIncl_apply]
        by_cases hr : rayClassQuotient 𝔪 (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = r
        · rw [hr, Pi.single_eq_same]; exact (f.zero_on_compl hnot)
        · rw [Pi.single_eq_of_ne hr]; rfl
      rw [mem_closedIccCompacts_iff] at hmem
      have hnorm_pos : 0 < ‖(u : v.adicCompletion K)‖ := norm_pos_iff.mpr u.ne_zero
      have hlog : logPosReal (ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u)) =
          Real.log ‖(u : v.adicCompletion K)‖ := by
        rw [logPosReal_def, IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
          coe_ideleNorm_ofAdicCompletion]
      rw [hlog] at hmem
      exact ⟨by simpa [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hmem.1,
        by simpa [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hmem.2⟩
    have hbd : ∀ u : (v.adicCompletion K)ˣ, ‖φv u‖ ≤ N[ℂ]_{closedIccCompacts R, 0} f := by
      intro u
      simp only [φv, Function.comp_apply, stageIncl_apply]
      by_cases hr : rayClassQuotient 𝔪 (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) = r
      · rw [hr, Pi.single_eq_same]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
      · rw [Pi.single_eq_of_ne hr]; simp
    have hpv := norm_nonArchWeilPV_le v μ_v (Real.exp_pos (-(R : ℝ))) (apply_nonneg _ _)
      (𝔪.exponent v) hsupp
      (fun u h hh ↦ bruhat_comp_ofAdicCompletion_invariant 𝔪 R (Pi.single r f) v u hh) hbd
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hpv (norm_nonneg _)).trans_eq (by ring)

@[simp] theorem nonArchWeilFunctional_apply (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ_v : Measure (v.adicCompletion K)ˣ) [μ_v.IsHaarMeasure] (φ : IdelicBruhatSpace K) :
    nonArchWeilFunctional v μ_v φ =
      nonArchWeilNormFactor v μ_v *
        nonArchWeilPV v μ_v (φ ∘ IdeleClassGroup.ofAdicCompletion (𝓞 K) K v) :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ

end NonArchWeilFunctional

/-! #### 1.3 Archimedean Local Weil Functionals -/

section ArchWeilFunctional

variable {K : Type*} [Field K] [NumberField K]

/-- Canonical cutoff function `1_{‖u - 1‖ < 1/2}` on `w.Completionˣ` for Archimedean local Weil
distributions. -/
def bruhatArchCutoff (w : InfinitePlace K) : w.Completionˣ → ℝ :=
  Set.indicator {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ < 1 / 2} (fun _ ↦ 1)

omit [NumberField K] in
theorem bruhatArchCutoff_measurable (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    Measurable (bruhatArchCutoff w) :=
  measurable_const.indicator
    (isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const).measurableSet

omit [NumberField K] in
theorem bruhatArchCutoff_hasCompactSupport (w : InfinitePlace K) :
    HasCompactSupport (bruhatArchCutoff w) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_setOf_norm_le_completion w 2)
    fun u hu ↦ ?_
  have hlt : ‖(u : w.Completion) - 1‖ < 1 / 2 := by
    by_contra hnot
    have hnot' : u ∉ {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ < 1 / 2} := hnot
    exact hu (Set.indicator_of_notMem hnot' _)
  have h1 : ‖(u : w.Completion)‖ - 1 ≤ ‖(u : w.Completion) - 1‖ := by
    simpa using norm_sub_norm_le (u : w.Completion) 1
  have h2 : 1 - ‖(u : w.Completion)‖ ≤ ‖(u : w.Completion) - 1‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (1 : w.Completion) (u : w.Completion)
  have hpos : 0 < ‖(u : w.Completion)‖ := by linarith
  refine ⟨by linarith, ?_⟩
  rw [Units.val_inv_eq_inv_val, norm_inv]
  exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith)

omit [NumberField K] in
theorem bruhatArchCutoff_abs_le_one (w : InfinitePlace K) (u : w.Completionˣ) :
    |bruhatArchCutoff w u| ≤ 1 := by
  by_cases h : ‖(u : w.Completion) - 1‖ < 1 / 2
  · have h' : u ∈ {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ < 1 / 2} := h
    rw [bruhatArchCutoff, Set.indicator_of_mem h']
    norm_num
  · have h' : u ∉ {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ < 1 / 2} := h
    rw [bruhatArchCutoff, Set.indicator_of_notMem h']
    norm_num

omit [NumberField K] in
theorem bruhatArchCutoff_eq_one_of_norm_sub_le (w : InfinitePlace K) {u : w.Completionˣ}
    (hu : ‖(u : w.Completion) - 1‖ ≤ 1 / 4) :
    bruhatArchCutoff w u = 1 :=
  Set.indicator_of_mem (lt_of_le_of_lt hu (by norm_num)) _

private lemma rayClassQuotient_ofCompletion_eq_one_of_norm_sub_le
    (𝔪 : Modulus K) (w : InfinitePlace K) {u : w.Completionˣ}
    (hu : ‖(u : w.Completion) - 1‖ ≤ 1 / 4) :
    rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = 1 := by
  rw [← MonoidHom.mem_ker, ker_rayClassQuotient]
  rcases w.isReal_or_isComplex with hw | hw
  · refine mem_raySubgroup_iff.mpr ⟨IdeleGroup.ofCompletion (𝓞 K) K w u, ?_, rfl⟩
    refine mem_ideleCongruenceSubgroup_iff.mpr
      ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun w' _ ↦ ?_⟩
    by_cases hww' : w'.1 = w
    · have h_eq : w' = ⟨w, hw⟩ := Subtype.ext hww'
      subst h_eq
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
      have hdist :
          |InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) - 1| =
            ‖(u : w.Completion) - 1‖ := by
        have h := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).dist_eq
          (u : w.Completion) 1
        rwa [map_one, Real.dist_eq, dist_eq_norm] at h
      linarith [(abs_le.mp (hdist ▸ hu)).1]
    · rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hww', Units.val_one, map_one]
      exact one_pos
  · refine ofCompletion_mem_raySubgroup (fun w' _ h ↦ ?_) u
    exact InfinitePlace.not_isReal_iff_isComplex.mpr hw (h ▸ w'.2)

private lemma norm_bruhat_comp_ofCompletion_sub_one_le (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) (w : InfinitePlace K) {u : w.Completionˣ}
    (hu : ‖(u : w.Completion) - 1‖ ≤ 1 / 4) :
    ‖stageIncl K 𝔪 R ψ (IdeleClassGroup.ofCompletion (𝓞 K) K w u) -
        stageIncl K 𝔪 R ψ (IdeleClassGroup.ofCompletion (𝓞 K) K w 1)‖ ≤
      (8 / 3 * N[ℂ]_{closedIccCompacts R, 1} (ψ 1)) * ‖(u : w.Completion) - 1‖ := by
  have hq : rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = 1 :=
    rayClassQuotient_ofCompletion_eq_one_of_norm_sub_le 𝔪 w hu
  have h1 : stageIncl K 𝔪 R ψ (IdeleClassGroup.ofCompletion (𝓞 K) K w 1) = ψ 1 0 := by
    simp [stageIncl_apply]
  have hu_norm : logPosReal (ideleClassNorm (IdeleClassGroup.ofCompletion (𝓞 K) K w u)) =
      (w.mult : ℝ) * Real.log ‖(u : w.Completion)‖ := by
    have harch : archNorm w (u : w.Completion) = ‖(u : w.Completion)‖ ^ w.mult := by
      rcases w.isReal_or_isComplex with hw | hw
      · rw [archNorm_of_isReal hw, hw.mult_eq_one, pow_one]
      · rw [archNorm_of_isComplex hw, hw.mult_eq_two]
    rw [logPosReal_def, IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofCompletion, ← archNorm_eq_completionNormalizedAbsValue, harch, Real.log_pow]
  have hval : stageIncl K 𝔪 R ψ (IdeleClassGroup.ofCompletion (𝓞 K) K w u) -
      stageIncl K 𝔪 R ψ (IdeleClassGroup.ofCompletion (𝓞 K) K w 1) =
      ψ 1 ((w.mult : ℝ) * Real.log ‖(u : w.Completion)‖) - ψ 1 0 := by
    rw [h1, stageIncl_apply, hq, hu_norm]
  rw [hval]
  have hnu_ge : 3 / 4 ≤ ‖(u : w.Completion)‖ := by
    linarith [show 1 - ‖(u : w.Completion)‖ ≤ ‖(u : w.Completion) - 1‖ by
      simpa [norm_sub_rev] using norm_sub_norm_le (1 : w.Completion) (u : w.Completion)]
  have hnu_pos : 0 < ‖(u : w.Completion)‖ := by linarith
  have hlog_abs : |Real.log ‖(u : w.Completion)‖| ≤ (4 / 3 : ℝ) * ‖(u : w.Completion) - 1‖ := by
    have habs_norm : |‖(u : w.Completion)‖ - 1| ≤ ‖(u : w.Completion) - 1‖ := by
      simpa using abs_norm_sub_norm_le (u : w.Completion) 1
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hinv : -Real.log ‖(u : w.Completion)‖ ≤ (‖(u : w.Completion)‖)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr hnu_pos)
      have hfrac : (‖(u : w.Completion)‖)⁻¹ - 1 ≤ (4 / 3 : ℝ) * |‖(u : w.Completion)‖ - 1| := by
        rw [inv_eq_one_div, div_sub_one hnu_pos.ne', div_le_iff₀ hnu_pos]
        have h1_sub : 1 - ‖(u : w.Completion)‖ ≤ (4 / 3 : ℝ) * ‖(u : w.Completion)‖ *
            |‖(u : w.Completion)‖ - 1| := by
          have h1 : 1 - ‖(u : w.Completion)‖ ≤ |‖(u : w.Completion)‖ - 1| := by
            simpa [abs_sub_comm] using le_abs_self (1 - ‖(u : w.Completion)‖)
          have hmul : 1 ≤ (4 / 3 : ℝ) * ‖(u : w.Completion)‖ := by linarith
          exact h1.trans (le_mul_of_one_le_left (abs_nonneg _) hmul)
        linarith
      linarith [mul_le_mul_of_nonneg_left habs_norm (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    · exact (Real.log_le_sub_one_of_pos hnu_pos).trans
        ((le_abs_self _).trans (habs_norm.trans
          (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))))
  have hwmult : (w.mult : ℝ) ≤ 2 := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [hw.mult_eq_one]; norm_num
    · rw [hw.mult_eq_two]; norm_num
  have harg : ‖(w.mult : ℝ) * Real.log ‖(u : w.Completion)‖ - 0‖ ≤
      (8 / 3 : ℝ) * ‖(u : w.Completion) - 1‖ := by
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (w.mult : ℝ) * |Real.log ‖(u : w.Completion)‖|
        ≤ 2 * ((4 / 3 : ℝ) * ‖(u : w.Completion) - 1‖) :=
          mul_le_mul hwmult hlog_abs (abs_nonneg _) (by norm_num)
      _ = (8 / 3 : ℝ) * ‖(u : w.Completion) - 1‖ := by ring
  have hmvt : ‖ψ 1 ((w.mult : ℝ) * Real.log ‖(u : w.Completion)‖) - ψ 1 0‖ ≤
      N[ℂ]_{closedIccCompacts R, 1} (ψ 1) * ‖(w.mult : ℝ) * Real.log ‖(u : w.Completion)‖ - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ ((ψ 1).contDiff.differentiable (by simp)) x)
      (fun x _ ↦ by
        have hfderiv : ‖fderiv ℝ (ψ 1) x‖ = ‖iteratedFDeriv ℝ 1 (ψ 1) x‖ := by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        rw [hfderiv]
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
      trivial trivial
  exact hmvt.trans ((mul_le_mul_of_nonneg_left harg (apply_nonneg _ _)).trans_eq (by ring))

private lemma bruhat_comp_ofCompletion_tsupport_subset (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) (w : InfinitePlace K) :
    tsupport (stageIncl K 𝔪 R ψ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) ⊆
      {u : w.Completionˣ |
        ‖(u : w.Completion)‖ ≤ max 1 (Real.exp (R : ℝ)) ∧
        ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ ≤ max 1 (Real.exp (R : ℝ))} := by
  let C := max 1 (Real.exp (R : ℝ))
  refine closure_minimal (fun u hu ↦ ?_) (isCompact_setOf_norm_le_completion w C).isClosed
  have hmem : logPosReal (ideleClassNorm (IdeleClassGroup.ofCompletion (𝓞 K) K w u)) ∈
      closedIccCompacts R := by
    by_contra hnot
    exact hu ((ψ _).zero_on_compl hnot)
  rw [mem_closedIccCompacts_iff] at hmem
  have harch : archNorm w (u : w.Completion) = ‖(u : w.Completion)‖ ^ w.mult := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [archNorm_of_isReal hw, hw.mult_eq_one, pow_one]
    · rw [archNorm_of_isComplex hw, hw.mult_eq_two]
  have hlog : logPosReal (ideleClassNorm (IdeleClassGroup.ofCompletion (𝓞 K) K w u)) =
      Real.log (‖(u : w.Completion)‖ ^ w.mult) := by
    rw [logPosReal_def, IdeleClassGroup.ofCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofCompletion, ← archNorm_eq_completionNormalizedAbsValue, harch]
  rw [hlog] at hmem
  have hu_pos : 0 < ‖(u : w.Completion)‖ := norm_pos_iff.mpr u.ne_zero
  have hpow_pos : 0 < ‖(u : w.Completion)‖ ^ w.mult := pow_pos hu_pos _
  have hpow_le : ‖(u : w.Completion)‖ ^ w.mult ≤ Real.exp (R : ℝ) := by
    rw [← Real.exp_log hpow_pos]
    exact Real.exp_le_exp.mpr hmem.2
  have hpow_ge : Real.exp (-(R : ℝ)) ≤ ‖(u : w.Completion)‖ ^ w.mult := by
    rw [← Real.exp_log hpow_pos]
    exact Real.exp_le_exp.mpr hmem.1
  have h1mult : 1 ≤ w.mult := Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero
  have hnorm_le : ∀ x : w.Completion, ‖x‖ ^ w.mult ≤ Real.exp (R : ℝ) → ‖x‖ ≤ C := by
    intro x hx
    by_cases hx1 : ‖x‖ ≤ 1
    · exact hx1.trans (le_max_left 1 _)
    · push Not at hx1
      exact ((by simpa using pow_le_pow_right₀ hx1.le h1mult : ‖x‖ ≤ ‖x‖ ^ w.mult).trans hx).trans
        (le_max_right 1 _)
  refine ⟨hnorm_le _ hpow_le, ?_⟩
  have hinv_le : ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ ^ w.mult ≤ Real.exp (R : ℝ) := by
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow]
    calc (‖(u : w.Completion)‖ ^ w.mult)⁻¹
        ≤ (Real.exp (-(R : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hpow_ge
      _ = Real.exp (R : ℝ) := by rw [Real.exp_neg, inv_inv]
  exact hnorm_le _ hinv_le

/-- Archimedean local Weil distribution
`φ ↦ (archWeilConst w)⁻¹ * archWeilIntegral w α₀ μ_w (φ ∘ ofCompletion w)`
as an element of `StrongDual ℂ (IdelicBruhatSpace K)`. -/
def archWeilFunctional (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ_w : Measure w.Completionˣ) [μ_w.IsHaarMeasure]
    {δ₀ M₀ : ℝ} (hδ₀ : 0 < δ₀) (hα_meas : Measurable α₀) (hα_cs : HasCompactSupport α₀)
    (hα_bdd : ∀ u : w.Completionˣ, |α₀ u| ≤ M₀)
    (hα_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ₀ → α₀ u = 1) :
    StrongDual ℂ (IdelicBruhatSpace K) :=
  let δ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hα_one' : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₀ u = 1 :=
    fun u hu ↦ hα_one u (hu.trans (min_le_left _ _))
  have hint_fn (φ : IdelicBruhatSpace K) :
      Integrable (archWeilIntegrand w α₀ (φ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w)) μ_w := by
    obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
    exact integrable_archWeilIntegrand w μ_w hδ_pos hδ_le_half
      (mul_nonneg (by norm_num) (apply_nonneg _ _))
      (φ := stageIncl K 𝔪 R ψ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w)
      ((stageIncl K 𝔪 R ψ).continuous_coe.comp (IdeleClassGroup.continuous_ofCompletion (𝓞 K) K w))
      (hasCompactSupport_comp_ofCompletion w (stageIncl K 𝔪 R ψ).hasCompactSupport_coe)
      (fun u hu ↦ norm_bruhat_comp_ofCompletion_sub_one_le 𝔪 R ψ w
        (hu.trans (min_le_right _ _)))
      hα_meas hα_cs hα_bdd hα_one'
  let toLM : IdelicBruhatSpace K →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦
        ((archWeilConst w : ℂ)⁻¹) *
          archWeilIntegral w α₀ μ_w (φ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w)
      map_add' := fun φ₁ φ₂ ↦ by
        have hsum : (⇑(φ₁ + φ₂) ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) =
            (⇑φ₁ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) +
              (⇑φ₂ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) := rfl
        rw [hsum, archWeilIntegral_add w α₀ μ_w (hint_fn φ₁) (hint_fn φ₂), mul_add]
      map_smul' := fun a φ ↦ by
        have hsm : (⇑(a • φ) ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) =
            a • (⇑φ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) := rfl
        rw [hsm, archWeilIntegral_smul, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  TauCeti.FinalLocallyConvexTopology.lift _ toLM fun ⟨𝔪, R⟩ ↦ by
    classical
    change Continuous (toLM.comp (stageIncl K 𝔪 R))
    refine continuous_on_rayClassStage_of_seminorm_bound 𝔪 R (toLM.comp (stageIncl K 𝔪 R))
      fun r ↦ ?_
    let CR := max 1 (Real.exp (R : ℝ))
    let Ksupp := {u : w.Completionˣ |
      ‖(u : w.Completion)‖ ≤ CR ∧ ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ ≤ CR}
    have hKsupp : IsCompact Ksupp := isCompact_setOf_norm_le_completion w CR
    let I₁ := ∫ u in {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ},
      (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹ ∂μ_w
    let I₂ := ∫ u in (Ksupp ∪ tsupport α₀) \
        {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ},
      (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult ∂μ_w
    have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg
      (isClosed_le (Units.continuous_val.sub continuous_const).norm
        continuous_const).measurableSet
      fun u _ ↦ inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
    have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg
      ((hKsupp.union hα_cs).isClosed.measurableSet.diff
        (isClosed_le (Units.continuous_val.sub continuous_const).norm
          continuous_const).measurableSet)
      fun u _ ↦ by
        have harch_nn : 0 ≤ archNorm w (u : w.Completion) := by
          rcases w.isReal_or_isComplex with hw | hw
          · rw [archNorm_of_isReal hw]; exact norm_nonneg _
          · rw [archNorm_of_isComplex hw]; exact sq_nonneg _
        exact div_nonneg (add_nonneg (Real.rpow_nonneg harch_nn _) (abs_nonneg _))
          (pow_nonneg hδ_pos.le _)
    let C := (archWeilConst w)⁻¹ * (5 * I₁ + I₂)
    refine ⟨{0, 1}, C, mul_nonneg (inv_nonneg.mpr (archWeilConst_pos w).le) (by positivity),
      fun f ↦ ?_⟩
    let S := ({0, 1} : Finset ℕ).sup
      (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ (closedIccCompacts R))
    have h0 : N[ℂ]_{closedIccCompacts R, 0} f ≤ S f :=
      Seminorm.le_finset_sup_apply (by simp)
    have h1 : N[ℂ]_{closedIccCompacts R, 1} f ≤ S f :=
      Seminorm.le_finset_sup_apply (by simp)
    let φ := stageIncl K 𝔪 R (Pi.single r f)
    let φw := (φ : IdeleClassGroup (𝓞 K) K → ℂ) ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w
    have hφ_bdd : ∀ u : w.Completionˣ, ‖φw u‖ ≤ S f := fun u ↦ by
      dsimp only [φw, Function.comp_apply, φ, stageIncl_apply]
      by_cases hqr : rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = r
      · rw [hqr, Pi.single_eq_same]
        exact (ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ).trans h0
      · rw [Pi.single_eq_of_ne hqr]; simp [apply_nonneg]
    have hlip : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ →
        ‖φw u - φw 1‖ ≤ (8 / 3 * S f) * ‖(u : w.Completion) - 1‖ := by
      intro u hu
      have hbase := norm_bruhat_comp_ofCompletion_sub_one_le 𝔪 R (Pi.single r f) w
        (hu.trans (min_le_right _ _))
      by_cases hr1 : r = 1
      · subst hr1
        rw [Pi.single_eq_same] at hbase
        exact hbase.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) (norm_nonneg _))
      · rw [Pi.single_eq_of_ne (Ne.symm hr1)] at hbase
        have hbase0 : ‖φw u - φw 1‖ ≤ 0 := by simpa [φw, φ, map_zero] using hbase
        exact hbase0.trans (mul_nonneg (mul_nonneg (by norm_num) (apply_nonneg _ _))
          (norm_nonneg _))
    have hbd := norm_archWeilIntegral_le w μ_w hKsupp hδ_pos hδ_le_half
      (mul_nonneg (by norm_num) (apply_nonneg _ _)) (apply_nonneg _ _)
      (φ.continuous_coe.comp (IdeleClassGroup.continuous_ofCompletion (𝓞 K) K w))
      (bruhat_comp_ofCompletion_tsupport_subset 𝔪 R (Pi.single r f) w)
      hφ_bdd hlip hα_meas hα_cs hα_bdd hα_one'
    simp only [LinearMap.comp_apply, toLM, LinearMap.coe_mk, AddHom.coe_mk]
    have hnorm_const : ‖((archWeilConst w : ℂ)⁻¹)‖ = (archWeilConst w)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (archWeilConst_pos w)]
    rw [norm_mul, hnorm_const]
    refine (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (archWeilConst_pos w).le)).trans ?_
    have hinner : (3 / 2 * (8 / 3 * S f) + S f) * I₁ + S f * I₂ = (5 * I₁ + I₂) * S f := by
      ring
    change (archWeilConst w)⁻¹ * ((3 / 2 * (8 / 3 * S f) + S f) * I₁ + S f * I₂) ≤ C * S f
    rw [hinner, ← mul_assoc]

@[simp] theorem archWeilFunctional_apply (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ_w : Measure w.Completionˣ) [μ_w.IsHaarMeasure]
    {δ₀ M₀ : ℝ} (hδ₀ : 0 < δ₀) (hα_meas : Measurable α₀) (hα_cs : HasCompactSupport α₀)
    (hα_bdd : ∀ u : w.Completionˣ, |α₀ u| ≤ M₀)
    (hα_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ₀ → α₀ u = 1)
    (φ : IdelicBruhatSpace K) :
    archWeilFunctional w α₀ μ_w hδ₀ hα_meas hα_cs hα_bdd hα_one φ =
      ((archWeilConst w : ℂ)⁻¹) *
        archWeilIntegral w α₀ μ_w (φ ∘ IdeleClassGroup.ofCompletion (𝓞 K) K w) :=
  TauCeti.FinalLocallyConvexTopology.lift_apply _ _ _ φ

end ArchWeilFunctional

end DualFunctionals

/-! ### 2. Rapid Decay, Lemma B.4.4.9, Finiteness, and Strong-Dual Convergence -/

section ExplicitFormulaConvergence

/-- Descent of `ψ : RayClassStage K 𝔪 R` to `ModulatedAbelianLie 0 (RayClassGroup 𝔪)`. -/
private def lieDescent (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) (R : ℕ)
    (ψ : RayClassStage K 𝔪 R) : ModulatedAbelianLie 0 (RayClassGroup 𝔪) → ℂ :=
  fun p ↦ ψ p.2.1 (logPosReal p.2.2)

private lemma lieDescent_isSmoothCompactlySupportedLie (K : Type*) [Field K] [NumberField K]
    (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R) :
    let _ : TopologicalSpace (RayClassGroup 𝔪) := ⊥
    IsSmoothCompactlySupportedLie (lieDescent K 𝔪 R ψ) := by
  let _ : TopologicalSpace (RayClassGroup 𝔪) := ⊥
  let _ : DiscreteTopology (RayClassGroup 𝔪) := ⟨rfl⟩
  refine ⟨fun r ↦ ?_, ?_⟩
  · have heq : abelianLieCoordPullback (lieDescent K 𝔪 R ψ) r =
        fun p : (Fin 0 → ℝ) × ℝ ↦ ψ r p.2 := by
      ext ⟨_, u⟩
      simp [abelianLieCoordPullback_apply, lieDescent]
    rw [heq]
    exact (ψ r).contDiff.comp contDiff_snd
  · let K_lie : Set (ModulatedAbelianLie 0 (RayClassGroup 𝔪)) :=
      Set.univ ×ˢ (Set.univ ×ˢ (expPosReal '' Set.Icc (-(R : ℝ)) (R : ℝ)))
    have hK_lie : IsCompact K_lie := isCompact_univ.prod (isCompact_univ.prod
      (isCompact_Icc.image (expPosRealHomeomorph.continuous.congr fun u ↦
        expPosRealHomeomorph_apply u)))
    refine HasCompactSupport.of_support_subset_isCompact hK_lie fun ⟨u, r, t⟩ hp ↦ ?_
    refine ⟨trivial, trivial, logPosReal t, ?_, expPosReal_logPosReal t⟩
    by_contra hnot
    exact hp ((ψ r).zero_on_compl hnot)

private lemma isProperMap_quotientMk_compact {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (K : Subgroup G) (hK : IsCompact (K : Set G)) :
    IsProperMap (QuotientGroup.mk' K) := by
  let _ : T2Space (G ⧸ K) := ModulatedLCAGroup.t2Space_quotient_of_isCompact K hK
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, fun q ↦ ?_⟩
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  have hpre : (QuotientGroup.mk' K) ⁻¹' {(g : G ⧸ K)} = (g * ·) '' (K : Set G) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
      QuotientGroup.eq, Set.mem_image, SetLike.mem_coe]
    refine ⟨fun hx ↦ ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · exact (show (x⁻¹ * g)⁻¹ = g⁻¹ * x by rw [mul_inv_rev, inv_inv, mul_comm]) ▸ K.inv_mem hx
    · rw [← hxy, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact K.inv_mem hy
  exact hpre ▸ hK.image (continuous_const_mul g)

/-- Uniform rapid vertical-strip decay for any `φ = stageIncl K 𝔪 R ψ` against
`rayClassShiftChar 𝔪 χ s`. -/
theorem exists_strip_rapid_decay_stageIncl {K : Type*} [Field K] [NumberField K]
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (𝔪 : Modulus K) (R : ℕ) (ψ : RayClassStage K 𝔪 R) (σ₁ σ₂ : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      σ₁ ≤ s.re → s.re ≤ σ₂ →
      (1 + |s.im|) ^ M *
        ‖modulatedMellin μ (stageIncl K 𝔪 R ψ : IdeleClassGroup (𝓞 K) K → ℂ)
          (rayClassShiftChar 𝔪 χ s)‖ ≤ C := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let _ : TopologicalSpace (RayClassGroup 𝔪) := ⊥
  let _ : DiscreteTopology (RayClassGroup 𝔪) := ⟨rfl⟩
  let _ : IsTopologicalGroup (RayClassGroup 𝔪) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let _ := Fintype.ofFinite (RayClassGroup 𝔪)
  let _ : MeasurableSpace (RayClassGroup 𝔪) := ⊤
  let _ : DiscreteMeasurableSpace (RayClassGroup 𝔪) := ⟨fun _ ↦ trivial⟩
  let _ : BorelSpace (RayClassGroup 𝔪) :=
    ⟨le_antisymm
      (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (fun _ _ ↦ trivial)⟩
  let _ : MeasurableSpace (ModulatedAbelianLie 0 (RayClassGroup 𝔪)) := inferInstance
  have _ : BorelSpace (ModulatedAbelianLie 0 (RayClassGroup 𝔪)) := by
    let _ : SecondCountableTopology (Fin 0 → Circle) := inferInstance
    let _ : SecondCountableTopology (RayClassGroup 𝔪) := inferInstance
    let _ : SecondCountableTopology ℝ≥0ˣ := inferInstance
    infer_instance
  let _ : (abelianLieHaar 0 (RayClassGroup 𝔪)).IsHaarMeasure :=
    instIsHaarMeasure_abelianLieHaar 0 (RayClassGroup 𝔪)
  let Kₘ := rayClassCompactSubgroup K 𝔪
  let _ : T2Space (IdeleClassGroup (𝓞 K) K ⧸ Kₘ) :=
    ModulatedLCAGroup.t2Space_quotient_of_isCompact Kₘ (isCompact_rayClassCompactSubgroup K 𝔪)
  let e : IdeleClassGroup (𝓞 K) K ⧸ Kₘ ≃ₜ* ModulatedAbelianLie 0 (RayClassGroup 𝔪) :=
    rayClassQuotientModulatedEquiv K 𝔪 w
  let proj : IdeleClassGroup (𝓞 K) K →ₜ* ModulatedAbelianLie 0 (RayClassGroup 𝔪) :=
    ⟨e.toMonoidHom.comp (QuotientGroup.mk' Kₘ), e.continuous.comp QuotientGroup.continuous_mk⟩
  let _ : (μ.map proj).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ proj.toMonoidHom proj.continuous
      (e.surjective.comp QuotientGroup.mk_surjective)
      ((isProperMap_iff_tendsto_cocompact.mp
        (e.toHomeomorph.isProperMap.comp
          (isProperMap_quotientMk_compact Kₘ (isCompact_rayClassCompactSubgroup K 𝔪)))).2)
  have hlie := lieDescent_isSmoothCompactlySupportedLie K 𝔪 R ψ
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_strip_rapid_decay_modulatedMellin hlie σ₁ σ₂ M
  let μH := abelianLieHaar 0 (RayClassGroup 𝔪)
  let κ : ℝ≥0 := Measure.haarScalarFactor (μ.map proj) μH
  have hsmul : μ.map proj = κ • μH := Measure.isMulLeftInvariant_eq_smul _ μH
  refine ⟨(κ : ℝ) * C₀, mul_nonneg (NNReal.coe_nonneg κ) hC₀, fun χ s hσ₁ hσ₂ ↦ ?_⟩
  let cH : ModulatedAbelianLie 0 (RayClassGroup 𝔪) →ₜ* ℂˣ :=
    modulatedAbelianLieCharacter (fun _ : Fin 0 ↦ 0) χ s
  have hc_eq : cH.comp proj = rayClassShiftChar 𝔪 χ s := by
    ext g
    change (cH (e (g : IdeleClassGroup (𝓞 K) K ⧸ Kₘ)) : ℂ) = _
    rw [show e (g : IdeleClassGroup (𝓞 K) K ⧸ Kₘ) = (1, rayClassQuotient 𝔪 g, ideleClassNorm g)
      from rayClassQuotientModulatedEquiv_mk K 𝔪 w g]
    simp [cH, modulatedAbelianLieCharacter_apply, rayClassShiftChar_apply]
  have hφc : AEStronglyMeasurable (fun h ↦ lieDescent K 𝔪 R ψ h * (cH h : ℂ)) (μ.map proj) :=
    hsmul ▸ (hlie.continuous.aestronglyMeasurable.mul
      (Units.continuous_val.comp cH.continuous).aestronglyMeasurable).mono_ac
      Measure.smul_absolutelyContinuous
  have hdesc : modulatedMellin μ (stageIncl K 𝔪 R ψ : IdeleClassGroup (𝓞 K) K → ℂ)
      (rayClassShiftChar 𝔪 χ s) = ((κ : ℝ) : ℂ) * modulatedMellin μH (lieDescent K 𝔪 R ψ) cH := by
    have hfun : (stageIncl K 𝔪 R ψ : IdeleClassGroup (𝓞 K) K → ℂ) =
        fun g ↦ lieDescent K 𝔪 R ψ (proj g) := by
      ext g
      change stageIncl K 𝔪 R ψ g = lieDescent K 𝔪 R ψ (e (g : IdeleClassGroup (𝓞 K) K ⧸ Kₘ))
      rw [show e (g : IdeleClassGroup (𝓞 K) K ⧸ Kₘ) = (1, rayClassQuotient 𝔪 g, ideleClassNorm g)
        from rayClassQuotientModulatedEquiv_mk K 𝔪 w g]
      simp [lieDescent, stageIncl_apply]
    rw [hfun, ← hc_eq]
    have hmap : modulatedMellin μ (fun g ↦ lieDescent K 𝔪 R ψ (proj g)) (cH.comp proj) =
        modulatedMellin (μ.map proj) (lieDescent K 𝔪 R ψ) cH := by
      rw [modulatedMellin_def, modulatedMellin_def]
      exact (integral_map proj.continuous.measurable.aemeasurable hφc).symm
    rw [hmap, hsmul, modulatedMellin_smul_measure]
  rw [hdesc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg κ)]
  have hdec := hdecay (fun _ : Fin 0 ↦ 0) χ s hσ₁ hσ₂
  simp only [Finset.univ_eq_empty, Finset.sup_empty] at hdec
  have hdec' : (1 + |s.im|) ^ M * ‖modulatedMellin μH (lieDescent K 𝔪 R ψ) cH‖ ≤ C₀ := by
    simpa using hdec
  calc (1 + |s.im|) ^ M * ((κ : ℝ) * ‖modulatedMellin μH (lieDescent K 𝔪 R ψ) cH‖)
      = (κ : ℝ) * ((1 + |s.im|) ^ M * ‖modulatedMellin μH (lieDescent K 𝔪 R ψ) cH‖) := by ring
    _ ≤ (κ : ℝ) * C₀ := mul_le_mul_of_nonneg_left hdec' (NNReal.coe_nonneg κ)

/-- **Lemma B.4.4.9 on `IdelicBruhatSpace K`**: for every `φ : IdelicBruhatSpace K`, every real
shift `a : ℝ`, and every subset `Z ⊆ finiteOrderHeckeZeroSet K`, the shifted Mellin series
`∑_{c ∈ Z} ‖mellinFunctional μ (c * ‖·‖ ^ a) φ‖` converges unconditionally. -/
theorem summable_norm_mellinFunctional_finiteOrderHeckeZeroSet
    {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (a : ℝ) (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ finiteOrderHeckeZeroSet K)
    (φ : IdelicBruhatSpace K) :
    Summable fun c : Z ↦ ‖mellinFunctional μ (c.1 * HeckeCharacter.normPow K (a : ℂ)) φ‖ := by
  obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
  let Φ : HeckeCharacter K → ℂ :=
    fun c ↦ modulatedMellin μ (stageIncl K 𝔪 R ψ : IdeleClassGroup (𝓞 K) K → ℂ) c
  have hsupp : ∀ c : HeckeCharacter K,
      (∃ x ∈ rayClassCompactSubgroup K 𝔪, c x ≠ 1) → Φ c = 0 := fun c ⟨x, hx, hne⟩ ↦
    modulatedMellin_eq_zero_of_nontrivial_on_subgroup μ
      (fun g k hk ↦ IdelicBruhatSpace.stageIncl_invariant 𝔪 R ψ g hk) ⟨x, hx, hne⟩
  obtain ⟨C, hC, hbd⟩ := exists_strip_rapid_decay_stageIncl μ 𝔪 R ψ a (a + 1) 2
  have hdecay : ∃ C ≥ (0 : ℝ), ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      a < s.re → s.re < a + 1 → (1 + |s.im|) ^ 2 * ‖Φ (rayClassShiftChar 𝔪 χ s)‖ ≤ C :=
    ⟨C, hC, fun χ s h1 h2 ↦ hbd χ s h1.le h2.le⟩
  simpa only [mellinFunctional_apply] using
    summable_norm_shift_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet
      𝔪 a hsupp hdecay Z hZ

/-- Unconditional strong-dual summability of the Mellin functionals over any subset
`Z ⊆ finiteOrderHeckeZeroSet K` (with arbitrary real norm shift `a : ℝ`). -/
theorem hasSum_strongDual_mellinFunctional_finiteOrderHeckeZeroSet
    {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (a : ℝ) (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ finiteOrderHeckeZeroSet K) :
    ∃ T : StrongDual ℂ (IdelicBruhatSpace K),
      HasSum (fun c : Z ↦ mellinFunctional μ (c.1 * HeckeCharacter.normPow K (a : ℂ))) T ∧
      ∀ φ : IdelicBruhatSpace K,
        T φ = ∑' c : Z, mellinFunctional μ (c.1 * HeckeCharacter.normPow K (a : ℂ)) φ :=
  hasSum_strongDual_of_summable_norm_pointwise
    (summable_norm_mellinFunctional_finiteOrderHeckeZeroSet μ a Z hZ)

/-- Every `φ : IdelicBruhatSpace K` vanishes under all but finitely many non-Archimedean local
Weil functionals `nonArchWeilFunctional v (μ_v v)`. -/
theorem finite_support_nonArchWeilFunctional {K : Type*} [Field K] [NumberField K]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (μ_v : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 K), (μ_v v).IsHaarMeasure]
    (φ : IdelicBruhatSpace K) :
    {v : HeightOneSpectrum (𝓞 K) | nonArchWeilFunctional v (μ_v v) φ ≠ 0}.Finite := by
  obtain ⟨𝔪, R, ψ, rfl⟩ := φ.exists_stageIncl_eq
  let N : ℕ := Nat.ceil (Real.exp (R : ℝ))
  refine (𝔪.support.finite_toSet.union
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) N)).subset ?_
  intro v hv
  by_contra hnot
  simp only [Set.mem_union, Finset.mem_coe, not_or] at hnot
  have hexp0 : 𝔪.exponent v = 0 := by
    by_contra hne
    exact hnot.1 ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne)
  have hinv : ∀ u ∈ localUnits v,
      stageIncl K 𝔪 R ψ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) =
        stageIncl K 𝔪 R ψ 1 := by
    intro u hu
    have hu0 : u ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v) := by
      rw [hexp0, HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
      exact (mem_localUnits_iff_valued_eq_one v u).mp hu
    have hmem := ofAdicCompletion_mem_rayClassCompactSubgroup_of_mem_unitFiltration 𝔪 v hu0
    simpa only [one_mul] using IdelicBruhatSpace.stageIncl_invariant 𝔪 R ψ 1 hmem
  have hsupp : ∀ c : IdeleClassGroup (𝓞 K) K, stageIncl K 𝔪 R ψ c ≠ 0 →
      Real.exp (-(R : ℝ)) ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ∧
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ Real.exp (R : ℝ) := by
    intro c hc
    have hmem : logPosReal (ideleClassNorm c) ∈ closedIccCompacts R := by
      by_contra hnot'
      exact hc ((ψ _).zero_on_compl hnot')
    rw [mem_closedIccCompacts_iff, logPosReal_def] at hmem
    have hc_pos := coe_ideleClassNorm_pos c
    exact ⟨by simpa [Real.exp_log hc_pos] using Real.exp_le_exp.mpr hmem.1,
      by simpa [Real.exp_log hc_pos] using Real.exp_le_exp.mpr hmem.2⟩
  have hgt : N < v.asIdeal.absNorm := lt_of_not_ge hnot.2
  have hlarge : max (Real.exp (R : ℝ)) (Real.exp (-(R : ℝ)))⁻¹ < (v.asIdeal.absNorm : ℝ) := by
    rw [Real.exp_neg, inv_inv, max_self]
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hgt)
  have hzero := nonArchWeilPV_eq_zero_of_large_absNorm v (μ_v v) (Real.exp_pos (-(R : ℝ)))
    hsupp hinv hlarge
  exact hv (by simp [nonArchWeilFunctional_apply, hzero])

/-- Unconditional strong-dual summability of the non-Archimedean local Weil functionals
`v ↦ nonArchWeilFunctional v (μ_v v)` in `StrongDual ℂ (IdelicBruhatSpace K)`. -/
theorem hasSum_strongDual_nonArchWeilFunctional {K : Type*} [Field K] [NumberField K]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (μ_v : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 K), (μ_v v).IsHaarMeasure] :
    ∃ T : StrongDual ℂ (IdelicBruhatSpace K),
      HasSum (fun v : HeightOneSpectrum (𝓞 K) ↦ nonArchWeilFunctional v (μ_v v)) T ∧
      ∀ φ : IdelicBruhatSpace K,
        T φ = ∑' v : HeightOneSpectrum (𝓞 K), nonArchWeilFunctional v (μ_v v) φ := by
  refine hasSum_strongDual_of_summable_norm_pointwise fun φ ↦ ?_
  have hfin := finite_support_nonArchWeilFunctional μ_v φ
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun v hv ↦ ?_
  have h0 : nonArchWeilFunctional v (μ_v v) φ = 0 := by
    by_contra hne
    exact hv (hfin.mem_toFinset.mpr hne)
  simp [h0]

/-- **Strong-dual convergence and equality of both sides of the explicit formula** on
`IdelicBruhatSpace K`: whenever the pointwise explicit-formula identity holds for every
`φ : IdelicBruhatSpace K`, the zero-sum functionals and the local-Weil/pole functionals both
converge unconditionally in `StrongDual ℂ (IdelicBruhatSpace K)` and define the exact same
continuous linear functional. -/
theorem strongDual_explicitFormula_convergence_of_pointwise_eq
    {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (μ_v : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 K), (μ_v v).IsHaarMeasure]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completionˣ]
    [∀ w : InfinitePlace K, BorelSpace w.Completionˣ]
    (μ_w : ∀ w : InfinitePlace K, Measure w.Completionˣ)
    [∀ w : InfinitePlace K, (μ_w w).IsHaarMeasure]
    (α₀ : ∀ w : InfinitePlace K, w.Completionˣ → ℝ)
    {δ₀ M₀ : InfinitePlace K → ℝ}
    (hδ₀ : ∀ w, 0 < δ₀ w)
    (hα_meas : ∀ w, Measurable (α₀ w))
    (hα_cs : ∀ w, HasCompactSupport (α₀ w))
    (hα_bdd : ∀ w u, |α₀ w u| ≤ M₀ w)
    (hα_one : ∀ w (u : w.Completionˣ), ‖(u : w.Completion) - 1‖ ≤ δ₀ w → α₀ w u = 1)
    (vol : ℝ) (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ finiteOrderHeckeZeroSet K)
    (hpointwise : ∀ φ : IdelicBruhatSpace K,
      (∑' c : Z, mellinFunctional μ (c.1 * HeckeCharacter.normPow K ((-1 / 2 : ℝ) : ℂ)) φ) =
        -poleFunctional μ vol ((-1 / 2 : ℝ) : ℂ) φ +
          poleFunctional μ vol ((1 / 2 : ℝ) : ℂ) φ -
          (∑ w : InfinitePlace K, archWeilFunctional w (α₀ w) (μ_w w)
            (hδ₀ w) (hα_meas w) (hα_cs w) (hα_bdd w) (hα_one w) φ) -
          ∑' v : HeightOneSpectrum (𝓞 K), nonArchWeilFunctional v (μ_v v) φ) :
    let uZero : Z → StrongDual ℂ (IdelicBruhatSpace K) :=
      fun c ↦ mellinFunctional μ (c.1 * HeckeCharacter.normPow K ((-1 / 2 : ℝ) : ℂ))
    let uFin : HeightOneSpectrum (𝓞 K) → StrongDual ℂ (IdelicBruhatSpace K) :=
      fun v ↦ nonArchWeilFunctional v (μ_v v)
    Summable uZero ∧ Summable uFin ∧
      (∑' c : Z, uZero c : StrongDual ℂ (IdelicBruhatSpace K)) =
        -poleFunctional μ vol ((-1 / 2 : ℝ) : ℂ) +
          poleFunctional μ vol ((1 / 2 : ℝ) : ℂ) -
          (∑ w : InfinitePlace K, archWeilFunctional w (α₀ w) (μ_w w)
            (hδ₀ w) (hα_meas w) (hα_cs w) (hα_bdd w) (hα_one w)) -
          ∑' v : HeightOneSpectrum (𝓞 K), uFin v := by
  intro uZero uFin
  obtain ⟨TZero, hTZero, hTZero_eq⟩ :=
    hasSum_strongDual_mellinFunctional_finiteOrderHeckeZeroSet μ (-1 / 2) Z hZ
  obtain ⟨TFin, hTFin, hTFin_eq⟩ := hasSum_strongDual_nonArchWeilFunctional μ_v
  refine ⟨hTZero.summable, hTFin.summable, ?_⟩
  rw [hTZero.tsum_eq, hTFin.tsum_eq]
  ext φ
  simp only [sub_apply, add_apply, neg_apply, sum_apply]
  rw [hTZero_eq φ, hTFin_eq φ]
  exact hpointwise φ

end ExplicitFormulaConvergence

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness over `ℚ` -/

section Witness

/-- Nonzero radial bump test function on `IdelicBruhatSpace ℚ` supported in `[-2, 2]` at
trivial modulus `Modulus.one ℚ`, taking value `1` at the identity. -/
def witnessBruhatRat : IdelicBruhatSpace ℚ :=
  let ψ : RayClassStage ℚ (Modulus.one ℚ) 2 := fun _ ↦
    ContDiffMapSupportedIn.of_support_subset
      (Complex.ofRealCLM.contDiff.comp (radiusBump 1).contDiff) fun u hu ↦ by
        by_contra hnot
        exact hu (by simp [radiusBump_zero_of_notMem hnot])
  stageIncl ℚ (Modulus.one ℚ) 2 ψ

@[simp] theorem witnessBruhatRat_one : witnessBruhatRat 1 = 1 := by
  change ((radiusBump 1 : ℝ → ℝ)
    (logPosReal (ideleClassNorm (1 : IdeleClassGroup (𝓞 ℚ) ℚ))) : ℂ) = 1
  rw [map_one, logPosReal_one, radiusBump_eq_one ⟨by norm_num, by norm_num⟩, Complex.ofReal_one]

/-- Non-degenerate intended-domain witness over `ℚ`: verifies that `IdelicBruhatSpace ℚ` is
nontrivial, complete, barrelled, and semi-Montel over `ℂ`, admits continuous `StrongDual ℂ`
evaluations for Mellin, `2`-adic Weil (`ratPrimeTwo`), and real-place Archimedean Weil
(`Rat.infinitePlace` with `bruhatArchCutoff`) functionals, and yields unconditional strong-dual
convergence of the Mellin series over Riemann zeta critical-strip zeros. -/
theorem witness_bruhatTestSpace_rat :
    let _ : MeasurableSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := borel (IdeleClassGroup (𝓞 ℚ) ℚ)
    let _ : BorelSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
    let μ : Measure (IdeleClassGroup (𝓞 ℚ) ℚ) := Measure.haar
    let _ : MeasurableSpace (ratPrimeTwo.adicCompletion ℚ)ˣ :=
      borel (ratPrimeTwo.adicCompletion ℚ)ˣ
    let _ : BorelSpace (ratPrimeTwo.adicCompletion ℚ)ˣ := ⟨rfl⟩
    let μ₂ : Measure (ratPrimeTwo.adicCompletion ℚ)ˣ := Measure.haar
    let _ : MeasurableSpace Rat.infinitePlace.Completionˣ :=
      borel Rat.infinitePlace.Completionˣ
    let _ : BorelSpace Rat.infinitePlace.Completionˣ := ⟨rfl⟩
    let μ_inf : Measure Rat.infinitePlace.Completionˣ := Measure.haar
    witnessBruhatRat ≠ 0 ∧
    CompleteSpace (IdelicBruhatSpace ℚ) ∧
    BarrelledSpace ℂ (IdelicBruhatSpace ℚ) ∧
    SemiMontelSpace ℂ (IdelicBruhatSpace ℚ) ∧
    (∃ (L₂ L_inf : StrongDual ℂ (IdelicBruhatSpace ℚ)),
      L₂ = nonArchWeilFunctional ratPrimeTwo μ₂ ∧
      L_inf = archWeilFunctional Rat.infinitePlace (bruhatArchCutoff Rat.infinitePlace) μ_inf
        (by norm_num : (0 : ℝ) < 1 / 4) (bruhatArchCutoff_measurable Rat.infinitePlace)
        (bruhatArchCutoff_hasCompactSupport Rat.infinitePlace)
        (bruhatArchCutoff_abs_le_one Rat.infinitePlace)
        (fun _ h ↦ bruhatArchCutoff_eq_one_of_norm_sub_le Rat.infinitePlace h)) ∧
    ∃ T : StrongDual ℂ (IdelicBruhatSpace ℚ),
      HasSum (fun c : finiteOrderHeckeZeroSet ℚ ↦
        mellinFunctional μ (c.1 * HeckeCharacter.normPow ℚ ((-1 / 2 : ℝ) : ℂ))) T ∧
      ∀ φ : IdelicBruhatSpace ℚ,
        T φ = ∑' c : finiteOrderHeckeZeroSet ℚ,
          mellinFunctional μ (c.1 * HeckeCharacter.normPow ℚ ((-1 / 2 : ℝ) : ℂ)) φ := by
  let _ : MeasurableSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := borel (IdeleClassGroup (𝓞 ℚ) ℚ)
  let _ : BorelSpace (IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
  let μ : Measure (IdeleClassGroup (𝓞 ℚ) ℚ) := Measure.haar
  let _ : MeasurableSpace (ratPrimeTwo.adicCompletion ℚ)ˣ :=
    borel (ratPrimeTwo.adicCompletion ℚ)ˣ
  let _ : BorelSpace (ratPrimeTwo.adicCompletion ℚ)ˣ := ⟨rfl⟩
  let μ₂ : Measure (ratPrimeTwo.adicCompletion ℚ)ˣ := Measure.haar
  let _ : MeasurableSpace Rat.infinitePlace.Completionˣ :=
    borel Rat.infinitePlace.Completionˣ
  let _ : BorelSpace Rat.infinitePlace.Completionˣ := ⟨rfl⟩
  let μ_inf : Measure Rat.infinitePlace.Completionˣ := Measure.haar
  refine ⟨fun h ↦ ?_, inferInstance, inferInstance, inferInstance,
    ⟨nonArchWeilFunctional ratPrimeTwo μ₂,
      archWeilFunctional Rat.infinitePlace (bruhatArchCutoff Rat.infinitePlace) μ_inf
        (by norm_num) (bruhatArchCutoff_measurable Rat.infinitePlace)
        (bruhatArchCutoff_hasCompactSupport Rat.infinitePlace)
        (bruhatArchCutoff_abs_le_one Rat.infinitePlace)
        (fun _ h ↦ bruhatArchCutoff_eq_one_of_norm_sub_le Rat.infinitePlace h),
      rfl, rfl⟩,
    hasSum_strongDual_mellinFunctional_finiteOrderHeckeZeroSet μ (-1 / 2)
      (finiteOrderHeckeZeroSet ℚ) le_rfl⟩
  have h1 := congrArg (fun φ : IdelicBruhatSpace ℚ ↦ φ 1) h
  rw [witnessBruhatRat_one, IdelicBruhatSpace.zero_apply] at h1
  norm_num at h1

end Witness

end NumberTheory.HeckeAnalytic
