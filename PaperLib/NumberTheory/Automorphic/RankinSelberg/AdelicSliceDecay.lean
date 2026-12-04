/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicContragredientHeight
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicNilpotentSlice

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix

/-!
# Single-Coordinate Parabolic Slice Fourier Decay

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicContragredientHeight` and
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicNilpotentSlice`, this module proves
compact-set operator
norm bounds for smoothed cusp forms, Blichfeldt–Siegel adjacent torus ratio estimates, and
arbitrary-order power decay in the maximal adjacent torus ratio $t'_r / t'_{r + 1}$ for each
single-coordinate nonzero Fourier slice along the unipotent radical of the maximal $(r, n - r)$
parabolic subgroup:

1. **Compact norm bounds and single-coordinate Fourier slice decay**:
   `AutomorphicForm.norm_smoothCuspForm_le_on_compact`,
   `AutomorphicForm.twoBlockSliceRatInv`, and
   `AutomorphicForm.rapid_decay_twoBlock_single_coord`.

## Main declarations

- `AutomorphicForm.norm_smoothCuspForm_le_on_compact`,
  `AutomorphicForm.twoBlockSliceRatInv`,
  `AutomorphicForm.rapid_decay_twoBlock_single_coord`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise
open scoped RestrictedProduct nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section ParabolicSliceDecay

/-- Uniform linear operator norm bound for `smoothCuspForm` across any compact subset of
$\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem norm_smoothCuspForm_le_on_compact {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {K_G : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hK_G : IsCompact K_G) :
    ∃ M_K : ℝ, 0 < M_K ∧ ∀ g ∈ K_G, ∀ x : H,
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤ M_K * ‖x‖ := by
  let Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := glFinProj F n '' K_G
  have hΩf_comp : IsCompact Ωf := hK_G.image (continuous_glFinProj F n)
  obtain ⟨C_mod, N, hC_mod_pos, hmod⟩ := smoothCuspForm_moderate_growth hπ hψ hKf hΩf_comp
  have hc_pg : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
        ‖archInfToMixedMat (glInfProj F n g)⁻¹‖) :=
    (continuous_const.add (continuous_norm.comp
      (continuous_archInfToMixedMat.comp (continuous_glInfProj F n)))).add
      (continuous_norm.comp (continuous_archInfToMixedMat.comp
        ((continuous_glInfProj F n).inv)))
  obtain ⟨B_pg, hB_pg⟩ := hK_G.bddAbove_image hc_pg.continuousOn
  let P_max : ℝ := max B_pg 1
  have hP_pos : 0 < P_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_mod * P_max ^ N, mul_pos hC_mod_pos (pow_pos hP_pos N), fun g hg x ↦ ?_⟩
  have hg_eq := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
  have hpg_le : 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
      ‖archInfToMixedMat (glInfProj F n g)⁻¹‖ ≤ P_max :=
    (hB_pg ⟨g, hg, rfl⟩).trans (le_max_left _ _)
  have hpg_nn : 0 ≤ 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
      ‖archInfToMixedMat (glInfProj F n g)⁻¹‖ := by
    linarith [norm_nonneg (archInfToMixedMat (glInfProj F n g)),
      norm_nonneg (archInfToMixedMat (glInfProj F n g)⁻¹)]
  rw [← hg_eq]
  calc ‖smoothCuspForm ω π ψ Kf x
          (glOfInfiniteAdele F n (glInfProj F n g) * glOfFiniteAdele F n (glFinProj F n g))‖
      ≤ C_mod * (1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
          ‖archInfToMixedMat (glInfProj F n g)⁻¹‖) ^ N * ‖x‖ :=
        hmod x (glInfProj F n g) (glFinProj F n g) ⟨g, hg, rfl⟩
    _ ≤ C_mod * P_max ^ N * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpg_nn hpg_le N) hC_mod_pos.le)
          (norm_nonneg x)

private lemma exists_adelicChar_ne_one_asl (F : Type*) [Field F] [NumberField F] :
    ∃ x₀ : AdeleRing (𝓞 F) F, adelicChar F x₀ ≠ 1 := by
  let e_euc := euclidean.toMixed F
  let v : euclidean.mixedSpace F := e_euc.symm (traceToEuclidean F 1)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : traceToEuclidean F (1 : mixedSpace F) = 0 := by
      calc traceToEuclidean F (1 : mixedSpace F) = e_euc v := (e_euc.apply_symm_apply _).symm
        _ = 0 := by rw [hv0, map_zero]
    exact one_ne_zero ((traceToEuclidean F).injective (h1.trans (map_zero _).symm))
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let u : mixedSpace F := e_euc (((2 * ‖v‖ ^ 2)⁻¹ : ℝ) • v)
  let x_inf : InfiniteAdeleRing F := (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u
  refine ⟨(x_inf, 0), ?_⟩
  have hinner : mixedInner F u (traceToEuclidean F 1) = (1 / 2 : ℝ) := by
    have hv_eq : traceToEuclidean F 1 = e_euc v := (e_euc.apply_symm_apply _).symm
    rw [hv_eq, mixedInner_toMixed, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have hval : adelicChar F ((x_inf, 0) : AdeleRing (𝓞 F) F) =
      (Real.fourierChar (1 / 2 : ℝ) : ℂ) := by
    change infAdeleChar F x_inf * finAdeleChar F 0 = _
    rw [finAdeleChar_zero, mul_one, ← mul_one x_inf, infAdeleChar_mul, map_one,
      RingEquiv.apply_symm_apply, hinner]
  rw [hval, Real.fourierChar_apply]
  have hexp : cexp ((((2 * Real.pi * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) = -1 := by
    have harg : ((((2 * Real.pi * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) =
        Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hexp]
  norm_num

private lemma norm_adelicPeriodicFourierCoeff_le_asl {F : Type*} [Field F] [NumberField F]
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {h : AdeleRing (𝓞 F) F → ℂ}
    (hh : IsSmoothAdelicPeriodic I h) {D₀ : Set (AdeleRing (𝓞 F) F)}
    (hcov : ∀ q : AdelicAddQuotient F, ∃ z ∈ D₀, (QuotientAddGroup.mk z : AdelicAddQuotient F) = q)
    {B : ℝ} (hB : ∀ z ∈ D₀, ‖h z‖ ≤ B) (ξ : F) :
    ‖adelicPeriodicFourierCoeff h ξ‖ ≤ B := by
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : SecondCountableTopology (AdelicAddQuotient F) := by
    have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
    exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  have _ : Measure.IsAddHaarMeasure (adelicAddQuotientProbMeasure F) :=
    isAddHaarMeasure_adelicAddQuotientProbMeasure F
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let U : Set (AdeleRing (𝓞 F) F) :=
      Set.univ ×ˢ (x₀.2 +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)))
    have hU_open : IsOpen U := isOpen_univ.prod ((isOpen_finiteIdealSubgroup F I).vadd x₀.2)
    have hx₀_U : x₀ ∈ U := ⟨Set.mem_univ _, 0, (finiteIdealSubgroup F I).zero_mem, add_zero x₀.2⟩
    let g₀ : AdeleRing (𝓞 F) F → ℂ := fun x ↦
      h ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1), x₀.2)
    have hring_c : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) :=
      (InfiniteAdeleRing.homeomorphMixedSpace F).continuous.congr fun z ↦
        InfiniteAdeleRing.homeomorphMixedSpace_apply F z
    have hg₀_cont : Continuous g₀ := (hh.2.2 x₀.2).continuous.comp (hring_c.comp continuous_fst)
    have heq : h =ᶠ[𝓝 x₀] g₀ :=
      Filter.mem_of_superset (hU_open.mem_nhds hx₀_U) fun x ⟨_, y_f, hy_f, hy_eq⟩ ↦ by
        change h (x.1, x.2) = g₀ x
        dsimp only [g₀]
        rw [RingEquiv.symm_apply_apply, ← hy_eq]
        exact hh.2.1 x.1 x₀.2 y_f hy_f
    exact hg₀_cont.continuousAt.congr heq.symm
  let g_q : AdelicAddQuotient F → ℂ :=
    Quotient.lift (fun x ↦ h x * adelicChar F (-(algebraMap F (AdeleRing (𝓞 F) F) ξ * x)))
      (fun a b hab ↦ by
        obtain ⟨q_r, hq_r⟩ := QuotientAddGroup.leftRel_apply.mp hab
        have hb : b = a + algebraMap F (AdeleRing (𝓞 F) F) q_r := by
          calc b = a + (-a + b) := by abel
            _ = a + algebraMap F (AdeleRing (𝓞 F) F) q_r := by rw [← hq_r]
        rw [hb, hh.1 a q_r]
        congr 1
        have hm_c : -(algebraMap F (AdeleRing (𝓞 F) F) ξ *
            (a + algebraMap F (AdeleRing (𝓞 F) F) q_r)) =
            -(algebraMap F (AdeleRing (𝓞 F) F) ξ * a) +
              algebraMap F (AdeleRing (𝓞 F) F) (-(ξ * q_r)) := by
          rw [map_neg, map_mul]
          ring
        rw [hm_c, adelicChar_add, adelicChar_algebraMap, mul_one])
  have hg_q_cont : Continuous g_q := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    exact hh_cont.mul ((continuous_adelicChar F).comp
      (continuous_neg.comp (continuous_const.mul continuous_id)))
  let charQuot : F → AdelicAddQuotient F → ℂ := fun η ↦
    Quotient.lift (fun x ↦ adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) η * x))
      (fun a b hab ↦ by
        obtain ⟨q_r, hq_r⟩ := QuotientAddGroup.leftRel_apply.mp hab
        have hb : b = a + algebraMap F (AdeleRing (𝓞 F) F) q_r := by
          calc b = a + (-a + b) := by abel
            _ = a + algebraMap F (AdeleRing (𝓞 F) F) q_r := by rw [← hq_r]
        rw [hb, mul_add, adelicChar_add, ← map_mul, adelicChar_algebraMap, mul_one])
  have hchar_cont : ∀ η : F, Continuous (charQuot η) := fun η ↦
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
      ((continuous_adelicChar F).comp (continuous_const.mul continuous_id))
  have hchar_int_zero : ∀ η : F,
      (∫ q, charQuot η q ∂adelicAddQuotientProbMeasure F) = if η = 0 then 1 else 0 := by
    intro η
    by_cases hη : η = 0
    · subst hη
      simp only [↓reduceIte]
      have h1 : ∀ q : AdelicAddQuotient F, charQuot 0 q = 1 := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change adelicChar F (algebraMap F _ 0 * x) = 1
        rw [map_zero, zero_mul, adelicChar_zero]
      simp_rw [h1]
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    · simp only [hη, ↓reduceIte]
      obtain ⟨x₀, hx₀⟩ := exists_adelicChar_ne_one_asl F
      let y₀ : AdeleRing (𝓞 F) F := algebraMap F (AdeleRing (𝓞 F) F) η⁻¹ * x₀
      have hy₀_ne : adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) η * y₀) ≠ 1 := by
        have hm : algebraMap F (AdeleRing (𝓞 F) F) η * y₀ = x₀ := by
          dsimp only [y₀]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hη, map_one, one_mul]
        rwa [hm]
      let q₀ : AdelicAddQuotient F := QuotientAddGroup.mk y₀
      have hsh : ∀ q : AdelicAddQuotient F,
          charQuot η (q + q₀) =
            adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) η * y₀) * charQuot η q := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change adelicChar F (algebraMap F _ η * (x + y₀)) =
          _ * adelicChar F (algebraMap F _ η * x)
        rw [mul_add, adelicChar_add, mul_comm]
      have hint_eq : (∫ q, charQuot η (q + q₀) ∂adelicAddQuotientProbMeasure F) =
          ∫ q, charQuot η q ∂adelicAddQuotientProbMeasure F :=
        integral_add_right_eq_self (charQuot η) q₀
      simp_rw [hsh] at hint_eq
      rw [integral_const_mul] at hint_eq
      have hsub0 : (adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) η * y₀) - 1) *
          (∫ q, charQuot η q ∂adelicAddQuotientProbMeasure F) = 0 := by
        linear_combination hint_eq
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hy₀_ne)
  obtain ⟨_, hsum_norm, hhas_sum⟩ := adelicPeriodic_fourier_hasSum hh
  have _ : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.countable_iff.mpr inferInstance
  let fn : F → AdelicAddQuotient F → ℂ := fun ζ q ↦
    adelicPeriodicFourierCoeff h ζ * charQuot (ζ - ξ) q
  have hpt_eq : ∀ q : AdelicAddQuotient F, g_q q = ∑' ζ : F, fn ζ q := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    change h x * adelicChar F (-(algebraMap F _ ξ * x)) = _
    rw [← ((hhas_sum x).mul_right (adelicChar F (-(algebraMap F _ ξ * x)))).tsum_eq]
    refine tsum_congr fun ζ ↦ ?_
    dsimp only [fn]
    change _ = adelicPeriodicFourierCoeff h ζ * adelicChar F (algebraMap F _ (ζ - ξ) * x)
    rw [mul_assoc, ← adelicChar_add]
    congr 2
    rw [map_sub]
    ring
  have hfn_int : ∀ ζ : F, Integrable (fn ζ) (adelicAddQuotientProbMeasure F) :=
    fun ζ ↦ (continuous_const.mul (hchar_cont (ζ - ξ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn_sum : Summable (fun ζ : F ↦ ∫ q, ‖fn ζ q‖ ∂adelicAddQuotientProbMeasure F) := by
    refine hsum_norm.of_nonneg_of_le (fun ζ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun ζ ↦ ?_
    have hn_le : ∀ q : AdelicAddQuotient F, ‖fn ζ q‖ ≤ ‖adelicPeriodicFourierCoeff h ζ‖ := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      dsimp only [fn]
      change ‖adelicPeriodicFourierCoeff h ζ * adelicChar F _‖ ≤ _
      rw [norm_mul, norm_adelicChar, mul_one]
    calc (∫ q, ‖fn ζ q‖ ∂adelicAddQuotientProbMeasure F)
        ≤ ∫ _, ‖adelicPeriodicFourierCoeff h ζ‖ ∂adelicAddQuotientProbMeasure F :=
          integral_mono (hfn_int ζ).norm (integrable_const _) hn_le
      _ = ‖adelicPeriodicFourierCoeff h ζ‖ := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hint_gq : (∫ q, g_q q ∂adelicAddQuotientProbMeasure F) =
      adelicPeriodicFourierCoeff h ξ := by
    simp_rw [hpt_eq]
    rw [integral_tsum (fun ζ ↦ (hfn_int ζ).aestronglyMeasurable) (by
      have hl_eq : (fun ζ : F ↦ ∫⁻ q, ‖fn ζ q‖ₑ ∂adelicAddQuotientProbMeasure F) =
          fun ζ ↦ ENNReal.ofReal (∫ q, ‖fn ζ q‖ ∂adelicAddQuotientProbMeasure F) :=
        funext fun ζ ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hfn_int ζ)).symm
      rw [hl_eq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hfn_sum]
      exact ENNReal.ofReal_ne_top)]
    have hterm : ∀ ζ : F, (∫ q, fn ζ q ∂adelicAddQuotientProbMeasure F) =
        if ζ = ξ then adelicPeriodicFourierCoeff h ξ else 0 := by
      intro ζ
      dsimp only [fn]
      rw [integral_const_mul, hchar_int_zero (ζ - ξ)]
      by_cases hζξ : ζ = ξ
      · subst hζξ
        simp
      · simp [sub_ne_zero.mpr hζξ, hζξ]
    simp_rw [hterm]
    simp only [tsum_ite_eq]
  rw [← hint_gq]
  have hgq_le : ∀ q : AdelicAddQuotient F, ‖g_q q‖ ≤ B := by
    intro q
    obtain ⟨z, hz, rfl⟩ := hcov q
    change ‖h z * adelicChar F _‖ ≤ B
    rw [norm_mul, norm_adelicChar, mul_one]
    exact hB z hz
  calc ‖∫ q, g_q q ∂adelicAddQuotientProbMeasure F‖
      ≤ ∫ q, ‖g_q q‖ ∂adelicAddQuotientProbMeasure F := norm_integral_le_integral_norm _
    _ ≤ ∫ _, B ∂adelicAddQuotientProbMeasure F :=
        integral_mono
          ((continuous_norm.comp hg_q_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const B) hgq_le
    _ = B := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma norm_archInfToMixedMat_realArchDiagGL_le {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {t' : Fin n → ℝ≥0ˣ} {B : ℝ} (hB1 : 1 ≤ B)
    (ht_le : ∀ i : Fin n, ((t' i : ℝ≥0) : ℝ) ≤ B) :
    ‖archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))‖ ≤ B := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  refine (pi_norm_le_iff_of_nonneg hB0).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hB0).mpr fun j ↦ ?_
  rw [archInfToMixedMat_apply]
  by_cases hij : i = j
  · subst hij
    have hent : (glInfProj F n (realArchDiagGL (F := F) t')).val i i =
        (radialIdele F (t' i) : AdeleRing (𝓞 F) F).1 := by
      rw [glInfProj_def]
      change ((realArchDiagGL (F := F) t').val i i).1 = _
      rw [coe_realArchDiagGL, Matrix.diagonal_apply_eq]
    rw [hent, ringEquiv_mixedSpace_radialIdele, Prod.norm_def, max_le_iff]
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    have hexp_le : (((t' i : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹)) ≤ B := by
      calc ((t' i : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹)
          ≤ B ^ ((Module.finrank ℚ F : ℝ)⁻¹) :=
            Real.rpow_le_rpow (NNReal.coe_nonneg _) (ht_le i) (by positivity)
        _ ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (inv_le_one_of_one_le₀ hd_ge1)
        _ = B := Real.rpow_one B
    have hnn : 0 ≤ ((t' i : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ)⁻¹) :=
      Real.rpow_nonneg (NNReal.coe_nonneg _) _
    refine ⟨(pi_norm_le_iff_of_nonneg hB0).mpr fun w ↦ ?_,
      (pi_norm_le_iff_of_nonneg hB0).mpr fun w ↦ ?_⟩
    · simp only [mixedSpaceOfRealSpace_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hexp_le
    · simp only [mixedSpaceOfRealSpace_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnn]
      exact hexp_le
  · have hent0 : (glInfProj F n (realArchDiagGL (F := F) t')).val i j = 0 := by
      rw [glInfProj_def]
      change ((realArchDiagGL (F := F) t').val i j).1 = 0
      rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ hij]
      rfl
    rw [hent0, map_zero, norm_zero]
    exact hB0

/-- Invariance of `smoothCuspForm` along a single two-block unipotent coordinate modulo $F$. -/
theorem twoBlockSliceRatInv {F : Type*} [Field F] [NumberField F] {n r : ℕ} (hr : r ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (p : Fin r × Fin (n - r)) (X_prev : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F)
    (x_H : H) (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (a b : AdeleRing (𝓞 F) F)
    (hab : QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 F) F) a b) :
    smoothCuspForm ω π ψ Kf x_H (twoBlockUnipotentGL hr (Pi.single p a + X_prev) * g₀) =
      smoothCuspForm ω π ψ Kf x_H (twoBlockUnipotentGL hr (Pi.single p b + X_prev) * g₀) := by
  obtain ⟨q_rat, hq_rat⟩ := QuotientAddGroup.leftRel_apply.mp hab
  have hb : b = algebraMap F (AdeleRing (𝓞 F) F) q_rat + a := by
    calc b = (-a + b) + a := by abel
      _ = algebraMap F (AdeleRing (𝓞 F) F) q_rat + a := by rw [← hq_rat]
  have hsplit : Pi.single p b + X_prev =
      Pi.single p (algebraMap F (AdeleRing (𝓞 F) F) q_rat) + (Pi.single p a + X_prev) := by
    rw [hb, Pi.single_add, add_assoc]
  have hrat_u : twoBlockUnipotentGL hr
      (Pi.single p (algebraMap F (AdeleRing (𝓞 F) F) q_rat)) =
      rationalGLHom (𝓞 F) F n (twoBlockUnipotentGL hr (Pi.single p q_rat)) := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [twoBlockUnipotentGL_single_val, rationalGLHom_val_apply, twoBlockUnipotentGL_single_val]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬(i.1 = p.1.1 ∧ i.1 = r + p.2.1) := by omega
      simp only [Matrix.add_apply, Matrix.one_apply_eq, twoBlockSingleMat_apply, hnot, ↓reduceIte,
        add_zero, map_one]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, twoBlockSingleMat_apply]
      by_cases hp_ij : i.1 = p.1.1 ∧ j.1 = r + p.2.1
      · simp only [hp_ij, and_self, ↓reduceIte]
      · simp only [hp_ij, ↓reduceIte, map_zero]
  symm
  rw [hsplit, twoBlockUnipotentGL_add, mul_assoc, hrat_u, smoothCuspForm_rationalGL_mul hπ hψ hKf]

private lemma norm_tsum_ite_le_lattice_sum {F : Type*} [Field F] [NumberField F] {m₀ : ℕ}
    {I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {c : F → ℂ} {C_fac S_sum_L : ℝ} (hC_nn : 0 ≤ C_fac)
    (hsum_c : Summable (fun ξ : F ↦ ‖c ξ‖))
    (hsupp_dual : ∀ ξ : F, ξ ∉ (traceDualIdeal F I₀ : Set F) → c ξ = 0)
    (hsum_L : Summable (fun ℓ : idealLattice F (traceDualIdeal F I₀) ↦
      ‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀)))
    (hS_sum : ∑' ℓ : idealLattice F (traceDualIdeal F I₀),
      ‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀) ≤ S_sum_L)
    (hcoeff_le_L : ∀ (ξ : F) (hξ_mem : ξ ∈ (traceDualIdeal F I₀ : Set F)), ξ ≠ 0 →
      ‖c ξ‖ ≤ C_fac * (‖(⟨mixedEmbedding F ξ,
        (mem_idealLattice F (traceDualIdeal F I₀)).mpr ⟨ξ, hξ_mem, rfl⟩⟩ :
          idealLattice F (traceDualIdeal F I₀)).1‖⁻¹ ^ (2 * m₀))) :
    ‖∑' ξ : F, if ξ = 0 then (0 : ℂ) else c ξ‖ ≤ C_fac * S_sum_L := by
  let L := idealLattice F (traceDualIdeal F I₀)
  have hsum_ite : Summable (fun ξ : F ↦ ‖if ξ = 0 then (0 : ℂ) else c ξ‖) :=
    hsum_c.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ξ ↦ by
      rcases eq_or_ne ξ 0 with hξ0 | hξ0 <;> simp [hξ0]
  let toF : L → F := fun ℓ ↦ ((mem_idealLattice F (traceDualIdeal F I₀)).mp ℓ.2).choose
  have htoF_mem : ∀ ℓ : L, toF ℓ ∈ (traceDualIdeal F I₀ : Set F) :=
    fun ℓ ↦ ((mem_idealLattice F (traceDualIdeal F I₀)).mp ℓ.2).choose_spec.1
  have htoF_emb : ∀ ℓ : L, mixedEmbedding F (toF ℓ) = ℓ.1 :=
    fun ℓ ↦ ((mem_idealLattice F (traceDualIdeal F I₀)).mp ℓ.2).choose_spec.2
  let eqvL : (traceDualIdeal F I₀ : Set F) ≃ L :=
    { toFun := fun a ↦ ⟨mixedEmbedding F a.1,
        (mem_idealLattice F (traceDualIdeal F I₀)).mpr ⟨a.1, a.2, rfl⟩⟩
      invFun := fun ℓ ↦ ⟨toF ℓ, htoF_mem ℓ⟩
      left_inv := fun a ↦ Subtype.ext (mixedEmbedding_injective F (htoF_emb _))
      right_inv := fun ℓ ↦ Subtype.ext (htoF_emb ℓ) }
  have hout_supp : ∀ ξ : F, ξ ∉ (traceDualIdeal F I₀ : Set F) →
      ‖if ξ = 0 then (0 : ℂ) else c ξ‖ = 0 := fun ξ hξ ↦ by
    rcases eq_or_ne ξ 0 with hξ0 | hξ0 <;> simp [hξ0, hsupp_dual ξ hξ]
  have htsum_le : (∑' ξ : F, ‖if ξ = 0 then (0 : ℂ) else c ξ‖) ≤ C_fac * S_sum_L := by
    rw [← tsum_subtype_eq_of_support_subset
      (f := fun ξ : F ↦ ‖if ξ = 0 then (0 : ℂ) else c ξ‖)
      (s := (traceDualIdeal F I₀ : Set F))
      (fun ξ hξ ↦ by
        by_contra hnot
        exact hξ (hout_supp ξ hnot)),
      ← eqvL.symm.tsum_eq]
    have hterm_L : ∀ ℓ : L,
        ‖if (eqvL.symm ℓ).1 = 0 then (0 : ℂ) else c (eqvL.symm ℓ).1‖ ≤
          C_fac * (‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀)) := fun ℓ ↦ by
      by_cases h0 : (eqvL.symm ℓ).1 = 0
      · simp only [h0, ↓reduceIte, norm_zero]
        exact mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)
      · simp only [h0, ↓reduceIte]
        have h1 := hcoeff_le_L (eqvL.symm ℓ).1 (eqvL.symm ℓ).2 h0
        have hemb_eq : mixedEmbedding F (eqvL.symm ℓ).1 = (ℓ : mixedSpace F) := htoF_emb ℓ
        simpa only [hemb_eq] using h1
    calc (∑' ℓ : L, ‖if (eqvL.symm ℓ).1 = 0 then (0 : ℂ) else c (eqvL.symm ℓ).1‖)
        ≤ ∑' ℓ : L, C_fac * (‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀)) :=
          Summable.tsum_le_tsum hterm_L
            (hsum_ite.comp_injective (Subtype.val_injective.comp eqvL.symm.injective))
            (hsum_L.mul_left C_fac)
      _ = C_fac * ∑' ℓ : L, ‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀) := tsum_mul_left
      _ ≤ C_fac * S_sum_L := mul_le_mul_of_nonneg_left hS_sum hC_nn
  exact (norm_tsum_le_tsum_norm hsum_ite).trans htsum_le

/-- Arbitrary-order power decay in $t'_{r - 1} / t'_r$ for a single-coordinate nonzero Fourier slice
along the $(r, n - r)$ maximal parabolic unipotent radical. -/
theorem rapid_decay_twoBlock_single_coord {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ω_U Ω_K : Set (GL (Fin n) (AdeleRing (𝓞 F) F))}
    (hΩ_U_comp : IsCompact Ω_U) (hΩ_K_comp : IsCompact Ω_K)
    (hΩ_U_unip : ∀ u ∈ Ω_U, IsUpperUnipotent u)
    {D₀ : Set (AdeleRing (𝓞 F) F)} (hD₀_comp : IsCompact D₀) (h0_D₀ : (0 : AdeleRing (𝓞 F) F) ∈ D₀)
    (hrep_Q : ∀ q : AdelicAddQuotient F, ∃ z ∈ D₀,
      (QuotientAddGroup.mk z : AdelicAddQuotient F) = q)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1)
    (r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) (p : Fin r × Fin (n - r)) (M : ℕ) :
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    ∃ K_p : ℝ, 0 < K_p ∧
      ∀ (x_H : H) (u : GL (Fin n) (AdeleRing (𝓞 F) F)), u ∈ Ω_U →
      ∀ (k : GL (Fin n) (AdeleRing (𝓞 F) F)), k ∈ Ω_K →
      ∀ (t' : Fin n → ℝ≥0ˣ),
        t' ⟨n - 1, by omega⟩ = 1 →
        (∀ (s : ℕ) (hs : s + 1 < n),
          c' ≤ ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ)) →
        (∀ (s : ℕ) (hs : s + 1 < n),
          ((t' ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t' ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤
            ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)) →
        1 ≤ ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ) →
        ∀ X_prev : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
          (∀ q : Fin r × Fin (n - r), X_prev q ∈ D₀) →
            ‖smoothCuspForm ω π ψ Kf x_H
                (twoBlockUnipotentGL hrn.le X_prev * (u * realArchDiagGL (F := F) t' * k)) -
              ∫ z : AdelicAddQuotient F,
                Quotient.lift
                  (fun z_ad : AdeleRing (𝓞 F) F ↦
                    smoothCuspForm ω π ψ Kf x_H
                      (twoBlockUnipotentGL hrn.le (Pi.single p z_ad + X_prev) *
                        (u * realArchDiagGL (F := F) t' * k)))
                  (twoBlockSliceRatInv hrn.le hπ hψ hKf p X_prev x_H
                    (u * realArchDiagGL (F := F) t' * k)) z
                ∂adelicAddQuotientProbMeasure F‖ ≤
              K_p * ((((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) /
                ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)) ^ (n * M))⁻¹ * ‖x_H‖ := by
  have hr : r ≤ n := hrn.le
  let Idx := Fin r × Fin (n - r)
  let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
  have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
  have _ : SecondCountableTopology (AdelicAddQuotient F) := by
    have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
    exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
    isProbabilityMeasure_adelicAddQuotientProbMeasure F
  choose repQ hrepQ_mem hrepQ_mk using hrep_Q
  let D_sum : Set (Idx → AdeleRing (𝓞 F) F) := Set.univ.pi fun _ ↦ D₀ + D₀
  have hD_sum_comp : IsCompact D_sum := isCompact_univ_pi fun _ ↦ hD₀_comp.add hD₀_comp
  have hunip_ad_cont : Continuous (twoBlockUnipotentGL hr :
      (Idx → AdeleRing (𝓞 F) F) → GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    continuous_twoBlockUnipotentGL hr
  let Ω_X : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := twoBlockUnipotentGL hr '' D_sum
  have hΩ_X_comp : IsCompact Ω_X := hD_sum_comp.image hunip_ad_cont
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let C_fin : Set G_fin :=
    (fun q : G_fin × G_fin ↦ q.1 * q.2) '' ((glFinProj F n '' Ω_U) ×ˢ (glFinProj F n '' Ω_K))
  have hC_fin_comp : IsCompact C_fin :=
    ((hΩ_U_comp.image (continuous_glFinProj F n)).prod
      (hΩ_K_comp.image (continuous_glFinProj F n))).image (continuous_fst.mul continuous_snd)
  let Ωf_all : Set G_fin :=
    (fun q : G_fin × G_fin ↦ q.1 * q.2) '' ((glFinProj F n '' Ω_X) ×ˢ C_fin)
  have hΩf_all_comp : IsCompact Ωf_all :=
    ((hΩ_X_comp.image (continuous_glFinProj F n)).prod hC_fin_comp).image
      (continuous_fst.mul continuous_snd)
  obtain ⟨_, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmodel_m, hpoly⟩ :=
    exists_dense_model_smoothCuspForm hπ
  obtain ⟨C_dom, d, hC_dom_pos, hdom_all⟩ :=
    hpoly hψ_supp (fun A hA ↦ mem_archGLLocus_iff.mpr (hψ_loc A hA)) hKf hΩf_all_comp
  have hc_inf_norm : ∀ {S : Set (GL (Fin n) (AdeleRing (𝓞 F) F))}, IsCompact S →
      ∃ B_S : ℝ, 1 ≤ B_S ∧ ∀ h ∈ S,
        ‖archInfToMixedMat (glInfProj F n h)‖ ≤ B_S ∧
        ‖archInfToMixedMat (glInfProj F n h)⁻¹‖ ≤ B_S := by
    intro S hS
    obtain ⟨B₁, hB₁⟩ := hS.bddAbove_image
      (continuous_norm.comp (continuous_archInfToMixedMat.comp
        (continuous_glInfProj F n))).continuousOn
    obtain ⟨B₂, hB₂⟩ := hS.bddAbove_image
      (continuous_norm.comp (continuous_archInfToMixedMat.comp
        (continuous_glInfProj F n).inv)).continuousOn
    exact ⟨max (max B₁ B₂) 1, le_max_right _ _, fun h hh ↦
      ⟨(hB₁ ⟨h, hh, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hB₂ ⟨h, hh, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  obtain ⟨B_X, hBX_ge1, hBX_bnd⟩ := hc_inf_norm hΩ_X_comp
  obtain ⟨B_U, hBU_ge1, hBU_bnd⟩ := hc_inf_norm hΩ_U_comp
  obtain ⟨B_K, hBK_ge1, hBK_bnd⟩ := hc_inf_norm hΩ_K_comp
  let C_arch : ℝ := 1 + (n : ℝ) ^ 3 * B_X * B_U * B_K +
    (n : ℝ) ^ 3 * B_K * ((c'⁻¹) ^ n) * B_U * B_X
  have hC_arch_pos : 0 < C_arch := by
    dsimp only [C_arch]
    positivity
  obtain ⟨I₀, hI₀_inv⟩ := exists_uniform_fin_ideal_twoBlock hr p hKf hC_fin_comp
  let L := idealLattice F (traceDualIdeal F I₀)
  let d_nat : ℕ := Module.finrank ℚ F
  have hd_nat_pos : 0 < d_nat := Module.finrank_pos
  let d_F : ℝ := (d_nat : ℝ)
  have hd_F_pos : 0 < d_F := Nat.cast_pos.mpr hd_nat_pos
  let m₁ : ℕ := n * (M + d) + Module.finrank ℤ L + 1
  let m₀ : ℕ := d_nat * m₁
  have hm₀_gt_rank : Module.finrank ℤ L < 2 * m₀ := by
    have h2 : Module.finrank ℤ L + 1 ≤ m₁ := by dsimp only [m₁]; omega
    have h3 : m₁ ≤ d_nat * m₁ := Nat.le_mul_of_pos_left m₁ hd_nat_pos
    dsimp only [m₀]; omega
  have hsum_L : Summable (fun ℓ : L ↦ ‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀)) :=
    ZLattice.summable_norm_pow_inv L (2 * m₀) hm₀_gt_rank
  let S_sum_L : ℝ := max (∑' ℓ : L, ‖(ℓ : mixedSpace F)‖⁻¹ ^ (2 * m₀)) 1
  have : 0 < S_sum_L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b_e := stdOrthonormalBasis ℝ (euclidean.mixedSpace F)
  let d_idx := Fin (Module.finrank ℝ (euclidean.mixedSpace F))
  let b_m : d_idx → mixedSpace F := fun α ↦ (euclidean.toMixed F) (b_e α)
  let e_tr : mixedSpace F ≃L[ℝ] euclidean.mixedSpace F :=
    (traceToEuclidean F).trans (euclidean.toMixed F).symm
  let C_tr : ℝ := max ‖e_tr.symm.toContinuousLinearMap‖ 1
  have hC_tr_pos : 0 < C_tr := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B_sc : ℝ := (c'⁻¹) ^ (2 * n)
  have hB_sc_nn : 0 ≤ B_sc := pow_nonneg (inv_nonneg.mpr hc'_pos.le) _
  let ScBox : Set (Fin n × Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 B_sc
  have hSc_comp : IsCompact ScBox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let buildZ : d_idx → (Fin n × Fin n → ℝ) ×
      (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) →
      ArchMixedMat F n :=
    fun α q i j ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((∑ a : Fin n, ∑ d_i : Fin n,
          if a.1 < r ∧ r ≤ d_i.1 then
            realToInfAdele F (q.1 (a, d_i)) *
              ((((glInfProj F n q.2.2)⁻¹).val i a *
                ((glInfProj F n q.2.1)⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩ *
                (glInfProj F n q.2.1).val ⟨r + p.2.1, by omega⟩ d_i *
                (glInfProj F n q.2.2).val d_i j) *
                (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α))
          else 0))
  have hreal_inf_c : Continuous (realToInfAdele F) := by
    rw [← (InfiniteAdeleRing.homeomorphMixedSpace F).comp_continuous_iff]
    have heq : (InfiniteAdeleRing.homeomorphMixedSpace F) ∘ realToInfAdele F =
        fun r_v : ℝ ↦ r_v • (1 : mixedSpace F) := by
      funext r_v
      rw [Function.comp_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
        ringEquiv_mixedSpace_realToInfAdele]
    rw [heq]
    exact continuous_id.smul continuous_const
  have hring_c : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).continuous.congr fun z ↦
      InfiniteAdeleRing.homeomorphMixedSpace_apply F z
  have hbuildZ_cont : ∀ α : d_idx, Continuous (buildZ α) := by
    have hsum_u : ∀ f : Fin n → ((Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F))) →
            InfiniteAdeleRing F,
        (∀ x : Fin n, Continuous (f x)) → Continuous (fun q ↦ ∑ x : Fin n, f x q) := fun f hf ↦ by
      suffices ∀ s : Finset (Fin n), Continuous (fun q ↦ ∑ x ∈ s, f x q) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        have h1 : Continuous (fun q ↦ f a q + ∑ x ∈ t, f x q) := (hf a).add ih
        simpa only [Finset.sum_insert hat] using h1
    intro α
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ hring_c.comp ?_
    refine hsum_u _ fun a ↦ hsum_u _ fun d_i ↦ ?_
    by_cases had : a.1 < r ∧ r ≤ d_i.1
    · simp only [had, and_self, ↓reduceIte]
      have hc_r : Continuous (fun q : (Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ↦
          realToInfAdele F (q.1 (a, d_i))) :=
        hreal_inf_c.comp ((continuous_apply (a, d_i)).comp continuous_fst)
      have hc_e1 : Continuous (fun q : (Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ↦
          ((glInfProj F n q.2.2)⁻¹).val i a) :=
        (continuous_apply a).comp ((continuous_apply i).comp
          ((Units.continuous_coe_inv
            (M := Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))).comp
            ((continuous_glInfProj F n).comp (continuous_snd.comp continuous_snd))))
      have hc_e2 : Continuous (fun q : (Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ↦
          ((glInfProj F n q.2.1)⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩) :=
        (continuous_apply _).comp ((continuous_apply a).comp
          ((Units.continuous_coe_inv
            (M := Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))).comp
            ((continuous_glInfProj F n).comp (continuous_fst.comp continuous_snd))))
      have hc_e3 : Continuous (fun q : (Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ↦
          (glInfProj F n q.2.1).val ⟨r + p.2.1, by omega⟩ d_i) :=
        (continuous_apply d_i).comp ((continuous_apply _).comp
          ((Units.continuous_val
            (M := Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))).comp
            ((continuous_glInfProj F n).comp (continuous_fst.comp continuous_snd))))
      have hc_e4 : Continuous (fun q : (Fin n × Fin n → ℝ) ×
          (GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F)) ↦
          (glInfProj F n q.2.2).val d_i j) :=
        (continuous_apply j).comp ((continuous_apply d_i).comp
          ((Units.continuous_val
            (M := Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))).comp
            ((continuous_glInfProj F n).comp (continuous_snd.comp continuous_snd))))
      exact hc_r.mul (((((hc_e1.mul hc_e2).mul hc_e3).mul hc_e4)).mul continuous_const)
    · simp only [had, ↓reduceIte]
      exact continuous_const
  let K_Z : Set (ArchMixedMat F n) :=
    ⋃ α : d_idx, buildZ α '' (ScBox ×ˢ (Ω_U ×ˢ Ω_K))
  have hK_Z_comp : IsCompact K_Z :=
    isCompact_iUnion fun α ↦ (hSc_comp.prod (hΩ_U_comp.prod hΩ_K_comp)).image (hbuildZ_cont α)
  have hiter_cd := contDiff_iterNilBumpDeriv_joint hψ (2 * m₀)
  obtain ⟨B_bump_raw, hB_bump_raw⟩ := (hK_Z_comp.prod hψ_supp).bddAbove_image
    (continuous_norm.comp hiter_cd.continuous).continuousOn
  let B_bump : ℝ := max B_bump_raw 1
  have hB_bump_pos : 0 < B_bump := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let card_euc : ℕ := Fintype.card d_idx
  have hcard_pos : 0 < card_euc := by
    dsimp only [card_euc, d_idx]
    rw [Fintype.card_fin]
    have hfr : 0 < Module.finrank ℝ (mixedSpace F) :=
      Nat.pos_of_ne_zero fun h0 ↦ one_ne_zero (by
        have _ : Subsingleton (mixedSpace F) := Module.finrank_zero_iff.mp h0
        exact Subsingleton.elim (1 : mixedSpace F) 0)
    rwa [← e_tr.toLinearEquiv.finrank_eq]
  let K_p : ℝ := ((card_euc : ℝ) ^ m₀) * ((C_tr ^ (2 * m₀)) /
    ((2 * Real.pi) ^ (2 * m₀))) * B_bump * C_dom * (C_arch ^ d) * S_sum_L
  have hKp_pos : 0 < K_p := by
    dsimp only [K_p]
    have : 0 < (2 * Real.pi) ^ (2 * m₀) := pow_pos (by positivity) _
    have : 0 < (card_euc : ℝ) := Nat.cast_pos.mpr hcard_pos
    positivity
  refine ⟨K_p, hKp_pos, fun x_H u hu_mem k hk_mem t' ht_last hrat hub hρ1 X_prev hX_prev ↦ ?_⟩
  let ρ : ℝ := ((t' ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t' ⟨r, hrn⟩ : ℝ≥0) : ℝ)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ1
  let g₀ : GL (Fin n) (AdeleRing (𝓞 F) F) := u * realArchDiagGL (F := F) t' * k
  let z_of_mixed : mixedSpace F → InfiniteAdeleRing F :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
  let Y_inf_raw : mixedSpace F → Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
    fun v ↦ ((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p (z_of_mixed v) *
      (glInfProj F n g₀).val
  have hz_smul : ∀ (c_r : ℝ) (v : mixedSpace F),
      z_of_mixed (c_r • v) = realToInfAdele F c_r * z_of_mixed v := by
    intro c_r v
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    rw [RingEquiv.apply_symm_apply, map_mul, ringEquiv_mixedSpace_realToInfAdele,
      RingEquiv.apply_symm_apply]
    exact Prod.ext
      (funext fun w' ↦ by
        change c_r * v.1 w' = (c_r * 1) * v.1 w'
        ring)
      (funext fun w' ↦ by
        change (c_r : ℂ) * v.2 w' = ((c_r : ℂ) * 1) * v.2 w'
        ring)
  let Y_mixed_lin : mixedSpace F →ₗ[ℝ] ArchMixedMat F n :=
    { toFun := fun v i j ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (Y_inf_raw v i j)
      map_add' := fun v₁ v₂ ↦ by
        have hadd_m : twoBlockSingleMat hr p (z_of_mixed (v₁ + v₂)) =
            twoBlockSingleMat hr p (z_of_mixed v₁) + twoBlockSingleMat hr p (z_of_mixed v₂) := by
          refine Matrix.ext fun a b ↦ ?_
          dsimp only [z_of_mixed]
          simp only [Matrix.add_apply, twoBlockSingleMat_apply, map_add]
          by_cases hab : a.1 = p.1.1 ∧ b.1 = r + p.2.1
          · simp only [hab, and_self, ↓reduceIte]
          · simp only [hab, ↓reduceIte, add_zero]
        have hY_add : Y_inf_raw (v₁ + v₂) = Y_inf_raw v₁ + Y_inf_raw v₂ := by
          dsimp only [Y_inf_raw]
          rw [hadd_m]
          noncomm_ring
        funext i j
        simp only [Pi.add_apply, hY_add, Matrix.add_apply, map_add]
      map_smul' := fun c_r v ↦ by
        have hsmul_m : twoBlockSingleMat hr p (z_of_mixed (c_r • v)) =
            realToInfAdele F c_r • twoBlockSingleMat hr p (z_of_mixed v) := by
          refine Matrix.ext fun a b ↦ ?_
          simp only [Matrix.smul_apply, twoBlockSingleMat_apply, smul_eq_mul]
          rw [hz_smul]
          by_cases hab : a.1 = p.1.1 ∧ b.1 = r + p.2.1
          · simp only [hab, and_self, ↓reduceIte]
          · simp only [hab, ↓reduceIte, mul_zero]
        have hY_sm : Y_inf_raw (c_r • v) = realToInfAdele F c_r • Y_inf_raw v := by
          dsimp only [Y_inf_raw]
          rw [hsmul_m, Matrix.mul_smul, Matrix.smul_mul]
        funext i j
        simp only [RingHom.id_apply, Pi.smul_apply, hY_sm, Matrix.smul_apply, smul_eq_mul,
          map_mul, ringEquiv_mixedSpace_realToInfAdele]
        exact Prod.ext
          (funext fun w' ↦ by
            change (c_r * 1) * _ = c_r * _
            ring)
          (funext fun w' ↦ by
            change ((c_r : ℂ) * 1) * _ = (c_r : ℂ) * _
            ring) }
  let Y_mixed : mixedSpace F →L[ℝ] ArchMixedMat F n := Y_mixed_lin.toContinuousLinearMap
  have hY_inf_eq : ∀ v : mixedSpace F, archMixedToInfMat (Y_mixed v) = Y_inf_raw v := fun v ↦
    Matrix.ext fun i j ↦ by
      rw [archMixedToInfMat_apply]
      exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm_apply_apply (Y_inf_raw v i j)
  have hY_mul : ∀ v₁ v₂ : mixedSpace F,
      archMixedToInfMat (Y_mixed v₁) * archMixedToInfMat (Y_mixed v₂) = 0 := by
    intro v₁ v₂
    rw [hY_inf_eq, hY_inf_eq]
    exact conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p
      (z_of_mixed v₁) (z_of_mixed v₂)
  let sc_vec : Fin n × Fin n → ℝ := fun q ↦
    if q.1.1 < r ∧ r ≤ q.2.1 then
      ((((t' q.2 * (t' q.1)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * ρ) ^ (d_F⁻¹)
    else 0
  have hsc_mem : sc_vec ∈ ScBox := by
    intro q _
    dsimp only [sc_vec]
    by_cases hq : q.1.1 < r ∧ r ≤ q.2.1
    · simp only [hq, and_self, ↓reduceIte, Set.mem_Icc]
      have hcross := siegel_torus_ratio_cross_le hr1 hrn hc'_pos hc'_le hrat hq.1 hq.2
      have hnn_p : 0 ≤ (((t' q.2 * (t' q.1)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * ρ :=
        mul_nonneg (NNReal.coe_nonneg _) hρ_pos.le
      have h1_le_B : 1 ≤ B_sc := one_le_pow₀ (one_le_inv₀ hc'_pos |>.mpr hc'_le)
      refine ⟨Real.rpow_nonneg hnn_p _, ?_⟩
      calc ((((t' q.2 * (t' q.1)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) * ρ) ^ (d_F⁻¹)
          ≤ B_sc ^ (d_F⁻¹) := Real.rpow_le_rpow hnn_p hcross (inv_nonneg.mpr hd_F_pos.le)
        _ ≤ B_sc ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le_B
            (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd_nat_pos))
        _ = B_sc := Real.rpow_one B_sc
    · simp [hq, hB_sc_nn]
  let Z_norm : d_idx → ArchMixedMat F n := fun α ↦ buildZ α (sc_vec, (u, k))
  have hZ_mem : ∀ α : d_idx, Z_norm α ∈ K_Z :=
    fun α ↦ Set.mem_iUnion.mpr ⟨α, ⟨(sc_vec, (u, k)), ⟨hsc_mem, ⟨hu_mem, hk_mem⟩⟩, rfl⟩⟩
  have hY_scale : ∀ α : d_idx, Y_mixed (b_m α) = (ρ ^ (-(d_F⁻¹))) • Z_norm α := by
    intro α
    funext i j
    have hlhs : Y_mixed (b_m α) i j =
        InfiniteAdeleRing.ringEquiv_mixedSpace F (Y_inf_raw (b_m α) i j) := rfl
    rw [hlhs, Pi.smul_apply, Pi.smul_apply]
    have hsmul_r : ∀ (s_r : ℝ) (z : InfiniteAdeleRing F),
        s_r • InfiniteAdeleRing.ringEquiv_mixedSpace F z =
          InfiniteAdeleRing.ringEquiv_mixedSpace F (realToInfAdele F s_r * z) := by
      intro s_r z
      rw [map_mul, ringEquiv_mixedSpace_realToInfAdele]
      exact Prod.ext
        (funext fun w' ↦ by
          change s_r * _ = (s_r * 1) * _
          ring)
        (funext fun w' ↦ by
          change (s_r : ℂ) * _ = ((s_r : ℂ) * 1) * _
          ring)
    dsimp only [Z_norm, buildZ]
    rw [hsmul_r]
    congr 1
    have hg0_inf : glInfProj F n g₀ =
        glInfProj F n u * glInfProj F n (realArchDiagGL (F := F) t') * glInfProj F n k := by
      dsimp only [g₀]
      rw [map_mul, map_mul]
    have hg0_inv : (glInfProj F n g₀)⁻¹ =
        (glInfProj F n k)⁻¹ * (glInfProj F n (realArchDiagGL (F := F) (t'⁻¹))) *
          (glInfProj F n u)⁻¹ := by
      have ht_inv : (realArchDiagGL (F := F) t')⁻¹ = realArchDiagGL (F := F) (t'⁻¹) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← realArchDiagGL_mul, mul_inv_cancel, realArchDiagGL_one]
      rw [hg0_inf, _root_.mul_inv_rev, _root_.mul_inv_rev,
        ← map_inv (glInfProj F n) (realArchDiagGL (F := F) t'), ht_inv, ← mul_assoc]
    have hu_inf_unip : IsUpperUnipotent (glInfProj F n u) := by
      obtain ⟨hud, hul⟩ := (isUpperUnipotent_iff u).mp (hΩ_U_unip u hu_mem)
      rw [isUpperUnipotent_iff]
      refine ⟨fun a ↦ ?_, fun a b hba ↦ ?_⟩
      · rw [glInfProj_def]
        change (u.val a a).1 = 1
        rw [hud a]
        rfl
      · rw [glInfProj_def]
        change (u.val a b).1 = 0
        rw [hul a b hba]
        rfl
    have hdiag_val : ∀ (d_v : Fin n → ℝ≥0ˣ),
        (glInfProj F n (realArchDiagGL (F := F) d_v)).val =
          Matrix.diagonal (fun a ↦ realToInfAdele F (((d_v a : ℝ≥0) : ℝ) ^ (d_F⁻¹))) := by
      intro d_v
      refine Matrix.ext fun a b ↦ ?_
      rcases eq_or_ne a b with hab | hab
      · rw [hab, glInfProj_def]
        change ((realArchDiagGL (F := F) d_v).val b b).1 = _
        rw [coe_realArchDiagGL, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
        rw [ringEquiv_mixedSpace_radialIdele, ringEquiv_mixedSpace_realToInfAdele]
        exact Prod.ext (funext fun w' ↦ by simp [mixedSpaceOfRealSpace_apply, d_F, d_nat])
          (funext fun w' ↦ by simp [mixedSpaceOfRealSpace_apply, d_F, d_nat, Complex.real_smul])
      · rw [glInfProj_def]
        change ((realArchDiagGL (F := F) d_v).val a b).1 = _
        rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab]
        rfl
    dsimp only [Y_inf_raw, z_of_mixed]
    rw [hg0_inv, hg0_inf]
    simp only [Units.val_mul]
    rw [hdiag_val t', hdiag_val (t'⁻¹), Finset.mul_sum]
    have hmat_assoc : (((glInfProj F n k)⁻¹).val *
        Matrix.diagonal (fun a ↦ realToInfAdele F (((t'⁻¹ a : ℝ≥0) : ℝ) ^ (d_F⁻¹))) *
        ((glInfProj F n u)⁻¹).val *
        twoBlockSingleMat hr p ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α)) *
        ((glInfProj F n u).val *
          Matrix.diagonal (fun a ↦ realToInfAdele F (((t' a : ℝ≥0) : ℝ) ^ (d_F⁻¹))) *
          (glInfProj F n k).val)) =
        ((glInfProj F n k)⁻¹).val *
          (Matrix.diagonal (fun a ↦ realToInfAdele F (((t'⁻¹ a : ℝ≥0) : ℝ) ^ (d_F⁻¹))) *
            (((glInfProj F n u)⁻¹).val *
              twoBlockSingleMat hr p ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α)) *
              (glInfProj F n u).val) *
            Matrix.diagonal (fun a ↦ realToInfAdele F (((t' a : ℝ≥0) : ℝ) ^ (d_F⁻¹)))) *
          (glInfProj F n k).val := by simp only [Matrix.mul_assoc]
    have hexp_mat : ∀ (A M B : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))
        (d₁ d₂ : Fin n → InfiniteAdeleRing F),
        (A * (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) * B) i j =
          ∑ a : Fin n, ∑ d_i : Fin n, A i a * (d₁ a * M a d_i * d₂ d_i) * B d_i j :=
      fun A M B d₁ d₂ ↦ by
        rw [Matrix.mul_apply]
        have hstep : ∀ d_i : Fin n,
            (A * (Matrix.diagonal d₁ * M * Matrix.diagonal d₂)) i d_i * B d_i j =
              ∑ a : Fin n, A i a * (d₁ a * M a d_i * d₂ d_i) * B d_i j := fun d_i ↦ by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        rw [Finset.sum_congr rfl fun d_i _ ↦ hstep d_i, Finset.sum_comm]
    rw [hmat_assoc, hexp_mat]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d_i _ ↦ ?_
    rw [upperUnipotent_conj_twoBlockSingle_entry hr hu_inf_unip]
    by_cases had : a.1 < r ∧ r ≤ d_i.1
    · simp only [had, and_self, ↓reduceIte]
      have hsc_ad : realToInfAdele F (ρ ^ (-(d_F⁻¹))) * realToInfAdele F (sc_vec (a, d_i)) =
          realToInfAdele F (((t'⁻¹ a : ℝ≥0) : ℝ) ^ (d_F⁻¹)) *
            realToInfAdele F (((t' d_i : ℝ≥0) : ℝ) ^ (d_F⁻¹)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        dsimp only [sc_vec]
        simp only [had, and_self, ↓reduceIte]
        have htd_nn : 0 ≤ ((t' d_i : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
        have hta_pos : 0 < ((t' a : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t' a).ne_zero.bot_lt
        rw [Pi.inv_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv, Units.val_mul,
          NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv,
          Real.mul_rpow (mul_nonneg htd_nn (inv_nonneg.mpr hta_pos.le)) hρ_pos.le,
          Real.mul_rpow htd_nn (inv_nonneg.mpr hta_pos.le)]
        trans ((ρ ^ (-(d_F⁻¹)) * ρ ^ (d_F⁻¹)) *
          ((((t' a : ℝ≥0) : ℝ)⁻¹ ^ (d_F⁻¹)) * (((t' d_i : ℝ≥0) : ℝ) ^ (d_F⁻¹))))
        · ring
        · rw [← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      calc ((glInfProj F n k)⁻¹).val i a *
            (realToInfAdele F (((t'⁻¹ a : ℝ≥0) : ℝ) ^ (d_F⁻¹)) *
              ((((glInfProj F n u)⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩ *
                (glInfProj F n u).val ⟨r + p.2.1, by omega⟩ d_i) *
                ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α))) *
              realToInfAdele F (((t' d_i : ℝ≥0) : ℝ) ^ (d_F⁻¹))) *
            (glInfProj F n k).val d_i j
          = (realToInfAdele F (((t'⁻¹ a : ℝ≥0) : ℝ) ^ (d_F⁻¹)) *
              realToInfAdele F (((t' d_i : ℝ≥0) : ℝ) ^ (d_F⁻¹))) *
              ((((glInfProj F n k)⁻¹).val i a *
                ((glInfProj F n u)⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩ *
                (glInfProj F n u).val ⟨r + p.2.1, by omega⟩ d_i *
                (glInfProj F n k).val d_i j) *
                ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α))) := by ring
        _ = realToInfAdele F (ρ ^ (-(d_F⁻¹))) *
              (realToInfAdele F (sc_vec (a, d_i)) *
                ((((glInfProj F n k)⁻¹).val i a *
                  ((glInfProj F n u)⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩ *
                  (glInfProj F n u).val ⟨r + p.2.1, by omega⟩ d_i *
                  (glInfProj F n k).val d_i j) *
                  ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (b_m α)))) := by
            rw [← hsc_ad, mul_assoc]
    · simp only [had, ↓reduceIte, mul_zero, zero_mul]
  let intTerm : H → ℂ := fun y_H ↦
    ∫ z : AdelicAddQuotient F,
      Quotient.lift
        (fun z_ad : AdeleRing (𝓞 F) F ↦
          smoothCuspForm ω π ψ Kf y_H
            (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))
        (twoBlockSliceRatInv hr hπ hψ hKf p X_prev y_H g₀) z
      ∂adelicAddQuotientProbMeasure F
  have hintTerm_cont : Continuous intTerm := by
    let K_sl : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      (fun z_ad : AdeleRing (𝓞 F) F ↦
        twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀) '' D₀
    have hsh_c : Continuous (fun z_ad : AdeleRing (𝓞 F) F ↦
        twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀) :=
      (hunip_ad_cont.comp
        ((continuous_pi fun q ↦ by
          rcases eq_or_ne q p with hqp | hqp
          · rw [hqp]
            simp only [Pi.single_eq_same]
            exact continuous_id
          · simp only [Pi.single_eq_of_ne hqp]
            exact continuous_const).add
          continuous_const)).mul continuous_const
    have hK_sl_comp : IsCompact K_sl := hD₀_comp.image hsh_c
    obtain ⟨M_sl, hM_sl_pos, hM_sl⟩ := norm_smoothCuspForm_le_on_compact hπ hψ hKf hK_sl_comp
    have hquot_cont : ∀ y_H : H, Continuous
        (fun z : AdelicAddQuotient F ↦
          Quotient.lift
            (fun z_ad : AdeleRing (𝓞 F) F ↦
              smoothCuspForm ω π ψ Kf y_H
                (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))
            (twoBlockSliceRatInv hr hπ hψ hKf p X_prev y_H g₀) z) := fun y_H ↦
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
        ((continuous_smoothCuspForm hπ hψ hKf y_H).comp hsh_c)
    rw [Metric.continuous_iff]
    intro y₁ ε hε
    refine ⟨ε / (M_sl + 1), div_pos hε (by positivity), fun y₂ hy₂ ↦ ?_⟩
    rw [dist_eq_norm] at hy₂ ⊢
    dsimp only [intTerm]
    rw [← integral_sub
      ((hquot_cont y₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hquot_cont y₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hpt_le : ∀ z : AdelicAddQuotient F,
        ‖Quotient.lift (fun z_ad : AdeleRing (𝓞 F) F ↦
            smoothCuspForm ω π ψ Kf y₂
              (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))
            (twoBlockSliceRatInv hr hπ hψ hKf p X_prev y₂ g₀) z -
          Quotient.lift (fun z_ad : AdeleRing (𝓞 F) F ↦
            smoothCuspForm ω π ψ Kf y₁
              (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))
            (twoBlockSliceRatInv hr hπ hψ hKf p X_prev y₁ g₀) z‖ ≤
        M_sl * ‖y₂ - y₁‖ := by
      intro z
      conv_lhs => rw [← hrepQ_mk z]
      change ‖smoothCuspForm ω π ψ Kf y₂ _ - smoothCuspForm ω π ψ Kf y₁ _‖ ≤ _
      rw [← Pi.sub_apply, ← map_sub]
      exact hM_sl _ ⟨repQ z, hrepQ_mem z, rfl⟩ (y₂ - y₁)
    calc ‖∫ z : AdelicAddQuotient F, _ ∂adelicAddQuotientProbMeasure F‖
        ≤ ∫ z : AdelicAddQuotient F, ‖_‖ ∂adelicAddQuotientProbMeasure F :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (M_sl * ‖y₂ - y₁‖) ∂adelicAddQuotientProbMeasure F :=
          integral_mono
            (((hquot_cont y₂).sub (hquot_cont y₁)).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _) hpt_le
      _ = M_sl * ‖y₂ - y₁‖ := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ M_sl * (ε / (M_sl + 1)) := mul_le_mul_of_nonneg_left hy₂.le hM_sl_pos.le
      _ < (M_sl + 1) * (ε / (M_sl + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one M_sl) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hcl_H : IsClosed {y_H : H |
      ‖smoothCuspForm ω π ψ Kf y_H (twoBlockUnipotentGL hr X_prev * g₀) - intTerm y_H‖ ≤
        K_p * ((ρ ^ (n * M))⁻¹) * ‖y_H‖} :=
    isClosed_le
      (continuous_norm.comp (((hmodel_m hψ hKf).1 _).sub hintTerm_cont))
      (continuous_const.mul continuous_norm)
  obtain ⟨W₀_sl, hdense_sl, hsl_deriv⟩ := contDiff_and_deriv_sqZero_slice_model
    hπ hKf Y_mixed hY_mul
  refine hcl_H.closure_subset_iff.mpr ?_ (hdense_sl x_H)
  intro y_H hy_H
  let w : W₀_sl := ⟨y_H, hy_H⟩
  let h_slice : AdeleRing (𝓞 F) F → ℂ := fun z_ad ↦
    smoothCuspForm ω π ψ Kf w.1 (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀)
  have hh_per_F : ∀ (z_ad : AdeleRing (𝓞 F) F) (q_rat : F),
      h_slice (z_ad + algebraMap F (AdeleRing (𝓞 F) F) q_rat) = h_slice z_ad := by
    intro z_ad q_rat
    refine (twoBlockSliceRatInv hr hπ hψ hKf p X_prev w.1 g₀ z_ad _ ?_).symm
    rw [QuotientAddGroup.leftRel_apply]
    exact ⟨q_rat, by abel⟩
  have hg₀_fin_mem : glFinProj F n g₀ ∈ C_fin := by
    have hg₀_fin : glFinProj F n g₀ = glFinProj F n u * glFinProj F n k := by
      dsimp only [g₀]
      rw [map_mul, map_mul, glFinProj_realArchDiagGL, mul_one]
    rw [hg₀_fin]
    exact ⟨(glFinProj F n u, glFinProj F n k), ⟨⟨u, hu_mem, rfl⟩, ⟨k, hk_mem, rfl⟩⟩, rfl⟩
  have h_inf_shift : ∀ (u_v : mixedSpace F) (x_f : FiniteAdeleRing (𝓞 F) F),
      twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr
          (Pi.single p (z_of_mixed u_v, x_f) + X_prev) * g₀ =
        (twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (0, x_f) + X_prev) * g₀) *
          glOfInfiniteAdele F n
            (addOneSqZeroGL (archMixedToInfMat (Y_mixed u_v)) (hY_mul u_v u_v)) := by
    intro u_v x_f
    have hpair_add : ((z_of_mixed u_v, x_f) : AdeleRing (𝓞 F) F) =
        (0, x_f) + (z_of_mixed u_v, 0) :=
      Prod.ext (zero_add _).symm (add_zero _).symm
    have hX_split : (Pi.single p ((z_of_mixed u_v, x_f) : AdeleRing (𝓞 F) F) + X_prev) =
        (Pi.single p ((0, x_f) : AdeleRing (𝓞 F) F) + X_prev) +
          Pi.single p ((z_of_mixed u_v, 0) : AdeleRing (𝓞 F) F) := by
      rw [hpair_add, Pi.single_add]
      abel
    have hY_eq : addOneSqZeroGL
        (((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p (z_of_mixed u_v) *
          (glInfProj F n g₀).val)
        (conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p _ _) =
        addOneSqZeroGL (archMixedToInfMat (Y_mixed u_v)) (hY_mul u_v u_v) := by
      apply Units.ext
      change 1 + Y_inf_raw u_v = 1 + archMixedToInfMat (Y_mixed u_v)
      rw [hY_inf_eq]
    rw [hX_split, twoBlockUnipotentGL_add, mul_assoc, twoBlockSingle_inf_conj_right, hY_eq,
      ← mul_assoc]
  have hh_smooth : IsSmoothAdelicPeriodic I₀ h_slice := by
    refine ⟨hh_per_F, fun x_inf x_f y_f hy_f ↦ ?_, fun x_f ↦ ?_⟩
    · dsimp only [h_slice]
      have hpair : ((x_inf, x_f + y_f) : AdeleRing (𝓞 F) F) = (x_inf, x_f) + (0, y_f) :=
        Prod.ext (add_zero _).symm rfl
      have hX_sp : (Pi.single p ((x_inf, x_f + y_f) : AdeleRing (𝓞 F) F) + X_prev) =
          (Pi.single p ((x_inf, x_f) : AdeleRing (𝓞 F) F) + X_prev) +
            Pi.single p ((0, y_f) : AdeleRing (𝓞 F) F) := by
        rw [hpair, Pi.single_add]
        abel
      rw [hX_sp, twoBlockUnipotentGL_add, mul_assoc, twoBlockSingle_fin_conj_right, ← mul_assoc]
      exact smoothCuspForm_mul_glOfFiniteAdele_of_mem hπ hψ hKf w.1
        (hI₀_inv _ hg₀_fin_mem y_f hy_f) _
    · dsimp only [h_slice]
      simp_rw [show ∀ u_v : mixedSpace F, (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u_v =
        z_of_mixed u_v from fun _ ↦ rfl, h_inf_shift _ x_f]
      exact (hsl_deriv _ w hψ).1
  have hiter_eval : ∀ (α : d_idx) (j_it : ℕ),
      IsSmoothAdelicPeriodic I₀ ((adelicArchDirDeriv (b_m α))^[j_it] h_slice) ∧
      ∀ z_ad : AdeleRing (𝓞 F) F,
        ((adelicArchDirDeriv (b_m α))^[j_it] h_slice) z_ad =
          smoothCuspForm ω π (iterNilBumpDeriv j_it (Y_mixed (b_m α)) ψ) Kf w.1
            (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀) := by
    intro α j_it
    induction j_it with
    | zero => exact ⟨hh_smooth, fun _ ↦ rfl⟩
    | succ j_it ih_j =>
      rw [Function.iterate_succ_apply']
      refine ⟨isSmoothAdelicPeriodic_adelicArchDirDeriv ih_j.1 (b_m α), fun z_ad ↦ ?_⟩
      rw [adelicArchDirDeriv_apply, iterNilBumpDeriv_succ]
      have hfun_eq : (fun u_v : mixedSpace F ↦
          ((adelicArchDirDeriv (b_m α))^[j_it] h_slice)
            ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm u_v, z_ad.2)) =
          fun u_v ↦ smoothCuspForm ω π (iterNilBumpDeriv j_it (Y_mixed (b_m α)) ψ) Kf w.1
            ((twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr
                (Pi.single p (0, z_ad.2) + X_prev) * g₀) *
              glOfInfiniteAdele F n
                (addOneSqZeroGL (archMixedToInfMat (Y_mixed u_v)) (hY_mul u_v u_v))) := by
        funext u_v
        rw [ih_j.2]
        exact congrArg (smoothCuspForm ω π _ Kf w.1) (h_inf_shift u_v z_ad.2)
      rw [hfun_eq, (hsl_deriv _ w
        (isAdmissibleArchBump_iterNilBumpDeriv j_it (Y_mixed (b_m α)) hψ).1).2
        (InfiniteAdeleRing.ringEquiv_mixedSpace F z_ad.1) (b_m α),
        ← h_inf_shift (InfiniteAdeleRing.ringEquiv_mixedSpace F z_ad.1) z_ad.2]
      have hsym_z : z_of_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F z_ad.1) = z_ad.1 :=
        RingEquiv.symm_apply_apply _ z_ad.1
      rw [hsym_z, Prod.mk.eta]
  have harch_growth : ∀ z_ad ∈ D₀,
      1 + ‖archInfToMixedMat (glInfProj F n
          (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))‖ +
        ‖archInfToMixedMat (glInfProj F n
          (twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀))⁻¹‖ ≤
        C_arch * ρ ^ n := by
    intro z_ad hz_ad
    let u_x := twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev)
    have hux_mem : u_x ∈ Ω_X := by
      refine ⟨Pi.single p z_ad + X_prev, fun q _ ↦ ?_, rfl⟩
      rw [Pi.add_apply]
      rcases eq_or_ne q p with hqp | hqp
      · rw [hqp, Pi.single_eq_same]
        exact ⟨z_ad, hz_ad, X_prev p, hX_prev p, rfl⟩
      · rw [Pi.single_eq_of_ne hqp]
        exact ⟨0, h0_D₀, X_prev q, hX_prev q, rfl⟩
    have hρn_ge1 : 1 ≤ ρ ^ n := one_le_pow₀ hρ1
    have ht'_le : ∀ i : Fin n, ((t' i : ℝ≥0) : ℝ) ≤ ρ ^ n :=
      siegel_torus_upper_of_ratio_le (by omega) hρ1 ht_last hub
    have ht'_inv_le : ∀ i : Fin n, ((t'⁻¹ i : ℝ≥0) : ℝ) ≤ max ((c'⁻¹) ^ n) 1 := by
      intro i
      rw [Pi.inv_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv]
      refine le_trans ?_ (le_max_left _ _)
      have hti_pos : (0 : ℝ) < ((t' i : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t' i).ne_zero.bot_lt
      rw [inv_le_iff_one_le_mul₀' hti_pos]
      have hstep : c' ^ n * ((t' ⟨n - 1, by omega⟩ : ℝ≥0) : ℝ) ≤ ((t' i : ℝ≥0) : ℝ) :=
        siegel_torus_lower_of_ratio_ge hc'_pos hc'_le hrat (by
          change i.1 ≤ n - 1
          omega)
      rw [ht_last, Units.val_one, NNReal.coe_one, mul_one] at hstep
      calc (1 : ℝ) = c' ^ n * (c'⁻¹) ^ n := by
            rw [inv_pow, mul_inv_cancel₀ (pow_pos hc'_pos n).ne']
        _ ≤ ((t' i : ℝ≥0) : ℝ) * (c'⁻¹) ^ n :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg (inv_nonneg.mpr hc'_pos.le) n)
    have hn_t' := norm_archInfToMixedMat_realArchDiagGL_le (F := F) hρn_ge1 ht'_le
    have hmax_ge1 : 1 ≤ max ((c'⁻¹) ^ n) 1 := le_max_right _ _
    have hmax_eq : max ((c'⁻¹) ^ n) 1 = (c'⁻¹) ^ n :=
      max_eq_left (one_le_pow₀ (one_le_inv₀ hc'_pos |>.mpr hc'_le))
    have hn_t'i : ‖archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))⁻¹‖ ≤
        (c'⁻¹) ^ n := by
      have ht_inv : (realArchDiagGL (F := F) t')⁻¹ = realArchDiagGL (F := F) (t'⁻¹) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← realArchDiagGL_mul, mul_inv_cancel, realArchDiagGL_one]
      rw [← map_inv, ht_inv, ← hmax_eq]
      exact norm_archInfToMixedMat_realArchDiagGL_le (F := F) hmax_ge1 ht'_inv_le
    have hfwd_n : ‖archInfToMixedMat (glInfProj F n (u_x * g₀))‖ ≤
        (n : ℝ) ^ 3 * B_X * B_U * B_K * ρ ^ n := by
      have hsp_f : glInfProj F n (u_x * g₀) =
          (glInfProj F n u_x *
            (glInfProj F n u * glInfProj F n (realArchDiagGL (F := F) t'))) *
            glInfProj F n k := by
        dsimp only [g₀]
        simp only [map_mul, mul_assoc]
      rw [hsp_f, archInfToMixedMat_mul, archInfToMixedMat_mul, archInfToMixedMat_mul]
      have h1 := norm_mixedMatMul_le
        (mixedMatMul (archInfToMixedMat (glInfProj F n u_x))
          (mixedMatMul (archInfToMixedMat (glInfProj F n u))
            (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t')))))
        (archInfToMixedMat (glInfProj F n k))
      have h2 := norm_mixedMatMul_le
        (archInfToMixedMat (glInfProj F n u_x))
        (mixedMatMul (archInfToMixedMat (glInfProj F n u))
          (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))))
      have h3 := norm_mixedMatMul_le
        (archInfToMixedMat (glInfProj F n u))
        (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t')))
      have hx1 := (hBX_bnd u_x hux_mem).1
      have hu1 := (hBU_bnd u hu_mem).1
      have hk1 := (hBK_bnd k hk_mem).1
      have h3' : ‖mixedMatMul (archInfToMixedMat (glInfProj F n u))
          (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t')))‖ ≤
          (n : ℝ) * B_U * (ρ ^ n) :=
        h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg n)) hn_t'
          (norm_nonneg _) (by positivity))
      have h23 : ‖mixedMatMul (archInfToMixedMat (glInfProj F n u_x))
          (mixedMatMul (archInfToMixedMat (glInfProj F n u))
            (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))))‖ ≤
          (n : ℝ) * B_X * ((n : ℝ) * B_U * (ρ ^ n)) :=
        h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg n)) h3'
          (norm_nonneg _) (by positivity))
      calc ‖mixedMatMul
            (mixedMatMul (archInfToMixedMat (glInfProj F n u_x))
              (mixedMatMul (archInfToMixedMat (glInfProj F n u))
                (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t')))))
            (archInfToMixedMat (glInfProj F n k))‖
          ≤ (n : ℝ) * ((n : ℝ) * B_X * ((n : ℝ) * B_U * (ρ ^ n))) * B_K :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg n)) hk1
              (norm_nonneg _) (by positivity))
        _ = (n : ℝ) ^ 3 * B_X * B_U * B_K * ρ ^ n := by ring
    have hinv_n : ‖archInfToMixedMat (glInfProj F n (u_x * g₀))⁻¹‖ ≤
        (n : ℝ) ^ 3 * B_K * ((c'⁻¹) ^ n) * B_U * B_X * ρ ^ n := by
      have hinv_sp : (glInfProj F n (u_x * g₀))⁻¹ =
          (glInfProj F n k)⁻¹ * ((glInfProj F n (realArchDiagGL (F := F) t'))⁻¹ *
            ((glInfProj F n u)⁻¹ * (glInfProj F n u_x)⁻¹)) := by
        dsimp only [g₀]
        rw [map_mul, map_mul, map_mul, _root_.mul_inv_rev, _root_.mul_inv_rev,
          _root_.mul_inv_rev]
        simp only [mul_assoc]
      rw [hinv_sp, archInfToMixedMat_mul, archInfToMixedMat_mul, archInfToMixedMat_mul]
      have h1 := norm_mixedMatMul_le
        (archInfToMixedMat (glInfProj F n k)⁻¹)
        (mixedMatMul (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))⁻¹)
          (mixedMatMul (archInfToMixedMat (glInfProj F n u)⁻¹)
            (archInfToMixedMat (glInfProj F n u_x)⁻¹)))
      have h2 := norm_mixedMatMul_le
        (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))⁻¹)
        (mixedMatMul (archInfToMixedMat (glInfProj F n u)⁻¹)
          (archInfToMixedMat (glInfProj F n u_x)⁻¹))
      have h3 := norm_mixedMatMul_le
        (archInfToMixedMat (glInfProj F n u)⁻¹)
        (archInfToMixedMat (glInfProj F n u_x)⁻¹)
      have hx2 := (hBX_bnd u_x hux_mem).2
      have hu2 := (hBU_bnd u hu_mem).2
      have hk2 := (hBK_bnd k hk_mem).2
      have h3' : ‖mixedMatMul (archInfToMixedMat (glInfProj F n u)⁻¹)
          (archInfToMixedMat (glInfProj F n u_x)⁻¹)‖ ≤ (n : ℝ) * B_U * B_X :=
        h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg n)) hx2
          (norm_nonneg _) (by positivity))
      have hmid : ‖mixedMatMul
          (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))⁻¹)
          (mixedMatMul (archInfToMixedMat (glInfProj F n u)⁻¹)
            (archInfToMixedMat (glInfProj F n u_x)⁻¹))‖ ≤
          (n : ℝ) * ((c'⁻¹) ^ n) * ((n : ℝ) * B_U * B_X) :=
        h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn_t'i (Nat.cast_nonneg n)) h3'
          (norm_nonneg _) (by positivity))
      calc ‖mixedMatMul (archInfToMixedMat (glInfProj F n k)⁻¹)
            (mixedMatMul (archInfToMixedMat (glInfProj F n (realArchDiagGL (F := F) t'))⁻¹)
              (mixedMatMul (archInfToMixedMat (glInfProj F n u)⁻¹)
                (archInfToMixedMat (glInfProj F n u_x)⁻¹)))‖
          ≤ (n : ℝ) * B_K * ((n : ℝ) * ((c'⁻¹) ^ n) * ((n : ℝ) * B_U * B_X)) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg n)) hmid
              (norm_nonneg _) (by positivity))
        _ = (n : ℝ) ^ 3 * B_K * ((c'⁻¹) ^ n) * B_U * B_X * 1 := by ring
        _ ≤ (n : ℝ) ^ 3 * B_K * ((c'⁻¹) ^ n) * B_U * B_X * ρ ^ n :=
            mul_le_mul_of_nonneg_left hρn_ge1 (by positivity)
    calc 1 + ‖archInfToMixedMat (glInfProj F n (u_x * g₀))‖ +
            ‖archInfToMixedMat (glInfProj F n (u_x * g₀))⁻¹‖
        ≤ ρ ^ n + (n : ℝ) ^ 3 * B_X * B_U * B_K * ρ ^ n +
            (n : ℝ) ^ 3 * B_K * ((c'⁻¹) ^ n) * B_U * B_X * ρ ^ n := by linarith
      _ = C_arch * ρ ^ n := by
          dsimp only [C_arch]
          ring
  have hcoeff_deriv_iter : ∀ (α : d_idx) (ξ : F) (j_it : ℕ),
      ((2 * Real.pi) ^ j_it) *
          |inner ℝ (b_e α) (e_tr (mixedEmbedding F ξ))| ^ j_it *
          ‖adelicPeriodicFourierCoeff h_slice ξ‖ =
        ‖adelicPeriodicFourierCoeff ((adelicArchDirDeriv (b_m α))^[j_it] h_slice) ξ‖ := by
    intro α ξ j_it
    have hinner_eq : mixedInner F (b_m α) (traceToEuclidean F (mixedEmbedding F ξ)) =
        inner ℝ (b_e α) (e_tr (mixedEmbedding F ξ)) := by
      dsimp only [b_m, e_tr]
      have hsym : traceToEuclidean F (mixedEmbedding F ξ) =
          euclidean.toMixed F ((euclidean.toMixed F).symm
            (traceToEuclidean F (mixedEmbedding F ξ))) :=
        ((euclidean.toMixed F).apply_symm_apply _).symm
      rw [hsym, mixedInner_toMixed]
      rfl
    induction j_it with
    | zero => simp
    | succ j_it ih_j =>
      rw [Function.iterate_succ_apply',
        adelicPeriodicFourierCoeff_deriv (hiter_eval α j_it).1 (b_m α) ξ,
        norm_mul, ← ih_j, hinner_eq]
      have hnorm_fac : ‖(2 * ↑Real.pi * Complex.I *
          ((inner ℝ (b_e α) (e_tr (mixedEmbedding F ξ)) : ℝ) : ℂ))‖ =
          (2 * Real.pi) * |inner ℝ (b_e α) (e_tr (mixedEmbedding F ξ))| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hnorm_fac, pow_succ, pow_succ]
      ring
  have hiter_sup : ∀ (α : d_idx) (ξ : F),
      ‖adelicPeriodicFourierCoeff ((adelicArchDirDeriv (b_m α))^[2 * m₀] h_slice) ξ‖ ≤
        B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖ := by
    intro α ξ
    refine norm_adelicPeriodicFourierCoeff_le_asl (hiter_eval α (2 * m₀)).1
      (fun q ↦ ⟨repQ q, hrepQ_mem q, hrepQ_mk q⟩)
      (fun z_ad hz_ad ↦ ?_) ξ
    rw [(hiter_eval α (2 * m₀)).2 z_ad, hY_scale α,
      iterNilBumpDeriv_smul_left hψ hπ hKf (2 * m₀) (ρ ^ (-(d_F⁻¹))) (Z_norm α) w.1 _,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ_pos.le _)]
    let g_pt := twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) * g₀
    obtain ⟨hadm_Z, hsub_Z⟩ := isAdmissibleArchBump_iterNilBumpDeriv (2 * m₀) (Z_norm α) hψ
    have hsup_Z : ∀ A' ∈ tsupport ψ,
        ‖iterNilBumpDeriv (2 * m₀) (Z_norm α) ψ A'‖ ≤ B_bump := fun A' hA' ↦
      (hB_bump_raw ⟨(Z_norm α, A'), ⟨hZ_mem α, hA'⟩, rfl⟩).trans (le_max_left _ _)
    have hux_mem : twoBlockUnipotentGL hr (Pi.single p z_ad + X_prev) ∈ Ω_X := by
      refine ⟨Pi.single p z_ad + X_prev, fun q _ ↦ ?_, rfl⟩
      rw [Pi.add_apply]
      rcases eq_or_ne q p with hqp | hqp
      · rw [hqp, Pi.single_eq_same]
        exact ⟨z_ad, hz_ad, X_prev p, hX_prev p, rfl⟩
      · rw [Pi.single_eq_of_ne hqp]
        exact ⟨0, h0_D₀, X_prev q, hX_prev q, rfl⟩
    have hfin_mem : glFinProj F n g_pt ∈ Ωf_all := by
      dsimp only [g_pt]
      rw [map_mul]
      exact ⟨(glFinProj F n _, glFinProj F n g₀),
        ⟨⟨_, hux_mem, rfl⟩, hg₀_fin_mem⟩, rfl⟩
    have hg_proj := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g_pt
    have hdom_pt : ‖smoothCuspForm ω π (iterNilBumpDeriv (2 * m₀) (Z_norm α) ψ) Kf w.1 g_pt‖ ≤
        B_bump * C_dom * (C_arch * ρ ^ n) ^ d * ‖w.1‖ := by
      have hd0 : ‖smoothCuspForm ω π (iterNilBumpDeriv (2 * m₀) (Z_norm α) ψ) Kf w.1 g_pt‖ ≤
          B_bump * C_dom *
            (1 + ‖archInfToMixedMat (glInfProj F n g_pt)‖ +
              ‖archInfToMixedMat (glInfProj F n g_pt)⁻¹‖) ^ d * ‖w.1‖ := by
        conv_lhs => rw [← hg_proj]
        exact hdom_all _ hadm_Z hsub_Z B_bump hB_bump_pos.le hsup_Z w.1
          (glInfProj F n g_pt) (glFinProj F n g_pt) hfin_mem
      refine hd0.trans ?_
      have hnn_1 : 0 ≤ 1 + ‖archInfToMixedMat (glInfProj F n g_pt)‖ +
          ‖archInfToMixedMat (glInfProj F n g_pt)⁻¹‖ := by
        linarith [norm_nonneg (archInfToMixedMat (glInfProj F n g_pt)),
          norm_nonneg (archInfToMixedMat (glInfProj F n g_pt)⁻¹)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hnn_1 (harch_growth z_ad hz_ad) d) (by positivity))
        (norm_nonneg w.1)
    have hρ_exp : (ρ ^ (-(d_F⁻¹))) ^ (2 * m₀) * ((C_arch * ρ ^ n) ^ d) ≤
        (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ_pos.le]
      have hexp_eq : -(d_F⁻¹) * ((2 * m₀ : ℕ) : ℝ) = -((2 * m₁ : ℕ) : ℝ) := by
        dsimp only [m₀, d_F]; push_cast; field_simp [hd_F_pos.ne']
      rw [hexp_eq, Real.rpow_neg hρ_pos.le, Real.rpow_natCast, mul_left_comm _ (C_arch ^ d)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_arch_pos.le d)
      rw [inv_mul_le_iff₀ (pow_pos hρ_pos _), le_mul_inv_iff₀ (pow_pos hρ_pos _), ← pow_add]
      have hmul_md : n * (M + d) = n * M + n * d := Nat.mul_add n M d
      exact pow_le_pow_right₀ hρ1 (by omega)
    calc (ρ ^ (-(d_F⁻¹))) ^ (2 * m₀) *
          ‖smoothCuspForm ω π (iterNilBumpDeriv (2 * m₀) (Z_norm α) ψ) Kf w.1 g_pt‖
        ≤ (ρ ^ (-(d_F⁻¹))) ^ (2 * m₀) *
            (B_bump * C_dom * (C_arch * ρ ^ n) ^ d * ‖w.1‖) :=
          mul_le_mul_of_nonneg_left hdom_pt (pow_nonneg (Real.rpow_nonneg hρ_pos.le _) _)
      _ = B_bump * C_dom * ((ρ ^ (-(d_F⁻¹))) ^ (2 * m₀) * (C_arch * ρ ^ n) ^ d) * ‖w.1‖ := by
          ring
      _ ≤ B_bump * C_dom * ((C_arch ^ d) * ((ρ ^ (n * M))⁻¹)) * ‖w.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ_exp (by positivity)) (norm_nonneg w.1)
      _ = B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖ := by ring
  obtain ⟨hsupp_dual, hsum_c, hhas_sum0⟩ := adelicPeriodic_fourier_hasSum hh_smooth
  have hd_nonempty : (Finset.univ : Finset d_idx).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp hcard_pos
  let C_fac : ℝ := ((card_euc : ℝ) ^ m₀) * ((C_tr ^ (2 * m₀)) / ((2 * Real.pi) ^ (2 * m₀))) *
    B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖
  have hcoeff_le_L : ∀ (ξ : F) (hξ_mem : ξ ∈ (traceDualIdeal F I₀ : Set F)), ξ ≠ 0 →
      ‖adelicPeriodicFourierCoeff h_slice ξ‖ ≤
        C_fac * (‖(⟨mixedEmbedding F ξ,
          (mem_idealLattice F (traceDualIdeal F I₀)).mpr ⟨ξ, hξ_mem, rfl⟩⟩ : L).1‖⁻¹ ^
          (2 * m₀)) := by
    intro ξ hξ_mem hξ_ne
    let ℓ_v : mixedSpace F := mixedEmbedding F ξ
    have hℓ_ne : ℓ_v ≠ 0 :=
      fun h0 ↦ hξ_ne (mixedEmbedding_injective F (h0.trans (map_zero _).symm))
    have hℓ_pos : 0 < ‖ℓ_v‖ := norm_pos_iff.mpr hℓ_ne
    let v_e : euclidean.mixedSpace F := e_tr ℓ_v
    have hℓ_le_ve : ‖ℓ_v‖ ≤ C_tr * ‖v_e‖ := by
      calc ‖ℓ_v‖ = ‖e_tr.symm v_e‖ := by rw [e_tr.symm_apply_apply]
        _ ≤ ‖e_tr.symm.toContinuousLinearMap‖ * ‖v_e‖ :=
            e_tr.symm.toContinuousLinearMap.le_opNorm v_e
        _ ≤ C_tr * ‖v_e‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v_e)
    obtain ⟨α₀, _, hα₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun α : d_idx ↦ ‖inner ℝ (b_e α) v_e‖ ^ 2) hd_nonempty
    have hve_sq_le : ‖v_e‖ ^ 2 ≤ (card_euc : ℝ) * (|inner ℝ (b_e α₀) v_e| ^ 2) := by
      rw [← b_e.sum_sq_norm_inner_right v_e]
      calc (∑ α : d_idx, ‖inner ℝ (b_e α) v_e‖ ^ 2)
          ≤ ∑ _ : d_idx, ‖inner ℝ (b_e α₀) v_e‖ ^ 2 :=
            Finset.sum_le_sum fun α hα ↦ hα₀_max α hα
        _ = (card_euc : ℝ) * (|inner ℝ (b_e α₀) v_e| ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs]
    have hve_pow : ‖v_e‖ ^ (2 * m₀) ≤
        ((card_euc : ℝ) ^ m₀) * (|inner ℝ (b_e α₀) v_e| ^ (2 * m₀)) := by
      have hp := pow_le_pow_left₀ (sq_nonneg ‖v_e‖) hve_sq_le m₀
      rwa [← pow_mul, mul_pow, ← pow_mul] at hp
    have hℓ_pow : ‖ℓ_v‖ ^ (2 * m₀) ≤
        (C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
          (|inner ℝ (b_e α₀) v_e| ^ (2 * m₀)) := by
      calc ‖ℓ_v‖ ^ (2 * m₀)
          ≤ (C_tr * ‖v_e‖) ^ (2 * m₀) := pow_le_pow_left₀ hℓ_pos.le hℓ_le_ve _
        _ = (C_tr ^ (2 * m₀)) * (‖v_e‖ ^ (2 * m₀)) := mul_pow _ _ _
        _ ≤ (C_tr ^ (2 * m₀)) *
              (((card_euc : ℝ) ^ m₀) * (|inner ℝ (b_e α₀) v_e| ^ (2 * m₀))) :=
            mul_le_mul_of_nonneg_left hve_pow (pow_nonneg hC_tr_pos.le _)
        _ = _ := by ring
    have h2pi_pos : 0 < (2 * Real.pi) ^ (2 * m₀) := pow_pos (by positivity) _
    have hℓ_pow_pos : 0 < ‖ℓ_v‖ ^ (2 * m₀) := pow_pos hℓ_pos _
    have hprod_le : ((2 * Real.pi) ^ (2 * m₀)) * (‖ℓ_v‖ ^ (2 * m₀)) *
        ‖adelicPeriodicFourierCoeff h_slice ξ‖ ≤
        (C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
          (B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖) := by
      calc ((2 * Real.pi) ^ (2 * m₀)) * (‖ℓ_v‖ ^ (2 * m₀)) *
              ‖adelicPeriodicFourierCoeff h_slice ξ‖
          ≤ ((2 * Real.pi) ^ (2 * m₀)) *
              ((C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
                (|inner ℝ (b_e α₀) v_e| ^ (2 * m₀))) *
              ‖adelicPeriodicFourierCoeff h_slice ξ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hℓ_pow h2pi_pos.le) (norm_nonneg _)
        _ = (C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
              (((2 * Real.pi) ^ (2 * m₀)) * (|inner ℝ (b_e α₀) v_e| ^ (2 * m₀)) *
                ‖adelicPeriodicFourierCoeff h_slice ξ‖) := by ring
        _ = (C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
              ‖adelicPeriodicFourierCoeff
                ((adelicArchDirDeriv (b_m α₀))^[2 * m₀] h_slice) ξ‖ := by
            rw [hcoeff_deriv_iter α₀ ξ (2 * m₀)]
        _ ≤ (C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
              (B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖) :=
            mul_le_mul_of_nonneg_left (hiter_sup α₀ ξ) (by positivity)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hℓ_pow_pos]
    have hrw : C_fac = ((C_tr ^ (2 * m₀)) * ((card_euc : ℝ) ^ m₀) *
        (B_bump * C_dom * (C_arch ^ d) * ((ρ ^ (n * M))⁻¹) * ‖w.1‖)) /
        ((2 * Real.pi) ^ (2 * m₀)) := by dsimp only [C_fac]; ring
    rw [hrw, le_div_iff₀ h2pi_pos]; linarith
  have h0_eval : h_slice 0 =
      smoothCuspForm ω π ψ Kf w.1 (twoBlockUnipotentGL hr X_prev * g₀) := by
    dsimp only [h_slice]; rw [Pi.single_zero, zero_add]
  have hc0_eval : adelicPeriodicFourierCoeff h_slice 0 = intTerm w.1 :=
    adelicPeriodicFourierCoeff_zero hh_per_F
  have hhs0 := hhas_sum0 0
  have hchar0 : ∀ ξ : F, adelicChar F (algebraMap F (AdeleRing (𝓞 F) F) ξ * 0) = 1 :=
    fun ξ ↦ by rw [mul_zero, adelicChar_zero]
  simp_rw [hchar0, mul_one] at hhs0
  have hdiff_tsum : h_slice 0 - adelicPeriodicFourierCoeff h_slice 0 =
      ∑' ξ : F, if ξ = 0 then 0 else adelicPeriodicFourierCoeff h_slice ξ := by
    have hite_hs : HasSum (fun ξ : F ↦
        if ξ = 0 then (0 : ℂ) else adelicPeriodicFourierCoeff h_slice ξ)
        (h_slice 0 - adelicPeriodicFourierCoeff h_slice 0) := by
      have hsingle : HasSum (fun ξ : F ↦
          if ξ = 0 then adelicPeriodicFourierCoeff h_slice 0 else 0)
          (adelicPeriodicFourierCoeff h_slice 0) := hasSum_ite_eq 0 _
      simpa [sub_eq_add_neg] using (hhs0.sub hsingle).congr_fun fun ξ ↦ by
        rcases eq_or_ne ξ 0 with hξ0 | hξ0 <;> simp [hξ0]
    exact hite_hs.tsum_eq.symm
  change ‖smoothCuspForm ω π ψ Kf w.1 (twoBlockUnipotentGL hr X_prev * g₀) - intTerm w.1‖ ≤ _
  rw [← h0_eval, ← hc0_eval, hdiff_tsum]
  have hC_fac_nn : 0 ≤ C_fac :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _)
      (div_nonneg (pow_nonneg hC_tr_pos.le _) (pow_pos (by positivity) _).le))
      hB_bump_pos.le) hC_dom_pos.le) (pow_nonneg hC_arch_pos.le _))
      (inv_nonneg.mpr (pow_nonneg hρ_pos.le _))) (norm_nonneg _)
  calc ‖∑' ξ : F, if ξ = 0 then (0 : ℂ) else adelicPeriodicFourierCoeff h_slice ξ‖
      ≤ C_fac * S_sum_L :=
        norm_tsum_ite_le_lattice_sum hC_fac_nn hsum_c hsupp_dual hsum_L (le_max_left _ _)
          hcoeff_le_L
    _ = K_p * ((ρ ^ (n * M))⁻¹) * ‖w.1‖ := by dsimp only [C_fac, K_p]; ring

end ParabolicSliceDecay

end AutomorphicForm.RankinSelberg
end PaperLib
