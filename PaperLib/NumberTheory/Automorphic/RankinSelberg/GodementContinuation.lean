/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GodementEulerFactor
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular
import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entire Analytic Continuation of Unramified Partial Standard $L$-Functions ($n \ge 2$)

For any number field $F$, rank $n \ge 2$, unitary cuspidal automorphic representation
$(\omega, \pi)$ of $\mathrm{GL}_n(\mathbb{A}_F)$, and finite set $S$ of finite places outside which
$\pi$ has unramified Satake parameters $\alpha_v$, this module assembles the global Euler
factorization of `godementPureTest` matrix zeta integrals into `godementArchWeight * LSeries`,
proves holomorphy and pointwise nonvanishing of `godementArchWeight` for smooth bump tests
supported in `archGLLocus F n`, and glues the resulting local ratios across $\mathbb{C}$ to produce
an entire function `L_fn` agreeing with `LSeries (normCoeff F (partialStandardLIdealCoeff S α))`
on `{s : ℂ | M₀ < s.re}`.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementArchWeight`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementEulerAbscissa`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementZeta_eq_archWeight_mul_LSeries`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_entire_zeta_eq_archWeight_mul_LSeries`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.differentiable_godementArchWeight`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_archBump_godementArchWeight_ne_zero`
- Target theorem (in `AutomorphicForm.RankinSelberg.CuspidalStandardL`):
  `exists_entire_standardLFunction_eqOn_rightHalfPlane`

## Source correspondence

Godement–Jacquet (1972), Theorem 13.8 (`L(s, \pi)` entire for cuspidal automorphic representations
of $\mathrm{GL}_n(\mathbb{A}_F)$ with $n \ge 2$): global adelic Euler factorization on the
convergence half-plane, local archimedean bump selection cancelling zeros of the archimedean zeta
weight, and analytic continuation via the identity principle on right half-planes.

## Source clarifications

Entirety is obtained directly for the unramified partial standard $L$-series outside $S$ by choosing
principal congruence depth `max m 1` at $v \in S$ so ramified local factors collapse to nonzero
congruence-subgroup volumes, while archimedean bump tests around a nonvanishing basepoint eliminate
zeros at each target point $s_0 \in \mathbb{C}$.
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm hiding
  glOfAdicCompletion_val_apply glOfAdicCompletion_val_snd_of_ne
  glOfCompletion_val_apply glOfCompletion_val_fst_of_ne

open Complex Filter Function IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open Set Topology TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open PaperLib.GodementJacquet.MellinContinuation PaperLib.GodementJacquet.StandardL
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix MatrixGroups
open scoped NNReal NumberField NumberField.AdeleRing Pointwise SchwartzMap nonZeroDivisors

namespace PaperLib

open AutomorphicForm.RankinSelberg AutomorphicForm.RankinSelberg.GodementZeta

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealGC {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexGC {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical decidable equality on height-one prime ideals of `𝓞 F`. -/
noncomputable local instance instDecidableEqPrimeGC {F : Type*} [Field F] :
    DecidableEq (HeightOneSpectrum (𝓞 F)) :=
  Classical.typeDecidableEq _

/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGC : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-- Finite dimensionality of `mixedSpace F` over `ℝ`. -/
noncomputable local instance instFiniteDimensionalMixedGC {F : Type*} [Field F] [NumberField F] :
    FiniteDimensional ℝ (mixedSpace F) :=
  (euclidean.toMixed F).toLinearEquiv.finiteDimensional

/-! ### 1. Global Euler Factorization of Adelic Godement–Jacquet Matrix Zeta Integrals -/

section GlobalEulerAssembly

private lemma prod_idealTerm_idealSupp_eq_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (I : (Ideal (𝓞 F))⁰) (s : ℂ) :
    (∏ v ∈ idealSupp I,
        idealTerm F (partialStandardLIdealCoeff S α) s (v.primeIdealPow (idealExp I v))) =
      idealTerm F (partialStandardLIdealCoeff S α) s I := by
  have hI := ideal_eq_prod_idealSupp_gef I
  have hcoeff := (isMultiplicative_partialStandardLIdealCoeff S α).map_prod_pow
    (idealSupp I) (idealExp I) I hI
  have hmk : ∀ v : HeightOneSpectrum (𝓞 F),
      (⟨v.asIdeal ^ idealExp I v,
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ v.ne_bot)⟩ : (Ideal (𝓞 F))⁰) =
        v.primeIdealPow (idealExp I v) := fun v ↦
    Subtype.ext (HeightOneSpectrum.coe_primeIdealPow v _).symm
  simp_rw [hmk] at hcoeff
  have hnorm_eq : Ideal.absNorm (I : Ideal (𝓞 F)) =
      ∏ v ∈ idealSupp I,
        Ideal.absNorm (v.primeIdealPow (idealExp I v) : Ideal (𝓞 F)) := by
    rw [hI, map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [HeightOneSpectrum.coe_primeIdealPow]
  have hcpow_prod : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
      ((∏ v ∈ U, Ideal.absNorm (v.primeIdealPow (idealExp I v) : Ideal (𝓞 F)) : ℕ) : ℂ) ^ s =
        ∏ v ∈ U,
          (Ideal.absNorm (v.primeIdealPow (idealExp I v) : Ideal (𝓞 F)) : ℂ) ^ s := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert v R hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]
  rw [idealTerm_def, hcoeff, hnorm_eq, hcpow_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun v _ ↦
    idealTerm_def F (partialStandardLIdealCoeff S α) s
      (v.primeIdealPow (idealExp I v))

private lemma idealTerm_eq_zero_of_not_disjoint_gef {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {I : (Ideal (𝓞 F))⁰} (hnd : ¬ Disjoint (idealSupp I) S) (s : ℂ) :
    idealTerm F (partialStandardLIdealCoeff S α) s I = 0 := by
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v₀, hv₀I, hv₀S⟩ := hnd
  have he_ne : idealExp I v₀ ≠ 0 := (mem_idealSupp_iff_gef I v₀).mp hv₀I
  rw [← prod_idealTerm_idealSupp_eq_gef S α I s]
  refine Finset.prod_eq_zero hv₀I ?_
  rw [idealTerm_def, partialStandardLIdealCoeff_primeIdealPow_of_mem α hv₀S (idealExp I v₀),
    ite_eq_right he_ne, zero_div]

/-- Canonical archimedean weight factor `godementArchWeight F₀ S m' g_fin g_inf s` produced by
global Euler factorization of the Godement–Jacquet matrix zeta integral. -/
def godementArchWeight {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (F₀ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ)
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ)) (s : ℂ) : ℂ :=
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  ((finGLHaarMeasure F n (congruenceFinGL F n S m' : Set _)).toReal : ℂ) *
    ∫ m_inf : GL (Fin n) (InfiniteAdeleRing F),
      g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
        F₀ (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin) *
        normPower
          (glAdelicModulus F (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin))
          (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2)
      ∂infGLHaar F n

/-- Combined real convergence abscissa above which both the global Godement–Jacquet matrix zeta
integral and the unramified standard Dirichlet series converge absolutely. -/
def godementEulerAbscissa (F : Type*) [Field F] (n : ℕ) : ℝ :=
  max (godementConvAbscissa F n) (1 + ((n ^ 2 + n : ℕ) : ℝ) + (n : ℝ))

/-- **Global Euler Factorization of Adelic Godement–Jacquet Matrix Zeta Integrals**: for any
simultaneous spherical smooth cusp form `F₀ = smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1`
with `1 ≤ m'` and `godementEulerAbscissa F n < s.re`, the global matrix zeta integral at
`s + (n - 1) / 2` equals `godementArchWeight F₀ S m' g_fin g_inf s` times the partial standard
$L$-series `LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s`. -/
theorem godementZeta_eq_archWeight_mul_LSeries
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v))
    {m' : ℕ} (hm' : 1 ≤ m')
    {y₀ : finSmoothSubmodule π}
    (hy_fix : ∀ k ∈ congruenceFinGL F n S m', π (glOfFiniteAdele F n k) y₀.1 = y₀.1)
    (hy_sph : ∀ v ∉ S, y₀.1 ∈ sphericalEigenspace n v π (α v))
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ))
    {s : ℂ} (hs : godementEulerAbscissa F n < s.re)
    (hint : let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
        borel (GL (Fin n) (AdeleRing (𝓞 F) F))
      Integrable (fun g ↦
        godementPureTest S m' g_fin g_inf (matToVec g.val) *
          smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1 g *
          normPower (glAdelicModulus F g) (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2))
        (adelicGLHaar F n)) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    (∫ g, godementPureTest S m' g_fin g_inf (matToVec g.val) *
        smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1 g *
        normPower (glAdelicModulus F g) (s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2)
      ∂adelicGLHaar F n) =
      godementArchWeight (smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1)
        S m' g_fin g_inf s *
      LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s := by
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_inf := locallyCompactSpace_infiniteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : Countable (GoodIdeal F S) := countable_goodIdeal_gef F S
  have _ : Countable (ShellSigma F n S) := inferInstance
  let Kf' := congruenceFinGL F n S m'
  have hKf' : IsOpenCompactSubgroup Kf' := isOpenCompactSubgroup_congruenceFinGL F n S m'
  obtain ⟨hKf'_open, _⟩ := isOpenCompactSubgroup_iff.mp hKf'
  let F₀ := smoothCuspForm ω π ψ Kf' y₀.1
  have hF₀_eq : finSmoothCuspForm ω π ψ y₀ = F₀ :=
    finSmoothCuspForm_eq_smoothCuspForm hπ hψ hKf' y₀ hy_fix
  let z := s + (((n - 1 : ℕ) : ℝ) : ℂ) / 2
  let H_ad : G → ℂ := fun g ↦
    godementPureTest S m' g_fin g_inf (matToVec g.val) * F₀ g *
      normPower (glAdelicModulus F g) z
  have emb_prod : MeasurableEmbedding (adelicGLProdHomeomorph F n) :=
    (adelicGLProdHomeomorph F n).toHomeomorph.measurableEmbedding
  have hhaar_eq : adelicGLHaar F n =
      Measure.map (adelicGLProdHomeomorph F n) ((infGLHaar F n).prod (finGLHaarMeasure F n)) :=
    adelicGLHaar_def F n
  have hint_prod : Integrable (H_ad ∘ adelicGLProdHomeomorph F n)
      ((infGLHaar F n).prod (finGLHaarMeasure F n)) := by
    rw [← emb_prod.integrable_map_iff, ← hhaar_eq]; exact hint
  have hL_sum : Summable (idealTerm F (partialStandardLIdealCoeff S α) s) := by
    have hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H) := hπ.2.2.1
    exact summable_idealTerm_partialStandardLIdealCoeff_of_norm_le S α
      (C := ((n ^ 2 + n : ℕ) : ℝ)) (by positivity)
      (fun v hv j ↦ by
        rw [Real.rpow_natCast]
        exact norm_satake_le_absNorm_pow_of_unitary hunit (hα v hv) j)
      ((le_max_right _ _).trans_lt hs)
  have hL_good : (∑' I : GoodIdeal F S,
      idealTerm F (partialStandardLIdealCoeff S α) s I.1) =
      LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s := by
    change (∑' I : ↑{I : (Ideal (𝓞 F))⁰ | Disjoint (idealSupp I) S},
      idealTerm F (partialStandardLIdealCoeff S α) s I.1) = _
    rw [LSeries_normCoeff F hL_sum,
      tsum_subtype {I : (Ideal (𝓞 F))⁰ | Disjoint (idealSupp I) S}
        (idealTerm F (partialStandardLIdealCoeff S α) s)]
    refine tsum_congr fun I ↦ ?_
    by_cases hd : Disjoint (idealSupp I) S
    · exact Set.indicator_of_mem hd _
    · rw [Set.indicator_of_notMem hd, idealTerm_eq_zero_of_not_disjoint_gef S α hd s]
  obtain ⟨hΩ_union, hΩ_disj⟩ := godementFinSemigroup_eq_iUnion_cosets_gef (n := n) hm' S
  have hcos_meas : ∀ idx : ShellSigma F n S, MeasurableSet (shellCosetSet S m' idx) :=
    fun idx ↦ ((Homeomorph.mulLeft _).isOpenMap _ hKf'_open).measurableSet
  have hcos_vol : ∀ idx : ShellSigma F n S,
      finGLHaarMeasure F n (shellCosetSet S m' idx) = finGLHaarMeasure F n (Kf' : Set G_fin) :=
    fun idx ↦ by
      let r := shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2
      have hpre : (fun x : G_fin ↦ r⁻¹ * x) ⁻¹' (Kf' : Set G_fin) = shellCosetSet S m' idx := by
        ext k; simp only [Set.mem_preimage]
        refine ⟨fun hk ↦ ⟨r⁻¹ * k, hk, mul_inv_cancel_left r k⟩,
          fun ⟨u, hu, hru⟩ ↦ ?_⟩
        rw [← hru]; dsimp only [r, Kf']; rw [inv_mul_cancel_left]; exact hu
      have hm_mul : Measurable (fun x : G_fin ↦ r⁻¹ * x) :=
        (continuous_const.mul continuous_id).measurable
      rw [← hpre, ← Measure.map_apply hm_mul hKf'_open.measurableSet,
        map_mul_left_eq_self (finGLHaarMeasure F n) r⁻¹]
  let w_arch : G_inf → ℂ := fun m_inf ↦
    g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
      F₀ (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin) *
      normPower (glAdelicModulus F (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin)) z
  have hinner_ae : ∀ᵐ m_inf ∂infGLHaar F n,
      (∫ h_fin, (H_ad ∘ adelicGLProdHomeomorph F n) (m_inf, h_fin) ∂finGLHaarMeasure F n) =
        (((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) * w_arch m_inf) *
          LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s := by
    filter_upwards [hint_prod.prod_right_ae] with m_inf hm_int
    let lMul := Homeomorph.mulLeft g_fin
    have hlMul_mp : MeasurePreserving lMul (finGLHaarMeasure F n) (finGLHaarMeasure F n) :=
      ⟨lMul.continuous.measurable, map_mul_left_eq_self (finGLHaarMeasure F n) g_fin⟩
    let F_k : G_fin → ℂ := fun k_fin ↦
      (H_ad ∘ adelicGLProdHomeomorph F n) (m_inf, g_fin * k_fin)
    have hFk_int : Integrable F_k (finGLHaarMeasure F n) :=
      (hlMul_mp.integrable_comp_emb lMul.measurableEmbedding).mpr hm_int
    have hshift : (∫ h_fin, (H_ad ∘ adelicGLProdHomeomorph F n) (m_inf, h_fin)
        ∂finGLHaarMeasure F n) = ∫ k_fin, F_k k_fin ∂finGLHaarMeasure F n :=
      (hlMul_mp.integral_comp lMul.measurableEmbedding _).symm
    let base := glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin
    have hFk_ind : F_k = (godementFinSemigroup F n S m').indicator (fun k_fin ↦
        g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
          F₀ (base * glOfFiniteAdele F n k_fin) *
          normPower (glAdelicModulus F (base * glOfFiniteAdele F n k_fin)) z) := by
      funext k_fin
      have hg_assoc : glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n (g_fin * k_fin) =
          base * glOfFiniteAdele F n k_fin := by rw [map_mul, mul_assoc]
      change H_ad (glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n (g_fin * k_fin)) = _
      dsimp only [H_ad]
      rw [godementPureTest_apply_prod, inv_mul_cancel_left, hg_assoc]
      by_cases hk : k_fin ∈ godementFinSemigroup F n S m'
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]; simp
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]; simp
    have hΩ_meas : MeasurableSet (godementFinSemigroup F n S m') := by
      rw [hΩ_union]; exact MeasurableSet.iUnion hcos_meas
    rw [hshift, hFk_ind, integral_indicator hΩ_meas]
    have hint_on : IntegrableOn (fun k_fin ↦
        g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
          F₀ (base * glOfFiniteAdele F n k_fin) *
          normPower (glAdelicModulus F (base * glOfFiniteAdele F n k_fin)) z)
        (⋃ idx : ShellSigma F n S, shellCosetSet S m' idx) (finGLHaarMeasure F n) := by
      rw [← hΩ_union, ← integrable_indicator_iff hΩ_meas, ← hFk_ind]; exact hFk_int
    have hhasSum := hasSum_integral_iUnion hcos_meas hΩ_disj hint_on
    rw [hΩ_union, ← hhasSum.tsum_eq]
    have hcos_eval : ∀ idx : ShellSigma F n S,
        (∫ k_fin in shellCosetSet S m' idx,
          g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
            F₀ (base * glOfFiniteAdele F n k_fin) *
            normPower (glAdelicModulus F (base * glOfFiniteAdele F n k_fin)) z
          ∂finGLHaarMeasure F n) =
        ((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) *
          (g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
            normPower (glAdelicModulus F base) z *
            (normPower (glAdelicModulus F (glOfFiniteAdele F n
              (shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2))) z *
              finSmoothCuspForm ω π ψ
                (finSmoothRep π (glOfFiniteAdele F n
                  (shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2)) y₀)
                base)) := fun idx ↦ by
      let r := shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2
      let cst : ℂ := g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
        normPower (glAdelicModulus F base) z *
        (normPower (glAdelicModulus F (glOfFiniteAdele F n r)) z *
          finSmoothCuspForm ω π ψ (finSmoothRep π (glOfFiniteAdele F n r) y₀) base)
      have heq_on : Set.EqOn (fun k_fin ↦
          g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
            F₀ (base * glOfFiniteAdele F n k_fin) *
            normPower (glAdelicModulus F (base * glOfFiniteAdele F n k_fin)) z)
          (fun _ ↦ cst) (shellCosetSet S m' idx) := by
        rintro _ ⟨u, hu, rfl⟩
        have hu_int : u ∈ integralFinGL F n := (mem_congruenceFinGL_iff.mp hu).1
        have hmod : glAdelicModulus F (base * glOfFiniteAdele F n (r * u)) =
            glAdelicModulus F base * glAdelicModulus F (glOfFiniteAdele F n r) := by
          rw [map_mul, ← mul_assoc, glAdelicModulus_mul,
            glAdelicModulus_glOfFiniteAdele_of_mem_integralFinGL hu_int, mul_one,
            glAdelicModulus_mul]
        have hF_val : F₀ (base * glOfFiniteAdele F n (r * u)) =
            finSmoothCuspForm ω π ψ (finSmoothRep π (glOfFiniteAdele F n r) y₀) base := by
          have hy_u : finSmoothRep π (glOfFiniteAdele F n u) y₀ = y₀ :=
            Subtype.ext ((coe_finSmoothRep_apply π _ y₀).trans (hy_fix u hu))
          rw [← hF₀_eq, ← finSmoothCuspForm_finAdele_right hπ hψ y₀ (r * u) base,
            map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hy_u]
        dsimp only [cst]
        rw [hF_val, hmod, normPower_mul_gef (glAdelicModulus_pos F base) (glAdelicModulus_pos F _)]
        ring
      rw [setIntegral_congr_fun (hcos_meas idx) heq_on, setIntegral_const, Measure.real_def,
        hcos_vol idx, Complex.real_smul]
    have hsum_sigma : Summable (fun idx : ShellSigma F n S ↦
        ((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) *
          (g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
            normPower (glAdelicModulus F base) z *
            (normPower (glAdelicModulus F (glOfFiniteAdele F n
              (shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2))) z *
              finSmoothCuspForm ω π ψ
                (finSmoothRep π (glOfFiniteAdele F n
                  (shellTupleRep (idealSupp idx.1.1) (idealExp idx.1.1) idx.2)) y₀)
                base))) :=
      hhasSum.summable.congr hcos_eval
    simp_rw [hcos_eval]
    rw [hsum_sigma.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    have hfiber : ∀ I : GoodIdeal F S,
        (∑' q : ShellTuple F n (idealSupp I.1) (idealExp I.1),
          ((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) *
            (g_inf (matToVec (Matrix.of (archInfToMixedMat m_inf))) *
              normPower (glAdelicModulus F base) z *
              (normPower (glAdelicModulus F (glOfFiniteAdele F n
                (shellTupleRep (idealSupp I.1) (idealExp I.1) q))) z *
                finSmoothCuspForm ω π ψ
                  (finSmoothRep π (glOfFiniteAdele F n
                    (shellTupleRep (idealSupp I.1) (idealExp I.1) q)) y₀)
                  base))) =
          (((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) * w_arch m_inf) *
            idealTerm F (partialStandardLIdealCoeff S α) s I.1 := fun I ↦ by
      rw [tsum_fintype, ← Finset.mul_sum, ← Finset.mul_sum]
      let evalBase : finSmoothSubmodule π →ₗ[ℂ] ℂ :=
        (LinearMap.proj base).comp (finSmoothCuspForm ω π ψ)
      have hlin_sum : (∑ q : ShellTuple F n (idealSupp I.1) (idealExp I.1),
          normPower (glAdelicModulus F (glOfFiniteAdele F n
            (shellTupleRep (idealSupp I.1) (idealExp I.1) q))) z *
            finSmoothCuspForm ω π ψ
              (finSmoothRep π (glOfFiniteAdele F n
                (shellTupleRep (idealSupp I.1) (idealExp I.1) q)) y₀)
              base) =
          evalBase (∑ q : ShellTuple F n (idealSupp I.1) (idealExp I.1),
            normPower (glAdelicModulus F (glOfFiniteAdele F n
              (shellTupleRep (idealSupp I.1) (idealExp I.1) q))) z •
              finSmoothRep π (glOfFiniteAdele F n
                (shellTupleRep (idealSupp I.1) (idealExp I.1) q)) y₀) := by
        rw [_root_.map_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]; rfl
      rw [hlin_sum, sum_shellTuple_eq_prod_idealTerm_smul_gef π S α hy_sph
        (idealSupp I.1) I.2 (idealExp I.1) s,
        prod_idealTerm_idealSupp_eq_gef S α I.1 s, LinearMap.map_smul, smul_eq_mul]
      have heval_y₀ : evalBase y₀ = F₀ base := by
        change finSmoothCuspForm ω π ψ y₀ base = F₀ base
        rw [hF₀_eq]
      rw [heval_y₀]; dsimp only [w_arch, base]; ring
    simp_rw [hfiber]
    rw [tsum_mul_left, hL_good]
  change (∫ g : G, H_ad g ∂adelicGLHaar F n) = _
  rw [hhaar_eq, emb_prod.integral_map]
  change (∫ x, (H_ad ∘ adelicGLProdHomeomorph F n) x
    ∂(infGLHaar F n).prod (finGLHaarMeasure F n)) = _
  rw [integral_prod _ hint_prod, integral_congr_ae hinner_ae,
    integral_mul_const, integral_const_mul]
  rfl

/-- **Entire Shifted Matrix Zeta Extension Matching `godementArchWeight * LSeries`**: for $n \ge 2$
and any simultaneous spherical smooth cusp form `F₀`, there exists an entire function `Z_s : ℂ → ℂ`
that agrees on `{s : ℂ | godementEulerAbscissa F n < s.re}` with the product
`godementArchWeight F₀ S m' g_fin g_inf s` times
`LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s`. -/
theorem exists_entire_zeta_eq_archWeight_mul_LSeries
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v))
    {m' : ℕ} (hm' : 1 ≤ m')
    {y₀ : finSmoothSubmodule π}
    (hy_fix : ∀ k ∈ congruenceFinGL F n S m', π (glOfFiniteAdele F n k) y₀.1 = y₀.1)
    (hy_sph : ∀ v ∉ S, y₀.1 ∈ sphericalEigenspace n v π (α v))
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ)) :
    ∃ Z_s : ℂ → ℂ,
      Differentiable ℂ Z_s ∧
      ∀ s : ℂ, godementEulerAbscissa F n < s.re →
        Z_s s = godementArchWeight (smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1)
          S m' g_fin g_inf s *
          LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s := by
  let hKf' := isOpenCompactSubgroup_congruenceFinGL F n S m'
  obtain ⟨Z_ext, _, hZ_diff, hZ_eq⟩ := exists_entire_godementZeta_eqOn_rightHalfPlane hn hπ hψ
    hKf' y₀.1 (godementPureTest S m' g_fin g_inf)
  let shift : ℂ := (((n - 1 : ℕ) : ℝ) : ℂ) / 2
  refine ⟨fun s ↦ Z_ext (s + shift), hZ_diff.comp (differentiable_id.add_const shift),
    fun s hs ↦ ?_⟩
  have hshift_re : 0 ≤ shift.re := by
    dsimp only [shift]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    positivity
  have hz_conv : godementConvAbscissa F n < (s + shift).re := by
    rw [Complex.add_re]
    linarith [(le_max_left _ _).trans_lt hs, hshift_re]
  obtain ⟨hint_s, hZ_s⟩ := hZ_eq (s + shift) hz_conv
  dsimp only
  rw [hZ_s]
  exact godementZeta_eq_archWeight_mul_LSeries hπ hψ S α hα hm' hy_fix hy_sph g_fin g_inf hs hint_s

end GlobalEulerAssembly

/-! ### 2. Entirety and Pointwise Nonvanishing of `godementArchWeight` -/

section ArchimedeanWeightAnalysis

private def mixedToVec_gc {F : Type*} [Field F] {n : ℕ}
    (A : ArchMixedMat F n) : Fin (n * n) → mixedSpace F :=
  matToVec (Matrix.of A)

private def vecToMixed_gc {F : Type*} [Field F] {n : ℕ}
    (u : Fin (n * n) → mixedSpace F) : ArchMixedMat F n :=
  fun i j ↦ vecToMat u i j

private lemma vecToMixed_mixedToVec_gc {F : Type*} [Field F] {n : ℕ}
    (A : ArchMixedMat F n) : vecToMixed_gc (mixedToVec_gc A) = A := by
  funext i j
  dsimp only [vecToMixed_gc, mixedToVec_gc]
  rw [vecToMat_matToVec]; rfl

private lemma continuous_matToVec_mixed_gc {F : Type*} [Field F] {n : ℕ} :
    Continuous (mixedToVec_gc (F := F) (n := n)) :=
  continuous_pi fun p ↦
    ((continuous_apply (finProdFinEquiv.symm p).2).comp
      (continuous_apply (finProdFinEquiv.symm p).1)).congr fun A : ArchMixedMat F n ↦
      (matToVec_apply (Matrix.of A) p).symm

private lemma continuous_vecToMat_mixed_gc {F : Type*} [Field F] {n : ℕ} :
    Continuous (vecToMixed_gc (F := F) (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (finProdFinEquiv (i, j))).congr fun _ ↦ (vecToMat_apply _ i j).symm

private lemma continuous_glAdelicModulus_gc {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    Continuous (glAdelicModulus F (n := n)) := by
  have heq : glAdelicModulus F (n := n) = fun g ↦ ((glAdelicNorm F n g : ℝ≥0) : ℝ) :=
    funext fun g ↦ by rw [glAdelicModulus_def, ← glAdelicNorm_apply F]
  rw [heq]
  exact NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_glAdelicNorm F n))

private lemma hasDerivAt_normPower_shift_gc {r : ℝ} (_hr : 0 < r) (c s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ normPower r (w + c))
      (normPower r (s + c) * (Real.log r : ℂ)) s := by
  change HasDerivAt (fun w : ℂ ↦ Complex.exp ((w + c) * (Real.log r : ℂ)))
    (Complex.exp ((s + c) * (Real.log r : ℂ)) * (Real.log r : ℂ)) s
  have hlin : HasDerivAt (fun w : ℂ ↦ (w + c) * (Real.log r : ℂ)) (1 * (Real.log r : ℂ)) s :=
    ((hasDerivAt_id s).add_const c).mul_const (Real.log r : ℂ)
  rw [one_mul] at hlin
  exact hlin.cexp

/-- **Holomorphy of the Archimedean Godement–Jacquet Weight**: whenever `F₀` is continuous and the
closed support of `g_inf` is compact and contained in
`{u | (fun i j ↦ vecToMat u i j) ∈ archGLLocus F n}`, the archimedean weight
`s ↦ godementArchWeight F₀ S m' g_fin g_inf s` is entire (`Differentiable ℂ`). -/
theorem differentiable_godementArchWeight
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {F₀ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hF₀ : Continuous F₀)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ)
    (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ))
    (hsupp_comp : IsCompact (tsupport (g_inf : (Fin (n * n) → mixedSpace F) → ℂ)))
    (hsupp_sub : tsupport (g_inf : (Fin (n * n) → mixedSpace F) → ℂ) ⊆
      {u | (fun i j ↦ vecToMat u i j : ArchMixedMat F n) ∈ archGLLocus F n}) :
    Differentiable ℂ (godementArchWeight F₀ S m' g_fin g_inf) := by
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : LocallyCompactSpace G_inf := locallyCompactSpace_infiniteAdeleGL F n
  have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
  let V_supp := tsupport (g_inf : (Fin (n * n) → mixedSpace F) → ℂ)
  let toInf : (Fin (n * n) → mixedSpace F) → G_inf :=
    fun u ↦ archMixedToInfGL (vecToMixed_gc u)
  have htoInf_cont : ContinuousOn toInf V_supp :=
    continuousOn_archMixedToInfGL.comp continuous_vecToMat_mixed_gc.continuousOn hsupp_sub
  let K_inf : Set G_inf := toInf '' V_supp
  have hK_comp : IsCompact K_inf := hsupp_comp.image_of_continuousOn htoInf_cont
  have hK_meas : MeasurableSet K_inf := hK_comp.isClosed.measurableSet
  have hK_lt : infGLHaar F n K_inf < ⊤ := hK_comp.measure_lt_top
  have hg_zero : ∀ m_inf : G_inf, m_inf ∉ K_inf →
      g_inf (mixedToVec_gc (archInfToMixedMat m_inf)) = 0 := fun m_inf hm ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hm ⟨mixedToVec_gc (archInfToMixedMat m_inf),
      hmem, ?_⟩
    dsimp only [toInf]
    rw [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat]
  let shift : ℂ := (((n - 1 : ℕ) : ℝ) : ℂ) / 2
  let baseOf (m_inf : G_inf) := glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin
  have hbase_cont : Continuous baseOf :=
    (continuous_glOfInfiniteAdele F n).mul continuous_const
  have hmod_cont : Continuous (fun m_inf : G_inf ↦ glAdelicModulus F (baseOf m_inf)) :=
    continuous_glAdelicModulus_gc.comp hbase_cont
  have hlog_cont : Continuous (fun m_inf : G_inf ↦
      (Real.log (glAdelicModulus F (baseOf m_inf)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuousOn_log.comp_continuous hmod_cont fun m_inf ↦
        (glAdelicModulus_pos F (baseOf m_inf)).ne')
  let F_int (w : ℂ) (m_inf : G_inf) : ℂ :=
    g_inf (mixedToVec_gc (archInfToMixedMat m_inf)) * F₀ (baseOf m_inf) *
      normPower (glAdelicModulus F (baseOf m_inf)) (w + shift)
  let F_der (w : ℂ) (m_inf : G_inf) : ℂ :=
    F_int w m_inf * (Real.log (glAdelicModulus F (baseOf m_inf)) : ℂ)
  have hF_joint : Continuous (fun p : ℂ × G_inf ↦ F_int p.1 p.2) := by
    refine (((g_inf.continuous.comp (continuous_matToVec_mixed_gc.comp
        continuous_archInfToMixedMat)).comp continuous_snd).mul
      ((hF₀.comp hbase_cont).comp continuous_snd)).mul ?_
    exact Complex.continuous_exp.comp
      ((continuous_fst.add continuous_const).mul (hlog_cont.comp continuous_snd))
  have hF'_joint : Continuous (fun p : ℂ × G_inf ↦ F_der p.1 p.2) :=
    hF_joint.mul (hlog_cont.comp continuous_snd)
  refine Differentiable.const_mul (fun s₀ ↦ ?_) _
  let D_ball : Set ℂ := Metric.closedBall s₀ 1
  have hD_nhds : D_ball ∈ 𝓝 s₀ := Metric.closedBall_mem_nhds s₀ zero_lt_one
  have hD_comp : IsCompact D_ball := isCompact_closedBall s₀ 1
  obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hF_joint.comp (Continuous.prodMk_right s₀)).continuousOn
  obtain ⟨C₁, hC₁⟩ := (hD_comp.prod hK_comp).exists_bound_of_continuousOn hF'_joint.continuousOn
  let B : ℝ := max (max C₀ C₁) 0
  let dom : G_inf → ℝ := K_inf.indicator fun _ ↦ B
  have hdom_int : Integrable dom (infGLHaar F n) :=
    (integrableOn_const hK_lt.ne).integrable_indicator hK_meas
  have hFs₀_cont : Continuous (F_int s₀) := hF_joint.comp (Continuous.prodMk_right s₀)
  have hFs₀_int : Integrable (F_int s₀) (infGLHaar F n) := by
    refine hdom_int.mono' hFs₀_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun m_inf ↦ ?_)
    by_cases hm : m_inf ∈ K_inf
    · dsimp only [dom]; rw [Set.indicator_of_mem hm]
      exact (hC₀ m_inf hm).trans ((le_max_left C₀ C₁).trans (le_max_left _ 0))
    · dsimp only [F_int, dom]
      rw [hg_zero m_inf hm, zero_mul, zero_mul, norm_zero, Set.indicator_of_notMem hm]
  have hF'_bound : ∀ᵐ m_inf ∂infGLHaar F n, ∀ w ∈ D_ball, ‖F_der w m_inf‖ ≤ dom m_inf :=
    Filter.Eventually.of_forall fun m_inf w hw ↦ by
      by_cases hm : m_inf ∈ K_inf
      · dsimp only [dom]; rw [Set.indicator_of_mem hm]
        exact (hC₁ (w, m_inf) ⟨hw, hm⟩).trans ((le_max_right C₀ C₁).trans (le_max_left _ 0))
      · dsimp only [F_der, F_int, dom]
        rw [hg_zero m_inf hm, zero_mul, zero_mul, zero_mul, norm_zero, Set.indicator_of_notMem hm]
  have hF_diff : ∀ᵐ m_inf ∂infGLHaar F n, ∀ w ∈ D_ball,
      HasDerivAt (fun z ↦ F_int z m_inf) (F_der w m_inf) w :=
    Filter.Eventually.of_forall fun m_inf w _ ↦ by
      simpa only [F_int, F_der, mul_assoc] using
        (hasDerivAt_normPower_shift_gc (glAdelicModulus_pos F (baseOf m_inf)) shift w).const_mul
          (g_inf (mixedToVec_gc (archInfToMixedMat m_inf)) * F₀ (baseOf m_inf))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hD_nhds
    (Filter.Eventually.of_forall fun w ↦
      (hF_joint.comp (Continuous.prodMk_right w)).aestronglyMeasurable)
    hFs₀_int
    (hF'_joint.comp (Continuous.prodMk_right s₀)).aestronglyMeasurable
    hF'_bound hdom_int hF_diff).2.differentiableAt

/-- **Pointwise Archimedean Nonvanishing Bump Selection**: if `F₀` is continuous and nonzero at
`glOfInfiniteAdele F n m₁ * glOfFiniteAdele F n g_fin`, then for every target complex point
`s₀ : ℂ` there exists a compactly supported archimedean Schwartz bump `g_inf` supported inside
`{u | (fun i j ↦ vecToMat u i j) ∈ archGLLocus F n}` such that
`godementArchWeight F₀ S m' g_fin g_inf` is entire and nonzero at `s₀`. -/
theorem exists_archBump_godementArchWeight_ne_zero
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {F₀ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hF₀_cont : Continuous F₀)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (m' : ℕ)
    {m₁ : GL (Fin n) (InfiniteAdeleRing F)}
    {g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hF₀_ne : F₀ (glOfInfiniteAdele F n m₁ * glOfFiniteAdele F n g_fin) ≠ 0)
    (s₀ : ℂ) :
    ∃ g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ),
      Differentiable ℂ (godementArchWeight F₀ S m' g_fin g_inf) ∧
      godementArchWeight F₀ S m' g_fin g_inf s₀ ≠ 0 := by
  let E := Fin (n * n) → mixedSpace F
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_inf := locallyCompactSpace_infiniteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  let shift : ℂ := (((n - 1 : ℕ) : ℝ) : ℂ) / 2
  let baseOf (m_inf : G_inf) := glOfInfiniteAdele F n m_inf * glOfFiniteAdele F n g_fin
  let h_val (m_inf : G_inf) : ℂ :=
    F₀ (baseOf m_inf) * normPower (glAdelicModulus F (baseOf m_inf)) (s₀ + shift)
  have hh_cont : Continuous h_val := by
    have hb : Continuous baseOf := (continuous_glOfInfiniteAdele F n).mul continuous_const
    refine (hF₀_cont.comp hb).mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (Real.continuousOn_log.comp_continuous (continuous_glAdelicModulus_gc.comp hb)
          fun m_inf ↦ (glAdelicModulus_pos F (baseOf m_inf)).ne'))))
  let w₀ : ℂ := h_val m₁
  have hw₀_ne : w₀ ≠ 0 := by
    refine mul_ne_zero hF₀_ne ?_
    change Complex.exp _ ≠ 0
    exact Complex.exp_ne_zero _
  have hw₀_sq_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)
  have hw₀_re : ((star w₀) * w₀).re = ‖w₀‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
      ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  let u₁ : E := mixedToVec_gc (archInfToMixedMat m₁)
  let U_gl : Set E := {u : E | vecToMixed_gc u ∈ archGLLocus F n}
  have hU_open : IsOpen U_gl := (isOpen_archGLLocus F n).preimage continuous_vecToMat_mixed_gc
  have hu₁_mem : u₁ ∈ U_gl := by
    change vecToMixed_gc (mixedToVec_gc (archInfToMixedMat m₁)) ∈ archGLLocus F n
    rw [vecToMixed_mixedToVec_gc]
    exact archInfToMixedMat_mem_locus m₁
  let φ_re : E → ℝ := fun u ↦ ((star w₀) * h_val (archMixedToInfGL (vecToMixed_gc u))).re
  have hφ_contOn : ContinuousOn φ_re U_gl :=
    Complex.continuous_re.continuousOn.comp
      ((continuous_const.mul hh_cont).continuousOn.comp
        (continuousOn_archMixedToInfGL.comp continuous_vecToMat_mixed_gc.continuousOn
          fun _ hu ↦ hu)
        fun _ _ ↦ Set.mem_univ _)
      fun _ _ ↦ Set.mem_univ _
  have hφ_u₁ : φ_re u₁ = ‖w₀‖ ^ 2 := by
    dsimp only [φ_re, u₁]
    rw [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat]
    exact hw₀_re
  have hφ_nhds : φ_re ⁻¹' Set.Ioi (‖w₀‖ ^ 2 / 2) ∈ 𝓝 u₁ :=
    (hφ_contOn.continuousAt (hU_open.mem_nhds hu₁_mem)).preimage_mem_nhds
      (Ioi_mem_nhds (by rw [hφ_u₁]; linarith))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hu₁_mem)
    hφ_nhds)
  let bump : ContDiffBump u₁ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hball_sub : Metric.closedBall u₁ (r / 2) ⊆ Metric.ball u₁ r :=
    Metric.closedBall_subset_ball (by linarith)
  let f_bump : E → ℂ := fun u ↦ (bump u : ℂ)
  have hf_supp : HasCompactSupport f_bump :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_bump :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  let g_inf : 𝓢(E, ℂ) := hf_supp.toSchwartzMap hf_smooth
  have hg_apply : ∀ u : E, g_inf u = (bump u : ℂ) := fun _ ↦ rfl
  have htsupp_sub_ball : tsupport (g_inf : E → ℂ) ⊆ Metric.closedBall u₁ (r / 2) := by
    have heq_supp : Function.support (g_inf : E → ℂ) = Function.support bump := by
      ext u; simp [hg_apply]
    rw [tsupport, heq_supp, ← tsupport, bump.tsupport_eq]
  have htsupp_gl : tsupport (g_inf : E → ℂ) ⊆ U_gl :=
    htsupp_sub_ball.trans (hball_sub.trans fun _ hu ↦ (hr_sub hu).1)
  have hdiff_W : Differentiable ℂ (godementArchWeight F₀ S m' g_fin g_inf) :=
    differentiable_godementArchWeight hF₀_cont S m' g_fin g_inf hf_supp htsupp_gl
  refine ⟨g_inf, hdiff_W, ?_⟩
  let Kf' := congruenceFinGL F n S m'
  have hKf' : IsOpenCompactSubgroup Kf' := isOpenCompactSubgroup_congruenceFinGL F n S m'
  obtain ⟨hKf'_open, hKf'_comp⟩ := isOpenCompactSubgroup_iff.mp hKf'
  have hc_vol_pos : 0 < (finGLHaarMeasure F n (Kf' : Set G_fin)).toReal :=
    ENNReal.toReal_pos
      (hKf'_open.measure_pos (finGLHaarMeasure F n) ⟨1, Kf'.one_mem⟩).ne'
      hKf'_comp.measure_lt_top.ne
  have hW_eq : godementArchWeight F₀ S m' g_fin g_inf s₀ =
      ((finGLHaarMeasure F n (Kf' : Set G_fin)).toReal : ℂ) *
        (∫ m_inf : G_inf, g_inf (mixedToVec_gc (archInfToMixedMat m_inf)) * h_val m_inf
          ∂infGLHaar F n) := by
    dsimp only [godementArchWeight, mixedToVec_gc, h_val, baseOf, shift, Kf']
    simp_rw [mul_assoc]; rfl
  rw [hW_eq]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_vol_pos.ne') ?_
  intro hI_zero
  let toInf : E → G_inf := fun u ↦ archMixedToInfGL (vecToMixed_gc u)
  let K_inf : Set G_inf := toInf '' Metric.closedBall u₁ (r / 2)
  have hK_comp : IsCompact K_inf :=
    (isCompact_closedBall u₁ (r / 2)).image_of_continuousOn
      (continuousOn_archMixedToInfGL.comp continuous_vecToMat_mixed_gc.continuousOn
        (hball_sub.trans fun _ hu ↦ (hr_sub hu).1))
  have hK_meas : MeasurableSet K_inf := hK_comp.isClosed.measurableSet
  have hK_lt : infGLHaar F n K_inf < ⊤ := hK_comp.measure_lt_top
  have hpsi_supp : ∀ m_inf : G_inf, m_inf ∉ K_inf →
      bump (mixedToVec_gc (archInfToMixedMat m_inf)) = 0 := fun m_inf hm ↦ by
    by_contra hne
    have hmem_b : mixedToVec_gc (archInfToMixedMat m_inf) ∈ Metric.closedBall u₁ (r / 2) := by
      have hs := Function.mem_support.mpr hne
      rw [bump.support_eq] at hs
      exact Metric.ball_subset_closedBall hs
    refine hm ⟨mixedToVec_gc (archInfToMixedMat m_inf), hmem_b, ?_⟩
    dsimp only [toInf]
    rw [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat]
  let F_c : G_inf → ℂ := fun m_inf ↦ g_inf (mixedToVec_gc (archInfToMixedMat m_inf)) * h_val m_inf
  have hFc_cont : Continuous F_c :=
    (g_inf.continuous.comp (continuous_matToVec_mixed_gc.comp continuous_archInfToMixedMat)).mul
      hh_cont
  obtain ⟨M_c, hM_c⟩ := hK_comp.exists_bound_of_continuousOn hFc_cont.continuousOn
  have hFc_int : Integrable F_c (infGLHaar F n) := by
    refine ((integrableOn_const (C := max M_c 0) hK_lt.ne).integrable_indicator hK_meas).mono'
      hFc_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun m_inf ↦ ?_)
    by_cases hm : m_inf ∈ K_inf
    · rw [Set.indicator_of_mem hm]
      exact (hM_c m_inf hm).trans (le_max_left M_c 0)
    · dsimp only [F_c]
      rw [hg_apply, hpsi_supp m_inf hm, Complex.ofReal_zero, zero_mul, norm_zero,
        Set.indicator_of_notMem hm]
  let ψ_re : G_inf → ℝ := fun m_inf ↦
    bump (mixedToVec_gc (archInfToMixedMat m_inf)) * ((star w₀) * h_val m_inf).re
  let L_re : ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.mulLeftRight ℝ ℂ (star w₀) 1))
  have hcomp : ∀ m_inf : G_inf, ψ_re m_inf = L_re (F_c m_inf) := fun m_inf ↦ by
    change bump (mixedToVec_gc (archInfToMixedMat m_inf)) * ((star w₀) * h_val m_inf).re =
      ((star w₀) * ((bump (mixedToVec_gc (archInfToMixedMat m_inf)) : ℂ) * h_val m_inf) * 1).re
    have hmul_c : (star w₀) * ((bump (mixedToVec_gc (archInfToMixedMat m_inf)) : ℂ) * h_val m_inf) *
        1 = (bump (mixedToVec_gc (archInfToMixedMat m_inf)) : ℂ) * ((star w₀) * h_val m_inf) := by
      ring
    rw [hmul_c]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_int_eq : ∫ m_inf : G_inf, ψ_re m_inf ∂infGLHaar F n =
      ((star w₀) * ∫ m_inf : G_inf, F_c m_inf ∂infGLHaar F n).re := by
    simp_rw [hcomp]
    rw [L_re.integral_comp_comm hFc_int]
    change ((star w₀) * (∫ m_inf, F_c m_inf ∂infGLHaar F n) * 1).re = _
    rw [mul_one]
  have hre_zero : ∫ m_inf : G_inf, ψ_re m_inf ∂infGLHaar F n = 0 := by
    rw [hre_int_eq, hI_zero, mul_zero, Complex.zero_re]
  have hψ_int : Integrable ψ_re (infGLHaar F n) :=
    (L_re.integrable_comp hFc_int).congr
      (Filter.Eventually.of_forall fun m_inf ↦ (hcomp m_inf).symm)
  have hψ_nn : ∀ m_inf : G_inf, 0 ≤ ψ_re m_inf := fun m_inf ↦ by
    by_cases hb : mixedToVec_gc (archInfToMixedMat m_inf) ∈ Metric.ball u₁ (r / 2)
    · have hhr := hr_sub (Metric.ball_subset_closedBall hb |> hball_sub)
      have hre_ge : ‖w₀‖ ^ 2 / 2 < ((star w₀) * h_val m_inf).re := by
        have hp : ‖w₀‖ ^ 2 / 2 < φ_re (mixedToVec_gc (archInfToMixedMat m_inf)) := hhr.2
        dsimp only [φ_re] at hp
        rwa [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat] at hp
      exact mul_nonneg bump.nonneg (by linarith)
    · have hb0 : bump (mixedToVec_gc (archInfToMixedMat m_inf)) = 0 :=
        Function.notMem_support.mp (by rwa [bump.support_eq])
      dsimp only [ψ_re]
      rw [hb0, zero_mul]
  let W₁ : Set G_inf := (fun m_inf : G_inf ↦ mixedToVec_gc (archInfToMixedMat m_inf)) ⁻¹'
    Metric.ball u₁ (r / 4)
  have hW₁_open : IsOpen W₁ :=
    Metric.isOpen_ball.preimage (continuous_matToVec_mixed_gc.comp continuous_archInfToMixedMat)
  have hm₁_W₁ : m₁ ∈ W₁ := Metric.mem_ball_self (by linarith)
  have hW₁_sub_K : W₁ ⊆ K_inf := fun m_inf hm ↦ by
    refine ⟨mixedToVec_gc (archInfToMixedMat m_inf), ?_, ?_⟩
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hm)
    · dsimp only [toInf]
      rw [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat]
  have hW₁_pos : 0 < (infGLHaar F n W₁).toReal :=
    ENNReal.toReal_pos
      (hW₁_open.measure_pos (infGLHaar F n) ⟨m₁, hm₁_W₁⟩).ne'
      ((measure_mono hW₁_sub_K).trans_lt hK_lt).ne
  have hW₁_lt : infGLHaar F n W₁ < ⊤ := (measure_mono hW₁_sub_K).trans_lt hK_lt
  have hlow_on : ∀ m_inf ∈ W₁, ‖w₀‖ ^ 2 / 2 ≤ ψ_re m_inf := fun m_inf hm ↦ by
    have hcb : mixedToVec_gc (archInfToMixedMat m_inf) ∈ Metric.closedBall u₁ (r / 4) :=
      Metric.ball_subset_closedBall hm
    have hb1 : bump (mixedToVec_gc (archInfToMixedMat m_inf)) = 1 := bump.one_of_mem_closedBall hcb
    have hhr := hr_sub (Metric.ball_subset_ball (by linarith) hm)
    have hre_gt : ‖w₀‖ ^ 2 / 2 < ((star w₀) * h_val m_inf).re := by
      have hp : ‖w₀‖ ^ 2 / 2 < φ_re (mixedToVec_gc (archInfToMixedMat m_inf)) := hhr.2
      dsimp only [φ_re] at hp
      rwa [vecToMixed_mixedToVec_gc, archMixedToInfGL_archInfToMixedMat] at hp
    dsimp only [ψ_re]
    rw [hb1, one_mul]
    exact hre_gt.le
  have hpos_int : 0 < ∫ m_inf : G_inf, ψ_re m_inf ∂infGLHaar F n := by
    have hle1 : (∫ _ in W₁, (‖w₀‖ ^ 2 / 2 : ℝ) ∂infGLHaar F n) ≤
        ∫ m_inf in W₁, ψ_re m_inf ∂infGLHaar F n :=
      setIntegral_mono_on (integrableOn_const hW₁_lt.ne) hψ_int.integrableOn
        hW₁_open.measurableSet hlow_on
    have hle2 : (∫ m_inf in W₁, ψ_re m_inf ∂infGLHaar F n) ≤
        ∫ m_inf : G_inf, ψ_re m_inf ∂infGLHaar F n :=
      setIntegral_le_integral hψ_int (Filter.Eventually.of_forall hψ_nn)
    rw [setIntegral_const, Measure.real, smul_eq_mul] at hle1
    exact (mul_pos hW₁_pos (by linarith)).trans_le (hle1.trans hle2)
  linarith [hre_zero, hpos_int]

end ArchimedeanWeightAnalysis

/-! ### 3. Entire Continuation of Partial Standard $L$-Functions ($n \ge 2$) -/

section EntireStandardLFunction

private lemma congruenceFinGL_antitone_gc {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m m' : ℕ} (hle : m ≤ m') :
    congruenceFinGL F n S m' ≤ congruenceFinGL F n S m := fun k hk ↦ by
  obtain ⟨hk_int, hk_S⟩ := mem_congruenceFinGL_iff.mp hk
  exact mem_congruenceFinGL_iff.mpr ⟨hk_int, fun v hv i j ↦
    (hk_S v hv i j).trans (WithZero.exp_le_exp.mpr (by omega))⟩

/-- **Entire Analytic Continuation of Unramified Partial Standard $L$-Functions ($n \ge 2$)**:
for any unitary cuspidal automorphic representation $(\omega, \pi)$ of $\mathrm{GL}_n(\mathbb{A}_F)$
with $n \ge 2$ and unramified Satake parameters $\alpha_v$ outside a finite set $S$ of finite
places, there exist a real convergence abscissa `M₀` and an entire function `L_fn : ℂ → ℂ`
(`AnalyticOnNhd ℂ L_fn Set.univ`) agreeing with
`LSeries (normCoeff F (partialStandardLIdealCoeff S α))` on `{s : ℂ | M₀ < s.re}`. -/
theorem exists_entire_standardLFunction_eqOn_rightHalfPlane
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v)) :
    ∃ (M₀ : ℝ) (L_fn : ℂ → ℂ),
      AnalyticOnNhd ℂ L_fn Set.univ ∧
      Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | M₀ < s.re} := by
  obtain ⟨m, ψ, y₀, hψ, _, hy_fix_m, hy_sph, hF_m_ne⟩ :=
    exists_smooth_simultaneous_spherical hπ S α hα
  let m' : ℕ := max m 1
  have hm' : 1 ≤ m' := le_max_right m 1
  have hsub_K : congruenceFinGL F n S m' ≤ congruenceFinGL F n S m :=
    congruenceFinGL_antitone_gc S (le_max_left m 1)
  have hKf_m : IsOpenCompactSubgroup (congruenceFinGL F n S m) :=
    isOpenCompactSubgroup_congruenceFinGL F n S m
  have hKf' : IsOpenCompactSubgroup (congruenceFinGL F n S m') :=
    isOpenCompactSubgroup_congruenceFinGL F n S m'
  have hy_fix : ∀ k ∈ congruenceFinGL F n S m', π (glOfFiniteAdele F n k) y₀.1 = y₀.1 :=
    fun k hk ↦ hy_fix_m k (hsub_K hk)
  let F₀ := smoothCuspForm ω π ψ (congruenceFinGL F n S m') y₀.1
  have hF₀_eq_m : F₀ = smoothCuspForm ω π ψ (congruenceFinGL F n S m) y₀.1 :=
    smoothCuspForm_level_indep hπ hψ hKf' hKf_m hy_fix_m hsub_K
  have hF₀_ne_fun : F₀ ≠ 0 := hF₀_eq_m ▸ hF_m_ne
  have hF₀_cont : Continuous F₀ := continuous_smoothCuspForm hπ hψ hKf' y₀.1
  have hex_g : ∃ g₀ : GL (Fin n) (AdeleRing (𝓞 F) F), F₀ g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hF₀_ne_fun (funext hall)
  obtain ⟨g₀, hg₀⟩ := hex_g
  let p₀ := (adelicGLProdHomeomorph F n).symm g₀
  let m₁ := p₀.1
  let g_fin := p₀.2
  have hF₀_base : F₀ (glOfInfiniteAdele F n m₁ * glOfFiniteAdele F n g_fin) ≠ 0 := by
    have hp : glOfInfiniteAdele F n m₁ * glOfFiniteAdele F n g_fin = g₀ :=
      (adelicGLProdHomeomorph F n).apply_symm_apply g₀
    rwa [hp]
  let M₀ : ℝ := godementEulerAbscissa F n
  have hloc : ∀ s₀ : ℂ, ∃ (g_inf : 𝓢(Fin (n * n) → mixedSpace F, ℂ)) (Z_s : ℂ → ℂ),
      Differentiable ℂ Z_s ∧
      Differentiable ℂ (godementArchWeight F₀ S m' g_fin g_inf) ∧
      godementArchWeight F₀ S m' g_fin g_inf s₀ ≠ 0 ∧
      ∀ s : ℂ, M₀ < s.re →
        Z_s s = godementArchWeight F₀ S m' g_fin g_inf s *
          LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s := fun s₀ ↦ by
    obtain ⟨g_inf, hW_diff, hW_ne⟩ := exists_archBump_godementArchWeight_ne_zero hF₀_cont S m'
      hF₀_base s₀
    obtain ⟨Z_s, hZ_diff, hZ_eq⟩ := exists_entire_zeta_eq_archWeight_mul_LSeries hn hπ hψ S α hα
      hm' hy_fix hy_sph g_fin g_inf
    exact ⟨g_inf, Z_s, hZ_diff, hW_diff, hW_ne, hZ_eq⟩
  let g_sel (s₀ : ℂ) := Classical.choose (hloc s₀)
  let Z_sel (s₀ : ℂ) := Classical.choose (Classical.choose_spec (hloc s₀))
  let W_sel (s₀ : ℂ) : ℂ → ℂ := godementArchWeight F₀ S m' g_fin (g_sel s₀)
  have hsel_spec : ∀ s₀ : ℂ,
      Differentiable ℂ (Z_sel s₀) ∧
      Differentiable ℂ (W_sel s₀) ∧
      W_sel s₀ s₀ ≠ 0 ∧
      ∀ s : ℂ, M₀ < s.re →
        Z_sel s₀ s = W_sel s₀ s *
          LSeries (normCoeff F (partialStandardLIdealCoeff S α)) s :=
    fun s₀ ↦ Classical.choose_spec (Classical.choose_spec (hloc s₀))
  have hcross : ∀ (s₁ s₂ w : ℂ),
      Z_sel s₁ w * W_sel s₂ w = Z_sel s₂ w * W_sel s₁ w := fun s₁ s₂ w ↦ by
    refine eq_of_differentiable_of_eqOn_halfPlane (σ := M₀)
      ((hsel_spec s₁).1.mul (hsel_spec s₂).2.1)
      ((hsel_spec s₂).1.mul (hsel_spec s₁).2.1) (fun z hz ↦ ?_) w
    have hz' : M₀ < z.re := mem_halfPlane_iff.mp hz
    change Z_sel s₁ z * W_sel s₂ z = Z_sel s₂ z * W_sel s₁ z
    rw [(hsel_spec s₁).2.2.2 z hz', (hsel_spec s₂).2.2.2 z hz']
    ring
  let L_fn : ℂ → ℂ := fun s ↦ Z_sel s s / W_sel s s
  refine ⟨M₀, L_fn, fun s₀ _ ↦ ?_, fun s hs ↦ ?_⟩
  · let q₀ : ℂ → ℂ := fun w ↦ Z_sel s₀ w / W_sel s₀ w
    have hq₀_an : AnalyticAt ℂ q₀ s₀ :=
      ((hsel_spec s₀).1.analyticAt s₀).div ((hsel_spec s₀).2.1.analyticAt s₀)
        (hsel_spec s₀).2.2.1
    have hW_nhds : {w : ℂ | W_sel s₀ w ≠ 0} ∈ 𝓝 s₀ :=
      (isOpen_ne.preimage (hsel_spec s₀).2.1.continuous).mem_nhds (hsel_spec s₀).2.2.1
    have hev : q₀ =ᶠ[𝓝 s₀] L_fn :=
      Filter.mem_of_superset hW_nhds fun w hw ↦ by
        change Z_sel s₀ w / W_sel s₀ w = Z_sel w w / W_sel w w
        rw [div_eq_div_iff hw (hsel_spec w).2.2.1]
        exact hcross s₀ w w
    exact hq₀_an.congr hev
  · have hs' : M₀ < s.re := hs
    change Z_sel s s / W_sel s s = _
    rw [(hsel_spec s).2.2.2 s hs', mul_div_cancel_left₀ _ (hsel_spec s).2.2.1]

end EntireStandardLFunction

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
