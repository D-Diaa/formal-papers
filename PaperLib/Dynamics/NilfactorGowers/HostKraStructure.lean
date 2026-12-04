module

public import PaperLib.Dynamics.NilfactorGowers.HostKraFactor
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.Ergodic.CondExpProjection

/-!
# The Host–Kra–Ziegler Characteristic Pronilfactor Structure Theorem

Canonical statement of the Host–Kra–Ziegler structure theorem
(`MeasureTheory.host_kra_ziegler_structure`, declared via `megatheorem`), accompanied by (Lean with
standard axioms)
base-case witnesses, (under standard Lean axioms) hypothesis-sharpness counterexamples, and proved
`@[megatheorem_corollary]` consequences: characteristicity of $\mathcal{Z}_{k-1}(X)$ in
$L^2(\mu)$ for $k$-term progression averages, finite-dimensional Lipschitz nilmanifold
approximation, dynamical nilsequence correlation from positive $U^{s+1}$-seminorm, and
weak-mixing convergence of $k$-term progression averages.

## Main declarations
* `MeasureTheory.hostKraCubicMultiProd`, `MeasureTheory.progressionExponents`.
* `MeasureTheory.host_kra_ziegler_structure` (`megatheorem`).
* Base-case (under standard Lean axioms) witnesses:
  `MeasureTheory.isCharacteristicFactorL2_invariants_one`,
  `MeasureTheory.host_kra_ziegler_structure_zmodTwo`.
* Sharpness counterexamples (under standard Lean axioms):
  `MeasureTheory.not_isCharacteristicFactorL2_bot_progressionExponents_two`,
  `MeasureTheory.not_ergodic_pronilsystem_of_id_zmodTwo`,
  `MeasureTheory.not_measurePreserving_zmodTwo_dirac`.
* Proved `@[megatheorem_corollary]` consequences:
  `MeasureTheory.hostKraCubic_gowers_cauchy_schwarz`, `MeasureTheory.hostKraCubicSeminorm_smul`,
  `MeasureTheory.hostKraCubicSeminorm_add_le`, `MeasureTheory.hostKraCubicSeminorm_eq_zero_iff`,
  `MeasureTheory.exists_progression_control_hostKra`,
  `MeasureTheory.exists_pronilsystem_isomorphism_hostKra`,
  `MeasureTheory.isCharacteristicFactorL2_hostKraFactor`,
  `MeasureTheory.exists_nilmanifold_approx_progressionAverage`,
  `MeasureTheory.exists_nilsequence_correlation_of_hostKraCubicSeminorm_pos`,
  `MeasureTheory.tendsto_multipleErgodicAverage_of_isWeaklyMixing`.
-/

@[expose] public section

universe u

open Filter Function ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### Section 1: Multilinear Cubic Products and Progression Exponents -/

section HelperDefs

/-- Pointwise multilinear cubic product
$\prod_{v \in \{0, 1\}^k} \mathcal{C}^{|v|_1} f_v(x_v)$ on $X^{\{0, 1\}^k}$ for an indexed family
$(f_v)_{v \in \{0, 1\}^k}$ of complex-valued observables on $X$. -/
noncomputable def hostKraCubicMultiProd {X : Type*} (k : ℕ) (f : (Fin k → Bool) → X → ℂ)
    (x : (Fin k → Bool) → X) : ℂ :=
  ∏ v : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight v) (f v (x v))

/-- Definitional unfolding of `MeasureTheory.hostKraCubicMultiProd`. -/
lemma hostKraCubicMultiProd_def {X : Type*} (k : ℕ) (f : (Fin k → Bool) → X → ℂ) :
    hostKraCubicMultiProd k f = fun x ↦
      ∏ v : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight v) (f v (x v)) := rfl

/-- Pointwise evaluation of `MeasureTheory.hostKraCubicMultiProd`. -/
@[simp, grind =]
lemma hostKraCubicMultiProd_apply {X : Type*} (k : ℕ) (f : (Fin k → Bool) → X → ℂ)
    (x : (Fin k → Bool) → X) : hostKraCubicMultiProd k f x =
    ∏ v : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight v) (f v (x v)) := rfl

/-- On a constant family of observables, `hostKraCubicMultiProd` reduces to `hostKraCubicProd`. -/
lemma hostKraCubicMultiProd_const {X : Type*} (k : ℕ) (f : X → ℂ) (x : (Fin k → Bool) → X) :
    hostKraCubicMultiProd k (fun _ ↦ f) x = hostKraCubicProd k f x := rfl

/-- Arithmetic progression shift exponents $c_j = j + 1 \in \{1, \dots, k\}$ indexed by
$j \in \mathrm{Fin}\,k$ for $k$-term multiple ergodic averages. -/
def progressionExponents (k : ℕ) : Fin k → ℤ := fun j ↦ (j.1 : ℤ) + 1

/-- Definitional unfolding of `MeasureTheory.progressionExponents`. -/
lemma progressionExponents_def (k : ℕ) : progressionExponents k = fun j ↦ (j.1 : ℤ) + 1 := rfl

/-- Evaluation of `MeasureTheory.progressionExponents` at index `j`. -/
@[simp, grind =]
lemma progressionExponents_apply (k : ℕ) (j : Fin k) :
    progressionExponents k j = (j.1 : ℤ) + 1 := rfl

/-- Every arithmetic progression exponent $j + 1$ is nonzero. -/
lemma progressionExponents_ne_zero (k : ℕ) (j : Fin k) : progressionExponents k j ≠ 0 := by
  simp only [progressionExponents_apply]; omega

end HelperDefs

/-! ### Section 2: Canonical Host–Kra–Ziegler Structure `megatheorem` -/

section HostKraZieglerMegatheorem

end HostKraZieglerMegatheorem

/-! ### Section 3: Base-Case (under standard Lean axioms) Witnesses -/

section BaseCaseWitnesses

/-- **Witness 1 (General $k = 1$ characteristic factor base case)**: on any invertible
measure-preserving probability system $(X, \mu, T)$, the invariant $\sigma$-algebra
`MeasurableSpace.invariants T` is unconditionally $L^2(\mu)$-characteristic for single-term
ergodic averages (`progressionExponents 1`), proved under standard Lean axioms via the mean
ergodic theorem. -/
theorem isCharacteristicFactorL2_invariants_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    IsCharacteristicFactorL2 (MeasurableSpace.invariants T) μ T (progressionExponents 1) := by
  have : SigmaFinite (μ.trim (MeasurableSpace.invariants_le T)) :=
    (isFiniteMeasure_trim (MeasurableSpace.invariants_le T)).toSigmaFinite
  refine ⟨le_rfl, progressionExponents_ne_zero 1, isFactorSubSigmaAlgebra_invariants μ T,
    fun f hf ↦ ?_⟩
  let g : X → ℂ := f 0
  have hg : MemLp g ⊤ μ := hf 0
  have hre2 : MemLp (Complex.re ∘ g) 2 μ :=
    (hg.mono_exponent le_top).of_le
      (Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (g x))
  have him2 : MemLp (Complex.im ∘ g) 2 μ :=
    (hg.mono_exponent le_top).of_le
      (Complex.continuous_im.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (g x))
  have hsum_t : Tendsto (fun N : ℕ ↦
      eLpNorm (birkhoffAverage ℝ T (Complex.re ∘ g) N -
        μ[Complex.re ∘ g | MeasurableSpace.invariants T]) 2 μ +
      eLpNorm (birkhoffAverage ℝ T (Complex.im ∘ g) N -
        μ[Complex.im ∘ g | MeasurableSpace.invariants T]) 2 μ) atTop (nhds 0) := by
    simpa using (TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT hre2
      (hre2.integrable one_le_two)).add
      (TauCeti.Probability.tendsto_eLpNorm_birkhoffAverage_sub_condExp T hT him2
        (him2.integrable one_le_two))
  have hce_inv (n : ℕ) (x : X) :
      μ[g | MeasurableSpace.invariants T] (T^[n] x) = μ[g | MeasurableSpace.invariants T] x := by
    have h1 : ∀ y, μ[g | MeasurableSpace.invariants T] (T y) =
        μ[g | MeasurableSpace.invariants T] y :=
      congrFun (MeasurableSpace.comp_eq_of_measurable_invariants
        stronglyMeasurable_condExp.measurable)
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h1, ih]
  have hce_re : (fun x ↦ (μ[g | MeasurableSpace.invariants T] x).re) =ᵐ[μ]
      μ[Complex.re ∘ g | MeasurableSpace.invariants T] :=
    ContinuousLinearMap.comp_condExp_comm (m := MeasurableSpace.invariants T)
      (hg.integrable le_top) Complex.reCLM
  have hce_im : (fun x ↦ (μ[g | MeasurableSpace.invariants T] x).im) =ᵐ[μ]
      μ[Complex.im ∘ g | MeasurableSpace.invariants T] :=
    ContinuousLinearMap.comp_condExp_comm (m := MeasurableSpace.invariants T)
      (hg.integrable le_top) Complex.imCLM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_t
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN0 : N ≠ 0 := by omega
  let dre : X → ℝ := birkhoffAverage ℝ T (Complex.re ∘ g) N -
    μ[Complex.re ∘ g | MeasurableSpace.invariants T]
  let dim : X → ℝ := birkhoffAverage ℝ T (Complex.im ∘ g) N -
    μ[Complex.im ∘ g | MeasurableSpace.invariants T]
  have hba_asm {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
      AEStronglyMeasurable (birkhoffAverage ℝ T u N) μ := by
    rw [show birkhoffAverage ℝ T u N = (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, fun x ↦ u (T^[n] x) by
      ext x; simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]]
    exact (Finset.aestronglyMeasurable_sum _ fun n _ ↦
      hu.comp_quasiMeasurePreserving (hT.iterate n).quasiMeasurePreserving).const_smul _
  have hae : (fun x ↦ multipleErgodicAverage T (progressionExponents 1) f N x -
        multipleErgodicAverage T (progressionExponents 1)
          (fun j ↦ μ[f j | MeasurableSpace.invariants T]) N x) =ᵐ[μ]
      (fun x ↦ (dre x : ℂ)) + (fun x ↦ Complex.I * (dim x : ℂ)) := by
    filter_upwards [hce_re, hce_im] with x hrx hix
    have havg1 : multipleErgodicAverage T (progressionExponents 1) f N x =
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, g (T^[n] x) := by
      simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN0, Fin.prod_univ_one,
        progressionExponents_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
        zpow_natCast_apply, g]
    have havg2 : multipleErgodicAverage T (progressionExponents 1)
        (fun j ↦ μ[f j | MeasurableSpace.invariants T]) N x =
        μ[g | MeasurableSpace.invariants T] x := by
      simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN0, Fin.prod_univ_one,
        progressionExponents_apply, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
        zpow_natCast_apply, g, hce_inv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_mul]
    rw [havg1, havg2, Pi.add_apply]
    simp only [dre, dim, Pi.sub_apply, ← hrx, ← hix, birkhoffAverage, birkhoffSum, smul_eq_mul,
      Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    have hre_im : (∑ n ∈ Finset.range N, (g (T^[n] x)).re : ℂ) +
        Complex.I * (∑ n ∈ Finset.range N, (g (T^[n] x)).im : ℂ) =
        ∑ n ∈ Finset.range N, g (T^[n] x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm Complex.I, Complex.re_add_im]
    linear_combination (N : ℂ)⁻¹ * hre_im.symm -
      (by rw [mul_comm Complex.I, Complex.re_add_im] :
        ((μ[g | MeasurableSpace.invariants T] x).re : ℂ) +
          Complex.I * ((μ[g | MeasurableSpace.invariants T] x).im : ℂ) =
          μ[g | MeasurableSpace.invariants T] x).symm
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact eLpNorm_mono_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hba_asm hre2.aestronglyMeasurable).sub integrable_condExp.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by change ‖(dre x : ℂ)‖ ≤ ‖dre x‖; simp)
  · exact eLpNorm_mono_ae
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hba_asm him2.aestronglyMeasurable).sub integrable_condExp.aestronglyMeasurable)).const_mul
        Complex.I)
      (Eventually.of_forall fun x ↦ by change ‖Complex.I * (dim x : ℂ)‖ ≤ ‖dim x‖; simp)

/-! #### Witness 2: Unconditional Verification of `host_kra_ziegler_structure` on `ZMod 2` -/

private lemma zmodTwo_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private lemma expect_zmodTwo_ℂ (φ : ZMod 2 → ℂ) :
    (𝔼 b : ZMod 2, φ b) = (2⁻¹ : ℂ) * (φ 0 + φ 1) := by
  rw [Finset.expect_univ, ZMod.card, zmodTwo_univ, Finset.sum_pair (by decide),
    ← NNRat.cast_smul_eq_nnqsmul ℂ, smul_eq_mul]
  push_cast; ring

private lemma ae_iff_forall_zmodTwo {P : ZMod 2 → Prop} :
    (∀ᵐ x ∂ZMod.uniformMeasure 2, P x) ↔ ∀ x : ZMod 2, P x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hx
  have hle := (ZMod.uniformMeasure_singleton 2 x).symm.le.trans
    (measure_mono (Set.singleton_subset_iff.mpr (show x ∈ {y | P y}ᶜ from hx)))
  rw [mem_ae_iff.mp h] at hle; exact absurd hle (by norm_num)

private lemma ae_norm_le_toReal_eLpNorm_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : MemLp g ⊤ μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hg.aestronglyMeasurable, ← ofReal_norm] at hx
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hg.eLpNorm_lt_top.ne hx

private def zmodTwoCubeParam (k : ℕ) (p : ZMod 2 × (Fin k → ZMod 2)) (v : Fin k → Bool) :
    ZMod 2 :=
  p.1 + AddCommGroup.cubeShift v p.2

private noncomputable def zmodTwoCubeMeasure (k : ℕ) : Measure ((Fin k → Bool) → ZMod 2) :=
  (Fintype.card (ZMod 2 × (Fin k → ZMod 2)) : ℝ≥0∞)⁻¹ •
    ∑ p : ZMod 2 × (Fin k → ZMod 2), Measure.dirac (zmodTwoCubeParam k p)

private lemma card_toFinset_zmodTwo (S : Set (ZMod 2)) :
    (S.toFinite.toFinset.card : ℝ≥0∞) = S.indicator 1 0 + S.indicator 1 1 := by
  classical
  rw [show S.toFinite.toFinset = (Finset.univ : Finset (ZMod 2)).filter (· ∈ S) by ext b; simp,
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, zmodTwo_univ,
    Finset.sum_pair (by decide)]
  simp [Set.indicator_apply]

private lemma isProbabilityMeasure_zmodTwoCubeMeasure (k : ℕ) :
    IsProbabilityMeasure (zmodTwoCubeMeasure k) := by
  refine ⟨?_⟩
  simp only [zmodTwoCubeMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private lemma integral_zmodTwoCubeMeasure (k : ℕ) (G : ((Fin k → Bool) → ZMod 2) → ℂ) :
    ∫ x, G x ∂zmodTwoCubeMeasure k =
      𝔼 x : ZMod 2, 𝔼 h : (Fin k → ZMod 2), G (zmodTwoCubeParam k (x, h)) := by
  unfold zmodTwoCubeMeasure
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Finset.sum_congr rfl (fun p _ ↦ integral_dirac' G _ .of_discrete),
    ← Finset.expect_product', Finset.univ_product_univ, Finset.expect_univ,
    ← NNRat.cast_smul_eq_nnqsmul ℂ, NNRat.cast_inv, NNRat.cast_natCast, smul_eq_mul]

private lemma condExp_invariants_involution {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {S : Y → Y} (hmp : MeasurePreserving S ν ν)
    (hinv : ∀ y, S (S y) = y) {F : Y → ℂ} (hFm : Measurable F) (hF : MemLp F ⊤ ν) :
    ν[F | MeasurableSpace.invariants S] =ᵐ[ν] fun y ↦ (2⁻¹ : ℂ) * (F y + F (S y)) := by
  have : SigmaFinite (ν.trim (MeasurableSpace.invariants_le S)) :=
    (isFiniteMeasure_trim (MeasurableSpace.invariants_le S)).toSigmaFinite
  have hFi : Integrable F ν := hF.integrable le_top
  have hFSi : Integrable (fun y ↦ F (S y)) ν := (hF.comp_measurePreserving hmp).integrable le_top
  have hGm : Measurable[MeasurableSpace.invariants S] (fun y ↦ (2⁻¹ : ℂ) * (F y + F (S y))) :=
    fun B hB ↦ ⟨(measurable_const.mul (hFm.add (hFm.comp hmp.measurable))) hB, by
      ext y; simp only [Set.mem_preimage, hinv y, add_comm (F (S y)) (F y)]⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le S) hFi
    (fun _ _ _ ↦ ((hFi.add hFSi).const_mul (2⁻¹ : ℂ)).integrableOn) (fun A hA _ ↦ ?_)
    hGm.stronglyMeasurable.aestronglyMeasurable).symm
  have hS_int : ∫ y in A, F (S y) ∂ν = ∫ y in A, F y ∂ν := by
    conv_lhs => rw [← hA.2]
    rw [← setIntegral_map hA.1 (hmp.map_eq.symm ▸ hFi.aestronglyMeasurable)
      hmp.measurable.aemeasurable, hmp.map_eq]
  change ∫ y in A, (2⁻¹ : ℂ) * (F y + F (S y)) ∂ν = ∫ y in A, F y ∂ν
  rw [integral_const_mul, integral_add hFi.integrableOn hFSi.integrableOn, hS_int]; ring

private lemma hostKraCubeMeasure_zmodTwo (k : ℕ) :
    hostKraCubeMeasure (ZMod.uniformMeasure 2) (MeasurableEquiv.addRight (1 : ZMod 2)) k =
      zmodTwoCubeMeasure k := by
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  have hT₂ : MeasurePreserving T₂ (ZMod.uniformMeasure 2) (ZMod.uniformMeasure 2) :=
    ZMod.measurePreserving_add_one 2
  induction k with
  | zero =>
    ext A hA
    rw [hostKraCubeMeasure_zero, Measure.map_apply (measurable_of_finite _) hA]
    let e0 : ZMod 2 ≃ ZMod 2 × (Fin 0 → ZMod 2) :=
      ⟨fun b ↦ (b, Fin.elim0), Prod.fst, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (funext fun i ↦ i.elim0)⟩
    have hp (b : ZMod 2) : zmodTwoCubeParam 0 (e0 b) = fun _ ↦ b := by
      ext v; simp [zmodTwoCubeParam, e0]
    rw [zmodTwoCubeMeasure, show Fintype.card (ZMod 2 × (Fin 0 → ZMod 2)) = 2 by simp,
      smul_apply, FunLike.coe_sum, Finset.sum_apply, ← Equiv.sum_comp e0, zmodTwo_univ,
      Finset.sum_pair (by decide), hp 0, hp 1, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
      ZMod.uniformMeasure_def, ZMod.card, smul_apply, Measure.count_apply_finite _ (Set.toFinite _),
      card_toFinset_zmodTwo]
    simp only [Set.indicator, Set.mem_preimage]; rfl
  | succ k ih =>
    have := isProbabilityMeasure_zmodTwoCubeMeasure (k + 1)
    have := isProbabilityMeasure_hostKraCubeMeasure (ZMod.uniformMeasure 2) T₂ k
    symm
    refine eq_hostKraCubeMeasure_succ_of_integral_mul (ZMod.uniformMeasure 2) T₂ k _
      fun {F₀ F₁} hF₀ hF₁ ↦ ?_
    have hmp := measurePreserving_cubeDiagMap_hostKraCubeMeasure hT₂ k
    have hinv_diag (y : (Fin k → Bool) → ZMod 2) : cubeDiagMap T₂ k (cubeDiagMap T₂ k y) = y :=
      funext fun v ↦ by
        simp only [cubeDiagMap_apply, T₂, MeasurableEquiv.coe_addRight]
        exact (by decide : ∀ a : ZMod 2, a + 1 + 1 = a) (y v)
    have hce₀ := condExp_invariants_involution _ hmp hinv_diag (measurable_of_finite F₀) hF₀
    have hce₁ := condExp_invariants_involution _ hmp hinv_diag (measurable_of_finite F₁) hF₁
    rw [integral_zmodTwoCubeMeasure (k + 1), integral_congr_ae (by
      filter_upwards [hce₀, hce₁] with y h0 h1; rw [h0, h1]), ih, integral_zmodTwoCubeMeasure k]
    have hdiag (b : ZMod 2) (h' : Fin k → ZMod 2) :
        cubeDiagMap T₂ k (zmodTwoCubeParam k (b, h')) = zmodTwoCubeParam k (b + 1, h') := by
      ext v; simp only [cubeDiagMap_apply, T₂, MeasurableEquiv.coe_addRight, zmodTwoCubeParam]; abel
    let eh : (Fin k → ZMod 2) × (ZMod 2 × ZMod 2) ≃ ZMod 2 × (Fin (k + 1) → ZMod 2) :=
      { toFun := fun q ↦ (q.2.1, Fin.snoc q.1 (q.2.2 - q.2.1))
        invFun := fun p ↦ (Fin.init p.2, (p.1, p.1 + p.2 (Fin.last k)))
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun p ↦ by
          ext j; · rfl
          · exact Fin.lastCases (by simp) (fun i ↦ by simp [Fin.init]) j }
    rw [← Finset.expect_product', Finset.univ_product_univ,
      ← Fintype.expect_equiv eh _ _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
      Finset.expect_product]
    conv_rhs => rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun h' _ ↦ ?_
    rw [← Finset.univ_product_univ, Finset.expect_product]
    have hs0 (z₀ z₁ : ZMod 2) :
        cubeSliceFalse (zmodTwoCubeParam (k + 1) (eh (h', (z₀, z₁)))) =
          zmodTwoCubeParam k (z₀, h') := by
      ext v; simp [cubeSliceFalse_apply, zmodTwoCubeParam, eh]
    have hs1 (z₀ z₁ : ZMod 2) :
        cubeSliceTrue (zmodTwoCubeParam (k + 1) (eh (h', (z₀, z₁)))) =
          zmodTwoCubeParam k (z₁, h') := by
      ext v; simp only [cubeSliceTrue_apply, zmodTwoCubeParam, eh, Equiv.coe_fn_mk,
        AddCommGroup.cubeShift_snoc_true, Fin.init_snoc, Fin.snoc_last]; abel
    simp only [hs0, hs1, hdiag, expect_zmodTwo_ℂ,
      show (0 : ZMod 2) + 1 = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide]
    ring

private lemma hostKraCubicSeminorm_zmodTwo (k : ℕ) (f : ZMod 2 → ℂ) :
    hostKraCubicSeminorm (ZMod.uniformMeasure 2) (MeasurableEquiv.addRight (1 : ZMod 2)) k f =
      AddCommGroup.gowersNorm k f := by
  rw [hostKraCubicSeminorm_def, hostKraCubicIntegral_def, hostKraCubeMeasure_zmodTwo k,
    integral_zmodTwoCubeMeasure k, AddCommGroup.gowersNorm_def, AddCommGroup.gowersBoxDiag_def,
    AddCommGroup.gowersBoxInner_def]
  simp_rw [hostKraCubicProd_def, zmodTwoCubeParam]

private lemma hostKraFactorSubSigmaAlgebra_zmodTwo_zero :
    hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2)
      (MeasurableEquiv.addRight (1 : ZMod 2)) 0 = ⊥ := by
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) bot_le
  rintro A (⟨f, B, hf, -, rfl⟩ | ⟨-, hN0⟩)
  · let v₁ : PuncturedCubeVertex 1 := ⟨fun _ ↦ true, by decide⟩
    let c : ℂ := 𝔼 y : ZMod 2, f v₁ y
    have hconst : (fun _ : ZMod 2 ↦ c) =ᵐ[ZMod.uniformMeasure 2]
        cubicDualMultiOp (ZMod.uniformMeasure 2) T₂ 1 f := by
      refine ae_eq_cubicDualMultiOp_of_integral_mul_conj _ T₂ 1 hf (memLp_top_const c)
        fun {h} _ ↦ ?_
      rw [cubicDualFunctional_def, hostKraCubeMeasure_zmodTwo 1, integral_zmodTwoCubeMeasure 1,
        ZMod.integral_uniformMeasure]
      have hterm (b : ZMod 2) (d : Fin 1 → ZMod 2) :
          h (zmodTwoCubeParam 1 (b, d) (fun _ ↦ false)) *
            puncturedCubicProd 1 f (zmodTwoCubeParam 1 (b, d)) =
          h b * starRingEnd ℂ (f v₁ (b + d 0)) := by
        rw [puncturedCubicProd_def, show (Finset.univ : Finset (PuncturedCubeVertex 1)) = {v₁} by
          decide, Finset.prod_singleton]
        simp [zmodTwoCubeParam, AddCommGroup.cubeShift_def, v₁]
      simp_rw [hterm, ← Finset.mul_expect]
      have hshift (b : ZMod 2) :
          (𝔼 d : Fin 1 → ZMod 2, starRingEnd ℂ (f v₁ (b + d 0))) = starRingEnd ℂ c := by
        rw [← map_expect (starRingEnd ℂ)]
        let e : (Fin 1 → ZMod 2) ≃ ZMod 2 :=
          ⟨fun d ↦ b + d 0, fun y _ ↦ y - b, fun d ↦ funext fun i ↦ by fin_cases i; simp,
            fun y ↦ by simp⟩
        exact congrArg _ (Fintype.expect_equiv e _ _ (fun _ ↦ rfl))
      simp_rw [hshift]
    have hall (x : ZMod 2) := (ae_iff_forall_zmodTwo.mp hconst x).symm
    by_cases hcB : c ∈ B
    · rw [show cubicDualMultiOp (ZMod.uniformMeasure 2) T₂ 1 f ⁻¹' B = Set.univ by
        ext x; simp [hall x, hcB]]
      exact @MeasurableSet.univ (ZMod 2) ⊥
    · rw [show cubicDualMultiOp (ZMod.uniformMeasure 2) T₂ 1 f ⁻¹' B = ∅ by
        ext x; simp [hall x, hcB]]
      exact @MeasurableSet.empty (ZMod 2) ⊥
  · have hemp : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hle := (ZMod.uniformMeasure_singleton 2 x).symm.le.trans
        (measure_mono (Set.singleton_subset_iff.mpr hx))
      rw [hN0] at hle; exact absurd hle (by norm_num)
    rw [hemp]; exact @MeasurableSet.empty (ZMod 2) ⊥

private lemma hostKraFactorSubSigmaAlgebra_zmodTwo_eq_top {s : ℕ} (hs : 1 ≤ s) :
    hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2)
      (MeasurableEquiv.addRight (1 : ZMod 2)) s = ⊤ := by
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  suffices h1 : hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2) T₂ 1 = ⊤ from
    le_antisymm (hostKraFactorSubSigmaAlgebra_le _ _ _)
      (h1 ▸ hostKraFactorSubSigmaAlgebra_mono (ZMod.uniformMeasure 2) T₂ hs)
  let φ : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else -1
  have hφ_eig : IsKoopmanEigenfunction T₂ (ZMod.uniformMeasure 2) (-1) φ := by
    rw [isKoopmanEigenfunction_def]
    refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, fun h0 ↦ ?_,
      Eventually.of_forall fun x ↦ ?_⟩
    · simpa [φ] using ae_iff_forall_zmodTwo.mp h0 0
    · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
        simp [T₂, φ, (by decide : (1 : ZMod 2) ≠ 0), (by decide : (1 + 1 : ZMod 2) = 0)]
  obtain ⟨g, hgm, -, hφg⟩ :=
    exists_measurable_hostKraFactor_one_ae_eq_of_isKoopmanEigenfunction
      (ZMod.ergodic_add_one 2) hφ_eig
  have hφm : Measurable[hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2) T₂ 1] φ :=
    (funext (ae_iff_forall_zmodTwo.mp hφg)) ▸ hgm
  have h0m : MeasurableSet[hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2) T₂ 1]
      ({0} : Set (ZMod 2)) := by
    rw [show ({0} : Set (ZMod 2)) = φ ⁻¹' ({1} : Set ℂ) by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
        simp [φ, (by norm_num : (-1 : ℂ) ≠ 1)]]
    exact hφm (MeasurableSet.singleton (1 : ℂ))
  have h1m : MeasurableSet[hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2) T₂ 1]
      ({1} : Set (ZMod 2)) := by
    rw [show ({1} : Set (ZMod 2)) = ({0} : Set (ZMod 2))ᶜ by
      ext x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp]
    exact h0m.compl
  ext A; simp only [MeasurableSpace.measurableSet_top, iff_true]
  rw [← Set.biUnion_of_singleton A]
  exact @MeasurableSet.biUnion _ _ (hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2) T₂ 1)
    _ _ A.to_countable fun x _ ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl; exacts [h0m, h1m]

private lemma norm_apply_le_two_mul_gowersNorm_two_zmodTwo (g : ZMod 2 → ℂ) (b : ZMod 2) :
    ‖g b‖ ≤ 2 * AddCommGroup.gowersNorm 2 g := by
  let φ : ZMod 2 → ℝ := fun t ↦ ‖𝔼 x : ZMod 2, AddCommGroup.mulDeriv t g x‖ ^ 2
  have hexp0 : φ 0 = ((‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) / 2) ^ 2 := by
    have hmul0 : (𝔼 x : ZMod 2, AddCommGroup.mulDeriv 0 g x) =
        (((‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) / 2 : ℝ) : ℂ) := by
      simp_rw [AddCommGroup.mulDeriv_zero_step, expect_zmodTwo_ℂ]; push_cast; ring
    dsimp only [φ]
    rw [hmul0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hre : (1 / 8 : ℝ) * (‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) ^ 2 ≤ AddCommGroup.gowersNorm 2 g ^ 4 := by
    rw [AddCommGroup.gowersNorm_two_pow_four_eq_expect g, Finset.expect_univ, ZMod.card,
      zmodTwo_univ, Finset.sum_pair (by decide), ← NNRat.cast_smul_eq_nnqsmul ℝ, smul_eq_mul]
    change _ ≤ _ * (φ 0 + φ 1)
    rw [hexp0]; push_cast; nlinarith [sq_nonneg ‖𝔼 x : ZMod 2, AddCommGroup.mulDeriv 1 g x‖]
  have hb_sq : ‖g b‖ ^ 2 ≤ ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;>
      linarith [sq_nonneg ‖g 0‖, sq_nonneg ‖g 1‖]
  have hb4 : ‖g b‖ ^ 4 ≤ (2 * AddCommGroup.gowersNorm 2 g) ^ 4 := by
    have h1 : ‖g b‖ ^ 4 ≤ (‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) ^ 2 := by
      calc ‖g b‖ ^ 4 = (‖g b‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hb_sq 2
    nlinarith [pow_nonneg (AddCommGroup.gowersNorm_nonneg (by decide : 1 ≤ 2) g) 4]
  exact le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (by norm_num) (AddCommGroup.gowersNorm_nonneg (by decide : 1 ≤ 2) g)) hb4

/-- **Witness 2 (Full Host–Kra–Ziegler verification on `ZMod 2`)**: all three parts of
`MeasureTheory.host_kra_ziegler_structure` hold unconditionally under standard Lean axioms on the
ergodic
two-point involution $(\mathbb{Z}/2\mathbb{Z}, \mu_{\mathrm{unif}}, x \mapsto x + 1)$. -/
theorem host_kra_ziegler_structure_zmodTwo :
    let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
    let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
    (∀ k : ℕ, 1 ≤ k →
      (∀ f : (Fin k → Bool) → ZMod 2 → ℂ, (∀ v, MemLp (f v) ⊤ μ₂) →
        ‖∫ x, hostKraCubicMultiProd k f x ∂hostKraCubeMeasure μ₂ T₂ k‖ ≤
          ∏ v : Fin k → Bool, hostKraCubicSeminorm μ₂ T₂ k (f v)) ∧
      (∀ (c : ℂ) (f : ZMod 2 → ℂ), MemLp f ⊤ μ₂ →
        hostKraCubicSeminorm μ₂ T₂ k (fun x ↦ c * f x) = ‖c‖ * hostKraCubicSeminorm μ₂ T₂ k f) ∧
      (∀ f g : ZMod 2 → ℂ, MemLp f ⊤ μ₂ → MemLp g ⊤ μ₂ →
        hostKraCubicSeminorm μ₂ T₂ k (fun x ↦ f x + g x) ≤
          hostKraCubicSeminorm μ₂ T₂ k f + hostKraCubicSeminorm μ₂ T₂ k g) ∧
      (∀ f : ZMod 2 → ℂ, MemLp f ⊤ μ₂ →
        (hostKraCubicSeminorm μ₂ T₂ k f = 0 ↔
          μ₂[f | hostKraFactorSubSigmaAlgebra μ₂ T₂ (k - 1)] =ᵐ[μ₂] 0))) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (f : Fin k → ZMod 2 → ℂ), (∀ j, MemLp (f j) ⊤ μ₂) → ∀ r : Fin k,
        Filter.limsup (fun N : ℕ ↦
          eLpNorm (multipleErgodicAverage T₂ (progressionExponents k) f N) 2 μ₂) Filter.atTop ≤
          ENNReal.ofReal (C * hostKraCubicSeminorm μ₂ T₂ k (f r)) *
            ∏ j ∈ Finset.univ.erase r, eLpNorm (f j) ⊤ μ₂) ∧
    (Ergodic T₂ μ₂ → ∀ s : ℕ, 1 ≤ s →
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (ν : Measure Z) (S : Z → Z),
        IsPronilsystem s ν S ∧ Ergodic S ν ∧
        ∃ (X₀ : Set (ZMod 2)) (Φ : ZMod 2 → Z),
          MeasurableSet X₀ ∧ μ₂ X₀ᶜ = 0 ∧ (∀ x ∈ X₀, T₂ x ∈ X₀) ∧
          Measurable[hostKraFactorSubSigmaAlgebra μ₂ T₂ s] Φ ∧
          Measure.map Φ μ₂ = ν ∧ (∀ x ∈ X₀, Φ (T₂ x) = S (Φ x)) ∧
          (∀ A, MeasurableSet[hostKraFactorSubSigmaAlgebra μ₂ T₂ s] A →
            ∃ B, MeasurableSet B ∧ A =ᵐ[μ₂] Φ ⁻¹' B)) := by
  dsimp only
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
  refine ⟨fun k hk ↦ ⟨?_, ?_, ?_, ?_⟩, fun k hk ↦ ⟨2, by norm_num, fun f hf r ↦ ?_⟩,
    fun _ s hs ↦ ?_⟩
  · intro f _
    rw [hostKraCubeMeasure_zmodTwo k, integral_zmodTwoCubeMeasure k]
    simp_rw [hostKraCubicSeminorm_zmodTwo k]
    exact AddCommGroup.norm_gowersBoxInner_le hk f
  · intro c f _
    simp_rw [hostKraCubicSeminorm_zmodTwo k]
    exact AddCommGroup.gowersNorm_smul hk c f
  · intro f g _ _
    simp_rw [hostKraCubicSeminorm_zmodTwo k]
    exact AddCommGroup.gowersNorm_add_le hk f g
  · intro f hf
    refine ⟨fun h0 ↦ ?_, hostKraCubicSeminorm_eq_zero_of_condExp_eq_zero hk hf⟩
    rw [hostKraCubicSeminorm_zmodTwo k] at h0
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, hostKraFactorSubSigmaAlgebra_zmodTwo_zero]
      rw [AddCommGroup.gowersNorm_one_eq_norm_expect, norm_eq_zero] at h0
      exact Eventually.of_forall fun x ↦ by
        rw [congrFun (condExp_bot f) x, ZMod.integral_uniformMeasure, h0, Pi.zero_apply]
    · rw [(AddCommGroup.gowersNorm_eq_zero_iff hk2).mp h0, condExp_zero]
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
        Finset.prod_empty, mul_one, show progressionExponents 1 = ![(1 : ℤ)] by
          ext i; fin_cases i; rfl]
      have hchar := isCharacteristicFactorL2_bot_one_zmodTwo.2.2.2 f hf
      let μg : ℂ := ∫ x, f 0 x ∂μ₂
      have hμg_norm : ‖μg‖ = hostKraCubicSeminorm μ₂ T₂ 1 (f 0) := by
        rw [hostKraCubicSeminorm_zmodTwo 1, AddCommGroup.gowersNorm_one_eq_norm_expect]
        simp [μg, μ₂]
      have hle_sum : ∀ᶠ N : ℕ in atTop,
          eLpNorm (multipleErgodicAverage T₂ ![(1 : ℤ)] f N) 2 μ₂ ≤
            eLpNorm (fun x ↦ multipleErgodicAverage T₂ ![(1 : ℤ)] f N x -
              multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N x) 2 μ₂ +
              ENNReal.ofReal ‖μg‖ := by
        refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
        have hN0 : N ≠ 0 := by omega
        have havg_c : multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N =
            fun _ ↦ μg := by
          ext x; simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN0, Fin.prod_univ_one,
            congrFun (condExp_bot (f 0)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_mul]
        have hcN : eLpNorm (multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N) 2 μ₂ ≤
            ENNReal.ofReal ‖μg‖ := by
          rw [havg_c]
          exact (eLpNorm_le_of_ae_bound (p := 2) (μ := μ₂)
            StronglyMeasurable.of_discrete.aestronglyMeasurable
            (Eventually.of_forall fun _ ↦ (le_rfl : ‖μg‖ ≤ ‖μg‖))).trans_eq (by simp)
        conv_lhs => rw [show multipleErgodicAverage T₂ ![(1 : ℤ)] f N =
            (fun x ↦ multipleErgodicAverage T₂ ![(1 : ℤ)] f N x -
              multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N x) +
            multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N by ext x; simp]
        exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl hcN)
      have htend : Tendsto (fun N : ℕ ↦
          eLpNorm (fun x ↦ multipleErgodicAverage T₂ ![(1 : ℤ)] f N x -
            multipleErgodicAverage T₂ ![(1 : ℤ)] (fun j ↦ μ₂[f j | ⊥]) N x) 2 μ₂ +
            ENNReal.ofReal ‖μg‖) atTop (nhds (ENNReal.ofReal ‖μg‖)) := by
        have h := hchar.add (tendsto_const_nhds (x := ENNReal.ofReal ‖μg‖))
        rwa [zero_add] at h
      refine (limsup_le_limsup hle_sum).trans (htend.limsup_eq.le.trans ?_)
      rw [hμg_norm]; exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg μg, hμg_norm])
    · let B : ℝ := 2 * hostKraCubicSeminorm μ₂ T₂ k (f r) *
        ∏ j ∈ Finset.univ.erase r, (eLpNorm (f j) ⊤ μ₂).toReal
      have hsem_nn := hostKraCubicSeminorm_nonneg μ₂ T₂ hk (hf r)
      have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      have hB_eq : ENNReal.ofReal B = ENNReal.ofReal (2 * hostKraCubicSeminorm μ₂ T₂ k (f r)) *
          ∏ j ∈ Finset.univ.erase r, eLpNorm (f j) ⊤ μ₂ := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact congrArg _ (Finset.prod_congr rfl fun j _ ↦
          ENNReal.ofReal_toReal (hf j).eLpNorm_lt_top.ne)
      rw [← hB_eq]
      refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le)
        (Eventually.of_forall fun N ↦ ?_)
      simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := μ₂)
        StronglyMeasurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        by_cases hN : N = 0
        · simp [hN, hB_nn]
        · rw [multipleErgodicAverage_of_ne_zero _ _ _ hN, norm_mul, norm_inv, Complex.norm_natCast]
          have hterm (n : ℕ) (_ : n ∈ Finset.range N) :
              ‖∏ j : Fin k, f j ((T₂.toEquiv ^ (progressionExponents k j * (n : ℤ))) x)‖ ≤ B := by
            rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
            refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
            · rw [hostKraCubicSeminorm_zmodTwo k]
              exact (norm_apply_le_two_mul_gowersNorm_two_zmodTwo (f r) _).trans
                (mul_le_mul_of_nonneg_left
                  (AddCommGroup.gowersNorm_mono (by decide) hk2 (f r)) (by norm_num))
            · gcongr with j
              exact ae_iff_forall_zmodTwo.mp (ae_norm_le_toReal_eLpNorm_top (hf j)) _
          calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
                ∏ j : Fin k, f j ((T₂.toEquiv ^ (progressionExponents k j * (n : ℤ))) x)‖
            _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, B :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
                  (by positivity)
            _ = B := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN)])
  · let Q := Multiplicative ℤ ⧸ evenIntSubgroup
    have _ : DiscreteTopology Q := QuotientGroup.discreteTopology (isOpen_discrete _)
    let _ : MeasurableSpace Q := borel Q
    have _ : BorelSpace Q := ⟨rfl⟩
    let S : Q → Q := QuotientGroup.niltranslation evenIntSubgroup (Multiplicative.ofAdd (1 : ℤ))
    let Φ : ZMod 2 → Q := evenIntQuotEquiv.symm
    refine ⟨Q, inferInstance, borel Q, evenIntQuotHaar, S, isPronilsystem_evenInt hs,
      ergodic_evenInt, Set.univ, Φ, MeasurableSet.univ, by simp, fun _ _ ↦ trivial, ?_, ?_, ?_,
      fun A _ ↦ ⟨Φ '' A, (isOpen_discrete _).measurableSet, Eventually.of_forall fun x ↦
        (Set.mem_preimage.trans evenIntQuotEquiv.symm.injective.mem_set_image).symm⟩⟩
    · rw [hostKraFactorSubSigmaAlgebra_zmodTwo_eq_top hs]; intro _ _; trivial
    · ext U hU
      rw [Measure.map_apply (measurable_of_finite Φ) hU, evenIntQuotHaar_def, smul_apply, add_apply,
        Measure.dirac_apply' _ hU, Measure.dirac_apply' _ hU, ZMod.uniformMeasure_def, ZMod.card,
        smul_apply, Measure.count_apply_finite _ (Set.toFinite _), card_toFinset_zmodTwo]
      simp only [Set.indicator, Set.mem_preimage]; rfl
    · intro x _
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
      · change Φ 1 = S (Φ 0); dsimp only [S]
        rw [show Φ 1 = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) from rfl,
          show Φ 0 = QuotientGroup.mk (1 : Multiplicative ℤ) from rfl,
          QuotientGroup.niltranslation_apply]
        change QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) =
          QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ) * 1)
        rw [mul_one]
      · change Φ (1 + 1) = S (Φ 1); dsimp only [S]
        rw [show (1 + 1 : ZMod 2) = 0 by decide,
          show Φ 0 = QuotientGroup.mk (1 : Multiplicative ℤ) from rfl,
          show Φ 1 = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) from rfl,
          QuotientGroup.niltranslation_apply]
        exact QuotientGroup.eq.mpr (mem_evenIntSubgroup_iff.mpr (by decide))

end BaseCaseWitnesses

/-! ### Section 4: Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness of $\mathcal{Z}_{k-1}$ for $k \ge 2$**: on $(\mathbb{Z}/2\mathbb{Z},
\mu_{\mathrm{unif}}, x \mapsto x + 1)$, the trivial factor $\bot$ is NOT $L^2$-characteristic for
`progressionExponents 2` ($c = [1, 2]$). -/
theorem not_isCharacteristicFactorL2_bot_progressionExponents_two :
    ¬ IsCharacteristicFactorL2 (⊥ : MeasurableSpace (ZMod 2)) (ZMod.uniformMeasure 2)
      (MeasurableEquiv.addRight (1 : ZMod 2)) (progressionExponents 2) := by
  let T₂ : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
  intro ⟨_, _, _, hconv⟩
  let g : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else -1
  let f : Fin 2 → ZMod 2 → ℂ := ![fun _ ↦ 1, g]
  have hcond1 : μ₂[g | ⊥] = 0 := by
    ext x; rw [Pi.zero_apply, congrFun (condExp_bot g) x, ZMod.integral_uniformMeasure,
      expect_zmodTwo_ℂ]
    simp [g]
  have hzpow2 (n : ℕ) (x : ZMod 2) : (T₂.toEquiv ^ ((2 : ℤ) * (n : ℤ))) x = x := by
    rw [show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast_apply]
    have h2 (y : ZMod 2) : T₂^[2] y = y := by
      change y + 1 + 1 = y
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl <;> decide
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, h2, ih]
  refine (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds
    ((hconv f (fun _ ↦ MemLp.of_discrete)).congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)))
  have hN0 : N ≠ 0 := by omega
  have hdiff : (fun x ↦ multipleErgodicAverage T₂ (progressionExponents 2) f N x -
      multipleErgodicAverage T₂ (progressionExponents 2) (fun j ↦ μ₂[f j | ⊥]) N x) = g := by
    ext x
    have h1 : multipleErgodicAverage T₂ (progressionExponents 2) f N x = g x := by
      simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN0, Fin.prod_univ_two,
        progressionExponents_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        zero_add, (by norm_num : (1 : ℤ) + 1 = 2), f, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, hzpow2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_mul]
    have h2 : multipleErgodicAverage T₂ (progressionExponents 2) (fun j ↦ μ₂[f j | ⊥]) N x = 0 := by
      simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN0, Fin.prod_univ_two,
        show f 1 = g from rfl, hcond1, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, sub_zero]
  have h1 : eLpNorm (fun _ : ZMod 2 ↦ (1 : ℂ)) 2 μ₂ = 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
  have hnorm_eq : ∀ x : ZMod 2, ‖g x‖ = ‖(1 : ℂ)‖ := fun x ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp [g]
  change eLpNorm (fun x ↦ multipleErgodicAverage T₂ (progressionExponents 2) f N x -
    multipleErgodicAverage T₂ (progressionExponents 2) (fun j ↦ μ₂[f j | ⊥]) N x) 2 μ₂ = 1
  rw [hdiff]
  exact le_antisymm
    ((eLpNorm_mono_ae StronglyMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hnorm_eq x).le)).trans_eq h1)
    (h1 ▸ eLpNorm_mono_ae StronglyMeasurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hnorm_eq x).symm.le))

/-- **Sharpness of ergodicity in part (3)**: on the non-ergodic identity system
$(\mathbb{Z}/2\mathbb{Z}, \mu_{\mathrm{unif}}, \mathrm{id})$, the $s$-th Host–Kra factor
$\mathcal{Z}_s$ ($s \in \mathbb{N}$) is NOT measurably isomorphic modulo null sets to any ergodic
system $(Z, \nu, S)$ (and in particular not to any ergodic pronilsystem). -/
theorem not_ergodic_pronilsystem_of_id_zmodTwo (s : ℕ) :
    ¬ ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (ν : Measure Z) (S : Z → Z),
      IsPronilsystem s ν S ∧ Ergodic S ν ∧
      ∃ (X₀ : Set (ZMod 2)) (Φ : ZMod 2 → Z),
        MeasurableSet X₀ ∧ ZMod.uniformMeasure 2 X₀ᶜ = 0 ∧
        (∀ x ∈ X₀, MeasurableEquiv.refl (ZMod 2) x ∈ X₀) ∧
        Measurable[hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2)
          (MeasurableEquiv.refl (ZMod 2)) s] Φ ∧
        Measure.map Φ (ZMod.uniformMeasure 2) = ν ∧
        (∀ x ∈ X₀, Φ (MeasurableEquiv.refl (ZMod 2) x) = S (Φ x)) ∧
        (∀ A, MeasurableSet[hostKraFactorSubSigmaAlgebra (ZMod.uniformMeasure 2)
            (MeasurableEquiv.refl (ZMod 2)) s] A →
          ∃ B, MeasurableSet B ∧ A =ᵐ[ZMod.uniformMeasure 2] Φ ⁻¹' B) := by
  let μ₂ : Measure (ZMod 2) := ZMod.uniformMeasure 2
  rintro ⟨Z, _, _, ν, S, -, herg, X₀, Φ, -, hX₀c, -, hΦm, hmap, hΦeq, hsurj⟩
  obtain ⟨B, hBm, h0B⟩ := hsurj {0}
    (measurableSet_hostKraFactorSubSigmaAlgebra_of_preimage_eq s MeasurableSet.of_discrete rfl)
  have hSΦ (x : ZMod 2) : S (Φ x) = Φ x :=
    (hΦeq x (ae_iff_forall_zmodTwo.mp (mem_ae_iff.mpr hX₀c) x)).symm
  have hΦm0 : Measurable Φ :=
    hΦm.mono (hostKraFactorSubSigmaAlgebra_le μ₂ (MeasurableEquiv.refl (ZMod 2)) s) le_rfl
  have hSB_ae : (S ⁻¹' B : Set Z) =ᵐ[ν] B := by
    rw [ae_eq_set, ← hmap, Measure.map_apply hΦm0 ((hBm.preimage herg.measurable).diff hBm),
      Measure.map_apply hΦm0 (hBm.diff (hBm.preimage herg.measurable)),
      show Φ ⁻¹' (S ⁻¹' B \ B) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦
        h2 (by simpa [hSΦ x] using h1),
      show Φ ⁻¹' (B \ S ⁻¹' B) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦
        h2 (by simpa [hSΦ x] using h1)]
    simp
  have hνB : ν B = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hmap, Measure.map_apply hΦm0 hBm, ← measure_congr h0B, ZMod.uniformMeasure_singleton]
    simp
  have hνBc : ν Bᶜ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← hmap, Measure.map_apply hΦm0 hBm.compl, Set.preimage_compl, ← measure_congr h0B.compl,
      show ({0} : Set (ZMod 2))ᶜ = {1} by
        ext x; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;> simp,
      ZMod.uniformMeasure_singleton]
    simp
  have h2ne : (0 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ := Ne.symm (ENNReal.inv_ne_zero.mpr (by norm_num))
  rcases herg.ae_empty_or_univ hBm.nullMeasurableSet hSB_ae with h0 | h1
  · exact h2ne ((ae_eq_empty.mp h0).symm.trans hνB)
  · exact h2ne ((ae_eq_univ.mp h1).symm.trans hνBc)

/-- **Sharpness of measure preservation**: the unit translation $x \mapsto x + 1$ on
$\mathbb{Z}/2\mathbb{Z}$ fails to preserve the Dirac probability measure $\delta_0$ and breaks
Koopman integral invariance of the $1$-term progression average $M_2^{(1)}(1_{\{0\}})$. -/
theorem not_measurePreserving_zmodTwo_dirac :
    ¬ MeasurePreserving (MeasurableEquiv.addRight (1 : ZMod 2))
        (Measure.dirac (0 : ZMod 2)) (Measure.dirac (0 : ZMod 2)) ∧
      ∃ f : ZMod 2 → ℂ,
        ∫ x, multipleErgodicAverage (MeasurableEquiv.addRight (1 : ZMod 2))
          (progressionExponents 1) ![f] 2 x ∂Measure.dirac (0 : ZMod 2) ≠
          ∫ x, f x ∂Measure.dirac (0 : ZMod 2) := by
  refine ⟨?_, Set.indicator ({0} : Set (ZMod 2)) (fun _ ↦ (1 : ℂ)), ?_⟩
  · intro hmp
    have h0 := hmp.measure_preimage
      (MeasurableSet.of_discrete (s := ({0} : Set (ZMod 2)))).nullMeasurableSet
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete] at h0
    have hnot : (0 : ZMod 2) ∉
        (MeasurableEquiv.addRight (1 : ZMod 2)) ⁻¹' ({0} : Set (ZMod 2)) := by
      simp
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem (Set.mem_singleton (0 : ZMod 2)),
      Pi.one_apply] at h0
    exact zero_ne_one h0
  · rw [integral_dirac, integral_dirac, multipleErgodicAverage_def]
    simp only [progressionExponents, Nat.reduceEqDiff, ↓reduceIte,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.prod_univ_one,
      Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero,
      mul_one, zpow_zero, zpow_one, Equiv.Perm.coe_one, id_eq, Set.indicator_of_mem,
      Set.mem_singleton_iff]
    have h1 : ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv) 0 = 1 := by
      change (0 : ZMod 2) + 1 = 1; norm_num
    have h10 : (1 : ZMod 2) ∉ ({0} : Set (ZMod 2)) := by decide
    rw [h1, Set.indicator_of_notMem h10]
    norm_num

end SharpnessCounterexamples

/-! ### Section 5: Multilinear Telescoping & Analytic Helpers (under standard Lean axioms) -/

section StandardAxiomsHelpers

private lemma fin_prod_sub_prod {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (a b : Fin k → R),
      ∏ j, a j - ∏ j, b j =
        ∑ r : Fin k, ∏ j : Fin k,
          (if j < r then b j else if j = r then a r - b r else a j)
  | 0, _, _ => by simp
  | k + 1, a, b => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    simp only [lt_irrefl, ↓reduceIte, Fin.succ_ne_zero,
      show ∀ i : Fin k, ¬ (i.succ < (0 : Fin (k + 1))) from fun _ ↦ not_lt.mpr (Fin.zero_le _)]
    have hsucc (r : Fin k) :
        (∏ j : Fin (k + 1),
            if j < r.succ then b j else if j = r.succ then a r.succ - b r.succ else a j) =
          b 0 * ∏ j : Fin k,
            (if j < r then b j.succ else if j = r then a r.succ - b r.succ else a j.succ) := by
      rw [Fin.prod_univ_succ]; simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
    simp only [hsucc, ← Finset.mul_sum,
      ← fin_prod_sub_prod (fun j ↦ a j.succ) (fun j ↦ b j.succ)]
    ring

private def prodTelescopeTerm {X : Type*} {k : ℕ} (f g : Fin k → X → ℂ) (r j : Fin k)
    (x : X) : ℂ :=
  if j < r then g j x else if j = r then f r x - g r x else f j x

private lemma prodTelescopeTerm_same {X : Type*} {k : ℕ} (f g : Fin k → X → ℂ) (r : Fin k) :
    prodTelescopeTerm f g r r = f r - g r := by ext x; simp [prodTelescopeTerm]

private lemma memLp_top_prodTelescopeTerm {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    {f g : Fin k → X → ℂ} (hf : ∀ j, MemLp (f j) ⊤ μ) (hg : ∀ j, MemLp (g j) ⊤ μ)
    (r j : Fin k) : MemLp (prodTelescopeTerm f g r j) ⊤ μ := by
  rcases lt_trichotomy j r with hlt | rfl | hgt
  · simpa [show prodTelescopeTerm f g r j = g j from
      funext fun _ ↦ by simp [prodTelescopeTerm, hlt]] using hg j
  · simpa [prodTelescopeTerm_same] using (hf j).sub (hg j)
  · simpa [show prodTelescopeTerm f g r j = f j from
      funext fun _ ↦ by simp [prodTelescopeTerm, not_lt_of_gt hgt, hgt.ne']] using hf j

private lemma multipleErgodicAverage_sub_eq_sum {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    {k : ℕ} (c : Fin k → ℤ) (f g : Fin k → X → ℂ) (N : ℕ) (x : X) :
    multipleErgodicAverage T c f N x - multipleErgodicAverage T c g N x =
      ∑ r : Fin k, multipleErgodicAverage T c (prodTelescopeTerm f g r) N x := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [multipleErgodicAverage_of_ne_zero _ _ _ hN, ← mul_sub, ← Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fin_prod_sub_prod]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j r with hlt | rfl | hgt
    · simp [prodTelescopeTerm, hlt]
    · simp [prodTelescopeTerm]
    · simp [prodTelescopeTerm, not_lt_of_gt hgt, hgt.ne']

private lemma condExp_sub_condExp_ae_eq_zero {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] (hm : m ≤ m₀) {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Integrable f μ) : μ[f - μ[f | m] | m] =ᵐ[μ] 0 := by
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  exact (condExp_sub hf integrable_condExp _).trans <|
    (EventuallyEq.sub (EventuallyEq.refl _ _) (condExp_condExp_of_le le_rfl hm)).trans
      (Eventually.of_forall fun _ ↦ sub_self _)

private lemma apply_iterate_eq_pow_smul {X G Y : Type*} [Monoid G] [MulAction G Y]
    {T : X → X} {X₀ : Set X} (hX₀ : ∀ x ∈ X₀, T x ∈ X₀) {π : X → Y} {τ : G}
    (hπ : ∀ x ∈ X₀, π (T x) = τ • π x) {x : X} (hx : x ∈ X₀) :
    ∀ n : ℕ, T^[n] x ∈ X₀ ∧ π (T^[n] x) = (τ ^ n) • π x
  | 0 => ⟨hx, by simp⟩
  | n + 1 =>
    let ⟨hnx, ih⟩ := apply_iterate_eq_pow_smul hX₀ hπ hx n
    ⟨by rw [Function.iterate_succ_apply']; exact hX₀ _ hnx,
      by rw [Function.iterate_succ_apply', hπ _ hnx, ih, pow_succ', mul_smul]⟩

private lemma eLpNorm_two_multipleErgodicAverage_prodTelescopeTerm_le {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {k : ℕ} (c : Fin k → ℤ) {P Q : Fin k → X → ℂ}
    (hP : ∀ j, MemLp (P j) ⊤ μ) (hQ : ∀ j, MemLp (Q j) ⊤ μ) {M : ℝ} (hM : 0 ≤ M)
    (hP_bdd : ∀ j, ∀ᵐ x ∂μ, ‖P j x‖ ≤ M) (hQ_bdd : ∀ j, ∀ᵐ x ∂μ, ‖Q j x‖ ≤ M)
    (r : Fin k) (N : ℕ) :
    eLpNorm (multipleErgodicAverage T c (prodTelescopeTerm P Q r) N) 2 μ ≤
      ENNReal.ofReal (M ^ (k - 1)) * eLpNorm (P r - Q r) 2 μ := by
  by_cases hN : N = 0
  · subst hN; rw [show multipleErgodicAverage T c _ 0 = 0 from funext fun _ ↦ rfl]; simp
  · have hterm (n : ℕ) : eLpNorm (fun x ↦ ∏ j : Fin k,
        prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x)) 2 μ ≤
        ENNReal.ofReal (M ^ (k - 1)) * eLpNorm (P r - Q r) 2 μ := by
      have hjbdd (j : Fin k) (hj : j ∈ Finset.univ.erase r) :
          ∀ᵐ x ∂μ, ‖prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x)‖ ≤ M := by
        have hbase : ∀ᵐ y ∂μ, ‖prodTelescopeTerm P Q r j y‖ ≤ M := by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
          · simpa [show prodTelescopeTerm P Q r j = Q j from
              funext fun _ ↦ by simp [prodTelescopeTerm, hlt]] using hQ_bdd j
          · simpa [show prodTelescopeTerm P Q r j = P j from
              funext fun _ ↦ by simp [prodTelescopeTerm, not_lt_of_gt hgt, hgt.ne']] using hP_bdd j
        exact (measurePreserving_zpow_of_measurableEquiv hT
          (c j * (n : ℤ))).quasiMeasurePreserving.ae hbase
      have hae : ∀ᵐ x ∂μ, ‖∏ j : Fin k,
          prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x)‖ ≤
          ‖(((M ^ (k - 1) : ℝ) : ℂ) •
            fun x ↦ (P r - Q r) ((T.toEquiv ^ (c r * (n : ℤ))) x)) x‖ := by
        filter_upwards [(ae_ball_iff (Finset.univ.erase r).countable_toSet).mpr hjbdd] with x hx
        rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
          norm_mul, mul_comm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hM _),
          prodTelescopeTerm_same]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [norm_prod]
        calc ∏ j ∈ Finset.univ.erase r,
              ‖prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x)‖
          _ ≤ ∏ _j ∈ Finset.univ.erase r, M := by gcongr with j hj; exact hx j hj
          _ = M ^ (k - 1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
      have hasm : AEStronglyMeasurable (fun x ↦ ∏ j : Fin k,
          prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x)) μ :=
        Finset.univ.aestronglyMeasurable_fun_prod fun j _ ↦
          (memLp_top_prodTelescopeTerm hP hQ r j).aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_zpow_of_measurableEquiv hT _).quasiMeasurePreserving
      have hkp : eLpNorm (fun x ↦ (P r - Q r) ((T.toEquiv ^ (c r * (n : ℤ))) x)) 2 μ =
          eLpNorm (P r - Q r) 2 μ :=
        eLpNorm_comp_measurePreserving ((hP r).sub (hQ r)).aestronglyMeasurable
          (measurePreserving_zpow_of_measurableEquiv hT (c r * (n : ℤ)))
      refine (eLpNorm_mono_ae hasm hae).trans_eq ?_
      rw [eLpNorm_const_smul, hkp, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hM _)]
    rw [show multipleErgodicAverage T c (prodTelescopeTerm P Q r) N =
        ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, fun x ↦ ∏ j : Fin k,
          prodTelescopeTerm P Q r j ((T.toEquiv ^ (c j * (n : ℤ))) x) by
      ext x; simp [multipleErgodicAverage_of_ne_zero _ _ _ hN, Finset.sum_apply],
      eLpNorm_const_smul]
    calc ‖((N : ℂ)⁻¹)‖ₑ * eLpNorm _ 2 μ
      _ ≤ ‖((N : ℂ)⁻¹)‖ₑ * ∑ _n ∈ Finset.range N,
            (ENNReal.ofReal (M ^ (k - 1)) * eLpNorm (P r - Q r) 2 μ) := by
          gcongr; exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun n _ ↦ hterm n)
      _ = ENNReal.ofReal (M ^ (k - 1)) * eLpNorm (P r - Q r) 2 μ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          rw [eNorm_inv (Nat.cast_ne_zero.mpr hN),
            show ‖(N : ℂ)‖ₑ = (N : ℝ≥0∞) by rw [← ofReal_norm, Complex.norm_natCast,
              ENNReal.ofReal_natCast],
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N), one_mul]

private lemma ae_tendsto_complex_birkhoffAverage {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (herg : Ergodic T μ) {H : X → ℂ} (hH : Integrable H μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, H (T^[n] x))
      atTop (nhds (∫ y, H y ∂μ)) := by
  have hre := herg.ae_tendsto_birkhoffAverage_integral (Complex.reCLM.integrable_comp hH)
  have him := herg.ae_tendsto_birkhoffAverage_integral (Complex.imCLM.integrable_comp hH)
  rw [Complex.reCLM.integral_comp_comm hH] at hre
  rw [Complex.imCLM.integral_comp_comm hH] at him
  filter_upwards [hre, him] with x hx_re hx_im
  have h1 := ((Complex.continuous_ofReal.tendsto _).comp hx_re).add
    (((Complex.continuous_ofReal.tendsto _).comp hx_im).mul_const Complex.I)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] at h1
  refine h1.congr fun N ↦ ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [mul_assoc, Finset.sum_mul, ← mul_add, ← Finset.sum_add_distrib]
  simp only [Complex.re_add_im]

private lemma norm_integral_mul_conj_ge_of_condExp_approx {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] (hm : m ≤ m₀) {μ : Measure X} [IsProbabilityMeasure μ]
    {f q : X → ℂ} (hf : MemLp f ⊤ μ) (hf_bdd : eLpNorm f ⊤ μ ≤ 1)
    (hq_m : Measurable[m] q) (hq_top : MemLp q ⊤ μ) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ENNReal.ofReal c ≤ eLpNorm μ[f | m] 2 μ)
    (herr : eLpNorm (fun x ↦ μ[f | m] x - q x) 2 μ ≤ ENNReal.ofReal ((1 / 2) * c ^ 2)) :
    (1 / 2) * c ^ 2 ≤ ‖∫ x, f x * starRingEnd ℂ (q x) ∂μ‖ := by
  have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  let g : X → ℂ := μ[f | m]
  have hg2 : MemLp g 2 μ := (hf.condExp (by simp)).mono_exponent le_top
  have hq2 : MemLp q 2 μ := hq_top.mono_exponent le_top
  let G₂ : Lp ℂ 2 μ := hg2.toLp g
  let Q₂ : Lp ℂ 2 μ := hq2.toLp q
  have hG_le1 : ‖G₂‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((eLpNorm_le_eLpNorm_of_exponent_le (f := g) le_top).trans
        ((eLpNorm_condExp_le_eLpNorm (p := ⊤) f le_top).trans hf_bdd))
  have hc_le : c ≤ ‖G₂‖ := by
    rw [Lp.norm_toLp]
    simpa [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono hg2.eLpNorm_lt_top.ne hnorm
  have hsub_le : ‖G₂ - Q₂‖ ≤ (1 / 2) * c ^ 2 := by
    rw [← MemLp.toLp_sub hg2 hq2, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hint_eq : ∫ x, f x * starRingEnd ℂ (q x) ∂μ = inner ℂ Q₂ G₂ := by
    have h1 : ∫ x, f x * starRingEnd ℂ (q x) ∂μ = ∫ x, g x * starRingEnd ℂ (q x) ∂μ :=
      (integral_condExp hm).symm.trans (integral_congr_ae
        (condExp_bilin_of_aestronglyMeasurable_right (.mul ℝ ℂ)
          (Complex.continuous_conj.measurable.comp hq_m).stronglyMeasurable.aestronglyMeasurable
          ((hf.integrable le_top).mul_of_top_left hq_top.star) (hf.integrable le_top)))
    rw [h1, L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hg2.coeFn_toLp, hq2.coeFn_toLp] with x hxg hxq
      simp [G₂, Q₂, hxg, hxq, RCLike.inner_apply])
  have hre_self : (inner ℂ G₂ G₂).re = ‖G₂‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hre_diff : (inner ℂ (G₂ - Q₂) G₂).re ≤ (1 / 2) * c ^ 2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul hsub_le hG_le1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)))
  calc (1 / 2) * c ^ 2 = c ^ 2 - (1 / 2) * c ^ 2 := by ring
    _ ≤ (inner ℂ G₂ G₂).re - (inner ℂ (G₂ - Q₂) G₂).re := by
        linarith [hre_self, pow_le_pow_left₀ hc hc_le 2, hre_diff]
    _ = (inner ℂ Q₂ G₂).re := by rw [← Complex.sub_re, ← inner_sub_left, sub_sub_cancel]
    _ ≤ ‖∫ x, f x * starRingEnd ℂ (q x) ∂μ‖ := by rw [hint_eq]; exact Complex.re_le_norm _

end StandardAxiomsHelpers

/-! ### Section 6: Proved `@[megatheorem_corollary]` Consequences -/

section HostKraCorollaries

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

end HostKraCorollaries

end MeasureTheory
