module

public import PaperLib.Analysis.OperatorSpace.POVM
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Topology.Instances.Rat

/-!
# Farenick–Plosker–Smith Matrix Integrals and Finite-Dimensional Quantum Measures

Matrix-valued continuous functional calculus square-root order on `CStarMatrix ι ι ℂ`, the
Farenick–Plosker–Smith matrix Radon–Nikodym density `dν/dμ` and operator-valued integral
`QuantumProbMeasure.fpsIntegral` for `C(X, CStarMatrix ι ι ℂ)`, tensor amplification
`QuantumProbMeasure.prodId`, and a concrete 2-point qubit witness `qubitBoolQPM` on `Bool`.

Re-exports `PaperLib.Analysis.OperatorSpace.POVM` publicly.

## Main declarations

- `MeasureTheory.QuantumProbMeasure.instNonUnitalIsometricCFCRealCStarMatrix`,
  `MeasureTheory.QuantumProbMeasure.instContinuousSqrtCStarMatrix`: scoped real isometric CFC and
  continuous square-root order on `CStarMatrix ι ι ℂ`.
- `MeasureTheory.QuantumProbMeasure.inducedProbMeasure`, `diag_le_smul_inducedProbMeasure`,
  `diag_absolutelyContinuous_inducedProbMeasure`: trace-normalized dominating measure `μ`.
- `MeasureTheory.QuantumProbMeasure.matrixRadonNikodym`, `setIntegral_matrixRadonNikodym`,
  `matrixRadonNikodym_nonneg_ae`, `norm_matrixRadonNikodym_le_ae`: matrix Radon–Nikodym density
  `dν/dμ` with uniform bound `‖dν/dμ‖ ≤ |ι|`.
- `MeasureTheory.QuantumProbMeasure.fpsIntegral`, `fpsIntegralCP`,
  `norm_fpsIntegral_le`, `fpsIntegral_scalar`: matrix-valued operator integral as a unital CP map.
- `MeasureTheory.QuantumProbMeasure.tensorIdLeft`, `prodId`, `inducedProbMeasure_prodId`,
  `fpsIntegral_prodId_tensor_one`: tensor amplification `I_n ⊗ ω` and matrix-entry formula.
- `MeasureTheory.QuantumProbMeasure.qubitBoolQPM`: concrete non-projective qubit witness on `Bool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Function Topology
open scoped InnerProduct InnerProductSpace ENNReal NNReal CStarAlgebra ComplexOrder MatrixOrder

/-! ### Part 3: Farenick–Plosker–Smith Matrix-Valued Operator Integral -/

namespace MeasureTheory
namespace QuantumProbMeasure

section ContinuousSqrt

variable {ι : Type*} [Fintype ι]

/-- Compatibility of entrywise `ℝ`- and `ℂ`-scalar multiplications on `CStarMatrix ι ι ℂ`. -/
scoped instance instIsScalarTowerRealComplexCStarMatrix :
    IsScalarTower ℝ ℂ (CStarMatrix ι ι ℂ) where
  smul_assoc r c M := by ext i j; simp [Complex.real_smul, mul_assoc]

/-- Real isometric continuous functional calculus for self-adjoint `CStarMatrix ι ι ℂ`. -/
scoped instance instNonUnitalIsometricCFCRealCStarMatrix :
    NonUnitalIsometricContinuousFunctionalCalculus ℝ (CStarMatrix ι ι ℂ) IsSelfAdjoint :=
  QuasispectrumRestricts.isometric_cfc Complex.reCLM Complex.isometry_ofReal (.zero _)
    fun _ ↦ isSelfAdjoint_iff_isStarNormal_and_quasispectrumRestricts

/-- Continuous square-root witness on `CStarMatrix ι ι ℂ` via `CFC.sqrt`, yielding
`StarOrderedRing C(X, CStarMatrix ι ι ℂ)` consistent with the pointwise order. -/
scoped instance instContinuousSqrtCStarMatrix : ContinuousSqrt (CStarMatrix ι ι ℂ) where
  sqrt p := CFC.sqrt (p.2 - p.1)
  continuousOn_sqrt := (CFC.continuousOn_sqrt (A := CStarMatrix ι ι ℂ)).comp
    (continuous_snd.sub continuous_fst).continuousOn fun p hp ↦ by
      change 0 ≤ p.2 - p.1; exact sub_nonneg.2 hp
  sqrt_nonneg _ _ := CFC.sqrt_nonneg _
  sqrt_mul_sqrt x hx :=
    (add_sub_cancel x.1 x.2).symm.trans
      (congrArg (x.1 + ·) (CFC.sqrt_mul_sqrt_self (x.2 - x.1) (sub_nonneg.2 hx)).symm)

end ContinuousSqrt

/-- Scalar continuous function `f : C(X, ℂ)` lifted to `x ↦ f x • 1 : C(X, CStarMatrix ι ι ℂ)`. -/
def scalarContinuousMap (X ι : Type*) [TopologicalSpace X] [DecidableEq ι]
    (f : C(X, ℂ)) : C(X, CStarMatrix ι ι ℂ) where
  toFun x := f x • (1 : CStarMatrix ι ι ℂ)
  continuous_toFun := f.continuous.smul continuous_const

@[simp] theorem scalarContinuousMap_apply (X ι : Type*) [TopologicalSpace X]
    [DecidableEq ι] (f : C(X, ℂ)) (x : X) :
    scalarContinuousMap X ι f x = f x • (1 : CStarMatrix ι ι ℂ) := rfl

section FarenickPloskerSmith

variable {X : Type*} [MeasurableSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma secondCountableTopology_cstarMatrix (κ : Type*) [Finite κ] :
    SecondCountableTopology (CStarMatrix κ κ ℂ) :=
  let _ : SecondCountableTopology (Matrix κ κ ℂ) :=
    inferInstanceAs (SecondCountableTopology (κ → κ → ℂ))
  (CStarMatrix.ofMatrixL (m := κ) (n := κ)
    (A := ℂ)).symm.toHomeomorph.isInducing.secondCountableTopology

private lemma measure_finset_sum_apply {α κ : Type*} [MeasurableSpace α]
    (t : Finset κ) (μ : κ → Measure α) (B : Set α) : (∑ i ∈ t, μ i) B = ∑ i ∈ t, μ i B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum' {α κ E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (t : Finset κ)
    {f : κ → α → E} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_nonneg_of_forall_setIntegral_nonneg {μ : Measure X} {f : X → ℝ}
    (hf_int : Integrable f μ)
    (h : ∀ s : Set X, MeasurableSet s → 0 ≤ ∫ x in s, f x ∂μ) : 0 ≤ᵐ[μ] f := by
  let g := hf_int.1.mk f
  have hg_eq : f =ᵐ[μ] g := hf_int.1.ae_eq_mk
  let s : Set X := {x | g x < 0}
  have hs : MeasurableSet s :=
    hf_int.1.stronglyMeasurable_mk.measurableSet_lt stronglyMeasurable_const
  have hneg_ae : 0 ≤ᵐ[μ.restrict s] fun x ↦ -g x :=
    (ae_restrict_iff' hs).2 (ae_of_all _ fun x hx ↦ neg_nonneg.2 (le_of_lt hx))
  have hle0 : ∫ x in s, -g x ∂μ ≤ 0 := by
    rw [integral_neg, ← setIntegral_congr_ae hs (hg_eq.mono fun _ hfx _ ↦ hfx)]
    exact neg_nonpos.2 (h s hs)
  have hzero : (fun x ↦ -g x) =ᵐ[μ.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_ae (hf_int.congr hg_eq).neg.integrableOn).1
      (le_antisymm hle0 (integral_nonneg_of_ae hneg_ae))
  filter_upwards [hg_eq, (ae_restrict_iff' hs).1 hzero] with x hfx hx
  by_contra hlt
  have hlt' : g x < 0 := hfx ▸ not_le.1 hlt
  have h0 : -g x = 0 := hx hlt'
  linarith

private lemma ae_eq_of_forall_setIntegral_eq_complex {μ : Measure X} {f g : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s : Set X, MeasurableSet s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) : f =ᵐ[μ] g := by
  have hzero {u : X → ℝ} (hu : Integrable u μ)
      (hsu : ∀ s : Set X, MeasurableSet s → ∫ x in s, u x ∂μ = 0) : u =ᵐ[μ] 0 := by
    have h1 := ae_nonneg_of_forall_setIntegral_nonneg hu fun s hs ↦ (hsu s hs).ge
    have h2 := ae_nonneg_of_forall_setIntegral_nonneg hu.neg fun s hs ↦ by
      rw [show (fun x ↦ (-u) x) = fun x ↦ -u x from rfl, integral_neg, hsu s hs, neg_zero]
    filter_upwards [h1, h2] with x hx1 hx2 using le_antisymm (neg_nonneg.1 hx2) hx1
  have hclm (L : ℂ →L[ℝ] ℝ) : (fun x ↦ L (f x - g x)) =ᵐ[μ] 0 :=
    hzero (L.integrable_comp (hf.sub hg)) fun s hs ↦ by
      have h1 : ∫ x in s, L ((f - g) x) ∂μ = L (∫ x in s, (f - g) x ∂μ) :=
        L.integral_comp_comm (hf.sub hg).integrableOn
      change ∫ x in s, L ((f - g) x) ∂μ = 0
      rw [h1, show (f - g) = fun x ↦ f x - g x from rfl,
        integral_sub hf.integrableOn hg.integrableOn, h s hs, sub_self, map_zero]
  filter_upwards [hclm Complex.reCLM, hclm Complex.imCLM] with x hrx hix using
    sub_eq_zero.1 (Complex.ext hrx hix)

private def entryCLM {κ : Type*} (i j : κ) : CStarMatrix κ κ ℂ →L[ℂ] ℂ where
  toFun A := A i j; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private def quadFormCLM {κ : Type*} [Fintype κ] (z : κ → ℂ) : CStarMatrix κ κ ℂ →L[ℂ] ℂ where
  toFun A := star z ⬝ᵥ Matrix.mulVec (CStarMatrix.ofMatrix.symm A) z
  map_add' A₁ A₂ := by
    change star z ⬝ᵥ Matrix.mulVec
      (CStarMatrix.ofMatrix.symm A₁ + CStarMatrix.ofMatrix.symm A₂) z = _
    rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by
    change star z ⬝ᵥ Matrix.mulVec (c • CStarMatrix.ofMatrix.symm A) z = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
  cont := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i)).comp (CStarMatrix.ofMatrixL
        (m := κ) (n := κ) (A := ℂ)).symm.continuous).mul continuous_const)

/-- Uniform trace-normalized probability measure `μ := (1 / |ι|) • ∑ i, ν.diag (e_i)`
induced by `ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)`. -/
def inducedProbMeasure (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) : Measure X :=
  (ENNReal.ofReal (1 / (Fintype.card ι : ℝ))) • ∑ i : ι, ν.diag (EuclideanSpace.single i 1)

instance instIsProbabilityMeasureInducedProbMeasure
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    IsProbabilityMeasure ν.inducedProbMeasure where
  measure_univ := by
    rw [inducedProbMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    have hdiag (i : ι) : ν.diag (EuclideanSpace.single i (1 : ℂ)) Set.univ = 1 := by
      rw [ν.diag_univ, ← ofReal_norm, show ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 by simp]; simp
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hpos.ne', ENNReal.ofReal_one]

/-- Every diagonal measure `ν.diag ξ` is dominated by a constant multiple of
`ν.inducedProbMeasure`. -/
theorem diag_le_smul_inducedProbMeasure (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ξ : EuclideanSpace ℂ ι) :
    ν.diag ξ ≤ (Fintype.card ι * ‖ξ‖₊ ^ 2 : ℝ≥0) • ν.inducedProbMeasure := by
  intro s
  let t := toMeasurable ν.inducedProbMeasure s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hmeas_t : ν.inducedProbMeasure t = ν.inducedProbMeasure s := measure_toMeasurable s
  calc ν.diag ξ s ≤ ν.diag ξ t := measure_mono (subset_toMeasurable _ _)
    _ = ENNReal.ofReal ((ν.diag ξ).real t) := (ofReal_measureReal (μ := ν.diag ξ) (s := t)).symm
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * ‖ξ‖ ^ 2 * ν.inducedProbMeasure.real t) := by
        apply ENNReal.ofReal_le_ofReal
        let S := CFC.sqrt (ν.toPOVM.effect t ht)
        have hξ_eq : ξ = ∑ i : ι, ξ.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
          simpa using ((EuclideanSpace.basisFun ι ℂ).sum_repr ξ).symm
        have hSξ : ‖S ξ‖ ≤ ∑ i : ι, ‖ξ.ofLp i‖ * ‖S (EuclideanSpace.single i (1 : ℂ))‖ := by
          conv_lhs => rw [hξ_eq, map_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [map_smul, norm_smul])
        have hsq : ‖S ξ‖ ^ 2 ≤
            (∑ i : ι, ‖ξ.ofLp i‖ ^ 2) * (∑ i : ι, ‖S (EuclideanSpace.single i (1 : ℂ))‖ ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) hSξ 2).trans (Finset.sum_mul_sq_le_sq_mul_sq
            Finset.univ (fun i ↦ ‖ξ.ofLp i‖) (fun i ↦ ‖S (EuclideanSpace.single i (1 : ℂ))‖))
        dsimp only [S] at hsq
        rw [ν.toPOVM.norm_sq_sqrt_effect_apply t ht ξ, ← EuclideanSpace.norm_sq_eq ξ] at hsq
        have hsum_s : (∑ i : ι, ‖CFC.sqrt (ν.toPOVM.effect t ht)
            (EuclideanSpace.single i (1 : ℂ))‖ ^ 2) =
            ∑ i : ι, (ν.diag (EuclideanSpace.single i 1)).real t :=
          Finset.sum_congr rfl fun i _ ↦ ν.toPOVM.norm_sq_sqrt_effect_apply t ht _
        rw [hsum_s] at hsq
        have hmu : (Fintype.card ι : ℝ) * ν.inducedProbMeasure.real t =
            ∑ i : ι, (ν.diag (EuclideanSpace.single i 1)).real t := by
          rw [inducedProbMeasure, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), measure_finset_sum_apply,
            ENNReal.toReal_sum fun i _ ↦ measure_ne_top (μ := ν.diag _) (s := t)]
          have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
          simp_rw [measureReal_def]; field_simp [hcard]
        rw [← hmu] at hsq; nlinarith [norm_nonneg ξ]
    _ = ((Fintype.card ι * ‖ξ‖₊ ^ 2 : ℝ≥0) • ν.inducedProbMeasure) t := by
        rw [smul_apply, ENNReal.smul_def, ← ofReal_measureReal (μ := ν.inducedProbMeasure) (s := t),
          ENNReal.ofReal_mul (by positivity)]
        congr 1; simp [eNorm_eq_nnNorm, ENNReal.coe_mul, ENNReal.coe_natCast]
    _ = ((Fintype.card ι * ‖ξ‖₊ ^ 2 : ℝ≥0) • ν.inducedProbMeasure) s := by
        simp [smul_apply, hmeas_t]

/-- Every diagonal measure `ν.diag ξ` is absolutely continuous wrt `ν.inducedProbMeasure`. -/
theorem diag_absolutelyContinuous_inducedProbMeasure
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (ξ : EuclideanSpace ℂ ι) :
    ν.diag ξ ≪ ν.inducedProbMeasure :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hle := ν.diag_le_smul_inducedProbMeasure ξ s
    rw [smul_apply, hs, smul_zero] at hle; exact le_antisymm hle bot_le

/-- Real Radon–Nikodym density of `ν.diag ξ` with respect to `ν.inducedProbMeasure`. -/
def diagRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ξ : EuclideanSpace ℂ ι) (x : X) : ℝ :=
  ((ν.diag ξ).rnDeriv ν.inducedProbMeasure x).toReal

/-- Complex polarized Radon–Nikodym density for `(ψ, ξ)` wrt `ν.inducedProbMeasure`. -/
def pairRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ψ ξ : EuclideanSpace ℂ ι) (x : X) : ℂ :=
  (1 / 4 : ℂ) *
    (ν.diagRadonNikodym (ξ + ψ) x + Complex.I * ν.diagRadonNikodym (ξ + Complex.I • ψ) x -
      ν.diagRadonNikodym (ξ - ψ) x - Complex.I * ν.diagRadonNikodym (ξ - Complex.I • ψ) x)

/-- The Farenick–Plosker–Smith matrix Radon–Nikodym density `dν / dμ : X → CStarMatrix ι ι ℂ`. -/
def matrixRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (x : X) :
    CStarMatrix ι ι ℂ :=
  CStarMatrix.ofMatrix fun i j ↦
    ν.pairRadonNikodym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x

omit [Nonempty ι] in
private lemma measurable_pairRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ψ ξ : EuclideanSpace ℂ ι) : Measurable (ν.pairRadonNikodym ψ ξ) := by
  have hm (v : EuclideanSpace ℂ ι) : Measurable (ν.diagRadonNikodym v) :=
    (Measure.measurable_rnDeriv (ν.diag v) ν.inducedProbMeasure).ennreal_toReal
  unfold pairRadonNikodym; fun_prop

omit [Nonempty ι] in
private lemma integrable_diagRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ξ : EuclideanSpace ℂ ι) : Integrable (ν.diagRadonNikodym ξ) ν.inducedProbMeasure :=
  integrableOn_univ.1 <|
    Measure.integrableOn_toReal_rnDeriv (μ := ν.diag ξ) (ν := ν.inducedProbMeasure)
      (s := Set.univ) (measure_ne_top (μ := ν.diag ξ) (s := Set.univ))

omit [Nonempty ι] in
private lemma integrable_pairRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ψ ξ : EuclideanSpace ℂ ι) : Integrable (ν.pairRadonNikodym ψ ξ) ν.inducedProbMeasure := by
  unfold pairRadonNikodym
  exact (((((ν.integrable_diagRadonNikodym (ξ + ψ)).ofReal.add
    ((ν.integrable_diagRadonNikodym (ξ + Complex.I • ψ)).ofReal.const_mul Complex.I)).sub
      (ν.integrable_diagRadonNikodym (ξ - ψ)).ofReal).sub
    ((ν.integrable_diagRadonNikodym (ξ - Complex.I • ψ)).ofReal.const_mul Complex.I)).const_mul
      (1 / 4 : ℂ))

omit [Nonempty ι] in
private lemma matrixRadonNikodym_eq_sum_stdBasis
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (x : X) :
    ν.matrixRadonNikodym x = ∑ i : ι, ∑ j : ι,
      (ν.pairRadonNikodym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x) •
        (CStarMatrix.stdBasis i j : CStarMatrix ι ι ℂ) := by
  ext a b
  rw [CStarMatrix.sum_apply]
  simp_rw [CStarMatrix.sum_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a _ (fun ha ↦ False.elim (ha (Finset.mem_univ a))),
    Finset.sum_eq_single b _ (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
  · simp [matrixRadonNikodym]; rfl
  · intro j _ hjb; simp [hjb]
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]

omit [Nonempty ι] in
theorem stronglyMeasurable_matrixRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    StronglyMeasurable ν.matrixRadonNikodym := by
  rw [show ν.matrixRadonNikodym = fun x ↦ ∑ i : ι, ∑ j : ι,
      (ν.pairRadonNikodym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x) •
        (CStarMatrix.stdBasis i j : CStarMatrix ι ι ℂ)
      from funext ν.matrixRadonNikodym_eq_sum_stdBasis]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (ν.measurable_pairRadonNikodym _ _).stronglyMeasurable.smul_const _

omit [Nonempty ι] in
theorem integrable_matrixRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    Integrable ν.matrixRadonNikodym ν.inducedProbMeasure := by
  rw [show ν.matrixRadonNikodym = fun x ↦ ∑ i : ι, ∑ j : ι,
      (ν.pairRadonNikodym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x) •
        (CStarMatrix.stdBasis i j : CStarMatrix ι ι ℂ)
      from funext ν.matrixRadonNikodym_eq_sum_stdBasis]
  exact integrable_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
    (ν.integrable_pairRadonNikodym _ _).smul_const _

private lemma setIntegral_diagRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (v : EuclideanSpace ℂ ι) (B : Set X) (hB : MeasurableSet B) :
    ((∫ x in B, ν.diagRadonNikodym v x ∂ν.inducedProbMeasure : ℝ) : ℂ) =
      ⟪v, ν.effect B hB v⟫_ℂ := by
  have h1 : ∫ x in B, ν.diagRadonNikodym v x ∂ν.inducedProbMeasure = (ν.diag v).real B :=
    Measure.setIntegral_toReal_rnDeriv' (ν.diag_absolutelyContinuous_inducedProbMeasure v) hB
  rw [h1, measureReal_def, ν.inner_effect]

private lemma setIntegral_pairRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (ψ ξ : EuclideanSpace ℂ ι) (B : Set X) (hB : MeasurableSet B) :
    ∫ x in B, ν.pairRadonNikodym ψ ξ x ∂ν.inducedProbMeasure = ⟪ψ, ν.effect B hB ξ⟫_ℂ := by
  have hi (v : EuclideanSpace ℂ ι) :
      IntegrableOn (fun x ↦ (ν.diagRadonNikodym v x : ℂ)) B ν.inducedProbMeasure :=
    (ν.integrable_diagRadonNikodym v).ofReal.integrableOn
  simp_rw [pairRadonNikodym]
  rw [integral_const_mul, integral_sub, integral_sub, integral_add,
    integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, ν.setIntegral_diagRadonNikodym _ B hB,
    ν.setIntegral_diagRadonNikodym _ B hB, ν.setIntegral_diagRadonNikodym _ B hB,
    ν.setIntegral_diagRadonNikodym _ B hB]
  · exact ContinuousLinearMap.inner_polarization (ν.effect B hB) ψ ξ
  · exact hi (ξ + ψ)
  · exact (hi (ξ + Complex.I • ψ)).const_mul Complex.I
  · exact (hi (ξ + ψ)).add ((hi (ξ + Complex.I • ψ)).const_mul Complex.I)
  · exact hi (ξ - ψ)
  · exact ((hi (ξ + ψ)).add ((hi (ξ + Complex.I • ψ)).const_mul Complex.I)).sub (hi (ξ - ψ))
  · exact (hi (ξ - Complex.I • ψ)).const_mul Complex.I

/-- **Radon–Nikodym recovery identity**: integrating `ν.matrixRadonNikodym` over `B` against
`ν.inducedProbMeasure` recovers `CStarMatrix.ofEuclideanCLM (ν.effect B hB)`. -/
theorem setIntegral_matrixRadonNikodym (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (B : Set X) (hB : MeasurableSet B) :
    ∫ x in B, ν.matrixRadonNikodym x ∂ν.inducedProbMeasure =
      CStarMatrix.ofEuclideanCLM (ν.effect B hB) := by
  ext i j
  have hent := ((entryCLM i j).integral_comp_comm
    (ν.integrable_matrixRadonNikodym.integrableOn (s := B))).symm
  change entryCLM i j (∫ x in B, ν.matrixRadonNikodym x ∂ν.inducedProbMeasure) = _
  rw [hent]
  change ∫ x in B, ν.pairRadonNikodym (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) x ∂ν.inducedProbMeasure = _
  rw [ν.setIntegral_pairRadonNikodym _ _ B hB,
    ← CStarMatrix.ofEuclideanCLM_apply_entry (ν.effect B hB) i j]

private lemma matrixRadonNikodym_hermitian_and_quad_bounds_ae
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    ∀ᵐ x ∂ν.inducedProbMeasure,
      (CStarMatrix.ofMatrix.symm (ν.matrixRadonNikodym x)).IsHermitian ∧
      ∀ z : ι → ℂ,
        0 ≤ (quadFormCLM z (ν.matrixRadonNikodym x)).re ∧
        (quadFormCLM z (ν.matrixRadonNikodym x)).re ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, ‖z i‖ ^ 2 := by
  let μ := ν.inducedProbMeasure
  have hherm : ∀ᵐ x ∂μ, (CStarMatrix.ofMatrix.symm (ν.matrixRadonNikodym x)).IsHermitian := by
    have hentry (i j : ι) :
        ∀ᵐ x ∂μ, star (ν.matrixRadonNikodym x j i) = ν.matrixRadonNikodym x i j := by
      have hconj_int : Integrable (fun x ↦ star (ν.matrixRadonNikodym x j i)) μ := by
        change Integrable (fun x ↦ star (ν.pairRadonNikodym
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) x)) μ
        exact ⟨Complex.continuous_conj.comp_aestronglyMeasurable
            (ν.integrable_pairRadonNikodym _ _).1, by
          simpa [HasFiniteIntegral, norm_star] using
            (ν.integrable_pairRadonNikodym
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).2⟩
      refine ae_eq_of_forall_setIntegral_eq_complex hconj_int
        (ν.integrable_pairRadonNikodym _ _) fun B hB ↦ ?_
      have hB1 := congrArg (fun M : CStarMatrix ι ι ℂ ↦ M j i)
        (ν.setIntegral_matrixRadonNikodym B hB)
      have hB2 := congrArg (fun M : CStarMatrix ι ι ℂ ↦ M i j)
        (ν.setIntegral_matrixRadonNikodym B hB)
      have h1 : ∫ x in B, ν.matrixRadonNikodym x j i ∂μ =
          CStarMatrix.ofEuclideanCLM (ν.effect B hB) j i := by
        rw [← hB1]
        exact (entryCLM j i).integral_comp_comm ν.integrable_matrixRadonNikodym.integrableOn
      have h2 : ∫ x in B, ν.matrixRadonNikodym x i j ∂μ =
          CStarMatrix.ofEuclideanCLM (ν.effect B hB) i j := by
        rw [← hB2]
        exact (entryCLM i j).integral_comp_comm ν.integrable_matrixRadonNikodym.integrableOn
      have hconj : ∫ x in B, starRingEnd ℂ (ν.matrixRadonNikodym x j i) ∂μ =
          starRingEnd ℂ (∫ x in B, ν.matrixRadonNikodym x j i ∂μ) := integral_conj
      simp_rw [Complex.star_def]
      rw [hconj, h1, h2]
      have hsa : IsSelfAdjoint (CStarMatrix.ofEuclideanCLM (ν.effect B hB)) := by
        change IsSelfAdjoint
          ((CStarMatrix.toEuclideanCLMStarAlgEquiv (m := ι)).symm (ν.effect B hB))
        exact (ν.toPOVM.isSelfAdjoint_effect B hB).map _
      exact CStarMatrix.star_apply_of_isSelfAdjoint hsa
    filter_upwards [ae_all_iff.2 fun p : ι × ι ↦ hentry p.1 p.2] with x hx
    ext i j; exact hx (i, j)
  let qToC : ℚ × ℚ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have hq_dense : DenseRange qToC := by
    have h2 : DenseRange (fun p : ℚ × ℚ ↦ ((p.1 : ℝ), (p.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h3 : DenseRange (fun p : ℚ × ℚ ↦ Complex.equivRealProdCLM.symm ((p.1 : ℝ), (p.2 : ℝ))) :=
      (Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp h2
        Complex.equivRealProdCLM.symm.continuous)
    convert h3 using 1
    ext ⟨a, b⟩; simp [qToC, Complex.equivRealProdCLM_symm_apply]; ring
  let zOfQ : (ι → ℚ × ℚ) → (ι → ℂ) := fun q i ↦ qToC (q i)
  have hz_dense : DenseRange zOfQ := DenseRange.piMap (fun _ ↦ hq_dense)
  have hquad_q (q : ι → ℚ × ℚ) :
      ∀ᵐ x ∂μ, 0 ≤ (quadFormCLM (zOfQ q) (ν.matrixRadonNikodym x)).re ∧
        (quadFormCLM (zOfQ q) (ν.matrixRadonNikodym x)).re ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, ‖zOfQ q i‖ ^ 2 := by
    let z := zOfQ q
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 z
    let qfun : X → ℝ := fun x ↦ (quadFormCLM z (ν.matrixRadonNikodym x)).re
    have hcf : Integrable (fun x ↦ quadFormCLM z (ν.matrixRadonNikodym x)) μ :=
      (quadFormCLM z).integrable_comp ν.integrable_matrixRadonNikodym
    have hset (B : Set X) (hB : MeasurableSet B) : ∫ x in B, qfun x ∂μ = (ν.diag v).real B := by
      dsimp only [qfun]
      rw [show (fun x ↦ (quadFormCLM z (ν.matrixRadonNikodym x)).re) =
          fun x ↦ Complex.reCLM (quadFormCLM z (ν.matrixRadonNikodym x)) from rfl,
        Complex.reCLM.integral_comp_comm hcf.integrableOn,
        (quadFormCLM z).integral_comp_comm ν.integrable_matrixRadonNikodym.integrableOn,
        ν.setIntegral_matrixRadonNikodym B hB]
      have hL :
          quadFormCLM z (CStarMatrix.ofEuclideanCLM (ν.effect B hB)) = ⟪v, ν.effect B hB v⟫_ℂ := by
        calc quadFormCLM z (CStarMatrix.ofEuclideanCLM (ν.effect B hB))
            = ∑ i : ι, ∑ j : ι, star (v.ofLp i) *
                (CStarMatrix.ofEuclideanCLM (ν.effect B hB)) i j * v.ofLp j := by
              simp [quadFormCLM, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, v]
          _ = ⟪v, (CStarMatrix.ofEuclideanCLM (ν.effect B hB)).toEuclideanCLM v⟫_ℂ :=
              (CStarMatrix.inner_toEuclideanCLM_apply _ v v).symm
          _ = ⟪v, ν.effect B hB v⟫_ℂ := by rw [CStarMatrix.toEuclideanCLM_ofEuclideanCLM]
      rw [hL, ν.inner_effect, Complex.reCLM_apply, Complex.ofReal_re, measureReal_def]
    have hlow : 0 ≤ᵐ[μ] qfun :=
      ae_nonneg_of_forall_setIntegral_nonneg hcf.re fun B hB ↦
        (hset B hB).symm ▸ measureReal_nonneg
    have hup : qfun ≤ᵐ[μ] fun _ ↦ (Fintype.card ι : ℝ) * ∑ i : ι, ‖z i‖ ^ 2 := by
      have hdiff : 0 ≤ᵐ[μ] fun x ↦ (Fintype.card ι : ℝ) * ∑ i : ι, ‖z i‖ ^ 2 - qfun x := by
        have hq_int : Integrable qfun μ := hcf.re
        refine ae_nonneg_of_forall_setIntegral_nonneg
          ((integrable_const _).sub hq_int) fun B hB ↦ ?_
        rw [integral_sub (integrable_const _).integrableOn hq_int.integrableOn,
          hset B hB, integral_const, smul_eq_mul]
        have hdom := ν.diag_le_smul_inducedProbMeasure v B
        have hv_norm : ‖v‖ ^ 2 = ∑ i : ι, ‖z i‖ ^ 2 := by
          simpa [v] using EuclideanSpace.norm_sq_eq v
        have hreal :
            (ν.diag v).real B ≤ (Fintype.card ι : ℝ) * (∑ i : ι, ‖z i‖ ^ 2) * μ.real B := by
          rw [← hv_norm, measureReal_def, measureReal_def]
          have hto := ENNReal.toReal_mono (by
            rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (μ := μ) (s := B))) hdom
          rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul] at hto
          simpa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
            coe_nnNorm, mul_assoc] using hto
        have hμB : μ.real B = (μ.restrict B).real Set.univ := by simp
        rw [hμB] at hreal; linarith
      filter_upwards [hdiff] with x hx; change 0 ≤ _ at hx; linarith
    filter_upwards [hlow, hup] with x hx1 hx2 using ⟨hx1, hx2⟩
  filter_upwards [hherm, ae_all_iff.2 hquad_q] with x hxh hxq
  refine ⟨hxh, fun w ↦ ?_⟩
  let f₁ : (ι → ℂ) → ℝ := fun u ↦
    (star u ⬝ᵥ Matrix.mulVec (CStarMatrix.ofMatrix.symm (ν.matrixRadonNikodym x)) u).re
  let f₂ : (ι → ℂ) → ℝ := fun u ↦ (Fintype.card ι : ℝ) * ∑ i : ι, ‖u i‖ ^ 2
  have hf₁ : Continuous f₁ := by
    simp only [f₁, dotProduct, Matrix.mulVec]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      (continuous_star.comp (continuous_apply i)).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)))
  have hf₂ : Continuous f₂ := by simp only [f₂]; fun_prop
  have hc₁ : closure (Set.range zOfQ) ⊆ {u : ι → ℂ | 0 ≤ f₁ u} :=
    (isClosed_le continuous_const hf₁).closure_subset_iff.2
      (Set.range_subset_iff.2 fun q ↦ (hxq q).1)
  have hc₂ : closure (Set.range zOfQ) ⊆ {u : ι → ℂ | f₁ u ≤ f₂ u} :=
    (isClosed_le hf₁ hf₂).closure_subset_iff.2 (Set.range_subset_iff.2 fun q ↦ (hxq q).2)
  rw [hz_dense.closure_eq] at hc₁ hc₂
  exact ⟨hc₁ (Set.mem_univ w), hc₂ (Set.mem_univ w)⟩

private lemma posSemidef_of_hermitian_quad_re {κ : Type*} [Fintype κ] {A : CStarMatrix κ κ ℂ}
    (hxh : (CStarMatrix.ofMatrix.symm A).IsHermitian)
    (hxq : ∀ z : κ → ℂ, 0 ≤ (quadFormCLM z A).re) : 0 ≤ A := by
  classical
  rw [CStarMatrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hxh fun z ↦ ?_
  refine Complex.nonneg_iff.2 ⟨hxq z, ?_⟩
  simpa [Matrix.dotProduct_mulVec] using (hxh.im_star_dotProduct_mulVec_self z).symm

/-- `ν.matrixRadonNikodym x` is positive semidefinite for `ν.inducedProbMeasure`-a.e. `x`. -/
theorem matrixRadonNikodym_nonneg_ae (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    ∀ᵐ x ∂ν.inducedProbMeasure, 0 ≤ ν.matrixRadonNikodym x := by
  filter_upwards [ν.matrixRadonNikodym_hermitian_and_quad_bounds_ae] with x ⟨hxh, hxq⟩
  exact posSemidef_of_hermitian_quad_re hxh fun z ↦ (hxq z).1

/-- Uniform norm bound `‖ν.matrixRadonNikodym x‖ ≤ |ι|` for `ν.inducedProbMeasure`-a.e. `x`. -/
theorem norm_matrixRadonNikodym_le_ae (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    ∀ᵐ x ∂ν.inducedProbMeasure, ‖ν.matrixRadonNikodym x‖ ≤ (Fintype.card ι : ℝ) := by
  filter_upwards [ν.matrixRadonNikodym_hermitian_and_quad_bounds_ae] with x ⟨hxh, hxq⟩
  have hpos := posSemidef_of_hermitian_quad_re hxh fun z ↦ (hxq z).1
  have hle_alg : ν.matrixRadonNikodym x ≤ algebraMap ℝ (CStarMatrix ι ι ℂ) (Fintype.card ι) := by
    rw [← sub_nonneg, Algebra.algebraMap_eq_smul_one]
    have hM_sub : CStarMatrix.ofMatrix.symm
        ((Fintype.card ι : ℝ) • (1 : CStarMatrix ι ι ℂ) - ν.matrixRadonNikodym x) =
        ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ)) -
          CStarMatrix.ofMatrix.symm (ν.matrixRadonNikodym x) := rfl
    have hsa_one : ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm, Complex.real_smul]
    refine posSemidef_of_hermitian_quad_re (hM_sub ▸ hsa_one.sub hxh) fun z ↦ ?_
    have hq_val : quadFormCLM z ((Fintype.card ι : ℝ) • (1 : CStarMatrix ι ι ℂ) -
        ν.matrixRadonNikodym x) =
        (((Fintype.card ι : ℝ) * ∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) -
          quadFormCLM z (ν.matrixRadonNikodym x) := by
      change star z ⬝ᵥ Matrix.mulVec (CStarMatrix.ofMatrix.symm
        ((Fintype.card ι : ℝ) • (1 : CStarMatrix ι ι ℂ) - ν.matrixRadonNikodym x)) z = _
      rw [hM_sub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, Complex.real_smul]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hq_val, Complex.sub_re, Complex.ofReal_re]; linarith [(hxq z).2]
  exact (CStarAlgebra.norm_le_iff_le_algebraMap (ν.matrixRadonNikodym x) (by positivity) hpos).2
    hle_alg

omit [Nonempty ι] in
private lemma stronglyMeasurable_sqrt_matrixRadonNikodym
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    StronglyMeasurable (fun x ↦ CFC.sqrt (ν.matrixRadonNikodym x)) := by
  let _ : MeasurableSpace (CStarMatrix ι ι ℂ) := borel (CStarMatrix ι ι ℂ)
  have _ : BorelSpace (CStarMatrix ι ι ℂ) := ⟨rfl⟩
  have _ := secondCountableTopology_cstarMatrix ι
  have hm_rn : Measurable ν.matrixRadonNikodym := ν.stronglyMeasurable_matrixRadonNikodym.measurable
  exact ((CFC.measurable_sqrt (A := CStarMatrix ι ι ℂ)).comp hm_rn).stronglyMeasurable

private lemma norm_sqrt_matrixRadonNikodym_le_ae
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    ∀ᵐ x ∂ν.inducedProbMeasure,
      ‖CFC.sqrt (ν.matrixRadonNikodym x)‖ ≤ Real.sqrt (Fintype.card ι) := by
  filter_upwards [ν.matrixRadonNikodym_nonneg_ae, ν.norm_matrixRadonNikodym_le_ae] with x hnn hle
  have hsq : ‖CFC.sqrt (ν.matrixRadonNikodym x)‖ ^ 2 = ‖ν.matrixRadonNikodym x‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self _ hnn]
  rw [← Real.sqrt_sq (norm_nonneg (CFC.sqrt (ν.matrixRadonNikodym x))), hsq]
  exact Real.sqrt_le_sqrt hle

section ContinuousFunctions

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

/-- The **Farenick–Plosker–Smith matrix-valued operator integral**
`∫ (dν/dμ)^{1/2} F (dν/dμ)^{1/2} dμ` for `F : C(X, CStarMatrix ι ι ℂ)`. -/
def fpsIntegral (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (F : C(X, CStarMatrix ι ι ℂ)) : CStarMatrix ι ι ℂ :=
  ∫ x, CFC.sqrt (ν.matrixRadonNikodym x) * F x * CFC.sqrt (ν.matrixRadonNikodym x)
    ∂ν.inducedProbMeasure

private lemma integrable_fpsIntegrand (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (F : C(X, CStarMatrix ι ι ℂ)) :
    Integrable (fun x ↦ CFC.sqrt (ν.matrixRadonNikodym x) * F x * CFC.sqrt (ν.matrixRadonNikodym x))
      ν.inducedProbMeasure := by
  have _ := secondCountableTopology_cstarMatrix ι
  have hsm := (ν.stronglyMeasurable_sqrt_matrixRadonNikodym.mul F.continuous.stronglyMeasurable).mul
    ν.stronglyMeasurable_sqrt_matrixRadonNikodym
  refine Integrable.of_bound hsm.aestronglyMeasurable ((Fintype.card ι : ℝ) * ‖F‖) ?_
  filter_upwards [ν.norm_sqrt_matrixRadonNikodym_le_ae] with x hsn
  calc ‖CFC.sqrt (ν.matrixRadonNikodym x) * F x * CFC.sqrt (ν.matrixRadonNikodym x)‖
      ≤ ‖CFC.sqrt (ν.matrixRadonNikodym x)‖ * ‖F x‖ * ‖CFC.sqrt (ν.matrixRadonNikodym x)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt (Fintype.card ι) * ‖F‖ * Real.sqrt (Fintype.card ι) := by
        gcongr; exact F.norm_coe_le_norm x
    _ = (Fintype.card ι : ℝ) * ‖F‖ := by
        rw [mul_assoc, mul_comm ‖F‖, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

@[simp]
theorem fpsIntegral_add (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (F G : C(X, CStarMatrix ι ι ℂ)) :
    ν.fpsIntegral (F + G) = ν.fpsIntegral F + ν.fpsIntegral G := by
  simp only [fpsIntegral, ContinuousMap.add_apply, mul_add, add_mul]
  exact integral_add (ν.integrable_fpsIntegrand F) (ν.integrable_fpsIntegrand G)

omit [Nonempty ι] [CompactSpace X] [OpensMeasurableSpace X] in
@[simp]
theorem fpsIntegral_smul (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (c : ℂ)
    (F : C(X, CStarMatrix ι ι ℂ)) :
    ν.fpsIntegral (c • F) = c • ν.fpsIntegral F := by
  simp only [fpsIntegral]
  simp_rw [ContinuousMap.smul_apply, mul_smul_comm, smul_mul_assoc]
  exact integral_smul c _

omit [CompactSpace X] [OpensMeasurableSpace X] in
@[simp]
theorem fpsIntegral_one (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) : ν.fpsIntegral 1 = 1 := by
  have hae : (fun x ↦ CFC.sqrt (ν.matrixRadonNikodym x) * (1 : C(X, CStarMatrix ι ι ℂ)) x *
      CFC.sqrt (ν.matrixRadonNikodym x)) =ᵐ[ν.inducedProbMeasure] ν.matrixRadonNikodym := by
    filter_upwards [ν.matrixRadonNikodym_nonneg_ae] with x hnn
    rw [ContinuousMap.one_apply, mul_one, CFC.sqrt_mul_sqrt_self _ hnn]
  rw [fpsIntegral, integral_congr_ae hae, ← setIntegral_univ,
    ν.setIntegral_matrixRadonNikodym Set.univ MeasurableSet.univ, ν.effect_univ]
  change (CStarMatrix.toEuclideanCLMStarAlgEquiv (m := ι)).symm 1 = 1; exact map_one _

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
private lemma cstarMatrix_integral_nonneg_of_ae_nonneg {κ : Type*} [Fintype κ] {μ : Measure X}
    {g : X → CStarMatrix κ κ ℂ} (hg : Integrable g μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    0 ≤ ∫ x, g x ∂μ := by
  classical
  rw [CStarMatrix.nonneg_iff_posSemidef]
  have hsa : (CStarMatrix.ofMatrix.symm (∫ x, g x ∂μ)).IsHermitian := by
    ext i j
    change starRingEnd ℂ ((entryCLM j i) (∫ x, g x ∂μ)) = (entryCLM i j) (∫ x, g x ∂μ)
    rw [((entryCLM j i).integral_comp_comm hg).symm, ((entryCLM i j).integral_comp_comm hg).symm]
    change starRingEnd ℂ (∫ x, g x j i ∂μ) = ∫ x, g x i j ∂μ
    rw [← integral_conj]
    exact integral_congr_ae (hnn.mono fun x hx ↦
      CStarMatrix.star_apply_of_isSelfAdjoint (.of_nonneg hx))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsa fun z ↦ ?_
  have hLz_int : Integrable (fun x ↦ quadFormCLM z (g x)) μ := (quadFormCLM z).integrable_comp hg
  have hLz_eq : star z ⬝ᵥ Matrix.mulVec (CStarMatrix.ofMatrix.symm (∫ x, g x ∂μ)) z =
      ∫ x, quadFormCLM z (g x) ∂μ := ((quadFormCLM z).integral_comp_comm hg).symm
  rw [hLz_eq]
  have hre : 0 ≤ (∫ x, quadFormCLM z (g x) ∂μ).re := by
    have hr := (Complex.reCLM.integral_comp_comm hLz_int).symm
    change (∫ x, quadFormCLM z (g x) ∂μ).re = ∫ x, (quadFormCLM z (g x)).re ∂μ at hr
    rw [hr]
    exact integral_nonneg_of_ae (hnn.mono fun x hx ↦ (Complex.nonneg_iff.1
      ((CStarMatrix.nonneg_iff_posSemidef.1 hx).dotProduct_mulVec_nonneg z)).1)
  have him : 0 = (∫ x, quadFormCLM z (g x) ∂μ).im := by
    have hi := (Complex.imCLM.integral_comp_comm hLz_int).symm
    change (∫ x, quadFormCLM z (g x) ∂μ).im = ∫ x, (quadFormCLM z (g x)).im ∂μ at hi
    rw [hi]
    exact (integral_eq_zero_of_ae (hnn.mono fun x hx ↦ (Complex.nonneg_iff.1
      ((CStarMatrix.nonneg_iff_posSemidef.1 hx).dotProduct_mulVec_nonneg z)).2.symm)).symm
  exact Complex.nonneg_iff.2 ⟨hre, him⟩

/-- `ν.fpsIntegral` bundled as a linear map `C(X, CStarMatrix ι ι ℂ) →ₗ[ℂ] CStarMatrix ι ι ℂ`. -/
def fpsIntegralLinearMap (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    C(X, CStarMatrix ι ι ℂ) →ₗ[ℂ] CStarMatrix ι ι ℂ where
  toFun := ν.fpsIntegral; map_add' := ν.fpsIntegral_add; map_smul' := ν.fpsIntegral_smul

/-- **Farenick–Plosker–Smith complete positivity**: `ν.fpsIntegral` is a unital completely
positive map `C(X, CStarMatrix ι ι ℂ) →CP CStarMatrix ι ι ℂ`. -/
def fpsIntegralCP (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    C(X, CStarMatrix ι ι ℂ) →CP CStarMatrix ι ι ℂ where
  toLinearMap := ν.fpsIntegralLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    let _ : IsScalarTower ℝ ℂ C(X, CStarMatrix ι ι ℂ) :=
      ⟨fun r c f ↦ by ext x i j; exact smul_assoc r c (f x i j)⟩
    let _ : IsScalarTower ℝ ℂ (CStarMatrix (Fin k) (Fin k) C(X, CStarMatrix ι ι ℂ)) :=
      ⟨fun r c A ↦ by ext i j x a b; exact smul_assoc r c (A i j x a b)⟩
    let _ : NonUnitalContinuousFunctionalCalculus ℝ
        (CStarMatrix (Fin k) (Fin k) C(X, CStarMatrix ι ι ℂ)) IsSelfAdjoint :=
      QuasispectrumRestricts.cfc Complex.reCLM Complex.isometry_ofReal.isClosedEmbedding (.zero _)
        fun _ ↦ isSelfAdjoint_iff_isStarNormal_and_quasispectrumRestricts
    let _ : NonnegSpectrumClass ℝ (CStarMatrix (Fin k) (Fin k) C(X, CStarMatrix ι ι ℂ)) :=
      CStarAlgebra.instNonnegSpectrumClass'
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro T
    obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM
    let S : X → CStarMatrix ι ι ℂ := fun x ↦ CFC.sqrt (ν.matrixRadonNikodym x)
    have hS_sa (x : X) : star (S x) = S x := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hM_entry (i j : Fin k) : M i j = ∑ r : Fin k, star (G r i) * G r j := by
      simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using
        congrArg (fun Z : CStarMatrix (Fin k) (Fin k) C(X, CStarMatrix ι ι ℂ) ↦ Z i j) hG
    have hterm_int (i j : Fin k) :
        Integrable (fun x ↦ star (T i) * (S x * M i j x * S x) * T j) ν.inducedProbMeasure :=
      ((ν.integrable_fpsIntegrand (M i j)).const_mul (star (T i))).mul_const (T j)
    have hsum_eq :
        (∑ i : Fin k, ∑ j : Fin k, star (T i) * (M.map ν.fpsIntegralLinearMap i j) * T j) =
          ∫ x, ∑ r : Fin k,
            star (∑ i : Fin k, G r i x * S x * T i) * (∑ j : Fin k, G r j x * S x * T j)
              ∂ν.inducedProbMeasure := by
      have h1 (i j : Fin k) :
          star (T i) * (M.map ν.fpsIntegralLinearMap i j) * T j =
            ∫ x, star (T i) * (S x * M i j x * S x) * T j ∂ν.inducedProbMeasure := by
        change star (T i) * (ν.fpsIntegral (M i j)) * T j = _
        rw [fpsIntegral, ← integral_const_mul_of_integrable (ν.integrable_fpsIntegrand (M i j)),
          ← integral_mul_const_of_integrable ((ν.integrable_fpsIntegrand (M i j)).const_mul _)]
      simp_rw [h1]
      simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finset_sum' Finset.univ fun j _ ↦ hterm_int i j]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hM_pt (i j : Fin k) : M i j x = ∑ r : Fin k, star (G r i x) * G r j x := by
        simpa using congrArg (fun f : C(X, CStarMatrix ι ι ℂ) ↦ f x) (hM_entry i j)
      simp_rw [hM_pt, Finset.mul_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      trans ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k,
          star (T i) * (S x * (star (G r i x) * G r j x) * S x) * T j
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [star_sum, star_mul, hS_sa x, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    rw [hsum_eq]
    have _ := secondCountableTopology_cstarMatrix ι
    have hint_rhs :
        Integrable (fun x ↦ ∑ r : Fin k,
            star (∑ i : Fin k, G r i x * S x * T i) * (∑ j : Fin k, G r j x * S x * T j))
          ν.inducedProbMeasure := by
      refine integrable_finset_sum' _ fun r _ ↦ ?_
      have hsm_w : StronglyMeasurable (fun x ↦ ∑ i : Fin k, G r i x * S x * T i) :=
        Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          ((G r i).continuous.stronglyMeasurable.mul
            ν.stronglyMeasurable_sqrt_matrixRadonNikodym).mul stronglyMeasurable_const
      refine Integrable.of_bound
          ((continuous_star.comp_stronglyMeasurable hsm_w).mul hsm_w).aestronglyMeasurable
          ((∑ i : Fin k, ‖G r i‖ * Real.sqrt (Fintype.card ι) * ‖T i‖) ^ 2) ?_
      filter_upwards [ν.norm_sqrt_matrixRadonNikodym_le_ae] with x hsn
      have hW : ‖∑ i : Fin k, G r i x * S x * T i‖ ≤
          ∑ i : Fin k, ‖G r i‖ * Real.sqrt (Fintype.card ι) * ‖T i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            |>.trans (by gcongr; exact (G r i).norm_coe_le_norm x))
      rw [CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hW 2
    exact cstarMatrix_integral_nonneg_of_ae_nonneg hint_rhs
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ star_mul_self_nonneg _)

@[simp] theorem fpsIntegralCP_apply
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (F : C(X, CStarMatrix ι ι ℂ)) :
    ν.fpsIntegralCP F = ν.fpsIntegral F := rfl

theorem fpsIntegralCP_one
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) :
    ν.fpsIntegralCP 1 = 1 := ν.fpsIntegral_one

/-- Sharp contraction estimate `‖ν.fpsIntegral F‖ ≤ ‖F‖`. -/
theorem norm_fpsIntegral_le (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι))
    (F : C(X, CStarMatrix ι ι ℂ)) : ‖ν.fpsIntegral F‖ ≤ ‖F‖ := by
  simpa only [fpsIntegralCP_apply,
    fpsIntegralCP_one, fpsIntegral_one, norm_one, one_mul] using
    ν.fpsIntegralCP.norm_apply_le F

private lemma integral_smul_matrixRadonNikodym_entry
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (f : C(X, ℂ)) (i j : ι) :
    ∫ x, f x * ν.matrixRadonNikodym x i j ∂ν.inducedProbMeasure =
      ν.toPOVM.cstarIntegral f i j := by
  rw [ν.toPOVM.cstarIntegral_apply_entry f i j]
  let ei := EuclideanSpace.single i (1 : ℂ)
  let ej := EuclideanSpace.single j (1 : ℂ)
  have hdiag (v : EuclideanSpace ℂ ι) :
      ⟪v, ν.toPOVM.integral f v⟫_ℂ =
        ∫ x, f x * (ν.diagRadonNikodym v x : ℂ) ∂ν.inducedProbMeasure := by
    rw [← ν.toPOVM.integral_diag_eq_inner_integral f v]
    have h := MeasureTheory.integral_rnDeriv_smul (ν.diag_absolutelyContinuous_inducedProbMeasure v)
      (f := fun x ↦ f x)
    exact h.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [diagRadonNikodym, Complex.real_smul, mul_comm]))
  have hi (v : EuclideanSpace ℂ ι) :
      Integrable (fun x ↦ f x * (ν.diagRadonNikodym v x : ℂ)) ν.inducedProbMeasure :=
    ((ν.integrable_diagRadonNikodym v).ofReal.smul_of_top_right
      (f.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) _)).congr
        (ae_of_all _ fun _ ↦ rfl)
  have hrhs : ∫ x, f x * ν.matrixRadonNikodym x i j ∂ν.inducedProbMeasure =
      (1 / 4 : ℂ) *
        (∫ x, f x * (ν.diagRadonNikodym (ej + ei) x : ℂ) ∂ν.inducedProbMeasure +
          Complex.I * ∫ x, f x * (ν.diagRadonNikodym (ej + Complex.I • ei) x : ℂ)
            ∂ν.inducedProbMeasure -
          ∫ x, f x * (ν.diagRadonNikodym (ej - ei) x : ℂ) ∂ν.inducedProbMeasure -
          Complex.I * ∫ x, f x * (ν.diagRadonNikodym (ej - Complex.I • ei) x : ℂ)
            ∂ν.inducedProbMeasure) := by
    have hfun : (fun x ↦ f x * ν.matrixRadonNikodym x i j) = fun x ↦
        (1 / 4 : ℂ) *
          (f x * (ν.diagRadonNikodym (ej + ei) x : ℂ) +
            Complex.I * (f x * (ν.diagRadonNikodym (ej + Complex.I • ei) x : ℂ)) -
            f x * (ν.diagRadonNikodym (ej - ei) x : ℂ) -
            Complex.I * (f x * (ν.diagRadonNikodym (ej - Complex.I • ei) x : ℂ))) := by
      funext x
      have hent : ν.matrixRadonNikodym x i j = ν.pairRadonNikodym ei ej x := rfl
      rw [hent]
      simp only [pairRadonNikodym]
      ring
    rw [hfun, integral_const_mul, integral_sub, integral_sub, integral_add,
      integral_const_mul, integral_const_mul]
    · exact hi _
    · exact (hi _).const_mul Complex.I
    · exact (hi _).add ((hi _).const_mul Complex.I)
    · exact hi _
    · exact ((hi _).add ((hi _).const_mul Complex.I)).sub (hi _)
    · exact (hi _).const_mul Complex.I
  rw [hrhs, ← hdiag, ← hdiag, ← hdiag, ← hdiag,
    ContinuousLinearMap.inner_polarization (ν.toPOVM.integral f) ei ej]

/-- Compatibility `fpsIntegral ν (f • 1) = cstarIntegral ν f`. -/
theorem fpsIntegral_scalar
    (ν : QuantumProbMeasure X (EuclideanSpace ℂ ι)) (f : C(X, ℂ)) :
    ν.fpsIntegral (scalarContinuousMap X ι f) = ν.toPOVM.cstarIntegral f := by
  have hae : (fun x ↦ CFC.sqrt (ν.matrixRadonNikodym x) * (scalarContinuousMap X ι f x) *
      CFC.sqrt (ν.matrixRadonNikodym x)) =ᵐ[ν.inducedProbMeasure]
      fun x ↦ f x • ν.matrixRadonNikodym x := by
    filter_upwards [ν.matrixRadonNikodym_nonneg_ae] with x hnn
    simp only [scalarContinuousMap_apply, mul_smul_comm, smul_mul_assoc, mul_one]
    rw [CFC.sqrt_mul_sqrt_self _ hnn]
  rw [fpsIntegral, integral_congr_ae hae]
  ext i j
  have hint : Integrable (fun x ↦ f x • ν.matrixRadonNikodym x) ν.inducedProbMeasure :=
    ν.integrable_matrixRadonNikodym.smul_of_top_right
      (f.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) _)
  have hLHS : (∫ x, f x • ν.matrixRadonNikodym x ∂ν.inducedProbMeasure) i j =
      ∫ x, f x * ν.matrixRadonNikodym x i j ∂ν.inducedProbMeasure := by
    change entryCLM i j (∫ x, f x • ν.matrixRadonNikodym x ∂ν.inducedProbMeasure) =
      ∫ x, entryCLM i j (f x • ν.matrixRadonNikodym x) ∂ν.inducedProbMeasure
    exact ((entryCLM i j).integral_comp_comm hint).symm
  rw [hLHS, ν.integral_smul_matrixRadonNikodym_entry f i j]

end ContinuousFunctions

end FarenickPloskerSmith

/-! #### Tensor amplification `QuantumProbMeasure.prodId` and `fpsIntegral_prodId_tensor_one` -/

section ProdId

variable {X : Type*} [MeasurableSpace X]

/-- Left-identity tensor amplification `A ↦ I_k ⊗ A` as a unital `⋆`-algebra homomorphism. -/
def tensorIdLeft {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] :
    CStarMatrix m m ℂ →⋆ₐ[ℂ] CStarMatrix (k × m) (k × m) ℂ where
  toFun A := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ if p.1 = q.1 then A p.2 q.2 else 0)
  map_one' := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  map_mul' A B := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases hij : i₁ = j₁
    · subst hij; simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single i₁ _ (fun h ↦ False.elim (h (Finset.mem_univ i₁)))]
      · simp
      · intro r _ hr; simp [hr.symm]
    · simp only [hij, ↓reduceIte]; symm
      apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro s _
      by_cases h1 : i₁ = r <;> by_cases h2 : r = j₁ <;> simp_all
  map_zero' := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
  map_add' A B := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (if i₁ = j₁ then (A + B) i₂ j₂ else 0) =
      (if i₁ = j₁ then A i₂ j₂ else 0) + (if i₁ = j₁ then B i₂ j₂ else 0)
    by_cases h : i₁ = j₁ <;> simp [h]
  commutes' c := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.algebraMap_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  map_star' A := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases h : i₁ = j₁ <;> simp [h, eq_comm]

@[simp] lemma tensorIdLeft_apply {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (A : CStarMatrix m m ℂ) (p q : k × m) :
    tensorIdLeft (k := k) A p q = if p.1 = q.1 then A p.2 q.2 else 0 := rfl

private lemma tensorIdLeft_sqrt {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [DecidableEq m] (A : CStarMatrix m m ℂ) (hA : 0 ≤ A) :
    CFC.sqrt (tensorIdLeft (k := k) A) = tensorIdLeft (k := k) (CFC.sqrt A) := by
  rw [CFC.sqrt_eq_iff (tensorIdLeft A) (tensorIdLeft (CFC.sqrt A))
      (map_nonneg tensorIdLeft hA) (map_nonneg tensorIdLeft (CFC.sqrt_nonneg A)),
    ← map_mul, CFC.sqrt_mul_sqrt_self A hA]

/-- Slice of a vector in `EuclideanSpace ℂ (Fin n × Fin n)` along index `i : Fin n`. -/
def sliceVec {n : ℕ} (v : EuclideanSpace ℂ (Fin n × Fin n)) (i : Fin n) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ v.ofLp (i, j)

private lemma tensorIdLeft_ofEuclideanCLM_one (n : ℕ) :
    (tensorIdLeft (k := Fin n) (CStarMatrix.ofEuclideanCLM
      (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] _))).toEuclideanCLM =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := by
  rw [show CStarMatrix.ofEuclideanCLM (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] _) = 1 from by
      rw [← CStarMatrix.toEuclideanCLM_one, CStarMatrix.ofEuclideanCLM_toEuclideanCLM],
    map_one, CStarMatrix.toEuclideanCLM_one]; rfl

/-- Tensor amplification `I_n ⊗ ω` of `ω : QuantumProbMeasure X (EuclideanSpace ℂ (Fin n))`
to `EuclideanSpace ℂ (Fin n × Fin n)`. -/
def prodId {n : ℕ} (ω : QuantumProbMeasure X (EuclideanSpace ℂ (Fin n))) :
    QuantumProbMeasure X (EuclideanSpace ℂ (Fin n × Fin n)) where
  effect B hB :=
    (tensorIdLeft (k := Fin n) (CStarMatrix.ofEuclideanCLM (ω.effect B hB))).toEuclideanCLM
  diag v := ∑ i : Fin n, ω.diag (sliceVec v i)
  diag_finite v := inferInstance
  inner_effect B hB v := by
    let A := CStarMatrix.ofEuclideanCLM (ω.effect B hB)
    have hA : A.toEuclideanCLM = ω.effect B hB := CStarMatrix.toEuclideanCLM_ofEuclideanCLM _
    have hlhs : ⟪v, (tensorIdLeft (k := Fin n) A).toEuclideanCLM v⟫_ℂ =
        ∑ i : Fin n, ⟪sliceVec v i, ω.effect B hB (sliceVec v i)⟫_ℂ := by
      rw [CStarMatrix.inner_toEuclideanCLM_apply]
      have hslice (i : Fin n) : ⟪sliceVec v i, ω.effect B hB (sliceVec v i)⟫_ℂ =
          ∑ j : Fin n, ∑ l : Fin n, star (v.ofLp (i, j)) * A j l * v.ofLp (i, l) := by
        conv_lhs => rw [← hA, CStarMatrix.inner_toEuclideanCLM_apply]
        simp [sliceVec]
      simp_rw [hslice, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_eq_single i₁ _ (fun hi ↦ False.elim (hi (Finset.mem_univ i₁)))]
      · simp
      · intro j₁ _ hj₁; simp [hj₁.symm]
    rw [hlhs]
    simp_rw [ω.inner_effect, measure_finset_sum_apply,
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top (μ := ω.diag (sliceVec v i)) (s := B)]
    push_cast; rfl
  effect_univ_le := by rw [ω.effect_univ]; exact le_of_eq (tensorIdLeft_ofEuclideanCLM_one n)
  effect_univ := by rw [ω.effect_univ]; exact tensorIdLeft_ofEuclideanCLM_one n

private lemma sliceVec_single {n : ℕ} (i₀ j₀ i : Fin n) :
    sliceVec (EuclideanSpace.single (i₀, j₀) (1 : ℂ)) i =
      if i = i₀ then EuclideanSpace.single j₀ (1 : ℂ) else 0 := by
  ext j
  by_cases hi : i = i₀
  · subst hi; simp [sliceVec, PiLp.single_apply, Prod.mk.injEq]
  · simp [sliceVec, hi, Prod.mk.injEq]

/-- The induced probability measure of `prodId ω` coincides with `ω.inducedProbMeasure`. -/
theorem inducedProbMeasure_prodId {n : ℕ} [NeZero n]
    (ω : QuantumProbMeasure X (EuclideanSpace ℂ (Fin n))) :
    (prodId ω).inducedProbMeasure = ω.inducedProbMeasure := by
  ext B hB
  rw [inducedProbMeasure, inducedProbMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_finset_sum_apply, measure_finset_sum_apply, Fintype.sum_prod_type]
  have hterm (i₀ j₀ : Fin n) :
      (prodId ω).diag (EuclideanSpace.single (i₀, j₀) 1) B =
        ω.diag (EuclideanSpace.single j₀ 1) B := by
    change (∑ i : Fin n, ω.diag (sliceVec (EuclideanSpace.single (i₀, j₀) 1) i)) B = _
    rw [measure_finset_sum_apply,
      Finset.sum_eq_single i₀ _ (fun h ↦ False.elim (h (Finset.mem_univ i₀)))]
    · rw [sliceVec_single]; simp only [↓reduceIte]
    · intro i _ hi; rw [sliceVec_single]; simp [hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; push_cast; field_simp [hn]

private lemma matrixRadonNikodym_prodId_ae {n : ℕ} [NeZero n]
    (ω : QuantumProbMeasure X (EuclideanSpace ℂ (Fin n))) :
    (prodId ω).matrixRadonNikodym =ᵐ[ω.inducedProbMeasure]
      fun x ↦ tensorIdLeft (k := Fin n) (ω.matrixRadonNikodym x) := by
  let μ := ω.inducedProbMeasure
  have hμ : (prodId ω).inducedProbMeasure = μ := inducedProbMeasure_prodId ω
  have hf : Integrable (prodId ω).matrixRadonNikodym μ :=
    hμ ▸ (prodId ω).integrable_matrixRadonNikodym
  let T : CStarMatrix (Fin n) (Fin n) ℂ →L[ℂ]
      CStarMatrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    { toLinearMap := (tensorIdLeft (k := Fin n)).toLinearMap
      cont := by
        have hM : Continuous fun A : CStarMatrix (Fin n) (Fin n) ℂ ↦
            Matrix.of fun p q : Fin n × Fin n ↦ if p.1 = q.1 then A p.2 q.2 else 0 := by
          change Continuous fun (A : CStarMatrix (Fin n) (Fin n) ℂ) (p q : Fin n × Fin n) ↦
            if p.1 = q.1 then A p.2 q.2 else 0
          refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
          by_cases h : p.1 = q.1
          · simp only [h, ↓reduceIte]
            exact ((continuous_apply q.2).comp (continuous_apply p.2)).comp
              (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := ℂ)).symm.continuous
          · simp only [h, ↓reduceIte]; exact continuous_const
        exact (CStarMatrix.ofMatrixL (m := Fin n × Fin n) (n := Fin n × Fin n)
          (A := ℂ)).continuous.comp hM }
  have hg : Integrable (fun x ↦ tensorIdLeft (k := Fin n) (ω.matrixRadonNikodym x)) μ :=
    T.integrable_comp ω.integrable_matrixRadonNikodym
  have hent (p q : Fin n × Fin n) :
      (fun x ↦ (prodId ω).matrixRadonNikodym x p q) =ᵐ[μ]
        fun x ↦ (tensorIdLeft (k := Fin n) (ω.matrixRadonNikodym x) p q) := by
    refine ae_eq_of_forall_setIntegral_eq_complex
      ((entryCLM p q).integrable_comp hf) ((entryCLM p q).integrable_comp hg) fun B hB ↦ ?_
    have h1 : ∫ x in B, (prodId ω).matrixRadonNikodym x p q ∂μ =
        tensorIdLeft (k := Fin n) (CStarMatrix.ofEuclideanCLM (ω.effect B hB)) p q := by
      have hset := (prodId ω).setIntegral_matrixRadonNikodym B hB
      rw [hμ] at hset
      rw [show (∫ x in B, (prodId ω).matrixRadonNikodym x p q ∂μ) =
          entryCLM p q (∫ x in B, (prodId ω).matrixRadonNikodym x ∂μ) from
          (entryCLM p q).integral_comp_comm (hf.integrableOn (s := B)), hset]
      change CStarMatrix.ofEuclideanCLM ((tensorIdLeft (k := Fin n)
        (CStarMatrix.ofEuclideanCLM (ω.effect B hB))).toEuclideanCLM) p q = _
      rw [CStarMatrix.ofEuclideanCLM_toEuclideanCLM]
    have h2 : ∫ x in B, tensorIdLeft (k := Fin n) (ω.matrixRadonNikodym x) p q ∂μ =
        tensorIdLeft (k := Fin n) (CStarMatrix.ofEuclideanCLM (ω.effect B hB)) p q := by
      rw [show (∫ x in B, tensorIdLeft (k := Fin n) (ω.matrixRadonNikodym x) p q ∂μ) =
          entryCLM p q (T (∫ x in B, ω.matrixRadonNikodym x ∂μ)) by
        rw [← T.integral_comp_comm ω.integrable_matrixRadonNikodym.integrableOn]
        exact (entryCLM p q).integral_comp_comm (hg.integrableOn (s := B)),
        ω.setIntegral_matrixRadonNikodym B hB]; rfl
    exact h1.trans h2.symm
  filter_upwards [ae_all_iff.2 fun r : (Fin n × Fin n) × (Fin n × Fin n) ↦ hent r.1 r.2] with x hx
  ext p q; exact hx (p, q)

lemma continuous_blockTensor {X : Type*} [TopologicalSpace X] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) C(X, ℂ)) :
    Continuous fun x ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        G i j x • (1 : CStarMatrix (Fin n) (Fin n) ℂ))) := by
  have heq : (fun x ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        G i j x • (1 : CStarMatrix (Fin n) (Fin n) ℂ)))) =
      fun x ↦ CStarMatrix.ofMatrixL (m := Fin n × Fin n) (n := Fin n × Fin n) (A := ℂ)
        (Matrix.of fun p q : Fin n × Fin n ↦ if p.2 = q.2 then G p.1 q.1 x else 0) := by
    funext x; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [CStarMatrix.one_apply, smul_eq_mul]; rfl
  rw [heq]
  have hM : Continuous fun x ↦ Matrix.of fun p q : Fin n × Fin n ↦
      if p.2 = q.2 then G p.1 q.1 x else 0 := by
    change Continuous fun x (p q : Fin n × Fin n) ↦ if p.2 = q.2 then G p.1 q.1 x else 0
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    by_cases h : p.2 = q.2
    · simp only [h, ↓reduceIte]; exact (G p.1 q.1).continuous
    · simp only [h, ↓reduceIte]; exact continuous_const
  exact (CStarMatrix.ofMatrixL (m := Fin n × Fin n) (n := Fin n × Fin n)
    (A := ℂ)).continuous.comp hM

/-- **Farenick–Plosker–Smith tensor amplification identity**: evaluating `fpsIntegral (prodId ω)`
at `x ↦ blockNonUnitalStarAlgEquiv (ofMatrix (Matrix.of fun i j ↦ G i j x • 1))` equals
`blockNonUnitalStarAlgEquiv (ofMatrix (G.map ω.toPOVM.cstarIntegral))`. -/
theorem fpsIntegral_prodId_tensor_one {n : ℕ} [NeZero n]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (ω : QuantumProbMeasure X (EuclideanSpace ℂ (Fin n)))
    (G : Matrix (Fin n) (Fin n) C(X, ℂ)) :
    (prodId ω).fpsIntegral
        ⟨fun x ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
              G i j x • (1 : CStarMatrix (Fin n) (Fin n) ℂ))),
          continuous_blockTensor G⟩ =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (G.map ω.toPOVM.cstarIntegral)) := by
  let μ := ω.inducedProbMeasure
  have hμ : (prodId ω).inducedProbMeasure = μ := inducedProbMeasure_prodId ω
  let F : C(X, CStarMatrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
    ⟨fun x ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          G i j x • (1 : CStarMatrix (Fin n) (Fin n) ℂ))),
      continuous_blockTensor G⟩
  have hF_entry (x : X) (i₁ i₂ j₁ j₂ : Fin n) :
      F x (i₁, i₂) (j₁, j₂) = if i₂ = j₂ then G i₁ j₁ x else 0 := by
    simp [F, CStarMatrix.one_apply, smul_eq_mul]
  let rhsFn : X → CStarMatrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun x ↦
    CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ G i j x • ω.matrixRadonNikodym x))
  have hint_eq :
      (fun x ↦ CFC.sqrt ((prodId ω).matrixRadonNikodym x) * F x *
          CFC.sqrt ((prodId ω).matrixRadonNikodym x)) =ᵐ[μ] rhsFn := by
    filter_upwards [matrixRadonNikodym_prodId_ae ω, ω.matrixRadonNikodym_nonneg_ae]
      with x hprod hnn
    rw [hprod, tensorIdLeft_sqrt _ hnn]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [rhsFn, CStarMatrix.mul_apply, Fintype.sum_prod_type, tensorIdLeft_apply, hF_entry,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      CStarMatrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j₁ _ (fun h ↦ False.elim (h (Finset.mem_univ j₁)))]
    · simp only [↓reduceIte]
      have hinner (k : Fin n) :
          (∑ l₁ : Fin n, ∑ l₂ : Fin n,
            (if i₁ = l₁ then CFC.sqrt (ω.matrixRadonNikodym x) i₂ l₂ else 0) *
              (if l₂ = k then G l₁ j₁ x else 0)) =
            CFC.sqrt (ω.matrixRadonNikodym x) i₂ k * G i₁ j₁ x := by
        rw [Finset.sum_eq_single i₁ _ (fun h ↦ False.elim (h (Finset.mem_univ i₁)))]
        · rw [Finset.sum_eq_single k _ (fun h ↦ False.elim (h (Finset.mem_univ k)))]
          · simp
          · intro l₂ _ hl; simp [hl]
        · intro l₁ _ hl; simp [hl.symm]
      simp_rw [hinner]
      have hmul : (∑ k : Fin n, CFC.sqrt (ω.matrixRadonNikodym x) i₂ k * G i₁ j₁ x *
          CFC.sqrt (ω.matrixRadonNikodym x) k j₂) =
          G i₁ j₁ x * (CFC.sqrt (ω.matrixRadonNikodym x) *
            CFC.sqrt (ω.matrixRadonNikodym x)) i₂ j₂ := by
        rw [CStarMatrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, CFC.sqrt_mul_sqrt_self _ hnn]
    · intro k₁ _ hk; exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [hk]
  have hint_rhs : Integrable rhsFn μ := by
    have hsum_fn : rhsFn = fun x ↦ ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (rhsFn x p q) •
          (CStarMatrix.stdBasis p q : CStarMatrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
      ext x a b
      rw [CStarMatrix.sum_apply]
      simp_rw [CStarMatrix.sum_apply, CStarMatrix.smul_apply,
        CStarMatrix.stdBasis_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a _ (fun ha ↦ False.elim (ha (Finset.mem_univ a))),
        Finset.sum_eq_single b _ (fun hb ↦ False.elim (hb (Finset.mem_univ b)))]
      · simp
      · intro q _ hqb; simp [hqb]
      · intro p _ hpa; exact Finset.sum_eq_zero fun q _ ↦ by simp [hpa]
    rw [hsum_fn]
    refine integrable_finset_sum' _ fun p _ ↦ integrable_finset_sum' _ fun q _ ↦ ?_
    have hent : Integrable (fun x ↦ G p.1 q.1 x * ω.matrixRadonNikodym x p.2 q.2) μ :=
      ((entryCLM p.2 q.2).integrable_comp ω.integrable_matrixRadonNikodym).smul_of_top_right
        ((G p.1 q.1).continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) _)
    exact hent.smul_const _
  rw [fpsIntegral, hμ, integral_congr_ae hint_eq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have he : (∫ x, rhsFn x ∂μ) (i₁, i₂) (j₁, j₂) =
      ∫ x, G i₁ j₁ x * ω.matrixRadonNikodym x i₂ j₂ ∂μ := by
    change entryCLM (i₁, i₂) (j₁, j₂) (∫ x, rhsFn x ∂μ) =
      ∫ x, entryCLM (i₁, i₂) (j₁, j₂) (rhsFn x) ∂μ
    exact ((entryCLM (i₁, i₂) (j₁, j₂)).integral_comp_comm hint_rhs).symm
  rw [he, ω.integral_smul_matrixRadonNikodym_entry (G i₁ j₁) i₂ j₂]; simp

end ProdId

/-! ### Part 4: Concrete 2-Point Non-Projective Qubit Witness on `Bool` -/

section BoolWitness

/-- First effect matrix `A₀ = (1/2) I₂ + (1/4) σ_x` of the qubit witness on `Bool`. -/
def qubitEffectFalse : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2]

/-- Second effect matrix `A₁ = (1/2) I₂ - (1/4) σ_x` of the qubit witness on `Bool`. -/
def qubitEffectTrue : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![(1 / 2 : ℂ), -(1 / 4); -(1 / 4), 1 / 2]

lemma qubitEffectFalse_nonneg : 0 ≤ qubitEffectFalse := by
  let R₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![(1 : ℂ), 1; 0, 0]
  rw [show qubitEffectFalse = (1 / 4 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
      (1 / 4 : ℝ) • (star R₀ * R₀) by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitEffectFalse, R₀, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        Complex.real_smul] <;> norm_num]
  exact add_nonneg (smul_nonneg (by norm_num) zero_le_one)
    (smul_nonneg (by norm_num) (star_mul_self_nonneg _))

lemma qubitEffectTrue_nonneg : 0 ≤ qubitEffectTrue := by
  let R₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![(1 : ℂ), -1; 0, 0]
  rw [show qubitEffectTrue = (1 / 4 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
      (1 / 4 : ℝ) • (star R₁ * R₁) by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitEffectTrue, R₁, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        Complex.real_smul] <;> norm_num]
  exact add_nonneg (smul_nonneg (by norm_num) zero_le_one)
    (smul_nonneg (by norm_num) (star_mul_self_nonneg _))

@[simp]
lemma qubitEffectFalse_add_qubitEffectTrue : qubitEffectFalse + qubitEffectTrue = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qubitEffectFalse, qubitEffectTrue] <;> norm_num

private lemma inner_nonneg_of_clm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (v : H) :
    0 ≤ (⟪v, T v⟫_ℂ).re ∧ (⟪v, T v⟫_ℂ).im = 0 := by
  have hp : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hT
  refine ⟨hp.re_inner_nonneg_right v, ?_⟩
  have hsym : ContinuousLinearMap.adjoint T = T :=
    (ContinuousLinearMap.isSelfAdjoint_iff' (𝕜 := ℂ)).1 hp.isSelfAdjoint
  have hc : star ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := inner_conj_symm _ _
  conv_lhs at hc => rw [← hsym, ContinuousLinearMap.adjoint_inner_left]
  have him2 := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at him2; linarith

/-- Concrete 2-point non-projective qubit `QuantumProbMeasure` on `Bool` acting on
`EuclideanSpace ℂ (Fin 2)`. -/
def qubitBoolQPM : QuantumProbMeasure Bool (EuclideanSpace ℂ (Fin 2)) where
  effect B _ :=
    @ite _ (false ∈ B) (Classical.propDecidable _) qubitEffectFalse.toEuclideanCLM 0 +
      @ite _ (true ∈ B) (Classical.propDecidable _) qubitEffectTrue.toEuclideanCLM 0
  diag v :=
    ENNReal.ofReal (⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ).re • Measure.dirac false +
      ENNReal.ofReal (⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ).re • Measure.dirac true
  diag_finite v := ⟨by
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩⟩
  inner_effect B _ v := by
    classical
    have h0 := inner_nonneg_of_clm_nonneg
      ((CStarMatrix.toEuclideanCLM_nonneg_iff _).2 qubitEffectFalse_nonneg) v
    have h1 := inner_nonneg_of_clm_nonneg
      ((CStarMatrix.toEuclideanCLM_nonneg_iff _).2 qubitEffectTrue_nonneg) v
    have hc0 : ((⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ).re : ℂ) =
        ⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ := Complex.ext rfl h0.2.symm
    have hc1 : ((⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ).re : ℂ) =
        ⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ := Complex.ext rfl h1.2.symm
    have hm0 : ENNReal.ofReal (⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ).re *
        B.indicator 1 false ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hf : false ∈ B <;> simp [hf])
    have hm1 : ENNReal.ofReal (⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ).re *
        B.indicator 1 true ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases ht : true ∈ B <;> simp [ht])
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    rw [ENNReal.toReal_add hm0 hm1, ENNReal.toReal_mul, ENNReal.toReal_mul]
    by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
    · rw [Set.indicator_of_mem hf, Set.indicator_of_mem ht]
      simp only [hf, ht, ↓reduceIte, Pi.one_apply, ENNReal.toReal_one, mul_one,
        ENNReal.toReal_ofReal h0.1, ENNReal.toReal_ofReal h1.1, Complex.ofReal_add, hc0, hc1,
        inner_add_right]
    · rw [Set.indicator_of_mem hf, Set.indicator_of_notMem ht]
      simp only [hf, ht, ↓reduceIte, Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero,
        mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal h0.1, hc0, zero_apply]
    · rw [Set.indicator_of_notMem hf, Set.indicator_of_mem ht]
      simp only [hf, ht, ↓reduceIte, Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_zero,
        mul_one, mul_zero, zero_add, ENNReal.toReal_ofReal h1.1, hc1, zero_apply]
    · rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem ht]
      simp only [hf, ht, ↓reduceIte, ENNReal.toReal_zero, mul_zero, add_zero,
        Complex.ofReal_zero, zero_apply, inner_zero_right]
  effect_univ_le := by
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← CStarMatrix.toEuclideanCLM_add, qubitEffectFalse_add_qubitEffectTrue,
      CStarMatrix.toEuclideanCLM_one]; rfl
  effect_univ := by
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← CStarMatrix.toEuclideanCLM_add, qubitEffectFalse_add_qubitEffectTrue,
      CStarMatrix.toEuclideanCLM_one]; rfl

theorem qubitBoolQPM_effect_univ :
    qubitBoolQPM.effect Set.univ MeasurableSet.univ =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := qubitBoolQPM.effect_univ

private lemma qubitBoolQPM_effect_singleton (b : Bool) :
    qubitBoolQPM.effect {b} (measurableSet_singleton b) =
      (if b = true then qubitEffectTrue else qubitEffectFalse).toEuclideanCLM := by
  cases b <;> dsimp [qubitBoolQPM] <;>
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      add_zero, zero_add]

/-- `qubitBoolQPM` is genuinely non-projective: `E({false})^2 ≠ E({false})`. -/
theorem qubitBoolQPM_not_pvm :
    qubitBoolQPM.effect {false} (measurableSet_singleton false) *
        qubitBoolQPM.effect {false} (measurableSet_singleton false) ≠
      qubitBoolQPM.effect {false} (measurableSet_singleton false) := by
  rw [qubitBoolQPM_effect_singleton false]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← CStarMatrix.toEuclideanCLM_mul]; intro h
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (by simpa only [CStarMatrix.ofEuclideanCLM_toEuclideanCLM] using
      congrArg CStarMatrix.ofEuclideanCLM h)
  simp [qubitEffectFalse, CStarMatrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00

/-- Exact formula `cstarIntegral qubitBoolQPM f = f false • A₀ + f true • A₁`. -/
@[simp]
theorem qubitBoolQPM_cstarIntegral_apply (f : C(Bool, ℂ)) :
    qubitBoolQPM.toPOVM.cstarIntegral f =
      f false • qubitEffectFalse + f true • qubitEffectTrue := by
  have hop : (qubitBoolQPM.toPOVM.cstarIntegral f).toEuclideanCLM =
      (f false • qubitEffectFalse + f true • qubitEffectTrue).toEuclideanCLM := by
    rw [POVM.cstarIntegral_def, CStarMatrix.toEuclideanCLM_ofEuclideanCLM,
      CStarMatrix.toEuclideanCLM_add, CStarMatrix.toEuclideanCLM_smul,
      CStarMatrix.toEuclideanCLM_smul]
    refine ContinuousLinearMap.eq_of_diagonal _ _ fun v ↦ ?_
    rw [← qubitBoolQPM.toPOVM.integral_diag_eq_inner_integral f v]
    have h0 := inner_nonneg_of_clm_nonneg
      ((CStarMatrix.toEuclideanCLM_nonneg_iff _).2 qubitEffectFalse_nonneg) v
    have h1 := inner_nonneg_of_clm_nonneg
      ((CStarMatrix.toEuclideanCLM_nonneg_iff _).2 qubitEffectTrue_nonneg) v
    have hc0 : ((⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ).re : ℂ) =
        ⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ := Complex.ext rfl h0.2.symm
    have hc1 : ((⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ).re : ℂ) =
        ⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ := Complex.ext rfl h1.2.symm
    change ∫ x, f x ∂(ENNReal.ofReal (⟪v, qubitEffectFalse.toEuclideanCLM v⟫_ℂ).re •
        Measure.dirac false +
      ENNReal.ofReal (⟪v, qubitEffectTrue.toEuclideanCLM v⟫_ℂ).re • Measure.dirac true) = _
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h0.1, ENNReal.toReal_ofReal h1.1, Complex.real_smul, Complex.real_smul,
      hc0, hc1]
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]; ring
  simpa only [CStarMatrix.ofEuclideanCLM_toEuclideanCLM] using
    congrArg CStarMatrix.ofEuclideanCLM hop

/-- The induced CP map of `qubitBoolQPM` is non-multiplicative on `C(Bool, ℂ)` (`f₀^2 = f₀` yet
`Φ(f₀^2) ≠ Φ(f₀)^2`). -/
theorem qubitBoolQPM_not_multiplicative :
    let f₀ : C(Bool, ℂ) := ⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
    f₀ * f₀ = f₀ ∧
      qubitBoolQPM.toPOVM.cstarToCompletelyPositiveMap (f₀ * f₀) ≠
        qubitBoolQPM.toPOVM.cstarToCompletelyPositiveMap f₀ *
          qubitBoolQPM.toPOVM.cstarToCompletelyPositiveMap f₀ := by
  intro f₀
  have hsq : f₀ * f₀ = f₀ := by ext b; cases b <;> simp [f₀]
  refine ⟨hsq, ?_⟩
  rw [hsq, POVM.cstarToCompletelyPositiveMap_apply, qubitBoolQPM_cstarIntegral_apply]
  have hf0 : f₀ false = 1 := rfl; have hf1 : f₀ true = 0 := rfl
  rw [hf0, hf1, one_smul, zero_smul, add_zero]; intro h
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [qubitEffectFalse, CStarMatrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00

private lemma qubitBoolQPM_inducedProbMeasure :
    qubitBoolQPM.inducedProbMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac false +
        ENNReal.ofReal (1 / 2) • Measure.dirac true := by
  ext B _
  rw [inducedProbMeasure, smul_apply, smul_eq_mul, measure_finset_sum_apply, Fin.sum_univ_two]
  have hdiag (i : Fin 2) (A : CStarMatrix (Fin 2) (Fin 2) ℂ)
      (hA : A 0 0 = 1 / 2 ∧ A 1 1 = 1 / 2) :
      ⟪EuclideanSpace.single i (1 : ℂ),
        A.toEuclideanCLM (EuclideanSpace.single i 1)⟫_ℂ = 1 / 2 := by
    rw [show (EuclideanSpace.single i (1 : ℂ)) = PiLp.single 2 i 1 from rfl,
      CStarMatrix.inner_toEuclideanCLM_single]; fin_cases i <;> simp [hA]
  change ENNReal.ofReal (1 / (Fintype.card (Fin 2) : ℝ)) *
      ((qubitBoolQPM.diag (EuclideanSpace.single 0 1) B) +
        (qubitBoolQPM.diag (EuclideanSpace.single 1 1) B)) = _
  simp only [qubitBoolQPM, hdiag 0 qubitEffectFalse ⟨rfl, rfl⟩,
    hdiag 0 qubitEffectTrue ⟨rfl, rfl⟩, hdiag 1 qubitEffectFalse ⟨rfl, rfl⟩,
    hdiag 1 qubitEffectTrue ⟨rfl, rfl⟩, add_apply, smul_apply, smul_eq_mul,
    Fintype.card_fin, Measure.dirac_apply, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
    simp only [hf, ht, Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply,
      not_false_eq_true, mul_one, mul_zero, add_zero, zero_add]
  · rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num [ENNReal.ofReal_one]
  · norm_num [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  · norm_num [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]

/-- Closed-form square root of `qubitEffectFalse`. -/
def qubitSqrtFalse : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![((Real.sqrt 3 + 1) / 4 : ℂ), ((Real.sqrt 3 - 1) / 4 : ℂ);
    ((Real.sqrt 3 - 1) / 4 : ℂ), ((Real.sqrt 3 + 1) / 4 : ℂ)]

/-- Closed-form square root of `qubitEffectTrue`. -/
def qubitSqrtTrue : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![((Real.sqrt 3 + 1) / 4 : ℂ), -((Real.sqrt 3 - 1) / 4 : ℂ);
    -((Real.sqrt 3 - 1) / 4 : ℂ), ((Real.sqrt 3 + 1) / 4 : ℂ)]

private lemma sqrt3_sub_one_div4_nonneg : 0 ≤ (Real.sqrt 3 - 1) / 4 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma cfc_sqrt_qubitEffectFalse : CFC.sqrt qubitEffectFalse = qubitSqrtFalse := by
  let R₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![(1 : ℂ), 1; 0, 0]
  have hnn : 0 ≤ qubitSqrtFalse := by
    rw [show qubitSqrtFalse = (1 / 2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sqrt 3 - 1) / 4 : ℝ) • (star R₀ * R₀) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qubitSqrtFalse, R₀, CStarMatrix.mul_apply, CStarMatrix.star_apply,
          Complex.real_smul] <;> ring]
    exact add_nonneg (smul_nonneg (by norm_num) zero_le_one)
      (smul_nonneg sqrt3_sub_one_div4_nonneg (star_mul_self_nonneg _))
  have hsq : qubitSqrtFalse * qubitSqrtFalse = qubitEffectFalse := by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitSqrtFalse, qubitEffectFalse, CStarMatrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination (norm := ring) (1 / 8 : ℂ) * hs3
  exact (CFC.sqrt_eq_iff qubitEffectFalse qubitSqrtFalse qubitEffectFalse_nonneg hnn).2 hsq

private lemma cfc_sqrt_qubitEffectTrue : CFC.sqrt qubitEffectTrue = qubitSqrtTrue := by
  let R₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![(1 : ℂ), -1; 0, 0]
  have hnn : 0 ≤ qubitSqrtTrue := by
    rw [show qubitSqrtTrue = (1 / 2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
        ((Real.sqrt 3 - 1) / 4 : ℝ) • (star R₁ * R₁) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [qubitSqrtTrue, R₁, CStarMatrix.mul_apply, CStarMatrix.star_apply,
          Complex.real_smul] <;> ring]
    exact add_nonneg (smul_nonneg (by norm_num) zero_le_one)
      (smul_nonneg sqrt3_sub_one_div4_nonneg (star_mul_self_nonneg _))
  have hsq : qubitSqrtTrue * qubitSqrtTrue = qubitEffectTrue := by
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitSqrtTrue, qubitEffectTrue, CStarMatrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (norm := ring) (1 / 8 : ℂ) * hs3
    · linear_combination (norm := ring) -(1 / 8 : ℂ) * hs3
    · linear_combination (norm := ring) -(1 / 8 : ℂ) * hs3
    · linear_combination (norm := ring) (1 / 8 : ℂ) * hs3
  exact (CFC.sqrt_eq_iff qubitEffectTrue qubitSqrtTrue qubitEffectTrue_nonneg hnn).2 hsq

/-- Explicit evaluation of `qubitBoolQPM.fpsIntegral F` for any
`F : C(Bool, CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem qubitBoolQPM_fpsIntegral_apply (F : C(Bool, CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    qubitBoolQPM.fpsIntegral F =
      qubitSqrtFalse * F false * qubitSqrtFalse + qubitSqrtTrue * F true * qubitSqrtTrue := by
  have hμ := qubitBoolQPM_inducedProbMeasure
  have hsingleton (b : Bool) (A : CStarMatrix (Fin 2) (Fin 2) ℂ)
      (heff : qubitBoolQPM.effect {b} (measurableSet_singleton b) = A.toEuclideanCLM) :
      qubitBoolQPM.matrixRadonNikodym b = (2 : ℝ) • A := by
    have hset := qubitBoolQPM.setIntegral_matrixRadonNikodym {b} (measurableSet_singleton b)
    have hdirac_res (a : Bool) :
        (Measure.dirac a).restrict {b} = if a = b then Measure.dirac a else 0 := by
      ext s hs; simp only [Measure.restrict_apply hs, Measure.dirac_apply]
      by_cases h2 : a = b
      · subst h2; by_cases h1 : a ∈ s <;> simp [h1]
      · simp [h2]
    rw [hμ, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hdirac_res false, hdirac_res true] at hset
    have heff' : CStarMatrix.ofEuclideanCLM (qubitBoolQPM.effect {b} (measurableSet_singleton b)) =
        A := by rw [heff, CStarMatrix.ofEuclideanCLM_toEuclideanCLM]
    have h1 : (1 / 2 : ℝ) • qubitBoolQPM.matrixRadonNikodym b = A := by
      cases b
      · simp only [↓reduceIte, Bool.true_eq_false, smul_zero, add_zero, integral_smul_measure,
          integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), heff'] at hset
        exact hset
      · simp only [↓reduceIte, Bool.false_eq_true, smul_zero, zero_add, integral_smul_measure,
          integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), heff'] at hset
        exact hset
    rw [← h1, smul_smul]; norm_num
  have hrn0 := hsingleton false qubitEffectFalse
    (by simpa using qubitBoolQPM_effect_singleton false)
  have hrn1 := hsingleton true qubitEffectTrue
    (by simpa using qubitBoolQPM_effect_singleton true)
  have hsq_smul {A S : CStarMatrix (Fin 2) (Fin 2) ℂ} (hA : 0 ≤ A) (hS : CFC.sqrt A = S) :
      CFC.sqrt ((2 : ℝ) • A) = (Real.sqrt 2 : ℝ) • S := by
    have hnn : 0 ≤ (Real.sqrt 2 : ℝ) • S :=
      smul_nonneg (Real.sqrt_nonneg 2) (hS ▸ CFC.sqrt_nonneg A)
    have hmul : ((Real.sqrt 2 : ℝ) • S) * ((Real.sqrt 2 : ℝ) • S) = (2 : ℝ) • A := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Real.mul_self_sqrt (by norm_num), ← hS, CFC.sqrt_mul_sqrt_self A hA]
    exact (CFC.sqrt_eq_iff ((2 : ℝ) • A) ((Real.sqrt 2 : ℝ) • S)
      (smul_nonneg (by norm_num) hA) hnn).2 hmul
  have hs0 := hrn0 ▸ hsq_smul qubitEffectFalse_nonneg cfc_sqrt_qubitEffectFalse
  have hs1 := hrn1 ▸ hsq_smul qubitEffectTrue_nonneg cfc_sqrt_qubitEffectTrue
  rw [fpsIntegral, hμ, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), hs0, hs1,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  ext i j
  change (1 / 2 : ℝ) • (Real.sqrt 2 : ℝ) • (Real.sqrt 2 : ℝ) •
      (qubitSqrtFalse * F false * qubitSqrtFalse) i j +
    (1 / 2 : ℝ) • (Real.sqrt 2 : ℝ) • (Real.sqrt 2 : ℝ) •
      (qubitSqrtTrue * F true * qubitSqrtTrue) i j =
    (qubitSqrtFalse * F false * qubitSqrtFalse) i j +
      (qubitSqrtTrue * F true * qubitSqrtTrue) i j
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination
    (1 / 2 : ℂ) * (qubitSqrtFalse * F false * qubitSqrtFalse) i j * h2 +
    (1 / 2 : ℂ) * (qubitSqrtTrue * F true * qubitSqrtTrue) i j * h2

/-- Separating non-scalar matrix witness: `F₀ := (false ↦ E₀₀, true ↦ 0)` satisfies
`qubitBoolQPM.fpsIntegral F₀ ∉ Set.range qubitBoolQPM.toPOVM.cstarIntegral`. -/
theorem qubitBoolQPM_fpsIntegral_nonscalar_not_range_cstarIntegral :
    let F₀ : C(Bool, CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      ⟨fun b ↦ if b then 0 else CStarMatrix.stdBasis 0 0, continuous_of_discreteTopology⟩
    ∀ f : C(Bool, ℂ), qubitBoolQPM.fpsIntegral F₀ ≠ qubitBoolQPM.toPOVM.cstarIntegral f := by
  intro F₀ f heq
  have hdiag :
      qubitBoolQPM.toPOVM.cstarIntegral f 0 0 = qubitBoolQPM.toPOVM.cstarIntegral f 1 1 := by
    simp [qubitEffectFalse, qubitEffectTrue]
  have hfps := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0 - M 1 1) heq
  rw [sub_eq_zero.2 hdiag, qubitBoolQPM_fpsIntegral_apply] at hfps
  have hf0 : F₀ false = CStarMatrix.stdBasis 0 0 := rfl; have hf1 : F₀ true = 0 := rfl
  rw [hf0, hf1, mul_zero, zero_mul, add_zero] at hfps
  have h00 : qubitSqrtFalse 0 0 = (Real.sqrt 3 + 1) / 4 := rfl
  have h01 : qubitSqrtFalse 0 1 = (Real.sqrt 3 - 1) / 4 := rfl
  have h10 : qubitSqrtFalse 1 0 = (Real.sqrt 3 - 1) / 4 := rfl
  have h11 : qubitSqrtFalse 1 1 = (Real.sqrt 3 + 1) / 4 := rfl
  have hdiff : (qubitSqrtFalse * CStarMatrix.stdBasis (0 : Fin 2) 0 * qubitSqrtFalse) 0 0 -
      (qubitSqrtFalse * CStarMatrix.stdBasis (0 : Fin 2) 0 * qubitSqrtFalse) 1 1 =
      (Real.sqrt 3 : ℂ) / 4 := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply, Fin.sum_univ_two,
      h00, h01, h10, h11]; norm_num; ring
  rw [hdiff] at hfps
  exact (div_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne')
    (by norm_num)) hfps

end BoolWitness
end QuantumProbMeasure
end MeasureTheory
