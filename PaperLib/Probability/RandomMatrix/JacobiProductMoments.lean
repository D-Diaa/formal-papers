/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.TruncatedUnitary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Topology.Instances.Matrix

/-!
# Contour-Integral Exponential Moment Formulas for Truncated Unitary Products

Ordered products `X_{T - 1} ⋯ X_0` of independent `√L_τ`-scaled truncated Haar unitary matrices,
continuity and integrability of power-sum exponential moments of their squared singular values,
iterated cycle integrals and admissible nested moment contours, the rational contour integrand for
the joint exponential moment formula, unconditional rank-one multi-factor moment identities, and
sharpness of the pole-enclosure contour condition, proved under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.matrixOrderedProd`,
  `PaperLib.ProbabilityTheory.continuous_matrixOrderedProd`,
  `PaperLib.ProbabilityTheory.measurable_matrixOrderedProd`,
  `PaperLib.ProbabilityTheory.continuous_singularValues_toEuclideanLin`,
  `PaperLib.ProbabilityTheory.singularValues_toEuclideanLin_fin_one`,
  `PaperLib.ProbabilityTheory.truncatedUnitarySingularValueMoment`,
  `PaperLib.ProbabilityTheory.integrable_prod_sum_singularValues_sq_rpow`: reverse-ordered matrix
  product `X_{T - 1} ⋯ X_0`, continuity of singular values, joint power-sum moment functional,
  and integrability under independent scaled truncated unitary laws.
* `PaperLib.ProbabilityTheory.iteratedCycleIntegral`,
  `PaperLib.ProbabilityTheory.IsAdmissibleMomentContour`,
  `PaperLib.ProbabilityTheory.isAdmissibleMomentContour_circleCycle`,
  `PaperLib.ProbabilityTheory.isAdmissibleMomentContour_dim_one_circle`: iterated `m`-fold contour
  cycle integrals and admissible nested cycle configurations.
* `PaperLib.ProbabilityTheory.truncatedUnitaryMomentIntegrand`: rational contour integrand for
  the joint exponential moment formula.
* `PaperLib.ProbabilityTheory.truncatedUnitaryMomentFormula_dim_one`,
  `PaperLib.ProbabilityTheory.truncatedUnitaryMomentFormula_one_one`,
  `PaperLib.ProbabilityTheory.truncatedUnitaryMomentFormula_one_two`,
  `PaperLib.ProbabilityTheory.truncatedUnitaryMomentFormula_not_of_outside_contour`: unconditional
  rank-one moment formula for arbitrary `T` (and `T = 1, 2`) and pole-enclosure sharpness
  counterexample.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Contour
open scoped BigOperators ENNReal Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Ordered matrix products and singular value moments -/

/-- The reverse-ordered product `X (T - 1) * ⋯ * X 0` of a `T`-tuple of `n × n` complex matrices,
with the empty product equal to `1`. -/
public def matrixOrderedProd {n : ℕ} :
    ∀ {T : ℕ}, (Fin T → Matrix (Fin n) (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 1
  | T + 1, X => X (Fin.last T) * matrixOrderedProd (fun τ : Fin T ↦ X τ.castSucc)

/-- The ordered product of an empty tuple of matrices is the identity matrix. -/
@[simp]
public theorem matrixOrderedProd_zero {n : ℕ} (X : Fin 0 → Matrix (Fin n) (Fin n) ℂ) :
    matrixOrderedProd X = 1 := by
  unfold matrixOrderedProd
  rfl

/-- Recursive step for `PaperLib.ProbabilityTheory.matrixOrderedProd` splitting off the last factor
`X (Fin.last T)` on the left. -/
@[simp]
public theorem matrixOrderedProd_succ {n T : ℕ} (X : Fin (T + 1) → Matrix (Fin n) (Fin n) ℂ) :
    matrixOrderedProd X = X (Fin.last T) * matrixOrderedProd (fun τ : Fin T ↦ X τ.castSucc) := by
  conv_lhs => unfold matrixOrderedProd

/-- For `T = 1`, `PaperLib.ProbabilityTheory.matrixOrderedProd X` equals `X 0`. -/
public theorem matrixOrderedProd_one {n : ℕ} (X : Fin 1 → Matrix (Fin n) (Fin n) ℂ) :
    matrixOrderedProd X = X 0 := by
  simp [matrixOrderedProd_succ]

/-- For `T = 2`, `PaperLib.ProbabilityTheory.matrixOrderedProd X` equals `X 1 * X 0`. -/
public theorem matrixOrderedProd_two {n : ℕ} (X : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    matrixOrderedProd X = X 1 * X 0 := by
  rw [matrixOrderedProd_succ, matrixOrderedProd_one]
  rfl

/-- `PaperLib.ProbabilityTheory.matrixOrderedProd` is continuous in the tuple of factor
matrices. -/
public theorem continuous_matrixOrderedProd {n T : ℕ} :
    Continuous (matrixOrderedProd (n := n) (T := T)) := by
  induction T with
  | zero => exact continuous_const
  | succ T ih =>
    exact (continuous_apply (Fin.last T)).mul
      (ih.comp (continuous_pi fun τ ↦ continuous_apply τ.castSucc))

/-- `PaperLib.ProbabilityTheory.matrixOrderedProd` is measurable with respect to the product Borel
σ-algebra. -/
public theorem measurable_matrixOrderedProd {n T : ℕ} :
    Measurable (matrixOrderedProd (n := n) (T := T)) :=
  continuous_matrixOrderedProd.measurable

/-- For `1 × 1` complex matrices, the `(0, 0)` entry of
`PaperLib.ProbabilityTheory.matrixOrderedProd X` is the commutative product `∏ τ, X τ 0 0`. -/
@[simp]
public theorem matrixOrderedProd_fin_one_apply {T : ℕ} (X : Fin T → Matrix (Fin 1) (Fin 1) ℂ) :
    matrixOrderedProd X 0 0 = ∏ τ : Fin T, X τ 0 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [matrixOrderedProd_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ih, Fin.prod_univ_castSucc, mul_comm]

/-- The `k`-th singular value `(Matrix.toEuclideanLin A).singularValues k` is a continuous function
of the matrix `A : Matrix (Fin m) (Fin n) ℂ`. -/
public theorem continuous_singularValues_toEuclideanLin {m n : ℕ} (k : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℂ ↦ (Matrix.toEuclideanLin A).singularValues k) := by
  let Lclm : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hL : Continuous Lclm := Lclm.continuous_of_finiteDimensional
  have hlip : LipschitzWith 1
      (fun S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) ↦
        S.toLinearMap.singularValues k) := by
    refine LipschitzWith.of_dist_le_mul fun S T ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsub : LinearMap.toContinuousLinearMap (S.toLinearMap - T.toLinearMap) = S - T := by
      ext x
      rfl
    simpa [hsub] using LinearMap.abs_singularValues_sub_singularValues_le S.toLinearMap
      T.toLinearMap k
  exact hlip.continuous.comp hL

/-- The top singular value of a `1 × 1` complex matrix `M` equals `‖M 0 0‖`. -/
@[simp]
public theorem singularValues_toEuclideanLin_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) :
    (Matrix.toEuclideanLin M).singularValues 0 = ‖M 0 0‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by simp
  have hsing := (Matrix.toEuclideanLin M).singularValues_eq_single_of_finrank_eq_one hfin he₀
  have happly : Matrix.toEuclideanLin M e₀ = M 0 0 • e₀ := by
    rw [← Matrix.toEuclideanCLM_apply]
    ext i
    fin_cases i
    simp [e₀]
  rw [hsing, Finsupp.single_eq_same, happly, norm_smul, he₀, mul_one]

private lemma singularValues_toEuclideanLin_fin_one_sq (M : Matrix (Fin 1) (Fin 1) ℂ) :
    ((Matrix.toEuclideanLin M).singularValues 0) ^ 2 = ‖M 0 0‖ ^ 2 := by
  rw [singularValues_toEuclideanLin_fin_one]

private lemma ae_mem_compact_scaledTruncatedUnitaryMeasure (n L : ℕ) (hL : n ≤ L) :
    ∃ K : Set (Matrix (Fin n) (Fin n) ℂ), IsCompact K ∧
      ∀ᵐ A ∂scaledTruncatedUnitaryMeasure n L hL, A ∈ K := by
  let sub : Matrix.unitaryGroup (Fin L) ℂ → Matrix (Fin n) (Fin n) ℂ := fun U ↦
    (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hL) (Fin.castLE hL)
  have hsub_cont : Continuous sub := by
    refine continuous_matrix fun i j ↦ ?_
    exact (continuous_apply_apply (Fin.castLE hL i) (Fin.castLE hL j)).comp continuous_subtype_val
  let dil : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun A ↦
    ((Real.sqrt L : ℝ) : ℂ) • A
  have hdil_cont : Continuous dil := continuous_const_smul ((Real.sqrt L : ℝ) : ℂ)
  let φ : Matrix.unitaryGroup (Fin L) ℂ → Matrix (Fin n) (Fin n) ℂ := dil ∘ sub
  have hcont : Continuous φ := hdil_cont.comp hsub_cont
  refine ⟨Set.range φ, isCompact_range hcont, ?_⟩
  have hmap : scaledTruncatedUnitaryMeasure n L hL = (unitaryHaarProbMeasure L).map φ := by
    rw [scaledTruncatedUnitaryMeasure_def, unitaryCornerMeasure_def,
      Measure.map_map hdil_cont.measurable hsub_cont.measurable]
  rw [hmap]
  exact (ae_map_iff hcont.measurable.aemeasurable
    (isCompact_range hcont).isClosed.measurableSet).mpr
      (Filter.Eventually.of_forall fun U ↦ Set.mem_range_self U)

private lemma continuous_finset_prod_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s _ ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Joint power-sum exponential moment `𝔼[∏ a, ∑ j, (σ_j(X_{T - 1} ⋯ X_0)^2)^{c_a}]` of the
squared singular values of `X_{T - 1} ⋯ X_0` under independent scaled truncated unitary matrices
`X_τ ~ P_{n, L_τ}`. -/
@[expose] public def truncatedUnitarySingularValueMoment (n : ℕ) {T : ℕ} (L : Fin T → ℕ)
    (hL : ∀ τ : Fin T, n ≤ L τ) {m : ℕ} (c : Fin m → ℝ) : ℝ :=
  ∫ X : Fin T → Matrix (Fin n) (Fin n) ℂ,
    ∏ a : Fin m, ∑ j : Fin n,
      (((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues j) ^ 2) ^ (c a)
    ∂Measure.pi (fun τ ↦ scaledTruncatedUnitaryMeasure n (L τ) (hL τ))

/-- Joint power-sum exponential moments `∏ a, ∑ j, (σ_j(X_{T - 1} ⋯ X_0)^2)^{c_a}` with nonnegative
exponents `0 ≤ c_a` are integrable under the product measure of independent scaled truncated
unitary matrices. -/
public theorem integrable_prod_sum_singularValues_sq_rpow {n T : ℕ} (L : Fin T → ℕ)
    (hL : ∀ τ, n ≤ L τ) {m : ℕ} (c : Fin m → ℝ) (hc : ∀ a, 0 ≤ c a) :
    Integrable
      (fun X : Fin T → Matrix (Fin n) (Fin n) ℂ ↦
        ∏ a : Fin m, ∑ j : Fin n,
          (((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues j) ^ 2) ^ (c a))
      (Measure.pi fun τ ↦ scaledTruncatedUnitaryMeasure n (L τ) (hL τ)) := by
  let F : (Fin T → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun X ↦
    ∏ a : Fin m, ∑ j : Fin n,
      (((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues j) ^ 2) ^ (c a)
  have hF_cont : Continuous F := by
    refine continuous_finset_prod_fn _ fun a _ ↦ continuous_finset_sum_fn _ fun j _ ↦ ?_
    exact (((continuous_singularValues_toEuclideanLin j).comp
      continuous_matrixOrderedProd).pow 2).rpow_const fun _ ↦ Or.inr (hc a)
  choose K hK_comp hK_ae using fun τ : Fin T ↦
    ae_mem_compact_scaledTruncatedUnitaryMeasure n (L τ) (hL τ)
  let Kpi : Set (Fin T → Matrix (Fin n) (Fin n) ℂ) := Set.univ.pi K
  have hKpi_comp : IsCompact Kpi := isCompact_univ_pi hK_comp
  obtain ⟨M, hM⟩ := hKpi_comp.exists_bound_of_continuousOn hF_cont.continuousOn
  have hae_pi : ∀ᵐ X ∂Measure.pi (fun τ ↦ scaledTruncatedUnitaryMeasure n (L τ) (hL τ)),
      X ∈ Kpi := by
    simp only [Kpi, Set.mem_univ_pi, Filter.eventually_all]
    intro τ
    exact (Measure.quasiMeasurePreserving_eval _ τ).ae (hK_ae τ)
  exact Integrable.of_bound hF_cont.aestronglyMeasurable M (hae_pi.mono fun X hX ↦ hM X hX)

/-! ### Iterated cycle integrals and admissible moment contours -/

/-- Iterated contour cycle integral over `m` cycles `C 0, …, C (m - 1)`, integrating `C 0`
innermost and `C (m - 1)` outermost
(`∮_{C (m - 1)} ⋯ ∮_{C 0} f(u_0, …, u_{m - 1}) du_0 ⋯ du_{m - 1}`). -/
public def iteratedCycleIntegral :
    ∀ {m : ℕ}, (Fin m → Cycle) → ((Fin m → ℂ) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | m + 1, C, f =>
      Cycle.integral
        (fun w ↦ iteratedCycleIntegral (Fin.init C) (fun u ↦ f (Fin.snoc u w)))
        (C (Fin.last m))

/-- Zero-fold iterated cycle integral evaluates `f` at the empty tuple `Fin.elim0`. -/
@[simp]
public theorem iteratedCycleIntegral_zero (C : Fin 0 → Cycle) (f : (Fin 0 → ℂ) → ℂ) :
    iteratedCycleIntegral C f = f Fin.elim0 := by
  unfold iteratedCycleIntegral
  rfl

/-- Recursive step for `PaperLib.ProbabilityTheory.iteratedCycleIntegral` integrating the last
coordinate along `C (Fin.last m)` outermost. -/
@[simp]
public theorem iteratedCycleIntegral_succ {m : ℕ} (C : Fin (m + 1) → Cycle)
    (f : (Fin (m + 1) → ℂ) → ℂ) :
    iteratedCycleIntegral C f =
      Cycle.integral
        (fun w ↦ iteratedCycleIntegral (Fin.init C) (fun u ↦ f (Fin.snoc u w)))
        (C (Fin.last m)) := by
  conv_lhs => unfold iteratedCycleIntegral

/-- One-fold `PaperLib.ProbabilityTheory.iteratedCycleIntegral` reduces to a single
`Cycle.integral` along `C 0`. -/
public theorem iteratedCycleIntegral_one (C : Fin 1 → Cycle) (f : (Fin 1 → ℂ) → ℂ) :
    iteratedCycleIntegral C f = Cycle.integral (fun u₀ ↦ f (fun _ ↦ u₀)) (C 0) := by
  rw [iteratedCycleIntegral_succ]
  refine congrArg (fun g ↦ Cycle.integral g (C 0)) (funext fun u₀ ↦ ?_)
  rw [iteratedCycleIntegral_zero]
  exact congrArg f (funext fun i ↦ by fin_cases i; rfl)

/-- Two-fold `PaperLib.ProbabilityTheory.iteratedCycleIntegral` integrates `u₀` along `C 0`
innermost and `u₁` along `C 1` outermost. -/
public theorem iteratedCycleIntegral_two (C : Fin 2 → Cycle) (f : (Fin 2 → ℂ) → ℂ) :
    iteratedCycleIntegral C f =
      Cycle.integral (fun u₁ ↦ Cycle.integral (fun u₀ ↦ f ![u₀, u₁]) (C 0)) (C 1) := by
  rw [iteratedCycleIntegral_succ]
  refine congrArg (fun g ↦ Cycle.integral g (C 1)) (funext fun u₁ ↦ ?_)
  rw [iteratedCycleIntegral_one]
  have hC0 : Fin.init C 0 = C 0 := rfl
  rw [hC0]
  refine congrArg (fun g ↦ Cycle.integral g (C 0)) (funext fun u₀ ↦ ?_)
  congr 1; ext i; fin_cases i <;> rfl

/-- Constant scalar factors pull out of `PaperLib.ProbabilityTheory.iteratedCycleIntegral`. -/
public theorem iteratedCycleIntegral_const_mul {m : ℕ} (C : Fin m → Cycle) (α : ℂ)
    (f : (Fin m → ℂ) → ℂ) :
    iteratedCycleIntegral C (fun u ↦ α * f u) = α * iteratedCycleIntegral C f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedCycleIntegral_succ, iteratedCycleIntegral_succ]
    simp_rw [ih]
    simpa only [smul_eq_mul] using Cycle.integral_smul α
      (fun w ↦ iteratedCycleIntegral (Fin.init C) (fun u ↦ f (Fin.snoc u w))) (C (Fin.last m))

/-- A contour cycle `C` strictly encloses `z ∈ ℂ` if `z` lies off the trace of `C` and has winding
number `1` with respect to `C`. -/
public def cycleEncloses (C : Cycle) (z : ℂ) : Prop :=
  z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1

/-- Characterization of `PaperLib.ProbabilityTheory.cycleEncloses`. -/
public theorem cycleEncloses_iff (C : Cycle) (z : ℂ) :
    cycleEncloses C z ↔ z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1 :=
  Iff.rfl

/-- A contour cycle `C` strictly excludes `z ∈ ℂ` if `z` lies off the trace of `C` and has winding
number `0` with respect to `C`. -/
public def cycleExcludes (C : Cycle) (z : ℂ) : Prop :=
  z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 0

/-- Characterization of `PaperLib.ProbabilityTheory.cycleExcludes`. -/
public theorem cycleExcludes_iff (C : Cycle) (z : ℂ) :
    cycleExcludes C z ↔ z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 0 :=
  Iff.rfl

/-- Admissibility of an `m`-tuple of contour cycles `C` for the truncated unitary exponential
moment formula with matrix size `n`, ambient dimensions `L : Fin T → ℕ`, and positive shifts
`c : Fin m → ℝ`: `{0, 1}`-valued winding off each trace, winding `1` around `-(c a) - j`, winding
`0` around `{1, …, L_τ - n}`, and strict enclosure of `C a` inside `C b - c a` and `C b + c b`
for `a < b`. -/
public def IsAdmissibleMomentContour (n : ℕ) {T : ℕ} (L : Fin T → ℕ) {m : ℕ} (c : Fin m → ℝ)
    (C : Fin m → Cycle) : Prop :=
  (∀ a : Fin m, ∀ z : ℂ,
      z ∈ Cycle.trace (C a) ∨ cycleExcludes (C a) z ∨ cycleEncloses (C a) z) ∧
    (∀ a : Fin m, ∀ j : Fin n, cycleEncloses (C a) (-(c a : ℂ) - ((j : ℕ) : ℂ))) ∧
    (∀ a : Fin m, ∀ τ : Fin T, ∀ k ∈ Finset.Icc 1 (L τ - n), cycleExcludes (C a) (k : ℂ)) ∧
    (∀ ⦃a b : Fin m⦄, a < b → ∀ z : ℂ, ¬ cycleExcludes (C a) z →
      cycleEncloses (C b) (z + (c a : ℂ)) ∧ cycleEncloses (C b) (z - (c b : ℂ)))

/-- Characterization of `PaperLib.ProbabilityTheory.IsAdmissibleMomentContour`. -/
public theorem isAdmissibleMomentContour_iff (n : ℕ) {T : ℕ} (L : Fin T → ℕ) {m : ℕ} (c : Fin m → ℝ)
    (C : Fin m → Cycle) :
    IsAdmissibleMomentContour n L c C ↔
      (∀ a : Fin m, ∀ z : ℂ,
          z ∈ Cycle.trace (C a) ∨ cycleExcludes (C a) z ∨ cycleEncloses (C a) z) ∧
        (∀ a : Fin m, ∀ j : Fin n, cycleEncloses (C a) (-(c a : ℂ) - ((j : ℕ) : ℂ))) ∧
        (∀ a : Fin m, ∀ τ : Fin T, ∀ k ∈ Finset.Icc 1 (L τ - n), cycleExcludes (C a) (k : ℂ)) ∧
        (∀ ⦃a b : Fin m⦄, a < b → ∀ z : ℂ, ¬ cycleExcludes (C a) z →
          cycleEncloses (C b) (z + (c a : ℂ)) ∧ cycleEncloses (C b) (z - (c b : ℂ))) :=
  Iff.rfl

/-- Positively oriented circles `circleCycle (z a) (R a)` with positive radii `R a > 0` form an
admissible moment contour whenever the open disks `ball (z a) (R a)` contain `{-c_a - j}_{j < n}`,
the closed disks `closedBall (z a) (R a)` exclude `{1, …, L_τ - n}`, and for `a < b` the shifted
closed disks `closedBall (z a ± shift) (R a)` lie inside `ball (z b) (R b)`. -/
public theorem isAdmissibleMomentContour_circleCycle {n T m : ℕ} (L : Fin T → ℕ) (c : Fin m → ℝ)
    (z : Fin m → ℂ) (R : Fin m → ℝ) (hR : ∀ a, 0 < R a)
    (henc : ∀ a : Fin m, ∀ j : Fin n, dist (-(c a : ℂ) - ((j : ℕ) : ℂ)) (z a) < R a)
    (hexc : ∀ a : Fin m, ∀ τ : Fin T, ∀ k ∈ Finset.Icc 1 (L τ - n), R a < dist (k : ℂ) (z a))
    (hnest : ∀ ⦃a b : Fin m⦄, a < b →
      dist (z a + (c a : ℂ)) (z b) + R a < R b ∧ dist (z a - (c b : ℂ)) (z b) + R a < R b) :
    IsAdmissibleMomentContour n L c (fun a ↦ circleCycle (z a) (R a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a w
    by_cases hw : w ∈ Cycle.trace (circleCycle (z a) (R a))
    · exact Or.inl hw
    · right
      have hne : dist w (z a) ≠ R a := by
        have hw' := hw
        rwa [Cycle.trace_circleCycle, abs_of_pos (hR a), Metric.mem_sphere] at hw'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hw, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt⟩
      · exact Or.inl ⟨hw, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hR a).le hgt⟩
  · intro a j
    have hlt := henc a j
    refine ⟨?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt⟩
    rw [Cycle.trace_circleCycle, abs_of_pos (hR a), Metric.mem_sphere]; exact ne_of_lt hlt
  · intro a τ k hk
    have hgt := hexc a τ k hk
    refine ⟨?_, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hR a).le hgt⟩
    rw [Cycle.trace_circleCycle, abs_of_pos (hR a), Metric.mem_sphere]; exact ne_of_gt hgt
  · intro a b hab w hw
    have hw_le : dist w (z a) ≤ R a := by
      by_contra! hgt
      apply hw
      refine ⟨?_, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hR a).le hgt⟩
      rw [Cycle.trace_circleCycle, abs_of_pos (hR a), Metric.mem_sphere]; exact ne_of_gt hgt
    obtain ⟨hnest₁, hnest₂⟩ := hnest hab
    have hlt₁ : dist (w + (c a : ℂ)) (z b) < R b := by
      have htri := dist_triangle (w + (c a : ℂ)) (z a + (c a : ℂ)) (z b)
      rw [dist_add_right] at htri; linarith
    have hlt₂ : dist (w - (c b : ℂ)) (z b) < R b := by
      have htri := dist_triangle (w - (c b : ℂ)) (z a - (c b : ℂ)) (z b)
      rw [dist_sub_right] at htri; linarith
    refine ⟨⟨?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt₁⟩,
      ⟨?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt₂⟩⟩
    · rw [Cycle.trace_circleCycle, abs_of_pos (hR b), Metric.mem_sphere]; exact ne_of_lt hlt₁
    · rw [Cycle.trace_circleCycle, abs_of_pos (hR b), Metric.mem_sphere]; exact ne_of_lt hlt₂

/-- Explicit non-vacuity witness: the unit circle `circleCycle (-1) 1` around `-1` is an admissible
moment contour for `n = 1`, `m = 1`, `c = fun _ ↦ 1`, and any ambient dimensions `L : Fin T → ℕ`. -/
public theorem isAdmissibleMomentContour_dim_one_circle {T : ℕ} (L : Fin T → ℕ) :
    IsAdmissibleMomentContour 1 L (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ circleCycle (-1 : ℂ) 1) := by
  refine isAdmissibleMomentContour_circleCycle L _ (fun _ ↦ (-1 : ℂ)) (fun _ ↦ 1)
    (fun _ ↦ one_pos) ?_ ?_ ?_
  · intro a j; fin_cases j; simp
  · intro a τ k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hdist : dist (k : ℂ) (-1 : ℂ) = (k : ℝ) + 1 := by
      rw [Complex.dist_eq, sub_neg_eq_add]
      have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · intro a b hab; exact False.elim (lt_irrefl _ (Subsingleton.elim a b ▸ hab))

/-! ### Rational contour integrand -/

/-- The rational contour integrand in the exponential moment formula for the squared singular
values of a product of `T` independent `√L_τ`-scaled `n × n` truncated Haar unitary matrices:
`∏_{a < b} ((u_b - u_a)(u_b + c_b - u_a - c_a)) / ((u_b - u_a - c_a)(u_b + c_b - u_a))`
multiplied by `∏_a (∏_{j < n} (u_a + j) / (u_a + c_a + j))` and
`∏_τ L_τ^{c_a} ∏_{k = 1}^{L_τ - n} (u_a + c_a - k) / (u_a - k)`. -/
@[expose] public def truncatedUnitaryMomentIntegrand (n : ℕ) {T : ℕ} (L : Fin T → ℕ) {m : ℕ}
    (c : Fin m → ℝ) (u : Fin m → ℂ) : ℂ :=
  (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
      ((u p.2 - u p.1) * (u p.2 + (c p.2 : ℂ) - u p.1 - (c p.1 : ℂ))) /
        ((u p.2 - u p.1 - (c p.1 : ℂ)) * (u p.2 + (c p.2 : ℂ) - u p.1))) *
    ∏ a : Fin m,
      ((∏ j : Fin n, (u a + ((j : ℕ) : ℂ)) / (u a + (c a : ℂ) + ((j : ℕ) : ℂ))) *
        ∏ τ : Fin T, (((L τ : ℝ) ^ (c a) : ℝ) : ℂ) *
          ∏ k ∈ Finset.Icc 1 (L τ - n), (u a + (c a : ℂ) - (k : ℂ)) / (u a - (k : ℂ)))

/-- One-point (`m = 1`) specialization of
`PaperLib.ProbabilityTheory.truncatedUnitaryMomentIntegrand`, in which the cross-interaction
product over `a < b` is empty (`= 1`). -/
public theorem truncatedUnitaryMomentIntegrand_fin_one (n : ℕ) {T : ℕ} (L : Fin T → ℕ)
    (c : Fin 1 → ℝ) (u : Fin 1 → ℂ) :
    truncatedUnitaryMomentIntegrand n L c u =
      (∏ j : Fin n, (u 0 + ((j : ℕ) : ℂ)) / (u 0 + (c 0 : ℂ) + ((j : ℕ) : ℂ))) *
        ∏ τ : Fin T, (((L τ : ℝ) ^ (c 0) : ℝ) : ℂ) *
          ∏ k ∈ Finset.Icc 1 (L τ - n), (u 0 + (c 0 : ℂ) - (k : ℂ)) / (u 0 - (k : ℂ)) := by
  unfold truncatedUnitaryMomentIntegrand
  have hemp : (Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2)) = ∅ := by
    ext ⟨a, b⟩; simp [Subsingleton.elim a b]
  rw [hemp, Finset.prod_empty, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton]

/-- Two-point (`m = 2`) specialization of
`PaperLib.ProbabilityTheory.truncatedUnitaryMomentIntegrand`, exhibiting the single `(0, 1)`
cross-interaction ratio alongside the two marginal factors. -/
public theorem truncatedUnitaryMomentIntegrand_fin_two (n : ℕ) {T : ℕ} (L : Fin T → ℕ)
    (c : Fin 2 → ℝ) (u : Fin 2 → ℂ) :
    truncatedUnitaryMomentIntegrand n L c u =
      (((u 1 - u 0) * (u 1 + (c 1 : ℂ) - u 0 - (c 0 : ℂ))) /
          ((u 1 - u 0 - (c 0 : ℂ)) * (u 1 + (c 1 : ℂ) - u 0))) *
        ∏ a : Fin 2,
          ((∏ j : Fin n, (u a + ((j : ℕ) : ℂ)) / (u a + (c a : ℂ) + ((j : ℕ) : ℂ))) *
            ∏ τ : Fin T, (((L τ : ℝ) ^ (c a) : ℝ) : ℂ) *
              ∏ k ∈ Finset.Icc 1 (L τ - n), (u a + (c a : ℂ) - (k : ℂ)) / (u a - (k : ℂ))) := by
  unfold truncatedUnitaryMomentIntegrand
  congr 1
  have hsingleton : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  rw [hsingleton, Finset.prod_singleton]

/-! ### Unconditional rank-one moment formulas and contour sharpness -/

private lemma integral_norm_sq_scaledTruncatedUnitaryMeasure_one {L : ℕ} (hL : 1 ≤ L) :
    ∫ A : Matrix (Fin 1) (Fin 1) ℂ, ‖A 0 0‖ ^ 2 ∂scaledTruncatedUnitaryMeasure 1 L hL = 1 := by
  let sub : Matrix.unitaryGroup (Fin L) ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun U ↦
    (U : Matrix (Fin L) (Fin L) ℂ).submatrix (Fin.castLE hL) (Fin.castLE hL)
  have hmeas_sub : Measurable sub := by
    refine (continuous_matrix fun i j ↦ ?_).measurable
    exact (continuous_apply_apply (Fin.castLE hL i) (Fin.castLE hL j)).comp continuous_subtype_val
  let dil : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun A ↦
    ((Real.sqrt L : ℝ) : ℂ) • A
  have hcont_dil : Continuous dil := continuous_const_smul ((Real.sqrt L : ℝ) : ℂ)
  have hcont_norm : Continuous (fun A : Matrix (Fin 1) (Fin 1) ℂ ↦ ‖A 0 0‖ ^ 2) :=
    (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).norm.pow 2
  have hmap :
      scaledTruncatedUnitaryMeasure 1 L hL = (unitaryHaarProbMeasure L).map (dil ∘ sub) := by
    rw [scaledTruncatedUnitaryMeasure_def, unitaryCornerMeasure_def,
      Measure.map_map hcont_dil.measurable hmeas_sub]
  rw [hmap, integral_map (hcont_dil.measurable.comp hmeas_sub).aemeasurable
    hcont_norm.aestronglyMeasurable]
  have hcongr : ∫ U : Matrix.unitaryGroup (Fin L) ℂ, ‖(dil ∘ sub) U 0 0‖ ^ 2
        ∂unitaryHaarProbMeasure L =
      ∫ U : Matrix.unitaryGroup (Fin L) ℂ,
        (L : ℝ) * ‖(U : Matrix (Fin L) (Fin L) ℂ) ⟨0, hL⟩ ⟨0, hL⟩‖ ^ 2
        ∂unitaryHaarProbMeasure L := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [dil, sub, Matrix.smul_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), Fin.castLE]
  rw [hcongr, integral_const_mul, integral_norm_sq_entry_unitaryHaarProbMeasure,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma lhs_dim_one_eq_one {T : ℕ} (L : Fin T → ℕ) (hL : ∀ τ : Fin T, 1 ≤ L τ) :
    truncatedUnitarySingularValueMoment 1 L hL (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
  unfold truncatedUnitarySingularValueMoment
  let f : Fin T → Matrix (Fin 1) (Fin 1) ℂ → ℝ := fun _ A ↦ ‖A 0 0‖ ^ 2
  have hfun :
      (fun X : Fin T → Matrix (Fin 1) (Fin 1) ℂ ↦
        ∏ a : Fin 1, ∑ j : Fin 1,
          (((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues j) ^ 2) ^
            ((fun _ : Fin 1 ↦ (1 : ℝ)) a)) =
      fun X : Fin T → Matrix (Fin 1) (Fin 1) ℂ ↦ ∏ τ : Fin T, f τ (X τ) := by
    ext X
    have h1 : (∏ a : Fin 1, ∑ j : Fin 1,
        (((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues j) ^ 2) ^
          ((fun _ : Fin 1 ↦ (1 : ℝ)) a)) =
        ((Matrix.toEuclideanLin (matrixOrderedProd X)).singularValues 0) ^ 2 := by simp
    rw [h1, singularValues_toEuclideanLin_fin_one_sq, matrixOrderedProd_fin_one_apply,
      Complex.norm_prod]
    exact (Finset.prod_pow Finset.univ 2 fun τ ↦ ‖X τ 0 0‖).symm
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one fun τ _ ↦
    integral_norm_sq_scaledTruncatedUnitaryMeasure_one (hL τ)

private lemma prod_Icc_shift_one_div (M : ℕ) (hM : 1 ≤ M) {u : ℂ}
    (hu : ∀ k ∈ Finset.Icc 1 M, u ≠ (k : ℂ)) :
    (∏ k ∈ Finset.Icc 1 M, (u + 1 - (k : ℂ)) / (u - (k : ℂ))) = u / (u - (M : ℂ)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = d + 1 := Nat.exists_eq_add_of_le' hM
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 1 ≤ d + 1 + 1 := by omega
    rw [Finset.prod_Icc_succ_top h1,
      ih (by omega) (fun k hk ↦ hu k (Finset.Icc_subset_Icc_right (by omega) hk))]
    have hne1 : u - ((d + 1 : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (hu (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hne2 : u - ((d + 1 + 1 : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (hu (d + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hnum : u + 1 - ((d + 1 + 1 : ℕ) : ℂ) = u - ((d + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hnum]
    field_simp [hne1, hne2]

private lemma differentiableOn_finset_prod_fn {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun u ↦ ∏ i ∈ s, f i u) U := by
  induction s using Finset.cons_induction with
  | empty => simp [differentiableOn_const]
  | cons a s _ ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_dim_one_integrand {T : ℕ} (L : Fin T → ℕ) (hL : ∀ τ : Fin T, 1 < L τ)
    (C₀ : Cycle) (hneg : (-1 : ℂ) ∉ Cycle.trace C₀)
    (hexc : ∀ τ : Fin T, ∀ k ∈ Finset.Icc 1 (L τ - 1),
      (k : ℂ) ∉ Cycle.trace C₀ ∧ Cycle.windingNumber (k : ℂ) C₀ = 0) :
    Cycle.integral
        (fun u ↦ truncatedUnitaryMomentIntegrand 1 L (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ u)) C₀ =
      2 * (Real.pi : ℂ) * Complex.I * Cycle.windingNumber (-1 : ℂ) C₀ * (-1 : ℂ) := by
  let g : ℂ → ℂ := fun u ↦ u * ∏ τ : Fin T, (L τ : ℂ) * (u / (u - ((L τ - 1 : ℕ) : ℂ)))
  have hcongr : Set.EqOn
      (fun u ↦ truncatedUnitaryMomentIntegrand 1 L (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ u))
      (fun u ↦ g u / (u - (-1 : ℂ))) (Cycle.trace C₀) := by
    intro u hu
    dsimp only
    rw [truncatedUnitaryMomentIntegrand_fin_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Complex.ofReal_one, sub_neg_eq_add]
    have htelesc : (∏ τ : Fin T, (((L τ : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) *
        ∏ k ∈ Finset.Icc 1 (L τ - 1), (u + 1 - (k : ℂ)) / (u - (k : ℂ))) =
        ∏ τ : Fin T, (L τ : ℂ) * (u / (u - ((L τ - 1 : ℕ) : ℂ))) := by
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Real.rpow_one, Complex.ofReal_natCast,
        prod_Icc_shift_one_div (L τ - 1) (by have := hL τ; omega)
          (fun k hk hEq ↦ (hexc τ k hk).1 (hEq ▸ hu))]
    rw [htelesc]; simp only [g]; ring
  rw [Cycle.integral_congr hcongr]
  let S : Set ℂ := Set.range fun τ : Fin T ↦ ((L τ - 1 : ℕ) : ℂ)
  have hU_open : IsOpen Sᶜ := (Set.finite_range _).isClosed.isOpen_compl
  have hg_diff : DifferentiableOn ℂ g Sᶜ := by
    refine differentiableOn_id.mul (differentiableOn_finset_prod_fn _ fun τ _ ↦ ?_)
    refine (differentiableOn_const _).mul (differentiableOn_id.div ?_ ?_)
    · exact differentiableOn_id.sub (differentiableOn_const _)
    · exact fun u hu ↦ sub_ne_zero.mpr fun hEq ↦ hu ⟨τ, hEq.symm⟩
  have hCU : Cycle.IsIn C₀ Sᶜ := by
    rw [Cycle.isIn_iff]
    rintro z hz ⟨τ, rfl⟩
    exact (hexc τ (L τ - 1) (Finset.mem_Icc.mpr ⟨by have := hL τ; omega, le_rfl⟩)).1 hz
  have hnull : Cycle.IsNullHomologous C₀ Sᶜ := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz; rw [Set.notMem_compl_iff] at hz; rcases hz with ⟨τ, rfl⟩
    exact (hexc τ (L τ - 1) (Finset.mem_Icc.mpr ⟨by have := hL τ; omega, le_rfl⟩)).2
  rw [Cycle.cauchyIntegralFormula_nullHomologous hU_open hg_diff hCU hnull hneg]
  have hg_val : g (-1 : ℂ) = -1 := by
    simp only [g]
    have hprod :
        (∏ τ : Fin T, (L τ : ℂ) * ((-1 : ℂ) / ((-1 : ℂ) - ((L τ - 1 : ℕ) : ℂ)))) = 1 := by
      refine Finset.prod_eq_one fun τ _ ↦ ?_
      have hden : (-1 : ℂ) - ((L τ - 1 : ℕ) : ℂ) = -(L τ : ℂ) := by
        rw [Nat.cast_sub (hL τ).le, Nat.cast_one]; ring
      have hLne : (L τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hL τ; omega)
      rw [hden]; field_simp [hLne]
    rw [hprod, mul_one]
  rw [hg_val]

/-- **Unconditional rank-one multi-factor moment formula**: for `n = 1`, `m = 1`, `c = fun _ ↦ 1`,
arbitrary product length `T : ℕ`, ambient dimensions `L : Fin T → ℕ` with `∀ τ, 1 < L τ`, and any
admissible contour `C : Fin 1 → Cycle`, both the expected squared singular value of
`X_{T - 1} ⋯ X_0` and its normalized contour integral equal `1`. -/
public theorem truncatedUnitaryMomentFormula_dim_one {T : ℕ} (L : Fin T → ℕ)
    (hL : ∀ τ : Fin T, 1 < L τ) (C : Fin 1 → Cycle)
    (hC : IsAdmissibleMomentContour 1 L (fun _ : Fin 1 ↦ (1 : ℝ)) C) :
    (truncatedUnitarySingularValueMoment 1 L (fun τ ↦ (hL τ).le)
        (fun _ : Fin 1 ↦ (1 : ℝ)) : ℂ) =
      ((∏ a : Fin 1, (-(((fun _ : Fin 1 ↦ (1 : ℝ)) a) : ℂ))⁻¹) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ 1) *
        iteratedCycleIntegral C
          (truncatedUnitaryMomentIntegrand 1 L (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  rw [lhs_dim_one_eq_one L (fun τ ↦ (hL τ).le), Complex.ofReal_one, iteratedCycleIntegral_one]
  obtain ⟨_, henc, hexc, _⟩ := hC
  have hneg0 := henc 0 0
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Complex.ofReal_one] at hneg0
  rw [integral_dim_one_integrand L hL (C 0) hneg0.1 (hexc 0), hneg0.2]
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Complex.ofReal_one, pow_one]
  field_simp [h2pi]

/-- Unconditional single-matrix (`n = 1, T = 1, m = 1, c = 1`) instance of the truncated unitary
exponential moment formula. -/
public theorem truncatedUnitaryMomentFormula_one_one (L : Fin 1 → ℕ) (hL : ∀ τ : Fin 1, 1 < L τ)
    (C : Fin 1 → Cycle) (hC : IsAdmissibleMomentContour 1 L (fun _ : Fin 1 ↦ (1 : ℝ)) C) :
    (truncatedUnitarySingularValueMoment 1 L (fun τ ↦ (hL τ).le)
        (fun _ : Fin 1 ↦ (1 : ℝ)) : ℂ) =
      ((∏ a : Fin 1, (-(((fun _ : Fin 1 ↦ (1 : ℝ)) a) : ℂ))⁻¹) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ 1) *
        iteratedCycleIntegral C
          (truncatedUnitaryMomentIntegrand 1 L (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  truncatedUnitaryMomentFormula_dim_one L hL C hC

/-- Unconditional two-factor product (`n = 1, T = 2, m = 1, c = 1`) instance of the truncated
unitary exponential moment formula. -/
public theorem truncatedUnitaryMomentFormula_one_two (L : Fin 2 → ℕ) (hL : ∀ τ : Fin 2, 1 < L τ)
    (C : Fin 1 → Cycle) (hC : IsAdmissibleMomentContour 1 L (fun _ : Fin 1 ↦ (1 : ℝ)) C) :
    (truncatedUnitarySingularValueMoment 1 L (fun τ ↦ (hL τ).le)
        (fun _ : Fin 1 ↦ (1 : ℝ)) : ℂ) =
      ((∏ a : Fin 1, (-(((fun _ : Fin 1 ↦ (1 : ℝ)) a) : ℂ))⁻¹) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ 1) *
        iteratedCycleIntegral C
          (truncatedUnitaryMomentIntegrand 1 L (fun _ : Fin 1 ↦ (1 : ℝ))) :=
  truncatedUnitaryMomentFormula_dim_one L hL C hC

/-- **Sharpness of the pole-enclosure hypothesis**: when `n = 1, T = 1, L = fun _ ↦ 2, m = 1,
c = fun _ ↦ 1` and the circle `circleCycle (-3) (1 / 2)` avoids all poles `{−1, 1}` while failing
to enclose `-1`, the moment formula equality fails (`1 ≠ 0`). -/
public theorem truncatedUnitaryMomentFormula_not_of_outside_contour :
    (truncatedUnitarySingularValueMoment 1 (fun _ : Fin 1 ↦ 2) (fun _ ↦ by decide)
        (fun _ : Fin 1 ↦ (1 : ℝ)) : ℂ) ≠
      ((∏ a : Fin 1, (-(((fun _ : Fin 1 ↦ (1 : ℝ)) a) : ℂ))⁻¹) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ 1) *
        iteratedCycleIntegral (fun _ : Fin 1 ↦ circleCycle (-3 : ℂ) (1 / 2))
          (truncatedUnitaryMomentIntegrand 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  have hL : ∀ _ : Fin 1, 1 < 2 := fun _ ↦ by decide
  rw [lhs_dim_one_eq_one (fun _ : Fin 1 ↦ 2) (fun _ ↦ by decide), Complex.ofReal_one,
    iteratedCycleIntegral_one]
  have hdist_neg1 : (1 / 2 : ℝ) < dist (-1 : ℂ) (-3 : ℂ) := by
    rw [Complex.dist_eq]
    have hEq : (-1 : ℂ) - (-3 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
  have hneg1_notMem : (-1 : ℂ) ∉ Cycle.trace (circleCycle (-3 : ℂ) (1 / 2)) := by
    rw [Cycle.trace_circleCycle, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), Metric.mem_sphere]
    exact ne_of_gt hdist_neg1
  have hexc : ∀ (_τ : Fin 1) (k : ℕ), k ∈ Finset.Icc 1 (2 - 1) →
      (k : ℂ) ∉ Cycle.trace (circleCycle (-3 : ℂ) (1 / 2)) ∧
        Cycle.windingNumber (k : ℂ) (circleCycle (-3 : ℂ) (1 / 2)) = 0 := by
    intro _ k hk
    have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1; simp only [Nat.cast_one]
    have hdist1 : (1 / 2 : ℝ) < dist (1 : ℂ) (-3 : ℂ) := by
      rw [Complex.dist_eq]
      have hEq : (1 : ℂ) - (-3 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
    refine ⟨?_, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by positivity) hdist1⟩
    rw [Cycle.trace_circleCycle, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), Metric.mem_sphere]
    exact ne_of_gt hdist1
  rw [integral_dim_one_integrand (fun _ : Fin 1 ↦ 2) hL _ hneg1_notMem hexc,
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by positivity) hdist_neg1]
  simp

end PaperLib.ProbabilityTheory
