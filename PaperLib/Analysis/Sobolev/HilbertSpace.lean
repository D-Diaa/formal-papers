module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Hilbertian Higher-Order Sobolev Spaces and Orthonormal Basis Truncation

Canonical real Hilbert space structure on arbitrary-order $L^2$-Sobolev spaces $H^k(\Omega, \mu)$
and $H^k_0(\Omega, \mu)$ over `TauCeti.Wkp mu Omega 2 k`, together with finite-rank orthogonal
truncations along $\mathbb{N}$-indexed Hilbert bases under standard Lean axioms:

* `Sobolev.FrobeniusCLM`: equips `E →L[ℝ] F` with the basis-free Frobenius inner product, trace
  formulas, isometric coordinate equivalence, and `FrobeniusCLM.toCLMEquivL`.
* `Sobolev.HilbertIteratedGradient` and `Sobolev.equivIteratedGradient`: recursive Frobenius
  iterated-gradient fibres and continuous linear equivalence with `TauCeti.IteratedGradient`.
* `Sobolev.Hk` and `Sobolev.Hk0`: Hilbertian $L^2$-Sobolev spaces, `Hk.toWkpEquivL`, low-order
  isometries `Hk.zeroEquivLp` and `Hk.oneEquivW1p`, classical `ContDiffOn` constructors/bounds,
  infinite-dimensionality, and countable Hilbert bases `Hk.exists_hilbertBasis_nat`.
* `Sobolev.truncProj`: finite-rank orthogonal truncations along `HilbertBasis ℕ ℝ H`,
  contractivity, Pythagorean identity, pointwise convergence, and compact uniform convergence.
-/

@[expose] public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Metric Module TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

universe u v

/-! ### 1. Basis-Free Frobenius Space of Continuous Linear Maps -/

/-- Wrapper equipping `E →L[ℝ] F` between real inner product spaces with the basis-free Frobenius
(Hilbert–Schmidt) inner product and norm when `E` is finite-dimensional. -/
@[ext]
structure FrobeniusCLM (E : Type u) (F : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Type (max u v) where
  /-- The underlying continuous `ℝ`-linear map `E →L[ℝ] F`. -/
  toCLM : E →L[ℝ] F

namespace FrobeniusCLM

section Algebraic

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Additive commutative group structure on `FrobeniusCLM E F`. -/
instance instAddCommGroup : AddCommGroup (FrobeniusCLM E F) where
  zero := ⟨0⟩; add A B := ⟨A.toCLM + B.toCLM⟩; neg A := ⟨-A.toCLM⟩; sub A B := ⟨A.toCLM - B.toCLM⟩
  nsmul n A := ⟨n • A.toCLM⟩; zsmul z A := ⟨z • A.toCLM⟩
  add_assoc _ _ _ := FrobeniusCLM.ext (add_assoc _ _ _)
  zero_add _ := FrobeniusCLM.ext (zero_add _); add_zero _ := FrobeniusCLM.ext (add_zero _)
  nsmul_zero _ := FrobeniusCLM.ext (zero_smul ℕ _)
  nsmul_succ _ _ := FrobeniusCLM.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := FrobeniusCLM.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := FrobeniusCLM.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := FrobeniusCLM.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FrobeniusCLM.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := FrobeniusCLM.ext (neg_add_cancel _)
  add_comm _ _ := FrobeniusCLM.ext (add_comm _ _)

/-- Real vector space structure on `FrobeniusCLM E F`. -/
instance instModuleReal : Module ℝ (FrobeniusCLM E F) where
  smul c A := ⟨c • A.toCLM⟩
  one_smul _ := FrobeniusCLM.ext (one_smul ℝ _); mul_smul _ _ _ := FrobeniusCLM.ext (mul_smul _ _ _)
  smul_zero _ := FrobeniusCLM.ext (smul_zero _); smul_add _ _ _ := FrobeniusCLM.ext (smul_add _ _ _)
  add_smul _ _ _ := FrobeniusCLM.ext (add_smul _ _ _)
  zero_smul _ := FrobeniusCLM.ext (zero_smul ℝ _)

@[simp] theorem toCLM_zero : (0 : FrobeniusCLM E F).toCLM = 0 := rfl

@[simp] theorem toCLM_add (A B : FrobeniusCLM E F) : (A + B).toCLM = A.toCLM + B.toCLM := rfl

@[simp] theorem toCLM_neg (A : FrobeniusCLM E F) : (-A).toCLM = -A.toCLM := rfl

@[simp] theorem toCLM_sub (A B : FrobeniusCLM E F) : (A - B).toCLM = A.toCLM - B.toCLM := rfl

@[simp] theorem toCLM_smul (c : ℝ) (A : FrobeniusCLM E F) : (c • A).toCLM = c • A.toCLM := rfl

/-- Underlying linear equivalence `FrobeniusCLM E F ≃ₗ[ℝ] (E →L[ℝ] F)`. -/
def toCLMLinearEquiv : FrobeniusCLM E F ≃ₗ[ℝ] (E →L[ℝ] F) where
  toFun := toCLM; invFun L := ⟨L⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
theorem toCLMLinearEquiv_apply (A : FrobeniusCLM E F) : toCLMLinearEquiv A = A.toCLM := rfl

@[simp]
theorem toCLMLinearEquiv_symm_apply (L : E →L[ℝ] F) : toCLMLinearEquiv.symm L = ⟨L⟩ := rfl

end Algebraic

section InnerProduct

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Core inner product structure on `FrobeniusCLM E F` defined via the Frobenius pairing. -/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (FrobeniusCLM E F) where
  inner A B := ∑ i : Fin (finrank ℝ E),
    ⟪A.toCLM (stdOrthonormalBasis ℝ E i), B.toCLM (stdOrthonormalBasis ℝ E i)⟫_ℝ
  conj_inner_symm _ _ := by
    simp only [RCLike.conj_to_real]; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  re_inner_nonneg _ := by
    simp only [RCLike.re_to_real]; exact Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  add_left A B C := by
    change (∑ i, ⟪A.toCLM (stdOrthonormalBasis ℝ E i) + B.toCLM (stdOrthonormalBasis ℝ E i),
      C.toCLM (stdOrthonormalBasis ℝ E i)⟫_ℝ) = _
    simp only [inner_add_left, Finset.sum_add_distrib]
  smul_left A B c := by
    change (∑ i, ⟪c • A.toCLM (stdOrthonormalBasis ℝ E i),
      B.toCLM (stdOrthonormalBasis ℝ E i)⟫_ℝ) = _
    simp only [real_inner_smul_left, RCLike.conj_to_real, Finset.mul_sum]
  definite A hA := by
    have hzero : ∀ i : Fin (finrank ℝ E), A.toCLM (stdOrthonormalBasis ℝ E i) = 0 := fun i ↦
      inner_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).mp hA i
          (Finset.mem_univ i)
    refine FrobeniusCLM.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    rw [← (stdOrthonormalBasis ℝ E).sum_repr' x, map_sum]; simp [hzero]

/-- Normed additive commutative group structure on `FrobeniusCLM E F`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FrobeniusCLM E F) :=
  innerProductCore.toNormedAddCommGroup

/-- Real inner product space structure on `FrobeniusCLM E F` with the Frobenius inner product. -/
instance instInnerProductSpace : InnerProductSpace ℝ (FrobeniusCLM E F) :=
  InnerProductSpace.ofCore innerProductCore.toCore

/-- Basis independence of the Frobenius inner product across orthonormal bases of `E`. -/
theorem inner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A B : FrobeniusCLM E F) : ⟪A, B⟫_ℝ = ∑ i, ⟪A.toCLM (b i), B.toCLM (b i)⟫_ℝ := by
  have hpol : ∀ {u v : F}, ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := fun {u v} ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  change (∑ i, ⟪A.toCLM (stdOrthonormalBasis ℝ E i), B.toCLM (stdOrthonormalBasis ℝ E i)⟫_ℝ) = _
  have h1 : ∑ i, ‖A.toCLM (stdOrthonormalBasis ℝ E i) + B.toCLM (stdOrthonormalBasis ℝ E i)‖ ^ 2 =
      ∑ i, ‖A.toCLM (b i) + B.toCLM (b i)‖ ^ 2 :=
    LinearMap.sum_norm_apply_sq_eq_sum_norm_apply_sq (A.toCLM + B.toCLM).toLinearMap
      (stdOrthonormalBasis ℝ E) b
  have h2 : ∑ i, ‖A.toCLM (stdOrthonormalBasis ℝ E i) - B.toCLM (stdOrthonormalBasis ℝ E i)‖ ^ 2 =
      ∑ i, ‖A.toCLM (b i) - B.toCLM (b i)‖ ^ 2 :=
    LinearMap.sum_norm_apply_sq_eq_sum_norm_apply_sq (A.toCLM - B.toCLM).toLinearMap
      (stdOrthonormalBasis ℝ E) b
  simp_rw [hpol, ← Finset.sum_div, Finset.sum_sub_distrib]
  exact congrArg₂ (fun x y ↦ (x - y) / 4) h1 h2

/-- Basis-free trace formula `⟪A, B⟫_ℝ = tr(A† ∘ B)` when `F` is complete. -/
theorem inner_eq_trace_adjoint_comp [CompleteSpace F] (A B : FrobeniusCLM E F) :
    ⟪A, B⟫_ℝ =
      LinearMap.trace ℝ E ((ContinuousLinearMap.adjoint A.toCLM ∘L B.toCLM).toLinearMap) := by
  rw [inner_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ContinuousLinearMap.adjoint_inner_right]

/-- Basis-free algebraic-adjoint trace formula when `F` is finite-dimensional. -/
theorem inner_eq_trace_linearMap_adjoint_comp [FiniteDimensional ℝ F] (A B : FrobeniusCLM E F) :
    ⟪A, B⟫_ℝ =
      LinearMap.trace ℝ E (LinearMap.adjoint A.toCLM.toLinearMap ∘ₗ B.toCLM.toLinearMap) := by
  rw [inner_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [LinearMap.adjoint_inner_right]

/-- The squared Frobenius norm equals `∑ i, ‖A (b i)‖ ^ 2` in any orthonormal basis `b` of `E`. -/
theorem norm_sq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : FrobeniusCLM E F) : ‖A‖ ^ 2 = ∑ i, ‖A.toCLM (b i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_orthonormalBasis b]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Equality of the `FrobeniusCLM` norm with `TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem norm_eq_frobenius (A : FrobeniusCLM E F) :
    ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ E F A.toCLM.toLinearMap := by
  rw [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply (stdOrthonormalBasis ℝ E),
    ← Real.sqrt_sq (norm_nonneg A), norm_sq_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E)]
  rfl

/-- Evaluating on an orthonormal basis of `E` gives `FrobeniusCLM E F ≃ₗᵢ[ℝ] PiLp 2 (ι → F)`. -/
def orthonormalBasisEquivPiLp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    FrobeniusCLM E F ≃ₗᵢ[ℝ] PiLp 2 (fun _ : ι ↦ F) where
  toFun A := WithLp.toLp 2 fun i ↦ A.toCLM (b i)
  invFun w := ⟨∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (w.ofLp i)).comp (innerSL ℝ (b i))⟩
  left_inv A := FrobeniusCLM.ext <| ContinuousLinearMap.ext fun x ↦ by
    have hsum : (∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (A.toCLM (b i))).comp
        (innerSL ℝ (b i))) x = ∑ i, ⟪b i, x⟫_ℝ • A.toCLM (b i) := by simp
    rw [hsum]
    exact (Finset.sum_congr rfl fun i _ ↦ (A.toCLM.map_smul _ _).symm).trans <|
      (map_sum A.toCLM _ _).symm.trans (congrArg A.toCLM (b.sum_repr' x))
  right_inv w := by
    classical
    ext i
    have hsum : (∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (w.ofLp j)).comp
        (innerSL ℝ (b j))) (b i) = ∑ j, ⟪b j, b i⟫_ℝ • w.ofLp j := by simp
    change (∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (w.ofLp j)).comp
        (innerSL ℝ (b j))) (b i) = w.ofLp i
    rw [hsum]
    have horth := orthonormal_iff_ite.mp b.orthonormal
    have hterm : ∀ j, ⟪b j, b i⟫_ℝ • w.ofLp j = if j = i then w.ofLp i else 0 := fun j ↦ by
      rw [horth j i]; split_ifs with hji <;> [subst hji; skip]
      · exact one_smul ℝ _
      · exact zero_smul ℝ _
    simp [hterm]
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' A := by
    change ‖(WithLp.toLp 2 fun i ↦ A.toCLM (b i) : PiLp 2 fun _ : ι ↦ F)‖ = ‖A‖
    rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg A), norm_sq_eq_sum_orthonormalBasis b]

/-- Completeness of `FrobeniusCLM E F` whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (FrobeniusCLM E F) :=
  let e := (orthonormalBasisEquivPiLp (F := F) (stdOrthonormalBasis ℝ E)).toContinuousLinearEquiv
  (IsUniformInducing.completeSpace_congr e.isUniformEmbedding.isUniformInducing e.surjective).mpr
    inferInstance

/-- Second-countability of `FrobeniusCLM E F` whenever `F` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology F] :
    SecondCountableTopology (FrobeniusCLM E F) :=
  (orthonormalBasisEquivPiLp (stdOrthonormalBasis ℝ E)).toHomeomorph.secondCountableTopology

/-- Finite-dimensionality of `FrobeniusCLM E F` whenever `F` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (FrobeniusCLM E F) :=
  LinearEquiv.finiteDimensional
    (orthonormalBasisEquivPiLp (stdOrthonormalBasis ℝ E)).symm.toLinearEquiv

/-- Topological Borel measurable space on `FrobeniusCLM E F`. -/
instance instMeasurableSpace : MeasurableSpace (FrobeniusCLM E F) := borel (FrobeniusCLM E F)

/-- `FrobeniusCLM E F` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (FrobeniusCLM E F) := ⟨rfl⟩

/-- Operator norm contraction bound `‖A.toCLM‖ ≤ ‖A‖`. -/
theorem norm_toCLM_le (A : FrobeniusCLM E F) : ‖A.toCLM‖ ≤ ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine A.toCLM.opNorm_le_bound (norm_nonneg A) fun x ↦ ?_
  have hx : A.toCLM x = ∑ i, ⟪b i, x⟫_ℝ • A.toCLM (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp [map_sum, map_smul]
  calc
    ‖A.toCLM x‖ ≤ ∑ i, ‖⟪b i, x⟫_ℝ • A.toCLM (b i)‖ := by rw [hx]; exact norm_sum_le _ _
    _ = ∑ i, ‖⟪b i, x⟫_ℝ‖ * ‖A.toCLM (b i)‖ := Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _
    _ ≤ √(∑ i, ‖⟪b i, x⟫_ℝ‖ ^ 2) * √(∑ i, ‖A.toCLM (b i)‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = ‖A‖ * ‖x‖ := by
      rw [b.sum_sq_norm_inner_right x, ← norm_sq_eq_sum_orthonormalBasis b A,
        Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg A), mul_comm]

/-- Quantitative Frobenius-to-operator norm bound `‖A‖ ≤ √(finrank ℝ E) * ‖A.toCLM‖`. -/
theorem norm_le_sqrt_finrank_mul_norm_toCLM (A : FrobeniusCLM E F) :
    ‖A‖ ≤ √(finrank ℝ E : ℝ) * ‖A.toCLM‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine (sq_le_sq₀ (norm_nonneg A) (by positivity)).mp ?_
  calc
    ‖A‖ ^ 2 = ∑ i, ‖A.toCLM (b i)‖ ^ 2 := norm_sq_eq_sum_orthonormalBasis b A
    _ ≤ ∑ _i : Fin (finrank ℝ E), (‖A.toCLM‖ * 1) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_le_sq'
        (by linarith [norm_nonneg (A.toCLM (b i)), norm_nonneg A.toCLM])
        (by simpa [b.orthonormal.1 i] using A.toCLM.le_opNorm (b i))
    _ = (√(finrank ℝ E : ℝ) * ‖A.toCLM‖) ^ 2 := by
      simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (finrank ℝ E))]

/-- Continuous linear equivalence `FrobeniusCLM E F ≃L[ℝ] (E →L[ℝ] F)`. -/
def toCLMEquivL : FrobeniusCLM E F ≃L[ℝ] (E →L[ℝ] F) :=
  LinearEquiv.toContinuousLinearEquivOfBounds toCLMLinearEquiv 1 √(finrank ℝ E : ℝ)
    (fun A ↦ by simpa only [toCLMLinearEquiv_apply, one_mul] using norm_toCLM_le A)
    (fun L ↦ norm_le_sqrt_finrank_mul_norm_toCLM ⟨L⟩)

@[simp] theorem toCLMEquivL_apply (A : FrobeniusCLM E F) : toCLMEquivL A = A.toCLM := rfl

@[simp] theorem toCLMEquivL_symm_apply (L : E →L[ℝ] F) : toCLMEquivL.symm L = ⟨L⟩ := rfl

end InnerProduct

end FrobeniusCLM

/-! ### 2. Hilbertian Iterated Gradient Fibres -/

/-- Bundled finite-dimensional real inner product stage for iterated gradient fibres. -/
structure HilbertGradientStage : Type (u + 1) where
  /-- Carrier space at a given differentiation order. -/
  Space : Type u
  /-- Normed additive commutative group structure on `Space`. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- Real inner product space structure on `Space`. -/
  [innerProductSpace : InnerProductSpace ℝ Space]
  /-- Finite-dimensionality of `Space` over `ℝ`. -/
  [finiteDimensional : FiniteDimensional ℝ Space]

/-- Recursive sequence of Hilbertian iterated-gradient stages over `E`. -/
@[reducible]
def hilbertGradientStage (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ℕ → HilbertGradientStage.{u}
  | 0 => { Space := E }
  | j + 1 =>
      let S := hilbertGradientStage E j
      let _ : NormedAddCommGroup S.Space := S.normedAddCommGroup
      let _ : InnerProductSpace ℝ S.Space := S.innerProductSpace
      let _ : FiniteDimensional ℝ S.Space := S.finiteDimensional
      { Space := FrobeniusCLM E S.Space }

/-- The `j`-th Hilbertian iterated gradient fibre over `E` (`0 ↦ E`, `j + 1 ↦ FrobeniusCLM`). -/
abbrev HilbertIteratedGradient (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) : Type u := (hilbertGradientStage E j).Space

section HilbertIteratedGradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Normed additive commutative group structure on `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instNormedAddCommGroup (j : ℕ) :
    NormedAddCommGroup (HilbertIteratedGradient E j) :=
  (hilbertGradientStage E j).normedAddCommGroup

/-- Real inner product space structure on `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instInnerProductSpace (j : ℕ) :
    InnerProductSpace ℝ (HilbertIteratedGradient E j) :=
  (hilbertGradientStage E j).innerProductSpace

/-- Finite-dimensionality of `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instFiniteDimensional (j : ℕ) :
    FiniteDimensional ℝ (HilbertIteratedGradient E j) :=
  (hilbertGradientStage E j).finiteDimensional

/-- Completeness of `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instCompleteSpace (j : ℕ) :
    CompleteSpace (HilbertIteratedGradient E j) := inferInstance

/-- Second-countability of `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instSecondCountableTopology (j : ℕ) :
    SecondCountableTopology (HilbertIteratedGradient E j) := inferInstance

/-- Measurable space structure on `HilbertIteratedGradient E j`. -/
@[instance_reducible]
def HilbertIteratedGradient.instMeasurableSpace [MeasurableSpace E] :
    (j : ℕ) → MeasurableSpace (HilbertIteratedGradient E j)
  | 0 => ‹MeasurableSpace E›
  | j + 1 => borel (HilbertIteratedGradient E (j + 1))

attribute [instance] HilbertIteratedGradient.instMeasurableSpace

/-- Borel measurable space compatibility on `HilbertIteratedGradient E j`. -/
instance HilbertIteratedGradient.instBorelSpace [MeasurableSpace E] [BorelSpace E] :
    (j : ℕ) → BorelSpace (HilbertIteratedGradient E j)
  | 0 => ‹BorelSpace E›
  | _ + 1 => ⟨rfl⟩

variable (E) in
/-- Continuous linear equivalence `HilbertIteratedGradient E j ≃L[ℝ] TauCeti.IteratedGradient E j`.
-/
def equivIteratedGradient :
    (j : ℕ) → HilbertIteratedGradient E j ≃L[ℝ] TauCeti.IteratedGradient E j
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | j + 1 =>
      (LinearEquiv.mk
        (⟨⟨fun A ↦ (equivIteratedGradient j).toContinuousLinearMap.comp A.toCLM, fun _ _ ↦ by
            ext x; simp⟩, fun _ _ ↦ by ext x; simp⟩)
        (fun L ↦ ⟨(equivIteratedGradient j).symm.toContinuousLinearMap.comp L⟩)
        (fun _ ↦ FrobeniusCLM.ext (ContinuousLinearMap.ext fun _ ↦ by simp))
        (fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)).toContinuousLinearEquiv

theorem equivIteratedGradient_zero (v : HilbertIteratedGradient E 0) :
    equivIteratedGradient E 0 v = v := rfl

theorem equivIteratedGradient_symm_zero (v : TauCeti.IteratedGradient E 0) :
    (equivIteratedGradient E 0).symm v = v := rfl

theorem equivIteratedGradient_succ_apply (j : ℕ) (A : HilbertIteratedGradient E (j + 1)) (x : E) :
    equivIteratedGradient E (j + 1) A x = equivIteratedGradient E j (A.toCLM x) := rfl

theorem toCLM_equivIteratedGradient_symm_succ_apply (j : ℕ)
    (L : TauCeti.IteratedGradient E (j + 1)) (x : E) :
    ((equivIteratedGradient E (j + 1)).symm L).toCLM x =
      (equivIteratedGradient E j).symm (L x) := rfl

/-- Iterated operator norm contraction `‖equivIteratedGradient E j w‖ ≤ ‖w‖`. -/
theorem norm_equivIteratedGradient_le :
    ∀ (j : ℕ) (w : HilbertIteratedGradient E j), ‖equivIteratedGradient E j w‖ ≤ ‖w‖
  | 0, _ => le_rfl
  | j + 1, A =>
      (equivIteratedGradient E (j + 1) A).opNorm_le_bound (norm_nonneg A) fun x ↦
        (norm_equivIteratedGradient_le j (A.toCLM x)).trans <|
          (A.toCLM.le_opNorm x).trans <|
            mul_le_mul_of_nonneg_right (FrobeniusCLM.norm_toCLM_le A) (norm_nonneg x)

/-- Quantitative inverse bound on `(equivIteratedGradient E j).symm`. -/
theorem norm_equivIteratedGradient_symm_le :
    ∀ (j : ℕ) (z : TauCeti.IteratedGradient E j),
      ‖(equivIteratedGradient E j).symm z‖ ≤ √(finrank ℝ E : ℝ) ^ j * ‖z‖
  | 0, _ => by simp only [pow_zero, one_mul]; exact le_rfl
  | j + 1, L => by
      let A : FrobeniusCLM E (HilbertIteratedGradient E j) :=
        (equivIteratedGradient E (j + 1)).symm L
      have hA_op : ‖A.toCLM‖ ≤ √(finrank ℝ E : ℝ) ^ j * ‖L‖ :=
        A.toCLM.opNorm_le_bound (by positivity) fun x ↦
          (norm_equivIteratedGradient_symm_le j (L x)).trans <| by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left (L.le_opNorm x) (by positivity)
      calc
        ‖A‖ ≤ √(finrank ℝ E : ℝ) * ‖A.toCLM‖ := FrobeniusCLM.norm_le_sqrt_finrank_mul_norm_toCLM A
        _ ≤ √(finrank ℝ E : ℝ) * (√(finrank ℝ E : ℝ) ^ j * ‖L‖) := by gcongr
        _ = √(finrank ℝ E : ℝ) ^ (j + 1) * ‖L‖ := by rw [pow_succ', mul_assoc]

end HilbertIteratedGradient

/-! ### 3. Hilbertian Higher-Order Sobolev Spaces `Hk` and `Hk0` -/

/-- Hilbertian $L^2$-Sobolev space $H^k(\Omega, \mu)$ of order `k : ℕ`, wrapping
`TauCeti.Wkp mu Omega 2 k` with the recursive Frobenius inner product on weak derivatives. -/
@[ext]
structure Hk {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]
    (Omega : Opens E) (k : ℕ) : Type u where
  /-- Underlying weak Sobolev class in `TauCeti.Wkp mu Omega 2 k`. -/
  toWkp : TauCeti.Wkp mu Omega 2 k

section Hk

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

namespace Hk

/-- Additive commutative group structure on `Hk mu Omega k`. -/
instance instAddCommGroup (k : ℕ) : AddCommGroup (Hk mu Omega k) where
  zero := ⟨0⟩; add u v := ⟨u.toWkp + v.toWkp⟩; neg u := ⟨-u.toWkp⟩; sub u v := ⟨u.toWkp - v.toWkp⟩
  nsmul n u := ⟨n • u.toWkp⟩; zsmul z u := ⟨z • u.toWkp⟩
  add_assoc _ _ _ := Hk.ext (add_assoc _ _ _)
  zero_add _ := Hk.ext (zero_add _); add_zero _ := Hk.ext (add_zero _)
  nsmul_zero _ := Hk.ext (zero_smul ℕ _); nsmul_succ _ _ := Hk.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := Hk.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Hk.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Hk.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Hk.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Hk.ext (neg_add_cancel _); add_comm _ _ := Hk.ext (add_comm _ _)

/-- Real vector space structure on `Hk mu Omega k`. -/
instance instModuleReal (k : ℕ) : Module ℝ (Hk mu Omega k) where
  smul c u := ⟨c • u.toWkp⟩
  one_smul _ := Hk.ext (one_smul ℝ _); mul_smul _ _ _ := Hk.ext (mul_smul _ _ _)
  smul_zero _ := Hk.ext (smul_zero _); smul_add _ _ _ := Hk.ext (smul_add _ _ _)
  add_smul _ _ _ := Hk.ext (add_smul _ _ _); zero_smul _ := Hk.ext (zero_smul ℝ _)

@[simp] theorem toWkp_zero (k : ℕ) : (0 : Hk mu Omega k).toWkp = 0 := rfl

@[simp] theorem toWkp_add {k : ℕ} (u v : Hk mu Omega k) : (u + v).toWkp = u.toWkp + v.toWkp := rfl

@[simp] theorem toWkp_neg {k : ℕ} (u : Hk mu Omega k) : (-u).toWkp = -u.toWkp := rfl

@[simp] theorem toWkp_sub {k : ℕ} (u v : Hk mu Omega k) : (u - v).toWkp = u.toWkp - v.toWkp := rfl

@[simp]
theorem toWkp_smul {k : ℕ} (c : ℝ) (u : Hk mu Omega k) : (c • u).toWkp = c • u.toWkp := rfl

/-- Underlying linear equivalence `Hk mu Omega k ≃ₗ[ℝ] TauCeti.Wkp mu Omega 2 k`. -/
def toWkpLinearEquiv (k : ℕ) : Hk mu Omega k ≃ₗ[ℝ] TauCeti.Wkp mu Omega 2 k where
  toFun := toWkp; invFun u := ⟨u⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
theorem toWkpLinearEquiv_apply (k : ℕ) (u : Hk mu Omega k) : toWkpLinearEquiv k u = u.toWkp := rfl

@[simp] theorem toWkpLinearEquiv_symm_apply (k : ℕ) (u : TauCeti.Wkp mu Omega 2 k) :
    (toWkpLinearEquiv k).symm u = ⟨u⟩ := rfl

/-- The $L^2(\Omega, \mu)$ value component of `u : Hk mu Omega k`. -/
def value (k : ℕ) (u : Hk mu Omega k) : Lp ℝ 2 (mu.restrict Omega) :=
  TauCeti.Wkp.value k u.toWkp

theorem value_def (k : ℕ) (u : Hk mu Omega k) : value k u = TauCeti.Wkp.value k u.toWkp :=
  rfl

@[simp]
theorem value_add (k : ℕ) (u v : Hk mu Omega k) : value k (u + v) = value k u + value k v :=
  TauCeti.Wkp.value_add k u.toWkp v.toWkp

@[simp]
theorem value_smul (k : ℕ) (c : ℝ) (u : Hk mu Omega k) : value k (c • u) = c • value k u :=
  TauCeti.Wkp.value_smul k c u.toWkp

/-- Projection `Hk mu Omega (k + 1) → Hk mu Omega k` forgetting the highest derivative. -/
def lowerOrder (k : ℕ) (u : Hk mu Omega (k + 1)) : Hk mu Omega k :=
  ⟨TauCeti.Wkp.lowerOrder k u.toWkp⟩

@[simp] theorem toWkp_lowerOrder (k : ℕ) (u : Hk mu Omega (k + 1)) :
    (lowerOrder k u).toWkp = TauCeti.Wkp.lowerOrder k u.toWkp := rfl

@[simp] theorem lowerOrder_add (k : ℕ) (u v : Hk mu Omega (k + 1)) :
    lowerOrder k (u + v) = lowerOrder k u + lowerOrder k v := by
  refine Hk.ext ?_
  simpa only [toWkp_lowerOrder, toWkp_add, ← TauCeti.Wkp.lowerOrderL_apply] using
    map_add (TauCeti.Wkp.lowerOrderL k) u.toWkp v.toWkp

@[simp] theorem lowerOrder_smul (k : ℕ) (c : ℝ) (u : Hk mu Omega (k + 1)) :
    lowerOrder k (c • u) = c • lowerOrder k u := by
  refine Hk.ext ?_
  simpa only [toWkp_lowerOrder, toWkp_smul, ← TauCeti.Wkp.lowerOrderL_apply] using
    map_smul (TauCeti.Wkp.lowerOrderL k) c u.toWkp

@[simp] theorem value_lowerOrder (k : ℕ) (u : Hk mu Omega (k + 1)) :
    value k (lowerOrder k u) = value (k + 1) u := (TauCeti.Wkp.value_succ k u.toWkp).symm

/-- Highest weak derivative of `u : Hk mu Omega (k + 1)` in `Lp (HilbertIteratedGradient E k) 2`
obtained by applying `(equivIteratedGradient E k).symm` pointwise. -/
def hilbertGrad (k : ℕ) (u : Hk mu Omega (k + 1)) :
    Lp (HilbertIteratedGradient E k) 2 (mu.restrict Omega) :=
  (((equivIteratedGradient E k).symm :
      TauCeti.IteratedGradient E k →L[ℝ] HilbertIteratedGradient E k).compLpL
    2 (mu.restrict Omega)) (TauCeti.Wkp.iteratedGradient k u.toWkp)

theorem hilbertGrad_ae_eq (k : ℕ) (u : Hk mu Omega (k + 1)) :
    ∀ᵐ x ∂mu.restrict Omega,
      hilbertGrad k u x =
        (equivIteratedGradient E k).symm (TauCeti.Wkp.iteratedGradient k u.toWkp x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

@[simp] theorem hilbertGrad_add (k : ℕ) (u v : Hk mu Omega (k + 1)) :
    hilbertGrad k (u + v) = hilbertGrad k u + hilbertGrad k v := by
  simp only [hilbertGrad, toWkp_add, ← TauCeti.Wkp.iteratedGradientL_apply, map_add]

@[simp] theorem hilbertGrad_smul (k : ℕ) (c : ℝ) (u : Hk mu Omega (k + 1)) :
    hilbertGrad k (c • u) = c • hilbertGrad k u := by
  simp only [hilbertGrad, toWkp_smul, ← TauCeti.Wkp.iteratedGradientL_apply, map_smul]

/-- Recursive Hilbertian inner product on `Hk mu Omega k`. -/
def innerAux : ∀ k : ℕ, Hk mu Omega k → Hk mu Omega k → ℝ
  | 0, u, v => ⟪TauCeti.Wkp.value 0 u.toWkp, TauCeti.Wkp.value 0 v.toWkp⟫_ℝ
  | k + 1, u, v => innerAux k (lowerOrder k u) (lowerOrder k v) +
      ⟪hilbertGrad k u, hilbertGrad k v⟫_ℝ

/-- Symmetry of `Hk.innerAux`. -/
theorem innerAux_symm : ∀ (k : ℕ) (u v : Hk mu Omega k), innerAux k v u = innerAux k u v
  | 0, _, _ => real_inner_comm _ _
  | k + 1, _, _ => by simp [innerAux, innerAux_symm k, real_inner_comm]

/-- Nonnegativity of `Hk.innerAux k u u`. -/
theorem innerAux_self_nonneg : ∀ (k : ℕ) (u : Hk mu Omega k), 0 ≤ innerAux k u u
  | 0, _ => real_inner_self_nonneg
  | k + 1, u => add_nonneg (innerAux_self_nonneg k (lowerOrder k u)) real_inner_self_nonneg

/-- Additivity of `Hk.innerAux` in its first argument. -/
theorem innerAux_add_left :
    ∀ (k : ℕ) (u v w : Hk mu Omega k), innerAux k (u + v) w = innerAux k u w + innerAux k v w
  | 0, _, _, _ => by simp [innerAux, inner_add_left]
  | k + 1, _, _, _ => by
      simp only [innerAux, lowerOrder_add, innerAux_add_left k, hilbertGrad_add, inner_add_left]
      ring

/-- Scalar linearity of `Hk.innerAux` in its first argument. -/
theorem innerAux_smul_left :
    ∀ (k : ℕ) (c : ℝ) (u v : Hk mu Omega k), innerAux k (c • u) v = c * innerAux k u v
  | 0, _, _, _ => by simp [innerAux, real_inner_smul_left]
  | k + 1, _, _, _ => by
      simp only [innerAux, lowerOrder_smul, innerAux_smul_left k, hilbertGrad_smul,
        real_inner_smul_left]; ring

/-- Definiteness of `Hk.innerAux`. -/
theorem innerAux_eq_zero_imp : ∀ (k : ℕ) (u : Hk mu Omega k), innerAux k u u = 0 → u = 0
  | 0, u, hu => Hk.ext <| by
      have hv : TauCeti.Wkp.value 0 u.toWkp = 0 := inner_self_eq_zero.mp hu
      rwa [TauCeti.Wkp.value_zero] at hv
  | k + 1, u, hu => by
      have hu' : innerAux k (lowerOrder k u) (lowerOrder k u) +
          ⟪hilbertGrad k u, hilbertGrad k u⟫_ℝ = 0 := hu
      have hlow0 : innerAux k (lowerOrder k u) (lowerOrder k u) = 0 := by
        linarith [innerAux_self_nonneg k (lowerOrder k u),
          real_inner_self_nonneg (x := hilbertGrad k u)]
      have hlow := congrArg toWkp (innerAux_eq_zero_imp k (lowerOrder k u) hlow0)
      refine Hk.ext (TauCeti.Wkp.ext_lowerOrder k ?_)
      simpa only [toWkp_lowerOrder, toWkp_zero, ← TauCeti.Wkp.lowerOrderL_apply, map_zero]
        using hlow

/-- Core inner product structure on `Hk mu Omega k`. -/
@[instance_reducible]
def innerProductCore (k : ℕ) : InnerProductSpace.Core ℝ (Hk mu Omega k) where
  inner := innerAux k
  conj_inner_symm u v := by simp only [RCLike.conj_to_real]; exact innerAux_symm k u v
  re_inner_nonneg u := by simp only [RCLike.re_to_real]; exact innerAux_self_nonneg k u
  add_left u v w := innerAux_add_left k u v w
  smul_left u v c := by simp only [RCLike.conj_to_real]; exact innerAux_smul_left k c u v
  definite u hu := innerAux_eq_zero_imp k u hu

/-- Normed additive commutative group structure on `Hk mu Omega k`. -/
instance instNormedAddCommGroup (k : ℕ) : NormedAddCommGroup (Hk mu Omega k) :=
  (innerProductCore (mu := mu) (Omega := Omega) k).toNormedAddCommGroup

/-- Real inner product space structure on `Hk mu Omega k`. -/
instance instInnerProductSpace (k : ℕ) : InnerProductSpace ℝ (Hk mu Omega k) :=
  InnerProductSpace.ofCore (innerProductCore (mu := mu) (Omega := Omega) k).toCore

@[simp] theorem inner_zero (u v : Hk mu Omega 0) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.Wkp.value 0 u.toWkp, TauCeti.Wkp.value 0 v.toWkp⟫_ℝ := rfl

@[simp] theorem inner_succ (k : ℕ) (u v : Hk mu Omega (k + 1)) :
    ⟪u, v⟫_ℝ = ⟪lowerOrder k u, lowerOrder k v⟫_ℝ + ⟪hilbertGrad k u, hilbertGrad k v⟫_ℝ := rfl

@[simp] theorem norm_zero_order (u : Hk mu Omega 0) : ‖u‖ = ‖u.toWkp‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_zero, TauCeti.Wkp.value_zero,
    real_inner_self_eq_norm_sq]

theorem norm_sq_succ (k : ℕ) (u : Hk mu Omega (k + 1)) :
    ‖u‖ ^ 2 = ‖lowerOrder k u‖ ^ 2 + ‖hilbertGrad k u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_succ, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Sharp lower bound `‖u.toWkp‖ ≤ ‖u‖` relating `TauCeti.Wkp` and `Hk` norms. -/
theorem norm_toWkp_le : ∀ (k : ℕ) (u : Hk mu Omega k), ‖u.toWkp‖ ≤ ‖u‖
  | 0, u => (norm_zero_order u).symm.le
  | k + 1, u => by
      have hgrad : ‖TauCeti.Wkp.iteratedGradient k u.toWkp‖ ≤ ‖hilbertGrad k u‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hilbertGrad_ae_eq k u] with x hx
        simpa [hx] using norm_equivIteratedGradient_le k (hilbertGrad k u x)
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp,
        norm_sq_succ k u]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_toWkp_le k (lowerOrder k u)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)

/-- Quantitative upper bound `‖u‖ ≤ max 1 √(finrank ℝ E) ^ k * ‖u.toWkp‖`. -/
theorem norm_le_max_sqrt_finrank_pow_mul_norm_toWkp :
    ∀ (k : ℕ) (u : Hk mu Omega k),
      ‖u‖ ≤ max 1 √(finrank ℝ E : ℝ) ^ k * ‖u.toWkp‖
  | 0, u => by simp [norm_zero_order]
  | k + 1, u => by
      set M : ℝ := max 1 √(finrank ℝ E : ℝ)
      have hMk : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ k)
      have hlow : ‖lowerOrder k u‖ ≤ M ^ (k + 1) * ‖TauCeti.Wkp.lowerOrder k u.toWkp‖ :=
        (norm_le_max_sqrt_finrank_pow_mul_norm_toWkp k (lowerOrder k u)).trans
          (mul_le_mul_of_nonneg_right hMk (norm_nonneg _))
      let L : TauCeti.IteratedGradient E k →L[ℝ] HilbertIteratedGradient E k :=
        (equivIteratedGradient E k).symm
      have hL : ‖L‖ ≤ M ^ (k + 1) :=
        L.opNorm_le_bound (by positivity) fun z ↦
          (norm_equivIteratedGradient_symm_le k z).trans <|
            mul_le_mul_of_nonneg_right
              ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) k).trans hMk)
              (norm_nonneg z)
      have hgrad : ‖hilbertGrad k u‖ ≤ M ^ (k + 1) * ‖TauCeti.Wkp.iteratedGradient k u.toWkp‖ :=
        ((L.compLpL 2 (mu.restrict Omega)).le_opNorm _).trans <|
          mul_le_mul_of_nonneg_right ((L.norm_compLpL_le).trans hL) (norm_nonneg _)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_sq_succ k u, mul_pow,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp,
        mul_add, ← mul_pow, ← mul_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hlow 2)
        (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)

/-- Continuous linear equivalence `Hk mu Omega k ≃L[ℝ] TauCeti.Wkp mu Omega 2 k`. -/
def toWkpEquivL (k : ℕ) : Hk mu Omega k ≃L[ℝ] TauCeti.Wkp mu Omega 2 k :=
  LinearEquiv.toContinuousLinearEquivOfBounds (toWkpLinearEquiv k) 1
    (max 1 √(finrank ℝ E : ℝ) ^ k)
    (fun u ↦ by simpa only [toWkpLinearEquiv_apply, one_mul] using norm_toWkp_le k u)
    (fun w ↦ norm_le_max_sqrt_finrank_pow_mul_norm_toWkp k ⟨w⟩)

@[simp] theorem toWkpEquivL_apply (k : ℕ) (u : Hk mu Omega k) : toWkpEquivL k u = u.toWkp := rfl

@[simp] theorem toWkpEquivL_symm_apply (k : ℕ) (w : TauCeti.Wkp mu Omega 2 k) :
    (toWkpEquivL k).symm w = ⟨w⟩ := rfl

/-- Completeness of the Hilbert Sobolev space `Hk mu Omega k`. -/
instance instCompleteSpace (k : ℕ) : CompleteSpace (Hk mu Omega k) :=
  let e := toWkpEquivL (mu := mu) (Omega := Omega) k
  (IsUniformInducing.completeSpace_congr e.isUniformEmbedding.isUniformInducing e.surjective).mpr
    inferInstance

/-- Second-countability of `Hk mu Omega k`. -/
instance instSecondCountableTopology (k : ℕ) : SecondCountableTopology (Hk mu Omega k) := by
  have : SecondCountableTopology (TauCeti.Wkp mu Omega 2 k) :=
    TauCeti.Wkp.secondCountableTopology ENNReal.ofNat_ne_top k
  exact (toWkpEquivL (mu := mu) (Omega := Omega) k).toHomeomorph.secondCountableTopology

/-- Separability of `Hk mu Omega k`. -/
instance instSeparableSpace (k : ℕ) : SeparableSpace (Hk mu Omega k) := inferInstance

/-- Canonical linear isometric equivalence `Hk mu Omega 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (mu.restrict Omega)`. -/
def zeroEquivLp : Hk mu Omega 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (mu.restrict Omega) where
  toLinearEquiv := toWkpLinearEquiv 0
  norm_map' u := (norm_zero_order u).symm

@[simp] theorem zeroEquivLp_apply (u : Hk mu Omega 0) : zeroEquivLp u = u.toWkp := rfl

@[simp] theorem zeroEquivLp_symm_apply (f : Lp ℝ 2 (mu.restrict Omega)) :
    zeroEquivLp.symm f = ⟨f⟩ := rfl

/-- Squared norm formula on `Hk mu Omega 1`. -/
theorem norm_sq_one (u : Hk mu Omega 1) :
    ‖u‖ ^ 2 = ‖value 1 u‖ ^ 2 + ‖TauCeti.W1p.gradient u.toWkp‖ ^ 2 := by
  have hgrad : (hilbertGrad 0 u : Lp E 2 (mu.restrict Omega)) =
      TauCeti.W1p.gradient u.toWkp := by
    apply Lp.ext
    filter_upwards [hilbertGrad_ae_eq 0 u] with x hx
    rw [hx, equivIteratedGradient_symm_zero, TauCeti.Wkp.iteratedGradient_zero]
  rw [norm_sq_succ 0 u, norm_zero_order (lowerOrder 0 u), toWkp_lowerOrder,
    TauCeti.Wkp.lowerOrder_zero, value_def, TauCeti.Wkp.value_one, congrArg norm hgrad]

/-- Canonical linear isometric equivalence `Hk mu Omega 1 ≃ₗᵢ[ℝ] TauCeti.W1p mu Omega 2`. -/
def oneEquivW1p : Hk mu Omega 1 ≃ₗᵢ[ℝ] TauCeti.W1p mu Omega 2 where
  toFun u := u.toWkp; invFun w := ⟨w⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := by
    let w : TauCeti.W1p mu Omega 2 := u.toWkp
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp ?_
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w, norm_sq_one u,
      value_def, TauCeti.Wkp.value_one]

@[simp] theorem oneEquivW1p_apply (u : Hk mu Omega 1) : oneEquivW1p u = u.toWkp := rfl

@[simp]
theorem oneEquivW1p_symm_apply (w : TauCeti.W1p mu Omega 2) : oneEquivW1p.symm w = ⟨w⟩ := rfl

/-- Classical `ContDiffOn` constructor for `Hk mu Omega k`. -/
theorem exists_of_contDiffOn (k : ℕ) {f : E → ℝ} (hf : ContDiffOn ℝ k f Omega)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (mu.restrict Omega)) :
    ∃ u : Hk mu Omega k, (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f :=
  let ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := mu) (Omega := Omega)
    (p := 2) k hf hmem
  ⟨⟨w⟩, hw⟩

/-- Classical $C^k$ upper bound for the `Hk mu Omega k` norm. -/
theorem norm_le_of_contDiffOn (k : ℕ) (u : Hk mu Omega k) {f : E → ℝ}
    (hf : ContDiffOn ℝ k f Omega) (hu : (value k u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    ‖u‖ ≤ max 1 √(finrank ℝ E : ℝ) ^ k *
      ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i f) 2 (mu.restrict Omega) :=
  (norm_le_max_sqrt_finrank_pow_mul_norm_toWkp k u).trans <|
    mul_le_mul_of_nonneg_left
      (TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u.toWkp hf hu)
      (by positivity)

end Hk

/-- Zero-trace Hilbert Sobolev closed subspace $H^k_0(\Omega, \mu)$, defined as the preimage of
`TauCeti.wkp0Submodule mu Omega 2 k` under `Hk.toWkpEquivL`. -/
def Hk0 (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (k : ℕ) :
    ClosedSubmodule ℝ (Hk mu Omega k) where
  toSubmodule := (TauCeti.wkp0Submodule mu Omega 2 k).toSubmodule.comap
    (Hk.toWkpLinearEquiv (mu := mu) (Omega := Omega) k).toLinearMap
  isClosed' := (TauCeti.wkp0Submodule mu Omega 2 k).isClosed.preimage
    (Hk.toWkpEquivL (mu := mu) (Omega := Omega) k).continuous

@[simp] theorem mem_Hk0_iff {k : ℕ} {u : Hk mu Omega k} :
    u ∈ Hk0 mu Omega k ↔ u.toWkp ∈ TauCeti.wkp0Submodule mu Omega 2 k := Iff.rfl

/-! ### Infinite-Dimensionality and Countable Hilbert Bases -/

private lemma countable_of_orthonormal_separable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] {v : ι → H} (hv : Orthonormal ℝ v) :
    Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := SeparableSpace.exists_countable_dense (α := H)
  have hpick (i : ι) : ∃ d : D, dist (v i) (d : H) < 1 / 2 := by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (ball (v i) (1 / 2))
      isOpen_ball ⟨v i, mem_ball_self (by norm_num)⟩
    exact ⟨⟨d, hdD⟩, by simpa [mem_ball, dist_comm] using hdB⟩
  choose f hf using hpick
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
        hv.1 i, hv.1 j, hv.2 hne]; norm_num
    have hfi : dist (v i) (f j : H) < 1 / 2 := hij ▸ hf i
    have hlt : dist (v i) (v j) < 1 :=
      (dist_triangle _ (f j : H) _).trans_lt (by rw [dist_comm (f j : H)]; linarith [hfi, hf j])
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

private lemma infinite_of_hilbertBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hinf : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) :
    Infinite ι := by
  by_contra hnotinf
  have : Finite ι := not_infinite_iff_finite.mp hnotinf
  let φ : H →ₗ[ℝ] (ι → ℝ) :=
    (lpSubmodule ℝ (fun _ : ι ↦ ℝ) 2).subtype.comp b.repr.toLinearEquiv.toLinearMap
  exact hinf (Module.Finite.of_injective φ fun _ _ hxy ↦ b.repr.injective (lp.ext hxy))

/-- Every separable infinite-dimensional real Hilbert space admits an $\mathbb{N}$-indexed
Hilbert basis. -/
theorem exists_hilbertBasis_nat_of_separable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) : Nonempty (HilbertBasis ℕ ℝ H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal_separable b.orthonormal
  have : Infinite w := infinite_of_hilbertBasis hinf b
  let _ : Encodable w := Encodable.ofCountable w
  let _ : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : w ≃ ℕ := Denumerable.eqv w
  refine ⟨HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) ?_⟩
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge

namespace Hk

/-- On any nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
`Hk mu Omega k` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_of_nonempty [Nontrivial E] (hOmega : (Omega : Set E).Nonempty)
    (k : ℕ) : ¬ FiniteDimensional ℝ (Hk mu Omega k) := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) zero_le_one
  let n : ℕ := finrank ℝ (Hk mu Omega k) + 1
  let d : ℝ := R / (2 * (n : ℝ) + 2)
  have hd_pos : 0 < d := by positivity
  let r : ℝ := d / 4
  have hr_pos : 0 < r := by positivity
  let c : Fin n → E := fun i ↦ x₀ + ((i : ℝ) * d) • v
  let φ : ∀ i : Fin n, ContDiffBump (c i) := fun i ↦ ⟨r, 2 * r, hr_pos, by linarith⟩
  have hball_sub (i : Fin n) : ball (c i) r ⊆ (Omega : Set E) := fun y hy ↦ hRsub <| by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h1 : ‖y - x₀‖ ≤ ‖y - c i‖ + ‖((i : ℝ) * d) • v‖ := by
      simpa [c, sub_add_eq_sub_sub] using norm_sub_le (y - c i) (-(((i : ℝ) * d) • v))
    have h2 : ‖((i : ℝ) * d) • v‖ = (i : ℝ) * d := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
    have hid : (i : ℝ) * d ≤ (n : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt i.isLt)) hd_pos.le
    have hdR : (2 * (n : ℝ) + 2) * d = R := by dsimp [d]; field_simp
    have h3 : r + (n : ℝ) * d < (2 * (n : ℝ) + 2) * d := by dsimp [r]; linarith
    linarith
  have hdisj {i j : Fin n} (hij : i ≠ j) :
      Disjoint (ball (c i) (2 * r)) (ball (c j) (2 * r)) := by
    refine Metric.ball_disjoint_ball ?_
    have hdiff : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      have hij' : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij')
    have hcdist : d ≤ dist (c i) (c j) := by
      rw [dist_eq_norm, show c i - c j = (((i : ℝ) - (j : ℝ)) * d) • v by
        simp [c, sub_mul, sub_smul], norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hd_pos]
      nlinarith
    dsimp [r]; linarith
  have hex (i : Fin n) : ∃ u : Hk mu Omega k,
      (value k u : E → ℝ) =ᵐ[mu.restrict Omega] (φ i : E → ℝ) := by
    have hcd : ContDiff ℝ ∞ (φ i : E → ℝ) := (φ i).contDiff
    exact exists_of_contDiffOn k ((φ i).contDiff (n := k)).contDiffOn fun m _ ↦
      (hcd.continuous_iteratedFDeriv
        (WithTop.coe_le_coe.mpr le_top)).memLp_of_hasCompactSupport
        ((φ i).hasCompactSupport.iteratedFDeriv m)
  choose u hu using hex
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have horth {i : Fin n} (hij : i ≠ j) : ⟪value k (u j), value k (u i)⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu j, hu i] with x hxj hxi
      change RCLike.re (value k (u i) x * starRingEnd ℝ (value k (u j) x)) = 0
      rw [starRingEnd_apply, star_trivial, RCLike.re_to_real, hxj, hxi]
      by_cases hx : x ∈ ball (c j) (2 * r)
      · have hnot : x ∉ Function.support (φ i) := by
          rw [(φ i).support_eq]; exact Disjoint.notMem_of_mem_left (hdisj hij.symm) hx
        rw [Function.notMem_support.mp hnot, zero_mul]
      · have hnot : x ∉ Function.support (φ j) := by rwa [(φ j).support_eq]
        rw [Function.notMem_support.mp hnot, mul_zero]
    have hne0 : value k (u j) ≠ 0 := fun h0 ↦ by
      have hae0 : ∀ᵐ x ∂mu.restrict Omega, (φ j : E → ℝ) x = 0 :=
        (hu j).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 (mu.restrict Omega))
      have hpos : 0 < (mu.restrict Omega) (ball (c j) r) := by
        rw [Measure.restrict_apply isOpen_ball.measurableSet,
          Set.inter_eq_left.mpr (hball_sub j)]
        exact isOpen_ball.measure_pos mu (nonempty_ball.mpr hr_pos)
      refine hpos.ne' (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0))
      change φ j x ≠ 0
      rw [(φ j).one_of_mem_closedBall (ball_subset_closedBall hx)]
      exact one_ne_zero
    let valLM : Hk mu Omega k →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
      { toFun := value k, map_add' := value_add k, map_smul' := value_smul k }
    have hsum : ∑ i, a i • value k (u i) = 0 := by
      have h0 : valLM (∑ i, a i • u i) = 0 := by rw [ha, map_zero]
      simpa only [valLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] using h0
    have hpair : ⟪value k (u j), ∑ i, a i • value k (u i)⟫_ℝ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single j
      (fun i _ hij ↦ by rw [real_inner_smul_right, horth hij, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), real_inner_smul_right] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (inner_self_ne_zero.mpr hne0)
  have hle := hlin.fintype_card_le_finrank
  simp [n] at hle

/-- On any nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
`Hk mu Omega k` admits an $\mathbb{N}$-indexed Hilbert basis. -/
theorem exists_hilbertBasis_nat [Nontrivial E] (hOmega : (Omega : Set E).Nonempty) (k : ℕ) :
    Nonempty (HilbertBasis ℕ ℝ (Hk mu Omega k)) :=
  exists_hilbertBasis_nat_of_separable (Hk mu Omega k)
    (not_finiteDimensional_of_nonempty hOmega k)

end Hk

end Hk

/-! ### 4. Finite-Rank Orthogonal Truncation Operators -/

section TruncProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-rank orthogonal projection onto the span of the first `K` vectors of an
$\mathbb{N}$-indexed Hilbert basis `b : HilbertBasis ℕ ℝ H`. -/
def truncProj (b : HilbertBasis ℕ ℝ H) (K : ℕ) : H →L[ℝ] H :=
  ∑ k ∈ Finset.range K, (ContinuousLinearMap.toSpanSingleton ℝ (b k)).comp (innerSL ℝ (b k))

@[simp] theorem truncProj_apply (b : HilbertBasis ℕ ℝ H) (K : ℕ) (v : H) :
    truncProj b K v = ∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ • b k := by simp [truncProj]

@[simp] theorem truncProj_zero (b : HilbertBasis ℕ ℝ H) : truncProj b 0 = 0 := by simp [truncProj]

private lemma inner_basis_truncProj_of_lt (b : HilbertBasis ℕ ℝ H) {k K : ℕ} (hk : k < K)
    (v : H) : ⟪b k, truncProj b K v⟫_ℝ = ⟪b k, v⟫_ℝ := by
  rw [truncProj_apply, inner_sum]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hterm : ∀ j, ⟪b k, ⟪b j, v⟫_ℝ • b j⟫_ℝ = if k = j then ⟪b k, v⟫_ℝ else 0 := fun j ↦ by
    rw [real_inner_smul_right, horth k j]; split_ifs with hkj <;> [subst hkj; skip] <;> ring
  simp [hterm, Finset.mem_range.mpr hk]

/-- Squared norm of `truncProj b K v` equals the partial Parseval sum. -/
theorem norm_truncProj_apply_sq (b : HilbertBasis ℕ ℝ H) (K : ℕ) (v : H) :
    ‖truncProj b K v‖ ^ 2 = ∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hexp : ⟪truncProj b K v, truncProj b K v⟫_ℝ =
      ⟪∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ • b k, truncProj b K v⟫_ℝ :=
    congrArg (fun w ↦ ⟪w, truncProj b K v⟫_ℝ) (truncProj_apply b K v)
  rw [hexp, sum_inner]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [real_inner_smul_left, inner_basis_truncProj_of_lt b (Finset.mem_range.mp hk) v, sq]

/-- Pythagorean residual identity for `truncProj`. -/
theorem norm_sq_sub_truncProj (b : HilbertBasis ℕ ℝ H) (K : ℕ) (v : H) :
    ‖v - truncProj b K v‖ ^ 2 + ∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have horth_res : ⟪v - truncProj b K v, truncProj b K v⟫_ℝ = 0 := by
    have hexp : ⟪v - truncProj b K v, truncProj b K v⟫_ℝ =
        ⟪v - truncProj b K v, ∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ • b k⟫_ℝ :=
      congrArg (fun w ↦ ⟪v - truncProj b K v, w⟫_ℝ) (truncProj_apply b K v)
    rw [hexp, inner_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [real_inner_smul_right, inner_sub_left, real_inner_comm (b k) v,
        real_inner_comm (b k) (truncProj b K v),
        inner_basis_truncProj_of_lt b (Finset.mem_range.mp hk) v, sub_self, mul_zero]
  calc
    ‖v - truncProj b K v‖ ^ 2 + ∑ k ∈ Finset.range K, ⟪b k, v⟫_ℝ ^ 2
      = ‖v - truncProj b K v‖ ^ 2 + 2 * ⟪v - truncProj b K v, truncProj b K v⟫_ℝ +
          ‖truncProj b K v‖ ^ 2 := by
        rw [horth_res, mul_zero, add_zero, norm_truncProj_apply_sq]
    _ = ‖(v - truncProj b K v) + truncProj b K v‖ ^ 2 := (norm_add_sq_real _ _).symm
    _ = ‖v‖ ^ 2 := by rw [sub_add_cancel]

/-- Norm contractivity `‖truncProj b K v‖ ≤ ‖v‖`. -/
theorem norm_truncProj_apply_le (b : HilbertBasis ℕ ℝ H) (K : ℕ) (v : H) :
    ‖truncProj b K v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp <| by
    linarith [norm_truncProj_apply_sq b K v, norm_sq_sub_truncProj b K v,
      sq_nonneg ‖v - truncProj b K v‖]

/-- Operator-norm contractivity `‖truncProj b K‖ ≤ 1`. -/
theorem norm_truncProj_le_one (b : HilbertBasis ℕ ℝ H) (K : ℕ) : ‖truncProj b K‖ ≤ 1 :=
  (truncProj b K).opNorm_le_bound zero_le_one fun v ↦ by
    simpa only [one_mul] using norm_truncProj_apply_le b K v

/-- Strong pointwise convergence `truncProj b K v → v` as `K → ∞`. -/
theorem tendsto_truncProj (b : HilbertBasis ℕ ℝ H) (v : H) :
    Filter.Tendsto (fun K ↦ truncProj b K v) Filter.atTop (nhds v) := by
  simpa only [Function.comp_def, truncProj_apply, b.repr_apply_apply] using
    (b.hasSum_repr v).comp tendsto_finset_range

/-- Uniform convergence of finite-rank Hilbert-basis truncations on compact sets. -/
theorem tendstoUniformlyOn_truncProj_of_isCompact (b : HilbertBasis ℕ ℝ H) {W : Set H}
    (hW : IsCompact W) : ∀ δ > 0, ∃ K : ℕ, ∀ f ∈ W, ‖truncProj b K f - f‖ < δ := by
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨t, -, ht_sub⟩ := hW.elim_nhds_subcover (fun g ↦ ball g (δ / 3))
    (fun g _ ↦ ball_mem_nhds g hδ3)
  have hev : ∀ᶠ K : ℕ in atTop, ∀ g ∈ t, ‖truncProj b K g - g‖ < δ / 3 :=
    (Filter.eventually_all_finset t).mpr fun g _ ↦ by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (tendsto_truncProj b g) (δ / 3) hδ3
  obtain ⟨K, hK⟩ := hev.exists
  refine ⟨K, fun f hf ↦ ?_⟩
  obtain ⟨g, hgt, hfg_mem⟩ := Set.mem_iUnion₂.mp (ht_sub hf)
  have hfg : ‖f - g‖ < δ / 3 := by simpa only [mem_ball, dist_eq_norm] using hfg_mem
  have hsplit : truncProj b K f - f =
      (truncProj b K (f - g) + (truncProj b K g - g)) - (f - g) := by rw [map_sub]; abel
  calc
    ‖truncProj b K f - f‖
      ≤ ‖truncProj b K (f - g) + (truncProj b K g - g)‖ + ‖f - g‖ := by
        rw [hsplit]; exact norm_sub_le _ _
    _ ≤ ‖truncProj b K (f - g)‖ + ‖truncProj b K g - g‖ + ‖f - g‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖f - g‖ + ‖truncProj b K g - g‖ + ‖f - g‖ := by
        gcongr; exact norm_truncProj_apply_le b K (f - g)
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add hfg (hK g hgt)) hfg
    _ = δ := by ring

end TruncProj

end Sobolev
