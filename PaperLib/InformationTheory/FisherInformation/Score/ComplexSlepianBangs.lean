module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.ComplexDiagonalScore
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Proper Complex Gaussian Slepian–Bangs Scores and Fisher Information

Parametric Slepian–Bangs scores, exact $L^2(\mathcal{CN}(\mu, C))$ inner products, quadratic-mean
differentiability (`HasScoreAt` / `HasLinearScoreOpAt`), and Fisher information matrices for proper
circularly symmetric complex Gaussian families $\mathcal{CN}(\mu(\theta), C(\theta))$ (Kay 1993,
Section 15.7) under standard Lean axioms.

## Main declarations

* `InformationTheory.properComplexGaussianSlepianBangsScoreFun`,
  `InformationTheory.properComplexGaussianSlepianBangsScore`: pointwise and $L^2$ Slepian–Bangs
  score elements.
* `InformationTheory.inner_properComplexGaussianSlepianBangsScore`,
  `InformationTheory.norm_sq_properComplexGaussianSlepianBangsScore`: general Slepian–Bangs $L^2$
  inner product
  $\mathrm{Re}\,\mathrm{Tr}(C^{-1} C_1' C^{-1} C_2') + 2\,\mathrm{Re}((m_1')^H C^{-1} m_2')$
  for every positive-definite `C` and Hermitian `C₁'`, `C₂'`.
* `InformationTheory.hasScoreAt_properComplexGaussian_congr`,
  `InformationTheory.fisherInfo_properComplexGaussian_congr`,
  `InformationTheory.properComplexGaussianSlepianBangsScoreOp`,
  `InformationTheory.hasLinearScoreOpAt_properComplexGaussian_congr`,
  `InformationTheory.fisherBilin_properComplexGaussianSlepianBangsScoreOp`,
  `InformationTheory.fisherMatrix_properComplexGaussianSlepianBangsScoreOp`: QMD, Fisher
  information, linear score operator, and coordinate Fisher matrix under fixed invertible
  congruence diagonalization.
* `InformationTheory.exists_properComplexGaussianSlepianBangs_fin2_witness`: concrete non-diagonal
  `Fin 2` Hadamard congruence witness with strictly positive-definite Fisher matrix
  `diag(3 / 2, 5 / 4)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace InformationTheory

/-! ### General Slepian–Bangs Score, Exact Inner Product, and Congruence QMD -/

section SlepianBangs

private lemma memLp_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {f : α → Ω → ℝ} {p : ℝ≥0∞} {μ : Measure Ω} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      exact ((hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).ae_eq
          (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hi])

private lemma memLp_sub_coord_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i - m i) p (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i p hp).sub (memLp_const (m i))

private lemma measurePreserving_symm_map_loc {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) :
    MeasurePreserving e.symm (μ.map e) μ :=
  ⟨e.symm.measurable, by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩

/-- Pointwise Slepian–Bangs score function for proper complex Gaussian families
`CN(m, C)` along tangent `(m', C')`. -/
def properComplexGaussianSlepianBangsScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  2 * (star m' ⬝ᵥ C⁻¹ *ᵥ (z - m)).re +
    ((star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m)).re - (C⁻¹ * C').trace.re)

/-- Definitional unfolding of `properComplexGaussianSlepianBangsScoreFun`. -/
lemma properComplexGaussianSlepianBangsScoreFun_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    properComplexGaussianSlepianBangsScoreFun m m' C C' = fun z ↦
      2 * (star m' ⬝ᵥ C⁻¹ *ᵥ (z - m)).re +
        ((star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m)).re - (C⁻¹ * C').trace.re) := by rfl

/-- Evaluation of `properComplexGaussianSlepianBangsScoreFun` at `z`. -/
@[simp, grind =]
theorem properComplexGaussianSlepianBangsScoreFun_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) (z : ι → ℂ) :
    properComplexGaussianSlepianBangsScoreFun m m' C C' z =
      2 * (star m' ⬝ᵥ C⁻¹ *ᵥ (z - m)).re +
        ((star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m)).re - (C⁻¹ * C').trace.re) := by rfl

/-- Continuity of `properComplexGaussianSlepianBangsScoreFun m m' C C'`. -/
@[fun_prop]
theorem continuous_properComplexGaussianSlepianBangsScoreFun {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    Continuous (properComplexGaussianSlepianBangsScoreFun m m' C C') := by
  rw [properComplexGaussianSlepianBangsScoreFun_def]
  have hc1 : Continuous fun z : ι → ℂ ↦ (star m' ⬝ᵥ C⁻¹ *ᵥ (z - m)).re := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    fun_prop
  have hc2 : Continuous fun z : ι → ℂ ↦ (star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m)).re := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    fun_prop
  exact (continuous_const.mul hc1).add (hc2.sub continuous_const)

/-- Measurability of `properComplexGaussianSlepianBangsScoreFun m m' C C'`. -/
@[fun_prop]
theorem measurable_properComplexGaussianSlepianBangsScoreFun {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    Measurable (properComplexGaussianSlepianBangsScoreFun m m' C C') :=
  (continuous_properComplexGaussianSlepianBangsScoreFun m m' C C').measurable

/-- `properComplexGaussianSlepianBangsScoreFun m m' C C'` lies in `L^2(CN(m, C))`. -/
theorem memLp_properComplexGaussianSlepianBangsScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    MemLp (properComplexGaussianSlepianBangsScoreFun m m' C C') 2
      (properComplexGaussianMeasure m C) := by
  let μ := properComplexGaussianMeasure m C
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have h1 : MemLp (fun z : ι → ℂ ↦ 2 * (star m' ⬝ᵥ C⁻¹ *ᵥ (z - m)).re) 2 μ := by
    have hs (i j : ι) : MemLp (fun z : ι → ℂ ↦ (star (m' i) * (C⁻¹ i j * (z j - m j))).re) 2 μ :=
      Complex.reCLM.comp_memLp'
        (((memLp_sub_coord_properComplexGaussian m C j 2 (by norm_num)).const_mul _).const_mul _)
    refine ((memLp_finset_sum_real Finset.univ fun i _ ↦
      memLp_finset_sum_real Finset.univ fun j _ ↦ hs i j).const_mul 2).ae_eq
        (ae_of_all _ fun z ↦ ?_)
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
  have h2 : MemLp (fun z : ι → ℂ ↦ (star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m)).re) 2 μ := by
    have hs (i j : ι) : MemLp (fun z : ι → ℂ ↦
        (star (z i - m i) * ((C⁻¹ * C' * C⁻¹) i j * (z j - m j))).re) 2 μ := by
      have hi : MemLp (fun z : ι → ℂ ↦ star (z i - m i)) 4 μ :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp'
          (memLp_sub_coord_properComplexGaussian m C i 4 (by norm_num))
      have hj : MemLp (fun z : ι → ℂ ↦ (C⁻¹ * C' * C⁻¹) i j * (z j - m j)) 4 μ :=
        (memLp_sub_coord_properComplexGaussian m C j 4 (by norm_num)).const_mul _
      exact Complex.reCLM.comp_memLp' (hi.fun_mul hj)
    refine (memLp_finset_sum_real Finset.univ fun i _ ↦
      memLp_finset_sum_real Finset.univ fun j _ ↦ hs i j).ae_eq (ae_of_all _ fun z ↦ ?_)
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
  exact h1.add (h2.sub (memLp_const _))

/-- $L^2(\mathcal{CN}(m, C))$ Slepian–Bangs score element. -/
def properComplexGaussianSlepianBangsScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) : Lp ℝ 2 (properComplexGaussianMeasure m C) :=
  (memLp_properComplexGaussianSlepianBangsScoreFun m m' C C').toLp
    (properComplexGaussianSlepianBangsScoreFun m m' C C')

/-- Definitional unfolding of `properComplexGaussianSlepianBangsScore`. -/
lemma properComplexGaussianSlepianBangsScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    properComplexGaussianSlepianBangsScore m m' C C' =
      (memLp_properComplexGaussianSlepianBangsScoreFun m m' C C').toLp
        (properComplexGaussianSlepianBangsScoreFun m m' C C') := by rfl

/-- Almost-everywhere evaluation of `properComplexGaussianSlepianBangsScore`. -/
theorem coeFn_properComplexGaussianSlepianBangsScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    (properComplexGaussianSlepianBangsScore m m' C C' : (ι → ℂ) → ℝ) =ᵐ[
      properComplexGaussianMeasure m C] properComplexGaussianSlepianBangsScoreFun m m' C C' :=
  (memLp_properComplexGaussianSlepianBangsScoreFun m m' C C').coeFn_toLp

/-- Additivity of `properComplexGaussianSlepianBangsScore` in `(m', C')`. -/
theorem properComplexGaussianSlepianBangsScore_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m₁' m₂' : ι → ℂ) (C C₁' C₂' : Matrix ι ι ℂ) :
    properComplexGaussianSlepianBangsScore m (m₁' + m₂') C (C₁' + C₂') =
      properComplexGaussianSlepianBangsScore m m₁' C C₁' +
        properComplexGaussianSlepianBangsScore m m₂' C C₂' := by
  refine Lp.ext (by
    filter_upwards [coeFn_properComplexGaussianSlepianBangsScore m (m₁' + m₂') C (C₁' + C₂'),
      Lp.coeFn_add (properComplexGaussianSlepianBangsScore m m₁' C C₁') _,
      coeFn_properComplexGaussianSlepianBangsScore m m₁' C C₁',
      coeFn_properComplexGaussianSlepianBangsScore m m₂' C C₂'] with z hsum hadd h1 h2
    rw [hsum, hadd, Pi.add_apply, h1, h2]
    simp only [properComplexGaussianSlepianBangsScoreFun_apply, star_add, add_dotProduct,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add, Matrix.trace_add,
      Complex.add_re]
    ring)

/-- Scalar homogeneity of `properComplexGaussianSlepianBangsScore` in `(m', C')`. -/
theorem properComplexGaussianSlepianBangsScore_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (m m' : ι → ℂ) (C C' : Matrix ι ι ℂ) :
    properComplexGaussianSlepianBangsScore m (r • m') C (r • C') =
      r • properComplexGaussianSlepianBangsScore m m' C C' := by
  refine Lp.ext (by
    filter_upwards [coeFn_properComplexGaussianSlepianBangsScore m (r • m') C (r • C'),
      Lp.coeFn_smul r (properComplexGaussianSlepianBangsScore m m' C C'),
      coeFn_properComplexGaussianSlepianBangsScore m m' C C'] with z hsm hcoe h1
    rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1]
    simp only [properComplexGaussianSlepianBangsScoreFun_apply,
      show (r • m') = (r : ℂ) • m' from rfl, show (r • C') = (r : ℂ) • C' from rfl,
      star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    ring)

private lemma slepianBangs_scoreFun_comp_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (C C' L : Matrix ι ι ℂ) (hL : Lᴴ * L = C⁻¹) (z : ι → ℂ) :
    properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m') 1 (L * C' * Lᴴ) (L *ᵥ (z - m)) =
      properComplexGaussianSlepianBangsScoreFun m m' C C' z := by
  simp only [properComplexGaussianSlepianBangsScoreFun_apply, sub_zero, inv_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
  have h1 : star (L *ᵥ m') ⬝ᵥ (L *ᵥ (z - m)) = star m' ⬝ᵥ C⁻¹ *ᵥ (z - m) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hL]
  have h2 : star (L *ᵥ (z - m)) ⬝ᵥ (L * C' * Lᴴ) *ᵥ (L *ᵥ (z - m)) =
      star (z - m) ⬝ᵥ (C⁻¹ * C' * C⁻¹) *ᵥ (z - m) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : Lᴴ * (L * C' * Lᴴ) * L = C⁻¹ * C' * C⁻¹ := by
      calc Lᴴ * (L * C' * Lᴴ) * L
          = (Lᴴ * L) * C' * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
        _ = C⁻¹ * C' * C⁻¹ := by rw [hL]
    rw [hmat]
  have h3 : (L * C' * Lᴴ).trace = (C⁻¹ * C').trace := by
    rw [Matrix.trace_mul_comm (L * C') Lᴴ, ← Matrix.mul_assoc, hL]
  rw [h1, h2, h3]

private lemma slepianBangs_inner_pullback_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m m₁' m₂' : ι → ℂ} {C C₁' C₂' L : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hLC : L * C * Lᴴ = 1) (hL : Lᴴ * L = C⁻¹) :
    ⟪properComplexGaussianSlepianBangsScore m m₁' C C₁',
        properComplexGaussianSlepianBangsScore m m₂' C C₂'⟫_ℝ =
      ⟪properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ),
        properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ)⟫_ℝ := by
  let f : (ι → ℂ) → (ι → ℂ) := fun z ↦ L *ᵥ z + (-(L *ᵥ m))
  have hfm : Measurable f := by fun_prop
  have hmap : (properComplexGaussianMeasure m C).map f = properComplexGaussianMeasure 0 1 := by
    rw [map_affine_properComplexGaussianMeasure m hC L (-(L *ᵥ m)), hLC, add_neg_cancel]
  have hf_eq (z : ι → ℂ) : f z = L *ᵥ (z - m) := by
    dsimp [f]; rw [Matrix.mulVec_sub]; abel
  have hint_prod : Integrable (fun w : ι → ℂ ↦
      properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ) w *
        properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ) w)
      (properComplexGaussianMeasure 0 1) :=
    (memLp_properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ)).integrable_mul
      (memLp_properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ))
  have hlhs : ⟪properComplexGaussianSlepianBangsScore m m₁' C C₁',
      properComplexGaussianSlepianBangsScore m m₂' C C₂'⟫_ℝ =
      ∫ z, properComplexGaussianSlepianBangsScoreFun m m₁' C C₁' z *
        properComplexGaussianSlepianBangsScoreFun m m₂' C C₂' z ∂
          properComplexGaussianMeasure m C := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_properComplexGaussianSlepianBangsScore m m₁' C C₁',
      coeFn_properComplexGaussianSlepianBangsScore m m₂' C C₂'] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs : ⟪properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ),
      properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ)⟫_ℝ =
      ∫ w, properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ) w *
        properComplexGaussianSlepianBangsScoreFun 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ) w ∂
          properComplexGaussianMeasure 0 1 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₁') 1 (L * C₁' * Lᴴ),
      coeFn_properComplexGaussianSlepianBangsScore 0 (L *ᵥ m₂') 1 (L * C₂' * Lᴴ)] with w h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlhs, hrhs, ← hmap, integral_map hfm.aemeasurable
    (hmap ▸ hint_prod.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [hf_eq z, slepianBangs_scoreFun_comp_affine m m₁' C C₁' L hL z,
    slepianBangs_scoreFun_comp_affine m m₂' C C₂' L hL z]

private lemma norm_sq_slepianBangsScore_zero_one_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ‖properComplexGaussianSlepianBangsScore 0 0 1 A‖ ^ 2 = (A * A).trace.re := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (ev i : ℂ)
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * Uᴴ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, D, ev, Function.comp_def, Matrix.star_eq_conjTranspose] using hs
  have h1_eq : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hD_norm : ‖properComplexGaussianSlepianBangsScore 0 0 1 D‖ ^ 2 = ∑ i : ι, ev i ^ 2 := by
    have hL : ‖properComplexGaussianSlepianBangsScore 0 0 1 D‖ ^ 2 =
        ∫ z, properComplexGaussianSlepianBangsScoreFun 0 0 1 D z ^ 2 ∂
          properComplexGaussianMeasure 0 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_properComplexGaussianSlepianBangsScore 0 0 1 D] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, sq]
    have hR : ‖properComplexGaussianDiagScore 0 0 (fun _ ↦ 1) ev‖ ^ 2 =
        ∫ z, properComplexGaussianDiagScoreFun 0 0 (fun _ ↦ 1) ev z ^ 2 ∂
          properComplexGaussianMeasure 0 (Matrix.diagonal fun _ ↦ ((1 : ℝ) : ℂ)) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_properComplexGaussianDiagScore 0 0 (fun _ ↦ 1) ev] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, sq]
    have hfun : properComplexGaussianSlepianBangsScoreFun 0 0 1 D =
        properComplexGaussianDiagScoreFun 0 0 (fun _ ↦ 1) ev := by
      funext z
      simp only [properComplexGaussianSlepianBangsScoreFun_apply, star_zero, inv_one, sub_zero,
        Matrix.one_mulVec, zero_dotProduct, Complex.zero_re, mul_zero, one_mul, mul_one, zero_add,
        properComplexGaussianDiagScoreFun_apply, Pi.zero_apply, zero_mul, div_one]
      dsimp only [D]
      rw [dotProduct, Matrix.trace_diagonal]
      simp_rw [Matrix.mulVec_diagonal]
      rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Pi.star_apply,
        show star (z x) * (↑(ev x) * z x) = (↑(ev x) : ℂ) * (z x * star (z x)) by ring,
        Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_re]
      ring
    rw [hL, hfun, h1_eq, ← hR, norm_sq_properComplexGaussianDiagScore (fun _ ↦ zero_lt_one)]
    simp
  have hnorm_eq : ‖properComplexGaussianSlepianBangsScore 0 0 1 D‖ ^ 2 =
      ‖properComplexGaussianSlepianBangsScore 0 0 1 A‖ ^ 2 := by
    have hL : (Uᴴ)ᴴ * Uᴴ = (1 : Matrix ι ι ℂ)⁻¹ := by simp [hUUh]
    have hLC : Uᴴ * (1 : Matrix ι ι ℂ) * (Uᴴ)ᴴ = 1 := by simp [hUhU]
    have hin := slepianBangs_inner_pullback_affine
      (m := 0) (m₁' := 0) (m₂' := 0) (C := 1) (C₁' := A) (C₂' := A) (L := Uᴴ)
      Matrix.PosSemidef.one hLC hL
    have hD_conj : Uᴴ * A * (Uᴴ)ᴴ = D := by
      rw [Matrix.conjTranspose_conjTranspose, hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul, Matrix.mul_one]
    simp only [real_inner_self_eq_norm_sq, Matrix.mulVec_zero, hD_conj] at hin
    exact hin.symm
  have htr : (A * A).trace.re = ∑ i : ι, ev i ^ 2 := by
    rw [hspec]
    have hm : U * D * Uᴴ * (U * D * Uᴴ) = U * (D * D) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul]
    rw [hm, Matrix.mul_assoc U (D * D), Matrix.trace_mul_comm, Matrix.mul_assoc (D * D) Uᴴ U,
      hUhU, Matrix.mul_one, show D * D = Matrix.diagonal fun i ↦ ((ev i ^ 2 : ℝ) : ℂ) by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring,
      Matrix.trace_diagonal, Complex.re_sum]
    simp_rw [Complex.ofReal_re]
  rw [← hnorm_eq, hD_norm, htr]

private lemma inner_slepianBangsScore_zero_one_mean_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m' : ι → ℂ) (A : Matrix ι ι ℂ) :
    ⟪properComplexGaussianSlepianBangsScore 0 m' 1 0,
        properComplexGaussianSlepianBangsScore 0 0 1 A⟫_ℝ = 0 := by
  let f : (ι → ℂ) → ℝ := properComplexGaussianSlepianBangsScoreFun 0 m' 1 0
  let g : (ι → ℂ) → ℝ := properComplexGaussianSlepianBangsScoreFun 0 0 1 A
  have hf_neg (z : ι → ℂ) : f ((-1 : ℂ) • z) = -f z := by
    simp [f, properComplexGaussianSlepianBangsScoreFun_apply, Matrix.zero_mulVec]
  have hg_neg (z : ι → ℂ) : g ((-1 : ℂ) • z) = g z := by
    simp only [g, properComplexGaussianSlepianBangsScoreFun_apply, sub_zero, inv_one,
      Matrix.one_mul, Matrix.mul_one, star_zero, zero_dotProduct, Complex.zero_re]
    rw [star_smul, show star (-1 : ℂ) = -1 by simp, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, neg_one_mul, neg_one_mul, neg_neg]
  have hint : Integrable (fun z : ι → ℂ ↦ f z * g z) (properComplexGaussianMeasure 0 1) :=
    (memLp_properComplexGaussianSlepianBangsScoreFun 0 m' 1 0).integrable_mul
      (memLp_properComplexGaussianSlepianBangsScoreFun 0 0 1 A)
  have hrot : (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ (-1 : ℂ) • z) =
      properComplexGaussianMeasure 0 1 :=
    properComplexGaussianMeasure_centered_rotation 1 (u := -1) (by simp)
  have hmeas : Measurable (fun z : ι → ℂ ↦ (-1 : ℂ) • z) := by fun_prop
  have hI : ∫ z, f z * g z ∂properComplexGaussianMeasure 0 1 =
      -(∫ z, f z * g z ∂properComplexGaussianMeasure 0 1) := by
    conv_lhs =>
      rw [← hrot, integral_map hmeas.aemeasurable (by rw [hrot]; exact hint.aestronglyMeasurable)]
    simp_rw [hf_neg, hg_neg, neg_mul, integral_neg]
  have hI0 : ∫ z, f z * g z ∂properComplexGaussianMeasure 0 1 = 0 := by linarith
  rw [L2.inner_def, ← hI0]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_properComplexGaussianSlepianBangsScore 0 m' 1 0,
    coeFn_properComplexGaussianSlepianBangsScore 0 0 1 A] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_slepianBangsScore_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁' m₂' : ι → ℂ) {A₁ A₂ : Matrix ι ι ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    ⟪properComplexGaussianSlepianBangsScore 0 m₁' 1 A₁,
        properComplexGaussianSlepianBangsScore 0 m₂' 1 A₂⟫_ℝ =
      (A₁ * A₂).trace.re + 2 * (star m₁' ⬝ᵥ m₂').re := by
  have h1_eq : (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ ((1 : ℝ) : ℂ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hm_fun (m' : ι → ℂ) : properComplexGaussianSlepianBangsScoreFun 0 m' 1 0 =
      properComplexGaussianDiagScoreFun 0 m' (fun _ ↦ 1) 0 := by
    funext z
    simp [properComplexGaussianSlepianBangsScoreFun_apply, properComplexGaussianDiagScoreFun_apply,
      dotProduct, Complex.re_sum, Finset.mul_sum]
  have hmean : ⟪properComplexGaussianSlepianBangsScore 0 m₁' 1 0,
      properComplexGaussianSlepianBangsScore 0 m₂' 1 0⟫_ℝ = 2 * (star m₁' ⬝ᵥ m₂').re := by
    have hL : ⟪properComplexGaussianSlepianBangsScore 0 m₁' 1 0,
        properComplexGaussianSlepianBangsScore 0 m₂' 1 0⟫_ℝ =
        ∫ z, properComplexGaussianSlepianBangsScoreFun 0 m₁' 1 0 z *
          properComplexGaussianSlepianBangsScoreFun 0 m₂' 1 0 z ∂
            properComplexGaussianMeasure 0 1 := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_properComplexGaussianSlepianBangsScore 0 m₁' 1 0,
        coeFn_properComplexGaussianSlepianBangsScore 0 m₂' 1 0] with z h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hR : ⟪properComplexGaussianDiagScore 0 m₁' (fun _ ↦ 1) 0,
        properComplexGaussianDiagScore 0 m₂' (fun _ ↦ 1) 0⟫_ℝ =
        ∫ z, properComplexGaussianDiagScoreFun 0 m₁' (fun _ ↦ 1) 0 z *
          properComplexGaussianDiagScoreFun 0 m₂' (fun _ ↦ 1) 0 z ∂
            properComplexGaussianMeasure 0 (Matrix.diagonal fun _ ↦ ((1 : ℝ) : ℂ)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_properComplexGaussianDiagScore 0 m₁' (fun _ ↦ 1) 0,
        coeFn_properComplexGaussianDiagScore 0 m₂' (fun _ ↦ 1) 0] with z h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL, hm_fun m₁', hm_fun m₂', h1_eq, ← hR,
      inner_properComplexGaussianDiagScore (fun _ ↦ zero_lt_one)]
    simp [dotProduct, Complex.re_sum, Finset.mul_sum]
  have hcov : ⟪properComplexGaussianSlepianBangsScore 0 0 1 A₁,
      properComplexGaussianSlepianBangsScore 0 0 1 A₂⟫_ℝ = (A₁ * A₂).trace.re := by
    let u₁ := properComplexGaussianSlepianBangsScore 0 0 1 A₁
    let u₂ := properComplexGaussianSlepianBangsScore 0 0 1 A₂
    have hpol : 4 * ⟪u₁, u₂⟫_ℝ = ‖u₁ + u₂‖ ^ 2 - ‖u₁ - u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hadd : u₁ + u₂ = properComplexGaussianSlepianBangsScore 0 0 1 (A₁ + A₂) := by
      simpa using (properComplexGaussianSlepianBangsScore_add 0 0 0 1 A₁ A₂).symm
    have hsub : u₁ - u₂ = properComplexGaussianSlepianBangsScore 0 0 1 (A₁ - A₂) := by
      have hneg : -u₂ = properComplexGaussianSlepianBangsScore 0 0 1 (-A₂) := by
        simpa using (properComplexGaussianSlepianBangsScore_smul (-1 : ℝ) 0 0 1 A₂).symm
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg, ← properComplexGaussianSlepianBangsScore_add]
      simp
    rw [hadd, hsub, norm_sq_slepianBangsScore_zero_one_hermitian (hA₁.add hA₂),
      norm_sq_slepianBangsScore_zero_one_hermitian (hA₁.sub hA₂)] at hpol
    have htr : ((A₁ + A₂) * (A₁ + A₂)).trace.re - ((A₁ - A₂) * (A₁ - A₂)).trace.re =
        4 * (A₁ * A₂).trace.re := by
      have hcomm : (A₂ * A₁).trace.re = (A₁ * A₂).trace.re := by
        rw [Matrix.trace_mul_comm]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_sub]
      simp only [Complex.add_re, Complex.sub_re]
      linarith
    linarith
  have hsplit₁ : properComplexGaussianSlepianBangsScore 0 m₁' 1 A₁ =
      properComplexGaussianSlepianBangsScore 0 m₁' 1 0 +
        properComplexGaussianSlepianBangsScore 0 0 1 A₁ := by
    simpa using properComplexGaussianSlepianBangsScore_add 0 m₁' 0 1 0 A₁
  have hsplit₂ : properComplexGaussianSlepianBangsScore 0 m₂' 1 A₂ =
      properComplexGaussianSlepianBangsScore 0 m₂' 1 0 +
        properComplexGaussianSlepianBangsScore 0 0 1 A₂ := by
    simpa using properComplexGaussianSlepianBangsScore_add 0 m₂' 0 1 0 A₂
  have hcross₂ : ⟪properComplexGaussianSlepianBangsScore 0 0 1 A₁,
      properComplexGaussianSlepianBangsScore 0 m₂' 1 0⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_slepianBangsScore_zero_one_mean_cov m₂' A₁
  rw [hsplit₁, hsplit₂, inner_add_left, inner_add_right, inner_add_right, hmean, hcov,
    inner_slepianBangsScore_zero_one_mean_cov m₁' A₂, hcross₂]
  ring

/-- **General Slepian–Bangs $L^2(\mathcal{CN}(m, C))$ Inner Product Formula**:
for any positive-definite covariance `C` and any Hermitian matrix tangents `C₁'`, `C₂'`,
`⟪S(m₁', C₁'), S(m₂', C₂')⟫ = Re Tr(C⁻¹ C₁' C⁻¹ C₂') + 2 Re((m₁')ᴴ C⁻¹ m₂')`. -/
theorem inner_properComplexGaussianSlepianBangsScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m m₁' m₂' : ι → ℂ} {C C₁' C₂' : Matrix ι ι ℂ} (hC : C.PosDef)
    (hC₁ : C₁'.IsHermitian) (hC₂ : C₂'.IsHermitian) :
    ⟪properComplexGaussianSlepianBangsScore m m₁' C C₁',
        properComplexGaussianSlepianBangsScore m m₂' C C₂'⟫_ℝ =
      (C⁻¹ * C₁' * C⁻¹ * C₂').trace.re + 2 * (star m₁' ⬝ᵥ C⁻¹ *ᵥ m₂').re := by
  let U : Matrix ι ι ℂ := (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hC.isHermitian.eigenvalues
  have hev : ∀ i : ι, 0 < ev i := hC.eigenvalues_pos
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (ev i : ℂ)
  let DinvSqrt : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (ev i))⁻¹ : ℂ)
  let L : Matrix ι ι ℂ := DinvSqrt * Uᴴ
  have hUUh : U * Uᴴ = 1 := Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hspec : C = U * D * Uᴴ := by
    have hs := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, D, ev, Function.comp_def, Matrix.star_eq_conjTranspose] using hs
  have hDinv_mul_D : DinvSqrt * D * DinvSqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ite_true, Matrix.one_apply]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hre : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 := by
        calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
            = (Real.sqrt (ev i) * Real.sqrt (ev i))⁻¹ * ev i := by ring
          _ = (ev i)⁻¹ * ev i := by rw [Real.mul_self_sqrt (hev i).le]
          _ = 1 := inv_mul_cancel₀ (hev i).ne'
      exact congrArg Complex.ofReal hre
    · simp [hij]
  have hDinv_sq : DinvSqrt * DinvSqrt = D⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ite_true, Matrix.one_apply]
      have hre : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * ev i = 1 := by
        calc (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ * ev i
            = (Real.sqrt (ev i) * Real.sqrt (ev i))⁻¹ * ev i := by ring
          _ = (ev i)⁻¹ * ev i := by rw [Real.mul_self_sqrt (hev i).le]
          _ = 1 := inv_mul_cancel₀ (hev i).ne'
      exact_mod_cast hre
    · simp [hij]
  have hDinv_h : DinvSqrtᴴ = DinvSqrt := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
  have hLC : L * C * Lᴴ = 1 := by
    rw [hspec, show Lᴴ = U * DinvSqrt by simp [L, Matrix.conjTranspose_mul, hDinv_h]]
    calc (DinvSqrt * Uᴴ) * (U * D * Uᴴ) * (U * DinvSqrt)
        = DinvSqrt * ((Uᴴ * U) * D * (Uᴴ * U)) * DinvSqrt := by simp only [Matrix.mul_assoc]
      _ = DinvSqrt * D * DinvSqrt := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := hDinv_mul_D
  have hCinv : C⁻¹ = U * D⁻¹ * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hD_unit : D * D⁻¹ = 1 := by
      rw [← hDinv_sq, ← Matrix.mul_assoc, show D * DinvSqrt = DinvSqrt * D by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; ring, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, show (DinvSqrt * D) * DinvSqrt = DinvSqrt * D * DinvSqrt from rfl,
        hDinv_mul_D]
    rw [hspec]
    calc (U * D * Uᴴ) * (U * D⁻¹ * Uᴴ)
        = U * (D * ((Uᴴ * U) * D⁻¹)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D⁻¹) * Uᴴ := by rw [hUhU, Matrix.one_mul]
      _ = 1 := by rw [hD_unit, Matrix.mul_one, hUUh]
  have hL : Lᴴ * L = C⁻¹ := by
    rw [hCinv, show Lᴴ = U * DinvSqrt by simp [L, Matrix.conjTranspose_mul, hDinv_h]]
    calc (U * DinvSqrt) * (DinvSqrt * Uᴴ) = U * (DinvSqrt * DinvSqrt) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * D⁻¹ * Uᴴ := by rw [hDinv_sq]
  rw [slepianBangs_inner_pullback_affine hC.posSemidef hLC hL,
    inner_slepianBangsScore_zero_one (L *ᵥ m₁') (L *ᵥ m₂')
      (Matrix.isHermitian_mul_mul_conjTranspose L hC₁)
      (Matrix.isHermitian_mul_mul_conjTranspose L hC₂)]
  have hm : star (L *ᵥ m₁') ⬝ᵥ (L *ᵥ m₂') = star m₁' ⬝ᵥ C⁻¹ *ᵥ m₂' := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hL]
  have htr : ((L * C₁' * Lᴴ) * (L * C₂' * Lᴴ)).trace = (C⁻¹ * C₁' * C⁻¹ * C₂').trace := by
    calc ((L * C₁' * Lᴴ) * (L * C₂' * Lᴴ)).trace
        = ((L * C₁' * (Lᴴ * L) * C₂') * Lᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Lᴴ * (L * C₁' * (Lᴴ * L) * C₂')).trace :=
          Matrix.trace_mul_comm (L * C₁' * (Lᴴ * L) * C₂') Lᴴ
      _ = (C⁻¹ * C₁' * C⁻¹ * C₂').trace := by simp only [← Matrix.mul_assoc, hL]
  rw [hm, htr]

/-- Squared $L^2(\mathcal{CN}(m, C))$ norm of `properComplexGaussianSlepianBangsScore`. -/
theorem norm_sq_properComplexGaussianSlepianBangsScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m m' : ι → ℂ} {C C' : Matrix ι ι ℂ} (hC : C.PosDef) (hC' : C'.IsHermitian) :
    ‖properComplexGaussianSlepianBangsScore m m' C C'‖ ^ 2 =
      (C⁻¹ * C' * C⁻¹ * C').trace.re + 2 * (star m' ⬝ᵥ C⁻¹ *ᵥ m').re := by
  rw [← real_inner_self_eq_norm_sq, inner_properComplexGaussianSlepianBangsScore hC hC' hC']

private lemma isUnit_conjTranspose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnit U) : IsUnit Uᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
  rw [Matrix.det_conjTranspose, RCLike.star_def, isUnit_iff_ne_zero, map_ne_zero]
  exact hU.ne_zero

private lemma inv_conj_diag_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U D : Matrix ι ι ℂ} (hU : IsUnit U) (hD : IsUnit D) :
    (U * D * Uᴴ)⁻¹ = (Uᴴ)⁻¹ * D⁻¹ * U⁻¹ := by
  have hUh : IsUnit Uᴴ := isUnit_conjTranspose_of_isUnit hU
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUhd : IsUnit (Uᴴ).det := (Matrix.isUnit_iff_isUnit_det Uᴴ).mp hUh
  have hDd : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  refine Matrix.inv_eq_right_inv ?_
  calc (U * D * Uᴴ) * ((Uᴴ)⁻¹ * D⁻¹ * U⁻¹)
      = U * D * (Uᴴ * (Uᴴ)⁻¹) * D⁻¹ * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D⁻¹) * U⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hUhd, Matrix.mul_one, Matrix.mul_assoc U D D⁻¹]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDd, Matrix.mul_one, Matrix.mul_nonsing_inv _ hUd]

private lemma slepianBangs_score_eq_diag_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnit U) (m m' : ι → ℂ) {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i)
    (v' : ι → ℝ) (z : ι → ℂ) :
    properComplexGaussianDiagScoreFun (U⁻¹ *ᵥ m) (U⁻¹ *ᵥ m') v v' (U⁻¹ *ᵥ z) =
      properComplexGaussianSlepianBangsScoreFun m m' (U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ)
        (U * Matrix.diagonal (fun i ↦ (v' i : ℂ)) * Uᴴ) z := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (v i : ℂ)
  let D' : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (v' i : ℂ)
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUh : IsUnit Uᴴ := isUnit_conjTranspose_of_isUnit hU
  have hUhd : IsUnit (Uᴴ).det := (Matrix.isUnit_iff_isUnit_det Uᴴ).mp hUh
  have hD_pos : D.PosDef := Matrix.PosDef.diagonal fun i ↦ Complex.pos_iff.mpr ⟨hv i, rfl⟩
  have hD_unit : IsUnit D := hD_pos.isUnit
  have hCinv : (U * D * Uᴴ)⁻¹ = (Uᴴ)⁻¹ * D⁻¹ * U⁻¹ := inv_conj_diag_congr hU hD_unit
  have hUhinv : (U⁻¹)ᴴ = (Uᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_ |>.symm
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hUd, Matrix.conjTranspose_one]
  have hDinv : D⁻¹ = Matrix.diagonal fun i ↦ ((v i : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hv i).ne']
    · simp [hij]
  have hm_term :
      (∑ i : ι, 2 * (star ((U⁻¹ *ᵥ m') i) * ((U⁻¹ *ᵥ z) i - (U⁻¹ *ᵥ m) i)).re / v i) =
      2 * (star m' ⬝ᵥ (U * D * Uᴴ)⁻¹ *ᵥ (z - m)).re := by
    have hvec : star (U⁻¹ *ᵥ m') ⬝ᵥ D⁻¹ *ᵥ (U⁻¹ *ᵥ (z - m)) =
        star m' ⬝ᵥ (U * D * Uᴴ)⁻¹ *ᵥ (z - m) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hUhinv, ← hCinv]
    rw [← hvec, dotProduct, ← Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hDinv, Matrix.mulVec_diagonal, Pi.star_apply,
      show (U⁻¹ *ᵥ z) i - (U⁻¹ *ᵥ m) i = (U⁻¹ *ᵥ (z - m)) i by rw [Matrix.mulVec_sub, Pi.sub_apply],
      show ((2 : ℝ) : ℂ) * (star ((U⁻¹ *ᵥ m') i) * ((v i : ℂ)⁻¹ * (U⁻¹ *ᵥ (z - m)) i)) =
        (((2 / v i : ℝ) : ℂ) * (star ((U⁻¹ *ᵥ m') i) * (U⁻¹ *ᵥ (z - m)) i)) by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have hq_term : (∑ i : ι, v' i * (‖(U⁻¹ *ᵥ z) i - (U⁻¹ *ᵥ m) i‖ ^ 2 / v i - 1) / v i) =
      (star (z - m) ⬝ᵥ ((U * D * Uᴴ)⁻¹ * (U * D' * Uᴴ) * (U * D * Uᴴ)⁻¹) *ᵥ (z - m)).re -
        ((U * D * Uᴴ)⁻¹ * (U * D' * Uᴴ)).trace.re := by
    have hmid : (U * D * Uᴴ)⁻¹ * (U * D' * Uᴴ) * (U * D * Uᴴ)⁻¹ =
        (Uᴴ)⁻¹ * (D⁻¹ * D' * D⁻¹) * U⁻¹ := by
      rw [hCinv]
      calc ((Uᴴ)⁻¹ * D⁻¹ * U⁻¹) * (U * D' * Uᴴ) * ((Uᴴ)⁻¹ * D⁻¹ * U⁻¹)
          = (Uᴴ)⁻¹ * D⁻¹ * (U⁻¹ * U) * D' * (Uᴴ * (Uᴴ)⁻¹) * D⁻¹ * U⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (Uᴴ)⁻¹ * (D⁻¹ * D' * D⁻¹) * U⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ hUd, Matrix.mul_one, Matrix.mul_nonsing_inv _ hUhd,
                Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hq : star (z - m) ⬝ᵥ ((Uᴴ)⁻¹ * (D⁻¹ * D' * D⁻¹) * U⁻¹) *ᵥ (z - m) =
        star (U⁻¹ *ᵥ (z - m)) ⬝ᵥ (D⁻¹ * D' * D⁻¹) *ᵥ (U⁻¹ *ᵥ (z - m)) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hUhinv, ← Matrix.mul_assoc]
    have htr : ((U * D * Uᴴ)⁻¹ * (U * D' * Uᴴ)).trace = (D⁻¹ * D').trace := by
      rw [hCinv]
      calc (((Uᴴ)⁻¹ * D⁻¹ * U⁻¹) * (U * D' * Uᴴ)).trace
          = ((Uᴴ)⁻¹ * (D⁻¹ * ((U⁻¹ * U) * D') * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Uᴴ)⁻¹ * ((D⁻¹ * D') * Uᴴ)).trace := by
            rw [Matrix.nonsing_inv_mul _ hUd, Matrix.one_mul]
        _ = (Uᴴ * ((Uᴴ)⁻¹ * (D⁻¹ * D'))).trace := by
            rw [← Matrix.mul_assoc (Uᴴ)⁻¹ (D⁻¹ * D') Uᴴ,
              Matrix.trace_mul_comm ((Uᴴ)⁻¹ * (D⁻¹ * D')) Uᴴ]
        _ = (D⁻¹ * D').trace := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUhd, Matrix.one_mul]
    rw [hmid, hq, htr, hDinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
      Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnsq : (star ((U⁻¹ *ᵥ (z - m)) i) *
        (((v i : ℂ)⁻¹ * (v' i : ℂ) * (v i : ℂ)⁻¹) * (U⁻¹ *ᵥ (z - m)) i)).re =
        v' i * (‖(U⁻¹ *ᵥ (z - m)) i‖ ^ 2 / v i) / v i := by
      rw [show star ((U⁻¹ *ᵥ (z - m)) i) * (((v i : ℂ)⁻¹ * (v' i : ℂ) * (v i : ℂ)⁻¹) *
            (U⁻¹ *ᵥ (z - m)) i) = (((v' i / v i ^ 2 : ℝ) : ℂ) *
            ((U⁻¹ *ᵥ (z - m)) i * star ((U⁻¹ *ᵥ (z - m)) i))) by push_cast; ring,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [show (U⁻¹ *ᵥ z) i - (U⁻¹ *ᵥ m) i = (U⁻¹ *ᵥ (z - m)) i by
        rw [Matrix.mulVec_sub, Pi.sub_apply]]
    rw [hnsq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [properComplexGaussianDiagScoreFun_apply, Finset.sum_add_distrib, hm_term, hq_term]
  rfl

private lemma slepianBangs_and_fisherInfo_congr_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {C : ℝ → Matrix ι ι ℂ} {C' : Matrix ι ι ℂ}
    {U : Matrix ι ι ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hU : IsUnit U)
    (hC_eq : ∀ᶠ t in 𝓝 θ, C t = U * Matrix.diagonal (fun i ↦ (v t i : ℂ)) * Uᴴ)
    (hC' : C' = U * Matrix.diagonal (fun i ↦ (v' i : ℂ)) * Uᴴ)
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    HasScoreAt (fun t ↦ properComplexGaussianMeasure (m t) (C t)) θ
      (properComplexGaussianSlepianBangsScore (m θ) m' (C θ) C') ∧
    fisherInfo (fun t ↦ properComplexGaussianMeasure (m t) (C t)) θ =
      ENNReal.ofReal (((C θ)⁻¹ * C' * (C θ)⁻¹ * C').trace.re +
        2 * (star m' ⬝ᵥ (C θ)⁻¹ *ᵥ m').re) := by
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hm_inv (i : ι) : HasDerivAt (fun t ↦ (U⁻¹ *ᵥ m t) i) ((U⁻¹ *ᵥ m') i) θ := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ (hm j).const_mul (U⁻¹ i j)
  have hdiag := hasScoreAt_properComplexGaussian_diag hm_inv hv hv_pos
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    { toFun := fun z ↦ U *ᵥ z
      invFun := fun z ↦ U⁻¹ *ᵥ z
      left_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUd, Matrix.one_mulVec]
      right_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUd, Matrix.one_mulVec]
      measurable_toFun := (Matrix.mulVecLin U).toContinuousLinearMap.continuous.measurable
      measurable_invFun := (Matrix.mulVecLin U⁻¹).toContinuousLinearMap.continuous.measurable }
  have hpush := hdiag.map_measurableEquiv e
  have hhv_pos : ∀ᶠ t in 𝓝 θ, ∀ i : ι, 0 < v t i :=
    eventually_all.mpr fun i ↦ (hv i).continuousAt.tendsto.eventually (lt_mem_nhds (hv_pos i))
  have hfam : (fun t ↦ (properComplexGaussianMeasure (U⁻¹ *ᵥ m t)
        (Matrix.diagonal fun i ↦ (v t i : ℂ))).map e) =ᶠ[𝓝 θ]
      fun t ↦ properComplexGaussianMeasure (m t) (C t) := by
    filter_upwards [hC_eq, hhv_pos] with t ht hvt
    have hD_psd : (Matrix.diagonal fun i ↦ (v t i : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hvt i).le
    have he_eq : (e : (ι → ℂ) → (ι → ℂ)) = fun z ↦ U *ᵥ z + 0 :=
      funext fun z ↦ (add_zero (U *ᵥ z)).symm
    rw [he_eq, map_affine_properComplexGaussianMeasure _ hD_psd U 0, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hUd, Matrix.one_mulVec, add_zero, ht]
  have hθ_eq : (properComplexGaussianMeasure (U⁻¹ *ᵥ m θ)
      (Matrix.diagonal fun i ↦ (v θ i : ℂ))).map e =
      properComplexGaussianMeasure (m θ) (C θ) := hfam.self_of_nhds
  have hCθ : C θ = U * Matrix.diagonal (fun i ↦ (v θ i : ℂ)) * Uᴴ := hC_eq.self_of_nhds
  have hCθ_pd : (C θ).PosDef := by
    rw [hCθ]
    exact (Matrix.PosDef.diagonal fun i ↦
        Complex.pos_iff.mpr ⟨hv_pos i, rfl⟩).mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hU)
  have hC'_h : C'.IsHermitian := by
    rw [hC']
    exact Matrix.isHermitian_mul_mul_conjTranspose U
      (Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _)
  let u_sb := properComplexGaussianSlepianBangsScore (m θ) m' (C θ) C'
  have hae : (scoreMapMeasurableEquiv _ e
      (properComplexGaussianDiagScore (U⁻¹ *ᵥ m θ) (U⁻¹ *ᵥ m') (v θ) v') : (ι → ℂ) → ℝ) =ᵐ[
      (properComplexGaussianMeasure (U⁻¹ *ᵥ m θ) (Matrix.diagonal fun i ↦ (v θ i : ℂ))).map e]
      u_sb := by
    have hmp := measurePreserving_symm_map_loc
      (properComplexGaussianMeasure (U⁻¹ *ᵥ m θ) (Matrix.diagonal fun i ↦ (v θ i : ℂ))) e
    have hcoe : (u_sb : (ι → ℂ) → ℝ) =ᵐ[
        (properComplexGaussianMeasure (U⁻¹ *ᵥ m θ)
          (Matrix.diagonal fun i ↦ (v θ i : ℂ))).map e]
        properComplexGaussianSlepianBangsScoreFun (m θ) m' (C θ) C' := by
      rw [hθ_eq]
      exact coeFn_properComplexGaussianSlepianBangsScore (m θ) m' (C θ) C'
    filter_upwards [coeFn_scoreMapMeasurableEquiv _ e _,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (coeFn_properComplexGaussianDiagScore (U⁻¹ *ᵥ m θ) (U⁻¹ *ᵥ m') (v θ) v'),
      hcoe] with z hz1 hz2 hz3
    dsimp only [Function.comp_apply] at hz2
    rw [hz1, hz2, show e.symm z = U⁻¹ *ᵥ z from rfl,
      slepianBangs_score_eq_diag_pullback hU (m θ) m' hv_pos v' z, ← hCθ, ← hC']
    exact hz3.symm
  have hsc_final : HasScoreAt (fun t ↦ properComplexGaussianMeasure (m t) (C t)) θ u_sb :=
    hpush.congr_nhds hfam hae
  refine ⟨hsc_final, ?_⟩
  rw [hsc_final.fisherInfo_eq, norm_sq_properComplexGaussianSlepianBangsScore hCθ_pd hC'_h]

/-- Quadratic-mean differentiability (`HasScoreAt`) for a proper complex Gaussian family
`t ↦ CN(m t, C t)` admitting a fixed invertible congruence diagonalization `U diag(v t) Uᴴ`
near `θ` with `∀ i, 0 < v θ i`. -/
theorem hasScoreAt_properComplexGaussian_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {C : ℝ → Matrix ι ι ℂ} {C' : Matrix ι ι ℂ}
    {U : Matrix ι ι ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hU : IsUnit U)
    (hC_eq : ∀ᶠ t in 𝓝 θ, C t = U * Matrix.diagonal (fun i ↦ (v t i : ℂ)) * Uᴴ)
    (hC' : C' = U * Matrix.diagonal (fun i ↦ (v' i : ℂ)) * Uᴴ)
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    HasScoreAt (fun t ↦ properComplexGaussianMeasure (m t) (C t)) θ
      (properComplexGaussianSlepianBangsScore (m θ) m' (C θ) C') :=
  (slepianBangs_and_fisherInfo_congr_aux hU hC_eq hC' hm hv hv_pos).1

/-- Extended-real Fisher information equals the scalar Slepian–Bangs formula under fixed
congruence diagonalization. -/
theorem fisherInfo_properComplexGaussian_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {C : ℝ → Matrix ι ι ℂ} {C' : Matrix ι ι ℂ}
    {U : Matrix ι ι ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hU : IsUnit U)
    (hC_eq : ∀ᶠ t in 𝓝 θ, C t = U * Matrix.diagonal (fun i ↦ (v t i : ℂ)) * Uᴴ)
    (hC' : C' = U * Matrix.diagonal (fun i ↦ (v' i : ℂ)) * Uᴴ)
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    fisherInfo (fun t ↦ properComplexGaussianMeasure (m t) (C t)) θ =
      ENNReal.ofReal (((C θ)⁻¹ * C' * (C θ)⁻¹ * C').trace.re +
        2 * (star m' ⬝ᵥ (C θ)⁻¹ *ᵥ m').re) :=
  (slepianBangs_and_fisherInfo_congr_aux hU hC_eq hC' hm hv hv_pos).2

/-- Continuous linear Slepian–Bangs score operator on a general real normed space `E`, built
directly from `m' : E →L[ℝ] (ι → ℂ)` and entrywise `C' : ι → ι → (E →L[ℝ] ℂ)` without needing
matrix norm instances. -/
def properComplexGaussianSlepianBangsScoreOp {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (m' : E →L[ℝ] (ι → ℂ)) (C' : ι → ι → (E →L[ℝ] ℂ)) :
    E →L[ℝ] Lp ℝ 2 (properComplexGaussianMeasure m C) :=
  (∑ i : ι,
    (((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
      m').smulRight (properComplexGaussianSlepianBangsScore m (Pi.single i 1) C 0) +
    ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
      m').smulRight (properComplexGaussianSlepianBangsScore m (Pi.single i Complex.I) C 0))) +
  ∑ i : ι, ∑ j : ι,
    ((Complex.reCLM.comp (C' i j)).smulRight
      (properComplexGaussianSlepianBangsScore m 0 C (Matrix.single i j 1)) +
    (Complex.imCLM.comp (C' i j)).smulRight
      (properComplexGaussianSlepianBangsScore m 0 C (Matrix.single i j Complex.I)))

/-- Definitional unfolding of `properComplexGaussianSlepianBangsScoreOp`. -/
lemma properComplexGaussianSlepianBangsScoreOp_def {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (m' : E →L[ℝ] (ι → ℂ)) (C' : ι → ι → (E →L[ℝ] ℂ)) :
    properComplexGaussianSlepianBangsScoreOp m C m' C' =
      (∑ i : ι,
        (((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
          m').smulRight (properComplexGaussianSlepianBangsScore m (Pi.single i 1) C 0) +
        ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
          m').smulRight (properComplexGaussianSlepianBangsScore m (Pi.single i Complex.I) C 0))) +
      ∑ i : ι, ∑ j : ι,
        ((Complex.reCLM.comp (C' i j)).smulRight
          (properComplexGaussianSlepianBangsScore m 0 C (Matrix.single i j 1)) +
        (Complex.imCLM.comp (C' i j)).smulRight
          (properComplexGaussianSlepianBangsScore m 0 C (Matrix.single i j Complex.I))) := by rfl

private lemma slepianBangsScore_zero_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) :
    properComplexGaussianSlepianBangsScore m 0 C 0 = 0 := by
  simpa using properComplexGaussianSlepianBangsScore_smul (0 : ℝ) m 0 C 0

/-- Evaluation of `properComplexGaussianSlepianBangsScoreOp` on `d : E`. -/
@[simp, grind =]
theorem properComplexGaussianSlepianBangsScoreOp_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (C : Matrix ι ι ℂ)
    (m' : E →L[ℝ] (ι → ℂ)) (C' : ι → ι → (E →L[ℝ] ℂ)) (d : E) :
    properComplexGaussianSlepianBangsScoreOp m C m' C' d =
      properComplexGaussianSlepianBangsScore m (m' d) C (Matrix.of fun i j ↦ C' i j d) := by
  rw [properComplexGaussianSlepianBangsScoreOp_def, add_apply, FunLike.coe_sum,
    FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
  have h1 : (∑ i : ι,
      ((m' d i).re • properComplexGaussianSlepianBangsScore m (Pi.single i 1) C 0 +
        (m' d i).im • properComplexGaussianSlepianBangsScore m (Pi.single i Complex.I) C 0)) =
      properComplexGaussianSlepianBangsScore m (m' d) C 0 := by
    have ht (i : ι) :
        ((m' d i).re • properComplexGaussianSlepianBangsScore m (Pi.single i 1) C 0 +
          (m' d i).im • properComplexGaussianSlepianBangsScore m (Pi.single i Complex.I) C 0) =
          properComplexGaussianSlepianBangsScore m (Pi.single i (m' d i)) C 0 := by
      rw [← properComplexGaussianSlepianBangsScore_smul,
        ← properComplexGaussianSlepianBangsScore_smul, ← properComplexGaussianSlepianBangsScore_add]
      simp only [smul_zero, add_zero]
      congr 1; ext j; by_cases hj : j = i
      · subst hj; simp [Complex.real_smul, Complex.re_add_im]
      · simp [hj]
    simp_rw [ht]
    suffices ∀ s : Finset ι, (∑ i ∈ s, properComplexGaussianSlepianBangsScore m
        (Pi.single i (m' d i)) C 0) =
        properComplexGaussianSlepianBangsScore m (fun k ↦ if k ∈ s then m' d k else 0) C 0 by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [Pi.zero_def] using (slepianBangsScore_zero_tangent m C).symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, ← properComplexGaussianSlepianBangsScore_add, add_zero]
      congr 1; ext k; by_cases hk : k = i <;> simp [hk, Finset.mem_insert, hi]
  have h2 : (∑ i : ι, ∑ j : ι,
      ((C' i j d).re • properComplexGaussianSlepianBangsScore m 0 C (Matrix.single i j 1) +
        (C' i j d).im • properComplexGaussianSlepianBangsScore m 0 C
          (Matrix.single i j Complex.I))) =
      properComplexGaussianSlepianBangsScore m 0 C (Matrix.of fun i j ↦ C' i j d) := by
    have ht (ij : ι × ι) :
        ((C' ij.1 ij.2 d).re • properComplexGaussianSlepianBangsScore m 0 C
            (Matrix.single ij.1 ij.2 1) +
          (C' ij.1 ij.2 d).im • properComplexGaussianSlepianBangsScore m 0 C
            (Matrix.single ij.1 ij.2 Complex.I)) =
          properComplexGaussianSlepianBangsScore m 0 C (Matrix.single ij.1 ij.2 (C' ij.1 ij.2 d)) :=
      by
      rw [← properComplexGaussianSlepianBangsScore_smul,
        ← properComplexGaussianSlepianBangsScore_smul, ← properComplexGaussianSlepianBangsScore_add]
      simp only [smul_zero, add_zero]
      congr 1; ext a b; by_cases h : ij.1 = a ∧ ij.2 = b
      · rcases h with ⟨rfl, rfl⟩
        simp [Matrix.single, Complex.real_smul, Complex.re_add_im]
      · simp [Matrix.single, h]
    rw [← Fintype.sum_prod_type']
    change (∑ ij : ι × ι, ((C' ij.1 ij.2 d).re •
        properComplexGaussianSlepianBangsScore m 0 C (Matrix.single ij.1 ij.2 1) +
        (C' ij.1 ij.2 d).im •
          properComplexGaussianSlepianBangsScore m 0 C (Matrix.single ij.1 ij.2 Complex.I))) = _
    simp_rw [ht]
    suffices ∀ s : Finset (ι × ι), (∑ ij ∈ s,
        properComplexGaussianSlepianBangsScore m 0 C (Matrix.single ij.1 ij.2 (C' ij.1 ij.2 d))) =
        properComplexGaussianSlepianBangsScore m 0 C
          (Matrix.of fun i j ↦ if (i, j) ∈ s then C' i j d else 0) by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa [show (Matrix.of fun _ _ : ι ↦ (0 : ℂ)) = 0 from rfl] using
          (slepianBangsScore_zero_tangent m C).symm
    | insert ij s hij ih =>
      rw [Finset.sum_insert hij, ih, ← properComplexGaussianSlepianBangsScore_add, add_zero]
      congr 1; ext a b
      by_cases h1 : a = ij.1 <;> by_cases h2 : b = ij.2 <;>
        simp [Matrix.single, Prod.ext_iff, Finset.mem_insert, h1, h2, eq_comm, hij]
  simp_rw [FunLike.coe_sum, Finset.sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply]
  rw [h1, h2, ← properComplexGaussianSlepianBangsScore_add, add_zero, zero_add]

/-- Closed-form Fisher bilinear form of `properComplexGaussianSlepianBangsScoreOp`. -/
theorem fisherBilin_properComplexGaussianSlepianBangsScoreOp {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hC : C.PosDef) (m' : E →L[ℝ] (ι → ℂ)) (C' : ι → ι → (E →L[ℝ] ℂ)) {d₁ d₂ : E}
    (hC₁ : (Matrix.of fun i j ↦ C' i j d₁).IsHermitian)
    (hC₂ : (Matrix.of fun i j ↦ C' i j d₂).IsHermitian) :
    fisherBilin (properComplexGaussianSlepianBangsScoreOp m C m' C') d₁ d₂ =
      (C⁻¹ * (Matrix.of fun i j ↦ C' i j d₁) * C⁻¹ *
          (Matrix.of fun i j ↦ C' i j d₂)).trace.re +
        2 * (star (m' d₁) ⬝ᵥ C⁻¹ *ᵥ m' d₂).re := by
  rw [fisherBilin_apply, properComplexGaussianSlepianBangsScoreOp_apply,
    properComplexGaussianSlepianBangsScoreOp_apply,
    inner_properComplexGaussianSlepianBangsScore hC hC₁ hC₂]

/-- Closed-form coordinate Fisher matrix of `properComplexGaussianSlepianBangsScoreOp`. -/
theorem fisherMatrix_properComplexGaussianSlepianBangsScoreOp {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ι → ℂ} {C : Matrix ι ι ℂ} (hC : C.PosDef)
    (m' : (κ → ℝ) →L[ℝ] (ι → ℂ)) (C' : ι → ι → ((κ → ℝ) →L[ℝ] ℂ))
    (hCh : ∀ a : κ, (Matrix.of fun i j ↦ C' i j (Pi.single a 1)).IsHermitian) (a b : κ) :
    fisherMatrix (properComplexGaussianSlepianBangsScoreOp m C m' C') a b =
      (C⁻¹ * (Matrix.of fun i j ↦ C' i j (Pi.single a 1)) * C⁻¹ *
          (Matrix.of fun i j ↦ C' i j (Pi.single b 1))).trace.re +
        2 * (star (m' (Pi.single a 1)) ⬝ᵥ C⁻¹ *ᵥ m' (Pi.single b 1)).re := by
  rw [fisherMatrix_apply, properComplexGaussianSlepianBangsScoreOp_apply,
    properComplexGaussianSlepianBangsScoreOp_apply,
    inner_properComplexGaussianSlepianBangsScore hC (hCh a) (hCh b)]

private lemma hasDirectionalScoreAt_of_congr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Measure (ι → ℂ)} {m₀ m₁ m' : ι → ℂ} {C₀ C₁ C' : Matrix ι ι ℂ} (hm : m₀ = m₁)
    (hC : C₀ = C₁)
    (h : IsProbabilityMeasure (properComplexGaussianMeasure m₀ C₀) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq (properComplexGaussianMeasure m₀ C₀) (Q t) t
          (properComplexGaussianSlepianBangsScore m₀ m' C₀ C')) (𝓝[≠] 0) (𝓝 0)) :
    IsProbabilityMeasure (properComplexGaussianMeasure m₁ C₁) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq (properComplexGaussianMeasure m₁ C₁) (Q t) t
          (properComplexGaussianSlepianBangsScore m₁ m' C₁ C')) (𝓝[≠] 0) (𝓝 0) := by
  subst hm hC; exact h

/-- Multi-parameter `HasLinearScoreOpAt` for `x ↦ CN(m x, C x)` under fixed congruence
diagonalization `C x = U * diag(v x) * Uᴴ` near `θ` with `∀ i, 0 < v θ i`. -/
theorem hasLinearScoreOpAt_properComplexGaussian_congr {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → ι → ℂ} {m' : E →L[ℝ] (ι → ℂ)}
    {C : E → Matrix ι ι ℂ} {C' : ι → ι → (E →L[ℝ] ℂ)}
    {U : Matrix ι ι ℂ} {v : E → ι → ℝ} {v' : E →L[ℝ] (ι → ℝ)} {θ : E}
    (hU : IsUnit U)
    (hC_eq : ∀ᶠ x in 𝓝 θ, C x = U * Matrix.diagonal (fun i ↦ (v x i : ℂ)) * Uᴴ)
    (hm : HasFDerivAt m m' θ)
    (hv : HasFDerivAt v v' θ) (hv_pos : ∀ i : ι, 0 < v θ i)
    (hC' : ∀ i j : ι, HasFDerivAt (fun x ↦ C x i j) (C' i j) θ) :
    HasLinearScoreOpAt (fun x ↦ properComplexGaussianMeasure (m x) (C x)) θ
      (properComplexGaussianSlepianBangsScoreOp (m θ) (C θ) m' C') := by
  rw [hasLinearScoreOpAt_iff]; intro d
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add θ
  have hcont_line : Tendsto (fun t : ℝ ↦ θ + t • d) (𝓝 0) (𝓝 θ) := by
    simpa using hline.continuousAt.tendsto
  have hC_line : ∀ᶠ t in 𝓝 (0 : ℝ),
      C (θ + t • d) = U * Matrix.diagonal (fun i ↦ (v (θ + t • d) i : ℂ)) * Uᴴ :=
    hcont_line.eventually hC_eq
  have hm_d (i : ι) : HasDerivAt (fun t : ℝ ↦ m (θ + t • d) i) (m' d i) (0 : ℝ) :=
    hasDerivAt_pi.mp (hm.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) i
  have hv_d (i : ι) : HasDerivAt (fun t : ℝ ↦ v (θ + t • d) i) (v' d i) (0 : ℝ) :=
    hasDerivAt_pi.mp (hv.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) i
  have hC'_mat : (Matrix.of fun i j ↦ C' i j d) =
      U * Matrix.diagonal (fun i ↦ (v' d i : ℂ)) * Uᴴ := by
    ext i j
    have hd1 : HasDerivAt (fun t : ℝ ↦ C (θ + t • d) i j) (C' i j d) (0 : ℝ) :=
      (hC' i j).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (U * Matrix.diagonal
        (fun k ↦ (v (θ + t • d) k : ℂ)) * Uᴴ) i j)
        ((U * Matrix.diagonal (fun k ↦ (v' d k : ℂ)) * Uᴴ) i j) (0 : ℝ) := by
      have hexp (y : ι → ℂ) : (U * Matrix.diagonal y * Uᴴ) i j =
          ∑ k : ι, U i k * y k * star (U j k) := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp_rw [hexp]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hvk := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv_d k)).const_mul
        (U i k) |>.mul_const (star (U j k))
      simpa [mul_assoc] using hvk
    have hd2' := hd2.congr_of_eventuallyEq (hC_line.mono fun t ht ↦ congrFun (congrFun ht i) j)
    exact hd1.unique hd2'
  have hsc := hasScoreAt_iff.mp (hasScoreAt_properComplexGaussian_congr hU hC_line hC'_mat hm_d hv_d
    (fun i ↦ by simpa using hv_pos i))
  rw [hasDirectionalScoreAt_iff, properComplexGaussianSlepianBangsScoreOp_apply]
  exact hasDirectionalScoreAt_of_congr_eq (congrArg m (by simp)) (congrArg C (by simp))
    ⟨hsc.1, by simpa only [zero_add] using hsc.2.1, by simpa only [zero_add] using hsc.2.2⟩

end SlepianBangs

/-! ### Non-Degenerate Fin-2 Witness -/

section Witnesses

/-- Concrete non-diagonal `Fin 2` witness for `hasLinearScoreOpAt_properComplexGaussian_congr`
with Hadamard unitary congruence `U`, positive eigenvalues `(2, 1)`, strictly positive-definite
Fisher information matrix `diag(3 / 2, 5 / 4)`, and closed-form Slepian–Bangs entry evaluation. -/
theorem exists_properComplexGaussianSlepianBangs_fin2_witness :
    ∃ (m : (Fin 2 → ℝ) → Fin 2 → ℂ) (C : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (properComplexGaussianMeasure (m 0) (C 0))),
      HasLinearScoreOpAt (fun x ↦ properComplexGaussianMeasure (m x) (C x)) 0 S ∧
        fisherMatrix S = ![![3 / 2, 0], ![0, 5 / 4]] ∧ (fisherMatrix S).PosDef := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  let U : Matrix (Fin 2) (Fin 2) ℂ := s • Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  have hss : s * starRingEnd ℂ s = (2⁻¹ : ℂ) := by
    rw [Complex.mul_conj']
    dsimp [s]
    rw [← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num), Complex.ofReal_inv]
    norm_num
  have hU_mul : U * Uᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      linear_combination 2 * hss
  have hUh_eq : Uᴴ = U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, s, Matrix.conjTranspose_apply]
  have hUh_mul : Uᴴ * U = 1 := by
    calc Uᴴ * U = U * Uᴴ := by rw [hUh_eq]
      _ = 1 := hU_mul
  have hU : IsUnit U := ⟨⟨U, Uᴴ, hU_mul, hUh_mul⟩, rfl⟩
  let m' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun i ↦
    if i = 0 then Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      0) else 0
  let m : (Fin 2 → ℝ) → Fin 2 → ℂ := fun x ↦ m' x
  let v₀ : Fin 2 → ℝ := ![2, 1]
  let v' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun _ ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let v : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ v₀ + v' x
  let C : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun x ↦ U * Matrix.diagonal (fun i ↦ (v x i : ℂ)) * Uᴴ
  let C' : Fin 2 → Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℂ) := fun i j ↦
    ∑ k : Fin 2, ((U i k * star (U j k)) •
      Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp v'))
  have hm_f : HasFDerivAt m m' 0 := m'.hasFDerivAt
  have hv_f : HasFDerivAt v v' 0 := by
    simpa [v] using (hasFDerivAt_const v₀ (0 : Fin 2 → ℝ)).add v'.hasFDerivAt
  have hv0_val : v 0 = ![2, 1] := by ext i; fin_cases i <;> simp [v, v₀]
  have hv_pos : ∀ i : Fin 2, 0 < v 0 i := fun i ↦ by fin_cases i <;> simp [hv0_val]
  have hC'_f (i j : Fin 2) : HasFDerivAt (fun x ↦ C x i j) (C' i j) 0 := by
    have hC'_eq (x : Fin 2 → ℝ) : C x i j = C 0 i j + C' i j x := by
      have hexp (y : Fin 2 → ℝ) :
          C y i j = ∑ k : Fin 2, (U i k * star (U j k)) * (v y k : ℂ) := by
        simp [C, Matrix.mul_apply]; ring_nf
      rw [hexp x, hexp 0]
      simp only [C', FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hvx : (v x k : ℂ) = (v 0 k : ℂ) + (v' x k : ℂ) := by
        simp [v, Complex.ofReal_add]
      rw [hvx]; ring
    have hfun : (fun x ↦ C x i j) = (fun _ ↦ C 0 i j) + ⇑(C' i j) := funext hC'_eq
    rw [hfun]
    simpa using (hasFDerivAt_const (C 0 i j) (0 : Fin 2 → ℝ)).add (C' i j).hasFDerivAt
  let S := properComplexGaussianSlepianBangsScoreOp (m 0) (C 0) m' C'
  have hlin : HasLinearScoreOpAt (fun x ↦ properComplexGaussianMeasure (m x) (C x)) 0 S :=
    hasLinearScoreOpAt_properComplexGaussian_congr hU (Eventually.of_forall fun _ ↦ rfl)
      hm_f hv_f hv_pos hC'_f
  have hC0_pd : (C 0).PosDef :=
    (Matrix.PosDef.diagonal fun i ↦ Complex.pos_iff.mpr ⟨hv_pos i, rfl⟩).mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr hU)
  have hC0_inv : (C 0)⁻¹ = U * Matrix.diagonal (fun i ↦ ((v 0 i : ℂ)⁻¹)) * Uᴴ := by
    rw [inv_conj_diag_congr hU ((Matrix.PosDef.diagonal fun i ↦
        Complex.pos_iff.mpr ⟨hv_pos i, rfl⟩).isUnit)]
    simp_rw [show (Uᴴ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = U from Matrix.inv_eq_right_inv hUh_mul,
      show (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = Uᴴ from Matrix.inv_eq_right_inv hU_mul]
    congr 2; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hv_pos i).ne']
    · simp [hij]
  have hCh (a : Fin 2) : (Matrix.of fun i j ↦ C' i j (Pi.single a 1)).IsHermitian := by
    have hmat : Matrix.of (fun i j ↦ C' i j (Pi.single a 1)) =
        U * Matrix.diagonal (fun k ↦ (v' (Pi.single a 1) k : ℂ)) * Uᴴ := by
      ext i j; simp [C', Matrix.mul_apply]; ring_nf
    rw [hmat]
    exact Matrix.isHermitian_mul_mul_conjTranspose U
      (Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _)
  have hI : fisherMatrix S = ![![3 / 2, 0], ![0, 5 / 4]] := by
    ext a b
    rw [fisherMatrix_properComplexGaussianSlepianBangsScoreOp hC0_pd m' C' hCh a b]
    have hC'_mat (c : Fin 2) : Matrix.of (fun i j ↦ C' i j (Pi.single c 1)) =
        U * Matrix.diagonal (fun k ↦ (v' (Pi.single c 1) k : ℂ)) * Uᴴ := by
      ext i j; simp [C', Matrix.mul_apply]; ring_nf
    rw [hC'_mat a, hC'_mat b, hC0_inv]
    have htr : ((U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *
        (U * Matrix.diagonal (fun k ↦ (v' (Pi.single a 1) k : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *
        (U * Matrix.diagonal (fun k ↦ (v' (Pi.single b 1) k : ℂ)) * Uᴴ)).trace.re =
        ∑ i : Fin 2, v' (Pi.single a 1) i * v' (Pi.single b 1) i / v 0 i ^ 2 := by
      have hsimp : (U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal (fun k ↦ (v' (Pi.single a 1) k : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal (fun k ↦ (v' (Pi.single b 1) k : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) *
            Matrix.diagonal (fun k ↦ (v' (Pi.single a 1) k : ℂ)) *
            Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) *
            Matrix.diagonal (fun k ↦ (v' (Pi.single b 1) k : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        iterate 3 rw [← Matrix.mul_assoc Uᴴ U, hUh_mul, Matrix.one_mul]
      rw [hsimp, Matrix.mul_assoc U, Matrix.trace_mul_comm, Matrix.mul_assoc _ Uᴴ U, hUh_mul,
        Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    have hma0 : m' (Pi.single 0 1) = ![1, 0] := by
      ext i; revert i; simp [Fin.forall_fin_two, m']
    have hma1 : m' (Pi.single 1 1) = 0 := by
      ext i; revert i; simp [Fin.forall_fin_two, m']
    have hm_t : ∀ c d : Fin 2, 2 * (star (m' (Pi.single c 1)) ⬝ᵥ
        (U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *ᵥ
        m' (Pi.single d 1)).re = if c = 0 ∧ d = 0 then 3 / 2 else 0 := by
      rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor
      · have hd : ((U * Matrix.diagonal (fun i ↦ (v 0 i : ℂ)⁻¹) * Uᴴ) *ᵥ
            (![1, 0] : Fin 2 → ℂ)) 0 = (3 / 4 : ℂ) := by
          have hss_u : (Real.sqrt 2 : ℂ)⁻¹ * starRingEnd ℂ s = (2⁻¹ : ℂ) := hss
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.diagonal_apply, Matrix.conjTranspose_apply, hv0_val, U]
          linear_combination (3 / 2 : ℂ) * hss_u
        rw [hma0]
        simp only [and_self, ↓reduceIte, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_one, star_zero,
          hd]
        norm_num
      · simp [hma1]
      · simp [hma1]
      · simp [hma1]
    rw [htr, hm_t a b]
    fin_cases a <;> fin_cases b <;> norm_num [hv0_val, v', Fin.sum_univ_two]
  have hpd : (fisherMatrix S).PosDef := by
    rw [hI]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr <| by
        ext i j; fin_cases i <;> fin_cases j <;> rfl)
      fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hx01 with h0 | h1
    · nlinarith [sq_nonneg (x 1), sq_pos_iff.mpr h0]
    · nlinarith [sq_nonneg (x 0), sq_pos_iff.mpr h1]
  exact ⟨m, C, S, hlin, hI, hpd⟩

end Witnesses

end InformationTheory

end
