module

public import PaperLib.Probability.RandomMatrix.DirectionalMoments
public import PaperLib.Probability.RandomMatrix.EffectiveDimension

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Serdobolskii's Sample-Covariance Resolvent Equation

Non-asymptotic master equation and Euclidean operator-norm error bounds for the expected
sample-covariance resolvent `∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P` (`z ≤ 0`) under standard
Lean axioms, following V. I. Serdobolskii (2008, *Multiparametric Statistics*, Theorem 3.1).

## Main declarations

* `ProbabilityTheory.iidSampleCovariance`, `ProbabilityTheory.iidSampleCovariance_def`,
  `ProbabilityTheory.iidSampleCovariance_apply`,
  `ProbabilityTheory.posSemidef_iidSampleCovariance`: empirical sample second-moment matrix.
* `ProbabilityTheory.serdobolskiiScale`, `ProbabilityTheory.serdobolskiiScale_def`,
  `ProbabilityTheory.serdobolskiiScale_zero`, `ProbabilityTheory.serdobolskiiErrorMatrix`,
  `ProbabilityTheory.serdobolskiiErrorMatrix_def`,
  `ProbabilityTheory.serdobolskiiErrorMatrix_zero`,
  `ProbabilityTheory.one_sub_mul_serdobolskiiScale_smul_mul_integral_inv_eq`: Serdobolskii scaling
  parameter `s₀(z)` and residual matrix `Ω(z)`.
* `ProbabilityTheory.serdobolskiiScale_eq_integral_inv`,
  `ProbabilityTheory.serdobolskiiScale_mem_Ioc`,
  `ProbabilityTheory.posDef_one_sub_mul_serdobolskiiScale_smul`,
  `ProbabilityTheory.l2_opNorm_inv_one_sub_mul_serdobolskiiScale_smul_le_one`: Sherman–Morrison
  expectation identities, `(0, 1]` localization, and deterministic-equivalent invertibility.
* `ProbabilityTheory.l2_opNorm_serdobolskiiErrorMatrix_le`,
  `ProbabilityTheory.serdobolskii_resolvent_eq`,
  `ProbabilityTheory.l2_opNorm_integral_inv_one_sub_smul_sub_le`,
  `ProbabilityTheory.l2_opNorm_integral_inv_smul_add_smul_one_sub_le`,
  `ProbabilityTheory.serdobolskii_finTwo_witness`: non-asymptotic operator-norm bounds, ridge
  specialization, and `Fin 2` Rademacher witness.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Private integration and matrix-norm helpers -/

section PrivateHelpers
variable {Ω ι : Type*}

private lemma integrable_sq_of_memLp_two [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 2 P) : Integrable (fun ω ↦ f ω ^ 2) P :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).congr
    (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs])

private abbrev sampleMat (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ := Matrix.vecMulVec v.ofLp v.ofLp

private def evalMatCLM [Fintype ι] [DecidableEq ι] (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ 1 fun M ↦ by
    rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

private def bilinMatCLM [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.mkContinuous ⟨⟨fun A ↦ ⟪u, A.toEuclideanLin v⟫_ℝ,
    fun _ _ ↦ by simp [map_add, inner_add_right]⟩,
    fun _ _ ↦ by simp [map_smul, real_inner_smul_right]⟩ (‖u‖ * ‖v‖) fun A ↦
      (norm_inner_le_norm u _).trans <|
        (mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg u)).trans_eq (by ring)

private lemma integrable_matrix_of_entries [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (h : ∀ i j, Integrable (fun ω ↦ A ω i j) P) :
    Integrable A P := by
  rw [show A = fun ω ↦ ∑ i : ι, ∑ j : ι,
      A ω i j • Matrix.of fun r c ↦ if r = i then if c = j then (1 : ℝ) else 0 else 0 by
    ext ω r c; simp [Matrix.sum_apply, mul_ite]]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h i j).smul_const _

private lemma integrable_matrix_entry [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (hA : Integrable A P) (i j : ι) :
    Integrable (fun ω ↦ A ω i j) P := (evalMatCLM i j).integrable_comp hA

private lemma integral_matrix_apply [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (hA : Integrable A P) (i j : ι) :
    (∫ ω, A ω ∂P) i j = ∫ ω, A ω i j ∂P := ((evalMatCLM i j).integral_comp_comm hA).symm

private lemma integral_matrix_trace [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {A : Ω → Matrix ι ι ℝ} (hA : Integrable A P) :
    (∫ ω, A ω ∂P).trace = ∫ ω, (A ω).trace ∂P := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_matrix_entry hA i i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_matrix_apply hA i i

private lemma vecMulVec_toEuclideanLin [Fintype ι] [DecidableEq ι] (w v : EuclideanSpace ℝ ι) :
    (sampleMat w).toEuclideanLin v = ⟪w, v⟫_ℝ • w := by
  apply WithLp.ofLp_injective 2; ext i; simp only [sampleMat, Matrix.toLpLin_apply, mulVec,
    dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply', conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_inner_le_of_norm_le_one [Fintype ι] {a x : EuclideanSpace ℝ ι} (ha : ‖a‖ ≤ 1) :
    |⟪a, x⟫_ℝ| ≤ ‖x‖ := ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm a x)).trans
  ((mul_le_mul_of_nonneg_right ha (norm_nonneg x)).trans_eq (one_mul _))

private lemma norm_toEuclideanLin_le_one [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    {a : EuclideanSpace ℝ ι} (hB : ‖B‖ ≤ 1) (ha : ‖a‖ ≤ 1) : ‖B.toEuclideanLin a‖ ≤ 1 :=
  (B.l2_opNorm_mulVec a).trans ((mul_le_mul hB ha (norm_nonneg a) zero_le_one).trans_eq (one_mul 1))

private lemma integrable_norm_pow_four [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) : Integrable (fun ω ↦ ‖x ω‖ ^ 4) P := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    hx.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_two_norm_sq [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) :
    MemLp (fun ω ↦ ‖x ω‖ ^ 2) 2 P := (memLp_two_iff_integrable_sq
  ((continuous_norm.pow 2).comp_aestronglyMeasurable hx.aestronglyMeasurable)).mpr
  ((integrable_norm_pow_four hx).congr (.of_forall fun _ ↦ by simp only [Pi.pow_apply]; ring))

private lemma integrable_inner_pow_four [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) (e : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪e, x ω⟫_ℝ ^ 4) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪e, x ω⟫_ℝ ^ 4) P :=
    ((continuous_const.inner continuous_id).pow 4).comp_aestronglyMeasurable hx.aestronglyMeasurable
  refine ((integrable_norm_pow_four hx).const_mul (‖e‖ ^ 4)).mono' hm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
  have h2 : ⟪e, x ω⟫_ℝ ^ 2 ≤ (‖e‖ * ‖x ω‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm e (x ω))) 2
  nlinarith [sq_nonneg (⟪e, x ω⟫_ℝ ^ 2), sq_nonneg ((‖e‖ * ‖x ω‖) ^ 2)]

private lemma abs_dotProduct_mulVec_le [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : |v.ofLp ⬝ᵥ (B *ᵥ v.ofLp)| ≤ ‖B‖ * ‖v‖ ^ 2 := by
  rw [show v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = ⟪v, B.toEuclideanLin v⟫_ℝ by
      rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, dotProduct, mulVec, mul_comm],
    ← Real.norm_eq_abs]
  exact ((norm_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left (B.l2_opNorm_mulVec v)
    (norm_nonneg v))).trans_eq (by ring)

private lemma memLp_two_dotProduct_mulVec [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P) (B : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ (x ω).ofLp ⬝ᵥ (B *ᵥ (x ω).ofLp)) 2 P := by
  classical
  have hm := (show Continuous fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) by
    simp only [dotProduct, mulVec]; fun_prop).comp_aestronglyMeasurable hx.aestronglyMeasurable
  exact ((memLp_two_norm_sq hx).const_mul ‖B‖).mono' hm (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_dotProduct_mulVec_le B (x ω))

private lemma memLp_coord [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {p : ℝ≥0∞}
    {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x p P) (i : ι) :
    MemLp (fun ω ↦ (x ω).ofLp i) p P :=
  hx.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (.of_forall fun ω ↦ PiLp.norm_apply_le (x ω) i)

private lemma integrable_vecMulVec_of_memLp_two [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 2 P) :
    Integrable (fun ω ↦ sampleMat (x ω)) P :=
  integrable_matrix_of_entries fun i j ↦ (memLp_coord hx i).integrable_mul (memLp_coord hx j)

private lemma inner_integral_vecMulVec_eq [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 2 P) (e : EuclideanSpace ℝ ι) :
    ⟪e, (∫ ω, sampleMat (x ω) ∂P).toEuclideanLin e⟫_ℝ = ∫ ω, ⟪e, x ω⟫_ℝ ^ 2 ∂P := by
  rw [show ⟪e, (∫ ω, sampleMat (x ω) ∂P).toEuclideanLin e⟫_ℝ =
      ∫ ω, bilinMatCLM e e (sampleMat (x ω)) ∂P from
    ((bilinMatCLM e e).integral_comp_comm (integrable_vecMulVec_of_memLp_two hx)).symm]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ⟪e, (sampleMat (x ω)).toEuclideanLin e⟫_ℝ = ⟪e, x ω⟫_ℝ ^ 2
  rw [vecMulVec_toEuclideanLin, real_inner_smul_right, real_inner_comm (x ω) e, sq]

private lemma integral_mul_le_sqrt_mul_sqrt [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (_hf_nn : ∀ ω, 0 ≤ f ω) (_hg_nn : ∀ ω, 0 ≤ g ω) :
    ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hf2 := integrable_sq_of_memLp_two hf
  have hg2 := integrable_sq_of_memLp_two hg
  have hfg := hf.integrable_mul hg
  set a := ∫ ω, f ω ^ 2 ∂P; set b := ∫ ω, f ω * g ω ∂P; set c := ∫ ω, g ω ^ 2 ∂P
  have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hae : f =ᵐ[P] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp ha0.symm]
        with ω hω
      exact sq_eq_zero_iff.mp hω
    have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := hae.mono fun ω hω ↦ by simp [hω]
    dsimp only [b]; rw [integral_congr_ae hfg0]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · set t : ℝ := b / a
    have hquad_nn : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
      have hint_eq : ∫ ω, (t * f ω - g ω) ^ 2 ∂P = t ^ 2 * a - 2 * t * b + c := by
        rw [show (fun ω ↦ (t * f ω - g ω) ^ 2) =
            fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 from funext fun _ ↦ by ring]
        have hf2' : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf2.const_mul (t ^ 2)
        have hfg' : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P :=
          (hf.integrable_mul hg).const_mul (2 * t)
        rw [integral_add (f := fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω))
            (g := fun ω ↦ g ω ^ 2) (hf2'.sub hfg') hg2,
          integral_sub (f := fun ω ↦ t ^ 2 * f ω ^ 2)
            (g := fun ω ↦ 2 * t * (f ω * g ω)) hf2' hfg',
          integral_const_mul, integral_const_mul]
      rw [← hint_eq]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_le : b ^ 2 ≤ a * c := by
      have hdiv : 0 ≤ (a * c - b ^ 2) / a := by
        calc 0 ≤ t ^ 2 * a - 2 * t * b + c := hquad_nn
          _ = (a * c - b ^ 2) / a := by dsimp only [t]; field_simp [ha_pos.ne']; ring
      have hmul := mul_nonneg hdiv ha_pos.le
      rw [div_mul_cancel₀ _ ha_pos.ne'] at hmul
      linarith
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha_nn c

end PrivateHelpers

/-! ### Serdobolskii's sample-covariance resolvent equation -/

section SerdobolskiiResolvent
variable {Ω ι : Type*}

/-- Empirical sample second-moment matrix `(n : ℝ)⁻¹ • ∑ k : Fin n, x_k x_kᵀ`. -/
def iidSampleCovariance {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    Matrix ι ι ℝ := (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp

/-- Definitional unfolding of `iidSampleCovariance`. -/
theorem iidSampleCovariance_def {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    iidSampleCovariance X ω =
      (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.vecMulVec (X k ω).ofLp (X k ω).ofLp := by rfl

/-- Entrywise formula for `iidSampleCovariance`. -/
@[simp] theorem iidSampleCovariance_apply {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι)
    (ω : Ω) (i j : ι) :
    iidSampleCovariance X ω i j = (n : ℝ)⁻¹ * ∑ k : Fin n, (X k ω).ofLp i * (X k ω).ofLp j := by
  simp [iidSampleCovariance, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma posSemidef_vecMulVec_self [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]) fun u ↦ ?_
  rw [show star u ⬝ᵥ (Matrix.vecMulVec v v *ᵥ u) = (v ⬝ᵥ u) ^ 2 by
    simp only [star_trivial, dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact sq_nonneg _

private lemma posSemidef_finset_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih => rw [Finset.sum_insert ha]; exact
      (hf a (Finset.mem_insert_self a t)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The empirical sample second-moment matrix is pointwise positive semidefinite. -/
theorem posSemidef_iidSampleCovariance [Finite ι] {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι)
    (ω : Ω) : (iidSampleCovariance X ω).PosSemidef :=
  (posSemidef_finset_sum Finset.univ _ fun k _ ↦
    posSemidef_vecMulVec_self (X k ω).ofLp).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private def sumCovDet {α : Type*} (s : Finset α) (c : ℝ) (v : α → EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ := c • ∑ k ∈ s, sampleMat (v k)

private lemma posSemidef_sumCovDet {α : Type*} [Finite ι] (s : Finset α) {c : ℝ} (hc : 0 ≤ c)
    (v : α → EuclideanSpace ℝ ι) : (sumCovDet s c v).PosSemidef :=
  (posSemidef_finset_sum s _ fun k _ ↦ posSemidef_vecMulVec_self (v k).ofLp).smul hc

private lemma sumCovDet_split {α : Type*} [DecidableEq α] {s : Finset α} {k : α} (hk : k ∈ s)
    (c : ℝ) (v : α → EuclideanSpace ℝ ι) :
    sumCovDet s c v = sumCovDet (s.erase k) c v + c • sampleMat (v k) := by
  simp only [sumCovDet]; rw [← Finset.add_sum_erase _ _ hk, smul_add, add_comm]

private lemma posSemidef_leaveOne_and_split [Finite ι] {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (k0 : Fin n) (ω : Ω) :
    (sumCovDet (Finset.univ.erase k0) (n : ℝ)⁻¹ (fun j ↦ X j ω)).PosSemidef ∧
    iidSampleCovariance X ω =
      sumCovDet (Finset.univ.erase k0) (n : ℝ)⁻¹ (fun j ↦ X j ω) + (n : ℝ)⁻¹ • sampleMat (X k0 ω) :=
  ⟨posSemidef_sumCovDet _ (inv_nonneg.mpr (Nat.cast_nonneg n)) _,
   sumCovDet_split (Finset.mem_univ k0) (n : ℝ)⁻¹ (fun j ↦ X j ω)⟩

private lemma continuous_quadForm_pair [Fintype ι] :
    Continuous fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp) := by
  classical
  exact (show (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)) =
    fun p ↦ ∑ i : ι, p.2.ofLp i * ∑ j : ι, evalMatCLM i j p.1 * p.2.ofLp j from rfl) ▸ by fun_prop

private lemma continuous_trace_mul_const [Fintype ι] (S : Matrix ι ι ℝ) (c : ℝ) :
    Continuous fun B : Matrix ι ι ℝ ↦ c * (S * B).trace := by
  classical
  exact (show (fun B : Matrix ι ι ℝ ↦ c * (S * B).trace) =
    fun B ↦ c * ∑ i : ι, ∑ j : ι, S i j * evalMatCLM j i B from rfl) ▸ by fun_prop

section MatrixOps
variable [Fintype ι] [DecidableEq ι]

private abbrev resSum {n : ℕ} (s : Finset (Fin n)) (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ)
    (ω : Ω) : Matrix ι ι ℝ := (1 - z • sumCovDet s (n : ℝ)⁻¹ (fun j ↦ X j ω))⁻¹

private lemma resolvent_mul_sub_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {z : ℝ} (hz : z ≤ 0) :
    z • (S * (1 - z • S)⁻¹) = (1 - z • S)⁻¹ - 1 := by
  have hmul := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hS.isUnit_one_sub_smul hz))
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hmul
  exact eq_sub_of_add_eq (by rw [add_comm]; exact (eq_add_of_sub_eq hmul).symm)

private lemma one_le_one_sub_mul_dotProduct_inv {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {z c : ℝ}
    (hz : z ≤ 0) (hc : 0 ≤ c) (v : ι → ℝ) : 1 ≤ 1 - z * c * (v ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ v)) := by
  nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hz) hc) (show 0 ≤ v ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ v) by
    simpa using (hS.posDef_one_sub_smul hz).inv.posSemidef.dotProduct_mulVec_nonneg v)]

private lemma continuous_inner_toEuclideanLin (a : EuclideanSpace ℝ ι) :
    Continuous fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ ⟪p.1.toEuclideanLin a, p.2⟫_ℝ := by
  rw [show (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ ⟪p.1.toEuclideanLin a, p.2⟫_ℝ) =
      fun p ↦ ∑ i : ι, (∑ j : ι, evalMatCLM i j p.1 * a.ofLp j) * p.2.ofLp i by
    ext ⟨B, y⟩; simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial,
      Matrix.toLpLin_apply, mulVec, dotProduct]; rfl]; fun_prop

private lemma measurable_inv_one_sub_smul_sumCovDet {α : Type*} (s : Finset α) (c z : ℝ) :
    Measurable fun v : α → EuclideanSpace ℝ ι ↦ (1 - z • sumCovDet s c v)⁻¹ := by
  refine TauCeti.measurable_matrix_inv.comp <| Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [sumCovDet, sampleMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  have hc (k : α) (r : ι) : Measurable fun v : α → EuclideanSpace ℝ ι ↦ (v k).ofLp r :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) r).measurable.comp (measurable_pi_apply k)
  exact measurable_const.sub (measurable_const.mul (measurable_const.mul
    (Finset.measurable_sum s fun k _ ↦ (hc k i).mul (hc k j))))

private lemma l2_opNorm_le_of_forall_inner_le (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace ℝ ι, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ C) :
    ‖A‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : v = 0; · simp [hv]
  set w := Matrix.toEuclideanCLM (𝕜 := ℝ) A v
  by_cases hw : w = 0; · rw [hw, norm_zero]; exact mul_nonneg hC (norm_nonneg v)
  have hv_pos := norm_pos_iff.mpr hv; have hw_pos := norm_pos_iff.mpr hw
  have hunit {x : EuclideanSpace ℝ ι} (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']
  have hinner : ⟪‖w‖⁻¹ • w, A.toEuclideanLin (‖v‖⁻¹ • v)⟫_ℝ = ‖w‖ / ‖v‖ := by
    rw [show A.toEuclideanLin (‖v‖⁻¹ • v) = ‖v‖⁻¹ • w by
        simp [w, map_smul, Matrix.toEuclideanCLM_apply],
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv_pos.ne', hw_pos.ne']
  have hbd := h (‖w‖⁻¹ • w) (‖v‖⁻¹ • v) (hunit hw_pos) (hunit hv_pos)
  rwa [hinner, abs_of_nonneg (div_nonneg hw_pos.le hv_pos.le), div_le_iff₀ hv_pos] at hbd

private lemma l2_opNorm_vecMulVec_self_le (v : EuclideanSpace ℝ ι) : ‖sampleMat v‖ ≤ ‖v‖ ^ 2 :=
  l2_opNorm_le_of_forall_inner_le _ (sq_nonneg _) fun a b ha hb ↦ by
    rw [vecMulVec_toEuclideanLin, real_inner_smul_right, abs_mul, real_inner_comm b v]
    exact (mul_le_mul (abs_inner_le_of_norm_le_one hb) (abs_inner_le_of_norm_le_one ha)
      (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm

private lemma abs_trace_mul_sub_inv_le (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (v : EuclideanSpace ℝ ι) :
    |(A * (1 - z • S)⁻¹).trace - (A * (1 - z • (S + c • sampleMat v))⁻¹).trace| ≤
      |z| * c * ‖A‖ * ‖v‖ ^ 2 := by
  set R := (1 - z • S)⁻¹; set u := R *ᵥ v.ofLp
  have hden_ge := one_le_one_sub_mul_dotProduct_inv hS hz hc v.ofLp
  have hAu : A * Matrix.vecMulVec u u = Matrix.vecMulVec (A *ᵥ u) u := by ext i j; simp
    [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [show (A * R).trace - (A * (1 - z • (S + c • sampleMat v))⁻¹).trace =
        -(z * c / (1 - z * c * (v.ofLp ⬝ᵥ u))) * (u ⬝ᵥ (A *ᵥ u)) by
      rw [hS.inv_one_sub_smul_add_vecMulVec hz hc v.ofLp, Matrix.mul_add, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul, hAu, Matrix.trace_vecMulVec, dotProduct_comm (A *ᵥ u)];
      ring,
    abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (zero_lt_one.trans_le hden_ge)]
  set w : EuclideanSpace ℝ ι := R.toEuclideanLin v
  have hw_norm : ‖w‖ ≤ ‖v‖ := (R.l2_opNorm_mulVec v).trans
    ((mul_le_mul_of_nonneg_right (hS.l2_opNorm_inv_one_sub_smul_le_one hz)
      (norm_nonneg v)).trans_eq (one_mul _))
  exact (mul_le_mul (div_le_self (by positivity) hden_ge) ((abs_dotProduct_mulVec_le A w).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (norm_nonneg A)))
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_trace_mul_inv_le (S : Matrix ι ι ℝ) {T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) (n : ℕ) :
    ‖(n : ℝ)⁻¹ * (S * (1 - z • T)⁻¹).trace‖ ≤ (n : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖S‖) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ Matrix.norm_trace_le_card_mul_l2_opNorm _)
    |>.trans (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul S _).trans
      ((mul_le_mul_of_nonneg_left (hT.l2_opNorm_inv_one_sub_smul_le_one hz)
        (norm_nonneg S)).trans_eq (mul_one _))) (Nat.cast_nonneg _)))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma lipschitzWith_one_div_one_sub_mul_max {z : ℝ} (hz : z ≤ 0) :
    LipschitzWith 1 (fun t : ℝ ↦ t / (1 - z * max t 0)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hge (t : ℝ) : 1 ≤ 1 - z * max t 0 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hz) (le_max_right t 0)]
  have ha := zero_lt_one.trans_le (hge a); have hb := zero_lt_one.trans_le (hge b)
  rw [show a / (1 - z * max a 0) - b / (1 - z * max b 0) =
      ((a - b) - z * (a * max b 0 - b * max a 0)) / ((1 - z * max a 0) * (1 - z * max b 0)) by
      field_simp [ha.ne', hb.ne']; ring,
    abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb)]
  by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
  · rw [max_eq_left ha0, max_eq_left hb0, mul_comm a b, sub_self, mul_zero, sub_zero]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by simpa [max_eq_left ha0] using hge a) (by simpa [max_eq_left hb0] using hge b))
  · push Not at hb0; rw [max_eq_left ha0, max_eq_right hb0.le,
      abs_of_nonneg (by nlinarith [mul_nonneg (neg_nonneg.mpr hz) ha0]),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hz) ha0]
  · push Not at ha0; rw [max_eq_right ha0.le, max_eq_left hb0,
      abs_of_nonpos (by nlinarith [mul_nonneg (neg_nonneg.mpr hz) hb0]),
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    nlinarith [mul_nonneg (neg_nonneg.mpr hz) hb0]
  · push Not at ha0 hb0; rw [max_eq_right ha0.le, max_eq_right hb0.le]; simp

variable [MeasurableSpace Ω]

/-- **Serdobolskii's resolvent scaling parameter**
`s₀(z) = 1 - card ι / n + n⁻¹ * ∫ ω, tr((1 - z • iidSampleCovariance X ω)⁻¹) ∂P`. -/
def serdobolskiiScale (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ) : ℝ :=
  1 - (Fintype.card ι : ℝ) / (n : ℝ) +
    (n : ℝ)⁻¹ * ∫ ω, ((1 - z • iidSampleCovariance X ω)⁻¹).trace ∂P

/-- Definitional unfolding of `serdobolskiiScale`. -/
theorem serdobolskiiScale_def (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ) :
    serdobolskiiScale P X z = 1 - (Fintype.card ι : ℝ) / (n : ℝ) +
      (n : ℝ)⁻¹ * ∫ ω, ((1 - z • iidSampleCovariance X ω)⁻¹).trace ∂P := by rfl

/-- At `z = 0` on a probability space, Serdobolskii's scaling parameter equals `1`. -/
@[simp] theorem serdobolskiiScale_zero (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ ι) : serdobolskiiScale P X 0 = 1 := by
  simp [serdobolskiiScale, div_eq_mul_inv, mul_comm]

/-- **Serdobolskii's resolvent residual matrix** `Ω(z) = (1 - (z * s₀(z)) • Σ) * E[H] - 1`. -/
def serdobolskiiErrorMatrix (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ) : Matrix ι ι ℝ :=
  (1 - (z * serdobolskiiScale P X z) •
      ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P) *
    (∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P) - 1

/-- Definitional unfolding of `serdobolskiiErrorMatrix`. -/
theorem serdobolskiiErrorMatrix_def (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ) :
    serdobolskiiErrorMatrix P hn X z =
      (1 - (z * serdobolskiiScale P X z) •
          ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P) *
        (∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P) - 1 := by rfl

/-- At `z = 0` on a probability space, Serdobolskii's error matrix vanishes. -/
@[simp] theorem serdobolskiiErrorMatrix_zero (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (X : Fin n → Ω → EuclideanSpace ℝ ι) : serdobolskiiErrorMatrix P hn X 0 = 0 := by
  simp [serdobolskiiErrorMatrix]

/-- Exact master equation `(1 - (z * s₀(z)) • Σ) * E[H] = 1 + serdobolskiiErrorMatrix P hn X z`. -/
theorem one_sub_mul_serdobolskiiScale_smul_mul_integral_inv_eq (P : Measure Ω) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → EuclideanSpace ℝ ι) (z : ℝ) :
    (1 - (z * serdobolskiiScale P X z) •
        ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P) *
      (∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P) =
    1 + serdobolskiiErrorMatrix P hn X z := by rw [serdobolskiiErrorMatrix_def, add_sub_cancel]

variable {P : Measure Ω}

private lemma memLp_two_quadForm_resolvent {n : ℕ} (s : Finset (Fin n)) (k : Fin n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hX_meas : ∀ j, AEMeasurable (X j) P)
    (hmem_k : MemLp (X k) 4 P) {z : ℝ} (hz : z ≤ 0) :
    MemLp (fun ω ↦ (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (resSum s X z ω *ᵥ (X k ω).ofLp))) 2 P := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (resSum s X z ω *ᵥ (X k ω).ofLp))) P :=
    (((continuous_const.mul continuous_quadForm_pair).measurable.comp
      ((measurable_inv_one_sub_smul_sumCovDet (ι := ι) s (n : ℝ)⁻¹ z).prodMk
        (measurable_pi_apply k))).comp_aemeasurable
      (aemeasurable_pi_iff.2 hX_meas)).aestronglyMeasurable
  refine ((memLp_two_norm_sq hmem_k).const_mul (n : ℝ)⁻¹).mono' hm (.of_forall fun ω ↦ ?_)
  have hc0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
  exact mul_le_mul_of_nonneg_left ((abs_dotProduct_mulVec_le _ (X k ω)).trans
    ((mul_le_mul_of_nonneg_right ((posSemidef_sumCovDet s hc0 (fun j ↦ X j ω))
      |>.l2_opNorm_inv_one_sub_smul_le_one hz) (sq_nonneg _)).trans_eq (one_mul _))) hc0

private lemma indepFun_head_leaveOne {n : ℕ} {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hX_meas : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P) (k0 : Fin n) (z : ℝ) :
    IndepFun (X k0) (resSum (Finset.univ.erase k0) X z) P := by
  let S : Finset (Fin n) := Finset.univ.erase k0
  refine ((hindep.indepFun_finset₀ {k0} S (by simp [S]) hX_meas).comp
    (measurable_pi_apply ⟨k0, Finset.mem_singleton_self k0⟩)
    (measurable_inv_one_sub_smul_sumCovDet (ι := ι) (Finset.univ : Finset S) (n : ℝ)⁻¹ z)).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, resSum, sumCovDet, S]; congr 4
  exact Finset.sum_attach (Finset.univ.erase k0) fun r ↦ sampleMat (X r ω)

private lemma ae_norm_le_one_map {A : Ω → Matrix ι ι ℝ} (hA_meas : AEMeasurable A P)
    (hA_bd : ∀ ω, ‖A ω‖ ≤ 1) : ∀ᵐ B ∂P.map A, ‖B‖ ≤ 1 := by
  rw [ae_map_iff hA_meas (isClosed_le continuous_norm continuous_const).measurableSet]
  exact .of_forall hA_bd

private lemma integrable_coord_mul_entry {x : Ω → EuclideanSpace ℝ ι} {A : Ω → Matrix ι ι ℝ}
    (hx : MemLp x 2 P) (hA_int : Integrable A P) (hA_bd : ∀ ω, ‖A ω‖ ≤ 1) (i k j : ι) :
    Integrable (fun ω ↦ (x ω).ofLp i * (x ω).ofLp k * A ω k j) P := by
  have hxk := (memLp_coord hx i).integrable_mul (memLp_coord hx k)
  refine hxk.norm.mono'
    (hxk.aestronglyMeasurable.mul (integrable_matrix_entry hA_int k j).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((Matrix.norm_apply_le_l2_opNorm (A ω) k j).trans (hA_bd ω))

private lemma integrable_vecMulVec_mul_bounded {x : Ω → EuclideanSpace ℝ ι} {A : Ω → Matrix ι ι ℝ}
    (hx : MemLp x 2 P) (hA_int : Integrable A P) (hA_bd : ∀ ω, ‖A ω‖ ≤ 1) :
    Integrable (fun ω ↦ sampleMat (x ω) * A ω) P := integrable_matrix_of_entries fun i j ↦ by
  simp only [Matrix.mul_apply, sampleMat, Matrix.vecMulVec_apply]
  exact integrable_finsetSum _ fun k _ ↦ integrable_coord_mul_entry hx hA_int hA_bd i k j

private lemma integral_vecMulVec_mul_indep {x : Ω → EuclideanSpace ℝ ι} {A : Ω → Matrix ι ι ℝ}
    (hx : MemLp x 2 P) (hA_int : Integrable A P) (hA_bd : ∀ ω, ‖A ω‖ ≤ 1) (hind : IndepFun x A P) :
    ∫ ω, sampleMat (x ω) * A ω ∂P = (∫ ω, sampleMat (x ω) ∂P) * (∫ ω, A ω ∂P) := by
  have hx_int := integrable_vecMulVec_of_memLp_two hx; ext i j
  rw [integral_matrix_apply (integrable_vecMulVec_mul_bounded hx hA_int hA_bd) i j,
    Matrix.mul_apply]; simp_rw [Matrix.mul_apply, sampleMat, Matrix.vecMulVec_apply]
  rw [integral_finsetSum _ fun k _ ↦ integrable_coord_mul_entry hx hA_int hA_bd i k j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpair : IndepFun (fun ω ↦ (x ω).ofLp i * (x ω).ofLp k) (fun ω ↦ A ω k j) P :=
    hind.comp (φ := fun v : EuclideanSpace ℝ ι ↦ v.ofLp i * v.ofLp k)
      ((PiLp.continuous_apply 2 _ i).measurable.mul (PiLp.continuous_apply 2 _ k).measurable)
      (evalMatCLM k j).continuous.measurable
  rw [IndepFun.integral_fun_mul_eq_mul_integral hpair
      (((memLp_coord hx i).integrable_mul (memLp_coord hx k)).aestronglyMeasurable)
      (integrable_matrix_entry hA_int k j).aestronglyMeasurable,
    integral_matrix_apply hx_int i k, integral_matrix_apply hA_int k j]
  simp only [sampleMat, Matrix.vecMulVec_apply]

private lemma integral_swap_k0 {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hX_meas : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    {f : Matrix ι ι ℝ × EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (z : ℝ) (k : Fin n) :
    ∫ ω, f ((1 - z • iidSampleCovariance X ω)⁻¹, X k ω) ∂P =
      ∫ ω, f ((1 - z • iidSampleCovariance X ω)⁻¹, X ⟨0, hn⟩ ω) ∂P := by
  let k0 : Fin n := ⟨0, hn⟩; let σ : Equiv.Perm (Fin n) := Equiv.swap k0 k
  have hperm : IdentDistrib (fun ω (j : Fin n) ↦ X (σ j) ω) (fun ω (j : Fin n) ↦ X j ω) P P :=
    ⟨aemeasurable_pi_iff.2 fun j ↦ hX_meas (σ j), aemeasurable_pi_iff.2 hX_meas, by
      rw [(hindep.precomp σ.injective).map_fun_eq_pi_map fun j ↦ hX_meas (σ j),
        hindep.map_fun_eq_pi_map hX_meas]
      congr 1; funext j; exact (hident (σ j)).map_eq.trans (hident j).map_eq.symm⟩
  let g : (Fin n → EuclideanSpace ℝ ι) → ℝ :=
    fun v ↦ f ((1 - z • sumCovDet Finset.univ (n : ℝ)⁻¹ v)⁻¹, v k0)
  have hg : Measurable g := hf.comp ((measurable_inv_one_sub_smul_sumCovDet
    (ι := ι) Finset.univ (n : ℝ)⁻¹ z).prodMk (measurable_pi_apply k0))
  have heq := (hperm.comp hg).integral_eq
  rwa [show (g ∘ fun ω (j : Fin n) ↦ X (σ j) ω) =
      fun ω ↦ f ((1 - z • iidSampleCovariance X ω)⁻¹, X k ω) by
    ext ω; simp only [Function.comp_apply, g, σ, Equiv.swap_apply_left, iidSampleCovariance,
      sumCovDet, sampleMat]; rw [Equiv.sum_comp (Equiv.swap k0 k) fun j ↦ sampleMat (X j ω)]] at heq

variable [IsProbabilityMeasure P]

private lemma integrable_resolvent_sum {n : ℕ} (s : Finset (Fin n))
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hX_meas : ∀ k, AEMeasurable (X k) P) {z : ℝ}
    (hz : z ≤ 0) : Integrable (resSum s X z) P := Integrable.of_bound
  (((measurable_inv_one_sub_smul_sumCovDet (ι := ι) s (n : ℝ)⁻¹ z).comp_aemeasurable
    (aemeasurable_pi_iff.2 hX_meas)).aestronglyMeasurable) 1 (.of_forall fun ω ↦
    (posSemidef_sumCovDet s (inv_nonneg.mpr (Nat.cast_nonneg n))
      (fun j ↦ X j ω)).l2_opNorm_inv_one_sub_smul_le_one hz)

private lemma leaveOne_setup {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) {z : ℝ}
    (hz : z ≤ 0) :
    (∀ k, AEMeasurable (X k) P) ∧ Integrable (fun ω ↦ (1 - z • iidSampleCovariance X ω)⁻¹) P ∧
    Integrable (resSum (Finset.univ.erase ⟨0, hn⟩) X z) P ∧
    (∀ ω, ‖resSum (Finset.univ.erase ⟨0, hn⟩) X z ω‖ ≤ 1) ∧
    IndepFun (X ⟨0, hn⟩) (resSum (Finset.univ.erase ⟨0, hn⟩) X z) P := by
  have hX (k : Fin n) := (hident k).aemeasurable_fst
  exact ⟨hX, integrable_resolvent_sum Finset.univ hX hz, integrable_resolvent_sum _ hX hz,
    fun ω ↦ (posSemidef_leaveOne_and_split X ⟨0, hn⟩ ω).1.l2_opNorm_inv_one_sub_smul_le_one hz,
    indepFun_head_leaveOne hX hindep ⟨0, hn⟩ z⟩

private lemma integral_indep_le_const {x : Ω → EuclideanSpace ℝ ι} {A : Ω → Matrix ι ι ℝ}
    (hx_meas : AEMeasurable x P) (hA_meas : AEMeasurable A P) (hA_bd : ∀ ω, ‖A ω‖ ≤ 1)
    (hind : IndepFun x A P) {F : Matrix ι ι ℝ × EuclideanSpace ℝ ι → ℝ} (hF_cont : Continuous F)
    (hF_int : Integrable (fun ω ↦ F (A ω, x ω)) P) {C : ℝ}
    (hC : ∀ B : Matrix ι ι ℝ, ‖B‖ ≤ 1 → ∫ ω, F (B, x ω) ∂P ≤ C) :
    ∫ ω, F (A ω, x ω) ∂P ≤ C := by
  let μA := P.map A; let μX := P.map x
  have : IsProbabilityMeasure μA := (Measure.isProbabilityMeasure_map_iff hA_meas).mpr inferInstance
  have : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff hx_meas).mpr inferInstance
  have hprod : P.map (fun ω ↦ (A ω, x ω)) = μA.prod μX :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas hx_meas).mp hind.symm
  have hF_prod : Integrable F (μA.prod μX) := hprod ▸
    (integrable_map_measure hF_cont.aestronglyMeasurable (hA_meas.prodMk hx_meas)).mpr hF_int
  rw [show ∫ ω, F (A ω, x ω) ∂P = ∫ B, ∫ y, F (B, y) ∂μX ∂μA by
    rw [← integral_prod _ hF_prod, ← hprod,
      integral_map (hA_meas.prodMk hx_meas) hF_cont.aestronglyMeasurable]]
  have hae : ∀ᵐ B ∂μA, ∫ y, F (B, y) ∂μX ≤ C := by
    filter_upwards [ae_norm_le_one_map hA_meas hA_bd] with B hB
    have hFc : AEStronglyMeasurable (fun y : EuclideanSpace ℝ ι ↦ F (B, y)) (P.map x) :=
      (hF_cont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    change ∫ y, F (B, y) ∂(P.map x) ≤ C; rw [integral_map hx_meas hFc]; exact hC B hB
  exact (integral_mono_ae hF_prod.integral_prod_left (integrable_const _) hae).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma inner_H0_sq_le_opNorm {x : Ω → EuclideanSpace ℝ ι} (hx : MemLp x 4 P)
    {A : Ω → Matrix ι ι ℝ} (hA_meas : AEMeasurable A P) (hA_bd : ∀ ω, ‖A ω‖ ≤ 1)
    (hind : IndepFun x A P) {a : EuclideanSpace ℝ ι} (ha : ‖a‖ ≤ 1) :
    MemLp (fun ω ↦ ⟪(A ω).toEuclideanLin a, x ω⟫_ℝ) 2 P ∧
    ∫ ω, ⟪(A ω).toEuclideanLin a, x ω⟫_ℝ ^ 2 ∂P ≤ ‖∫ ω, sampleMat (x ω) ∂P‖ := by
  let S : Matrix ι ι ℝ := ∫ ω, sampleMat (x ω) ∂P; have hG_cont := continuous_inner_toEuclideanLin a
  have hmem_a : MemLp (fun ω ↦ ⟪(A ω).toEuclideanLin a, x ω⟫_ℝ) 2 P :=
    (hx.mono_exponent (by norm_num)).norm.mono'
      ((hG_cont.measurable.comp_aemeasurable (hA_meas.prodMk hx.aemeasurable)).aestronglyMeasurable)
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        (abs_inner_le_of_norm_le_one (norm_toEuclideanLin_le_one (hA_bd ω) ha)))
  refine ⟨hmem_a, integral_indep_le_const hx.aemeasurable hA_meas hA_bd hind (hG_cont.pow 2)
    (integrable_sq_of_memLp_two hmem_a) fun B hB ↦ ?_⟩
  let v := B.toEuclideanLin a; have hv : ‖v‖ ≤ 1 := norm_toEuclideanLin_le_one hB ha
  change ∫ ω, ⟪v, x ω⟫_ℝ ^ 2 ∂P ≤ ‖S‖
  rw [← inner_integral_vecMulVec_eq (hx.mono_exponent (by norm_num)) v]
  exact ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans <|
    (norm_inner_le_norm v (S.toEuclideanLin v)).trans <|
      (mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec v) (norm_nonneg v)).trans <|
        (mul_le_mul hv (mul_le_mul_of_nonneg_left hv (norm_nonneg S)) (by positivity)
          zero_le_one).trans_eq (by ring)

/-- Two-part identity for `serdobolskiiScale`: `1 + z * E[ψ]` and `E[(1 - z * ψ')⁻¹]` (`0 < n`,
`z ≤ 0`). -/
theorem serdobolskiiScale_eq_integral_inv {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {z : ℝ} (hz : z ≤ 0) :
    let k0 : Fin n := ⟨0, hn⟩
    serdobolskiiScale P X z =
      1 + z * ∫ ω, (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ
        ((1 - z • iidSampleCovariance X ω)⁻¹ *ᵥ (X k0 ω).ofLp)) ∂P ∧
    serdobolskiiScale P X z =
      ∫ ω, (1 - z * (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ
        ((1 - z • ((n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase k0,
          Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp))⁻¹ *ᵥ (X k0 ω).ofLp)))⁻¹ ∂P := by
  intro k0; let H (ω : Ω) := (1 - z • iidSampleCovariance X ω)⁻¹
  obtain ⟨hX_meas, hH_int, _, _, _⟩ := leaveOne_setup hn hindep hident hz
  have hψ_mem (k : Fin n) :
      MemLp (fun ω ↦ (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (H ω *ᵥ (X k ω).ofLp))) 2 P :=
    memLp_two_quadForm_resolvent Finset.univ k hX_meas ((hident k).memLp_iff.mpr hmem) hz
  have hsum_tr (ω : Ω) : z * ∑ k : Fin n, (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (H ω *ᵥ (X k ω).ofLp)) =
      (H ω).trace - (Fintype.card ι : ℝ) := by
    have htr := congrArg Matrix.trace
      (resolvent_mul_sub_one (posSemidef_iidSampleCovariance X ω) hz)
    rw [trace_smul, smul_eq_mul, trace_sub, trace_one] at htr; rw [← htr]; congr 1
    rw [show iidSampleCovariance X ω * (1 - z • iidSampleCovariance X ω)⁻¹ =
        (n : ℝ)⁻¹ • ∑ k : Fin n, sampleMat (X k ω) * H ω by
        simp [iidSampleCovariance, sampleMat, H, Matrix.sum_mul],
      trace_smul, trace_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    have hsym : (H ω)ᵀ = H ω :=
      ((posSemidef_iidSampleCovariance X ω).posDef_one_sub_smul hz).inv.isHermitian.eq
    rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      hsym, dotProduct_comm]
  have hident_ψ (k : Fin n) : ∫ ω, (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (H ω *ᵥ (X k ω).ofLp)) ∂P =
      ∫ ω, (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp)) ∂P :=
    integral_swap_k0 hn hX_meas hindep hident
      (continuous_const.mul continuous_quadForm_pair).measurable z k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : serdobolskiiScale P X z =
      1 + z * ∫ ω, (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp)) ∂P := by
    have hint_eq : z * ∑ k : Fin n, ∫ ω, (n : ℝ)⁻¹ * ((X k ω).ofLp ⬝ᵥ (H ω *ᵥ (X k ω).ofLp)) ∂P =
        (∫ ω, (H ω).trace ∂P) - (Fintype.card ι : ℝ) := by
      rw [← integral_finsetSum _ fun k _ ↦ (hψ_mem k).integrable one_le_two, ← integral_const_mul,
        integral_congr_ae (.of_forall hsum_tr),
        integral_sub (by simp only [Matrix.trace, Matrix.diag_apply]; exact
          integrable_finsetSum _ fun i _ ↦ integrable_matrix_entry hH_int i i) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    simp_rw [hident_ψ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hint_eq
    rw [serdobolskiiScale_def]
    have hmul_div : (n : ℝ)⁻¹ * ((∫ ω, (H ω).trace ∂P) - (Fintype.card ι : ℝ)) =
        z * ∫ ω, (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp)) ∂P := by
      rw [← hint_eq]; field_simp [hn_pos.ne']
    linarith [show (n : ℝ)⁻¹ * ((∫ ω, (H ω).trace ∂P) - (Fintype.card ι : ℝ)) =
        (n : ℝ)⁻¹ * (∫ ω, (H ω).trace ∂P) - (Fintype.card ι : ℝ) / (n : ℝ) by ring]
  have hlin_int : ∫ ω, (1 + z * ((n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp)))) ∂P =
      1 + z * ∫ ω, (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp)) ∂P := by
    rw [integral_add (integrable_const (1 : ℝ)) (((hψ_mem k0).integrable one_le_two).const_mul z),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  refine ⟨h1, h1.trans (hlin_int.symm.trans <| integral_congr_ae (.of_forall fun ω ↦ ?_))⟩
  change _ = (1 - z * (n : ℝ)⁻¹ *
    ((X k0 ω).ofLp ⬝ᵥ (resSum (Finset.univ.erase k0) X z ω *ᵥ (X k0 ω).ofLp)))⁻¹
  obtain ⟨hS0, hcov⟩ := posSemidef_leaveOne_and_split X k0 ω
  simpa only [H, resSum, hcov, mul_assoc] using
    hS0.one_add_mul_dotProduct_inv_one_sub_smul_add_eq hz
      (inv_nonneg.mpr (Nat.cast_nonneg n)) (X k0 ω).ofLp

/-- For an i.i.d. `L⁴` sample (`0 < n`, `z ≤ 0`), `serdobolskiiScale P X z ∈ Set.Ioc 0 1`. -/
theorem serdobolskiiScale_mem_Ioc {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) :
    serdobolskiiScale P X z ∈ Set.Ioc (0 : ℝ) 1 := by
  let k0 : Fin n := ⟨0, hn⟩; set f : Ω → ℝ := fun ω ↦ (1 - z * (n : ℝ)⁻¹ *
    ((X k0 ω).ofLp ⬝ᵥ (resSum (Finset.univ.erase k0) X z ω *ᵥ (X k0 ω).ofLp)))⁻¹
  have hf_mem (ω : Ω) : f ω ∈ Set.Ioc (0 : ℝ) 1 := by
    have hS0 := (posSemidef_leaveOne_and_split X k0 ω).1
    have hc0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hsm := hS0.one_add_mul_dotProduct_inv_one_sub_smul_add_mem_Ioc hz hc0 (X k0 ω).ofLp
    rwa [hS0.one_add_mul_dotProduct_inv_one_sub_smul_add_eq hz hc0 (X k0 ω).ofLp] at hsm
  have hm : Measurable fun v : Fin n → EuclideanSpace ℝ ι ↦ (1 - z * (n : ℝ)⁻¹ * ((v k0).ofLp ⬝ᵥ
      ((1 - z • sumCovDet (Finset.univ.erase k0) (n : ℝ)⁻¹ v)⁻¹ *ᵥ (v k0).ofLp)))⁻¹ :=
    ((measurable_const.sub (measurable_const.mul continuous_quadForm_pair.measurable)).inv).comp
      ((measurable_inv_one_sub_smul_sumCovDet (ι := ι) (Finset.univ.erase k0) (n : ℝ)⁻¹ z).prodMk
        (measurable_pi_apply k0))
  have hf_int : Integrable f P := Integrable.of_bound
    ((hm.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ (hident k).aemeasurable_fst))
      |>.aestronglyMeasurable) 1
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hf_mem ω).1.le]; exact (hf_mem ω).2)
  rw [(serdobolskiiScale_eq_integral_inv hn hindep hident hmem hz).2]
  change (∫ ω, f ω ∂P) ∈ Set.Ioc (0 : ℝ) 1
  refine ⟨?_, (integral_mono hf_int (integrable_const 1) fun ω ↦ (hf_mem ω).2).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])⟩; by_contra hle; push Not at hle
  have hae : f =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hf_mem ω).1.le) hf_int).mp
    (le_antisymm hle (integral_nonneg fun ω ↦ (hf_mem ω).1.le))
  exact absurd (ae_iff.mp (hae.mono fun ω hω ↦ (hf_mem ω).1.ne' hω)) (by simp)

/-- The deterministic equivalent matrix `1 - (z * serdobolskiiScale P X z) • Σ` is PD. -/
theorem posDef_one_sub_mul_serdobolskiiScale_smul {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {z : ℝ} (hz : z ≤ 0) : (1 - (z * serdobolskiiScale P X z) •
      ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P).PosDef :=
  (posSemidef_integral_vecMulVec (hmem.mono_exponent (by norm_num))).posDef_one_sub_smul
    (mul_nonpos_of_nonpos_of_nonneg hz (serdobolskiiScale_mem_Ioc hn hindep hident hmem hz).1.le)

/-- The deterministic equivalent resolvent `(1 - (z * s₀(z)) • Σ)⁻¹` has operator norm `≤ 1`. -/
theorem l2_opNorm_inv_one_sub_mul_serdobolskiiScale_smul_le_one {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {z : ℝ} (hz : z ≤ 0) : ‖(1 - (z * serdobolskiiScale P X z) •
      ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P)⁻¹‖ ≤ 1 :=
  (posSemidef_integral_vecMulVec (hmem.mono_exponent (by norm_num)))
    |>.l2_opNorm_inv_one_sub_smul_le_one
      (mul_nonpos_of_nonpos_of_nonneg hz (serdobolskiiScale_mem_Ioc hn hindep hident hmem hz).1.le)

/-! #### Variance, bias, and fluctuation bounds for `serdobolskiiErrorMatrix` -/

section PrivateSampleBounds

private lemma variance_trace_leaveOne_le {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) (S : Matrix ι ι ℝ) :
    Var[fun ω ↦ (n : ℝ)⁻¹ * (S * resSum (Finset.univ.erase ⟨0, hn⟩) X z ω).trace; P] ≤ ‖S‖ ^ 2 *
      (dirFourthMoment P (X ⟨0, hn⟩) * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3) := by
  let k0 : Fin n := ⟨0, hn⟩; have hX_meas (k : Fin n) := (hident k).aemeasurable_fst
  let s : Finset (Fin n) := Finset.univ.erase k0
  let g_tr : Matrix ι ι ℝ → ℝ := fun B ↦ (n : ℝ)⁻¹ * (S * B).trace
  have hg_tr_meas := (continuous_trace_mul_const S (n : ℝ)⁻¹).measurable
  let g' : (Fin n → EuclideanSpace ℝ ι) → ℝ := fun u ↦ g_tr (1 - z • sumCovDet s (n : ℝ)⁻¹ u)⁻¹
  let h' : ∀ j : Fin n, ({r : Fin n // r ≠ j} → EuclideanSpace ℝ ι) → ℝ := fun j u ↦ g_tr
    (1 - z • sumCovDet (Finset.univ.filter fun r : {r : Fin n // r ≠ j} ↦ r.1 ∈ s) (n : ℝ)⁻¹ u)⁻¹
  have hg'_meas := hg_tr_meas.comp (measurable_inv_one_sub_smul_sumCovDet (ι := ι) s (n : ℝ)⁻¹ z)
  have hh'_meas (j : Fin n) := hg_tr_meas.comp (measurable_inv_one_sub_smul_sumCovDet (ι := ι)
    (Finset.univ.filter fun r : {r : Fin n // r ≠ j} ↦ r.1 ∈ s) (n : ℝ)⁻¹ z)
  have hh'_eq (j : Fin n) (ω : Ω) : h' j (fun r ↦ X r.1 ω) = g_tr (resSum (s.erase j) X z ω) := by
    have hsum : ∑ r ∈ (Finset.univ.filter fun r : {r : Fin n // r ≠ j} ↦ r.1 ∈ s),
        sampleMat (X r.1 ω) = ∑ r ∈ s.erase j, sampleMat (X r ω) :=
      Finset.sum_bij (fun r _ ↦ r.1)
        (fun r hr ↦ Finset.mem_erase.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hr).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simp only [h', resSum, sumCovDet, hsum]
  have hg'_mem : MemLp (fun ω ↦ g' (fun j ↦ X j ω)) 2 P := MemLp.of_bound
    ((hg'_meas.comp_aemeasurable (aemeasurable_pi_iff.2 hX_meas)).aestronglyMeasurable)
    ((n : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖S‖))
    (.of_forall fun ω ↦ norm_trace_mul_inv_le S (posSemidef_leaveOne_and_split X k0 ω).1 hz n)
  have hh'_mem (j : Fin n) : MemLp (fun ω ↦ h' j (fun r ↦ X r.1 ω)) 2 P := MemLp.of_bound
    (((hh'_meas j).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun r ↦ hX_meas r.1)).aestronglyMeasurable)
    ((n : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖S‖)) (.of_forall fun ω ↦ hh'_eq j ω ▸
      norm_trace_mul_inv_le S (posSemidef_sumCovDet _ (inv_nonneg.mpr (Nat.cast_nonneg n)) _) hz n)
  have hMnn := dirFourthMoment_nonneg P (X k0); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm_le (j : Fin n) : ∫ ω, (g' (fun r ↦ X r ω) - h' j (fun r ↦ X r.1 ω)) ^ 2 ∂P ≤
      (|z| * ‖S‖ / (n : ℝ) ^ 2) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * dirFourthMoment P (X k0)) := by
    by_cases hj : j = k0
    · have h0 (ω : Ω) : g' (fun r ↦ X r ω) - h' j (fun r ↦ X r.1 ω) = 0 := by
        rw [hh'_eq j ω, hj, Finset.erase_eq_of_notMem (Finset.notMem_erase k0 _)]; exact sub_self _
      simp_rw [h0, sq, mul_zero, integral_zero]; positivity
    · have hpt (ω : Ω) : (g' (fun r ↦ X r ω) - h' j (fun r ↦ X r.1 ω)) ^ 2 ≤
          (|z| * ‖S‖ / (n : ℝ) ^ 2) ^ 2 * ‖X j ω‖ ^ 4 := by
        rw [hh'_eq j ω]; dsimp only [g', g_tr, resSum]
        have hc0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
        rw [← mul_sub, ← sq_abs, abs_mul, abs_of_nonneg hc0, abs_sub_comm,
          sumCovDet_split (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
        exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (abs_trace_mul_sub_inv_le S (posSemidef_sumCovDet _ hc0 _) hz hc0 (X j ω)) hc0)
          2).trans_eq (by simp only [div_eq_mul_inv]; ring)
      refine (integral_mono (integrable_sq_of_memLp_two (hg'_mem.sub (hh'_mem j)))
        ((integrable_norm_pow_four ((hident j).memLp_iff.mpr hmem)).const_mul _) hpt).trans ?_
      rw [integral_const_mul, show (∫ ω, ‖X j ω‖ ^ 4 ∂P) = ∫ ω, ‖X k0 ω‖ ^ 4 ∂P from
        ((hident j).comp (continuous_norm.pow 4).measurable).integral_eq]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_pow_four_le_card_sq_mul_dirFourthMoment hmem) (sq_nonneg _)
  refine (variance_le_sum_sub_leaveOneOut hX_meas hindep hg'_meas hg'_mem hh'_meas hh'_mem).trans ?_
  have hsum_le : ∑ j : Fin n, ∫ ω, (g' (fun r ↦ X r ω) - h' j (fun r ↦ X r.1 ω)) ^ 2 ∂P ≤
      (n : ℝ) * ((|z| * ‖S‖ / (n : ℝ) ^ 2) ^ 2 *
        ((Fintype.card ι : ℝ) ^ 2 * dirFourthMoment P (X k0))) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦ hterm_le j
  exact hsum_le.trans_eq
    (by rw [div_pow, mul_pow, sq_abs]; dsimp only [k0]; field_simp [hn_pos.ne'])

private lemma variance_psi_prime_le {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) : let k0 : Fin n := ⟨0, hn⟩
    let ψ' (ω : Ω) := (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (resSum (Finset.univ.erase k0) X z ω *ᵥ
      (X k0 ω).ofLp))
    MemLp ψ' 2 P ∧
    Var[ψ'; P] ≤ dirFourthMoment P (X k0) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
      (Fintype.card ι : ℝ) ^ 2 * quadFormVarParam P (X k0) / (n : ℝ) ^ 2 := by
  intro k0 ψ'; let H0 := resSum (Finset.univ.erase k0) X z; let S := ∫ ω, sampleMat (X k0 ω) ∂P
  obtain ⟨hX_meas, _, hH0_int, hH0_bd, hind⟩ := leaveOne_setup hn hindep hident hz
  have hH0_meas := hH0_int.aestronglyMeasurable.aemeasurable
  have hS_int := integrable_vecMulVec_of_memLp_two (hmem.mono_exponent (by norm_num))
  have hψ'_mem := memLp_two_quadForm_resolvent (Finset.univ.erase k0) k0 hX_meas hmem hz
  refine ⟨hψ'_mem, ?_⟩; let μH := P.map H0; let μX := P.map (X k0)
  have : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hH0_meas).2 inferInstance
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas k0)).2 inferInstance
  have hprod : P.map (fun ω ↦ (H0 ω, X k0 ω)) = μH.prod μX :=
    (indepFun_iff_map_prod_eq_prod_map_map hH0_meas (hX_meas k0)).mp hind.symm
  let F : Matrix ι ι ℝ × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ (n : ℝ)⁻¹ * (p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp))
  have hF_cont : Continuous F := continuous_const.mul continuous_quadForm_pair
  have hF_mem : MemLp F 2 (μH.prod μX) := hprod ▸
    (memLp_map_measure_iff hF_cont.aestronglyMeasurable (hH0_meas.prodMk (hX_meas k0))).mpr hψ'_mem
  have hX_mem_map : MemLp id 4 μX :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_meas k0)).mpr hmem
  have hF_mean (B : Matrix ι ι ℝ) : ∫ x, F (B, x) ∂μX = (n : ℝ)⁻¹ * (S * B).trace := by
    have hFc : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ F (B, x)) (P.map (X k0)) :=
      (hF_cont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    rw [show μX = P.map (X k0) from rfl, integral_map (hX_meas k0) hFc]
    have htr_pt (ω : Ω) :
        (X k0 ω).ofLp ⬝ᵥ (B *ᵥ (X k0 ω).ofLp) = (sampleMat (X k0 ω) * B).trace := by
      rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec, dotProduct_comm]
    have hSB : Integrable (fun ω ↦ sampleMat (X k0 ω) * B) P :=
      integrable_matrix_of_entries fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun r _ ↦ (integrable_matrix_entry hS_int i r).mul_const _
    simp only [F, integral_const_mul, htr_pt, ← integral_matrix_trace hSB]; congr 2; ext i j
    rw [integral_matrix_apply hSB i j, Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    rw [integral_finsetSum _ fun r _ ↦ (integrable_matrix_entry hS_int i r).mul_const (B r j)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [integral_mul_const, ← integral_matrix_apply hS_int i r]
  let c1 := ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * quadFormVarParam P (X k0) / (n : ℝ) ^ 2)
  have hterm1 : (∫⁻ B, evariance (fun x ↦ F (B, x)) μX ∂μH) ≤ c1 := by
    refine (lintegral_mono_ae (g := fun _ ↦ c1) ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [ae_norm_le_one_map hH0_meas hH0_bd] with B hB
    let fB : EuclideanSpace ℝ ι → ℝ := fun x ↦ F (B, x)
    have hfB_cont : Continuous fB := hF_cont.comp (continuous_const.prodMk continuous_id)
    have hFB : MemLp fB 2 μX := (memLp_two_dotProduct_mulVec hX_mem_map B).const_mul (n : ℝ)⁻¹
    rw [← ofReal_variance hFB]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show Var[fB; μX] = Var[fun ω ↦ F (B, X k0 ω); P] from
      variance_map hfB_cont.aemeasurable (hX_meas k0)]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hdpos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
      rw [show (fun ω ↦ F (B, X k0 ω)) = 0 by ext ω; simp [F, dotProduct], variance_zero, hd0]; simp
    · have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hdpos
      rw [show (fun ω ↦ F (B, X k0 ω)) = fun ω ↦ ((Fintype.card ι : ℝ) / (n : ℝ)) *
          ((X k0 ω).ofLp ⬝ᵥ (B *ᵥ (X k0 ω).ofLp) / (Fintype.card ι : ℝ)) by
          ext ω; dsimp only [F]; field_simp [hd.ne'], variance_const_mul]
      exact (mul_le_mul_of_nonneg_left
        (variance_dotProduct_mulVec_div_card_le_quadFormVarParam hmem hB)
        (sq_nonneg _)).trans_eq (by ring)
  have hMnn := dirFourthMoment_nonneg P (X k0); have hνnn := quadFormVarParam_nonneg P (X k0)
  have hterm2 : evariance (fun B ↦ ∫ x, F (B, x) ∂μX) μH ≤ ENNReal.ofReal
      (dirFourthMoment P (X k0) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3) := by
    let g_tr : Matrix ι ι ℝ → ℝ := fun B ↦ (n : ℝ)⁻¹ * (S * B).trace
    have hg_tr_cont : Continuous g_tr := continuous_trace_mul_const S (n : ℝ)⁻¹
    rw [show (fun B ↦ ∫ x, F (B, x) ∂μX) = g_tr from funext hF_mean,
      ← ofReal_variance ((memLp_map_measure_iff hg_tr_cont.aestronglyMeasurable hH0_meas).mpr <|
        MemLp.of_bound ((hg_tr_cont.measurable.comp_aemeasurable hH0_meas).aestronglyMeasurable)
          ((n : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖S‖)) (.of_forall fun ω ↦
            norm_trace_mul_inv_le S (posSemidef_leaveOne_and_split X k0 ω).1 hz n))]
    refine ENNReal.ofReal_le_ofReal ?_; rw [variance_map hg_tr_cont.aemeasurable hH0_meas]
    exact (variance_trace_leaveOne_le hn hindep hident hmem hz S).trans <|
      (mul_le_mul_of_nonneg_right (l2_opNorm_sq_integral_vecMulVec_le_dirFourthMoment hmem)
        (by positivity)).trans_eq (by ring)
  have hcomb : evariance F (μH.prod μX) ≤ ENNReal.ofReal
      (dirFourthMoment P (X k0) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
        (Fintype.card ι : ℝ) ^ 2 * quadFormVarParam P (X k0) / (n : ℝ) ^ 2) := by
    rw [TauCeti.Probability.evariance_prod_eq hF_mem,
      ENNReal.ofReal_add (by positivity) (by positivity), add_comm (ENNReal.ofReal _)]
    exact add_le_add hterm1 hterm2
  rw [show Var[ψ'; P] = Var[F; μH.prod μX] by
      rw [show ψ' = F ∘ fun ω ↦ (H0 ω, X k0 ω) from rfl,
        ← variance_map hF_cont.aemeasurable (hH0_meas.prodMk (hX_meas k0)), hprod],
    ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_variance hF_mem]
  exact hcomb

private lemma serdobolskii_bias_bound {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) :
    ‖∫ ω, (resSum (Finset.univ.erase ⟨0, hn⟩) X z ω - (1 - z • iidSampleCovariance X ω)⁻¹) ∂P‖ ≤
      |z| * ‖∫ ω, sampleMat (X ⟨0, hn⟩ ω) ∂P‖ / (n : ℝ) := by
  let k0 : Fin n := ⟨0, hn⟩; let S := ∫ ω, sampleMat (X k0 ω) ∂P
  let H (ω : Ω) := (1 - z • iidSampleCovariance X ω)⁻¹; let H0 := resSum (Finset.univ.erase k0) X z
  obtain ⟨_, hH_int, hH0_int, hH0_bd, hind⟩ := leaveOne_setup hn hindep hident hz
  refine l2_opNorm_le_of_forall_inner_le _ (by positivity) fun u v hu hv ↦ ?_
  rw [show ⟪u, (∫ ω, (H0 ω - H ω) ∂P).toEuclideanLin v⟫_ℝ =
      ∫ ω, ⟪u, (H0 ω - H ω).toEuclideanLin v⟫_ℝ ∂P from
    ((bilinMatCLM u v).integral_comp_comm (hH0_int.sub hH_int)).symm]
  have hterm_pt (ω : Ω) : |⟪u, (H0 ω - H ω).toEuclideanLin v⟫_ℝ| ≤ (|z| / (n : ℝ)) *
      (|⟪(H0 ω).toEuclideanLin u, X k0 ω⟫_ℝ| * |⟪(H0 ω).toEuclideanLin v, X k0 ω⟫_ℝ|) := by
    obtain ⟨hS0, hcov⟩ := posSemidef_leaveOne_and_split X k0 ω
    have hc0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hdiff : H0 ω - H ω =
        (-(z * (n : ℝ)⁻¹ / (1 - z * (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H0 ω *ᵥ (X k0 ω).ofLp))))) •
          Matrix.vecMulVec (H0 ω *ᵥ (X k0 ω).ofLp) (H0 ω *ᵥ (X k0 ω).ofLp) := by
      rw [show H ω = _ by simpa only [H, H0, resSum, hcov] using
        hS0.inv_one_sub_smul_add_vecMulVec hz hc0 (X k0 ω).ofLp, sub_add_cancel_left, neg_smul]
    have hden_ge := one_le_one_sub_mul_dotProduct_inv hS0 hz hc0 (X k0 ω).ofLp
    have hsymH0 : (H0 ω)ᵀ = H0 ω := (hS0.posDef_one_sub_smul hz).inv.isHermitian.eq
    set w : EuclideanSpace ℝ ι := (H0 ω).toEuclideanLin (X k0 ω)
    have hmv (a : EuclideanSpace ℝ ι) : ⟪a, w⟫_ℝ = ⟪(H0 ω).toEuclideanLin a, X k0 ω⟫_ℝ := by
      change ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 ω) (X k0 ω)⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 ω) a, X k0 ω⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
        Matrix.conjTranspose_eq_transpose_of_trivial, hsymH0]
    rw [hdiff, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      show (Matrix.vecMulVec (H0 ω *ᵥ (X k0 ω).ofLp) (H0 ω *ᵥ (X k0 ω).ofLp)).toEuclideanLin v =
        ⟪w, v⟫_ℝ • w from vecMulVec_toEuclideanLin w v,
      real_inner_smul_right, real_inner_comm v w, hmv u, hmv v, abs_mul, abs_neg, abs_div,
      abs_mul, abs_of_nonneg hc0, abs_of_pos (zero_lt_one.trans_le hden_ge), abs_mul,
      ← div_eq_mul_inv, mul_comm (|⟪_, _⟫_ℝ|)]
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hden_ge) (by positivity)
  have hH0_meas := hH0_int.aestronglyMeasurable.aemeasurable
  obtain ⟨hu_mem, hu_le⟩ := inner_H0_sq_le_opNorm hmem hH0_meas hH0_bd hind hu
  obtain ⟨hv_mem, hv_le⟩ := inner_H0_sq_le_opNorm hmem hH0_meas hH0_bd hind hv
  have h1 := integral_mul_le_sqrt_mul_sqrt hu_mem.norm hv_mem.norm
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _); simp only [Real.norm_eq_abs, sq_abs] at h1
  have hcs := h1.trans <| (mul_le_mul (Real.sqrt_le_sqrt hu_le) (Real.sqrt_le_sqrt hv_le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (norm_nonneg S))
  exact (abs_integral_le_integral_abs.trans <|
    (integral_mono ((bilinMatCLM u v).integrable_comp (hH0_int.sub hH_int)).norm
      ((hu_mem.norm.integrable_mul hv_mem.norm).const_mul _) hterm_pt).trans <|
    (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hcs (by positivity))).trans_eq
    (by ring)

private lemma serdobolskii_fluct_bound {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) : let k0 : Fin n := ⟨0, hn⟩
    let ψ (ω : Ω) := (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ
      ((1 - z • iidSampleCovariance X ω)⁻¹ *ᵥ (X k0 ω).ofLp))
    let H0 := resSum (Finset.univ.erase k0) X z
    Integrable (fun ω ↦ (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)) P ∧
    ‖∫ ω, (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω) ∂P‖ ≤
      Real.sqrt (dirFourthMoment P (X k0)) *
        Real.sqrt (dirFourthMoment P (X k0) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
          (Fintype.card ι : ℝ) ^ 2 * quadFormVarParam P (X k0) / (n : ℝ) ^ 2) := by
  intro k0 ψ H0; let M := dirFourthMoment P (X k0)
  obtain ⟨hX_meas, _, hH0_int, hH0_bd, hind⟩ := leaveOne_setup hn hindep hident hz
  have hH0_meas := hH0_int.aestronglyMeasurable.aemeasurable
  obtain ⟨hψ'_mem, hvar_ψ'⟩ := variance_psi_prime_le hn hindep hident hmem hz
  let ψ' : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H0 ω *ᵥ (X k0 ω).ofLp))
  let fz : ℝ → ℝ := fun t ↦ t / (1 - z * max t 0)
  have hfz_lip := lipschitzWith_one_div_one_sub_mul_max hz
  have hψ_eq_comp : ψ = fz ∘ ψ' := by
    ext ω; obtain ⟨hS0, hcov⟩ := posSemidef_leaveOne_and_split X k0 ω
    have hψ'_nn : 0 ≤ ψ' ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (by simpa using (hS0.posDef_one_sub_smul hz).inv.posSemidef.dotProduct_mulVec_nonneg _)
    have hmv : (1 - z • iidSampleCovariance X ω)⁻¹ *ᵥ (X k0 ω).ofLp =
        (1 - z * (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H0 ω *ᵥ (X k0 ω).ofLp)))⁻¹ •
          (H0 ω *ᵥ (X k0 ω).ofLp) := by
      simpa only [H0, resSum, hcov] using hS0.inv_one_sub_smul_add_vecMulVec_mulVec hz
        (inv_nonneg.mpr (Nat.cast_nonneg n)) (X k0 ω).ofLp
    simp only [Function.comp_apply, fz, max_eq_left hψ'_nn, ψ, ψ', hmv, dotProduct_smul,
      smul_eq_mul, div_eq_mul_inv]; ring
  have hψ_mem : MemLp ψ 2 P := hψ_eq_comp ▸ memLp_comp_of_lipschitzWith hfz_lip hψ'_mem
  have hvar_ψ := hψ_eq_comp ▸ (variance_comp_le_of_lipschitzWith_one hfz_lip hψ'_mem).trans hvar_ψ'
  have hfluct_int : Integrable (fun ω ↦ (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)) P :=
    integrable_matrix_of_entries fun i j ↦ (hψ_mem.sub (memLp_const _)).integrable_mul <|
      (memLp_two_norm_sq hmem).mono' (by
        simp only [Matrix.mul_apply, sampleMat, Matrix.vecMulVec_apply]
        exact Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦
          (((memLp_coord hmem i).aestronglyMeasurable.mul
            (memLp_coord hmem r).aestronglyMeasurable).mul
            (integrable_matrix_entry hH0_int r j).aestronglyMeasurable)) (.of_forall fun ω ↦
        (Matrix.norm_apply_le_l2_opNorm _ i j).trans <| (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (l2_opNorm_vecMulVec_self_le (X k0 ω)) (hH0_bd ω)
            (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _))
  refine ⟨hfluct_int, (l2_opNorm_le_of_forall_inner_le _ (by positivity) fun u v hu hv ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_ψ) (Real.sqrt_nonneg M))⟩
  let A_int := ∫ ω, (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω) ∂P
  have hlin : ⟪u, A_int.toEuclideanLin v⟫_ℝ =
      ∫ ω, (ψ ω - ∫ ω', ψ ω' ∂P) * (⟪u, X k0 ω⟫_ℝ * ⟪(H0 ω).toEuclideanLin v, X k0 ω⟫_ℝ) ∂P := by
    rw [show ⟪u, A_int.toEuclideanLin v⟫_ℝ =
        ∫ ω, bilinMatCLM u v ((ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)) ∂P from
      ((bilinMatCLM u v).integral_comp_comm hfluct_int).symm]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    change ⟪u, ((ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)).toEuclideanLin v⟫_ℝ = _
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      show (sampleMat (X k0 ω) * H0 ω).toEuclideanLin v =
          (sampleMat (X k0 ω)).toEuclideanLin ((H0 ω).toEuclideanLin v) from
        WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp _ _).symm,
      vecMulVec_toEuclideanLin, real_inner_smul_right, real_inner_comm ((H0 ω).toEuclideanLin v)]
    ring
  rw [hlin]; let g1 : Ω → ℝ := fun ω ↦ |ψ ω - ∫ ω', ψ ω' ∂P|
  let g2 : Ω → ℝ := fun ω ↦ |⟪u, X k0 ω⟫_ℝ * ⟪(H0 ω).toEuclideanLin v, X k0 ω⟫_ℝ|
  let Q : Matrix ι ι ℝ × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ (⟪u, p.2⟫_ℝ * ⟪p.1.toEuclideanLin v, p.2⟫_ℝ) ^ 2
  have hQ_cont : Continuous Q :=
    ((continuous_const.inner continuous_snd).mul (continuous_inner_toEuclideanLin v)).pow 2
  have hg2_mem : MemLp g2 2 P := (memLp_two_norm_sq hmem).mono' (by
      rw [show g2 = (Real.sqrt ∘ Q) ∘ fun ω ↦ (H0 ω, X k0 ω) by
        ext; simp [g2, Q, Real.sqrt_sq_eq_abs]]
      exact ((Real.continuous_sqrt.comp hQ_cont).measurable.comp_aemeasurable
        (hH0_meas.prodMk (hX_meas k0))).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
      exact (mul_le_mul (abs_inner_le_of_norm_le_one hu)
        (abs_inner_le_of_norm_le_one (norm_toEuclideanLin_le_one (hH0_bd ω) hv))
        (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
  have hg2_sq_le : ∫ ω, g2 ω ^ 2 ∂P ≤ M := by
    rw [show ∫ ω, g2 ω ^ 2 ∂P = ∫ ω, Q (H0 ω, X k0 ω) ∂P from
      integral_congr_ae (.of_forall fun _ ↦ by simp only [g2, Q, sq_abs])]
    refine integral_indep_le_const (hX_meas k0) hH0_meas hH0_bd hind hQ_cont
      ((integrable_sq_of_memLp_two hg2_mem).congr (.of_forall fun ω ↦ by
        change g2 ω ^ 2 = Q (H0 ω, X k0 ω); simp only [g2, Q, sq_abs])) fun B hB ↦ ?_
    have hpt (ω : Ω) : Q (B, X k0 ω) ≤ (1 / 2 : ℝ) * ⟪u, X k0 ω⟫_ℝ ^ 4 +
        (1 / 2 : ℝ) * ⟪B.toEuclideanLin v, X k0 ω⟫_ℝ ^ 4 := by
      dsimp only [Q]; nlinarith [sq_nonneg (⟪u, X k0 ω⟫_ℝ ^ 2 - ⟪B.toEuclideanLin v, X k0 ω⟫_ℝ ^ 2)]
    have hu4 := (integrable_inner_pow_four hmem u).const_mul (1 / 2 : ℝ)
    have hv4 := (integrable_inner_pow_four hmem (B.toEuclideanLin v)).const_mul (1 / 2 : ℝ)
    have hQm : AEStronglyMeasurable (fun ω ↦ Q (B, X k0 ω)) P :=
      ((hQ_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp_aemeasurable
        (hX_meas k0)).aestronglyMeasurable
    refine (integral_mono ((hu4.add hv4).mono' hQm
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω))
      (hu4.add hv4) hpt).trans ?_
    change ∫ ω, ((1 / 2 : ℝ) * ⟪u, X k0 ω⟫_ℝ ^ 4 +
      (1 / 2 : ℝ) * ⟪B.toEuclideanLin v, X k0 ω⟫_ℝ ^ 4) ∂P ≤ M
    rw [integral_add hu4 hv4, integral_const_mul, integral_const_mul]
    linarith [integral_inner_pow_four_le_dirFourthMoment hmem hu,
      integral_inner_pow_four_le_dirFourthMoment hmem (norm_toEuclideanLin_le_one hB hv)]
  have hg1_sq : ∫ ω, g1 ω ^ 2 ∂P = Var[ψ; P] :=
    (integral_congr_ae (.of_forall fun _ ↦ by simp only [g1, sq_abs])).trans
      (variance_eq_integral hψ_mem.aemeasurable).symm
  have hg1_mem : MemLp g1 2 P := by
    simpa only [g1, Pi.sub_apply, Real.norm_eq_abs] using
      (hψ_mem.sub (memLp_const (∫ ω', ψ ω' ∂P))).norm
  have h1_le := (integral_mul_le_sqrt_mul_sqrt hg1_mem hg2_mem
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).trans_eq (by rw [hg1_sq])
  exact (abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (.of_forall fun _ ↦ abs_mul _ _))).trans <|
      h1_le.trans <| (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg2_sq_le)
        (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

end PrivateSampleBounds

/-- **Operator-norm bound on `serdobolskiiErrorMatrix`** (`0 < n`, `z ≤ 0`). -/
theorem l2_opNorm_serdobolskiiErrorMatrix_le {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {z : ℝ} (hz : z ≤ 0) :
    let M : ℝ := dirFourthMoment P (X ⟨0, hn⟩); let ν : ℝ := quadFormVarParam P (X ⟨0, hn⟩)
    ‖serdobolskiiErrorMatrix P hn X z‖ ≤
      M * z ^ 2 / (n : ℝ) + Real.sqrt M * z ^ 2 *
        Real.sqrt (M ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
          (Fintype.card ι : ℝ) ^ 2 * ν / (n : ℝ) ^ 2) := by
  intro M ν; let k0 : Fin n := ⟨0, hn⟩; let S := ∫ ω, sampleMat (X k0 ω) ∂P
  let H (ω : Ω) := (1 - z • iidSampleCovariance X ω)⁻¹; let H0 := resSum (Finset.univ.erase k0) X z
  let ψ (ω : Ω) := (n : ℝ)⁻¹ * ((X k0 ω).ofLp ⬝ᵥ (H ω *ᵥ (X k0 ω).ofLp))
  let s0 := serdobolskiiScale P X z; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_meas, hH_int, hH0_int, hH0_bd, hind⟩ := leaveOne_setup hn hindep hident hz
  have hs0_mem := serdobolskiiScale_mem_Ioc hn hindep hident hmem hz
  have hs0_eq : s0 = 1 + z * ∫ ω, ψ ω ∂P :=
    (serdobolskiiScale_eq_integral_inv hn hindep hident hmem hz).1
  have hxxH_int (k : Fin n) := integrable_vecMulVec_mul_bounded
    (((hident k).memLp_iff.mpr hmem).mono_exponent (by norm_num)) hH_int
    (fun ω ↦ (posSemidef_iidSampleCovariance X ω).l2_opNorm_inv_one_sub_smul_le_one hz)
  have hxxH0_int :=
    integrable_vecMulVec_mul_bounded (hmem.mono_exponent (by norm_num)) hH0_int hH0_bd
  have hE_H_sub_one : (∫ ω, H ω ∂P) - 1 = z • ∫ ω, sampleMat (X k0 ω) * H ω ∂P := by
    have hpt (ω : Ω) : H ω - 1 = (z * (n : ℝ)⁻¹) • ∑ k : Fin n, sampleMat (X k ω) * H ω := by
      have h1 := (resolvent_mul_sub_one (posSemidef_iidSampleCovariance X ω) hz).symm
      rw [show (1 - z • iidSampleCovariance X ω)⁻¹ = H ω from rfl] at h1; rw [h1]
      conv_lhs => rw [iidSampleCovariance]; rw [Matrix.smul_mul, Matrix.sum_mul, smul_smul]
    have hident_k (k : Fin n) :
        ∫ ω, sampleMat (X k ω) * H ω ∂P = ∫ ω, sampleMat (X k0 ω) * H ω ∂P := by
      ext i j; rw [integral_matrix_apply (hxxH_int k) i j, integral_matrix_apply (hxxH_int k0) i j]
      have hcont : Continuous fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
          (sampleMat p.2 * p.1) i j := (show (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
            (sampleMat p.2 * p.1) i j) =
          fun p ↦ ∑ r : ι, (p.2.ofLp i * p.2.ofLp r) * evalMatCLM r j p.1 from rfl) ▸ by fun_prop
      exact integral_swap_k0 hn hX_meas hindep hident hcont.measurable z k
    rw [show (∫ ω, H ω ∂P) - 1 = ∫ ω, (H ω - 1) ∂P by
        rw [integral_sub hH_int (integrable_const (1 : Matrix ι ι ℝ)), integral_const,
          probReal_univ, one_smul],
      integral_congr_ae (.of_forall hpt), integral_smul, integral_finsetSum _ fun k _ ↦ hxxH_int k,
      show ∑ k : Fin n, ∫ ω, sampleMat (X k ω) * H ω ∂P =
        ∑ _k : Fin n, ∫ ω, sampleMat (X k0 ω) * H ω ∂P from
          Finset.sum_congr rfl fun k _ ↦ hident_k k]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp [hn_pos.ne']
  obtain ⟨hfluct_int, hfluct_norm⟩ := serdobolskii_fluct_bound hn hindep hident hmem hz
  have herr_decomp : serdobolskiiErrorMatrix P hn X z =
      (z ^ 2) • (∫ ω, (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω) ∂P) +
      (z * s0) • (S * ∫ ω, (H0 ω - H ω) ∂P) := by
    have hsplit (ω : Ω) : sampleMat (X k0 ω) * H ω =
        z • ((ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)) +
        s0 • (sampleMat (X k0 ω) * H0 ω) := by
      obtain ⟨hS0, hcov⟩ := posSemidef_leaveOne_and_split X k0 ω
      have hsymH : (H ω)ᵀ = H ω :=
        ((posSemidef_iidSampleCovariance X ω).posDef_one_sub_smul hz).inv.isHermitian.eq
      have hsymH0 : (H0 ω)ᵀ = H0 ω := (hS0.posDef_one_sub_smul hz).inv.isHermitian.eq
      have hvec : (X k0 ω).ofLp ᵥ* H ω = (1 + z * ψ ω) • ((X k0 ω).ofLp ᵥ* H0 ω) := by
        rw [← Matrix.mulVec_transpose, hsymH, ← Matrix.mulVec_transpose, hsymH0]
        simpa only [H, H0, resSum, ψ, hcov, mul_assoc] using
          hS0.inv_one_sub_smul_add_vecMulVec_mulVec_eq hz
            (inv_nonneg.mpr (Nat.cast_nonneg n)) (X k0 ω).ofLp
      rw [sampleMat, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, hvec, Matrix.vecMulVec_smul,
        smul_smul, ← add_smul, hs0_eq]; congr 1; ring
    have hEH : (∫ ω, H ω ∂P) - 1 =
        (z ^ 2) • (∫ ω, (ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω) ∂P) +
        (z * s0) • (S * ∫ ω, H0 ω ∂P) := by
      rw [hE_H_sub_one, integral_congr_ae (.of_forall hsplit),
        integral_add (f := fun ω ↦ z • ((ψ ω - ∫ ω', ψ ω' ∂P) • (sampleMat (X k0 ω) * H0 ω)))
          (g := fun ω ↦ s0 • (sampleMat (X k0 ω) * H0 ω)) (hfluct_int.smul z) (hxxH0_int.smul s0),
        integral_smul, integral_smul,
        integral_vecMulVec_mul_indep (hmem.mono_exponent (by norm_num)) hH0_int hH0_bd hind,
        smul_add, smul_smul, smul_smul, ← sq]
    rw [serdobolskiiErrorMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      integral_sub hH0_int hH_int, Matrix.mul_sub, smul_sub,
      show (∫ ω, H ω ∂P) - (z * s0) • (S * ∫ ω, H ω ∂P) - 1 =
        ((∫ ω, H ω ∂P) - 1) - (z * s0) • (S * ∫ ω, H ω ∂P) by abel, hEH]; abel
  have hbias_bound : ‖(z * s0) • (S * ∫ ω, (H0 ω - H ω) ∂P)‖ ≤ M * z ^ 2 / (n : ℝ) := by
    have hdiff_norm := serdobolskii_bias_bound hn hindep hident hmem hz
    calc ‖(z * s0) • (S * ∫ ω, (H0 ω - H ω) ∂P)‖
        ≤ (|z| * s0) * (‖S‖ * ‖∫ ω, (H0 ω - H ω) ∂P‖) := (norm_smul_le _ _).trans <| by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0_mem.1]
          exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul S _)
            (mul_nonneg (abs_nonneg z) hs0_mem.1.le)
      _ ≤ (|z| * 1) * (‖S‖ * (|z| * ‖S‖ / (n : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs0_mem.2 (abs_nonneg z))
            (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg S)) (by positivity) (by positivity)
      _ = ‖S‖ ^ 2 * z ^ 2 / (n : ℝ) := by rw [← sq_abs z]; ring
      _ ≤ M * z ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (l2_opNorm_sq_integral_vecMulVec_le_dirFourthMoment hmem)
            (sq_nonneg z)) hn_pos.le
  rw [herr_decomp]; exact ((norm_add_le _ _).trans (add_le_add ((norm_smul_le _ _).trans <| by
    rw [Real.norm_of_nonneg (sq_nonneg z)]
    exact (mul_le_mul_of_nonneg_left hfluct_norm (sq_nonneg z)).trans_eq (by ring))
    hbias_bound)).trans_eq (add_comm _ _)

/-- **Serdobolskii's resolvent equation** (identity plus operator-norm error bound). -/
theorem serdobolskii_resolvent_eq {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P)
    (hmem : MemLp (X ⟨0, hn⟩) 4 P) {z : ℝ} (hz : z ≤ 0) :
    let M : ℝ := dirFourthMoment P (X ⟨0, hn⟩); let ν : ℝ := quadFormVarParam P (X ⟨0, hn⟩)
    (1 - (z * serdobolskiiScale P X z) •
        ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P) *
      (∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P) =
      1 + serdobolskiiErrorMatrix P hn X z ∧
    ‖serdobolskiiErrorMatrix P hn X z‖ ≤
      M * z ^ 2 / (n : ℝ) + Real.sqrt M * z ^ 2 *
        Real.sqrt (M ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
          (Fintype.card ι : ℝ) ^ 2 * ν / (n : ℝ) ^ 2) :=
  ⟨one_sub_mul_serdobolskiiScale_smul_mul_integral_inv_eq P hn X z,
   l2_opNorm_serdobolskiiErrorMatrix_le hn hindep hident hmem hz⟩

/-- **Operator-norm approximation of the expected sample-covariance resolvent** (Serdobolskii
2008, Theorem 3.1). -/
theorem l2_opNorm_integral_inv_one_sub_smul_sub_le {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {z : ℝ} (hz : z ≤ 0) :
    let M : ℝ := dirFourthMoment P (X ⟨0, hn⟩); let ν : ℝ := quadFormVarParam P (X ⟨0, hn⟩)
    let S : Matrix ι ι ℝ := ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P
    ‖(∫ ω, (1 - z • iidSampleCovariance X ω)⁻¹ ∂P) - (1 - (z * serdobolskiiScale P X z) • S)⁻¹‖ ≤
      M * z ^ 2 / (n : ℝ) + Real.sqrt M * z ^ 2 *
        Real.sqrt (M ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
          (Fintype.card ι : ℝ) ^ 2 * ν / (n : ℝ) ^ 2) := by
  intro M ν S; set A : Matrix ι ι ℝ := 1 - (z * serdobolskiiScale P X z) • S
  have h2 := congrArg (A⁻¹ * ·) (one_sub_mul_serdobolskiiScale_smul_mul_integral_inv_eq P hn X z)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1
      (posDef_one_sub_mul_serdobolskiiScale_smul hn hindep hident hmem hz).isUnit),
    Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at h2; rw [(eq_sub_of_add_eq' h2.symm).symm]
  exact (Matrix.l2_opNorm_mul _ _).trans <| ((mul_le_mul_of_nonneg_right
    (l2_opNorm_inv_one_sub_mul_serdobolskiiScale_smul_le_one hn hindep hident hmem hz)
    (norm_nonneg _)).trans_eq (one_mul _)).trans
    (l2_opNorm_serdobolskiiErrorMatrix_le hn hindep hident hmem hz)

/-- **Ridge-regularized scaling specialization of Serdobolskii's resolvent equation** at
`z = -(lam * α)⁻¹` for `0 < lam` and `0 < α`. -/
theorem l2_opNorm_integral_inv_smul_add_smul_one_sub_le {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X ⟨0, hn⟩) P P) (hmem : MemLp (X ⟨0, hn⟩) 4 P)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) : let z : ℝ := -(lam * α)⁻¹
    let M : ℝ := dirFourthMoment P (X ⟨0, hn⟩); let ν : ℝ := quadFormVarParam P (X ⟨0, hn⟩)
    let S : Matrix ι ι ℝ := ∫ ω, Matrix.vecMulVec (X ⟨0, hn⟩ ω).ofLp (X ⟨0, hn⟩ ω).ofLp ∂P
    ‖(∫ ω, (α⁻¹ • iidSampleCovariance X ω + lam • (1 : Matrix ι ι ℝ))⁻¹ ∂P) -
        ((serdobolskiiScale P X z / α) • S + lam • (1 : Matrix ι ι ℝ))⁻¹‖ ≤
      lam⁻¹ * (M * z ^ 2 / (n : ℝ) + Real.sqrt M * z ^ 2 *
        Real.sqrt (M ^ 2 * (Fintype.card ι : ℝ) ^ 2 * z ^ 2 / (n : ℝ) ^ 3 +
          (Fintype.card ι : ℝ) ^ 2 * ν / (n : ℝ) ^ 2)) := by
  intro z M ν S; have hz : z ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (mul_pos hlam hα).le)
  have hinv_scale {T : Matrix ι ι ℝ} (hT : T.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
      (c • T + lam • (1 : Matrix ι ι ℝ))⁻¹ = lam⁻¹ • (1 - (-(lam⁻¹ * c)) • T)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [show c • T + lam • (1 : Matrix ι ι ℝ) = lam • (1 - (-(lam⁻¹ * c)) • T) by
          rw [smul_sub, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, add_comm, ← mul_assoc,
            mul_inv_cancel₀ hlam.ne', one_mul],
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
          (hT.isUnit_one_sub_smul (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hlam.le) hc))))]
  have hdet := hinv_scale (posSemidef_integral_vecMulVec (hmem.mono_exponent (by norm_num)))
    (div_nonneg (serdobolskiiScale_mem_Ioc hn hindep hident hmem hz).1.le hα.le)
  rw [show -(lam⁻¹ * (serdobolskiiScale P X z / α)) = z * serdobolskiiScale P X z by
    dsimp only [z]; field_simp [hlam.ne', hα.ne']] at hdet
  have hpt (ω : Ω) : (α⁻¹ • iidSampleCovariance X ω + lam • (1 : Matrix ι ι ℝ))⁻¹ =
      lam⁻¹ • (1 - z • iidSampleCovariance X ω)⁻¹ :=
    (hinv_scale (posSemidef_iidSampleCovariance X ω) (inv_nonneg.mpr hα.le)).trans <| by
      congr 3; dsimp only [z]; rw [mul_inv]
  rw [integral_congr_ae (.of_forall hpt), integral_smul, hdet, ← smul_sub]
  refine (norm_smul_le _ _).trans ?_; rw [Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  exact mul_le_mul_of_nonneg_left
    (l2_opNorm_integral_inv_one_sub_smul_sub_le hn hindep hident hmem hz) (inv_nonneg.mpr hlam.le)

end MatrixOps
end SerdobolskiiResolvent

/-! ### Concrete `Fin 2` non-vacuity witness -/

section Witness

/-- **Concrete `Fin 2` non-vacuity witness for Serdobolskii's resolvent equation** on two i.i.d.
Rademacher vectors in `ℝ²` at `z = -1`, with `dirFourthMoment = 2` and `quadFormVarParam = 1`. -/
theorem serdobolskii_finTwo_witness :
    ∃ (P : Measure (Fin 2 → Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X ⟨0, by decide⟩) P P) ∧
      MemLp (X ⟨0, by decide⟩) 4 P ∧ dirFourthMoment P (X ⟨0, by decide⟩) = 2 ∧
      quadFormVarParam P (X ⟨0, by decide⟩) = 1 ∧ serdobolskiiScale P X (-1) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ‖(∫ ω, (1 - (-1 : ℝ) • iidSampleCovariance X ω)⁻¹ ∂P) -
          (1 - ((-1 : ℝ) * serdobolskiiScale P X (-1)) •
            ∫ ω, Matrix.vecMulVec (X ⟨0, by decide⟩ ω).ofLp (X ⟨0, by decide⟩ ω).ofLp ∂P)⁻¹‖ ≤
        2 * (-1 : ℝ) ^ 2 / 2 + Real.sqrt 2 * (-1 : ℝ) ^ 2 *
          Real.sqrt (2 ^ 2 * (2 : ℝ) ^ 2 * (-1 : ℝ) ^ 2 / 2 ^ 3 + (2 : ℝ) ^ 2 * 1 / 2 ^ 2) := by
  obtain ⟨μ, _, Y, _, hMY, hνY⟩ := directionalMoments_finTwo_witness
  let P : Measure (Fin 2 → Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ
  let X : Fin 2 → (Fin 2 → Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ Y (ω k)
  have hY_meas : Measurable Y := measurable_of_finite Y
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ hY_meas.aemeasurable
  have heval (k : Fin 2) := measurePreserving_eval (fun _ : Fin 2 ↦ μ) k
  have hident (k : Fin 2) : IdentDistrib (X k) (X ⟨0, by decide⟩) P P :=
    ⟨(hY_meas.comp (measurable_pi_apply k)).aemeasurable,
     (hY_meas.comp (measurable_pi_apply 0)).aemeasurable, by
      rw [show X k = Y ∘ fun ω ↦ ω k from rfl, show X ⟨0, by decide⟩ = Y ∘ fun ω ↦ ω 0 from rfl,
        ← Measure.map_map hY_meas (measurable_pi_apply k),
        ← Measure.map_map hY_meas (measurable_pi_apply 0), (heval k).map_eq, (heval 0).map_eq]⟩
  have hmem : MemLp (X ⟨0, by decide⟩) 4 P := MemLp.of_discrete
  have h4_eq_Y (e : EuclideanSpace ℝ (Fin 2)) :
      ∫ ω, ⟪e, X ⟨0, by decide⟩ ω⟫_ℝ ^ 4 ∂P = ∫ y, ⟪e, Y y⟫_ℝ ^ 4 ∂μ := by
    have h1 := integral_map (μ := P) (φ := fun ω : Fin 2 → Fin 2 → Bool ↦ ω 0)
      (f := fun y ↦ ⟪e, Y y⟫_ℝ ^ 4) (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rwa [(heval 0).map_eq, eq_comm] at h1
  have hvar_eq_Y (B : Matrix (Fin 2) (Fin 2) ℝ) :
      Var[fun ω ↦ (X ⟨0, by decide⟩ ω).ofLp ⬝ᵥ (B *ᵥ (X ⟨0, by decide⟩ ω).ofLp) / 2; P] =
        Var[fun y ↦ (Y y).ofLp ⬝ᵥ (B *ᵥ (Y y).ofLp) / 2; μ] := by
    have hvm := variance_map (μ := P) (X := fun y ↦ (Y y).ofLp ⬝ᵥ (B *ᵥ (Y y).ofLp) / 2)
      (Y := fun ω : Fin 2 → Fin 2 → Bool ↦ ω 0) (measurable_of_finite _).aemeasurable
      (measurable_pi_apply 0).aemeasurable
    rwa [(heval 0).map_eq, eq_comm] at hvm
  have hM_eq : dirFourthMoment P (X ⟨0, by decide⟩) = 2 := by
    rw [dirFourthMoment_def, ← hMY, dirFourthMoment_def]
    exact iSup_congr fun e ↦ iSup_congr fun _ ↦ h4_eq_Y e
  have hν_eq : quadFormVarParam P (X ⟨0, by decide⟩) = 1 := by
    calc quadFormVarParam P (X ⟨0, by decide⟩)
        = quadFormVarParam μ Y := by
          rw [quadFormVarParam_def, quadFormVarParam_def]
          exact iSup_congr fun B ↦ iSup_congr fun _ ↦ hvar_eq_Y B
      _ = 1 := hνY
  have hbound := l2_opNorm_integral_inv_one_sub_smul_sub_le (by decide : 0 < 2) hindep hident hmem
    (by norm_num : (-1 : ℝ) ≤ 0)
  simp only [hM_eq, hν_eq, Fintype.card_fin, Nat.cast_ofNat] at hbound
  exact ⟨P, inferInstance, X, hindep, hident, hmem, hM_eq, hν_eq,
    serdobolskiiScale_mem_Ioc (by decide : 0 < 2) hindep hident hmem (by norm_num), hbound⟩

end Witness
end ProbabilityTheory
