module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import PaperLib.InformationTheory.MutualInformation.TotalCorrelation.Gaussian

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear-Gaussian Channel Capacity Bounds and Rank–Trace Spectral Majorization

Unconditional and conditional Gaussian maximum-entropy mutual-information upper bounds for
linear-Gaussian channels $Z = A U + \xi$ ($\xi \sim \mathcal{N}(0, \sigma^2 I_m)$ independent of
$U$ or $(U, W)$), exact Gaussian attainment, and rank–trace / top-$r$ eigenvalue majorization
upper bounds for $\frac{1}{2}\log\det(I_m + M)$.

## Main declarations

* `PaperLib.InformationTheory.linearGaussianKernel'`: Markov kernel
  $u \mapsto \mathcal{N}(A u, \sigma^2 I_m)$ of an additive white Gaussian noise linear channel.
* `PaperLib.InformationTheory.klDiv_compProd_linearGaussianKernel_eq`: golden-formula KL
  divergence identity for a linear-Gaussian channel.
* `PaperLib.InformationTheory.mutualInfo_compProd_linearGaussianKernel_le`,
  `PaperLib.InformationTheory.mutualInfoRV_linearGaussian_ne_top`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_linearGaussian_le`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_linearGaussian_eq_of_hasGaussianLaw`: finiteness,
  Gaussian maximum-entropy capacity bound
  $I_P(U; Z)_{\mathbb{R}} \le \frac{1}{2}\log\det(I_m + \sigma^{-2} A \Sigma_U A^\top)$,
  and exact attainment when $U$ has a Gaussian law.
* `PaperLib.InformationTheory.expectedCondCov`,
  `PaperLib.InformationTheory.posSemidef_expectedCondCov`,
  `PaperLib.InformationTheory.condMutualInfoRV_linearGaussian_ne_top`,
  `PaperLib.InformationTheory.toReal_condMutualInfoRV_linearGaussian_le`: conditional expected
  covariance $\overline{\Sigma}_{U \mid W} = \mathbb{E}[\mathrm{Cov}_P(U \mid W)]$ and conditional
  linear-Gaussian capacity bound
  $I_P(U; Z \mid W)_{\mathbb{R}} \le
  \frac{1}{2}\log\det(I_m + \sigma^{-2} A \overline{\Sigma}_{U \mid W} A^\top)$.
* `PaperLib.Matrix.PosSemidef.half_log_det_one_add_le_rank_mul_log`,
  `PaperLib.Matrix.PosSemidef.half_log_det_one_add_gram_le_rank_mul_log_eigenvalues₀_zero`,
  `PaperLib.Matrix.PosSemidef.half_log_det_one_add_gram_le_sum_eigenvalues₀`: rank–trace and
  top-$r$ sorted-eigenvalue spectral majorization bounds for $\frac{1}{2}\log\det(I_m + M)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace PaperLib.InformationTheory

open _root_.InformationTheory PaperLib.Matrix

private lemma posSemidef_mul_mul_transpose {m d : Type*} [Fintype d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (A : Matrix m d ℝ) : (A * S * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same A

private lemma isHermitian_transpose_mul_mul {m d : Type*} [Fintype m]
    (A : Matrix m d ℝ) {B : Matrix m m ℝ} (hB : B.IsHermitian) : (Aᵀ * B * A).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul A hB

section LinearGaussianChannel

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq d] [DecidableEq m]

/-- The additive white Gaussian noise linear channel kernel
$u \mapsto \mathcal{N}(A u, \sigma^2 I_m)$ mapping `EuclideanSpace ℝ d` to `EuclideanSpace ℝ m`. -/
def linearGaussianKernel' (A : Matrix m d ℝ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) where
  toFun u := multivariateGaussian (A.toEuclideanLin u) (σ ^ 2 • (1 : Matrix m m ℝ))
  measurable' := measurable_multivariateGaussian.comp
    (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.prodMk measurable_const)

/-- Unfolding of `linearGaussianKernel'` at an input vector `u`. -/
@[simp]
theorem linearGaussianKernel_apply' (A : Matrix m d ℝ) (σ : ℝ) (u : EuclideanSpace ℝ d) :
    linearGaussianKernel' A σ u =
      multivariateGaussian (A.toEuclideanLin u) (σ ^ 2 • (1 : Matrix m m ℝ)) := by
  rfl

/-- `linearGaussianKernel'` is a Markov kernel. -/
instance instIsMarkovKernelLinearGaussianKernel (A : Matrix m d ℝ) (σ : ℝ) :
    IsMarkovKernel (linearGaussianKernel' A σ) :=
  ⟨fun u ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (A.toEuclideanLin u) (σ ^ 2 • (1 : Matrix m m ℝ))))⟩

omit [Fintype d] [Fintype m] [DecidableEq d] in
private lemma posDef_sq_smul_one {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix m m ℝ)).PosDef := by
  have h1 : (1 : Matrix m m ℝ).PosDef := Matrix.PosDef.one
  refine ⟨h1.isHermitian.smul (star_trivial (σ ^ 2)), fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (σ ^ 2 • (1 : Matrix m m ℝ)) i j * xj) =
      σ ^ 2 * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (1 : Matrix m m ℝ) i j * xj) := by
    simp only [Finsupp.sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact mul_pos (sq_pos_of_pos hσ) (h1.2 hx)

private lemma inner_toEuclideanLin_mul_self (A : Matrix m d ℝ) (B : Matrix m m ℝ)
    (v : EuclideanSpace ℝ d) :
    ⟪A.toEuclideanLin v, B.toEuclideanLin (A.toEuclideanLin v)⟫ =
      ⟪(Aᵀ * B * A).toEuclideanLin v, v⟫ := by
  have hadj : ⟪A.toEuclideanLin v, B.toEuclideanLin (A.toEuclideanLin v)⟫ =
      ⟪v, Aᵀ.toEuclideanLin (B.toEuclideanLin (A.toEuclideanLin v))⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hmul : Aᵀ.toEuclideanLin (B.toEuclideanLin (A.toEuclideanLin v)) =
      (Aᵀ * B * A).toEuclideanLin v := by
    simp [Matrix.toEuclideanLin]
  rw [hadj, hmul, real_inner_comm]

private lemma map_prod_add_linear_eq_compProd {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ}
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun X ξ P)
    {g : α → EuclideanSpace ℝ d} (hg : Measurable g) (A : Matrix m d ℝ) :
    P.map (fun ω ↦ (X ω, A.toEuclideanLin (g (X ω)) + ξ ω)) =
      (P.map X) ⊗ₘ ((linearGaussianKernel' A σ).comap g hg) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ m) (σ ^ 2 • (1 : Matrix m m ℝ))
  have hnoise_psd : (σ ^ 2 • (1 : Matrix m m ℝ)).PosSemidef := by
    simpa only [Matrix.PosSemidef.one] using Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ d → EuclideanSpace ℝ m) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hpair_meas : Measurable (fun p : α × EuclideanSpace ℝ m ↦
      (p.1, A.toEuclideanLin (g p.1) + p.2)) :=
    measurable_fst.prodMk ((hA_meas.comp (hg.comp measurable_fst)).add measurable_snd)
  have hcomp_map : P.map (fun ω ↦ (X ω, A.toEuclideanLin (g (X ω)) + ξ ω)) =
      (P.map (fun ω ↦ (X ω, ξ ω))).map
        (fun p : α × EuclideanSpace ℝ m ↦ (p.1, A.toEuclideanLin (g p.1) + p.2)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable (hX.prodMk hξ.aemeasurable)]
    rfl
  rw [hcomp_map, (indepFun_iff_map_prod_eq_prod_map_map hX hξ.aemeasurable).1 hind, hξ.map_eq]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hpair_meas (hs.prod ht),
    Measure.prod_apply ((hs.prod ht).preimage hpair_meas),
    Measure.compProd_apply_prod hs ht]
  have hind_eq : ∀ a : α,
      ν (Prod.mk a ⁻¹' ((fun p : α × EuclideanSpace ℝ m ↦
        (p.1, A.toEuclideanLin (g p.1) + p.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun a ↦ ((linearGaussianKernel' A σ).comap g hg) a t) a := by
    intro a
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Kernel.comap_apply, linearGaussianKernel_apply']
      have hpre : Prod.mk a ⁻¹' ((fun p : α × EuclideanSpace ℝ m ↦
          (p.1, A.toEuclideanLin (g p.1) + p.2)) ⁻¹' (s ×ˢ t)) =
          (fun e : EuclideanSpace ℝ m ↦ (1 : Matrix m m ℝ).toEuclideanLin e +
            A.toEuclideanLin (g a)) ⁻¹' t := by
        ext e
        simp [ha, add_comm]
      rw [hpre, ← Measure.map_apply (by fun_prop) ht,
        map_affine_multivariateGaussian 0 hnoise_psd 1 (A.toEuclideanLin (g a))]
      simp
    · rw [Set.indicator_of_notMem ha]
      have hpre : Prod.mk a ⁻¹' ((fun p : α × EuclideanSpace ℝ m ↦
          (p.1, A.toEuclideanLin (g p.1) + p.2)) ⁻¹' (s ×ˢ t)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ he ↦ ha he.1
      rw [hpre, measure_empty]
  rw [lintegral_congr fun a ↦ hind_eq a, lintegral_indicator hs]

/-- **Golden-formula identity for a linear-Gaussian channel**: for any probability measure $\mu$
on $\mathbb{R}^d$ with finite second moment (`MemLp id 2 μ`), covariance
$\Sigma = \mathrm{Cov}(\mu)$, and mean $m_U = \int u\,d\mu$, the joint law
$\rho = \mu \otimes \kappa_{A, \sigma}$ satisfies
$$D(\rho \Vert \mu \otimes \mathcal{N}(A m_U, A \Sigma A^\top + \sigma^2 I_m))
  = \frac{1}{2} \log\det\bigl(I_m + \sigma^{-2} A \Sigma A^\top\bigr).$$ -/
theorem klDiv_compProd_linearGaussianKernel_eq (μ : Measure (EuclideanSpace ℝ d))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (A : Matrix m d ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (μ ⊗ₘ linearGaussianKernel' A σ)
        (μ.prod (multivariateGaussian (A.toEuclideanLin (∫ u, u ∂μ))
          (A * covMatrix μ * Aᵀ + σ ^ 2 • (1 : Matrix m m ℝ)))) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        Real.log (1 + (σ ^ 2)⁻¹ • (A * covMatrix μ * Aᵀ)).det) := by
  let mZ : EuclideanSpace ℝ m := A.toEuclideanLin (∫ u, u ∂μ)
  let SZ : Matrix m m ℝ := A * covMatrix μ * Aᵀ + σ ^ 2 • (1 : Matrix m m ℝ)
  change klDiv (μ ⊗ₘ linearGaussianKernel' A σ) (μ.prod (multivariateGaussian mZ SZ)) = _
  let SN : Matrix m m ℝ := σ ^ 2 • (1 : Matrix m m ℝ)
  let mU : EuclideanSpace ℝ d := ∫ u, u ∂μ
  let SU : Matrix d d ℝ := covMatrix μ
  have hSU : SU.PosSemidef := posSemidef_covMatrix μ hμ
  have hSN : SN.PosDef := posDef_sq_smul_one hσ
  have hASU : (A * SU * Aᵀ).PosSemidef := posSemidef_mul_mul_transpose hSU A
  have hSZ : SZ.PosDef := by
    have h := hSN.add_posSemidef hASU
    rwa [add_comm] at h
  rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  let Q : Matrix d d ℝ := Aᵀ * SZ⁻¹ * A
  have hQ_herm : Q.IsHermitian := isHermitian_transpose_mul_mul A hSZ.inv.isHermitian
  let g : EuclideanSpace ℝ d → ℝ := fun u ↦
    (1 / 2 : ℝ) * (Real.log SZ.det - Real.log SN.det - Fintype.card m +
      (SZ⁻¹ * SN).trace + ⟪Q.toEuclideanLin (u - mU), u - mU⟫)
  have hval : ∀ u, (klDiv (multivariateGaussian (A.toEuclideanLin u) SN)
      (multivariateGaussian mZ SZ)).toReal = g u := by
    intro u
    rw [toReal_klDiv_multivariateGaussian (A.toEuclideanLin u) mZ hSN hSZ,
      Real.log_div hSZ.det_pos.ne' hSN.det_pos.ne']
    have hdiff : mZ - A.toEuclideanLin u = -(A.toEuclideanLin (u - mU)) := by
      dsimp only [mZ, mU]
      rw [map_sub, neg_sub]
    rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_toEuclideanLin_mul_self]
    dsimp only [g, Q]
    rw [one_div]
  have hpt : (fun u ↦ klDiv (linearGaussianKernel' A σ u)
      (Kernel.const (EuclideanSpace ℝ d) (multivariateGaussian mZ SZ) u)) =
      fun u ↦ ENNReal.ofReal (g u) := by
    funext u
    rw [linearGaussianKernel_apply', Kernel.const_apply]
    have hfin := klDiv_multivariateGaussian_ne_top (m₁ := A.toEuclideanLin u) (m₂ := mZ) hSN hSZ
    rw [← ENNReal.ofReal_toReal hfin, hval u]
  rw [hpt]
  have hint_q := integrable_quad_form_of_memLp hμ Q mU
  have hint_g : Integrable g μ :=
    ((integrable_const (Real.log SZ.det - Real.log SN.det - Fintype.card m +
      (SZ⁻¹ * SN).trace)).add hint_q).const_mul (1 / 2 : ℝ)
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦ by
    rw [← hval u]
    exact ENNReal.toReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall hg_nonneg)]
  congr 1
  dsimp only [g]
  rw [integral_const_mul,
    integral_add (f := fun _ ↦ Real.log SZ.det - Real.log SN.det - Fintype.card m +
      (SZ⁻¹ * SN).trace) (g := fun u ↦ ⟪Q.toEuclideanLin (u - mU), u - mU⟫)
      (integrable_const _) hint_q,
    integral_const, probReal_univ, one_smul]
  have hev := integral_quad_form_sub_of_memLp hμ hQ_herm mU
  rw [hev]
  have hmU_sub : ∫ y, y ∂μ - mU = 0 := sub_self mU
  rw [hmU_sub, map_zero, inner_zero_left, add_zero]
  have htr_cyc : (Q * SU).trace = (SZ⁻¹ * (A * SU * Aᵀ)).trace := by
    calc
      (Aᵀ * SZ⁻¹ * A * SU).trace = ((Aᵀ * SZ⁻¹) * A * SU).trace := rfl
      _ = (SU * (Aᵀ * SZ⁻¹) * A).trace := Matrix.trace_mul_cycle (Aᵀ * SZ⁻¹) A SU
      _ = ((SU * Aᵀ) * SZ⁻¹ * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (SU * Aᵀ) * SZ⁻¹).trace := Matrix.trace_mul_cycle (SU * Aᵀ) SZ⁻¹ A
      _ = (SZ⁻¹ * (A * (SU * Aᵀ))).trace := Matrix.trace_mul_comm _ _
      _ = (SZ⁻¹ * (A * SU * Aᵀ)).trace := by simp only [Matrix.mul_assoc]
  have htr_sum : (SZ⁻¹ * SN).trace + (Q * SU).trace = Fintype.card m := by
    rw [htr_cyc, ← Matrix.trace_add, ← Matrix.mul_add]
    have hsum : SN + A * SU * Aᵀ = SZ := add_comm _ _
    rw [hsum]
    let _ := hSZ.isUnit.invertible
    rw [Matrix.inv_mul_of_invertible, Matrix.trace_one]
  let M : Matrix m m ℝ := (σ ^ 2)⁻¹ • (A * SU * Aᵀ)
  have hM : M.PosSemidef := hASU.smul (inv_nonneg.2 (sq_nonneg σ))
  have h1M : (1 + M).PosDef := Matrix.PosDef.one.add_posSemidef hM
  have hSZ_fac : SZ = SN * (1 + M) := by
    dsimp only [SZ, SN, M, SU]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul, Matrix.one_mul, add_comm]
  have hdet_eq : Real.log SZ.det - Real.log SN.det = Real.log (1 + M).det := by
    rw [hSZ_fac, Matrix.det_mul, Real.log_mul hSN.det_pos.ne' h1M.det_pos.ne']
    ring
  dsimp only [SU] at htr_sum
  rw [add_assoc _ (SZ⁻¹ * SN).trace (Q * covMatrix μ).trace, htr_sum, hdet_eq]
  ring

/-- Measure-level linear-Gaussian capacity upper bound: for any probability measure $\mu$ on
$\mathbb{R}^d$ with finite second moment (`MemLp id 2 μ`),
$$I(\mu \otimes \kappa_{A, \sigma}) \le
  \mathrm{ENNReal}\!\left(\frac{1}{2}\log\det\bigl(I_m +
    \sigma^{-2} A \mathrm{Cov}(\mu) A^\top\bigr)\right).$$ -/
theorem mutualInfo_compProd_linearGaussianKernel_le (μ : Measure (EuclideanSpace ℝ d))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (A : Matrix m d ℝ) {σ : ℝ} (hσ : 0 < σ) :
    mutualInfo (μ ⊗ₘ linearGaussianKernel' A σ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) *
        Real.log (1 + (σ ^ 2)⁻¹ • (A * covMatrix μ * Aᵀ)).det) := by
  let mZ := A.toEuclideanLin (∫ u, u ∂μ)
  let SZ := A * covMatrix μ * Aᵀ + σ ^ 2 • (1 : Matrix m m ℝ)
  have hgolden := klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ linearGaussianKernel' A σ)
    (multivariateGaussian mZ SZ)
  rw [Measure.fst_compProd, klDiv_compProd_linearGaussianKernel_eq μ hμ A hσ] at hgolden
  exact le_self_add.trans_eq hgolden.symm

/-- Finiteness of mutual information $I_P(U; Z) < \infty$ for a square-integrable input $U$
through an additive white Gaussian noise linear channel $Z = A U + \xi$ ($\sigma > 0$). -/
theorem mutualInfoRV_linearGaussian_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun U ξ P) (A : Matrix m d ℝ) :
    mutualInfoRV U (fun ω ↦ A.toEuclideanLin (U ω) + ξ ω) P ≠ ∞ := by
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  have hU_map : MemLp id 2 (P.map U) := (memLp_map_measure_iff aestronglyMeasurable_id hUm).2 hU
  have hjoint : P.map (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) =
      (P.map U) ⊗ₘ linearGaussianKernel' A σ := by
    have h := map_prod_add_linear_eq_compProd hUm hξ hind measurable_id A
    simpa only [Kernel.comap_id, id_eq] using h
  rw [mutualInfoRV_def, hjoint]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfo_compProd_linearGaussianKernel_le (P.map U) hU_map A hσ)

/-- **Unconditional Gaussian maximum-entropy capacity bound**: for any square-integrable
$\mathbb{R}^d$-valued random vector $U$ with covariance matrix $\Sigma_U = \mathrm{Cov}(U_\# P)$
and independent Gaussian noise $\xi \sim \mathcal{N}(0, \sigma^2 I_m)$ ($\sigma > 0$),
$$I_P(U; A U + \xi)_{\mathbb{R}} \le
  \frac{1}{2} \log\det\!\left(I_m + \frac{1}{\sigma^2} A \Sigma_U A^\top\right).$$ -/
theorem toReal_mutualInfoRV_linearGaussian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun U ξ P) (A : Matrix m d ℝ) :
    (mutualInfoRV U (fun ω ↦ A.toEuclideanLin (U ω) + ξ ω) P).toReal ≤
      (1 / 2 : ℝ) * Real.log (1 + (σ ^ 2)⁻¹ • (A * covMatrix (P.map U) * Aᵀ)).det := by
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  have hU_map : MemLp id 2 (P.map U) := (memLp_map_measure_iff aestronglyMeasurable_id hUm).2 hU
  have hjoint : P.map (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) =
      (P.map U) ⊗ₘ linearGaussianKernel' A σ := by
    have h := map_prod_add_linear_eq_compProd hUm hξ hind measurable_id A
    simpa only [Kernel.comap_id, id_eq] using h
  rw [mutualInfoRV_def, hjoint]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num)
      (PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace
        ((posSemidef_mul_mul_transpose (posSemidef_covMatrix (P.map U) hU_map) A).smul
          (inv_nonneg.2 (sq_nonneg σ)))).1)
    (mutualInfo_compProd_linearGaussianKernel_le (P.map U) hU_map A hσ)

/-- **Gaussian attainment of linear-Gaussian capacity**: when the input $U$ itself has a
Gaussian law (`HasGaussianLaw U P`), the capacity bound is attained with equality:
$$I_P(U; A U + \xi)_{\mathbb{R}} =
  \frac{1}{2} \log\det\!\left(I_m + \frac{1}{\sigma^2} A \Sigma_U A^\top\right).$$ -/
theorem toReal_mutualInfoRV_linearGaussian_eq_of_hasGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU_gauss : HasGaussianLaw U P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun U ξ P) (A : Matrix m d ℝ) :
    (mutualInfoRV U (fun ω ↦ A.toEuclideanLin (U ω) + ξ ω) P).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (σ ^ 2)⁻¹ • (A * covMatrix (P.map U) * Aᵀ)).det := by
  let Z : Ω → EuclideanSpace ℝ m := fun ω ↦ A.toEuclideanLin (U ω) + ξ ω
  have hU : MemLp U 2 P := hU_gauss.memLp_two
  have hUm : AEMeasurable U P := hU_gauss.aemeasurable
  have hU_map : MemLp id 2 (P.map U) := (memLp_map_measure_iff aestronglyMeasurable_id hUm).2 hU
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have hAU_gauss : HasGaussianLaw (T ∘ U) P := hU_gauss.map T
  have hξ_gauss : HasGaussianLaw ξ P := hξ.hasGaussianLaw
  have hind_TU : IndepFun (T ∘ U) ξ P := hind.comp T.measurable measurable_id
  have hZ_gauss : HasGaussianLaw Z P := by
    have hsum : Z = (T ∘ U) + ξ := by
      funext ω
      rfl
    rw [hsum]
    exact (hind_TU.hasGaussianLaw hAU_gauss hξ_gauss).add
  have hZm : AEMeasurable Z P := hZ_gauss.aemeasurable
  let mU : EuclideanSpace ℝ d := ∫ u, u ∂(P.map U)
  let mZ : EuclideanSpace ℝ m := A.toEuclideanLin mU
  let SU : Matrix d d ℝ := covMatrix (P.map U)
  let SN : Matrix m m ℝ := σ ^ 2 • (1 : Matrix m m ℝ)
  let SZ : Matrix m m ℝ := A * SU * Aᵀ + SN
  have hSN_psd : SN.PosSemidef := by
    simpa only [Matrix.PosSemidef.one] using Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hASU_psd : (A * SU * Aᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose (posSemidef_covMatrix (P.map U) hU_map) A
  have hSZ_psd : SZ.PosSemidef := hASU_psd.add hSN_psd
  have hPZ_eq : P.map Z = multivariateGaussian mZ SZ := by
    have : IsGaussian (P.map Z) := hZ_gauss.isGaussian_map
    apply IsGaussian.ext
    · simp only [id_eq]
      have hLHS : ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
        integral_map hZm aestronglyMeasurable_id
      rw [hLHS, integral_id_multivariateGaussian]
      have hT_int : Integrable (fun ω ↦ A.toEuclideanLin (U ω)) P := hAU_gauss.integrable
      rw [integral_add hT_int hξ_gauss.integrable]
      have hlin_int : ∫ ω, A.toEuclideanLin (U ω) ∂P = A.toEuclideanLin (∫ ω, U ω ∂P) :=
        T.integral_comp_comm hU_gauss.integrable
      have hξ_mean : ∫ ω, ξ ω ∂P = 0 := by
        have hmap : ∫ u, u ∂(P.map ξ) = ∫ ω, ξ ω ∂P :=
          integral_map hξ.aemeasurable aestronglyMeasurable_id
        rw [← hmap, hξ.map_eq, integral_id_multivariateGaussian]
      have hmU_eq : ∫ ω, U ω ∂P = mU :=
        (integral_map hUm aestronglyMeasurable_id).symm
      rw [hlin_int, hξ_mean, add_zero, hmU_eq]
    · ext x y
      have hPZ_mem : MemLp id 2 (P.map Z) :=
        (memLp_map_measure_iff aestronglyMeasurable_id hZm).2 hZ_gauss.memLp_two
      rw [covarianceBilin_multivariateGaussian hSZ_psd,
        covarianceBilin_apply_eq_cov hPZ_mem]
      have hx_fun : (fun z : EuclideanSpace ℝ m ↦ ⟪x, z⟫) ∘ Z =
          (fun ω ↦ ⟪x, A.toEuclideanLin (U ω)⟫) + (fun ω ↦ ⟪x, ξ ω⟫) := by
        funext ω
        simp [Z, inner_add_right]
      have hy_fun : (fun z : EuclideanSpace ℝ m ↦ ⟪y, z⟫) ∘ Z =
          (fun ω ↦ ⟪y, A.toEuclideanLin (U ω)⟫) + (fun ω ↦ ⟪y, ξ ω⟫) := by
        funext ω
        simp [Z, inner_add_right]
      rw [covariance_map (by fun_prop) (by fun_prop) hZm, hx_fun, hy_fun]
      have hUx : MemLp (fun ω ↦ ⟪x, A.toEuclideanLin (U ω)⟫) 2 P :=
        (innerSL ℝ x).comp_memLp' hAU_gauss.memLp_two
      have hUy : MemLp (fun ω ↦ ⟪y, A.toEuclideanLin (U ω)⟫) 2 P :=
        (innerSL ℝ y).comp_memLp' hAU_gauss.memLp_two
      have hξx : MemLp (fun ω ↦ ⟪x, ξ ω⟫) 2 P :=
        (innerSL ℝ x).comp_memLp' hξ_gauss.memLp_two
      have hξy : MemLp (fun ω ↦ ⟪y, ξ ω⟫) 2 P :=
        (innerSL ℝ y).comp_memLp' hξ_gauss.memLp_two
      rw [covariance_add_left hUx hξx (hUy.add hξy),
        covariance_add_right hUx hUy hξy,
        covariance_add_right hξx hUy hξy]
      have hc1 : cov[fun ω ↦ ⟪x, A.toEuclideanLin (U ω)⟫, fun ω ↦ ⟪y, ξ ω⟫; P] = 0 := by
        let fx : EuclideanSpace ℝ d → ℝ := fun u ↦ ⟪x, A.toEuclideanLin u⟫
        let gy : EuclideanSpace ℝ m → ℝ := fun e ↦ ⟪y, e⟫
        have hfx_m : Measurable fx :=
          (innerSL ℝ x).continuous.measurable.comp T.continuous.measurable
        have hgy_m : Measurable gy := (innerSL ℝ y).continuous.measurable
        have hUx' : MemLp (fx ∘ U) 2 P := hUx
        have hξy' : MemLp (gy ∘ ξ) 2 P := hξy
        exact (hind.comp hfx_m hgy_m).covariance_eq_zero hUx' hξy'
      have hc2 : cov[fun ω ↦ ⟪x, ξ ω⟫, fun ω ↦ ⟪y, A.toEuclideanLin (U ω)⟫; P] = 0 := by
        let fx : EuclideanSpace ℝ m → ℝ := fun e ↦ ⟪x, e⟫
        let gy : EuclideanSpace ℝ d → ℝ := fun u ↦ ⟪y, A.toEuclideanLin u⟫
        have hfx_m : Measurable fx := (innerSL ℝ x).continuous.measurable
        have hgy_m : Measurable gy :=
          (innerSL ℝ y).continuous.measurable.comp T.continuous.measurable
        have hξx' : MemLp (fx ∘ ξ) 2 P := hξx
        have hUy' : MemLp (gy ∘ U) 2 P := hUy
        exact (hind.symm.comp hfx_m hgy_m).covariance_eq_zero hξx' hUy'
      rw [hc1, hc2, add_zero, zero_add]
      have hterm1 : cov[fun ω ↦ ⟪x, A.toEuclideanLin (U ω)⟫,
          fun ω ↦ ⟪y, A.toEuclideanLin (U ω)⟫; P] =
          ⟪x, (A * SU * Aᵀ).toEuclideanLin y⟫ := by
        have hTU_mem : MemLp id 2 ((P.map U).map T) :=
          (memLp_map_measure_iff aestronglyMeasurable_id
            T.continuous.measurable.aemeasurable).2 (hU_map.continuousLinearMap_comp T)
        have hmap1 : cov[fun ω ↦ ⟪x, A.toEuclideanLin (U ω)⟫,
            fun ω ↦ ⟪y, A.toEuclideanLin (U ω)⟫; P] =
            covarianceBilin ((P.map U).map T) x y := by
          rw [covarianceBilin_apply_eq_cov hTU_mem,
            AEMeasurable.map_map_of_aemeasurable T.continuous.measurable.aemeasurable hUm]
          exact (covariance_map
            (X := fun u : EuclideanSpace ℝ m ↦ ⟪x, u⟫)
            (Y := fun u : EuclideanSpace ℝ m ↦ ⟪y, u⟫)
            (innerSL ℝ x).continuous.aestronglyMeasurable
            (innerSL ℝ y).continuous.aestronglyMeasurable
            (T.continuous.measurable.comp_aemeasurable hUm)).symm
        rw [hmap1, covarianceBilin_map hU_map T x y, covarianceBilin_eq_covMatrix (P.map U) hU_map]
        have hadj : ∀ z : EuclideanSpace ℝ m, T.adjoint z = Aᵀ.toEuclideanLin z := by
          intro z
          apply ext_inner_left ℝ
          intro w
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪A.toEuclideanLin w, z⟫ = ⟪w, Aᵀ.toEuclideanLin z⟫
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [hadj x, hadj y]
        have hadj_x : ⟪Aᵀ.toEuclideanLin x, SU.toEuclideanLin (Aᵀ.toEuclideanLin y)⟫ =
            ⟪x, A.toEuclideanLin (SU.toEuclideanLin (Aᵀ.toEuclideanLin y))⟫ := by
          have h := LinearMap.adjoint_inner_right A.toEuclideanLin
            (SU.toEuclideanLin (Aᵀ.toEuclideanLin y)) x
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial] at h
          rw [real_inner_comm, h, real_inner_comm]
        rw [hadj_x]
        congr 1
        simp [Matrix.toEuclideanLin]
      have hterm2 : cov[fun ω ↦ ⟪x, ξ ω⟫, fun ω ↦ ⟪y, ξ ω⟫; P] =
          ⟪x, SN.toEuclideanLin y⟫ := by
        have hξ_mem : MemLp id 2 (P.map ξ) :=
          (memLp_map_measure_iff aestronglyMeasurable_id hξ.aemeasurable).2 hξ_gauss.memLp_two
        have hmap2 : cov[fun ω ↦ ⟪x, ξ ω⟫, fun ω ↦ ⟪y, ξ ω⟫; P] =
            covarianceBilin (P.map ξ) x y := by
          rw [covarianceBilin_apply_eq_cov hξ_mem]
          exact (covariance_map
            (X := fun u : EuclideanSpace ℝ m ↦ ⟪x, u⟫)
            (Y := fun u : EuclideanSpace ℝ m ↦ ⟪y, u⟫)
            (innerSL ℝ x).continuous.aestronglyMeasurable
            (innerSL ℝ y).continuous.aestronglyMeasurable
            hξ.aemeasurable).symm
        rw [hmap2, hξ.map_eq, covarianceBilin_multivariateGaussian hSN_psd, PiLp.inner_apply]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
      have hSZ_inner : ⟪x, SZ.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ SZ *ᵥ y.ofLp := by
        rw [PiLp.inner_apply]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
      have hSZ_lin : SZ.toEuclideanLin y =
          (A * SU * Aᵀ).toEuclideanLin y + SN.toEuclideanLin y := by
        simp [SZ, Matrix.toEuclideanLin]
      rw [hterm1, hterm2, ← hSZ_inner, hSZ_lin, inner_add_right]
  have hjoint : P.map (fun ω ↦ (U ω, Z ω)) =
      (P.map U) ⊗ₘ linearGaussianKernel' A σ := by
    have h := map_prod_add_linear_eq_compProd hUm hξ hind measurable_id A
    simpa only [Kernel.comap_id, id_eq] using h
  have hgolden := klDiv_fst_prod_eq_mutualInfo_add ((P.map U) ⊗ₘ linearGaussianKernel' A σ)
    (multivariateGaussian mZ SZ)
  have hsnd_eq : ((P.map U) ⊗ₘ linearGaussianKernel' A σ).snd = multivariateGaussian mZ SZ := by
    rw [← hjoint, Measure.snd_map_prodMk₀ hUm hZm, hPZ_eq]
  rw [Measure.fst_compProd, hsnd_eq, klDiv_self, add_zero,
    klDiv_compProd_linearGaussianKernel_eq (P.map U) hU_map A hσ] at hgolden
  rw [mutualInfoRV_def]
  change (mutualInfo (P.map fun ω ↦ (U ω, Z ω))).toReal = _
  rw [hjoint, ← hgolden, ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num)
    (PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace
      ((posSemidef_mul_mul_transpose (posSemidef_covMatrix (P.map U) hU_map) A).smul
        (inv_nonneg.2 (sq_nonneg σ)))).1

end LinearGaussianChannel

/-! ### Conditional linear-Gaussian channel capacity upper bound -/

section ExpectedCondCov

variable {d : Type*} [Fintype d]

/-- The expected conditional covariance matrix $\overline{\Sigma}_{U \mid W} =
\mathbb{E}[\mathrm{Cov}_P(U \mid W)]$ of a random vector $U : \Omega \to \mathbb{R}^d$ given
$W : \Omega \to \gamma$, defined entrywise via the regular conditional distribution
`condDistrib U W P`. -/
def expectedCondCov {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (U : Ω → EuclideanSpace ℝ d) (W : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    Matrix d d ℝ :=
  fun i j ↦ ∫ w, covMatrix (condDistrib U W P w) i j ∂(P.map W)

/-- Entrywise integral formula for `expectedCondCov`. -/
theorem expectedCondCov_apply {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (U : Ω → EuclideanSpace ℝ d) (W : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] (i j : d) :
    expectedCondCov U W P i j = ∫ w, covMatrix (condDistrib U W P w) i j ∂(P.map W) := by
  rfl

private lemma toEuclideanLin_single_inner [DecidableEq d] (M : Matrix d d ℝ) (a b : d) :
    ⟪M.toEuclideanLin (EuclideanSpace.single b (1 : ℝ)),
      (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ d)⟫ = M a b := by
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, PiLp.ofLp_single, Pi.single_apply]

private lemma abs_entry_le_trace_of_posSemidef {M : Matrix d d ℝ}
    (hM : M.PosSemidef) (i j : d) :
    |M i j| ≤ M.trace := by
  classical
  have hpos_lin : M.toEuclideanLin.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hM
  have hdiag : ∀ k : d, 0 ≤ M k k := by
    intro k
    have hk := hpos_lin.inner_nonneg_left (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ d)
    rwa [toEuclideanLin_single_inner M k k] at hk
  have hii : M i i ≤ M.trace :=
    Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i)
  have hjj : M j j ≤ M.trace :=
    Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ j)
  have hsym : M j i = M i j := by
    simpa using hM.isHermitian.apply i j
  have h1 : 0 ≤ M i i + M j j + 2 * M i j := by
    let ei : EuclideanSpace ℝ d := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ d := EuclideanSpace.single j (1 : ℝ)
    have hv := hpos_lin.inner_nonneg_left (ei + ej)
    have hcalc : ⟪M.toEuclideanLin (ei + ej), ei + ej⟫ = M i i + M j j + 2 * M i j := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]
      dsimp only [ei, ej]
      rw [toEuclideanLin_single_inner M i i, toEuclideanLin_single_inner M j i,
        toEuclideanLin_single_inner M i j, toEuclideanLin_single_inner M j j, hsym]
      ring
    linarith
  have h2 : 0 ≤ M i i + M j j - 2 * M i j := by
    let ei : EuclideanSpace ℝ d := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ d := EuclideanSpace.single j (1 : ℝ)
    have hv := hpos_lin.inner_nonneg_left (ei - ej)
    have hcalc : ⟪M.toEuclideanLin (ei - ej), ei - ej⟫ = M i i + M j j - 2 * M i j := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
      dsimp only [ei, ej]
      rw [toEuclideanLin_single_inner M i i, toEuclideanLin_single_inner M j i,
        toEuclideanLin_single_inner M i j, toEuclideanLin_single_inner M j j, hsym]
      ring
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma ae_memLp_and_integrable_covMatrix_condDistrib {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {W : Ω → γ} (hW : AEMeasurable W P) :
    (∀ᵐ w ∂(P.map W), MemLp id 2 (condDistrib U W P w)) ∧
      (∀ i j : d, Integrable (fun w ↦ covMatrix (condDistrib U W P w) i j) (P.map W)) := by
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  let f : γ × EuclideanSpace ℝ d → ℝ := fun p ↦ ‖p.2‖ ^ 2
  have hf_meas : StronglyMeasurable f := by fun_prop
  have hf_int_P : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  have hf_int : Integrable f (P.map fun ω ↦ (W ω, U ω)) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable (hW.prodMk hUm)).2 hf_int_P
  obtain ⟨hae_int, hint_norm⟩ :=
    (hf_meas.aestronglyMeasurable.ae_integrable_condDistrib_map_iff hW hUm).2 hf_int
  have hae_mem : ∀ᵐ w ∂(P.map W), MemLp id 2 (condDistrib U W P w) := by
    filter_upwards [hae_int] with w hw
    exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hw
  refine ⟨hae_mem, fun i j ↦ ?_⟩
  have hsm_ij : StronglyMeasurable
      (fun w ↦ ∫ u : EuclideanSpace ℝ d, u i * u j ∂condDistrib U W P w) :=
    (by fun_prop :
      StronglyMeasurable (fun p : γ × EuclideanSpace ℝ d ↦ p.2 i * p.2 j)).integral_condDistrib
  have hsm_i : StronglyMeasurable
      (fun w ↦ ∫ u : EuclideanSpace ℝ d, u i ∂condDistrib U W P w) :=
    (by fun_prop :
      StronglyMeasurable (fun p : γ × EuclideanSpace ℝ d ↦ p.2 i)).integral_condDistrib
  have hsm_j : StronglyMeasurable
      (fun w ↦ ∫ u : EuclideanSpace ℝ d, u j ∂condDistrib U W P w) :=
    (by fun_prop :
      StronglyMeasurable (fun p : γ × EuclideanSpace ℝ d ↦ p.2 j)).integral_condDistrib
  let g : γ → ℝ := fun w ↦ (∫ u : EuclideanSpace ℝ d, u i * u j ∂condDistrib U W P w) -
    (∫ u : EuclideanSpace ℝ d, u i ∂condDistrib U W P w) *
      (∫ u : EuclideanSpace ℝ d, u j ∂condDistrib U W P w)
  have hsm_g : StronglyMeasurable g := hsm_ij.sub (hsm_i.mul hsm_j)
  have hae_g : g =ᵐ[P.map W] fun w ↦ covMatrix (condDistrib U W P w) i j := by
    filter_upwards [hae_mem] with w hw
    have hcoord : ∀ k : d, MemLp (fun z : EuclideanSpace ℝ d ↦ z k) 2 (condDistrib U W P w) :=
      fun k ↦ by
        simpa only [id_eq, EuclideanSpace.coe_proj] using
          hw.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    dsimp only [g]
    rw [covMatrix_apply, covariance_eq_sub (hcoord i) (hcoord j)]
    rfl
  have haesm_cov : AEStronglyMeasurable (fun w ↦ covMatrix (condDistrib U W P w) i j) (P.map W) :=
    hsm_g.aestronglyMeasurable.congr hae_g
  have hint_sq : Integrable (fun w ↦ ∫ u : EuclideanSpace ℝ d, ‖u‖ ^ 2 ∂condDistrib U W P w)
      (P.map W) := by
    refine hint_norm.congr ?_
    filter_upwards with w
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp [f]
  refine hint_sq.mono' haesm_cov ?_
  filter_upwards [hae_mem] with w hw
  classical
  have hpsd := posSemidef_covMatrix (condDistrib U W P w) hw
  have hbound := abs_entry_le_trace_of_posSemidef hpsd i j
  have h2m := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (condDistrib U W P w) hw 0
  simp only [sub_zero] at h2m
  have htr_le : (covMatrix (condDistrib U W P w)).trace ≤
      ∫ u : EuclideanSpace ℝ d, ‖u‖ ^ 2 ∂condDistrib U W P w := by
    linarith [sq_nonneg ‖∫ u : EuclideanSpace ℝ d, u ∂condDistrib U W P w‖]
  rw [Real.norm_eq_abs]
  exact hbound.trans htr_le

/-- The expected conditional covariance matrix $\overline{\Sigma}_{U \mid W}$ of a
square-integrable random vector $U$ is positive semidefinite. -/
theorem posSemidef_expectedCondCov {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {W : Ω → γ} (hW : AEMeasurable W P) :
    (expectedCondCov U W P).PosSemidef := by
  obtain ⟨hae_mem, hint_cov⟩ := ae_memLp_and_integrable_covMatrix_condDistrib hU hW
  have hherm : (expectedCondCov U W P).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp only [Matrix.transpose_apply, expectedCondCov]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    exact covMatrix_apply_comm (condDistrib U W P w) j i
  refine ⟨hherm, fun x ↦ ?_⟩
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * expectedCondCov U W P i j * xj) =
      ∫ w, (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * covMatrix (condDistrib U W P w) i j * xj) ∂(P.map W) := by
    simp only [Finsupp.sum, expectedCondCov]
    have hpull : (∑ i ∈ x.support, ∑ j ∈ x.support,
        star (x i) * (∫ w, covMatrix (condDistrib U W P w) i j ∂(P.map W)) * x j) =
        ∑ i ∈ x.support, ∑ j ∈ x.support,
          ∫ w, star (x i) * covMatrix (condDistrib U W P w) i j * x j ∂(P.map W) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
    rw [hpull]
    have hint_inner : ∀ i ∈ x.support, ∀ j ∈ x.support,
        Integrable (fun w ↦ star (x i) * covMatrix (condDistrib U W P w) i j * x j) (P.map W) := by
      intro i _ j _
      simpa only [mul_assoc] using ((hint_cov i j).mul_const (x j)).const_mul (star (x i))
    have hint_outer : ∀ i ∈ x.support,
        Integrable (fun w ↦ ∑ j ∈ x.support,
          star (x i) * covMatrix (condDistrib U W P w) i j * x j) (P.map W) :=
      fun i hi ↦ integrable_finsetSum x.support (hint_inner i hi)
    have hstep1 : (∑ i ∈ x.support, ∑ j ∈ x.support,
        ∫ w, star (x i) * covMatrix (condDistrib U W P w) i j * x j ∂(P.map W)) =
        ∑ i ∈ x.support,
          ∫ w, ∑ j ∈ x.support, star (x i) * covMatrix (condDistrib U W P w) i j * x j
            ∂(P.map W) :=
      Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum x.support (hint_inner i hi)).symm
    rw [hstep1, ← integral_finsetSum x.support hint_outer]
  rw [hquad]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae_mem] with w hw
  exact (posSemidef_covMatrix (condDistrib U W P w) hw).2 x

end ExpectedCondCov

section CondLinearGaussianChannel

variable {d m : Type*} [Fintype d] [Fintype m] [DecidableEq d] [DecidableEq m]

private lemma condDistrib_prod_add_linear {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : AEMeasurable U P)
    {W : Ω → γ} (hW : AEMeasurable W P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ}
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun (fun ω ↦ (U ω, W ω)) ξ P) (A : Matrix m d ℝ) :
    condDistrib (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) W P =ᵐ[P.map W]
      fun w ↦ (condDistrib U W P w) ⊗ₘ linearGaussianKernel' A σ := by
  let Z : Ω → EuclideanSpace ℝ m := fun ω ↦ A.toEuclideanLin (U ω) + ξ ω
  have hAU : AEMeasurable (fun ω ↦ A.toEuclideanLin (U ω)) P :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable hU
  have hZ : AEMeasurable Z P := hAU.add hξ.aemeasurable
  let κU : Kernel γ (EuclideanSpace ℝ d) := condDistrib U W P
  let η : Kernel (γ × EuclideanSpace ℝ d) (EuclideanSpace ℝ m) :=
    (linearGaussianKernel' A σ).comap Prod.snd measurable_snd
  let κUZ : Kernel γ (EuclideanSpace ℝ d × EuclideanSpace ℝ m) := κU ⊗ₖ η
  have hκUZ_apply : ∀ w : γ, κUZ w = (κU w) ⊗ₘ linearGaussianKernel' A σ := by
    intro w
    ext t ht
    rw [Kernel.compProd_apply ht, Measure.compProd_apply ht]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.comap_apply]
  have hjoint_WU : P.map (fun ω ↦ (W ω, U ω)) = (P.map W) ⊗ₘ κU :=
    (compProd_map_condDistrib hW hU).symm
  have hind_WU : IndepFun (fun ω ↦ (W ω, U ω)) ξ P := by
    have hswap : (fun ω ↦ (W ω, U ω)) = Prod.swap ∘ (fun ω ↦ (U ω, W ω)) := rfl
    rw [hswap]
    exact hind.comp measurable_swap measurable_id
  have hjoint_WUZ : P.map (fun ω ↦ ((W ω, U ω), Z ω)) =
      (P.map (fun ω ↦ (W ω, U ω))) ⊗ₘ η :=
    map_prod_add_linear_eq_compProd (hW.prodMk hU) hξ hind_WU measurable_snd A
  have hcomp : P.map (fun ω ↦ (W ω, (U ω, Z ω))) = (P.map W) ⊗ₘ κUZ := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    let E : Set ((γ × EuclideanSpace ℝ d) × EuclideanSpace ℝ m) :=
      {q | q.1.1 ∈ s ∧ (q.1.2, q.2) ∈ t}
    have hE_meas : MeasurableSet E :=
      (hs.preimage (measurable_fst.comp measurable_fst)).inter
        (ht.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpre_E : (fun ω ↦ (W ω, (U ω, Z ω))) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ ((W ω, U ω), Z ω)) ⁻¹' E := rfl
    rw [Measure.map_apply_of_aemeasurable (hW.prodMk (hU.prodMk hZ)) (hs.prod ht), hpre_E,
      ← Measure.map_apply_of_aemeasurable ((hW.prodMk hU).prodMk hZ) hE_meas,
      hjoint_WUZ, Measure.compProd_apply hE_meas, hjoint_WU,
      Measure.compProd_apply_prod hs ht]
    have hs_fst : MeasurableSet (Prod.fst ⁻¹' s : Set (γ × EuclideanSpace ℝ d)) :=
      hs.preimage measurable_fst
    let f : γ × EuclideanSpace ℝ d → ℝ≥0∞ :=
      (Prod.fst ⁻¹' s).indicator
        (fun p ↦ linearGaussianKernel' A σ p.2 (Prod.mk p.2 ⁻¹' t))
    have hf_meas : Measurable f :=
      ((Kernel.measurable_kernel_prodMk_left ht).comp measurable_snd).indicator hs_fst
    have hstep1 : (fun p : γ × EuclideanSpace ℝ d ↦
        η p (Prod.mk p ⁻¹' E)) = f := by
      funext p
      rw [Kernel.comap_apply]
      dsimp only [f]
      by_cases hp : p.1 ∈ s
      · rw [Set.indicator_of_mem (s := Prod.fst ⁻¹' s) hp]
        have hsec : Prod.mk p ⁻¹' E = Prod.mk p.2 ⁻¹' t := by
          ext z
          simp [E, hp]
        rw [hsec]
      · rw [Set.indicator_of_notMem (s := Prod.fst ⁻¹' s) hp]
        have hsec : Prod.mk p ⁻¹' E = ∅ := by
          ext z
          simp [E, hp]
        rw [hsec, measure_empty]
    rw [hstep1, Measure.lintegral_compProd hf_meas]
    have hstep2 : (fun w : γ ↦ ∫⁻ u, f (w, u) ∂κU w) =
        s.indicator (fun w ↦ κUZ w t) := by
      funext w
      by_cases hw : w ∈ s
      · rw [Set.indicator_of_mem hw, hκUZ_apply w, Measure.compProd_apply ht]
        refine lintegral_congr fun u ↦ ?_
        dsimp only [f]
        rw [Set.indicator_of_mem (s := Prod.fst ⁻¹' s) hw]
      · rw [Set.indicator_of_notMem hw]
        have h0 : (fun u ↦ f (w, u)) = fun _ ↦ 0 := by
          funext u
          dsimp only [f]
          rw [Set.indicator_of_notMem (s := Prod.fst ⁻¹' s) hw]
        rw [h0, lintegral_zero]
    rw [hstep2, lintegral_indicator hs]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hW (hU.prodMk hZ) hcomp
  filter_upwards [hae] with w hw
  change (condDistrib (fun ω ↦ (U ω, Z ω)) W P) w = _
  rw [hw, hκUZ_apply w]

omit [DecidableEq d] in
private lemma integrable_half_log_one_add_condCov {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {W : Ω → γ} (hW : AEMeasurable W P)
    (σ : ℝ) (A : Matrix m d ℝ) :
    let B : γ → Matrix m m ℝ := fun w ↦
      (σ ^ 2)⁻¹ • (A * covMatrix (condDistrib U W P w) * Aᵀ)
    (∀ i j : m, Integrable (fun w ↦ B w i j) (P.map W)) ∧
      Integrable (fun w ↦ (1 / 2 : ℝ) * Real.log (1 + B w).det) (P.map W) ∧
      (∀ᵐ w ∂(P.map W), 0 ≤ (1 / 2 : ℝ) * Real.log (1 + B w).det) := by
  intro B
  obtain ⟨hae_mem, hint_cov⟩ := ae_memLp_and_integrable_covMatrix_condDistrib hU hW
  have hint_B : ∀ i j : m, Integrable (fun w ↦ B w i j) (P.map W) := by
    intro i j
    have hij_eq : (fun w ↦ B w i j) =
        fun w ↦ ∑ r : d, ∑ c : d,
          (σ ^ 2)⁻¹ * (A i r * A j c * covMatrix (condDistrib U W P w) r c) := by
      funext w
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hij_eq]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦ by
      simpa only [mul_assoc] using (hint_cov r c).const_mul ((σ ^ 2)⁻¹ * (A i r * A j c))
  have hint_tr : Integrable (fun w ↦ (1 / 2 : ℝ) * (B w).trace) (P.map W) :=
    (integrable_finsetSum _ fun i _ ↦ hint_B i i).const_mul (1 / 2 : ℝ)
  have hB_aem : AEMeasurable B (P.map W) :=
    aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦
      (hint_B i j).aestronglyMeasurable.aemeasurable
  have haesm_log : AEStronglyMeasurable (fun w ↦ (1 / 2 : ℝ) * Real.log (1 + B w).det)
      (P.map W) :=
    ((measurable_const.mul (Real.measurable_log.comp
      (continuous_const.add continuous_id).matrix_det.measurable)).comp_aemeasurable
      hB_aem).aestronglyMeasurable
  have hint_log : Integrable (fun w ↦ (1 / 2 : ℝ) * Real.log (1 + B w).det) (P.map W) := by
    refine hint_tr.mono' haesm_log ?_
    filter_upwards [hae_mem] with w hw
    have hB_psd : (B w).PosSemidef :=
      (posSemidef_mul_mul_transpose (posSemidef_covMatrix (condDistrib U W P w) hw) A).smul
        (inv_nonneg.2 (sq_nonneg σ))
    obtain ⟨h0, htr⟩ := PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace hB_psd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) h0)]
    exact mul_le_mul_of_nonneg_left htr (by norm_num)
  have hae_nonneg : ∀ᵐ w ∂(P.map W), 0 ≤ (1 / 2 : ℝ) * Real.log (1 + B w).det := by
    filter_upwards [hae_mem] with w hw
    have hB_psd : (B w).PosSemidef :=
      (posSemidef_mul_mul_transpose (posSemidef_covMatrix (condDistrib U W P w) hw) A).smul
        (inv_nonneg.2 (sq_nonneg σ))
    exact mul_nonneg (by norm_num)
      (PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace hB_psd).1
  exact ⟨hint_B, hint_log, hae_nonneg⟩

/-- Finiteness of conditional mutual information $I_P(U; Z \mid W) < \infty$ for a
square-integrable input $U$ through an additive white Gaussian noise linear channel
$Z = A U + \xi$ ($\sigma > 0$, $\xi$ independent of $(U, W)$). -/
theorem condMutualInfoRV_linearGaussian_ne_top {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {W : Ω → γ} (hW : AEMeasurable W P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun (fun ω ↦ (U ω, W ω)) ξ P) (A : Matrix m d ℝ) :
    condMutualInfoRV U (fun ω ↦ A.toEuclideanLin (U ω) + ξ ω) W P ≠ ∞ := by
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  obtain ⟨hae_mem, _⟩ := ae_memLp_and_integrable_covMatrix_condDistrib hU hW
  have hae_cd := condDistrib_prod_add_linear hUm hW hξ hind A
  let B : γ → Matrix m m ℝ := fun w ↦
    (σ ^ 2)⁻¹ • (A * covMatrix (condDistrib U W P w) * Aᵀ)
  have hae_le : (fun w ↦ mutualInfo (condDistrib
      (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) W P w)) ≤ᵐ[P.map W]
      fun w ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + B w).det) := by
    filter_upwards [hae_mem, hae_cd] with w hw_mem hw_cd
    rw [hw_cd]
    exact mutualInfo_compProd_linearGaussianKernel_le (condDistrib U W P w) hw_mem A hσ
  obtain ⟨_, hint_log, hae_nonneg⟩ := integrable_half_log_one_add_condCov hU hW σ A
  rw [condMutualInfoRV_eq_lintegral_condDistrib hUm (by fun_prop) hW]
  have hfin_int : ∫⁻ w, ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + B w).det) ∂(P.map W) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_log hae_nonneg]
    exact ENNReal.ofReal_lt_top
  exact ((lintegral_mono_ae hae_le).trans_lt hfin_int).ne

/-- **Conditional linear-Gaussian channel capacity upper bound**: for any square-integrable
$\mathbb{R}^d$-valued random vector $U$, measurable conditioning variable $W : \Omega \to \gamma$,
and independent Gaussian noise $\xi \sim \mathcal{N}(0, \sigma^2 I_m)$ ($\sigma > 0$, independent
of $(U, W)$),
$$I_P(U; A U + \xi \mid W)_{\mathbb{R}} \le
  \frac{1}{2} \log\det\!\left(I_m +
    \frac{1}{\sigma^2} A \overline{\Sigma}_{U \mid W} A^\top\right),$$
where $\overline{\Sigma}_{U \mid W} = \mathbb{E}[\mathrm{Cov}_P(U \mid W)]$. -/
theorem toReal_condMutualInfoRV_linearGaussian_le {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ d} (hU : MemLp U 2 P)
    {W : Ω → γ} (hW : AEMeasurable W P)
    {ξ : Ω → EuclideanSpace ℝ m} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasLaw ξ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix m m ℝ))) P)
    (hind : IndepFun (fun ω ↦ (U ω, W ω)) ξ P) (A : Matrix m d ℝ) :
    (condMutualInfoRV U (fun ω ↦ A.toEuclideanLin (U ω) + ξ ω) W P).toReal ≤
      (1 / 2 : ℝ) * Real.log
        (1 + (σ ^ 2)⁻¹ • (A * expectedCondCov U W P * Aᵀ)).det := by
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  obtain ⟨hae_mem, hint_cov⟩ := ae_memLp_and_integrable_covMatrix_condDistrib hU hW
  have hae_cd := condDistrib_prod_add_linear hUm hW hξ hind A
  let B : γ → Matrix m m ℝ := fun w ↦
    (σ ^ 2)⁻¹ • (A * covMatrix (condDistrib U W P w) * Aᵀ)
  let Bbar : Matrix m m ℝ := (σ ^ 2)⁻¹ • (A * expectedCondCov U W P * Aᵀ)
  have hBbar_psd : Bbar.PosSemidef :=
    (posSemidef_mul_mul_transpose (posSemidef_expectedCondCov hU hW) A).smul
      (inv_nonneg.2 (sq_nonneg σ))
  have h1Bbar : (1 + Bbar).PosDef := Matrix.PosDef.one.add_posSemidef hBbar_psd
  have hae_le : (fun w ↦ mutualInfo (condDistrib
      (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) W P w)) ≤ᵐ[P.map W]
      fun w ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + B w).det) := by
    filter_upwards [hae_mem, hae_cd] with w hw_mem hw_cd
    rw [hw_cd]
    exact mutualInfo_compProd_linearGaussianKernel_le (condDistrib U W P w) hw_mem A hσ
  obtain ⟨hint_B, hint_log, hae_nonneg⟩ := integrable_half_log_one_add_condCov hU hW σ A
  have hint_log_raw : Integrable (fun w ↦ Real.log (1 + B w).det) (P.map W) := by
    have h2 : (fun w ↦ Real.log (1 + B w).det) =
        fun w ↦ 2 * ((1 / 2 : ℝ) * Real.log (1 + B w).det) := by
      funext w
      ring
    rw [h2]
    exact hint_log.const_mul 2
  have hBbar_int : ∀ i j : m, ∫ w, B w i j ∂(P.map W) = Bbar i j := by
    intro i j
    have hij_eq : (fun w ↦ B w i j) =
        fun w ↦ ∑ r : d, ∑ c : d,
          (σ ^ 2)⁻¹ * (A i r * A j c * covMatrix (condDistrib U W P w) r c) := by
      funext w
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hij_eq, integral_finsetSum (f := fun r w ↦ ∑ c : d,
      (σ ^ 2)⁻¹ * (A i r * A j c * covMatrix (condDistrib U W P w) r c)) _
      fun r _ ↦ integrable_finsetSum _ fun c _ ↦ by
        simpa only [mul_assoc] using (hint_cov r c).const_mul ((σ ^ 2)⁻¹ * (A i r * A j c))]
    simp only [Bbar, expectedCondCov, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum (f := fun c w ↦
      (σ ^ 2)⁻¹ * (A i r * A j c * covMatrix (condDistrib U W P w) r c)) _
      fun c _ ↦ by
        simpa only [mul_assoc] using (hint_cov r c).const_mul ((σ ^ 2)⁻¹ * (A i r * A j c))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [integral_const_mul]
    ring
  let linTerm : γ → ℝ := fun w ↦ ((1 + Bbar)⁻¹ * (B w - Bbar)).trace
  have hlin_eq : linTerm = fun w ↦ ∑ i : m, ∑ j : m,
      (1 + Bbar)⁻¹ i j * (B w j i - Bbar j i) := by
    funext w
    simp [linTerm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hint_lin : Integrable linTerm (P.map W) := by
    rw [hlin_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hint_B j i).sub (integrable_const _)).const_mul _
  have hint_lin_zero : ∫ w, linTerm w ∂(P.map W) = 0 := by
    rw [hlin_eq]
    dsimp only
    rw [integral_finsetSum (f := fun i w ↦ ∑ j : m, (1 + Bbar)⁻¹ i j * (B w j i - Bbar j i)) _
      fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hint_B j i).sub (integrable_const _)).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum (f := fun j w ↦ (1 + Bbar)⁻¹ i j * (B w j i - Bbar j i)) _
      fun j _ ↦ ((hint_B j i).sub (integrable_const _)).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (f := fun w ↦ B w j i) (g := fun _ ↦ Bbar j i)
        (hint_B j i) (integrable_const _),
      hBbar_int j i, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hae_jensen : (fun w ↦ Real.log (1 + B w).det - Real.log (1 + Bbar).det) ≤ᵐ[P.map W]
      linTerm := by
    filter_upwards [hae_mem] with w hw
    have hB_psd : (B w).PosSemidef :=
      (posSemidef_mul_mul_transpose (posSemidef_covMatrix (condDistrib U W P w) hw) A).smul
        (inv_nonneg.2 (sq_nonneg σ))
    have h1B : (1 + B w).PosDef := Matrix.PosDef.one.add_posSemidef hB_psd
    have htan := PaperLib.Matrix.PosDef.log_det_sub_le_trace_inv_mul_sub h1Bbar h1B
    have hdiff : (1 + B w) - (1 + Bbar) = B w - Bbar := by abel
    rwa [hdiff] at htan
  have hjensen : ∫ w, Real.log (1 + B w).det ∂(P.map W) ≤ Real.log (1 + Bbar).det := by
    have hint_sub : Integrable (fun w ↦ Real.log (1 + B w).det - Real.log (1 + Bbar).det)
        (P.map W) := hint_log_raw.sub (integrable_const _)
    have hle := integral_mono_ae hint_sub hint_lin hae_jensen
    rw [integral_sub (f := fun w ↦ Real.log (1 + B w).det)
      (g := fun _ ↦ Real.log (1 + Bbar).det) hint_log_raw (integrable_const _),
      integral_const, probReal_univ, one_smul, hint_lin_zero] at hle
    linarith
  rw [condMutualInfoRV_eq_lintegral_condDistrib hUm (by fun_prop) hW]
  have hlint_le : ∫⁻ w, mutualInfo (condDistrib
      (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) W P w) ∂(P.map W) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Bbar).det) := by
    calc
      ∫⁻ w, mutualInfo (condDistrib
          (fun ω ↦ (U ω, A.toEuclideanLin (U ω) + ξ ω)) W P w) ∂(P.map W)
        ≤ ∫⁻ w, ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + B w).det) ∂(P.map W) :=
          lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (∫ w, (1 / 2 : ℝ) * Real.log (1 + B w).det ∂(P.map W)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_log hae_nonneg).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Bbar).det) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hjensen (by norm_num)
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by norm_num)
      (PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace hBbar_psd).1)
    hlint_le

end CondLinearGaussianChannel

end PaperLib.InformationTheory

namespace PaperLib.Matrix

open _root_.Matrix

section RankTraceMajorization

/-- **Rank–trace capacity majorization bound**: for any positive-semidefinite matrix
$M \in \mathbb{R}^{m \times m}$ with $\mathrm{rank}(M) \le r$ ($r \ge 1$) and
$\mathrm{tr}(M) \le \tau$ ($\tau \ge 0$),
$$\frac{1}{2} \log\det(I_m + M) \le \frac{r}{2} \log\!\left(1 + \frac{\tau}{r}\right).$$ -/
theorem PosSemidef.half_log_det_one_add_le_rank_mul_log {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) {r : ℕ} (hr : 1 ≤ r) (hrank : M.rank ≤ r)
    {τ : ℝ} (hτ : 0 ≤ τ) (htr : M.trace ≤ τ) :
    (1 / 2 : ℝ) * Real.log (1 + M).det ≤ (r / 2 : ℝ) * Real.log (1 + τ / r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hr)
  by_cases hn0 : Fintype.card m = 0
  · have : IsEmpty m := Fintype.card_eq_zero_iff.1 hn0
    have hdet1 : (1 + M).det = 1 := Matrix.det_isEmpty
    rw [hdet1, Real.log_one, mul_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_nonneg hτ hr_pos.le]))
  · have hn_pos : 0 < Fintype.card m := Nat.pos_of_ne_zero hn0
    let k : ℕ := min r (Fintype.card m)
    have hk_pos : 0 < k := lt_min (lt_of_lt_of_le Nat.zero_lt_one hr) hn_pos
    have hk_le_r : k ≤ r := min_le_left _ _
    have hk_le_n : k ≤ Fintype.card m := min_le_right _ _
    have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
    let μ : Fin (Fintype.card m) → ℝ := hM.isHermitian.eigenvalues₀
    have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ hM.eigenvalues₀_nonneg i
    have hμ_zero : ∀ i : Fin (Fintype.card m), k ≤ i.1 → μ i = 0 := by
      intro i hi
      have hri : r ≤ i.1 := by omega
      exact hM.eigenvalues₀_eq_zero_of_rank_le hrank i hri
    let S : Finset (Fin (Fintype.card m)) :=
      Finset.univ.filter (fun i : Fin (Fintype.card m) ↦ i.1 < k)
    have hS_card : S.card = k := by
      have hbij : S = Finset.image (Fin.castLE hk_le_n) Finset.univ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi
          exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.2
      rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hk_le_n),
        Finset.card_fin]
    have hlog_det : Real.log (1 + M).det = ∑ i ∈ S, Real.log (1 + μ i) := by
      rw [PosSemidef.det_one_add hM, Real.log_prod (fun i _ ↦ by linarith [hμ_nonneg i])]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
      rw [hμ_zero i hiS, add_zero, Real.log_one]
    have htr_eq : M.trace = ∑ i ∈ S, μ i := by
      rw [hM.isHermitian.trace_eq_sum_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hre : (∑ i : m, hM.isHermitian.eigenvalues i) = ∑ i : Fin (Fintype.card m), μ i := by
        symm
        exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)))
          _ _ fun i ↦ by rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]
      rw [hre]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
      exact hμ_zero i hiS
    let s : ℝ := ∑ i ∈ S, μ i
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hμ_nonneg i
    have hs_le_τ : s ≤ τ := by simpa only [s, htr_eq] using htr
    let c : ℝ := 1 + s / (k : ℝ)
    have hc_pos : 0 < c := by positivity
    have hsum_log : ∑ i ∈ S, Real.log (1 + μ i) ≤ (k : ℝ) * Real.log c := by
      have hpt : ∀ i ∈ S, Real.log (1 + μ i) ≤ Real.log c + ((1 + μ i) / c - 1) := by
        intro i _
        have h1μ : 0 < 1 + μ i := by linarith [hμ_nonneg i]
        have htan := Real.log_le_sub_one_of_pos (div_pos h1μ hc_pos)
        rw [Real.log_div h1μ.ne' hc_pos.ne'] at htan
        linarith
      calc
        ∑ i ∈ S, Real.log (1 + μ i) ≤ ∑ i ∈ S, (Real.log c + ((1 + μ i) / c - 1)) :=
          Finset.sum_le_sum hpt
        _ = (S.card : ℝ) * Real.log c + ((∑ i ∈ S, (1 + μ i)) / c - (S.card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (k : ℝ) * Real.log c := by
          rw [hS_card, Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
          have hdiv : ((k : ℝ) + s) / c = (k : ℝ) := by
            dsimp only [c]
            field_simp [hk_real_pos.ne', hc_pos.ne']
          rw [hdiv, sub_self, add_zero]
    have hlog_c_le : Real.log c ≤ Real.log (1 + τ / (k : ℝ)) := by
      refine Real.log_le_log hc_pos ?_
      dsimp only [c]
      gcongr
    have hconc : (k : ℝ) * Real.log (1 + τ / (k : ℝ)) ≤ (r : ℝ) * Real.log (1 + τ / (r : ℝ)) := by
      let x : ℝ := 1 + τ / (k : ℝ)
      let y : ℝ := 1 + τ / (r : ℝ)
      have hx_pos : 0 < x := by positivity
      have hy_pos : 0 < y := by positivity
      have h1 : Real.log x - Real.log y ≤ x / y - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
        rwa [Real.log_div hx_pos.ne' hy_pos.ne'] at h
      have h2 : -Real.log y ≤ 1 / y - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hy_pos)
        rwa [Real.log_div one_ne_zero hy_pos.ne', Real.log_one, zero_sub] at h
      have hrk : (0 : ℝ) ≤ (r : ℝ) - (k : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hk_le_r)
      have hm1 := mul_le_mul_of_nonneg_left h1 hk_real_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hrk
      have hcomb_xy : (k : ℝ) * (x / y - 1) + ((r : ℝ) - (k : ℝ)) * (1 / y - 1) = 0 := by
        have hnum : (k : ℝ) * x + ((r : ℝ) - (k : ℝ)) = (r : ℝ) * y := by
          dsimp only [x, y]
          field_simp [hk_real_pos.ne', hr_pos.ne']
          ring
        calc
          (k : ℝ) * (x / y - 1) + ((r : ℝ) - (k : ℝ)) * (1 / y - 1)
            = ((k : ℝ) * x + ((r : ℝ) - (k : ℝ))) / y - (r : ℝ) := by ring
          _ = ((r : ℝ) * y) / y - (r : ℝ) := by rw [hnum]
          _ = 0 := by
              rw [mul_div_cancel_right₀ _ hy_pos.ne', sub_self]
      linarith
    have htotal : Real.log (1 + M).det ≤ (r : ℝ) * Real.log (1 + τ / (r : ℝ)) := by
      rw [hlog_det]
      calc
        ∑ i ∈ S, Real.log (1 + μ i) ≤ (k : ℝ) * Real.log c := hsum_log
        _ ≤ (k : ℝ) * Real.log (1 + τ / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_c_le hk_real_pos.le
        _ ≤ (r : ℝ) * Real.log (1 + τ / (r : ℝ)) := hconc
    linarith

private lemma trace_mul_mul_transpose_le_eigenvalues₀_zero {m d : Type*} [Fintype m]
    [Fintype d] [DecidableEq d] {Sφ : Matrix d d ℝ} (hS : Sφ.PosSemidef)
    (hd : 0 < Fintype.card d) (A : Matrix m d ℝ) :
    (A * Sφ * Aᵀ).trace ≤ hS.isHermitian.eigenvalues₀ ⟨0, hd⟩ * (A * Aᵀ).trace := by
  let l₀ : ℝ := hS.isHermitian.eigenvalues₀ ⟨0, hd⟩
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let w : OrthonormalBasis (Fin (Fintype.card d)) ℝ (EuclideanSpace ℝ d) :=
    hsym.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ i : Fin (Fintype.card d),
      Sφ.toEuclideanLin (w i) = (hS.isHermitian.eigenvalues₀ i : ℝ) • w i := by
    intro i
    exact hsym.apply_eigenvectorBasis finrank_euclideanSpace i
  have hdiff_psd : (l₀ • (1 : Matrix d d ℝ) - Sφ).PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff]
    refine ⟨isSymmetric_toEuclideanLin_iff.mpr
      ((Matrix.isHermitian_one.smul (star_trivial l₀)).sub hS.isHermitian), fun x ↦ ?_⟩
    have hsub : (l₀ • (1 : Matrix d d ℝ) - Sφ).toEuclideanLin x =
        (l₀ • (1 : Matrix d d ℝ)).toEuclideanLin x - Sφ.toEuclideanLin x := by
      simp [Matrix.toEuclideanLin]
    rw [RCLike.re_to_real, hsub, inner_sub_left]
    have hdiag := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis Sφ.toEuclideanLin w hw x
    rw [RCLike.re_to_real] at hdiag
    have h1 : ⟪(l₀ • (1 : Matrix d d ℝ)).toEuclideanLin x, x⟫ =
        ∑ i : Fin (Fintype.card d), l₀ * ‖w.repr x i‖ ^ 2 := by
      have hlin1 : (l₀ • (1 : Matrix d d ℝ)).toEuclideanLin x = l₀ • x := by
        simp [Matrix.toEuclideanLin]
      rw [hlin1, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        ← w.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    rw [h1, hdiag, sub_nonneg]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact hS.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.2 (Nat.zero_le i.1))
  have hconj_psd : (A * (l₀ • (1 : Matrix d d ℝ) - Sφ) * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff_psd.mul_mul_conjTranspose_same A
  have htr_nonneg : 0 ≤ (A * (l₀ • (1 : Matrix d d ℝ) - Sφ) * Aᵀ).trace :=
    hconj_psd.trace_nonneg
  have htr_expand : (A * (l₀ • (1 : Matrix d d ℝ) - Sφ) * Aᵀ).trace =
      l₀ * (A * Aᵀ).trace - (A * Sφ * Aᵀ).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  linarith

/-- **Top-eigenvalue rank–trace capacity upper bound**: for any positive-semidefinite covariance
$\Sigma_\phi \in \mathbb{R}^{d \times d}$ ($|d| > 0$), matrix $A \in \mathbb{R}^{m \times d}$ with
$\mathrm{rank}(A) \le r$ ($r \ge 1$) and $\mathrm{tr}(A A^\top) \le \kappa$ ($\kappa \ge 0$), and
noise scale $\sigma > 0$,
$$\frac{1}{2} \log\det\!\left(I_m + \frac{1}{\sigma^2} A \Sigma_\phi A^\top\right)
  \le \frac{r}{2} \log\!\left(1 + \frac{\kappa}{r \sigma^2} \lambda_1(\Sigma_\phi)\right).$$ -/
theorem PosSemidef.half_log_det_one_add_gram_le_rank_mul_log_eigenvalues₀_zero
    {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]
    {Sφ : Matrix d d ℝ} (hS : Sφ.PosSemidef) (hd : 0 < Fintype.card d)
    {A : Matrix m d ℝ} {r : ℕ} (hr : 1 ≤ r) (hrank : A.rank ≤ r)
    {κ : ℝ} (hκ : 0 ≤ κ) (htrA : (A * Aᵀ).trace ≤ κ) {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * Real.log (1 + (σ ^ 2)⁻¹ • (A * Sφ * Aᵀ)).det ≤
      (r / 2 : ℝ) * Real.log (1 + κ / (r * σ ^ 2) * hS.isHermitian.eigenvalues₀ ⟨0, hd⟩) := by
  let l₀ : ℝ := hS.isHermitian.eigenvalues₀ ⟨0, hd⟩
  have hl₀ : 0 ≤ l₀ := hS.eigenvalues₀_nonneg ⟨0, hd⟩
  let M : Matrix m m ℝ := (σ ^ 2)⁻¹ • (A * Sφ * Aᵀ)
  have hASφ : (A * Sφ * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  have hM : M.PosSemidef := hASφ.smul (inv_nonneg.2 (sq_nonneg σ))
  have hM_rank : M.rank ≤ r := by
    calc
      M.rank ≤ (A * Sφ * Aᵀ).rank := by
        dsimp only [M]
        by_cases h0 : (σ ^ 2)⁻¹ = 0
        · simp [h0]
        · exact (Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero h0)).le
      _ ≤ (A * Sφ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := hrank
  let τ : ℝ := (σ ^ 2)⁻¹ * (l₀ * κ)
  have hτ : 0 ≤ τ := by positivity
  have hM_tr : M.trace ≤ τ := by
    dsimp only [M, τ]
    rw [Matrix.trace_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg σ))
    calc
      (A * Sφ * Aᵀ).trace ≤ l₀ * (A * Aᵀ).trace :=
        trace_mul_mul_transpose_le_eigenvalues₀_zero hS hd A
      _ ≤ l₀ * κ := mul_le_mul_of_nonneg_left htrA hl₀
  have hmain := PosSemidef.half_log_det_one_add_le_rank_mul_log hM hr hM_rank hτ hM_tr
  have harg : 1 + τ / r = 1 + κ / (r * σ ^ 2) * l₀ := by
    dsimp only [τ]
    ring
  rwa [harg] at hmain

/-- **Top-$r$ sorted-eigenvalue spectral majorization bound**: for any positive-semidefinite
covariance $\Sigma_\phi \in \mathbb{R}^{d \times d}$, matrix $A \in \mathbb{R}^{m \times d}$ with
$\mathrm{rank}(A) \le r$ and $\mathrm{tr}(A A^\top) \le \kappa$ ($\kappa \ge 0$), and $\sigma > 0$,
$$\frac{1}{2} \log\det\!\left(I_m + \frac{1}{\sigma^2} A \Sigma_\phi A^\top\right)
  \le \frac{1}{2} \sum_{i=1}^{\min(r, d)}
    \log\!\left(1 + \frac{\kappa}{\sigma^2} \lambda_i(\Sigma_\phi)\right).$$ -/
theorem PosSemidef.half_log_det_one_add_gram_le_sum_eigenvalues₀
    {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]
    {Sφ : Matrix d d ℝ} (hS : Sφ.PosSemidef)
    {A : Matrix m d ℝ} {r : ℕ} (hrank : A.rank ≤ r)
    {κ : ℝ} (hκ : 0 ≤ κ) (htrA : (A * Aᵀ).trace ≤ κ) {σ : ℝ} (hσ : 0 < σ) :
    (1 / 2 : ℝ) * Real.log (1 + (σ ^ 2)⁻¹ • (A * Sφ * Aᵀ)).det ≤
      (1 / 2 : ℝ) * ∑ i : Fin (min r (Fintype.card d)),
        Real.log (1 + κ / σ ^ 2 *
          hS.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩) := by
  let c : ℝ := (σ ^ 2)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (sq_pos_of_pos hσ)
  let R : Matrix d d ℝ := CFC.sqrt Sφ
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sφ)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hRR : R * R = Sφ := CFC.sqrt_mul_sqrt_self Sφ hS.nonneg
  let M : Matrix d d ℝ := R * (Aᵀ * A) * R
  have hAtA_psd : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hM_psd : M.PosSemidef := by
    have h := hAtA_psd.mul_mul_conjTranspose_same R
    rwa [hR_herm.eq] at h
  have hdet_eq : (1 + c • (A * Sφ * Aᵀ)).det = (1 + c • M).det := by
    have h1 : (1 - (-c) • (R * (Aᵀ * A) * R)).det = (1 - (-c) • (Aᵀ * A * Sφ)).det :=
      hS.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul (Aᵀ * A) (-c)
    have h2 : (1 - (-c) • (Aᵀ * (A * Sφ))).det = (1 - (-c) • (A * Sφ * Aᵀ)).det := by
      rw [← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul, Matrix.mul_assoc]
    have h3 : Aᵀ * A * Sφ = Aᵀ * (A * Sφ) := Matrix.mul_assoc _ _ _
    have hneg_m : 1 + c • (A * Sφ * Aᵀ) = 1 - (-c) • (A * Sφ * Aᵀ) := by
      rw [neg_smul, sub_neg_eq_add]
    have hneg_d : 1 + c • M = 1 - (-c) • M := by
      rw [neg_smul, sub_neg_eq_add]
    rw [hneg_m, hneg_d]
    change (1 - (-c) • (A * Sφ * Aᵀ)).det = (1 - (-c) • (R * (Aᵀ * A) * R)).det
    rw [h1, h3, h2]
  have hM_rank : M.rank ≤ r := by
    calc
      M.rank ≤ (R * (Aᵀ * A)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Aᵀ * A).rank := Matrix.rank_mul_le_right _ _
      _ = A.rank := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.rank_conjTranspose_mul_self A
      _ ≤ r := hrank
  have hκI_sub_AtA : (κ • (1 : Matrix d d ℝ) - Aᵀ * A).PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff]
    refine ⟨isSymmetric_toEuclideanLin_iff.mpr
      ((Matrix.isHermitian_one.smul (star_trivial κ)).sub hAtA_psd.isHermitian), fun x ↦ ?_⟩
    have hsub : (κ • (1 : Matrix d d ℝ) - Aᵀ * A).toEuclideanLin x =
        (κ • (1 : Matrix d d ℝ)).toEuclideanLin x - (Aᵀ * A).toEuclideanLin x := by
      simp [Matrix.toEuclideanLin]
    rw [RCLike.re_to_real, hsub, inner_sub_left, sub_nonneg]
    have hquad_AtA : ⟪(Aᵀ * A).toEuclideanLin x, x⟫ =
        ∑ i : m, (∑ j : d, A i j * x j) ^ 2 := by
      have hadj : ⟪(Aᵀ * A).toEuclideanLin x, x⟫ = ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫ := by
        have hmul : (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      rw [hadj, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq]
    have hcs : ∑ i : m, (∑ j : d, A i j * x j) ^ 2 ≤ (A * Aᵀ).trace * ⟪x, x⟫ := by
      have htr_A : (A * Aᵀ).trace = ∑ i : m, ∑ j : d, A i j ^ 2 := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      have hx_norm : ⟪x, x⟫ = ∑ j : d, x j ^ 2 := by
        rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        simp [sq]
      rw [htr_A, hx_norm, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
    have hquad_κ : ⟪(κ • (1 : Matrix d d ℝ)).toEuclideanLin x, x⟫ = κ * ⟪x, x⟫ := by
      have hlin1 : (κ • (1 : Matrix d d ℝ)).toEuclideanLin x = κ • x := by
        simp [Matrix.toEuclideanLin]
      rw [hlin1, inner_smul_left, RCLike.conj_to_real]
    rw [hquad_AtA, hquad_κ]
    exact hcs.trans (mul_le_mul_of_nonneg_right htrA (real_inner_self_nonneg))
  have hκS_sub_M : (κ • Sφ - M).PosSemidef := by
    have hconj : (R * (κ • (1 : Matrix d d ℝ) - Aᵀ * A) * R).PosSemidef := by
      have h := hκI_sub_AtA.mul_mul_conjTranspose_same R
      rwa [hR_herm.eq] at h
    have heq : R * (κ • (1 : Matrix d d ℝ) - Aᵀ * A) * R = κ • Sφ - M := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR]
    rwa [heq] at hconj
  have hsmul_herm : (κ • Sφ).IsHermitian := hS.isHermitian.smul (star_trivial κ)
  have heig_smul : hsmul_herm.eigenvalues₀ = fun i ↦ κ * hS.isHermitian.eigenvalues₀ i := by
    let hsymS := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
    let hsymκ := isSymmetric_toEuclideanLin_iff.mpr hsmul_herm
    let w : OrthonormalBasis (Fin (Fintype.card d)) ℝ (EuclideanSpace ℝ d) :=
      hsymS.eigenvectorBasis finrank_euclideanSpace
    have hwκ : ∀ i : Fin (Fintype.card d),
        (κ • Sφ).toEuclideanLin (w i) =
          ((κ * hS.isHermitian.eigenvalues₀ i : ℝ) : ℝ) • w i := by
      intro i
      have hlin : (κ • Sφ).toEuclideanLin (w i) = κ • Sφ.toEuclideanLin (w i) := by
        simp [Matrix.toEuclideanLin]
      rw [hlin, hsymS.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul]
      rfl
    have hant : Antitone (fun i : Fin (Fintype.card d) ↦ κ * hS.isHermitian.eigenvalues₀ i) :=
      fun i j hij ↦ mul_le_mul_of_nonneg_left (hS.isHermitian.eigenvalues₀_antitone hij) hκ
    exact hsymκ.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hant hwκ
  have heig_le : ∀ i : Fin (Fintype.card d),
      hM_psd.isHermitian.eigenvalues₀ i ≤ κ * hS.isHermitian.eigenvalues₀ i := by
    intro i
    have hpos_diff := Matrix.isPositive_toEuclideanLin_iff.mpr hκS_sub_M
    have hmono := LinearMap.IsSymmetric.eigenvalue_mono
      (isSymmetric_toEuclideanLin_iff.mpr hM_psd.isHermitian)
      (isSymmetric_toEuclideanLin_iff.mpr hsmul_herm)
      finrank_euclideanSpace
      (fun x ↦ by
        have hx := hpos_diff.inner_nonneg_left x
        rw [RCLike.re_to_real, RCLike.re_to_real]
        have hsub : (κ • Sφ - M).toEuclideanLin x =
            (κ • Sφ).toEuclideanLin x - M.toEuclideanLin x := by
          simp [Matrix.toEuclideanLin]
        rw [hsub, inner_sub_left, sub_nonneg] at hx
        exact hx) i
    have hcongr := congrFun heig_smul i
    exact hmono.trans_eq hcongr
  have hcM_psd : (c • M).PosSemidef := hM_psd.smul hc_pos.le
  have hcM_rank : (c • M).rank ≤ min r (Fintype.card d) := by
    refine le_min ?_ (Matrix.rank_le_card_height (c • M))
    calc
      (c • M).rank ≤ M.rank :=
        (Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc_pos.ne')).le
      _ ≤ r := hM_rank
  let S : Finset (Fin (Fintype.card d)) :=
    Finset.univ.filter (fun i : Fin (Fintype.card d) ↦ i.1 < min r (Fintype.card d))
  have hlog_cM : Real.log (1 + c • M).det =
      ∑ i ∈ S, Real.log (1 + hcM_psd.isHermitian.eigenvalues₀ i) := by
    rw [PosSemidef.det_one_add hcM_psd,
      Real.log_prod (fun i _ ↦ by linarith [hcM_psd.eigenvalues₀_nonneg i])]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiS
    rw [hcM_psd.eigenvalues₀_eq_zero_of_rank_le hcM_rank i hiS, add_zero, Real.log_one]
  have heig_cM : hcM_psd.isHermitian.eigenvalues₀ =
      fun i ↦ c * hM_psd.isHermitian.eigenvalues₀ i := by
    let hsymM := isSymmetric_toEuclideanLin_iff.mpr hM_psd.isHermitian
    let hsymc := isSymmetric_toEuclideanLin_iff.mpr hcM_psd.isHermitian
    let w : OrthonormalBasis (Fin (Fintype.card d)) ℝ (EuclideanSpace ℝ d) :=
      hsymM.eigenvectorBasis finrank_euclideanSpace
    have hwc : ∀ i : Fin (Fintype.card d),
        (c • M).toEuclideanLin (w i) =
          ((c * hM_psd.isHermitian.eigenvalues₀ i : ℝ) : ℝ) • w i := by
      intro i
      have hlin : (c • M).toEuclideanLin (w i) = c • M.toEuclideanLin (w i) := by
        simp [Matrix.toEuclideanLin]
      rw [hlin, hsymM.apply_eigenvectorBasis finrank_euclideanSpace i, smul_smul]
      rfl
    have hant : Antitone (fun i : Fin (Fintype.card d) ↦ c * hM_psd.isHermitian.eigenvalues₀ i) :=
      fun i j hij ↦
        mul_le_mul_of_nonneg_left (hM_psd.isHermitian.eigenvalues₀_antitone hij) hc_pos.le
    exact hsymc.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hant hwc
  have hsum_le : ∑ i ∈ S, Real.log (1 + hcM_psd.isHermitian.eigenvalues₀ i) ≤
      ∑ i : Fin (min r (Fintype.card d)),
        Real.log (1 + κ / σ ^ 2 *
          hS.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩) := by
    have hS_eq : ∑ i ∈ S, Real.log (1 + hcM_psd.isHermitian.eigenvalues₀ i) =
        ∑ i : Fin (min r (Fintype.card d)),
          Real.log (1 + hcM_psd.isHermitian.eigenvalues₀
            ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩) := by
      refine Finset.sum_bij (fun (i : Fin (Fintype.card d)) (hi : i ∈ S) ↦
          (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin (min r (Fintype.card d))))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj hij
        exact Fin.ext (Fin.mk.inj hij)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      · intro _ _
        rfl
    rw [hS_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let idx : Fin (Fintype.card d) := ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩
    rw [congrFun heig_cM idx]
    refine Real.log_le_log (by linarith [mul_nonneg hc_pos.le (hM_psd.eigenvalues₀_nonneg idx)]) ?_
    have harg_eq : κ / σ ^ 2 * hS.isHermitian.eigenvalues₀ idx =
        c * (κ * hS.isHermitian.eigenvalues₀ idx) := by
      dsimp only [c]
      ring
    rw [harg_eq]
    linarith [mul_le_mul_of_nonneg_left (heig_le idx) hc_pos.le]
  rw [hdet_eq, hlog_cM]
  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)

end RankTraceMajorization

end PaperLib.Matrix
