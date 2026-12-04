module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import PaperLib.Probability.StochasticProcess.GaussianConditioning

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import PaperLib.Analysis.Matrix.SqrtPerturbation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Quantitative $L^2$ Coupling of Mean-Zero Gaussian Processes

This module constructs an explicit probability space supporting an $L^2$ coupling of two
mean-zero Gaussian processes on a compact interval `[0, T]` (`T ≥ 0`) whose positive-semidefinite
covariance kernels `K` and `K'` are uniformly close (`|K t s - K' t s| ≤ ε`) and satisfy an
incremental variance regularity bound `K t t + K s s - 2 * K t s ≤ C₀ * |t - s|`:

* **Interval coupling (`ProbabilityTheory.exists_coupling_gaussianProcess`)**:
  For `0 ≤ T`, `0 < ε`, and `0 ≤ C₀`, there exist a probability space `(Ω, P)` and measurable
  mean-zero Gaussian processes `u, u' : Set.Icc 0 T → Ω → ℝ` with covariances `K` and `K'` such that
  for every `t : Set.Icc 0 T`,
  `∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤ (6 * C₀ + 3) * Real.sqrt (T * ε) + 15 * ε`.
  When `T = 0`, both processes are built directly from a single standard Gaussian variable; when
  `0 < T`, the processes are coupled via matrix square roots `CFC.sqrt` on a uniform grid of
  step `γ = √(T * ε)` together with the Birman–Koplienko–Solomyak square-root perturbation
  bound and conditional Gaussian path extension `ProbabilityTheory.condProcessKernel`.
* **Real-line clamped extension (`ProbabilityTheory.exists_coupling_gaussianProcess_real`)**:
  Clamping `t ↦ max 0 (min T t)` extends the coupling to Gaussian processes indexed by all of `ℝ`
  matching `K` and `K'` on `Set.Icc 0 T`.
* **Sharpness lower bound**
  (`ProbabilityTheory.exists_coupling_gaussianProcess_sharpness_witness`):
  Establishes both a universal `ε` lower bound over all couplings and the failure of independent
  coupling.

## Main declarations

* `ProbabilityTheory.exists_coupling_gaussianProcess`: quantitative $L^2$ coupling of two mean-zero
  Gaussian processes on `Set.Icc 0 T`.
* `ProbabilityTheory.exists_coupling_gaussianProcess_real`: clamped real-line coupling wrapper.
* `ProbabilityTheory.exists_coupling_gaussianProcess_sharpness_witness`: universal lower bound and
  independent-coupling separation result.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

/-! ### Algebraic, matrix norm, and Gaussian coupling helpers -/

section Helpers

private lemma sq_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have h2 : (Real.sqrt a - Real.sqrt b) ^ 2 =
      |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
    rw [← sq, sq_abs]
  have h3 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [h2, ← h3]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

private lemma sq_add_three_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma l2_opNorm_sq_le_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  let F : ℝ := ∑ i : ι, ∑ j : ι, (A i j) ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hbound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt F := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ F * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i = ∑ j : ι, A i j * x.ofLp j := rfl
      rw [hi, Real.norm_eq_abs, sq_abs]
      simp_rw [Real.norm_eq_abs, sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    have hsq' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (Real.sqrt F * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF]
      exact hsq
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x),
      mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg x)]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2
      ≤ (Real.sqrt F) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = F := Real.sq_sqrt hF

private lemma l2_opNorm_le_card_mul_of_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ i j, |A i j| ≤ ε) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * ε := by
  have hsq : ‖A‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * ε) ^ 2 := by
    refine (l2_opNorm_sq_le_sum_sq A).trans ?_
    have hterm : ∀ i j : ι, (A i j) ^ 2 ≤ ε ^ 2 := fun i j ↦ by
      rw [← sq_abs (A i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    calc ∑ i : ι, ∑ j : ι, (A i j) ^ 2
        ≤ ∑ _i : ι, ∑ _j : ι, ε ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = ((Fintype.card ι : ℝ) * ε) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  nlinarith [norm_nonneg A, mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hε]

private lemma cfcSqrt_sub_mul_transpose_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (i : ι) :
    ((CFC.sqrt S - CFC.sqrt T) * (CFC.sqrt S - CFC.sqrt T)ᵀ) i i ≤ ‖S - T‖ := by
  set A : Matrix ι ι ℝ := CFC.sqrt S - CFC.sqrt T
  have h1 : (A * Aᵀ) i i ≤ ‖A * Aᵀ‖ := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (A * Aᵀ) i i
  have h2 : ‖A * Aᵀ‖ ≤ ‖A‖ ^ 2 := by
    calc ‖A * Aᵀ‖ ≤ ‖A‖ * ‖Aᵀ‖ := norm_mul_le A Aᵀ
      _ = ‖A‖ * ‖A‖ := by
          congr 1
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose A
      _ = ‖A‖ ^ 2 := (sq ‖A‖).symm
  have h3 : ‖A‖ ^ 2 ≤ ‖S - T‖ := by
    have hbks := Matrix.norm_cfcSqrt_sub_le_of_posSemidef (𝕜 := ℝ) hS hT
    have hsq := pow_le_pow_left₀ (norm_nonneg A) hbks 2
    rwa [Real.sq_sqrt (norm_nonneg (S - T))] at hsq
  exact h1.trans (h2.trans h3)

private lemma hasLaw_toLp_pi_gaussianReal (N : ℕ) :
    HasLaw (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N))
      (multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) where
  aemeasurable := (by fun_prop : Measurable (WithLp.toLp 2)).aemeasurable
  map_eq := by
    have h0 : (fun i : Fin N ↦ (0 : EuclideanSpace ℝ (Fin N)) i) = fun _ ↦ (0 : ℝ) := rfl
    simpa only [h0] using
      (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
        (0 : EuclideanSpace ℝ (Fin N))).symm

private lemma hasLaw_sqrt_mul_pi_gaussianReal {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosSemidef) :
    HasLaw (fun z : Fin N → ℝ ↦ (CFC.sqrt S).toEuclideanLin (toLp 2 z))
      (multivariateGaussian 0 S)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) where
  aemeasurable := (by fun_prop : Measurable _).aemeasurable
  map_eq := by
    have hcomp : (fun z : Fin N → ℝ ↦ (CFC.sqrt S).toEuclideanLin (toLp 2 z)) =
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (CFC.sqrt S).toEuclideanLin y + 0) ∘
          (WithLp.toLp 2) := by
      ext z i
      simp
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      (hasLaw_toLp_pi_gaussianReal N).map_eq,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (CFC.sqrt S) 0]
    have hsqrt_psd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
    have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsqrt_psd.isHermitian.eq
    have hsq : CFC.sqrt S * 1 * (CFC.sqrt S)ᵀ = S := by
      rw [Matrix.mul_one, hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    rw [hsq, map_zero, add_zero]

private lemma integral_sq_sub_of_hasLaw_multivariateGaussian {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hV : HasLaw V (multivariateGaussian 0 M) P) (u v : ι) :
    ∫ ω, ((V ω).ofLp u - (V ω).ofLp v) ^ 2 ∂P = M u u + M v v - 2 * M u v := by
  have : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hgauss : HasGaussianLaw V P := hV.hasGaussianLaw
  have hVu : HasGaussianLaw (fun ω ↦ (V ω).ofLp u) P := hgauss.map (EuclideanSpace.proj u)
  have hVv : HasGaussianLaw (fun ω ↦ (V ω).ofLp v) P := hgauss.map (EuclideanSpace.proj v)
  have hmem_u : MemLp (fun ω ↦ (V ω).ofLp u) 2 P := hVu.memLp_two
  have hmem_v : MemLp (fun ω ↦ (V ω).ofLp v) 2 P := hVv.memLp_two
  have hint_u : ∫ ω, (V ω).ofLp u ∂P = 0 := by
    have hp : (fun ω ↦ (V ω).ofLp u) = (fun x : EuclideanSpace ℝ ι ↦ x u) ∘ V := rfl
    rw [hp, hV.integral_comp (by fun_prop)]
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  have hint_v : ∫ ω, (V ω).ofLp v ∂P = 0 := by
    have hp : (fun ω ↦ (V ω).ofLp v) = (fun x : EuclideanSpace ℝ ι ↦ x v) ∘ V := rfl
    rw [hp, hV.integral_comp (by fun_prop)]
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  have hint_sub : ∫ ω, ((V ω).ofLp u - (V ω).ofLp v) ∂P = 0 := by
    rw [integral_sub hVu.integrable hVv.integrable, hint_u, hint_v, sub_zero]
  have hvar_u : Var[fun ω ↦ (V ω).ofLp u; P] = M u u := by
    have hcov := hV.covariance_fun_comp (f := fun x : EuclideanSpace ℝ ι ↦ x u)
      (g := fun x : EuclideanSpace ℝ ι ↦ x u) (by fun_prop) (by fun_prop)
    rw [← covariance_self hmem_u.aemeasurable]
    simpa [covariance_eval_multivariateGaussian hM u u] using hcov
  have hvar_v : Var[fun ω ↦ (V ω).ofLp v; P] = M v v := by
    have hcov := hV.covariance_fun_comp (f := fun x : EuclideanSpace ℝ ι ↦ x v)
      (g := fun x : EuclideanSpace ℝ ι ↦ x v) (by fun_prop) (by fun_prop)
    rw [← covariance_self hmem_v.aemeasurable]
    simpa [covariance_eval_multivariateGaussian hM v v] using hcov
  have hcov_uv : cov[fun ω ↦ (V ω).ofLp u, fun ω ↦ (V ω).ofLp v; P] = M u v := by
    have hcov := hV.covariance_fun_comp (f := fun x : EuclideanSpace ℝ ι ↦ x u)
      (g := fun x : EuclideanSpace ℝ ι ↦ x v) (by fun_prop) (by fun_prop)
    simpa [covariance_eval_multivariateGaussian hM u v] using hcov
  rw [← variance_of_integral_eq_zero (X := fun ω ↦ (V ω).ofLp u - (V ω).ofLp v)
      (hmem_u.sub hmem_v).aemeasurable hint_sub,
    variance_fun_sub hmem_u hmem_v, hvar_u, hvar_v, hcov_uv]
  ring

private lemma isMarkovKernel_comap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) [IsMarkovKernel κ] (f : α → β) (hf : Measurable f) :
    IsMarkovKernel (κ.comap f hf) :=
  ⟨fun a ↦ by simp only [Kernel.comap_apply]; infer_instance⟩

private lemma measurable_sumElim {α ι κ β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ι → β} {g : α → κ → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ Sum.elim (f a) (g a)) :=
  measurable_pi_iff.mpr (Sum.rec (fun i ↦ (measurable_pi_apply i).comp hf)
    (fun j ↦ (measurable_pi_apply j).comp hg))

private lemma hasGaussianLaw_comp_measurePreserving {Ω Ω' E : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {Q : Measure Ω'}
    [MeasurableSpace E] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {f : Ω' → E} {g : Ω → Ω'} (hf : HasGaussianLaw f Q) (hg : MeasurePreserving g P Q) :
    HasGaussianLaw (f ∘ g) P where
  aemeasurable := by
    have hf' : AEMeasurable f (Measure.map g P) := by rw [hg.map_eq]; exact hf.aemeasurable
    exact hf'.comp_aemeasurable hg.aemeasurable
  isGaussian_map := by
    have hf' : AEMeasurable f (Measure.map g P) := by rw [hg.map_eq]; exact hf.aemeasurable
    rw [← AEMeasurable.map_map_of_aemeasurable hf' hg.aemeasurable, hg.map_eq]
    exact hf.isGaussian_map

private lemma condCoupling_hasLaw_joint {T : Type*} [DecidableEq T] {N : ℕ} (gridPt : Fin N → T)
    (K : T → T → ℝ) (X : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) (hX_meas : Measurable X)
    (hX_law : (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map X =
      multivariateGaussian 0 (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j)))
    (haug : IsCovarianceKernel
      (augmentedBlockKernel K (fun i x ↦ K (gridPt i) x)
        (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j))))
    (I : Finset T) :
    let P₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ K (gridPt i) (gridPt j)
    let κ : Kernel (Fin N → ℝ) (T → ℝ) :=
      (condProcessKernel 0 K (fun i x ↦ K (gridPt i) x) S haug 0).comap
        (fun z ↦ (X z).ofLp) (by fun_prop)
    HasLaw (fun p : (Fin N → ℝ) × (T → ℝ) ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp))
      (multivariateGaussian 0
        (Matrix.of fun u v : I ⊕ Fin N ↦
          augmentedBlockKernel K (fun i x ↦ K (gridPt i) x) S
            (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)))
      (P₁ ⊗ₘ κ) := by
  classical
  intro P₁ S κ
  let κ₀ := condProcessKernel 0 K (fun i x ↦ K (gridPt i) x) S haug 0
  let M : Matrix (I ⊕ Fin N) (I ⊕ Fin N) ℝ := Matrix.of fun u v : I ⊕ Fin N ↦
    augmentedBlockKernel K (fun i x ↦ K (gridPt i) x) S
      (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)
  have hM : M.PosSemidef := posSemidef_augmentedBlockKernel haug I
  have : IsMarkovKernel κ := isMarkovKernel_comap κ₀ (fun z ↦ (X z).ofLp) (by fun_prop)
  let Φ : EuclideanSpace ℝ (I ⊕ Fin N) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ I :=
    fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)
  let Ψ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ I → EuclideanSpace ℝ (I ⊕ Fin N) :=
    fun q ↦ toLp 2 (Sum.elim q.2.ofLp q.1.ofLp)
  have hΨΦ : Ψ ∘ Φ = id := by
    ext x (i | j) <;> simp [Ψ, Φ, EuclideanSpace.sumEquivProd]
  have hΨ_meas : Measurable Ψ :=
    (MeasurableEquiv.toLp 2 (I ⊕ Fin N → ℝ)).measurable.comp
      (measurable_sumElim
        ((MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable.comp measurable_snd)
        ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurable.comp measurable_fst))
  have hΦ_meas : Measurable Φ := by fun_prop
  have hp_meas : Measurable (fun p : (Fin N → ℝ) × (T → ℝ) ↦
      toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) :=
    (MeasurableEquiv.toLp 2 (I ⊕ Fin N → ℝ)).measurable.comp
      (measurable_sumElim ((Finset.measurable_restrict I).comp measurable_snd)
        ((MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurable.comp
          (hX_meas.comp measurable_fst)))
  have hpair_eq :
      (P₁ ⊗ₘ κ).map (fun p : (Fin N → ℝ) × (T → ℝ) ↦ (X p.1, toLp 2 (I.restrict p.2))) =
        multivariateGaussian 0 S ⊗ₘ EuclideanSpace.gaussianCondKernel 0 M := by
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    have hlhs_simp :
        (P₁ ⊗ₘ κ).map (fun p : (Fin N → ℝ) × (T → ℝ) ↦ (X p.1, toLp 2 (I.restrict p.2)))
          (B ×ˢ C) =
          ∫⁻ z, (if X z ∈ B then
            EuclideanSpace.gaussianCondKernel 0 M (X z) C else 0) ∂P₁ := by
      rw [Measure.map_apply (by fun_prop) (hB.prod hC),
        Measure.compProd_apply ((hB.prod hC).preimage (by fun_prop))]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : X z ∈ B
      · have hpre :
            (Prod.mk z ⁻¹'
              ((fun p : (Fin N → ℝ) × (T → ℝ) ↦ (X p.1, toLp 2 (I.restrict p.2))) ⁻¹'
                (B ×ˢ C))) =
              (fun f : T → ℝ ↦ toLp 2 (I.restrict f)) ⁻¹' C := by
          ext f; simp [hz]
        rw [hpre, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
        simp only [κ, Kernel.comap_apply, condProcessKernel_apply]
        have hm_res :
            Measurable (fun f : T → ℝ ↦ (toLp 2 (I.restrict f) : EuclideanSpace ℝ I)) :=
          (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp (Finset.measurable_restrict I)
        rw [← Measure.map_apply hm_res hC,
          map_restrict_condProcessLaw_eq_gaussianCondKernel]
        have hm0 : (toLp 2 (Sum.elim (I.restrict (0 : T → ℝ)) (0 : Fin N → ℝ)) :
            EuclideanSpace ℝ (I ⊕ Fin N)) = 0 := by
          ext (i | j) <;> simp
        have hXof : toLp 2 (X z).ofLp = X z := by ext j; simp
        rw [hm0, hXof]
      · have hpre :
            (Prod.mk z ⁻¹'
              ((fun p : (Fin N → ℝ) × (T → ℝ) ↦ (X p.1, toLp 2 (I.restrict p.2))) ⁻¹'
                (B ×ˢ C))) = ∅ := by
          ext f; simp [hz]
        rw [hpre, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), measure_empty]
    rw [hlhs_simp]
    have hrhs_simp :
        (multivariateGaussian 0 S ⊗ₘ EuclideanSpace.gaussianCondKernel 0 M) (B ×ˢ C) =
          ∫⁻ y, (if y ∈ B then
            EuclideanSpace.gaussianCondKernel 0 M y C else 0) ∂(P₁.map X) := by
      rw [hX_law, Measure.compProd_apply (hB.prod hC)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B
      · have hs : Prod.mk y ⁻¹' (B ×ˢ C) = C := by ext w; simp [hy]
        rw [hs, ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)]
      · have hs : Prod.mk y ⁻¹' (B ×ˢ C) = ∅ := by ext w; simp [hy]
        rw [hs, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), measure_empty]
    rw [hrhs_simp, lintegral_map _ hX_meas]
    exact Measurable.ite hB (Kernel.measurable_coe _ hC) measurable_const
  have hfact :=
    EuclideanSpace.map_snd_fst_multivariateGaussian (0 : EuclideanSpace ℝ (I ⊕ Fin N)) hM
  have hS22 : M.submatrix Sum.inr Sum.inr = S := by
    ext i j
    simp [M]
  have hm2 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (I ⊕ Fin N))).2 = 0 := by
    ext i
    simp
  rw [hS22, hm2] at hfact
  have hpush : (P₁ ⊗ₘ κ).map
      (fun p : (Fin N → ℝ) × (T → ℝ) ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) =
      multivariateGaussian 0 M := by
    have hcomp :
        (fun p : (Fin N → ℝ) × (T → ℝ) ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) =
          Ψ ∘ (fun p : (Fin N → ℝ) × (T → ℝ) ↦ (X p.1, toLp 2 (I.restrict p.2))) := by
      ext p (i | j) <;> simp [Ψ]
    rw [hcomp, ← Measure.map_map hΨ_meas (by fun_prop), hpair_eq, ← hfact,
      Measure.map_map hΨ_meas hΦ_meas, hΨΦ, Measure.map_id]
  exact ⟨hp_meas.aemeasurable, hpush⟩

private lemma condCoupling_isGaussianProcess {T : Type*} {N : ℕ}
    (gridPt : Fin N → T) (K : T → T → ℝ) (hK : IsCovarianceKernel K)
    (X : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) (hX_meas : Measurable X)
    (hX_law : (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map X =
      multivariateGaussian 0 (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j)))
    (haug : IsCovarianceKernel
      (augmentedBlockKernel K (fun i x ↦ K (gridPt i) x)
        (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j)))) :
    let P₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ K (gridPt i) (gridPt j)
    let κ : Kernel (Fin N → ℝ) (T → ℝ) :=
      (condProcessKernel 0 K (fun i x ↦ K (gridPt i) x) S haug 0).comap
        (fun z ↦ (X z).ofLp) (by fun_prop)
    let Q : Measure ((Fin N → ℝ) × (T → ℝ)) := P₁ ⊗ₘ κ
    IsGaussianProcess (fun t (p : (Fin N → ℝ) × (T → ℝ)) ↦ p.2 t) Q ∧
    (∀ t, ∫ p, p.2 t ∂Q = 0) ∧
    (∀ t s, cov[fun p ↦ p.2 t, fun p ↦ p.2 s; Q] = K t s) ∧
    (∀ t (i : Fin N),
      ∫ p, (p.2 t - (X p.1).ofLp i) ^ 2 ∂Q =
        K t t + K (gridPt i) (gridPt i) - 2 * K t (gridPt i)) := by
  classical
  intro P₁ S κ Q
  have : IsMarkovKernel κ := isMarkovKernel_comap _ (fun z ↦ (X z).ofLp) (by fun_prop)
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  refine ⟨?gauss, ?mean, ?cov, ?sqdiff⟩
  · refine ⟨fun I ↦ ?_⟩
    have hjoint := condCoupling_hasLaw_joint gridPt K X hX_meas hX_law haug I
    let L : EuclideanSpace ℝ (I ⊕ Fin N) →L[ℝ] (I → ℝ) :=
      { toFun x i := x (Sum.inl i)
        map_add' x y := by ext i; simp
        map_smul' c x := by ext i; simp }
    have hcomp : (fun p : (Fin N → ℝ) × (T → ℝ) ↦ I.restrict (fun t ↦ p.2 t)) =
        L ∘ (fun p ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) := by
      ext p i
      simp [L, Finset.restrict_def]
    rw [hcomp]
    exact hjoint.hasGaussianLaw.map L
  · intro t
    have hjoint := condCoupling_hasLaw_joint gridPt K X hX_meas hX_law haug {t}
    let idx : ({t} : Finset T) ⊕ Fin N := Sum.inl ⟨t, Finset.mem_singleton_self t⟩
    have hcomp : (fun p : (Fin N → ℝ) × (T → ℝ) ↦ p.2 t) =
        (fun x : EuclideanSpace ℝ (({t} : Finset T) ⊕ Fin N) ↦ x idx) ∘
          (fun p ↦ toLp 2 (Sum.elim (({t} : Finset T).restrict p.2) (X p.1).ofLp)) := by
      ext p
      simp [idx, Finset.restrict_def]
    rw [hcomp, hjoint.integral_comp (by fun_prop)]
    simp [TauCeti.Probability.integral_eval_multivariateGaussian]
  · intro t s
    let I : Finset T := {t, s}
    have hjoint := condCoupling_hasLaw_joint gridPt K X hX_meas hX_law haug I
    let M : Matrix (I ⊕ Fin N) (I ⊕ Fin N) ℝ := Matrix.of fun u v : I ⊕ Fin N ↦
      augmentedBlockKernel K (fun i x ↦ K (gridPt i) x) S
        (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)
    have hM : M.PosSemidef := posSemidef_augmentedBlockKernel haug I
    let it : I ⊕ Fin N := Sum.inl ⟨t, by simp [I]⟩
    let is : I ⊕ Fin N := Sum.inl ⟨s, by simp [I]⟩
    have ht_eq : (fun p : (Fin N → ℝ) × (T → ℝ) ↦ p.2 t) =
        (fun x : EuclideanSpace ℝ (I ⊕ Fin N) ↦ x.ofLp it) ∘
          (fun p ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) := by
      ext p; simp [it, Finset.restrict_def]
    have hs_eq : (fun p : (Fin N → ℝ) × (T → ℝ) ↦ p.2 s) =
        (fun x : EuclideanSpace ℝ (I ⊕ Fin N) ↦ x.ofLp is) ∘
          (fun p ↦ toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)) := by
      ext p; simp [is, Finset.restrict_def]
    rw [ht_eq, hs_eq, hjoint.covariance_comp (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian hM it is]
    simp [M, it, is]
  · intro t i
    let I : Finset T := {t}
    have hjoint := condCoupling_hasLaw_joint gridPt K X hX_meas hX_law haug I
    let M : Matrix (I ⊕ Fin N) (I ⊕ Fin N) ℝ := Matrix.of fun u v : I ⊕ Fin N ↦
      augmentedBlockKernel K (fun i x ↦ K (gridPt i) x) S
        (Sum.map Subtype.val id u) (Sum.map Subtype.val id v)
    have hM : M.PosSemidef := posSemidef_augmentedBlockKernel haug I
    let it : I ⊕ Fin N := Sum.inl ⟨t, Finset.mem_singleton_self t⟩
    let ii : I ⊕ Fin N := Sum.inr i
    have heq : ∫ p, (p.2 t - (X p.1).ofLp i) ^ 2 ∂Q =
        ∫ p, ((toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)).ofLp it -
          (toLp 2 (Sum.elim (I.restrict p.2) (X p.1).ofLp)).ofLp ii) ^ 2 ∂Q := rfl
    rw [heq, integral_sq_sub_of_hasLaw_multivariateGaussian hM hjoint it ii]
    simp [M, S, it, ii, hK.symm (gridPt i) t]

private lemma augmentedBlockKernel_of_pullback {T : Type*} {N : ℕ} (gridPt : Fin N → T)
    (K : T → T → ℝ) (hK : IsCovarianceKernel K) :
    IsCovarianceKernel
      (augmentedBlockKernel K (fun i x ↦ K (gridPt i) x)
        (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j))) := by
  have hcomp := hK.comp (Sum.elim id gridPt)
  have heq : (fun u v : T ⊕ Fin N ↦ K (Sum.elim id gridPt u) (Sum.elim id gridPt v)) =
      augmentedBlockKernel K (fun i x ↦ K (gridPt i) x)
        (Matrix.of fun i j : Fin N ↦ K (gridPt i) (gridPt j)) := by
    ext (x | i) (y | j)
    · simp [augmentedBlockKernel_inl_inl]
    · simpa [augmentedBlockKernel_inl_inr] using hK.symm x (gridPt j)
    · simp [augmentedBlockKernel_inr_inl]
    · simp [augmentedBlockKernel_inr_inr]
  exact heq ▸ hcomp

private lemma measurePreserving_proj_fst_snd_compProd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ₁ : Kernel α β) [IsMarkovKernel κ₁]
    (κ₂ : Kernel α γ) [IsMarkovKernel κ₂] :
    let P : Measure ((α × β) × γ) :=
      (μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.fst measurable_fst)
    MeasurePreserving (fun ω : (α × β) × γ ↦ (ω.1.1, ω.2)) P (μ ⊗ₘ κ₂) := by
  classical
  intro P
  refine ⟨by fun_prop, ?_⟩
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  have h1 : P.map (fun ω : (α × β) × γ ↦ (ω.1.1, ω.2)) (B ×ˢ C) =
      ∫⁻ p : α × β, κ₂ p.1 (Prod.mk p.1 ⁻¹' (B ×ˢ C)) ∂(μ ⊗ₘ κ₁) := by
    rw [Measure.map_apply (by fun_prop) (hB.prod hC),
      Measure.compProd_apply ((hB.prod hC).preimage (by fun_prop))]
    refine lintegral_congr fun p ↦ ?_
    simp only [Kernel.comap_apply]
    congr 1
  have hfst : (μ ⊗ₘ κ₁).map Prod.fst = μ := by
    rw [← Measure.fst, Measure.fst_compProd]
  rw [h1]
  have hmeas : Measurable (fun a : α ↦ κ₂ a (Prod.mk a ⁻¹' (B ×ˢ C))) := by
    have heq : (fun a : α ↦ κ₂ a (Prod.mk a ⁻¹' (B ×ˢ C))) =
        fun a ↦ if a ∈ B then κ₂ a C else 0 := by
      ext a
      by_cases ha : a ∈ B
      · have hs : Prod.mk a ⁻¹' (B ×ˢ C) = C := by ext g; simp [ha]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim), hs]
      · have hs : Prod.mk a ⁻¹' (B ×ˢ C) = ∅ := by ext g; simp [ha]
        rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim), hs]; simp
    rw [heq]
    exact Measurable.ite hB (Kernel.measurable_coe κ₂ hC) measurable_const
  rw [← lintegral_map hmeas measurable_fst, hfst, Measure.compProd_apply (hB.prod hC)]

end Helpers

/-! ### Main Gaussian Process $L^2$ Coupling Theorems -/

section CouplingTheorems

/-- **Quantitative $L^2$ Coupling of Mean-Zero Gaussian Processes on `[0, T]`**:
given `T ≥ 0`, `ε > 0`, `C₀ ≥ 0`, and positive-semidefinite covariance kernels `K, K'` on
`Set.Icc (0 : ℝ) T` satisfying `|K t s - K' t s| ≤ ε` and the variance increment bound
`K t t + K s s - 2 * K t s ≤ C₀ * |t - s|`, there exist a probability space `(Ω, P)` and
measurable mean-zero Gaussian processes `u, u' : Set.Icc 0 T → Ω → ℝ` with covariances `K` and `K'`
such that for all `t ∈ [0, T]`,
`∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤ (6 * C₀ + 3) * √(T * ε) + 15 * ε`. -/
theorem exists_coupling_gaussianProcess
    {T ε C₀ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    {K K' : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → ℝ}
    (hK : IsCovarianceKernel K) (hK' : IsCovarianceKernel K')
    (hdiff : ∀ t s, |K t s - K' t s| ≤ ε)
    (hreg : ∀ t s, K t t + K s s - 2 * K t s ≤ C₀ * |t.1 - s.1|) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u u' : Set.Icc (0 : ℝ) T → Ω → ℝ),
      (∀ t, Measurable (u t)) ∧ (∀ t, Measurable (u' t)) ∧
      IsGaussianProcess u P ∧ IsGaussianProcess u' P ∧
      (∀ t, ∫ ω, u t ω ∂P = 0) ∧ (∀ t, ∫ ω, u' t ω ∂P = 0) ∧
      (∀ t s, cov[u t, u s; P] = K t s) ∧ (∀ t s, cov[u' t, u' s; P] = K' t s) ∧
      (∀ t, ∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤ (6 * C₀ + 3) * Real.sqrt (T * ε) + 15 * ε) := by
  classical
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · let t₀ : Set.Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
    let P : Measure ℝ := gaussianReal 0 1
    let a : ℝ := Real.sqrt (K t₀ t₀)
    let b : ℝ := Real.sqrt (K' t₀ t₀)
    let u : Set.Icc (0 : ℝ) 0 → ℝ → ℝ := fun _ ω ↦ a * ω
    let u' : Set.Icc (0 : ℝ) 0 → ℝ → ℝ := fun _ ω ↦ b * ω
    have hgauss_id : HasGaussianLaw (id : ℝ → ℝ) P := IsGaussian.hasGaussianLaw_id
    have hconst_gp (c : ℝ) : IsGaussianProcess (fun (_ : Set.Icc (0 : ℝ) 0) ω ↦ c * ω) P := by
      refine ⟨fun I ↦ ?_⟩
      let L : ℝ →L[ℝ] (I → ℝ) :=
        { toFun x _ := c * x
          map_add' x y := by ext _; simp [mul_add]
          map_smul' r x := by ext _; simp; ring }
      exact hgauss_id.map L
    have hpoint (t : Set.Icc (0 : ℝ) 0) : t = t₀ := by
      ext
      exact le_antisymm t.2.2 t.2.1
    refine ⟨ℝ, inferInstance, P, inferInstance, u, u',
      fun _ ↦ measurable_const.mul measurable_id,
      fun _ ↦ measurable_const.mul measurable_id,
      hconst_gp a, hconst_gp b, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      dsimp only [u, P]
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    · intro _
      dsimp only [u', P]
      rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
    · intro t s
      rw [hpoint t, hpoint s]
      dsimp only [u, P]
      rw [covariance_const_mul_left, covariance_const_mul_right]
      change a * (a * cov[id, id; gaussianReal 0 1]) = K t₀ t₀
      rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
      simp only [NNReal.coe_one, mul_one]
      exact Real.mul_self_sqrt (hK.diag_nonneg t₀)
    · intro t s
      rw [hpoint t, hpoint s]
      dsimp only [u', P]
      rw [covariance_const_mul_left, covariance_const_mul_right]
      change b * (b * cov[id, id; gaussianReal 0 1]) = K' t₀ t₀
      rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
      simp only [NNReal.coe_one, mul_one]
      exact Real.mul_self_sqrt (hK'.diag_nonneg t₀)
    · intro t
      have hint2 : ∫ ω, ω ^ 2 ∂P = 1 := by
        have hv := variance_of_integral_eq_zero (X := id) (μ := P)
          measurable_id.aemeasurable (by simp [P, integral_id_gaussianReal])
        simpa [P, variance_id_gaussianReal] using hv.symm
      have heq : ∫ ω, (u t₀ ω - u' t₀ ω) ^ 2 ∂P = (a - b) ^ 2 := by
        have hfn : (fun ω ↦ (u t₀ ω - u' t₀ ω) ^ 2) = fun ω ↦ (a - b) ^ 2 * ω ^ 2 := by
          ext ω; simp [u, u']; ring
        rw [hfn, integral_const_mul, hint2, mul_one]
      rw [hpoint t, heq]
      have hsq := sq_sub_sqrt_le_abs (hK.diag_nonneg t₀) (hK'.diag_nonneg t₀)
      have hle : (a - b) ^ 2 ≤ ε := hsq.trans (hdiff t₀ t₀)
      simpa [zero_mul, Real.sqrt_zero, mul_zero, zero_add] using
        hle.trans (by linarith)
  · let γ : ℝ := Real.sqrt (T * ε)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (mul_pos hT_pos hε)
    let M : ℕ := Nat.floor (T / γ)
    let N : ℕ := M + 1
    have hM_le : (M : ℝ) ≤ T / γ := Nat.floor_le (div_nonneg hT hγ_pos.le)
    have hN_le : (N : ℝ) ≤ T / γ + 1 := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    let gridPt : Fin N → Set.Icc (0 : ℝ) T := fun i ↦
      ⟨(i : ℝ) * γ, ⟨mul_nonneg (Nat.cast_nonneg i) hγ_pos.le, by
        have hi_le : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        calc (i : ℝ) * γ ≤ (M : ℝ) * γ := mul_le_mul_of_nonneg_right hi_le hγ_pos.le
          _ ≤ (T / γ) * γ := mul_le_mul_of_nonneg_right hM_le hγ_pos.le
          _ = T := div_mul_cancel₀ T hγ_pos.ne'⟩⟩
    let S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ K (gridPt i) (gridPt j)
    let S' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ K' (gridPt i) (gridPt j)
    have hS_psd : S.PosSemidef := by
      have heq : S = (Matrix.of fun i j : (Finset.univ : Finset (Fin N)) ↦
          K (gridPt i.1) (gridPt j.1)).submatrix
          (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩)
          (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩) := by
        ext i j; rfl
      exact heq ▸ ((hK.comp gridPt) Finset.univ).submatrix
        (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩)
    have hS'_psd : S'.PosSemidef := by
      have heq : S' = (Matrix.of fun i j : (Finset.univ : Finset (Fin N)) ↦
          K' (gridPt i.1) (gridPt j.1)).submatrix
          (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩)
          (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩) := by
        ext i j; rfl
      exact heq ▸ ((hK'.comp gridPt) Finset.univ).submatrix
        (fun i : Fin N ↦ ⟨i, Finset.mem_univ i⟩)
    let P₁ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
    let X : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
      fun z ↦ (CFC.sqrt S).toEuclideanLin (toLp 2 z)
    let X' : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
      fun z ↦ (CFC.sqrt S').toEuclideanLin (toLp 2 z)
    have hX_law := hasLaw_sqrt_mul_pi_gaussianReal hS_psd
    have hX'_law := hasLaw_sqrt_mul_pi_gaussianReal hS'_psd
    have haug := augmentedBlockKernel_of_pullback gridPt K hK
    have haug' := augmentedBlockKernel_of_pullback gridPt K' hK'
    let κ₁ : Kernel (Fin N → ℝ) (Set.Icc (0 : ℝ) T → ℝ) :=
      (condProcessKernel 0 K (fun i x ↦ K (gridPt i) x) S haug 0).comap
        (fun z ↦ (X z).ofLp) (by fun_prop)
    let κ₂ : Kernel (Fin N → ℝ) (Set.Icc (0 : ℝ) T → ℝ) :=
      (condProcessKernel 0 K' (fun i x ↦ K' (gridPt i) x) S' haug' 0).comap
        (fun z ↦ (X' z).ofLp) (by fun_prop)
    have : IsMarkovKernel κ₁ := isMarkovKernel_comap _ _ (by fun_prop)
    have : IsMarkovKernel κ₂ := isMarkovKernel_comap _ _ (by fun_prop)
    let Q₁ : Measure ((Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ)) := P₁ ⊗ₘ κ₁
    let Q₂ : Measure ((Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ)) := P₁ ⊗ₘ κ₂
    let Ω : Type := ((Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ)) × (Set.Icc (0 : ℝ) T → ℝ)
    let κ₂' : Kernel ((Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ)) (Set.Icc (0 : ℝ) T → ℝ) :=
      κ₂.comap Prod.fst measurable_fst
    have : IsMarkovKernel κ₂' := isMarkovKernel_comap κ₂ Prod.fst measurable_fst
    let P : Measure Ω := Q₁ ⊗ₘ κ₂'
    have : IsProbabilityMeasure Q₁ := by dsimp [Q₁]; infer_instance
    have : IsProbabilityMeasure Q₂ := by dsimp [Q₂]; infer_instance
    have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
    have hmp₁ : MeasurePreserving Prod.fst P Q₁ :=
      ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩
    have hmp₂ : MeasurePreserving (fun ω : Ω ↦ (ω.1.1, ω.2)) P Q₂ :=
      measurePreserving_proj_fst_snd_compProd P₁ κ₁ κ₂
    have hmp₀ : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P P₁ := by
      have hfst₁ : MeasurePreserving Prod.fst Q₁ P₁ :=
        ⟨measurable_fst, by rw [← Measure.fst, Measure.fst_compProd]⟩
      exact hfst₁.comp hmp₁
    have hQ₁ := condCoupling_isGaussianProcess gridPt K hK X (by fun_prop) hX_law.map_eq haug
    have hQ₂ := condCoupling_isGaussianProcess gridPt K' hK' X' (by fun_prop) hX'_law.map_eq haug'
    let u : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω ↦ ω.1.2 t
    let u' : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω ↦ ω.2 t
    have hu_meas : ∀ t, Measurable (u t) := fun t ↦
      (measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)
    have hu'_meas : ∀ t, Measurable (u' t) := fun t ↦
      (measurable_pi_apply t).comp measurable_snd
    refine ⟨Ω, inferInstance, P, inferInstance, u, u', hu_meas, hu'_meas,
      ?gp_u, ?gp_u', ?mean_u, ?mean_u', ?cov_u, ?cov_u', ?bound⟩
    · refine ⟨fun I ↦ ?_⟩
      have hcomp : (fun ω : Ω ↦ I.restrict (u · ω)) =
          (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ I.restrict (fun t ↦ p.2 t)) ∘
            Prod.fst := rfl
      rw [hcomp]
      exact hasGaussianLaw_comp_measurePreserving (hQ₁.1.hasGaussianLaw I) hmp₁
    · refine ⟨fun I ↦ ?_⟩
      have hcomp : (fun ω : Ω ↦ I.restrict (u' · ω)) =
          (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ I.restrict (fun t ↦ p.2 t)) ∘
            (fun ω : Ω ↦ (ω.1.1, ω.2)) := rfl
      rw [hcomp]
      exact hasGaussianLaw_comp_measurePreserving (hQ₂.1.hasGaussianLaw I) hmp₂
    · intro t
      have hcomp : u t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘ Prod.fst := rfl
      have hfm : AEStronglyMeasurable
          (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) Q₁ :=
        ((measurable_pi_apply t).comp measurable_snd).aestronglyMeasurable
      rw [hcomp, hmp₁.hasLaw.integral_comp hfm]
      exact hQ₁.2.1 t
    · intro t
      have hcomp : u' t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘
          (fun ω : Ω ↦ (ω.1.1, ω.2)) := rfl
      have hfm : AEStronglyMeasurable
          (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) Q₂ :=
        ((measurable_pi_apply t).comp measurable_snd).aestronglyMeasurable
      rw [hcomp, hmp₂.hasLaw.integral_comp hfm]
      exact hQ₂.2.1 t
    · intro t s
      have h1 : u t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘ Prod.fst := rfl
      have h2 : u s = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 s) ∘ Prod.fst := rfl
      have hft : AEMeasurable (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) Q₁ :=
        ((measurable_pi_apply t).comp measurable_snd).aemeasurable
      have hfs : AEMeasurable (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 s) Q₁ :=
        ((measurable_pi_apply s).comp measurable_snd).aemeasurable
      rw [h1, h2, hmp₁.hasLaw.covariance_comp hft hfs]
      exact hQ₁.2.2.1 t s
    · intro t s
      have h1 : u' t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘
          (fun ω : Ω ↦ (ω.1.1, ω.2)) := rfl
      have h2 : u' s = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 s) ∘
          (fun ω : Ω ↦ (ω.1.1, ω.2)) := rfl
      have hft : AEMeasurable (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) Q₂ :=
        ((measurable_pi_apply t).comp measurable_snd).aemeasurable
      have hfs : AEMeasurable (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 s) Q₂ :=
        ((measurable_pi_apply s).comp measurable_snd).aemeasurable
      rw [h1, h2, hmp₂.hasLaw.covariance_comp hft hfs]
      exact hQ₂.2.2.1 t s
    · intro t
      have hfl_lt : Nat.floor (t.1 / γ) < N := by
        have hdiv : t.1 / γ ≤ T / γ := div_le_div_of_nonneg_right t.2.2 hγ_pos.le
        exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)
      let i : Fin N := ⟨Nat.floor (t.1 / γ), hfl_lt⟩
      have hgrid_dist : |t.1 - (gridPt i).1| ≤ γ := by
        have h0 : 0 ≤ t.1 / γ := div_nonneg t.2.1 hγ_pos.le
        have hlo : (i : ℝ) ≤ t.1 / γ := Nat.floor_le h0
        have hhi : t.1 / γ < (i : ℝ) + 1 := Nat.lt_floor_add_one (t.1 / γ)
        have h1 : (gridPt i).1 ≤ t.1 := by
          simpa [gridPt, i] using (le_div_iff₀ hγ_pos).mp hlo
        have h2 : t.1 < (gridPt i).1 + γ := by
          have := (div_lt_iff₀ hγ_pos).mp hhi
          simpa [gridPt, i, add_mul, one_mul] using this
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      let f₁ : Ω → ℝ := fun ω ↦ u t ω - (X ω.1.1).ofLp i
      let f₂ : Ω → ℝ := fun ω ↦ (X ω.1.1).ofLp i - (X' ω.1.1).ofLp i
      let f₃ : Ω → ℝ := fun ω ↦ (X' ω.1.1).ofLp i - u' t ω
      have hf₁_eq : ∫ ω, f₁ ω ^ 2 ∂P ≤ C₀ * γ := by
        have hcomp : (fun ω : Ω ↦ f₁ ω ^ 2) =
            (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ (p.2 t - (X p.1).ofLp i) ^ 2) ∘
              Prod.fst := rfl
        have hfm : AEStronglyMeasurable
            (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦
              (p.2 t - (X p.1).ofLp i) ^ 2) Q₁ :=
          (by fun_prop : Measurable _).aestronglyMeasurable
        rw [hcomp, hmp₁.hasLaw.integral_comp hfm, hQ₁.2.2.2 t i]
        exact (hreg t (gridPt i)).trans (mul_le_mul_of_nonneg_left hgrid_dist hC₀)
      have hf₃_eq : ∫ ω, f₃ ω ^ 2 ∂P ≤ C₀ * γ + 4 * ε := by
        have hcomp : (fun ω : Ω ↦ f₃ ω ^ 2) =
            (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ (p.2 t - (X' p.1).ofLp i) ^ 2) ∘
              (fun ω : Ω ↦ (ω.1.1, ω.2)) := by
          ext ω; simp [f₃]; ring
        have hfm : AEStronglyMeasurable
            (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦
              (p.2 t - (X' p.1).ofLp i) ^ 2) Q₂ :=
          (by fun_prop : Measurable _).aestronglyMeasurable
        rw [hcomp, hmp₂.hasLaw.integral_comp hfm, hQ₂.2.2.2 t i]
        have h1 : K' t t - K t t ≤ ε :=
          (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff t t)
        have h2 : K' (gridPt i) (gridPt i) - K (gridPt i) (gridPt i) ≤ ε :=
          (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff (gridPt i) (gridPt i))
        have h3 : K t (gridPt i) - K' t (gridPt i) ≤ ε := (le_abs_self _).trans (hdiff t (gridPt i))
        have h4 : K t t + K (gridPt i) (gridPt i) - 2 * K t (gridPt i) ≤ C₀ * γ :=
          (hreg t (gridPt i)).trans (mul_le_mul_of_nonneg_left hgrid_dist hC₀)
        linarith
      have hf₂_eq : ∫ ω, f₂ ω ^ 2 ∂P ≤ (N : ℝ) * ε := by
        have hcomp : (fun ω : Ω ↦ f₂ ω ^ 2) =
            (fun z : Fin N → ℝ ↦ ((X z).ofLp i - (X' z).ofLp i) ^ 2) ∘
              (fun ω : Ω ↦ ω.1.1) := rfl
        have hfm : AEStronglyMeasurable
            (fun z : Fin N → ℝ ↦ ((X z).ofLp i - (X' z).ofLp i) ^ 2) P₁ :=
          (by fun_prop : Measurable _).aestronglyMeasurable
        rw [hcomp, hmp₀.hasLaw.integral_comp hfm]
        let A : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt S - CFC.sqrt S'
        have hY_law : HasLaw (fun z : Fin N → ℝ ↦ A.toEuclideanLin (toLp 2 z))
            (multivariateGaussian 0 (A * Aᵀ)) P₁ := by
          refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
          have hlin : (fun z : Fin N → ℝ ↦ A.toEuclideanLin (toLp 2 z)) =
              (fun y : EuclideanSpace ℝ (Fin N) ↦ A.toEuclideanLin y + 0) ∘ (WithLp.toLp 2) := by
            ext z j; simp
          rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop),
            (hasLaw_toLp_pi_gaussianReal N).map_eq,
            TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one A 0]
          simp
        have hY_eq : ∀ z, (X z).ofLp i - (X' z).ofLp i = (A.toEuclideanLin (toLp 2 z)).ofLp i :=
          fun z ↦ by
            simp only [X, X', A, Matrix.toEuclideanLin_eq_toLin_orthonormal]
            change ((CFC.sqrt S).toEuclideanLin (toLp 2 z) -
              (CFC.sqrt S').toEuclideanLin (toLp 2 z)).ofLp i =
              ((CFC.sqrt S - CFC.sqrt S').toEuclideanLin (toLp 2 z)).ofLp i
            rw [map_sub]
            rfl
        simp_rw [hY_eq]
        have hAAT : (A * Aᵀ).PosSemidef := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_self_mul_conjTranspose A
        have hmean0 : ∫ z, (A.toEuclideanLin (toLp 2 z)).ofLp i ∂P₁ = 0 := by
          have hp : (fun z ↦ (A.toEuclideanLin (toLp 2 z)).ofLp i) =
              (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) ∘
                (fun z ↦ A.toEuclideanLin (toLp 2 z)) := rfl
          rw [hp, hY_law.integral_comp (by fun_prop)]
          simp [TauCeti.Probability.integral_eval_multivariateGaussian]
        have hmemY : MemLp (fun z ↦ (A.toEuclideanLin (toLp 2 z)).ofLp i) 2 P₁ :=
          (hY_law.hasGaussianLaw.map (EuclideanSpace.proj i)).memLp_two
        have hvar_eq : ∫ z, ((A.toEuclideanLin (toLp 2 z)).ofLp i) ^ 2 ∂P₁ = (A * Aᵀ) i i := by
          rw [← variance_of_integral_eq_zero hmemY.aemeasurable hmean0]
          have hcov := hY_law.covariance_fun_comp
            (f := fun y : EuclideanSpace ℝ (Fin N) ↦ y i)
            (g := fun y : EuclideanSpace ℝ (Fin N) ↦ y i) (by fun_prop) (by fun_prop)
          rw [← covariance_self hmemY.aemeasurable]
          simpa [covariance_eval_multivariateGaussian hAAT i i] using hcov
        rw [hvar_eq]
        have hnorm_le : (A * Aᵀ) i i ≤ ‖S - S'‖ :=
          cfcSqrt_sub_mul_transpose_diag_le hS_psd hS'_psd i
        have hop_le : ‖S - S'‖ ≤ (N : ℝ) * ε := by
          have h := l2_opNorm_le_card_mul_of_abs_le (A := S - S') hε.le
            fun r c ↦ hdiff (gridPt r) (gridPt c)
          simpa only [Fintype.card_fin] using h
        exact hnorm_le.trans hop_le
      have hmem_u : MemLp (u t) 2 P := by
        have hcomp : u t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘ Prod.fst := rfl
        rw [hcomp]
        exact (hQ₁.1.hasGaussianLaw_eval t).memLp_two.comp_measurePreserving hmp₁
      have hmem_u' : MemLp (u' t) 2 P := by
        have hcomp : u' t = (fun p : (Fin N → ℝ) × (Set.Icc (0 : ℝ) T → ℝ) ↦ p.2 t) ∘
            (fun ω : Ω ↦ (ω.1.1, ω.2)) := rfl
        rw [hcomp]
        exact (hQ₂.1.hasGaussianLaw_eval t).memLp_two.comp_measurePreserving hmp₂
      have hmem_X : MemLp (fun ω : Ω ↦ (X ω.1.1).ofLp i) 2 P := by
        have hcomp : (fun ω : Ω ↦ (X ω.1.1).ofLp i) =
            ((fun y : EuclideanSpace ℝ (Fin N) ↦ y i) ∘ X) ∘ (fun ω : Ω ↦ ω.1.1) := rfl
        rw [hcomp]
        exact (hX_law.hasGaussianLaw.map (EuclideanSpace.proj i)).memLp_two.comp_measurePreserving
          hmp₀
      have hmem_X' : MemLp (fun ω : Ω ↦ (X' ω.1.1).ofLp i) 2 P := by
        have hcomp : (fun ω : Ω ↦ (X' ω.1.1).ofLp i) =
            ((fun y : EuclideanSpace ℝ (Fin N) ↦ y i) ∘ X') ∘ (fun ω : Ω ↦ ω.1.1) := rfl
        rw [hcomp]
        exact (hX'_law.hasGaussianLaw.map (EuclideanSpace.proj i)).memLp_two.comp_measurePreserving
          hmp₀
      have hmem₁ : MemLp f₁ 2 P := hmem_u.sub hmem_X
      have hmem₂ : MemLp f₂ 2 P := hmem_X.sub hmem_X'
      have hmem₃ : MemLp f₃ 2 P := hmem_X'.sub hmem_u'
      have hint_lhs : Integrable (fun ω ↦ (u t ω - u' t ω) ^ 2) P :=
        (hmem_u.sub hmem_u').integrable_sq
      have hint_rhs : Integrable (fun ω ↦ 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2)) P :=
        ((hmem₁.integrable_sq.add hmem₂.integrable_sq).add hmem₃.integrable_sq).const_mul 3
      have hpt : ∀ ω, (u t ω - u' t ω) ^ 2 ≤ 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2) := fun ω ↦ by
        have hsum : u t ω - u' t ω = f₁ ω + f₂ ω + f₃ ω := by simp [f₁, f₂, f₃]
        rw [hsum]
        exact sq_add_three_le
      have hmono : ∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤
          3 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P) := by
        calc ∫ ω, (u t ω - u' t ω) ^ 2 ∂P
            ≤ ∫ ω, 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2) ∂P :=
              integral_mono hint_lhs hint_rhs hpt
          _ = 3 * ∫ ω, (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2) ∂P := integral_const_mul 3 _
          _ = 3 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P) := by
              have h12 : Integrable (fun ω ↦ f₁ ω ^ 2 + f₂ ω ^ 2) P :=
                hmem₁.integrable_sq.add hmem₂.integrable_sq
              rw [integral_add h12 hmem₃.integrable_sq,
                integral_add hmem₁.integrable_sq hmem₂.integrable_sq]
      have hNε : (N : ℝ) * ε ≤ γ + ε := by
        have h1 : (N : ℝ) * ε ≤ (T / γ + 1) * ε := mul_le_mul_of_nonneg_right hN_le hε.le
        have h2 : (T / γ + 1) * ε = T * ε / γ + ε := by ring
        have h3 : T * ε / γ = γ := by
          rw [div_eq_iff hγ_pos.ne']
          exact (Real.sq_sqrt (mul_pos hT_pos hε).le).symm.trans (sq γ)
        linarith
      calc ∫ ω, (u t ω - u' t ω) ^ 2 ∂P
          ≤ 3 * (∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P + ∫ ω, f₃ ω ^ 2 ∂P) := hmono
        _ ≤ 3 * (C₀ * γ + (N : ℝ) * ε + (C₀ * γ + 4 * ε)) := by linarith
        _ ≤ 3 * (C₀ * γ + (γ + ε) + (C₀ * γ + 4 * ε)) := by linarith
        _ = (6 * C₀ + 3) * γ + 15 * ε := by ring

/-- **Real-Line Clamped Wrapper for Gaussian Process $L^2$ Coupling**:
given `T ≥ 0`, `ε > 0`, `C₀ ≥ 0`, and kernels `K, K' : ℝ → ℝ → ℝ` whose restrictions to
`Set.Icc 0 T` are covariance kernels satisfying `|K t s - K' t s| ≤ ε` and
`K t t + K s s - 2 * K t s ≤ C₀ * |t - s|` on `Set.Icc 0 T`, clamping `t ↦ max 0 (min T t)`
yields measurable mean-zero Gaussian processes `u, u' : ℝ → Ω → ℝ` matching `K` and `K'` on
`Set.Icc 0 T` and satisfying
`∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤ (6 * C₀ + 3) * √(T * ε) + 15 * ε` for all `t : ℝ`. -/
theorem exists_coupling_gaussianProcess_real
    {T ε C₀ : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    {K K' : ℝ → ℝ → ℝ}
    (hK : IsCovarianceKernel (fun t s : Set.Icc (0 : ℝ) T ↦ K t.1 s.1))
    (hK' : IsCovarianceKernel (fun t s : Set.Icc (0 : ℝ) T ↦ K' t.1 s.1))
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, |K t s - K' t s| ≤ ε)
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      K t t + K s s - 2 * K t s ≤ C₀ * |t - s|) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u u' : ℝ → Ω → ℝ),
      (∀ t, Measurable (u t)) ∧ (∀ t, Measurable (u' t)) ∧
      IsGaussianProcess u P ∧ IsGaussianProcess u' P ∧
      (∀ t, ∫ ω, u t ω ∂P = 0) ∧ (∀ t, ∫ ω, u' t ω ∂P = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, cov[u t, u s; P] = K t s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, cov[u' t, u' s; P] = K' t s) ∧
      (∀ t, ∫ ω, (u t ω - u' t ω) ^ 2 ∂P ≤ (6 * C₀ + 3) * Real.sqrt (T * ε) + 15 * ε) := by
  obtain ⟨Ω, mΩ, P, hP, u₀, u'₀, hu₀_m, hu'₀_m, hu₀_gp, hu'₀_gp,
      hu₀_mean, hu'₀_mean, hu₀_cov, hu'₀_cov, hbound⟩ :=
    exists_coupling_gaussianProcess hT hε hC₀ hK hK'
      (fun t s ↦ hdiff t.1 t.2 s.1 s.2)
      (fun t s ↦ hreg t.1 t.2 s.1 s.2)
  let clamp : ℝ → Set.Icc (0 : ℝ) T := fun t ↦
    ⟨max 0 (min T t), ⟨le_max_left 0 _, max_le hT (min_le_left T t)⟩⟩
  have hclamp_eq : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T), clamp t = ⟨t, ht⟩ := fun ht ↦ by
    ext
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let u : ℝ → Ω → ℝ := fun t ω ↦ u₀ (clamp t) ω
  let u' : ℝ → Ω → ℝ := fun t ω ↦ u'₀ (clamp t) ω
  refine ⟨Ω, mΩ, P, hP, u, u', fun t ↦ hu₀_m (clamp t), fun t ↦ hu'₀_m (clamp t),
    hu₀_gp.comp_right clamp, hu'₀_gp.comp_right clamp,
    fun t ↦ hu₀_mean (clamp t), fun t ↦ hu'₀_mean (clamp t), ?_, ?_,
    fun t ↦ hbound (clamp t)⟩
  · intro t ht s hs
    simp only [u, hclamp_eq ht, hclamp_eq hs]
    exact hu₀_cov ⟨t, ht⟩ ⟨s, hs⟩
  · intro t ht s hs
    simp only [u', hclamp_eq ht, hclamp_eq hs]
    exact hu'₀_cov ⟨t, ht⟩ ⟨s, hs⟩

end CouplingTheorems

/-! ### Sharpness Lower Bound -/

section Witnesses

/-- **Sharpness and coupling-necessity witness on `[0, 1]`**:
1. For any `ε > 0`, the constant kernels `K ≡ ε` and `K' ≡ 0` on `[0, 1]` satisfy all hypotheses
   with `C₀ = 0`, and for *every* coupling `(Ω, P, u, u')` of mean-zero Gaussian processes realizing
   `K` and `K'`, one has `∫ ω, (u t ω - u' t ω) ^ 2 ∂P = ε > 0` at every `t ∈ [0, 1]`; in
   particular `ε`-linear scaling cannot be removed.
2. For `K = K' ≡ 1` (`|K - K'| = 0`), an independent coupling `(u, u')` yields
   `∫ ω, (u t ω - u' t ω) ^ 2 ∂P = 2 > 0`, demonstrating that the `L^2` error bound fails under
   arbitrary independent couplings. -/
theorem exists_coupling_gaussianProcess_sharpness_witness {ε : ℝ} (hε : 0 < ε) :
    (IsCovarianceKernel (fun _ _ : Set.Icc (0 : ℝ) 1 ↦ ε) ∧
      IsCovarianceKernel (fun _ _ : Set.Icc (0 : ℝ) 1 ↦ (0 : ℝ)) ∧
      (∀ _ _ : Set.Icc (0 : ℝ) 1, |ε - (0 : ℝ)| ≤ ε) ∧
      (∀ t s : Set.Icc (0 : ℝ) 1, ε + ε - 2 * ε ≤ 0 * |t.1 - s.1|) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (u u' : Set.Icc (0 : ℝ) 1 → Ω → ℝ),
        IsGaussianProcess u P → IsGaussianProcess u' P →
        (∀ t, ∫ ω, u t ω ∂P = 0) → (∀ t, ∫ ω, u' t ω ∂P = 0) →
        (∀ t s, cov[u t, u s; P] = ε) → (∀ t s, cov[u' t, u' s; P] = 0) →
        ∀ t, ∫ ω, (u t ω - u' t ω) ^ 2 ∂P = ε) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u u' : Set.Icc (0 : ℝ) 1 → Ω → ℝ),
      (∀ t, Measurable (u t)) ∧ (∀ t, Measurable (u' t)) ∧
      IsGaussianProcess u P ∧ IsGaussianProcess u' P ∧
      (∀ t, ∫ ω, u t ω ∂P = 0) ∧ (∀ t, ∫ ω, u' t ω ∂P = 0) ∧
      (∀ t s, cov[u t, u s; P] = 1) ∧ (∀ t s, cov[u' t, u' s; P] = 1) ∧
      ∀ t, ∫ ω, (u t ω - u' t ω) ^ 2 ∂P = 2) := by
  refine ⟨⟨isCovarianceKernel_const hε.le, isCovarianceKernel_zero,
      fun _ _ ↦ by simp [abs_of_pos hε], fun _ _ ↦ by linarith, ?_⟩, ?_⟩
  · intro Ω _ P hP u u' hu hu' hum hu'm huc hu'c t
    have hmem_u : MemLp (u t) 2 P := (hu.hasGaussianLaw_eval t).memLp_two
    have hmem_u' : MemLp (u' t) 2 P := (hu'.hasGaussianLaw_eval t).memLp_two
    have hvar_u' : Var[u' t; P] = 0 := by
      rw [← covariance_self hmem_u'.aemeasurable, hu'c t t]
    have hae_u' : ∀ᵐ ω ∂P, u' t ω = 0 := by
      simpa [hu'm t] using ae_eq_integral_of_variance_eq_zero hmem_u' hvar_u'
    have hint_eq : ∫ ω, (u t ω - u' t ω) ^ 2 ∂P = ∫ ω, (u t ω) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hae_u'] with ω hω
      simp [hω]
    rw [hint_eq, ← variance_of_integral_eq_zero hmem_u.aemeasurable (hum t),
      ← covariance_self hmem_u.aemeasurable, huc t t]
  · let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let u : Set.Icc (0 : ℝ) 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.1
    let u' : Set.Icc (0 : ℝ) 1 → ℝ × ℝ → ℝ := fun _ p ↦ p.2
    have hgauss_fst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) P := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      change IsGaussian P.fst
      rw [Measure.fst_prod]
      infer_instance
    have hgauss_snd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) P := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      change IsGaussian P.snd
      rw [Measure.snd_prod]
      infer_instance
    have hconst_gp (f : ℝ × ℝ → ℝ) (hf : HasGaussianLaw f P) :
        IsGaussianProcess (fun (_ : Set.Icc (0 : ℝ) 1) p ↦ f p) P := by
      refine ⟨fun I ↦ ?_⟩
      let L : ℝ →L[ℝ] (I → ℝ) :=
        { toFun x _ := x
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      exact hf.map L
    refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, u, u',
      fun _ ↦ measurable_fst, fun _ ↦ measurable_snd,
      hconst_gp Prod.fst hgauss_fst, hconst_gp Prod.snd hgauss_snd, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      dsimp only [u]
      change ∫ p : ℝ × ℝ, id p.1 ∂P = 0
      rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
      change ∫ x, x ∂P.fst = 0
      rw [Measure.fst_prod, integral_id_gaussianReal]
    · intro _
      dsimp only [u']
      change ∫ p : ℝ × ℝ, id p.2 ∂P = 0
      rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id]
      change ∫ x, x ∂P.snd = 0
      rw [Measure.snd_prod, integral_id_gaussianReal]
    · intro _ _
      simp only [u, covariance_self measurable_fst.aemeasurable]
      rw [show (Prod.fst : ℝ × ℝ → ℝ) = id ∘ Prod.fst from rfl,
        ← variance_map measurable_id.aemeasurable measurable_fst.aemeasurable]
      change Var[id; P.fst] = 1
      rw [Measure.fst_prod, variance_id_gaussianReal]
      norm_num
    · intro _ _
      simp only [u', covariance_self measurable_snd.aemeasurable]
      rw [show (Prod.snd : ℝ × ℝ → ℝ) = id ∘ Prod.snd from rfl,
        ← variance_map measurable_id.aemeasurable measurable_snd.aemeasurable]
      change Var[id; P.snd] = 1
      rw [Measure.snd_prod, variance_id_gaussianReal]
      norm_num
    · intro t
      have hdiff_law : HasLaw (fun p : ℝ × ℝ ↦ p.1 - p.2) (gaussianReal 0 2) P := by
        have hmap := TauCeti.Probability.gaussianReal_map_linear_combination (1 / Real.sqrt 2)
          (-(1 / Real.sqrt 2)) (by norm_num)
        refine ⟨(measurable_fst.sub measurable_snd).aemeasurable, ?_⟩
        have h1 : (fun p : ℝ × ℝ ↦ p.1 - p.2) =
            (fun x : ℝ ↦ Real.sqrt 2 * x) ∘
              (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * p.1 + (-(1 / Real.sqrt 2)) * p.2) := by
          ext p
          dsimp only [Function.comp_apply]
          have hs : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hs]
          ring
        change P.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 2
        rw [h1, ← Measure.map_map (measurable_const_mul _) (by fun_prop), hmap,
          gaussianReal_map_const_mul]
        simp only [mul_zero]
        congr 1
        apply NNReal.coe_injective
        simp
      have hint0 : ∫ p : ℝ × ℝ, (p.1 - p.2) ∂P = 0 := by
        rw [hdiff_law.integral_eq, integral_id_gaussianReal]
      have hmem : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 P :=
        (hgauss_fst.memLp_two).sub hgauss_snd.memLp_two
      change ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂P = 2
      rw [← variance_of_integral_eq_zero hmem.aemeasurable hint0, hdiff_law.variance_eq]
      simp [variance_id_gaussianReal]

end Witnesses

end ProbabilityTheory
