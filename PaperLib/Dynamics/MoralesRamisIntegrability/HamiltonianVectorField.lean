module

public import PaperLib.Dynamics.MoralesRamisIntegrability.AnalyticTaylorSeries
public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability
public import PaperLib.Dynamics.MoralesRamisIntegrability.SymplecticStabilizer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Mul

/-!
# Complex Hamiltonian Vector Fields, ODE Primitives, and Meromorphic Transport Helpers

This module defines the complex Hamiltonian vector field $X_H(p, q) = (-\nabla U(q), p)$ and its
$2n \times 2n$ linearization matrix, proves infinitesimal symplecticity and the Poisson-bracket
directional derivative identity, establishes matrix linear ODE and tube-ODE existence lemmas on
$[0, 1]$, and proves the identity-theorem and local-diffeomorphism composition stability lemmas
for complex-meromorphic first integrals.

## Main declarations

- `Dynamics.hamVec`, `Dynamics.hamMatrix`: the Hamiltonian vector field and its $2n \times 2n$
  linearization matrix.
- `Dynamics.analyticOnNhd_hamVec`, `Dynamics.hasStrictFDerivAt_hamVec`,
  `Dynamics.hamMatrix_infinitesimalSymplectic`,
  `Dynamics.complexPoissonBracket_naturalHamiltonian`: analyticity, Fréchet derivative,
  infinitesimal symplecticity, and Poisson-bracket identity.
- `Dynamics.exists_mat_linearODE_Icc`, `Dynamics.gronwall_ode_dist`,
  `Dynamics.exists_tube_ode_steps`: ODE existence and Grönwall comparison lemmas.
- `Dynamics.analytic_ball_zero_of_open_subset`, `Dynamics.meromorphic_poisson_num_eq_zero`,
  `Dynamics.meromorphic_eq_trans`, `Dynamics.meromorphicFirstIntegral_comp_invariance`: analytic
  continuation and composition stability of local meromorphic first-integral invariance.
-/

@[expose] public section

namespace Dynamics

open Set Metric Filter
open scoped Topology NNReal Matrix

section HamiltonianVectorField

/-- The complex Hamiltonian vector field $X_H(p, q) = (-\nabla U(q), p)$ of the natural Hamiltonian
$H(p, q) = \frac{1}{2} \sum_j p_j^2 + U(q)$. -/
noncomputable def hamVec {n : ℕ} (U : (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (-complexGrad U z.2, z.1)

@[simp]
lemma hamVec_fst {n : ℕ} (U : (Fin n → ℂ) → ℂ) (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    (hamVec U z).1 = -complexGrad U z.2 := rfl

@[simp]
lemma hamVec_snd {n : ℕ} (U : (Fin n → ℂ) → ℂ) (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    (hamVec U z).2 = z.1 := rfl

/-- The $2n \times 2n$ linearization matrix of `Dynamics.hamVec U` at position $q \in \mathbb{C}^n$,
in block form $\begin{pmatrix} 0 & -D^2 U(q) \\ I & 0 \end{pmatrix}$ indexed by
`Fin n ⊕ Fin n`. -/
noncomputable def hamMatrix {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl a, Sum.inr b => -complexHessian U q (Pi.single b 1) a
    | Sum.inr a, Sum.inl b => if a = b then 1 else 0
    | _, _ => 0

@[simp]
lemma hamMatrix_inl_inl {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) (a b : Fin n) :
    hamMatrix U q (Sum.inl a) (Sum.inl b) = 0 := rfl

@[simp]
lemma hamMatrix_inl_inr {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) (a b : Fin n) :
    hamMatrix U q (Sum.inl a) (Sum.inr b) = -complexHessian U q (Pi.single b 1) a := rfl

@[simp]
lemma hamMatrix_inr_inl {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) (a b : Fin n) :
    hamMatrix U q (Sum.inr a) (Sum.inl b) = if a = b then 1 else 0 := rfl

@[simp]
lemma hamMatrix_inr_inr {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) (a b : Fin n) :
    hamMatrix U q (Sum.inr a) (Sum.inr b) = 0 := rfl

lemma matToPhaseCLM_hamMatrix_apply {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ)
    (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    matToPhaseCLM (hamMatrix U q) v = (-complexHessian U q v.2, v.1) := by
  ext i
  · change (hamMatrix U q).mulVec (phaseEquiv n v) (Sum.inl i) = -(complexHessian U q v.2 i)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [hamMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add, hamMatrix_inl_inr,
      phaseEquiv_apply_inr, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hv : v.2 = ∑ j : Fin n, v.2 j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · change (hamMatrix U q).mulVec (phaseEquiv n v) (Sum.inr i) = v.1 i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [hamMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, hamMatrix_inr_inl,
      phaseEquiv_apply_inl, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma matToPhaseCLM_smul {n : ℕ} (c : ℂ)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    matToPhaseCLM (c • A) v = c • matToPhaseCLM A v := by
  ext i <;> simp [matToPhaseCLM_apply, Matrix.smul_mulVec]

lemma matToPhaseCLM_mul {n : ℕ}
    (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    matToPhaseCLM (A * B) v = matToPhaseCLM A (matToPhaseCLM B v) := by
  simp only [matToPhaseCLM_apply, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

lemma matToPhaseCLM_one {n : ℕ} (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    matToPhaseCLM (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) v = v := by
  simp only [matToPhaseCLM_apply, Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply]

/-- Analyticity of `Dynamics.hamVec U` on `complexPhaseDomain Ω` whenever $U$ is complex-analytic
on the open set $\Omega$. -/
theorem analyticOnNhd_hamVec {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω) :
    AnalyticOnNhd ℂ (hamVec U) (complexPhaseDomain Ω) := by
  have hfderiv : AnalyticOnNhd ℂ (fderiv ℂ U) Ω := hU.fderiv_of_isOpen hΩ
  intro z hz
  have hz2 : z.2 ∈ Ω := (mem_complexPhaseDomain_iff.mp hz)
  have hgrad_eq : complexGrad U = fun q ↦
      ∑ i : Fin n, fderiv ℂ U q (Pi.single i (1 : ℂ)) • Pi.single i (1 : ℂ) := by
    ext q j; simp [complexGrad_apply, Finset.sum_apply, Pi.single_apply]
  have hgrad : AnalyticAt ℂ (complexGrad U) z.2 := by
    rw [hgrad_eq]
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    exact (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).analyticAt _).comp
      (hfderiv z.2 hz2)).smul (analyticAt_const (v := (Pi.single i (1 : ℂ) : Fin n → ℂ)))
  have hfst :
      AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ -complexGrad U w.2) z :=
    (hgrad.comp ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)).analyticAt z)).neg
  have hsnd : AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ w.1) z :=
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).analyticAt z
  have hpair : hamVec U = fun w ↦
      ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin n → ℂ) (-complexGrad U w.2) +
        ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin n → ℂ) w.1 := by
    ext w i <;> simp [hamVec]
  rw [hpair]
  exact (((ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin n → ℂ)).analyticAt _).comp hfst).add
    (((ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin n → ℂ)).analyticAt _).comp hsnd)

/-- Strict Fréchet differentiability of `Dynamics.hamVec U` on `complexPhaseDomain Ω` with
derivative `matToPhaseCLM (hamMatrix U z.2)`. -/
theorem hasStrictFDerivAt_hamVec {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω) {z : (Fin n → ℂ) × (Fin n → ℂ)}
    (hz : z ∈ complexPhaseDomain Ω) :
    HasStrictFDerivAt (hamVec U) (matToPhaseCLM (hamMatrix U z.2)) z := by
  have han : AnalyticAt ℂ (hamVec U) z := analyticOnNhd_hamVec hΩ hU z hz
  have hstrict := han.hasStrictFDerivAt
  have hz2 : z.2 ∈ Ω := mem_complexPhaseDomain_iff.mp hz
  have hderiv_eq : fderiv ℂ (hamVec U) z = matToPhaseCLM (hamMatrix U z.2) := by
    have hfderiv : AnalyticOnNhd ℂ (fderiv ℂ U) Ω := hU.fderiv_of_isOpen hΩ
    have hgrad_d : HasFDerivAt (complexGrad U)
        (LinearMap.toContinuousLinearMap (complexHessian U z.2)) z.2 := by
      have hpi : HasFDerivAt (fun q i ↦ complexGrad U q i)
          (ContinuousLinearMap.pi fun i ↦
            (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp
              (fderiv ℂ (fderiv ℂ U) z.2)) z.2 := by
        rw [hasFDerivAt_pi]
        intro i
        exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).hasFDerivAt.comp z.2
          ((hfderiv z.2 hz2).differentiableAt.hasFDerivAt)
      convert hpi using 1
      apply ContinuousLinearMap.ext; intro v; ext i; rfl
    have hfst : HasFDerivAt (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ -complexGrad U w.2)
        (-(LinearMap.toContinuousLinearMap (complexHessian U z.2)).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))) z :=
      (hgrad_d.comp z (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt).neg
    have hsnd : HasFDerivAt (fun w : (Fin n → ℂ) × (Fin n → ℂ) ↦ w.1)
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)) z :=
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt
    have hpair : HasFDerivAt (hamVec U)
        ((-(LinearMap.toContinuousLinearMap (complexHessian U z.2)).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))).prod
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))) z :=
      hfst.prodMk hsnd
    rw [hpair.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rw [matToPhaseCLM_hamMatrix_apply]
    rfl
  rwa [hderiv_eq] at hstrict

/-- Infinitesimal symplecticity of `Dynamics.hamMatrix U q`: $A^T J + J A = 0$ whenever $U$ is
complex-analytic at $q$. -/
theorem hamMatrix_infinitesimalSymplectic {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {q : Fin n → ℂ}
    (hU : AnalyticAt ℂ U q) :
    (hamMatrix U q)ᵀ * symplecticJ n + symplecticJ n * hamMatrix U q = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fintype.sum_sum_type]
  rcases i with a | a <;> rcases j with b | b
  · simp only [hamMatrix_inl_inl, hamMatrix_inr_inl, symplecticJ_inl_inl, symplecticJ_inr_inl,
      symplecticJ_inl_inr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, mul_ite, one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  · simp [hamMatrix_inl_inl, hamMatrix_inr_inl, hamMatrix_inl_inr, hamMatrix_inr_inr,
      symplecticJ_inl_inl, symplecticJ_inr_inr]
  · simp [hamMatrix_inl_inl, hamMatrix_inr_inl, hamMatrix_inl_inr, hamMatrix_inr_inr,
      symplecticJ_inl_inl, symplecticJ_inr_inr]
  · simp only [hamMatrix_inl_inr, hamMatrix_inr_inr, symplecticJ_inl_inr, symplecticJ_inr_inr,
      symplecticJ_inr_inl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      mul_ite, ite_mul, mul_neg, mul_one, one_mul, neg_neg, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [complexHessian_symm_of_analyticAt hU b a]
    ring

/-- The complex Poisson bracket with the natural Hamiltonian equals the directional derivative along
`Dynamics.hamVec U`: $\{F, H\}(z) = DF(z)(X_H(z))$. -/
theorem complexPoissonBracket_naturalHamiltonian {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {z : (Fin n → ℂ) × (Fin n → ℂ)}
    (hU : AnalyticAt ℂ U z.2) :
    complexPoissonBracket F (naturalHamiltonian U) z = fderiv ℂ F z (hamVec U z) := by
  have hT_d : HasFDerivAt (complexKineticEnergy (n := n))
      (∑ j : Fin n, z.1 j •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j) z.1 := by
    have hsum : HasFDerivAt (fun p : Fin n → ℂ ↦ ∑ j : Fin n, p j ^ 2)
        (∑ j : Fin n, (2 * z.1 j) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j) z.1 := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt
          (x := z.1)).pow 2
      convert h using 1
      · rfl
      · apply ContinuousLinearMap.ext; intro v
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul := hsum.const_mul (2 : ℂ)⁻¹
    rw [complexKineticEnergy_def]
    convert hmul using 1
    apply ContinuousLinearMap.ext; intro v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hH_d : HasFDerivAt (naturalHamiltonian U)
      ((∑ j : Fin n, z.1 j •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)) +
        (fderiv ℂ U z.2).comp (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))) z :=
    (hT_d.comp z (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt).add
      (hU.differentiableAt.hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)).hasFDerivAt)
  have hHp : ∀ j : Fin n,
      fderiv ℂ (naturalHamiltonian U) z (Pi.single j 1, 0) = z.1 j := fun j ↦ by
    rw [hH_d.fderiv]
    simp [Pi.single_apply]
  have hHq : ∀ j : Fin n,
      fderiv ℂ (naturalHamiltonian U) z (0, Pi.single j 1) = complexGrad U z.2 j := fun j ↦ by
    rw [hH_d.fderiv]
    simp [complexGrad_apply]
  have hX_decomp : hamVec U z =
      ∑ j : Fin n, ((-complexGrad U z.2 j) • (Pi.single j (1 : ℂ), (0 : Fin n → ℂ)) +
        z.1 j • ((0 : Fin n → ℂ), Pi.single j (1 : ℂ))) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [complexPoissonBracket_apply, hX_decomp, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hHp j, hHq j, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

end HamiltonianVectorField

section OdePrimitives

private abbrev MatFun (n : ℕ) := (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℂ

private def matFunMul {n : ℕ} (A B : MatFun n) : MatFun n :=
  fun i j ↦ ∑ k : Fin n ⊕ Fin n, A i k * B k j

private def matFunOne (n : ℕ) : MatFun n :=
  fun i j ↦ if i = j then 1 else 0

private lemma matFun_norm_le_iff {n : ℕ} {A : MatFun n} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i j, ‖A i j‖ ≤ c := by
  simp only [pi_norm_le_iff_of_nonneg hc]

private lemma matFun_entry_norm_le {n : ℕ} (A : MatFun n) (i j : Fin n ⊕ Fin n) :
    ‖A i j‖ ≤ ‖A‖ :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

private lemma matFunMul_norm_le {n : ℕ} (A B : MatFun n) :
    ‖matFunMul A B‖ ≤ ((2 * n + 1 : ℕ) : ℝ) * ‖A‖ * ‖B‖ := by
  rw [matFun_norm_le_iff (by positivity)]
  intro i j
  calc
    ‖matFunMul A B i j‖ = ‖∑ k : Fin n ⊕ Fin n, A i k * B k j‖ := rfl
    _ ≤ ∑ k : Fin n ⊕ Fin n, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin n ⊕ Fin n, ‖A i k‖ * ‖B k j‖ := by simp
    _ ≤ ∑ _k : Fin n ⊕ Fin n, ‖A‖ * ‖B‖ :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul (matFun_entry_norm_le A i k) (matFun_entry_norm_le B k j)
          (norm_nonneg _) (norm_nonneg _)
    _ = ((2 * n : ℕ) : ℝ) * (‖A‖ * ‖B‖) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    _ ≤ ((2 * n + 1 : ℕ) : ℝ) * ‖A‖ * ‖B‖ := by
      have hle : ((2 * n : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (2 * n)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma matFunOne_norm_le (n : ℕ) : ‖matFunOne n‖ ≤ 1 := by
  rw [matFun_norm_le_iff zero_le_one]
  intro i j
  by_cases h : i = j <;> simp [matFunOne, h]

private lemma matFunMul_sub_right {n : ℕ} (A B C : MatFun n) :
    matFunMul A B - matFunMul A C = matFunMul A (B - C) := by
  ext i j; simp [matFunMul, mul_sub, Finset.sum_sub_distrib]

private lemma matFunMul_assoc {n : ℕ} (A B C : MatFun n) :
    matFunMul (matFunMul A B) C = matFunMul A (matFunMul B C) := by
  have h := Matrix.mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C)
  ext i j
  simpa [matFunMul, Matrix.mul_apply] using congrFun (congrFun h i) j

private lemma matFunOne_mul {n : ℕ} (A : MatFun n) : matFunMul (matFunOne n) A = A := by
  ext i j; simp [matFunMul, matFunOne]

lemma hasDerivWithinAt_Icc_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ f₂ : ℝ → E} {v : ℝ → E} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : EqOn f f₁ (Icc a m)) (h2 : EqOn f f₂ (Icc m b))
    (hd1 : ∀ t ∈ Icc a m, HasDerivWithinAt f₁ (v t) (Icc a m) t)
    (hd2 : ∀ t ∈ Icc m b, HasDerivWithinAt f₂ (v t) (Icc m b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) (Icc a b) t := by
  intro t ht
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · have hmem : t ∈ Icc a m := ⟨ht.1, hlt.le⟩
    have hd := (hd1 t hmem).congr h1 (h1 hmem)
    have hnhds : Icc a m ∈ 𝓝[Icc a b] t := by
      rw [mem_nhdsWithin]
      exact ⟨Iio m, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
    exact hd.mono_of_mem_nhdsWithin hnhds
  · have hmem1 : t ∈ Icc a t := ⟨ham, le_rfl⟩
    have hmem2 : t ∈ Icc t b := ⟨le_rfl, hmb⟩
    have hda := (hd1 t hmem1).congr h1 (h1 hmem1)
    have hdb := (hd2 t hmem2).congr h2 (h2 hmem2)
    rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact hda.union hdb
  · have hmem : t ∈ Icc m b := ⟨hgt.le, ht.2⟩
    have hd := (hd2 t hmem).congr h2 (h2 hmem)
    have hnhds : Icc m b ∈ 𝓝[Icc a b] t := by
      rw [mem_nhdsWithin]
      exact ⟨Ioi m, isOpen_Ioi, hgt, fun u hu ↦ ⟨hu.1.le, hu.2.2⟩⟩
    exact hd.mono_of_mem_nhdsWithin hnhds

lemma hasDerivWithinAt_mat_mul {n : ℕ}
    {Y Z : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {Y' Z' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ i j, HasDerivWithinAt (fun u ↦ Y u i j) (Y' i j) s t)
    (hZ : ∀ i j, HasDerivWithinAt (fun u ↦ Z u i j) (Z' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (Y u * Z u) i j) ((Y' * Z t + Y t * Z') i j) s t := by
  intro i j
  have hsum : HasDerivWithinAt (fun u ↦ ∑ k : Fin n ⊕ Fin n, Y u i k * Z u k j)
      (∑ k : Fin n ⊕ Fin n, (Y' i k * Z t k j + Y t i k * Z' k j)) s t :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hY i k).mul (hZ k j)
  convert hsum using 1
  · ext u; simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

lemma isConst_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hd u hu).differentiableWithinAt)
    (fun u hu ↦ by
      rw [((hd u hu).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_Icc hab u hu)]
      ext; simp)
    ht (left_mem_Icc.mpr hab.le)

private lemma exists_matFun_ode_short {n : ℕ} {Af : ℝ → MatFun n} {a b : ℝ} {M : ℝ≥0}
    (hab : a ≤ b) (hAf : ContinuousOn Af (Icc a b))
    (hM : ∀ t ∈ Icc a b, ‖Af t‖ ≤ M)
    (hshort : 2 * ((2 * n + 1 : ℕ) : ℝ) * (M : ℝ) * (b - a) ≤ 1) :
    ∃ Y : ℝ → MatFun n, Y a = matFunOne n ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt Y (matFunMul (Af t) (Y t)) (Icc a b) t := by
  let C : ℝ≥0 := (2 * n + 1 : ℕ)
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hpl : IsPicardLindelof (fun t Y ↦ matFunMul (Af t) Y) t₀ (matFunOne n) 1 0
      (2 * C * M) (C * M) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun Y₁ _ Y₂ _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, matFunMul_sub_right]
      calc
        ‖matFunMul (Af t) (Y₁ - Y₂)‖ ≤ (C : ℝ) * ‖Af t‖ * ‖Y₁ - Y₂‖ :=
          matFunMul_norm_le _ _
        _ ≤ (C : ℝ) * (M : ℝ) * ‖Y₁ - Y₂‖ := by gcongr; exact hM t ht
        _ = ((C * M : ℝ≥0) : ℝ) * ‖Y₁ - Y₂‖ := by push_cast; ring
    · intro Y _
      rw [continuousOn_pi]
      intro i
      rw [continuousOn_pi]
      intro j
      exact continuousOn_finsetSum _ fun k _ ↦
        ((continuousOn_pi.mp ((continuousOn_pi.mp hAf) i)) k).mul continuousOn_const
    · intro t ht Y hY
      have hY_norm : ‖Y‖ ≤ 2 := by
        have hdist : ‖Y - matFunOne n‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hY
        calc
          ‖Y‖ = ‖(Y - matFunOne n) + matFunOne n‖ := by abel_nf
          _ ≤ ‖Y - matFunOne n‖ + ‖matFunOne n‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add hdist (matFunOne_norm_le n)
          _ = 2 := by norm_num
      calc
        ‖matFunMul (Af t) Y‖ ≤ (C : ℝ) * ‖Af t‖ * ‖Y‖ := matFunMul_norm_le _ _
        _ ≤ (C : ℝ) * (M : ℝ) * 2 := by gcongr; exact hM t ht
        _ = ((2 * C * M : ℝ≥0) : ℝ) := by push_cast; ring
    · have hmax : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) = b - a := by
        simp [t₀, sub_self, sub_nonneg.mpr hab]
      rw [hmax]
      simpa [C, mul_assoc] using hshort
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_matFun_ode_steps {n : ℕ} (N : ℕ) :
    ∀ {Af : ℝ → MatFun n} {a b : ℝ} {M : ℝ≥0},
      a ≤ b → ContinuousOn Af (Icc a b) → (∀ t ∈ Icc a b, ‖Af t‖ ≤ M) →
      2 * ((2 * n + 1 : ℕ) : ℝ) * (M : ℝ) * (b - a) ≤ (N + 1 : ℕ) →
      ∃ Y : ℝ → MatFun n, Y a = matFunOne n ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt Y (matFunMul (Af t) (Y t)) (Icc a b) t := by
  induction N with
  | zero =>
    intro Af a b M hab hAf hM hbound
    exact exists_matFun_ode_short hab hAf hM (by simpa using hbound)
  | succ N ih =>
    intro Af a b M hab hAf hM hbound
    let m : ℝ := a + (b - a) / ((N + 2 : ℕ) : ℝ)
    have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have ham : a ≤ m := by
      dsimp [m]; linarith [div_nonneg (sub_nonneg.mpr hab) hpos.le]
    have hmb : m ≤ b := by
      dsimp [m]
      have h1 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 2)
      linarith [div_le_self (sub_nonneg.mpr hab) h1]
    have hsub1 : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hmb
    have hsub2 : Icc m b ⊆ Icc a b := Icc_subset_Icc_left ham
    have hshort1 : 2 * ((2 * n + 1 : ℕ) : ℝ) * (M : ℝ) * (m - a) ≤ 1 := by
      have hma : m - a = (b - a) / ((N + 2 : ℕ) : ℝ) := by simp [m]
      rw [hma, ← mul_div_assoc, div_le_one hpos]
      exact_mod_cast hbound
    have hbound2 : 2 * ((2 * n + 1 : ℕ) : ℝ) * (M : ℝ) * (b - m) ≤ (N + 1 : ℕ) := by
      have hbm : b - m = (b - a) * ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
        dsimp [m]; field_simp [hpos.ne']; push_cast; ring
      rw [hbm, ← mul_div_assoc, div_le_iff₀ hpos]
      have h1 : 2 * ((2 * n + 1 : ℕ) : ℝ) * (M : ℝ) * (b - a) ≤ ((N + 2 : ℕ) : ℝ) := by
        exact_mod_cast hbound
      nlinarith [Nat.cast_nonneg (α := ℝ) (N + 1)]
    obtain ⟨Y₁, hY₁_init, hY₁_d⟩ :=
      exists_matFun_ode_short ham (hAf.mono hsub1) (fun t ht ↦ hM t (hsub1 ht)) hshort1
    obtain ⟨Y₂, hY₂_init, hY₂_d⟩ :=
      ih hmb (hAf.mono hsub2) (fun t ht ↦ hM t (hsub2 ht)) hbound2
    let Y : ℝ → MatFun n := fun t ↦ if t ≤ m then Y₁ t else matFunMul (Y₂ t) (Y₁ m)
    have hY_left : EqOn Y Y₁ (Icc a m) := fun t ht ↦ by simp [Y, ht.2]
    have hY_right : EqOn Y (fun t ↦ matFunMul (Y₂ t) (Y₁ m)) (Icc m b) := by
      intro t ht
      by_cases htm : t ≤ m
      · have hteq : t = m := le_antisymm htm ht.1
        subst hteq; simp [Y, hY₂_init, matFunOne_mul]
      · simp [Y, htm]
    have hY₂_mul_d : ∀ t ∈ Icc m b,
        HasDerivWithinAt (fun u ↦ matFunMul (Y₂ u) (Y₁ m))
          (matFunMul (Af t) (matFunMul (Y₂ t) (Y₁ m))) (Icc m b) t := by
      intro t ht
      rw [hasDerivWithinAt_pi]
      intro i
      rw [hasDerivWithinAt_pi]
      intro j
      have hd := hasDerivWithinAt_mat_mul
        (Y := fun u ↦ Matrix.of (Y₂ u))
        (Y' := Matrix.of (matFunMul (Af t) (Y₂ t)))
        (Z := fun _ ↦ Matrix.of (Y₁ m)) (Z' := 0)
        (fun r s ↦ (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp (hY₂_d t ht)) r)) s)
        (fun r s ↦ hasDerivWithinAt_const t (Icc m b) (Y₁ m r s)) i j
      convert hd using 1
      · ext u; simp [matFunMul, Matrix.mul_apply]
      · rw [← matFunMul_assoc]; simp [matFunMul, Matrix.mul_apply]
    refine ⟨Y, by simp [Y, ham, hY₁_init], ?_⟩
    exact hasDerivWithinAt_Icc_glue ham hmb hY_left hY_right
      (v := fun t ↦ matFunMul (Af t) (Y t))
      (fun t ht ↦ by rw [hY_left ht]; exact hY₁_d t ht)
      (fun t ht ↦ by rw [hY_right ht]; exact hY₂_mul_d t ht)

/-- Global existence on $[0, 1]$ for a linear matrix ODE $\dot{M}(t) = A(t) M(t)$ with $M(0) = I$
and continuous $2n \times 2n$ coefficient matrix $A$. -/
theorem exists_mat_linearODE_Icc {n : ℕ}
    {A : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc (0 : ℝ) 1)) :
    ∃ M : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, M 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun u ↦ M u i j) ((A t * M t) i j) (Icc 0 1) t := by
  let Af : ℝ → MatFun n := fun t i j ↦ A t i j
  have hAf : ContinuousOn Af (Icc 0 1) := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j; exact hA i j
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hAf
  let M_b : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖Af t‖ ≤ M_b := fun t ht ↦
    (hB t ht).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ((2 * n + 1 : ℕ) : ℝ) * (M_b : ℝ) * (1 - 0))
  obtain ⟨Y, hY0, hYd⟩ := exists_matFun_ode_steps N zero_le_one hAf hM
    (hN.trans (by exact_mod_cast Nat.le_succ N))
  refine ⟨fun t ↦ Matrix.of (Y t), ?_, fun t ht i j ↦ ?_⟩
  · ext i j; simp [hY0, matFunOne, Matrix.one_apply]
  · have hd := (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp (hYd t ht)) i)) j
    have heq : (A t * Matrix.of (Y t)) i j = matFunMul (Af t) (Y t) i j := by
      rw [Matrix.mul_apply]; rfl
    rwa [heq]

private lemma picard_short_step_with_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {a b : ℝ} {z₀ : E} {rad L K : ℝ≥0}
    (hab : a ≤ b)
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith L (f t) (closedBall z₀ rad))
    (hcont : ∀ x ∈ closedBall z₀ rad, ContinuousOn (fun t ↦ f t x) (Icc a b))
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall z₀ rad, ‖f t x‖ ≤ K)
    (hmul : (K : ℝ) * (b - a) ≤ rad) :
    ∃ α : ℝ → E, α a = z₀ ∧
      (∀ t ∈ Icc a b, α t ∈ closedBall z₀ rad) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t) := by
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hpl : IsPicardLindelof f t₀ z₀ rad 0 K L := by
    refine ⟨hlip, hcont, hbound, ?_⟩
    have hmax : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) = b - a := by
      simp [t₀, sub_self, sub_nonneg.mpr hab]
    rw [hmax]; simpa using hmul
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_,
    fun t _ ↦ α.compProj_mem_closedBall hpl.mul_max_le, fun t ht ↦ ?_⟩
  · change α.compProj (t₀ : ℝ) = z₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) z₀ ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Grönwall distance estimate between two solutions of $\dot{\gamma} = f(t, \gamma)$ lying in a
time-dependent domain on which $f(t, \cdot)$ is $L$-Lipschitz. -/
theorem gronwall_ode_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {S : ℝ → Set E} {a b : ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc a b,
      ∀ x ∈ S t, ∀ y ∈ S t, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    {γ₁ γ₂ : ℝ → E}
    (hmem₁ : ∀ t ∈ Icc a b, γ₁ t ∈ S t) (hmem₂ : ∀ t ∈ Icc a b, γ₂ t ∈ S t)
    (hd₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (f t (γ₁ t)) (Icc a b) t)
    (hd₂ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (f t (γ₂ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b,
      ‖γ₁ t - γ₂ t‖ ≤ ‖γ₁ a - γ₂ a‖ * Real.exp (L * (t - a)) := by
  intro t ht
  have hcont : ContinuousOn (fun u ↦ γ₁ u - γ₂ u) (Icc a b) :=
    ContinuousOn.sub (fun u hu ↦ (hd₁ u hu).continuousWithinAt)
      (fun u hu ↦ (hd₂ u hu).continuousWithinAt)
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun u ↦ γ₁ u - γ₂ u) (f' := fun u ↦ f u (γ₁ u) - f u (γ₂ u))
    (δ := ‖γ₁ a - γ₂ a‖) (K := L) (ε := 0) (a := a) (b := b)
    hcont
    (fun u hu ↦ by
      have hI : Icc a b ∈ 𝓝[Ici u] u := by
        rw [mem_nhdsWithin]
        refine ⟨Ioo (a - 1) b, isOpen_Ioo, ⟨by linarith [hu.1], hu.2⟩, fun v hv ↦ ?_⟩
        have hv2 : u ≤ v := hv.2
        exact ⟨by linarith [hu.1, hv2], hv.1.2.le⟩
      have hdsub := (hd₁ u ⟨hu.1, hu.2.le⟩).sub (hd₂ u ⟨hu.1, hu.2.le⟩)
      exact hdsub.mono_of_mem_nhdsWithin hI)
    le_rfl
    (fun u hu ↦ by
      have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.le⟩
      simpa [add_zero] using hlip u hu' (γ₁ u) (hmem₁ u hu') (γ₂ u) (hmem₂ u hu'))
    t ht
  simpa [gronwallBound_ε0] using hbound

/-- Stepwise tube-ODE existence along a reference solution $Z : [0, 1] \to E$: any initial point
sufficiently close to $Z(0)$ admits a solution on $[0, k/N]$ staying inside the $\delta$-tube
around $Z$. -/
theorem exists_tube_ode_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {Z : ℝ → E} {δ : ℝ} {L K : ℝ≥0}
    (hδ : 0 < δ)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith L (f t) (closedBall (Z t) δ))
    (hcont : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (Z t₀) δ,
      ContinuousOn (fun t ↦ f t x) (Icc 0 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (Z t) δ, ‖f t x‖ ≤ K)
    (hZ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (f t (Z t)) (Icc 0 1) t)
    {N : ℕ} (hN : 0 < N)
    (hZ_osc : ∀ j : ℕ, j < N → ∀ t ∈ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N),
      dist (Z t) (Z ((j : ℝ) / N)) ≤ δ / 4)
    (hstep : (K : ℝ) * (1 / (N : ℝ)) ≤ δ / 2) :
    ∀ k : ℕ, k ≤ N → ∀ z : E, dist z (Z 0) < (δ / 4) * Real.exp (-(L : ℝ)) →
      ∃ γ : ℝ → E, γ 0 = z ∧
        (∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / N), γ t ∈ closedBall (Z t) δ) ∧
        (∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / N),
          HasDerivWithinAt γ (f t (γ t)) (Icc 0 ((k : ℝ) / N)) t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hz_le : dist z (Z 0) ≤ δ := by
      have hexp : Real.exp (-(L : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [L.coe_nonneg])
      have h1 : (δ / 4) * Real.exp (-(L : ℝ)) ≤ δ / 4 := by nlinarith
      linarith
    refine ⟨fun _ ↦ z, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0; exact hz_le
    · have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0
      have hsing : Icc (0 : ℝ) ((0 : ℕ) / (N : ℝ)) = {0} := by simp [Icc_self]
      rw [hsing, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
  | succ k ih =>
    intro hk z hz
    obtain ⟨γ₁, hγ₁_0, hγ₁_mem, hγ₁_d⟩ := ih (Nat.le_of_succ_le hk) z hz
    let a : ℝ := (k : ℝ) / N
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have h0a : 0 ≤ a := by dsimp [a]; positivity
    have hab : a ≤ b := by
      dsimp [a, b]; gcongr; exact_mod_cast Nat.le_succ k
    have hb1 : b ≤ 1 := by
      dsimp [b]; rw [div_le_one hNpos]; exact_mod_cast hk
    have ha1 : a ≤ 1 := hab.trans hb1
    have hsub0a : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc_right ha1
    have hsubab : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc h0a hb1
    have hdist_a : dist (γ₁ a) (Z a) ≤ δ / 4 := by
      have hgron := gronwall_ode_dist (a := 0) (b := a) (L := (L : ℝ)) L.coe_nonneg
        (S := fun t ↦ closedBall (Z t) δ)
        (fun t ht x hx y hy ↦ by
          simpa [dist_eq_norm] using (hlip t (hsub0a ht)).dist_le_mul x hx y hy)
        hγ₁_mem (fun t _ ↦ mem_closedBall_self hδ.le)
        hγ₁_d (fun t ht ↦ (hZ_d t (hsub0a ht)).mono hsub0a)
        a ⟨h0a, le_rfl⟩
      rw [hγ₁_0, sub_zero, ← dist_eq_norm, ← dist_eq_norm] at hgron
      have hexp_le : Real.exp ((L : ℝ) * a) ≤ Real.exp (L : ℝ) :=
        Real.exp_le_exp.mpr (by nlinarith [L.coe_nonneg, ha1])
      calc
        dist (γ₁ a) (Z a) ≤ dist z (Z 0) * Real.exp ((L : ℝ) * a) := hgron
        _ ≤ ((δ / 4) * Real.exp (-(L : ℝ))) * Real.exp (L : ℝ) :=
          mul_le_mul hz.le hexp_le (Real.exp_pos _).le (by positivity)
        _ = δ / 4 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hball_sub : ∀ t ∈ Icc a b, closedBall (γ₁ a) (δ / 2) ⊆ closedBall (Z t) δ := by
      intro t ht x hx
      rw [mem_closedBall] at hx ⊢
      have hosc := hZ_osc k (Nat.lt_of_succ_le hk) t ht
      calc
        dist x (Z t) ≤ dist x (γ₁ a) + dist (γ₁ a) (Z t) := dist_triangle _ _ _
        _ ≤ dist x (γ₁ a) + (dist (γ₁ a) (Z a) + dist (Z a) (Z t)) := by
          gcongr; exact dist_triangle _ _ _
        _ ≤ δ / 2 + (δ / 4 + δ / 4) := by
          rw [dist_comm (Z a) (Z t)]; linarith
        _ = δ := by ring
    have hrad_nn : 0 ≤ δ / 2 := by positivity
    let rad : ℝ≥0 := ⟨δ / 2, hrad_nn⟩
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp [a, b]; push_cast; field_simp [hNpos.ne']; ring
    obtain ⟨γ₂, hγ₂_a, hγ₂_ball, hγ₂_d⟩ :=
      picard_short_step_with_ball (z₀ := γ₁ a) (rad := rad)
      (L := L) (K := K) hab
      (fun t ht ↦ (hlip t (hsubab ht)).mono (hball_sub t ht))
      (fun x hx ↦ (hcont a ⟨h0a, ha1⟩ x (by
        rw [mem_closedBall] at hx ⊢
        change dist x (γ₁ a) ≤ δ / 2 at hx
        calc
          dist x (Z a) ≤ dist x (γ₁ a) + dist (γ₁ a) (Z a) := dist_triangle _ _ _
          _ ≤ δ / 2 + δ / 4 := by linarith
          _ ≤ δ := by linarith)).mono hsubab)
      (fun t ht x hx ↦ hbound t (hsubab ht) x (hball_sub t ht hx))
      (by change (K : ℝ) * (b - a) ≤ δ / 2; rw [hba]; exact hstep)
    let γ : ℝ → E := fun t ↦ if t ≤ a then γ₁ t else γ₂ t
    have hleft : EqOn γ γ₁ (Icc 0 a) := fun t ht ↦ by simp [γ, ht.2]
    have hright : EqOn γ γ₂ (Icc a b) := by
      intro t ht
      by_cases hta : t ≤ a
      · have hteq : t = a := le_antisymm hta ht.1
        subst hteq; simp [γ, hγ₂_a]
      · simp [γ, hta]
    refine ⟨γ, by simp [γ, h0a, hγ₁_0], fun t ht ↦ ?_, ?_⟩
    · by_cases hta : t ≤ a
      · simp only [γ, hta, ↓reduceIte]; exact hγ₁_mem t ⟨ht.1, hta⟩
      · simp only [γ, hta, ↓reduceIte]
        exact hball_sub t ⟨le_of_not_ge hta, ht.2⟩ (hγ₂_ball t ⟨le_of_not_ge hta, ht.2⟩)
    · exact hasDerivWithinAt_Icc_glue h0a hab hleft hright
        (v := fun t ↦ f t (γ t))
        (fun t ht ↦ by rw [hleft ht]; exact hγ₁_d t ht)
        (fun t ht ↦ by rw [hright ht]; exact hγ₂_d t ht)

end OdePrimitives

section MeromorphicTransportHelpers

/-- Identity theorem on a phase-space open ball: a holomorphic function vanishing on a nonempty
open subset of a ball vanishes identically on the ball. -/
theorem analytic_ball_zero_of_open_subset {n : ℕ}
    {z₀ : (Fin n → ℂ) × (Fin n → ℂ)} {ρ : ℝ}
    {g : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    (hg : DifferentiableOn ℂ g (ball z₀ ρ))
    {U₀ : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hU₀_open : IsOpen U₀)
    (hU₀_sub : U₀ ⊆ ball z₀ ρ) (hU₀_ne : U₀.Nonempty)
    (hzero : ∀ z ∈ U₀, g z = 0) :
    ∀ z ∈ ball z₀ ρ, g z = 0 := by
  obtain ⟨a, ha⟩ := hU₀_ne
  intro b hb
  let aff : ℂ → (Fin n → ℂ) × (Fin n → ℂ) := fun ζ ↦ a + ζ • (b - a)
  let S : Set ℂ := aff ⁻¹' ball z₀ ρ
  have haff_cont : Continuous aff :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hS_open : IsOpen S := isOpen_ball.preimage haff_cont
  have hS_conv : Convex ℝ S := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ t₁ t₂ ht₁ ht₂ hsum
    change aff (t₁ • ζ₁ + t₂ • ζ₂) ∈ ball z₀ ρ
    have hsumC : (t₁ : ℂ) + (t₂ : ℂ) = 1 := by exact_mod_cast hsum
    have heq : aff (t₁ • ζ₁ + t₂ • ζ₂) = t₁ • aff ζ₁ + t₂ • aff ζ₂ := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · change a.1 i + ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.1 i - a.1 i) =
            (t₁ : ℂ) * (a.1 i + ζ₁ * (b.1 i - a.1 i)) +
            (t₂ : ℂ) * (a.1 i + ζ₂ * (b.1 i - a.1 i))
        calc
          a.1 i + ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.1 i - a.1 i)
              = ((t₁ : ℂ) + (t₂ : ℂ)) * a.1 i +
                  ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.1 i - a.1 i) := by
                    rw [hsumC, one_mul]
          _ = (t₁ : ℂ) * (a.1 i + ζ₁ * (b.1 i - a.1 i)) +
                (t₂ : ℂ) * (a.1 i + ζ₂ * (b.1 i - a.1 i)) := by ring
      · change a.2 i + ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.2 i - a.2 i) =
            (t₁ : ℂ) * (a.2 i + ζ₁ * (b.2 i - a.2 i)) +
            (t₂ : ℂ) * (a.2 i + ζ₂ * (b.2 i - a.2 i))
        calc
          a.2 i + ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.2 i - a.2 i)
              = ((t₁ : ℂ) + (t₂ : ℂ)) * a.2 i +
                  ((t₁ : ℂ) * ζ₁ + (t₂ : ℂ) * ζ₂) * (b.2 i - a.2 i) := by
                    rw [hsumC, one_mul]
          _ = (t₁ : ℂ) * (a.2 i + ζ₁ * (b.2 i - a.2 i)) +
                (t₂ : ℂ) * (a.2 i + ζ₂ * (b.2 i - a.2 i)) := by ring
    rw [heq]
    exact (convex_ball z₀ ρ) hζ₁ hζ₂ ht₁ ht₂ hsum
  have h0S : (0 : ℂ) ∈ S := by simpa [S, aff] using hU₀_sub ha
  have h1S : (1 : ℂ) ∈ S := by simpa [S, aff] using hb
  have haff_diff : Differentiable ℂ aff :=
    (differentiable_const a).add (differentiable_id.smul_const (b - a))
  have hcomp_diff : DifferentiableOn ℂ (g ∘ aff) S :=
    hg.comp haff_diff.differentiableOn fun _ h ↦ h
  have hcomp_an : AnalyticOnNhd ℂ (g ∘ aff) S := hcomp_diff.analyticOnNhd hS_open
  have hev : g ∘ aff =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hnhds : aff ⁻¹' U₀ ∈ 𝓝 (0 : ℂ) :=
      (hU₀_open.preimage haff_cont).mem_nhds (by simpa [aff] using ha)
    filter_upwards [hnhds] with ζ hζ
    exact hzero (aff ζ) hζ
  have hall := hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected
    h0S hev
  simpa [aff] using hall h1S

/-- On any local quotient chart $(W, P, Q)$ of a complex-meromorphic first integral $F = P/Q$,
the numerator $Q \cdot DP(X_H) - P \cdot DQ(X_H)$ vanishes identically on $W$. -/
theorem meromorphic_poisson_num_eq_zero {n : ℕ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    {R W : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {P Q : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    (hFI : IsComplexMeromorphicFirstIntegral (naturalHamiltonian U) F (complexPhaseDomain Ω) R)
    (hW_open : IsOpen W) (hW_sub : W ⊆ complexPhaseDomain Ω)
    (hP : AnalyticOnNhd ℂ P W) (hQ : AnalyticOnNhd ℂ Q W)
    (hPQ : ∀ x ∈ W ∩ R, Q x ≠ 0 ∧ Q x * F x = P x) :
    ∀ x ∈ W, Q x * fderiv ℂ P x (hamVec U x) - P x * fderiv ℂ Q x (hamVec U x) = 0 := by
  let ω : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ :=
    fun x ↦ Q x * fderiv ℂ P x (hamVec U x) - P x * fderiv ℂ Q x (hamVec U x)
  have hω_cont : ContinuousOn ω W := by
    have hX_cont : ContinuousOn (hamVec U) W :=
      (analyticOnNhd_hamVec hΩ hU).continuousOn.mono hW_sub
    have hDP_cont : ContinuousOn (fderiv ℂ P) W := (hP.fderiv_of_isOpen hW_open).continuousOn
    have hDQ_cont : ContinuousOn (fderiv ℂ Q) W := (hQ.fderiv_of_isOpen hW_open).continuousOn
    have h1 : ContinuousOn (fun x ↦ fderiv ℂ P x (hamVec U x)) W :=
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hDP_cont.prodMk hX_cont))
    have h2 : ContinuousOn (fun x ↦ fderiv ℂ Q x (hamVec U x)) W :=
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hDQ_cont.prodMk hX_cont))
    exact (hQ.continuousOn.mul h1).sub (hP.continuousOn.mul h2)
  have hω_WR : ∀ x ∈ W ∩ R, ω x = 0 := by
    intro x hx
    have hQx : Q x ≠ 0 := (hPQ x hx).1
    have hWR_open : IsOpen (W ∩ R) := hW_open.inter hFI.meromorphicOn.isOpen_regularLocus
    have heq : F =ᶠ[𝓝 x] fun y ↦ P y / Q y := by
      filter_upwards [hWR_open.mem_nhds hx] with y hy
      exact eq_div_of_mul_eq (hPQ y hy).1 (by rw [mul_comm]; exact (hPQ y hy).2)
    have hdiv_d : HasFDerivAt (fun y ↦ P y / Q y)
        (((Q x) ^ 2)⁻¹ • (Q x • fderiv ℂ P x - P x • fderiv ℂ Q x)) x := by
      have hQinv : HasFDerivAt (fun y ↦ (Q y)⁻¹)
          ((-(Q x ^ 2)⁻¹) • fderiv ℂ Q x) x := by
        have h : HasFDerivAt (fun y ↦ (Q y)⁻¹)
            ((ContinuousLinearMap.toSpanSingleton ℂ (-(Q x ^ 2)⁻¹)).comp (fderiv ℂ Q x)) x :=
          (hasDerivAt_inv hQx).hasFDerivAt.comp x ((hQ x hx.1).differentiableAt.hasFDerivAt)
        convert h using 1
        apply ContinuousLinearMap.ext; intro v
        simp [smul_eq_mul]; ring
      have h1 := ((hP x hx.1).differentiableAt.hasFDerivAt).mul hQinv
      have hfun : (fun y ↦ P y / Q y) = fun y ↦ P y * (Q y)⁻¹ := by
        ext y; exact div_eq_mul_inv (P y) (Q y)
      rw [hfun]
      convert h1 using 1
      apply ContinuousLinearMap.ext; intro v
      simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
      field_simp [hQx]
      ring
    have hF_d : HasFDerivAt F
        (((Q x) ^ 2)⁻¹ • (Q x • fderiv ℂ P x - P x • fderiv ℂ Q x)) x :=
      hdiv_d.congr_of_eventuallyEq heq
    have hbr : complexPoissonBracket F (naturalHamiltonian U) x = 0 :=
      hFI.poissonBracket_eq_zero x hx.2
    rw [complexPoissonBracket_naturalHamiltonian
      (hU x.2 (mem_complexPhaseDomain_iff.mp (hW_sub hx.1))),
      hF_d.fderiv] at hbr
    simp only [smul_apply, sub_apply, smul_eq_mul] at hbr
    have hsq : ((Q x) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hQx)
    exact (mul_eq_zero.mp hbr).resolve_left hsq
  intro x hx
  have hcl : x ∈ closure (W ∩ R) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hopen : IsOpen (W ∩ ball x ε) := hW_open.inter isOpen_ball
    have hmem : x ∈ W ∩ ball x ε := ⟨hx, mem_ball_self hε⟩
    have hclR : x ∈ closure R := hFI.meromorphicOn.subset_closure (hW_sub hx)
    obtain ⟨y, ⟨hyW, hyb⟩, hyR⟩ := mem_closure_iff.mp hclR (W ∩ ball x ε) hopen hmem
    exact ⟨y, ⟨hyW, hyR⟩, by simpa [dist_comm] using hyb⟩
  have hcont_at : ContinuousAt ω x := hω_cont.continuousAt (hW_open.mem_nhds hx)
  have hne : (𝓝[W ∩ R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique' hne (hcont_at.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hω_WR y hy).symm))

/-- Pullback of a dense open regular locus $R$ through a local diffeomorphism with invertible
matrix differential remains open and nonempty on any nonempty open subset of its source. -/
lemma open_preimage_nonempty_of_equiv {n : ℕ}
    {D R V : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    {f : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ))}
    {A : GL (Fin n ⊕ Fin n) ℂ} {z₀ : (Fin n → ℂ) × (Fin n → ℂ)}
    (hR_open : IsOpen R) (hDR : D ⊆ closure R)
    (hf : HasStrictFDerivAt f ((glToPhaseCLE A :
      ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)))) z₀)
    (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_sub : V ⊆ (hf.toOpenPartialHomeomorph f).source)
    (hVf_sub : f '' V ⊆ D) :
    IsOpen (V ∩ f ⁻¹' R) ∧ (V ∩ f ⁻¹' R).Nonempty := by
  let e := hf.toOpenPartialHomeomorph f
  have he_coe : (e : _ → _) = f := hf.toOpenPartialHomeomorph_coe
  have hopen : IsOpen (V ∩ f ⁻¹' R) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont : ContinuousAt f z := by
      rw [← he_coe]
      exact e.continuousOn.continuousAt (e.open_source.mem_nhds (hV_sub hz.1))
    exact Filter.inter_mem (hV_open.mem_nhds hz.1) (hcont.preimage_mem_nhds (hR_open.mem_nhds hz.2))
  have him_open : IsOpen (f '' V) := by
    rw [← he_coe]
    exact e.isOpen_image_of_subset_source hV_open hV_sub
  obtain ⟨z₁, hz₁⟩ := hV_ne
  have hy_cl : f z₁ ∈ closure R := hDR (hVf_sub (mem_image_of_mem f hz₁))
  obtain ⟨y, ⟨z, hzV, hfz⟩, hyR⟩ :=
    mem_closure_iff.mp hy_cl (f '' V) him_open (mem_image_of_mem f hz₁)
  exact ⟨hopen, ⟨z, hzV, by rwa [mem_preimage, hfz]⟩⟩

/-- Transitivity of local meromorphic equality across three holomorphic local diffeomorphisms
whose differentials lie in `GL (Fin n ⊕ Fin n) ℂ`. -/
theorem meromorphic_eq_trans {n : ℕ}
    {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    {D R : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hD : IsOpen D) (hMero : IsComplexMeromorphicOn F D R)
    {z₀ : (Fin n → ℂ) × (Fin n → ℂ)}
    {f₁ f₂ f₃ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ))}
    {A₁ A₂ A₃ : GL (Fin n ⊕ Fin n) ℂ}
    (hf₁_D : f₁ z₀ ∈ D) (hf₂_D : f₂ z₀ ∈ D) (hf₃_D : f₃ z₀ ∈ D)
    (hf₁_d : HasStrictFDerivAt f₁ (matToPhaseCLM A₁.val) z₀)
    (hf₂_d : HasStrictFDerivAt f₂ (matToPhaseCLM A₂.val) z₀)
    (hf₃_d : HasStrictFDerivAt f₃ (matToPhaseCLM A₃.val) z₀)
    (hf₁_hol : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f₁ z)
    (hf₃_hol : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f₃ z)
    (h12 : ∀ᶠ z in 𝓝 z₀, f₁ z ∈ R → f₂ z ∈ R → F (f₂ z) = F (f₁ z))
    (h23 : ∀ᶠ z in 𝓝 z₀, f₂ z ∈ R → f₃ z ∈ R → F (f₃ z) = F (f₂ z)) :
    ∀ᶠ z in 𝓝 z₀, f₁ z ∈ R → f₃ z ∈ R → F (f₃ z) = F (f₁ z) := by
  obtain ⟨W₁, P₁, Q₁, hW₁_open, hf₁W₁, hW₁_sub, hP₁, hQ₁, hPQ₁⟩ :=
    hMero.2.2.2.2 (f₁ z₀) hf₁_D
  obtain ⟨W₃, P₃, Q₃, hW₃_open, hf₃W₃, hW₃_sub, hP₃, hQ₃, hPQ₃⟩ :=
    hMero.2.2.2.2 (f₃ z₀) hf₃_D
  have hf₁_cle : HasStrictFDerivAt f₁ ((glToPhaseCLE A₁ : _ →L[ℂ] _)) z₀ := by
    rwa [← glToPhaseCLE_toCLM A₁] at hf₁_d
  have hf₂_cle : HasStrictFDerivAt f₂ ((glToPhaseCLE A₂ : _ →L[ℂ] _)) z₀ := by
    rwa [← glToPhaseCLE_toCLM A₂] at hf₂_d
  have hf₃_cle : HasStrictFDerivAt f₃ ((glToPhaseCLE A₃ : _ →L[ℂ] _)) z₀ := by
    rwa [← glToPhaseCLE_toCLM A₃] at hf₃_d
  let e₁ := hf₁_cle.toOpenPartialHomeomorph f₁
  let e₂ := hf₂_cle.toOpenPartialHomeomorph f₂
  let e₃ := hf₃_cle.toOpenPartialHomeomorph f₃
  have hnhds : ∀ᶠ z in 𝓝 z₀,
      z ∈ e₁.source ∧ z ∈ e₂.source ∧ z ∈ e₃.source ∧
      f₁ z ∈ W₁ ∧ f₂ z ∈ D ∧ f₃ z ∈ W₃ ∧
      DifferentiableAt ℂ f₁ z ∧ DifferentiableAt ℂ f₃ z ∧
      (f₁ z ∈ R → f₂ z ∈ R → F (f₂ z) = F (f₁ z)) ∧
      (f₂ z ∈ R → f₃ z ∈ R → F (f₃ z) = F (f₂ z)) := by
    filter_upwards
      [e₁.open_source.mem_nhds hf₁_cle.mem_toOpenPartialHomeomorph_source,
       e₂.open_source.mem_nhds hf₂_cle.mem_toOpenPartialHomeomorph_source,
       e₃.open_source.mem_nhds hf₃_cle.mem_toOpenPartialHomeomorph_source,
       hf₁_d.continuousAt.preimage_mem_nhds (hW₁_open.mem_nhds hf₁W₁),
       hf₂_d.continuousAt.preimage_mem_nhds (hD.mem_nhds hf₂_D),
       hf₃_d.continuousAt.preimage_mem_nhds (hW₃_open.mem_nhds hf₃W₃),
       hf₁_hol, hf₃_hol, h12, h23]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let B := ball z₀ ρ
  have hV₁ :=
    open_preimage_nonempty_of_equiv hMero.isOpen_regularLocus hMero.subset_closure hf₁_cle
    isOpen_ball ⟨z₀, mem_ball_self hρ_pos⟩ (fun z hz ↦ (hρ z hz).1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hρ z hz with ⟨_, _, _, hW1, _⟩
      exact hW₁_sub hW1)
  have hV₂ :=
    open_preimage_nonempty_of_equiv hMero.isOpen_regularLocus hMero.subset_closure hf₂_cle
    hV₁.1 hV₁.2 (fun z hz ↦ (hρ z hz.1).2.1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hρ z hz.1 with ⟨_, _, _, _, hD2, _⟩
      exact hD2)
  have hV₃ :=
    open_preimage_nonempty_of_equiv hMero.isOpen_regularLocus hMero.subset_closure hf₃_cle
    hV₂.1 hV₂.2 (fun z hz ↦ (hρ z hz.1.1).2.2.1)
    (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hρ z hz.1.1 with ⟨_, _, _, _, _, hW3, _⟩
      exact hW₃_sub hW3)
  let g : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ :=
    fun z ↦ P₃ (f₃ z) * Q₁ (f₁ z) - P₁ (f₁ z) * Q₃ (f₃ z)
  have hg_diff : DifferentiableOn ℂ g B := by
    intro z hz
    rcases hρ z hz with ⟨_, _, _, hW1, _, hW3, hdif1, hdif3, _, _⟩
    have hP₃d : DifferentiableAt ℂ (P₃ ∘ f₃) z :=
      (hP₃ (f₃ z) hW3).differentiableAt.comp z hdif3
    have hQ₁d : DifferentiableAt ℂ (Q₁ ∘ f₁) z :=
      (hQ₁ (f₁ z) hW1).differentiableAt.comp z hdif1
    have hP₁d : DifferentiableAt ℂ (P₁ ∘ f₁) z :=
      (hP₁ (f₁ z) hW1).differentiableAt.comp z hdif1
    have hQ₃d : DifferentiableAt ℂ (Q₃ ∘ f₃) z :=
      (hQ₃ (f₃ z) hW3).differentiableAt.comp z hdif3
    exact ((hP₃d.mul hQ₁d).sub (hP₁d.mul hQ₃d)).differentiableWithinAt
  have hg_zero : ∀ z ∈ B, g z = 0 := by
    refine analytic_ball_zero_of_open_subset hg_diff hV₃.1
      (fun z hz ↦ hz.1.1.1) hV₃.2 fun z hz ↦ ?_
    have hzB : z ∈ B := hz.1.1.1
    have h1R : f₁ z ∈ R := hz.1.1.2
    have h2R : f₂ z ∈ R := hz.1.2
    have h3R : f₃ z ∈ R := hz.2
    rcases hρ z hzB with ⟨_, _, _, hW1, _, hW3, _, _, h12z, h23z⟩
    have hFeq : F (f₃ z) = F (f₁ z) := (h23z h2R h3R).trans (h12z h1R h2R)
    have h1 := (hPQ₁ (f₁ z) ⟨hW1, h1R⟩).2
    have h3 := (hPQ₃ (f₃ z) ⟨hW3, h3R⟩).2
    dsimp [g]
    rw [← h1, ← h3, hFeq]; ring
  filter_upwards [ball_mem_nhds z₀ hρ_pos] with z hz h1R h3R
  rcases hρ z hz with ⟨_, _, _, hW1, _, hW3, _, _, _, _⟩
  have h1 := hPQ₁ (f₁ z) ⟨hW1, h1R⟩
  have h3 := hPQ₃ (f₃ z) ⟨hW3, h3R⟩
  have hgz : P₃ (f₃ z) * Q₁ (f₁ z) = P₁ (f₁ z) * Q₃ (f₃ z) :=
    sub_eq_zero.mp (hg_zero z hz)
  have hmul :
      (Q₁ (f₁ z) * Q₃ (f₃ z)) * F (f₃ z) =
        (Q₁ (f₁ z) * Q₃ (f₃ z)) * F (f₁ z) := by
    calc
      (Q₁ (f₁ z) * Q₃ (f₃ z)) * F (f₃ z)
          = (Q₃ (f₃ z) * F (f₃ z)) * Q₁ (f₁ z) := by ring
      _ = P₃ (f₃ z) * Q₁ (f₁ z) := by rw [h3.2]
      _ = P₁ (f₁ z) * Q₃ (f₃ z) := hgz
      _ = (Q₁ (f₁ z) * F (f₁ z)) * Q₃ (f₃ z) := by rw [h1.2]
      _ = (Q₁ (f₁ z) * Q₃ (f₃ z)) * F (f₁ z) := by ring
  exact mul_left_cancel₀ (mul_ne_zero h1.1 h3.1) hmul

/-- Composition stability of local meromorphic first-integral invariance under holomorphic local
diffeomorphisms whose differentials are invertible matrices in `GL (Fin n ⊕ Fin n) ℂ`. -/
theorem meromorphicFirstIntegral_comp_invariance {n : ℕ}
    {F : ((Fin n → ℂ) × (Fin n → ℂ)) → ℂ}
    {D R : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hD : IsOpen D) (hMero : IsComplexMeromorphicOn F D R)
    {z₀ : (Fin n → ℂ) × (Fin n → ℂ)}
    {Ψ₁ Ψ₂ : ((Fin n → ℂ) × (Fin n → ℂ)) → ((Fin n → ℂ) × (Fin n → ℂ))}
    {A₁ A₂ : GL (Fin n ⊕ Fin n) ℂ}
    (hz₀ : z₀ ∈ D) (hz₁ : Ψ₁ z₀ ∈ D) (hz₂ : Ψ₂ (Ψ₁ z₀) ∈ D)
    (hΨ₁_d : HasStrictFDerivAt Ψ₁ (matToPhaseCLM A₁.val) z₀)
    (hΨ₂_d : HasStrictFDerivAt Ψ₂ (matToPhaseCLM A₂.val) (Ψ₁ z₀))
    (hΨ₁_hol : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ Ψ₁ z)
    (hΨ₂_hol : ∀ᶠ z in 𝓝 (Ψ₁ z₀), DifferentiableAt ℂ Ψ₂ z)
    (hinv₁ : ∀ᶠ z in 𝓝 z₀, z ∈ R → Ψ₁ z ∈ R → F (Ψ₁ z) = F z)
    (hinv₂ : ∀ᶠ z in 𝓝 (Ψ₁ z₀), z ∈ R → Ψ₂ z ∈ R → F (Ψ₂ z) = F z) :
    ∀ᶠ z in 𝓝 z₀, z ∈ R → Ψ₂ (Ψ₁ z) ∈ R → F (Ψ₂ (Ψ₁ z)) = F z := by
  have hid_d : HasStrictFDerivAt (id : ((Fin n → ℂ) × (Fin n → ℂ)) → _)
      (matToPhaseCLM (1 : GL (Fin n ⊕ Fin n) ℂ).val) z₀ := by
    have h1 : matToPhaseCLM (1 : GL (Fin n ⊕ Fin n) ℂ).val =
        ContinuousLinearMap.id ℂ ((Fin n → ℂ) × (Fin n → ℂ)) := by
      apply ContinuousLinearMap.ext; intro v; exact matToPhaseCLM_one v
    rw [h1]; exact hasStrictFDerivAt_id z₀
  have hcomp_d : HasStrictFDerivAt (Ψ₂ ∘ Ψ₁) (matToPhaseCLM (A₂ * A₁).val) z₀ := by
    have hc := hΨ₂_d.comp z₀ hΨ₁_d
    have hclm : (matToPhaseCLM A₂.val).comp (matToPhaseCLM A₁.val) =
        matToPhaseCLM (A₂ * A₁).val := by
      apply ContinuousLinearMap.ext; intro v; exact (matToPhaseCLM_mul A₂.val A₁.val v).symm
    rwa [hclm] at hc
  have hcomp_hol : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (Ψ₂ ∘ Ψ₁) z := by
    filter_upwards [hΨ₁_hol, hΨ₁_d.continuousAt.eventually hΨ₂_hol] with z h1 h2
    exact h2.comp z h1
  have h23 :
      ∀ᶠ z in 𝓝 z₀,
        Ψ₁ z ∈ R → (Ψ₂ ∘ Ψ₁) z ∈ R → F ((Ψ₂ ∘ Ψ₁) z) = F (Ψ₁ z) :=
    hΨ₁_d.continuousAt.eventually hinv₂
  exact meromorphic_eq_trans hD hMero hz₀ hz₁ hz₂ hid_d hΨ₁_d hcomp_d
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_id) hcomp_hol hinv₁ h23

end MeromorphicTransportHelpers

end Dynamics
