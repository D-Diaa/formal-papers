module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import PaperLib.Probability.Malliavin.IsonormalChaos.ChaosCompleteness

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Coordinate-Free Weak Malliavin Derivative, Skorokhod Divergence, and Chaos Derivative

This module develops the coordinate-free weak Malliavin calculus on `L²(P)` and `L²(P; H)`
for an arbitrary isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` over an arbitrary real
inner product space `H` (without finite-dimensionality or separability assumptions):

1. **Weak Malliavin derivative and Skorokhod divergence**:
   `ProbabilityTheory.isonormalTestDiv`, `ProbabilityTheory.HasWeakIsonormalDeriv`,
   `ProbabilityTheory.InWeakIsonormalSobolev`, `ProbabilityTheory.weakIsonormalDeriv`,
   `ProbabilityTheory.HasIsonormalDiv`, linearity, scalar `σ(W)` density
   `ProbabilityTheory.eq_zero_of_integral_mul_admissible_eq_zero`, uniqueness, and graph
   closedness under `L²` convergence.
2. **Cylindrical Malliavin calculus**: invariance of `IsAdmissibleObservable` under
   continuous linear maps and explicit formulas for `HasWeakIsonormalDeriv` and
   `HasIsonormalDiv` on arbitrary finite-dimensional cylindrical observables `φ (W ∘ e)`.
3. **Wiener chaos derivative operator and Sobolev characterization**: for complete Hilbert
   spaces `H`, `ProbabilityTheory.isonormalChaosDerivOp` extends
   `D(I_q(h^{⊙ q})) = q I_{q-1}(h^{⊙ (q-1)}) ⊗ h` to
   `SymHilbertTensorPow H q →L[ℝ] Lp H 2 P`, yielding chaos completeness for weak
   derivatives, Parseval identity `‖DF‖² = ∑' q, q ‖J_q F‖²`, and
   `inWeakIsonormalSobolev_iff_summable`.

## Main declarations

* `ProbabilityTheory.isonormalTestDiv`, `ProbabilityTheory.HasWeakIsonormalDeriv`,
  `ProbabilityTheory.InWeakIsonormalSobolev`, `ProbabilityTheory.weakIsonormalDeriv`,
  `ProbabilityTheory.HasIsonormalDiv`,
  `ProbabilityTheory.IsIsonormalProcess.memLp_two_isonormalTestDiv`.
* `ProbabilityTheory.HasWeakIsonormalDeriv.{zero, const, add, smul, neg, sub}`,
  `ProbabilityTheory.HasIsonormalDiv.{zero, add, smul, neg, sub, integral_eq_zero}`,
  `ProbabilityTheory.eq_zero_of_integral_mul_admissible_eq_zero`,
  `ProbabilityTheory.HasWeakIsonormalDeriv.{unique, weakIsonormalDeriv_eq, tendsto}`,
  `ProbabilityTheory.weakIsonormalDeriv_of_not_inWeakIsonormalSobolev`,
  `ProbabilityTheory.HasIsonormalDiv.{unique, tendsto}`.
* `ProbabilityTheory.HasPolynomialGrowth.comp_continuousLinearMap`,
  `ProbabilityTheory.IsAdmissibleObservable.comp_continuousLinearMap`,
  `ProbabilityTheory.IsIsonormalProcess.memLp_two_comp_of_cont_poly`,
  `ProbabilityTheory.IsIsonormalProcess.memLp_two_comp_linear`,
  `ProbabilityTheory.hasWeakIsonormalDeriv_cylindrical`,
  `ProbabilityTheory.hasIsonormalDiv_cylindrical`.
* `ProbabilityTheory.isonormalChaosDerivOp`,
  `ProbabilityTheory.isonormalChaosDerivOp_zero`,
  `ProbabilityTheory.isonormalChaosDerivOp_succ_symTensorDiag`,
  `ProbabilityTheory.inner_isonormalChaosDerivOp`,
  `ProbabilityTheory.norm_isonormalChaosDerivOp_sq`,
  `ProbabilityTheory.inner_isonormalChaosDerivOp_of_ne`,
  `ProbabilityTheory.hasWeakIsonormalDeriv_isonormalMultipleIntegral`,
  `ProbabilityTheory.inWeakIsonormalSobolev_of_mem_isonormalChaosSubmodule`,
  `ProbabilityTheory.inner_weakIsonormalDeriv_isonormalChaosDerivOp`,
  `ProbabilityTheory.hasSum_weakIsonormalDeriv_isonormalChaosProj`,
  `ProbabilityTheory.hasSum_degree_mul_norm_isonormalChaosProj_sq`,
  `ProbabilityTheory.inWeakIsonormalSobolev_iff_summable`,
  `ProbabilityTheory.inner_weakIsonormalDeriv_eq_tsum`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Coordinate-Free Weak Malliavin Derivative and Skorokhod Divergence -/

section WeakDefinitions

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Test Skorokhod divergence `δ(ψ(W(e)) h) = ψ(W(e)) W(h) - ∑ i, ⟨e_i, h⟩ ∂_i ψ(W(e))`
against a smooth polynomial-growth cylindrical functional `ψ` and direction `h : H`. -/
@[expose]
def isonormalTestDiv (W : H →ₗ[ℝ] (Ω → ℝ)) {d : ℕ} (e : Fin d → H) (ψ : (Fin d → ℝ) → ℝ)
    (h : H) (ω : Ω) : ℝ :=
  ψ (fun i ↦ W (e i) ω) * W h ω -
    ∑ i : Fin d, inner ℝ (e i) h * coordPartial i ψ (fun j ↦ W (e j) ω)

/-- Function-level definitional equation for `isonormalTestDiv`. -/
lemma isonormalTestDiv_def (W : H →ₗ[ℝ] (Ω → ℝ)) {d : ℕ} (e : Fin d → H)
    (ψ : (Fin d → ℝ) → ℝ) (h : H) :
    isonormalTestDiv W e ψ h = fun ω ↦ ψ (fun i ↦ W (e i) ω) * W h ω -
      ∑ i : Fin d, inner ℝ (e i) h * coordPartial i ψ (fun j ↦ W (e j) ω) := rfl

/-- Pointwise evaluation of `isonormalTestDiv`. -/
@[simp]
lemma isonormalTestDiv_apply (W : H →ₗ[ℝ] (Ω → ℝ)) {d : ℕ} (e : Fin d → H)
    (ψ : (Fin d → ℝ) → ℝ) (h : H) (ω : Ω) :
    isonormalTestDiv W e ψ h ω = ψ (fun i ↦ W (e i) ω) * W h ω -
      ∑ i : Fin d, inner ℝ (e i) h * coordPartial i ψ (fun j ↦ W (e j) ω) := rfl

variable [MeasurableSpace Ω]

/-- Coordinate-free weak Malliavin derivative relation `HasWeakIsonormalDeriv W P F DF`
in `L²(P)` and `L²(P; H)` tested against smooth cylindrical vector fields `ψ(W(e)) h`. -/
@[expose]
def HasWeakIsonormalDeriv (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (F : Lp ℝ 2 P) (DF : Lp H 2 P) : Prop :=
  AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P ∧
  AEStronglyMeasurable[isonormalSigma W] (DF : Ω → H) P ∧
  ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e →
    ∀ ψ : (Fin d → ℝ) → ℝ, IsAdmissibleObservable ψ →
      ∀ h : H,
        ∫ ω, inner ℝ (DF ω) h * ψ (fun i ↦ W (e i) ω) ∂P =
          ∫ ω, F ω * isonormalTestDiv W e ψ h ω ∂P

/-- Definitional characterization of `HasWeakIsonormalDeriv`. -/
@[simp]
lemma hasWeakIsonormalDeriv_iff (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (F : Lp ℝ 2 P) (DF : Lp H 2 P) :
    HasWeakIsonormalDeriv W P F DF ↔
      AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P ∧
      AEStronglyMeasurable[isonormalSigma W] (DF : Ω → H) P ∧
      ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e →
        ∀ ψ : (Fin d → ℝ) → ℝ, IsAdmissibleObservable ψ →
          ∀ h : H,
            ∫ ω, inner ℝ (DF ω) h * ψ (fun i ↦ W (e i) ω) ∂P =
              ∫ ω, F ω * isonormalTestDiv W e ψ h ω ∂P := Iff.rfl

/-- Membership in the coordinate-free Malliavin–Sobolev domain `𝔻^{1,2}(W, P)`. -/
@[expose]
def InWeakIsonormalSobolev (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) : Prop :=
  ∃ DF : Lp H 2 P, HasWeakIsonormalDeriv W P F DF

/-- Definitional characterization of `InWeakIsonormalSobolev`. -/
@[simp]
lemma inWeakIsonormalSobolev_iff (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) :
    InWeakIsonormalSobolev W P F ↔ ∃ DF : Lp H 2 P, HasWeakIsonormalDeriv W P F DF := Iff.rfl

/-- Weak Malliavin derivative operator `D : L²(P) → L²(P; H)`, returning `0` outside
`InWeakIsonormalSobolev W P`. -/
@[expose]
def weakIsonormalDeriv (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp H 2 P := by
  classical exact if h : InWeakIsonormalSobolev W P F then h.choose else 0

/-- Every `F ∈ 𝔻^{1,2}(W, P)` has weak Malliavin derivative `weakIsonormalDeriv W P F`. -/
theorem InWeakIsonormalSobolev.hasWeakIsonormalDeriv {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} (hF : InWeakIsonormalSobolev W P F) :
    HasWeakIsonormalDeriv W P F (weakIsonormalDeriv W P F) := by
  have heq : weakIsonormalDeriv W P F = hF.choose := by
    classical change (if h : InWeakIsonormalSobolev W P F then h.choose else 0) = _
    exact dite_eq_left hF
  rw [heq]; exact hF.choose_spec

/-- Outside `InWeakIsonormalSobolev W P`, `weakIsonormalDeriv W P` vanishes. -/
theorem weakIsonormalDeriv_of_not_inWeakIsonormalSobolev {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} (hF : ¬ InWeakIsonormalSobolev W P F) :
    weakIsonormalDeriv W P F = 0 := by
  classical change (if h : InWeakIsonormalSobolev W P F then h.choose else 0) = 0
  exact dite_eq_right hF

/-- Coordinate-free weak Skorokhod divergence relation `HasIsonormalDiv W P u K` in
`L²(P; H)` and `L²(P)` tested against smooth cylindrical observables `ψ(W(e))`. -/
@[expose]
def HasIsonormalDiv (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (u : Lp H 2 P) (K : Lp ℝ 2 P) : Prop :=
  AEStronglyMeasurable[isonormalSigma W] (u : Ω → H) P ∧
  AEStronglyMeasurable[isonormalSigma W] (K : Ω → ℝ) P ∧
  ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e →
    ∀ ψ : (Fin d → ℝ) → ℝ, IsAdmissibleObservable ψ →
      ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u ω) (e i) ∂P =
        ∫ ω, ψ (fun j ↦ W (e j) ω) * K ω ∂P

/-- Definitional characterization of `HasIsonormalDiv`. -/
@[simp]
lemma hasIsonormalDiv_iff (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (u : Lp H 2 P) (K : Lp ℝ 2 P) :
    HasIsonormalDiv W P u K ↔
      AEStronglyMeasurable[isonormalSigma W] (u : Ω → H) P ∧
      AEStronglyMeasurable[isonormalSigma W] (K : Ω → ℝ) P ∧
      ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e →
        ∀ ψ : (Fin d → ℝ) → ℝ, IsAdmissibleObservable ψ →
          ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u ω) (e i) ∂P =
            ∫ ω, ψ (fun j ↦ W (e j) ω) * K ω ∂P := Iff.rfl

end WeakDefinitions

/-! ### 2. Admissible Observables under Linear Maps and Cylindrical IBP -/

section CylindricalAlgebra

/-- Polynomial growth is preserved under precomposition by a continuous linear map. -/
theorem HasPolynomialGrowth.comp_continuousLinearMap {E₀ E₁ F' : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup F'] (L : E₀ →L[ℝ] E₁) {G : E₁ → F'} (hG : HasPolynomialGrowth G) :
    HasPolynomialGrowth (fun x ↦ G (L x)) := by
  obtain ⟨C, k, hC, hb⟩ := hG
  refine ⟨C * max 1 (‖L‖ ^ k), k, mul_nonneg hC (le_trans zero_le_one (le_max_left _ _)),
    fun x ↦ ?_⟩
  have h1 : 1 + ‖L x‖ ^ k ≤ max 1 (‖L‖ ^ k) * (1 + ‖x‖ ^ k) := by
    have hx : ‖L x‖ ^ k ≤ ‖L‖ ^ k * ‖x‖ ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) k
    have hmax1 : (1 : ℝ) ≤ max 1 (‖L‖ ^ k) := le_max_left _ _
    have hmul : ‖L‖ ^ k * ‖x‖ ^ k ≤ max 1 (‖L‖ ^ k) * ‖x‖ ^ k :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg x) k)
    linarith [mul_add (max 1 (‖L‖ ^ k)) 1 (‖x‖ ^ k)]
  calc ‖G (L x)‖ ≤ C * (1 + ‖L x‖ ^ k) := hb (L x)
    _ ≤ C * (max 1 (‖L‖ ^ k) * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * max 1 (‖L‖ ^ k) * (1 + ‖x‖ ^ k) := (mul_assoc _ _ _).symm

/-- Admissibility `IsAdmissibleObservable` is preserved under precomposition by a
continuous linear map. -/
theorem IsAdmissibleObservable.comp_continuousLinearMap {E₀ E₁ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (L : E₀ →L[ℝ] E₁) {φ : E₁ → ℝ} (hφ : IsAdmissibleObservable φ) :
    IsAdmissibleObservable (fun x ↦ φ (L x)) := by
  rcases (isAdmissibleObservable_iff_fderiv φ).mp hφ with ⟨hc, hp, hd1, hd2⟩
  have hdφ : Differentiable ℝ φ := hc.differentiable (by simp)
  have hdfφ : Differentiable ℝ (fderiv ℝ φ) :=
    (hc.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfd1 : ∀ x : E₀, fderiv ℝ (fun y ↦ φ (L y)) x = (fderiv ℝ φ (L x)).comp L := fun x ↦
    ((hdφ (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  let B : (E₁ →L[ℝ] ℝ) →L[ℝ] (E₀ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E₀ E₁ ℝ).flip L
  have hB_norm : ‖B‖ ≤ ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      simpa [B, mul_comm] using f.opNorm_comp_le L
  have hfd2 : ∀ x : E₀,
      fderiv ℝ (fderiv ℝ (fun y ↦ φ (L y))) x = B.comp ((fderiv ℝ (fderiv ℝ φ) (L x)).comp L) :=
    fun x ↦ by
      have heq : fderiv ℝ (fun y ↦ φ (L y)) = fun y ↦ B (fderiv ℝ φ (L y)) := funext hfd1
      rw [heq]
      exact (B.hasFDerivAt.comp x ((hdfφ (L x)).hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  rw [isAdmissibleObservable_iff]
  refine ⟨hc.comp L.contDiff, hp.comp_continuousLinearMap L, ?_, ?_⟩
  · refine ((((hasPolynomialGrowth_norm_iff _).mpr hd1).comp_continuousLinearMap L).const_mul
        ‖L‖).of_le fun x ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), hfd1 x]
    exact ((fderiv ℝ φ (L x)).opNorm_comp_le L).trans_eq (mul_comm _ _)
  · refine ((((hasPolynomialGrowth_norm_iff _).mpr hd2).comp_continuousLinearMap L).const_mul
        (‖L‖ * ‖L‖)).of_le fun x ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), hfd2 x]
    calc ‖B.comp ((fderiv ℝ (fderiv ℝ φ) (L x)).comp L)‖
        ≤ ‖B‖ * ‖(fderiv ℝ (fderiv ℝ φ) (L x)).comp L‖ := B.opNorm_comp_le _
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ φ) (L x)‖ * ‖L‖) :=
          mul_le_mul hB_norm ((fderiv ℝ (fderiv ℝ φ) (L x)).opNorm_comp_le L)
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖L‖ * ‖L‖ * ‖fderiv ℝ (fderiv ℝ φ) (L x)‖ := by ring

end CylindricalAlgebra

section CylindricalIBP

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private def matCLM {m d : ℕ} (A : Fin d → Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i ↦ ∑ k : Fin m, A i k * y k
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }

@[simp]
private lemma matCLM_apply {m d : ℕ} (A : Fin d → Fin m → ℝ) (y : Fin m → ℝ) (i : Fin d) :
    matCLM A y i = ∑ k : Fin m, A i k * y k := rfl

private lemma coordPartial_comp_linearMap {m d : ℕ} (A : Fin d → Fin m → ℝ)
    (L : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ)) (hL : ∀ y i, L y i = ∑ k : Fin m, A i k * y k)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : Fin m) (y : Fin m → ℝ) :
    coordPartial k (fun z ↦ φ (L z)) y = ∑ i : Fin d, A i k * coordPartial i φ (L y) := by
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcomp_diff : DifferentiableAt ℝ (fun z ↦ φ (L z)) y := (hdφ (L y)).comp y L.differentiableAt
  have hf' : fderiv ℝ (fun z ↦ φ (L z)) y = (fderiv ℝ φ (L y)).comp L :=
    ((hdφ (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [coordPartial_apply, hcomp_diff.lineDeriv_eq_fderiv, hf', ContinuousLinearMap.comp_apply]
  have hL_single : L (Pi.single k (1 : ℝ)) = ∑ i : Fin d, A i k • Pi.single i (1 : ℝ) := by
    ext i; rw [hL, Finset.sum_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
  rw [hL_single, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_apply, (hdφ (L y)).lineDeriv_eq_fderiv]

private lemma orthonormal_basis_span_vecs {ι : Type*} [Finite ι] (v : ι → H) :
    ∃ (m : ℕ) (u : Fin m → H), Orthonormal ℝ u ∧
      ∃ coeff : ι → Fin m → ℝ, ∀ a, v a = ∑ k : Fin m, coeff a k • u k := by
  classical
  let E := Submodule.span ℝ (Set.range v)
  have hfin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b_E := stdOrthonormalBasis ℝ E
  let m := Module.finrank ℝ E
  let u : Fin m → H := fun k ↦ (b_E k : H)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [u, Submodule.coe_inner] using orthonormal_iff_ite.mp b_E.orthonormal i j
  let coeff : ι → Fin m → ℝ := fun a k ↦ (b_E.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩) k
  refine ⟨m, u, hu, coeff, fun a ↦ ?_⟩
  have hsum := b_E.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  simpa [u, coeff] using congrArg Subtype.val hsum.symm

private lemma inner_sum_orthonormal {m : ℕ} {u : Fin m → H} (hu : Orthonormal ℝ u)
    (a b : Fin m → ℝ) :
    inner ℝ (∑ k : Fin m, a k • u k) (∑ k : Fin m, b k • u k) = ∑ k : Fin m, a k * b k := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hu k k,
      ite_eq_left rfl, mul_one]
  · intro l _ hlk
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hu k l,
      ite_eq_right hlk.symm, mul_zero, mul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Any continuous polynomial-growth cylindrical functional `φ (fun i ↦ W (e i) ω)`
belongs to `L²(P)`. -/
theorem IsIsonormalProcess.memLp_two_comp_of_cont_poly (hW : IsIsonormalProcess W P) {d : ℕ}
    (e : Fin d → H) {φ : (Fin d → ℝ) → ℝ} (hcont : Continuous φ)
    (hpoly : HasPolynomialGrowth φ) : MemLp (fun ω ↦ φ (fun i ↦ W (e i) ω)) 2 P := by
  obtain ⟨m, u, hu, A, hA⟩ := orthonormal_basis_span_vecs e
  let L := matCLM A
  have hcomp : (fun ω ↦ φ (fun i ↦ W (e i) ω)) =
      (fun y ↦ φ (L y)) ∘ (fun ω k ↦ W (u k) ω) := by
    ext ω; dsimp only [Function.comp_apply]; congr 1; ext i
    simp [L, hA i, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomp]; exact (hW.hasLaw_pi_of_orthonormal hu).memLp_comp
    (memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (hcont.comp L.continuous) (hpoly.comp_continuousLinearMap L))

/-- Any smooth polynomial-growth cylindrical functional `φ (fun i ↦ W (e i) ω)` belongs to
`L²(P)`. -/
theorem IsIsonormalProcess.memLp_two_comp_linear (hW : IsIsonormalProcess W P) {d : ℕ}
    (e : Fin d → H) {φ : (Fin d → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) :
    MemLp (fun ω ↦ φ (fun i ↦ W (e i) ω)) 2 P :=
  hW.memLp_two_comp_of_cont_poly e hφ.contDiff.continuous hφ.hasPolynomialGrowth

omit [MeasurableSpace Ω] in
private lemma isonormalTestDiv_eq_classicalSkorokhodDiv_comp {m d : ℕ}
    {u : Fin m → H} (hu : Orthonormal ℝ u) (B : Fin d → Fin m → ℝ) (c : Fin m → ℝ)
    {e : Fin d → H} {h : H} (he : ∀ j, e j = ∑ k : Fin m, B j k • u k)
    (hh : h = ∑ k : Fin m, c k • u k) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ)
    (ω : Ω) :
    isonormalTestDiv W e ψ h ω =
      classicalSkorokhodDiv (fun y k ↦ c k * ψ (matCLM B y)) (fun k ↦ W (u k) ω) := by
  have he_eq : (fun j ↦ W (e j) ω) = matCLM B (fun k ↦ W (u k) ω) := by
    ext j; rw [he j]
    simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hh_eq : W h ω = ∑ k : Fin m, c k * W (u k) ω := by
    rw [hh]; simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hinner_eq : ∀ j : Fin d, inner ℝ (e j) h = ∑ k : Fin m, B j k * c k := fun j ↦ by
    rw [he j, hh]; exact inner_sum_orthonormal hu (B j) c
  have hcp : ∀ k : Fin m,
      coordPartial k (fun z ↦ c k * ψ (matCLM B z)) (fun k' ↦ W (u k') ω) =
        c k * ∑ j : Fin d, B j k * coordPartial j ψ (matCLM B (fun k' ↦ W (u k') ω)) :=
    fun k ↦ by
      rw [coordPartial_eq_deriv_update,
        show (fun t : ℝ ↦ c k * ψ (matCLM B (Function.update (fun k' ↦ W (u k') ω) k t))) =
          fun t ↦ c k * (fun z ↦ ψ (matCLM B z))
            (Function.update (fun k' ↦ W (u k') ω) k t) from rfl,
        deriv_const_mul_field]
      change c k * deriv (fun t ↦ (fun z ↦ ψ (matCLM B z))
          (Function.update (fun k' ↦ W (u k') ω) k t)) ((fun k' ↦ W (u k') ω) k) = _
      rw [← coordPartial_eq_deriv_update k (fun z ↦ ψ (matCLM B z)) (fun k' ↦ W (u k') ω),
        coordPartial_comp_linearMap B (matCLM B) (fun _ _ ↦ rfl) hψ.contDiff k]
  simp only [classicalSkorokhodDiv_apply, isonormalTestDiv_apply, he_eq, hh_eq, hinner_eq, hcp,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The test Skorokhod divergence `isonormalTestDiv W e ψ h` belongs to `L²(P)` for
every finite family `e`, admissible `ψ`, and direction `h : H`. -/
theorem IsIsonormalProcess.memLp_two_isonormalTestDiv (hW : IsIsonormalProcess W P) {d : ℕ}
    (e : Fin d → H) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ) (h : H) :
    MemLp (isonormalTestDiv W e ψ h) 2 P := by
  let v : Option (Fin d) → H := Option.elim' h e
  obtain ⟨m, u, hu, C, hC⟩ := orthonormal_basis_span_vecs v
  let B : Fin d → Fin m → ℝ := fun j k ↦ C (some j) k
  let c : Fin m → ℝ := fun k ↦ C none k
  have hadm : ∀ k : Fin m, IsAdmissibleObservable (fun y ↦ c k * ψ (matCLM B y)) := fun k ↦
    (hψ.comp_continuousLinearMap (matCLM B)).const_mul (c k)
  have hmem : MemLp (classicalSkorokhodDiv (fun y k ↦ c k * ψ (matCLM B y))) 2 γ[Fin m] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (continuous_classicalSkorokhodDiv hadm) (classicalSkorokhodDiv_hasPolynomialGrowth hadm)
  have hcomp : isonormalTestDiv W e ψ h =
      (classicalSkorokhodDiv (fun y k ↦ c k * ψ (matCLM B y))) ∘ (fun ω k ↦ W (u k) ω) :=
    funext fun ω ↦ isonormalTestDiv_eq_classicalSkorokhodDiv_comp hu B c
      (fun j ↦ hC (some j)) (hC none) hψ ω
  rw [hcomp]; exact (hW.hasLaw_pi_of_orthonormal hu).memLp_comp hmem

private lemma integral_cylindrical_IBP (hW : IsIsonormalProcess W P)
    {d₁ d₂ : ℕ} (e₁ : Fin d₁ → H) (e₂ : Fin d₂ → H)
    {φ : (Fin d₁ → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ)
    {ψ : (Fin d₂ → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ) (h : H) :
    ∫ ω, (∑ i : Fin d₁, coordPartial i φ (fun j ↦ W (e₁ j) ω) * inner ℝ (e₁ i) h) *
        ψ (fun j ↦ W (e₂ j) ω) ∂P =
      ∫ ω, φ (fun i ↦ W (e₁ i) ω) * isonormalTestDiv W e₂ ψ h ω ∂P := by
  let v : Option (Fin d₁ ⊕ Fin d₂) → H := Option.elim' h (Sum.elim e₁ e₂)
  obtain ⟨m, u, hu, C, hC⟩ := orthonormal_basis_span_vecs v
  let A : Fin d₁ → Fin m → ℝ := fun i k ↦ C (some (Sum.inl i)) k
  let B : Fin d₂ → Fin m → ℝ := fun j k ↦ C (some (Sum.inr j)) k
  let c : Fin m → ℝ := fun k ↦ C none k
  let Φ : (Fin m → ℝ) → ℝ := fun y ↦ φ (matCLM A y)
  let Ψ : Fin m → (Fin m → ℝ) → ℝ := fun k y ↦ c k * ψ (matCLM B y)
  have hΦ : IsAdmissibleObservable Φ := hφ.comp_continuousLinearMap (matCLM A)
  have hΨ : ∀ k : Fin m, IsAdmissibleObservable (Ψ k) := fun k ↦
    (hψ.comp_continuousLinearMap (matCLM B)).const_mul (c k)
  have hibp := sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv hΦ hΨ
  have hint_l : ∀ k : Fin m, Integrable (fun y ↦ coordPartial k Φ y * Ψ k y) γ[Fin m] :=
    fun k ↦ (hΦ.memLp_coordPartial_two_pi_gaussianReal k).integrable_mul
      (hΨ k).memLp_two_pi_gaussianReal
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_l k] at hibp
  have hl_cont : Continuous (fun y : Fin m → ℝ ↦ ∑ k : Fin m, coordPartial k Φ y * Ψ k y) :=
    continuous_finsetSum Finset.univ fun k _ ↦
      ((hΦ.coordPartial_contDiff_and_poly k).1.continuous).mul (hΨ k).contDiff.continuous
  have hr_cont : Continuous
      (fun y : Fin m → ℝ ↦ Φ y * classicalSkorokhodDiv (fun z k ↦ Ψ k z) y) :=
    hΦ.contDiff.continuous.mul (continuous_classicalSkorokhodDiv hΨ)
  let X : Ω → Fin m → ℝ := fun ω k ↦ W (u k) ω
  have hlaw := hW.hasLaw_pi_of_orthonormal hu
  have he₁ : ∀ ω, (fun i ↦ W (e₁ i) ω) = matCLM A (X ω) := fun ω ↦ by
    ext i; change W (v (some (Sum.inl i))) ω = _; rw [hC (some (Sum.inl i))]
    simp [A, X, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have he₂ : ∀ ω, (fun j ↦ W (e₂ j) ω) = matCLM B (X ω) := fun ω ↦ by
    ext j; change W (v (some (Sum.inr j))) ω = _; rw [hC (some (Sum.inr j))]
    simp [B, X, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hin₁ : ∀ i, inner ℝ (e₁ i) h = ∑ k : Fin m, A i k * c k := fun i ↦ by
    change inner ℝ (v (some (Sum.inl i))) (v none) = _
    rw [hC (some (Sum.inl i)), hC none]; exact inner_sum_orthonormal hu (A i) c
  have hl_pt : (fun ω ↦ (∑ i : Fin d₁, coordPartial i φ (fun j ↦ W (e₁ j) ω) *
      inner ℝ (e₁ i) h) * ψ (fun j ↦ W (e₂ j) ω)) =
      (fun y : Fin m → ℝ ↦ ∑ k : Fin m, coordPartial k Φ y * Ψ k y) ∘ X := by
    ext ω; simp only [Function.comp_apply, he₁ ω, he₂ ω, hin₁, Φ, Ψ]
    simp_rw [coordPartial_comp_linearMap A (matCLM A) (fun _ _ ↦ rfl) hφ.contDiff]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hr_pt : (fun ω ↦ φ (fun i ↦ W (e₁ i) ω) * isonormalTestDiv W e₂ ψ h ω) =
      (fun y : Fin m → ℝ ↦ Φ y * classicalSkorokhodDiv (fun z k ↦ Ψ k z) y) ∘ X := by
    ext ω; simp only [Function.comp_apply, he₁ ω, Φ, Ψ]
    exact congrArg (φ (matCLM A (X ω)) * ·) (isonormalTestDiv_eq_classicalSkorokhodDiv_comp hu B c
      (fun j ↦ hC (some (Sum.inr j))) (hC none) hψ ω)
  rw [hl_pt, hr_pt, hlaw.integral_comp hl_cont.aestronglyMeasurable,
    hlaw.integral_comp hr_cont.aestronglyMeasurable, hibp]

end CylindricalIBP

/-! ### 3. Linearity, Uniqueness, Graph Closedness, and Cylindrical Rules -/

section LinearityAndUniqueness

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma aesm_of_lp_eq_const {F : Lp ℝ 2 P} (c : ℝ) (h : (F : Ω → ℝ) =ᵐ[P] fun _ ↦ c) :
    AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P :=
  stronglyMeasurable_const.aestronglyMeasurable.congr h.symm

private lemma integral_inner_lpZero_mul (h : H) (g : Ω → ℝ) :
    ∫ ω, inner ℝ ((0 : Lp H 2 P) ω) h * g ω ∂P = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero H 2 P] with _ hx
    rw [hx, Pi.zero_apply, inner_zero_left, zero_mul]; rfl)

private lemma integral_lpZero_mul (g : Ω → ℝ) : ∫ ω, (0 : Lp ℝ 2 P) ω * g ω ∂P = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with _ hx; rw [hx, Pi.zero_apply, zero_mul])

private lemma integral_sum_mul_inner_lpZero {d : ℕ} (f : Fin d → Ω → ℝ) (e : Fin d → H) :
    ∫ ω, ∑ i : Fin d, f i ω * inner ℝ ((0 : Lp H 2 P) ω) (e i) ∂P = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero H 2 P] with _ hx
    rw [hx, Pi.zero_apply]; exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_zero_left, mul_zero])

private lemma integrable_inner_const_mul_memLp {f : Lp H 2 P} (h : H) {g : Ω → ℝ}
    (hg : MemLp g 2 P) : Integrable (fun ω ↦ inner ℝ (f ω) h * g ω) P := by
  let L : H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip h
  refine ((Lp.memLp (L.compLpL 2 P f)).integrable_mul hg).congr ?_
  filter_upwards [L.coeFn_compLpL f] with ω hω
  simp only [Pi.mul_apply, hω, L, ContinuousLinearMap.flip_apply, innerSL_apply_apply]

private lemma integrable_lp_mul_memLp (f : Lp ℝ 2 P) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  (Lp.memLp f).integrable_mul hg

private lemma orthonormal_unit_singleton {h : H} (hh : h ≠ 0) :
    Orthonormal ℝ (fun _ : Fin 1 ↦ ‖h‖⁻¹ • h) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left rfl, real_inner_self_eq_norm_sq,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), one_pow]

private lemma isAdmissibleObservable_scaled_hermite1 (r : ℝ) (n : ℕ) :
    IsAdmissibleObservable (fun x : Fin 1 → ℝ ↦ r * aeval (x 0) (hermite n)) := by
  have heq : (fun x : Fin 1 → ℝ ↦ r * aeval (x 0) (hermite n)) =
      fun x ↦ (r * Real.sqrt (n.factorial : ℝ)) *
        hermitePiFun (fun _ : Fin 1 ↦ n) x := funext fun x ↦ by
    simp only [hermitePiFun_apply, Fin.prod_univ_one]
    have hpos : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    field_simp
  rw [heq]; exact (isAdmissibleObservable_hermitePiFun (fun _ : Fin 1 ↦ n)).const_mul _

/-- Zero has weak Malliavin derivative `0`. -/
theorem HasWeakIsonormalDeriv.zero :
    HasWeakIsonormalDeriv W P (0 : Lp ℝ 2 P) (0 : Lp H 2 P) := by
  refine ⟨stronglyMeasurable_zero.aestronglyMeasurable.congr (Lp.coeFn_zero ℝ 2 P).symm,
    stronglyMeasurable_zero.aestronglyMeasurable.congr (Lp.coeFn_zero H 2 P).symm,
    fun d e _ ψ _ h ↦ ?_⟩
  rw [integral_inner_lpZero_mul h _, integral_lpZero_mul _]

/-- Constant observables in `L²(P)` have weak Malliavin derivative `0`. -/
theorem HasWeakIsonormalDeriv.const (hW : IsIsonormalProcess W P) [IsFiniteMeasure P] (c : ℝ) :
    HasWeakIsonormalDeriv W P (Lp.const 2 P c) (0 : Lp H 2 P) := by
  refine ⟨aesm_of_lp_eq_const c (Lp.coeFn_const 2 P c),
    stronglyMeasurable_zero.aestronglyMeasurable.congr (Lp.coeFn_zero H 2 P).symm,
    fun d e _ ψ hψ h ↦ ?_⟩
  have hzero : ∫ ω, inner ℝ ((0 : Lp H 2 P) ω) h * ψ (fun i ↦ W (e i) ω) ∂P = 0 :=
    integral_inner_lpZero_mul h _
  have hrhs : ∫ ω, (Lp.const 2 P c) ω * isonormalTestDiv W e ψ h ω ∂P =
      ∫ ω, (fun _ : Fin 0 → ℝ ↦ c) (fun i ↦ W (Fin.elim0 i) ω) *
        isonormalTestDiv W e ψ h ω ∂P :=
    integral_congr_ae (by filter_upwards [Lp.coeFn_const 2 P c] with _ hx; rw [hx]; rfl)
  have hibp := integral_cylindrical_IBP hW (Fin.elim0 : Fin 0 → H) e
    (isAdmissibleObservable_const c) hψ h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, integral_zero] at hibp
  rw [hzero, hrhs, ← hibp]

/-- Linearity of `HasWeakIsonormalDeriv` under addition. -/
theorem HasWeakIsonormalDeriv.add (hW : IsIsonormalProcess W P) {F₁ F₂ : Lp ℝ 2 P}
    {DF₁ DF₂ : Lp H 2 P} (h₁ : HasWeakIsonormalDeriv W P F₁ DF₁)
    (h₂ : HasWeakIsonormalDeriv W P F₂ DF₂) :
    HasWeakIsonormalDeriv W P (F₁ + F₂) (DF₁ + DF₂) := by
  refine ⟨(h₁.1.add h₂.1).congr (Lp.coeFn_add F₁ F₂).symm,
    (h₁.2.1.add h₂.2.1).congr (Lp.coeFn_add DF₁ DF₂).symm, fun d e he ψ hψ h ↦ ?_⟩
  have hψm := hW.memLp_two_comp_linear e hψ
  have hΔm := hW.memLp_two_isonormalTestDiv e hψ h
  have hl : ∫ ω, inner ℝ ((DF₁ + DF₂) ω) h * ψ (fun i ↦ W (e i) ω) ∂P =
      ∫ ω, inner ℝ (DF₁ ω) h * ψ (fun i ↦ W (e i) ω) +
        inner ℝ (DF₂ ω) h * ψ (fun i ↦ W (e i) ω) ∂P := integral_congr_ae (by
    filter_upwards [Lp.coeFn_add DF₁ DF₂] with _ hω
    rw [hω, Pi.add_apply, inner_add_left, add_mul])
  have hr : ∫ ω, (F₁ + F₂) ω * isonormalTestDiv W e ψ h ω ∂P =
      ∫ ω, F₁ ω * isonormalTestDiv W e ψ h ω + F₂ ω * isonormalTestDiv W e ψ h ω ∂P :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_add F₁ F₂] with _ hω; rw [hω, Pi.add_apply, add_mul])
  rw [hl, hr, integral_add (integrable_inner_const_mul_memLp h hψm)
      (integrable_inner_const_mul_memLp h hψm), h₁.2.2 d e he ψ hψ h, h₂.2.2 d e he ψ hψ h,
    integral_add (integrable_lp_mul_memLp F₁ hΔm) (integrable_lp_mul_memLp F₂ hΔm)]

/-- Linearity of `HasWeakIsonormalDeriv` under scalar multiplication. -/
theorem HasWeakIsonormalDeriv.smul (c : ℝ) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (h : HasWeakIsonormalDeriv W P F DF) : HasWeakIsonormalDeriv W P (c • F) (c • DF) := by
  refine ⟨(h.1.const_smul c).congr (Lp.coeFn_smul c F).symm,
    (h.2.1.const_smul c).congr (Lp.coeFn_smul c DF).symm, fun d e he ψ hψ v ↦ ?_⟩
  have hl : ∫ ω, inner ℝ ((c • DF) ω) v * ψ (fun i ↦ W (e i) ω) ∂P =
      ∫ ω, c * (inner ℝ (DF ω) v * ψ (fun i ↦ W (e i) ω)) ∂P := integral_congr_ae (by
    filter_upwards [Lp.coeFn_smul c DF] with _ hω
    rw [hω, Pi.smul_apply, real_inner_smul_left, mul_assoc])
  have hr : ∫ ω, (c • F) ω * isonormalTestDiv W e ψ v ω ∂P =
      ∫ ω, c * (F ω * isonormalTestDiv W e ψ v ω) ∂P := integral_congr_ae (by
    filter_upwards [Lp.coeFn_smul c F] with _ hω; rw [hω, Pi.smul_apply, smul_eq_mul, mul_assoc])
  rw [hl, hr, integral_const_mul, integral_const_mul, h.2.2 d e he ψ hψ v]

/-- Linearity of `HasWeakIsonormalDeriv` under negation. -/
theorem HasWeakIsonormalDeriv.neg {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (h : HasWeakIsonormalDeriv W P F DF) : HasWeakIsonormalDeriv W P (-F) (-DF) := by
  simpa using h.smul (-1 : ℝ)

/-- Linearity of `HasWeakIsonormalDeriv` under subtraction. -/
theorem HasWeakIsonormalDeriv.sub (hW : IsIsonormalProcess W P) {F₁ F₂ : Lp ℝ 2 P}
    {DF₁ DF₂ : Lp H 2 P} (h₁ : HasWeakIsonormalDeriv W P F₁ DF₁)
    (h₂ : HasWeakIsonormalDeriv W P F₂ DF₂) :
    HasWeakIsonormalDeriv W P (F₁ - F₂) (DF₁ - DF₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hW h₂.neg

/-- Zero vector field has weak Skorokhod divergence `0`. -/
theorem HasIsonormalDiv.zero : HasIsonormalDiv W P (0 : Lp H 2 P) (0 : Lp ℝ 2 P) := by
  refine ⟨stronglyMeasurable_zero.aestronglyMeasurable.congr (Lp.coeFn_zero H 2 P).symm,
    stronglyMeasurable_zero.aestronglyMeasurable.congr (Lp.coeFn_zero ℝ 2 P).symm,
    fun d e _ ψ _ ↦ ?_⟩
  rw [integral_sum_mul_inner_lpZero _ e, integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with _ hx; rw [hx, Pi.zero_apply, mul_zero])]

/-- Linearity of `HasIsonormalDiv` under addition. -/
theorem HasIsonormalDiv.add (hW : IsIsonormalProcess W P) {u₁ u₂ : Lp H 2 P}
    {K₁ K₂ : Lp ℝ 2 P} (h₁ : HasIsonormalDiv W P u₁ K₁) (h₂ : HasIsonormalDiv W P u₂ K₂) :
    HasIsonormalDiv W P (u₁ + u₂) (K₁ + K₂) := by
  refine ⟨(h₁.1.add h₂.1).congr (Lp.coeFn_add u₁ u₂).symm,
    (h₁.2.1.add h₂.2.1).congr (Lp.coeFn_add K₁ K₂).symm, fun d e he ψ hψ ↦ ?_⟩
  have hcp : ∀ i : Fin d, MemLp (fun ω ↦ coordPartial i ψ (fun j ↦ W (e j) ω)) 2 P := fun i ↦
    hW.memLp_two_comp_of_cont_poly e (hψ.coordPartial_contDiff_and_poly i).1.continuous
      (hψ.coordPartial_contDiff_and_poly i).2.1
  have hint : ∀ u : Lp H 2 P, Integrable
      (fun ω ↦ ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u ω) (e i)) P :=
    fun u ↦ integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_inner_const_mul_memLp (e i) (hcp i)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hadd : (fun ω ↦ ∑ i : Fin d,
      coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ ((u₁ + u₂) ω) (e i)) =ᵐ[P]
      fun ω ↦ (∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u₁ ω) (e i)) +
        (∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u₂ ω) (e i)) := by
    filter_upwards [Lp.coeFn_add u₁ u₂] with _ hω
    simp only [Pi.add_apply, hω, inner_add_left, mul_add, Finset.sum_add_distrib]
  have hr : ∫ ω, ψ (fun j ↦ W (e j) ω) * (K₁ + K₂) ω ∂P =
      ∫ ω, ψ (fun j ↦ W (e j) ω) * K₁ ω + ψ (fun j ↦ W (e j) ω) * K₂ ω ∂P :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_add K₁ K₂] with _ hω; rw [hω, Pi.add_apply, mul_add])
  have hψm := hW.memLp_two_comp_linear e hψ
  rw [integral_congr_ae hadd, integral_add (hint u₁) (hint u₂), h₁.2.2 d e he ψ hψ,
    h₂.2.2 d e he ψ hψ, hr,
    integral_add ((integrable_lp_mul_memLp K₁ hψm).congr (ae_of_all _ fun _ ↦ mul_comm _ _))
      ((integrable_lp_mul_memLp K₂ hψm).congr (ae_of_all _ fun _ ↦ mul_comm _ _))]

/-- Linearity of `HasIsonormalDiv` under scalar multiplication. -/
theorem HasIsonormalDiv.smul (c : ℝ) {u : Lp H 2 P} {K : Lp ℝ 2 P}
    (h : HasIsonormalDiv W P u K) : HasIsonormalDiv W P (c • u) (c • K) := by
  refine ⟨(h.1.const_smul c).congr (Lp.coeFn_smul c u).symm,
    (h.2.1.const_smul c).congr (Lp.coeFn_smul c K).symm, fun d e he ψ hψ ↦ ?_⟩
  have hsm : ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ ((c • u) ω) (e i) ∂P =
      ∫ ω, c * ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (u ω) (e i) ∂P :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_smul c u] with _ hω
      simp only [hω, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hr : ∫ ω, ψ (fun j ↦ W (e j) ω) * (c • K) ω ∂P =
      ∫ ω, c * (ψ (fun j ↦ W (e j) ω) * K ω) ∂P := integral_congr_ae (by
    filter_upwards [Lp.coeFn_smul c K] with _ hω; rw [hω, Pi.smul_apply, smul_eq_mul]; ring)
  rw [hsm, hr, integral_const_mul, integral_const_mul, h.2.2 d e he ψ hψ]

/-- Linearity of `HasIsonormalDiv` under negation. -/
theorem HasIsonormalDiv.neg {u : Lp H 2 P} {K : Lp ℝ 2 P}
    (h : HasIsonormalDiv W P u K) : HasIsonormalDiv W P (-u) (-K) := by
  simpa using h.smul (-1 : ℝ)

/-- Linearity of `HasIsonormalDiv` under subtraction. -/
theorem HasIsonormalDiv.sub (hW : IsIsonormalProcess W P) {u₁ u₂ : Lp H 2 P}
    {K₁ K₂ : Lp ℝ 2 P} (h₁ : HasIsonormalDiv W P u₁ K₁) (h₂ : HasIsonormalDiv W P u₂ K₂) :
    HasIsonormalDiv W P (u₁ - u₂) (K₁ - K₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hW h₂.neg

/-- Zero-mean property `∫ ω, K ω ∂P = 0` of any weak Skorokhod divergence `K`. -/
theorem HasIsonormalDiv.integral_eq_zero {u : Lp H 2 P} {K : Lp ℝ 2 P}
    (h : HasIsonormalDiv W P u K) : ∫ ω, K ω ∂P = 0 := by
  have he : Orthonormal ℝ (Fin.elim0 : Fin 0 → H) := by
    rw [orthonormal_iff_ite]; intro i; exact i.elim0
  have h0 := h.2.2 0 Fin.elim0 he (fun _ ↦ 1) (isAdmissibleObservable_const 1)
  simpa using h0.symm

/-- Scalar `σ(W)` density: any `σ(W)`-measurable `G ∈ L²(P)` orthogonal to all smooth
cylindrical admissible observables `ψ (W ∘ e)` vanishes in `L²(P)`. -/
theorem eq_zero_of_integral_mul_admissible_eq_zero (hW : IsIsonormalProcess W P)
    {G : Lp ℝ 2 P} (hG_meas : AEStronglyMeasurable[isonormalSigma W] (G : Ω → ℝ) P)
    (hG : ∀ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e →
      ∀ ψ : (Fin d → ℝ) → ℝ, IsAdmissibleObservable ψ →
        ∫ ω, G ω * ψ (fun i ↦ W (e i) ω) ∂P = 0) :
    G = 0 := by
  have hortho_diag : ∀ (q : ℕ) (h : H),
      inner ℝ G (isonormalMultipleIntegral hW q (symTensorDiag q h)) = 0 := fun q h ↦ by
    have hin : inner ℝ G (isonormalMultipleIntegral hW q (symTensorDiag q h)) =
        ∫ ω, G ω * (‖h‖ ^ q * aeval (W (‖h‖⁻¹ • h) ω) (hermite q)) ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_isonormalMultipleIntegral_symTensorDiag hW q h] with ω hω
      rw [RCLike.inner_apply, conj_trivial, hω, mul_comm]
    rw [hin]; by_cases hh : h = 0
    · subst hh
      have he : Orthonormal ℝ (Fin.elim0 : Fin 0 → H) := by
        rw [orthonormal_iff_ite]; intro i; exact i.elim0
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simpa using hG 0 Fin.elim0 he (fun _ ↦ 1) (isAdmissibleObservable_const 1)
      · simp [zero_pow hq.ne']
    · exact hG 1 (fun _ ↦ ‖h‖⁻¹ • h) (orthonormal_unit_singleton hh)
        (fun x ↦ ‖h‖ ^ q * aeval (x 0) (hermite q))
        (isAdmissibleObservable_scaled_hermite1 (‖h‖ ^ q) q)
  have hproj0 : ∀ q : ℕ, isonormalChaosProj hW q G = 0 := fun q ↦ by
    obtain ⟨f, hf⟩ :=
      (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW q G)
    let L : SymHilbertTensorPow H q →L[ℝ] ℝ :=
      (innerSL ℝ G).comp (isonormalMultipleIntegral hW q)
    have hL0 : L = 0 := ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag)
      (by rintro _ ⟨h, rfl⟩; exact hortho_diag q h)
    have hin : inner ℝ G (isonormalChaosProj hW q G) = 0 := by
      rw [← hf]; exact DFunLike.congr_fun hL0 f
    have hnorm : ‖isonormalChaosProj hW q G‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hperp := inner_sub_isonormalChaosProj_eq_zero hW q G
        (isonormalChaosProj hW q G) (isonormalChaosProj_mem hW q G)
      rw [inner_sub_left, hin, zero_sub, neg_eq_zero] at hperp; exact hperp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hsum := hasSum_isonormalChaosProj hW G hG_meas
  simp_rw [hproj0] at hsum; exact (hasSum_zero.unique hsum).symm

/-- Uniqueness of weak Malliavin derivatives in `L²(P; H)` without separability
assumptions on `H`. -/
theorem HasWeakIsonormalDeriv.unique (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    {DF₁ DF₂ : Lp H 2 P} (h₁ : HasWeakIsonormalDeriv W P F DF₁)
    (h₂ : HasWeakIsonormalDeriv W P F DF₂) : DF₁ = DF₂ := by
  have hsub := h₁.sub hW h₂; rw [sub_self] at hsub
  obtain ⟨g, hg_sm, hg_ae⟩ := hsub.2.1
  obtain ⟨c, hc_cnt, hc_sub⟩ := hg_sm.isSeparable_range
  have hzero_c : ∀ h : H, ∀ᵐ ω ∂P, inner ℝ ((DF₁ - DF₂) ω) h = 0 := fun h ↦ by
    let L : H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).flip h
    let K : Lp ℝ 2 P := L.compLpL 2 P (DF₁ - DF₂)
    have hK_meas : AEStronglyMeasurable[isonormalSigma W] (K : Ω → ℝ) P :=
      (L.continuous.comp_aestronglyMeasurable hsub.2.1).congr (L.coeFn_compLpL (DF₁ - DF₂)).symm
    have hK0 : K = 0 := eq_zero_of_integral_mul_admissible_eq_zero hW hK_meas fun d e he ψ hψ ↦ by
      have hi0 := hsub.2.2 d e he ψ hψ h
      rw [integral_lpZero_mul _] at hi0; rw [← hi0]; refine integral_congr_ae ?_
      filter_upwards [L.coeFn_compLpL (DF₁ - DF₂)] with _ hω; rw [hω]; rfl
    filter_upwards [L.coeFn_compLpL (DF₁ - DF₂), Lp.coeFn_zero ℝ 2 P] with ω hω₁ hω₂
    change L ((DF₁ - DF₂) ω) = 0; rw [← hω₁]; change K ω = 0; rw [hK0, hω₂, Pi.zero_apply]
  have hball : ∀ᵐ ω ∂P, ∀ h ∈ c, inner ℝ ((DF₁ - DF₂) ω) h = 0 :=
    (ae_ball_iff hc_cnt).mpr fun h _ ↦ hzero_c h
  have hae0 : ∀ᵐ ω ∂P, (DF₁ - DF₂) ω = 0 := by
    filter_upwards [hg_ae, hball] with ω hωg hωc
    have hinner_cl : ∀ v ∈ closure c, inner ℝ (g ω) v = 0 := fun v hv ↦ by
      have hcont : Continuous (fun v : H ↦ inner ℝ (g ω) v) := continuous_const.inner continuous_id
      exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr
        (fun h hc ↦ by simpa [← hωg] using hωc h hc) hv
    have hg0 := hinner_cl (g ω) (hc_sub ⟨ω, rfl⟩)
    rw [inner_self_eq_zero] at hg0; rwa [hωg]
  rw [← sub_eq_zero]; exact Lp.ext (Filter.EventuallyEq.trans hae0 (Lp.coeFn_zero H 2 P).symm)

/-- If `HasWeakIsonormalDeriv W P F DF` holds, then `weakIsonormalDeriv W P F = DF`. -/
theorem HasWeakIsonormalDeriv.weakIsonormalDeriv_eq (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    {DF : Lp H 2 P} (h : HasWeakIsonormalDeriv W P F DF) : weakIsonormalDeriv W P F = DF :=
  (InWeakIsonormalSobolev.hasWeakIsonormalDeriv ⟨DF, h⟩).unique hW h

/-- Uniqueness of weak Skorokhod divergences in `L²(P)`. -/
theorem HasIsonormalDiv.unique (hW : IsIsonormalProcess W P) {u : Lp H 2 P}
    {K₁ K₂ : Lp ℝ 2 P} (h₁ : HasIsonormalDiv W P u K₁) (h₂ : HasIsonormalDiv W P u K₂) :
    K₁ = K₂ := by
  have hsub := h₁.sub hW h₂; rw [sub_self] at hsub; rw [← sub_eq_zero]
  refine eq_zero_of_integral_mul_admissible_eq_zero hW hsub.2.1 fun d e he ψ hψ ↦ ?_
  have h0 := hsub.2.2 d e he ψ hψ; rw [integral_sum_mul_inner_lpZero _ e] at h0
  rw [integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _), ← h0]

/-- Graph closedness of `HasWeakIsonormalDeriv` under `L²(P) × L²(P; H)` convergence. -/
theorem HasWeakIsonormalDeriv.tendsto [CompleteSpace H] (hW : IsIsonormalProcess W P)
    {Fn : ℕ → Lp ℝ 2 P} {DFn : ℕ → Lp H 2 P} {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (hFn : Tendsto Fn atTop (𝓝 F)) (hDFn : Tendsto DFn atTop (𝓝 DF))
    (hn : ∀ n, HasWeakIsonormalDeriv W P (Fn n) (DFn n)) :
    HasWeakIsonormalDeriv W P F DF := by
  have := hW.isProbabilityMeasure
  have hF_meas : AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P :=
    (isClosed_aestronglyMeasurable (isonormalSigma_le hW)).mem_of_tendsto hFn
      (Eventually.of_forall fun n ↦ (hn n).1)
  have hDF_meas : AEStronglyMeasurable[isonormalSigma W] (DF : Ω → H) P :=
    (isClosed_aestronglyMeasurable (isonormalSigma_le hW)).mem_of_tendsto hDFn
      (Eventually.of_forall fun n ↦ (hn n).2.1)
  refine ⟨hF_meas, hDF_meas, fun d e he ψ hψ h ↦ ?_⟩
  let Ψ_lp : Lp ℝ 2 P := (hW.memLp_two_comp_linear e hψ).toLp _
  let Δ_lp : Lp ℝ 2 P := (hW.memLp_two_isonormalTestDiv e hψ h).toLp _
  let u_lp : Lp H 2 P := (ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P Ψ_lp
  have hl : ∀ G : Lp H 2 P, ∫ ω, inner ℝ (G ω) h * ψ (fun i ↦ W (e i) ω) ∂P = inner ℝ G u_lp :=
    fun G ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ h).coeFn_compLpL Ψ_lp,
        (hW.memLp_two_comp_linear e hψ).coeFn_toLp] with ω hω₁ hω₂
      rw [hω₁, ContinuousLinearMap.toSpanSingleton_apply, hω₂, real_inner_smul_right, mul_comm]
  have hr : ∀ G : Lp ℝ 2 P, ∫ ω, G ω * isonormalTestDiv W e ψ h ω ∂P = inner ℝ G Δ_lp :=
    fun G ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hW.memLp_two_isonormalTestDiv e hψ h).coeFn_toLp] with ω hω
      rw [RCLike.inner_apply, conj_trivial, hω, mul_comm]
  rw [hl DF, hr F]
  have ht₁ : Tendsto (fun n ↦ inner ℝ (DFn n) u_lp) atTop (𝓝 (inner ℝ DF u_lp)) :=
    (((innerSL ℝ : Lp H 2 P →L[ℝ] Lp H 2 P →L[ℝ] ℝ).flip u_lp).continuous.tendsto DF).comp hDFn
  have ht₂ : Tendsto (fun n ↦ inner ℝ (Fn n) Δ_lp) atTop (𝓝 (inner ℝ F Δ_lp)) :=
    (((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip Δ_lp).continuous.tendsto F).comp hFn
  refine tendsto_nhds_unique ht₁ (ht₂.congr' (Eventually.of_forall fun n ↦ ?_))
  dsimp only; rw [← hl (DFn n), ← hr (Fn n), (hn n).2.2 d e he ψ hψ h]

/-- Graph closedness of `HasIsonormalDiv` under `L²(P; H) × L²(P)` convergence. -/
theorem HasIsonormalDiv.tendsto [CompleteSpace H] (hW : IsIsonormalProcess W P)
    {un : ℕ → Lp H 2 P} {Kn : ℕ → Lp ℝ 2 P} {u : Lp H 2 P} {K : Lp ℝ 2 P}
    (hun : Tendsto un atTop (𝓝 u)) (hKn : Tendsto Kn atTop (𝓝 K))
    (hn : ∀ n, HasIsonormalDiv W P (un n) (Kn n)) :
    HasIsonormalDiv W P u K := by
  have := hW.isProbabilityMeasure
  have hu_meas : AEStronglyMeasurable[isonormalSigma W] (u : Ω → H) P :=
    (isClosed_aestronglyMeasurable (isonormalSigma_le hW)).mem_of_tendsto hun
      (Eventually.of_forall fun n ↦ (hn n).1)
  have hK_meas : AEStronglyMeasurable[isonormalSigma W] (K : Ω → ℝ) P :=
    (isClosed_aestronglyMeasurable (isonormalSigma_le hW)).mem_of_tendsto hKn
      (Eventually.of_forall fun n ↦ (hn n).2.1)
  refine ⟨hu_meas, hK_meas, fun d e he ψ hψ ↦ ?_⟩
  let Ψ_lp : Lp ℝ 2 P := (hW.memLp_two_comp_linear e hψ).toLp _
  let cp_lp : Fin d → Lp ℝ 2 P := fun i ↦ (hW.memLp_two_comp_of_cont_poly e
    (hψ.coordPartial_contDiff_and_poly i).1.continuous
    (hψ.coordPartial_contDiff_and_poly i).2.1).toLp _
  let term : Fin d → Lp H 2 P := fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P
    (cp_lp i)
  let Dψ_lp : Lp H 2 P := ∑ i : Fin d, term i
  have hl : ∀ v : Lp H 2 P,
      ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) * inner ℝ (v ω) (e i) ∂P =
        inner ℝ v Dψ_lp := fun v ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    have hterm : ∀ᵐ ω ∂P, ∀ i : Fin d,
        (term i : Ω → H) ω = coordPartial i ψ (fun j ↦ W (e j) ω) • e i :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (e i)).coeFn_compLpL (cp_lp i),
          (hW.memLp_two_comp_of_cont_poly e (hψ.coordPartial_contDiff_and_poly i).1.continuous
            (hψ.coordPartial_contDiff_and_poly i).2.1).coeFn_toLp] with ω hω₁ hω₂
        rw [hω₁, ContinuousLinearMap.toSpanSingleton_apply, hω₂]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, hterm] with ω hsum ht
    rw [hsum, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ht i, real_inner_smul_right, mul_comm]
  have hr : ∀ G : Lp ℝ 2 P, ∫ ω, ψ (fun j ↦ W (e j) ω) * G ω ∂P = inner ℝ G Ψ_lp :=
    fun G ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hW.memLp_two_comp_linear e hψ).coeFn_toLp] with ω hω
      rw [RCLike.inner_apply, conj_trivial, hω]
  rw [hl u, hr K]
  have ht₁ : Tendsto (fun n ↦ inner ℝ (un n) Dψ_lp) atTop (𝓝 (inner ℝ u Dψ_lp)) :=
    (((innerSL ℝ : Lp H 2 P →L[ℝ] Lp H 2 P →L[ℝ] ℝ).flip Dψ_lp).continuous.tendsto u).comp hun
  have ht₂ : Tendsto (fun n ↦ inner ℝ (Kn n) Ψ_lp) atTop (𝓝 (inner ℝ K Ψ_lp)) :=
    (((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip Ψ_lp).continuous.tendsto K).comp hKn
  refine tendsto_nhds_unique ht₁ (ht₂.congr' (Eventually.of_forall fun n ↦ ?_))
  dsimp only; rw [← hl (un n), ← hr (Kn n), (hn n).2.2 d e he ψ hψ]

omit [MeasurableSpace Ω] in
private lemma stronglyMeasurable_comp_linear {d : ℕ} (e : Fin d → H)
    {φ : (Fin d → ℝ) → ℝ} (hcont : Continuous φ) :
    @StronglyMeasurable Ω ℝ _ (isonormalSigma W) (fun ω ↦ φ (fun i ↦ W (e i) ω)) := by
  have hm : @Measurable Ω (Fin d → ℝ) (isonormalSigma W) inferInstance (fun ω i ↦ W (e i) ω) :=
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) (isonormalSigma W) _).mpr fun i ↦
      (@measurable_iff_comap_le Ω ℝ (isonormalSigma W) inferInstance _).mpr
        (comap_le_isonormalSigma W (e i))
  exact (hcont.measurable.comp hm).stronglyMeasurable

/-- Weak Malliavin derivative of any smooth cylindrical observable `φ (W ∘ e)`. -/
theorem hasWeakIsonormalDeriv_cylindrical (hW : IsIsonormalProcess W P) {d : ℕ} (e : Fin d → H)
    {φ : (Fin d → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) :
    HasWeakIsonormalDeriv W P ((hW.memLp_two_comp_linear e hφ).toLp _)
      (∑ i : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P)
        ((hW.memLp_two_comp_of_cont_poly e (hφ.coordPartial_contDiff_and_poly i).1.continuous
          (hφ.coordPartial_contDiff_and_poly i).2.1).toLp _)) := by
  have hcp_lp := fun i : Fin d ↦ hW.memLp_two_comp_of_cont_poly e
    (hφ.coordPartial_contDiff_and_poly i).1.continuous (hφ.coordPartial_contDiff_and_poly i).2.1
  let term : Fin d → Lp H 2 P := fun i ↦
    ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P) ((hcp_lp i).toLp _)
  have hF_meas : AEStronglyMeasurable[isonormalSigma W]
      (((hW.memLp_two_comp_linear e hφ).toLp _ : Lp ℝ 2 P) : Ω → ℝ) P :=
    (stronglyMeasurable_comp_linear e hφ.contDiff.continuous).aestronglyMeasurable.congr
      (hW.memLp_two_comp_linear e hφ).coeFn_toLp.symm
  have hterm : ∀ᵐ ω ∂P, ∀ i : Fin d,
      (term i : Ω → H) ω = coordPartial i φ (fun j ↦ W (e j) ω) • e i := ae_all_iff.mpr fun i ↦ by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (e i)).coeFn_compLpL ((hcp_lp i).toLp _),
      (hcp_lp i).coeFn_toLp] with ω hω₁ hω₂
    rw [hω₁, ContinuousLinearMap.toSpanSingleton_apply, hω₂]
  have hDF_meas : AEStronglyMeasurable[isonormalSigma W]
      ((∑ i : Fin d, term i : Lp H 2 P) : Ω → H) P := by
    have hsm : @StronglyMeasurable Ω H _ (isonormalSigma W)
        (fun ω ↦ ∑ i : Fin d, coordPartial i φ (fun j ↦ W (e j) ω) • e i) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (stronglyMeasurable_comp_linear e
          (hφ.coordPartial_contDiff_and_poly i).1.continuous).smul stronglyMeasurable_const
    have hae : (∑ i : Fin d, term i : Lp H 2 P) =ᵐ[P]
        fun ω ↦ ∑ i : Fin d, coordPartial i φ (fun j ↦ W (e j) ω) • e i := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, hterm] with ω hsum ht
      rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ ht i
    exact hsm.aestronglyMeasurable.congr hae.symm
  refine ⟨hF_meas, hDF_meas, fun d' e' _ ψ hψ h ↦ ?_⟩
  have hl_ae : (fun ω ↦ inner ℝ ((∑ i : Fin d, term i) ω) h * ψ (fun i ↦ W (e' i) ω)) =ᵐ[P]
      fun ω ↦ (∑ i : Fin d, coordPartial i φ (fun j ↦ W (e j) ω) * inner ℝ (e i) h) *
        ψ (fun j ↦ W (e' j) ω) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, hterm] with ω hsum ht
    rw [hsum, sum_inner]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ht i, real_inner_smul_left]
  have hr_ae : (fun ω ↦ ((hW.memLp_two_comp_linear e hφ).toLp _) ω *
      isonormalTestDiv W e' ψ h ω) =ᵐ[P]
      fun ω ↦ φ (fun i ↦ W (e i) ω) * isonormalTestDiv W e' ψ h ω := by
    filter_upwards [(hW.memLp_two_comp_linear e hφ).coeFn_toLp] with _ hω; rw [hω]
  rw [integral_congr_ae hl_ae, integral_congr_ae hr_ae]
  exact integral_cylindrical_IBP hW e e' hφ hψ h

/-- Weak Skorokhod divergence of any elementary cylindrical vector field
`ψ (W ∘ e) • h`. -/
theorem hasIsonormalDiv_cylindrical (hW : IsIsonormalProcess W P) {d : ℕ} (e : Fin d → H)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ) (h : H) :
    HasIsonormalDiv W P
      ((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P
        ((hW.memLp_two_comp_linear e hψ).toLp _))
      ((hW.memLp_two_isonormalTestDiv e hψ h).toLp _) := by
  let ψ_lp : Lp ℝ 2 P := (hW.memLp_two_comp_linear e hψ).toLp _
  have hu_sm : @StronglyMeasurable Ω H _ (isonormalSigma W)
      (fun ω ↦ ψ (fun j ↦ W (e j) ω) • h) :=
    (stronglyMeasurable_comp_linear e hψ.contDiff.continuous).smul stronglyMeasurable_const
  have hu_ae : ((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P ψ_lp : Ω → H) =ᵐ[P]
      fun ω ↦ ψ (fun j ↦ W (e j) ω) • h := by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ h).coeFn_compLpL ψ_lp,
      (hW.memLp_two_comp_linear e hψ).coeFn_toLp] with ω hω₁ hω₂
    rw [hω₁, ContinuousLinearMap.toSpanSingleton_apply, hω₂]
  have hK_sm : @StronglyMeasurable Ω ℝ _ (isonormalSigma W) (isonormalTestDiv W e ψ h) := by
    have hm : @Measurable Ω ℝ (isonormalSigma W) inferInstance (W h) :=
      (@measurable_iff_comap_le Ω ℝ (isonormalSigma W) inferInstance _).mpr
        (comap_le_isonormalSigma W h)
    have hm_cp : ∀ i : Fin d, @StronglyMeasurable Ω ℝ _ (isonormalSigma W)
        (fun ω ↦ coordPartial i ψ (fun j ↦ W (e j) ω)) := fun i ↦
      stronglyMeasurable_comp_linear e (hψ.coordPartial_contDiff_and_poly i).1.continuous
    exact ((stronglyMeasurable_comp_linear e hψ.contDiff.continuous).mul hm.stronglyMeasurable).sub
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        stronglyMeasurable_const.mul (hm_cp i))
  refine ⟨hu_sm.aestronglyMeasurable.congr hu_ae.symm,
    hK_sm.aestronglyMeasurable.congr (hW.memLp_two_isonormalTestDiv e hψ h).coeFn_toLp.symm,
    fun d' e' _ φ hφ ↦ ?_⟩
  have hl_ae : (fun ω ↦ ∑ i : Fin d', coordPartial i φ (fun j ↦ W (e' j) ω) *
      inner ℝ (((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P ψ_lp) ω) (e' i)) =ᵐ[P]
      fun ω ↦ (∑ i : Fin d', coordPartial i φ (fun j ↦ W (e' j) ω) * inner ℝ (e' i) h) *
        ψ (fun j ↦ W (e j) ω) := by
    filter_upwards [hu_ae] with _ hω
    simp only [hω, real_inner_smul_left, real_inner_comm h (e' _), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hr_ae : (fun ω ↦ φ (fun j ↦ W (e' j) ω) *
      ((hW.memLp_two_isonormalTestDiv e hψ h).toLp _) ω) =ᵐ[P]
      fun ω ↦ φ (fun j ↦ W (e' j) ω) * isonormalTestDiv W e ψ h ω := by
    filter_upwards [(hW.memLp_two_isonormalTestDiv e hψ h).coeFn_toLp] with _ hω; rw [hω]
  rw [integral_congr_ae hl_ae, integral_congr_ae hr_ae]
  exact integral_cylindrical_IBP hW e' e hφ hψ h

end LinearityAndUniqueness

/-! ### 4. Wiener Chaos Derivative Operator and Sobolev Characterization -/

section ChaosDerivative

section
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma inner_compLpL_toSpanSingleton (hW : IsIsonormalProcess W P) (h₁ h₂ : H)
    (X₁ X₂ : Lp ℝ 2 P) :
    inner ℝ ((ContinuousLinearMap.toSpanSingleton ℝ h₁).compLpL 2 P X₁)
      ((ContinuousLinearMap.toSpanSingleton ℝ h₂).compLpL 2 P X₂) =
      inner ℝ h₁ h₂ * inner ℝ X₁ X₂ := by
  have := hW.isProbabilityMeasure
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ h₁).coeFn_compLpL X₁,
    (ContinuousLinearMap.toSpanSingleton ℝ h₂).coeFn_compLpL X₂] with ω hω₁ hω₂
  rw [hω₁, hω₂, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left, real_inner_smul_right,
    RCLike.inner_apply, conj_trivial, real_inner_comm h₂ h₁]; ring

private def chaosDerivDiag (hW : IsIsonormalProcess W P) (q : ℕ) (h : H) : Lp H 2 P :=
  match q with
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P)
      (isonormalMultipleIntegral hW n (symTensorDiag n h))

private lemma inner_chaosDerivDiag (hW : IsIsonormalProcess W P) (m n : ℕ) (h₁ h₂ : H) :
    inner ℝ (chaosDerivDiag hW m h₁) (chaosDerivDiag hW n h₂) =
      if m = n then (m : ℝ) * (m.factorial : ℝ) * inner ℝ (symTensorDiag m h₁) (symTensorDiag m h₂)
      else 0 := by
  cases m with
  | zero => simp only [chaosDerivDiag, inner_zero_left, Nat.cast_zero, zero_mul]; split_ifs <;> rfl
  | succ m' =>
    cases n with
    | zero => simp only [chaosDerivDiag, inner_zero_right]; rw [ite_eq_right (Nat.succ_ne_zero m')]
    | succ n' =>
      simp only [chaosDerivDiag, real_inner_smul_left, real_inner_smul_right,
        inner_compLpL_toSpanSingleton hW]
      by_cases hmn : m' = n'
      · subst hmn
        rw [ite_eq_left rfl, inner_isonormalMultipleIntegral, inner_symTensorDiag,
          inner_symTensorDiag, Nat.factorial_succ]; push_cast; ring
      · rw [ite_eq_right (Nat.succ_ne_succ_iff.mpr hmn),
          inner_isonormalMultipleIntegral_of_ne hW hmn, mul_zero, mul_zero, mul_zero]

private lemma norm_linComb_chaosDerivDiag_sq (hW : IsIsonormalProcess W P) (q : ℕ) (c : H →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (chaosDerivDiag hW q) c‖ ^ 2 =
      ((q : ℝ) * (q.factorial : ℝ)) * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner, sum_inner, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [inner_sum, inner_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_chaosDerivDiag hW q q, ite_eq_left rfl]; ring

private lemma denseRange_linComb_symTensorDiag' (q : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ (symTensorDiag q : H → SymHilbertTensorPow H q)) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_span_symTensorDiag

end

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- The chaos Malliavin derivative operator `D|_{ℋ_q} ∘ I_q : H^{⊙ q} →L[ℝ] L²(P; H)`,
sending `h^{⊙ (n + 1)} ↦ (n + 1) I_n(h^{⊙ n}) • h`. -/
def isonormalChaosDerivOp (hW : IsIsonormalProcess W P) (q : ℕ) :
    SymHilbertTensorPow H q →L[ℝ] Lp H 2 P :=
  (Finsupp.linearCombination ℝ (chaosDerivDiag hW q)).extendOfNorm
    (Finsupp.linearCombination ℝ (symTensorDiag q))

/-- At `q = 0`, `isonormalChaosDerivOp hW 0` vanishes identically. -/
@[simp]
theorem isonormalChaosDerivOp_zero (hW : IsIsonormalProcess W P) :
    isonormalChaosDerivOp hW 0 = 0 := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    dense_span_symTensorDiag) ?_
  rintro _ ⟨h, rfl⟩
  have hnorm : ∃ C : ℝ, ∀ c : H →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (chaosDerivDiag hW 0) c‖ ≤
        C * ‖Finsupp.linearCombination ℝ (symTensorDiag 0) c‖ := ⟨0, fun c ↦ by
    have hz : Finsupp.linearCombination ℝ (chaosDerivDiag hW 0) c = 0 := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, chaosDerivDiag]
    rw [hz, norm_zero, zero_mul]⟩
  have hext := LinearMap.extendOfNorm_eq (denseRange_linComb_symTensorDiag' (H := H) 0) hnorm
    (Finsupp.single h (1 : ℝ))
  rw [Finsupp.linearCombination_single, one_smul] at hext
  simpa [isonormalChaosDerivOp, chaosDerivDiag] using hext

/-- Evaluation of `isonormalChaosDerivOp hW (n + 1)` on diagonal symmetric tensors. -/
theorem isonormalChaosDerivOp_succ_symTensorDiag (hW : IsIsonormalProcess W P) (n : ℕ) (h : H) :
    isonormalChaosDerivOp hW (n + 1) (symTensorDiag (n + 1) h) =
      ((n + 1 : ℕ) : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P)
        (isonormalMultipleIntegral hW n (symTensorDiag n h)) := by
  have hnorm : ∃ C : ℝ, ∀ c : H →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (chaosDerivDiag hW (n + 1)) c‖ ≤
        C * ‖Finsupp.linearCombination ℝ (symTensorDiag (n + 1)) c‖ := by
    refine ⟨Real.sqrt (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)), fun c ↦ ?_⟩
    have hsq : ‖Finsupp.linearCombination ℝ (chaosDerivDiag hW (n + 1)) c‖ ^ 2 ≤
        (Real.sqrt (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) *
          ‖Finsupp.linearCombination ℝ (symTensorDiag (n + 1)) c‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_linComb_chaosDerivDiag_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hext := LinearMap.extendOfNorm_eq (denseRange_linComb_symTensorDiag' (H := H) (n + 1))
    hnorm (Finsupp.single h (1 : ℝ))
  rw [Finsupp.linearCombination_single, one_smul] at hext
  simpa [isonormalChaosDerivOp, chaosDerivDiag] using hext

/-- Orthogonality of chaos derivatives of distinct orders `m ≠ n`. -/
theorem inner_isonormalChaosDerivOp_of_ne (hW : IsIsonormalProcess W P) {m n : ℕ} (hmn : m ≠ n)
    (f : SymHilbertTensorPow H m) (g : SymHilbertTensorPow H n) :
    inner ℝ (isonormalChaosDerivOp hW m f) (isonormalChaosDerivOp hW n g) = 0 := by
  have hdiag : ∀ h₁ h₂ : H, inner ℝ (isonormalChaosDerivOp hW m (symTensorDiag m h₁))
        (isonormalChaosDerivOp hW n (symTensorDiag n h₂)) = 0 := fun h₁ h₂ ↦ by
    cases m with
    | zero => simp
    | succ m' =>
      cases n with
      | zero => simp
      | succ n' =>
        rw [isonormalChaosDerivOp_succ_symTensorDiag, isonormalChaosDerivOp_succ_symTensorDiag]
        exact (inner_chaosDerivDiag hW (m' + 1) (n' + 1) h₁ h₂).trans (ite_eq_right hmn)
  have hleft : ∀ h₁ : H, inner ℝ (isonormalChaosDerivOp hW m (symTensorDiag m h₁))
        (isonormalChaosDerivOp hW n g) = 0 := fun h₁ ↦ by
    let L : SymHilbertTensorPow H n →L[ℝ] ℝ :=
      (innerSL ℝ (isonormalChaosDerivOp hW m (symTensorDiag m h₁))).comp
        (isonormalChaosDerivOp hW n)
    have hL0 : L = 0 := ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag)
      (by rintro _ ⟨h₂, rfl⟩; exact hdiag h₁ h₂)
    exact DFunLike.congr_fun hL0 g
  let L' : SymHilbertTensorPow H m →L[ℝ] ℝ :=
    ((innerSL ℝ : Lp H 2 P →L[ℝ] Lp H 2 P →L[ℝ] ℝ).flip (isonormalChaosDerivOp hW n g)).comp
      (isonormalChaosDerivOp hW m)
  have hL'0 : L' = 0 := ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag)
    (by rintro _ ⟨h₁, rfl⟩; exact hleft h₁)
  exact DFunLike.congr_fun hL'0 f

/-- Norm-squared formula
`‖isonormalChaosDerivOp hW q f‖ ^ 2 = q * ‖isonormalMultipleIntegral hW q f‖ ^ 2`. -/
theorem norm_isonormalChaosDerivOp_sq (hW : IsIsonormalProcess W P) (q : ℕ)
    (f : SymHilbertTensorPow H q) :
    ‖isonormalChaosDerivOp hW q f‖ ^ 2 =
      (q : ℝ) * ‖isonormalMultipleIntegral hW q f‖ ^ 2 := by
  have heq : ∀ c : H →₀ ℝ,
      ‖isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c)‖ ^ 2 =
        (q : ℝ) *
          ‖isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c)‖ ^ 2 :=
    fun c ↦ by
      have hmap : isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c) =
          Finsupp.linearCombination ℝ (chaosDerivDiag hW q) c := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        refine Finset.sum_congr rfl fun h _ ↦ congrArg (c h • ·) ?_
        cases q with
        | zero => simp [chaosDerivDiag]
        | succ n => exact isonormalChaosDerivOp_succ_symTensorDiag hW n h
      rw [hmap, norm_linComb_chaosDerivDiag_sq, norm_isonormalMultipleIntegral, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
  exact (denseRange_linComb_symTensorDiag' (H := H) q).induction_on f
    (isClosed_eq ((isonormalChaosDerivOp hW q).continuous.norm.pow 2)
      (continuous_const.mul ((isonormalMultipleIntegral hW q).continuous.norm.pow 2))) heq

/-- Inner-product identity
`inner ℝ (D(I_q f)) (D(I_q g)) = q * inner ℝ (I_q f) (I_q g)`. -/
theorem inner_isonormalChaosDerivOp (hW : IsIsonormalProcess W P) (q : ℕ)
    (f g : SymHilbertTensorPow H q) :
    inner ℝ (isonormalChaosDerivOp hW q f) (isonormalChaosDerivOp hW q g) =
      (q : ℝ) * inner ℝ (isonormalMultipleIntegral hW q f) (isonormalMultipleIntegral hW q g) := by
  have h1 := norm_isonormalChaosDerivOp_sq hW q (f + g)
  have h2 := norm_isonormalChaosDerivOp_sq hW q (f - g)
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real] at h1
  rw [map_sub, map_sub, norm_sub_sq_real, norm_sub_sq_real] at h2
  rw [norm_isonormalChaosDerivOp_sq hW q f, norm_isonormalChaosDerivOp_sq hW q g] at h1 h2
  linarith

/-- Every multiple Wiener–Itô integral `I_q f` belongs to `𝔻^{1,2}(W, P)` with weak
Malliavin derivative `isonormalChaosDerivOp hW q f`. -/
theorem hasWeakIsonormalDeriv_isonormalMultipleIntegral (hW : IsIsonormalProcess W P)
    (q : ℕ) (f : SymHilbertTensorPow H q) :
    HasWeakIsonormalDeriv W P
      (isonormalMultipleIntegral hW q f) (isonormalChaosDerivOp hW q f) := by
  have hdiag : ∀ h : H, HasWeakIsonormalDeriv W P
      (isonormalMultipleIntegral hW q (symTensorDiag q h))
      (isonormalChaosDerivOp hW q (symTensorDiag q h)) := fun h ↦ by
    let _ := hW.isProbabilityMeasure
    cases q with
    | zero =>
      rw [isonormalChaosDerivOp_zero, zero_apply, isonormalMultipleIntegral_zero_symTensorDiag hW h]
      exact HasWeakIsonormalDeriv.const hW 1
    | succ n =>
      by_cases hh : h = 0
      · subst hh
        have hs : symTensorDiag (n + 1) (0 : H) = 0 :=
          norm_eq_zero.mp (by rw [norm_symTensorDiag, norm_zero, zero_pow (Nat.succ_ne_zero n)])
        rw [hs, map_zero, map_zero]; exact HasWeakIsonormalDeriv.zero
      · let u : H := ‖h‖⁻¹ • h
        let e : Fin 1 → H := fun _ ↦ u
        let φ : (Fin 1 → ℝ) → ℝ := fun x ↦ ‖h‖ ^ (n + 1) * aeval (x 0) (hermite (n + 1))
        have hφ : IsAdmissibleObservable φ :=
          isAdmissibleObservable_scaled_hermite1 (‖h‖ ^ (n + 1)) (n + 1)
        have hcyl := hasWeakIsonormalDeriv_cylindrical hW e hφ
        have hFlp : (hW.memLp_two_comp_linear e hφ).toLp _ =
            isonormalMultipleIntegral hW (n + 1) (symTensorDiag (n + 1) h) := by
          apply Lp.ext
          filter_upwards [(hW.memLp_two_comp_linear e hφ).coeFn_toLp,
            coeFn_isonormalMultipleIntegral_symTensorDiag hW (n + 1) h] with ω hω₁ hω₂
          rw [hω₁, hω₂]
        have hcp : ∀ x : Fin 1 → ℝ, coordPartial 0 φ x =
            ‖h‖ ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * aeval (x 0) (hermite n)) := fun x ↦ by
          rw [coordPartial_eq_deriv_update]
          have hp := ((hermite (n + 1)).map (algebraMap ℤ ℝ)).hasDerivAt (x 0)
          rw [derivative_map, Polynomial.derivative_hermite_succ, nsmul_eq_mul, Polynomial.map_mul,
            Polynomial.map_natCast, eval_mul, eval_natCast] at hp
          simp_rw [eval_map_algebraMap] at hp; dsimp only [φ]; simp_rw [Function.update_self]
          exact (hp.const_mul (‖h‖ ^ (n + 1))).deriv
        let cp0 := hW.memLp_two_comp_of_cont_poly e
          (hφ.coordPartial_contDiff_and_poly 0).1.continuous
          (hφ.coordPartial_contDiff_and_poly 0).2.1
        have hDlp : (∑ i : Fin 1, ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P)
            ((hW.memLp_two_comp_of_cont_poly e
              (hφ.coordPartial_contDiff_and_poly i).1.continuous
              (hφ.coordPartial_contDiff_and_poly i).2.1).toLp _)) =
            isonormalChaosDerivOp hW (n + 1) (symTensorDiag (n + 1) h) := by
          rw [Fin.sum_univ_one, isonormalChaosDerivOp_succ_symTensorDiag]
          apply Lp.ext
          let iv := isonormalMultipleIntegral hW n (symTensorDiag n h)
          let termh := (ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P iv
          filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (e 0)).coeFn_compLpL (cp0.toLp _),
            cp0.coeFn_toLp, Lp.coeFn_smul ((n + 1 : ℕ) : ℝ) termh,
            (ContinuousLinearMap.toSpanSingleton ℝ h).coeFn_compLpL iv,
            coeFn_isonormalMultipleIntegral_symTensorDiag hW n h] with ω h₁ h₂ h₃ h₄ h₅
          rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, hcp, h₃, Pi.smul_apply, h₄,
            ContinuousLinearMap.toSpanSingleton_apply, h₅]
          have hnrm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
          change (‖h‖ ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * aeval (W u ω) (hermite n))) • u =
            ((n + 1 : ℕ) : ℝ) • ((‖h‖ ^ n * aeval (W u ω) (hermite n)) • h)
          dsimp only [u]; rw [smul_smul, smul_smul, pow_succ]; congr 1; field_simp
        rwa [hFlp, hDlp] at hcyl
  have hspan : ∀ c : H →₀ ℝ, HasWeakIsonormalDeriv W P
      (isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c))
      (isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c)) := fun c ↦ by
    classical
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    induction c.support using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact HasWeakIsonormalDeriv.zero
    | @insert h s hh ih =>
      simp only [Finset.sum_insert hh]; exact ((hdiag h).smul (c h)).add hW ih
  obtain ⟨a, ha_mem, ha_tend⟩ :=
    mem_closure_iff_seq_limit.mp (denseRange_linComb_symTensorDiag' (H := H) q f)
  choose seq hseq using ha_mem
  refine HasWeakIsonormalDeriv.tendsto hW
    ((isonormalMultipleIntegral hW q).continuous.tendsto f |>.comp ha_tend)
    ((isonormalChaosDerivOp hW q).continuous.tendsto f |>.comp ha_tend) fun k ↦ ?_
  change HasWeakIsonormalDeriv W P (isonormalMultipleIntegral hW q (a k))
    (isonormalChaosDerivOp hW q (a k))
  rw [← hseq k]; exact hspan (seq k)

/-- Every element of `isonormalChaosSubmodule hW q` belongs to `𝔻^{1,2}(W, P)`. -/
theorem inWeakIsonormalSobolev_of_mem_isonormalChaosSubmodule (hW : IsIsonormalProcess W P) {q : ℕ}
    {F : Lp ℝ 2 P} (hF : F ∈ isonormalChaosSubmodule hW q) : InWeakIsonormalSobolev W P F := by
  obtain ⟨f, rfl⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp hF
  exact ⟨_, hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q f⟩

/-- Duality identity against chaos derivatives: for any
`HasWeakIsonormalDeriv W P F DF` and `g : SymHilbertTensorPow H q`,
`inner ℝ DF (isonormalChaosDerivOp hW q g) = q * inner ℝ F (I_q g)`. -/
theorem inner_weakIsonormalDeriv_isonormalChaosDerivOp (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasWeakIsonormalDeriv W P F DF) (q : ℕ)
    (g : SymHilbertTensorPow H q) :
    inner ℝ DF (isonormalChaosDerivOp hW q g) =
      (q : ℝ) * inner ℝ F (isonormalMultipleIntegral hW q g) := by
  let L₁ : SymHilbertTensorPow H q →L[ℝ] ℝ := (innerSL ℝ DF).comp (isonormalChaosDerivOp hW q)
  let L₂ : SymHilbertTensorPow H q →L[ℝ] ℝ :=
    (q : ℝ) • ((innerSL ℝ F).comp (isonormalMultipleIntegral hW q))
  have hL : L₁ = L₂ := ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag) (by
      rintro _ ⟨v, rfl⟩
      change inner ℝ DF (isonormalChaosDerivOp hW q (symTensorDiag q v)) =
        (q : ℝ) * inner ℝ F (isonormalMultipleIntegral hW q (symTensorDiag q v))
      cases q with
      | zero => simp
      | succ n =>
        by_cases hv : v = 0
        · subst hv
          have hs : symTensorDiag (n + 1) (0 : H) = 0 :=
            norm_eq_zero.mp (by rw [norm_symTensorDiag, norm_zero, zero_pow (Nat.succ_ne_zero n)])
          simp [hs]
        · let u : H := ‖v‖⁻¹ • v
          let ψ : (Fin 1 → ℝ) → ℝ := fun x ↦ ‖v‖ ^ n * aeval (x 0) (hermite n)
          have hibp := h.2.2 1 (fun _ ↦ u) (orthonormal_unit_singleton hv) ψ
            (isAdmissibleObservable_scaled_hermite1 (‖v‖ ^ n) n) v
          let iv := isonormalMultipleIntegral hW n (symTensorDiag n v)
          have hl : ∫ ω, inner ℝ (DF ω) v * ψ (fun _ ↦ W u ω) ∂P =
              ((n + 1 : ℕ) : ℝ)⁻¹ *
                inner ℝ DF (isonormalChaosDerivOp hW (n + 1) (symTensorDiag (n + 1) v)) := by
            rw [isonormalChaosDerivOp_succ_symTensorDiag, real_inner_smul_right,
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLpL iv,
              coeFn_isonormalMultipleIntegral_symTensorDiag hW n v] with ω hω₁ hω₂
            dsimp only [ψ, u]
            rw [hω₁, ContinuousLinearMap.toSpanSingleton_apply, hω₂,
              real_inner_smul_right, mul_comm]
          have hr : ∫ ω, F ω * isonormalTestDiv W (fun _ : Fin 1 ↦ u) ψ v ω ∂P =
              inner ℝ F (isonormalMultipleIntegral hW (n + 1) (symTensorDiag (n + 1) v)) := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [coeFn_isonormalMultipleIntegral_symTensorDiag hW (n + 1) v] with ω hω
            rw [RCLike.inner_apply, conj_trivial, hω]
            have hcp : coordPartial 0 ψ (fun _ : Fin 1 ↦ W u ω) =
                ‖v‖ ^ n * aeval (W u ω) (derivative (hermite n)) := by
              rw [coordPartial_eq_deriv_update]
              have hp := ((hermite n).map (algebraMap ℤ ℝ)).hasDerivAt (W u ω)
              rw [derivative_map] at hp; simp_rw [eval_map_algebraMap] at hp
              dsimp only [ψ]; simp_rw [Function.update_self]; exact (hp.const_mul (‖v‖ ^ n)).deriv
            have huv : inner ℝ u v = ‖v‖ := by
              rw [show u = ‖v‖⁻¹ • v from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq,
                sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
            have hWv : W v ω = ‖v‖ * W u ω := by
              have hv_eq : v = ‖v‖ • u := by
                simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
              conv_lhs => rw [hv_eq, W.map_smul, Pi.smul_apply, smul_eq_mul]
            rw [isonormalTestDiv_apply, Fin.sum_univ_one, hcp, huv, hWv, hermite_succ,
              map_sub, map_mul, aeval_X]; dsimp only [ψ]; rw [pow_succ]; ring
          rw [hl, hr] at hibp
          have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          calc inner ℝ DF (isonormalChaosDerivOp hW (n + 1) (symTensorDiag (n + 1) v))
              = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ *
                  inner ℝ DF (isonormalChaosDerivOp hW (n + 1) (symTensorDiag (n + 1) v))) := by
                field_simp
            _ = ((n + 1 : ℕ) : ℝ) *
                  inner ℝ F (isonormalMultipleIntegral hW (n + 1) (symTensorDiag (n + 1) v)) := by
                rw [hibp])
  exact DFunLike.congr_fun hL g

private lemma norm_finsetSum_sq_of_ortho {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (K : Finset ι)
    (hortho : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ‖∑ i ∈ K, v i‖ ^ 2 = ∑ i ∈ K, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [inner_sum, Finset.sum_eq_single q (fun m hm hmq ↦ hortho q hq m hm hmq.symm)
    fun hqn ↦ False.elim (hqn hq), real_inner_self_eq_norm_sq]

private lemma hasSum_of_ortho_summable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℕ → E}
    (hortho : ∀ m n, m ≠ n → inner ℝ (v m) (v n) = 0)
    (hs : Summable (fun q : ℕ ↦ ‖v q‖ ^ 2)) :
    ∃ G : E, HasSum v G ∧ HasSum (fun q : ℕ ↦ ‖v q‖ ^ 2) (‖G‖ ^ 2) := by
  let s : ℕ → E := fun N ↦ ∑ q ∈ Finset.range N, v q
  have hsum_F : ∀ K : Finset ℕ, ‖∑ q ∈ K, v q‖ ^ 2 = ∑ q ∈ K, ‖v q‖ ^ 2 := fun K ↦
    norm_finsetSum_sq_of_ortho K fun m _ n _ hmn ↦ hortho m n hmn
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq)
      (ε ^ 2) (sq_pos_of_pos hε)
    have hb : ∀ m n, N₀ ≤ m → m ≤ n → dist (s m) (s n) < ε := fun m n hm hmn ↦ by
      have hdiff : s n - s m = ∑ q ∈ Finset.Ico m n, v q := by
        dsimp only [s]; rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, add_sub_cancel_left]
      rw [dist_eq_norm, norm_sub_rev, hdiff]
      have hsq : ‖∑ q ∈ Finset.Ico m n, v q‖ ^ 2 < ε ^ 2 := by
        rw [hsum_F (Finset.Ico m n)]; have hd := hN₀ n (hm.trans hmn) m hm
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _)), Finset.range_eq_Ico,
          Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn,
          add_sub_cancel_left] at hd; exact hd
      nlinarith [norm_nonneg (∑ q ∈ Finset.Ico m n, v q), hε]
    exact ⟨N₀, fun m hm n hn ↦ by
      rcases le_total m n with hmn | hnm
      · exact hb m n hm hmn
      · rw [dist_comm]; exact hb n m hn hnm⟩
  obtain ⟨G, hG_tend⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have hhas : HasSum v G := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]; intro ε hε
    have hsq_t : Tendsto (fun K : Finset ℕ ↦ ∑ q ∈ K, ‖v q‖ ^ 2)
        atTop (𝓝 (∑' q : ℕ, ‖v q‖ ^ 2)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hs.hasSum
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hsq_t) (ε ^ 2 / 2) (by positivity)
    refine ⟨K₀, fun K hK ↦ ?_⟩
    let N := K.sup id + 1
    have hKN : K ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have htend_tail : Tendsto (fun M' : ℕ ↦ ‖s M' - ∑ q ∈ K, v q‖ ^ 2)
        atTop (𝓝 (‖G - ∑ q ∈ K, v q‖ ^ 2)) :=
      ((continuous_id.sub continuous_const).norm.pow 2).continuousAt.tendsto.comp hG_tend
    have hle_tail : ∀ M' ≥ N, ‖s M' - ∑ q ∈ K, v q‖ ^ 2 ≤ ε ^ 2 / 2 := fun M' hM' ↦ by
      rw [show s M' - ∑ q ∈ K, v q = ∑ q ∈ Finset.range M' \ K, v q from
        (Finset.sum_sdiff_eq_sub (hKN.trans (Finset.range_mono hM'))).symm, hsum_F]
      have hdisj : Disjoint K₀ (Finset.range M' \ K) :=
        Finset.disjoint_left.mpr fun q hq0 hqdiff ↦ (Finset.mem_sdiff.mp hqdiff).2 (hK hq0)
      have hsum_L := Finset.sum_union hdisj (f := fun q ↦ ‖v q‖ ^ 2); have hd0 := hK₀ K₀ le_rfl
      have hts : ∀ S : Finset ℕ, ∑ q ∈ S, ‖v q‖ ^ 2 ≤ ∑' q : ℕ, ‖v q‖ ^ 2 :=
        fun S ↦ hs.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hts K₀))] at hd0
      linarith [hsum_L, hd0, hts (K₀ ∪ (Finset.range M' \ K))]
    have hlim_le := le_of_tendsto htend_tail (eventually_atTop.mpr ⟨N, hle_tail⟩)
    rw [dist_eq_norm, norm_sub_rev]; nlinarith [norm_nonneg (G - ∑ q ∈ K, v q), hε, hlim_le]
  have hnorm_has : HasSum (fun q : ℕ ↦ ‖v q‖ ^ 2) (‖G‖ ^ 2) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr ?_
    simp_rw [← hsum_F (Finset.range _)]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hhas.tendsto_sum_nat
  exact ⟨G, hhas, hnorm_has⟩

private lemma chaosProj_deriv_props (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) (q : ℕ) :
    HasWeakIsonormalDeriv W P (isonormalChaosProj hW q F)
      (weakIsonormalDeriv W P (isonormalChaosProj hW q F)) ∧
    ‖weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2 =
      (q : ℝ) * ‖isonormalChaosProj hW q F‖ ^ 2 := by
  obtain ⟨f, hf⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW q F)
  have hmal := hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q f
  rw [hf] at hmal; have heq := hmal.weakIsonormalDeriv_eq hW
  refine ⟨heq ▸ hmal, by rw [heq, norm_isonormalChaosDerivOp_sq, hf]⟩

private lemma chaosProj_deriv_ortho (hW : IsIsonormalProcess W P) (F G : Lp ℝ 2 P)
    {m n : ℕ} (hmn : m ≠ n) :
    inner ℝ (weakIsonormalDeriv W P (isonormalChaosProj hW m F))
      (weakIsonormalDeriv W P (isonormalChaosProj hW n G)) = 0 := by
  obtain ⟨f, hf⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW m F)
  obtain ⟨g, hg⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW n G)
  have h1 : weakIsonormalDeriv W P (isonormalChaosProj hW m F) = isonormalChaosDerivOp hW m f :=
    (hf ▸ hasWeakIsonormalDeriv_isonormalMultipleIntegral hW m f).weakIsonormalDeriv_eq hW
  have h2 : weakIsonormalDeriv W P (isonormalChaosProj hW n G) = isonormalChaosDerivOp hW n g :=
    (hg ▸ hasWeakIsonormalDeriv_isonormalMultipleIntegral hW n g).weakIsonormalDeriv_eq hW
  rw [h1, h2]; exact inner_isonormalChaosDerivOp_of_ne hW hmn f g

private lemma hasWeakIsonormalDeriv_range_sum (hW : IsIsonormalProcess W P)
    (F : Lp ℝ 2 P) (N : ℕ) :
    HasWeakIsonormalDeriv W P (∑ q ∈ Finset.range N, isonormalChaosProj hW q F)
      (∑ q ∈ Finset.range N, weakIsonormalDeriv W P (isonormalChaosProj hW q F)) := by
  induction N with
  | zero => simpa using HasWeakIsonormalDeriv.zero
  | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add hW (chaosProj_deriv_props hW F N).1

/-- **Wiener chaos expansion of weak Malliavin derivatives**: for any
`HasWeakIsonormalDeriv W P F DF`,
`HasSum (fun q ↦ weakIsonormalDeriv W P (isonormalChaosProj hW q F)) DF` in `L²(P; H)`. -/
theorem hasSum_weakIsonormalDeriv_isonormalChaosProj (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasWeakIsonormalDeriv W P F DF) :
    HasSum (fun q : ℕ ↦ weakIsonormalDeriv W P (isonormalChaosProj hW q F)) DF := by
  have hinner_q : ∀ q : ℕ,
      inner ℝ DF (weakIsonormalDeriv W P (isonormalChaosProj hW q F)) =
        ‖weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2 := fun q ↦ by
    obtain ⟨f, hf⟩ :=
      (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW q F)
    have heq :=
      (hf ▸ hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q f).weakIsonormalDeriv_eq hW
    rw [heq, inner_weakIsonormalDeriv_isonormalChaosDerivOp hW h q f,
      norm_isonormalChaosDerivOp_sq, hf]
    have hperp := inner_sub_isonormalChaosProj_eq_zero hW q F
      (isonormalChaosProj hW q F) (isonormalChaosProj_mem hW q F)
    rw [inner_sub_left, sub_eq_zero] at hperp; rw [hperp, real_inner_self_eq_norm_sq]
  have hs_le : ∀ N : ℕ,
      ∑ q ∈ Finset.range N, ‖weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2 ≤ ‖DF‖ ^ 2 :=
    fun N ↦ by
      have hnonneg : 0 ≤ ‖DF - ∑ q ∈ Finset.range N,
          weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2 := sq_nonneg _
      have hsum_sq := norm_finsetSum_sq_of_ortho
        (v := fun q ↦ weakIsonormalDeriv W P (isonormalChaosProj hW q F))
        (Finset.range N) fun m _ n _ hmn ↦ chaosProj_deriv_ortho hW F F hmn
      rw [norm_sub_sq_real, inner_sum, hsum_sq] at hnonneg
      simp_rw [hinner_q] at hnonneg; linarith
  have hsummable :
      Summable (fun q : ℕ ↦ ‖weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hs_le
  obtain ⟨G, hG_has, _⟩ := hasSum_of_ortho_summable_norm_sq
    (fun m n hmn ↦ chaosProj_deriv_ortho hW F F hmn) hsummable
  have hFG := HasWeakIsonormalDeriv.tendsto hW (hasSum_isonormalChaosProj hW F h.1).tendsto_sum_nat
    hG_has.tendsto_sum_nat (hasWeakIsonormalDeriv_range_sum hW F)
  rwa [h.unique hW hFG]

/-- **Dirichlet–Parseval identity**: for `HasWeakIsonormalDeriv W P F DF`,
`HasSum (fun q ↦ q * ‖isonormalChaosProj hW q F‖ ^ 2) (‖DF‖ ^ 2)`. -/
theorem hasSum_degree_mul_norm_isonormalChaosProj_sq (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasWeakIsonormalDeriv W P F DF) :
    HasSum (fun q : ℕ ↦ (q : ℝ) * ‖isonormalChaosProj hW q F‖ ^ 2) (‖DF‖ ^ 2) := by
  have hsum := hasSum_weakIsonormalDeriv_isonormalChaosProj hW h
  have hsum_fin : ∀ N : ℕ,
      ‖∑ q ∈ Finset.range N, weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2 =
        ∑ q ∈ Finset.range N, (q : ℝ) * ‖isonormalChaosProj hW q F‖ ^ 2 := fun N ↦ by
    rw [norm_finsetSum_sq_of_ortho (Finset.range N) fun m _ n _ hmn ↦
        chaosProj_deriv_ortho hW F F hmn]
    exact Finset.sum_congr rfl fun q _ ↦ (chaosProj_deriv_props hW F q).2
  have htend :
      Tendsto (fun N : ℕ ↦ ∑ q ∈ Finset.range N, (q : ℝ) * ‖isonormalChaosProj hW q F‖ ^ 2)
        atTop (nhds (‖DF‖ ^ 2)) := by
    simp_rw [← hsum_fin]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hsum.tendsto_sum_nat
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) _).mpr htend

/-- Characterization of the Malliavin–Sobolev domain `𝔻^{1,2}(W, P)`:
`F ∈ 𝔻^{1,2}(W, P)` if and only if `F` is `σ(W)`-measurable modulo null sets and
`Summable (fun q ↦ q * ‖J_q F‖ ^ 2)`. -/
theorem inWeakIsonormalSobolev_iff_summable (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    InWeakIsonormalSobolev W P F ↔
      AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P ∧
        Summable (fun q : ℕ ↦ (q : ℝ) * ‖isonormalChaosProj hW q F‖ ^ 2) := by
  constructor
  · rintro ⟨DF, hDF⟩; exact ⟨hDF.1, (hasSum_degree_mul_norm_isonormalChaosProj_sq hW hDF).summable⟩
  · rintro ⟨hF_meas, hs⟩
    have hs' : Summable (fun q : ℕ ↦ ‖weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ ^ 2) :=
      hs.congr fun q ↦ ((chaosProj_deriv_props hW F q).2).symm
    obtain ⟨DF, hDF_has, _⟩ := hasSum_of_ortho_summable_norm_sq
      (fun m n hmn ↦ chaosProj_deriv_ortho hW F F hmn) hs'
    exact ⟨DF, HasWeakIsonormalDeriv.tendsto hW
      (hasSum_isonormalChaosProj hW F hF_meas).tendsto_sum_nat hDF_has.tendsto_sum_nat
      (hasWeakIsonormalDeriv_range_sum hW F)⟩

/-- Chaos inner-product formula for weak Malliavin derivatives: `inner ℝ DF DG` equals
`∑' q : ℕ, (q : ℝ) * inner ℝ (isonormalChaosProj hW q F) (isonormalChaosProj hW q G)`. -/
theorem inner_weakIsonormalDeriv_eq_tsum (hW : IsIsonormalProcess W P)
    {F G : Lp ℝ 2 P} {DF DG : Lp H 2 P}
    (hF : HasWeakIsonormalDeriv W P F DF) (hG : HasWeakIsonormalDeriv W P G DG) :
    inner ℝ DF DG =
      ∑' q : ℕ, (q : ℝ) * inner ℝ (isonormalChaosProj hW q F) (isonormalChaosProj hW q G) := by
  have hsumF := hasSum_weakIsonormalDeriv_isonormalChaosProj hW hF
  have ht : HasSum (fun q : ℕ ↦
      inner ℝ (weakIsonormalDeriv W P (isonormalChaosProj hW q F)) DG) (inner ℝ DF DG) :=
    hsumF.map ((innerSL ℝ : Lp H 2 P →L[ℝ] Lp H 2 P →L[ℝ] ℝ).flip DG)
      ((innerSL ℝ).flip DG).continuous
  refine (ht.congr_fun fun q ↦ ?_).tsum_eq.symm
  obtain ⟨f, hf⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW q F)
  have heq :=
    (hf ▸ hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q f).weakIsonormalDeriv_eq hW
  conv_rhs =>
    rw [heq, real_inner_comm, inner_weakIsonormalDeriv_isonormalChaosDerivOp hW hG q f, hf,
      real_inner_comm]
  have hperp := inner_sub_isonormalChaosProj_eq_zero hW q G
    (isonormalChaosProj hW q F) (isonormalChaosProj_mem hW q F)
  rw [inner_sub_left, sub_eq_zero, real_inner_comm _ (isonormalChaosProj hW q G),
    real_inner_comm _ G] at hperp; rw [hperp]

end ChaosDerivative

end ProbabilityTheory
