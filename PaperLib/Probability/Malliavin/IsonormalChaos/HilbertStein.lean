module

public import PaperLib.Probability.Malliavin.IsonormalChaos.HilbertCalculus

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic
import PaperLib.Probability.Malliavin.DerivativeSkorokhod.ChainRule
import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Cylindrical Approximation, $C^1_b$ Chain Rule, and Malliavin–Stein Calculus

This module develops coordinate-free $C^1_b$ Malliavin–Stein calculus on `L²(P)` and
`L²(P; H)` for an arbitrary isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` over a
complete real Hilbert space `H`:

1. **Cylindrical approximation and weak integration by parts**:
   `ProbabilityTheory.isonormalCylindricalDeriv`,
   `ProbabilityTheory.exists_cylindrical_approx_of_hasWeakIsonormalDeriv`, and weak
   duality `ProbabilityTheory.HasWeakIsonormalDeriv.inner_eq_inner_of_hasIsonormalDiv`.
2. **$C^1_b$ closure and Malliavin–Skorokhod chain rule**:
   `ProbabilityTheory.memLp_two_comp_of_contDiff_bounded_deriv`,
   `ProbabilityTheory.memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv`,
   `ProbabilityTheory.HasWeakIsonormalDeriv.comp_contDiff_bounded_deriv`, and
   `ProbabilityTheory.integral_comp_mul_div_eq_integral_deriv_comp_mul_of_hasWeakIsonormalDeriv`.
3. **Pseudo-inverse Ornstein–Uhlenbeck operator and Stein covariance identity**:
   `ProbabilityTheory.isonormalPseudoInvOU` (`K_OU = (-L)⁻¹`), contraction bound,
   self-adjointness, commutation with Wiener chaos projections `isonormalChaosProj`,
   Sobolev regularity and variance gradient bound, inverse-OU Dirichlet duality and
   Skorokhod representation, and `ProbabilityTheory.weakIsonormalSteinWeight` with the
   coordinate-free Malliavin–Stein covariance identity and single-chaos simplification.

## Main declarations

* `ProbabilityTheory.isonormalCylindricalDeriv`,
  `ProbabilityTheory.isonormalCylindricalDeriv_def`,
  `ProbabilityTheory.exists_cylindrical_approx_of_hasWeakIsonormalDeriv`,
  `ProbabilityTheory.HasWeakIsonormalDeriv.inner_eq_inner_of_hasIsonormalDiv`.
* `ProbabilityTheory.memLp_two_comp_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.HasWeakIsonormalDeriv.comp_contDiff_bounded_deriv`,
  `ProbabilityTheory.integral_comp_mul_div_eq_integral_deriv_comp_mul_of_hasWeakIsonormalDeriv`.
* `ProbabilityTheory.isonormalChaosProj_zero_apply`,
  `ProbabilityTheory.integral_eq_zero_of_mem_isonormalChaosSubmodule`,
  `ProbabilityTheory.isonormalPseudoInvOU`, `ProbabilityTheory.isonormalPseudoInvOU_def`,
  `ProbabilityTheory.norm_isonormalPseudoInvOU_le_one`,
  `ProbabilityTheory.inner_isonormalPseudoInvOU_left`,
  `ProbabilityTheory.isSelfAdjoint_isonormalPseudoInvOU`,
  `ProbabilityTheory.isonormalChaosProj_isonormalPseudoInvOU`,
  `ProbabilityTheory.isonormalPseudoInvOU_isonormalChaosProj`,
  `ProbabilityTheory.isonormalPseudoInvOU_zero_chaos`,
  `ProbabilityTheory.isonormalPseudoInvOU_const`,
  `ProbabilityTheory.integral_isonormalPseudoInvOU_eq_zero`,
  `ProbabilityTheory.isonormalPseudoInvOU_eq_inv_smul_of_mem_isonormalChaosSubmodule`.
* `ProbabilityTheory.inWeakIsonormalSobolev_isonormalPseudoInvOU`,
  `ProbabilityTheory.norm_weakIsonormalDeriv_isonormalPseudoInvOU_sq_le_variance`,
  `ProbabilityTheory.inner_weakIsonormalDeriv_isonormalPseudoInvOU`,
  `ProbabilityTheory.hasIsonormalDiv_weakIsonormalDeriv_isonormalPseudoInvOU`,
  `ProbabilityTheory.weakIsonormalDeriv_isonormalPseudoInvOU_of_mem_isonormalChaosSubmodule`,
  `ProbabilityTheory.weakIsonormalSteinWeight`,
  `ProbabilityTheory.weakIsonormalSteinWeight_def`,
  `ProbabilityTheory.weakIsonormalSteinWeight_apply`,
  `ProbabilityTheory.integrable_weakIsonormalSteinWeight`,
  `ProbabilityTheory.integral_weakIsonormalSteinWeight_eq_integral_sq`,
  `ProbabilityTheory.integral_weakIsonormalSteinWeight_eq_variance`,
  `ProbabilityTheory.integral_mul_comp_eq_integral_deriv_comp_mul_weakIsonormalSteinWeight`,
  `ProbabilityTheory.weakIsonormalSteinWeight_ae_eq_of_mem_isonormalChaosSubmodule`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Cylindrical Approximation and Weak Integration by Parts -/

section CylindricalApproximation

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- Weak Malliavin gradient of a smooth cylindrical observable `φ (W ∘ e)` in
`Lp H 2 P`. -/
@[expose]
def isonormalCylindricalDeriv (hW : IsIsonormalProcess W P) {d : ℕ} (e : Fin d → H)
    {φ : (Fin d → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) : Lp H 2 P :=
  ∑ i : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P)
    ((hW.memLp_two_comp_of_cont_poly e (hφ.coordPartial_contDiff_and_poly i).1.continuous
      (hφ.coordPartial_contDiff_and_poly i).2.1).toLp _)

/-- Definitional equation for `isonormalCylindricalDeriv`. -/
lemma isonormalCylindricalDeriv_def (hW : IsIsonormalProcess W P) {d : ℕ} (e : Fin d → H)
    {φ : (Fin d → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) :
    isonormalCylindricalDeriv hW e hφ =
      ∑ i : Fin d, ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P)
        ((hW.memLp_two_comp_of_cont_poly e (hφ.coordPartial_contDiff_and_poly i).1.continuous
          (hφ.coordPartial_contDiff_and_poly i).2.1).toLp _) := rfl

private lemma coeFn_isonormalCylindricalDeriv (hW : IsIsonormalProcess W P) {d : ℕ}
    (e : Fin d → H) {φ : (Fin d → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) :
    ⇑(isonormalCylindricalDeriv hW e hφ) =ᵐ[P]
      fun ω ↦ ∑ i : Fin d, coordPartial i φ (fun j ↦ W (e j) ω) • e i := by
  have hcp := fun i : Fin d ↦ hW.memLp_two_comp_of_cont_poly e
    (hφ.coordPartial_contDiff_and_poly i).1.continuous
    (hφ.coordPartial_contDiff_and_poly i).2.1
  let term : Fin d → Lp H 2 P := fun i ↦
    ((ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 P) ((hcp i).toLp _)
  have hterms : ∀ᵐ ω ∂P, ∀ i : Fin d,
      (term i : Ω → H) ω = coordPartial i φ (fun j ↦ W (e j) ω) • e i :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (e i)).coeFn_compLpL ((hcp i).toLp _),
        (hcp i).coeFn_toLp] with ω h₁ h₂
      rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, hterms] with ω hsum ht
  rw [isonormalCylindricalDeriv_def, hsum]; exact Finset.sum_congr rfl fun i _ ↦ ht i

private def matCLM' {m d : ℕ} (A : Fin d → Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i ↦ ∑ k : Fin m, A i k * y k
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }

@[simp]
private lemma matCLM'_apply {m d : ℕ} (A : Fin d → Fin m → ℝ) (y : Fin m → ℝ) (i : Fin d) :
    matCLM' A y i = ∑ k : Fin m, A i k * y k := rfl

private lemma coordPartial_comp_linearMap' {m d : ℕ} (A : Fin d → Fin m → ℝ)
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

private lemma orthonormal_basis_span' {ι : Type*} [Finite ι] (v : ι → H) :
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

private lemma inner_sum_orthonormal' {m : ℕ} {u : Fin m → H} (hu : Orthonormal ℝ u)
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

private lemma isAdmissibleObservable_scaled_hermite' (r : ℝ) (n : ℕ) :
    IsAdmissibleObservable (fun x : Fin 1 → ℝ ↦ r * aeval (x 0) (hermite n)) := by
  have heq : (fun x : Fin 1 → ℝ ↦ r * aeval (x 0) (hermite n)) =
      fun x ↦ (r * Real.sqrt (n.factorial : ℝ)) *
        hermitePiFun (fun _ : Fin 1 ↦ n) x := funext fun x ↦ by
    simp only [hermitePiFun_apply, Fin.prod_univ_one]
    have hpos : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    field_simp
  rw [heq]; exact (isAdmissibleObservable_hermitePiFun (fun _ : Fin 1 ↦ n)).const_mul _

private lemma denseRange_linComb_symTensorDiag'' (q : ℕ) :
    DenseRange
      (Finsupp.linearCombination ℝ (symTensorDiag q : H → SymHilbertTensorPow H q)) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_span_symTensorDiag

private lemma ae_finsetSum_smul_lp {ι : Type*}
    (T : Finset ι) (a : ι → ℝ) (f : ι → Ω → ℝ) (X : ι → Lp ℝ 2 P)
    (hX : ∀ i ∈ T, f i =ᵐ[P] ⇑(X i)) :
    (fun ω ↦ ∑ i ∈ T, a i * f i ω) =ᵐ[P] ⇑(∑ i ∈ T, a i • X i) := by
  classical
  have hterms : ∀ᵐ ω ∂P, ∀ i ∈ (T : Set ι), f i ω = (X i) ω :=
    (ae_ball_iff T.countable_toSet).mpr hX
  filter_upwards [Lp.coeFn_fun_finsetSum T (fun i ↦ a i • X i),
    (ae_ball_iff T.countable_toSet).mpr fun i _ ↦ Lp.coeFn_smul (a i) (X i),
    hterms] with ω hsum hsmul hterm
  rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hterm i hi, hsmul i hi, Pi.smul_apply, smul_eq_mul]

private lemma hasWeakIsonormalDeriv_finsetSum {ι : Type*} (hW : IsIsonormalProcess W P)
    (T : Finset ι) (X : ι → Lp ℝ 2 P) (DX : ι → Lp H 2 P)
    (h : ∀ i ∈ T, HasWeakIsonormalDeriv W P (X i) (DX i)) :
    HasWeakIsonormalDeriv W P (∑ i ∈ T, X i) (∑ i ∈ T, DX i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using HasWeakIsonormalDeriv.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add hW
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Smooth cylindrical approximation in `𝔻^{1,2}(W, P)`: for every `(F, DF)` with
`HasWeakIsonormalDeriv W P F DF`, there exists a sequence of orthonormal cylindrical
observables `φ_k (W ∘ e_k)` converging to `F` both in `L²(P)` and `P`-almost everywhere,
whose cylindrical gradients `isonormalCylindricalDeriv hW (e_k) (hφ_k)` converge to `DF`
in `L²(P; H)`. -/
theorem exists_cylindrical_approx_of_hasWeakIsonormalDeriv [CompleteSpace H]
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (h : HasWeakIsonormalDeriv W P F DF) :
    ∃ (d : ℕ → ℕ) (e : ∀ k, Fin (d k) → H) (φ : ∀ k, (Fin (d k) → ℝ) → ℝ)
      (_ : ∀ k, Orthonormal ℝ (e k)) (hφ : ∀ k, IsAdmissibleObservable (φ k)),
      Tendsto (fun k ↦ (hW.memLp_two_comp_linear (e k) (hφ k)).toLp _) atTop (𝓝 F) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ φ k (fun i ↦ W (e k i) ω)) atTop (𝓝 (F ω))) ∧
      Tendsto (fun k ↦ isonormalCylindricalDeriv hW (e k) (hφ k)) atTop (𝓝 DF) := by
  classical
  have := hW.isProbabilityMeasure
  have hf_ex : ∀ q : ℕ, ∃ f : SymHilbertTensorPow H q,
      isonormalMultipleIntegral hW q f = isonormalChaosProj hW q F := fun q ↦
    (mem_isonormalChaosSubmodule_iff (hW := hW)).mp (isonormalChaosProj_mem hW q F)
  choose f hf_eq using hf_ex
  have hderiv_f : ∀ q : ℕ,
      isonormalChaosDerivOp hW q (f q) = weakIsonormalDeriv W P (isonormalChaosProj hW q F) := by
    intro q
    have hm := hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q (f q)
    rw [hf_eq q] at hm; exact (hm.weakIsonormalDeriv_eq hW).symm
  have happrox_q : ∀ (k q : ℕ), ∃ c : H →₀ ℝ,
      ‖isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c) -
        isonormalChaosProj hW q F‖ < 1 / ((k + 1 : ℝ) ^ 2) ∧
      ‖isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) c) -
        weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖ < 1 / ((k + 1 : ℝ) ^ 2) := by
    intro k q
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℝ) ^ 2) := by positivity
    have hc1 := ((isonormalMultipleIntegral hW q).continuous.tendsto (f q)).eventually
      (Metric.ball_mem_nhds _ hε)
    have hc2 := ((isonormalChaosDerivOp hW q).continuous.tendsto (f q)).eventually
      (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc1.and hc2)
    obtain ⟨c, hc⟩ := (denseRange_linComb_symTensorDiag'' (H := H) q).exists_dist_lt (f q) hδ
    have hc' : dist (Finsupp.linearCombination ℝ (symTensorDiag q) c) (f q) < δ :=
      dist_comm (f q) _ ▸ hc
    refine ⟨c, ?_, ?_⟩
    · rw [← hf_eq q, ← dist_eq_norm]; exact (hball (Metric.mem_ball.mpr hc')).1
    · rw [← hderiv_f q, ← dist_eq_norm]; exact (hball (Metric.mem_ball.mpr hc')).2
  choose c hc_bd using happrox_q
  let S : ℕ → Finset H := fun k ↦ (Finset.range (k + 1)).biUnion fun q ↦ (c k q).support
  have hbasis_ex : ∀ k : ℕ, ∃ (d : ℕ) (e : Fin d → H), Orthonormal ℝ e ∧
      ∃ coeff : S k → Fin d → ℝ, ∀ v : S k, v.1 = ∑ j : Fin d, coeff v j • e j :=
    fun k ↦ orthonormal_basis_span' (fun v : S k ↦ v.1)
  choose d₀ e₀ he₀ coeff₀ hcoeff₀ using hbasis_ex
  let atom : ∀ (k q : ℕ) (v : H), (Fin (d₀ k) → ℝ) → ℝ := fun k q v y ↦
    if hv : v ∈ S k then
      if v = 0 then (if q = 0 then 1 else 0)
      else ‖v‖ ^ q * aeval (∑ j : Fin (d₀ k), (‖v‖⁻¹ * coeff₀ k ⟨v, hv⟩ j) * y j) (hermite q)
    else 0
  have hatom_adm : ∀ k q v, IsAdmissibleObservable (atom k q v) := by
    intro k q v
    dsimp only [atom]
    split_ifs with hv hv0 hq0
    · exact isAdmissibleObservable_const 1
    · exact isAdmissibleObservable_const 0
    · let A : Fin 1 → Fin (d₀ k) → ℝ := fun _ j ↦ ‖v‖⁻¹ * coeff₀ k ⟨v, hv⟩ j
      have heq : (fun y : Fin (d₀ k) → ℝ ↦ ‖v‖ ^ q *
            aeval (∑ j : Fin (d₀ k), (‖v‖⁻¹ * coeff₀ k ⟨v, hv⟩ j) * y j) (hermite q)) =
          fun y ↦ (fun x : Fin 1 → ℝ ↦ ‖v‖ ^ q * aeval (x 0) (hermite q)) (matCLM' A y) := rfl
      rw [heq]
      exact (isAdmissibleObservable_scaled_hermite' (‖v‖ ^ q) q).comp_continuousLinearMap
        (matCLM' A)
    · exact isAdmissibleObservable_const 0
  let φ₀ : ∀ k, (Fin (d₀ k) → ℝ) → ℝ := fun k y ↦
    ∑ q ∈ Finset.range (k + 1), ∑ v ∈ (c k q).support, c k q v * atom k q v y
  have hφ₀_adm : ∀ k, IsAdmissibleObservable (φ₀ k) := fun k ↦
    isAdmissibleObservable_finsetSum (Finset.range (k + 1)) fun q _ ↦
      isAdmissibleObservable_finsetSum (c k q).support fun v _ ↦ (hatom_adm k q v).const_mul _
  let Gk : ℕ → Lp ℝ 2 P := fun k ↦
    ∑ q ∈ Finset.range (k + 1),
      isonormalMultipleIntegral hW q (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q))
  let DGk : ℕ → Lp H 2 P := fun k ↦
    ∑ q ∈ Finset.range (k + 1),
      isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q))
  have hGk_eq : ∀ k, (hW.memLp_two_comp_linear (e₀ k) (hφ₀_adm k)).toLp _ = Gk k := by
    intro k
    have hdiag_ae : ∀ q ∈ Finset.range (k + 1), ∀ v ∈ (c k q).support,
        (fun ω ↦ atom k q v (fun j ↦ W (e₀ k j) ω)) =ᵐ[P]
          ⇑(isonormalMultipleIntegral hW q (symTensorDiag q v)) := by
      intro q hq v hv
      have hvS : v ∈ S k := Finset.mem_biUnion.mpr ⟨q, hq, hv⟩
      filter_upwards [coeFn_isonormalMultipleIntegral_symTensorDiag hW q v] with ω hω
      rw [hω]; dsimp only [atom]; rw [dite_eq_left hvS]
      by_cases hv0 : v = 0
      · subst hv0; rw [ite_eq_left rfl]
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · simp
        · simp [zero_pow hqp.ne', hqp.ne']
      · rw [ite_eq_right hv0]
        have hv_eq : ‖v‖⁻¹ • v =
            ∑ j : Fin (d₀ k), (‖v‖⁻¹ * coeff₀ k ⟨v, hvS⟩ j) • e₀ k j := by
          have hv_sum : v = ∑ j : Fin (d₀ k), coeff₀ k ⟨v, hvS⟩ j • e₀ k j :=
            hcoeff₀ k ⟨v, hvS⟩
          nth_rw 2 [hv_sum]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        congr 2; rw [hv_eq]
        simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hq_ae : ∀ q ∈ Finset.range (k + 1),
        (fun ω ↦ ∑ v ∈ (c k q).support, c k q v * atom k q v (fun j ↦ W (e₀ k j) ω)) =ᵐ[P]
          ⇑(isonormalMultipleIntegral hW q
            (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q))) := by
      intro q hq
      have hlin : isonormalMultipleIntegral hW q
            (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q)) =
          ∑ v ∈ (c k q).support,
            c k q v • isonormalMultipleIntegral hW q (symTensorDiag q v) := by
        simp [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hlin]
      exact ae_finsetSum_smul_lp (c k q).support (c k q)
        (fun v ω ↦ atom k q v (fun j ↦ W (e₀ k j) ω))
        (fun v ↦ isonormalMultipleIntegral hW q (symTensorDiag q v)) (hdiag_ae q hq)
    have hfull_ae : (fun ω ↦ φ₀ k (fun j ↦ W (e₀ k j) ω)) =ᵐ[P] ⇑(Gk k) := by
      have hae := ae_finsetSum_smul_lp (Finset.range (k + 1)) (fun _ ↦ 1)
        (fun q ω ↦ ∑ v ∈ (c k q).support, c k q v * atom k q v (fun j ↦ W (e₀ k j) ω))
        (fun q ↦ isonormalMultipleIntegral hW q
          (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q))) hq_ae
      simpa only [one_mul, one_smul] using hae
    exact Lp.ext ((hW.memLp_two_comp_linear (e₀ k) (hφ₀_adm k)).coeFn_toLp.trans hfull_ae)
  have hGk_deriv : ∀ k, HasWeakIsonormalDeriv W P (Gk k) (DGk k) := fun k ↦
    hasWeakIsonormalDeriv_finsetSum hW (Finset.range (k + 1)) _ _ fun q _ ↦
      hasWeakIsonormalDeriv_isonormalMultipleIntegral hW q _
  have hDGk_eq : ∀ k, isonormalCylindricalDeriv hW (e₀ k) (hφ₀_adm k) = DGk k := fun k ↦ by
    have hcyl := hasWeakIsonormalDeriv_cylindrical hW (e₀ k) (hφ₀_adm k)
    rw [hGk_eq k] at hcyl; exact hcyl.unique hW (hGk_deriv k)
  have hdiff_F : Tendsto (fun k ↦ Gk k - ∑ q ∈ Finset.range (k + 1), isonormalChaosProj hW q F)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.range (k + 1),
            ‖isonormalMultipleIntegral hW q
              (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q)) -
              isonormalChaosProj hW q F‖
        ≤ ∑ _ ∈ Finset.range (k + 1), (1 / ((k + 1 : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun q _ ↦ (hc_bd k q).1.le
      _ = 1 / ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  have hdiff_DF : Tendsto (fun k ↦ DGk k -
      ∑ q ∈ Finset.range (k + 1), weakIsonormalDeriv W P (isonormalChaosProj hW q F))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.range (k + 1),
            ‖isonormalChaosDerivOp hW q (Finsupp.linearCombination ℝ (symTensorDiag q) (c k q)) -
              weakIsonormalDeriv W P (isonormalChaosProj hW q F)‖
        ≤ ∑ _ ∈ Finset.range (k + 1), (1 / ((k + 1 : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun q _ ↦ (hc_bd k q).2.le
      _ = 1 / ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  have hGk_tend : Tendsto Gk atTop (𝓝 F) := by
    have hsum : Tendsto (fun k ↦ ∑ q ∈ Finset.range (k + 1), isonormalChaosProj hW q F)
        atTop (𝓝 F) :=
      (hasSum_isonormalChaosProj hW F h.1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_add_cancel, zero_add] using hdiff_F.add hsum
  have hDGk_tend : Tendsto DGk atTop (𝓝 DF) := by
    have hsum : Tendsto
        (fun k ↦ ∑ q ∈ Finset.range (k + 1), weakIsonormalDeriv W P (isonormalChaosProj hW q F))
        atTop (𝓝 DF) :=
      (hasSum_weakIsonormalDeriv_isonormalChaosProj hW h).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)
    simpa only [sub_add_cancel, zero_add] using hdiff_DF.add hsum
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hGk_tend).exists_seq_tendsto_ae
  refine ⟨fun k ↦ d₀ (ns k), fun k ↦ e₀ (ns k), fun k ↦ φ₀ (ns k),
    fun k ↦ he₀ (ns k), fun k ↦ hφ₀_adm (ns k), ?_, ?_, ?_⟩
  · exact (hGk_tend.comp hns_mono.tendsto_atTop).congr fun k ↦ (hGk_eq (ns k)).symm
  · have hae_lp : ∀ᵐ ω ∂P, ∀ k : ℕ,
        (Gk (ns k) : Ω → ℝ) ω = φ₀ (ns k) (fun i ↦ W (e₀ (ns k) i) ω) :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(hW.memLp_two_comp_linear (e₀ (ns k)) (hφ₀_adm (ns k))).coeFn_toLp]
          with ω hω
        rw [← hGk_eq (ns k), hω]
    filter_upwards [hns_ae, hae_lp] with ω hω heq; exact hω.congr fun k ↦ heq k
  · exact (hDGk_tend.comp hns_mono.tendsto_atTop).congr fun k ↦ (hDGk_eq (ns k)).symm

/-- Weak integration-by-parts duality between `HasWeakIsonormalDeriv W P F DF` and
`HasIsonormalDiv W P u K`: `inner ℝ DF u = inner ℝ F K`. -/
theorem HasWeakIsonormalDeriv.inner_eq_inner_of_hasIsonormalDiv [CompleteSpace H]
    (hW : IsIsonormalProcess W P) {F K : Lp ℝ 2 P} {DF u : Lp H 2 P}
    (hF : HasWeakIsonormalDeriv W P F DF) (hu : HasIsonormalDiv W P u K) :
    inner ℝ DF u = inner ℝ F K := by
  obtain ⟨d, e, φ, he, hφ, hF_tend, _, hDF_tend⟩ :=
    exists_cylindrical_approx_of_hasWeakIsonormalDeriv hW hF
  have hid : ∀ k : ℕ,
      inner ℝ (isonormalCylindricalDeriv hW (e k) (hφ k)) u =
        inner ℝ ((hW.memLp_two_comp_linear (e k) (hφ k)).toLp _) K := fun k ↦ by
    have hl : inner ℝ (isonormalCylindricalDeriv hW (e k) (hφ k)) u =
        ∫ ω, ∑ i : Fin (d k),
          coordPartial i (φ k) (fun j ↦ W (e k j) ω) * inner ℝ (u ω) (e k i) ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_isonormalCylindricalDeriv hW (e k) (hφ k)] with ω hω
      rw [hω, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm]
    have hr : inner ℝ ((hW.memLp_two_comp_linear (e k) (hφ k)).toLp _) K =
        ∫ ω, φ k (fun j ↦ W (e k j) ω) * K ω ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hW.memLp_two_comp_linear (e k) (hφ k)).coeFn_toLp] with ω hω
      rw [RCLike.inner_apply, conj_trivial, hω, mul_comm]
    rw [hl, hr]; exact hu.2.2 (d k) (e k) (he k) (φ k) (hφ k)
  have ht1 : Tendsto (fun k ↦ inner ℝ (isonormalCylindricalDeriv hW (e k) (hφ k)) u)
      atTop (𝓝 (inner ℝ DF u)) :=
    (((innerSL ℝ : Lp H 2 P →L[ℝ] Lp H 2 P →L[ℝ] ℝ).flip u).continuous.tendsto DF).comp hDF_tend
  have ht2 : Tendsto (fun k ↦ inner ℝ ((hW.memLp_two_comp_linear (e k) (hφ k)).toLp _) K)
      atTop (𝓝 (inner ℝ F K)) :=
    (((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip K).continuous.tendsto F).comp hF_tend
  exact tendsto_nhds_unique ht1 (ht2.congr fun k ↦ (hid k).symm)

end CylindricalApproximation

/-! ### 2. $C^1_b$ Closure and Coordinate-Free Malliavin–Skorokhod Chain Rule -/

section ChainRule

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

/-- Composition of a bounded-derivative `C¹(ℝ)` map with an `L²(P)` observable remains in
`L²(P)`. -/
theorem memLp_two_comp_of_contDiff_bounded_deriv [IsFiniteMeasure P]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : Ω → ℝ} (hF : MemLp F 2 P) : MemLp (fun ω ↦ ψ (F ω)) 2 P := by
  obtain ⟨B, hB⟩ := hB
  have hlip : LipschitzWith (Real.toNNReal (max B 0)) (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero)
      fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right B 0),
          Real.norm_eq_abs, deriv_sub_const]
        exact (hB y).trans (le_max_left B 0)
  exact ((hlip.comp_memLp (sub_self (ψ 0)) hF).add (memLp_const (ψ 0))).ae_eq
    (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]
      exact sub_add_cancel _ _)

/-- Pointwise scalar-vector product `ω ↦ deriv ψ (F ω) • G ω` belongs to `L²(P; H)` when
`│deriv ψ│` is uniformly bounded and `G ∈ L²(P; H)`. -/
theorem memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : Ω → ℝ} {G : Ω → H} (hF_meas : AEStronglyMeasurable F P) (hG : MemLp G 2 P) :
    MemLp (fun ω ↦ deriv ψ (F ω) • G ω) 2 P := by
  obtain ⟨B, hB⟩ := hB
  refine hG.of_le_mul (c := max B 0)
    (((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable hF_meas).smul hG.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB (F ω)).trans (le_max_left B 0)) (norm_nonneg _)

omit [MeasurableSpace Ω] in
private lemma isonormalTestDiv_eq_classicalSkorokhodDiv_comp' {m d : ℕ}
    {u : Fin m → H} (hu : Orthonormal ℝ u) (B : Fin d → Fin m → ℝ) (c : Fin m → ℝ)
    {e : Fin d → H} {h : H} (he : ∀ j, e j = ∑ k : Fin m, B j k • u k)
    (hh : h = ∑ k : Fin m, c k • u k) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ)
    (ω : Ω) :
    isonormalTestDiv W e ψ h ω =
      classicalSkorokhodDiv (fun y k ↦ c k * ψ (matCLM' B y)) (fun k ↦ W (u k) ω) := by
  have he_eq : (fun j ↦ W (e j) ω) = matCLM' B (fun k ↦ W (u k) ω) := by
    ext j; rw [he j]
    simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hh_eq : W h ω = ∑ k : Fin m, c k * W (u k) ω := by
    rw [hh]; simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hinner_eq : ∀ j : Fin d, inner ℝ (e j) h = ∑ k : Fin m, B j k * c k := fun j ↦ by
    rw [he j, hh]; exact inner_sum_orthonormal' hu (B j) c
  have hcp : ∀ k : Fin m,
      coordPartial k (fun z ↦ c k * ψ (matCLM' B z)) (fun k' ↦ W (u k') ω) =
        c k * ∑ j : Fin d, B j k * coordPartial j ψ (matCLM' B (fun k' ↦ W (u k') ω)) :=
    fun k ↦ by
      rw [coordPartial_eq_deriv_update,
        show (fun t : ℝ ↦ c k * ψ (matCLM' B (Function.update (fun k' ↦ W (u k') ω) k t))) =
          fun t ↦ c k * (fun z ↦ ψ (matCLM' B z))
            (Function.update (fun k' ↦ W (u k') ω) k t) from rfl,
        deriv_const_mul_field]
      change c k * deriv (fun t ↦ (fun z ↦ ψ (matCLM' B z))
          (Function.update (fun k' ↦ W (u k') ω) k t)) ((fun k' ↦ W (u k') ω) k) = _
      rw [← coordPartial_eq_deriv_update k (fun z ↦ ψ (matCLM' B z)) (fun k' ↦ W (u k') ω),
        coordPartial_comp_linearMap' B (matCLM' B) (fun _ _ ↦ rfl) hψ.contDiff k]
  simp only [classicalSkorokhodDiv_apply, isonormalTestDiv_apply, he_eq, hh_eq, hinner_eq, hcp,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasWeakIsonormalDeriv_comp_cylindrical (hW : IsIsonormalProcess W P)
    [IsFiniteMeasure P] {d : ℕ} (e : Fin d → H) {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsAdmissibleObservable φ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    let F₀ : Lp ℝ 2 P := (hW.memLp_two_comp_linear e hφ).toLp _
    let DF₀ : Lp H 2 P := isonormalCylindricalDeriv hW e hφ
    HasWeakIsonormalDeriv W P
      ((memLp_two_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F₀)).toLp (fun ω ↦ ψ (F₀ ω)))
      ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable F₀) (Lp.memLp DF₀)).toLp
        (fun ω ↦ deriv ψ (F₀ ω) • DF₀ ω)) := by
  have := hW.isProbabilityMeasure
  let F₀ : Lp ℝ 2 P := (hW.memLp_two_comp_linear e hφ).toLp _
  let DF₀ : Lp H 2 P := isonormalCylindricalDeriv hW e hφ
  have hcyl := hasWeakIsonormalDeriv_cylindrical hW e hφ
  change HasWeakIsonormalDeriv W P F₀ DF₀ at hcyl
  have hψF_lp := memLp_two_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F₀)
  have hdψDF_lp := memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable F₀) (Lp.memLp DF₀)
  refine ⟨(hψ.continuous.comp_aestronglyMeasurable hcyl.1).congr hψF_lp.coeFn_toLp.symm,
    (((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable hcyl.1).smul hcyl.2.1).congr
      hdψDF_lp.coeFn_toLp.symm,
    fun d' e' _ η hη h ↦ ?_⟩
  let v : Option (Fin d ⊕ Fin d') → H := Option.elim' h (Sum.elim e e')
  obtain ⟨m, u, hu, C, hC⟩ := orthonormal_basis_span' v
  let A : Fin d → Fin m → ℝ := fun i k ↦ C (some (Sum.inl i)) k
  let B : Fin d' → Fin m → ℝ := fun j k ↦ C (some (Sum.inr j)) k
  let c : Fin m → ℝ := fun k ↦ C none k
  let Φ : (Fin m → ℝ) → ℝ := fun y ↦ φ (matCLM' A y)
  let V : Fin m → (Fin m → ℝ) → ℝ := fun k y ↦ c k * η (matCLM' B y)
  have hΦ : IsAdmissibleObservable Φ := hφ.comp_continuousLinearMap (matCLM' A)
  have hV : ∀ k : Fin m, IsAdmissibleObservable (V k) := fun k ↦
    (hη.comp_continuousLinearMap (matCLM' B)).const_mul (c k)
  have hmal := hasMalliavinDerivative_comp_contDiff_of_contDiff
    (hΦ.contDiff.of_le (by simp)) hΦ.memLp_two_pi_gaussianReal
    (fun k ↦ hΦ.memLp_coordPartial_two_pi_gaussianReal k) hψ hB V hV
  have hψΦ_lp := memLp_comp_of_contDiff_bounded_deriv hψ hB hΦ.memLp_two_pi_gaussianReal
  have hdψΦ_lp := fun k : Fin m ↦ memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
    ((hΦ.contDiff.of_le (by simp) : ContDiff ℝ 1 Φ).continuous.aestronglyMeasurable)
    (hΦ.memLp_coordPartial_two_pi_gaussianReal k)
  let X : Ω → Fin m → ℝ := fun ω k ↦ W (u k) ω
  have hlaw := hW.hasLaw_pi_of_orthonormal hu
  have he₁ : ∀ ω, (fun i ↦ W (e i) ω) = matCLM' A (X ω) := fun ω ↦ by
    ext i; change W (v (some (Sum.inl i))) ω = _; rw [hC (some (Sum.inl i))]
    simp [A, X, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have he₂ : ∀ ω, (fun j ↦ W (e' j) ω) = matCLM' B (X ω) := fun ω ↦ by
    ext j; change W (v (some (Sum.inr j))) ω = _; rw [hC (some (Sum.inr j))]
    simp [B, X, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hin₁ : ∀ i : Fin d, inner ℝ (e i) h = ∑ k : Fin m, A i k * c k := fun i ↦ by
    change inner ℝ (v (some (Sum.inl i))) (v none) = _
    rw [hC (some (Sum.inl i)), hC none]; exact inner_sum_orthonormal' hu (A i) c
  have hg1_cont : Continuous
      (fun y : Fin m → ℝ ↦ ∑ k : Fin m, (deriv ψ (Φ y) * coordPartial k Φ y) * V k y) :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (((hψ.continuous_deriv le_rfl).comp hΦ.contDiff.continuous).mul
        (hΦ.coordPartial_contDiff_and_poly k).1.continuous).mul (hV k).contDiff.continuous
  have hg2_cont : Continuous
      (fun y : Fin m → ℝ ↦ ψ (Φ y) * classicalSkorokhodDiv (fun z k ↦ V k z) y) :=
    (hψ.continuous.comp hΦ.contDiff.continuous).mul (continuous_classicalSkorokhodDiv hV)
  have hlhs_m : ∑ k : Fin m, ∫ y, ((hdψΦ_lp k).toLp _) y * V k y ∂γ[Fin m] =
      ∫ y, ∑ k : Fin m, (deriv ψ (Φ y) * coordPartial k Φ y) * V k y ∂γ[Fin m] := by
    have hterm : ∀ k : Fin m,
        ∫ y, ((hdψΦ_lp k).toLp _) y * V k y ∂γ[Fin m] =
          ∫ y, (deriv ψ (Φ y) * coordPartial k Φ y) * V k y ∂γ[Fin m] := fun k ↦ by
      refine integral_congr_ae ?_; filter_upwards [(hdψΦ_lp k).coeFn_toLp] with y hy; rw [hy]
    have hint : ∀ k : Fin m,
        Integrable (fun y ↦ (deriv ψ (Φ y) * coordPartial k Φ y) * V k y) γ[Fin m] := fun k ↦
      (hdψΦ_lp k).integrable_mul (hV k).memLp_two_pi_gaussianReal
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  have hrhs_m : ∫ y, (hψΦ_lp.toLp _) y * classicalSkorokhodDiv (fun z k ↦ V k z) y ∂γ[Fin m] =
      ∫ y, ψ (Φ y) * classicalSkorokhodDiv (fun z k ↦ V k z) y ∂γ[Fin m] := by
    refine integral_congr_ae ?_; filter_upwards [hψΦ_lp.coeFn_toLp] with y hy; rw [hy]
  have hl_pull : ∫ ω, inner ℝ ((hdψDF_lp.toLp _) ω) h * η (fun i ↦ W (e' i) ω) ∂P =
      ∫ ω, (∑ k : Fin m, (deriv ψ (Φ (X ω)) * coordPartial k Φ (X ω)) * V k (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hdψDF_lp.coeFn_toLp, (hW.memLp_two_comp_linear e hφ).coeFn_toLp,
      coeFn_isonormalCylindricalDeriv hW e hφ] with ω h₁ h₂ h₃
    have hF₀ : F₀ ω = Φ (X ω) := by rw [h₂, he₁ ω]
    have hDF₀ : DF₀ ω = ∑ i : Fin d, coordPartial i φ (matCLM' A (X ω)) • e i := by
      rw [h₃, he₁ ω]
    rw [h₁, hF₀, hDF₀, real_inner_smul_left, sum_inner, he₂ ω]
    have hcp : ∀ k : Fin m, coordPartial k Φ (X ω) =
        ∑ i : Fin d, A i k * coordPartial i φ (matCLM' A (X ω)) := fun k ↦
      coordPartial_comp_linearMap' A (matCLM' A) (fun _ _ ↦ rfl) hφ.contDiff k (X ω)
    simp_rw [real_inner_smul_left, hin₁, V, hcp]
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hr_pull : ∫ ω, (hψF_lp.toLp _) ω * isonormalTestDiv W e' η h ω ∂P =
      ∫ ω, ψ (Φ (X ω)) * classicalSkorokhodDiv (fun z k ↦ V k z) (X ω) ∂P := by
    refine integral_congr_ae ?_
    have he'_rep : ∀ j, e' j = ∑ k : Fin m, B j k • u k := fun j ↦ hC (some (Sum.inr j))
    have hh_rep : h = ∑ k : Fin m, c k • u k := hC none
    filter_upwards [hψF_lp.coeFn_toLp, (hW.memLp_two_comp_linear e hφ).coeFn_toLp] with ω h₁ h₂
    have hF₀ : F₀ ω = Φ (X ω) := by rw [h₂, he₁ ω]
    rw [h₁, hF₀, isonormalTestDiv_eq_classicalSkorokhodDiv_comp' hu B c he'_rep hh_rep hη ω]
  rw [hl_pull, hr_pull]
  change (∫ ω, ((fun y ↦ ∑ k : Fin m, (deriv ψ (Φ y) * coordPartial k Φ y) * V k y) ∘ X) ω ∂P) =
    ∫ ω, ((fun y ↦ ψ (Φ y) * classicalSkorokhodDiv (fun z k ↦ V k z) y) ∘ X) ω ∂P
  rw [hlaw.integral_comp hg1_cont.aestronglyMeasurable,
    hlaw.integral_comp hg2_cont.aestronglyMeasurable, ← hlhs_m, ← hrhs_m]; exact hmal

/-- Coordinate-free **$C^1_b$ chain rule** on `𝔻^{1,2}(W, P)`: if
`HasWeakIsonormalDeriv W P F DF` and `ψ ∈ C¹(ℝ)` has uniformly bounded derivative
`│deriv ψ y│ ≤ B`, then `ψ ∘ F ∈ 𝔻^{1,2}(W, P)` with weak Malliavin derivative
`deriv ψ (F ω) • DF ω`. -/
theorem HasWeakIsonormalDeriv.comp_contDiff_bounded_deriv [CompleteSpace H] [IsFiniteMeasure P]
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (h : HasWeakIsonormalDeriv W P F DF) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    HasWeakIsonormalDeriv W P
      ((memLp_two_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F)).toLp (fun ω ↦ ψ (F ω)))
      ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp
        (fun ω ↦ deriv ψ (F ω) • DF ω)) := by
  obtain ⟨B₀, hB₀⟩ := hB
  let M : ℝ := max B₀ 0
  have hM_nn : 0 ≤ M := le_max_right B₀ 0
  have hM : ∀ y, |deriv ψ y| ≤ M := fun y ↦ (hB₀ y).trans (le_max_left B₀ 0)
  have hlip : LipschitzWith (Real.toNNReal M) (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn, Real.norm_eq_abs,
        deriv_sub_const]
      exact hM y
  have hψ_lip : ∀ x y : ℝ, |ψ x - ψ y| ≤ M * |x - y| := fun x y ↦ by
    have hd := hlip.dist_le_mul x y
    rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, Real.dist_eq] at hd
    simpa only [sub_sub_sub_cancel_right] using hd
  obtain ⟨d, e, φ, _, hφ, hF_tend, hF_ae, hDF_tend⟩ :=
    exists_cylindrical_approx_of_hasWeakIsonormalDeriv hW h
  let Fk : ℕ → Lp ℝ 2 P := fun k ↦ (hW.memLp_two_comp_linear (e k) (hφ k)).toLp _
  let DFk : ℕ → Lp H 2 P := fun k ↦ isonormalCylindricalDeriv hW (e k) (hφ k)
  let Ψk : ℕ → Lp ℝ 2 P := fun k ↦
    (memLp_two_comp_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩ (Lp.memLp (Fk k))).toLp
      (fun ω ↦ ψ (Fk k ω))
  let DΨk : ℕ → Lp H 2 P := fun k ↦
    (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
      (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k))).toLp
      (fun ω ↦ deriv ψ (Fk k ω) • DFk k ω)
  let Ψ : Lp ℝ 2 P :=
    (memLp_two_comp_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩ (Lp.memLp F)).toLp (fun ω ↦ ψ (F ω))
  let DΨ : Lp H 2 P :=
    (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
      (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp (fun ω ↦ deriv ψ (F ω) • DF ω)
  have hΨ_tend : Tendsto Ψk atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hF_tend).const_mul M)
    refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
    filter_upwards [Lp.coeFn_sub (Ψk k) Ψ, Lp.coeFn_sub (Fk k) F,
      (memLp_two_comp_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩ (Lp.memLp (Fk k))).coeFn_toLp,
      (memLp_two_comp_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩ (Lp.memLp F)).coeFn_toLp]
      with ω h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hψ_lip (Fk k ω) (F ω)
  have hFk_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Fk k ω) atTop (𝓝 (F ω)) := by
    have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, (Fk k : Ω → ℝ) ω = φ k (fun i ↦ W (e k i) ω) :=
      ae_all_iff.mpr fun k ↦ (hW.memLp_two_comp_linear (e k) (hφ k)).coeFn_toLp
    filter_upwards [hF_ae, hae] with ω hω heq; exact hω.congr fun k ↦ (heq k).symm
  let Bk : ℕ → Lp H 2 P := fun k ↦
    ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
      (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).toLp (fun ω ↦ deriv ψ (Fk k ω) • DF ω)) -
    ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
      (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp (fun ω ↦ deriv ψ (F ω) • DF ω))
  have hBk_sq_tend : Tendsto (fun k ↦ ‖Bk k‖ ^ 2) atTop (𝓝 0) := by
    have hsq_eq : ∀ k : ℕ, ‖Bk k‖ ^ 2 =
        ∫ ω, ‖deriv ψ (Fk k ω) - deriv ψ (F ω)‖ ^ 2 * ‖DF ω‖ ^ 2 ∂P := fun k ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
            (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).toLp _)
          ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
            (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp _),
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).coeFn_toLp,
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable F) (Lp.memLp DF)).coeFn_toLp] with ω hsub h1 h2
      rw [real_inner_self_eq_norm_sq, show (Bk k) ω =
        (deriv ψ (Fk k ω) - deriv ψ (F ω)) • DF ω by
          rw [hsub, Pi.sub_apply, h1, h2, sub_smul],
        norm_smul, mul_pow]
    simp_rw [hsq_eq]
    have hDF_sq_int : Integrable (fun ω ↦ ‖DF ω‖ ^ 2) P := by
      simpa [Real.rpow_two] using
        (Lp.memLp DF).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rw [← integral_zero (μ := P) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (F := fun k ω ↦ ‖deriv ψ (Fk k ω) - deriv ψ (F ω)‖ ^ 2 * ‖DF ω‖ ^ 2)
      (f := fun _ : Ω ↦ (0 : ℝ))
      (fun ω ↦ (2 * M) ^ 2 * ‖DF ω‖ ^ 2)
      (fun k ↦ ((((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (Fk k))).sub
        ((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F))).norm.pow 2).mul
        ((Lp.aestronglyMeasurable DF).norm.pow 2))
      (hDF_sq_int.const_mul _) (fun k ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.norm_eq_abs]
      have hdiff_le : |deriv ψ (Fk k ω) - deriv ψ (F ω)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hM (Fk k ω), hM (F ω)])
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2) (sq_nonneg _)
    · filter_upwards [hFk_ae] with ω hω
      have hd_lim : Tendsto (fun k ↦ deriv ψ (Fk k ω)) atTop (𝓝 (deriv ψ (F ω))) :=
        ((hψ.continuous_deriv le_rfl).continuousAt.tendsto).comp hω
      have h0 : Tendsto (fun k ↦ ‖deriv ψ (Fk k ω) - deriv ψ (F ω)‖ ^ 2 * ‖DF ω‖ ^ 2) atTop
          (𝓝 (‖deriv ψ (F ω) - deriv ψ (F ω)‖ ^ 2 * ‖DF ω‖ ^ 2)) :=
        (((hd_lim.sub_const _).norm).pow 2).mul_const _
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] using h0
  have hBk_tend : Tendsto (fun k ↦ ‖Bk k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hBk_sq_tend
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hDΨ_tend : Tendsto DΨk atTop (𝓝 DΨ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmaj : Tendsto (fun k ↦ M * ‖DFk k - DF‖ + ‖Bk k‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hDF_tend).const_mul M).add hBk_tend
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
    let Ak : Lp H 2 P :=
      (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
        (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k - DF))).toLp
        (fun ω ↦ deriv ψ (Fk k ω) • (DFk k - DF) ω)
    have hsplit : DΨk k - DΨ = Ak + Bk k := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (DΨk k) DΨ, Lp.coeFn_add Ak (Bk k),
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k))).coeFn_toLp,
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable F) (Lp.memLp DF)).coeFn_toLp,
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k - DF))).coeFn_toLp,
        Lp.coeFn_sub
          ((memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
            (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).toLp _)
          DΨ,
        (memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
          (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).coeFn_toLp,
        Lp.coeFn_sub (DFk k) DF] with ω hs ha h1 h2 h3 h4 h5 h6
      rw [hs, Pi.sub_apply, h1, h2, ha, Pi.add_apply, h3, h6, Pi.sub_apply]
      have hbk : (Bk k) ω = deriv ψ (Fk k ω) • DF ω - deriv ψ (F ω) • DF ω := by
        rw [h4, Pi.sub_apply, h5, h2]
      rw [hbk, smul_sub]; abel
    have hAk_bd : ‖Ak‖ ≤ M * ‖DFk k - DF‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
      filter_upwards [(memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ ⟨B₀, hB₀⟩
        (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k - DF))).coeFn_toLp] with ω hω
      rw [hω, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM (Fk k ω)) (norm_nonneg _)
    rw [hsplit]; exact (norm_add_le Ak (Bk k)).trans (add_le_add hAk_bd le_rfl)
  exact HasWeakIsonormalDeriv.tendsto hW hΨ_tend hDΨ_tend fun k ↦
    hasWeakIsonormalDeriv_comp_cylindrical hW (e k) (hφ k) hψ ⟨B₀, hB₀⟩

/-- Weak $C^1_b$ Malliavin–Skorokhod chain rule in integral form: if
`HasWeakIsonormalDeriv W P F DF` and `HasIsonormalDiv W P u K`, and `ψ ∈ C¹(ℝ)` has
uniformly bounded derivative, then
`∫ ω, ψ (F ω) * K ω ∂P = ∫ ω, deriv ψ (F ω) * inner ℝ (DF ω) (u ω) ∂P`. -/
theorem integral_comp_mul_div_eq_integral_deriv_comp_mul_of_hasWeakIsonormalDeriv
    [CompleteSpace H] (hW : IsIsonormalProcess W P) {F K : Lp ℝ 2 P} {DF u : Lp H 2 P}
    (hF : HasWeakIsonormalDeriv W P F DF) (hu : HasIsonormalDiv W P u K)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    ∫ ω, ψ (F ω) * K ω ∂P = ∫ ω, deriv ψ (F ω) * inner ℝ (DF ω) (u ω) ∂P := by
  have := hW.isProbabilityMeasure
  have hid := (hF.comp_contDiff_bounded_deriv hW hψ hB).inner_eq_inner_of_hasIsonormalDiv hW hu
  have hψF := memLp_two_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F)
  have hdψDF := memLp_two_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable F) (Lp.memLp DF)
  have hl : inner ℝ (hdψDF.toLp (fun ω ↦ deriv ψ (F ω) • DF ω)) u =
      ∫ ω, deriv ψ (F ω) * inner ℝ (DF ω) (u ω) ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hdψDF.coeFn_toLp] with ω hω; rw [hω, real_inner_smul_left]
  have hr : inner ℝ (hψF.toLp (fun ω ↦ ψ (F ω))) K = ∫ ω, ψ (F ω) * K ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hψF.coeFn_toLp] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω, mul_comm]
  rw [hl, hr] at hid; exact hid.symm

end ChainRule

/-! ### 3. Pseudo-Inverse Ornstein–Uhlenbeck Operator and Malliavin–Stein Identity -/

section PseudoInvOUAndStein

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma isonormalChaosProj_of_mem_ne (hW : IsIsonormalProcess W P) {m n : ℕ}
    (hmn : m ≠ n) {y : Lp ℝ 2 P} (hy : y ∈ isonormalChaosSubmodule hW m) :
    isonormalChaosProj hW n y = 0 := by
  have hnorm : ‖isonormalChaosProj hW n y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hperp := inner_sub_isonormalChaosProj_eq_zero hW n y
      (isonormalChaosProj hW n y) (isonormalChaosProj_mem hW n y)
    have horth : inner ℝ y (isonormalChaosProj hW n y) = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmn))
        y hy (isonormalChaosProj hW n y) (isonormalChaosProj_mem hW n y)
    rw [inner_sub_left, horth, zero_sub, neg_eq_zero] at hperp; exact hperp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private lemma isonormalChaosProj_eq_self_of_mem (hW : IsIsonormalProcess W P) {q : ℕ}
    {y : Lp ℝ 2 P} (hy : y ∈ isonormalChaosSubmodule hW q) :
    isonormalChaosProj hW q y = y := by
  have hnorm : ‖y - isonormalChaosProj hW q y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right,
      inner_sub_isonormalChaosProj_eq_zero hW q y y hy,
      inner_sub_isonormalChaosProj_eq_zero hW q y (isonormalChaosProj hW q y)
        (isonormalChaosProj_mem hW q y),
      sub_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm

private lemma isonormalChaosSubmodule_zero_eq_const (hW : IsIsonormalProcess W P)
    [IsFiniteMeasure P] :
    ∀ y ∈ isonormalChaosSubmodule hW 0, ∃ c : ℝ, y = Lp.const 2 P c := by
  intro y hy
  obtain ⟨f, rfl⟩ := (mem_isonormalChaosSubmodule_iff (hW := hW)).mp hy
  let L₁ : SymHilbertTensorPow H 0 →L[ℝ] Lp ℝ 2 P := isonormalMultipleIntegral hW 0
  let L₂ : SymHilbertTensorPow H 0 →L[ℝ] Lp ℝ 2 P :=
    ((innerSL ℝ).flip (symTensorDiag 0 (0 : H))).smulRight (Lp.const 2 P (1 : ℝ))
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag) ?_
    rintro _ ⟨h, rfl⟩
    change isonormalMultipleIntegral hW 0 (symTensorDiag 0 h) =
      inner ℝ (symTensorDiag 0 h) (symTensorDiag 0 (0 : H)) • Lp.const 2 P (1 : ℝ)
    rw [isonormalMultipleIntegral_zero_symTensorDiag, inner_symTensorDiag, pow_zero, one_smul]
  refine ⟨inner ℝ f (symTensorDiag 0 (0 : H)), ?_⟩
  have hfl := DFunLike.congr_fun hL f
  change isonormalMultipleIntegral hW 0 f =
    inner ℝ f (symTensorDiag 0 (0 : H)) • Lp.const 2 P (1 : ℝ) at hfl
  rw [hfl]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (inner ℝ f (symTensorDiag 0 (0 : H))) (Lp.const 2 P (1 : ℝ)),
    Lp.coeFn_const 2 P (1 : ℝ),
    Lp.coeFn_const 2 P (inner ℝ f (symTensorDiag 0 (0 : H)))] with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one, h3, Function.const_apply]

/-- The zeroth Wiener chaos projection maps every `F ∈ L²(P)` to the constant observable
`Lp.const 2 P (∫ ω, F ω ∂P)`. -/
theorem isonormalChaosProj_zero_apply (hW : IsIsonormalProcess W P) [IsFiniteMeasure P]
    (F : Lp ℝ 2 P) :
    isonormalChaosProj hW 0 F = Lp.const 2 P (∫ ω, F ω ∂P) := by
  have := hW.isProbabilityMeasure
  obtain ⟨c, hc⟩ := isonormalChaosSubmodule_zero_eq_const hW _ (isonormalChaosProj_mem hW 0 F)
  have h1_mem : Lp.const 2 P (1 : ℝ) ∈ isonormalChaosSubmodule hW 0 := by
    rw [← isonormalMultipleIntegral_zero_symTensorDiag hW (0 : H)]
    exact (mem_isonormalChaosSubmodule_iff (hW := hW)).mpr ⟨symTensorDiag 0 0, rfl⟩
  have hperp := inner_sub_isonormalChaosProj_eq_zero hW 0 F (Lp.const 2 P (1 : ℝ)) h1_mem
  rw [hc, inner_sub_left, sub_eq_zero] at hperp
  have hl : inner ℝ F (Lp.const 2 P (1 : ℝ)) = ∫ ω, F ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω, Function.const_apply, one_mul]
  have hr : inner ℝ (Lp.const 2 P c) (Lp.const 2 P (1 : ℝ)) = c := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ inner ℝ ((Lp.const 2 P c) ω) ((Lp.const 2 P (1 : ℝ)) ω)) =ᵐ[P]
        fun _ ↦ c := by
      filter_upwards [Lp.coeFn_const 2 P c, Lp.coeFn_const 2 P (1 : ℝ)] with ω h₁ h₂
      rw [h₁, h₂, Function.const_apply, Function.const_apply, RCLike.inner_apply, conj_trivial,
        one_mul]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hl, hr] at hperp; rw [hc, hperp]

/-- Every observable in a nonzero Wiener chaos subspace `isonormalChaosSubmodule hW q`
(`q ≠ 0`) is centered: `∫ ω, F ω ∂P = 0`. -/
theorem integral_eq_zero_of_mem_isonormalChaosSubmodule (hW : IsIsonormalProcess W P)
    {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P} (hF : F ∈ isonormalChaosSubmodule hW q) :
    ∫ ω, F ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have h1_mem : Lp.const 2 P (1 : ℝ) ∈ isonormalChaosSubmodule hW 0 := by
    rw [← isonormalMultipleIntegral_zero_symTensorDiag hW (0 : H)]
    exact (mem_isonormalChaosSubmodule_iff (hW := hW)).mpr ⟨symTensorDiag 0 0, rfl⟩
  have horth : inner ℝ (Lp.const 2 P (1 : ℝ)) F = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW (Ne.symm hq)))
      _ h1_mem _ hF
  have hin : inner ℝ (Lp.const 2 P (1 : ℝ)) F = ∫ ω, F ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω, Function.const_apply, mul_one]
  exact hin.symm.trans horth

private lemma norm_finsetSum_sq_of_ortho' {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (K : Finset ι)
    (hortho : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ‖∑ i ∈ K, v i‖ ^ 2 = ∑ i ∈ K, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [inner_sum, Finset.sum_eq_single q (fun m hm hmq ↦ hortho q hq m hm hmq.symm)
    fun hqn ↦ False.elim (hqn hq), real_inner_self_eq_norm_sq]

private lemma hasSum_of_ortho_summable_norm_sq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℕ → E}
    (hortho : ∀ m n, m ≠ n → inner ℝ (v m) (v n) = 0)
    (hs : Summable (fun q : ℕ ↦ ‖v q‖ ^ 2)) :
    ∃ G : E, HasSum v G ∧ HasSum (fun q : ℕ ↦ ‖v q‖ ^ 2) (‖G‖ ^ 2) := by
  let s : ℕ → E := fun N ↦ ∑ q ∈ Finset.range N, v q
  have hsum_F : ∀ K : Finset ℕ, ‖∑ q ∈ K, v q‖ ^ 2 = ∑ q ∈ K, ‖v q‖ ^ 2 := fun K ↦
    norm_finsetSum_sq_of_ortho' K fun m _ n _ hmn ↦ hortho m n hmn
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
    have hKN : K ⊆ Finset.range N :=
      fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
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

private lemma bessel_isonormalChaosProj_sq (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P)
    (N : ℕ) :
    ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  let s : Lp ℝ 2 P := ∑ q ∈ Finset.range N, isonormalChaosProj hW q F
  have hperp : inner ℝ (F - s) s = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single q]
    · have h0 := inner_sub_isonormalChaosProj_eq_zero hW q F
        (isonormalChaosProj hW q F) (isonormalChaosProj_mem hW q F)
      rwa [inner_sub_left] at h0
    · intro m _ hmq
      exact (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmq))
        _ (isonormalChaosProj_mem hW m F) _ (isonormalChaosProj_mem hW q F)
    · intro hqn; exact False.elim (hqn hq)
  have hsum_sq : ‖s‖ ^ 2 = ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 :=
    norm_finsetSum_sq_of_ortho' (Finset.range N) fun m _ n _ hmn ↦
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmn))
        _ (isonormalChaosProj_mem hW m F) _ (isonormalChaosProj_mem hW n F)
  have hpyth : ‖F‖ ^ 2 = ‖F - s‖ ^ 2 + ‖s‖ ^ 2 := by
    conv_lhs => rw [show F = (F - s) + s from (sub_add_cancel F s).symm]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero]
  linarith [sq_nonneg ‖F - s‖]

private lemma summable_norm_isonormalChaosProj_sq (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    Summable (fun q : ℕ ↦ ‖isonormalChaosProj hW q F‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (bessel_isonormalChaosProj_sq hW F)

private lemma pseudoInvOU_hasSum (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    ∃ G : Lp ℝ 2 P,
      HasSum (fun q : ℕ ↦ (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F) G ∧
      ‖G‖ ≤ ‖F‖ := by
  let v : ℕ → Lp ℝ 2 P :=
    fun q ↦ (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F
  have hortho : ∀ m n, m ≠ n → inner ℝ (v m) (v n) = 0 := fun m n hmn ↦ by
    dsimp only [v]; rw [real_inner_smul_left, real_inner_smul_right,
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmn))
        _ (isonormalChaosProj_mem hW m F) _ (isonormalChaosProj_mem hW n F), mul_zero, mul_zero]
  have hs_le : ∀ q : ℕ, ‖v q‖ ^ 2 ≤ ‖isonormalChaosProj hW q F‖ ^ 2 := fun q ↦ by
    dsimp only [v]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right hq, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      have hinv : ((q : ℝ)⁻¹) ^ 2 ≤ 1 := by
        rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
      exact (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)).trans_eq (one_mul _)
  have hs : Summable (fun q : ℕ ↦ ‖v q‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hs_le
      (summable_norm_isonormalChaosProj_sq hW F)
  obtain ⟨G, hG_has, hG_norm⟩ := hasSum_of_ortho_summable_norm_sq' hortho hs
  refine ⟨G, hG_has, ?_⟩
  have hnorm_sq_le : ‖G‖ ^ 2 ≤ ‖F‖ ^ 2 :=
    le_of_tendsto hG_norm.tendsto_sum_nat (Eventually.of_forall fun N ↦
      (Finset.sum_le_sum fun q _ ↦ hs_le q).trans (bessel_isonormalChaosProj_sq hW F N))
  nlinarith [norm_nonneg G, norm_nonneg F]

/-- Spectral **pseudo-inverse Ornstein–Uhlenbeck operator** `K_OU = (-L)⁻¹` on `L²(P)`
for an arbitrary isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)`, annihilating the zeroth
Wiener chaos projection `J_0` and acting as `q⁻¹ • J_q` on each higher chaos `q ≥ 1`. -/
def isonormalPseudoInvOU (hW : IsIsonormalProcess W P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ∑' q : ℕ,
        (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F
      map_add' := fun F G ↦ by
        obtain ⟨L₁, hL₁, _⟩ := pseudoInvOU_hasSum hW F
        obtain ⟨L₂, hL₂, _⟩ := pseudoInvOU_hasSum hW G
        have hsum : HasSum (fun q : ℕ ↦ (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) •
            isonormalChaosProj hW q (F + G)) (L₁ + L₂) :=
          (hL₁.add hL₂).congr_fun fun q ↦ by rw [map_add, smul_add]
        rw [hsum.tsum_eq, hL₁.tsum_eq, hL₂.tsum_eq]
      map_smul' := fun c F ↦ by
        obtain ⟨L₁, hL₁, _⟩ := pseudoInvOU_hasSum hW F
        have hsum : HasSum (fun q : ℕ ↦ (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) •
            isonormalChaosProj hW q (c • F)) (c • L₁) :=
          (hL₁.const_smul c).congr_fun fun q ↦ by rw [map_smul, smul_comm]
        rw [hsum.tsum_eq, hL₁.tsum_eq, RingHom.id_apply] }
    1 fun F ↦ by
      obtain ⟨L₁, hL₁, hnorm⟩ := pseudoInvOU_hasSum hW F
      change ‖∑' q : ℕ, (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F‖ ≤
        1 * ‖F‖
      rw [one_mul, hL₁.tsum_eq]; exact hnorm

/-- Definitional spectral expansion of `isonormalPseudoInvOU hW F`. -/
lemma isonormalPseudoInvOU_def (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    isonormalPseudoInvOU hW F =
      ∑' q : ℕ, (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F := by
  rw [isonormalPseudoInvOU]
  exact LinearMap.mkContinuous_apply _ _ _ F

private lemma hasSum_isonormalPseudoInvOU (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    HasSum (fun q : ℕ ↦ (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F)
      (isonormalPseudoInvOU hW F) := by
  obtain ⟨G, hG, _⟩ := pseudoInvOU_hasSum hW F
  rw [isonormalPseudoInvOU_def, hG.tsum_eq]
  exact hG

/-- Contraction bound: `‖isonormalPseudoInvOU hW‖ ≤ 1`. -/
theorem norm_isonormalPseudoInvOU_le_one (hW : IsIsonormalProcess W P) :
    ‖isonormalPseudoInvOU hW‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Symmetric inner-product pairing for `isonormalPseudoInvOU hW` on `L²(P)`. -/
theorem inner_isonormalPseudoInvOU_left (hW : IsIsonormalProcess W P) (F G : Lp ℝ 2 P) :
    inner ℝ (isonormalPseudoInvOU hW F) G = inner ℝ F (isonormalPseudoInvOU hW G) := by
  have h1 : HasSum (fun q : ℕ ↦
      inner ℝ ((if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F) G)
      (inner ℝ (isonormalPseudoInvOU hW F) G) :=
    (hasSum_isonormalPseudoInvOU hW F).map
      ((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip G) ((innerSL ℝ).flip G).continuous
  have h2 : HasSum (fun q : ℕ ↦
      inner ℝ F ((if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q G))
      (inner ℝ F (isonormalPseudoInvOU hW G)) :=
    (hasSum_isonormalPseudoInvOU hW G).map
      ((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ) F) ((innerSL ℝ) F).continuous
  refine h1.unique (h2.congr_fun fun q ↦ ?_)
  rw [real_inner_smul_left, real_inner_smul_right]
  have h₁ := inner_sub_isonormalChaosProj_eq_zero hW q G (isonormalChaosProj hW q F)
    (isonormalChaosProj_mem hW q F)
  have h₂ := inner_sub_isonormalChaosProj_eq_zero hW q F (isonormalChaosProj hW q G)
    (isonormalChaosProj_mem hW q G)
  rw [inner_sub_left, sub_eq_zero] at h₁ h₂
  have h₁' : inner ℝ (isonormalChaosProj hW q F) G =
      inner ℝ (isonormalChaosProj hW q F) (isonormalChaosProj hW q G) := by
    rw [real_inner_comm, h₁, real_inner_comm]
  rw [h₁', h₂]

/-- `isonormalPseudoInvOU hW` is self-adjoint on `L²(P)`. -/
theorem isSelfAdjoint_isonormalPseudoInvOU (hW : IsIsonormalProcess W P) :
    IsSelfAdjoint (isonormalPseudoInvOU hW) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (inner_isonormalPseudoInvOU_left hW)

/-- Commutation of `isonormalChaosProj hW n` with `isonormalPseudoInvOU hW`:
`J_n (K_OU F) = if n = 0 then 0 else n⁻¹ • J_n F`. -/
theorem isonormalChaosProj_isonormalPseudoInvOU (hW : IsIsonormalProcess W P) (n : ℕ)
    (F : Lp ℝ 2 P) :
    isonormalChaosProj hW n (isonormalPseudoInvOU hW F) =
      if n = 0 then 0 else (n : ℝ)⁻¹ • isonormalChaosProj hW n F := by
  have hsum := (hasSum_isonormalPseudoInvOU hW F).map (isonormalChaosProj hW n)
    (isonormalChaosProj hW n).continuous
  have hsum' : HasSum
      (fun q ↦ if q = n then (if n = 0 then 0 else (n : ℝ)⁻¹ • isonormalChaosProj hW n F) else 0)
      (isonormalChaosProj hW n (isonormalPseudoInvOU hW F)) := by
    refine hsum.congr_fun fun q ↦ ?_
    dsimp only [Function.comp_def]
    by_cases hqn : q = n
    · subst hqn
      conv_lhs => rw [ite_eq_left rfl]
      rw [map_smul, isonormalChaosProj_eq_self_of_mem hW (isonormalChaosProj_mem hW q F)]
      split_ifs <;> simp
    · conv_lhs => rw [ite_eq_right hqn]
      rw [map_smul, isonormalChaosProj_of_mem_ne hW hqn (isonormalChaosProj_mem hW q F), smul_zero]
  exact ((hasSum_ite_eq n _).unique hsum').symm

/-- Eigenvalue action of `isonormalPseudoInvOU hW` on `isonormalChaosProj hW n F`. -/
theorem isonormalPseudoInvOU_isonormalChaosProj (hW : IsIsonormalProcess W P) (n : ℕ)
    (F : Lp ℝ 2 P) :
    isonormalPseudoInvOU hW (isonormalChaosProj hW n F) =
      if n = 0 then 0 else (n : ℝ)⁻¹ • isonormalChaosProj hW n F := by
  have hsum := hasSum_isonormalPseudoInvOU hW (isonormalChaosProj hW n F)
  have hsum' : HasSum
      (fun q ↦ if q = n then (if n = 0 then 0 else (n : ℝ)⁻¹ • isonormalChaosProj hW n F) else 0)
      (isonormalPseudoInvOU hW (isonormalChaosProj hW n F)) := by
    refine hsum.congr_fun fun q ↦ ?_
    by_cases hqn : q = n
    · subst hqn
      conv_lhs => rw [ite_eq_left rfl]
      rw [isonormalChaosProj_eq_self_of_mem hW (isonormalChaosProj_mem hW q F)]
      split_ifs <;> simp
    · conv_lhs => rw [ite_eq_right hqn]
      rw [isonormalChaosProj_of_mem_ne hW (Ne.symm hqn) (isonormalChaosProj_mem hW n F), smul_zero]
  exact ((hasSum_ite_eq n _).unique hsum').symm

/-- `isonormalPseudoInvOU hW` annihilates the zeroth Wiener chaos projection. -/
@[simp]
theorem isonormalPseudoInvOU_zero_chaos (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    isonormalPseudoInvOU hW (isonormalChaosProj hW 0 F) = 0 := by
  rw [isonormalPseudoInvOU_isonormalChaosProj, ite_eq_left rfl]

/-- `isonormalPseudoInvOU hW` annihilates constant observables in `L²(P)`. -/
@[simp]
theorem isonormalPseudoInvOU_const (hW : IsIsonormalProcess W P) [IsFiniteMeasure P] (c : ℝ) :
    isonormalPseudoInvOU hW (Lp.const 2 P c) = 0 := by
  have := hW.isProbabilityMeasure
  have hc_mem : Lp.const 2 P c ∈ isonormalChaosSubmodule hW 0 := by
    have heq : Lp.const 2 P c = c • isonormalMultipleIntegral hW 0 (symTensorDiag 0 0) := by
      rw [isonormalMultipleIntegral_zero_symTensorDiag]
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 P c, Lp.coeFn_smul c (Lp.const 2 P (1 : ℝ)),
        Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [heq]
    exact Submodule.smul_mem _ c
      ((mem_isonormalChaosSubmodule_iff (hW := hW)).mpr ⟨symTensorDiag 0 0, rfl⟩)
  rw [← isonormalChaosProj_eq_self_of_mem hW hc_mem, isonormalPseudoInvOU_zero_chaos]

/-- Every element in the range of `isonormalPseudoInvOU hW` is centered under `P`. -/
@[simp]
theorem integral_isonormalPseudoInvOU_eq_zero (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    ∫ ω, isonormalPseudoInvOU hW F ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have h1_mem : Lp.const 2 P (1 : ℝ) ∈ isonormalChaosSubmodule hW 0 := by
    rw [← isonormalMultipleIntegral_zero_symTensorDiag hW (0 : H)]
    exact (mem_isonormalChaosSubmodule_iff (hW := hW)).mpr ⟨symTensorDiag 0 0, rfl⟩
  have hperp := inner_sub_isonormalChaosProj_eq_zero hW 0 (isonormalPseudoInvOU hW F)
    (Lp.const 2 P (1 : ℝ)) h1_mem
  rw [isonormalChaosProj_isonormalPseudoInvOU, ite_eq_left rfl, sub_zero] at hperp
  have hin : inner ℝ (isonormalPseudoInvOU hW F) (Lp.const 2 P (1 : ℝ)) =
      ∫ ω, isonormalPseudoInvOU hW F ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω, Function.const_apply, one_mul]
  exact hin.symm.trans hperp

/-- On any nonzero Wiener chaos `isonormalChaosSubmodule hW q` (`q ≠ 0`),
`isonormalPseudoInvOU hW` acts as scalar multiplication by `q⁻¹`. -/
theorem isonormalPseudoInvOU_eq_inv_smul_of_mem_isonormalChaosSubmodule
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalChaosSubmodule hW q) :
    isonormalPseudoInvOU hW F = (q : ℝ)⁻¹ • F := by
  rw [← isonormalChaosProj_eq_self_of_mem hW hF, isonormalPseudoInvOU_isonormalChaosProj,
    ite_eq_right hq]

/-- Coordinate-free **Malliavin–Stein weight** `⟨D_{W,P} F, D_{W,P} K_OU F⟩_H` on `Ω`. -/
@[expose]
def weakIsonormalSteinWeight (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) (ω : Ω) : ℝ :=
  inner ℝ (weakIsonormalDeriv W P F ω) (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) ω)

/-- Function-level definitional equation for `weakIsonormalSteinWeight`. -/
lemma weakIsonormalSteinWeight_def (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    weakIsonormalSteinWeight hW F = fun ω ↦
      inner ℝ (weakIsonormalDeriv W P F ω)
        (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) ω) := rfl

/-- Pointwise evaluation of `weakIsonormalSteinWeight`. -/
@[simp]
lemma weakIsonormalSteinWeight_apply (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) (ω : Ω) :
    weakIsonormalSteinWeight hW F ω =
      inner ℝ (weakIsonormalDeriv W P F ω)
        (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) ω) := rfl

/-- For every `F ∈ L²(P)`, `weakIsonormalSteinWeight hW F` is `P`-integrable. -/
theorem integrable_weakIsonormalSteinWeight (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    Integrable (weakIsonormalSteinWeight hW F) P := by
  have hint_norm : Integrable
      (fun ω ↦
        ‖weakIsonormalDeriv W P F ω‖ * ‖weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) ω‖)
      P :=
    (Lp.memLp (weakIsonormalDeriv W P F)).norm.integrable_mul
      (Lp.memLp (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F))).norm
  refine hint_norm.mono'
    ((Lp.aestronglyMeasurable (weakIsonormalDeriv W P F)).inner
      (Lp.aestronglyMeasurable (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F))))
    (ae_of_all _ fun ω ↦ ?_)
  rw [weakIsonormalSteinWeight_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

section CompleteHilbertStein

variable [CompleteSpace H]

/-- `isonormalPseudoInvOU hW` maps every `F ∈ L²(P)` into `𝔻^{1,2}(W, P)`. -/
theorem inWeakIsonormalSobolev_isonormalPseudoInvOU (hW : IsIsonormalProcess W P)
    (F : Lp ℝ 2 P) :
    InWeakIsonormalSobolev W P (isonormalPseudoInvOU hW F) := by
  have := hW.isProbabilityMeasure
  rw [inWeakIsonormalSobolev_iff_summable hW]
  refine ⟨?_, ?_⟩
  · have hsum := hasSum_isonormalPseudoInvOU hW F
    have hmem : ∀ N : ℕ, AEStronglyMeasurable[isonormalSigma W]
        ((∑ q ∈ Finset.range N,
          (if q = 0 then (0 : ℝ) else (q : ℝ)⁻¹) • isonormalChaosProj hW q F : Lp ℝ 2 P) :
          Ω → ℝ) P := by
      intro N
      induction N with
      | zero =>
        simpa using stronglyMeasurable_zero.aestronglyMeasurable.congr
          (Lp.coeFn_zero ℝ 2 P).symm
      | succ n ihn =>
        rw [Finset.sum_range_succ]
        have hn := (inWeakIsonormalSobolev_of_mem_isonormalChaosSubmodule hW
          (isonormalChaosProj_mem hW n F)).hasWeakIsonormalDeriv.1
        have hsm := (hn.const_smul (if n = 0 then (0 : ℝ) else (n : ℝ)⁻¹)).congr
          (Lp.coeFn_smul _ _).symm
        exact (ihn.add hsm).congr (Lp.coeFn_add _ _).symm
    exact (isClosed_aestronglyMeasurable (isonormalSigma_le hW)).mem_of_tendsto
      hsum.tendsto_sum_nat (Eventually.of_forall hmem)
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
      (summable_norm_isonormalChaosProj_sq hW F)
    rw [isonormalChaosProj_isonormalPseudoInvOU]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right hq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        ← mul_assoc]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hmul : (q : ℝ) * ((q : ℝ) ^ 2)⁻¹ = (q : ℝ)⁻¹ := by field_simp
      rw [hmul]
      exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hq1) (sq_nonneg _)).trans_eq
        (one_mul _)

/-- Variance gradient bound for `isonormalPseudoInvOU hW F`:
`‖weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)‖ ^ 2 ≤ Var[F; P]`. -/
theorem norm_weakIsonormalDeriv_isonormalPseudoInvOU_sq_le_variance
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    ‖weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)‖ ^ 2 ≤ Var[F; P] := by
  have := hW.isProbabilityMeasure
  have hvar_eq : Var[F; P] = ‖F - isonormalChaosProj hW 0 F‖ ^ 2 := by
    rw [variance_eq_integral (Lp.aestronglyMeasurable F).aemeasurable,
      ← Lp.integral_norm_sq_eq_norm_sq, isonormalChaosProj_zero_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F (Lp.const 2 P (∫ ω, F ω ∂P)),
      Lp.coeFn_const 2 P (∫ ω, F ω ∂P)] with ω hsub hc
    rw [hsub, Pi.sub_apply, hc, Function.const_apply, Real.norm_eq_abs, sq_abs]
  have hhas := hasSum_degree_mul_norm_isonormalChaosProj_sq hW
    (inWeakIsonormalSobolev_isonormalPseudoInvOU hW F).hasWeakIsonormalDeriv
  rw [hvar_eq]
  have hterm : ∀ q : ℕ,
      (q : ℝ) * ‖isonormalChaosProj hW q (isonormalPseudoInvOU hW F)‖ ^ 2 ≤
        ‖isonormalChaosProj hW q (F - isonormalChaosProj hW 0 F)‖ ^ 2 := fun q ↦ by
    rw [isonormalChaosProj_isonormalPseudoInvOU]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right hq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        ← mul_assoc]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hmul : (q : ℝ) * ((q : ℝ) ^ 2)⁻¹ = (q : ℝ)⁻¹ := by field_simp
      rw [hmul, map_sub, isonormalChaosProj_of_mem_ne hW (Ne.symm hq)
        (isonormalChaosProj_mem hW 0 F), sub_zero]
      exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hq1) (sq_nonneg _)).trans_eq
        (one_mul _)
  refine le_of_tendsto hhas.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  calc ∑ q ∈ Finset.range N, (q : ℝ) * ‖isonormalChaosProj hW q (isonormalPseudoInvOU hW F)‖ ^ 2
      ≤ ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q (F - isonormalChaosProj hW 0 F)‖ ^ 2 :=
        Finset.sum_le_sum fun q _ ↦ hterm q
    _ ≤ ‖F - isonormalChaosProj hW 0 F‖ ^ 2 :=
        bessel_isonormalChaosProj_sq hW (F - isonormalChaosProj hW 0 F) N

/-- **Inverse-OU Dirichlet duality**: for any centered `F ∈ L²(P)` (`∫ ω, F ω ∂P = 0`) and
any `(G, DG)` with `HasWeakIsonormalDeriv W P G DG`,
`inner ℝ DG (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) = inner ℝ G F`. -/
theorem inner_weakIsonormalDeriv_isonormalPseudoInvOU (hW : IsIsonormalProcess W P)
    {F G : Lp ℝ 2 P} {DG : Lp H 2 P}
    (hmean : ∫ ω, F ω ∂P = 0) (hG : HasWeakIsonormalDeriv W P G DG) :
    inner ℝ DG (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) = inner ℝ G F := by
  have := hW.isProbabilityMeasure
  have htsum := inner_weakIsonormalDeriv_eq_tsum hW hG
    (inWeakIsonormalSobolev_isonormalPseudoInvOU hW F).hasWeakIsonormalDeriv
  have hsumG : HasSum (fun q : ℕ ↦ inner ℝ (isonormalChaosProj hW q G) F) (inner ℝ G F) :=
    (hasSum_isonormalChaosProj hW G hG.1).map
      ((innerSL ℝ : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P →L[ℝ] ℝ).flip F) ((innerSL ℝ).flip F).continuous
  rw [htsum]
  refine (hsumG.congr_fun fun q ↦ ?_).tsum_eq
  rw [isonormalChaosProj_isonormalPseudoInvOU]
  by_cases hq : q = 0
  · subst hq
    have hJ0 : isonormalChaosProj hW 0 F = 0 := by
      rw [isonormalChaosProj_zero_apply, hmean]
      exact Lp.ext (by
        filter_upwards [Lp.coeFn_const 2 P (0 : ℝ), Lp.coeFn_zero ℝ 2 P] with ω h1 h2
        rw [h1, h2]; rfl)
    have hperp0 := inner_sub_isonormalChaosProj_eq_zero hW 0 F
      (isonormalChaosProj hW 0 G) (isonormalChaosProj_mem hW 0 G)
    rw [inner_sub_left, sub_eq_zero, hJ0, inner_zero_left] at hperp0
    rw [Nat.cast_zero, zero_mul, real_inner_comm, hperp0]
  · rw [ite_eq_right hq, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq), one_mul]
    have hperp := inner_sub_isonormalChaosProj_eq_zero hW q F
      (isonormalChaosProj hW q G) (isonormalChaosProj_mem hW q G)
    rw [inner_sub_left, sub_eq_zero] at hperp
    calc inner ℝ (isonormalChaosProj hW q G) (isonormalChaosProj hW q F)
        = inner ℝ (isonormalChaosProj hW q F) (isonormalChaosProj hW q G) := by
          rw [real_inner_comm]
      _ = inner ℝ F (isonormalChaosProj hW q G) := hperp.symm
      _ = inner ℝ (isonormalChaosProj hW q G) F := by rw [real_inner_comm]

/-- **Skorokhod representation of centered `σ(W)`-measurable observables**: if `F ∈ L²(P)`
is `σ(W)`-measurable modulo null sets and centered (`∫ ω, F ω ∂P = 0`), then `F` is the
weak Skorokhod divergence of `weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)`:
`δ(D K_OU F) = F`. -/
theorem hasIsonormalDiv_weakIsonormalDeriv_isonormalPseudoInvOU (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF_meas : AEStronglyMeasurable[isonormalSigma W] (F : Ω → ℝ) P)
    (hmean : ∫ ω, F ω ∂P = 0) :
    HasIsonormalDiv W P (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) F := by
  refine ⟨(inWeakIsonormalSobolev_isonormalPseudoInvOU hW F).hasWeakIsonormalDeriv.2.1, hF_meas,
    fun d e _ ψ hψ ↦ ?_⟩
  have hdual := inner_weakIsonormalDeriv_isonormalPseudoInvOU hW hmean
    (hasWeakIsonormalDeriv_cylindrical hW e hψ)
  change inner ℝ (isonormalCylindricalDeriv hW e hψ)
      (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) =
    inner ℝ ((hW.memLp_two_comp_linear e hψ).toLp _) F at hdual
  have hl : inner ℝ (isonormalCylindricalDeriv hW e hψ)
        (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) =
      ∫ ω, ∑ i : Fin d, coordPartial i ψ (fun j ↦ W (e j) ω) *
        inner ℝ ((weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) ω) (e i) ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_isonormalCylindricalDeriv hW e hψ] with ω hω
    rw [hω, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm]
  have hr : inner ℝ ((hW.memLp_two_comp_linear e hψ).toLp _) F =
      ∫ ω, ψ (fun j ↦ W (e j) ω) * F ω ∂P := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hW.memLp_two_comp_linear e hψ).coeFn_toLp] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω, mul_comm]
  rw [hl, hr] at hdual; exact hdual

/-- On `isonormalChaosSubmodule hW q` (`q ≠ 0`),
`weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) = q⁻¹ • weakIsonormalDeriv W P F`. -/
theorem weakIsonormalDeriv_isonormalPseudoInvOU_of_mem_isonormalChaosSubmodule
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalChaosSubmodule hW q) :
    weakIsonormalDeriv W P (isonormalPseudoInvOU hW F) =
      (q : ℝ)⁻¹ • weakIsonormalDeriv W P F := by
  have hmal :
      HasWeakIsonormalDeriv W P ((q : ℝ)⁻¹ • F) ((q : ℝ)⁻¹ • weakIsonormalDeriv W P F) :=
    (inWeakIsonormalSobolev_of_mem_isonormalChaosSubmodule hW hF).hasWeakIsonormalDeriv.smul
      (q : ℝ)⁻¹
  rw [isonormalPseudoInvOU_eq_inv_smul_of_mem_isonormalChaosSubmodule hW hq hF,
    hmal.weakIsonormalDeriv_eq hW]

/-- Second-moment identity for the coordinate-free Malliavin–Stein weight:
`∫ ω, weakIsonormalSteinWeight hW F ω ∂P = ∫ ω, F ω ^ 2 ∂P`. -/
theorem integral_weakIsonormalSteinWeight_eq_integral_sq (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InWeakIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) :
    ∫ ω, weakIsonormalSteinWeight hW F ω ∂P = ∫ ω, (F ω) ^ 2 ∂P := by
  have hinner : ∫ ω, weakIsonormalSteinWeight hW F ω ∂P =
      inner ℝ (weakIsonormalDeriv W P F)
        (weakIsonormalDeriv W P (isonormalPseudoInvOU hW F)) := by
    rw [L2.inner_def]; rfl
  rw [hinner,
    inner_weakIsonormalDeriv_isonormalPseudoInvOU hW hmean hF.hasWeakIsonormalDeriv, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    simp only [RCLike.inner_apply, conj_trivial, sq])

/-- Variance identity for the coordinate-free Malliavin–Stein weight:
`∫ ω, weakIsonormalSteinWeight hW F ω ∂P = Var[F; P]`. -/
theorem integral_weakIsonormalSteinWeight_eq_variance (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InWeakIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) :
    ∫ ω, weakIsonormalSteinWeight hW F ω ∂P = Var[F; P] := by
  rw [integral_weakIsonormalSteinWeight_eq_integral_sq hW hF hmean,
    variance_of_integral_eq_zero (Lp.aestronglyMeasurable F).aemeasurable hmean]

/-- **Coordinate-free Malliavin–Stein covariance identity**: for centered
`F ∈ 𝔻^{1,2}(W, P)` and `ψ ∈ C¹(ℝ)` with bounded derivative,
`∫ ω, F ω * ψ (F ω) ∂P = ∫ ω, deriv ψ (F ω) * weakIsonormalSteinWeight hW F ω ∂P`. -/
theorem integral_mul_comp_eq_integral_deriv_comp_mul_weakIsonormalSteinWeight
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    (hF : InWeakIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    ∫ ω, F ω * ψ (F ω) ∂P = ∫ ω, deriv ψ (F ω) * weakIsonormalSteinWeight hW F ω ∂P := by
  have hdiv :=
    hasIsonormalDiv_weakIsonormalDeriv_isonormalPseudoInvOU hW hF.hasWeakIsonormalDeriv.1 hmean
  have hid := integral_comp_mul_div_eq_integral_deriv_comp_mul_of_hasWeakIsonormalDeriv hW
    hF.hasWeakIsonormalDeriv hdiv hψ hB
  simpa only [weakIsonormalSteinWeight_apply, mul_comm (ψ _)] using hid

/-- On `isonormalChaosSubmodule hW q` (`q ≠ 0`), `weakIsonormalSteinWeight hW F`
simplifies `P`-a.e. to `q⁻¹ * ‖weakIsonormalDeriv W P F ω‖ ^ 2`. -/
theorem weakIsonormalSteinWeight_ae_eq_of_mem_isonormalChaosSubmodule
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalChaosSubmodule hW q) :
    weakIsonormalSteinWeight hW F =ᵐ[P]
      fun ω ↦ (q : ℝ)⁻¹ * ‖weakIsonormalDeriv W P F ω‖ ^ 2 := by
  rw [weakIsonormalSteinWeight_def,
    weakIsonormalDeriv_isonormalPseudoInvOU_of_mem_isonormalChaosSubmodule hW hq hF]
  filter_upwards [Lp.coeFn_smul (q : ℝ)⁻¹ (weakIsonormalDeriv W P F)] with ω hω
  rw [hω, Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

end CompleteHilbertStein

end PseudoInvOUAndStein

end ProbabilityTheory
