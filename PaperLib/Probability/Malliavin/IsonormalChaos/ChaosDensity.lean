module

public import PaperLib.Probability.Malliavin.IsonormalChaos.MultipleIntegral

import PaperLib.Probability.Distributions.Benford.DensityFourier
import PaperLib.Probability.BrownianMotion.HermiteMartingale
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Absolute Continuity of Nonzero Multiple Wiener–Itô Integral Laws

This module constructs the orthogonal contraction operators `ProbabilityTheory.contractSymTensor`
along a unit direction `e : H` on `SymHilbertTensorPow H q` and proves the general
Shikatan–Shigekawa absolute-continuity theorem
`ProbabilityTheory.absolutelyContinuous_map_of_isonormalMultipleIntegral`:
for any isonormal Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` on an arbitrary real inner product
space `H`, any order `q ≥ 1`, and any nonzero symmetric kernel `f : SymHilbertTensorPow H q`, the
pushforward law `P.map (isonormalMultipleIntegral hW q f)` is absolutely continuous with respect
to Lebesgue measure on `ℝ`.

## Main declarations

* `ProbabilityTheory.contractSymTensor`, `ProbabilityTheory.contractSymTensor_symTensorDiag`,
  `ProbabilityTheory.norm_contractSymTensor_le`, `ProbabilityTheory.contractSymTensor_top`.
* `ProbabilityTheory.absolutelyContinuous_map_of_isonormalMultipleIntegral`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Orthogonal Contraction Along a Unit Vector -/

section Contraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma symTensorDiag_smul (q : ℕ) (r : ℝ) (h : H) :
    symTensorDiag q (r • h) = r ^ q • symTensorDiag q h := by
  apply symHilbertTensor_ext_inner_diag; intro h'
  rw [inner_symTensorDiag, real_inner_smul_left, real_inner_smul_left, inner_symTensorDiag, mul_pow]

private lemma symTensorDiag_of_eq_zero {k : ℕ} (hk : k = 0) (h : H) :
    symTensorDiag k h = symTensorDiag k (0 : H) := by
  subst hk
  apply symHilbertTensor_ext_inner_diag; intro h'; simp

private def orthoProjComp (e h : H) : H := h - inner ℝ e h • e

private lemma inner_orthoProjComp_eq_zero {e : H} (he : ‖e‖ = 1) (h : H) :
    inner ℝ e (orthoProjComp e h) = 0 := by
  rw [orthoProjComp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
    one_pow, mul_one, sub_self]

private lemma inner_eq_inner_add_orthoProjComp {e : H} (he : ‖e‖ = 1) (h₁ h₂ : H) :
    inner ℝ h₁ h₂ =
      inner ℝ e h₁ * inner ℝ e h₂ + inner ℝ (orthoProjComp e h₁) (orthoProjComp e h₂) := by
  rw [orthoProjComp, orthoProjComp, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, real_inner_comm h₁ e,
    real_inner_comm h₂ e]
  ring

private lemma norm_sq_eq_sq_add_orthoProjComp {e : H} (he : ‖e‖ = 1) (h : H) :
    ‖h‖ ^ 2 = (inner ℝ e h) ^ 2 + ‖orthoProjComp e h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simpa only [sq] using inner_eq_inner_add_orthoProjComp he h h

private def contractDiagVec (e : H) (q j : ℕ) (h : H) : SymHilbertTensorPow H (q - j) :=
  (inner ℝ e h) ^ j • symTensorDiag (q - j) (orthoProjComp e h)

private lemma inner_contractDiagVec (e : H) (q j : ℕ) (h₁ h₂ : H) :
    inner ℝ (contractDiagVec e q j h₁) (contractDiagVec e q j h₂) =
      (inner ℝ e h₁ * inner ℝ e h₂) ^ j *
        (inner ℝ (orthoProjComp e h₁) (orthoProjComp e h₂)) ^ (q - j) := by
  rw [contractDiagVec, contractDiagVec, real_inner_smul_left, real_inner_smul_right,
    inner_symTensorDiag, mul_pow]
  ring

private lemma sum_choose_norm_linComb_contractDiagVec_sq {e : H} (he : ‖e‖ = 1) (q : ℕ)
    (c : H →₀ ℝ) :
    ∑ j ∈ Finset.range (q + 1),
        (q.choose j : ℝ) * ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2 =
      ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  have hterm : ∀ j ∈ Finset.range (q + 1),
      (q.choose j : ℝ) * (c h₁ * (c h₂ *
        inner ℝ (contractDiagVec e q j h₂) (contractDiagVec e q j h₁))) =
      c h₁ * (c h₂ * ((q.choose j : ℝ) * (inner ℝ e h₂ * inner ℝ e h₁) ^ j *
        (inner ℝ (orthoProjComp e h₂) (orthoProjComp e h₁)) ^ (q - j))) := fun j _ ↦ by
    rw [inner_contractDiagVec]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  have hbin := add_pow (inner ℝ e h₂ * inner ℝ e h₁)
    (inner ℝ (orthoProjComp e h₂) (orthoProjComp e h₁)) q
  rw [← inner_eq_inner_add_orthoProjComp he h₂ h₁, ← inner_symTensorDiag] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma denseRange_linComb_symTensorDiag_density (q : ℕ) :
    DenseRange (Finsupp.linearCombination ℝ (symTensorDiag q : H → SymHilbertTensorPow H q)) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_span_symTensorDiag

/-- Orthogonal contraction operator `C_{e, q, j} : SymHilbertTensorPow H q →L[ℝ]
SymHilbertTensorPow H (q - j)` along a unit vector `e : H` (`‖e‖ = 1`), sending
`h^{\odot q} ↦ ⟨e, h⟩^j (h - ⟨e, h⟩ e)^{\odot (q - j)}`. -/
def contractSymTensor {e : H} (_he : ‖e‖ = 1) (q j : ℕ) (_hj : j ≤ q) :
    SymHilbertTensorPow H q →L[ℝ] SymHilbertTensorPow H (q - j) :=
  (Finsupp.linearCombination ℝ (contractDiagVec e q j)).extendOfNorm
    (Finsupp.linearCombination ℝ (symTensorDiag q))

private lemma exists_norm_contractDiagVec_le {e : H} (he : ‖e‖ = 1) (q j : ℕ) (hj : j ≤ q) :
    ∃ C : ℝ, ∀ c : H →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ≤
        C * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ := by
  refine ⟨1, fun c ↦ ?_⟩
  rw [one_mul]
  have h1 : (1 : ℝ) ≤ (q.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hle : ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2 ≤
      ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 := by
    calc ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2
        ≤ (q.choose j : ℝ) *
            ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) h1
      _ ≤ ∑ k ∈ Finset.range (q + 1),
            (q.choose k : ℝ) * ‖Finsupp.linearCombination ℝ (contractDiagVec e q k) c‖ ^ 2 :=
          Finset.single_le_sum (f := fun k ↦ (q.choose k : ℝ) *
              ‖Finsupp.linearCombination ℝ (contractDiagVec e q k) c‖ ^ 2)
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ = ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 :=
          sum_choose_norm_linComb_contractDiagVec_sq he q c
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Action of `contractSymTensor` on diagonal symmetric tensors `symTensorDiag q h`. -/
theorem contractSymTensor_symTensorDiag {e : H} (he : ‖e‖ = 1) (q j : ℕ) (hj : j ≤ q) (h : H) :
    contractSymTensor he q j hj (symTensorDiag q h) =
      (inner ℝ e h) ^ j • symTensorDiag (q - j) (h - inner ℝ e h • e) := by
  have hext := LinearMap.extendOfNorm_eq (denseRange_linComb_symTensorDiag_density (H := H) q)
    (exists_norm_contractDiagVec_le he q j hj) (Finsupp.single h (1 : ℝ))
  simpa [contractSymTensor, contractDiagVec, orthoProjComp] using hext

/-- Contraction bound `‖contractSymTensor he q j hj f‖ ≤ ‖f‖`. -/
theorem norm_contractSymTensor_le {e : H} (he : ‖e‖ = 1) (q j : ℕ) (hj : j ≤ q)
    (f : SymHilbertTensorPow H q) :
    ‖contractSymTensor he q j hj f‖ ≤ ‖f‖ := by
  have heq : ∀ c : H →₀ ℝ,
      ‖contractSymTensor he q j hj (Finsupp.linearCombination ℝ (symTensorDiag q) c)‖ ≤
        ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ := fun c ↦ by
    have hmap : contractSymTensor he q j hj (Finsupp.linearCombination ℝ (symTensorDiag q) c) =
        Finsupp.linearCombination ℝ (contractDiagVec e q j) c := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        contractSymTensor_symTensorDiag]
      rfl
    rw [hmap]
    have h1 : ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ≤
        1 * ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ := by
      have h1_nn : (1 : ℝ) ≤ (q.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
      have hsq : ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2 ≤
          ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 := by
        calc ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2
            ≤ (q.choose j : ℝ) *
                ‖Finsupp.linearCombination ℝ (contractDiagVec e q j) c‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) h1_nn
          _ ≤ ∑ k ∈ Finset.range (q + 1),
                (q.choose k : ℝ) * ‖Finsupp.linearCombination ℝ (contractDiagVec e q k) c‖ ^ 2 :=
              Finset.single_le_sum (f := fun k ↦ (q.choose k : ℝ) *
                  ‖Finsupp.linearCombination ℝ (contractDiagVec e q k) c‖ ^ 2)
                (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          _ = ‖Finsupp.linearCombination ℝ (symTensorDiag q) c‖ ^ 2 :=
              sum_choose_norm_linComb_contractDiagVec_sq he q c
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    simpa only [one_mul] using h1
  exact (denseRange_linComb_symTensorDiag_density (H := H) q).induction_on f
    (isClosed_le (contractSymTensor he q j hj).continuous.norm continuous_norm) heq

/-- Top contraction formula (`j = q`):
`contractSymTensor he q q le_rfl f = ⟪f, symTensorDiag q e⟫ • symTensorDiag (q - q) 0`. -/
theorem contractSymTensor_top {e : H} (he : ‖e‖ = 1) (q : ℕ)
    (f : SymHilbertTensorPow H q) :
    contractSymTensor he q q le_rfl f =
      inner ℝ f (symTensorDiag q e) • symTensorDiag (q - q) (0 : H) := by
  let L₁ : SymHilbertTensorPow H q →L[ℝ] SymHilbertTensorPow H (q - q) :=
    contractSymTensor he q q le_rfl
  let L₂ : SymHilbertTensorPow H q →L[ℝ] SymHilbertTensorPow H (q - q) :=
    ((innerSL ℝ).flip (symTensorDiag q e)).smulRight (symTensorDiag (q - q) (0 : H))
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag) ?_
    rintro _ ⟨h, rfl⟩
    change contractSymTensor he q q le_rfl (symTensorDiag q h) =
      inner ℝ (symTensorDiag q h) (symTensorDiag q e) • symTensorDiag (q - q) (0 : H)
    rw [contractSymTensor_symTensorDiag, symTensorDiag_of_eq_zero (Nat.sub_self q),
      inner_symTensorDiag, real_inner_comm]
  exact DFunLike.congr_fun hL f

end Contraction

/-! ### 2. Orthogonal Hermite Expansion and Absolute Continuity of Chaos Laws -/

section ChaosDensity

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

omit [MeasurableSpace Ω] in
private lemma scaledHermite_norm_sq (q : ℕ) (h : H) (ω : Ω) :
    scaledHermite q (‖h‖ ^ 2) (W h ω) = ‖h‖ ^ q * aeval (W (‖h‖⁻¹ • h) ω) (hermite q) := by
  by_cases hh : h = 0
  · subst hh
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero,
      Pi.zero_apply, scaledHermite_zero_left]
    rcases q with _ | q <;> simp
  · have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
    have hW_eq : W h ω = ‖h‖ * W (‖h‖⁻¹ • h) ω := by
      have hsm : ‖h‖ • (‖h‖⁻¹ • h) = h := smul_inv_smul₀ hn h
      calc W h ω = W (‖h‖ • (‖h‖⁻¹ • h)) ω := by rw [hsm]
        _ = ‖h‖ * W (‖h‖⁻¹ • h) ω := by rw [W.map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hW_eq, show ‖h‖ ^ 2 = ‖h‖ ^ 2 * 1 from (mul_one _).symm,
      scaledHermite_scale, scaledHermite_one_left]

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t : ℝ, HasDerivAt g (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp t hid
  have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv g t‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [(hderiv t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbd (Set.mem_univ b) (Set.mem_univ a)
  simpa [g, one_mul, Real.norm_eq_abs] using hlip

private lemma indep_prod_of_orthonormal_poly (hW : IsIsonormalProcess W P) {e : H} (he : ‖e‖ = 1)
    (q : ℕ) (c : H →₀ ℝ) :
    let Z : Ω → Fin q → ℝ := fun ω j ↦ ∑ h ∈ c.support,
      c h * (inner ℝ e h) ^ j.1 *
        scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω)
    P.map (fun ω ↦ (W e ω, Z ω)) = (gaussianReal 0 1).prod (P.map Z) := by
  classical
  have := hW.isProbabilityMeasure
  intro Z
  let E_perp : Submodule ℝ H := Submodule.span ℝ (orthoProjComp e '' (c.support : Set H))
  have hfin : FiniteDimensional ℝ E_perp :=
    FiniteDimensional.span_of_finite ℝ (c.support.finite_toSet.image _)
  let b_perp := stdOrthonormalBasis ℝ E_perp
  let d := Module.finrank ℝ E_perp
  have hperp_e : ∀ y ∈ E_perp, inner ℝ e y = 0 := fun y hy ↦ by
    refine Submodule.span_induction (fun z hz ↦ ?_) (inner_zero_right _)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun r _ _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hy
    rcases hz with ⟨h, _, rfl⟩
    exact inner_orthoProjComp_eq_zero he h
  let u : Fin (d + 1) → H := Fin.cons e (fun k ↦ (b_perp k : H))
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [u, he]
    · simp only [u, Fin.cons_zero, Fin.cons_succ]
      rw [ite_eq_right (fun h ↦ absurd h.symm (Fin.succ_ne_zero _))]
      exact hperp_e _ (b_perp j').2
    · simp only [u, Fin.cons_succ, Fin.cons_zero]
      rw [ite_eq_right (Fin.succ_ne_zero _), real_inner_comm]
      exact hperp_e _ (b_perp i').2
    · simp only [u, Fin.cons_succ, Fin.succ_inj]
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b_perp.orthonormal i' j'
  have hX := hW.hasLaw_pi_of_orthonormal hu
  let coef : H → Fin d → ℝ := fun h k ↦
    if hh : h ∈ c.support then
      (b_perp.repr ⟨orthoProjComp e h, Submodule.subset_span ⟨h, hh, rfl⟩⟩) k
    else 0
  have hcoef_eq : ∀ h ∈ c.support,
      orthoProjComp e h = ∑ k : Fin d, coef h k • (b_perp k : H) := fun h hh ↦ by
    have hsum : ∑ k : Fin d, (b_perp.repr ⟨orthoProjComp e h,
        Submodule.subset_span ⟨h, hh, rfl⟩⟩) k • (b_perp k : H) = orthoProjComp e h := by
      have h0 := congrArg Subtype.val
        (b_perp.sum_repr ⟨orthoProjComp e h, Submodule.subset_span ⟨h, hh, rfl⟩⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h0
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [coef]; rw [dite_eq_left hh]
  let G : (Fin d → ℝ) → (Fin q → ℝ) := fun y j ↦ ∑ h ∈ c.support,
    c h * (inner ℝ e h) ^ j.1 *
      scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) (∑ k : Fin d, coef h k * y k)
  have hG_cont : Continuous G := by
    refine continuous_pi fun j ↦ continuous_finsetSum _ fun h _ ↦ continuous_const.mul ?_
    have hpol : Continuous (fun z : ℝ ↦
        scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) z) := by
      simp only [scaledHermite_def]
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow k)
    exact hpol.comp (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k))
  have hZ_eq : Z = fun ω ↦ G (fun k ↦ W (b_perp k : H) ω) := by
    ext ω j; dsimp only [Z, G]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hW_eq : W (orthoProjComp e h) ω = ∑ k : Fin d, coef h k * W (b_perp k : H) ω := by
      conv_lhs => rw [hcoef_eq h hh]
      simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hW_eq]
  have hmp_split := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0)
  have hlaw_pair : HasLaw (fun ω ↦ (W e ω, fun k ↦ W (b_perp k : H) ω))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) P := by
    let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_eq : (fun ω ↦ (W e ω, fun k ↦ W (b_perp k : H) ω)) =
        fun ω ↦ e_split (fun i ↦ W (u i) ω) := by
      ext ω
      · rfl
      · simp [e_split, MeasurableEquiv.piFinSuccAbove, Fin.tail, u]
    have hm1 : Measurable (fun ω i ↦ W (u i) ω) :=
      measurable_pi_iff.mpr fun i ↦ hW.measurable (u i)
    have hmp1 := hX.measurePreserving hm1
    have hmp2 := hmp_split.comp hmp1
    have hmp2' : MeasurePreserving (fun ω ↦ (W e ω, fun k ↦ W (b_perp k : H) ω)) P
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) := by
      simpa only [he_eq, Function.comp_def] using hmp2
    exact ⟨hmp2'.measurable.aemeasurable, hmp2'.map_eq⟩
  have hZ_meas : Measurable Z := by
    rw [hZ_eq]
    exact hG_cont.measurable.comp (measurable_pi_iff.mpr fun k ↦ hW.measurable _)
  have hpair_meas : Measurable (fun ω ↦ (W e ω, Z ω)) := (hW.measurable e).prodMk hZ_meas
  apply Measure.ext_of_charFunDual; ext L
  let L₁ : ℝ := L (1, 0)
  let L₂ : (Fin q → ℝ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ))
  have hL_eq : ∀ a b, L (a, b) = L₁ * a + L₂ b := fun a b ↦ by
    have hab : (a, b) = a • (1, 0) + ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ) b := by
      ext <;> simp
    conv_lhs => rw [hab, map_add, map_smul, smul_eq_mul, mul_comm a]
    rfl
  rw [charFunDual_apply, integral_map hpair_meas.aemeasurable (by fun_prop),
    charFunDual_apply]
  have hmap_Z_eq : P.map Z =
      (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)).map G := by
    rw [hZ_eq]
    change P.map (G ∘ fun ω k ↦ W (b_perp k : H) ω) = _
    rw [← Measure.map_map hG_cont.measurable (measurable_pi_iff.mpr fun k ↦ hW.measurable _)]
    have hlaw_y : HasLaw (fun ω k ↦ W (b_perp k : H) ω)
        (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) P := by
      have hm_pair : Measurable (fun ω ↦ (W e ω, fun k ↦ W (b_perp k : H) ω)) :=
        (hW.measurable e).prodMk (measurable_pi_iff.mpr fun k ↦ hW.measurable _)
      have hy_mp := measurePreserving_snd.comp (hlaw_pair.measurePreserving hm_pair)
      exact ⟨hy_mp.measurable.aemeasurable, hy_mp.map_eq⟩
    rw [hlaw_y.map_eq]
  have hprod_eq :
      (∫ p : ℝ × (Fin q → ℝ), Complex.exp (↑(L p) * Complex.I)
        ∂((gaussianReal 0 1).prod (P.map Z))) =
      (∫ u : ℝ, Complex.exp (↑(L₁ * u) * Complex.I) ∂gaussianReal 0 1) *
        (∫ y : Fin d → ℝ, Complex.exp (↑(L₂ (G y)) * Complex.I)
          ∂(Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) := by
    have hfun : (fun p : ℝ × (Fin q → ℝ) ↦ Complex.exp (↑(L p) * Complex.I)) =
        fun p ↦ Complex.exp (↑(L₁ * p.1) * Complex.I) *
          Complex.exp (↑(L₂ p.2) * Complex.I) := by
      ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun, integral_prod_mul (μ := gaussianReal 0 1) (ν := P.map Z)
      (fun u : ℝ ↦ Complex.exp (↑(L₁ * u) * Complex.I))
      (fun z : Fin q → ℝ ↦ Complex.exp (↑(L₂ z) * Complex.I)),
      hmap_Z_eq, integral_map hG_cont.measurable.aemeasurable (by fun_prop)]
  rw [hprod_eq, ← integral_prod_mul (μ := gaussianReal 0 1)
    (ν := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
    (fun u : ℝ ↦ Complex.exp (↑(L₁ * u) * Complex.I))
    (fun y : Fin d → ℝ ↦ Complex.exp (↑(L₂ (G y)) * Complex.I)),
    ← hlaw_pair.map_eq, integral_map hlaw_pair.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← Complex.exp_add, hL_eq, hZ_eq]
  congr 1; push_cast; ring

private lemma aeq_zero_of_l1_tendsto
    {X Y : Ω → ℝ} {X_n Y_n : ℕ → Ω → ℝ}
    (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hXn_int : ∀ n, Integrable (X_n n) P) (hYn_int : ∀ n, Integrable (Y_n n) P)
    (heq : ∀ n, X_n n =ᵐ[P] Y_n n)
    (htX : Tendsto (fun n ↦ ∫ ω, |X_n n ω - X ω| ∂P) atTop (nhds 0))
    (htY : Tendsto (fun n ↦ ∫ ω, |Y_n n ω - Y ω| ∂P) atTop (nhds 0)) :
    X =ᵐ[P] Y := by
  have hint_diff : Integrable (fun ω ↦ |X ω - Y ω|) P := (hX_int.sub hY_int).abs
  have hle : ∀ n, ∫ ω, |X ω - Y ω| ∂P ≤
      (∫ ω, |X_n n ω - X ω| ∂P) + (∫ ω, |Y_n n ω - Y ω| ∂P) := fun n ↦ by
    have htri : (fun ω ↦ |X ω - Y ω|) =ᵐ[P] fun ω ↦ |(X ω - X_n n ω) + (Y_n n ω - Y ω)| := by
      filter_upwards [heq n] with ω hω
      rw [hω]; ring_nf
    rw [integral_congr_ae htri]
    have hint_sum : Integrable (fun ω ↦ |X_n n ω - X ω| + |Y_n n ω - Y ω|) P :=
      ((hXn_int n).sub hX_int).abs.add ((hYn_int n).sub hY_int).abs
    calc ∫ ω, |(X ω - X_n n ω) + (Y_n n ω - Y ω)| ∂P
        ≤ ∫ ω, (|X_n n ω - X ω| + |Y_n n ω - Y ω|) ∂P := by
          refine integral_mono (((hX_int.sub (hXn_int n)).add ((hYn_int n).sub hY_int)).abs)
            hint_sum fun ω ↦ ?_
          calc |(X ω - X_n n ω) + (Y_n n ω - Y ω)|
              ≤ |X ω - X_n n ω| + |Y_n n ω - Y ω| := abs_add_le _ _
            _ = |X_n n ω - X ω| + |Y_n n ω - Y ω| := by rw [abs_sub_comm]
      _ = (∫ ω, |X_n n ω - X ω| ∂P) + (∫ ω, |Y_n n ω - Y ω| ∂P) :=
          integral_add ((hXn_int n).sub hX_int).abs ((hYn_int n).sub hY_int).abs
  have h0 : ∫ ω, |X ω - Y ω| ∂P ≤ 0 :=
    ge_of_tendsto (by simpa only [add_zero] using htX.add htY) (Eventually.of_forall hle)
  have h_eq0 : ∫ ω, |X ω - Y ω| ∂P = 0 :=
    le_antisymm h0 (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_diff).mp h_eq0
  filter_upwards [hae0] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- **Absolute continuity of nonzero multiple Wiener–Itô integral laws**: for any isonormal
Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` on a probability space `(Ω, P)`, any order `q ≥ 1`, and any
nonzero symmetric tensor kernel `f : SymHilbertTensorPow H q`, the pushforward law
`P.map (isonormalMultipleIntegral hW q f)` is absolutely continuous with respect to Lebesgue measure
on `ℝ`. -/
theorem absolutelyContinuous_map_of_isonormalMultipleIntegral
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q)
    {f : SymHilbertTensorPow H q} (hf : f ≠ 0) :
    P.map (isonormalMultipleIntegral hW q f) ≪ volume := by
  classical
  have := hW.isProbabilityMeasure
  have hex_h₀ : ∃ h₀ : H, inner ℝ f (symTensorDiag q h₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf (symHilbertTensor_ext_inner_diag fun h' ↦ by simpa using hall h')
  obtain ⟨h₀, hh₀_ne⟩ := hex_h₀
  have hh₀_nz : h₀ ≠ 0 := by
    rintro rfl
    have h0 : symTensorDiag q (0 : H) = 0 := by
      rw [← norm_eq_zero, norm_symTensorDiag, norm_zero, zero_pow (by omega)]
    exact hh₀_ne (by simp [h0])
  let e : H := ‖h₀‖⁻¹ • h₀
  have he : ‖e‖ = 1 := norm_smul_inv_norm hh₀_nz
  let c_top : ℝ := inner ℝ f (symTensorDiag q e)
  have hc_top : c_top ≠ 0 := by
    have hsm : symTensorDiag q h₀ = ‖h₀‖ ^ q • symTensorDiag q e := by
      have hh : h₀ = ‖h₀‖ • e := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hh₀_nz) h₀).symm
      conv_lhs => rw [hh, symTensorDiag_smul]
    dsimp only [c_top]
    intro h0
    apply hh₀_ne
    rw [hsm, real_inner_smul_right, h0, mul_zero]
  let Z : Ω → Fin q → ℝ := fun ω j ↦
    ⇑(isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le f)) ω
  have hZ_meas : Measurable Z := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (Lp.stronglyMeasurable _).measurable
  have hS_dense : Dense (Submodule.span ℝ
      (Set.range (symTensorDiag q : H → SymHilbertTensorPow H q)) :
      Set (SymHilbertTensorPow H q)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr dense_span_symTensorDiag
  have hex_seq : ∀ n : ℕ, ∃ c : H →₀ ℝ,
      dist (Finsupp.linearCombination ℝ (symTensorDiag q) c) f < ((n + 1 : ℝ))⁻¹ := fun n ↦ by
    obtain ⟨g, hg_dist, hg_mem⟩ := Metric.dense_iff.mp hS_dense f ((n + 1 : ℝ))⁻¹ (by positivity)
    rw [SetLike.mem_coe, ← Finsupp.range_linearCombination, LinearMap.mem_range] at hg_mem
    rcases hg_mem with ⟨c, rfl⟩
    exact ⟨c, Metric.mem_ball.mp hg_dist⟩
  choose c_seq hc_seq using hex_seq
  let g_seq : ℕ → SymHilbertTensorPow H q := fun n ↦
    Finsupp.linearCombination ℝ (symTensorDiag q) (c_seq n)
  have hg_tend : Tendsto g_seq atTop (nhds f) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hc_seq n).trans_le ?_⟩
    have hn1 : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    calc ((n + 1 : ℝ))⁻¹ = 1 / (n + 1 : ℝ) := (one_div _).symm
      _ ≤ 1 / (N + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) hn1
      _ ≤ ε := hN.le
  let Z_seq : ℕ → Ω → Fin q → ℝ := fun n ω j ↦ ∑ h ∈ (c_seq n).support,
    c_seq n h * (inner ℝ e h) ^ j.1 *
      scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω)
  have hZ_seq_ae : ∀ (n : ℕ) (j : Fin q),
      ⇑(isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le (g_seq n))) =ᵐ[P]
        fun ω ↦ Z_seq n ω j := fun n j ↦ by
    have hmap : contractSymTensor he q j.1 j.2.le (g_seq n) =
        ∑ h ∈ (c_seq n).support, (c_seq n h * (inner ℝ e h) ^ j.1) •
          symTensorDiag (q - j.1) (orthoProjComp e h) := by
      simp only [g_seq, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        contractSymTensor_symTensorDiag, smul_smul, orthoProjComp]
    rw [hmap, map_sum]
    have hterm : ∀ h ∈ (c_seq n).support,
        ⇑(isonormalMultipleIntegral hW (q - j.1) ((c_seq n h * (inner ℝ e h) ^ j.1) •
          symTensorDiag (q - j.1) (orthoProjComp e h))) =ᵐ[P]
        fun ω ↦ c_seq n h * (inner ℝ e h) ^ j.1 *
          scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω) :=
      fun h _ ↦ by
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (c_seq n h * (inner ℝ e h) ^ j.1)
            (isonormalMultipleIntegral hW (q - j.1) (symTensorDiag (q - j.1) (orthoProjComp e h))),
          coeFn_isonormalMultipleIntegral_symTensorDiag hW (q - j.1) (orthoProjComp e h)]
          with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, scaledHermite_norm_sq]
    have hae_sum :=
      Lp.coeFn_fun_finsetSum (c_seq n).support fun h ↦
        isonormalMultipleIntegral hW (q - j.1) ((c_seq n h * (inner ℝ e h) ^ j.1) •
          symTensorDiag (q - j.1) (orthoProjComp e h))
    have hae_all : ∀ᵐ ω ∂P, ∀ h ∈ (c_seq n).support,
        (isonormalMultipleIntegral hW (q - j.1) ((c_seq n h * (inner ℝ e h) ^ j.1) •
          symTensorDiag (q - j.1) (orthoProjComp e h))) ω =
        c_seq n h * (inner ℝ e h) ^ j.1 *
          scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω) :=
      (ae_ball_iff ((c_seq n).support.finite_toSet.countable)).mpr hterm
    filter_upwards [hae_sum, hae_all] with ω hs ha
    rw [hs]; exact Finset.sum_congr rfl fun h hh ↦ ha h hh
  have hZ_tend_l2 : ∀ j : Fin q,
      Tendsto (fun n ↦ ‖isonormalMultipleIntegral hW (q - j.1)
        (contractSymTensor he q j.1 j.2.le (g_seq n)) -
        isonormalMultipleIntegral hW (q - j.1)
          (contractSymTensor he q j.1 j.2.le f)‖) atTop (nhds 0) := fun j ↦ by
    have hcont : Continuous fun x : SymHilbertTensorPow H q ↦
        isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le x) :=
      (isonormalMultipleIntegral hW (q - j.1)).continuous.comp
        (contractSymTensor he q j.1 j.2.le).continuous
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hcont.continuousAt.tendsto.comp hg_tend
  have hZ_tend_l1 : ∀ j : Fin q,
      Tendsto (fun n ↦ ∫ ω, |Z_seq n ω j - Z ω j| ∂P) atTop (nhds 0) := fun j ↦ by
    have hnorm : ∀ n, ∫ ω, |Z_seq n ω j - Z ω j| ∂P ≤
        ‖isonormalMultipleIntegral hW (q - j.1)
          (contractSymTensor he q j.1 j.2.le (g_seq n)) -
          isonormalMultipleIntegral hW (q - j.1)
            (contractSymTensor he q j.1 j.2.le f)‖ := fun n ↦ by
      let D : Lp ℝ 2 P :=
        isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le (g_seq n)) -
          isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le f)
      have hae : (fun ω ↦ |Z_seq n ω j - Z ω j|) =ᵐ[P] fun ω ↦ ‖D ω‖ := by
        filter_upwards [hZ_seq_ae n j, Lp.coeFn_sub
          (isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le (g_seq n)))
          (isonormalMultipleIntegral hW (q - j.1) (contractSymTensor he q j.1 j.2.le f))]
          with ω h1 h2
        rw [← h1, Real.norm_eq_abs, h2, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have h1_le_2 : ∫ ω, ‖D ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) := by
        have hD_lp : MemLp (fun ω ↦ ‖D ω‖) 2 P := (Lp.memLp D).norm
        have hvar := variance_nonneg (fun ω ↦ ‖D ω‖) P
        rw [variance_eq_sub hD_lp] at hvar
        have hsq : (∫ ω, ‖D ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖D ω‖ ^ 2 ∂P := by
          have heq : ∫ ω, ((fun ω' ↦ ‖D ω'‖) ^ 2) ω ∂P = ∫ ω, ‖D ω‖ ^ 2 ∂P :=
            integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
          linarith
        exact Real.le_sqrt_of_sq_le hsq
      have hsq_eq : ∫ ω, ‖D ω‖ ^ 2 ∂P = ‖D‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ (real_inner_self_eq_norm_sq _).symm)
      rw [hsq_eq, Real.sqrt_sq (norm_nonneg D)] at h1_le_2
      exact h1_le_2
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hnorm (hZ_tend_l2 j)
  have hIndep : P.map (fun ω ↦ (W e ω, Z ω)) = (gaussianReal 0 1).prod (P.map Z) := by
    apply Measure.ext_of_charFunDual; ext L
    let L₁ : ℝ := L (1, 0)
    let L₂ : (Fin q → ℝ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ))
    have hL_eq : ∀ a b, L (a, b) = L₁ * a + L₂ b := fun a b ↦ by
      have hab : (a, b) = a • (1, 0) + ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ) b := by
        ext <;> simp
      conv_lhs => rw [hab, map_add, map_smul, smul_eq_mul, mul_comm a]
      rfl
    let C_op := ∑ j : Fin q, ‖L₂ (Pi.single j 1)‖
    have hL2_bd : ∀ z : Fin q → ℝ, |L₂ z| ≤ C_op * ∑ j : Fin q, |z j| := fun z ↦ by
      have hz : z = ∑ j : Fin q, z j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz, map_sum]
      calc |∑ j : Fin q, L₂ (z j • Pi.single j 1)|
          ≤ ∑ j : Fin q, |z j * L₂ (Pi.single j 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [map_smul, smul_eq_mul]
        _ = ∑ j : Fin q, ‖L₂ (Pi.single j 1)‖ * |z j| := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, Real.norm_eq_abs, mul_comm]
        _ ≤ ∑ j : Fin q, C_op * |z j| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun k : Fin q ↦ ‖L₂ (Pi.single k 1)‖)
                (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
              (abs_nonneg _)
        _ = C_op * ∑ j : Fin q, |z j| := (Finset.mul_sum _ _ _).symm
    have hL_indep_n : ∀ n : ℕ,
        charFunDual (P.map (fun ω ↦ (W e ω, Z_seq n ω))) L =
          charFunDual ((gaussianReal 0 1).prod (P.map (Z_seq n))) L := fun n ↦ by
      rw [indep_prod_of_orthonormal_poly hW he q (c_seq n)]
    have hZ_seq_meas : ∀ n : ℕ, Measurable (Z_seq n) := fun n ↦
      measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum _ fun h _ ↦ by
        refine measurable_const.mul ?_
        have hm_p : Measurable (fun y : ℝ ↦
            scaledHermite (q - j.1) (‖orthoProjComp e h‖ ^ 2) y) := by
          refine Continuous.measurable ?_
          simp only [scaledHermite_def]
          exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow k)
        exact hm_p.comp (hW.measurable _)
    have hdiff_lim :
        Tendsto (fun n ↦
          ‖charFunDual (P.map (fun ω ↦ (W e ω, Z_seq n ω))) L -
            charFunDual (P.map (fun ω ↦ (W e ω, Z ω))) L‖) atTop (nhds 0) := by
      have hbd : ∀ n,
          ‖charFunDual (P.map (fun ω ↦ (W e ω, Z_seq n ω))) L -
            charFunDual (P.map (fun ω ↦ (W e ω, Z ω))) L‖ ≤
          C_op * ∑ j : Fin q, ∫ ω, |Z_seq n ω j - Z ω j| ∂P := fun n ↦ by
        have hm1 : Measurable fun ω ↦ Complex.exp (↑(L (W e ω, Z_seq n ω)) * Complex.I) :=
          Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
            (L.continuous.measurable.comp ((hW.measurable e).prodMk
              (hZ_seq_meas n)))).mul measurable_const)
        have hm2 : Measurable fun ω ↦ Complex.exp (↑(L (W e ω, Z ω)) * Complex.I) :=
          Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
            (L.continuous.measurable.comp ((hW.measurable e).prodMk hZ_meas))).mul
              measurable_const)
        rw [charFunDual_apply, integral_map ((hW.measurable e).prodMk (hZ_seq_meas n)).aemeasurable
            (by fun_prop),
          charFunDual_apply, integral_map ((hW.measurable e).prodMk hZ_meas).aemeasurable
            (by fun_prop)]
        have hi1 : Integrable (fun ω ↦ Complex.exp (↑(L (W e ω, Z_seq n ω)) * Complex.I)) P :=
          Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
            rw [Complex.norm_exp_ofReal_mul_I])
        have hi2 : Integrable (fun ω ↦ Complex.exp (↑(L (W e ω, Z ω)) * Complex.I)) P :=
          Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
            rw [Complex.norm_exp_ofReal_mul_I])
        have hi_sum : Integrable (fun ω ↦ C_op * ∑ j : Fin q, |Z_seq n ω j - Z ω j|) P := by
          refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
          have hiZ : Integrable (fun ω ↦ Z ω j) P := (Lp.memLp _).integrable one_le_two
          exact ((Lp.memLp _).integrable one_le_two |>.congr (hZ_seq_ae n j)).sub hiZ |>.abs
        rw [← integral_sub hi1 hi2]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono : ∫ ω, ‖Complex.exp (↑(L (W e ω, Z_seq n ω)) * Complex.I) -
              Complex.exp (↑(L (W e ω, Z ω)) * Complex.I)‖ ∂P ≤
            ∫ ω, C_op * ∑ j : Fin q, |Z_seq n ω j - Z ω j| ∂P := by
          refine integral_mono (hi1.sub hi2).norm hi_sum fun ω ↦ ?_
          refine (norm_cexp_ofReal_mul_I_sub_le _ _).trans ?_
          rw [hL_eq, hL_eq, show (L₁ * W e ω + L₂ (Z_seq n ω)) - (L₁ * W e ω + L₂ (Z ω)) =
            L₂ (Z_seq n ω - Z ω) by rw [map_sub]; ring]
          exact hL2_bd (Z_seq n ω - Z ω)
        refine hmono.trans_eq ?_
        rw [integral_const_mul, integral_finsetSum]
        intro j _
        have hiZ : Integrable (fun ω ↦ Z ω j) P := (Lp.memLp _).integrable one_le_two
        exact ((Lp.memLp _).integrable one_le_two |>.congr (hZ_seq_ae n j)).sub hiZ |>.abs
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
      simpa only [mul_zero, Finset.sum_const_zero] using
        tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ hZ_tend_l1 j)
    have hdiff_prod :
        Tendsto (fun n ↦
          ‖charFunDual ((gaussianReal 0 1).prod (P.map (Z_seq n))) L -
            charFunDual ((gaussianReal 0 1).prod (P.map Z)) L‖) atTop (nhds 0) := by
      have hbd : ∀ n,
          ‖charFunDual ((gaussianReal 0 1).prod (P.map (Z_seq n))) L -
            charFunDual ((gaussianReal 0 1).prod (P.map Z)) L‖ ≤
          C_op * ∑ j : Fin q, ∫ ω, |Z_seq n ω j - Z ω j| ∂P := fun n ↦ by
        rw [charFunDual_apply, charFunDual_apply]
        have hprod1 : (∫ p : ℝ × (Fin q → ℝ), Complex.exp (↑(L p) * Complex.I)
              ∂((gaussianReal 0 1).prod (P.map (Z_seq n)))) =
            (∫ u : ℝ, Complex.exp (↑(L₁ * u) * Complex.I) ∂gaussianReal 0 1) *
              (∫ ω, Complex.exp (↑(L₂ (Z_seq n ω)) * Complex.I) ∂P) := by
          have hfun : (fun p : ℝ × (Fin q → ℝ) ↦ Complex.exp (↑(L p) * Complex.I)) =
              fun p ↦ Complex.exp (↑(L₁ * p.1) * Complex.I) *
                Complex.exp (↑(L₂ p.2) * Complex.I) := by
            ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hfun, integral_prod_mul (μ := gaussianReal 0 1) (ν := P.map (Z_seq n))
            (fun u : ℝ ↦ Complex.exp (↑(L₁ * u) * Complex.I))
            (fun z : Fin q → ℝ ↦ Complex.exp (↑(L₂ z) * Complex.I)),
            integral_map (hZ_seq_meas n).aemeasurable (by fun_prop)]
        have hprod2 : (∫ p : ℝ × (Fin q → ℝ), Complex.exp (↑(L p) * Complex.I)
              ∂((gaussianReal 0 1).prod (P.map Z))) =
            (∫ u : ℝ, Complex.exp (↑(L₁ * u) * Complex.I) ∂gaussianReal 0 1) *
              (∫ ω, Complex.exp (↑(L₂ (Z ω)) * Complex.I) ∂P) := by
          have hfun : (fun p : ℝ × (Fin q → ℝ) ↦ Complex.exp (↑(L p) * Complex.I)) =
              fun p ↦ Complex.exp (↑(L₁ * p.1) * Complex.I) *
                Complex.exp (↑(L₂ p.2) * Complex.I) := by
            ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hfun, integral_prod_mul (μ := gaussianReal 0 1) (ν := P.map Z)
            (fun u : ℝ ↦ Complex.exp (↑(L₁ * u) * Complex.I))
            (fun z : Fin q → ℝ ↦ Complex.exp (↑(L₂ z) * Complex.I)),
            integral_map hZ_meas.aemeasurable (by fun_prop)]
        rw [hprod1, hprod2, ← mul_sub, norm_mul]
        have hg_bd : ‖∫ u : ℝ, Complex.exp (↑(L₁ * u) * Complex.I) ∂gaussianReal 0 1‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have heq1 : (fun u : ℝ ↦ ‖Complex.exp (↑(L₁ * u) * Complex.I)‖) = fun _ ↦ (1 : ℝ) :=
            funext fun u ↦ Complex.norm_exp_ofReal_mul_I _
          rw [heq1, integral_const, probReal_univ, one_smul]
        have hm1 : Measurable fun ω ↦ Complex.exp (↑(L₂ (Z_seq n ω)) * Complex.I) :=
          Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
            (L₂.continuous.measurable.comp (hZ_seq_meas n))).mul measurable_const)
        have hm2 : Measurable fun ω ↦ Complex.exp (↑(L₂ (Z ω)) * Complex.I) :=
          Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
            (L₂.continuous.measurable.comp hZ_meas)).mul measurable_const)
        have hi1 : Integrable (fun ω ↦ Complex.exp (↑(L₂ (Z_seq n ω)) * Complex.I)) P :=
          Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
            rw [Complex.norm_exp_ofReal_mul_I])
        have hi2 : Integrable (fun ω ↦ Complex.exp (↑(L₂ (Z ω)) * Complex.I)) P :=
          Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
            rw [Complex.norm_exp_ofReal_mul_I])
        have hi_sum : Integrable (fun ω ↦ C_op * ∑ j : Fin q, |Z_seq n ω j - Z ω j|) P := by
          refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
          have hiZ : Integrable (fun ω ↦ Z ω j) P := (Lp.memLp _).integrable one_le_two
          exact ((Lp.memLp _).integrable one_le_two |>.congr (hZ_seq_ae n j)).sub hiZ |>.abs
        have hsec : ‖(∫ ω, Complex.exp (↑(L₂ (Z_seq n ω)) * Complex.I) ∂P) -
              (∫ ω, Complex.exp (↑(L₂ (Z ω)) * Complex.I) ∂P)‖ ≤
            C_op * ∑ j : Fin q, ∫ ω, |Z_seq n ω j - Z ω j| ∂P := by
          rw [← integral_sub hi1 hi2]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ ω, ‖Complex.exp (↑(L₂ (Z_seq n ω)) * Complex.I) -
                  Complex.exp (↑(L₂ (Z ω)) * Complex.I)‖ ∂P
              ≤ ∫ ω, C_op * ∑ j : Fin q, |Z_seq n ω j - Z ω j| ∂P := by
                refine integral_mono (hi1.sub hi2).norm hi_sum fun ω ↦ ?_
                refine (norm_cexp_ofReal_mul_I_sub_le _ _).trans ?_
                rw [← map_sub]
                exact hL2_bd (Z_seq n ω - Z ω)
            _ = C_op * ∑ j : Fin q, ∫ ω, |Z_seq n ω j - Z ω j| ∂P := by
                rw [integral_const_mul, integral_finsetSum]
                intro j _
                have hiZ : Integrable (fun ω ↦ Z ω j) P := (Lp.memLp _).integrable one_le_two
                exact ((Lp.memLp _).integrable one_le_two |>.congr (hZ_seq_ae n j)).sub hiZ |>.abs
        exact (mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _)).trans (by rwa [one_mul])
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
      simpa only [mul_zero, Finset.sum_const_zero] using
        tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ hZ_tend_l1 j)
    have hL1 : Tendsto (fun n ↦ charFunDual (P.map (fun ω ↦ (W e ω, Z_seq n ω))) L) atTop
        (nhds (charFunDual (P.map (fun ω ↦ (W e ω, Z ω))) L)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; exact hdiff_lim
    have hL2 : Tendsto (fun n ↦ charFunDual ((gaussianReal 0 1).prod (P.map (Z_seq n))) L) atTop
        (nhds (charFunDual ((gaussianReal 0 1).prod (P.map Z)) L)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; exact hdiff_prod
    have hL1' : Tendsto (fun n ↦ charFunDual ((gaussianReal 0 1).prod (P.map (Z_seq n))) L) atTop
        (nhds (charFunDual (P.map (fun ω ↦ (W e ω, Z ω))) L)) :=
      hL1.congr fun n ↦ hL_indep_n n
    exact tendsto_nhds_unique hL1' hL2
  have hlaw_We : HasLaw (W e) (gaussianReal 0 1) P := by
    have hnn : ‖e‖₊ = 1 := NNReal.coe_injective (by simpa using he)
    have h' := hW.hasLaw e; rwa [hnn, one_pow] at h'
  have hH_lp : ∀ j : ℕ, MemLp (fun ω ↦ aeval (W e ω) (hermite j)) 2 P := fun j ↦ by
    let p_j : ℝ[X] := (hermite j).map (algebraMap ℤ ℝ)
    have heq : (fun ω ↦ aeval (W e ω) (hermite j)) = fun ω ↦ p_j.eval (W e ω) := funext fun ω ↦
      (Polynomial.eval_map_algebraMap (hermite j) (W e ω)).symm
    rw [heq]
    exact hlaw_We.memLp_fun_comp (TauCeti.memLp_two_eval_gaussianReal 0 1 p_j)
  let X_fn : Ω → ℝ := ⇑(isonormalMultipleIntegral hW q f)
  let Y_fn : Ω → ℝ := fun ω ↦ c_top * aeval (W e ω) (hermite q) +
    ∑ j : Fin q, (q.choose j.1 : ℝ) * aeval (W e ω) (hermite j.1) * Z ω j
  let X_seq : ℕ → Ω → ℝ := fun n ↦ ⇑(isonormalMultipleIntegral hW q (g_seq n))
  let Y_seq : ℕ → Ω → ℝ := fun n ω ↦
    ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * aeval (W e ω) (hermite j) *
      (if hj : j < q then Z_seq n ω ⟨j, hj⟩ else inner ℝ (g_seq n) (symTensorDiag q e))
  have heq_seq : ∀ n : ℕ, X_seq n =ᵐ[P] Y_seq n := fun n ↦ by
    have hsum_X : ⇑(isonormalMultipleIntegral hW q (g_seq n)) =ᵐ[P]
        fun ω ↦ ∑ h ∈ (c_seq n).support,
          c_seq n h * scaledHermite q (‖h‖ ^ 2) (W h ω) := by
      have hmap : isonormalMultipleIntegral hW q (g_seq n) =
          ∑ h ∈ (c_seq n).support,
            c_seq n h • isonormalMultipleIntegral hW q (symTensorDiag q h) := by
        simp only [g_seq, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      rw [hmap]
      have hterm : ∀ h ∈ (c_seq n).support,
          ⇑(c_seq n h • isonormalMultipleIntegral hW q (symTensorDiag q h)) =ᵐ[P]
          fun ω ↦ c_seq n h * scaledHermite q (‖h‖ ^ 2) (W h ω) := fun h _ ↦ by
        filter_upwards [Lp.coeFn_smul (c_seq n h)
            (isonormalMultipleIntegral hW q (symTensorDiag q h)),
          coeFn_isonormalMultipleIntegral_symTensorDiag hW q h] with ω h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, scaledHermite_norm_sq]
      have hae_sum := Lp.coeFn_fun_finsetSum (c_seq n).support fun h ↦
        c_seq n h • isonormalMultipleIntegral hW q (symTensorDiag q h)
      have hae_all : ∀ᵐ ω ∂P, ∀ h ∈ (c_seq n).support,
          (c_seq n h • isonormalMultipleIntegral hW q (symTensorDiag q h)) ω =
          c_seq n h * scaledHermite q (‖h‖ ^ 2) (W h ω) :=
        (ae_ball_iff ((c_seq n).support.finite_toSet.countable)).mpr hterm
      filter_upwards [hae_sum, hae_all] with ω hs ha
      rw [hs]; exact Finset.sum_congr rfl fun h hh ↦ ha h hh
    filter_upwards [hsum_X] with ω hω
    dsimp only [X_seq, Y_seq]
    rw [hω]
    have hpt : ∀ h ∈ (c_seq n).support,
        scaledHermite q (‖h‖ ^ 2) (W h ω) =
          ∑ j ∈ Finset.range (q + 1),
            (q.choose j : ℝ) * (aeval (W e ω) (hermite j) * (inner ℝ e h) ^ j) *
              scaledHermite (q - j) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω) :=
      fun h _ ↦ by
        have hsq : ‖h‖ ^ 2 = (inner ℝ e h) ^ 2 + ‖orthoProjComp e h‖ ^ 2 :=
          norm_sq_eq_sq_add_orthoProjComp he h
        have hW_lin : W h ω = inner ℝ e h * W e ω + W (orthoProjComp e h) ω := by
          have hh : h = inner ℝ e h • e + orthoProjComp e h := by simp [orthoProjComp]
          conv_lhs => rw [hh, W.map_add, W.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hsq, hW_lin, scaledHermite_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsc : scaledHermite j ((inner ℝ e h) ^ 2) (inner ℝ e h * W e ω) =
            (inner ℝ e h) ^ j * aeval (W e ω) (hermite j) := by
          conv_lhs => rw [show ((inner ℝ e h) ^ 2) = (inner ℝ e h) ^ 2 * 1 from (mul_one _).symm]
          rw [scaledHermite_scale, scaledHermite_one_left]
        rw [hsc]; ring
    calc ∑ h ∈ (c_seq n).support, c_seq n h * scaledHermite q (‖h‖ ^ 2) (W h ω)
        = ∑ h ∈ (c_seq n).support, ∑ j ∈ Finset.range (q + 1),
            c_seq n h * ((q.choose j : ℝ) * (aeval (W e ω) (hermite j) * (inner ℝ e h) ^ j) *
              scaledHermite (q - j) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω)) := by
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          rw [hpt h hh, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (q + 1), ∑ h ∈ (c_seq n).support,
            c_seq n h * ((q.choose j : ℝ) * (aeval (W e ω) (hermite j) * (inner ℝ e h) ^ j) *
              scaledHermite (q - j) (‖orthoProjComp e h‖ ^ 2) (W (orthoProjComp e h) ω)) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * aeval (W e ω) (hermite j) *
            (if hj : j < q then Z_seq n ω ⟨j, hj⟩ else inner ℝ (g_seq n) (symTensorDiag q e)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          by_cases hlt : j < q
          · simp only [hlt, ↓reduceDIte, Z_seq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ by ring
          · have hjq : j = q := by omega
            rw [hjq]
            simp only [lt_self_iff_false, ↓reduceDIte, Nat.sub_self, scaledHermite_zero, mul_one]
            have hin_g : inner ℝ (g_seq n) (symTensorDiag q e) =
                ∑ h ∈ (c_seq n).support, c_seq n h * (inner ℝ e h) ^ q := by
              simp only [g_seq, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
                real_inner_smul_left, inner_symTensorDiag, real_inner_comm _ e]
            rw [hin_g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ by ring
  have hY_fn_eq : ∀ ω, Y_fn ω =
      ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * aeval (W e ω) (hermite j) *
        (if hj : j < q then Z ω ⟨j, hj⟩ else c_top) := fun ω ↦ by
    dsimp only [Y_fn]
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceDIte, Nat.choose_self, Nat.cast_one, one_mul,
      mul_comm c_top]
    rw [add_comm]
    congr 1
    have hsplit : (∑ j : Fin q, (q.choose j.1 : ℝ) * aeval (W e ω) (hermite j.1) * Z ω j) =
        ∑ j : Fin q, (q.choose j.1 : ℝ) * aeval (W e ω) (hermite j.1) *
          (if hj : j.1 < q then Z ω ⟨j.1, hj⟩ else c_top) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hsplit]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ (q.choose j : ℝ) * aeval (W e ω) (hermite j) *
        (if hj : j < q then Z ω ⟨j, hj⟩ else c_top)) q
  have hf_ae_decomp : X_fn =ᵐ[P] Y_fn := by
    have hX_int : Integrable X_fn P := (Lp.memLp _).integrable one_le_two
    have hY_int : Integrable Y_fn P :=
      ((hH_lp q).integrable one_le_two |>.const_mul c_top).add
        (integrable_finsetSum _ fun j _ ↦
          (((hH_lp j.1).integrable_mul (Lp.memLp _)).const_mul _).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring))
    have hXn_int : ∀ n, Integrable (X_seq n) P := fun n ↦ (Lp.memLp _).integrable one_le_two
    have hYn_int : ∀ n, Integrable (Y_seq n) P := fun n ↦ (hXn_int n).congr (heq_seq n)
    have htX : Tendsto (fun n ↦ ∫ ω, |X_seq n ω - X_fn ω| ∂P) atTop (nhds 0) := by
      have ht_l2 : Tendsto (fun n ↦ ‖isonormalMultipleIntegral hW q (g_seq n) -
          isonormalMultipleIntegral hW q f‖) atTop (nhds 0) := by
        simpa [tendsto_iff_norm_sub_tendsto_zero] using
          (isonormalMultipleIntegral hW q).continuous.continuousAt.tendsto.comp hg_tend
      have hbd : ∀ n, ∫ ω, |X_seq n ω - X_fn ω| ∂P ≤
          ‖isonormalMultipleIntegral hW q (g_seq n) - isonormalMultipleIntegral hW q f‖ :=
        fun n ↦ by
          let D := isonormalMultipleIntegral hW q (g_seq n) - isonormalMultipleIntegral hW q f
          have hae : (fun ω ↦ |X_seq n ω - X_fn ω|) =ᵐ[P] fun ω ↦ ‖D ω‖ := by
            filter_upwards [Lp.coeFn_sub (isonormalMultipleIntegral hW q (g_seq n))
              (isonormalMultipleIntegral hW q f)] with ω hω
            dsimp only [X_seq, X_fn]; rw [Real.norm_eq_abs, hω, Pi.sub_apply]
          rw [integral_congr_ae hae]
          have h1_le_2 : ∫ ω, ‖D ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) := by
            have hD_lp : MemLp (fun ω ↦ ‖D ω‖) 2 P := (Lp.memLp D).norm
            have hvar := variance_nonneg (fun ω ↦ ‖D ω‖) P
            rw [variance_eq_sub hD_lp] at hvar
            have hsq : (∫ ω, ‖D ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖D ω‖ ^ 2 ∂P := by
              have heq : ∫ ω, ((fun ω' ↦ ‖D ω'‖) ^ 2) ω ∂P = ∫ ω, ‖D ω‖ ^ 2 ∂P :=
                integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
              linarith
            exact Real.le_sqrt_of_sq_le hsq
          have hsq_eq : ∫ ω, ‖D ω‖ ^ 2 ∂P = ‖D‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            exact integral_congr_ae (ae_of_all _ fun ω ↦ (real_inner_self_eq_norm_sq _).symm)
          rw [hsq_eq, Real.sqrt_sq (norm_nonneg D)] at h1_le_2
          exact h1_le_2
      exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd ht_l2
    have htY : Tendsto (fun n ↦ ∫ ω, |Y_seq n ω - Y_fn ω| ∂P) atTop (nhds 0) := by
      have hterm_lim : ∀ j ∈ Finset.range (q + 1),
          Tendsto (fun n ↦ ∫ ω, |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
            ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                else inner ℝ (g_seq n) (symTensorDiag q e)) -
             (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))| ∂P) atTop (nhds 0) := by
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hlt : j < q
        · simp only [hlt, ↓reduceDIte]
          let A : Lp ℝ 2 P := (hH_lp j).toLp (fun ω ↦ aeval (W e ω) (hermite j))
          have hcs : ∀ n, ∫ ω, |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
              (Z_seq n ω ⟨j, hlt⟩ - Z ω ⟨j, hlt⟩)| ∂P ≤
              (q.choose j : ℝ) * ‖A‖ *
                ‖isonormalMultipleIntegral hW (q - j)
                    (contractSymTensor he q j hlt.le (g_seq n)) -
                  isonormalMultipleIntegral hW (q - j)
                    (contractSymTensor he q j hlt.le f)‖ := by
            intro n
            let B : Lp ℝ 2 P :=
              isonormalMultipleIntegral hW (q - j)
                (contractSymTensor he q j hlt.le (g_seq n)) -
              isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le f)
            have hae : (fun ω ↦ |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
                  (Z_seq n ω ⟨j, hlt⟩ - Z ω ⟨j, hlt⟩)|) =ᵐ[P]
                fun ω ↦ (q.choose j : ℝ) * (|A ω| * |B ω|) := by
              filter_upwards [(hH_lp j).coeFn_toLp, hZ_seq_ae n ⟨j, hlt⟩,
                Lp.coeFn_sub
                  (isonormalMultipleIntegral hW (q - j)
                    (contractSymTensor he q j hlt.le (g_seq n)))
                  (isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le f))]
                with ω hA hZn hB
              dsimp only [Z, A, B]
              rw [hA, ← hZn, hB, Pi.sub_apply, abs_mul, abs_mul,
                abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
            rw [integral_congr_ae hae, integral_const_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hA_lp : MemLp (fun ω ↦ ‖A ω‖) 2 P := (Lp.memLp A).norm
            have hB_lp : MemLp (fun ω ↦ ‖B ω‖) 2 P := (Lp.memLp B).norm
            let gA : Lp ℝ 2 P := hA_lp.toLp (fun ω ↦ ‖A ω‖)
            let gB : Lp ℝ 2 P := hB_lp.toLp (fun ω ↦ ‖B ω‖)
            have h_in : ∫ ω, |A ω| * |B ω| ∂P = inner ℝ gA gB := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hA_lp.coeFn_toLp, hB_lp.coeFn_toLp] with ω h1 h2
              rw [h1, h2, RCLike.inner_apply', conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs]
            have hgA_norm : ‖gA‖ = ‖A‖ := by
              refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                L2.inner_def, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hA_lp.coeFn_toLp] with ω h1
              rw [h1, RCLike.inner_apply', RCLike.inner_apply', conj_trivial, conj_trivial,
                Real.norm_eq_abs, abs_mul_abs_self]
            have hgB_norm : ‖gB‖ = ‖B‖ := by
              refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                L2.inner_def, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hB_lp.coeFn_toLp] with ω h1
              rw [h1, RCLike.inner_apply', RCLike.inner_apply', conj_trivial, conj_trivial,
                Real.norm_eq_abs, abs_mul_abs_self]
            rw [h_in, ← hgA_norm, ← hgB_norm]
            exact real_inner_le_norm gA gB
          refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hcs ?_
          simpa only [mul_zero] using tendsto_const_nhds.mul (hZ_tend_l2 ⟨j, hlt⟩)
        · have hjq : j = q := by omega
          rw [hjq]
          simp only [lt_self_iff_false, ↓reduceDIte, Nat.choose_self, Nat.cast_one, one_mul]
          have hbd_q : ∀ n, ∫ ω, |aeval (W e ω) (hermite q) *
                (inner ℝ (g_seq n) (symTensorDiag q e) - c_top)| ∂P ≤
              (∫ ω, |aeval (W e ω) (hermite q)| ∂P) *
                (‖g_seq n - f‖ * ‖symTensorDiag q e‖) := fun n ↦ by
            have heq_fn : (fun ω ↦ |aeval (W e ω) (hermite q) *
                  (inner ℝ (g_seq n) (symTensorDiag q e) - c_top)|) =
                fun ω ↦ |aeval (W e ω) (hermite q)| *
                  |inner ℝ (g_seq n) (symTensorDiag q e) - c_top| :=
              funext fun ω ↦ abs_mul _ _
            rw [heq_fn, integral_mul_const]
            refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
            rw [show inner ℝ (g_seq n) (symTensorDiag q e) - c_top =
                inner ℝ (g_seq n - f) (symTensorDiag q e) from (inner_sub_left _ _ _).symm]
            exact abs_real_inner_le_norm _ _
          refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd_q ?_
          have hg_norm : Tendsto (fun n ↦ ‖g_seq n - f‖) atTop (nhds 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
          simpa only [zero_mul, mul_zero] using
            tendsto_const_nhds.mul (hg_norm.mul tendsto_const_nhds)
      have hterm_int : ∀ n, ∀ j ∈ Finset.range (q + 1),
          Integrable (fun ω ↦ |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
            ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                else inner ℝ (g_seq n) (symTensorDiag q e)) -
             (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))|) P := fun n j hj ↦ by
        rw [Finset.mem_range] at hj
        by_cases hlt : j < q
        · simp only [hlt, ↓reduceDIte]
          let B : Lp ℝ 2 P :=
            isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le (g_seq n)) -
            isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le f)
          have hB_ae : (fun ω ↦ Z_seq n ω ⟨j, hlt⟩ - Z ω ⟨j, hlt⟩) =ᵐ[P] ⇑B := by
            filter_upwards [hZ_seq_ae n ⟨j, hlt⟩, Lp.coeFn_sub
              (isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le (g_seq n)))
              (isonormalMultipleIntegral hW (q - j) (contractSymTensor he q j hlt.le f))]
              with ω hZn hB
            dsimp only [Z, B]; rw [← hZn, hB, Pi.sub_apply]
          have hmul_int := ((hH_lp j).integrable_mul ((Lp.memLp B).ae_eq hB_ae.symm)).const_mul
            (q.choose j : ℝ)
          exact (hmul_int.congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.mul_apply]; ring)).abs
        · have hjq : j = q := by omega
          rw [hjq]
          simp only [lt_self_iff_false, ↓reduceDIte, Nat.choose_self, Nat.cast_one, one_mul]
          exact (((hH_lp q).integrable one_le_two).mul_const _).abs
      have hbd : ∀ n, ∫ ω, |Y_seq n ω - Y_fn ω| ∂P ≤
          ∑ j ∈ Finset.range (q + 1), ∫ ω, |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
            ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                else inner ℝ (g_seq n) (symTensorDiag q e)) -
             (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))| ∂P := fun n ↦ by
        have hdiff_le : ∀ ω, |Y_seq n ω - Y_fn ω| ≤
            ∑ j ∈ Finset.range (q + 1), |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
              ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                  else inner ℝ (g_seq n) (symTensorDiag q e)) -
               (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))| := fun ω ↦ by
          dsimp only [Y_seq]
          rw [hY_fn_eq ω, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub]
        have hYn_sub : Integrable (fun ω ↦ |Y_seq n ω - Y_fn ω|) P :=
          ((hYn_int n).sub hY_int).abs
        have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (q + 1),
            |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
              ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                  else inner ℝ (g_seq n) (symTensorDiag q e)) -
               (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))|) P :=
          integrable_finsetSum _ fun j hj ↦ hterm_int n j hj
        calc ∫ ω, |Y_seq n ω - Y_fn ω| ∂P
            ≤ ∫ ω, ∑ j ∈ Finset.range (q + 1),
                |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
                  ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                      else inner ℝ (g_seq n) (symTensorDiag q e)) -
                   (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))| ∂P :=
              integral_mono hYn_sub hsum_int hdiff_le
          _ = ∑ j ∈ Finset.range (q + 1), ∫ ω, |(q.choose j : ℝ) * aeval (W e ω) (hermite j) *
                ((if hj : j < q then Z_seq n ω ⟨j, hj⟩
                    else inner ℝ (g_seq n) (symTensorDiag q e)) -
                 (if hj : j < q then Z ω ⟨j, hj⟩ else c_top))| ∂P :=
              integral_finsetSum _ fun j hj ↦ hterm_int n j hj
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd ?_
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hterm_lim
    exact aeq_zero_of_l1_tendsto hX_int hY_int hXn_int hYn_int heq_seq htX htY
  let F : ℝ × (Fin q → ℝ) → ℝ := fun p ↦
    c_top * aeval p.1 (hermite q) +
      ∑ j : Fin q, (q.choose j.1 : ℝ) * aeval p.1 (hermite j.1) * p.2 j
  have hF_cont : Continuous F := by
    refine Continuous.add (continuous_const.mul ?_) ?_
    · have hq_cont : Continuous fun u : ℝ ↦ aeval u (hermite q) := by
        simpa only [Polynomial.eval_map_algebraMap] using
          ((hermite q).map (algebraMap ℤ ℝ)).continuous
      exact hq_cont.comp continuous_fst
    · refine continuous_finsetSum _ fun j _ ↦ ?_
      have hj_cont : Continuous fun u : ℝ ↦ aeval u (hermite j.1) := by
        simpa only [Polynomial.eval_map_algebraMap] using
          ((hermite j.1).map (algebraMap ℤ ℝ)).continuous
      exact (continuous_const.mul (hj_cont.comp continuous_fst)).mul
        ((continuous_apply j).comp continuous_snd)
  have hY_eq_F : Y_fn = F ∘ fun ω ↦ (W e ω, Z ω) := funext fun _ ↦ rfl
  have hmap_eq : P.map X_fn = ((gaussianReal 0 1).prod (P.map Z)).map F := by
    rw [Measure.map_congr hf_ae_decomp, hY_eq_F,
      ← Measure.map_map hF_cont.measurable ((hW.measurable e).prodMk hZ_meas), hIndep]
  rw [hmap_eq]
  intro S hS_vol
  obtain ⟨T, hST, hTm, hT_vol⟩ := exists_measurable_superset_of_null hS_vol
  refine measure_mono_null hST ?_
  rw [Measure.map_apply hF_cont.measurable hTm,
    Measure.prod_apply_symm (hF_cont.measurable hTm)]
  have hzero : ∀ z : Fin q → ℝ, (gaussianReal 0 1) ((fun u ↦ (u, z)) ⁻¹' (F ⁻¹' T)) = 0 := by
    intro z
    let Q : ℝ[X] :=
      Polynomial.C c_top * (hermite q).map (algebraMap ℤ ℝ) +
        ∑ j : Fin q,
          Polynomial.C ((q.choose j.1 : ℝ) * z j) * (hermite j.1).map (algebraMap ℤ ℝ)
    have hQ_eval : (fun u : ℝ ↦ F (u, z)) = fun u ↦ Q.eval u := funext fun u ↦ by
      simp only [F, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum, Polynomial.eval_map_algebraMap]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hQ_coeff : Q.coeff q = c_top := by
      dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have h_lead : ((hermite q).coeff q : ℝ) = 1 := by
        have h1 : (hermite q).coeff (hermite q).natDegree = (hermite q).leadingCoeff := rfl
        rw [natDegree_hermite] at h1
        rw [h1, leadingCoeff_hermite, Int.cast_one]
      have h_sum : (∑ j : Fin q, Polynomial.C ((q.choose j.1 : ℝ) * z j) *
          (hermite j.1).map (algebraMap ℤ ℝ)).coeff q = 0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        have hdeg : (hermite j.1).natDegree < q := by rw [natDegree_hermite]; exact j.isLt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero, mul_zero]
      rw [show algebraMap ℤ ℝ ((hermite q).coeff q) = ((hermite q).coeff q : ℝ) from rfl,
        h_lead, mul_one, h_sum, add_zero]
    have hdQ_ne : Polynomial.derivative Q ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff (q - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        show q - 1 + 1 = q by omega, hQ_coeff] at hc0
      have hq_ne : ((q - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact hc_top (mul_eq_zero.mp hc0 |>.resolve_right hq_ne)
    have hcrit : {u : ℝ | deriv (fun x ↦ F (x, z)) u = 0}.Finite := by
      rw [hQ_eval]
      have hset : {u : ℝ | deriv (fun x ↦ Q.eval x) u = 0} =
          ((Polynomial.derivative Q).roots.toFinset : Set ℝ) := by
        ext u
        rw [Set.mem_ofPred_eq, Polynomial.deriv, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hdQ_ne, Polynomial.IsRoot]
      rw [hset]
      exact Finset.finite_toSet _
    have hcd : ContDiff ℝ 1 (fun u ↦ F (u, z)) := by
      rw [hQ_eval]
      simp_rw [Polynomial.eval_eq_sum_range]
      exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)
    have hac : (gaussianReal 0 1).map (fun u ↦ F (u, z)) ≪ volume :=
      PaperLib.ProbabilityTheory.absolutelyContinuous_map_of_contDiff_finite_critical hcd hcrit
        (gaussianReal_absolutelyContinuous 0 one_ne_zero)
    have hmeas_Fz : Measurable (fun u ↦ F (u, z)) :=
      hF_cont.measurable.comp (measurable_id.prodMk measurable_const)
    have hval := hac hT_vol
    rwa [Measure.map_apply hmeas_Fz hTm] at hval
  simp_rw [hzero, lintegral_zero]

end ChaosDensity

end ProbabilityTheory
