module

public import PaperLib.Probability.Malliavin.IsonormalChaos.MultipleIntegral

import PaperLib.Probability.Malliavin.HermiteIBP
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import TauCeti.Data.Finsupp.Multiset
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Pullback
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Symmetric Hilbert Basis Bridge and Wiener Chaos Completeness on `σ(W)`

This module connects the coordinate-free multiple Wiener–Itô integral
`ProbabilityTheory.isonormalMultipleIntegral` to orthonormal Hermite basis expansions and proves
the orthogonal Wiener chaos decomposition of `L²(Ω, σ(W), P)` for an arbitrary isonormal
Gaussian process `W : H →ₗ[ℝ] (Ω → ℝ)` over an arbitrary real inner product space `H`:

1. **Orthonormal Hermite basis formula**:
   `ProbabilityTheory.isonormalMultipleIntegral_symHilbertBasis` identifies
   `I_q(symHilbertBasis b q a)` with `√(q!) ∏_{i ∈ supp(a)} H_{a_i}(W(b_i)) / √(a_i!)`
   in `L²(P)`.
2. **Chaos completeness and Parseval**: `ProbabilityTheory.hasSum_isonormalChaosProj` and
   `ProbabilityTheory.hasSum_norm_isonormalChaosProj_sq` show that every `F ∈ L²(P)` that is
   `σ(W)`-measurable modulo `P`-null sets expands unconditionally in `L²(P)` as
   `F = ∑' q, isonormalChaosProj hW q F` with `‖F‖² = ∑' q, ‖isonormalChaosProj hW q F‖²`.

## Main declarations

* `ProbabilityTheory.isonormalMultipleIntegral_symHilbertBasis`.
* `ProbabilityTheory.hasSum_isonormalChaosProj`,
  `ProbabilityTheory.hasSum_norm_isonormalChaosProj_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Orthonormal Basis Identification for Multiple Integrals -/

section BasisIdentification

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma contDiff_eval_linear {ι : Type*} [Fintype ι] (c : ι → ℝ) (p : ℝ[X]) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦ p.eval (∑ i : ι, c i * y i)) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦ ∑ i : ι, c i * y i) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simpa only [Polynomial.eval_add] using ih₁.add ih₂
  | monomial n r => simpa only [Polynomial.eval_monomial] using contDiff_const.mul (hlin.pow n)

private lemma multiCoordPartial_eval_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (c : ι → ℝ) (q : ℕ) (hα : ∑ i : ι, α i = q) (p : ℝ[X]) (x : ι → ℝ) :
    multiCoordPartial α (fun y : ι → ℝ ↦ p.eval (∑ i : ι, c i * y i)) x =
      (∏ i : ι, (c i) ^ (α i)) * (Nat.iterate derivative q p).eval (∑ i : ι, c i * x i) := by
  suffices hgen : ∀ (n : ℕ) (α : ι → ℕ) (hn : ∑ i : ι, α i = n) (p : ℝ[X]) (x : ι → ℝ),
      multiCoordPartial α (fun y : ι → ℝ ↦ p.eval (∑ i : ι, c i * y i)) x =
        (∏ i : ι, (c i) ^ (α i)) * (Nat.iterate derivative n p).eval (∑ i : ι, c i * x i) from
    hgen q α hα p x
  intro n
  induction n with
  | zero =>
    intro α hα0 p x
    have h0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
      hα0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    subst h0; simp [multiCoordPartial_zero]
  | succ n ih =>
    intro α hαs p x
    have hpos : ∃ i : ι, 0 < α i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : ι, α i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hpos
    let β := Function.update α i (α i - 1)
    have hα_eq : α = Function.update β i (β i + 1) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [β]; omega
      · simp [β, Function.update_of_ne hj]
    have hβ_sum : ∑ j : ι, β j = n := by
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
      have her : ∑ j ∈ Finset.univ.erase i, β j = ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have hαi : α i - 1 + 1 = α i := Nat.sub_add_cancel hi
      have hb_eq : β i = α i - 1 := Function.update_self i (α i - 1) α
      rw [← her] at h1
      rw [hb_eq] at h2
      omega
    have hcd : ContDiff ℝ ((∑ j : ι, β j + 1 : ℕ))
        (fun y : ι → ℝ ↦ p.eval (∑ j : ι, c j * y j)) :=
      (contDiff_eval_linear c p).of_le (by exact_mod_cast le_top)
    have hpart : multiCoordPartial α (fun y : ι → ℝ ↦ p.eval (∑ j : ι, c j * y j)) x =
        coordPartial i (multiCoordPartial β (fun y : ι → ℝ ↦ p.eval (∑ j : ι, c j * y j))) x := by
      conv_lhs => rw [hα_eq]
      exact congrFun (multiCoordPartial_update_succ β i hcd) x
    have hbeta_fn : multiCoordPartial β (fun y : ι → ℝ ↦ p.eval (∑ j : ι, c j * y j)) =
        fun y ↦ (∏ j : ι, c j ^ β j) *
          (Nat.iterate derivative n p).eval (∑ j : ι, c j * y j) :=
      funext fun y ↦ ih β hβ_sum p y
    rw [hpart, hbeta_fn, coordPartial_eq_deriv_update]
    have hd1 : HasDerivAt (fun t : ℝ ↦ ∑ j : ι, c j * Function.update x i t j) (c i) (x i) := by
      have hsum : (fun t : ℝ ↦ ∑ j : ι, c j * Function.update x i t j) =
          fun t ↦ c i * t + ∑ j ∈ Finset.univ.erase i, c j * x j := by
        ext t; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum]
      simpa using ((hasDerivAt_id (x i)).const_mul (c i)).add_const
        (∑ j ∈ Finset.univ.erase i, c j * x j)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ (∏ j : ι, c j ^ β j) *
          (Nat.iterate derivative n p).eval (∑ j : ι, c j * Function.update x i t j))
        ((∏ j : ι, c j ^ β j) *
          ((Nat.iterate derivative n p).derivative.eval (∑ j : ι, c j * x j) * c i)) (x i) := by
      have hcomp := ((Nat.iterate derivative n p).hasDerivAt
        (∑ j : ι, c j * Function.update x i (x i) j)).comp (x i) hd1
      simp only [Function.update_eq_self] at hcomp
      exact hcomp.const_mul (∏ j : ι, c j ^ β j)
    have hd2' := hd2.deriv
    change deriv (fun t : ℝ ↦ (∏ j : ι, c j ^ β j) *
        (Nat.iterate derivative n p).eval (∑ j : ι, c j * Function.update x i t j))
        (x i) = _ at hd2'
    rw [hd2']
    have hprod_eq : c i * ∏ j : ι, c j ^ β j = ∏ j : ι, c j ^ α j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ c j ^ β j) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ c j ^ α j) (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, c j ^ β j =
          ∏ j ∈ Finset.univ.erase i, c j ^ α j :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [show β j = α j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      rw [hrest, ← mul_assoc]; congr 1; simp only [β, Function.update_self]
      rw [← pow_succ', Nat.sub_add_cancel hi]
    rw [Function.iterate_succ_apply']
    calc (∏ j : ι, c j ^ β j) * ((derivative ((⇑derivative)^[n] p)).eval (∑ j : ι, c j * x j) * c i)
        = (c i * ∏ j : ι, c j ^ β j) *
            (derivative ((⇑derivative)^[n] p)).eval (∑ j : ι, c j * x j) := by ring
      _ = (∏ j : ι, c j ^ α j) *
            (derivative ((⇑derivative)^[n] p)).eval (∑ j : ι, c j * x j) := by
          rw [hprod_eq]

private lemma abs_eval_linear_le_exp_euclideanNorm {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (p : ℝ[X]) :
    ∃ C ≥ 0, ∀ x : ι → ℝ,
      |p.eval (∑ i : ι, c i * x i)| ≤ C * Real.exp (C * Real.sqrt (∑ i : ι, (x i) ^ 2)) := by
  let c_lp : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  let N : ℝ := ‖c_lp‖
  let K : ℝ := ∑ k ∈ p.support, |p.coeff k| * N ^ k * (k.factorial : ℝ)
  let C : ℝ := max 1 K
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun x ↦ ?_⟩
  let x_lp : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hx_norm : ‖x_lp‖ = Real.sqrt (∑ i : ι, (x i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; refine congrArg Real.sqrt ?_
    exact Finset.sum_congr rfl fun i _ ↦ by simp [x_lp, Real.norm_eq_abs, sq_abs]
  have hlin : |∑ i : ι, c i * x i| ≤ N * Real.sqrt (∑ i : ι, (x i) ^ 2) := by
    have hin := abs_real_inner_le_norm c_lp x_lp
    have heq : inner ℝ c_lp x_lp = ∑ i : ι, c i * x i := by
      simp [PiLp.inner_apply, c_lp, x_lp, RCLike.inner_apply, mul_comm]
    rwa [heq, hx_norm] at hin
  let u : ℝ := Real.sqrt (∑ i : ι, (x i) ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  rw [Polynomial.eval_eq_sum]
  calc |p.sum fun e a ↦ a * (∑ i : ι, c i * x i) ^ e|
      ≤ ∑ k ∈ p.support, |p.coeff k * (∑ i : ι, c i * x i) ^ k| := by
        simpa only [Polynomial.sum_def] using Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ p.support, |p.coeff k| * |∑ i : ι, c i * x i| ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_pow]
    _ ≤ ∑ k ∈ p.support, |p.coeff k| * (N * u) ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hlin k) (abs_nonneg _)
    _ ≤ ∑ k ∈ p.support, |p.coeff k| * N ^ k * (k.factorial : ℝ) * Real.exp u := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hexp : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
          have h1 := Real.pow_div_factorial_le_exp u hu0 k
          rwa [div_le_iff₀ hfac, mul_comm] at h1
        rw [mul_pow, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← mul_assoc]
        have hN0 : 0 ≤ N := norm_nonneg _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hexp (pow_nonneg hN0 k)
    _ = K * Real.exp (1 * u) := by rw [← Finset.sum_mul, one_mul]
    _ ≤ C * Real.exp (C * u) :=
        mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC1 hu0))
          (Real.exp_nonneg _) hC0

private lemma iterate_derivative_comp_const_mul_X (r : ℝ) (p : ℝ[X]) (k : ℕ) :
    Nat.iterate derivative k (p.comp (Polynomial.C r * Polynomial.X)) =
      Polynomial.C (r ^ k) * (Nat.iterate derivative k p).comp (Polynomial.C r * Polynomial.X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one,
      Function.iterate_succ_apply', pow_succ]
    simp only [map_mul]; ring

private lemma iterate_derivative_map_intReal (p : ℤ[X]) (k : ℕ) :
    Nat.iterate derivative k (p.map (algebraMap ℤ ℝ)) =
      (Nat.iterate derivative k p).map (algebraMap ℤ ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_map, Function.iterate_succ_apply']

private lemma isonormalMultipleIntegral_symTensorPure_orthonormal
    (hW : IsIsonormalProcess W P) {κ : Type*} [Fintype κ] {e : κ → H} (he : Orthonormal ℝ e)
    (q : ℕ) (a : κ → ℕ) (ha : ∑ i : κ, a i = q) (tuple : Fin q → κ)
    (htuple : ∑ j : Fin q, Finsupp.single (tuple j) 1 = Finsupp.equivFunOnFinite.symm a) :
    let hX := hW.hasLaw_pi_of_orthonormal he
    let hX_meas : Measurable (fun ω i ↦ W (e i) ω) :=
      measurable_pi_iff.mpr fun i ↦ hW.measurable (e i)
    let T : SymHilbertTensorPow H q :=
      Real.sqrt ((q.factorial : ℝ) / ∏ i : κ, ((a i).factorial : ℝ)) •
        symTensorPure q (fun j ↦ e (tuple j))
    isonormalMultipleIntegral hW q T =
      Real.sqrt (q.factorial : ℝ) • HasLaw.gaussianVectorHermite hX hX_meas a := by
  classical
  have := hW.isProbabilityMeasure
  intro hX hX_meas T
  let V : Lp ℝ 2 P := HasLaw.gaussianVectorHermite hX hX_meas a
  have hnorm_V : ‖V‖ = 1 := (hX.orthonormal_gaussianVectorHermite hX_meas).norm_eq_one a
  have hT_norm : ‖T‖ = 1 := by
    let E := Submodule.span ℝ (Set.range e)
    have hfin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    let e_E : κ → E := fun i ↦ ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩
    have he_E : Orthonormal ℝ e_E := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [e_E, Submodule.coe_inner] using orthonormal_iff_ite.mp he i j
    let b_E : HilbertBasis κ ℝ E := HilbertBasis.mk he_E (by
      rintro ⟨x, hx⟩ _
      refine Submodule.le_topologicalClosure _ ?_
      refine Submodule.span_induction (fun y hy ↦ ?_) (Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv)
        (fun r _ _ hu ↦ Submodule.smul_mem _ r hu) hx
      rcases hy with ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩)
    let a' : {a' : κ →₀ ℕ // a'.sum (fun _ n ↦ n) = q} :=
      ⟨Finsupp.equivFunOnFinite.symm a, by
        rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm a) (fun _ n ↦ n) (fun _ ↦ rfl)]
        simpa using ha⟩
    let T_E : SymHilbertTensorPow E q := symHilbertBasis b_E q a'
    have hTE_norm : ‖T_E‖ = 1 := (symHilbertBasis b_E q).orthonormal.norm_eq_one a'
    have hprod_eq : (∏ i ∈ a'.1.support, ((a'.1 i).factorial : ℝ)) =
        ∏ i : κ, ((a i).factorial : ℝ) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have ha'0 : a'.1 i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      simp [ha'0]
    have hTE_eq : T_E =
        Real.sqrt ((q.factorial : ℝ) / ∏ i : κ, ((a i).factorial : ℝ)) •
          symTensorPure q (fun j ↦ e_E (tuple j)) := by
      dsimp only [T_E]
      rw [symHilbertBasis_apply b_E q a' tuple htuple, hprod_eq]
      congr 2; ext j; simp [b_E]
    have hinner_eq : inner ℝ T T = inner ℝ T_E T_E := by
      have hpure_H := symTensorPure_eq_sum_diag q (fun j ↦ e (tuple j))
      have hpure_E := symTensorPure_eq_sum_diag q (fun j ↦ e_E (tuple j))
      have hdiag_in : ∀ S S' : Finset (Fin q),
          inner ℝ (symTensorDiag q (∑ j ∈ S, e (tuple j)))
            (symTensorDiag q (∑ j ∈ S', e (tuple j))) =
          inner ℝ (symTensorDiag q (∑ j ∈ S, e_E (tuple j)))
            (symTensorDiag q (∑ j ∈ S', e_E (tuple j))) := fun S S' ↦ by
        rw [inner_symTensorDiag, inner_symTensorDiag]; congr 1
        simp [e_E, Submodule.coe_inner]
      dsimp only [T]
      rw [hTE_eq, hpure_H, hpure_E, smul_smul, smul_smul,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      congr 1; congr 1
      rw [sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_left, inner_sum, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, hdiag_in S S']
    have hnorm_sq : ‖T‖ ^ 2 = ‖T_E‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner_eq]
    nlinarith [norm_nonneg T, hTE_norm]
  have hpair_diag : ∀ c : κ → ℝ,
      let h : H := ∑ i : κ, c i • e i
      inner ℝ V (isonormalMultipleIntegral hW q (symTensorDiag q h)) =
        Real.sqrt (q.factorial : ℝ) * inner ℝ T (symTensorDiag q h) := by
    intro c h
    have hinner_T : inner ℝ T (symTensorDiag q h) =
        Real.sqrt ((q.factorial : ℝ) / ∏ i : κ, ((a i).factorial : ℝ)) *
          ∏ i : κ, (c i) ^ (a i) := by
      dsimp only [T]
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]
      change _ * inner ℝ (symTensorPure q (fun j ↦ e (tuple j))) (symTensorDiag q h) = _
      rw [inner_symTensorPure_diag]
      congr 1
      have hin_c : ∀ j : Fin q, inner ℝ (e (tuple j)) h = c (tuple j) := fun j ↦ by
        dsimp only [h]; rw [inner_sum, Finset.sum_eq_single (tuple j)]
        · rw [real_inner_smul_right, orthonormal_iff_ite.mp he _ _, ite_eq_left rfl, mul_one]
        · intro i _ hij
          rw [real_inner_smul_right, orthonormal_iff_ite.mp he _ _, ite_eq_right hij.symm, mul_zero]
        · intro hi; exact False.elim (hi (Finset.mem_univ _))
      simp_rw [hin_c]
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := tuple) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ c (tuple j))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hfib : (∏ j ∈ Finset.univ with tuple j = i, c (tuple j)) =
          ∏ _ ∈ Finset.univ.filter (fun j ↦ tuple j = i), c i :=
        Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [hfib, Finset.prod_const]; congr 1
      have hc_eq := congrArg (fun f : κ →₀ ℕ ↦ f i) htuple
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hc_eq
      rw [Finset.card_filter]
      exact hc_eq
    by_cases hc : c = 0
    · subst hc
      have hh0 : h = 0 := by simp [h]
      have hin0 := hinner_T
      rw [hh0] at hin0
      rw [hh0, hin0]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have ha0 : a = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
          ha ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        subst ha0
        have hV1 : ⇑V =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          filter_upwards [HasLaw.coeFn_gaussianVectorHermite hX hX_meas 0] with ω hω
          dsimp only [V]
          rw [hω]; simp
        rw [L2.inner_def]
        have hint1 : ∫ ω, inner ℝ (V ω)
            ((isonormalMultipleIntegral hW 0 (symTensorDiag 0 0)) ω) ∂P = 1 := by
          have hae : (fun ω ↦ inner ℝ (V ω)
              ((isonormalMultipleIntegral hW 0 (symTensorDiag 0 0)) ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
            rw [isonormalMultipleIntegral_zero_symTensorDiag]
            filter_upwards [hV1, Lp.coeFn_const 2 P (1 : ℝ)] with ω hω₁ hω₂
            rw [hω₁, hω₂]; simp
          rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
        rw [hint1]; simp
      · have hdiag0 : symTensorDiag q (0 : H) = 0 := by
          rw [← norm_eq_zero, norm_symTensorDiag, norm_zero, zero_pow hq.ne']
        have hne : ∃ i : κ, 0 < a i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : κ, a i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
          omega
        obtain ⟨i, hi⟩ := hne
        have hprod0 : ∏ j : κ, (0 : ℝ) ^ a j = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi.ne')
        simp [hdiag0, hprod0]
    · let c_lp : EuclideanSpace ℝ κ := WithLp.toLp 2 c
      let r : ℝ := ‖c_lp‖
      have hr0 : r ≠ 0 := by
        intro hr
        apply hc; ext i
        have h0 : c_lp = 0 := norm_eq_zero.mp hr
        exact congrFun (congrArg WithLp.ofLp h0) i
      let p_pol : ℝ[X] :=
        Polynomial.C (r ^ q) * ((hermite q).map (algebraMap ℤ ℝ)).comp (Polynomial.C r⁻¹ * X)
      let f_c : (κ → ℝ) → ℝ := fun y ↦ p_pol.eval (∑ i : κ, c i * y i)
      have hn_eq : ‖h‖ = r := by
        dsimp only [r, c_lp]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [h]
        rw [sum_inner]
        have hinner : ∑ i : κ, inner ℝ (c i • e i) (∑ j : κ, c j • e j) = ∑ i : κ, c i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i i,
              ite_eq_left rfl, mul_one, sq]
          · intro j _ hji
            rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i j,
              ite_eq_right hji.symm, mul_zero, mul_zero]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        rw [hinner, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
      have hf_c_eq : ∀ ω : Ω, ‖h‖ ^ q * aeval (W (‖h‖⁻¹ • h) ω) (hermite q) =
          f_c (fun i ↦ W (e i) ω) := fun ω ↦ by
        have hW_sum : W h ω = ∑ i : κ, c i * W (e i) ω := by
          simp [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [f_c, p_pol]
        rw [hn_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map_algebraMap,
          W.map_smul, Pi.smul_apply, smul_eq_mul, hW_sum]
      have hcd_all : ContDiff ℝ (⊤ : ℕ∞) f_c := contDiff_eval_linear c p_pol
      have hcd_sum : ContDiff ℝ ((∑ i : κ, a i : ℕ)) f_c :=
        hcd_all.of_le (by exact_mod_cast le_top)
      have hgrow : ∀ η : κ → ℕ, (∀ i, η i ≤ a i) → ∃ C ≥ 0, ∀ x : κ → ℝ,
          |multiCoordPartial η f_c x| ≤ C * Real.exp (C * Real.sqrt (∑ i : κ, (x i) ^ 2)) := by
        intro η _
        let m : ℕ := ∑ i : κ, η i
        have hfun : multiCoordPartial η f_c =
            fun x ↦ (((∏ i : κ, c i ^ η i) • Nat.iterate derivative m p_pol).eval
              (∑ i : κ, c i * x i)) := funext fun x ↦ by
          rw [multiCoordPartial_eval_linear η c m rfl p_pol x, Polynomial.eval_smul, smul_eq_mul]
        rw [hfun]
        exact abs_eval_linear_le_exp_euclideanNorm c _
      obtain ⟨C₀, _, hC₀_bd⟩ := hgrow 0 (fun _ ↦ Nat.zero_le _)
      have hf_c_lp : MemLp f_c 2 γ[κ] := by
        refine memLp_two_pi_gaussianReal_of_exp_euclideanNorm (C := C₀)
          (hcd_all.continuous.aestronglyMeasurable) fun x ↦ ?_
        simpa [multiCoordPartial_zero] using hC₀_bd x
      have hiso_eq : hX.gaussianVectorL2Isometry hX_meas (hf_c_lp.toLp f_c) =
          isonormalMultipleIntegral hW q (symTensorDiag q h) := by
        apply Lp.ext
        filter_upwards [HasLaw.coeFn_gaussianVectorL2Isometry hX hX_meas (hf_c_lp.toLp f_c),
          (hX.measurePreserving hX_meas).quasiMeasurePreserving.ae_eq_comp hf_c_lp.coeFn_toLp,
          coeFn_isonormalMultipleIntegral_symTensorDiag hW q h] with ω h₁ h₂ h₃
        dsimp only [Function.comp_def] at h₂
        rw [h₁, h₂, ← hf_c_eq ω]; exact h₃.symm
      have hrepr : inner ℝ V (isonormalMultipleIntegral hW q (symTensorDiag q h)) =
          (TauCeti.gaussianHermitePiBasis ℝ κ).repr (hf_c_lp.toLp f_c) a := by
        rw [← hiso_eq]
        dsimp only [V]
        rw [← HasLaw.gaussianVectorL2Isometry_gaussianHermitePiBasis hX hX_meas a,
          (hX.gaussianVectorL2Isometry hX_meas).inner_map_map, HilbertBasis.repr_apply_apply]
      rw [hrepr,
        gaussianHermitePiBasis_repr_toLp_eq_integral_multiCoordPartial a hcd_sum hgrow hf_c_lp]
      have hderiv_q : Nat.iterate derivative q p_pol = Polynomial.C (q.factorial : ℝ) := by
        dsimp only [p_pol]
        have hderiv_cmul : ∀ k : ℕ, Nat.iterate derivative k
            (Polynomial.C (r ^ q) *
              ((hermite q).map (algebraMap ℤ ℝ)).comp (Polynomial.C r⁻¹ * X)) =
            Polynomial.C (r ^ q) * Nat.iterate derivative k
              (((hermite q).map (algebraMap ℤ ℝ)).comp (Polynomial.C r⁻¹ * X)) := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => rw [Function.iterate_succ_apply', ihk, derivative_C_mul,
              Function.iterate_succ_apply']
        rw [hderiv_cmul q, iterate_derivative_comp_const_mul_X, iterate_derivative_map_intReal,
          iterate_derivative_hermite q q, Nat.descFactorial_self, Nat.sub_self, hermite_zero]
        have hq_poly : (q.factorial • (Polynomial.C 1 : ℤ[X])).map (algebraMap ℤ ℝ) =
            Polynomial.C (q.factorial : ℝ) := by
          simp [nsmul_eq_mul]
        rw [hq_poly, Polynomial.C_comp]
        simp only [← Polynomial.C_mul]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, one_mul]
      have hmulti_eq : ∀ x : κ → ℝ,
          multiCoordPartial a f_c x = (q.factorial : ℝ) * ∏ i : κ, c i ^ a i := fun x ↦ by
        rw [show f_c = fun y ↦ p_pol.eval (∑ i : κ, c i * y i) from rfl,
          multiCoordPartial_eval_linear a c q ha p_pol x, hderiv_q, Polynomial.eval_C, mul_comm]
      simp_rw [hmulti_eq]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hinner_T]
      have hq0 : (0 : ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have hp0 : 0 < ∏ i : κ, ((a i).factorial : ℝ) :=
        Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Real.sqrt_div hq0.le]
      field_simp [hq0.ne', hp0.ne']
      rw [Real.sq_sqrt hq0.le, mul_comm]
  have hpair_T : inner ℝ V (isonormalMultipleIntegral hW q T) = Real.sqrt (q.factorial : ℝ) := by
    let c₀ : ℝ :=
      Real.sqrt ((q.factorial : ℝ) / ∏ i : κ, ((a i).factorial : ℝ)) * (q.factorial : ℝ)⁻¹
    have hT_eq : T = c₀ •
        ∑ S : Finset (Fin q), ((-1 : ℝ) ^ (q - S.card)) •
          symTensorDiag q (∑ j ∈ S, e (tuple j)) := by
      dsimp only [T, c₀]; rw [symTensorPure_eq_sum_diag, smul_smul]
    have hpair_sum : inner ℝ V (isonormalMultipleIntegral hW q T) =
        Real.sqrt (q.factorial : ℝ) * inner ℝ T T := by
      calc inner ℝ V (isonormalMultipleIntegral hW q T)
          = inner ℝ V (isonormalMultipleIntegral hW q
              (c₀ • ∑ S : Finset (Fin q), ((-1 : ℝ) ^ (q - S.card)) •
                symTensorDiag q (∑ j ∈ S, e (tuple j)))) := by rw [hT_eq]
        _ = c₀ * ∑ S : Finset (Fin q), (-1 : ℝ) ^ (q - S.card) *
              inner ℝ V (isonormalMultipleIntegral hW q
                (symTensorDiag q (∑ j ∈ S, e (tuple j)))) := by
            simp only [map_smul, map_sum, inner_smul_right, inner_sum]
        _ = c₀ * ∑ S : Finset (Fin q), (-1 : ℝ) ^ (q - S.card) *
              (Real.sqrt (q.factorial : ℝ) *
                inner ℝ T (symTensorDiag q (∑ j ∈ S, e (tuple j)))) := by
            congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 1
            let c_S : κ → ℝ := fun i ↦
              ((Finset.univ.filter fun j : Fin q ↦ j ∈ S ∧ tuple j = i).card : ℝ)
            have hS_eq : (∑ j ∈ S, e (tuple j)) = ∑ i : κ, c_S i • e i := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
                (g := tuple) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ e (tuple j))]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hfib : (∑ j ∈ S with tuple j = i, e (tuple j)) =
                  ∑ _ ∈ Finset.univ.filter (fun j : Fin q ↦ j ∈ S ∧ tuple j = i), e i := by
                refine Finset.sum_congr (by ext j; simp [and_comm]) fun j hj ↦ ?_
                rw [(Finset.mem_filter.mp hj).2.2]
              rw [hfib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
            rw [hS_eq]; exact hpair_diag c_S
        _ = Real.sqrt (q.factorial : ℝ) * inner ℝ T T := by
            conv_rhs => rhs; rhs; rw [hT_eq]
            simp only [inner_smul_right, inner_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_; ring
    rw [hpair_sum, real_inner_self_eq_norm_sq, hT_norm, one_pow, mul_one]
  have hdiff_sq : ‖isonormalMultipleIntegral hW q T - Real.sqrt (q.factorial : ℝ) • V‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_isonormalMultipleIntegral, hT_norm, mul_one,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_V, mul_one,
      real_inner_smul_right, real_inner_comm, hpair_T]
    linarith [Real.sq_sqrt (Nat.cast_nonneg q.factorial : 0 ≤ (q.factorial : ℝ))]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Explicit Hermite product formula for
`isonormalMultipleIntegral hW q (symHilbertBasis b q a)`. -/
theorem isonormalMultipleIntegral_symHilbertBasis {ι : Type*} (hW : IsIsonormalProcess W P)
    (b : HilbertBasis ι ℝ H) (q : ℕ) (a : {a : ι →₀ ℕ // a.sum (fun _ n ↦ n) = q}) :
    ⇑(isonormalMultipleIntegral hW q (symHilbertBasis b q a)) =ᵐ[P] fun ω ↦
      Real.sqrt (q.factorial : ℝ) *
        ∏ i ∈ a.1.support,
          aeval (W (b i) ω) (hermite (a.1 i)) / Real.sqrt (((a.1 i).factorial : ℝ)) := by
  classical
  let κ := a.1.support
  let e : κ → H := fun i ↦ b i.1
  have he : Orthonormal ℝ e := b.orthonormal.comp Subtype.val Subtype.val_injective
  let a_fin : κ → ℕ := fun i ↦ a.1 i.1
  have ha_fin : ∑ i : κ, a_fin i = q := by
    rw [Finset.sum_coe_sort a.1.support (fun i ↦ a.1 i)]
    exact a.2
  have hex_κ : (Finsupp.equivFunOnFinite.symm a_fin).sum (fun _ n ↦ n) = q := by
    rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm a_fin) (fun _ n ↦ n) (fun _ ↦ rfl)]
    simpa using ha_fin
  obtain ⟨tuple, htuple⟩ :=
    (Finsupp.exists_sum_single_eq_iff (Finsupp.equivFunOnFinite.symm a_fin)).mpr hex_κ
  let tuple_ι : Fin q → ι := fun j ↦ (tuple j).1
  have htuple_ι : ∑ j : Fin q, Finsupp.single (tuple_ι j) 1 = a.1 := by
    ext i
    by_cases hi : i ∈ a.1.support
    · have hc := congrArg (fun f : κ →₀ ℕ ↦ f ⟨i, hi⟩) htuple
      simpa [tuple_ι, Finsupp.finsetSum_apply, Finset.sum_apply, Finsupp.single_apply,
        Subtype.ext_iff, a_fin] using hc
    · have h0 : a.1 i = 0 := Finsupp.notMem_support_iff.mp hi
      have hne : ∀ j : Fin q, tuple_ι j ≠ i := fun j heq ↦ hi (heq ▸ (tuple j).2)
      simp [Finsupp.finsetSum_apply, hne, h0]
  have hprod_fact : (∏ i : κ, ((a_fin i).factorial : ℝ)) =
      ∏ i ∈ a.1.support, ((a.1 i).factorial : ℝ) :=
    Finset.prod_coe_sort a.1.support fun i ↦ ((a.1 i).factorial : ℝ)
  have hbasis_eq : symHilbertBasis b q a =
      Real.sqrt ((q.factorial : ℝ) / ∏ i : κ, ((a_fin i).factorial : ℝ)) •
        symTensorPure q (fun j ↦ e (tuple j)) :=
    (symHilbertBasis_apply b q a tuple_ι htuple_ι).trans (by rw [hprod_fact])
  have hmain :=
    isonormalMultipleIntegral_symTensorPure_orthonormal hW he q a_fin ha_fin tuple htuple
  rw [hbasis_eq, hmain]
  let hX := hW.hasLaw_pi_of_orthonormal he
  let hX_meas : Measurable (fun ω i ↦ W (e i) ω) :=
    measurable_pi_iff.mpr fun i ↦ hW.measurable (e i)
  filter_upwards
    [Lp.coeFn_smul (Real.sqrt (q.factorial : ℝ)) (hX.gaussianVectorHermite hX_meas a_fin),
      HasLaw.coeFn_gaussianVectorHermite hX hX_meas a_fin] with ω hω₁ hω₂
  rw [hω₁, Pi.smul_apply, smul_eq_mul, hω₂]
  congr 1
  dsimp only [e, a_fin]
  exact Finset.prod_coe_sort a.1.support fun i ↦
    aeval (W (b i) ω) (hermite (a.1 i)) / Real.sqrt (((a.1 i).factorial : ℝ))

end BasisIdentification

/-! ### 2. Chaos Completeness and Parseval Identity on `σ(W)` -/

section Completeness

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma mem_closure_iSup_chaos_of_aestronglyMeasurable (hW : IsIsonormalProcess W P)
    (F : Lp ℝ 2 P) (hF : AEStronglyMeasurable[isonormalSigma W] F P) :
    F ∈ (⨆ q : ℕ, isonormalChaosSubmodule hW q).topologicalClosure := by
  classical
  have := hW.isProbabilityMeasure
  let M : Submodule ℝ (Lp ℝ 2 P) := (⨆ q : ℕ, isonormalChaosSubmodule hW q).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℝ 2 P)) := Submodule.isClosed_topologicalClosure _
  let 𝒞 : Set (Set Ω) :=
    {A : Set Ω | ∃ (n : ℕ) (h : Fin n → H) (S : Set (Fin n → ℝ)),
      MeasurableSet S ∧ A = (fun ω i ↦ W (h i) ω) ⁻¹' S}
  have hgen : isonormalSigma W = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · rw [isonormalSigma_le_iff]
      intro h₀
      rw [MeasurableSpace.comap_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨B, hB, rfl⟩
      refine ⟨1, (fun _ ↦ h₀), (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' B,
        hB.preimage (continuous_apply 0).measurable, ?_⟩
      ext ω; rfl
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, h, S, hS, rfl⟩
      have hm : @Measurable Ω (Fin n → ℝ) (isonormalSigma W) inferInstance
          (fun ω (i : Fin n) ↦ W (h i) ω) :=
        (@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ) (isonormalSigma W) _).mpr fun i ↦
          (@measurable_iff_comap_le Ω ℝ (isonormalSigma W) inferInstance _).mpr
            (comap_le_isonormalSigma W (h i))
      exact hS.preimage hm
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨n₁, h₁, S₁, hS₁, rfl⟩ _ ⟨n₂, h₂, S₂, hS₂, rfl⟩ _
    let h : Fin (n₁ + n₂) → H := Fin.append h₁ h₂
    let p₁ : (Fin (n₁ + n₂) → ℝ) → (Fin n₁ → ℝ) := fun x i ↦ x (Fin.castAdd n₂ i)
    let p₂ : (Fin (n₁ + n₂) → ℝ) → (Fin n₂ → ℝ) := fun x j ↦ x (Fin.natAdd n₁ j)
    refine ⟨n₁ + n₂, h, (p₁ ⁻¹' S₁) ∩ (p₂ ⁻¹' S₂),
      (hS₁.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)).inter
        (hS₂.preimage (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)), ?_⟩
    ext ω; simp [h, p₁, p₂, Fin.append_left, Fin.append_right]
  have hbasic : ∀ A : Set Ω, A ∈ 𝒞 → ∀ hA : MeasurableSet A,
      indicatorConstLp 2 hA (measure_ne_top P A) (1 : ℝ) ∈ M := by
    rintro _ ⟨n, h, S, hS, rfl⟩ hA
    let E := Submodule.span ℝ (Set.range h)
    have hfin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
    let b_E := stdOrthonormalBasis ℝ E
    let d := Module.finrank ℝ E
    let e : Fin d → H := fun k ↦ (b_E k : H)
    have he : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [e, Submodule.coe_inner] using orthonormal_iff_ite.mp b_E.orthonormal i j
    let c : Fin n → Fin d → ℝ := fun i k ↦ (b_E.repr ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩) k
    have hc_eq : ∀ i : Fin n, h i = ∑ k : Fin d, c i k • e k := fun i ↦ by
      have hsum := b_E.sum_repr ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩
      simpa [e, c] using congrArg Subtype.val hsum.symm
    let T_lin : (Fin d → ℝ) → (Fin n → ℝ) := fun y i ↦ ∑ k : Fin d, c i k * y k
    have hT_meas : Measurable T_lin := by fun_prop
    have hA_eq : (fun ω i ↦ W (h i) ω) ⁻¹' S = (fun ω k ↦ W (e k) ω) ⁻¹' (T_lin ⁻¹' S) := by
      ext ω; simp only [mem_preimage]
      refine iff_of_eq (congrArg (· ∈ S) ?_)
      ext i; simp [hc_eq i, T_lin, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let S' : Set (Fin d → ℝ) := T_lin ⁻¹' S
    have hS' : MeasurableSet S' := hS.preimage hT_meas
    let g : Lp ℝ 2 γ[Fin d] := indicatorConstLp 2 hS' (measure_ne_top _ S') (1 : ℝ)
    let hX := hW.hasLaw_pi_of_orthonormal he
    let hX_meas : Measurable (fun ω k ↦ W (e k) ω) :=
      measurable_pi_iff.mpr fun k ↦ hW.measurable (e k)
    have hpull_eq : hX.gaussianVectorL2Isometry hX_meas g =
        indicatorConstLp 2 hA (measure_ne_top P _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [HasLaw.coeFn_gaussianVectorL2Isometry hX hX_meas g,
        (hX.measurePreserving hX_meas).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := γ[Fin d]) (s := S') (hs := hS')
            (hμs := measure_ne_top _ S') (c := (1 : ℝ))),
        indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P)
          (s := (fun ω i ↦ W (h i) ω) ⁻¹' S) (hs := hA) (hμs := measure_ne_top P _)
          (c := (1 : ℝ))]
        with ω h₁ h₂ h₃
      dsimp only [Function.comp_def, g] at h₁ h₂
      rw [h₁, h₂, h₃, Set.indicator_apply, Set.indicator_apply]
      have hmem : (fun k ↦ W (e k) ω) ∈ S' ↔ ω ∈ (fun ω i ↦ W (h i) ω) ⁻¹' S := by
        rw [hA_eq]; rfl
      simp [hmem]
    rw [← hpull_eq]
    have hsum_gh := hX.hasSum_gaussianVectorHermite hX_meas g
    rw [HasSum, SummationFilter.unconditional_filter] at hsum_gh
    refine hM_closed.mem_of_tendsto hsum_gh ?_
    refine Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem M fun a _ ↦ ?_
    refine Submodule.smul_mem M _ ?_
    let q_a : ℕ := ∑ k : Fin d, a k
    have hq_pos : 0 < Real.sqrt (q_a.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q_a))
    have hex : (Finsupp.equivFunOnFinite.symm a).sum (fun _ m ↦ m) = q_a := by
      rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm a) (fun _ m ↦ m) (fun _ ↦ rfl)]
      simp [q_a]
    obtain ⟨tuple, htuple⟩ :=
      (Finsupp.exists_sum_single_eq_iff (Finsupp.equivFunOnFinite.symm a)).mpr hex
    have hT := isonormalMultipleIntegral_symTensorPure_orthonormal hW he q_a a rfl tuple htuple
    let T : SymHilbertTensorPow H q_a :=
      Real.sqrt ((q_a.factorial : ℝ) / ∏ k : Fin d, ((a k).factorial : ℝ)) •
        symTensorPure q_a (fun j ↦ e (tuple j))
    have hherm_mem : hX.gaussianVectorHermite hX_meas a ∈ isonormalChaosSubmodule hW q_a := by
      rw [mem_isonormalChaosSubmodule_iff]
      refine ⟨(Real.sqrt (q_a.factorial : ℝ))⁻¹ • T, ?_⟩
      rw [map_smul, hT, smul_smul, inv_mul_cancel₀ hq_pos.ne', one_smul]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem q_a hherm_mem)
  have hset : ∀ (A : Set Ω) (hAm : MeasurableSet[isonormalSigma W] A),
      indicatorConstLp 2 (isonormalSigma_le hW A hAm) (measure_ne_top P A) (1 : ℝ) ∈ M := by
    refine @MeasurableSpace.induction_on_inter Ω (isonormalSigma W)
      (fun A hAm ↦ indicatorConstLp 2 (isonormalSigma_le hW A hAm)
        (measure_ne_top P A) (1 : ℝ) ∈ M) 𝒞 hgen hpi ?_ ?_ ?_ ?_
    · convert M.zero_mem using 1
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := ∅)
          (hs := MeasurableSet.empty) (hμs := measure_ne_top P ∅) (c := (1 : ℝ)),
        Lp.coeFn_zero ℝ 2 P] with ω h₁ h₂
      rw [h₁, h₂]; simp
    · intro A hA
      have hAm : MeasurableSet[isonormalSigma W] A :=
        hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
      exact hbasic A hA (isonormalSigma_le hW A hAm)
    · intro A hAm ihA
      have huniv : indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top P Set.univ) (1 : ℝ) ∈ M :=
        hbasic Set.univ ⟨0, Fin.elim0, Set.univ, MeasurableSet.univ, rfl⟩ MeasurableSet.univ
      have hdiff : indicatorConstLp 2 (isonormalSigma_le hW _ hAm.compl)
          (measure_ne_top P Aᶜ) (1 : ℝ) =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ) -
            indicatorConstLp 2 (isonormalSigma_le hW A hAm) (measure_ne_top P A) (1 : ℝ) := by
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := Aᶜ)
            (hs := isonormalSigma_le hW _ hAm.compl) (hμs := measure_ne_top P Aᶜ) (c := (1 : ℝ)),
          Lp.coeFn_sub
            (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ))
            (indicatorConstLp 2 (isonormalSigma_le hW A hAm) (measure_ne_top P A) (1 : ℝ)),
          indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := Set.univ)
            (hs := MeasurableSet.univ) (hμs := measure_ne_top P Set.univ) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := A)
            (hs := isonormalSigma_le hW A hAm) (hμs := measure_ne_top P A) (c := (1 : ℝ))]
          with ω h₁ hsub h₂ h₃
        rw [h₁, hsub, Pi.sub_apply, h₂, h₃]
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hdiff]; exact M.sub_mem huniv ihA
    · intro f hdisj hfm ihf
      let u : Lp ℝ 2 P := indicatorConstLp 2
        (isonormalSigma_le hW _ (.iUnion hfm)) (measure_ne_top P (⋃ i, f i)) (1 : ℝ)
      let s : ℕ → Lp ℝ 2 P := fun N ↦ ∑ k ∈ Finset.range N,
        indicatorConstLp 2 (isonormalSigma_le hW _ (hfm k)) (measure_ne_top P (f k)) (1 : ℝ)
      have hs_mem : ∀ N, s N ∈ M := fun N ↦ M.sum_mem fun k _ ↦ ihf k
      let tail : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Set.Ici N, f k
      have htail_meas : ∀ N, MeasurableSet (tail N) := fun N ↦
        MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ isonormalSigma_le hW _ (hfm k)
      have htail_anti : Antitone tail := fun m n hmn ↦
        Set.biUnion_mono (fun k hk ↦ hmn.trans hk) fun _ _ ↦ le_rfl
      have htail_iInter : (⋂ N, tail N) = ∅ := by
        ext ω; simp only [Set.mem_iInter, tail, Set.mem_iUnion, Set.mem_Ici,
          Set.mem_empty_iff_false, iff_false, not_forall]
        by_contra h
        push Not at h
        obtain ⟨k₀, _, hω₀⟩ := h 0
        obtain ⟨k₁, hk₁, hω₁⟩ := h (k₀ + 1)
        exact (hdisj (by omega : k₀ ≠ k₁)).le_bot ⟨hω₀, hω₁⟩
      have htend_meas : Filter.Tendsto (fun N ↦ (P (tail N)).toReal) Filter.atTop (nhds 0) := by
        have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
          (fun N ↦ (htail_meas N).nullMeasurableSet) htail_anti ⟨0, measure_ne_top P _⟩
        rw [htail_iInter, measure_empty] at ht
        have ht_real := ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤) |>.comp ht
        simpa only [Function.comp_def, ENNReal.toReal_zero] using ht_real
      have hdiff_sq : ∀ N, ‖u - s N‖ ^ 2 = (P (tail N)).toReal := fun N ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae_sub : (fun ω ↦ inner ℝ ((u - s N) ω) ((u - s N) ω)) =ᵐ[P]
            (tail N).indicator (fun _ ↦ (1 : ℝ)) := by
          have hsum_fn : ⇑(s N) =ᵐ[P]
              fun ω ↦ ∑ k ∈ Finset.range N, (f k).indicator (fun _ ↦ (1 : ℝ)) ω := by
            induction N with
            | zero =>
              exact (Lp.coeFn_zero ℝ 2 P).mono fun ω hω ↦ by
                simp only [s, Finset.range_zero, Finset.sum_empty]; exact hω
            | succ n ihn =>
              have hs_eq : s (n + 1) = s n + indicatorConstLp 2
                  (isonormalSigma_le hW _ (hfm n)) (measure_ne_top P (f n)) (1 : ℝ) := by
                simp [s, Finset.sum_range_succ]
              filter_upwards [hs_eq ▸ Lp.coeFn_add (s n) _, ihn,
                indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := f n)
                  (hs := isonormalSigma_le hW _ (hfm n)) (hμs := measure_ne_top P (f n))
                  (c := (1 : ℝ))] with ω hadd hsn hfn
              rw [hadd, Pi.add_apply, hsn, hfn, Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_sub u (s N),
            indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := ⋃ i, f i)
              (hs := isonormalSigma_le hW _ (.iUnion hfm)) (hμs := measure_ne_top P (⋃ i, f i))
              (c := (1 : ℝ)),
            hsum_fn] with ω hsub hu hsum
          rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, hu, hsum]
          by_cases hω_tail : ω ∈ tail N
          · obtain ⟨k, hk, hωk⟩ := Set.mem_iUnion₂.mp hω_tail
            rw [Set.mem_Ici] at hk
            have hω_U : ω ∈ ⋃ i, f i := Set.mem_iUnion.mpr ⟨k, hωk⟩
            have hnot : ∀ j ∈ Finset.range N, ω ∉ f j := fun j hj hωj ↦ by
              rw [Finset.mem_range] at hj
              exact (hdisj (by omega : j ≠ k)).le_bot ⟨hωj, hωk⟩
            have hsum0 : (∑ j ∈ Finset.range N, (f j).indicator (fun _ ↦ (1 : ℝ)) ω) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hnot j hj) _
            simp [hω_tail, hω_U, hsum0]
          · have hsum_ind : (∑ j ∈ Finset.range N, (f j).indicator (fun _ ↦ (1 : ℝ)) ω) =
                if ω ∈ ⋃ i, f i then (1 : ℝ) else 0 := by
              by_cases hω_U : ω ∈ ⋃ i, f i
              · obtain ⟨k, hωk⟩ := Set.mem_iUnion.mp hω_U
                have hkN : k ∈ Finset.range N := by
                  rw [Finset.mem_range]; by_contra hge; apply hω_tail
                  exact Set.mem_iUnion₂.mpr ⟨k, not_lt.mp hge, hωk⟩
                rw [ite_eq_left hω_U, Finset.sum_eq_single k]
                · simp [hωk]
                · intro j _ hjk
                  simp [Set.indicator_of_notMem fun hωj ↦ (hdisj hjk).le_bot ⟨hωj, hωk⟩]
                · intro hk; exact False.elim (hk hkN)
              · rw [ite_eq_right hω_U]
                refine Finset.sum_eq_zero fun j _ ↦
                  Set.indicator_of_notMem (fun hωj ↦ hω_U (Set.mem_iUnion.mpr ⟨j, hωj⟩))
                    (fun _ ↦ (1 : ℝ))
            rw [hsum_ind, Set.indicator_of_notMem hω_tail]
            by_cases hω_U : ω ∈ ⋃ i, f i <;> simp [hω_U]
        rw [integral_congr_ae hae_sub, integral_indicator (htail_meas N), setIntegral_const,
          smul_eq_mul, mul_one, measureReal_def]
      have htend_s : Filter.Tendsto s Filter.atTop (nhds u) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hnorm_eq : (fun N ↦ ‖s N - u‖) = fun N ↦ Real.sqrt ((P (tail N)).toReal) :=
          funext fun N ↦ by
            rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (u - s N)), hdiff_sq N]
        rw [hnorm_eq]
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp htend_meas)
      exact hM_closed.mem_of_tendsto htend_s (Filter.Eventually.of_forall hs_mem)
  refine Lp.induction_stronglyMeasurable (isonormalSigma_le hW) (by norm_num)
    (fun g : Lp ℝ 2 P ↦ g ∈ M) ?_ ?_ ?_ F hF
  · intro c A hAm _
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hsm :
        indicatorConstLp 2 (isonormalSigma_le hW A hAm) (measure_ne_top P A) c =
        c • indicatorConstLp 2 (isonormalSigma_le hW A hAm) (measure_ne_top P A) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := A)
          (hs := isonormalSigma_le hW A hAm) (hμs := measure_ne_top P A) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 2 (isonormalSigma_le hW A hAm)
          (measure_ne_top P A) (1 : ℝ)),
        indicatorConstLp_coeFn (E := ℝ) (p := 2) (μ := P) (s := A)
          (hs := isonormalSigma_le hW A hAm) (hμs := measure_ne_top P A) (c := (1 : ℝ))]
        with ω h₁ h₂ h₃
      rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul]
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hsm]; exact M.smul_mem c (hset A hAm)
  · intro f g hf hg _ _ _ hfm hgm; exact M.add_mem hfm hgm
  · change IsClosed ((Subtype.val : lpMeas ℝ ℝ (isonormalSigma W) 2 P → Lp ℝ 2 P) ⁻¹' M)
    exact hM_closed.preimage continuous_subtype_val

/-- **Orthogonal Wiener chaos decomposition of `L²(Ω, σ(W), P)`**: every `F ∈ L²(P)` that is
`σ(W)`-measurable modulo `P`-null sets equals `∑' q, isonormalChaosProj hW q F` in `L²(P)`. -/
theorem hasSum_isonormalChaosProj (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[isonormalSigma W] F P) :
    HasSum (fun q : ℕ ↦ isonormalChaosProj hW q F) F := by
  let M : Submodule ℝ (Lp ℝ 2 P) := (⨆ q : ℕ, isonormalChaosSubmodule hW q).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℝ 2 P)) := Submodule.isClosed_topologicalClosure _
  have hF_mem : F ∈ M := mem_closure_iSup_chaos_of_aestronglyMeasurable hW F hF
  let s : ℕ → Lp ℝ 2 P := fun N ↦ ∑ q ∈ Finset.range N, isonormalChaosProj hW q F
  have hortho_proj : ∀ m n, m ≠ n →
      inner ℝ (isonormalChaosProj hW m F) (isonormalChaosProj hW n F) = 0 := fun m n hmn ↦
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmn))
      _ (isonormalChaosProj_mem hW m F) _ (isonormalChaosProj_mem hW n F)
  have hinner_diff : ∀ (N n : ℕ) (y : Lp ℝ 2 P), n < N → y ∈ isonormalChaosSubmodule hW n →
      inner ℝ (F - s N) y = 0 := by
    intro N n y hn hy
    rw [inner_sub_left, show s N = ∑ q ∈ Finset.range N, isonormalChaosProj hW q F from rfl,
      sum_inner, Finset.sum_eq_single n]
    · have h0 := inner_sub_isonormalChaosProj_eq_zero hW n F y hy
      rw [inner_sub_left] at h0; exact h0
    · intro m _ hmn
      exact (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmn))
        _ (isonormalChaosProj_mem hW m F) _ hy
    · intro hn_not; exact False.elim (hn_not (Finset.mem_range.mpr hn))
  have hpyth_s : ∀ N : ℕ, ‖s N‖ ^ 2 = ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 := by
    intro N
    rw [← real_inner_self_eq_norm_sq,
      show s N = ∑ q ∈ Finset.range N, isonormalChaosProj hW q F from rfl, sum_inner]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [inner_sum, Finset.sum_eq_single q]
    · exact real_inner_self_eq_norm_sq _
    · intro m _ hmq; exact hortho_proj q m hmq.symm
    · intro hqn; exact False.elim (hqn hq)
  have hpyth_F : ∀ N : ℕ,
      ‖F‖ ^ 2 = ‖F - s N‖ ^ 2 + ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 := by
    intro N
    have hperp : inner ℝ (F - s N) (s N) = 0 := by
      rw [show s N = ∑ q ∈ Finset.range N, isonormalChaosProj hW q F from rfl, inner_sum]
      exact Finset.sum_eq_zero fun q hq ↦
        hinner_diff N q _ (Finset.mem_range.mp hq) (isonormalChaosProj_mem hW q F)
    have hsplit : F = (F - s N) + s N := (sub_add_cancel F (s N)).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero, hpyth_s N]
  have hs_le : ∀ N : ℕ,
      ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 ≤ ‖F‖ ^ 2 := fun N ↦ by
    linarith [hpyth_F N, sq_nonneg ‖F - s N‖]
  have hsummable_sq : Summable (fun q : ℕ ↦ ‖isonormalChaosProj hW q F‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hs_le
  have hsum_Finset_ortho : ∀ K : Finset ℕ,
      ‖∑ q ∈ K, isonormalChaosProj hW q F‖ ^ 2 = ∑ q ∈ K, ‖isonormalChaosProj hW q F‖ ^ 2 := by
    intro K
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [inner_sum, Finset.sum_eq_single q]
    · exact real_inner_self_eq_norm_sq _
    · intro m _ hmq; exact hortho_proj q m hmq.symm
    · intro hqn; exact False.elim (hqn hq)
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hsummable_sq.hasSum.tendsto_sum_nat.cauchySeq)
      (ε ^ 2) (sq_pos_of_pos hε)
    have hbound : ∀ m n, N₀ ≤ m → N₀ ≤ n → m ≤ n → dist (s m) (s n) < ε := by
      intro m n hm hn hmn
      have hdiff_s : s n - s m = ∑ q ∈ Finset.Ico m n, isonormalChaosProj hW q F := by
        dsimp only [s]
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, add_sub_cancel_left]
      rw [dist_eq_norm, norm_sub_rev, hdiff_s]
      have hsq_lt : ‖∑ q ∈ Finset.Ico m n, isonormalChaosProj hW q F‖ ^ 2 < ε ^ 2 := by
        rw [hsum_Finset_ortho (Finset.Ico m n)]
        have hd := hN₀ n hn m hm
        rw [Real.dist_eq, abs_of_nonneg] at hd
        · have hIco : ∑ q ∈ Finset.Ico m n, ‖isonormalChaosProj hW q F‖ ^ 2 =
              (∑ q ∈ Finset.range n, ‖isonormalChaosProj hW q F‖ ^ 2) -
                (∑ q ∈ Finset.range m, ‖isonormalChaosProj hW q F‖ ^ 2) := by
            rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
              ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, add_sub_cancel_left]
          linarith [hIco, hd]
        · exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
            fun _ _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg (∑ q ∈ Finset.Ico m n, isonormalChaosProj hW q F), hε]
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hbound m n hm hn hmn
    · rw [dist_comm]; exact hbound n m hn hm hnm
  obtain ⟨G, hG_tend⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have hG_mem : G ∈ M := hM_closed.mem_of_tendsto hG_tend (Filter.Eventually.of_forall fun N ↦
    M.sum_mem fun q _ ↦ Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem q (isonormalChaosProj_mem hW q F)))
  have hFG_perp : ∀ y ∈ M, inner ℝ (F - G) y = 0 := by
    let K : Submodule ℝ (Lp ℝ 2 P) := (Submodule.span ℝ {F - G})ᗮ
    have hsub_le : (⨆ q : ℕ, isonormalChaosSubmodule hW q) ≤ K := by
      refine iSup_le fun q z hz ↦ ?_
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [real_inner_smul_left, mul_eq_zero]
      right
      have htend_in : Filter.Tendsto (fun N ↦ inner ℝ (F - s N) z) Filter.atTop
          (nhds (inner ℝ (F - G) z)) :=
        ((innerSL ℝ).flip z).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.sub hG_tend)
      have hev0 : ∀ᶠ N in Filter.atTop, inner ℝ (F - s N) z = 0 :=
        Filter.eventually_atTop.mpr ⟨q + 1, fun N hN ↦ hinner_diff N q z hN hz⟩
      exact tendsto_nhds_unique htend_in (Filter.Tendsto.congr' (hev0.mono fun _ h ↦ h.symm)
        tendsto_const_nhds)
    have hM_le_K : M ≤ K := fun y hy ↦
      closure_minimal hsub_le (Submodule.span ℝ {F - G}).isClosed_orthogonal hy
    intro y hy
    exact (hM_le_K hy) (F - G) (Submodule.subset_span (Set.mem_singleton _))
  have hGF_eq : G = F := by
    have h0 := hFG_perp (F - G) (M.sub_mem hF_mem hG_mem)
    rw [inner_self_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  rw [hGF_eq] at hG_tend
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hsq_tend : Filter.Tendsto (fun K : Finset ℕ ↦ ∑ q ∈ K, ‖isonormalChaosProj hW q F‖ ^ 2)
      Filter.atTop (nhds (∑' q : ℕ, ‖isonormalChaosProj hW q F‖ ^ 2)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hsummable_sq.hasSum
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hsq_tend) (ε ^ 2 / 2) (by positivity)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  let N := K.sup id + 1
  have hKN : K ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have htend_tail : Filter.Tendsto (fun M' : ℕ ↦ ‖s M' - ∑ q ∈ K, isonormalChaosProj hW q F‖ ^ 2)
      Filter.atTop (nhds (‖F - ∑ q ∈ K, isonormalChaosProj hW q F‖ ^ 2)) :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousAt.tendsto.comp hG_tend
  have hle_tail : ∀ M' ≥ N,
      ‖s M' - ∑ q ∈ K, isonormalChaosProj hW q F‖ ^ 2 ≤ ε ^ 2 / 2 := by
    intro M' hM'
    have hKM' : K ⊆ Finset.range M' := hKN.trans (Finset.range_mono hM')
    have hdiff_set : s M' - ∑ q ∈ K, isonormalChaosProj hW q F =
        ∑ q ∈ Finset.range M' \ K, isonormalChaosProj hW q F := by
      dsimp only [s]; rw [Finset.sum_sdiff_eq_sub hKM']
    rw [hdiff_set, hsum_Finset_ortho]
    let L := K₀ ∪ (Finset.range M' \ K)
    have hdisj_KL : Disjoint K₀ (Finset.range M' \ K) :=
      Finset.disjoint_left.mpr fun q hq0 hqdiff ↦
        (Finset.mem_sdiff.mp hqdiff).2 (hK hq0)
    have hsum_L : ∑ q ∈ L, ‖isonormalChaosProj hW q F‖ ^ 2 =
        (∑ q ∈ K₀, ‖isonormalChaosProj hW q F‖ ^ 2) +
          ∑ q ∈ Finset.range M' \ K, ‖isonormalChaosProj hW q F‖ ^ 2 :=
      Finset.sum_union hdisj_KL
    have hd0 := hK₀ K₀ le_rfl
    have hts : ∀ S : Finset ℕ, ∑ q ∈ S, ‖isonormalChaosProj hW q F‖ ^ 2 ≤
        ∑' q : ℕ, ‖isonormalChaosProj hW q F‖ ^ 2 := fun S ↦
      hsummable_sq.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hts K₀))] at hd0
    linarith [hsum_L, hd0, hts L]
  have hlim_le : ‖F - ∑ q ∈ K, isonormalChaosProj hW q F‖ ^ 2 ≤ ε ^ 2 / 2 :=
    le_of_tendsto htend_tail (Filter.eventually_atTop.mpr ⟨N, hle_tail⟩)
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [norm_nonneg (F - ∑ q ∈ K, isonormalChaosProj hW q F), hε, hlim_le]

/-- **Parseval identity for Wiener chaos projections**: for every `F ∈ L²(P)` that is
`σ(W)`-measurable modulo `P`-null sets,
`HasSum (fun q ↦ ‖isonormalChaosProj hW q F‖ ^ 2) (‖F‖ ^ 2)`. -/
theorem hasSum_norm_isonormalChaosProj_sq (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[isonormalSigma W] F P) :
    HasSum (fun q : ℕ ↦ ‖isonormalChaosProj hW q F‖ ^ 2) (‖F‖ ^ 2) := by
  have hsum := hasSum_isonormalChaosProj hW F hF
  let s : ℕ → Lp ℝ 2 P := fun N ↦ ∑ q ∈ Finset.range N, isonormalChaosProj hW q F
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds F) := hsum.tendsto_sum_nat
  have hpyth_s : ∀ N : ℕ, ‖s N‖ ^ 2 = ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2 := by
    intro N
    rw [← real_inner_self_eq_norm_sq,
      show s N = ∑ q ∈ Finset.range N, isonormalChaosProj hW q F from rfl, sum_inner]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [inner_sum, Finset.sum_eq_single q]
    · exact real_inner_self_eq_norm_sq _
    · intro m _ hmq
      exact (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_isonormalChaosSubmodule hW hmq.symm))
        _ (isonormalChaosProj_mem hW q F) _ (isonormalChaosProj_mem hW m F)
    · intro hqn; exact False.elim (hqn hq)
  have hnorm_tend : Filter.Tendsto (fun N ↦ ∑ q ∈ Finset.range N, ‖isonormalChaosProj hW q F‖ ^ 2)
      Filter.atTop (nhds (‖F‖ ^ 2)) := by
    simp_rw [← hpyth_s]
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hs_tend
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr hnorm_tend

end Completeness

end ProbabilityTheory
