module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Finsler's Lemma and the Marshall–Nie Boundary-Hessian Exact SOS Theorem

This module proves Finsler's lemma and the Marshall–Nie boundary-Hessian exact
ideal-plus-SOS representation theorems for polynomial optimization over compact real algebraic
varieties under strict local second-order optimality conditions (Marshall 2009; Nie 2014, 2023):

1. **Finsler's lemma**: `finsler_posDef_of_pos_on_ker` and `exists_posDef_add_mul_transpose_mul`
   show that any quadratic form strictly positive on the kernel of a matrix `J` becomes globally
   strictly positive definite after adding `2 K · Jᵀ J` for a sufficiently large `K : ℕ`.
2. **Marshall–Nie Boundary-Hessian Exact SOS Theorem**: `boundaryHessian_mem_idealAddSOS` proves
   that if `V = MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))` is compact and `F` vanishes
   together with its gradient at `u`, is strictly positive on `V \ {u}`, and has strictly positive
   definite Hessian at `u`, then `F = g + s` with `g ∈ Ideal.span (Set.range p)` and `IsSumSq s`.
3. **Coercive and exact SOS representations under unique minimizer + KKT + SSOSC**:
   `exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc` produces `ε > 0`, `g ∈ Ideal(p)`, and
   `IsSumSq s` such that `f - C (eval u f) - C ε * ∑ i, (X i - C (u i)) ^ 2 = g + s`, yielding
   `exists_ideal_add_isSumSq_of_uniqueMin_ssosc` immediately.

## Main declarations

- `Optimization.SumOfSquares.finsler_posDef_of_pos_on_ker`,
  `Optimization.SumOfSquares.exists_posDef_add_mul_transpose_mul`.
- `Optimization.SumOfSquares.boundaryHessian_mem_idealAddSOS`,
  `Optimization.SumOfSquares.exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc`,
  `Optimization.SumOfSquares.exists_ideal_add_isSumSq_of_uniqueMin_ssosc`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Finsler's lemma -/

section FinslerLemma

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

lemma sum_sq_pos_of_ne_zero {v : σ → ℝ} (hv : v ≠ 0) : 0 < ∑ i : σ, v i ^ 2 := by
  have hne : ∃ i : σ, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀))

private lemma exists_pos_quad_lower_bound {H : Matrix σ σ ℝ}
    (hpos : ∀ v : σ → ℝ, v ≠ 0 → 0 < dotProduct v (H *ᵥ v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : σ → ℝ, c * ∑ i : σ, v i ^ 2 ≤ dotProduct v (H *ᵥ v) := by
  obtain ⟨ρ₀, _, γ, hγ, hbound⟩ :=
    Optimization.exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker
      (B := H) (M := (0 : Matrix σ σ ℝ)) (fun v hv _ ↦ hpos v hv)
  refine ⟨γ, hγ, fun v ↦ ?_⟩
  simpa only [Matrix.zero_mul, smul_zero, add_zero, dotProduct, sq] using hbound ρ₀ le_rfl v

/-- **Finsler's Lemma**: if a real quadratic form `v ↦ v ⬝ᵥ (H *ᵥ v)` is strictly positive on
every nonzero vector in the kernel of `J : Matrix ι σ ℝ`, then there exists `K : ℕ` such that
`v ⬝ᵥ (H *ᵥ v) + 2 * K * ∑ j, (J *ᵥ v) j ^ 2 > 0` for every nonzero `v : σ → ℝ`. -/
theorem finsler_posDef_of_pos_on_ker (H : Matrix σ σ ℝ) (J : Matrix ι σ ℝ)
    (hpos : ∀ v : σ → ℝ, v ≠ 0 → J *ᵥ v = 0 → 0 < dotProduct v (H *ᵥ v)) :
    ∃ K : ℕ, ∀ v : σ → ℝ, v ≠ 0 →
      0 < dotProduct v (H *ᵥ v) + 2 * (K : ℝ) * ∑ j : ι, (J *ᵥ v) j ^ 2 := by
  obtain ⟨ρ₀, _, γ, hγ, hbound⟩ :=
    Optimization.exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker
      (B := H) (M := Jᵀ) (fun v hv hJv ↦ hpos v hv (by simpa using hJv))
  obtain ⟨K, hK⟩ := exists_nat_gt (ρ₀ / 2)
  refine ⟨K, fun v hv ↦ ?_⟩
  have hρ : ρ₀ ≤ 2 * (K : ℝ) := by linarith
  have hlow : 0 < γ * dotProduct v v :=
    mul_pos hγ (by simpa only [dotProduct, sq] using sum_sq_pos_of_ne_zero hv)
  have hquad := hlow.trans_le (hbound (2 * (K : ℝ)) hρ v)
  have hpen : dotProduct v ((Jᵀ * (Jᵀ)ᵀ) *ᵥ v) = ∑ j : ι, (J *ᵥ v) j ^ 2 := by
    rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hpen] at hquad
  exact hquad

/-- Matrix positive-definiteness form of Finsler's lemma: if `H : Matrix σ σ ℝ` is symmetric and
strictly positive on every nonzero vector in `ker J`, then `H + (2 * K) • (Jᵀ * J)` is positive
definite for some `K : ℕ`. -/
theorem exists_posDef_add_mul_transpose_mul {H : Matrix σ σ ℝ} (hH : H.IsSymm) (J : Matrix ι σ ℝ)
    (hpos : ∀ v : σ → ℝ, v ≠ 0 → J *ᵥ v = 0 → 0 < dotProduct v (H *ᵥ v)) :
    ∃ K : ℕ, (H + (2 * (K : ℝ)) • (Jᵀ * J)).PosDef := by
  obtain ⟨ρ₀, _, hpd⟩ :=
    Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker
      hH (M := Jᵀ) (fun v hv hJv ↦ hpos v hv (by simpa using hJv))
  obtain ⟨K, hK⟩ := exists_nat_gt (ρ₀ / 2)
  refine ⟨K, ?_⟩
  simpa only [Matrix.transpose_transpose] using hpd (2 * (K : ℝ)) (by linarith)

end FinslerLemma

/-! ### Coordinate translation and zero-locus bridges -/

section CoordinateTranslation

variable {σ : Type*}

/-- Coordinate-shift `ℝ`-algebra automorphism mapping `X i ↦ X i + C (u i)` and its inverse
`X i ↦ X i - C (u i)`. -/
noncomputable def translateEquiv (u : σ → ℝ) :
    MvPolynomial σ ℝ ≃ₐ[ℝ] MvPolynomial σ ℝ :=
  AlgEquiv.ofAlgHom
    (aeval fun i : σ ↦ X i + C (u i))
    (aeval fun i : σ ↦ X i - C (u i))
    (MvPolynomial.algHom_ext fun i ↦ by simp)
    (MvPolynomial.algHom_ext fun i ↦ by simp)

@[simp] lemma translateEquiv_X (u : σ → ℝ) (i : σ) :
    translateEquiv u (X i) = X i + C (u i) := by simp [translateEquiv]

@[simp] lemma translateEquiv_symm_X (u : σ → ℝ) (i : σ) :
    (translateEquiv u).symm (X i) = X i - C (u i) := by simp [translateEquiv]

@[simp] lemma translateEquiv_C (u : σ → ℝ) (r : ℝ) :
    translateEquiv u (C r) = C r := by simp [translateEquiv]

@[simp] lemma translateEquiv_symm_C (u : σ → ℝ) (r : ℝ) :
    (translateEquiv u).symm (C r) = C r := by simp [translateEquiv]

lemma eval_translateEquiv (u x : σ → ℝ) (q : MvPolynomial σ ℝ) :
    eval x (translateEquiv u q) = eval (x + u) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma pderiv_translateEquiv (u : σ → ℝ) (i : σ) (q : MvPolynomial σ ℝ) :
    pderiv i (translateEquiv u q) = translateEquiv u (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, translateEquiv_X, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
      translateEquiv_X, hp, pderiv_C, add_zero]
    by_cases hji : j = i
    · subst hji; simp
    · simp [pderiv_X_of_ne hji]

private lemma hessianMatrix_translateEquiv_eval_zero (u : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (hessianMatrix (translateEquiv u q)).map (eval 0) = (hessianMatrix q).map (eval u) := by
  ext i j
  simp only [Matrix.map_apply, hessianMatrix_apply, pderiv_translateEquiv, eval_translateEquiv,
    zero_add]

private lemma totalDegree_finset_prod_translate_le (u : σ → ℝ) (α : σ →₀ ℕ) (s : Finset σ) :
    (∏ a ∈ s, (translateEquiv u (X a)) ^ α a).totalDegree ≤ ∑ a ∈ s, α a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans ?_) ih)
    have hlin : (X a + C (u a) : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp [totalDegree_X])
    rw [translateEquiv_X]; simpa using Nat.mul_le_mul_left (α a) hlin

lemma totalDegree_translateEquiv_le (u : σ → ℝ) (q : MvPolynomial σ ℝ) :
    (translateEquiv u q).totalDegree ≤ q.totalDegree := by
  classical
  have hmon : ∀ α : σ →₀ ℕ, ∀ c : ℝ,
      (translateEquiv u (monomial α c)).totalDegree ≤ α.degree := fun α c ↦ by
    rw [monomial_eq, map_mul, translateEquiv_C, Finsupp.prod, map_prod]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have heq : ∏ x ∈ α.support, (translateEquiv u) (X x ^ α x) =
        ∏ a ∈ α.support, (translateEquiv u (X a)) ^ α a :=
      Finset.prod_congr rfl fun a _ ↦ map_pow _ _ _
    rw [heq]; change (∏ a ∈ α.support, (translateEquiv u (X a)) ^ α a).totalDegree ≤
      ∑ a ∈ α.support, α a
    exact totalDegree_finset_prod_translate_le u α α.support
  conv_lhs => rw [q.as_sum, map_sum]
  exact (totalDegree_finsetSum q.support _).trans
    (Finset.sup_le fun α hα ↦ (hmon α (q.coeff α)).trans (MvPolynomial.le_totalDegree hα))

private lemma isSumSq_map_algEquiv {e : MvPolynomial σ ℝ ≃ₐ[ℝ] MvPolynomial σ ℝ}
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) : IsSumSq (e s) := by
  induction hs with
  | zero => simp [IsSumSq.zero]
  | sq_add a _ ih => rw [map_add, map_mul]; exact (IsSumSq.mul_self (e a)).add ih

private lemma mem_ideal_span_range_translateEquiv_symm {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ) (u : σ → ℝ) {g : MvPolynomial σ ℝ}
    (hg : g ∈ Ideal.span (Set.range fun j ↦ translateEquiv u (p j))) :
    (translateEquiv u).symm g ∈ Ideal.span (Set.range p) := by
  obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ ℝ)).mp hg
  rw [← hh, map_sum]; refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma mem_zeroLocus_span_range_iff {m : ℕ} (p : Fin m → MvPolynomial σ ℝ) {x : σ → ℝ} :
    x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ↔ ∀ j : Fin m, eval x (p j) = 0 := by
  rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval]

private lemma zeroLocus_translateEquiv_eq {m : ℕ} (p : Fin m → MvPolynomial σ ℝ) (u : σ → ℝ) :
    MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range fun j ↦ translateEquiv u (p j))) =
      (fun y : σ → ℝ ↦ y - u) '' MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) := by
  ext x; simp only [mem_zeroLocus_span_range_iff, eval_translateEquiv, Set.mem_image]
  exact ⟨fun hx ↦ ⟨x + u, hx, by simp⟩, by rintro ⟨y, hy, rfl⟩ j; simpa using hy j⟩

end CoordinateTranslation

/-! ### Taylor decomposition, local SOS factorization, and Boundary-Hessian theorem -/

section TaylorAndBoundaryHessian

variable {σ : Type*}

lemma eq_zero_of_degree_eq_zero {α : σ →₀ ℕ} (hdeg : α.degree = 0) : α = 0 := by
  ext s; by_cases hs : α s = 0
  · exact hs
  · have hle : α s ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega

lemma exists_peel_exponent {k : ℕ} {α : σ →₀ ℕ} (hdeg : α.degree = k + 1) :
    ∃ (s : σ) (β : σ →₀ ℕ), Finsupp.single s 1 + β = α ∧ β.degree = k := by
  classical
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; exact Nat.zero_ne_add_one k hdeg
  obtain ⟨s, hs⟩ : ∃ s : σ, α s ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : Finsupp.single s 1 + (α - Finsupp.single s 1) = α := by
    ext t; by_cases hts : t = s
    · subst hts; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hts]
  have h := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hdeg] at h
  exact ⟨s, α - Finsupp.single s 1, hadd, by omega⟩

private lemma eval_zero_eq_coeff_zero (q : MvPolynomial σ ℝ) :
    eval (0 : σ → ℝ) q = q.coeff 0 := by rw [eval_zero, constantCoeff_eq]

private lemma eval_zero_pderiv_eq_coeff_single (q : MvPolynomial σ ℝ) (i : σ) :
    eval (0 : σ → ℝ) (pderiv i q) = q.coeff (Finsupp.single i 1) := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv]; simp

private lemma hessianMatrix_single_add_single_eval_zero [Fintype σ] (a b : σ) (c : ℝ) :
    C (1 / 2 : ℝ) * ∑ i : σ, ∑ j : σ,
      C (eval (0 : σ → ℝ) (hessianMatrix (monomial (Finsupp.single a 1 + Finsupp.single b 1) c)
        i j)) * X i * X j = monomial (Finsupp.single a 1 + Finsupp.single b 1) c := by
  classical
  have hmon : monomial (Finsupp.single a 1 + Finsupp.single b 1) c = C c * (X a * X b) := by
    rw [X, X, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
  rw [hmon]
  have hentry : ∀ i j : σ,
      eval (0 : σ → ℝ) (hessianMatrix (C c * (X a * X b)) i j) =
        c * ((if a = j then 1 else 0) * (if b = i then 1 else 0) +
          (if a = i then 1 else 0) * (if b = j then 1 else 0)) := fun i j ↦ by
    rw [hessianMatrix_apply, pderiv_C_mul, pderiv_C_mul, pderiv_mul, pderiv_X j a, pderiv_X j b]
    have h1 : pderiv i ((Pi.single j (1 : MvPolynomial σ ℝ) : σ → MvPolynomial σ ℝ) a) = 0 := by
      by_cases haj : a = j
      · subst haj; simp
      · simp [Pi.single_eq_of_ne haj]
    have h2 : pderiv i ((Pi.single j (1 : MvPolynomial σ ℝ) : σ → MvPolynomial σ ℝ) b) = 0 := by
      by_cases hbj : b = j
      · subst hbj; simp
      · simp [Pi.single_eq_of_ne hbj]
    rw [map_add, pderiv_mul, pderiv_mul, h1, h2, zero_mul, zero_add, mul_zero, add_zero,
      pderiv_X i a, pderiv_X i b]
    simp only [map_add, map_mul, eval_C, Pi.single_apply]
    by_cases h1 : a = j <;> by_cases h2 : b = i <;>
      by_cases h3 : a = i <;> by_cases h4 : b = j
    all_goals simp [h1, h2, h3, h4, eq_comm]
  have hsum1 : ∑ i : σ, ∑ j : σ,
      C (c * ((if a = j then 1 else 0) * (if b = i then 1 else 0))) * X i * X j =
      C c * (X a * X b) := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp; ring
      · intro j _ hja; simp [Ne.symm hja]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro i _ hib; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hib]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hsum2 : ∑ i : σ, ∑ j : σ,
      C (c * ((if a = i then 1 else 0) * (if b = j then 1 else 0))) * X i * X j =
      C c * (X a * X b) := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp; ring
      · intro j _ hjb; simp [Ne.symm hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsplit : ∑ i : σ, ∑ j : σ,
      C (eval (0 : σ → ℝ) (hessianMatrix (C c * (X a * X b)) i j)) * X i * X j =
      (∑ i : σ, ∑ j : σ,
        C (c * ((if a = j then 1 else 0) * (if b = i then 1 else 0))) * X i * X j) +
      (∑ i : σ, ∑ j : σ,
        C (c * ((if a = i then 1 else 0) * (if b = j then 1 else 0))) * X i * X j) := by
    simp_rw [← Finset.sum_add_distrib, hentry]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, map_add, add_mul, add_mul]
  rw [hsplit, hsum1, hsum2, ← two_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num

private lemma homogeneousComponent_two_eq_hessian [Fintype σ] (q : MvPolynomial σ ℝ) :
    homogeneousComponent 2 q =
      C (1 / 2 : ℝ) * ∑ i : σ, ∑ j : σ,
        C (eval (0 : σ → ℝ) (hessianMatrix q i j)) * X i * X j := by
  classical
  have hlin : ∀ p : MvPolynomial σ ℝ,
      C (1 / 2 : ℝ) * ∑ i : σ, ∑ j : σ,
        C (eval (0 : σ → ℝ) (hessianMatrix p i j)) * X i * X j = homogeneousComponent 2 p := by
    intro p; induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      simp only [hessianMatrix_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib,
        mul_add, h₁, h₂]
    | monomial α c =>
      by_cases hdeg : α.degree = 2
      · obtain ⟨a, d₁, hd₁_eq, hd₁_deg⟩ := exists_peel_exponent hdeg
        obtain ⟨b, d₂, hd₂_eq, hd₂_deg⟩ := exists_peel_exponent hd₁_deg
        have hα : α = Finsupp.single a 1 + Finsupp.single b 1 := by
          rw [← hd₁_eq, ← hd₂_eq, eq_zero_of_degree_eq_zero hd₂_deg, add_zero]
        subst hα; rw [hessianMatrix_single_add_single_eval_zero, homogeneousComponent_apply]
        by_cases hc : c = 0
        · subst hc; simp
        · rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
            Finset.filter_eq_self.mpr (by simp [hdeg]), Finset.sum_singleton, coeff_monomial,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · rw [homogeneousComponent_apply]
        have hsum_zero : ∑ d ∈ (monomial α c).support with d.degree = 2,
            monomial d ((monomial α c).coeff d) = 0 := by
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          rw [Finset.mem_filter] at hd
          have hda : d = α := Finset.mem_singleton.mp (support_monomial_subset hd.1)
          exact absurd (hda ▸ hd.2) hdeg
        rw [hsum_zero]
        have h0 : ∀ i j : σ, eval (0 : σ → ℝ) (hessianMatrix (monomial α c) i j) = 0 := by
          intro i j; rw [hessianMatrix_apply, eval_zero_eq_coeff_zero, coeff_pderiv, coeff_pderiv,
            coeff_monomial]
          split_ifs with heq
          · exfalso; apply hdeg
            have h := congrArg Finsupp.degree heq
            simp only [zero_add, map_add, Finsupp.degree_single] at h; exact h
          · simp
        simp_rw [h0, map_zero, zero_mul, Finset.sum_const_zero, mul_zero]
  exact (hlin q).symm

private lemma support_sub_homogeneousComponent_two_degree_ge_three {q : MvPolynomial σ ℝ}
    (hq0 : eval (0 : σ → ℝ) q = 0) (hgrad : ∀ i : σ, eval (0 : σ → ℝ) (pderiv i q) = 0)
    {α : σ →₀ ℕ} (hα : α ∈ (q - homogeneousComponent 2 q).support) : 3 ≤ α.degree := by
  have hne : (q - homogeneousComponent 2 q).coeff α ≠ 0 := mem_support_iff.mp hα
  change q.coeff α - (homogeneousComponent 2 q).coeff α ≠ 0 at hne
  rw [coeff_homogeneousComponent] at hne
  by_contra hlt
  have hcases : α.degree = 0 ∨ α.degree = 1 ∨ α.degree = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hα0 : α = 0 := eq_zero_of_degree_eq_zero h0
    subst hα0; rw [← eval_zero_eq_coeff_zero, hq0] at hne; simp at hne
  · obtain ⟨i, β, hadd, hβ⟩ := exists_peel_exponent h1
    have hαi : α = Finsupp.single i 1 := by rw [← hadd, eq_zero_of_degree_eq_zero hβ, add_zero]
    subst hαi; rw [← eval_zero_pderiv_eq_coeff_single, hgrad i] at hne; simp at hne
  · simp [h2] at hne

private lemma exists_sum_X_mul_of_support_degree_ge [Fintype σ] {k : ℕ} {p : MvPolynomial σ ℝ}
    (hp : ∀ α ∈ p.support, k + 1 ≤ α.degree) :
    ∃ h : σ → MvPolynomial σ ℝ,
      p = ∑ a : σ, X a * h a ∧ ∀ a : σ, ∀ β ∈ (h a).support, k ≤ β.degree := by
  classical
  have hex : ∀ α : σ →₀ ℕ, α ∈ p.support → ∃ a : σ, 1 ≤ α a := fun α hα ↦ by
    have hpos : 0 < α.degree := by have := hp α hα; omega
    obtain ⟨a, β, hadd, -⟩ := exists_peel_exponent (Nat.sub_add_cancel hpos).symm
    refine ⟨a, ?_⟩
    have ha := congrArg (fun f : σ →₀ ℕ ↦ f a) hadd
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at ha; omega
  by_cases hσ : Nonempty σ
  · obtain ⟨a₀⟩ := hσ
    let pick : (σ →₀ ℕ) → σ := fun α ↦ if h : α ∈ p.support then (hex α h).choose else a₀
    have hpick : ∀ α ∈ p.support, 1 ≤ α (pick α) := fun α hα ↦ by
      simp only [pick, hα, ↓reduceDIte]; exact (hex α hα).choose_spec
    let h : σ → MvPolynomial σ ℝ := fun a ↦
      ∑ α ∈ p.support.filter (fun α ↦ pick α = a), monomial (α - Finsupp.single a 1) (p.coeff α)
    refine ⟨h, ?_, fun a β hβ ↦ ?_⟩
    · have hterm : ∀ (a : σ) (α : σ →₀ ℕ), α ∈ p.support.filter (fun α ↦ pick α = a) →
          X a * monomial (α - Finsupp.single a 1) (p.coeff α) = monomial α (p.coeff α) := by
        intro a α hαf; obtain ⟨hα, rfl⟩ := Finset.mem_filter.mp hαf
        have h1 : 1 ≤ α (pick α) := hpick α hα
        have hadd : Finsupp.single (pick α) 1 + (α - Finsupp.single (pick α) 1) = α := by
          ext i; by_cases hi : i = pick α
          · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hi]
        rw [X, monomial_mul_monomial, one_mul, hadd]
      calc p = ∑ α ∈ p.support, monomial α (p.coeff α) := p.as_sum
        _ = ∑ a : σ, ∑ α ∈ p.support.filter (fun α ↦ pick α = a), monomial α (p.coeff α) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        _ = ∑ a : σ, X a * h a := Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α hαf ↦ (hterm a α hαf).symm
    · obtain ⟨α, hαf, hβα⟩ := Finset.mem_biUnion.mp (support_sum hβ)
      obtain ⟨hα, hpa⟩ := Finset.mem_filter.mp hαf
      have hβeq : β = α - Finsupp.single a 1 :=
        Finset.mem_singleton.mp (support_monomial_subset hβα)
      have h1 : 1 ≤ α a := hpa ▸ hpick α hα
      have hadd : Finsupp.single a 1 + β = α := by
        rw [hβeq]; ext i; by_cases hi : i = a
        · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hi]
      have hdeg := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single] at hdeg
      have hge := hp α hα; omega
  · have hsupp : p.support = ∅ := by
      ext α; simp only [Finset.notMem_empty, iff_false]
      intro hα; obtain ⟨a, -⟩ := hex α hα; exact hσ ⟨a⟩
    exact ⟨fun _ ↦ 0, by simp [support_eq_empty.mp hsupp], fun a ↦ (hσ ⟨a⟩).elim⟩

private lemma sum_sq_sub_eq_card_mul_sum_sq_sub_sum_sq [Fintype σ]
    (u : σ → MvPolynomial σ ℝ) :
    ∑ b : σ, ∑ c : σ, (u b - u c) ^ 2 =
      2 * C (Fintype.card σ : ℝ) * ∑ b : σ, u b ^ 2 - 2 * (∑ b : σ, u b) ^ 2 := by
  have hexp : ∀ b c : σ, (u b - u c) ^ 2 = u b ^ 2 - 2 * (u b * u c) + u c ^ 2 :=
    fun b c ↦ by ring
  have h1 : ∑ _b : σ, ∑ c : σ, u c ^ 2 = C (Fintype.card σ : ℝ) * ∑ c : σ, u c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_eq_natCast]
  have h2 : ∑ b : σ, C (Fintype.card σ : ℝ) * u b ^ 2 =
      C (Fintype.card σ : ℝ) * ∑ b : σ, u b ^ 2 := (Finset.mul_sum _ _ _).symm
  have h3 : (∑ x : σ, u x) * ∑ x : σ, u x = (∑ b : σ, u b) ^ 2 := (sq _).symm
  have hsum : ∑ b : σ, ∑ c : σ, (u b - u c) ^ 2 =
      ∑ _b : σ, ∑ c : σ, u c ^ 2 - 2 * ((∑ b : σ, u b) * ∑ c : σ, u c) +
        ∑ b : σ, C (Fintype.card σ : ℝ) * u b ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← C_eq_natCast]
  rw [hsum, h1, h2, h3]
  ring

private lemma isSumSq_C_of_nonneg {r : ℝ} (hr : 0 ≤ r) : IsSumSq (C r : MvPolynomial σ ℝ) := by
  rw [show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) * C (Real.sqrt r) by
    rw [← map_mul, Real.mul_self_sqrt hr]]
  exact IsSumSq.mul_self _

private lemma local_sos_decomp_of_posDef_hessian [Fintype σ]
    {F : MvPolynomial σ ℝ} (hF0 : eval (0 : σ → ℝ) F = 0)
    (hgrad : ∀ i : σ, eval (0 : σ → ℝ) (pderiv i F) = 0)
    (hhess : ∀ v : σ → ℝ, v ≠ 0 →
      0 < dotProduct v (((hessianMatrix F).map (eval (0 : σ → ℝ))) *ᵥ v)) :
    ∃ (lam : ℝ) (s : MvPolynomial σ ℝ) (q : σ → MvPolynomial σ ℝ),
      0 < lam ∧ IsSumSq s ∧ (∀ b : σ, eval (0 : σ → ℝ) (q b) = lam) ∧
      F = s + ∑ b : σ, X b ^ 2 * q b := by
  classical
  let H : Matrix σ σ ℝ := (hessianMatrix F).map (eval (0 : σ → ℝ))
  obtain ⟨c₀, _, hc₀_le⟩ := exists_pos_quad_lower_bound hhess
  let lam : ℝ := c₀ / 4
  have hlam_pos : 0 < lam := by positivity
  let M₀ : Matrix σ σ ℝ := (1 / 2 : ℝ) • H - lam • (1 : Matrix σ σ ℝ)
  have hM₀_psd : M₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext a b
      have hHab : H b a = H a b := by
        simp only [H, Matrix.map_apply, hessianMatrix_apply, pderiv_comm]
      simp only [M₀, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hHab, eq_comm]
    · rw [star_trivial]
      simp only [M₀, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Matrix.one_mulVec]
      have hdot : dotProduct v v = ∑ i : σ, v i ^ 2 := by simp only [dotProduct, sq]
      rw [hdot]
      have hnn : 0 ≤ ∑ i : σ, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
      have hv := hc₀_le v
      change c₀ * ∑ i : σ, v i ^ 2 ≤ v ⬝ᵥ H *ᵥ v at hv
      dsimp only [lam]
      nlinarith
  let P_quad : MvPolynomial σ ℝ := ∑ i : σ, ∑ j : σ, C (M₀ i j) * X i * X j
  have hP_sos : IsSumSq P_quad := by
    refine (isSOSConvex_quadForm hM₀_psd).isSumSq_of_eval_eq_zero_of_pderiv_eq_zero (z := 0) ?_ ?_
    · simp
    · intro k
      have hterm : ∀ i j : σ, eval (0 : σ → ℝ) (pderiv k (C (M₀ i j) * X i * X j)) = 0 := by
        intro i j
        rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X]
        simp
      simp only [map_sum, hterm, Finset.sum_const_zero]
  have hQ_split : homogeneousComponent 2 F = P_quad + C lam * ∑ a : σ, X a ^ 2 := by
    rw [homogeneousComponent_two_eq_hessian F]
    have hP_rew : P_quad =
        C (1 / 2 : ℝ) * (∑ i : σ, ∑ j : σ, C (H i j) * X i * X j) -
          C lam * ∑ a : σ, X a ^ 2 := by
      simp only [P_quad, M₀, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
        sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [sq, mul_assoc]
        · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ i) h
    rw [hP_rew]; simp only [H, Matrix.map_apply]; ring
  let R : MvPolynomial σ ℝ := F - homogeneousComponent 2 F
  have hR_deg : ∀ α ∈ (C (1 / 2 : ℝ) * R).support, 3 ≤ α.degree := fun α hα ↦ by
    rw [mem_support_iff, coeff_C_mul] at hα
    exact support_sub_homogeneousComponent_two_degree_ge_three hF0 hgrad
      (mem_support_iff.mpr (right_ne_zero_of_mul hα))
  obtain ⟨h, hR_eq, hh_deg⟩ := exists_sum_X_mul_of_support_degree_ge (k := 2) hR_deg
  have hR_two : R = 2 * ∑ a : σ, X a * h a := by
    have h2 : (2 : MvPolynomial σ ℝ) * (C (1 / 2 : ℝ) * R) = R := by
      rw [← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num
    rw [← h2, hR_eq]
  have hg_ex : ∀ a : σ, ∃ g : σ → MvPolynomial σ ℝ,
      h a = ∑ b : σ, X b * g b ∧ ∀ b : σ, ∀ γ ∈ (g b).support, 1 ≤ γ.degree := fun a ↦
    exists_sum_X_mul_of_support_degree_ge (k := 1) (hh_deg a)
  choose g hg_eq hg_deg using hg_ex
  let n : ℕ := Fintype.card σ
  let s₁ : MvPolynomial σ ℝ :=
    ∑ a : σ, (C (Real.sqrt (lam / 2)) * X a + C (Real.sqrt (2 / lam)) * h a) ^ 2
  let s_cs : MvPolynomial σ ℝ :=
    C (1 / lam) * ∑ a : σ, ∑ b : σ, ∑ c : σ, (X b * g a b - X c * g a c) ^ 2
  let s₂ : MvPolynomial σ ℝ := P_quad + s₁ + s_cs
  let q : σ → MvPolynomial σ ℝ := fun b ↦
    C (lam / 2) - C (2 * (n : ℝ) / lam) * ∑ a : σ, g a b ^ 2
  have hs₁_sos : IsSumSq s₁ := IsSumSq.sum_sq Finset.univ _
  have hs_cs_sos : IsSumSq s_cs := by
    refine (isSumSq_C_of_nonneg (by positivity)).mul ?_
    refine IsSumSq.sum fun a _ ↦ IsSumSq.sum fun b _ ↦ ?_
    exact IsSumSq.sum_sq Finset.univ fun c ↦ X b * g a b - X c * g a c
  have hs₂_sos : IsSumSq s₂ := (hP_sos.add hs₁_sos).add hs_cs_sos
  have hsq_half : C (Real.sqrt (lam / 2)) ^ 2 = (C (lam / 2) : MvPolynomial σ ℝ) := by
    rw [← map_pow, Real.sq_sqrt (by positivity)]
  have hsq_inv : C (Real.sqrt (2 / lam)) ^ 2 = (C (2 / lam) : MvPolynomial σ ℝ) := by
    rw [← map_pow, Real.sq_sqrt (by positivity)]
  have hmul_sqrt : C (Real.sqrt (lam / 2)) * C (Real.sqrt (2 / lam)) = (1 : MvPolynomial σ ℝ) := by
    rw [← map_mul, ← Real.sqrt_mul (by positivity),
      show lam / 2 * (2 / lam) = 1 by field_simp [hlam_pos.ne'], Real.sqrt_one, map_one]
  have hs₁_exp : s₁ = C (lam / 2) * (∑ a : σ, X a ^ 2) + R + C (2 / lam) * ∑ a : σ, h a ^ 2 := by
    have hterm : ∀ a : σ,
        (C (Real.sqrt (lam / 2)) * X a + C (Real.sqrt (2 / lam)) * h a) ^ 2 =
          C (lam / 2) * X a ^ 2 + 2 * (X a * h a) + C (2 / lam) * h a ^ 2 := fun a ↦ by
      calc (C (Real.sqrt (lam / 2)) * X a + C (Real.sqrt (2 / lam)) * h a) ^ 2
          = C (Real.sqrt (lam / 2)) ^ 2 * X a ^ 2 +
              2 * (C (Real.sqrt (lam / 2)) * C (Real.sqrt (2 / lam))) * (X a * h a) +
              C (Real.sqrt (2 / lam)) ^ 2 * h a ^ 2 := by ring
        _ = C (lam / 2) * X a ^ 2 + 2 * (X a * h a) + C (2 / lam) * h a ^ 2 := by
            rw [hsq_half, hsq_inv, hmul_sqrt, mul_one]
    simp only [s₁, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hR_two]
  have hs_cs_exp : s_cs =
      C (2 * (n : ℝ) / lam) * (∑ b : σ, X b ^ 2 * ∑ a : σ, g a b ^ 2) -
        C (2 / lam) * ∑ a : σ, h a ^ 2 := by
    have hinner : ∀ a : σ,
        ∑ b : σ, ∑ c : σ, (X b * g a b - X c * g a c) ^ 2 =
          2 * C (n : ℝ) * (∑ b : σ, X b ^ 2 * g a b ^ 2) - 2 * h a ^ 2 := fun a ↦ by
      rw [sum_sq_sub_eq_card_mul_sum_sq_sub_sum_sq (fun b ↦ X b * g a b), ← hg_eq a]
      congr 2; exact Finset.sum_congr rfl fun b _ ↦ mul_pow _ _ _
    simp only [s_cs, hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    have hswap : ∑ a : σ, ∑ b : σ, X b ^ 2 * g a b ^ 2 =
        ∑ b : σ, X b ^ 2 * ∑ a : σ, g a b ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
    have hc1 : C (1 / lam) * (2 * C (n : ℝ)) = (C (2 * (n : ℝ) / lam) : MvPolynomial σ ℝ) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_mul]; congr 1; ring
    have hc2 : C (1 / lam) * 2 = (C (2 / lam) : MvPolynomial σ ℝ) := by
      rw [← map_ofNat C 2, ← map_mul]; congr 1; ring
    rw [← mul_assoc, hc1, hswap, ← mul_assoc, hc2]
  have hsum_q : ∑ b : σ, X b ^ 2 * q b =
      C (lam / 2) * (∑ b : σ, X b ^ 2) -
        C (2 * (n : ℝ) / lam) * ∑ b : σ, X b ^ 2 * ∑ a : σ, g a b ^ 2 := by
    simp only [q, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
  have hF_eq : F = s₂ + ∑ b : σ, X b ^ 2 * q b := by
    have hlam2 : (C (lam / 2) : MvPolynomial σ ℝ) + C (lam / 2) = C lam := by
      rw [← map_add]; congr 1; ring
    calc F = homogeneousComponent 2 F + R := by simp [R]
      _ = P_quad + C lam * (∑ a : σ, X a ^ 2) + R := by rw [hQ_split]
      _ = P_quad + (C (lam / 2) + C (lam / 2)) * (∑ a : σ, X a ^ 2) + R := by rw [hlam2]
      _ = s₂ + ∑ b : σ, X b ^ 2 * q b := by simp only [s₂, hs₁_exp, hs_cs_exp, hsum_q]; ring
  have hq0 : ∀ b : σ, eval (0 : σ → ℝ) (q b) = lam / 2 := fun b ↦ by
    have hg0 : ∀ a : σ, eval (0 : σ → ℝ) (g a b) = 0 := fun a ↦ by
      rw [eval_zero_eq_coeff_zero]; by_contra hne
      have hge := hg_deg a b 0 (mem_support_iff.mpr hne); simp at hge
    simp only [q, map_sub, map_mul, eval_C, map_sum, map_pow, hg0]
    norm_num
  exact ⟨lam / 2, s₂, q, half_pos hlam_pos, hs₂_sos, hq0, hF_eq⟩

private def idealAddSOSSubsemiring (I : Ideal (MvPolynomial σ ℝ)) :
    Subsemiring (MvPolynomial σ ℝ) where
  carrier := {q | ∃ g ∈ I, ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧ q = g + s}
  zero_mem' := ⟨0, I.zero_mem, 0, IsSumSq.zero, by simp⟩
  one_mem' := ⟨0, I.zero_mem, 1, IsSumSq.one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, s₁, hs₁, rfl⟩ ⟨g₂, hg₂, s₂, hs₂, rfl⟩
    exact ⟨g₁ + g₂, I.add_mem hg₁ hg₂, s₁ + s₂, hs₁.add hs₂, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, s₁, hs₁, rfl⟩ ⟨g₂, hg₂, s₂, hs₂, rfl⟩
    refine ⟨g₁ * g₂ + g₁ * s₂ + s₁ * g₂,
      I.add_mem (I.add_mem (I.mul_mem_right g₂ hg₁) (I.mul_mem_right s₂ hg₁))
        (I.mul_mem_left s₁ hg₂),
      s₁ * s₂, hs₁.mul hs₂, by ring⟩

private lemma mem_ideal_add_isSumSq_of_isCompact_forall_eval_pos [Finite σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ)
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    {q : MvPolynomial σ ℝ}
    (hpos : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), 0 < eval x q) :
    ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧ q = g + s := by
  let I : Ideal (MvPolynomial σ ℝ) := Ideal.span (Set.range p)
  let G : Set (MvPolynomial σ ℝ) := Set.range p ∪ (fun r ↦ -r) '' Set.range p
  have hG_fin : G.Finite := (Set.finite_range p).union ((Set.finite_range p).image _)
  have hK_eq : basicClosedSet G = MvPolynomial.zeroLocus ℝ I := by
    ext x; rw [mem_basicClosedSet_iff, mem_zeroLocus_span_range_iff]
    refine ⟨fun hx j ↦ ?_, fun hx r hr ↦ ?_⟩
    · have h1 := hx (p j) (Or.inl ⟨j, rfl⟩)
      have h2 := hx (-p j) (Or.inr ⟨p j, ⟨j, rfl⟩, rfl⟩)
      rw [map_neg] at h2; linarith
    · rcases hr with ⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
      · rw [hx j]
      · rw [map_neg, hx j, neg_zero]
  have hq_pre := MvPolynomial.mem_preorderingClosure_of_isCompact_of_forall_eval_pos hG_fin
    (hK_eq ▸ hVc) (fun x hx ↦ hpos x (hK_eq ▸ hx))
  have hle : Subsemiring.preorderingClosure G ≤ idealAddSOSSubsemiring I := by
    refine Subsemiring.preorderingClosure_le_iff.mpr ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩
    · exact ⟨0, I.zero_mem, s, Subsemiring.mem_sumSq.mp hs, by simp⟩
    · rcases hr with ⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
      · exact ⟨p j, Ideal.subset_span ⟨j, rfl⟩, 0, IsSumSq.zero, by simp⟩
      · exact ⟨-p j, I.neg_mem (Ideal.subset_span ⟨j, rfl⟩), 0, IsSumSq.zero, by simp⟩
  exact hle hq_pre

private lemma boundaryHessian_mem_idealAddSOS_at_zero [Fintype σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ) (F : MvPolynomial σ ℝ)
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hF0 : eval (0 : σ → ℝ) F = 0)
    (hgrad : ∀ i : σ, eval (0 : σ → ℝ) (pderiv i F) = 0)
    (hpos : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), x ≠ 0 → 0 < eval x F)
    (hhess : ∀ v : σ → ℝ, v ≠ 0 →
      0 < dotProduct v (((hessianMatrix F).map (eval (0 : σ → ℝ))) *ᵥ v)) :
    ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧ F = g + s := by
  classical
  let V : Set (σ → ℝ) := MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))
  obtain ⟨lam, s₂, q, hlam_pos, hs₂_sos, hq0, hF_decomp⟩ :=
    local_sos_decomp_of_posDef_hessian hF0 hgrad hhess
  let S : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  have hS_eval : ∀ x : σ → ℝ, eval x S = ∑ i : σ, x i ^ 2 := fun x ↦ by simp [S]
  obtain ⟨B_S, hBS⟩ := (hVc.image (continuous_eval S)).bddAbove
  let M_S : ℝ := max B_S 0
  let R2 : ℝ := M_S + 1
  have hR2_pos : 0 < R2 := by dsimp only [R2, M_S]; positivity
  have hS_le : ∀ x ∈ V, eval x S ≤ M_S := fun x hx ↦ (hBS ⟨x, hx, rfl⟩).trans (le_max_left B_S 0)
  have hopen : IsOpen (⋂ b : σ, {x : σ → ℝ | lam / 2 < eval x (q b)}) :=
    isOpen_iInter_of_finite fun b ↦ isOpen_lt continuous_const (continuous_eval (q b))
  have h0_mem : (0 : σ → ℝ) ∈ ⋂ b : σ, {x : σ → ℝ | lam / 2 < eval x (q b)} :=
    Set.mem_iInter.mpr fun b ↦ by
      change lam / 2 < eval (0 : σ → ℝ) (q b); rw [hq0 b]; exact half_lt_self hlam_pos
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let δ_sq : ℝ := min ((δ₁ / 2) ^ 2) (R2 / 2)
  have hδ_pos : 0 < δ_sq := lt_min (by positivity) (by positivity)
  have hδ_le_R2 : δ_sq ≤ R2 / 2 := min_le_right _ _
  have hq_near : ∀ x : σ → ℝ, eval x S ≤ δ_sq → ∀ b : σ, lam / 2 < eval x (q b) := fun x hx b ↦ by
    have hdist : dist x (0 : σ → ℝ) < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]; intro i; rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      have hxi_sq : x i ^ 2 ≤ (δ₁ / 2) ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans
          ((hS_eval x).symm ▸ hx.trans (min_le_left _ _))
      have habs : |x i| ≤ δ₁ / 2 := by
        rw [← Real.sqrt_sq (abs_nonneg (x i)), sq_abs, show δ₁ / 2 = Real.sqrt ((δ₁ / 2) ^ 2) from
          (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt hxi_sq
      linarith
    exact Set.mem_iInter.mp (hball (Metric.mem_ball.mpr hdist)) b
  have hq_bdd : ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ b : σ, ∀ x ∈ V, -M_q ≤ eval x (q b) := by
    have hlow : ∀ b : σ, ∃ L_b : ℝ, ∀ x ∈ V, L_b ≤ eval x (q b) := fun b ↦ by
      obtain ⟨L_b, hLb⟩ := (hVc.image (continuous_eval (q b))).bddBelow
      exact ⟨L_b, fun x hx ↦ hLb ⟨x, hx, rfl⟩⟩
    choose L hL using hlow
    refine ⟨∑ b : σ, max (-L b) 0, Finset.sum_nonneg fun b _ ↦ le_max_right _ _, fun b x hx ↦ ?_⟩
    have hle : -L b ≤ ∑ c : σ, max (-L c) 0 := (le_max_left (-L b) 0).trans
      (Finset.single_le_sum (fun c _ ↦ le_max_right (-L c) 0) (Finset.mem_univ b))
    linarith [hL b x hx]
  obtain ⟨M_q, hMq_nn, hMq⟩ := hq_bdd
  let K_out : Set (σ → ℝ) := V ∩ {x : σ → ℝ | δ_sq ≤ eval x S}
  have hK_comp : IsCompact K_out :=
    hVc.inter_right (isClosed_le continuous_const (continuous_eval S))
  obtain ⟨m_out, hm_pos, hm_le⟩ : ∃ m_out : ℝ, 0 < m_out ∧ ∀ x ∈ K_out, m_out ≤ eval x F := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hne (continuous_eval F).continuousOn
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
        have h1 : δ_sq ≤ eval x₀ S := hx₀.2; rw [h0, hS_eval] at h1; simp at h1; linarith
      exact ⟨eval x₀ F, hpos x₀ hx₀.1 hx₀_ne, fun x hx ↦ hmin hx⟩
  let ρ : ℝ := 1 - δ_sq / R2
  have hρ_nn : 0 ≤ ρ := by
    have hdiv : δ_sq / R2 ≤ 1 / 2 := (div_le_iff₀ hR2_pos).mpr (by linarith)
    dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by
    have hdiv : 0 < δ_sq / R2 := div_pos hδ_pos hR2_pos; dsimp only [ρ]; linarith
  let target : ℝ := min (1 / 2) (m_out / (2 * R2 * (M_q + 1)))
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).eventually
    (Iio_mem_nhds (lt_min (by positivity) (by positivity) : 0 < target))).exists
  have hρ_pow : ρ ^ (2 * k) < target :=
    (pow_le_pow_of_le_one hρ_nn hρ_lt.le (by omega : k ≤ 2 * k)).trans_lt hk
  let ψ : MvPolynomial σ ℝ := (1 - C (1 / R2) * S) ^ (2 * k)
  let A : MvPolynomial σ ℝ := C (1 / R2) * ∑ j ∈ Finset.range (2 * k), (1 - C (1 / R2) * S) ^ j
  have hψ_sos : IsSumSq ψ := by
    rw [show ψ = ((1 - C (1 / R2) * S) ^ k) ^ 2 by
      dsimp only [ψ]; rw [← pow_mul, Nat.mul_comm k 2]]
    exact (IsSquare.sq _).isSumSq
  have hSA : S * A = 1 - ψ := by
    have hgeom := geom_sum_mul_neg (1 - C (1 / R2) * S) (2 * k)
    rw [show (1 : MvPolynomial σ ℝ) - (1 - C (1 / R2) * S) = C (1 / R2) * S by ring] at hgeom
    calc S * A = (∑ j ∈ Finset.range (2 * k), (1 - C (1 / R2) * S) ^ j) * (C (1 / R2) * S) := by
          dsimp only [A]; ring
      _ = 1 - ψ := hgeom
  let G : σ → MvPolynomial σ ℝ := fun b ↦ ψ * q b + A * F
  have hF_blend : F = ψ * s₂ + ∑ b : σ, X b ^ 2 * G b := by
    have hsumG : ∑ b : σ, X b ^ 2 * G b = ψ * (∑ b : σ, X b ^ 2 * q b) + S * A * F := by
      simp only [G, mul_add, Finset.sum_add_distrib, S, Finset.sum_mul]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      · exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsumG, hSA]
    calc F = ψ * F + (1 - ψ) * F := by ring
      _ = ψ * (s₂ + ∑ b : σ, X b ^ 2 * q b) + (1 - ψ) * F := by rw [← hF_decomp]
      _ = ψ * s₂ + (ψ * ∑ b : σ, X b ^ 2 * q b + (1 - ψ) * F) := by ring
  have hG_pos : ∀ b : σ, ∀ x ∈ V, 0 < eval x (G b) := fun b x hxV ↦ by
    let t : ℝ := eval x S
    have ht_lt : t < R2 := (hS_le x hxV).trans_lt (by dsimp only [R2]; linarith)
    have h1t_pos : 0 < 1 - t / R2 := by
      have : t / R2 < 1 := (div_lt_one hR2_pos).mpr ht_lt; linarith
    have hψ_ev : eval x ψ = (1 - t / R2) ^ (2 * k) := by simp [ψ, t, div_eq_inv_mul]
    have hψ_pos : 0 < eval x ψ := by rw [hψ_ev]; exact pow_pos h1t_pos _
    have hA_ev : eval x A = (1 / R2) * ∑ j ∈ Finset.range (2 * k), (1 - t / R2) ^ j := by
      simp [A, t, div_eq_inv_mul]
    have hA_nn : 0 ≤ eval x A := by
      rw [hA_ev]; exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg h1t_pos.le _)
    have hF_nn : 0 ≤ eval x F := by
      by_cases hx0 : x = 0
      · subst hx0; rw [hF0]
      · exact (hpos x hxV hx0).le
    rw [show eval x (G b) = eval x ψ * eval x (q b) + eval x A * eval x F by simp [G]]
    by_cases ht_le : t ≤ δ_sq
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hψ_pos (lt_trans (half_pos hlam_pos) (hq_near x ht_le b)))
        (mul_nonneg hA_nn hF_nn)
    · push Not at ht_le
      have hFx : m_out ≤ eval x F := hm_le x ⟨hxV, ht_le.le⟩
      have h1t_le : 1 - t / R2 ≤ ρ := by
        dsimp only [ρ]; linarith [div_le_div_of_nonneg_right ht_le.le hR2_pos.le]
      have hψ_le : eval x ψ ≤ ρ ^ (2 * k) := hψ_ev ▸ pow_le_pow_left₀ h1t_pos.le h1t_le _
      have hψ_half : eval x ψ < 1 / 2 := hψ_le.trans_lt (hρ_pow.trans_le (min_le_left _ _))
      have hSA_ev : t * eval x A = 1 - eval x ψ := by simpa [t] using congrArg (eval x) hSA
      have hA_ge : 1 / (2 * R2) ≤ eval x A := by
        have h1 : 1 / 2 < t * eval x A := by linarith
        have h2 : t * eval x A ≤ R2 * eval x A := mul_le_mul_of_nonneg_right ht_lt.le hA_nn
        rw [div_le_iff₀ (by positivity)]; linarith
      have hterm1 : -(ρ ^ (2 * k) * M_q) ≤ eval x ψ * eval x (q b) := by
        have h1 := mul_le_mul_of_nonneg_left (hMq b x hxV) hψ_pos.le
        have h2 := neg_le_neg (mul_le_mul_of_nonneg_right hψ_le hMq_nn)
        linarith
      have hterm2 : m_out / (2 * R2) ≤ eval x A * eval x F := by
        have h1 : (1 / (2 * R2)) * m_out ≤ eval x A * eval x F :=
          mul_le_mul hA_ge hFx hm_pos.le hA_nn
        linarith [show (1 / (2 * R2)) * m_out = m_out / (2 * R2) by ring]
      have hsmall : ρ ^ (2 * k) * M_q < m_out / (2 * R2) := by
        have h1 : ρ ^ (2 * k) * (M_q + 1) < m_out / (2 * R2) := by
          have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * R2 * (M_q + 1))).mp
            (hρ_pow.trans_le (min_le_right _ _))
          rw [lt_div_iff₀ (by positivity : 0 < 2 * R2)]
          have hmul2 : ρ ^ (2 * k) * (M_q + 1) * (2 * R2) =
              ρ ^ (2 * k) * (2 * R2 * (M_q + 1)) := by ring
          linarith
        have h2 : ρ ^ (2 * k) * M_q ≤ ρ ^ (2 * k) * (M_q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ_nn _)
        linarith
      linarith
  let M_ring := idealAddSOSSubsemiring (Ideal.span (Set.range p))
  have hG_mem : ∀ b : σ, G b ∈ M_ring := fun b ↦
    mem_ideal_add_isSumSq_of_isCompact_forall_eval_pos p hVc (hG_pos b)
  have hψs₂_mem : ψ * s₂ ∈ M_ring :=
    ⟨0, (Ideal.span (Set.range p)).zero_mem, ψ * s₂, hψ_sos.mul hs₂_sos, by simp⟩
  have hsum_mem : ∑ b : σ, X b ^ 2 * G b ∈ M_ring := sum_mem fun b _ ↦ M_ring.mul_mem
    ⟨0, (Ideal.span (Set.range p)).zero_mem, X b ^ 2, (IsSquare.sq (X b)).isSumSq, by simp⟩
    (hG_mem b)
  exact hF_blend ▸ M_ring.add_mem hψs₂_mem hsum_mem

/-- **Marshall–Nie Boundary-Hessian Exact SOS Theorem**: if
`V = MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))` is compact and `F : MvPolynomial σ ℝ`
vanishes together with all first partial derivatives at `u : σ → ℝ`, is strictly positive on
`V \ {u}`, and has strictly positive definite Hessian `(hessianMatrix F).map (eval u)` on `σ → ℝ`,
then `F = g + s` for some `g ∈ Ideal.span (Set.range p)` and `s` with `IsSumSq s`. -/
theorem boundaryHessian_mem_idealAddSOS [Fintype σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ) (F : MvPolynomial σ ℝ) {u : σ → ℝ}
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hF0 : eval u F = 0)
    (hgrad : ∀ i : σ, eval u (pderiv i F) = 0)
    (hpos : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), x ≠ u → 0 < eval x F)
    (hhess : ∀ v : σ → ℝ, v ≠ 0 →
      0 < dotProduct v (((hessianMatrix F).map (eval u)) *ᵥ v)) :
    ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧ F = g + s := by
  by_cases hσ : Nonempty σ
  · let e := translateEquiv u
    let p' : Fin m → MvPolynomial σ ℝ := fun j ↦ e (p j)
    let F' : MvPolynomial σ ℝ := e F
    have hVc' : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p'))) := by
      rw [zeroLocus_translateEquiv_eq]; exact hVc.image (continuous_id.sub continuous_const)
    have hF0' : eval (0 : σ → ℝ) F' = 0 := by
      rw [show F' = e F from rfl, eval_translateEquiv, zero_add]; exact hF0
    have hgrad' : ∀ i : σ, eval (0 : σ → ℝ) (pderiv i F') = 0 := fun i ↦ by
      rw [show F' = e F from rfl, pderiv_translateEquiv, eval_translateEquiv, zero_add]
      exact hgrad i
    have hpos' : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p')),
        x ≠ 0 → 0 < eval x F' := fun x hx hx0 ↦ by
      rw [zeroLocus_translateEquiv_eq] at hx
      obtain ⟨y, hyV, rfl⟩ := hx
      simpa [F', e, eval_translateEquiv] using hpos y hyV (fun h ↦ hx0 (sub_eq_zero.mpr h))
    have hhess' : ∀ v : σ → ℝ, v ≠ 0 →
        0 < dotProduct v (((hessianMatrix F').map (eval (0 : σ → ℝ))) *ᵥ v) := fun v hv ↦ by
      rw [hessianMatrix_translateEquiv_eval_zero]; exact hhess v hv
    obtain ⟨g', hg', s', hs', hEq'⟩ :=
      boundaryHessian_mem_idealAddSOS_at_zero p' F' hVc' hF0' hgrad' hpos' hhess'
    refine ⟨e.symm g', mem_ideal_span_range_translateEquiv_symm p u hg', e.symm s',
      isSumSq_map_algEquiv hs', ?_⟩
    simpa [F', e, map_add] using congrArg e.symm hEq'
  · have hF_zero : F = 0 := by
      ext α; have hα0 : α = 0 := Finsupp.ext fun i ↦ (hσ ⟨i⟩).elim; subst hα0
      have hu0 : u = 0 := funext fun i ↦ (hσ ⟨i⟩).elim
      have h0 : F.coeff 0 = 0 := by rw [← eval_zero_eq_coeff_zero, ← hu0, hF0]
      simp [h0]
    exact ⟨0, (Ideal.span (Set.range p)).zero_mem, 0, IsSumSq.zero, by simp [hF_zero]⟩

private lemma eval_pderiv_sq_eq_zero {p : MvPolynomial σ ℝ} {u : σ → ℝ}
    (hp : eval u p = 0) (i : σ) : eval u (pderiv i (p ^ 2)) = 0 := by
  rw [pderiv_pow]; simp [hp]

private lemma eval_hessianMatrix_sq_apply {p : MvPolynomial σ ℝ} {u : σ → ℝ}
    (hp : eval u p = 0) (a b : σ) :
    eval u (hessianMatrix (p ^ 2) a b) = 2 * eval u (pderiv a p) * eval u (pderiv b p) := by
  rw [hessianMatrix_apply, pderiv_pow, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
    mul_assoc, ← C_eq_natCast, pderiv_C_mul, pderiv_mul]
  simp [hp]; ring

private lemma abs_eval_le_of_support_degree_ge_three [Fintype σ] {R : MvPolynomial σ ℝ}
    (hR : ∀ α ∈ R.support, 3 ≤ α.degree) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ x : σ → ℝ, ∑ i : σ, x i ^ 2 ≤ 1 →
      |eval x R| ≤ C_R * (Real.sqrt (∑ i : σ, x i ^ 2)) ^ 3 := by
  refine ⟨∑ α ∈ R.support, |R.coeff α|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  let r : ℝ := Real.sqrt (∑ i : σ, x i ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le1 : r ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  have hxi_le : ∀ i : σ, |x i| ≤ r := fun i ↦ by
    have hsq : x i ^ 2 ≤ r ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    rw [← Real.sqrt_sq (abs_nonneg (x i)), sq_abs, ← Real.sqrt_sq hr_nn]
    exact Real.sqrt_le_sqrt hsq
  conv_lhs => rw [R.as_sum, map_sum]
  calc |∑ α ∈ R.support, eval x (monomial α (R.coeff α))|
      ≤ ∑ α ∈ R.support, |eval x (monomial α (R.coeff α))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ R.support, |R.coeff α| * r ^ 3 := Finset.sum_le_sum fun α hα ↦ ?_
    _ = (∑ α ∈ R.support, |R.coeff α|) * r ^ 3 := (Finset.sum_mul _ _ _).symm
  rw [eval_monomial, abs_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod_le : ∏ i : σ, |x i ^ α i| ≤ ∏ i : σ, r ^ α i :=
    Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxi_le i) _
  have hprod_r : ∏ i : σ, r ^ α i = r ^ α.degree := by
    rw [Finset.prod_pow_eq_pow_sum]; congr 1
    exact (Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  exact hprod_le.trans (hprod_r ▸ pow_le_pow_of_le_one hr_nn hr_le1 (hR α hα))

private lemma hessian_add_penalty_quad [Fintype σ] {m : ℕ}
    {p : Fin m → MvPolynomial σ ℝ} {L₀ : MvPolynomial σ ℝ} {u : σ → ℝ}
    (hpu : ∀ j : Fin m, eval u (p j) = 0) (K : ℕ) (v : σ → ℝ) :
    let L_K := L₀ + C (K : ℝ) * ∑ j : Fin m, p j ^ 2
    let H₀ := (hessianMatrix L₀).map (eval u)
    let J := TauCeti.jacobiMatrixAt p u
    dotProduct v (((hessianMatrix L_K).map (eval u)) *ᵥ v) =
      dotProduct v (H₀ *ᵥ v) + 2 * (K : ℝ) * ∑ j : Fin m, (J *ᵥ v) j ^ 2 := by
  intro L_K H₀ J
  have hH_entry : ∀ a b : σ,
      eval u (hessianMatrix L_K a b) = H₀ a b + 2 * (K : ℝ) * ∑ j : Fin m, J j a * J j b := by
    intro a b
    simp only [L_K, map_add, H₀, Matrix.map_apply, hessianMatrix_apply, pderiv_C_mul,
      map_sum, map_mul, eval_C]
    congr 1
    have hsum : ∑ j : Fin m, eval u (pderiv a (pderiv b (p j ^ 2))) =
        ∑ j : Fin m, 2 * J j a * J j b := Finset.sum_congr rfl fun j _ ↦ by
      simpa [hessianMatrix_apply, J, TauCeti.jacobiMatrixAt_apply] using
        eval_hessianMatrix_sq_apply (hpu j) a b
    rw [hsum, show ∑ j : Fin m, 2 * J j a * J j b = 2 * ∑ j : Fin m, J j a * J j b by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    ring
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, hH_entry, add_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  have h1 : ∑ x : σ, v x * ∑ y : σ, (2 * (K : ℝ) * ∑ j : Fin m, J j x * J j y) * v y =
      ∑ x : σ, ∑ y : σ, ∑ j : Fin m, 2 * (K : ℝ) * (v x * J j x * J j y * v y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : 2 * (K : ℝ) * ∑ j : Fin m, (∑ i : σ, J j i * v i) ^ 2 =
      ∑ x : σ, ∑ y : σ, ∑ j : Fin m, 2 * (K : ℝ) * (v x * J j x * J j y * v y) := by
    have hsq : ∀ j : Fin m, (∑ i : σ, J j i * v i) ^ 2 =
        ∑ x : σ, ∑ y : σ, v x * J j x * J j y * v y := fun j ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h1, h2]

private lemma hessian_sum_sq_sub_apply [Fintype σ] (u : σ → ℝ) (a b : σ) :
    eval u (hessianMatrix (∑ j : σ, (X j - C (u j)) ^ 2) a b) =
      @ite ℝ (a = b) (Classical.propDecidable _) 2 0 := by
  classical
  simp only [hessianMatrix_sum, Matrix.sum_apply, map_sum]
  have hterm : ∀ j : σ, eval u (hessianMatrix ((X j - C (u j)) ^ 2) a b) =
      if j = a ∧ j = b then 2 else 0 := fun j ↦ by
    rw [eval_hessianMatrix_sq_apply (by simp), map_sub, pderiv_C, sub_zero,
      map_sub, pderiv_C, sub_zero]
    by_cases hja : j = a <;> by_cases hjb : j = b
    · subst hja; subst hjb; simp
    · subst hja; simp [pderiv_X_of_ne hjb, hjb]
    · subst hjb; simp [pderiv_X_of_ne hja, hja]
    · simp [pderiv_X_of_ne hja, hja]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hite : @ite ℝ (a = a) (Classical.propDecidable _) 2 0 = 2 := by simp
    rw [hite, Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have hite : @ite ℝ (a = b) (Classical.propDecidable _) 2 0 = 0 := by simp [hab]
    rw [hite]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      absurd (h1.symm.trans h2) hab

/-- **Coercive Marshall–Nie Exact SOS Representation under Unique Minimizer + KKT + SSOSC**:
let `V = MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))` be compact and suppose `f` attains
its unique global minimum on `V` at `u ∈ V`, with Lagrange multipliers `lam` satisfying KKT
stationarity and the strict second-order sufficiency condition (SSOSC) on the tangent space at `u`.
Then there exist `ε > 0`, `g ∈ Ideal.span (Set.range p)`, and `s` with `IsSumSq s` such that
`f - C (eval u f) - C ε * ∑ i, (X i - C (u i)) ^ 2 = g + s`. -/
theorem exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc [Fintype σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) {u : σ → ℝ}
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hu : u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)))
    (hstrict : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), x ≠ u →
      eval u f < eval x f)
    (lam : Fin m → ℝ)
    (hKKT : ∀ i : σ, eval u (pderiv i (f - ∑ j, C (lam j) * p j)) = 0)
    (hSSOSC : ∀ v : σ → ℝ, v ≠ 0 →
      (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
      0 < dotProduct v (((hessianMatrix (f - ∑ j, C (lam j) * p j)).map (eval u)) *ᵥ v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧
      f - C (eval u f) - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 = g + s := by
  by_cases hσ : Nonempty σ
  · let V : Set (σ → ℝ) := MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))
    have hpu : ∀ j : Fin m, eval u (p j) = 0 := (mem_zeroLocus_span_range_iff p).mp hu
    let L₀ : MvPolynomial σ ℝ := f - C (eval u f) - ∑ j : Fin m, C (lam j) * p j
    have hL₀_eq : L₀ = (f - ∑ j : Fin m, C (lam j) * p j) - C (eval u f) := by
      dsimp only [L₀]; ring
    have hL₀_pderiv : ∀ i : σ, eval u (pderiv i L₀) = 0 := fun i ↦ by
      rw [hL₀_eq, map_sub, pderiv_C, sub_zero]; exact hKKT i
    have hL₀_hess : hessianMatrix L₀ = hessianMatrix (f - ∑ j : Fin m, C (lam j) * p j) := by
      rw [hL₀_eq, hessianMatrix_sub, hessianMatrix_C, sub_zero]
    let H₀ : Matrix σ σ ℝ := (hessianMatrix L₀).map (eval u)
    let J : Matrix (Fin m) σ ℝ := TauCeti.jacobiMatrixAt p u
    obtain ⟨K, hK⟩ := finsler_posDef_of_pos_on_ker H₀ J fun v hv hJv ↦ by
      rw [show H₀ = (hessianMatrix (f - ∑ j : Fin m, C (lam j) * p j)).map (eval u) by
        simp [H₀, hL₀_hess]]
      exact hSSOSC v hv fun j ↦ by
        simpa [J, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply] using congrFun hJv j
    let L_K : MvPolynomial σ ℝ := L₀ + C (K : ℝ) * ∑ j : Fin m, p j ^ 2
    have hLK_eval_V : ∀ x ∈ V, eval x L_K = eval x f - eval u f := fun x hx ↦ by
      have hpx : ∀ j : Fin m, eval x (p j) = 0 := (mem_zeroLocus_span_range_iff p).mp hx
      simp [L_K, L₀, hpx]
    have hLK_u : eval u L_K = 0 := by rw [hLK_eval_V u hu, sub_self]
    have hLK_grad : ∀ i : σ, eval u (pderiv i L_K) = 0 := fun i ↦ by
      simp only [L_K, map_add, pderiv_C_mul, map_sum, map_mul, hL₀_pderiv i, zero_add]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ eval_pderiv_sq_eq_zero (hpu j) i)
    obtain ⟨c₀, _, hc₀_le⟩ := exists_pos_quad_lower_bound fun v hv ↦ by
      rw [hessian_add_penalty_quad hpu K v]; exact hK v hv
    let L_shift : MvPolynomial σ ℝ := translateEquiv u L_K
    have hLs_0 : eval (0 : σ → ℝ) L_shift = 0 := by
      rw [show L_shift = translateEquiv u L_K from rfl, eval_translateEquiv, zero_add]; exact hLK_u
    have hLs_grad : ∀ i : σ, eval (0 : σ → ℝ) (pderiv i L_shift) = 0 := fun i ↦ by
      rw [show L_shift = translateEquiv u L_K from rfl, pderiv_translateEquiv,
        eval_translateEquiv, zero_add]
      exact hLK_grad i
    let Q_s : MvPolynomial σ ℝ := homogeneousComponent 2 L_shift
    let R_s : MvPolynomial σ ℝ := L_shift - Q_s
    obtain ⟨C_R, _, hCR⟩ := abs_eval_le_of_support_degree_ge_three
      (fun α hα ↦ support_sub_homogeneousComponent_two_degree_ge_three hLs_0 hLs_grad hα)
    have hQs_ge : ∀ y : σ → ℝ, (c₀ / 2) * ∑ i : σ, y i ^ 2 ≤ eval y Q_s := fun y ↦ by
      have hQ_eval : eval y Q_s =
          (1 / 2 : ℝ) * dotProduct y (((hessianMatrix L_K).map (eval u)) *ᵥ y) := by
        rw [show Q_s = homogeneousComponent 2 L_shift from rfl,
          homogeneousComponent_two_eq_hessian L_shift]
        simp only [map_mul, eval_C, map_sum, eval_X, dotProduct, Matrix.mulVec, Matrix.map_apply]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        have heq := congrFun (congrFun (hessianMatrix_translateEquiv_eval_zero u L_K) a) b
        simp only [Matrix.map_apply] at heq; rw [heq]; ring
      rw [hQ_eval]; linarith [hc₀_le y]
    let δ : ℝ := min 1 (c₀ / (4 * (C_R + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hLK_near : ∀ x : σ → ℝ, ∑ i : σ, (x i - u i) ^ 2 ≤ δ ^ 2 →
        (c₀ / 4) * ∑ i : σ, (x i - u i) ^ 2 ≤ eval x L_K := fun x hx ↦ by
      let y : σ → ℝ := x - u
      have hsum_le1 : ∑ i : σ, y i ^ 2 ≤ 1 :=
        hx.trans (by nlinarith [show δ ≤ 1 from min_le_left _ _])
      let r : ℝ := Real.sqrt (∑ i : σ, y i ^ 2)
      have hr_sq : r ^ 2 = ∑ i : σ, y i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hr_leδ : r ≤ δ := by
        rw [show δ = Real.sqrt (δ ^ 2) from (Real.sqrt_sq hδ_pos.le).symm]
        exact Real.sqrt_le_sqrt hx
      have hCR_r : C_R * r ≤ c₀ / 4 := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (C_R + 1))).mp
          (hr_leδ.trans (min_le_right _ _))
        nlinarith [Real.sqrt_nonneg (∑ i : σ, y i ^ 2)]
      have hLK_eq : eval x L_K = eval y Q_s + eval y R_s := by
        have h1 : eval y L_shift = eval x L_K := by simp [L_shift, eval_translateEquiv, y]
        rw [← h1, show L_shift = Q_s + R_s by simp [R_s], map_add]
      have hR_ge : -(C_R * r ^ 3) ≤ eval y R_s := (abs_le.mp (hCR y hsum_le1)).1
      have hcube : C_R * r ^ 3 ≤ (c₀ / 4) * ∑ i : σ, y i ^ 2 := by
        calc C_R * r ^ 3 = (C_R * r) * r ^ 2 := by ring
          _ ≤ (c₀ / 4) * r ^ 2 := mul_le_mul_of_nonneg_right hCR_r (sq_nonneg r)
          _ = (c₀ / 4) * ∑ i : σ, y i ^ 2 := by rw [hr_sq]
      have hy_ge : (c₀ / 4) * ∑ i : σ, y i ^ 2 ≤ eval y Q_s + eval y R_s := by
        linarith [hQs_ge y]
      rw [hLK_eq]; exact hy_ge
    let S_u : MvPolynomial σ ℝ := ∑ i : σ, (X i - C (u i)) ^ 2
    have hSu_eval : ∀ x : σ → ℝ, eval x S_u = ∑ i : σ, (x i - u i) ^ 2 := fun x ↦ by simp [S_u]
    obtain ⟨B_S, hBS⟩ := (hVc.image (continuous_eval S_u)).bddAbove
    let M_S : ℝ := max B_S 0
    have hSu_le : ∀ x ∈ V, eval x S_u ≤ M_S := fun x hx ↦
      (hBS ⟨x, hx, rfl⟩).trans (le_max_left B_S 0)
    let K_out : Set (σ → ℝ) := V ∩ {x : σ → ℝ | δ ^ 2 ≤ eval x S_u}
    have hK_comp : IsCompact K_out :=
      hVc.inter_right (isClosed_le continuous_const (continuous_eval S_u))
    obtain ⟨m_out, _, hm_le⟩ : ∃ m_out : ℝ, 0 < m_out ∧ ∀ x ∈ K_out, m_out ≤ eval x L_K := by
      rcases K_out.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, by simp [hemp]⟩
      · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hne (continuous_eval L_K).continuousOn
        have hx₀_ne : x₀ ≠ u := fun h ↦ by
          have h1 : δ ^ 2 ≤ eval x₀ S_u := hx₀.2; rw [h, hSu_eval] at h1; simp at h1; nlinarith
        have hpos₀ : 0 < eval x₀ L_K := by
          rw [hLK_eval_V x₀ hx₀.1]; linarith [hstrict x₀ hx₀.1 hx₀_ne]
        exact ⟨eval x₀ L_K, hpos₀, fun x hx ↦ hmin hx⟩
    let ε : ℝ := min (c₀ / 8) (m_out / (2 * (M_S + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    let F : MvPolynomial σ ℝ := L_K - C ε * S_u
    have hF_u : eval u F = 0 := by simp [F, hLK_u, hSu_eval]
    have hF_grad : ∀ i : σ, eval u (pderiv i F) = 0 := fun i ↦ by
      simp only [F, S_u, map_sub, pderiv_C_mul, map_sum, map_mul, hLK_grad i, zero_sub, neg_eq_zero]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦
        eval_pderiv_sq_eq_zero (by simp) i)
    have hF_pos : ∀ x ∈ V, x ≠ u → 0 < eval x F := fun x hxV hxu ↦ by
      rw [show eval x F = eval x L_K - ε * eval x S_u by simp [F]]
      by_cases hnear : eval x S_u ≤ δ ^ 2
      · have hSu_pos : 0 < eval x S_u :=
          (hSu_eval x).symm ▸ sum_sq_pos_of_ne_zero (sub_ne_zero.mpr hxu)
        have h1 : (c₀ / 4) * eval x S_u ≤ eval x L_K := by
          rw [hSu_eval] at hnear ⊢; exact hLK_near x hnear
        have hε_le : ε ≤ c₀ / 8 := min_le_left _ _
        nlinarith
      · push Not at hnear
        have h1 := hm_le x ⟨hxV, hnear.le⟩
        have h2 := hSu_le x hxV
        have hmul := mul_le_mul_of_nonneg_right (min_le_right (c₀ / 8) (m_out / (2 * (M_S + 1))))
          (by positivity : 0 ≤ M_S + 1)
        have hdiv_eq : m_out / (2 * (M_S + 1)) * (M_S + 1) = m_out / 2 := by
          field_simp [show M_S + 1 ≠ 0 by positivity]
        have h4 : ε * eval x S_u ≤ ε * M_S := mul_le_mul_of_nonneg_left h2 hε_pos.le
        nlinarith [show 0 ≤ M_S from le_max_right _ _]
    have hF_hess : ∀ v : σ → ℝ, v ≠ 0 →
        0 < dotProduct v (((hessianMatrix F).map (eval u)) *ᵥ v) := fun v hv ↦ by
      classical
      have hquad : dotProduct v (((hessianMatrix F).map (eval u)) *ᵥ v) =
          dotProduct v (((hessianMatrix L_K).map (eval u)) *ᵥ v) -
            2 * ε * ∑ i : σ, v i ^ 2 := by
        have hF_entry : ∀ a b : σ, eval u (hessianMatrix F a b) =
            eval u (hessianMatrix L_K a b) -
              ε * (@ite ℝ (a = b) (Classical.propDecidable _) 2 0) := fun a b ↦ by
          simp only [F, map_sub, hessianMatrix_apply, pderiv_C_mul, map_mul, eval_C]
          rw [show (pderiv a) ((pderiv b) S_u) = hessianMatrix S_u a b from rfl,
            hessian_sum_sq_sub_apply]
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, hF_entry, sub_mul, mul_sub,
          Finset.sum_sub_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · have hite : @ite ℝ (a = a) (Classical.propDecidable _) 2 0 = 2 := by simp
          rw [hite]; ring
        · intro b _ hba
          have hite : @ite ℝ (a = b) (Classical.propDecidable _) 2 0 = 0 := by simp [Ne.symm hba]
          rw [hite]; ring
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hquad]
      have hsum_pos := sum_sq_pos_of_ne_zero hv
      have hε_le : ε ≤ c₀ / 8 := min_le_left _ _
      nlinarith [hc₀_le v]
    obtain ⟨g_F, hgF, s, hs, hF_rep⟩ :=
      boundaryHessian_mem_idealAddSOS p F hVc hF_u hF_grad hF_pos hF_hess
    let g : MvPolynomial σ ℝ :=
      g_F + ∑ j : Fin m, C (lam j) * p j - C (K : ℝ) * ∑ j : Fin m, p j ^ 2
    have hg_mem : g ∈ Ideal.span (Set.range p) := by
      refine Ideal.sub_mem _ (Ideal.add_mem _ hgF (Ideal.sum_mem _ fun j _ ↦ ?_))
        (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ ↦ ?_))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      · rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    refine ⟨ε, hε_pos, g, hg_mem, s, hs, ?_⟩
    have hF_def : F = f - C (eval u f) - ∑ j : Fin m, C (lam j) * p j +
        C (K : ℝ) * ∑ j : Fin m, p j ^ 2 - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 := rfl
    dsimp only [g]; linear_combination hF_rep
  · refine ⟨1, one_pos, 0, (Ideal.span (Set.range p)).zero_mem, 0, IsSumSq.zero, ?_⟩
    have hsum : ∑ i : σ, (X i - C (u i) : MvPolynomial σ ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hσ ⟨i⟩).elim
    rw [hsum, mul_zero, sub_zero, zero_add]
    ext α; have hα0 : α = 0 := Finsupp.ext fun i ↦ (hσ ⟨i⟩).elim; subst hα0
    have hu0 : u = 0 := funext fun i ↦ (hσ ⟨i⟩).elim
    classical
    have h0 : f.coeff 0 - eval u f = 0 := by
      rw [hu0, eval_zero_eq_coeff_zero, sub_self]
    change f.coeff 0 - (C (eval u f)).coeff 0 = 0
    rw [MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact h0

/-- **Marshall–Nie Exact Ideal-Plus-SOS Representation**: under the hypotheses of
`exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc`, `f - C (eval u f)` admits an exact
representation `f - C (eval u f) = g + s` with `g ∈ Ideal.span (Set.range p)` and `IsSumSq s`. -/
theorem exists_ideal_add_isSumSq_of_uniqueMin_ssosc [Fintype σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) {u : σ → ℝ}
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hu : u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)))
    (hstrict : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), x ≠ u →
      eval u f < eval x f)
    (lam : Fin m → ℝ)
    (hKKT : ∀ i : σ, eval u (pderiv i (f - ∑ j, C (lam j) * p j)) = 0)
    (hSSOSC : ∀ v : σ → ℝ, v ≠ 0 →
      (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
      0 < dotProduct v (((hessianMatrix (f - ∑ j, C (lam j) * p j)).map (eval u)) *ᵥ v)) :
    ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial σ ℝ, IsSumSq s ∧
      f - C (eval u f) = g + s := by
  obtain ⟨ε, hε, g, hg, s, hs, hEq⟩ :=
    exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc p f hVc hu hstrict lam hKKT hSSOSC
  refine ⟨g, hg, s + C ε * ∑ i : σ, (X i - C (u i)) ^ 2,
    hs.add ((isSumSq_C_of_nonneg hε.le).mul (IsSumSq.sum_sq Finset.univ _)), ?_⟩
  linear_combination hEq

end TaylorAndBoundaryHessian

end Optimization.SumOfSquares
