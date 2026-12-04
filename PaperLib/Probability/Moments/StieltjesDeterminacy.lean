module

public import PaperLib.Probability.Moments.StieltjesCarleman

import PaperLib.Probability.Moments.StieltjesTransform
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hamburger Determinacy of Continuous-Tail Stieltjes Laws via Resolvent Bounds

This module proves Chihara-type Hamburger moment determinacy for Borel probability measures on
$\mathbb{R}$ whose polynomials are $L^2$-dense and which assign positive measure to infinitely
many pairwise disjoint subsets of a bounded interval:

1. **Orthonormal polynomials and reproducing identity**: builds orthonormal polynomials on
   $\mathbb{R}$, proves the second-kind complex reproducing identity, and establishes uniform
   boundedness of partial sums $\sum_{j < N} p_j(w)^2$ on $[a, b]$ via discrete Gronwall
   iteration whenever $\sum_k |p_k(z_0)|^2 < \infty$ and $\sum_k |q_k(z_0)|^2 < \infty$.
2. **Hamburger determinacy from $L^2$ density and non-discrete support**:
   `ProbabilityTheory.isMomentDeterminate_of_dense_polynomial_of_disjoint_pos_measure` combines
   the reproducing-kernel growth estimate with Parseval's identity on normalized indicator
   functions to rule out distinct laws sharing all moments, via Stieltjes transform uniqueness.
3. **Half-line Carleman Hamburger determinacy**:
   `ProbabilityTheory.isMomentDeterminate_of_stieltjes_carleman_of_disjoint_pos_measure` and
   `ProbabilityTheory.isMomentDeterminate_of_stieltjes_carleman_of_withDensity_pos_on_Icc` deduce
   Hamburger moment determinacy from the half-line Stieltjes Carleman condition and positive
   density on a nondegenerate closed interval $[a, b]$.
4. **Witness**: `ProbabilityTheory.isMomentDeterminate_uniform_unitInterval` for the uniform
   probability measure on $[0, 1]$.

## Main declarations

- `ProbabilityTheory.isMomentDeterminate_of_dense_polynomial_of_disjoint_pos_measure`.
- `ProbabilityTheory.isMomentDeterminate_of_stieltjes_carleman_of_disjoint_pos_measure`.
- `ProbabilityTheory.isMomentDeterminate_of_stieltjes_carleman_of_withDensity_pos_on_Icc`.
- `ProbabilityTheory.isMomentDeterminate_uniform_unitInterval`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Orthonormal Polynomials, Reproducing Kernel, and Hamburger Determinacy -/

section OrthoPolyResolvent

private lemma eval_map_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

private lemma integrable_realPoly {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (P : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ P.eval x) ρ := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k := by
    ext x; rw [Polynomial.eval_eq_sum_range]
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (hmom k).const_mul _

private lemma integrable_complexPoly {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (P : Polynomial ℂ) :
    Integrable (fun x : ℝ ↦ P.eval (x : ℂ)) ρ := by
  have heq : (fun x : ℝ ↦ P.eval (x : ℂ)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * Complex.ofRealCLM (x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_pow]
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (Complex.ofRealCLM.integrable_comp (hmom k)).const_mul _

private lemma integral_realPoly_eq {μ ν : Measure ℝ}
    (h : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ ∧ Integrable (fun x : ℝ ↦ x ^ k) ν ∧
      ∫ x : ℝ, x ^ k ∂ν = ∫ x : ℝ, x ^ k ∂μ)
    (P : Polynomial ℝ) :
    ∫ x : ℝ, P.eval x ∂ν = ∫ x : ℝ, P.eval x ∂μ := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k := by
    ext x; rw [Polynomial.eval_eq_sum_range]
  rw [heq, integral_finsetSum _ fun k _ ↦ (h k).2.1.const_mul _,
    integral_finsetSum _ fun k _ ↦ (h k).1.const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, (h k).2.2]

private lemma integral_complexPoly_eq {μ ν : Measure ℝ}
    (h : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ ∧ Integrable (fun x : ℝ ↦ x ^ k) ν ∧
      ∫ x : ℝ, x ^ k ∂ν = ∫ x : ℝ, x ^ k ∂μ)
    (P : Polynomial ℂ) :
    ∫ x : ℝ, P.eval (x : ℂ) ∂ν = ∫ x : ℝ, P.eval (x : ℂ) ∂μ := by
  have heq : (fun x : ℝ ↦ P.eval (x : ℂ)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * Complex.ofRealCLM (x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_pow]
  rw [heq,
    integral_finsetSum _ fun k _ ↦ (Complex.ofRealCLM.integrable_comp (h k).2.1).const_mul _,
    integral_finsetSum _ fun k _ ↦ (Complex.ofRealCLM.integrable_comp (h k).1).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    Complex.ofRealCLM.integral_comp_comm (h k).2.1,
    Complex.ofRealCLM.integral_comp_comm (h k).1, (h k).2.2]

private lemma integrable_inv_sub_complex' {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) - z)) ρ := by
  have hcont : Continuous fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) - z) := by
    refine continuous_const.div (Complex.continuous_ofReal.sub continuous_const) fun x hxz ↦ ?_
    have him := congrArg Complex.im hxz
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
    exact hz him
  refine (integrable_const |z.im|⁻¹).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [one_div, norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have him : |z.im| = |((x : ℂ) - z).im| := by simp
  rw [him]
  exact Complex.abs_im_le_norm _

private noncomputable def divDiffPoly (P : Polynomial ℂ) (z : ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k) *
      ∑ j ∈ Finset.range k, Polynomial.X ^ j * Polynomial.C (z ^ (k - 1 - j))

private lemma divDiffPoly_mul_X_sub_C (P : Polynomial ℂ) (z : ℂ) :
    (Polynomial.X - Polynomial.C z) * divDiffPoly P z = P - Polynomial.C (P.eval z) := by
  dsimp only [divDiffPoly]
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ, (Polynomial.X - Polynomial.C z) * (Polynomial.C (P.coeff k) *
        ∑ j ∈ Finset.range k, Polynomial.X ^ j * Polynomial.C (z ^ (k - 1 - j))) =
      Polynomial.C (P.coeff k) * Polynomial.X ^ k - Polynomial.C (P.coeff k * z ^ k) := fun k ↦ by
    rw [mul_left_comm, Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range k,
        (Polynomial.X - Polynomial.C z) * (Polynomial.X ^ j * Polynomial.C (z ^ (k - 1 - j)))) =
        Polynomial.X ^ k - Polynomial.C (z ^ k) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hsub : (∑ j ∈ Finset.range m, (Polynomial.X - Polynomial.C z) *
            (Polynomial.X ^ j * Polynomial.C (z ^ (m - j)))) =
            Polynomial.C z * (∑ j ∈ Finset.range m, (Polynomial.X - Polynomial.C z) *
              (Polynomial.X ^ j * Polynomial.C (z ^ (m - 1 - j)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hexp : m - j = m - 1 - j + 1 := by omega
          rw [hexp, pow_succ', map_mul]
          ring
        simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, map_one, mul_one]
        rw [hsub, ih]
        simp only [pow_succ, map_mul]
        ring
    rw [hgeom, mul_sub, map_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← P.as_sum_range_C_mul_X_pow, Polynomial.eval_eq_sum_range, map_sum]

private lemma divDiffPoly_natDegree_lt (P : Polynomial ℂ) (z : ℂ) {n : ℕ}
    (hn : P.natDegree ≤ n) (hn1 : 1 ≤ n) : (divDiffPoly P z).natDegree < n := by
  dsimp only [divDiffPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hn1, fun k hk ↦ ?_⟩
  have hk_lt : k < P.natDegree + 1 := Finset.mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hn1, fun j hj ↦ ?_⟩
  have hjk : j < k := Finset.mem_range.mp hj
  refine (Polynomial.natDegree_mul_C_le _ _).trans_lt ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private lemma divDiffPoly_natDegree_zero {P : Polynomial ℂ} (hP : P.natDegree = 0) (z : ℂ) :
    divDiffPoly P z = 0 := by
  dsimp only [divDiffPoly]
  simp [hP]

private lemma eval_divDiffPoly_mul (P : Polynomial ℂ) (z w : ℂ) :
    (w - z) * (divDiffPoly P z).eval w = P.eval w - P.eval z := by
  have h := congrArg (Polynomial.eval w) (divDiffPoly_mul_X_sub_C P z)
  simpa using h

private lemma eval_divDiffPoly (P : Polynomial ℂ) (z w : ℂ) (hwz : w ≠ z) :
    (divDiffPoly P z).eval w = (P.eval w - P.eval z) / (w - z) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hwz) (by rw [mul_comm]; exact eval_divDiffPoly_mul P z w)

private lemma integral_sq_pos_of_disjoint_pos {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (E : ℕ → Set ℝ) (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_pos : ∀ m : ℕ, 0 < ρ (E m)) {P : Polynomial ℝ} (hP : P ≠ 0) :
    0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ := by
  have hint : Integrable (fun x : ℝ ↦ (P.eval x) ^ 2) ρ :=
    (integrable_realPoly hmom (P ^ 2)).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (fun hzero ↦ ?_)
  have hae0 : (fun x : ℝ ↦ (P.eval x) ^ 2) =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp hzero.symm
  have hae : ∀ᵐ x ∂ρ, P.eval x = 0 := hae0.mono fun x hx ↦ sq_eq_zero_iff.mp hx
  classical
  let R : Finset ℝ := P.roots.toFinset
  let idx : Finset ℕ := Finset.range (R.card + 1)
  have hex : ∃ m ∈ idx, ∀ r ∈ R, r ∉ E m := by
    by_contra hnone
    push Not at hnone
    let f : ℕ → ℝ := fun m ↦ if h : m ∈ idx then (hnone m h).choose else 0
    have hf_mem : ∀ m ∈ idx, f m ∈ R := fun m hm ↦ by
      dsimp only [f]; split_ifs
      exact (hnone m hm).choose_spec.1
    have hf_inj : Set.InjOn f idx := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
      by_contra hne
      have h1 : f m₁ ∈ E m₁ := by
        dsimp only [f]; split_ifs with h
        · exact (hnone m₁ h).choose_spec.2
        · exact absurd (Finset.mem_coe.mp hm₁) h
      have h2 : f m₂ ∈ E m₂ := by
        dsimp only [f]; split_ifs with h
        · exact (hnone m₂ h).choose_spec.2
        · exact absurd (Finset.mem_coe.mp hm₂) h
      rw [hEq] at h1
      exact (hE_disj hne).notMem_of_mem_left h1 h2
    have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨m, _, hm_not⟩ := hex
  have hsub : E m ⊆ {x : ℝ | P.eval x ≠ 0} := fun x hx hpx ↦
    hm_not x (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hpx)) hx
  have hm0 : ρ (E m) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  exact (hE_pos m).ne' hm0

private noncomputable def orthoPoly (ρ : Measure ℝ) (n : ℕ) : Polynomial ℝ :=
  let u : Polynomial ℝ := Polynomial.X ^ n - ∑ k : Fin n,
    Polynomial.C (∫ x : ℝ, (orthoPoly ρ k.1).eval x * x ^ n ∂ρ) * orthoPoly ρ k.1
  Polynomial.C (Real.sqrt (∫ x : ℝ, (u.eval x) ^ 2 ∂ρ))⁻¹ * u
termination_by n
decreasing_by all_goals exact k.isLt

private lemma orthoPoly_spec {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ) :
    ∀ n : ℕ, (orthoPoly ρ n).natDegree = n ∧
      (∫ x : ℝ, (orthoPoly ρ n).eval x * (orthoPoly ρ n).eval x ∂ρ = 1) ∧
      (∀ j < n, ∫ x : ℝ, (orthoPoly ρ j).eval x * (orthoPoly ρ n).eval x ∂ρ = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let u : Polynomial ℝ := Polynomial.X ^ n - ∑ k : Fin n,
      Polynomial.C (∫ x : ℝ, (orthoPoly ρ k.1).eval x * x ^ n ∂ρ) * orthoPoly ρ k.1
    have hsum_deg_lt : (∑ k : Fin n,
        Polynomial.C (∫ x : ℝ, (orthoPoly ρ k.1).eval x * x ^ n ∂ρ) * orthoPoly ρ k.1).natDegree <
        n ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact Or.inr rfl
      · left
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hn_pos, fun k _ ↦ ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        rw [(ih k.1 k.2).1]
        exact k.2
    have hu_deg : u.natDegree = n := by
      dsimp only [u]
      rcases hsum_deg_lt with hlt | rfl
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt)]
        simp
      · simp
    have hu_ne : u ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) h0
      have hsum_c : (∑ k : Fin n,
          Polynomial.C (∫ x : ℝ, (orthoPoly ρ k.1).eval x * x ^ n ∂ρ) * orthoPoly ρ k.1).coeff n =
          0 := by
        rcases hsum_deg_lt with hlt | rfl
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · simp
      dsimp only [u] at hcoeff
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hcoeff
      simp only [ite_true, hsum_c, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hu_pos : 0 < ∫ x : ℝ, (u.eval x) ^ 2 ∂ρ := hnz u hu_ne
    let s : ℝ := Real.sqrt (∫ x : ℝ, (u.eval x) ^ 2 ∂ρ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
    have hpn_eq : orthoPoly ρ n = Polynomial.C s⁻¹ * u := by conv_lhs => rw [orthoPoly]
    have hpn_deg : (orthoPoly ρ n).natDegree = n := by
      rw [hpn_eq, Polynomial.natDegree_C_mul (inv_ne_zero hs_pos.ne'), hu_deg]
    have hpn_norm : ∫ x : ℝ, (orthoPoly ρ n).eval x * (orthoPoly ρ n).eval x ∂ρ = 1 := by
      have hev : (fun x : ℝ ↦ (orthoPoly ρ n).eval x * (orthoPoly ρ n).eval x) =
          fun x : ℝ ↦ (s ^ 2)⁻¹ * (u.eval x) ^ 2 := by
        ext x; rw [hpn_eq, Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [hev, integral_const_mul, show s ^ 2 = ∫ x : ℝ, (u.eval x) ^ 2 ∂ρ from
        Real.sq_sqrt hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
    have hpn_ortho : ∀ j < n,
        ∫ x : ℝ, (orthoPoly ρ j).eval x * (orthoPoly ρ n).eval x ∂ρ = 0 := fun j hj ↦ by
      have hev : (fun x : ℝ ↦ (orthoPoly ρ j).eval x * (orthoPoly ρ n).eval x) =
          fun x : ℝ ↦ s⁻¹ * ((orthoPoly ρ j).eval x * u.eval x) := by
        ext x; rw [hpn_eq, Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [hev, integral_const_mul]
      have hu_eval : (fun x : ℝ ↦ (orthoPoly ρ j).eval x * u.eval x) =
          fun x : ℝ ↦ (orthoPoly ρ j).eval x * x ^ n -
            ∑ k : Fin n, (∫ y : ℝ, (orthoPoly ρ k.1).eval y * y ^ n ∂ρ) *
              ((orthoPoly ρ j).eval x * (orthoPoly ρ k.1).eval x) := by
        ext x
        dsimp only [u]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_sub,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint1 : Integrable (fun x : ℝ ↦ (orthoPoly ρ j).eval x * x ^ n) ρ :=
        (integrable_realPoly hmom (orthoPoly ρ j * Polynomial.X ^ n)).congr
          (ae_of_all _ fun x ↦ by
            simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X])
      have hint2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun x : ℝ ↦ (∫ y : ℝ, (orthoPoly ρ k.1).eval y * y ^ n ∂ρ) *
            ((orthoPoly ρ j).eval x * (orthoPoly ρ k.1).eval x)) ρ := fun k _ ↦ by
        simpa [Polynomial.eval_mul] using
          (integrable_realPoly hmom (orthoPoly ρ j * orthoPoly ρ k.1)).const_mul _
      rw [hu_eval, integral_sub hint1 (integrable_finsetSum _ hint2), integral_finsetSum _ hint2]
      have hsum_j : (∑ k : Fin n,
          ∫ x : ℝ, (∫ y : ℝ, (orthoPoly ρ k.1).eval y * y ^ n ∂ρ) *
            ((orthoPoly ρ j).eval x * (orthoPoly ρ k.1).eval x) ∂ρ) =
          ∫ y : ℝ, (orthoPoly ρ j).eval y * y ^ n ∂ρ := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [integral_const_mul, (ih j hj).2.1, mul_one]
        · intro k _ hkj
          have hk_ne : k.1 ≠ j := fun hEq ↦ hkj (Fin.ext hEq)
          have hjk : ∫ x : ℝ, (orthoPoly ρ j).eval x * (orthoPoly ρ k.1).eval x ∂ρ = 0 := by
            rcases lt_or_gt_of_ne hk_ne with hlt | hlt
            · have hswap : (fun x : ℝ ↦ (orthoPoly ρ j).eval x * (orthoPoly ρ k.1).eval x) =
                  fun x : ℝ ↦ (orthoPoly ρ k.1).eval x * (orthoPoly ρ j).eval x := by
                ext x; ring
              rw [hswap]
              exact (ih j hj).2.2 k.1 hlt
            · exact (ih k.1 k.2).2.2 j hlt
          rw [integral_const_mul, hjk, mul_zero]
        · simp
      rw [hsum_j, sub_self, mul_zero]
    exact ⟨hpn_deg, hpn_norm, hpn_ortho⟩

private lemma orthoPoly_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ] :
    orthoPoly ρ 0 = 1 := by
  conv_lhs => rw [orthoPoly]
  simp

private lemma exists_span_orthoPoly_real {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ) :
    ∀ m : ℕ, ∀ (P : Polynomial ℝ), P.natDegree < m →
      ∃ c : ℕ → ℝ, P = ∑ j ∈ Finset.range m, Polynomial.C (c j) * orthoPoly ρ j := by
  intro m
  induction m with
  | zero => intro P hP; exact absurd hP (Nat.not_lt_zero _)
  | succ m ih =>
    intro P hP
    let pm := orthoPoly ρ m
    have hpm_deg : pm.natDegree = m := (orthoPoly_spec hmom hnz m).1
    have hpm_lc : pm.leadingCoeff ≠ 0 := by
      intro h0
      have hn := (orthoPoly_spec hmom hnz m).2.1
      have hp0 : pm = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      change ∫ x : ℝ, pm.eval x * pm.eval x ∂ρ = 1 at hn
      rw [hp0] at hn
      simp at hn
    let cm : ℝ := P.coeff m / pm.leadingCoeff
    let P' : Polynomial ℝ := P - Polynomial.C cm * pm
    have hP'_deg : P'.natDegree < m ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact Or.inr rfl
      · left
        have hcoeff0 : ∀ d : ℕ, m ≤ d → P'.coeff d = 0 := fun d hd ↦ by
          dsimp only [P']
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          rcases eq_or_lt_of_le hd with rfl | hgt
          · change P.coeff m - cm * pm.coeff m = 0
            have hlc : pm.coeff m = pm.leadingCoeff := by
              rw [← hpm_deg, Polynomial.coeff_natDegree]
            dsimp only [cm]
            rw [hlc, div_mul_cancel₀ _ hpm_lc, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpm_deg.le hgt),
              mul_zero, sub_zero]
        by_cases hP'0 : P' = 0
        · rw [hP'0, Polynomial.natDegree_zero]; exact hm_pos
        · by_contra hle
          rw [not_lt] at hle
          exact (Polynomial.leadingCoeff_ne_zero.mpr hP'0) (hcoeff0 P'.natDegree hle)
    rcases hP'_deg with hP'_lt | rfl
    · obtain ⟨c', hc'⟩ := ih P' hP'_lt
      refine ⟨fun j ↦ if j = m then cm else c' j, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hcongr : (∑ j ∈ Finset.range m,
          Polynomial.C (if j = m then cm else c' j) * orthoPoly ρ j) = P' := by
        rw [hc']
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ m := (Finset.mem_range.mp hj).ne
        simp only [hne, ↓reduceIte]
      rw [hcongr]
      dsimp only [P']
      ring
    · refine ⟨fun _ ↦ cm, ?_⟩
      have hP0 : P = Polynomial.C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (Nat.lt_one_iff.mp hP).le
      have hpm0 : pm = Polynomial.C (pm.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero hpm_deg.le
      rw [Finset.sum_range_one, hP0]
      change Polynomial.C (P.coeff 0) = Polynomial.C cm * pm
      rw [hpm0, ← map_mul]
      congr 1
      dsimp only [cm]
      rw [← hpm_deg, Polynomial.coeff_natDegree, div_mul_cancel₀ _ hpm_lc]

private lemma integral_orthoPoly_mul_lt {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ)
    {k : ℕ} {Q : Polynomial ℝ} (hQ : Q.natDegree < k) :
    ∫ x : ℝ, (orthoPoly ρ k).eval x * Q.eval x ∂ρ = 0 := by
  obtain ⟨c, hc⟩ := exists_span_orthoPoly_real hmom hnz k Q hQ
  have hev : (fun x : ℝ ↦ (orthoPoly ρ k).eval x * Q.eval x) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range k,
        c j * ((orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x) := by
    ext x
    have hx := congrArg (Polynomial.eval x) hc
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hx
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ Finset.range k,
      Integrable (fun x : ℝ ↦ c j * ((orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x)) ρ :=
    fun j _ ↦ by
      simpa [Polynomial.eval_mul] using
        (integrable_realPoly hmom (orthoPoly ρ j * orthoPoly ρ k)).const_mul _
  rw [hev, integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [integral_const_mul, (orthoPoly_spec hmom hnz k).2.2 j hjk, mul_zero]

private lemma mem_span_orthoPoly_real {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ)
    {n : ℕ} {Q : Polynomial ℝ} (hQ : Q.natDegree < n) :
    Q = ∑ j ∈ Finset.range n,
      Polynomial.C (∫ x : ℝ, (orthoPoly ρ j).eval x * Q.eval x ∂ρ) * orthoPoly ρ j := by
  obtain ⟨c, hc⟩ := exists_span_orthoPoly_real hmom hnz n Q hQ
  have hcoeff : ∀ k ∈ Finset.range n,
      ∫ x : ℝ, (orthoPoly ρ k).eval x * Q.eval x ∂ρ = c k := fun k hk ↦ by
    have hev : (fun x : ℝ ↦ (orthoPoly ρ k).eval x * Q.eval x) =
        fun x : ℝ ↦ ∑ j ∈ Finset.range n,
          c j * ((orthoPoly ρ k).eval x * (orthoPoly ρ j).eval x) := by
      ext x
      have hx := congrArg (Polynomial.eval x) hc
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hx
      rw [hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j ∈ Finset.range n,
        Integrable (fun x : ℝ ↦ c j * ((orthoPoly ρ k).eval x * (orthoPoly ρ j).eval x)) ρ :=
      fun j _ ↦ by
        simpa [Polynomial.eval_mul] using
          (integrable_realPoly hmom (orthoPoly ρ k * orthoPoly ρ j)).const_mul _
    rw [hev, integral_finsetSum _ hint, Finset.sum_eq_single k]
    · rw [integral_const_mul, (orthoPoly_spec hmom hnz k).2.1, mul_one]
    · intro j _ hjk
      rw [integral_const_mul]
      have hjk_int : ∫ x : ℝ, (orthoPoly ρ k).eval x * (orthoPoly ρ j).eval x ∂ρ = 0 := by
        rcases lt_or_gt_of_ne hjk with hlt | hlt
        · have hswap : (fun x : ℝ ↦ (orthoPoly ρ k).eval x * (orthoPoly ρ j).eval x) =
              fun x : ℝ ↦ (orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x := by
            ext x; ring
          rw [hswap]
          exact (orthoPoly_spec hmom hnz k).2.2 j hlt
        · exact (orthoPoly_spec hmom hnz j).2.2 k hlt
      rw [hjk_int, mul_zero]
    · intro hnot; exact absurd hk hnot
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hcoeff j hj]

private noncomputable def polyRe (Q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C ((Q.coeff k).re) * Polynomial.X ^ k

private noncomputable def polyIm (Q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C ((Q.coeff k).im) * Polynomial.X ^ k

private lemma polyRe_add_I_mul_polyIm (Q : Polynomial ℂ) :
    Q = (polyRe Q).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (polyIm Q).map (algebraMap ℝ ℂ) := by
  dsimp only [polyRe, polyIm]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : Polynomial.C (Q.coeff k) = Polynomial.C ((Q.coeff k).re : ℂ) +
      Polynomial.C Complex.I * Polynomial.C ((Q.coeff k).im : ℂ) := by
    rw [← map_mul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hcoeff, add_mul, mul_assoc]
  rfl

private lemma polyRe_natDegree_le (Q : Polynomial ℂ) : (polyRe Q).natDegree ≤ Q.natDegree := by
  dsimp only [polyRe]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

private lemma polyIm_natDegree_le (Q : Polynomial ℂ) : (polyIm Q).natDegree ≤ Q.natDegree := by
  dsimp only [polyIm]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

private lemma mem_span_orthoPoly_complex {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ)
    {n : ℕ} {Q : Polynomial ℂ} (hQ : Q.natDegree < n) :
    Q = ∑ j ∈ Finset.range n,
      Polynomial.C (∫ x : ℝ, (((orthoPoly ρ j).eval x : ℝ) : ℂ) * Q.eval (x : ℂ) ∂ρ) *
        (orthoPoly ρ j).map (algebraMap ℝ ℂ) := by
  let Qr : Polynomial ℝ := polyRe Q
  let Qi : Polynomial ℝ := polyIm Q
  have hQr := mem_span_orthoPoly_real hmom hnz ((polyRe_natDegree_le Q).trans_lt hQ)
  have hQi := mem_span_orthoPoly_real hmom hnz ((polyIm_natDegree_le Q).trans_lt hQ)
  have hdec := polyRe_add_I_mul_polyIm Q
  have hQ_eval : ∀ x : ℝ,
      Q.eval (x : ℂ) = ((Qr.eval x : ℝ) : ℂ) + Complex.I * ((Qi.eval x : ℝ) : ℂ) := by
    intro x
    have hx := congrArg (Polynomial.eval (x : ℂ)) hdec
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_map_ofReal]
      using hx
  have hint_r : ∀ j : ℕ, Integrable (fun x : ℝ ↦ (orthoPoly ρ j).eval x * Qr.eval x) ρ :=
    fun j ↦ by simpa [Polynomial.eval_mul] using integrable_realPoly hmom (orthoPoly ρ j * Qr)
  have hint_i : ∀ j : ℕ, Integrable (fun x : ℝ ↦ (orthoPoly ρ j).eval x * Qi.eval x) ρ :=
    fun j ↦ by simpa [Polynomial.eval_mul] using integrable_realPoly hmom (orthoPoly ρ j * Qi)
  have hsplit : ∀ j : ℕ,
      (∫ x : ℝ, (((orthoPoly ρ j).eval x : ℝ) : ℂ) * Q.eval (x : ℂ) ∂ρ) =
        ((∫ x : ℝ, (orthoPoly ρ j).eval x * Qr.eval x ∂ρ : ℝ) : ℂ) +
          Complex.I * ((∫ x : ℝ, (orthoPoly ρ j).eval x * Qi.eval x ∂ρ : ℝ) : ℂ) := fun j ↦ by
    have hev : (fun x : ℝ ↦ (((orthoPoly ρ j).eval x : ℝ) : ℂ) * Q.eval (x : ℂ)) =
        fun x : ℝ ↦ Complex.ofRealCLM ((orthoPoly ρ j).eval x * Qr.eval x) +
          Complex.I * Complex.ofRealCLM ((orthoPoly ρ j).eval x * Qi.eval x) := by
      ext x
      rw [hQ_eval x, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
      push_cast; ring
    rw [hev, integral_add (Complex.ofRealCLM.integrable_comp (hint_r j))
      ((Complex.ofRealCLM.integrable_comp (hint_i j)).const_mul Complex.I),
      integral_const_mul, Complex.ofRealCLM.integral_comp_comm (hint_r j),
      Complex.ofRealCLM.integral_comp_comm (hint_i j), Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply]
  conv_lhs => rw [hdec]
  conv_lhs =>
    arg 1
    rw [hQr, Polynomial.map_sum]
  conv_lhs =>
    arg 2
    arg 2
    rw [hQi, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsplit j, map_add, map_mul, add_mul]
  change Polynomial.C (((∫ x : ℝ, (orthoPoly ρ j).eval x * Qr.eval x ∂ρ : ℝ) : ℂ)) *
      (orthoPoly ρ j).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (Polynomial.C
        (((∫ x : ℝ, (orthoPoly ρ j).eval x * Qi.eval x ∂ρ : ℝ) : ℂ)) *
        (orthoPoly ρ j).map (algebraMap ℝ ℂ)) =
    Polynomial.C (((∫ x : ℝ, (orthoPoly ρ j).eval x * Qr.eval x ∂ρ : ℝ) : ℂ)) *
      (orthoPoly ρ j).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * Polynomial.C
        (((∫ x : ℝ, (orthoPoly ρ j).eval x * Qi.eval x ∂ρ : ℝ) : ℂ)) *
        (orthoPoly ρ j).map (algebraMap ℝ ℂ)
  ring

private lemma orthoPoly_eval_complex_reproducing {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ)
    (k : ℕ) (w z₀ : ℂ) :
    let p : ℕ → Polynomial ℂ := fun j ↦ (orthoPoly ρ j).map (algebraMap ℝ ℂ)
    let q : ℕ → ℂ → ℂ := fun j z ↦ ∫ t : ℝ, (divDiffPoly (p j) z).eval (t : ℂ) ∂ρ
    (p k).eval w - (p k).eval z₀ = (w - z₀) * ∑ j ∈ Finset.range k,
      (p j).eval w * ((p j).eval z₀ * q k z₀ - (p k).eval z₀ * q j z₀) := by
  intro p q
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hp0 : (orthoPoly ρ 0).natDegree = 0 := (orthoPoly_spec hmom hnz 0).1
    have hp0c : (p 0).natDegree = 0 := by
      dsimp only [p]
      exact le_antisymm
        ((Polynomial.natDegree_map_le (p := orthoPoly ρ 0) (f := algebraMap ℝ ℂ)).trans_eq hp0)
        (Nat.zero_le _)
    have hc := Polynomial.eq_C_of_natDegree_le_zero hp0c.le
    rw [hc]
    simp
  · have hpk_deg : (p k).natDegree ≤ k := by
      dsimp only [p]
      exact (Polynomial.natDegree_map_le (p := orthoPoly ρ k) (f := algebraMap ℝ ℂ)).trans_eq
        (orthoPoly_spec hmom hnz k).1
    have hspan := mem_span_orthoPoly_complex hmom hnz
      (divDiffPoly_natDegree_lt (p k) z₀ hpk_deg hk_pos)
    have hev_w := congrArg (Polynomial.eval w) hspan
    have hmul_w := congrArg ((w - z₀) * ·) hev_w
    rw [eval_divDiffPoly_mul (p k) z₀ w] at hmul_w
    rw [hmul_w]
    congr 1
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [mul_comm _ ((p j).eval w)]
    congr 1
    have hpoly_id : p j * divDiffPoly (p k) z₀ =
        p k * divDiffPoly (p j) z₀ + Polynomial.C ((p j).eval z₀) * divDiffPoly (p k) z₀ -
          Polynomial.C ((p k).eval z₀) * divDiffPoly (p j) z₀ := by
      refine mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero z₀) ?_
      rw [mul_sub, mul_add, mul_left_comm _ (p j) _, divDiffPoly_mul_X_sub_C,
        mul_left_comm _ (p k) _, divDiffPoly_mul_X_sub_C,
        mul_left_comm _ (Polynomial.C ((p j).eval z₀)) _, divDiffPoly_mul_X_sub_C,
        mul_left_comm _ (Polynomial.C ((p k).eval z₀)) _, divDiffPoly_mul_X_sub_C]
      ring
    have heval_id : (fun t : ℝ ↦ (((orthoPoly ρ j).eval t : ℝ) : ℂ) *
          (divDiffPoly (p k) z₀).eval (t : ℂ)) =
        fun t : ℝ ↦ (p k).eval (t : ℂ) * (divDiffPoly (p j) z₀).eval (t : ℂ) +
          (p j).eval z₀ * (divDiffPoly (p k) z₀).eval (t : ℂ) -
          (p k).eval z₀ * (divDiffPoly (p j) z₀).eval (t : ℂ) := by
      ext t
      dsimp only [p]
      rw [← eval_map_ofReal (orthoPoly ρ j) t]
      have ht := congrArg (Polynomial.eval (t : ℂ)) hpoly_id
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_C] at ht
      exact ht
    have hint1 : Integrable (fun t : ℝ ↦
        (p k).eval (t : ℂ) * (divDiffPoly (p j) z₀).eval (t : ℂ)) ρ := by
      simpa [Polynomial.eval_mul] using integrable_complexPoly hmom (p k * divDiffPoly (p j) z₀)
    have hint2 : Integrable (fun t : ℝ ↦
        (p j).eval z₀ * (divDiffPoly (p k) z₀).eval (t : ℂ)) ρ :=
      (integrable_complexPoly hmom (divDiffPoly (p k) z₀)).const_mul _
    have hint3 : Integrable (fun t : ℝ ↦
        (p k).eval z₀ * (divDiffPoly (p j) z₀).eval (t : ℂ)) ρ :=
      (integrable_complexPoly hmom (divDiffPoly (p j) z₀)).const_mul _
    have horth_j : ∫ t : ℝ, (p k).eval (t : ℂ) * (divDiffPoly (p j) z₀).eval (t : ℂ) ∂ρ = 0 := by
      let Qj : Polynomial ℂ := divDiffPoly (p j) z₀
      have hQj_deg : Qj.natDegree < k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · have hpj0 : (p 0).natDegree = 0 := by
            dsimp only [p]
            exact le_antisymm
              ((Polynomial.natDegree_map_le (p := orthoPoly ρ 0) (f := algebraMap ℝ ℂ)).trans_eq
                (orthoPoly_spec hmom hnz 0).1)
              (Nat.zero_le _)
          rw [show Qj = 0 from divDiffPoly_natDegree_zero hpj0 z₀]
          simpa using hk_pos
        · have hpj_deg : (p j).natDegree ≤ j := by
            dsimp only [p]
            exact (Polynomial.natDegree_map_le (p := orthoPoly ρ j) (f := algebraMap ℝ ℂ)).trans_eq
              (orthoPoly_spec hmom hnz j).1
          exact (divDiffPoly_natDegree_lt (p j) z₀ hpj_deg hj_pos).trans hjk
      have hQr : (polyRe Qj).natDegree < k := (polyRe_natDegree_le Qj).trans_lt hQj_deg
      have hQi : (polyIm Qj).natDegree < k := (polyIm_natDegree_le Qj).trans_lt hQj_deg
      have hdec := polyRe_add_I_mul_polyIm Qj
      have hev_Q : (fun t : ℝ ↦ (p k).eval (t : ℂ) * Qj.eval (t : ℂ)) =
          fun t : ℝ ↦ Complex.ofRealCLM ((orthoPoly ρ k).eval t * (polyRe Qj).eval t) +
            Complex.I * Complex.ofRealCLM ((orthoPoly ρ k).eval t * (polyIm Qj).eval t) := by
        ext t
        have hQt := congrArg (Polynomial.eval (t : ℂ)) hdec
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          eval_map_ofReal] at hQt
        dsimp only [p]
        rw [eval_map_ofReal (orthoPoly ρ k) t, hQt, Complex.ofRealCLM_apply,
          Complex.ofRealCLM_apply]
        push_cast; ring
      have hintr : Integrable (fun t : ℝ ↦ (orthoPoly ρ k).eval t * (polyRe Qj).eval t) ρ := by
        simpa [Polynomial.eval_mul] using integrable_realPoly hmom (orthoPoly ρ k * polyRe Qj)
      have hinti : Integrable (fun t : ℝ ↦ (orthoPoly ρ k).eval t * (polyIm Qj).eval t) ρ := by
        simpa [Polynomial.eval_mul] using integrable_realPoly hmom (orthoPoly ρ k * polyIm Qj)
      rw [hev_Q, integral_add (Complex.ofRealCLM.integrable_comp hintr)
          ((Complex.ofRealCLM.integrable_comp hinti).const_mul Complex.I),
        integral_const_mul, Complex.ofRealCLM.integral_comp_comm hintr,
        Complex.ofRealCLM.integral_comp_comm hinti,
        integral_orthoPoly_mul_lt hmom hnz hQr, integral_orthoPoly_mul_lt hmom hnz hQi]
      simp
    have hint12 : Integrable (fun t : ℝ ↦
        (p k).eval (t : ℂ) * (divDiffPoly (p j) z₀).eval (t : ℂ) +
        (p j).eval z₀ * (divDiffPoly (p k) z₀).eval (t : ℂ)) ρ := hint1.add hint2
    rw [heval_id, integral_sub hint12 hint3, integral_add hint1 hint2, horth_j,
      zero_add, integral_const_mul, integral_const_mul]

private lemma orthoPoly_orthonormal_Lp {ρ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ) :
    let hmem : ∀ k : ℕ, MemLp (fun x : ℝ ↦ (((orthoPoly ρ k).eval x : ℝ) : ℂ)) 2 ρ := fun k ↦
      (memLp_two_iff_integrable_sq_norm
        (f := fun x : ℝ ↦ (((orthoPoly ρ k).eval x : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (orthoPoly ρ k).continuous).aestronglyMeasurable).mpr <|
          have hsq : Integrable (fun x : ℝ ↦ ((orthoPoly ρ k).eval x) ^ 2) ρ :=
            (integrable_realPoly hmom (orthoPoly ρ k ^ 2)).congr
              (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])
          (hsq.congr (ae_of_all _ fun x ↦ by
            dsimp only
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]))
    Orthonormal ℂ fun k : ℕ ↦ (hmem k).toLp (fun x : ℝ ↦ (((orthoPoly ρ k).eval x : ℝ) : ℂ)) := by
  intro hmem
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have heq : (fun x : ℝ ↦
      inner ℂ ((hmem j).toLp (fun y ↦ (((orthoPoly ρ j).eval y : ℝ) : ℂ)) x)
        ((hmem k).toLp (fun y ↦ (((orthoPoly ρ k).eval y : ℝ) : ℂ)) x)) =ᵐ[ρ]
      fun x : ℝ ↦ Complex.ofRealCLM ((orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x) := by
    filter_upwards [(hmem j).coeFn_toLp, (hmem k).coeFn_toLp] with x hjx hkx
    rw [hjx, hkx, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofRealCLM_apply]
    push_cast; ring
  have hint : Integrable (fun x : ℝ ↦ (orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x) ρ := by
    simpa [Polynomial.eval_mul] using integrable_realPoly hmom (orthoPoly ρ j * orthoPoly ρ k)
  rw [integral_congr_ae heq, Complex.ofRealCLM.integral_comp_comm hint]
  split_ifs with hjk
  · subst hjk
    rw [(orthoPoly_spec hmom hnz j).2.1, Complex.ofRealCLM_apply, Complex.ofReal_one]
  · have h0 : ∫ x : ℝ, (orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x ∂ρ = 0 := by
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · exact (orthoPoly_spec hmom hnz k).2.2 j hlt
      · have hswap : (fun x : ℝ ↦ (orthoPoly ρ j).eval x * (orthoPoly ρ k).eval x) =
            fun x : ℝ ↦ (orthoPoly ρ k).eval x * (orthoPoly ρ j).eval x := by ext x; ring
        rw [hswap]
        exact (orthoPoly_spec hmom hnz j).2.2 k hlt
    rw [h0, Complex.ofRealCLM_apply, Complex.ofReal_zero]

private lemma uniform_gronwall_sum_sq_le {s r : ℕ → ℝ} (hr : ∀ k : ℕ, 0 ≤ r k)
    (hs_nn : ∀ k : ℕ, 0 ≤ s k) (hs0 : 1 ≤ s 0)
    (hs_step : ∀ k : ℕ, s (k + 1) ≤ (1 + r (k + 1)) * s k)
    {R : ℝ} (hR : ∀ N : ℕ, ∑ k ∈ Finset.range N, r k ≤ R) :
    ∀ k : ℕ, s k ≤ Real.exp R * s 0 := by
  have h1 : ∀ k : ℕ, s k ≤ Real.exp (∑ j ∈ Finset.range k, r (j + 1)) * s 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos_sum : 0 ≤ ∑ j ∈ Finset.range k, r (j + 1) := Finset.sum_nonneg fun _ _ ↦ hr _
      have hexp : 1 + r (k + 1) ≤ Real.exp (r (k + 1)) := by
        linarith [Real.add_one_le_exp (r (k + 1))]
      rw [Finset.sum_range_succ, Real.exp_add]
      calc s (k + 1)
        _ ≤ (1 + r (k + 1)) * s k := hs_step k
        _ ≤ Real.exp (r (k + 1)) * (Real.exp (∑ j ∈ Finset.range k, r (j + 1)) * s 0) :=
            mul_le_mul hexp ih (hs_nn k) (Real.exp_pos _).le
        _ = Real.exp (∑ j ∈ Finset.range k, r (j + 1)) * Real.exp (r (k + 1)) * s 0 := by ring
  intro k
  refine (h1 k).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hs0)
  have hshift : ∑ j ∈ Finset.range k, r (j + 1) ≤ ∑ j ∈ Finset.range (k + 1), r j := by
    rw [Finset.sum_range_succ']
    linarith [hr 0]
  exact hshift.trans (hR (k + 1))

private lemma partial_sum_orthoPoly_bdd_of_resolvent {μ : ProbabilityMeasure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂(μ : Measure ℝ))
    {z₀ : ℂ} {A B : ℝ} (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hA : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      ‖((orthoPoly (μ : Measure ℝ) k).map (algebraMap ℝ ℂ)).eval z₀‖ ^ 2 ≤ A)
    (hB : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      ‖∫ t : ℝ, (divDiffPoly ((orthoPoly (μ : Measure ℝ) k).map (algebraMap ℝ ℂ)) z₀).eval
        (t : ℂ) ∂(μ : Measure ℝ)‖ ^ 2 ≤ B)
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ w ∈ Icc a b,
      ∑ j ∈ Finset.range N, ((orthoPoly (μ : Measure ℝ) j).eval w) ^ 2 ≤ C := by
  let ρ : Measure ℝ := μ
  let p : ℕ → Polynomial ℂ := fun j ↦ (orthoPoly ρ j).map (algebraMap ℝ ℂ)
  let q : ℕ → ℂ := fun j ↦ ∫ t : ℝ, (divDiffPoly (p j) z₀).eval (t : ℂ) ∂ρ
  let M : ℝ := max |a| |b| + ‖z₀‖
  have hM_nn : 0 ≤ M := by positivity
  let r : ℕ → ℝ := fun k ↦
    3 * ‖(p k).eval z₀‖ ^ 2 + 3 * M ^ 2 * (A * ‖q k‖ ^ 2 + B * ‖(p k).eval z₀‖ ^ 2)
  have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦ by positivity
  let R : ℝ := 3 * A + 3 * M ^ 2 * (A * B + B * A)
  have hR : ∀ N : ℕ, ∑ k ∈ Finset.range N, r k ≤ R := fun N ↦ by
    have hA' : ∑ k ∈ Finset.range N, ‖(p k).eval z₀‖ ^ 2 ≤ A := hA N
    have hB' : ∑ k ∈ Finset.range N, ‖q k‖ ^ 2 ≤ B := hB N
    calc ∑ k ∈ Finset.range N, r k
      _ = 3 * ∑ k ∈ Finset.range N, ‖(p k).eval z₀‖ ^ 2 +
            3 * M ^ 2 * (A * ∑ k ∈ Finset.range N, ‖q k‖ ^ 2 +
              B * ∑ k ∈ Finset.range N, ‖(p k).eval z₀‖ ^ 2) := by
          dsimp only [r]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ ≤ 3 * A + 3 * M ^ 2 * (A * B + B * A) := by gcongr
  refine ⟨Real.exp R, (Real.exp_pos R).le, fun N w hw ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [Finset.range_zero, Finset.sum_empty]; exact (Real.exp_pos R).le
  · let s : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), ((orthoPoly ρ j).eval w) ^ 2
    have hs_nn : ∀ k : ℕ, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs0 : s 0 = 1 := by
      dsimp only [s]
      rw [Finset.sum_range_one, orthoPoly_zero, Polynomial.eval_one, one_pow]
    have hwM : ‖(w : ℂ) - z₀‖ ≤ M := by
      have hw_left : -max |a| |b| ≤ w := by
        linarith [hw.1, neg_abs_le a, le_max_left |a| |b|]
      have hw_right : w ≤ max |a| |b| := by
        linarith [hw.2, le_abs_self b, le_max_right |a| |b|]
      have hw_abs : |w| ≤ max |a| |b| := abs_le.mpr ⟨hw_left, hw_right⟩
      calc ‖(w : ℂ) - z₀‖
        _ ≤ ‖(w : ℂ)‖ + ‖z₀‖ := norm_sub_le _ _
        _ = |w| + ‖z₀‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ max |a| |b| + ‖z₀‖ := by gcongr
    have hs_step : ∀ k : ℕ, s (k + 1) ≤ (1 + r (k + 1)) * s k := fun k ↦ by
      have hrepro := orthoPoly_eval_complex_reproducing hmom hnz (k + 1) (w : ℂ) z₀
      dsimp only at hrepro
      have hnorm : ‖(p (k + 1)).eval (w : ℂ)‖ ≤
          ‖(p (k + 1)).eval z₀‖ + M * (‖q (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1),
            (p j).eval (w : ℂ) * (p j).eval z₀‖ + ‖(p (k + 1)).eval z₀‖ *
            ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * q j‖) := by
        have heq : (p (k + 1)).eval (w : ℂ) = (p (k + 1)).eval z₀ +
            ((w : ℂ) - z₀) * (q (k + 1) * (∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * (p j).eval z₀) -
              (p (k + 1)).eval z₀ * (∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * q j)) := by
          rw [eq_add_of_sub_eq' hrepro]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [p, q]; ring
        rw [heq]
        refine (norm_add_le _ _).trans ?_
        gcongr
        rw [norm_mul]
        refine mul_le_mul hwM ?_ (norm_nonneg _) hM_nn
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
      have hs_eq : (∑ j ∈ Finset.range (k + 1), ‖(p j).eval (w : ℂ)‖ ^ 2) = s k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hcs : ∀ (c : ℕ → ℂ) (B₀ : ℝ),
          (∑ j ∈ Finset.range (k + 1), ‖c j‖ ^ 2 ≤ B₀) →
          ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * c j‖ ^ 2 ≤ s k * B₀ :=
        fun c B₀ hB₀ ↦ by
          have h1 : ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * c j‖ ≤
              ∑ j ∈ Finset.range (k + 1), ‖(p j).eval (w : ℂ)‖ * ‖c j‖ := by
            simpa only [norm_mul] using norm_sum_le (Finset.range (k + 1))
              fun j ↦ (p j).eval (w : ℂ) * c j
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
            (fun j ↦ ‖(p j).eval (w : ℂ)‖) (fun j ↦ ‖c j‖)
          have h4 : s k * ∑ j ∈ Finset.range (k + 1), ‖c j‖ ^ 2 ≤ s k * B₀ :=
            mul_le_mul_of_nonneg_left hB₀ (hs_nn k)
          exact h2.trans (h3.trans (by rw [hs_eq]; exact h4))
      have hcs1 : ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * (p j).eval z₀‖ ^ 2 ≤
          s k * A := hcs (fun j ↦ (p j).eval z₀) A (hA (k + 1))
      have hcs2 : ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * q j‖ ^ 2 ≤ s k * B :=
        hcs q B (hB (k + 1))
      have hsq_bound : ((orthoPoly ρ (k + 1)).eval w) ^ 2 ≤ r (k + 1) * s k := by
        have h3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := fun x y z ↦ by
          nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
        have hnorm_eq : ((orthoPoly ρ (k + 1)).eval w) ^ 2 = ‖(p (k + 1)).eval (w : ℂ)‖ ^ 2 := by
          rw [eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hnorm_eq]
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hsk_ge : 1 ≤ s k := by
          dsimp only [s]
          calc 1 = ((orthoPoly ρ 0).eval w) ^ 2 := by
                rw [orthoPoly_zero, Polynomial.eval_one, one_pow]
            _ ≤ ∑ j ∈ Finset.range (k + 1), ((orthoPoly ρ j).eval w) ^ 2 :=
                Finset.single_le_sum (f := fun j : ℕ ↦ ((orthoPoly ρ j).eval w) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _))
        have h1' : (‖(p (k + 1)).eval z₀‖ + M * (‖q (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * (p j).eval z₀‖ + ‖(p (k + 1)).eval z₀‖ *
              ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * q j‖)) ^ 2 ≤
            3 * ‖(p (k + 1)).eval z₀‖ ^ 2 +
              3 * (M * ‖q (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1),
                (p j).eval (w : ℂ) * (p j).eval z₀‖) ^ 2 +
              3 * (M * ‖(p (k + 1)).eval z₀‖ * ‖∑ j ∈ Finset.range (k + 1),
                (p j).eval (w : ℂ) * q j‖) ^ 2 := by
          convert h3 ‖(p (k + 1)).eval z₀‖ (M * ‖q (k + 1)‖ *
            ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * (p j).eval z₀‖)
            (M * ‖(p (k + 1)).eval z₀‖ * ‖∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * q j‖) using 2
          ring
        refine hpow.trans (h1'.trans ?_)
        have ht1 : 3 * ‖(p (k + 1)).eval z₀‖ ^ 2 ≤ (3 * ‖(p (k + 1)).eval z₀‖ ^ 2) * s k :=
          le_mul_of_one_le_right (by positivity) hsk_ge
        have ht2 : 3 * (M * ‖q (k + 1)‖ * ‖∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * (p j).eval z₀‖) ^ 2 ≤
            3 * M ^ 2 * (A * ‖q (k + 1)‖ ^ 2) * s k := by
          rw [mul_pow, mul_pow]
          calc 3 * (M ^ 2 * ‖q (k + 1)‖ ^ 2 *
                ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * (p j).eval z₀‖ ^ 2)
            _ ≤ 3 * (M ^ 2 * ‖q (k + 1)‖ ^ 2 * (s k * A)) := by gcongr
            _ = 3 * M ^ 2 * (A * ‖q (k + 1)‖ ^ 2) * s k := by ring
        have ht3 : 3 * (M * ‖(p (k + 1)).eval z₀‖ * ‖∑ j ∈ Finset.range (k + 1),
              (p j).eval (w : ℂ) * q j‖) ^ 2 ≤
            3 * M ^ 2 * (B * ‖(p (k + 1)).eval z₀‖ ^ 2) * s k := by
          rw [mul_pow, mul_pow]
          calc 3 * (M ^ 2 * ‖(p (k + 1)).eval z₀‖ ^ 2 *
                ‖∑ j ∈ Finset.range (k + 1), (p j).eval (w : ℂ) * q j‖ ^ 2)
            _ ≤ 3 * (M ^ 2 * ‖(p (k + 1)).eval z₀‖ ^ 2 * (s k * B)) := by gcongr
            _ = 3 * M ^ 2 * (B * ‖(p (k + 1)).eval z₀‖ ^ 2) * s k := by ring
        dsimp only [r]; linarith
      dsimp only [s]
      rw [Finset.sum_range_succ]
      change s k + ((orthoPoly ρ (k + 1)).eval w) ^ 2 ≤ (1 + r (k + 1)) * s k
      linarith
    have hgron := uniform_gronwall_sum_sq_le hr_nn hs_nn (by rw [hs0]) hs_step hR (N - 1)
    rw [hs0, mul_one] at hgron
    dsimp only [s] at hgron
    rw [show N - 1 + 1 = N by omega] at hgron
    exact hgron

/-- **Hamburger moment determinacy from $L^2$ polynomial density and non-discrete support**:
if a Borel probability measure $\mu$ on $\mathbb{R}$ has finite moments of all orders, real
polynomials are dense in $L^2(\mu, \mathbb{R})$, and $\mu$ assigns positive measure to a pairwise
disjoint sequence of measurable subsets of a bounded interval $[a, b]$, then $\mu$ is Hamburger
moment-determinate. -/
theorem isMomentDeterminate_of_dense_polynomial_of_disjoint_pos_measure
    {μ : ProbabilityMeasure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hdense : ∀ {f : ℝ → ℝ}, MemLp f 2 (μ : Measure ℝ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ P : Polynomial ℝ, ∫ x : ℝ, (f x - P.eval x) ^ 2 ∂(μ : Measure ℝ) < ε)
    {a b : ℝ} (E : ℕ → Set ℝ) (hE_meas : ∀ m : ℕ, MeasurableSet (E m))
    (hE_sub : ∀ m : ℕ, E m ⊆ Icc a b)
    (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_pos : ∀ m : ℕ, 0 < (μ : Measure ℝ) (E m)) :
    IsMomentDeterminate μ := by
  refine ⟨hmom, fun ν hν ↦ ?_⟩
  have hmom_ν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) := fun k ↦ (hν k).1
  have hmom_eq : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
      Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) :=
    fun k ↦ ⟨hmom k, (hν k).1, (hν k).2⟩
  have hnz : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂(μ : Measure ℝ) :=
    fun _ hP ↦ integral_sq_pos_of_disjoint_pos hmom E hE_disj hE_pos hP
  have hnz_ν : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂(ν : Measure ℝ) :=
    fun P hP ↦ by
      have heq := integral_realPoly_eq hmom_eq (P ^ 2)
      simp only [Polynomial.eval_pow] at heq
      rw [heq]
      exact hnz P hP
  refine eq_of_forall_integral_div_sub_eq (fun z hz ↦ ?_)
  by_contra hne
  let Δ : ℂ := (∫ x : ℝ, (1 : ℂ) / ((x : ℂ) - z) ∂(ν : Measure ℝ)) -
    ∫ x : ℝ, (1 : ℂ) / ((x : ℂ) - z) ∂(μ : Measure ℝ)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hne
  let h : ℝ → ℂ := fun x ↦ (1 : ℂ) / ((x : ℂ) - z)
  have h_mem : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], MemLp h 2 ρ := fun ρ _ ↦ by
    have hint := integrable_inv_sub_complex' (ρ := ρ) hz
    refine MemLp.of_bound hint.aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun x ↦ ?_)
    dsimp only [h]
    rw [one_div, norm_inv]
    refine inv_anti₀ (abs_pos.mpr hz) ?_
    have him : |z.im| = |((x : ℂ) - z).im| := by simp
    rw [him]
    exact Complex.abs_im_le_norm _
  have h_mem_μ : MemLp h 2 (μ : Measure ℝ) := h_mem (μ : Measure ℝ)
  have h_mem_ν : MemLp h 2 (ν : Measure ℝ) := h_mem (ν : Measure ℝ)
  have horth_eq : ∀ j : ℕ, orthoPoly (ν : Measure ℝ) j = orthoPoly (μ : Measure ℝ) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      conv_lhs => rw [orthoPoly]
      conv_rhs => rw [orthoPoly]
      have hu_eq : Polynomial.X ^ j - ∑ k : Fin j,
          Polynomial.C (∫ x : ℝ, (orthoPoly (ν : Measure ℝ) k.1).eval x * x ^ j ∂(ν : Measure ℝ)) *
            orthoPoly (ν : Measure ℝ) k.1 =
          Polynomial.X ^ j - ∑ k : Fin j,
          Polynomial.C (∫ x : ℝ, (orthoPoly (μ : Measure ℝ) k.1).eval x * x ^ j ∂(μ : Measure ℝ)) *
            orthoPoly (μ : Measure ℝ) k.1 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih k.1 k.2]
        congr 2
        have hpoly := integral_realPoly_eq hmom_eq
          (orthoPoly (μ : Measure ℝ) k.1 * Polynomial.X ^ j)
        simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using hpoly
      rw [hu_eq]
      set u := Polynomial.X ^ j - ∑ k : Fin j,
        Polynomial.C (∫ x : ℝ, (orthoPoly (μ : Measure ℝ) k.1).eval x * x ^ j ∂(μ : Measure ℝ)) *
          orthoPoly (μ : Measure ℝ) k.1
      have hsq := integral_realPoly_eq hmom_eq (u ^ 2)
      simp only [Polynomial.eval_pow] at hsq
      rw [hsq]
  let p : ℕ → Polynomial ℂ := fun j ↦ (orthoPoly (μ : Measure ℝ) j).map (algebraMap ℝ ℂ)
  let q : ℕ → ℂ := fun j ↦ ∫ t : ℝ, (divDiffPoly (p j) z).eval (t : ℂ) ∂(μ : Measure ℝ)
  have hmem_p : ∀ (ρ : Measure ℝ) (hm : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (j : ℕ),
      MemLp (fun x : ℝ ↦ (((orthoPoly ρ j).eval x : ℝ) : ℂ)) 2 ρ := fun ρ hm j ↦
    (memLp_two_iff_integrable_sq_norm (f := fun x : ℝ ↦ (((orthoPoly ρ j).eval x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (orthoPoly ρ j).continuous).aestronglyMeasurable).mpr <| by
      have hsq : Integrable (fun x : ℝ ↦ ((orthoPoly ρ j).eval x) ^ 2) ρ :=
        (integrable_realPoly hm (orthoPoly ρ j ^ 2)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])
      exact hsq.congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
  let I (ρ : Measure ℝ) (k : ℕ) : ℂ :=
    ∫ x : ℝ, (((orthoPoly (μ : Measure ℝ) k).eval x : ℝ) : ℂ) * h x ∂ρ
  have hbes : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ]
      (hm : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ)
      (hnz_ρ : ∀ P : Polynomial ℝ, P ≠ 0 → 0 < ∫ x : ℝ, (P.eval x) ^ 2 ∂ρ)
      (heq_p : ∀ j : ℕ, orthoPoly ρ j = orthoPoly (μ : Measure ℝ) j)
      (hρ_mem : MemLp h 2 ρ) (N : ℕ),
      ∑ j ∈ Finset.range N, ‖I ρ j‖ ^ 2 ≤ ‖hρ_mem.toLp h‖ ^ 2 :=
    fun ρ _ hm hnz_ρ heq_p hρ_mem N ↦ by
      refine ((orthoPoly_orthonormal_Lp hm hnz_ρ).sum_inner_products_le
        (s := Finset.range N) (hρ_mem.toLp h)).trans_eq' (Finset.sum_congr rfl fun j _ ↦ ?_)
      congr 1
      rw [L2.inner_def]
      refine congrArg norm (integral_congr_ae ?_)
      filter_upwards [(hmem_p ρ hm j).coeFn_toLp, hρ_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, heq_p j, mul_comm]
  have hbes_μ := hbes (μ : Measure ℝ) hmom hnz (fun _ ↦ rfl) h_mem_μ
  have hbes_ν := hbes (ν : Measure ℝ) hmom_ν hnz_ν horth_eq h_mem_ν
  have hsplit : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) → ∀ j : ℕ,
        I ρ j = (∫ x : ℝ, (divDiffPoly (p j) z).eval (x : ℂ) ∂ρ) +
          (p j).eval z * ∫ x : ℝ, h x ∂ρ := fun ρ _ hm j ↦ by
    have hev : (fun x : ℝ ↦ (((orthoPoly (μ : Measure ℝ) j).eval x : ℝ) : ℂ) * h x) =
        fun x : ℝ ↦ (divDiffPoly (p j) z).eval (x : ℂ) + (p j).eval z * h x := by
      ext x
      have hxne : (x : ℂ) ≠ z := fun hxz ↦ by
        have him := congrArg Complex.im hxz
        simp only [Complex.ofReal_im] at him
        exact hz him.symm
      dsimp only [p]
      rw [← eval_map_ofReal (orthoPoly (μ : Measure ℝ) j) x,
        eval_divDiffPoly (p j) z (x : ℂ) hxne]
      dsimp only [h]
      have hsub : (x : ℂ) - z ≠ 0 := sub_ne_zero.mpr hxne
      field_simp [hsub]
      ring
    dsimp only [I]
    rw [hev, integral_add (integrable_complexPoly hm _)
      ((integrable_inv_sub_complex' hz).const_mul _), integral_const_mul]
  have hdiff_j : ∀ j : ℕ, I (ν : Measure ℝ) j - I (μ : Measure ℝ) j = (p j).eval z * Δ :=
    fun j ↦ by
      rw [hsplit (ν : Measure ℝ) hmom_ν j, hsplit (μ : Measure ℝ) hmom j,
        integral_complexPoly_eq hmom_eq (divDiffPoly (p j) z)]
      dsimp only [Δ, h]; ring
  have h_sub_sq : ∀ x y : ℂ, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  let A : ℝ := (2 / ‖Δ‖ ^ 2) * (‖h_mem_ν.toLp h‖ ^ 2 + ‖h_mem_μ.toLp h‖ ^ 2)
  have hA_nn : 0 ≤ A := by positivity
  have hA : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖(p k).eval z‖ ^ 2 ≤ A := fun N ↦ by
    have hΔpos : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ)
    have hsum : ∑ k ∈ Finset.range N, ‖(p k).eval z‖ ^ 2 * ‖Δ‖ ^ 2 ≤
        2 * (‖h_mem_ν.toLp h‖ ^ 2 + ‖h_mem_μ.toLp h‖ ^ 2) := by
      have hterm : ∀ k : ℕ, ‖(p k).eval z‖ ^ 2 * ‖Δ‖ ^ 2 ≤
          2 * ‖I (ν : Measure ℝ) k‖ ^ 2 + 2 * ‖I (μ : Measure ℝ) k‖ ^ 2 := fun k ↦ by
        rw [← mul_pow, ← norm_mul, ← hdiff_j k]
        exact h_sub_sq _ _
      calc ∑ k ∈ Finset.range N, ‖(p k).eval z‖ ^ 2 * ‖Δ‖ ^ 2
        _ ≤ ∑ k ∈ Finset.range N, (2 * ‖I (ν : Measure ℝ) k‖ ^ 2 + 2 * ‖I (μ : Measure ℝ) k‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = 2 * ∑ k ∈ Finset.range N, ‖I (ν : Measure ℝ) k‖ ^ 2 +
              2 * ∑ k ∈ Finset.range N, ‖I (μ : Measure ℝ) k‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * ‖h_mem_ν.toLp h‖ ^ 2 + 2 * ‖h_mem_μ.toLp h‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hbes_ν N) (by norm_num))
              (mul_le_mul_of_nonneg_left (hbes_μ N) (by norm_num))
        _ = 2 * (‖h_mem_ν.toLp h‖ ^ 2 + ‖h_mem_μ.toLp h‖ ^ 2) := by ring
    rw [← Finset.sum_mul] at hsum
    calc ∑ k ∈ Finset.range N, ‖(p k).eval z‖ ^ 2
      _ ≤ (2 * (‖h_mem_ν.toLp h‖ ^ 2 + ‖h_mem_μ.toLp h‖ ^ 2)) / ‖Δ‖ ^ 2 :=
          (le_div_iff₀ hΔpos).mpr hsum
      _ = A := by dsimp only [A]; ring
  let m0 : ℂ := ∫ x : ℝ, h x ∂(μ : Measure ℝ)
  let B : ℝ := 2 * ‖h_mem_μ.toLp h‖ ^ 2 + 2 * ‖m0‖ ^ 2 * A
  have hB_nn : 0 ≤ B := by positivity
  have hB : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖q k‖ ^ 2 ≤ B := fun N ↦ by
    have hterm : ∀ k : ℕ, ‖q k‖ ^ 2 ≤
        2 * ‖I (μ : Measure ℝ) k‖ ^ 2 + 2 * ‖m0‖ ^ 2 * ‖(p k).eval z‖ ^ 2 := fun k ↦ by
      have hqk : q k = I (μ : Measure ℝ) k - (p k).eval z * m0 := by
        dsimp only [q, m0]; rw [hsplit (μ : Measure ℝ) hmom k]; ring
      rw [hqk]
      refine (h_sub_sq _ _).trans_eq ?_
      rw [norm_mul, mul_pow]; ring
    calc ∑ k ∈ Finset.range N, ‖q k‖ ^ 2
      _ ≤ ∑ k ∈ Finset.range N,
            (2 * ‖I (μ : Measure ℝ) k‖ ^ 2 + 2 * ‖m0‖ ^ 2 * ‖(p k).eval z‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * ∑ k ∈ Finset.range N, ‖I (μ : Measure ℝ) k‖ ^ 2 +
            2 * ‖m0‖ ^ 2 * ∑ k ∈ Finset.range N, ‖(p k).eval z‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ‖h_mem_μ.toLp h‖ ^ 2 + 2 * ‖m0‖ ^ 2 * A :=
          add_le_add (mul_le_mul_of_nonneg_left (hbes_μ N) (by norm_num))
            (mul_le_mul_of_nonneg_left (hA N) (by positivity))
  obtain ⟨C, hC_nn, hC⟩ := partial_sum_orthoPoly_bdd_of_resolvent hmom hnz hA_nn hB_nn hA hB a b
  have hlower : ∀ m : ℕ, 1 / 2 < C * (μ : Measure ℝ).real (E m) := fun m ↦ by
    let μE : ℝ := (μ : Measure ℝ).real (E m)
    have hμE_pos : 0 < μE := ENNReal.toReal_pos (hE_pos m).ne' (measure_ne_top _ _)
    let φ : ℝ → ℝ := fun x ↦ (Real.sqrt μE)⁻¹ * (E m).indicator 1 x
    have hφ_meas : Measurable φ :=
      measurable_const.mul ((measurable_const.indicator (hE_meas m)))
    have hφ_mem : MemLp φ 2 (μ : Measure ℝ) := by
      refine MemLp.of_bound hφ_meas.aestronglyMeasurable (Real.sqrt μE)⁻¹ (ae_of_all _ fun x ↦ ?_)
      dsimp only [φ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
      by_cases hx : x ∈ E m <;> simp [hx]
    have hφ_norm : ∫ x : ℝ, (φ x) ^ 2 ∂(μ : Measure ℝ) = 1 := by
      have hev : (fun x : ℝ ↦ (φ x) ^ 2) = fun x : ℝ ↦ μE⁻¹ * (E m).indicator 1 x := by
        ext x
        dsimp only [φ]
        by_cases hx : x ∈ E m
        · simp [hx, Real.sq_sqrt hμE_pos.le]
        · simp [hx]
      rw [hev, integral_const_mul, integral_indicator_one (hE_meas m)]
      exact inv_mul_cancel₀ hμE_pos.ne'
    obtain ⟨P, hP⟩ := hdense hφ_mem (by norm_num : (0 : ℝ) < 1 / 2)
    let N : ℕ := P.natDegree + 1
    obtain ⟨c, hc⟩ := exists_span_orthoPoly_real hmom hnz N P (Nat.lt_succ_self _)
    let d : ℕ → ℝ := fun j ↦ ∫ x : ℝ, φ x * (orthoPoly (μ : Measure ℝ) j).eval x ∂(μ : Measure ℝ)
    have hint_φ : ∀ j : ℕ, Integrable (fun x : ℝ ↦ φ x * (orthoPoly (μ : Measure ℝ) j).eval x)
        (μ : Measure ℝ) := fun j ↦ by
      have hsq_p : Integrable (fun x : ℝ ↦ ((orthoPoly (μ : Measure ℝ) j).eval x) ^ 2)
          (μ : Measure ℝ) :=
        (integrable_realPoly hmom (orthoPoly (μ : Measure ℝ) j ^ 2)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])
      have hp_mem : MemLp (fun x : ℝ ↦ (orthoPoly (μ : Measure ℝ) j).eval x) 2 (μ : Measure ℝ) :=
        (memLp_two_iff_integrable_sq (f := fun x : ℝ ↦ (orthoPoly (μ : Measure ℝ) j).eval x)
          (orthoPoly (μ : Measure ℝ) j).continuous.aestronglyMeasurable).mpr hsq_p
      exact hφ_mem.integrable_mul hp_mem
    have hP_eval : ∀ x : ℝ, P.eval x =
        ∑ j ∈ Finset.range N, c j * (orthoPoly (μ : Measure ℝ) j).eval x := fun x ↦ by
      have hx := congrArg (Polynomial.eval x) hc
      simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using hx
    have hint_P : Integrable (fun x : ℝ ↦ (P.eval x) ^ 2) (μ : Measure ℝ) :=
      (integrable_realPoly hmom (P ^ 2)).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])
    have hint_φP : Integrable (fun x : ℝ ↦ φ x * P.eval x) (μ : Measure ℝ) := by
      simp_rw [hP_eval, Finset.mul_sum]
      exact integrable_finsetSum _ fun j _ ↦ by
        simpa [mul_left_comm] using (hint_φ j).const_mul (c j)
    have hint_φ_sq : Integrable (fun x : ℝ ↦ (φ x) ^ 2) (μ : Measure ℝ) :=
      hφ_mem.integrable_sq
    have h_int_φP : ∫ x : ℝ, φ x * P.eval x ∂(μ : Measure ℝ) =
        ∑ j ∈ Finset.range N, c j * d j := by
      simp_rw [hP_eval, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ ↦ by
        simpa [mul_left_comm] using (hint_φ j).const_mul (c j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (fun x : ℝ ↦ φ x * (c j * (orthoPoly (μ : Measure ℝ) j).eval x)) =
          fun x : ℝ ↦ c j * (φ x * (orthoPoly (μ : Measure ℝ) j).eval x) := by ext x; ring
      rw [hev, integral_const_mul]
    have h_int_P2 : ∫ x : ℝ, (P.eval x) ^ 2 ∂(μ : Measure ℝ) =
        ∑ j ∈ Finset.range N, (c j) ^ 2 := by
      have hev : (fun x : ℝ ↦ (P.eval x) ^ 2) = fun x : ℝ ↦ ∑ j ∈ Finset.range N,
          ∑ k ∈ Finset.range N, (c j * c k) *
            ((orthoPoly (μ : Measure ℝ) j).eval x * (orthoPoly (μ : Measure ℝ) k).eval x) := by
        ext x
        rw [hP_eval x, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_jk : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N,
          Integrable (fun x : ℝ ↦ (c j * c k) *
            ((orthoPoly (μ : Measure ℝ) j).eval x * (orthoPoly (μ : Measure ℝ) k).eval x))
            (μ : Measure ℝ) := fun j _ k _ ↦ by
        simpa [Polynomial.eval_mul] using
          (integrable_realPoly hmom (orthoPoly (μ : Measure ℝ) j *
            orthoPoly (μ : Measure ℝ) k)).const_mul _
      rw [hev, integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ (hint_jk j hj)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum _ (hint_jk j hj), Finset.sum_eq_single j]
      · rw [integral_const_mul, (orthoPoly_spec hmom hnz j).2.1, mul_one, sq]
      · intro k _ hkj
        rw [integral_const_mul]
        have hjk0 : ∫ x : ℝ, (orthoPoly (μ : Measure ℝ) j).eval x *
            (orthoPoly (μ : Measure ℝ) k).eval x ∂(μ : Measure ℝ) = 0 := by
          rcases lt_or_gt_of_ne hkj with hlt | hlt
          · have hswap : (fun x : ℝ ↦ (orthoPoly (μ : Measure ℝ) j).eval x *
                (orthoPoly (μ : Measure ℝ) k).eval x) = fun x : ℝ ↦
                  (orthoPoly (μ : Measure ℝ) k).eval x *
                    (orthoPoly (μ : Measure ℝ) j).eval x := by ext x; ring
            rw [hswap]
            exact (orthoPoly_spec hmom hnz j).2.2 k hlt
          · exact (orthoPoly_spec hmom hnz k).2.2 j hlt
        rw [hjk0, mul_zero]
      · intro hnot; exact absurd hj hnot
    have h_exp : ∫ x : ℝ, (φ x - P.eval x) ^ 2 ∂(μ : Measure ℝ) =
        1 - ∑ j ∈ Finset.range N, (d j) ^ 2 + ∑ j ∈ Finset.range N, (c j - d j) ^ 2 := by
      have hev : (fun x : ℝ ↦ (φ x - P.eval x) ^ 2) =
          fun x : ℝ ↦ (φ x) ^ 2 - 2 * (φ x * P.eval x) + (P.eval x) ^ 2 := by ext x; ring
      have hint12 : Integrable (fun x : ℝ ↦ (φ x) ^ 2 - 2 * (φ x * P.eval x)) (μ : Measure ℝ) :=
        hint_φ_sq.sub (hint_φP.const_mul 2)
      rw [hev, integral_add hint12 hint_P,
        integral_sub hint_φ_sq (hint_φP.const_mul 2), integral_const_mul, hφ_norm,
        h_int_φP, h_int_P2]
      have hsq_id : ∑ j ∈ Finset.range N, (c j - d j) ^ 2 =
          ∑ j ∈ Finset.range N, (c j) ^ 2 - 2 * ∑ j ∈ Finset.range N, c j * d j +
            ∑ j ∈ Finset.range N, (d j) ^ 2 := by
        simp_rw [sub_sq, mul_assoc]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hsum_d : 1 / 2 < ∑ j ∈ Finset.range N, (d j) ^ 2 := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range N, (c j - d j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hcs_j : ∀ j : ℕ, (d j) ^ 2 ≤
        ∫ x in E m, ((orthoPoly (μ : Measure ℝ) j).eval x) ^ 2 ∂(μ : Measure ℝ) := fun j ↦ by
      let g : ℝ → ℝ := (orthoPoly (μ : Measure ℝ) j).eval
      let v : ℝ := ∫ x in E m, g x ∂(μ : Measure ℝ)
      have hdj : d j = (Real.sqrt μE)⁻¹ * v := by
        dsimp only [d, v, g]
        have hev : (fun x : ℝ ↦ φ x * (orthoPoly (μ : Measure ℝ) j).eval x) = fun x : ℝ ↦
            (Real.sqrt μE)⁻¹ * (E m).indicator (orthoPoly (μ : Measure ℝ) j).eval x := by
          ext x
          dsimp only [φ]
          by_cases hx : x ∈ E m <;> simp [hx]
        rw [hev, integral_const_mul, integral_indicator (hE_meas m)]
      have hint1 : IntegrableOn g (E m) (μ : Measure ℝ) :=
        (integrable_realPoly hmom _).integrableOn
      have hint2 : IntegrableOn (fun x : ℝ ↦ (g x) ^ 2) (E m) (μ : Measure ℝ) :=
        ((integrable_realPoly hmom (orthoPoly (μ : Measure ℝ) j ^ 2)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])).integrableOn
      have hquad : 0 ≤ ∫ x in E m, (μE * g x - v) ^ 2 ∂(μ : Measure ℝ) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_q : (fun x : ℝ ↦ (μE * g x - v) ^ 2) =
          fun x : ℝ ↦ μE ^ 2 * (g x) ^ 2 - 2 * μE * v * g x + v ^ 2 := by ext x; ring
      have hint_c : IntegrableOn (fun _ : ℝ ↦ v ^ 2) (E m) (μ : Measure ℝ) :=
        integrableOn_const (hs := (measure_lt_top _ _).ne)
      have hint12 : IntegrableOn (fun x : ℝ ↦ μE ^ 2 * (g x) ^ 2 - 2 * μE * v * g x) (E m)
          (μ : Measure ℝ) := (hint2.const_mul (μE ^ 2)).sub (hint1.const_mul (2 * μE * v))
      rw [hexp_q, integral_add hint12 hint_c,
        integral_sub (hint2.const_mul (μE ^ 2)) (hint1.const_mul (2 * μE * v)),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at hquad
      have hquad' : 0 ≤ μE * (μE * ∫ x in E m, (g x) ^ 2 ∂(μ : Measure ℝ) - v ^ 2) := by
        have hv : (∫ x in E m, g x ∂(μ : Measure ℝ)) = v := rfl
        rw [hv] at hquad
        change 0 ≤ μE ^ 2 * ∫ x in E m, (g x) ^ 2 ∂(μ : Measure ℝ) - 2 * μE * v * v +
          μE * v ^ 2 at hquad
        linarith
      have hv_le : v ^ 2 ≤ μE * ∫ x in E m, (g x) ^ 2 ∂(μ : Measure ℝ) := by
        have hsub_nn := nonneg_of_mul_nonneg_right hquad' hμE_pos
        linarith
      rw [hdj, mul_pow, inv_pow, Real.sq_sqrt hμE_pos.le]
      exact (inv_mul_le_iff₀ hμE_pos).mpr hv_le
    have hsum_bd : ∑ j ∈ Finset.range N, (d j) ^ 2 ≤ C * μE := by
      have hint_j : ∀ j ∈ Finset.range N,
          IntegrableOn (fun x : ℝ ↦ ((orthoPoly (μ : Measure ℝ) j).eval x) ^ 2) (E m)
            (μ : Measure ℝ) := fun j _ ↦
        ((integrable_realPoly hmom (orthoPoly (μ : Measure ℝ) j ^ 2)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [Polynomial.eval_pow])).integrableOn
      calc ∑ j ∈ Finset.range N, (d j) ^ 2
        _ ≤ ∑ j ∈ Finset.range N,
              ∫ x in E m, ((orthoPoly (μ : Measure ℝ) j).eval x) ^ 2 ∂(μ : Measure ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hcs_j j
        _ = ∫ x in E m, (∑ j ∈ Finset.range N,
              ((orthoPoly (μ : Measure ℝ) j).eval x) ^ 2) ∂(μ : Measure ℝ) :=
            (integral_finsetSum _ hint_j).symm
        _ ≤ ∫ _ in E m, C ∂(μ : Measure ℝ) := by
            refine setIntegral_mono_on (integrable_finsetSum _ hint_j)
              (integrableOn_const (hs := (measure_lt_top _ _).ne)) (hE_meas m) fun x hx ↦ ?_
            exact hC N x (hE_sub m hx)
        _ = C * μE := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C)
  have hsum_lower : (M : ℝ) / 2 < C * ∑ m ∈ Finset.range M, (μ : Measure ℝ).real (E m) := by
    have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.range M)
      ⟨0, Finset.mem_range.mpr (by
        have hpos : (0 : ℝ) < (M : ℝ) := by linarith
        exact Nat.cast_pos.mp hpos)⟩
      (fun m _ ↦ hlower m)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    linarith
  have hdisj_sum : ∑ m ∈ Finset.range M, (μ : Measure ℝ).real (E m) ≤ 1 := by
    have hunion : (μ : Measure ℝ) (⋃ m ∈ Finset.range M, E m) =
        ∑ m ∈ Finset.range M, (μ : Measure ℝ) (E m) :=
      measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij) (fun m _ ↦ hE_meas m)
    have hle1 : ∑ m ∈ Finset.range M, (μ : Measure ℝ) (E m) ≤ 1 := by
      rw [← hunion]
      exact (measure_mono (subset_univ _)).trans measure_univ.le
    have htoReal : ∑ m ∈ Finset.range M, ((μ : Measure ℝ) (E m)).toReal =
        (∑ m ∈ Finset.range M, (μ : Measure ℝ) (E m)).toReal :=
      (ENNReal.toReal_sum fun m _ ↦ measure_ne_top _ _).symm
    calc ∑ m ∈ Finset.range M, (μ : Measure ℝ).real (E m)
      _ = (∑ m ∈ Finset.range M, (μ : Measure ℝ) (E m)).toReal := htoReal
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      _ = 1 := ENNReal.toReal_one
  have hMC : (M : ℝ) / 2 < C := hsum_lower.trans_le (mul_le_of_le_one_right hC_nn hdisj_sum)
  linarith

end OrthoPolyResolvent

/-! ### Section 2: Half-Line Carleman Hamburger Determinacy and Witnesses -/

section StieltjesCarlemanHamburger

/-- **Hamburger determinacy from half-line Carleman condition and non-discrete support**: if a
Borel probability measure $\mu$ on $[0, \infty)$ satisfies Stieltjes Carleman's condition and
assigns positive measure to pairwise disjoint measurable subsets $(E_m)_{m \in \mathbb{N}}$ of
a bounded interval $[a, b]$, then $\mu$ is Hamburger moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_of_stieltjes_carleman_of_disjoint_pos_measure
    {μ : ProbabilityMeasure ℝ} (hIio : (μ : Measure ℝ) (Iio 0) = 0)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂(μ : Measure ℝ))))
    {a b : ℝ} (E : ℕ → Set ℝ) (hE_meas : ∀ m : ℕ, MeasurableSet (E m))
    (hE_sub : ∀ m : ℕ, E m ⊆ Icc a b)
    (hE_disj : Pairwise (Function.onFun Disjoint E))
    (hE_pos : ∀ m : ℕ, 0 < (μ : Measure ℝ) (E m)) :
    IsMomentDeterminate μ :=
  isMomentDeterminate_of_dense_polynomial_of_disjoint_pos_measure hmom
    (fun {_} hf {_} hε ↦ dense_polynomial_Lp_two_of_stieltjes_carleman hIio hmom hcarl hf hε)
    E hE_meas hE_sub hE_disj hE_pos

/-- **Hamburger determinacy from half-line Carleman condition and positive density on an
interval**: if $\mu$ is a Borel probability measure on $[0, \infty)$ satisfying Stieltjes
Carleman's condition whose restriction to $[a, b]$ ($a < b$) has a strictly positive density $f$,
then $\mu$ is Hamburger moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_of_stieltjes_carleman_of_withDensity_pos_on_Icc
    {μ : ProbabilityMeasure ℝ} (hIio : (μ : Measure ℝ) (Iio 0) = 0)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂(μ : Measure ℝ))))
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Icc a b)))
    (hf_pos : ∀ x ∈ Icc a b, 0 < f x)
    (hdens : (μ : Measure ℝ).restrict (Icc a b) =
      (volume.restrict (Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    IsMomentDeterminate μ := by
  let E : ℕ → Set ℝ := fun m ↦ Ico (a + (b - a) / 2 ^ (m + 1)) (a + (b - a) / 2 ^ m)
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun _ ↦ measurableSet_Ico
  have hE_sub : ∀ m : ℕ, E m ⊆ Icc a b := fun m x hx ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hpow_pos : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    have hpow_ge : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    refine ⟨by linarith [div_pos hba hpow_pos, hx.1], ?_⟩
    have hdiv : (b - a) / 2 ^ m ≤ b - a := div_le_self hba.le hpow_ge
    linarith [hx.2]
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (E m) (E n) := fun {m n} hlt ↦ by
      rw [Set.disjoint_left]
      intro x hxm hxn
      have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
      have hpow : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have hle : (b - a) / 2 ^ n ≤ (b - a) / 2 ^ (m + 1) :=
        div_le_div_of_nonneg_left hba (by positivity) hpow
      linarith [hxm.1, hxn.2]
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact hlt_disj hlt
    · exact absurd rfl hmn
    · exact (hlt_disj hlt).symm
  have hE_pos : ∀ m : ℕ, 0 < (μ : Measure ℝ) (E m) := fun m ↦ by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hres0 : ((μ : Measure ℝ).restrict (Icc a b)) (E m) = 0 := by
      rw [Measure.restrict_apply (hE_meas m), inter_eq_left.mpr (hE_sub m)]
      exact h0
    rw [hdens, withDensity_apply _ (hE_meas m), Measure.restrict_restrict (hE_meas m),
      inter_eq_left.mpr (hE_sub m),
      lintegral_eq_zero_iff' (AEMeasurable.ennreal_ofReal
        (hf_meas.mono_measure (Measure.restrict_mono (hE_sub m) le_rfl)))] at hres0
    have hvol_pos : 0 < volume (E m) := by
      dsimp only [E]
      rw [Real.volume_Ico, ENNReal.ofReal_pos]
      have hba : 0 < b - a := sub_pos.mpr hab
      have hsub : (a + (b - a) / 2 ^ m) - (a + (b - a) / 2 ^ (m + 1)) =
          (b - a) / 2 ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hsub]
      positivity
    have hne_bot : (ae (volume.restrict (E m))).NeBot :=
      ae_neBot.mpr (by simp [hvol_pos.ne'])
    have hae_res : ∀ᵐ x ∂volume.restrict (E m), ENNReal.ofReal (f x) = 0 := hres0
    obtain ⟨x, hfx0, hxE⟩ := (hae_res.and (ae_restrict_mem (hE_meas m))).exists
    have hpos : 0 < f x := hf_pos x (hE_sub m hxE)
    exact hpos.not_ge (ENNReal.ofReal_eq_zero.mp hfx0)
  exact isMomentDeterminate_of_stieltjes_carleman_of_disjoint_pos_measure hIio hmom hcarl
    E hE_meas hE_sub hE_disj hE_pos

/-- Positive witness for `isMomentDeterminate_of_stieltjes_carleman_of_withDensity_pos_on_Icc`:
the uniform probability measure on $[0, 1]$ is Hamburger moment-determinate. -/
theorem isMomentDeterminate_uniform_unitInterval :
    IsMomentDeterminate (⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
      simp⟩⟩ : ProbabilityMeasure ℝ) := by
  let μ : ProbabilityMeasure ℝ := ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; simp⟩⟩
  have hIio : (μ : Measure ℝ) (Iio 0) = 0 := by
    change (volume.restrict (Icc (0 : ℝ) 1)) (Iio 0) = 0
    rw [Measure.restrict_apply measurableSet_Iio, show Iio (0 : ℝ) ∩ Icc 0 1 = ∅ by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hx0 hx1 hx2
      linarith, measure_empty]
  have hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := fun k ↦
    (continuous_pow k).continuousOn.integrableOn_Icc
  have hcarl : SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ n ∂(μ : Measure ℝ))) := by
    refine Or.inr fun hsum ↦ ?_
    have hle : ∀ n : ℕ, (1 : ℝ) ≤
        (Real.sqrt (∫ x : ℝ, x ^ (n + 1) ∂(μ : Measure ℝ))) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := by
      intro n
      have hmom_vol : IntegrableOn (fun x : ℝ ↦ x ^ (n + 1)) (Icc (0 : ℝ) 1) volume := hmom (n + 1)
      have hpos : 0 < ∫ x : ℝ, x ^ (n + 1) ∂(μ : Measure ℝ) := by
        change 0 < ∫ x : ℝ in Icc (0 : ℝ) 1, x ^ (n + 1)
        have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
        have hconst_pos : 0 < ((1 / 2 : ℝ) ^ (n + 1)) * (1 - 1 / 2) := by positivity
        refine lt_of_lt_of_le hconst_pos ?_
        have h12 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) ^ (n + 1)) (Icc (1 / 2 : ℝ) 1) volume :=
          integrableOn_const (C := (1 / 2 : ℝ) ^ (n + 1)) (s := Icc (1 / 2 : ℝ) 1) (μ := volume)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top
        have hmono1 : ∫ _ : ℝ in Icc (1 / 2 : ℝ) 1, (1 / 2 : ℝ) ^ (n + 1) ≤
            ∫ x : ℝ in Icc (1 / 2 : ℝ) 1, x ^ (n + 1) :=
          setIntegral_mono_on h12 (hmom_vol.mono_set hsub) measurableSet_Icc
            fun x hx ↦ pow_le_pow_left₀ (by norm_num) hx.1 (n + 1)
        have hmono2 : ∫ x : ℝ in Icc (1 / 2 : ℝ) 1, x ^ (n + 1) ≤
            ∫ x : ℝ in Icc (0 : ℝ) 1, x ^ (n + 1) :=
          setIntegral_mono_set hmom_vol
            ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ pow_nonneg hx.1 _)
            hsub.eventuallySubset
        calc ((1 / 2 : ℝ) ^ (n + 1)) * (1 - 1 / 2)
          _ = ∫ _ : ℝ in Icc (1 / 2 : ℝ) 1, (1 / 2 : ℝ) ^ (n + 1) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_comm]
          _ ≤ ∫ x : ℝ in Icc (1 / 2 : ℝ) 1, x ^ (n + 1) := hmono1
          _ ≤ ∫ x : ℝ in Icc (0 : ℝ) 1, x ^ (n + 1) := hmono2
      have hle1 : ∫ x : ℝ, x ^ (n + 1) ∂(μ : Measure ℝ) ≤ 1 := by
        change ∫ x : ℝ in Icc (0 : ℝ) 1, x ^ (n + 1) ≤ 1
        have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) volume :=
          integrableOn_const (C := (1 : ℝ)) (s := Icc (0 : ℝ) 1) (μ := volume)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top
        refine (setIntegral_mono_on hmom_vol h1 measurableSet_Icc
          fun x hx ↦ pow_le_one₀ hx.1 hx.2).trans_eq ?_
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hsqrt_le : Real.sqrt (∫ x : ℝ, x ^ (n + 1) ∂(μ : Measure ℝ)) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hle1⟩
      have hexp_np : -(1 : ℝ) / ((n : ℝ) + 1) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (by positivity)
      simpa using Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hpos) hsqrt_le hexp_np
    have hnot : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hle hsum
    exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hnot)
  refine isMomentDeterminate_of_stieltjes_carleman_of_withDensity_pos_on_Icc (a := 0) (b := 1)
    (f := fun _ ↦ 1) hIio hmom hcarl zero_lt_one aemeasurable_const (fun _ _ ↦ one_pos) ?_
  change (volume.restrict (Icc (0 : ℝ) 1)).restrict (Icc 0 1) =
    (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal 1)
  rw [Measure.restrict_restrict measurableSet_Icc, inter_self]
  have h1 : (fun _ : ℝ ↦ ENNReal.ofReal 1) = (1 : ℝ → ℝ≥0∞) := by ext; simp
  rw [h1, withDensity_one]

end StieltjesCarlemanHamburger

end ProbabilityTheory
