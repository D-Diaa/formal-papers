module

public import PaperLib.Geometry.SemialgebraicFunction.Basic

import PaperLib.Geometry.RealAlgebraic.OneDim
import PaperLib.Geometry.SemialgebraicFunction.MaximalSpectrum
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Łojasiewicz Inequality for Bounded Continuous Semialgebraic Functions

This module establishes the bivariate polynomial root growth bound near zero and the uniform and
algebraic Łojasiewicz inequalities for the $\mathbb{R}$-algebra $\mathcal{S}^*(X)$ of bounded
continuous semialgebraic real-valued functions on a semialgebraic subset $X \subseteq \mathbb{R}^n$:

1. **Bivariate polynomial root growth bound near zero
   (`Semialgebraic.exists_pow_le_of_isPolynomialRoot_near_zero`)**:
   - If $P \in \mathbb{R}[X_0, X_1]$ is a nonzero bivariate polynomial and $\Phi : \mathbb{R} \to
     \mathbb{R}$ satisfies $0 \le \Phi(t)$, $P(t, \Phi(t)) = 0$ on $(0, \eta)$, and
     $\lim_{t \to 0^+} \Phi(t) = 0$, then $\Phi(t)^N \le t$ on $(0, \delta)$ for $N = \deg P + 1$
     and some $\delta \in (0, \eta]$.
2. **Uniform Łojasiewicz exponent domination from compactification zero-locus inclusion
   (`Semialgebraic.exists_pow_le_mul_of_zeroLocus_subset`)**:
   - For any semialgebraic set $X \subseteq \mathbb{R}^n$ and $f, g \in \mathcal{S}^*(X)$ whose
     maximal zero loci in $\mathrm{Max}(\mathcal{S}^*(X))$ satisfy
     $V_{\mathrm{max}}(f) \subseteq V_{\mathrm{max}}(g)$, there exist an integer $m \ge 1$ and
     a constant $C > 0$ such that $|g(x)|^m \le C |f(x)|$ for all $x \in X$.
3. **Algebraic Łojasiewicz inequality in $\mathcal{S}^*(X)$
   (`Semialgebraic.exists_mul_eq_pow_of_zeroLocus_subset`)**:
   - Under $V_{\mathrm{max}}(f) \subseteq V_{\mathrm{max}}(g)$ in $\mathrm{Max}(\mathcal{S}^*(X))$,
     there exist $h \in \mathcal{S}^*(X)$ and an integer $\ell \ge 1$ such that $g^\ell = f h$.
4. **Domain-authentic witnesses on $\mathbb{R}$**:
   - On $X = \mathbb{R}$, $f(x) = x^2/(1 + x^2)$ and $g(x) = x/(1 + x^2)$ satisfy
     $V_{\mathrm{max}}(f) \subseteq V_{\mathrm{max}}(g)$ and $g^2 = f h$ with
     $h(x) = 1/(1 + x^2) \in \mathcal{S}^*(\mathbb{R})$, whereas no
     $h \in \mathcal{S}^*(\mathbb{R})$ satisfies $g = f h$.

## Main declarations

- `Semialgebraic.exists_pow_le_of_isPolynomialRoot_near_zero`
- `Semialgebraic.exists_pow_le_mul_of_zeroLocus_subset`
- `Semialgebraic.exists_mul_eq_pow_of_zeroLocus_subset`
- `Semialgebraic.exists_lojasiewicz_factorization_ratSq_univ_finOne`
- `Semialgebraic.not_exists_linear_factorization_ratSq_univ_finOne`

## References

- J. F. Fernando and J. M. Gamboa, *On the Krull dimension of rings of continuous semialgebraic
  functions*, J. Algebra 399 (2014), 910–933, Proposition 3.10.
- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) 36, Springer, 1998, Section 2.6.
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti Topology
open scoped Polynomial

namespace Semialgebraic

/-! ### 1. Bivariate Polynomial Root Growth Bound Near Zero -/

section BivariateRootGrowth

private lemma bivar_eval_eq_sum_support (P : MvPolynomial (Fin 2) ℝ) (t y : ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else y) P =
      ∑ d ∈ P.support, P.coeff d * t ^ (d 0) * y ^ (d 1) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp [mul_assoc]

/-- **Bivariate polynomial root growth bound near zero**: if `P : MvPolynomial (Fin 2) ℝ` is
nonzero, `0 < η`, and `Φ : ℝ → ℝ` satisfies `0 ≤ Φ t` and `P(t, Φ t) = 0` on `Set.Ioo 0 η` with
`Tendsto Φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)`, then there exist `N ≥ 1` and `0 < δ ≤ η` such
that `Φ t ^ N ≤ t` for all `t ∈ Set.Ioo 0 δ`. -/
theorem exists_pow_le_of_isPolynomialRoot_near_zero
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    {η : ℝ} (hη : 0 < η) {Φ : ℝ → ℝ}
    (hΦ : ∀ t ∈ Set.Ioo 0 η,
      0 ≤ Φ t ∧ MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else Φ t) P = 0)
    (hΦ_zero : Filter.Tendsto Φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∀ t ∈ Set.Ioo 0 δ, Φ t ^ N ≤ t := by
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  let k₀ : ℕ := P.support.inf' hsupp fun d ↦ d 0
  have hk₀_le : ∀ d ∈ P.support, k₀ ≤ d 0 := fun d hd ↦ Finset.inf'_le _ hd
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp fun d ↦ d 0
  let S₀ : Finset (Fin 2 →₀ ℕ) := P.support.filter fun d ↦ d 0 = k₀
  have hS₀ : S₀.Nonempty := ⟨d₀, Finset.mem_filter.mpr ⟨hd₀_mem, hd₀_eq.symm⟩⟩
  let j₀ : ℕ := S₀.inf' hS₀ fun d ↦ d 1
  obtain ⟨dStar, hdStar_S₀, hdStar_j₀⟩ := Finset.exists_mem_eq_inf' hS₀ fun d ↦ d 1
  have hdStar_mem : dStar ∈ P.support := (Finset.mem_filter.mp hdStar_S₀).1
  have hdStar_0 : dStar 0 = k₀ := (Finset.mem_filter.mp hdStar_S₀).2
  let c₀ : ℝ := P.coeff dStar
  have hc₀_ne : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hdStar_mem
  have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀_ne
  let N : ℕ := P.totalDegree + 1
  have hj₀_lt_N : j₀ + 1 ≤ N := by
    have hdeg : dStar 0 + dStar 1 ≤ P.totalDegree := by
      have hle := MvPolynomial.le_totalDegree hdStar_mem
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    dsimp only [N, j₀]
    rw [hdStar_j₀]
    omega
  let M : ℝ := ∑ d ∈ P.support.erase dStar, |P.coeff d|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := min (1 / 2) (|c₀| / (2 * (M + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hc₀_pos (by linarith))
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΦ_zero ε hε_pos
  let δ : ℝ := min (min η 1) δ₁
  have hδ_pos : 0 < δ := lt_min (lt_min hη zero_lt_one) hδ₁
  refine ⟨N, Nat.le_add_left 1 P.totalDegree, δ, hδ_pos,
    (min_le_left _ _).trans (min_le_left _ _), fun t ht ↦ ?_⟩
  have ht_η : t ∈ Set.Ioo 0 η := ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have ht_lt1 : t < 1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_δ₁ : t < δ₁ := ht.2.trans_le (min_le_right _ _)
  obtain ⟨hΦ_nn, hP_zero⟩ := hΦ t ht_η
  have hΦ_lt_ε : Φ t < ε := by
    have hdist := hnear ht.1 (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht_δ₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hΦ_nn] at hdist
    exact hdist
  have hΦ_lt1 : Φ t < 1 := hΦ_lt_ε.trans_le ((min_le_left _ _).trans (by norm_num))
  by_contra hnot
  push Not at hnot
  have hΦ_pos : 0 < Φ t := by
    by_contra hle0
    have hΦ0 : Φ t = 0 := le_antisymm (not_lt.mp hle0) hΦ_nn
    have hN0 : N ≠ 0 := by omega
    rw [hΦ0, zero_pow hN0] at hnot
    linarith [ht.1]
  have hsum0 : (∑ d ∈ P.support, P.coeff d * t ^ (d 0 - k₀) * Φ t ^ d 1) = 0 := by
    have hdiv : (∑ d ∈ P.support, P.coeff d * t ^ (d 0) * Φ t ^ (d 1)) / t ^ k₀ = 0 := by
      rw [← bivar_eval_eq_sum_support, hP_zero, zero_div]
    rw [Finset.sum_div] at hdiv
    refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans hdiv
    have hk : d 0 = (d 0 - k₀) + k₀ := (Nat.sub_add_cancel (hk₀_le d hd)).symm
    conv_rhs => rw [hk, pow_add]
    have htk : t ^ k₀ ≠ 0 := pow_ne_zero k₀ ht.1.ne'
    have hmul_eq : P.coeff d * (t ^ (d 0 - k₀) * t ^ k₀) * Φ t ^ (d 1) =
        (P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)) * t ^ k₀ := by ring
    rw [hmul_eq, mul_div_cancel_right₀ _ htk]
  have hsum0' :
      c₀ * Φ t ^ j₀ +
        (∑ d ∈ P.support.erase dStar, P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)) = 0 := by
    simpa [c₀, hdStar_0, ← hdStar_j₀] using
      (Finset.add_sum_erase P.support
        (fun d ↦ P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)) hdStar_mem).trans hsum0
  have hc₀_eq : c₀ * Φ t ^ j₀ =
      -(∑ d ∈ P.support.erase dStar, P.coeff d * t ^ (d 0 - k₀) * Φ t ^ d 1) := by
    exact eq_neg_of_add_eq_zero_left hsum0'
  have hmon_bound : ∀ d ∈ P.support.erase dStar,
      |P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)| ≤ |P.coeff d| * Φ t ^ (j₀ + 1) := by
    intro d hd
    have hd_mem : d ∈ P.support := Finset.mem_of_mem_erase hd
    have hd_ne : d ≠ dStar := Finset.ne_of_mem_erase hd
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _),
      abs_of_nonneg (pow_nonneg hΦ_nn _), mul_assoc (|P.coeff d|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases lt_or_eq_of_le (hk₀_le d hd_mem) with hgt | heq
    · have hpow_t : t ^ (d 0 - k₀) ≤ t := by
        simpa using pow_le_pow_of_le_one ht.1.le ht_lt1.le (Nat.sub_pos_of_lt hgt)
      have hpow_Φ1 : Φ t ^ (d 1) ≤ 1 := pow_le_one₀ hΦ_nn hΦ_lt1.le
      have hpow_ΦN : Φ t ^ N ≤ Φ t ^ (j₀ + 1) :=
        pow_le_pow_of_le_one hΦ_nn hΦ_lt1.le hj₀_lt_N
      calc t ^ (d 0 - k₀) * Φ t ^ (d 1) ≤ t * 1 :=
            mul_le_mul hpow_t hpow_Φ1 (pow_nonneg hΦ_nn _) ht.1.le
        _ = t := mul_one t
        _ ≤ Φ t ^ N := hnot.le
        _ ≤ Φ t ^ (j₀ + 1) := hpow_ΦN
    · have hd_S₀ : d ∈ S₀ := Finset.mem_filter.mpr ⟨hd_mem, heq.symm⟩
      have hj₀_le : j₀ ≤ d 1 := Finset.inf'_le _ hd_S₀
      have hj₁_ne : d 1 ≠ j₀ := by
        intro hj_eq
        apply hd_ne
        ext i
        fin_cases i
        · exact heq.symm.trans hdStar_0.symm
        · exact hj_eq.trans hdStar_j₀
      have hj₁_ge : j₀ + 1 ≤ d 1 := Nat.succ_le_of_lt (lt_of_le_of_ne hj₀_le hj₁_ne.symm)
      rw [heq, Nat.sub_self, pow_zero, one_mul]
      exact pow_le_pow_of_le_one hΦ_nn hΦ_lt1.le hj₁_ge
  have habs_le : |c₀| * Φ t ^ j₀ ≤ M * Φ t ^ (j₀ + 1) := by
    calc |c₀| * Φ t ^ j₀ = |c₀ * Φ t ^ j₀| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hΦ_nn _)]
      _ = |∑ d ∈ P.support.erase dStar, P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)| := by
          rw [hc₀_eq, abs_neg]
      _ ≤ (∑ d ∈ P.support.erase dStar, |P.coeff d * t ^ (d 0 - k₀) * Φ t ^ (d 1)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ d ∈ P.support.erase dStar, |P.coeff d| * Φ t ^ (j₀ + 1)) :=
          Finset.sum_le_sum hmon_bound
      _ = M * Φ t ^ (j₀ + 1) := by rw [← Finset.sum_mul]
  have hcancel : |c₀| ≤ M * Φ t := by
    have hmul_le : |c₀| * Φ t ^ j₀ ≤ (M * Φ t) * Φ t ^ j₀ := by
      calc |c₀| * Φ t ^ j₀ ≤ M * Φ t ^ (j₀ + 1) := habs_le
        _ = (M * Φ t) * Φ t ^ j₀ := by rw [pow_succ', mul_assoc]
    exact le_of_mul_le_mul_right hmul_le (pow_pos hΦ_pos j₀)
  have hsmall : M * Φ t < |c₀| := by
    have hM_lt : M < M + 1 := lt_add_one M
    have hε_le : ε ≤ |c₀| / (2 * (M + 1)) := min_le_right _ _
    have hM1_pos : (0 : ℝ) < M + 1 := by linarith
    have hprod : (M + 1) * ε ≤ |c₀| / 2 := by
      calc (M + 1) * ε ≤ (M + 1) * (|c₀| / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hε_le hM1_pos.le
        _ = |c₀| / 2 := by field_simp [hM1_pos.ne']
    nlinarith
  linarith

end BivariateRootGrowth

/-! ### 2. Uniform Łojasiewicz Exponent Domination from Zero-Locus Inclusion -/

section UniformLojasiewicz

private noncomputable def bivarPolyRingEquiv :
    (MvPolynomial (Fin 1) ℝ)[X] ≃+* MvPolynomial (Fin 2) ℝ :=
  ((MvPolynomial.finSuccEquiv ℝ 1).symm).trans
    (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1))

private lemma finSuccEquiv_rename_succ_one (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp [map_mul, ih, MvPolynomial.finSuccEquiv_X_succ]

private lemma eval_bivarPolyRingEquiv (Q : (MvPolynomial (Fin 1) ℝ)[X]) (t y : ℝ) :
    MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else y) (bivarPolyRingEquiv Q) =
      (Q.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval y := by
  have hsymm : ∀ (n : ℕ) (p : MvPolynomial (Fin 1) ℝ),
      (MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.monomial n p) =
        MvPolynomial.X 0 ^ n * MvPolynomial.rename Fin.succ p := by
    intro n p
    apply (MvPolynomial.finSuccEquiv ℝ 1).injective
    rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      finSuccEquiv_rename_succ_one, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial n p =>
    change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else y)
      (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
        ((MvPolynomial.finSuccEquiv ℝ 1).symm (Polynomial.monomial n p))) =
      ((Polynomial.monomial n p).map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval y
    rw [hsymm n p, map_mul, map_pow]
    simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, one_ne_zero, ↓reduceIte,
      Polynomial.map_monomial, Polynomial.eval_monomial]
    rw [mul_comm, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    refine congrArg (fun f ↦ MvPolynomial.eval f p * y ^ n) ?_
    ext i
    fin_cases i
    simp

private lemma isSemialgebraic_extremal_sup_graph {K : Set (Fin 2 → ℝ)} (hK_semi : IsSemialgebraic K)
    {M : ℝ} (hM_nn : 0 ≤ M) (hK_bdd : K ⊆ Metric.closedBall (0 : Fin 2 → ℝ) M) :
    IsSemialgebraicOn
      (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦
        sSup {v : ℝ | ∃ u : ℝ, 0 ≤ u ∧ u ≤ x 0 ∧ 0 ≤ v ∧
          (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ K})
      Set.univ := by
  let P_mem : ℝ → ℝ → Prop := fun t v ↦
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ 0 ≤ v ∧ (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ K
  let U_ub : ℝ → ℝ → Prop := fun t y ↦ ∀ v : ℝ, P_mem t v → v ≤ y
  have hS_bdd : ∀ t : ℝ, BddAbove {v : ℝ | P_mem t v} := fun t ↦ ⟨M, by
    rintro v ⟨u, _, _, hv0, hzK⟩
    have hnorm := hK_bdd hzK
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_nn] at hnorm
    have h1 := hnorm 1
    simpa [Real.norm_eq_abs, abs_of_nonneg hv0] using h1⟩
  have hA₁ : IsSemialgebraic
      {z : (Fin 2 ⊕ Unit) → ℝ | 0 ≤ z (.inr ()) ∧ z (.inr ()) ≤ z (.inl 0) ∧
        0 ≤ z (.inl 1) ∧ (fun i : Fin 2 ↦ if i = 0 then z (.inr ()) else z (.inl 1)) ∈ K} := by
    let gK : Fin 2 → Fin 2 ⊕ Unit := fun i ↦ if i = 0 then .inr () else .inl 1
    have h1 : IsSemialgebraic {z : (Fin 2 ⊕ Unit) → ℝ | 0 ≤ z (.inr ())} := by
      simpa using isSemialgebraic_eval_nonneg (X (.inr ()) : MvPolynomial (Fin 2 ⊕ Unit) ℝ)
    have h2 : IsSemialgebraic {z : (Fin 2 ⊕ Unit) → ℝ | z (.inr ()) ≤ z (.inl 0)} := by
      simpa using isSemialgebraic_eval_le (X (.inr ())) (X (.inl 0) : MvPolynomial (Fin 2 ⊕ Unit) ℝ)
    have h3 : IsSemialgebraic {z : (Fin 2 ⊕ Unit) → ℝ | 0 ≤ z (.inl 1)} := by
      simpa using isSemialgebraic_eval_nonneg (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Unit) ℝ)
    have h4 : IsSemialgebraic
        {z : (Fin 2 ⊕ Unit) → ℝ |
          (fun i : Fin 2 ↦ if i = 0 then z (.inr ()) else z (.inl 1)) ∈ K} := by
      convert hK_semi.preimage_comp gK using 1
      ext z
      simp only [gK, mem_ofPred_eq, mem_preimage, Function.comp_def]
      suffices hfun : (fun i : Fin 2 ↦ if i = 0 then z (.inr ()) else z (.inl 1)) =
          (fun x : Fin 2 ↦ z (if x = 0 then Sum.inr () else Sum.inl 1)) by
        rw [hfun]
      ext i
      fin_cases i <;> rfl
    convert ((h1.inter h2).inter (h3.inter h4)) using 1
    ext z; simp only [mem_ofPred_eq, mem_inter_iff]; tauto
  have hB₁ : IsSemialgebraic {p : Fin 2 → ℝ | P_mem (p 0) (p 1)} := by
    convert hA₁.setOf_exists_sumElim using 1
    ext p
    simp only [P_mem, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨fun _ ↦ u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩
  have hB₂ : IsSemialgebraic {q : Fin 1 → ℝ | ∃ v : ℝ, P_mem (q 0) v} := by
    have hpre : IsSemialgebraic {w : (Fin 1 ⊕ Unit) → ℝ | P_mem (w (.inl 0)) (w (.inr ()))} := by
      convert hB₁.preimage_comp
        (fun i : Fin 2 ↦ if i = 0 then (Sum.inl 0 : Fin 1 ⊕ Unit) else Sum.inr ()) using 1
      ext w; simp [Function.comp_def]
    convert hpre.setOf_exists_sumElim using 1
    ext q
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v (), hv⟩⟩
  have hB₃ : IsSemialgebraic {p : Fin 2 → ℝ | U_ub (p 0) (p 1)} := by
    have hP_inl : IsSemialgebraic
        {z : (Fin 2 ⊕ Unit) → ℝ | P_mem (z (.inl 0)) (z (.inr ()))} := by
      convert hB₁.preimage_comp
        (fun i : Fin 2 ↦ if i = 0 then (Sum.inl 0 : Fin 2 ⊕ Unit) else Sum.inr ()) using 1
      ext z; simp [Function.comp_def]
    have hle : IsSemialgebraic {z : (Fin 2 ⊕ Unit) → ℝ | z (.inr ()) ≤ z (.inl 1)} := by
      simpa using isSemialgebraic_eval_le (X (.inr ())) (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Unit) ℝ)
    convert (hP_inl.compl.union hle).setOf_forall_sumElim using 1
    ext p
    simp only [U_ub, mem_ofPred_eq, mem_union, mem_compl_iff, Sum.elim_inl, Sum.elim_inr,
      ← imp_iff_not_or]
    exact ⟨fun h y hp ↦ h (y ()) hp, fun h v hp ↦ h (fun _ ↦ v) hp⟩
  have hB₄ : IsSemialgebraic {p : Fin 2 → ℝ | ∀ w : ℝ, U_ub (p 0) w → p 1 ≤ w} := by
    have hU_inl : IsSemialgebraic
        {z : (Fin 2 ⊕ Unit) → ℝ | U_ub (z (.inl 0)) (z (.inr ()))} := by
      convert hB₃.preimage_comp
        (fun i : Fin 2 ↦ if i = 0 then (Sum.inl 0 : Fin 2 ⊕ Unit) else Sum.inr ()) using 1
      ext z; simp [Function.comp_def]
    have hle : IsSemialgebraic {z : (Fin 2 ⊕ Unit) → ℝ | z (.inl 1) ≤ z (.inr ())} := by
      simpa using isSemialgebraic_eval_le (X (.inl 1)) (X (.inr ()) : MvPolynomial (Fin 2 ⊕ Unit) ℝ)
    convert (hU_inl.compl.union hle).setOf_forall_sumElim using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Sum.elim_inl, Sum.elim_inr,
      ← imp_iff_not_or]
    exact ⟨fun h y hu ↦ h (y ()) hu, fun h w hu ↦ h (fun _ ↦ w) hu⟩
  have hB₂_lift : IsSemialgebraic {p : Fin 2 → ℝ | ∃ v : ℝ, P_mem (p 0) v} := by
    convert hB₂.preimage_comp (fun _ : Fin 1 ↦ (0 : Fin 2)) using 1
    ext p; simp [Function.comp_def]
  have hy0 : IsSemialgebraic {p : Fin 2 → ℝ | p 1 = 0} := by
    simpa using isSemialgebraic_eval_eq_zero (X 1 : MvPolynomial (Fin 2) ℝ)
  have hG : IsSemialgebraic {p : Fin 2 → ℝ | sSup {v : ℝ | P_mem (p 0) v} = p 1} := by
    convert (hB₂_lift.inter (hB₃.inter hB₄)).union (hB₂_lift.compl.inter hy0) using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hne : (∃ v : ℝ, P_mem (p 0) v)
    · have hne_set : {v : ℝ | P_mem (p 0) v}.Nonempty := hne
      have hlub : sSup {v : ℝ | P_mem (p 0) v} = p 1 ↔
          U_ub (p 0) (p 1) ∧ ∀ w : ℝ, U_ub (p 0) w → p 1 ≤ w := by
        refine ⟨fun heq ↦ ⟨fun v hv ↦ heq ▸ le_csSup (hS_bdd (p 0)) hv,
          fun w hw ↦ heq ▸ csSup_le hne_set hw⟩, ?_⟩
        rintro ⟨h1, h2⟩
        exact le_antisymm (csSup_le hne_set h1) (h2 _ fun v hv ↦ le_csSup (hS_bdd (p 0)) hv)
      tauto
    · have hemp : {v : ℝ | P_mem (p 0) v} = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv ↦ hne ⟨v, hv⟩
      simp [hemp, hne, eq_comm]
  refine isSemialgebraicOn_iff_graph.mpr ?_
  convert hG.preimage_comp
    (fun i : Fin 2 ↦ if i = 0 then (Sum.inl 0 : Fin 1 ⊕ Fin 1) else Sum.inr 0) using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [P_mem, mem_preimage, mem_univ, true_and, mem_ofPred_eq, Function.comp_def,
    _root_.funext_iff, Unique.forall_iff, one_ne_zero, ↓reduceIte,
    Subsingleton.elim default (0 : Fin 1)]

private lemma exists_Ioo_subset_isNashAt_of_unary {Φ : ℝ → ℝ}
    (hΦ : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ Φ (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ Set.Ioi (0 : ℝ)}) :
    ∃ η : ℝ, 0 < η ∧
      (∀ t ∈ Set.Ioo 0 η, IsNashAt (fun x : Fin 1 → ℝ ↦ Φ (x 0)) (fun _ ↦ t)) ∧
      AnalyticOnNhd ℝ Φ (Set.Ioo 0 η) := by
  obtain ⟨P_pts, ℐ, hP_fin, _, _, hℐ_disj, hℐ_prop, _, hIoi_eq, hℐ_reg⟩ :=
    TauCeti.IsSemialgebraicOn.exists_unary_nash_monotonicity_decomposition hΦ
  let P_pos : Set ℝ := P_pts ∩ Set.Ioi 0
  have hP_pos_fin : P_pos.Finite := hP_fin.inter_of_left _
  obtain ⟨b₀, hb₀_pos, hb₀_disj⟩ : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ t ∈ Set.Ioo 0 b₀, t ∉ P_pts := by
    by_cases hne : P_pos.Nonempty
    · let b₀ := hP_pos_fin.toFinset.min' (hP_pos_fin.toFinset_nonempty.mpr hne)
      have hb₀_mem : b₀ ∈ P_pos :=
        hP_pos_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      refine ⟨b₀, hb₀_mem.2, fun t ht htP ↦ ?_⟩
      have hle : b₀ ≤ t :=
        Finset.min'_le _ t (hP_pos_fin.mem_toFinset.mpr ⟨htP, ht.1⟩)
      linarith [ht.2]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun t ht htP ↦ ?_⟩
      have hmem : t ∈ P_pos := ⟨htP, ht.1⟩
      rw [hne] at hmem
      exact hmem
  let t₀ : ℝ := b₀ / 2
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 b₀ := ⟨half_pos hb₀_pos, half_lt_self hb₀_pos⟩
  have ht₀_Ioi : t₀ ∈ Set.Ioi (0 : ℝ) := ht₀_Ioo.1
  rw [hIoi_eq] at ht₀_Ioi
  obtain ⟨J, hJ_mem, ht₀_J⟩ := ht₀_Ioi.resolve_left (hb₀_disj t₀ ht₀_Ioo)
  have hJ_open : IsOpen J := by
    rcases (hℐ_prop J hJ_mem).1 with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]
  let S_low : Set ℝ := {s ∈ Set.Ioo 0 t₀ | s ∉ J}
  have hS_low_empty : S_low = ∅ := by
    by_contra hne
    obtain ⟨s₀, hs₀⟩ := nonempty_iff_ne_empty.mpr hne
    have hS_bdd : BddAbove S_low := ⟨t₀, fun _ hs ↦ hs.1.2.le⟩
    let c : ℝ := sSup S_low
    have hc_ge : s₀ ≤ c := le_csSup hS_bdd hs₀
    have hc_le : c ≤ t₀ := csSup_le ⟨s₀, hs₀⟩ fun _ hs ↦ hs.1.2.le
    have hc_ne_t₀ : c ≠ t₀ := by
      intro hceq
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀_J
      let r₂ : ℝ := min r₁ (t₀ / 2)
      have hr₂ : 0 < r₂ := lt_min hr₁ (by linarith [ht₀_Ioo.1])
      have hub : t₀ - r₂ / 2 ∈ upperBounds S_low := fun s hs ↦ by
        by_contra hgt
        push Not at hgt
        have hdist : dist s t₀ < r₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.1.2), neg_sub]
          linarith [min_le_left r₁ (t₀ / 2)]
        exact hs.2 (hball₁ hdist)
      linarith [csSup_le ⟨s₀, hs₀⟩ hub]
    have hc_lt_t₀ : c < t₀ := lt_of_le_of_ne hc_le hc_ne_t₀
    have hc_Ioo : c ∈ Set.Ioo 0 b₀ := ⟨hs₀.1.1.trans_le hc_ge, hc_lt_t₀.trans ht₀_Ioo.2⟩
    have hc_Ioi : c ∈ Set.Ioi (0 : ℝ) := hc_Ioo.1
    rw [hIoi_eq] at hc_Ioi
    obtain ⟨J', hJ'_mem, hc_J'⟩ := hc_Ioi.resolve_left (hb₀_disj c hc_Ioo)
    have hJ'_open : IsOpen J' := by
      rcases (hℐ_prop J' hJ'_mem).1 with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ'_open c hc_J'
    let r' : ℝ := min r (t₀ - c)
    have hr' : 0 < r' := lt_min hr (sub_pos.mpr hc_lt_t₀)
    have hright_J' : c + r' / 2 ∈ J' := hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr')]
      linarith [min_le_left r (t₀ - c)]
    have hright_J : c + r' / 2 ∈ J := by
      by_contra hnotJ
      have hmem_S : c + r' / 2 ∈ S_low :=
        ⟨⟨by linarith [hc_Ioo.1], by linarith [min_le_right r (t₀ - c)]⟩, hnotJ⟩
      linarith [le_csSup hS_bdd hmem_S]
    obtain ⟨s₁, hs₁_S, hs₁_gt⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ (sub_lt_self c hr')
    have hs₁_J' : s₁ ∈ J' := hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs₁_S)), neg_sub]
      linarith [min_le_left r (t₀ - c)]
    have hJ'_ne_J : J' ≠ J := fun heq ↦ hs₁_S.2 (heq ▸ hs₁_J')
    exact Set.disjoint_left.mp (hℐ_disj hJ'_mem hJ_mem hJ'_ne_J) hright_J' hright_J
  have hsub_J : Set.Ioo 0 t₀ ⊆ J := fun s hs ↦ by
    by_contra hnotJ
    have hmem : s ∈ S_low := ⟨hs, hnotJ⟩
    rw [hS_low_empty] at hmem
    exact hmem
  obtain ⟨hNashJ, hAnalJ, _, _, _⟩ := hℐ_reg J hJ_mem
  exact ⟨t₀, ht₀_Ioo.1, fun t ht ↦ hNashJ t (hsub_J ht), hAnalJ.mono hsub_J⟩

/-- **Uniform Łojasiewicz exponent domination (`[FG2, 3.10]`)**: if `X ⊆ Fin n → ℝ` is
semialgebraic and `f, g : boundedSemialgebraicSubalgebra X hX` satisfy
`MaximalSpectrum.zeroLocus {f} ⊆ MaximalSpectrum.zeroLocus {g}` in
`MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)`, then there exist `m ≥ 1` and `C > 0`
such that `|g.1 x| ^ m ≤ C * |f.1 x|` for all `x : ↥X`. -/
theorem exists_pow_le_mul_of_zeroLocus_subset
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    {f g : boundedSemialgebraicSubalgebra X hX}
    (hsub : MaximalSpectrum.zeroLocus ({f} : Set (boundedSemialgebraicSubalgebra X hX)) ⊆
      MaximalSpectrum.zeroLocus ({g} : Set (boundedSemialgebraicSubalgebra X hX))) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ↥X, |g.1 x| ^ m ≤ C * |f.1 x| := by
  rcases isEmpty_or_nonempty ↥X with hemp | hneX
  · exact ⟨1, le_rfl, 1, zero_lt_one, fun x ↦ hemp.elim x⟩
  have hlim : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ↥X, |f.1 x| < δ → |g.1 x| < ε := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    choose x hx_f hx_g using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
    let mSeq : ℕ → MaximalSpectrum (boundedSemialgebraicSubalgebra X hX) :=
      fun k ↦ boundedFixedMaximalMap X hX (x k)
    obtain ⟨mStar, _, hmStar⟩ :=
      (isCompact_univ : IsCompact
        (Set.univ : Set (MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)))).exists_clusterPt
        (f := Filter.map mSeq atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
    have hf_zero : Tendsto (boundedResidueEvalC X hX f ∘ mSeq) atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      simp only [Function.comp_def, mSeq, boundedResidueEvalC_boundedFixedMaximalMap]
      exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ (hx_f k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hcl_f : ClusterPt (boundedResidueEvalC X hX f mStar) (nhds 0) :=
      hmStar.map (boundedResidueEvalC X hX f).continuous.continuousAt
        (Filter.tendsto_map'_iff.mpr hf_zero)
    have hfmStar : boundedResidueEvalC X hX f mStar = 0 := eq_of_nhds_neBot hcl_f
    have hf_mem : f ∈ mStar.asIdeal :=
      (mem_asIdeal_iff_boundedResidueEval_eq_zero mStar).mpr hfmStar
    have hg_mem : g ∈ mStar.asIdeal := by
      have hm_zero : mStar ∈ MaximalSpectrum.zeroLocus ({g} : Set _) :=
        hsub (MaximalSpectrum.mem_zeroLocus.mpr (Set.singleton_subset_iff.mpr hf_mem))
      exact Set.singleton_subset_iff.mp (MaximalSpectrum.mem_zeroLocus.mp hm_zero)
    have hgmStar : boundedResidueEvalC X hX g mStar = 0 :=
      (mem_asIdeal_iff_boundedResidueEval_eq_zero mStar).mp hg_mem
    have hcl_g : ClusterPt (0 : ℝ) (Filter.map (fun k ↦ g.1 (x k)) atTop) := by
      rw [← hgmStar]
      have hmap_eq : Filter.map (boundedResidueEvalC X hX g) (Filter.map mSeq atTop) =
          Filter.map (fun k ↦ g.1 (x k)) atTop := by
        rw [Filter.map_map]
        congr 1
        ext k
        exact boundedResidueEvalC_boundedFixedMaximalMap X hX g (x k)
      rw [← hmap_eq]
      exact hmStar.map (boundedResidueEvalC X hX g).continuous.continuousAt tendsto_id
    obtain ⟨k, hk_ball⟩ :=
      (Filter.frequently_map.mp (hcl_g.frequently (Metric.ball_mem_nhds (0 : ℝ) hε))).exists
    rw [Real.dist_eq, sub_zero] at hk_ball
    linarith [hx_g k]
  let E : Set (Fin 2 → ℝ) :=
    (fun x : ↥X ↦ fun i : Fin 2 ↦ if i = 0 then |f.1 x| else |g.1 x|) '' Set.univ
  let K : Set (Fin 2 → ℝ) := _root_.closure E
  have hE_semi : IsSemialgebraic E := by
    obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp f.2.1
    obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp g.2.1
    let H : (Fin n → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then |F x ()| else |G x ()|
    have hH : IsSemialgebraicOn H X := by
      refine IsSemialgebraicOn.pi hX fun i ↦ ?_
      fin_cases i
      · exact hF.abs
      · exact hG.abs
    convert hH.isSemialgebraic_image using 1
    ext z
    simp only [E, H, mem_image, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x.1, x.2, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hFeq x.1 x.2, hGeq x.1 x.2]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx⟩, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hFeq x hx, hGeq x hx]
  have hK_semi : IsSemialgebraic K := hE_semi.closure
  obtain ⟨Mf, hMf⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp f.2).2
  obtain ⟨Mg, hMg⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
  let M : ℝ := max (max Mf Mg) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_bdd : K ⊆ Metric.closedBall (0 : Fin 2 → ℝ) M := by
    refine (Metric.isClosed_closedBall (x := (0 : Fin 2 → ℝ)) (ε := M)).closure_subset_iff.mpr ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_pos.le]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, Real.norm_eq_abs, abs_abs]
      exact (hMf x).trans ((le_max_left Mf Mg).trans (le_max_left _ 1))
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_abs]
      exact (hMg x).trans ((le_max_right Mf Mg).trans (le_max_left _ 1))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) M).of_isClosed_subset isClosed_closure hK_bdd
  have hK_nonneg : ∀ z ∈ K, 0 ≤ z 0 ∧ 0 ≤ z 1 := by
    have hcl : IsClosed {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1} :=
      (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le continuous_const (continuous_apply 1))
    refine hcl.closure_subset_iff.mpr ?_
    rintro _ ⟨x, -, rfl⟩
    simp [abs_nonneg]
  have hK_zero_slice : ∀ z ∈ K, z 0 = 0 → z 1 = 0 := by
    intro z hzK hz0
    have hz1_nn : 0 ≤ z 1 := (hK_nonneg z hzK).2
    refine le_antisymm ?_ hz1_nn
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_imp⟩ := hlim (ε / 2) (half_pos hε)
    let r : ℝ := min δ (ε / 2)
    have hr : 0 < r := lt_min hδ (half_pos hε)
    obtain ⟨y, hyE, hydist⟩ := Metric.mem_closure_iff.mp hzK r hr
    obtain ⟨x, -, rfl⟩ := hyE
    have hf_lt : |f.1 x| < δ := by
      have hcoord0 := (dist_pi_lt_iff hr).mp hydist 0
      rw [Real.dist_eq, hz0, zero_sub, abs_neg] at hcoord0
      simpa using hcoord0.trans_le (min_le_left _ _)
    have hg_lt : |g.1 x| < ε / 2 := hδ_imp x hf_lt
    have hcoord1 := (dist_pi_lt_iff hr).mp hydist 1
    rw [Real.dist_eq] at hcoord1
    simp only [one_ne_zero, ↓reduceIte] at hcoord1
    have hsub : z 1 - |g.1 x| < ε / 2 :=
      (le_abs_self _).trans_lt (hcoord1.trans_le (min_le_right _ _))
    linarith
  let S_slice : ℝ → Set ℝ := fun t ↦
    {v : ℝ | ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ 0 ≤ v ∧ (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ K}
  let Φ : ℝ → ℝ := fun t ↦ sSup (S_slice t)
  have hS_bdd : ∀ t : ℝ, BddAbove (S_slice t) := fun t ↦ ⟨M, by
    rintro v ⟨u, _, _, hv0, hzK⟩
    have hnorm := hK_bdd hzK
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM_pos.le] at hnorm
    simpa [Real.norm_eq_abs, abs_of_nonneg hv0] using hnorm 1⟩
  have hΦ_nonneg : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦ by
    by_cases hne : (S_slice t).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hv_mem : v ∈ S_slice t := hv
      obtain ⟨_, _, _, hv0, _⟩ := hv_mem
      exact hv0.trans (le_csSup (hS_bdd t) hv)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [Φ, hne]
  have hg_le_Φ : ∀ x : ↥X, |g.1 x| ≤ Φ (|f.1 x|) := fun x ↦ by
    refine le_csSup (hS_bdd (|f.1 x|)) ⟨|f.1 x|, abs_nonneg _, le_rfl, abs_nonneg _,
      subset_closure ⟨x, Set.mem_univ x, rfl⟩⟩
  have hΦ_tendsto : Tendsto Φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hall⟩ := hnot
    choose t ht_pos ht_lt ht_ge using fun k : ℕ ↦ hall (1 / ((k : ℝ) + 1)) (by positivity)
    have ht_Φ : ∀ k : ℕ, ε ≤ Φ (t k) := fun k ↦ by
      have h := ht_ge k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nonneg (t k))] at h
      exact h
    have hex_uv : ∀ k : ℕ, ∃ u v : ℝ,
        0 ≤ u ∧ u ≤ t k ∧ 0 ≤ v ∧ ε / 2 < v ∧ (fun i : Fin 2 ↦ if i = 0 then u else v) ∈ K := by
      intro k
      have hΦ_pos : 0 < Φ (t k) := lt_of_lt_of_le hε (ht_Φ k)
      have hne_S : (S_slice (t k)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp [Φ, hemp] at hΦ_pos
      obtain ⟨v, hvS, hv_gt⟩ := exists_lt_of_lt_csSup hne_S (by linarith [ht_Φ k] : ε / 2 < Φ (t k))
      obtain ⟨u, hu0, hut, hv0, hzK⟩ := hvS
      exact ⟨u, v, hu0, hut, hv0, hv_gt, hzK⟩
    choose u v hu0 hut hv0 hv_gt hzK using hex_uv
    let zSeq : ℕ → Fin 2 → ℝ := fun k i ↦ if i = 0 then u k else v k
    obtain ⟨z₀, hz₀K, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hzK
    have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (nhds (z₀ 0)) := by
      simpa [zSeq, Function.comp_def] using
        (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hφ_lim
    have hu_zero : Tendsto (fun k ↦ u (φ k)) atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ hu0 (φ k)) (fun k ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have hlt := (ht_lt (φ k)).le
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos (φ k))] at hlt
      exact (hut (φ k)).trans hlt
    have hz₀0 : z₀ 0 = 0 := tendsto_nhds_unique hu_lim hu_zero
    have hz₀1 : z₀ 1 = 0 := hK_zero_slice z₀ hz₀K hz₀0
    have hv_lim : Tendsto (fun k ↦ v (φ k)) atTop (nhds 0) := by
      simpa [zSeq, Function.comp_def, hz₀1] using
        (continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hφ_lim
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hv_lim (ε / 2) (half_pos hε)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv0 (φ k))] at hk
    linarith [hv_gt (φ k)]
  have hΦ_semi_univ : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ Φ (x 0)) Set.univ :=
    isSemialgebraic_extremal_sup_graph hK_semi hM_pos.le hK_bdd
  have hΦ_semi_Ioi : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ Φ (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ Set.Ioi (0 : ℝ)} :=
    hΦ_semi_univ.mono
      (by simpa using isSemialgebraic_eval_pos (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
      (Set.subset_univ _)
  obtain ⟨η, hη, hΦ_nash, hΦ_anal⟩ := exists_Ioo_subset_isNashAt_of_unary hΦ_semi_Ioi
  let t₁ : ℝ := η / 2
  have ht₁ : t₁ ∈ Set.Ioo 0 η := ⟨half_pos hη, half_lt_self hη⟩
  obtain ⟨_, Q, hQ0, hQ_ev⟩ := TauCeti.isNashAt_iff.mp (hΦ_nash t₁ ht₁)
  let P : MvPolynomial (Fin 2) ℝ := bivarPolyRingEquiv Q
  have hP0 : P ≠ 0 := bivarPolyRingEquiv.map_ne_zero_iff.mpr hQ0
  let ψ : ℝ → ℝ := fun t ↦ MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else Φ t) P
  have hψ_anal : AnalyticOnNhd ℝ ψ (Set.Ioo 0 η) := by
    intro t ht
    have hcoord : ∀ i : Fin 2, AnalyticAt ℝ (fun s : ℝ ↦ if i = 0 then s else Φ s) t := by
      intro i
      fin_cases i
      · convert (analyticAt_id : AnalyticAt ℝ id t) using 1
        ext s; simp
      · convert hΦ_anal t ht using 1
        ext s; simp
    change AnalyticAt ℝ
      (fun s : ℝ ↦ MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then s else Φ s) P) t
    induction P using MvPolynomial.induction_on' with
    | add p q ihp ihq =>
      convert ihp.add ihq using 1
      ext s; simp [MvPolynomial.eval_add]
    | monomial d c =>
      convert ((analyticAt_const (v := c)).mul ((hcoord 0).pow (d 0))).mul
        ((hcoord 1).pow (d 1)) using 1
      ext s
      rw [MvPolynomial.eval_monomial, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ d.support)
          (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
        Fin.prod_univ_two]
      simp [mul_assoc]
  have hψ_ev0 : ψ =ᶠ[𝓝 t₁] 0 := by
    have hcont_emb : Continuous fun t : ℝ ↦ (fun _ : Fin 1 ↦ t) :=
      continuous_pi fun _ ↦ continuous_id
    filter_upwards [hcont_emb.continuousAt.eventually hQ_ev] with t ht
    change MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then t else Φ t) (bivarPolyRingEquiv Q) = 0
    rw [eval_bivarPolyRingEquiv]
    exact ht
  have hψ_Ioo : ∀ t ∈ Set.Ioo 0 η, ψ t = 0 := fun t ht ↦
    hψ_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht₁ hψ_ev0 ht
  obtain ⟨N, hN1, δ, hδ, hδη, hΦ_pow⟩ :=
    exists_pow_le_of_isPolynomialRoot_near_zero hP0 hη
      (fun t ht ↦ ⟨hΦ_nonneg t, hψ_Ioo t ht⟩) hΦ_tendsto
  let Mg' : ℝ := max Mg 1
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max 1 (Mg' ^ N / δ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨N, hN1, C, hC_pos, fun x ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg (f.1 x)) with hf0 | hf_pos
  · have hfx0 : f.1 x = 0 := abs_eq_zero.mp hf0.symm
    have hgx0 : g.1 x = 0 := by
      have hfm : boundedFixedMaximalMap X hX x ∈ MaximalSpectrum.zeroLocus ({f} : Set _) :=
        MaximalSpectrum.mem_zeroLocus.mpr (Set.singleton_subset_iff.mpr
          (mem_fixedMaximalIdeal_iff.mpr hfx0))
      have hgm : boundedFixedMaximalMap X hX x ∈ MaximalSpectrum.zeroLocus ({g} : Set _) := hsub hfm
      exact mem_fixedMaximalIdeal_iff.mp
        (Set.singleton_subset_iff.mp (MaximalSpectrum.mem_zeroLocus.mp hgm))
    have hN_ne : N ≠ 0 := by omega
    simp [hfx0, hgx0, zero_pow hN_ne]
  · by_cases hltδ : |f.1 x| < δ
    · calc |g.1 x| ^ N ≤ Φ (|f.1 x|) ^ N :=
            pow_le_pow_left₀ (abs_nonneg _) (hg_le_Φ x) N
        _ ≤ |f.1 x| := hΦ_pow (|f.1 x|) ⟨hf_pos, hltδ⟩
        _ = 1 * |f.1 x| := (one_mul _).symm
        _ ≤ C * |f.1 x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · push Not at hltδ
      calc |g.1 x| ^ N ≤ Mg' ^ N :=
            pow_le_pow_left₀ (abs_nonneg _) ((hMg x).trans (le_max_left _ _)) N
        _ = (Mg' ^ N / δ) * δ := by field_simp [hδ.ne']
        _ ≤ C * |f.1 x| := mul_le_mul (le_max_right _ _) hltδ hδ.le hC_pos.le

end UniformLojasiewicz

/-! ### 3. Algebraic Łojasiewicz Inequality in `𝒮*(X)` -/

section AlgebraicLojasiewicz

/-- **Algebraic Łojasiewicz inequality (`[FG2, 3.10]`)**: if `X ⊆ Fin n → ℝ` is semialgebraic and
`f, g : boundedSemialgebraicSubalgebra X hX` satisfy
`MaximalSpectrum.zeroLocus {f} ⊆ MaximalSpectrum.zeroLocus {g}` in
`MaximalSpectrum (boundedSemialgebraicSubalgebra X hX)`, then there exist
`h : boundedSemialgebraicSubalgebra X hX` and `ℓ : ℕ` (`1 ≤ ℓ`) such that `g ^ ℓ = f * h`. -/
theorem exists_mul_eq_pow_of_zeroLocus_subset
    {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSemialgebraic X)
    {f g : boundedSemialgebraicSubalgebra X hX}
    (hsub : MaximalSpectrum.zeroLocus ({f} : Set (boundedSemialgebraicSubalgebra X hX)) ⊆
      MaximalSpectrum.zeroLocus ({g} : Set (boundedSemialgebraicSubalgebra X hX))) :
    ∃ h : boundedSemialgebraicSubalgebra X hX, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ g ^ ℓ = f * h := by
  classical
  obtain ⟨m, hm1, C, hC, hdom⟩ := exists_pow_le_mul_of_zeroLocus_subset hX hsub
  let hFun : ↥X → ℝ := fun x ↦ if f.1 x = 0 then 0 else g.1 x ^ (m + 1) / f.1 x
  have hh_bound : ∀ x : ↥X, |hFun x| ≤ C * |g.1 x| := fun x ↦ by
    dsimp only [hFun]
    split_ifs with hfx
    · simp [mul_nonneg hC.le (abs_nonneg _)]
    · have hfx_pos : 0 < |f.1 x| := abs_pos.mpr hfx
      rw [abs_div, abs_pow, div_le_iff₀ hfx_pos, pow_succ]
      calc |g.1 x| ^ m * |g.1 x| ≤ (C * |f.1 x|) * |g.1 x| :=
            mul_le_mul_of_nonneg_right (hdom x) (abs_nonneg _)
        _ = C * |g.1 x| * |f.1 x| := by ring
  have hh_cont : Continuous hFun := continuous_iff_continuousAt.2 fun x₀ ↦ by
    by_cases hfx₀ : f.1 x₀ = 0
    · have hgx₀ : g.1 x₀ = 0 := by
        have h0 : |g.1 x₀| ^ m ≤ 0 := by simpa [hfx₀] using hdom x₀
        exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm h0 (pow_nonneg (abs_nonneg _) m)))
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hgtend : Tendsto (fun x ↦ C * |g.1 x|) (𝓝 x₀) (𝓝 0) := by
        have hcont : ContinuousAt (fun x ↦ C * |g.1 x|) x₀ :=
          continuousAt_const.mul g.1.continuous.abs.continuousAt
        simpa [ContinuousAt, hgx₀] using hcont
      filter_upwards [Metric.tendsto_nhds.mp hgtend ε hε] with x hx
      rw [Real.dist_eq, show hFun x₀ = 0 by simp [hFun, hfx₀], sub_zero]
      have hx' : C * |g.1 x| < ε := by
        simpa [Real.dist_eq, abs_mul, abs_of_pos hC, abs_abs] using hx
      exact (hh_bound x).trans_lt hx'
    · refine (((g.1.continuous.pow (m + 1)).continuousAt.div
          f.1.continuous.continuousAt hfx₀)).congr ?_
      have hopen : IsOpen {x : ↥X | f.1 x ≠ 0} := isOpen_ne.preimage f.1.continuous
      filter_upwards [hopen.mem_nhds hfx₀] with x hx
      simp [hFun, hx]
  let hCMap : C(↥X, ℝ) := ⟨hFun, hh_cont⟩
  have hh_semi : hCMap ∈ semialgebraicSubalgebra X hX := by
    obtain ⟨F, hF, hFeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp f.2.1
    obtain ⟨G, hG, hGeq⟩ := mem_semialgebraicSubalgebra_iff_exists.mp g.2.1
    have hGpow : ∀ k : ℕ, IsSemialgebraicOn (fun x (_ : Unit) ↦ G x () ^ k) X := by
      intro k
      induction k with
      | zero => simpa using isSemialgebraicOn_const (fun _ : Unit ↦ (1 : ℝ)) hX
      | succ k ih =>
        refine (ih.mul hG).congr fun _ _ ↦ funext fun _ ↦ ?_
        simp [pow_succ]
    refine continuousMap_mem_semialgebraicSubalgebra ((hGpow (m + 1)).div₀ hF) fun x hx ↦ ?_
    rw [hFeq x hx, hGeq x hx]
    rfl
  obtain ⟨Mg, hMg⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp g.2).2
  refine ⟨⟨hCMap, mem_boundedSemialgebraicSubalgebra_iff_bdd.mpr
    ⟨hh_semi, C * Mg, fun x ↦ (hh_bound x).trans (mul_le_mul_of_nonneg_left (hMg x) hC.le)⟩⟩,
    m + 1, Nat.le_add_left 1 m, Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  change g.1 x ^ (m + 1) = f.1 x * hFun x
  dsimp only [hFun]
  split_ifs with hfx
  · have hgx : g.1 x = 0 := by
      have h0 : |g.1 x| ^ m ≤ 0 := by simpa [hfx] using hdom x
      exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm h0 (pow_nonneg (abs_nonneg _) m)))
    simp [hfx, hgx]
  · rw [mul_div_cancel₀ _ hfx]

end AlgebraicLojasiewicz

/-! ### 4. Domain-Authentic Witnesses on `ℝ` -/

section Witnesses

private noncomputable def univFinOneCoord :
    C(↥(Set.univ : Set (Fin 1 → ℝ)), ℝ) :=
  ⟨fun x ↦ eval x.1 (X 0 : MvPolynomial (Fin 1) ℝ),
    (MvPolynomial.continuous_eval _).comp continuous_subtype_val⟩

private lemma univFinOneCoord_apply (x : ↥(Set.univ : Set (Fin 1 → ℝ))) :
    univFinOneCoord x = x.1 0 :=
  MvPolynomial.eval_X 0

private lemma univFinOneCoord_mem_semialgebraic :
    univFinOneCoord ∈ semialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ :=
  eval_mem_semialgebraicSubalgebra isSemialgebraic_univ (X 0 : MvPolynomial (Fin 1) ℝ)

private noncomputable def witnessInvOneAddSq :
    boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ :=
  ⟨⟨fun x ↦ (1 + univFinOneCoord x ^ 2)⁻¹,
      (continuous_const.add (univFinOneCoord.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + univFinOneCoord x ^ 2).ne'⟩,
    inv_one_add_sq_mem_boundedSemialgebraicSubalgebra univFinOneCoord_mem_semialgebraic⟩

private noncomputable def witnessLinearOverOneAddSq :
    boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ :=
  ⟨⟨fun x ↦ univFinOneCoord x / (1 + univFinOneCoord x ^ 2),
      univFinOneCoord.continuous.div (continuous_const.add (univFinOneCoord.continuous.pow 2))
        fun x ↦ (by positivity : (0 : ℝ) < 1 + univFinOneCoord x ^ 2).ne'⟩,
    mul_inv_one_add_sq_mem_boundedSemialgebraicSubalgebra univFinOneCoord_mem_semialgebraic⟩

private noncomputable def witnessSqOverOneAddSq :
    boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ :=
  1 - witnessInvOneAddSq

private lemma witnessSqOverOneAddSq_apply (x : ↥(Set.univ : Set (Fin 1 → ℝ))) :
    witnessSqOverOneAddSq.1 x = (x.1 0) ^ 2 / (1 + (x.1 0) ^ 2) := by
  change 1 - (1 + univFinOneCoord x ^ 2)⁻¹ = (x.1 0) ^ 2 / (1 + (x.1 0) ^ 2)
  rw [univFinOneCoord_apply]
  have hpos : (0 : ℝ) < 1 + (x.1 0) ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

private lemma witnessLinearOverOneAddSq_apply (x : ↥(Set.univ : Set (Fin 1 → ℝ))) :
    witnessLinearOverOneAddSq.1 x = (x.1 0) / (1 + (x.1 0) ^ 2) := by
  change univFinOneCoord x / (1 + univFinOneCoord x ^ 2) = (x.1 0) / (1 + (x.1 0) ^ 2)
  rw [univFinOneCoord_apply]

private lemma witnessInvOneAddSq_apply (x : ↥(Set.univ : Set (Fin 1 → ℝ))) :
    witnessInvOneAddSq.1 x = 1 / (1 + (x.1 0) ^ 2) := by
  change (1 + univFinOneCoord x ^ 2)⁻¹ = 1 / (1 + (x.1 0) ^ 2)
  rw [univFinOneCoord_apply, one_div]

private lemma witness_sq_eq_mul :
    witnessLinearOverOneAddSq ^ 2 = witnessSqOverOneAddSq * witnessInvOneAddSq := by
  refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
  change witnessLinearOverOneAddSq.1 x ^ 2 =
    witnessSqOverOneAddSq.1 x * witnessInvOneAddSq.1 x
  rw [witnessLinearOverOneAddSq_apply, witnessSqOverOneAddSq_apply, witnessInvOneAddSq_apply]
  have hpos : (0 : ℝ) < 1 + (x.1 0) ^ 2 := by positivity
  field_simp [hpos.ne']

private lemma witness_zeroLocus_subset :
    MaximalSpectrum.zeroLocus
      ({witnessSqOverOneAddSq} :
        Set (boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ))
          isSemialgebraic_univ)) ⊆
    MaximalSpectrum.zeroLocus
      ({witnessLinearOverOneAddSq} :
        Set (boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ))
          isSemialgebraic_univ)) := by
  intro m hm
  rw [MaximalSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hm ⊢
  have hsq : witnessLinearOverOneAddSq ^ 2 ∈ m.asIdeal := by
    rw [witness_sq_eq_mul]
    exact m.asIdeal.mul_mem_right _ hm
  exact m.isMaximal.isPrime.mem_of_pow_mem 2 hsq

/-- **Positive Łojasiewicz factorization witness on `ℝ`**: for `f(x) = x₀² / (1 + x₀²)`,
`g(x) = x₀ / (1 + x₀²)`, and `h(x) = 1 / (1 + x₀²)` in `𝒮*(ℝ)`, one has
`MaximalSpectrum.zeroLocus {f} ⊆ MaximalSpectrum.zeroLocus {g}` and `g ^ 2 = f * h`. -/
theorem exists_lojasiewicz_factorization_ratSq_univ_finOne :
    ∃ f g h : boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ,
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), f.1 x = (x.1 0) ^ 2 / (1 + (x.1 0) ^ 2)) ∧
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), g.1 x = (x.1 0) / (1 + (x.1 0) ^ 2)) ∧
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), h.1 x = 1 / (1 + (x.1 0) ^ 2)) ∧
      MaximalSpectrum.zeroLocus ({f} : Set _) ⊆ MaximalSpectrum.zeroLocus ({g} : Set _) ∧
      g ^ 2 = f * h :=
  ⟨witnessSqOverOneAddSq, witnessLinearOverOneAddSq, witnessInvOneAddSq,
    witnessSqOverOneAddSq_apply, witnessLinearOverOneAddSq_apply, witnessInvOneAddSq_apply,
    witness_zeroLocus_subset, witness_sq_eq_mul⟩

/-- **Negative linear-exponent witness on `ℝ`**: for `f(x) = x₀² / (1 + x₀²)` and
`g(x) = x₀ / (1 + x₀²)` in `𝒮*(ℝ)`, `MaximalSpectrum.zeroLocus {f} ⊆ MaximalSpectrum.zeroLocus {g}`
holds, yet there is no `h ∈ 𝒮*(ℝ)` with `g = f * h` (showing that exponent `ℓ = 1` does not
suffice in the algebraic Łojasiewicz inequality). -/
theorem not_exists_linear_factorization_ratSq_univ_finOne :
    ∃ f g : boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ,
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), f.1 x = (x.1 0) ^ 2 / (1 + (x.1 0) ^ 2)) ∧
      (∀ x : ↥(Set.univ : Set (Fin 1 → ℝ)), g.1 x = (x.1 0) / (1 + (x.1 0) ^ 2)) ∧
      MaximalSpectrum.zeroLocus ({f} : Set _) ⊆ MaximalSpectrum.zeroLocus ({g} : Set _) ∧
      ¬ ∃ h : boundedSemialgebraicSubalgebra (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ,
        g = f * h := by
  refine ⟨witnessSqOverOneAddSq, witnessLinearOverOneAddSq,
    witnessSqOverOneAddSq_apply, witnessLinearOverOneAddSq_apply, witness_zeroLocus_subset, ?_⟩
  rintro ⟨h, hgh⟩
  obtain ⟨M, hM⟩ := (mem_boundedSemialgebraicSubalgebra_iff_bdd.mp h.2).2
  let M' : ℝ := max M 0
  let t : ℝ := 1 / (M' + 2)
  have ht_pos : 0 < t := by positivity
  let x : ↥(Set.univ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ t, Set.mem_univ _⟩
  have hval := congrArg (fun u : boundedSemialgebraicSubalgebra
      (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ ↦ u.1 x) hgh
  change witnessLinearOverOneAddSq.1 x = witnessSqOverOneAddSq.1 x * h.1 x at hval
  rw [witnessLinearOverOneAddSq_apply, witnessSqOverOneAddSq_apply] at hval
  have hx0 : x.1 0 = t := rfl
  rw [hx0] at hval
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hmul_t : t * h.1 x = 1 := by
    have h1 := congrArg (· * ((1 + t ^ 2) / t)) hval
    field_simp [hden_pos.ne', ht_pos.ne'] at h1
    linarith
  have hbound : |t * h.1 x| ≤ M' / (M' + 2) := by
    rw [abs_mul, abs_of_pos ht_pos]
    calc t * |h.1 x| ≤ (1 / (M' + 2)) * M' :=
          mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left _ _)) ht_pos.le
      _ = M' / (M' + 2) := by ring
  rw [hmul_t, abs_one] at hbound
  have hlt1 : M' / (M' + 2) < 1 := by
    rw [div_lt_one (by linarith [le_max_right M 0])]
    linarith
  linarith

end Witnesses

end Semialgebraic
