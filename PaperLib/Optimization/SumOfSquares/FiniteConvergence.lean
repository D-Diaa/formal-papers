module

public import PaperLib.Optimization.SumOfSquares.BoundaryHessian

/-!
# Rank-1 Moment Collapse, Finite Convergence, and `Fin 2` Witnesses

This module proves the moment-extraction and finite-convergence consequences of the
Marshall–Nie boundary-Hessian exact SOS theorem
(`PaperLib.Optimization.SumOfSquares.BoundaryHessian`):

1. **Rank-1 point-evaluation moment matrices**: `rank_momentMatrix_eval_eq_one` shows that
   `momentMatrix t (aeval u).toLinearMap` always has rank `1`.
2. **Unconditional rank-1 flat truncation**: `flatTruncation_of_coercive_ideal_add_isSumSq` deduces
   `L f = eval u f`, `L ((X i - C (u i)) ^ 2) = 0`, `L q = eval u q` for `q.totalDegree ≤ ℓ + 1`,
   `L (X i) = u i`, and rank-1 flat moment matrices at every order `2 * t ≤ ℓ + 1`.
3. **Full-order rank-1 collapse under a ball-localizing constraint**:
   `eq_eval_of_coercive_ideal_add_isSumSq_of_ball_localizing` and
   `eq_evalMomentVec_of_coercive_ideal_add_isSumSq` upgrade this to `y = monomialVec (2 * ℓ) u` and
   `(momentMatrix t L).rank = 1` for all `t ≤ ℓ`.
4. **End-to-end finite convergence**: `exists_order_flatTruncation_of_uniqueMin_ssosc` combines
   the coercive SOS representation under unique minimizer + KKT + SSOSC with moment rank-1
   extraction at a finite relaxation order `ℓ₀ ≥ 1`.
5. **Nontrivial `Fin 2` witnesses**: active application to minimizing `X 0` on the unit circle
   `X 0 ^ 2 + X 1 ^ 2 - 1 = 0` at `![-1, 0]`, non-SOS necessity of the ideal term, and a rank-2
   PSD counterexample showing sharpness of the ball-localizing constraint for `t = ℓ`.

## Main declarations

- `Optimization.SumOfSquares.rank_momentMatrix_eval_eq_one`,
  `Optimization.SumOfSquares.flatTruncation_of_coercive_ideal_add_isSumSq`,
  `Optimization.SumOfSquares.eq_eval_of_coercive_ideal_add_isSumSq_of_ball_localizing`,
  `Optimization.SumOfSquares.eq_evalMomentVec_of_coercive_ideal_add_isSumSq`,
  `Optimization.SumOfSquares.exists_order_flatTruncation_of_uniqueMin_ssosc`.
- `Optimization.SumOfSquares.exists_coercive_ideal_add_isSumSq_unitCircle_X_zero`,
  `Optimization.SumOfSquares.not_isSumSq_X_zero_add_one_fin2`,
  `Optimization.SumOfSquares.not_rank_momentMatrix_eq_one_without_ball_localizing_fin2`.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

section MomentExtraction

variable {σ : Type*}

private noncomputable def shiftedMonomial (u : σ → ℝ) (α : σ →₀ ℕ) : MvPolynomial σ ℝ :=
  (translateEquiv u).symm (monomial α 1)

private lemma shiftedMonomial_def (u : σ → ℝ) (α : σ →₀ ℕ) :
    shiftedMonomial u α = (translateEquiv u).symm (monomial α 1) := rfl

private lemma shiftedMonomial_single (u : σ → ℝ) (i : σ) :
    shiftedMonomial u (Finsupp.single i 1) = X i - C (u i) := by
  rw [shiftedMonomial_def, ← X, translateEquiv_symm_X]

private lemma shiftedMonomial_add (u : σ → ℝ) (α β : σ →₀ ℕ) :
    shiftedMonomial u (α + β) = shiftedMonomial u α * shiftedMonomial u β := by
  simp only [shiftedMonomial_def, ← map_mul, monomial_mul_monomial, one_mul]

private lemma totalDegree_shiftedMonomial_le (u : σ → ℝ) (α : σ →₀ ℕ) :
    (shiftedMonomial u α).totalDegree ≤ α.degree := by
  have hsymm : ∀ q : MvPolynomial σ ℝ, (translateEquiv u).symm q = translateEquiv (-u) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, sub_eq_add_neg]
  rw [shiftedMonomial_def, hsymm]
  exact (totalDegree_translateEquiv_le (-u) (monomial α 1)).trans (totalDegree_monomial_le α 1)

private lemma rieszMap_mul_eq_zero_of_sq_eq_zero [Finite σ] {ℓ : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hPSD : (momentMatrix ℓ L).PosSemidef)
    {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ ℓ) (hq : q.totalDegree ≤ ℓ)
    (hp0 : L (p ^ 2) = 0) : L (p * q) = 0 := by
  have hquad : ∀ t : ℝ, 0 ≤ L (q ^ 2) + 2 * t * L (p * q) := fun t ↦ by
    have hdeg : (q + C t * p).totalDegree ≤ ℓ := (totalDegree_add _ _).trans
      (max_le hq ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hp)))
    have hnn := (posSemidef_momentMatrix_iff.mp hPSD) _ (isBoundedDegreeSOS_sq hdeg)
    have hexp : (q + C t * p) ^ 2 = q ^ 2 + (2 * t) • (p * q) + (t ^ 2) • (p ^ 2) := by
      simp only [smul_eq_C_mul, map_mul, map_ofNat, map_pow]; ring
    rw [hexp, map_add, map_add, map_smul, map_smul, hp0, smul_zero, add_zero, smul_eq_mul] at hnn
    exact hnn
  by_contra hne
  have h := hquad (-(L (q ^ 2) + 1) / (2 * L (p * q)))
  have hcancel : 2 * (-(L (q ^ 2) + 1) / (2 * L (p * q))) * L (p * q) = -(L (q ^ 2) + 1) := by
    field_simp [hne]
  linarith

private lemma exists_add_split_of_degree_le {a b : ℕ} {α : σ →₀ ℕ}
    (hpos : 1 ≤ α.degree) (hle : α.degree ≤ a + b) (ha : 1 ≤ a) :
    ∃ β γ : σ →₀ ℕ, α = β + γ ∧ 1 ≤ β.degree ∧ β.degree ≤ a ∧ γ.degree ≤ b := by
  have haux : ∀ m : ℕ, ∀ δ : σ →₀ ℕ, δ.degree = m → 1 ≤ m → m ≤ a + b →
      ∃ β γ : σ →₀ ℕ, δ = β + γ ∧ 1 ≤ β.degree ∧ β.degree ≤ a ∧ γ.degree ≤ b := by
    intro m; induction m with
    | zero => intro _ _ h1 _; omega
    | succ m ih =>
      intro δ hdeg _ hle'
      obtain ⟨s, δ', hadd, hdeg'⟩ := exists_peel_exponent hdeg
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨Finsupp.single s 1, 0, by rw [← hadd, eq_zero_of_degree_eq_zero hdeg'],
          by simp, by simp [ha], by simp⟩
      · obtain ⟨β, γ, hEq, hβ1, hβa, hγb⟩ := ih δ' hdeg' (by omega) (by omega)
        have hsum : β.degree + γ.degree = m := by rw [← map_add, ← hEq, hdeg']
        by_cases hβlt : β.degree < a
        · exact ⟨β + Finsupp.single s 1, γ, by rw [← hadd, hEq]; abel,
            by rw [map_add, Finsupp.degree_single]; omega,
            by rw [map_add, Finsupp.degree_single]; omega, hγb⟩
        · exact ⟨β, γ + Finsupp.single s 1, by rw [← hadd, hEq]; abel,
            hβ1, hβa, by rw [map_add, Finsupp.degree_single]; omega⟩
  exact haux α.degree α rfl hpos hle

private lemma rieszMap_eq_eval_of_shifted_sq_eq_zero [Finite σ] {ℓ r : ℕ} (hr : r < ℓ)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hPSD : (momentMatrix ℓ L).PosSemidef)
    {u : σ → ℝ}
    (hsq : ∀ β : σ →₀ ℕ, 1 ≤ β.degree → β.degree ≤ r + 1 → L (shiftedMonomial u β ^ 2) = 0)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ r + 1 + ℓ) :
    L q = eval u q := by
  classical
  let q' : MvPolynomial σ ℝ := translateEquiv u q
  have hq'_deg : q'.totalDegree ≤ r + 1 + ℓ := (totalDegree_translateEquiv_le u q).trans hq
  have hq_exp : q = C (eval u q) +
      ∑ α ∈ q'.support.erase 0, q'.coeff α • shiftedMonomial u α := by
    have hsum : q' = C (q'.coeff 0) + ∑ α ∈ q'.support.erase 0, q'.coeff α • monomial α 1 := by
      have h1 : q' = ∑ α ∈ q'.support, q'.coeff α • monomial α 1 := by
        conv_lhs => rw [q'.as_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
      by_cases h0 : (0 : σ →₀ ℕ) ∈ q'.support
      · nth_rw 1 [h1]
        rw [← Finset.add_sum_erase _ _ h0, smul_monomial, smul_eq_mul, mul_one,
          monomial_zero', C_apply]
      · rw [notMem_support_iff.mp h0, map_zero, zero_add, Finset.erase_eq_of_notMem h0]; exact h1
    have hcoeff0 : q'.coeff 0 = eval u q := by
      rw [← constantCoeff_eq, ← eval_zero, show q' = translateEquiv u q from rfl,
        eval_translateEquiv, zero_add]
    have hsymm := congrArg (translateEquiv u).symm hsum
    simp only [q', AlgEquiv.symm_apply_apply, map_add, translateEquiv_symm_C, map_sum,
      map_smul, hcoeff0] at hsymm
    simpa only [shiftedMonomial_def] using hsymm
  have hLC : L (C (eval u q)) = eval u q := by
    rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
  conv_lhs => rw [hq_exp, map_add, hLC, map_sum]
  suffices hzero : ∑ α ∈ q'.support.erase 0, L (q'.coeff α • shiftedMonomial u α) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [map_smul]
  have hα_pos : 1 ≤ α.degree := by
    by_contra h0
    exact (Finset.mem_erase.mp hα).1 (eq_zero_of_degree_eq_zero (by omega))
  have hα_le : α.degree ≤ (r + 1) + ℓ :=
    (MvPolynomial.le_totalDegree (Finset.mem_erase.mp hα).2).trans hq'_deg
  obtain ⟨β, γ, rfl, hβ1, hβr, hγℓ⟩ := exists_add_split_of_degree_le hα_pos hα_le (by omega)
  rw [shiftedMonomial_add, rieszMap_mul_eq_zero_of_sq_eq_zero hPSD
    ((totalDegree_shiftedMonomial_le u β).trans (by omega))
    ((totalDegree_shiftedMonomial_le u γ).trans hγℓ)
    (hsq β hβ1 hβr), smul_zero]

private lemma totalDegree_X_sub_C_le (u : ℝ) (i : σ) :
    (X i - C u : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) ?_)
  rw [show -(C u : MvPolynomial σ ℝ) = (-1 : ℝ) • C u by simp]
  exact (totalDegree_smul_le (-1 : ℝ) _).trans (by simp)

private lemma rieszMap_X_sub_sq_eq_zero_of_coercive_cert [Fintype σ] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hPSD : (momentMatrix ℓ L).PosSemidef)
    {f g s : MvPolynomial σ ℝ} {u : σ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hLg : L g = 0) (hs : IsBoundedDegreeSOS ℓ s) (hLf : L f ≤ eval u f)
    (hcert : f - C (eval u f) - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 = g + s) :
    ∀ i : σ, L ((X i - C (u i)) ^ 2) = 0 := by
  have hLs : 0 ≤ L s := (posSemidef_momentMatrix_iff.mp hPSD) s hs
  have hLC : L (C (eval u f)) = eval u f := by
    rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
  have hL_cert := congrArg L hcert
  rw [map_sub, map_sub, hLC, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_sum,
    map_add, hLg, zero_add] at hL_cert
  have hsum_nonpos : ∑ i : σ, L ((X i - C (u i)) ^ 2) ≤ 0 := by nlinarith
  have hterm_nn : ∀ i : σ, 0 ≤ L ((X i - C (u i)) ^ 2) := fun i ↦
    (posSemidef_momentMatrix_iff.mp hPSD) _
      (isBoundedDegreeSOS_sq ((totalDegree_X_sub_C_le (u i) i).trans hℓ))
  have hsum_zero := le_antisymm hsum_nonpos (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum_zero i (Finset.mem_univ i)

/-- The truncated moment matrix `momentMatrix t (aeval u).toLinearMap` of every point-evaluation
functional has rank `1`. -/
theorem rank_momentMatrix_eval_eq_one [Fintype σ] (t : ℕ) (u : σ → ℝ) :
    (momentMatrix t (aeval u).toLinearMap).rank = 1 := by
  have hge := one_le_rank_momentMatrix_of_map_one (d := t) (L := (aeval u).toLinearMap) (by simp)
  let A : Matrix (Fin 1) (BoundedDegreeIndex σ t) ℝ := Matrix.of fun _ α ↦ monomialVec t u α
  have hM : momentMatrix t (aeval u).toLinearMap = Aᵀ * A := by
    rw [momentMatrix_eval_eq_vecMulVec]; ext α β
    simp [A, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hle : (momentMatrix t (aeval u).toLinearMap).rank ≤ 1 := by
    rw [hM, Matrix.rank_transpose_mul_self]; exact A.rank_le_card_height.trans (by simp)
  exact le_antisymm hle hge

/-- **Unconditional Rank-1 Flat Truncation from a Coercive SOS Certificate**: given a Riesz
functional `L` with `L 1 = 1`, `(momentMatrix ℓ L).PosSemidef` (`1 ≤ ℓ`), `L g = 0`,
`IsBoundedDegreeSOS ℓ s`, `L f ≤ eval u f`, and a coercive certificate
`f - C (eval u f) - C ε * ∑ i, (X i - C (u i)) ^ 2 = g + s` (`0 < ε`), `L` annihilates every
`(X i - C (u i)) ^ 2`, agrees with point evaluation `eval u` on all polynomials of total degree at
most `ℓ + 1`, extracts the exact minimizer `L (X i) = u i`, and has rank-1 flat moment matrices at
every truncation order `t` satisfying `2 * t ≤ ℓ + 1`. -/
theorem flatTruncation_of_coercive_ideal_add_isSumSq [Fintype σ] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hPSD : (momentMatrix ℓ L).PosSemidef)
    {f g s : MvPolynomial σ ℝ} {u : σ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hLg : L g = 0) (hs : IsBoundedDegreeSOS ℓ s) (hLf : L f ≤ eval u f)
    (hcert : f - C (eval u f) - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 = g + s) :
    L f = eval u f ∧
    (∀ i : σ, L ((X i - C (u i)) ^ 2) = 0) ∧
    (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ ℓ + 1 → L q = eval u q) ∧
    (∀ i : σ, L (X i) = u i) ∧
    (∀ t : ℕ, 2 * t ≤ ℓ + 1 → momentMatrix t L = momentMatrix t (aeval u).toLinearMap) ∧
    (∀ t : ℕ, 2 * t ≤ ℓ + 1 → (momentMatrix t L).rank = 1) ∧
    (∀ t k : ℕ, 1 ≤ k → k ≤ t → 2 * t ≤ ℓ + 1 → IsFlatMomentMatrix t k L) := by
  have hsq1 := rieszMap_X_sub_sq_eq_zero_of_coercive_cert hℓ hL1 hPSD hε hLg hs hLf hcert
  have hLf_eq : L f = eval u f := by
    have hLs : 0 ≤ L s := (posSemidef_momentMatrix_iff.mp hPSD) s hs
    have hLC : L (C (eval u f)) = eval u f := by
      rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
    have hL_cert := congrArg L hcert
    rw [map_sub, map_sub, hLC, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_sum,
      Finset.sum_eq_zero (fun i _ ↦ hsq1 i), mul_zero, sub_zero, map_add, hLg, zero_add] at hL_cert
    linarith
  have hsq_deg1 : ∀ β : σ →₀ ℕ, 1 ≤ β.degree → β.degree ≤ 0 + 1 →
      L (shiftedMonomial u β ^ 2) = 0 := fun β h1 h2 ↦ by
    obtain ⟨i, β', hadd, hβ'⟩ := exists_peel_exponent (show β.degree = 0 + 1 by omega)
    rw [show β = Finsupp.single i 1 by rw [← hadd, eq_zero_of_degree_eq_zero hβ', add_zero],
      shiftedMonomial_single]
    exact hsq1 i
  have hrep : ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ ℓ + 1 → L q = eval u q := fun q hq ↦
    rieszMap_eq_eval_of_shifted_sq_eq_zero (r := 0) (by omega) hL1 hPSD hsq_deg1 (by omega)
  have hLX : ∀ i : σ, L (X i) = u i := fun i ↦ by
    simpa using hrep (X i) ((totalDegree_X i).le.trans (by omega))
  have hM : ∀ t : ℕ, 2 * t ≤ ℓ + 1 → momentMatrix t L = momentMatrix t (aeval u).toLinearMap := by
    intro t ht; ext α β
    simp only [momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
    have hdeg : (α.1 + β.1).degree ≤ ℓ + 1 := by rw [map_add]; have := α.2; have := β.2; omega
    exact hrep _ ((totalDegree_monomial_le _ _).trans hdeg)
  have hrank : ∀ t : ℕ, 2 * t ≤ ℓ + 1 → (momentMatrix t L).rank = 1 := fun t ht ↦ by
    rw [hM t ht]; exact rank_momentMatrix_eval_eq_one t u
  have hflat : ∀ t k : ℕ, 1 ≤ k → k ≤ t → 2 * t ≤ ℓ + 1 → IsFlatMomentMatrix t k L :=
    fun t k hk1 hkt ht ↦ ⟨hk1, hkt, by rw [hrank t ht, hrank (t - k) (by omega)]⟩
  exact ⟨hLf_eq, hsq1, hrep, hLX, hM, hrank, hflat⟩

/-- **Upgraded Rank-1 Moment Collapse under a Ball-Localizing Constraint**: if `L` satisfies the
hypotheses of `flatTruncation_of_coercive_ideal_add_isSumSq` together with a ball-localizing PSD
constraint `(localizingMatrix r (C R2 - ∑ i, (X i - C (u i)) ^ 2) L).PosSemidef` for some `r < ℓ`
and `R2 : ℝ`, then `L` agrees with `eval u` on all polynomials of total degree at most `r + 1 + ℓ`,
and `momentMatrix t L = momentMatrix t (aeval u).toLinearMap` of rank `1` for every `t` with
`2 * t ≤ r + 1 + ℓ`. -/
theorem eq_eval_of_coercive_ideal_add_isSumSq_of_ball_localizing [Fintype σ] {ℓ r : ℕ}
    (hr : r < ℓ) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hPSD : (momentMatrix ℓ L).PosSemidef) {f g s : MvPolynomial σ ℝ} {u : σ → ℝ} {ε R2 : ℝ}
    (hε : 0 < ε) (hLg : L g = 0) (hs : IsBoundedDegreeSOS ℓ s) (hLf : L f ≤ eval u f)
    (hcert : f - C (eval u f) - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 = g + s)
    (hball : (localizingMatrix r (C R2 - ∑ i : σ, (X i - C (u i)) ^ 2) L).PosSemidef) :
    (∀ i : σ, L ((X i - C (u i)) ^ 2) = 0) ∧
    (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ r + 1 + ℓ → L q = eval u q) ∧
    (∀ t : ℕ, 2 * t ≤ r + 1 + ℓ → momentMatrix t L = momentMatrix t (aeval u).toLinearMap) ∧
    (∀ t : ℕ, 2 * t ≤ r + 1 + ℓ → (momentMatrix t L).rank = 1) := by
  have hsq1 := rieszMap_X_sub_sq_eq_zero_of_coercive_cert (by omega) hL1 hPSD hε hLg hs hLf hcert
  have hsq_ind : ∀ k : ℕ, 1 ≤ k → k ≤ r + 1 → ∀ β : σ →₀ ℕ, β.degree = k →
      L (shiftedMonomial u β ^ 2) = 0 := by
    intro k; induction k with
    | zero => intro h1; omega
    | succ k ih =>
      intro _ hkr β hβdeg
      obtain ⟨i, β', hadd, hβ'deg⟩ := exists_peel_exponent hβdeg
      by_cases hk0 : k = 0
      · subst hk0
        rw [show β = Finsupp.single i 1 by rw [← hadd, eq_zero_of_degree_eq_zero hβ'deg, add_zero],
          shiftedMonomial_single]
        exact hsq1 i
      · have hβ'0 := ih (by omega) (by omega) β' hβ'deg
        have hloc_nn : 0 ≤ L ((C R2 - ∑ j : σ, (X j - C (u j)) ^ 2) * shiftedMonomial u β' ^ 2) :=
          (posSemidef_localizingMatrix_iff.mp hball) _
            (isBoundedDegreeSOS_sq ((totalDegree_shiftedMonomial_le u β').trans (by omega)))
        rw [sub_mul, map_sub, ← smul_eq_C_mul, map_smul, hβ'0, smul_zero, zero_sub,
          Finset.sum_mul, map_sum] at hloc_nn
        have hterm_nn : ∀ j : σ, 0 ≤ L ((X j - C (u j)) ^ 2 * shiftedMonomial u β' ^ 2) :=
          fun j ↦ by
            rw [← mul_pow]
            have hdeg_j : ((X j - C (u j)) * shiftedMonomial u β').totalDegree ≤ ℓ :=
              (totalDegree_mul _ _).trans (by
                have h1 := totalDegree_X_sub_C_le (u j) j
                have h2 : (shiftedMonomial u β').totalDegree ≤ k :=
                  (totalDegree_shiftedMonomial_le u β').trans (by omega)
                omega)
            exact (posSemidef_momentMatrix_iff.mp hPSD) _ (isBoundedDegreeSOS_sq hdeg_j)
        have hsum0 := le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum0 i
          (Finset.mem_univ i)
        rw [← hadd, shiftedMonomial_add, shiftedMonomial_single, mul_pow]
        exact hi0
  have hrep : ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ r + 1 + ℓ → L q = eval u q := fun q hq ↦
    rieszMap_eq_eval_of_shifted_sq_eq_zero hr hL1 hPSD
      (fun β h1 h2 ↦ hsq_ind β.degree h1 h2 β rfl) hq
  have hM : ∀ t : ℕ, 2 * t ≤ r + 1 + ℓ →
      momentMatrix t L = momentMatrix t (aeval u).toLinearMap := fun t ht ↦ by
    ext α β; simp only [momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]
    have hdeg : (α.1 + β.1).degree ≤ r + 1 + ℓ := by rw [map_add]; have := α.2; have := β.2; omega
    exact hrep _ ((totalDegree_monomial_le _ _).trans hdeg)
  have hrank : ∀ t : ℕ, 2 * t ≤ r + 1 + ℓ → (momentMatrix t L).rank = 1 := fun t ht ↦ by
    rw [hM t ht]; exact rank_momentMatrix_eval_eq_one t u
  exact ⟨hsq1, hrep, hM, hrank⟩

/-- **Full-Order Rank-1 Collapse for Truncated Moment Sequences**: if `y` is a truncated moment
vector of order `2 * ℓ` (`1 ≤ ℓ`) whose Riesz functional `L := truncatedRieszMap ℓ y` satisfies
`L 1 = 1`, `(momentMatrix ℓ L).PosSemidef`, a coercive certificate
`f - C (eval u f) - C ε * ∑ i, (X i - C (u i)) ^ 2 = g + s` with `0 < ε`, `L g = 0`,
`IsBoundedDegreeSOS ℓ s`, `L f ≤ eval u f`, and the ball-localizing constraint
`(localizingMatrix (ℓ - 1) (C R2 - ∑ i, (X i - C (u i)) ^ 2) L).PosSemidef`, then
`y = monomialVec (2 * ℓ) u`, `L` agrees with `eval u` on all polynomials of degree `≤ 2 * ℓ`,
`momentMatrix t L = momentMatrix t (aeval u).toLinearMap` and `(momentMatrix t L).rank = 1` for
every `t ≤ ℓ`, and every first-order moment equals `u i`. -/
theorem eq_evalMomentVec_of_coercive_ideal_add_isSumSq [Fintype σ] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {y : BoundedDegreeIndex σ (2 * ℓ) → ℝ}
    (hL1 : truncatedRieszMap ℓ y 1 = 1)
    (hPSD : (momentMatrix ℓ (truncatedRieszMap ℓ y)).PosSemidef)
    {f g s : MvPolynomial σ ℝ} {u : σ → ℝ} {ε R2 : ℝ} (hε : 0 < ε)
    (hLg : truncatedRieszMap ℓ y g = 0) (hs : IsBoundedDegreeSOS ℓ s)
    (hLf : truncatedRieszMap ℓ y f ≤ eval u f)
    (hcert : f - C (eval u f) - C ε * ∑ i : σ, (X i - C (u i)) ^ 2 = g + s)
    (hball : (localizingMatrix (ℓ - 1) (C R2 - ∑ i : σ, (X i - C (u i)) ^ 2)
      (truncatedRieszMap ℓ y)).PosSemidef) :
    let L := truncatedRieszMap ℓ y
    (∀ i : σ, L ((X i - C (u i)) ^ 2) = 0) ∧
    (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * ℓ → L q = eval u q) ∧
    y = monomialVec (2 * ℓ) u ∧
    (∀ t : ℕ, t ≤ ℓ → momentMatrix t L = momentMatrix t (aeval u).toLinearMap) ∧
    (∀ t : ℕ, t ≤ ℓ → (momentMatrix t L).rank = 1) ∧
    (∀ i : σ, y ⟨Finsupp.single i 1, by simp; omega⟩ = u i) := by
  intro L
  obtain ⟨hsq1, hrep', hM', hrank'⟩ :=
    eq_eval_of_coercive_ideal_add_isSumSq_of_ball_localizing (r := ℓ - 1) (by omega)
      hL1 hPSD hε hLg hs hLf hcert hball
  have hrep : ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * ℓ → L q = eval u q := fun q hq ↦
    hrep' q (by omega)
  have hy_eq : y = monomialVec (2 * ℓ) u := by
    ext α; rw [← truncatedRieszMap_monomial ℓ y α, ← eval_monomial_eq_monomialVec u α]
    exact hrep (monomial α.1 1) ((totalDegree_monomial_le α.1 1).trans α.2)
  have hfirst : ∀ i : σ, y ⟨Finsupp.single i 1, by simp; omega⟩ = u i := fun i ↦ by
    rw [← truncatedRieszMap_X hℓ y i]
    simpa using hrep (X i) ((totalDegree_X i).le.trans (by omega))
  exact ⟨hsq1, hrep, hy_eq, fun t ht ↦ hM' t (by omega), fun t ht ↦ hrank' t (by omega), hfirst⟩

/-- **Finite Convergence and Rank-1 Flat Truncation for Compact Varieties under Unique Minimizer +
KKT + SSOSC**: under the hypotheses of `exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc`,
there exists a finite relaxation order `ℓ₀ ≥ 1` such that for every order `ℓ ≥ ℓ₀` and every Riesz
functional `L` satisfying `L 1 = 1`, `(momentMatrix ℓ L).PosSemidef`,
`∀ j q, (p j * q).totalDegree ≤ 2 * ℓ → L (p j * q) = 0`, and `L f ≤ eval u f`, one has exact
optimal value `L f = eval u f`, exact minimizer extraction `L (X i) = u i`, agreement with
`eval u` up to degree `ℓ + 1`, and rank-1 flat truncation at every order `t` with `2 * t ≤ ℓ + 1`.
-/
theorem exists_order_flatTruncation_of_uniqueMin_ssosc [Fintype σ] {m : ℕ}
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
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ → ∀ (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ),
      L 1 = 1 → (momentMatrix ℓ L).PosSemidef →
      (∀ (j : Fin m) (q : MvPolynomial σ ℝ), (p j * q).totalDegree ≤ 2 * ℓ → L (p j * q) = 0) →
      L f ≤ eval u f →
      L f = eval u f ∧
      (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ ℓ + 1 → L q = eval u q) ∧
      (∀ i : σ, L (X i) = u i) ∧
      (∀ t : ℕ, 2 * t ≤ ℓ + 1 →
        momentMatrix t L = momentMatrix t (aeval u).toLinearMap ∧ (momentMatrix t L).rank = 1) ∧
      (∀ t k : ℕ, 1 ≤ k → k ≤ t → 2 * t ≤ ℓ + 1 → IsFlatMomentMatrix t k L) := by
  obtain ⟨ε, hε, g, hg, s, hs, hcert⟩ :=
    exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc p f hVc hu hstrict lam hKKT hSSOSC
  obtain ⟨d_s, hs_deg⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hs
  obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ ℝ)).mp hg
  let ℓ₀ : ℕ := max 1 (max d_s (Finset.univ.sup fun j : Fin m ↦ polyHalfDegree (p j * h j)))
  refine ⟨ℓ₀, le_max_left _ _, fun ℓ hℓ L hL1 hPSD hvan hLf ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := (le_max_left 1 _).trans hℓ
  have hds_le : d_s ≤ ℓ := ((le_max_left _ _).trans (le_max_right 1 _)).trans hℓ
  have hdg_le : (Finset.univ.sup fun j : Fin m ↦ polyHalfDegree (p j * h j)) ≤ ℓ :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans hℓ
  have hLg : L g = 0 := by
    rw [← hh, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_eq_mul, mul_comm]; refine hvan j (h j) (polyHalfDegree_le_iff.mp ?_)
    exact (Finset.le_sup (f := fun j : Fin m ↦ polyHalfDegree (p j * h j))
      (Finset.mem_univ j)).trans hdg_le
  obtain ⟨hLf_eq, -, hrep, hLX, hM, hrank, hflat⟩ :=
    flatTruncation_of_coercive_ideal_add_isSumSq hℓ1 hL1 hPSD hε hLg (hs_deg.mono hds_le) hLf hcert
  exact ⟨hLf_eq, hrep, hLX, fun t ht ↦ ⟨hM t ht, hrank t ht⟩, hflat⟩

end MomentExtraction

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Active `Fin 2` witness: minimizing `X 0` on the unit circle `X 0 ^ 2 + X 1 ^ 2 - 1 = 0` at the
unique global minimizer `u = ![-1, 0]` (with Lagrange multiplier `lam 0 = -1 / 2`) satisfies all
hypotheses of `exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc` and therefore admits a coercive
exact ideal-plus-SOS certificate. -/
theorem exists_coercive_ideal_add_isSumSq_unitCircle_X_zero :
    let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 1
    let u : Fin 2 → ℝ := ![-1, 0]
    ∃ ε : ℝ, 0 < ε ∧ ∃ g ∈ Ideal.span (Set.range p), ∃ s : MvPolynomial (Fin 2) ℝ, IsSumSq s ∧
      (X 0 : MvPolynomial (Fin 2) ℝ) - C (eval u (X 0)) -
        C ε * ∑ i : Fin 2, (X i - C (u i)) ^ 2 = g + s := by
  intro p u
  have hV_mem : ∀ x : Fin 2 → ℝ,
      x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ↔ x 0 ^ 2 + x 1 ^ 2 = 1 :=
    fun x ↦ by
      rw [mem_zeroLocus_span_range_iff]
      simp only [Fin.forall_fin_one, p, map_sub, map_add, map_pow, eval_X, map_one, sub_eq_zero]
  have hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (by
        rw [show MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) =
            {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} by ext x; exact hV_mem x]
        exact isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const)
      fun x hx i _ ↦ ?_
    have hcirc : x 0 ^ 2 + x 1 ^ 2 = 1 := (hV_mem x).mp hx
    have hxi : x i ^ 2 ≤ 1 := by
      fin_cases i
      · change x 0 ^ 2 ≤ 1; linarith [sq_nonneg (x 1)]
      · change x 1 ^ 2 ≤ 1; linarith [sq_nonneg (x 0)]
    have habs : |x i| ≤ 1 := by
      rw [← Real.sqrt_sq (abs_nonneg (x i)), sq_abs, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hxi
    exact abs_le.mp habs
  have hu : u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) := by rw [hV_mem]; simp [u]
  have hstrict : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)), x ≠ u →
      eval u (X 0) < eval x (X 0) := fun x hx hxu ↦ by
    have hcirc : x 0 ^ 2 + x 1 ^ 2 = 1 := (hV_mem x).mp hx
    simp only [eval_X, u, Matrix.cons_val_zero]; by_contra hle; push Not at hle
    have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
    have hx0 : x 0 = -1 := le_antisymm hle hx0_ge
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    exact hxu (funext fun i ↦ by fin_cases i <;> simp [u, hx0, hx1])
  let lam : Fin 1 → ℝ := fun _ ↦ -1 / 2
  have hL_eq : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) - ∑ j : Fin 1, C (lam j) * p j =
      X 0 + C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2 - 1) := by
    simp only [Fin.sum_univ_one, lam, p]
    rw [sub_eq_add_neg, neg_mul_eq_neg_mul, ← map_neg]
    norm_num
  have hL_pderiv0 : pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) ℝ) -
      ∑ j : Fin 1, C (lam j) * p j) = 1 + X 0 := by
    rw [hL_eq, map_add, pderiv_X_self, pderiv_C_mul, map_sub, map_add, pderiv_pow, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_zero, add_zero, sub_zero]
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = C 2 from (map_ofNat C 2).symm,
      ← mul_assoc, ← map_mul]
    norm_num
  have hL_pderiv1 : pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) ℝ) -
      ∑ j : Fin 1, C (lam j) * p j) = X 1 := by
    rw [hL_eq, map_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, pderiv_C_mul,
      map_sub, map_add, pderiv_pow, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_add, mul_one, sub_zero]
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = C 2 from (map_ofNat C 2).symm,
      ← mul_assoc, ← map_mul]
    norm_num
  have hKKT : ∀ i : Fin 2,
      eval u (pderiv i ((X 0 : MvPolynomial (Fin 2) ℝ) - ∑ j : Fin 1, C (lam j) * p j)) = 0 := by
    intro i; fin_cases i
    · change eval u (pderiv (0 : Fin 2) _) = 0; rw [hL_pderiv0]; simp [u]
    · change eval u (pderiv (1 : Fin 2) _) = 0; rw [hL_pderiv1]; simp [u]
  have hSSOSC : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      (∀ j : Fin 1, ∑ i : Fin 2, eval u (pderiv i (p j)) * v i = 0) →
      0 < dotProduct v (((hessianMatrix ((X 0 : MvPolynomial (Fin 2) ℝ) -
        ∑ j : Fin 1, C (lam j) * p j)).map (eval u)) *ᵥ v) := by
    intro v hv _
    have hH : (hessianMatrix ((X 0 : MvPolynomial (Fin 2) ℝ) -
        ∑ j : Fin 1, C (lam j) * p j)).map (eval u) = 1 := by
      ext i j; simp only [Matrix.map_apply, hessianMatrix_apply]
      fin_cases i <;> fin_cases j
      · change eval u (pderiv 0 (pderiv 0 _)) = 1; rw [hL_pderiv0]; simp
      · change eval u (pderiv 0 (pderiv 1 _)) = 0
        rw [hL_pderiv1]; simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      · change eval u (pderiv 1 (pderiv 0 _)) = 0
        rw [hL_pderiv0]; simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · change eval u (pderiv 1 (pderiv 1 _)) = 1; rw [hL_pderiv1]; simp
    rw [hH, Matrix.one_mulVec]
    simpa only [dotProduct, sq] using sum_sq_pos_of_ne_zero hv
  exact exists_coercive_ideal_add_isSumSq_of_uniqueMin_ssosc p (X 0) hVc hu hstrict lam hKKT hSSOSC

/-- Non-tautology witness on `Fin 2`: the shifted objective `X 0 + 1` of the unit-circle example is
not globally a sum of squares, demonstrating that the ideal term `g ∈ Ideal.span (Set.range p)` in
`exists_coercive_ideal_add_isSumSq_unitCircle_X_zero` cannot be omitted. -/
theorem not_isSumSq_X_zero_add_one_fin2 :
    ¬ IsSumSq ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) + 1) := by
  intro hs
  have hev := MvPolynomial.isSumSq_eval_nonneg hs ![-2, 0]
  simp at hev

/-- Sharpness witness on `Fin 2`: there exists a truncated moment vector `y` of order `4`
(`ℓ = 2`) whose Riesz functional `L := truncatedRieszMap 2 y` satisfies `L 1 = 1`,
`(momentMatrix 2 L).PosSemidef`, and `L ((X i - C 0) ^ 2) = 0` for all `i : Fin 2` (so the order-`1`
truncation is rank-`1` flat with `(momentMatrix 1 L).rank = 1`), yet `(momentMatrix 2 L).rank = 2`,
showing that the ball-localizing constraint in `eq_evalMomentVec_of_coercive_ideal_add_isSumSq`
cannot be dropped for full-order rank-`1` collapse at `t = ℓ`. -/
theorem not_rank_momentMatrix_eq_one_without_ball_localizing_fin2 :
    ∃ y : BoundedDegreeIndex (Fin 2) 4 → ℝ,
      let L := truncatedRieszMap 2 y
      L 1 = 1 ∧ (momentMatrix 2 L).PosSemidef ∧
      (∀ i : Fin 2, L ((X i - C (0 : ℝ)) ^ 2) = 0) ∧
      (momentMatrix 1 L).rank = 1 ∧ (momentMatrix 2 L).rank = 2 := by
  classical
  let e04 : Fin 2 →₀ ℕ := Finsupp.single 0 4
  let y : BoundedDegreeIndex (Fin 2) 4 → ℝ := fun α ↦ if α.1 = 0 ∨ α.1 = e04 then 1 else 0
  let L := truncatedRieszMap 2 y
  have hsq0 : ∀ i : Fin 2, L ((X i - C (0 : ℝ)) ^ 2) = 0 := fun i ↦ by
    have hX2 : ((X i - C (0 : ℝ)) ^ 2 : MvPolynomial (Fin 2) ℝ) =
        monomial (Finsupp.single i 2) 1 := by
      simp only [map_zero, sub_zero, sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hX2, truncatedRieszMap_monomial 2 y ⟨Finsupp.single i 2, by simp⟩]
    have hne0 : Finsupp.single i 2 ≠ (0 : Fin 2 →₀ ℕ) := fun h ↦ by
      have := congrArg Finsupp.degree h; simp at this
    have hne4 : Finsupp.single i 2 ≠ e04 := fun h ↦ by
      have := congrArg Finsupp.degree h; simp [e04] at this
    simp [y, hne0, hne4]
  let α₀ : BoundedDegreeIndex (Fin 2) 2 := ⟨0, by simp⟩
  let α₂ : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single 0 2, by simp⟩
  have hne02 : α₀ ≠ α₂ := fun h ↦ by
    have := congrArg (fun γ : BoundedDegreeIndex (Fin 2) 2 ↦ γ.1 0) h; simp [α₀, α₂] at this
  have hadd0 : ∀ α β : BoundedDegreeIndex (Fin 2) 2, α.1 + β.1 = 0 ↔ α = α₀ ∧ β = α₀ := by
    intro α β; refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp [α₀]⟩
    have hd := congrArg Finsupp.degree h; rw [map_add, map_zero] at hd
    exact ⟨Subtype.ext (eq_zero_of_degree_eq_zero (by omega)),
      Subtype.ext (eq_zero_of_degree_eq_zero (by omega))⟩
  let A : Matrix (Fin 2) (BoundedDegreeIndex (Fin 2) 2) ℝ :=
    Matrix.of fun j α ↦ if j = 0 then (if α = α₀ then 1 else 0) else (if α = α₂ then 1 else 0)
  have hM2_eq : momentMatrix 2 L = Aᵀ * A := by
    ext α β; rw [momentMatrix_truncatedRieszMap_apply]
    have hdeg2 : ∀ γ : BoundedDegreeIndex (Fin 2) 2, γ.1 0 + γ.1 1 ≤ 2 := fun γ ↦ by
      have h : (γ.1.sum fun _ e ↦ e) ≤ 2 := γ.2
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    have hα := hdeg2 α; have hβ := hdeg2 β
    have h4_iff : α.1 + β.1 = e04 ↔ α = α₂ ∧ β = α₂ := by
      refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp [α₂, e04]⟩
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [e04, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
      exact ⟨Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i <;> simp [α₂] <;> omega),
        Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i <;> simp [α₂] <;> omega)⟩
    simp only [y, hadd0 α β, h4_iff, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    by_cases hα0 : α = α₀ <;> by_cases hβ0 : β = α₀ <;>
      by_cases hα2 : α = α₂ <;> by_cases hβ2 : β = α₂ <;> simp_all [α₀]
  have hPSD : (momentMatrix 2 L).PosSemidef := by
    rw [hM2_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hr2 : (momentMatrix 2 L).rank = 2 := by
    rw [hM2_eq, Matrix.rank_transpose_mul_self]
    have hle : A.rank ≤ 2 := A.rank_le_card_height.trans (by simp)
    have hsub : A.submatrix id ![α₀, α₂] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, hne02, hne02.symm]
    have hge : 2 ≤ A.rank := by
      have hr : (A.submatrix id ![α₀, α₂]).rank = 2 := by rw [hsub]; simp
      have hsub_le := Matrix.rank_submatrix_le A id ![α₀, α₂]
      omega
    omega
  have hr1 : (momentMatrix 1 L).rank = 1 := by
    have hM1 : momentMatrix 1 L = momentMatrix 1 (aeval (0 : Fin 2 → ℝ)).toLinearMap := by
      ext α β
      have hdeg_add : (α.1 + β.1).degree ≤ 2 := by rw [map_add]; exact Nat.add_le_add α.2 β.2
      have hne4 : α.1 + β.1 ≠ e04 := fun h ↦ by
        have hd := congrArg Finsupp.degree h; simp only [e04, Finsupp.degree_single] at hd; omega
      rw [momentMatrix_apply, truncatedRieszMap_monomial 2 y ⟨α.1 + β.1, by omega⟩,
        momentMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, eval_zero, constantCoeff_eq,
        coeff_monomial]
      simp only [y, hne4, or_false]
    rw [hM1]; exact rank_momentMatrix_eval_eq_one 1 0
  exact ⟨y, by simp [y], hPSD, hsq0, hr1, hr2⟩

end Witnesses

end Optimization.SumOfSquares
