module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation

/-!
# Regularized Uniform Polynomial Approximation

This module develops finite-dimensional coefficient-vector parameterizations of real polynomials
of degree at most `T - 1`, connects them to unregularized best uniform polynomial approximants on
compact real intervals `Set.Icc a b`, and analyzes the $\ell_1$-regularized uniform approximation
problem
$$\min_{\alpha \in \mathbb{R}^T}
  \left(\|f - p_\alpha\|_{C([a, b])}^2 + \gamma \|\alpha\|_1^2\right)$$
for $\gamma \ge 0$, using `Convex.l1Norm` and `Polynomial.bestUniformError`.

## Main declarations

* `Polynomial.coeffVecPoly`, `Polynomial.coeffVecPolyEquiv`: coefficient-vector polynomial map
  $\alpha \mapsto \sum_{t : \mathrm{Fin}\,T} \alpha_t X^t$ and its linear isomorphism onto
  `Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ)` for `1 ≤ T`.
* `Polynomial.optUnregUniformPoly`, `Polynomial.optUnregUniformCoeffs`: canonical unregularized
  best uniform polynomial approximant and its coefficient vector, together with global optimality
  and uniqueness (`Polynomial.existsUnique_optUnregUniformCoeffs`) for `a < b` and `1 ≤ T`.
* `Polynomial.regUniformObjective`, `Polynomial.optRegUniformCoeffs`: the $\ell_1$-regularized
  uniform approximation objective, continuity, existence of a global minimizer
  (`Polynomial.exists_min_regUniformObjective`), monotonicity of the $\ell_1$ penalty
  (`Polynomial.l1Norm_optRegUniformCoeffs_anti`, `Polynomial.l1Norm_optRegUniformCoeffs_le`),
  and convergence of optimal values and coefficient vectors as $\gamma \to 0^+$
  (`Polynomial.tendsto_regUniformObjective_optRegUniformCoeffs`,
  `Polynomial.tendsto_optRegUniformCoeffs`).
* `Polynomial.regUniformObjective_witness_fin_two` and
  `Polynomial.regUniformObjective_strict_shrinkage_fin_two`: concrete witnesses on
  `Set.Icc (-1 : ℝ) 1` for $f(x) = x^2$ and $T = 2$.

All results in this module rely only on standard Lean axioms.
-/

public section

open scoped Polynomial Topology

namespace Polynomial

/-! ### Coefficient-Vector Polynomial Representation -/

/-- The real polynomial $\sum_{t : \mathrm{Fin}\,T} \alpha_t X^t$ associated with a coefficient
vector $\alpha : \mathrm{Fin}\,T \to \mathbb{R}$. -/
@[expose] noncomputable def coeffVecPoly (T : ℕ) (α : Fin T → ℝ) : ℝ[X] :=
  ∑ t : Fin T, Polynomial.C (α t) * Polynomial.X ^ t.1

/-- Unfolding identity for `Polynomial.coeffVecPoly`. -/
theorem coeffVecPoly_def (T : ℕ) (α : Fin T → ℝ) :
    coeffVecPoly T α = ∑ t : Fin T, Polynomial.C (α t) * Polynomial.X ^ t.1 :=
  rfl

/-- The zero coefficient vector represents the zero polynomial. -/
@[simp, grind =] lemma coeffVecPoly_zero (T : ℕ) : coeffVecPoly T 0 = 0 := by
  simp [coeffVecPoly]

/-- Pointwise evaluation of `Polynomial.coeffVecPoly`. -/
@[simp, grind =] lemma eval_coeffVecPoly (T : ℕ) (α : Fin T → ℝ) (x : ℝ) :
    (coeffVecPoly T α).eval x = ∑ t : Fin T, α t * x ^ t.1 := by
  simp [coeffVecPoly, Polynomial.eval_finsetSum]

/-- Coefficients of `Polynomial.coeffVecPoly`. -/
@[simp, grind =] lemma coeff_coeffVecPoly (T : ℕ) (α : Fin T → ℝ) (k : ℕ) :
    (coeffVecPoly T α).coeff k = if hk : k < T then α ⟨k, hk⟩ else 0 := by
  classical
  rw [coeffVecPoly, Polynomial.finsetSum_coeff]
  have hterm : ∀ t : Fin T,
      (Polynomial.C (α t) * Polynomial.X ^ t.1).coeff k =
        if t.1 = k then α t else 0 := by
    intro t
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : t.1 = k
    · subst h
      simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro t _ ht
      have hne : t.1 ≠ k := fun h ↦ ht (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro t _
    have hne : t.1 ≠ k := fun h ↦ hk (h ▸ t.2)
    simp [hne]

/-- Every polynomial `coeffVecPoly T α` has degree at most `T - 1`. -/
lemma coeffVecPoly_mem_degreeLE (T : ℕ) (α : Fin T → ℝ) :
    coeffVecPoly T α ∈ Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE]
  refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun t _ ↦ ?_)
  refine le_trans (Polynomial.degree_mul_le _ _) ?_
  have hC : (Polynomial.C (α t)).degree ≤ 0 := Polynomial.degree_C_le
  have hX : (Polynomial.X ^ t.1 : ℝ[X]).degree ≤ ((T - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt t.2)
  simpa using add_le_add hC hX

/-- Recovering a polynomial of degree at most `T - 1` from its first `T` coefficients when
`1 ≤ T`. -/
lemma coeffVecPoly_coeff_of_mem_degreeLE {T : ℕ} (hT : 1 ≤ T) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ)) :
    coeffVecPoly T (fun t : Fin T ↦ p.coeff t.1) = p := by
  ext k
  rw [coeff_coeffVecPoly]
  split_ifs with hk
  · rfl
  · rw [Polynomial.mem_degreeLE] at hp
    have hlt_nat : T - 1 < k :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hT Nat.one_pos) (not_lt.mp hk)
    have hlt : ((T - 1 : ℕ) : WithBot ℕ) < (k : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr hlt_nat
    exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp hlt)).symm

/-- Linear equivalence between coefficient vectors `Fin T → ℝ` and polynomials of degree at most
`T - 1` when `1 ≤ T`. -/
@[expose] noncomputable def coeffVecPolyEquiv {T : ℕ} (hT : 1 ≤ T) :
    (Fin T → ℝ) ≃ₗ[ℝ] Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ) where
  toFun α := ⟨coeffVecPoly T α, coeffVecPoly_mem_degreeLE T α⟩
  map_add' α β := by
    ext k
    simp [coeff_coeffVecPoly]
    split_ifs <;> simp
  map_smul' c α := by
    ext k
    simp [coeff_coeffVecPoly]
  invFun p t := p.1.coeff t.1
  left_inv α := by
    funext t
    simp [coeff_coeffVecPoly, t.2]
  right_inv p := by
    ext1
    exact coeffVecPoly_coeff_of_mem_degreeLE hT p.2

/-- Forward action of `Polynomial.coeffVecPolyEquiv`. -/
@[simp, grind =] lemma coeffVecPolyEquiv_apply {T : ℕ} (hT : 1 ≤ T) (α : Fin T → ℝ) :
    ((coeffVecPolyEquiv hT α : Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ)) : ℝ[X]) =
      coeffVecPoly T α :=
  rfl

/-- Inverse action of `Polynomial.coeffVecPolyEquiv`. -/
@[simp, grind =] lemma coeffVecPolyEquiv_symm_apply {T : ℕ} (hT : 1 ≤ T)
    (p : Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ)) (t : Fin T) :
    (coeffVecPolyEquiv hT).symm p t = p.1.coeff t.1 :=
  rfl

/-! ### Unregularized Best Uniform Polynomial Approximant -/

/-- A canonical best uniform polynomial approximant of `f` on `Set.Icc a b` of degree at most
`T - 1`. -/
noncomputable def optUnregUniformPoly (a b : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  Classical.choose (Polynomial.exists_bestUniformApproximant a b (T - 1) f)

/-- `Polynomial.optUnregUniformPoly` lies in `Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ)`. -/
lemma optUnregUniformPoly_mem_degreeLE (a b : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    optUnregUniformPoly a b T f ∈ Polynomial.degreeLE ℝ ((T - 1 : ℕ) : WithBot ℕ) :=
  (Classical.choose_spec (Polynomial.exists_bestUniformApproximant a b (T - 1) f)).1

/-- `Polynomial.optUnregUniformPoly` attains `Polynomial.bestUniformError`. -/
lemma norm_sub_optUnregUniformPoly_eq_bestUniformError (a b : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    ‖f - (optUnregUniformPoly a b T f).toContinuousMapOn (Set.Icc a b)‖ =
      bestUniformError a b (T - 1) f :=
  (Classical.choose_spec (Polynomial.exists_bestUniformApproximant a b (T - 1) f)).2

/-- Coefficient vector of the canonical unregularized best uniform polynomial approximant. -/
@[expose] noncomputable def optUnregUniformCoeffs (a b : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) : Fin T → ℝ :=
  fun t ↦ (optUnregUniformPoly a b T f).coeff t.1

/-- Unfolding identity for `Polynomial.optUnregUniformCoeffs`. -/
theorem optUnregUniformCoeffs_def (a b : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    optUnregUniformCoeffs a b T f = fun t ↦ (optUnregUniformPoly a b T f).coeff t.1 :=
  rfl

/-- Coordinatewise evaluation of `Polynomial.optUnregUniformCoeffs`. -/
@[simp, grind =] lemma optUnregUniformCoeffs_apply (a b : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) (t : Fin T) :
    optUnregUniformCoeffs a b T f t = (optUnregUniformPoly a b T f).coeff t.1 :=
  rfl

/-- Applying `coeffVecPoly` to `optUnregUniformCoeffs` recovers `optUnregUniformPoly` when
`1 ≤ T`. -/
lemma coeffVecPoly_optUnregUniformCoeffs {a b : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (f : C(Set.Icc a b, ℝ)) :
    coeffVecPoly T (optUnregUniformCoeffs a b T f) = optUnregUniformPoly a b T f :=
  coeffVecPoly_coeff_of_mem_degreeLE hT (optUnregUniformPoly_mem_degreeLE a b T f)

/-- `Polynomial.optUnregUniformCoeffs` globally minimizes the uniform approximation error over
`Fin T → ℝ` when `1 ≤ T`. -/
lemma isMinOn_optUnregUniformCoeffs {a b : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (f : C(Set.Icc a b, ℝ)) :
    IsMinOn (fun α : Fin T → ℝ ↦ ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖)
      Set.univ (optUnregUniformCoeffs a b T f) := by
  intro α _
  dsimp only
  rw [coeffVecPoly_optUnregUniformCoeffs hT, norm_sub_optUnregUniformPoly_eq_bestUniformError]
  exact bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE T α)

/-- Uniqueness of the unregularized best uniform coefficient vector on a nondegenerate interval
`a < b` when `1 ≤ T`. -/
theorem eq_optUnregUniformCoeffs_of_forall_le {a b : ℝ} (hab : a < b) {T : ℕ} (hT : 1 ≤ T)
    {f : C(Set.Icc a b, ℝ)} {α : Fin T → ℝ}
    (hα : ∀ β : Fin T → ℝ,
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ≤
        ‖f - (coeffVecPoly T β).toContinuousMapOn (Set.Icc a b)‖) :
    α = optUnregUniformCoeffs a b T f := by
  have hle :
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ≤
        bestUniformError a b (T - 1) f := by
    calc
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖
          ≤ ‖f - (coeffVecPoly T (optUnregUniformCoeffs a b T f)).toContinuousMapOn
              (Set.Icc a b)‖ := hα _
      _ = bestUniformError a b (T - 1) f := by
            rw [coeffVecPoly_optUnregUniformCoeffs hT,
              norm_sub_optUnregUniformPoly_eq_bestUniformError]
  have heq_err :
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ =
        bestUniformError a b (T - 1) f :=
    le_antisymm hle (bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE T α))
  have hpoly : coeffVecPoly T α = optUnregUniformPoly a b T f :=
    eq_of_norm_sub_eq_bestUniformError hab
      (coeffVecPoly_mem_degreeLE T α)
      (optUnregUniformPoly_mem_degreeLE a b T f)
      heq_err
      (norm_sub_optUnregUniformPoly_eq_bestUniformError a b T f)
  funext t
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff t.1) hpoly
  simpa [coeff_coeffVecPoly, t.2] using hcoeff

/-- Existence and uniqueness of the unregularized best uniform coefficient vector on a
nondegenerate interval `a < b` when `1 ≤ T`. -/
theorem existsUnique_optUnregUniformCoeffs {a b : ℝ} (hab : a < b) {T : ℕ} (hT : 1 ≤ T)
    (f : C(Set.Icc a b, ℝ)) :
    ∃! α : Fin T → ℝ,
      IsMinOn (fun β : Fin T → ℝ ↦ ‖f - (coeffVecPoly T β).toContinuousMapOn (Set.Icc a b)‖)
        Set.univ α :=
  ⟨optUnregUniformCoeffs a b T f, isMinOn_optUnregUniformCoeffs hT f, fun _ hα ↦
    eq_optUnregUniformCoeffs_of_forall_le hab hT fun β ↦ hα (Set.mem_univ β)⟩

/-! ### $\ell_1$-Regularized Uniform Approximation -/

/-- The $\ell_1$-regularized uniform approximation objective
$\|f - p_\alpha\|_{C([a, b])}^2 + \gamma \|\alpha\|_1^2$. -/
@[expose] noncomputable def regUniformObjective (a b γ : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) (α : Fin T → ℝ) : ℝ :=
  ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ^ 2 + γ * Convex.l1Norm α ^ 2

/-- Unfolding identity for `Polynomial.regUniformObjective`. -/
theorem regUniformObjective_def (a b γ : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ))
    (α : Fin T → ℝ) :
    regUniformObjective a b γ T f α =
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ^ 2 +
        γ * Convex.l1Norm α ^ 2 :=
  rfl

/-- The regularized objective is nonnegative whenever `0 ≤ γ`. -/
lemma regUniformObjective_nonneg {a b γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) (α : Fin T → ℝ) :
    0 ≤ regUniformObjective a b γ T f α := by
  rw [regUniformObjective_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hγ (sq_nonneg _))

/-- At `γ = 0`, the regularized objective reduces to the squared uniform approximation error. -/
@[simp, grind =] lemma regUniformObjective_zero_gamma (a b : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) (α : Fin T → ℝ) :
    regUniformObjective a b 0 T f α =
      ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ^ 2 := by
  simp [regUniformObjective_def]

private lemma toContinuousMapOn_coeffVecPoly (a b : ℝ) (T : ℕ) (α : Fin T → ℝ) :
    (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b) =
      ∑ t : Fin T, α t • (Polynomial.X ^ t.1 : ℝ[X]).toContinuousMapOn (Set.Icc a b) := by
  ext x
  simp [Polynomial.toContinuousMapOn, ContinuousMap.coe_sum, Finset.sum_apply,
    eval_coeffVecPoly]

private lemma continuous_toContinuousMapOn_coeffVecPoly (a b : ℝ) (T : ℕ) :
    Continuous (fun α : Fin T → ℝ ↦ (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)) := by
  simp_rw [toContinuousMapOn_coeffVecPoly]
  exact continuous_finsetSum Finset.univ fun t _ ↦ (continuous_apply t).smul continuous_const

private lemma continuous_l1Norm (T : ℕ) : Continuous (Convex.l1Norm : (Fin T → ℝ) → ℝ) := by
  have h : (Convex.l1Norm : (Fin T → ℝ) → ℝ) = fun α ↦ ∑ t : Fin T, |α t| := by
    funext α
    exact Convex.l1Norm_def α
  rw [h]
  exact continuous_finsetSum Finset.univ fun t _ ↦ (continuous_apply t).abs

private lemma norm_le_l1Norm {T : ℕ} (α : Fin T → ℝ) : ‖α‖ ≤ Convex.l1Norm α := by
  rw [Convex.l1Norm_def]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun t ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (α i)) (Finset.mem_univ t)

/-- The regularized uniform approximation objective is continuous in the coefficient vector. -/
lemma continuous_regUniformObjective (a b γ : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    Continuous (regUniformObjective a b γ T f) := by
  unfold regUniformObjective
  have h1 :
      Continuous (fun α : Fin T → ℝ ↦
        ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ^ 2) :=
    ((continuous_const.sub (continuous_toContinuousMapOn_coeffVecPoly a b T)).norm).pow 2
  have h2 : Continuous (fun α : Fin T → ℝ ↦ γ * Convex.l1Norm α ^ 2) :=
    continuous_const.mul ((continuous_l1Norm T).pow 2)
  exact h1.add h2

/-- Existence of a global minimizer of `Polynomial.regUniformObjective` for every `0 ≤ γ`. -/
theorem exists_min_regUniformObjective {a b γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    ∃ α : Fin T → ℝ, IsMinOn (regUniformObjective a b γ T f) Set.univ α := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · by_cases hT : 1 ≤ T
    · refine ⟨optUnregUniformCoeffs a b T f, fun α _ ↦ ?_⟩
      dsimp only
      simp only [regUniformObjective_zero_gamma]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (isMinOn_optUnregUniformCoeffs hT f (Set.mem_univ α)) 2
    · have hT0 : T = 0 := by omega
      subst hT0
      refine ⟨0, fun α _ ↦ ?_⟩
      change regUniformObjective a b 0 0 f 0 ≤ regUniformObjective a b 0 0 f α
      rw [Subsingleton.elim α 0]
  · set R : ℝ := Real.sqrt (regUniformObjective a b γ T f 0 / γ) + 1
    have hR0 : 0 ≤ R := by positivity
    have hcomp : IsCompact (Metric.closedBall (0 : Fin T → ℝ) R) := isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : Fin T → ℝ) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR0⟩
    obtain ⟨α₀, _, hα₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_regUniformObjective a b γ T f).continuousOn
    refine ⟨α₀, fun α _ ↦ ?_⟩
    by_cases hα_mem : α ∈ Metric.closedBall (0 : Fin T → ℝ) R
    · exact hα₀_min hα_mem
    · have hnorm_gt : R < ‖α‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hα_mem
      have h0_le : regUniformObjective a b γ T f α₀ ≤ regUniformObjective a b γ T f 0 :=
        hα₀_min (Metric.mem_closedBall_self hR0)
      have hsq_le :
          regUniformObjective a b γ T f 0 / γ ≤ R ^ 2 := by
        have hnn : 0 ≤ regUniformObjective a b γ T f 0 / γ :=
          div_nonneg (regUniformObjective_nonneg hγpos.le T f 0) hγpos.le
        calc
          regUniformObjective a b γ T f 0 / γ
              = (Real.sqrt (regUniformObjective a b γ T f 0 / γ)) ^ 2 :=
                (Real.sq_sqrt hnn).symm
          _ ≤ R ^ 2 := by
                have hle : Real.sqrt (regUniformObjective a b γ T f 0 / γ) ≤ R := by
                  simp [R]
                exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      have hval_le : regUniformObjective a b γ T f 0 ≤ γ * R ^ 2 := by
        rw [mul_comm]
        exact (div_le_iff₀ hγpos).1 hsq_le
      have hR_le_l1 : R ≤ Convex.l1Norm α := le_trans hnorm_gt.le (norm_le_l1Norm α)
      calc
        regUniformObjective a b γ T f α₀
            ≤ regUniformObjective a b γ T f 0 := h0_le
        _ ≤ γ * R ^ 2 := hval_le
        _ ≤ γ * Convex.l1Norm α ^ 2 := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR_le_l1 2) hγpos.le
        _ ≤ regUniformObjective a b γ T f α := by
              rw [regUniformObjective_def]
              linarith [sq_nonneg ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖]

/-- A canonical global minimizer of `Polynomial.regUniformObjective` for `γ > 0`, agreeing with
`Polynomial.optUnregUniformCoeffs` at `γ = 0`. -/
noncomputable def optRegUniformCoeffs (a b γ : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    Fin T → ℝ :=
  if hγ : 0 < γ then
    Classical.choose (exists_min_regUniformObjective hγ.le T f)
  else
    optUnregUniformCoeffs a b T f

/-- Unfolding identity for `Polynomial.optRegUniformCoeffs`. -/
theorem optRegUniformCoeffs_def (a b γ : ℝ) (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    optRegUniformCoeffs a b γ T f =
      if hγ : 0 < γ then
        Classical.choose (exists_min_regUniformObjective hγ.le T f)
      else
        optUnregUniformCoeffs a b T f := by
  unfold optRegUniformCoeffs
  rfl

/-- At `γ = 0`, `optRegUniformCoeffs` equals `optUnregUniformCoeffs`. -/
@[simp, grind =] lemma optRegUniformCoeffs_zero_gamma (a b : ℝ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    optRegUniformCoeffs a b 0 T f = optUnregUniformCoeffs a b T f := by
  simp [optRegUniformCoeffs_def]

/-- `Polynomial.optRegUniformCoeffs` is a global minimizer of `Polynomial.regUniformObjective`
for every `0 ≤ γ`. -/
theorem isMinOn_optRegUniformCoeffs {a b γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    IsMinOn (regUniformObjective a b γ T f) Set.univ (optRegUniformCoeffs a b γ T f) := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · rw [optRegUniformCoeffs_zero_gamma]
    by_cases hT : 1 ≤ T
    · intro α _
      dsimp only
      simp only [regUniformObjective_zero_gamma]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (isMinOn_optUnregUniformCoeffs hT f (Set.mem_univ α)) 2
    · have hT0 : T = 0 := by omega
      subst hT0
      intro α _
      change regUniformObjective a b 0 0 f (optUnregUniformCoeffs a b 0 f) ≤
        regUniformObjective a b 0 0 f α
      rw [Subsingleton.elim α (optUnregUniformCoeffs a b 0 f)]
  · rw [optRegUniformCoeffs_def]
    split_ifs with hnot
    · exact Classical.choose_spec (exists_min_regUniformObjective hγpos.le T f)
    · exact absurd hγpos hnot

/-- Monotonicity (shrinkage) of the $\ell_1$ norm of optimal regularized coefficient vectors
with respect to the regularization parameter `0 ≤ γ₁ ≤ γ₂`. -/
theorem l1Norm_optRegUniformCoeffs_anti {a b γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (T : ℕ) (f : C(Set.Icc a b, ℝ)) :
    Convex.l1Norm (optRegUniformCoeffs a b γ₂ T f) ≤
      Convex.l1Norm (optRegUniformCoeffs a b γ₁ T f) := by
  rcases hγ.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hγ₂ : 0 ≤ γ₂ := le_trans hγ₁ hlt.le
    set α₁ := optRegUniformCoeffs a b γ₁ T f
    set α₂ := optRegUniformCoeffs a b γ₂ T f
    have h1 : regUniformObjective a b γ₁ T f α₁ ≤ regUniformObjective a b γ₁ T f α₂ :=
      isMinOn_optRegUniformCoeffs hγ₁ T f (Set.mem_univ α₂)
    have h2 : regUniformObjective a b γ₂ T f α₂ ≤ regUniformObjective a b γ₂ T f α₁ :=
      isMinOn_optRegUniformCoeffs hγ₂ T f (Set.mem_univ α₁)
    rw [regUniformObjective_def, regUniformObjective_def] at h1 h2
    have hprod : (γ₂ - γ₁) * (Convex.l1Norm α₂ ^ 2 - Convex.l1Norm α₁ ^ 2) ≤ 0 := by
      nlinarith
    have hsub : Convex.l1Norm α₂ ^ 2 - Convex.l1Norm α₁ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hlt)
    have hsq : Convex.l1Norm α₂ ^ 2 ≤ Convex.l1Norm α₁ ^ 2 := sub_nonpos.mp hsub
    nlinarith [Convex.l1Norm_nonneg α₁, Convex.l1Norm_nonneg α₂]

/-- $\ell_1$ shrinkage of the regularized minimizer relative to the unregularized minimizer. -/
theorem l1Norm_optRegUniformCoeffs_le {a b γ : ℝ} (hγ : 0 ≤ γ) (T : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    Convex.l1Norm (optRegUniformCoeffs a b γ T f) ≤
      Convex.l1Norm (optUnregUniformCoeffs a b T f) := by
  simpa using l1Norm_optRegUniformCoeffs_anti (le_refl (0 : ℝ)) hγ T f

/-- Convergence of the optimal regularized objective value to the squared unregularized best
uniform error as `γ → 0⁺` when `1 ≤ T`. -/
theorem tendsto_regUniformObjective_optRegUniformCoeffs {a b : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (f : C(Set.Icc a b, ℝ)) :
    Filter.Tendsto
      (fun γ ↦ regUniformObjective a b γ T f (optRegUniformCoeffs a b γ T f))
      (𝓝[Set.Ici 0] 0) (𝓝 (bestUniformError a b (T - 1) f ^ 2)) := by
  set α₀ := optUnregUniformCoeffs a b T f
  have hlow :
      ∀ᶠ γ : ℝ in 𝓝[Set.Ici 0] 0,
        bestUniformError a b (T - 1) f ^ 2 ≤
          regUniformObjective a b γ T f (optRegUniformCoeffs a b γ T f) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ' : 0 ≤ γ := hγ
    rw [regUniformObjective_def]
    have herr :
        bestUniformError a b (T - 1) f ^ 2 ≤
          ‖f - (coeffVecPoly T (optRegUniformCoeffs a b γ T f)).toContinuousMapOn
            (Set.Icc a b)‖ ^ 2 :=
      pow_le_pow_left₀ (bestUniformError_nonneg a b (T - 1) f)
        (bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE T _)) 2
    linarith [mul_nonneg hγ' (sq_nonneg (Convex.l1Norm (optRegUniformCoeffs a b γ T f)))]
  have hhigh :
      ∀ᶠ γ : ℝ in 𝓝[Set.Ici 0] 0,
        regUniformObjective a b γ T f (optRegUniformCoeffs a b γ T f) ≤
          bestUniformError a b (T - 1) f ^ 2 + γ * Convex.l1Norm α₀ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ' : 0 ≤ γ := hγ
    have hmin := isMinOn_optRegUniformCoeffs hγ' T f (Set.mem_univ α₀)
    have hα₀ :
        regUniformObjective a b γ T f α₀ =
          bestUniformError a b (T - 1) f ^ 2 + γ * Convex.l1Norm α₀ ^ 2 := by
      rw [regUniformObjective_def, coeffVecPoly_optUnregUniformCoeffs hT,
        norm_sub_optUnregUniformPoly_eq_bestUniformError]
    exact hα₀ ▸ hmin
  have hlim_hi :
      Filter.Tendsto (fun γ : ℝ ↦ bestUniformError a b (T - 1) f ^ 2 + γ * Convex.l1Norm α₀ ^ 2)
        (𝓝[Set.Ici 0] 0) (𝓝 (bestUniformError a b (T - 1) f ^ 2)) := by
    have h0 :
        Filter.Tendsto (fun γ : ℝ ↦ bestUniformError a b (T - 1) f ^ 2 + γ * Convex.l1Norm α₀ ^ 2)
          (𝓝[Set.Ici 0] 0)
          (𝓝 (bestUniformError a b (T - 1) f ^ 2 + 0 * Convex.l1Norm α₀ ^ 2)) :=
      tendsto_const_nhds.add
        ((tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mul tendsto_const_nhds)
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlow hhigh

/-- Convergence of the optimal regularized coefficient vector to the unique unregularized best
uniform coefficient vector as `γ → 0⁺` on a nondegenerate interval `a < b` when `1 ≤ T`. -/
theorem tendsto_optRegUniformCoeffs {a b : ℝ} (hab : a < b) {T : ℕ} (hT : 1 ≤ T)
    (f : C(Set.Icc a b, ℝ)) :
    Filter.Tendsto (fun γ ↦ optRegUniformCoeffs a b γ T f)
      (𝓝[Set.Ici 0] 0) (𝓝 (optUnregUniformCoeffs a b T f)) := by
  set α₀ := optUnregUniformCoeffs a b T f
  set R := Convex.l1Norm α₀
  have hK : IsCompact (Metric.closedBall (0 : Fin T → ℝ) R) := isCompact_closedBall 0 R
  have hmem : ∀ᶠ γ : ℝ in 𝓝[Set.Ici 0] 0,
      optRegUniformCoeffs a b γ T f ∈ Metric.closedBall (0 : Fin T → ℝ) R := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (norm_le_l1Norm _) (l1Norm_optRegUniformCoeffs_le hγ T f)
  have herr_tendsto :
      Filter.Tendsto
        (fun γ ↦
          ‖f - (coeffVecPoly T (optRegUniformCoeffs a b γ T f)).toContinuousMapOn
            (Set.Icc a b)‖ ^ 2)
        (𝓝[Set.Ici 0] 0) (𝓝 (bestUniformError a b (T - 1) f ^ 2)) := by
    have hlow :
        ∀ᶠ γ : ℝ in 𝓝[Set.Ici 0] 0,
          bestUniformError a b (T - 1) f ^ 2 ≤
            ‖f - (coeffVecPoly T (optRegUniformCoeffs a b γ T f)).toContinuousMapOn
              (Set.Icc a b)‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with γ _
      exact pow_le_pow_left₀ (bestUniformError_nonneg a b (T - 1) f)
        (bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE T _)) 2
    have hhigh :
        ∀ᶠ γ : ℝ in 𝓝[Set.Ici 0] 0,
          ‖f - (coeffVecPoly T (optRegUniformCoeffs a b γ T f)).toContinuousMapOn
            (Set.Icc a b)‖ ^ 2 ≤
            regUniformObjective a b γ T f (optRegUniformCoeffs a b γ T f) := by
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hγ' : 0 ≤ γ := hγ
      rw [regUniformObjective_def]
      linarith [mul_nonneg hγ' (sq_nonneg (Convex.l1Norm (optRegUniformCoeffs a b γ T f)))]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_regUniformObjective_optRegUniformCoeffs hT f) hlow hhigh
  refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun β _ hβ ↦ ?_
  let E : (Fin T → ℝ) → ℝ := fun α ↦
    ‖f - (coeffVecPoly T α).toContinuousMapOn (Set.Icc a b)‖ ^ 2
  have hEcont : Continuous E :=
    ((continuous_const.sub (continuous_toContinuousMapOn_coeffVecPoly a b T)).norm).pow 2
  have hcl : MapClusterPt (E β) (𝓝[Set.Ici 0] 0) (fun γ ↦ E (optRegUniformCoeffs a b γ T f)) := by
    have hcl0 := hEcont.continuousAt.mapClusterPt hβ
    rw [MapClusterPt, Filter.map_map] at hcl0
    exact hcl0
  have heq_sq : E β = bestUniformError a b (T - 1) f ^ 2 := by
    have hne : (𝓝 (E β) ⊓ 𝓝 (bestUniformError a b (T - 1) f ^ 2)).NeBot :=
      hcl.neBot.mono (inf_le_inf_left _ herr_tendsto)
    exact eq_of_nhds_neBot hne
  have heq_norm :
      ‖f - (coeffVecPoly T β).toContinuousMapOn (Set.Icc a b)‖ =
        bestUniformError a b (T - 1) f :=
    (sq_eq_sq₀ (norm_nonneg _) (bestUniformError_nonneg a b (T - 1) f)).1 heq_sq
  refine eq_optUnregUniformCoeffs_of_forall_le hab hT fun δ ↦ ?_
  rw [heq_norm]
  exact bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE T δ)

/-! ### Concrete Witnesses on `[-1, 1]` for $f(x) = x^2$ and $T = 2$ -/

private lemma witness_f_norm_sub_half :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    ‖f - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 1 / 2 := by
  intro f
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
    have ht : -1 ≤ t.1 ∧ t.1 ≤ 1 := t.2
    have hsq : 0 ≤ t.1 ^ 2 ∧ t.1 ^ 2 ≤ 1 := by
      refine ⟨sq_nonneg t.1, ?_⟩
      nlinarith
    have hval : (f - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
        t.1 ^ 2 - 1 / 2 := by
      simp [f]
    rw [hval, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hle := ContinuousMap.norm_coe_le_norm
      (f - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨0, h0⟩
    have hval : ‖(f - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
        ⟨0, h0⟩‖ = 1 / 2 := by
      simp [f]
    linarith

private lemma witness_f_bestUniformError :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    bestUniformError (-1) 1 1 f = 1 / 2 := by
  intro f
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hp_mem : Polynomial.C (1 / 2 : ℝ) ∈ Polynomial.degreeLE ℝ (1 : ℕ) :=
    Polynomial.mem_degreeLE.mpr (le_trans Polynomial.degree_C_le (by norm_num))
  have heq : IsEquioscillatingOn (-1) 1 1 f (Polynomial.C (1 / 2 : ℝ)) := by
    refine isEquioscillatingOn_iff.mpr ⟨hp_mem, ![(-1 : ℝ), 0, 1], fun k ↦ ?_, 1, ?_, Or.inl rfl,
      fun k ↦ ?_⟩
    · fin_cases k <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [witness_f_norm_sub_half]
      fin_cases k
      · simp [f]
        norm_num
      · simp [f]
      · simp [f]
        norm_num
  have hopt := (bestUniformError_eq_norm_iff_isEquioscillatingOn hab 1 f hp_mem).mpr heq
  rw [← hopt, witness_f_norm_sub_half]

private lemma witness_f_norm_sub_quarter :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    ‖f - (Polynomial.C (1 / 4 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 3 / 4 := by
  intro f
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (by norm_num)).2 fun t ↦ ?_
    have ht : -1 ≤ t.1 ∧ t.1 ≤ 1 := t.2
    have hsq : 0 ≤ t.1 ^ 2 ∧ t.1 ^ 2 ≤ 1 := by
      refine ⟨sq_nonneg t.1, ?_⟩
      nlinarith
    have hval : (f - (Polynomial.C (1 / 4 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
        t.1 ^ 2 - 1 / 4 := by
      simp [f]
    rw [hval, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hle := ContinuousMap.norm_coe_le_norm
      (f - (Polynomial.C (1 / 4 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, h1⟩
    have hval : ‖(f - (Polynomial.C (1 / 4 : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
        ⟨1, h1⟩‖ = 3 / 4 := by
      simp [f, Real.norm_eq_abs]
      norm_num
    linarith

/-- Concrete finite-dimensional witness on `Set.Icc (-1 : ℝ) 1` for $f(x) = x^2$ and $T = 2$:
the unique unregularized best linear approximant is the constant $1/2$ with error $1/2$ and
$\ell_1$ norm $1/2$, while at $\gamma = 3$ the candidate vector `(1/4, 0)` strictly improves the
regularized objective (`3/4 < 1`). -/
theorem regUniformObjective_witness_fin_two :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    let α₀ : Fin 2 → ℝ := ![1 / 2, 0]
    let α₁ : Fin 2 → ℝ := ![1 / 4, 0]
    bestUniformError (-1) 1 1 f = 1 / 2 ∧
      optUnregUniformCoeffs (-1) 1 2 f = α₀ ∧
      Convex.l1Norm (optUnregUniformCoeffs (-1) 1 2 f) = 1 / 2 ∧
      regUniformObjective (-1) 1 3 2 f α₁ = 3 / 4 ∧
      regUniformObjective (-1) 1 3 2 f α₀ = 1 ∧
      regUniformObjective (-1) 1 3 2 f α₁ < regUniformObjective (-1) 1 3 2 f α₀ := by
  intro f α₀ α₁
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hT : 1 ≤ 2 := by norm_num
  have hbest : bestUniformError (-1) 1 1 f = 1 / 2 := witness_f_bestUniformError
  have hp0 : coeffVecPoly 2 α₀ = Polynomial.C (1 / 2 : ℝ) := by
    ext k
    rw [coeff_coeffVecPoly]
    rcases k with _ | _ | k <;> simp [α₀]
  have hp1 : coeffVecPoly 2 α₁ = Polynomial.C (1 / 4 : ℝ) := by
    ext k
    rw [coeff_coeffVecPoly]
    rcases k with _ | _ | k <;> simp [α₁]
  have hopt_unreg : optUnregUniformCoeffs (-1) 1 2 f = α₀ := by
    refine (eq_optUnregUniformCoeffs_of_forall_le hab hT fun β ↦ ?_).symm
    rw [hp0, witness_f_norm_sub_half, ← hbest]
    exact bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE 2 β)
  have hl1_0 : Convex.l1Norm α₀ = 1 / 2 := by
    rw [Convex.l1Norm_def, Fin.sum_univ_two]
    simp [α₀]
  have hl1_1 : Convex.l1Norm α₁ = 1 / 4 := by
    rw [Convex.l1Norm_def, Fin.sum_univ_two]
    simp [α₁]
  have hobj1 : regUniformObjective (-1) 1 3 2 f α₁ = 3 / 4 := by
    rw [regUniformObjective_def, hp1, witness_f_norm_sub_quarter, hl1_1]
    norm_num
  have hobj0 : regUniformObjective (-1) 1 3 2 f α₀ = 1 := by
    rw [regUniformObjective_def, hp0, witness_f_norm_sub_half, hl1_0]
    norm_num
  refine ⟨hbest, hopt_unreg, ?_, hobj1, hobj0, ?_⟩
  · rw [hopt_unreg, hl1_0]
  · linarith

/-- Concrete strict $\ell_1$-shrinkage witness on `Set.Icc (-1 : ℝ) 1` for $f(x) = x^2$,
$T = 2$, and $\gamma = 3$: the optimal regularized coefficient vector has strictly smaller
$\ell_1$ norm than the unregularized best uniform coefficient vector. -/
theorem regUniformObjective_strict_shrinkage_fin_two :
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      (Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    Convex.l1Norm (optRegUniformCoeffs (-1) 1 3 2 f) <
      Convex.l1Norm (optUnregUniformCoeffs (-1) 1 2 f) := by
  intro f
  obtain ⟨hbest, _, hl1_unreg, hobj1, _, _⟩ := regUniformObjective_witness_fin_two
  set α₁ : Fin 2 → ℝ := ![1 / 4, 0]
  set α_opt := optRegUniformCoeffs (-1) 1 3 2 f
  have hmin : regUniformObjective (-1) 1 3 2 f α_opt ≤ regUniformObjective (-1) 1 3 2 f α₁ :=
    isMinOn_optRegUniformCoeffs (by norm_num : (0 : ℝ) ≤ 3) 2 f (Set.mem_univ α₁)
  have hopt_le : regUniformObjective (-1) 1 3 2 f α_opt ≤ 3 / 4 := hobj1 ▸ hmin
  have herr_ge : (1 / 2 : ℝ) ≤
      ‖f - (coeffVecPoly 2 α_opt).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
    rw [← hbest]
    exact bestUniformError_le_of_mem_degreeLE f (coeffVecPoly_mem_degreeLE 2 α_opt)
  have herr_sq : (1 / 4 : ℝ) ≤
      ‖f - (coeffVecPoly 2 α_opt).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) herr_ge 2
    linarith
  rw [hl1_unreg]
  by_contra! hge
  have hl1_sq : (1 / 4 : ℝ) ≤ Convex.l1Norm α_opt ^ 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hge 2
    linarith
  have hobj_ge : 1 ≤ regUniformObjective (-1) 1 3 2 f α_opt := by
    rw [regUniformObjective_def]
    linarith
  linarith

end Polynomial
