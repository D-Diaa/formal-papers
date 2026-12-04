/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.StochasticH2HInfty.CoupledGARE

import Mathlib.Tactic.NormNum

/-!
# Non-Existence, Closed-Form Solution, and Sharpness for Coupled Stochastic GAREs

Counterexamples, closed-form multiplicative-noise solution, and hypothesis-sharpness certificates
for infinite-horizon discrete-time stochastic $H_2/H_\infty$ coupled generalized algebraic Riccati
equations (GAREs):

1. **Nonzero-sum non-existence under single-player $H_\infty$ feasibility**:
   `PaperLib.Matrix.not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible` constructs a
   $1 \times 1$ exactly observable SDLTI system with an admissible $H_\infty$-feasible single-player
   gain that admits no stabilizing coupled GARE solution.
2. **Closed-form multiplicative-noise GARE solution**:
   `PaperLib.Matrix.exists_stabilizingCoupledGARE_multiplicative`.
3. **Sharpness of standing assumptions**:
   `PaperLib.Matrix.sharpness_gamma_pos_coupled_gare` ($\gamma > 0$),
   `PaperLib.Matrix.sharpness_exactObservable_coupled_gare` (exact observability), and
   `PaperLib.Matrix.sharpness_feasible_coupled_gare` (strict $H_\infty$ feasibility).
4. **Non-monotonicity of coupled GARE iterates**:
   `PaperLib.Matrix.not_monotone_snd_coupled_gare_iter` in dimension $2$.

## Main results

- `PaperLib.Matrix.perturbationNormLt_of_brl`: Bounded Real Lemma sufficiency criterion for
  `PerturbationNormLt`.
- `PaperLib.Matrix.not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible`: $1 \times 1$
  non-existence counterexample under single-player $H_\infty$ feasibility and exact observability.
- `PaperLib.Matrix.exists_stabilizingCoupledGARE_multiplicative`: exact rational $1 \times 1$
  stabilizing coupled GARE solution with $A_2 \neq 0$ and $C_2 \neq 0$.
- `PaperLib.Matrix.sharpness_gamma_pos_coupled_gare`,
  `PaperLib.Matrix.sharpness_exactObservable_coupled_gare`,
  `PaperLib.Matrix.sharpness_feasible_coupled_gare`: hypothesis-sharpness certificates for
  $\gamma > 0$, exact observability, and $\|\mathcal{L}_{K_2}\| < \gamma$.
- `PaperLib.Matrix.not_monotone_snd_coupled_gare_iter`: non-monotonicity of $P_2^{(i)}$ in
  dimension $2$ ($P_2^{(4)} - P_2^{(3)} \not\ge 0$).

## References

- Weihai Zhang, Limin Ma, and Tianliang Zhang, *Discrete-time mean-field stochastic $H_2/H_\infty$
  control*, Journal of Systems Science and Complexity **30** (2017), 322–342,
  doi:10.1007/s11424-017-5010-6.
-/

public section

open Filter _root_.Matrix
open scoped Topology Matrix

namespace PaperLib.Matrix

section PrivateHelpers

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Fin.cases (Or.inr rfl) (fun k ↦ Fin.elim0 k) j) x

private lemma fin1_eq (x : Fin 1) : x = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) x

private lemma fin1_eq_of_eval {A B : Matrix (Fin 1) (Fin 1) ℝ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; rcases fin1_eq i with rfl; rcases fin1_eq j with rfl; exact h

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma posSemidef_of_isSymm_of_forall_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsSymm := fin1_eq_of_eval rfl

private lemma posDef_fin1_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : M.PosDef ↔ 0 < M 0 0 := by
  refine ⟨fun hM ↦ ?_, fun h0 ↦ ?_⟩
  · simpa [dotProduct, Matrix.mulVec] using
      hM.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ)) (fun h ↦ one_ne_zero (congrFun h 0))
  · refine posDef_of_isSymm_of_forall_pos (isSymm_fin1 M) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rcases fin1_eq i with rfl; exact h)
    rw [show x ⬝ᵥ (M *ᵥ x) = M 0 0 * (x 0 * x 0) by simp [dotProduct, Matrix.mulVec]; ring]
    exact mul_pos h0 (mul_self_pos.mpr hx0)

private lemma memLp_finset_sum_const_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) (c : ι → ℝ) {f : ι → Ω → ℝ}
    (hf : ∀ j ∈ s, MeasureTheory.MemLp (f j) 2 μ) :
    MeasureTheory.MemLp (fun a ↦ ∑ j ∈ s, c j * f j a) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j s)).const_mul (c j)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integrable_mulVec_dotProduct {Ω r s : Type*} [MeasurableSpace Ω]
    [Fintype r] [Fintype s] {μ : MeasureTheory.Measure Ω}
    (M : Matrix r s ℝ) (X : Ω → s → ℝ) (hX : ∀ i, MeasureTheory.MemLp (fun a ↦ X a i) 2 μ) :
    MeasureTheory.Integrable (fun a ↦ (M *ᵥ X a) ⬝ᵥ (M *ᵥ X a)) μ := by
  have hcoord : ∀ j : r, MeasureTheory.MemLp (fun a ↦ (M *ᵥ X a) j) 2 μ := fun j ↦ by
    simp_rw [Matrix.mulVec, dotProduct]
    exact memLp_finset_sum_const_mul Finset.univ (fun l ↦ M j l) fun l _ ↦ hX l
  simp_rw [dotProduct]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    (hcoord j).integrable_mul (hcoord j)

private lemma integrable_quad_form {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {μ : MeasureTheory.Measure Ω} (M : Matrix n n ℝ) (X : Ω → n → ℝ)
    (hX : ∀ i, MeasureTheory.MemLp (fun a ↦ X a i) 2 μ) :
    MeasureTheory.Integrable (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) μ := by
  have hpt : (fun a ↦ X a ⬝ᵥ (M *ᵥ X a)) =
      fun a ↦ ∑ r : n, ∑ s : n, M r s * (X a r * X a s) := by
    ext a; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hpt]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun r _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦
      ((hX r).integrable_mul (hX s)).const_mul (M r s)

private lemma memLp_mulVec_add_mulVec {Ω n m₂ : Type*} [MeasurableSpace Ω] [Fintype n]
    [Fintype m₂] {μ : MeasureTheory.Measure Ω} (M : Matrix n n ℝ) (N : Matrix n m₂ ℝ)
    (x : Ω → n → ℝ) (v : Ω → m₂ → ℝ) (hx : ∀ i, MeasureTheory.MemLp (fun a ↦ x a i) 2 μ)
    (hv : ∀ j, MeasureTheory.MemLp (fun a ↦ v a j) 2 μ) (i : n) :
    MeasureTheory.MemLp (fun a ↦ (M *ᵥ x a + N *ᵥ v a) i) 2 μ := by
  simp_rw [Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (memLp_finset_sum_const_mul Finset.univ (fun j ↦ M i j) fun j _ ↦ hx j).add
    (memLp_finset_sum_const_mul Finset.univ (fun j ↦ N i j) fun j _ ↦ hv j)

end PrivateHelpers

/-- **Bounded Real Lemma sufficiency for $H_\infty$ feasibility**: if a positive semidefinite
matrix `Pbrl` satisfies the pointwise dissipation inequality with attenuation level `0 ≤ η < γ`,
then the closed-loop perturbation operator has norm strictly less than `γ`. -/
theorem perturbationNormLt_of_brl {n m₁ m₂ p : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    [Fintype p] (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (C : Matrix p n ℝ) (K₂ : Matrix m₁ n ℝ) (γ η : ℝ) (hη0 : 0 ≤ η) (hηγ : η < γ)
    (Pbrl : Matrix n n ℝ) (hPbrl : Pbrl.PosSemidef)
    (hdiss : ∀ (x : n → ℝ) (v : m₂ → ℝ),
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (K₂ *ᵥ x) ⬝ᵥ (K₂ *ᵥ x) ≤
        η ^ 2 * (v ⬝ᵥ v) + x ⬝ᵥ (Pbrl *ᵥ x) -
          (((A₁ + B₁ * K₂) *ᵥ x + C₁ *ᵥ v) ⬝ᵥ (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x + C₁ *ᵥ v)) +
            (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (Pbrl *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v)))) :
    PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ := by
  refine ⟨η, ⟨hη0, hηγ⟩, fun {Ω} _ μ ω hω v hv_lp ↦ ?_⟩
  have : MeasureTheory.IsProbabilityMeasure μ := hω.1
  -- Step 1: Identify the disturbed closed-loop trajectory and establish L² regularity.
  let x := closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ ω K₂ 0 v
  have hx_eq : x = stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω 0 0 v := by
    ext k a i
    induction k generalizing a i with
    | zero => rfl
    | succ k ih =>
      have hxk :
          x k a = stochStateTrajectory (A₁ + B₁ * K₂) A₂ (0 : Matrix n m₁ ℝ) C₁ C₂ ω 0 0 v k a :=
        funext fun j ↦ ih a j
      simp [x, closedLoopDistTraj_succ, stochStateTrajectory_succ, hxk]
  have hx_lp : ∀ k i, MeasureTheory.MemLp (fun a ↦ x k a i) 2 μ :=
    memLp_closedLoopDistTraj A₁ A₂ B₁ C₁ C₂ hω K₂ 0 hv_lp.1 hv_lp.2.1
  -- Step 2: Integrate the pointwise BRL dissipation inequality at each time step k.
  have hstep_le : ∀ k : ℕ,
      ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ ≤
        η ^ 2 * (∫ a, v k a ⬝ᵥ v k a ∂μ) +
          ((∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) -
           (∫ a, x (k + 1) a ⬝ᵥ (Pbrl *ᵥ x (k + 1) a) ∂μ)) := fun k ↦ by
    have hzero_na : ProbabilityTheory.IsNoiseNonAnticipative ω (0 : ℕ → Ω → m₁ → ℝ) :=
      fun j ↦ @measurable_const (m₁ → ℝ) Ω _ (ProbabilityTheory.pastNoiseSigma ω j) 0
    have hsucc := integral_dotProduct_mulVec_stochStateTrajectory_succ (A₁ + B₁ * K₂) A₂
      (0 : Matrix n m₁ ℝ) C₁ C₂ hω 0 hzero_na hv_lp.1 (fun _ _ ↦ MeasureTheory.MemLp.zero)
      hv_lp.2.1 Pbrl k
    rw [← hx_eq] at hsucc; simp only [Matrix.zero_mulVec, add_zero] at hsucc
    have hdx_lp := memLp_mulVec_add_mulVec (A₁ + B₁ * K₂) C₁ (x k) (v k) (hx_lp k) (hv_lp.2.1 k)
    have hgx_lp := memLp_mulVec_add_mulVec A₂ C₂ (x k) (v k) (hx_lp k) (hv_lp.2.1 k)
    have h1 := (integrable_mulVec_dotProduct C (x k) (hx_lp k)).add
      (integrable_mulVec_dotProduct K₂ (x k) (hx_lp k))
    have h2 : MeasureTheory.Integrable (fun a ↦ v k a ⬝ᵥ v k a) μ := by
      simp_rw [dotProduct]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        (hv_lp.2.1 k i).integrable_mul (hv_lp.2.1 k i)
    have h3 := integrable_quad_form Pbrl (x k) (hx_lp k)
    have hd_int : MeasureTheory.Integrable
        (fun a ↦ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) ⬝ᵥ
            (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a)) +
          (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (Pbrl *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a))) μ :=
      (integrable_quad_form Pbrl
        (fun a ↦ (A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) hdx_lp).add
        (integrable_quad_form Pbrl (fun a ↦ A₂ *ᵥ x k a + C₂ *ᵥ v k a) hgx_lp)
    have hf_int : MeasureTheory.Integrable
        (fun a ↦ η ^ 2 * (v k a ⬝ᵥ v k a) + x k a ⬝ᵥ (Pbrl *ᵥ x k a)) μ :=
      (h2.const_mul (η ^ 2)).add h3
    have hrhs_int : MeasureTheory.Integrable (fun a ↦ η ^ 2 * (v k a ⬝ᵥ v k a) +
        x k a ⬝ᵥ (Pbrl *ᵥ x k a) -
        (((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) ⬝ᵥ
          (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a)) +
          (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (Pbrl *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a)))) μ :=
      hf_int.sub hd_int
    have hmono := MeasureTheory.integral_mono h1 hrhs_int fun a ↦ hdiss (x k a) (v k a)
    have hsub_int : (∫ a, η ^ 2 * (v k a ⬝ᵥ v k a) + x k a ⬝ᵥ (Pbrl *ᵥ x k a) -
        (((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) ⬝ᵥ
          (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a)) +
          (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ (Pbrl *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a))) ∂μ) =
        η ^ 2 * (∫ a, v k a ⬝ᵥ v k a ∂μ) +
          ((∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) -
           (∫ a, x (k + 1) a ⬝ᵥ (Pbrl *ᵥ x (k + 1) a) ∂μ)) := by
      have hsub1 : (∫ a, η ^ 2 * (v k a ⬝ᵥ v k a) + x k a ⬝ᵥ (Pbrl *ᵥ x k a) -
          (((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) ⬝ᵥ
            (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a)) +
            (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ
              (Pbrl *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a))) ∂μ) =
          (∫ a, η ^ 2 * (v k a ⬝ᵥ v k a) + x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) -
            ∫ a, ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a) ⬝ᵥ
                (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x k a + C₁ *ᵥ v k a)) +
              (A₂ *ᵥ x k a + C₂ *ᵥ v k a) ⬝ᵥ
                (Pbrl *ᵥ (A₂ *ᵥ x k a + C₂ *ᵥ v k a)) ∂μ :=
        MeasureTheory.integral_sub hf_int hd_int
      have hadd1 : (∫ a, η ^ 2 * (v k a ⬝ᵥ v k a) + x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) =
          (∫ a, η ^ 2 * (v k a ⬝ᵥ v k a) ∂μ) + ∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ :=
        MeasureTheory.integral_add (h2.const_mul (η ^ 2)) h3
      rw [hsub1, hadd1, MeasureTheory.integral_const_mul, ← hsucc]
      ring
    exact hmono.trans_eq hsub_int
  -- Step 3: Telescope over finite horizons and pass to the l² energy bound.
  have hsum_le : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ) ≤
        η ^ 2 * ProbabilityTheory.l2ProcessNormSq μ v := fun N ↦ by
    have htele : (∑ k ∈ Finset.range N,
        ((∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) -
         (∫ a, x (k + 1) a ⬝ᵥ (Pbrl *ᵥ x (k + 1) a) ∂μ))) =
        (∫ a, x 0 a ⬝ᵥ (Pbrl *ᵥ x 0 a) ∂μ) - (∫ a, x N a ⬝ᵥ (Pbrl *ᵥ x N a) ∂μ) := by
      simpa using Finset.sum_range_sub' (fun k ↦ ∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) N
    have hx0_int : (∫ a, x 0 a ⬝ᵥ (Pbrl *ᵥ x 0 a) ∂μ) = 0 := by simp [x, closedLoopDistTraj_zero]
    have hxN_nn : 0 ≤ ∫ a, x N a ⬝ᵥ (Pbrl *ᵥ x N a) ∂μ :=
      MeasureTheory.integral_nonneg fun a ↦ posSemidef_quad_nonneg hPbrl (x N a)
    have hv_sum : (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) ≤
        ProbabilityTheory.l2ProcessNormSq μ v :=
      hv_lp.2.2.sum_le_tsum (Finset.range N) fun k _ ↦
        MeasureTheory.integral_nonneg fun a ↦ dotProduct_self_nonneg (v k a)
    calc (∑ k ∈ Finset.range N,
          ∫ a, (C *ᵥ x k a) ⬝ᵥ (C *ᵥ x k a) + (K₂ *ᵥ x k a) ⬝ᵥ (K₂ *ᵥ x k a) ∂μ)
        ≤ ∑ k ∈ Finset.range N, (η ^ 2 * (∫ a, v k a ⬝ᵥ v k a ∂μ) +
            ((∫ a, x k a ⬝ᵥ (Pbrl *ᵥ x k a) ∂μ) -
             (∫ a, x (k + 1) a ⬝ᵥ (Pbrl *ᵥ x (k + 1) a) ∂μ))) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
      _ = η ^ 2 * (∑ k ∈ Finset.range N, ∫ a, v k a ⬝ᵥ v k a ∂μ) +
            ((∫ a, x 0 a ⬝ᵥ (Pbrl *ᵥ x 0 a) ∂μ) -
             (∫ a, x N a ⬝ᵥ (Pbrl *ᵥ x N a) ∂μ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele]
      _ ≤ η ^ 2 * ProbabilityTheory.l2ProcessNormSq μ v + (0 - 0) := by rw [hx0_int]; gcongr
      _ = η ^ 2 * ProbabilityTheory.l2ProcessNormSq μ v := by ring
  exact perturbationOutEnergySq_le_ofReal_of_sum_range_le hω hv_lp
    (mul_nonneg (sq_nonneg η) (ProbabilityTheory.l2ProcessNormSq_nonneg μ v)) hsum_le

section PrivateHelpers

private lemma nonexist_poly2 {s D k₁ k₂ : ℝ} (hD : D ≠ 0)
    (hk₁ : k₁ = -(9 / 10 * (D - 9 / 16 * (1 + s))) / D) (hk₂ : k₂ = -(81 / 160 * s) / D)
    (hG₂ : -s + (9 / 10 + k₁) ^ 2 * s + 1 / 100 - (1 + s) * k₂ ^ 2 = 0) :
    256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s) = 0 := by
  have hid : 25600 * D ^ 2 * (-s + (9 / 10 + k₁) ^ 2 * s + 1 / 100 - (1 + s) * k₂ ^ 2) =
      -(256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s)) := by
    rw [hk₁, hk₂]; field_simp [hD]; ring
  rw [hG₂, mul_zero] at hid; linarith

private lemma nonexist_poly1 {s D p₁ k₁ k₂ : ℝ} (hD : D ≠ 0) (hp₁ : p₁ = D - 9 / 16 * (1 + s))
    (hk₁ : k₁ = -(9 / 10 * p₁) / D) (hk₂ : k₂ = -(81 / 160 * s) / D)
    (hG₁ : -p₁ + (9 / 10 + k₂) ^ 2 * p₁ - 1 / 100 - k₂ ^ 2 - (9 / 16 + p₁) * k₁ ^ 2 = 0) :
    409600 * D ^ 3 - (230400 * s + 412928) * D ^ 2 +
      (209952 * s + 104976) * D + (45927 * s ^ 2 - 59049 * s) = 0 := by
  have hid : 409600 * D ^ 2 *
      (-p₁ + (9 / 10 + k₂) ^ 2 * p₁ - 1 / 100 - k₂ ^ 2 - (9 / 16 + p₁) * k₁ ^ 2) =
      -(409600 * D ^ 3 - (230400 * s + 412928) * D ^ 2 +
        (209952 * s + 104976) * D + (45927 * s ^ 2 - 59049 * s)) := by
    rw [hk₁, hk₂, hp₁]; field_simp [hD]; ring
  rw [hG₁, mul_zero] at hid; linarith

private lemma nonexist_lin_D {s D : ℝ}
    (heq1 : 409600 * D ^ 3 - (230400 * s + 412928) * D ^ 2 +
      (209952 * s + 104976) * D + (45927 * s ^ 2 - 59049 * s) = 0)
    (heq2 : 256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s) = 0) :
    (1200 * s ^ 2 + 792 * s - 4) * D = 50 * s ^ 3 + 855 * s ^ 2 + 401 * s := by
  have hid : (100 * s - 1) * (409600 * D ^ 3 - (230400 * s + 412928) * D ^ 2 +
      (209952 * s + 104976) * D + (45927 * s ^ 2 - 59049 * s)) -
      (1600 * D - 900 * s - 1613) * (256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s)) =
      26244 * ((1200 * s ^ 2 + 792 * s - 4) * D - (50 * s ^ 3 + 855 * s ^ 2 + 401 * s)) := by
    ring
  rw [heq1, heq2] at hid; linarith

private lemma nonexist_sos_zero {s D L1 L0 : ℝ} (hlin : L1 * D = L0)
    (heq2 : 256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s) = 0) :
    256 * (100 * s - 1) * L0 ^ 2 - 6561 * s * (1 + s) * L1 ^ 2 = 0 := by
  have hid : 256 * (100 * s - 1) * L0 ^ 2 - 6561 * s * (1 + s) * L1 ^ 2 =
      256 * (100 * s - 1) * (L0 + L1 * D) * (L0 - L1 * D) +
      L1 ^ 2 * (256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s)) := by ring
  rw [hlin, heq2] at hid; simpa using hid

private lemma nonexist_sos_contra {s D : ℝ} (hs_pos : 0 < s) (hs_lt2 : s < 2)
    (hlin : (1200 * s ^ 2 + 792 * s - 4) * D = 50 * s ^ 3 + 855 * s ^ 2 + 401 * s)
    (heq2 : 256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s) = 0) : False := by
  have hzero := nonexist_sos_zero hlin heq2
  have h2 : 256 * (100 * s - 1) * (50 * s ^ 3 + 855 * s ^ 2 + 401 * s) ^ 2 -
      6561 * s * (1 + s) * (1200 * s ^ 2 + 792 * s - 4) ^ 2 =
      -16 * s * (4000000 * s ^ 5 * (2 - s) + 45730000 * s ^ 5 +
        s ^ 3 * (20000 * s - 550) ^ 2 +
        s ^ 2 * (159504800 * (s - 6546607 / 39876200) ^ 2 + 282482271951 / 9969050) +
        45000 * (s - 18779 / 90000) ^ 2 + 828329159 / 180000) := by
    ring
  rw [h2] at hzero
  have hpos : 0 < 4000000 * s ^ 5 * (2 - s) + 45730000 * s ^ 5 +
      s ^ 3 * (20000 * s - 550) ^ 2 +
      s ^ 2 * (159504800 * (s - 6546607 / 39876200) ^ 2 + 282482271951 / 9969050) +
      45000 * (s - 18779 / 90000) ^ 2 + 828329159 / 180000 := by
    have : 0 < 2 - s := sub_pos.mpr hs_lt2
    positivity
  have hneg : -16 * s * (4000000 * s ^ 5 * (2 - s) + 45730000 * s ^ 5 +
      s ^ 3 * (20000 * s - 550) ^ 2 +
      s ^ 2 * (159504800 * (s - 6546607 / 39876200) ^ 2 + 282482271951 / 9969050) +
      45000 * (s - 18779 / 90000) ^ 2 + 828329159 / 180000) < 0 := by
    nlinarith [mul_pos hs_pos hpos]
  linarith [hzero, hneg]

end PrivateHelpers

/-! ### Non-existence, closed-form solution, and sharpness results -/

section NonExistenceAndSharpness

/-- **Nonzero-sum non-existence counterexample**: on the $1 \times 1$ deterministic-coefficient
SDLTI system $(A_1, A_2, B_1, C_1, C_2, C) = (9/10, 0, 1, 1, 0, 1/10)$ with $\gamma = 3/4$, the
pair $(A_1, A_2; C)$ is exactly observable and the single-player feedback $K_2 = -1/10$ is
admissible with $\|\mathcal{L}_{K_2}\| < \gamma$ (attaining $H_\infty$ norm $\le 18/25 < 3/4$),
yet no stabilizing coupled GARE solution `(P₁*, K₁*, P₂*, K₂*)` exists. -/
theorem not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 9 / 10
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 10
    let γ : ℝ := 3 / 4
    0 < γ ∧ IsExactObservable A₁ A₂ C ∧
      (∃ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
        IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧ PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
      ¬ (∃ P₁s K₁s P₂s K₂s : Matrix (Fin 1) (Fin 1) ℝ,
        IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s) := by
  intro A₁ A₂ B₁ C₁ C₂ C γ
  -- Step 1: Verify γ > 0 and exact observability from Cᵀ * C > 0.
  refine ⟨by norm_num [γ], ?_, ?_, ?_⟩
  · refine isExactObservable_of_posDef_transpose_mul_self A₁ A₂ ?_
    rw [posDef_fin1_iff]; simp [C, Matrix.mul_apply]
  -- Step 2: Certify admissibility and BRL H∞ bound η = 18/25 < 3/4 for K₂ = -1/10.
  · let K₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1 / 10
    refine ⟨K₂, ?_, ?_⟩
    · rw [isAdmissibleCtrl_iff, isASMS_iff_exists_posDef_lyapunov]
      refine ⟨1, PosDef.one, ?_⟩
      rw [posDef_fin1_iff]
      simp [stochLyapunovMap_def, A₁, B₁, K₂, A₂, Matrix.mul_apply, Function.swap]
      norm_num
    · let Pbrl : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 10
      refine perturbationNormLt_of_brl A₁ A₂ B₁ C₁ C₂ C K₂ γ (18 / 25) (by norm_num)
        (by norm_num [γ]) Pbrl ((posDef_fin1_iff Pbrl).mpr (by simp [Pbrl])).posSemidef fun x v ↦ ?_
      have hdiff :
          ((18 / 25 : ℝ) ^ 2 * (v ⬝ᵥ v) + x ⬝ᵥ (Pbrl *ᵥ x) -
            (((A₁ + B₁ * K₂) *ᵥ x + C₁ *ᵥ v) ⬝ᵥ (Pbrl *ᵥ ((A₁ + B₁ * K₂) *ᵥ x + C₁ *ᵥ v)) +
              (A₂ *ᵥ x + C₂ *ᵥ v) ⬝ᵥ (Pbrl *ᵥ (A₂ *ᵥ x + C₂ *ᵥ v)))) -
            ((C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (K₂ *ᵥ x) ⬝ᵥ (K₂ *ᵥ x)) =
          (523 / 1250 : ℝ) * (v 0 - 100 / 523 * x 0) ^ 2 + (46 / 65375 : ℝ) * (x 0) ^ 2 := by
        simp [Pbrl, A₁, A₂, B₁, C₁, C₂, C, K₂, dotProduct, Matrix.mulVec]; ring
      have hnn : 0 ≤ (523 / 1250 : ℝ) * (v 0 - 100 / 523 * x 0) ^ 2 +
          (46 / 65375 : ℝ) * (x 0) ^ 2 := by positivity
      linarith
  -- Step 3: Assume a stabilizing coupled GARE solution exists and derive the 2x2 gain system.
  · rintro ⟨P₁s, K₁s, P₂s, K₂s, hstab⟩
    rcases hstab with ⟨⟨_, _, hwd, hGARE1, hGARE2, hK₁, hK₂⟩, _, hP₂s, _, _⟩
    set p₁ : ℝ := P₁s 0 0; set s : ℝ := P₂s 0 0; set k₁ : ℝ := K₁s 0 0; set k₂ : ℝ := K₂s 0 0
    have hs_pos : 0 < s := (posDef_fin1_iff P₂s).mp hP₂s
    have hΔ₁_pos : 0 < 9 / 16 + p₁ := by
      have h := (posDef_fin1_iff (gareDelta1 C₁ C₂ γ P₁s)).mp hwd.1
      simp only [gareDelta1_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        C₁, C₂, γ] at h
      norm_num at h; linarith
    set D : ℝ := 9 / 16 * (1 + s) + p₁
    have hD_low : 9 / 16 * s < D := by dsimp [D]; linarith
    have hD_pos : 0 < D := lt_trans (by positivity) hD_low
    have hblk := (coupledGainEq_iff_blockSystem A₁ A₂ B₁ C₁ C₂ γ
      (isSymm_fin1 P₁s) (isSymm_fin1 P₂s)
      (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne') K₁s K₂s).mp ⟨hK₁, hK₂⟩
    have hblk1 : (9 / 16 + p₁) * k₁ + p₁ * k₂ + 9 / 10 * p₁ = 0 := by
      have h0 := congrFun (congrFun hblk (Sum.inl 0)) 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        gareCoupledBlock_def, gareCoupledRHS_def, gareDelta1_def, gareDelta2_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl,
        Matrix.zero_apply, A₁, A₂, B₁, C₁, C₂, γ] at h0
      norm_num at h0; linarith
    have hblk2 : s * k₁ + (1 + s) * k₂ + 9 / 10 * s = 0 := by
      have h0 := congrFun (congrFun hblk (Sum.inr 0)) 0
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        gareCoupledBlock_def, gareCoupledRHS_def, gareDelta1_def, gareDelta2_def,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr,
        Matrix.zero_apply, A₁, A₂, B₁, C₁, C₂, γ] at h0
      norm_num at h0; linarith
    have hk₁_eq : k₁ = -(9 / 10 * p₁) / D := eq_div_of_mul_eq hD_pos.ne' (by
      have heq : D * k₁ + 9 / 10 * p₁ = (1 + s) * ((9 / 16 + p₁) * k₁ + p₁ * k₂ + 9 / 10 * p₁) -
          p₁ * (s * k₁ + (1 + s) * k₂ + 9 / 10 * s) := by dsimp [D]; ring
      rw [hblk1, hblk2] at heq; linarith)
    have hk₂_eq : k₂ = -(81 / 160 * s) / D := eq_div_of_mul_eq hD_pos.ne' (by
      have heq : D * k₂ + 81 / 160 * s = -s * ((9 / 16 + p₁) * k₁ + p₁ * k₂ + 9 / 10 * p₁) +
          (9 / 16 + p₁) * (s * k₁ + (1 + s) * k₂ + 9 / 10 * s) := by dsimp [D]; ring
      rw [hblk1, hblk2] at heq; linarith)
    -- Step 4: Substitute k₁, k₂ into the GAREs, eliminate D, and derive an SOS contradiction.
    have hric := stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ
      (isSymm_fin1 P₁s) (isSymm_fin1 P₂s) hK₁ hK₂
      (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne')
    have hM₁_sq : (((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂) *
        (gareDelta1 C₁ C₂ γ P₁s)⁻¹ *
        ((A₁ + B₁ * K₂s)ᵀ * P₁s * C₁ + A₂ᵀ * P₁s * C₂)ᵀ) 0 0 = (9 / 16 + p₁) * k₁ ^ 2 := by
      have h12 := congrFun (congrFun (hric.2.1.symm.trans hric.1) 0) 0
      simp only [Matrix.sub_apply] at h12
      have hk1sq : (K₁sᵀ * gareDelta1 C₁ C₂ γ P₁s * K₁s) 0 0 = (9 / 16 + p₁) * k₁ ^ 2 := by
        simp [gareDelta1_def, C₁, C₂, γ, Matrix.mul_apply]; ring
      linarith
    have hM₂_sq : (((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁) * (gareDelta2 B₁ P₂s)⁻¹ *
        ((A₁ + C₁ * K₁s)ᵀ * P₂s * B₁)ᵀ) 0 0 = (1 + s) * k₂ ^ 2 := by
      have h34 := congrFun (congrFun (hric.2.2.2.symm.trans hric.2.2.1) 0) 0
      simp only [Matrix.sub_apply] at h34
      have hk2sq : (K₂sᵀ * gareDelta2 B₁ P₂s * K₂s) 0 0 = (1 + s) * k₂ ^ 2 := by
        simp [gareDelta2_def, B₁, Matrix.mul_apply]; ring
      linarith
    have hG1_sc : -p₁ + (9 / 10 + k₂) ^ 2 * p₁ - 1 / 100 - k₂ ^ 2 - (9 / 16 + p₁) * k₁ ^ 2 = 0 := by
      have h0 := congrFun (congrFun hGARE1 0) 0
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at h0
      rw [hM₁_sq] at h0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, A₁, A₂, B₁, C,
        Matrix.of_apply, Matrix.zero_apply] at h0
      norm_num at h0; linarith
    have hG2_sc : -s + (9 / 10 + k₁) ^ 2 * s + 1 / 100 - (1 + s) * k₂ ^ 2 = 0 := by
      have h0 := congrFun (congrFun hGARE2 0) 0
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at h0
      rw [hM₂_sq] at h0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, A₁, A₂, C₁, C₂, C,
        Matrix.of_apply] at h0
      norm_num at h0; linarith
    have hp₁_sub : p₁ = D - 9 / 16 * (1 + s) := by dsimp [D]; ring
    have heq2 : 256 * (100 * s - 1) * D ^ 2 - 6561 * s * (1 + s) = 0 :=
      nonexist_poly2 hD_pos.ne' (by rw [hk₁_eq, hp₁_sub]) hk₂_eq hG2_sc
    have heq1 : 409600 * D ^ 3 - (230400 * s + 412928) * D ^ 2 +
        (209952 * s + 104976) * D + (45927 * s ^ 2 - 59049 * s) = 0 :=
      nonexist_poly1 hD_pos.ne' hp₁_sub hk₁_eq hk₂_eq hG1_sc
    have hs_gt : 0 < 100 * s - 1 := by
      nlinarith [sq_pos_of_pos hD_pos, mul_pos hs_pos (by linarith : 0 < 1 + s)]
    have hs_lt2 : s < 2 := by
      have hD2 : (9 / 16 * s) ^ 2 < D ^ 2 := sq_lt_sq' (by linarith) hD_low
      have h1 : 256 * (100 * s - 1) * (9 / 16 * s) ^ 2 < 256 * (100 * s - 1) * D ^ 2 :=
        mul_lt_mul_of_pos_left hD2 (by positivity)
      have h2 : 81 * s * (100 * s ^ 2 - 82 * s - 81) < 0 := by linarith
      by_contra hs2; push Not at hs2
      have hq : 0 < 100 * s ^ 2 - 82 * s - 81 := by nlinarith
      nlinarith only [hs_pos, hq, h2]
    exact nonexist_sos_contra hs_pos hs_lt2 (nonexist_lin_D heq1 heq2) heq2

/-- **Closed-form $1 \times 1$ multiplicative-noise GARE solution**:
on the scalar SDLTI system $A_1 = 1/4, A_2 = 1/2, B_1 = 1/2, C_1 = 1, C_2 = 1/2$,
$C = (1, 1/6, 1/6, 1/6)^\top$ ($Q = 13/12$), $\gamma = 2$, the tuple
$(P_1, K_1, P_2, K_2) = (-2, 1/3, 3, -1/2)$ is an exact stabilizing coupled GARE solution. -/
theorem exists_stabilizingCoupledGARE_multiplicative :
    ∃ (A₁ A₂ B₁ C₁ C₂ : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 4) (Fin 1) ℝ)
      (P₁ K₁ P₂ K₂ : Matrix (Fin 1) (Fin 1) ℝ),
      A₂ ≠ 0 ∧ C₂ ≠ 0 ∧ IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C 2 P₁ K₁ P₂ K₂ := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 4
  let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let C : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 1 / 6
  let P₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -2
  let K₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 3
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3
  let K₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1 / 2
  have hA₂_ne : A₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; dsimp [A₂] at h0; norm_num at h0
  have hC₂_ne : C₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; dsimp [C₂] at h0; norm_num at h0
  have hΔ₁_pos : (gareDelta1 C₁ C₂ 2 P₁).PosDef := by
    rw [posDef_fin1_iff]
    simp only [gareDelta1_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      Matrix.of_apply, C₁, C₂, P₁]; norm_num
  have hΔ₂_pos : (gareDelta2 B₁ P₂).PosDef := by
    rw [posDef_fin1_iff]
    simp only [gareDelta2_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, B₁, P₂]; norm_num
  have hblk_unit : IsUnit (gareCoupledBlock B₁ C₁ C₂ 2 P₁ P₂).det := by
    have hdet : (gareCoupledBlock B₁ C₁ C₂ 2 P₁ P₂).det = 33 / 8 := by
      rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (gareCoupledBlock B₁ C₁ C₂ 2 P₁ P₂), Matrix.det_fin_two]
      have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
      have hs1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, gareCoupledBlock_def,
        gareDelta1_def, gareDelta2_def, B₁, C₁, C₂, P₁, P₂]
      simp [Matrix.mul_apply, Function.swap]; norm_num
    rw [hdet]; norm_num
  have hΔ₁_inv : (gareDelta1 C₁ C₂ 2 P₁)⁻¹ = Matrix.of fun _ _ ↦ 2 / 3 :=
    Matrix.inv_eq_right_inv (fin1_eq_of_eval (by
      simp [gareDelta1_def, Matrix.mul_apply, C₁, C₂, P₁]; norm_num))
  have hΔ₂_inv : (gareDelta2 B₁ P₂)⁻¹ = Matrix.of fun _ _ ↦ 4 / 7 :=
    Matrix.inv_eq_right_inv (fin1_eq_of_eval (by
      simp [gareDelta2_def, Matrix.mul_apply, Function.swap, B₁, P₂]; norm_num))
  have hQ_eq : Cᵀ * C = Matrix.of fun _ _ ↦ 13 / 12 := fin1_eq_of_eval (by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four, C]
    norm_num)
  have hK₁_eq : K₁ = -(gareDelta1 C₁ C₂ 2 P₁)⁻¹ *
      ((A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂)ᵀ := by
    rw [hΔ₁_inv]; exact fin1_eq_of_eval (by
      simp [Matrix.mul_apply, Function.swap, K₁, A₁, B₁, K₂, P₁, C₁, A₂, C₂]; norm_num)
  have hK₂_eq : K₂ = -(gareDelta2 B₁ P₂)⁻¹ * ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁)ᵀ := by
    rw [hΔ₂_inv]; exact fin1_eq_of_eval (by
      simp [Matrix.mul_apply, Function.swap, K₂, A₁, C₁, K₁, P₂, B₁]; norm_num)
  have hGARE1 : -P₁ + (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) - Cᵀ * C + A₂ᵀ * P₁ * A₂ -
      K₂ᵀ * K₂ - ((A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂) * (gareDelta1 C₁ C₂ 2 P₁)⁻¹ *
        ((A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂)ᵀ = 0 := by
    rw [hQ_eq, hΔ₁_inv]; exact fin1_eq_of_eval (by
      simp [Matrix.mul_apply, Function.swap, A₁, A₂, B₁, C₁, C₂, P₁, K₂]; norm_num)
  have hGARE2 : -P₂ + (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + Cᵀ * C +
      (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) - ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁) *
        (gareDelta2 B₁ P₂)⁻¹ * ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁)ᵀ = 0 := by
    rw [hQ_eq, hΔ₂_inv]; exact fin1_eq_of_eval (by
      simp [Matrix.mul_apply, Function.swap, A₁, A₂, B₁, C₁, C₂, P₂, K₁]; norm_num)
  have hasms1 : IsASMS (A₁ + B₁ * K₂) A₂ := by
    rw [isASMS_iff_exists_posDef_lyapunov]; refine ⟨1, PosDef.one, ?_⟩
    rw [posDef_fin1_iff]
    simp [stochLyapunovMap_def, Matrix.mul_apply, Function.swap, A₁, B₁, K₂, A₂]; norm_num
  have hasms2 : IsASMS (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) := by
    rw [isASMS_iff_exists_posDef_lyapunov]; refine ⟨1, PosDef.one, ?_⟩
    rw [posDef_fin1_iff]
    simp [stochLyapunovMap_def, Matrix.mul_apply, Function.swap, A₁, B₁, K₂, C₁, K₁, A₂, C₂]
    norm_num
  exact ⟨A₁, A₂, B₁, C₁, C₂, C, P₁, K₁, P₂, K₂, hA₂_ne, hC₂_ne,
    ⟨isSymm_fin1 P₁, isSymm_fin1 P₂, ⟨hΔ₁_pos, hΔ₂_pos, hblk_unit⟩,
      hGARE1, hGARE2, hK₁_eq, hK₂_eq⟩,
    (posDef_fin1_iff (-P₁)).mpr (by simp [P₁]),
    (posDef_fin1_iff P₂).mpr (by simp [P₂]), hasms1, hasms2⟩

/-- **Sharpness of `0 < γ`**: when `γ = 0`, even on an exactly observable and stabilizable
system with zero perturbation output energy, `IsWellDefinedCoupledGARE` fails at step `0`. -/
theorem sharpness_gamma_pos_coupled_gare.{u} :
    ∃ (A₁ A₂ B₁ C₁ C₂ C : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ),
      ¬ 0 < γ ∧ IsExactObservable A₁ A₂ C ∧ IsAdmissibleCtrl A₁ A₂ B₁ 0 ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ω : ℕ → Ω → ℝ)
        (v : ℕ → Ω → Fin 1 → ℝ), perturbationOutEnergySq A₁ A₂ B₁ C₁ C₂ C ω 0 μ v = 0) ∧
      ¬ IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 0).1
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 0).2 := by
  refine ⟨0, 0, 1, 0, 0, 1, 0, not_lt.mpr le_rfl, ?_, ?_, ?_, ?_⟩
  · exact isExactObservable_of_posDef_transpose_mul_self 0 0 (by simpa using PosDef.one)
  · rw [isAdmissibleCtrl_iff, isASMS_iff_exists_posDef_lyapunov]
    exact ⟨1, PosDef.one, by simp [stochLyapunovMap_def, PosDef.one]⟩
  · intro Ω _ μ ω v
    rw [perturbationOutEnergySq_def]
    have htraj : ∀ k : ℕ,
        closedLoopDistTraj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ω 0 0 v k = fun _ ↦ 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => ext a i; simp [closedLoopDistTraj_succ, ih]
    simp [htraj]
  · intro hwd; have h1 := hwd.1; rw [posDef_fin1_iff] at h1; simp at h1

/-- **Sharpness of `IsExactObservable A₁ A₂ C`**: when $(A_1, A_2; C)$ fails exact
observability (e.g. $C = 0$) while $\gamma > 0$ and $H_\infty$ feasibility hold, the
zero-initialized recursion remains identically $(0, 0)$ and never converges to a stabilizing
coupled GARE solution. -/
theorem sharpness_exactObservable_coupled_gare :
    ∃ (A₁ A₂ B₁ C₁ C₂ C : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ),
      0 < γ ∧ ¬ IsExactObservable A₁ A₂ C ∧
      (∃ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
        IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧ PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
      let P₁ : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
        fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).1
      let P₂ : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
        fun i ↦ (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2
      let K₁ : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
        fun i ↦ gareGain1 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
      let K₂ : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
        fun i ↦ gareGain2 A₁ A₂ B₁ C₁ C₂ γ (P₁ i) (P₂ i)
      (∀ i : ℕ, P₁ i = 0 ∧ P₂ i = 0) ∧
      ¬ (∃ P₁s K₁s P₂s K₂s : Matrix (Fin 1) (Fin 1) ℝ,
          IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁s K₁s P₂s K₂s ∧
          Tendsto P₁ atTop (𝓝 P₁s) ∧ Tendsto P₂ atTop (𝓝 P₂s) ∧
          Tendsto K₁ atTop (𝓝 K₁s) ∧ Tendsto K₂ atTop (𝓝 K₂s)) := by
  refine ⟨1, 0, 1, 0, 0, 0, 2, by norm_num, ?_, ?_, ?_⟩
  · rw [isExactObservable_def]; push Not
    refine ⟨fun _ ↦ 1, fun k ↦ ?_, fun h ↦ one_ne_zero (congrFun h 0)⟩
    have hk0 : (stochLyapunovMap (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)^[k] 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, stochLyapunovMap_zero]
    simp [hk0]
  · have hcl : (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ) * (-1) = 0 :=
      fin1_eq_of_eval (by simp)
    refine ⟨-1, ?_, ⟨0, ⟨le_rfl, by norm_num⟩, fun {Ω} _ μ ω _ v _ ↦ ?_⟩⟩
    · rw [isAdmissibleCtrl_iff, isASMS_iff_exists_posDef_lyapunov]
      exact ⟨1, PosDef.one, by rw [hcl]; simp [stochLyapunovMap_def, PosDef.one]⟩
    · have htraj : ∀ k : ℕ,
          closedLoopDistTraj (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ω (-1) 0 v k = fun _ ↦ 0 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => ext a i; simp only [closedLoopDistTraj_succ, ih]; rw [hcl]; simp
      exact ⟨by simp [htraj], by rw [perturbationOutEnergySq_def]; simp [htraj]⟩
  · dsimp only
    have hzero : ∀ i : ℕ,
        stochH2HInftyIter (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 0) 2 i = (0, 0) :=
      fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [stochH2HInftyIter_succ, ih, stochH2HInftyStep_def]
        have hg1 : gareGain1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 2 0 0 = 0 := by
          ext r s; simp [gareGain1_def, gareGainPair_def, gareCoupledRHS_def]
        have hg2 : gareGain2 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 2 0 0 = 0 := by
          ext r s; simp [gareGain2_def, gareGainPair_def, gareCoupledRHS_def]
        rw [hg1, hg2]; simp [stochClosedLoopOp_def]
    refine ⟨fun i ↦ ⟨congrArg Prod.fst (hzero i), congrArg Prod.snd (hzero i)⟩, ?_⟩
    rintro ⟨P₁s, K₁s, P₂s, K₂s, hstab, _, hP₂_lim, _, _⟩
    have hP₂_zero : P₂s = 0 := tendsto_nhds_unique hP₂_lim
      (tendsto_const_nhds.congr fun i ↦ (congrArg Prod.snd (hzero i)).symm)
    have hpos := hstab.2.2.1; rw [hP₂_zero, posDef_fin1_iff] at hpos; simp at hpos

/-- **Sharpness of $H_\infty$ feasibility (`PerturbationNormLt`)**: when $\gamma = 1$ equals the
exact perturbation norm $\|\mathcal{L}\| = 1$ of an exactly observable, stabilizable system,
$H_\infty$ feasibility fails and `IsWellDefinedCoupledGARE` breaks down at step `1`
($\Delta_1(P_1^{(1)}) = 0$). -/
theorem sharpness_feasible_coupled_gare.{u} :
    ∃ (A₁ A₂ B₁ C₁ C₂ C : Matrix (Fin 1) (Fin 1) ℝ) (γ : ℝ),
      0 < γ ∧ IsExactObservable A₁ A₂ C ∧ IsAdmissibleCtrl A₁ A₂ B₁ 0 ∧
      ¬ (∃ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
        IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧
          PerturbationNormLt.{0, 0, 0, 0, u} A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
      ¬ IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 1).1
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ 1).2 := by
  refine ⟨0, 0, 0, 1, 0, 1, 1, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · exact isExactObservable_of_posDef_transpose_mul_self 0 0 (by simpa using PosDef.one)
  · rw [isAdmissibleCtrl_iff, isASMS_iff_exists_posDef_lyapunov]
    exact ⟨1, PosDef.one, by simp [stochLyapunovMap_def, PosDef.one]⟩
  · rintro ⟨K₂, _, η, ⟨hη0, hη1⟩, hbound⟩
    obtain ⟨Ω, mΩ, μ, ω, hω⟩ := ProbabilityTheory.exists_isIndependentWhiteNoise.{u}
    have : MeasureTheory.IsProbabilityMeasure μ := hω.1
    let one₁ : Fin 1 → ℝ := fun _ ↦ 1
    let zero₁ : Fin 1 → ℝ := 0
    let v : ℕ → Ω → Fin 1 → ℝ := fun k _ ↦ if k = 0 then one₁ else zero₁
    have hterm : (fun k : ℕ ↦ ∫ a, v k a ⬝ᵥ v k a ∂μ) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [v, one₁, zero₁, hk, dotProduct]
    have hv_lp : ProbabilityTheory.IsL2Process μ ω v := by
      refine ⟨ProbabilityTheory.isNoiseNonAnticipative_const ω _,
        fun k j ↦ MeasureTheory.memLp_const _, ?_⟩
      rw [hterm]
      refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      simp [Finset.mem_singleton.not.mp hk]
    have hnorm : ProbabilityTheory.l2ProcessNormSq μ v = 1 := by
      rw [ProbabilityTheory.l2ProcessNormSq_def, hterm]; simp
    let traj := closedLoopDistTraj (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ω K₂ 0 v
    have htraj : ∀ (k : ℕ) (a : Ω), traj k a = if k = 1 then one₁ else zero₁ := fun k a ↦ by
      rcases k with _ | _ | k
      · rfl
      · simp [traj, closedLoopDistTraj_succ, v, one₁, zero₁]
      · simp [traj, closedLoopDistTraj_succ, v, one₁, zero₁]
    have hE1 : 1 ≤ perturbationOutEnergySq (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ω K₂ μ v := by
      rw [perturbationOutEnergySq_def]
      refine le_trans ?_ (le_tsum _ 1)
      have h1_const : (fun a : Ω ↦ ENNReal.ofReal
          (((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ traj 1 a) ⬝ᵥ
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ traj 1 a) +
          (K₂ *ᵥ traj 1 a) ⬝ᵥ (K₂ *ᵥ traj 1 a))) =
          fun _ ↦ ENNReal.ofReal (1 + K₂ 0 0 * K₂ 0 0) := by
        ext a; simp [htraj 1, one₁, dotProduct, Matrix.mulVec]
      rw [h1_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
      simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + K₂ 0 0 * K₂ 0 0 by nlinarith)
    have hb := (hbound μ ω hω v hv_lp).2
    rw [hnorm, mul_one] at hb
    have h1_le : ENNReal.ofReal 1 ≤ ENNReal.ofReal (η ^ 2) := by
      simpa using hE1.trans hb
    have h1_real : 1 ≤ η ^ 2 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg η)).mp h1_le
    nlinarith
  · intro hwd; have h1 := hwd.1; rw [posDef_fin1_iff] at h1
    have hK1 : gareGain1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 0 = 0 := by
      ext r s; simp [gareGain1_def, gareGainPair_def, gareCoupledRHS_def]
    have hK2 : gareGain2 (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 0 = 0 := by
      ext r s; simp [gareGain2_def, gareGainPair_def, gareCoupledRHS_def]
    have hP1 : (stochH2HInftyIter (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1) 1 1).1 = -1 := by
      rw [stochH2HInftyIter_succ, stochH2HInftyIter_zero, stochH2HInftyStep_def, hK1, hK2]
      exact fin1_eq_of_eval (by simp [stochClosedLoopOp_def])
    rw [hP1] at h1; simp at h1

private def diagMat2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then a else b) else 0

private lemma isSymm_diagMat2 (a b : ℝ) : (diagMat2 a b).IsSymm := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [diagMat2]

private lemma posSemidef_diagMat2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagMat2 a b).PosSemidef := by
  refine posSemidef_of_isSymm_of_forall_nonneg (isSymm_diagMat2 a b) fun x ↦ ?_
  rw [show x ⬝ᵥ (diagMat2 a b *ᵥ x) = a * (x 0 * x 0) + b * (x 1 * x 1) by
    simp [diagMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  exact add_nonneg (mul_nonneg ha (mul_self_nonneg _)) (mul_nonneg hb (mul_self_nonneg _))

private noncomputable def diagRecStep (s : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let d₁ := 16 + s.1 + s.2.1; let d₂ := 1 + s.2.2.1; let det := d₁ * d₂ - s.1 * s.2.2.1
  let k₁ := -(d₂ * s.2.1) / det; let k₂ := s.2.2.1 * s.2.1 / det
  ((k₁ + k₂) ^ 2 * s.1 + (1 + k₁) ^ 2 * s.2.1 - 1 - k₂ ^ 2 + 16 * k₁ ^ 2, -1,
   (k₁ + k₂) ^ 2 * s.2.2.1 + (1 + k₁) ^ 2 * s.2.2.2 + 1 + k₂ ^ 2, 1)

private noncomputable def diagRecSeq : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 0, 0, 0)
  | i + 1 => diagRecStep (diagRecSeq i)

private lemma stochH2HInftyStep_diagMat2 (s : ℝ × ℝ × ℝ × ℝ)
    (hdet : (16 + s.1 + s.2.1) * (1 + s.2.2.1) - s.1 * s.2.2.1 ≠ 0) :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let nxt := diagRecStep s
    stochH2HInftyStep A₁ 0 B₁ C₁ 0 1 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2) =
      (diagMat2 nxt.1 nxt.2.1, diagMat2 nxt.2.2.1 nxt.2.2.2) := by
  intro A₁ B₁ C₁ nxt
  set d₁ : ℝ := 16 + s.1 + s.2.1; set d₂ : ℝ := 1 + s.2.2.1; set det : ℝ := d₁ * d₂ - s.1 * s.2.2.1
  let blk := gareCoupledBlock B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)
  let rhs := gareCoupledRHS A₁ 0 B₁ C₁ 0 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)
  let blkInv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ d₂ / det) (Matrix.of fun _ _ ↦ -s.1 / det)
      (Matrix.of fun _ _ ↦ -s.2.2.1 / det) (Matrix.of fun _ _ ↦ d₁ / det)
  -- Step 1: Invert the 2x2 coupled gain block explicitly.
  have hinv : blk⁻¹ = blkInv := Matrix.inv_eq_right_inv (by
    dsimp only [blk, blkInv, gareCoupledBlock_def]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> exact fin1_eq_of_eval (by
      simp only [gareDelta1_def, gareDelta2_def, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [diagMat2, B₁, C₁, d₁, d₂]; field_simp [det, hdet]; ring))
  -- Step 2: Evaluate the coupled gains K₁ and K₂.
  have hK₁ : gareGain1 A₁ 0 B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2) =
      Matrix.of fun _ j ↦ if j = 0 then -(d₂ * s.2.1) / det else 0 := by
    ext i j; rcases fin1_eq i with rfl; rcases fin2_eq j with rfl | rfl
    · simp only [gareGain1_def, gareGainPair_def, toRows₁, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      change -(blk⁻¹ (Sum.inl 0) (Sum.inl 0) * rhs (Sum.inl 0) 0 +
        blk⁻¹ (Sum.inl 0) (Sum.inr 0) * rhs (Sum.inr 0) 0) = _
      rw [hinv]; simp [blkInv, rhs, gareCoupledRHS_def, A₁, B₁, C₁, diagMat2, Matrix.mul_apply]
      simp only [div_eq_mul_inv]; ring
    · simp only [gareGain1_def, gareGainPair_def, toRows₁, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      change -(blk⁻¹ (Sum.inl 0) (Sum.inl 0) * rhs (Sum.inl 0) 1 +
        blk⁻¹ (Sum.inl 0) (Sum.inr 0) * rhs (Sum.inr 0) 1) = _
      rw [hinv]; simp [blkInv, rhs, gareCoupledRHS_def, A₁, B₁, C₁, diagMat2, Matrix.mul_apply]
  have hK₂ : gareGain2 A₁ 0 B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2) =
      Matrix.of fun _ j ↦ if j = 0 then s.2.2.1 * s.2.1 / det else 0 := by
    ext i j; rcases fin1_eq i with rfl; rcases fin2_eq j with rfl | rfl
    · simp only [gareGain2_def, gareGainPair_def, toRows₂, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      change -(blk⁻¹ (Sum.inr 0) (Sum.inl 0) * rhs (Sum.inl 0) 0 +
        blk⁻¹ (Sum.inr 0) (Sum.inr 0) * rhs (Sum.inr 0) 0) = _
      rw [hinv]; simp [blkInv, rhs, gareCoupledRHS_def, A₁, B₁, C₁, diagMat2, Matrix.mul_apply]
      simp only [div_eq_mul_inv]; ring
    · simp only [gareGain2_def, gareGainPair_def, toRows₂, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one]
      change -(blk⁻¹ (Sum.inr 0) (Sum.inl 0) * rhs (Sum.inl 0) 1 +
        blk⁻¹ (Sum.inr 0) (Sum.inr 0) * rhs (Sum.inr 0) 1) = _
      rw [hinv]; simp [blkInv, rhs, gareCoupledRHS_def, A₁, B₁, C₁, diagMat2, Matrix.mul_apply]
  -- Step 3: Evaluate both components of the coupled Riccati step entrywise.
  let K₁ := gareGain1 A₁ 0 B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)
  let K₂ := gareGain2 A₁ 0 B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)
  rw [stochH2HInftyStep_def]
  change (stochClosedLoopOp A₁ 0 B₁ C₁ 0 (diagMat2 s.1 s.2.1) K₁ K₂ - 1 -
      K₂ᵀ * K₂ + (4 ^ 2) • (K₁ᵀ * K₁),
    stochClosedLoopOp A₁ 0 B₁ C₁ 0 (diagMat2 s.2.2.1 s.2.2.2) K₁ K₂ + 1 + K₂ᵀ * K₂) = _
  dsimp only [K₁, K₂]
  rw [hK₁, hK₂]
  ext1
  · ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply_eq, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, A₁, B₁, C₁, d₁, d₂, det]
      norm_num; simp only [div_eq_mul_inv]; ring
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]
  · ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · simp only [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, A₁, B₁, C₁, d₁, d₂, det]
      norm_num; simp only [div_eq_mul_inv]; ring
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]
    · simp [nxt, diagRecStep, diagMat2, stochClosedLoopOp_def, Matrix.mul_apply, A₁, B₁, C₁]

private lemma isWellDefinedCoupledGARE_diagMat2 (s : ℝ × ℝ × ℝ × ℝ)
    (hd₁ : 0 < 16 + s.1 + s.2.1) (hd₂ : 0 < 1 + s.2.2.1)
    (hdet : (16 + s.1 + s.2.1) * (1 + s.2.2.1) - s.1 * s.2.2.1 ≠ 0) :
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    IsWellDefinedCoupledGARE B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2) := by
  intro B₁ C₁
  refine ⟨?_, ?_, ?_⟩
  · rw [posDef_fin1_iff]
    simp only [gareDelta1_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      diagMat2, C₁, Matrix.of_apply]
    norm_num; linarith
  · rw [posDef_fin1_iff]
    simp only [gareDelta2_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, diagMat2, B₁, Matrix.of_apply]
    norm_num; linarith
  · have hdet_eq : (gareCoupledBlock B₁ C₁ 0 4
        (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)).det =
        (16 + s.1 + s.2.1) * (1 + s.2.2.1) - s.1 * s.2.2.1 := by
      rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (gareCoupledBlock B₁ C₁ 0 4 (diagMat2 s.1 s.2.1) (diagMat2 s.2.2.1 s.2.2.2)),
        Matrix.det_fin_two]
      have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
      have hs1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, gareCoupledBlock_def,
        gareDelta1_def, gareDelta2_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, diagMat2, B₁, C₁, Matrix.of_apply]
      simp only [Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    rw [hdet_eq]
    exact Ne.isUnit hdet

/-- **Non-monotonicity of coupled GARE iterates in dimension 2**: on a $2 \times 2$ exactly
observable, $H_\infty$-feasible SDLTI system, the coupled recursion is well-defined up to
step `i + 1` yet $P_2^{(i)}$ is not Loewner-monotone ($P_2^{(4)} - P_2^{(3)} \not\ge 0$). -/
theorem not_monotone_snd_coupled_gare_iter :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (B₁ C₁ C₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      0 < γ ∧ IsExactObservable A₁ A₂ C ∧
      (∃ K₂ : Matrix (Fin 1) (Fin 2) ℝ,
        IsAdmissibleCtrl A₁ A₂ B₁ K₂ ∧ PerturbationNormLt A₁ A₂ B₁ C₁ C₂ C K₂ γ) ∧
      ∃ i : ℕ,
        (∀ j ≤ i + 1, IsWellDefinedCoupledGARE B₁ C₁ C₂ γ
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ j).1
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ j).2) ∧
        ¬ ((stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ (i + 1)).2 -
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) γ i).2).PosSemidef := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨A₁, 0, B₁, C₁, 0, 1, 4, by norm_num, ?_, ?_, 3, ?_⟩
  -- Step 1: Verify exact observability from C = I₂.
  · exact isExactObservable_of_posDef_transpose_mul_self A₁ 0 (by simpa using PosDef.one)
  -- Step 2: Certify admissibility (nilpotent A₁) and BRL H∞ bound η = 7/2 < 4 at K₂ = 0.
  · refine ⟨0, ?_, ?_⟩
    · rw [isAdmissibleCtrl_iff]; intro x₀
      have hA2 : A₁ * A₁ = 0 := by
        ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
          simp [A₁, Matrix.mul_apply]
      rw [show A₁ + B₁ * (0 : Matrix (Fin 1) (Fin 2) ℝ) = A₁ by simp]
      have hev : ∀ k ≥ 2, x₀ ⬝ᵥ ((stochLyapunovMap A₁ 0)^[k] 1 *ᵥ x₀) = 0 := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        have hstep2 : (stochLyapunovMap A₁ 0)^[2] (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
            stochLyapunovMap_def, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
            add_zero, Matrix.mul_one]
          rw [Matrix.mul_assoc A₁ᵀ (A₁ᵀ * A₁) A₁, Matrix.mul_assoc A₁ᵀ A₁ A₁, hA2,
            Matrix.mul_zero, Matrix.mul_zero]
        have hm : (stochLyapunovMap A₁ 0)^[m + 2] (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
          rw [Function.iterate_add_apply, hstep2]; clear hk
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, stochLyapunovMap_zero]
        rw [hm, Matrix.zero_mulVec, dotProduct_zero]
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ (hev k hk).symm⟩)
    · let Pbrl : Matrix (Fin 2) (Fin 2) ℝ := diagMat2 4 2
      refine perturbationNormLt_of_brl A₁ 0 B₁ C₁ 0 1 0 4 (7 / 2) (by norm_num) (by norm_num)
        Pbrl (posSemidef_diagMat2 (by norm_num) (by norm_num)) fun x v ↦ ?_
      have hsq :
          ((7 / 2 : ℝ) ^ 2 * (v ⬝ᵥ v) + x ⬝ᵥ (Pbrl *ᵥ x) -
            (((A₁ + B₁ * (0 : Matrix (Fin 1) (Fin 2) ℝ)) *ᵥ x + C₁ *ᵥ v) ⬝ᵥ
              (Pbrl *ᵥ ((A₁ + B₁ * (0 : Matrix (Fin 1) (Fin 2) ℝ)) *ᵥ x + C₁ *ᵥ v)) +
              ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x + (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ v) ⬝ᵥ
              (Pbrl *ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x +
                (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ v)))) -
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) +
              ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x) ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x)) =
          (x 0 - 2 * v 0) ^ 2 + (x 1) ^ 2 + (9 / 4 : ℝ) * (v 0) ^ 2 := by
        simp [Pbrl, diagMat2, A₁, B₁, C₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hnn : 0 ≤ (x 0 - 2 * v 0) ^ 2 + (x 1) ^ 2 + (9 / 4 : ℝ) * (v 0) ^ 2 := by positivity
      linarith
  -- Step 3: Track the diagonal 2x2 recursion to step 4, prove well-definedness, and check (0,0).
  · rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 by simp]
    have hstep_rec : ∀ k : ℕ,
        (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).1 =
          diagMat2 (diagRecSeq k).1 (diagRecSeq k).2.1 ∧
        (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).2 =
          diagMat2 (diagRecSeq k).2.2.1 (diagRecSeq k).2.2.2 →
        (16 + (diagRecSeq k).1 + (diagRecSeq k).2.1) * (1 + (diagRecSeq k).2.2.1) -
          (diagRecSeq k).1 * (diagRecSeq k).2.2.1 ≠ 0 →
        (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 (k + 1)).1 =
          diagMat2 (diagRecSeq (k + 1)).1 (diagRecSeq (k + 1)).2.1 ∧
        (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 (k + 1)).2 =
          diagMat2 (diagRecSeq (k + 1)).2.2.1 (diagRecSeq (k + 1)).2.2.2 := by
      intro k hk hdet
      change (stochH2HInftyStep A₁ 0 B₁ C₁ 0 1 4
          (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).1
          (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).2).1 = _ ∧
        (stochH2HInftyStep A₁ 0 B₁ C₁ 0 1 4
          (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).1
          (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 k).2).2 = _
      rw [hk.1, hk.2, stochH2HInftyStep_diagMat2 (diagRecSeq k) hdet]; exact ⟨rfl, rfl⟩
    have hs0 : (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 0).1 =
          diagMat2 (diagRecSeq 0).1 (diagRecSeq 0).2.1 ∧
        (stochH2HInftyIter A₁ 0 B₁ C₁ 0 1 4 0).2 =
          diagMat2 (diagRecSeq 0).2.2.1 (diagRecSeq 0).2.2.2 := by
      constructor <;>
      · ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
          simp [diagRecSeq, diagMat2]
    have hs1 := hstep_rec 0 hs0 (by norm_num [diagRecSeq])
    have hs2 := hstep_rec 1 hs1 (by norm_num [diagRecSeq, diagRecStep])
    have hs3 := hstep_rec 2 hs2 (by norm_num [diagRecSeq, diagRecStep])
    have hs4 := hstep_rec 3 hs3 (by norm_num [diagRecSeq, diagRecStep])
    refine ⟨?_, ?_⟩
    · intro j hj
      interval_cases j
      · rw [hs0.1, hs0.2]
        exact isWellDefinedCoupledGARE_diagMat2 (diagRecSeq 0)
          (by norm_num [diagRecSeq]) (by norm_num [diagRecSeq]) (by norm_num [diagRecSeq])
      · rw [hs1.1, hs1.2]
        exact isWellDefinedCoupledGARE_diagMat2 (diagRecSeq 1)
          (by norm_num [diagRecSeq, diagRecStep]) (by norm_num [diagRecSeq, diagRecStep])
          (by norm_num [diagRecSeq, diagRecStep])
      · rw [hs2.1, hs2.2]
        exact isWellDefinedCoupledGARE_diagMat2 (diagRecSeq 2)
          (by norm_num [diagRecSeq, diagRecStep]) (by norm_num [diagRecSeq, diagRecStep])
          (by norm_num [diagRecSeq, diagRecStep])
      · rw [hs3.1, hs3.2]
        exact isWellDefinedCoupledGARE_diagMat2 (diagRecSeq 3)
          (by norm_num [diagRecSeq, diagRecStep]) (by norm_num [diagRecSeq, diagRecStep])
          (by norm_num [diagRecSeq, diagRecStep])
      · rw [hs4.1, hs4.2]
        exact isWellDefinedCoupledGARE_diagMat2 (diagRecSeq 4)
          (by norm_num [diagRecSeq, diagRecStep]) (by norm_num [diagRecSeq, diagRecStep])
          (by norm_num [diagRecSeq, diagRecStep])
    · intro hpsd
      have hq := posSemidef_quad_nonneg hpsd (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      rw [hs4.2, hs3.2] at hq
      have hneg : (fun i : Fin 2 ↦ (if i = 0 then (1 : ℝ) else 0)) ⬝ᵥ
          ((diagMat2 (diagRecSeq 4).2.2.1 (diagRecSeq 4).2.2.2 -
            diagMat2 (diagRecSeq 3).2.2.1 (diagRecSeq 3).2.2.2) *ᵥ
            fun i : Fin 2 ↦ if i = 0 then 1 else 0) < 0 := by
        simp only [diagMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        norm_num [diagRecSeq, diagRecStep]
      linarith

end NonExistenceAndSharpness

end PaperLib.Matrix
