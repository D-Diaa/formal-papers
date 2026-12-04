module

public import PaperLib.Optimization.FirstOrder.StripeProjection.ResesopKaczmarz

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Benchmark and Hypothesis-Sharpness Witnesses for RESESOP-Kaczmarz

Concrete finite-dimensional benchmark evaluations and hypothesis-sharpness counterexamples for the
RESESOP-Kaczmarz algorithm developed in
`PaperLib.Optimization.FirstOrder.StripeProjection.ResesopKaczmarz`, including finite-dimensional
verification examples on `EuclideanSpace ℝ (Fin 2)` for orthant-constrained two-subproblem
convergence and non-termination at the critical threshold `τ = 1`.

## Main declarations

* `PaperLib.Optimization.exists_not_mem_resesopStripe_of_norm_gt_rho`: 1D sharpness
  counterexample proving that universal stripe containment `cStar ∈ resesopStripe` fails whenever
  `ρ < ‖cStar‖` is violated.

## References

* F. Schöpfer and T. Schuster, *Fast regularizing sequential subspace optimization in Banach
  spaces*, Inverse Problems 25 (2009), 015013.
* S. Agmon, *The relaxation method for linear inequalities*, Canad. J. Math. 6 (1954), 382–392.
* T. S. Motzkin and I. J. Schoenberg, *The relaxation method for linear inequalities*, Canad. J.
  Math. 6 (1954), 393–404.
-/

public section

noncomputable section

open PaperLib.InnerProductSpace
open scoped InnerProductSpace

namespace PaperLib.Optimization

section Witnesses

private lemma inner_euc2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪!₂[a₁, b₁], !₂[a₂, b₂]⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma norm_sq_euc2 (a b : ℝ) : ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc2]
  ring

private lemma innerSL_euc2_apply (u : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    (innerSL ℝ u) x = u 0 * x 0 + u 1 * x 1 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

private lemma adjoint_innerSL_apply_real (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (innerSL ℝ u).adjoint r = r • u := by
  rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]

/-- **Orthant-constrained two-subproblem benchmark witness**: on `EuclideanSpace ℝ (Fin 2)` with
`K = posOrthant 2`, `Nτ = 2`, `A₀(x₁, x₂) = x₁`, `A₁(x₁, x₂) = x₂`, `v = (1, 0)`,
`vδ = (1, -1/4)`, `δ = (1/4, 1/4)`, `η = (0, 0)`, `ρ = 1`, `τ = 2`, `J n = {n}`, and
`c₀ = (3, -2)`, step `0` yields `c~_{(0)} = (5/4, -2)` and `c_{(1)} = (5/4, 0) ∈ posOrthant 2`,
after which all iterates `n ≥ 1` remain stationary at `(5/4, 0)`. -/
private theorem resesopIter_orthant_fin_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let A : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun i ↦ if i = 0 then innerSL ℝ e₀ else innerSL ℝ e₁
    let v : Fin 2 → ℝ := ![1, 0]
    let vδ : Fin 2 → ℝ := ![1, -(1 / 4 : ℝ)]
    let η : Fin 2 → ℝ := ![0, 0]
    let δ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let cStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, -2]
    let c := resesopIter A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀
    let cTilde := resesopTilde A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀
    (cStar ∈ posOrthant 2 ∧ ‖cStar‖ ≤ 1 ∧ (∀ i, A i cStar = v i) ∧
        (∀ i, ‖v i - vδ i‖ ≤ δ i)) ∧
      cTilde 0 = !₂[5 / 4, -2] ∧
      ∀ n ≥ 1, c n = !₂[5 / 4, 0] ∧ c n ∈ posOrthant 2 := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let A : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun i ↦ if i = 0 then innerSL ℝ e₀ else innerSL ℝ e₁
  let v : Fin 2 → ℝ := ![1, 0]
  let vδ : Fin 2 → ℝ := ![1, -(1 / 4 : ℝ)]
  let η : Fin 2 → ℝ := ![0, 0]
  let δ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  set cStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set c₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, -2]
  set c := resesopIter A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀
  set cTilde := resesopTilde A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀
  have hcStar_mem : cStar ∈ posOrthant 2 := by
    intro k
    fin_cases k <;> simp [cStar]
  have hcStar_norm : ‖cStar‖ ≤ 1 := by
    have hsq : ‖cStar‖ ^ 2 = 1 := by
      dsimp only [cStar]
      rw [norm_sq_euc2]
      norm_num
    nlinarith [norm_nonneg cStar]
  have hcStar_sol : ∀ i, A i cStar = v i := by
    intro i
    fin_cases i
    · change (innerSL ℝ e₀) cStar = 1
      rw [innerSL_euc2_apply]
      simp [e₀, cStar]
    · change (innerSL ℝ e₁) cStar = 0
      rw [innerSL_euc2_apply]
      simp [e₁, cStar]
  have hv_bound : ∀ i, ‖v i - vδ i‖ ≤ δ i := by
    intro i
    fin_cases i <;> simp [v, vδ, δ]
  have hmod0 : resesopModIdx 2 0 = 0 := rfl
  have hr0 : A 0 (c 0) - vδ 0 = 2 := by
    have hc0 : c 0 = c₀ := rfl
    rw [hc0]
    change (innerSL ℝ e₀) c₀ - 1 = 2
    rw [innerSL_euc2_apply]
    simp [e₀, c₀]
    norm_num
  have hact0 : 2 * (η (resesopModIdx 2 0) * 1 + δ (resesopModIdx 2 0)) <
      ‖A (resesopModIdx 2 0) (c 0) - vδ (resesopModIdx 2 0)‖ := by
    rw [hmod0, hr0]
    simp only [η, δ, Matrix.cons_val_zero, Real.norm_eq_abs]
    norm_num
  have hdir0 : resesopDir (A (resesopModIdx 2 0)) (vδ (resesopModIdx 2 0)) (c 0) =
      !₂[2, 0] := by
    rw [hmod0, resesopDir_def, hr0]
    change (innerSL ℝ e₀).adjoint (2 : ℝ) = !₂[2, 0]
    rw [adjoint_innerSL_apply_real]
    ext k
    fin_cases k <;> simp [e₀]
  have hdir0_ne : resesopDir (A (resesopModIdx 2 0)) (vδ (resesopModIdx 2 0)) (c 0) ≠ 0 := by
    rw [hdir0]
    intro h
    have h0 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h]; rfl
    simp at h0
  have htilde0 : cTilde 0 = !₂[5 / 4, -2] := by
    have hform := resesopTilde_singleton_eq A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀
      (n := 0) rfl (by norm_num) (by rw [hmod0]; simp [η, δ]) hact0 hdir0_ne
    dsimp only at hform
    rw [hmod0, hr0] at hform
    have hdir0' : resesopDir (A 0) (vδ 0) (c 0) = !₂[2, 0] := hdir0
    have hnorm_dir0 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
      rw [norm_sq_euc2]
      norm_num
    rw [show cTilde 0 = resesopTilde A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀ 0 from rfl,
      hform, hdir0', hnorm_dir0]
    change c₀ - (‖(2 : ℝ)‖ * (‖(2 : ℝ)‖ - (η 0 * 1 + δ 0)) / 4) • !₂[2, 0] = !₂[5 / 4, -2]
    ext k
    fin_cases k
    · simp [c₀, η, δ]
      norm_num
    · simp [c₀, η, δ]
  have hc1 : c 1 = !₂[5 / 4, 0] := by
    rw [show c 1 = PaperLib.NormedSpace.generalizedProj (posOrthant 2) (cTilde 0) from
      resesopIter_succ A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀ 0]
    rw [← posPart_eq_generalizedProj, htilde0]
    ext k
    fin_cases k
    · simp [posPart_apply]
      norm_num
    · simp [posPart_apply]
  have hmem1 : (!₂[5 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ posOrthant 2 := by
    intro k
    fin_cases k <;> simp
    norm_num
  have hstat : ∀ d : ℕ, c (1 + d) = !₂[5 / 4, 0] := by
    intro d
    induction d with
    | zero => simpa using hc1
    | succ d ih =>
      have hinact : ‖A (resesopModIdx 2 (1 + d)) (c (1 + d)) -
          vδ (resesopModIdx 2 (1 + d))‖ ≤
          2 * (η (resesopModIdx 2 (1 + d)) * 1 + δ (resesopModIdx 2 (1 + d))) := by
        rw [ih]
        obtain ⟨k, hk⟩ : ∃ k : Fin 2, resesopModIdx 2 (1 + d) = k := ⟨_, rfl⟩
        rw [hk]
        fin_cases k
        · change ‖(innerSL ℝ e₀) !₂[5 / 4, 0] - vδ 0‖ ≤ 2 * (η 0 * 1 + δ 0)
          rw [innerSL_euc2_apply]
          simp [e₀, vδ, η, δ]
          norm_num
        · change ‖(innerSL ℝ e₁) !₂[5 / 4, 0] - vδ 1‖ ≤ 2 * (η 1 * 1 + δ 1)
          rw [innerSL_euc2_apply]
          simp [e₁, vδ, η, δ]
      have htilde : cTilde (1 + d) = c (1 + d) :=
        resesopTilde_eq_of_inactive A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀ hinact
      rw [← Nat.add_assoc, show c (1 + d + 1) =
        PaperLib.NormedSpace.generalizedProj (posOrthant 2) (cTilde (1 + d)) from
          resesopIter_succ A vδ η δ 1 2 (posOrthant 2) (fun n ↦ {n}) c₀ (1 + d)]
      rw [htilde, ih, PaperLib.NormedSpace.generalizedProj_eq_self hmem1]
  refine ⟨⟨hcStar_mem, hcStar_norm, hcStar_sol, hv_bound⟩, htilde0, fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨hstat d, by rw [hstat d]; exact hmem1⟩

/-- **Sharpness of `1 < τ`**: at the critical threshold `τ = 1`, on `EuclideanSpace ℝ (Fin 2)` with
`K = Set.univ`, `A₀(x₁, x₂) = x₁`, `A₁(x₁, x₂) = (-3/5) x₁ + (4/5) x₂`, `v = (0, 0)`,
`vδ = (1, 1)`, `η = (0, 0)`, `δ = (1, 1)`, `ρ = 0`, `J n = {n}`, and `c₀ = (0, -1)`, every step
`n ≥ 1` remains strictly active (`1 < ‖r_n‖`) and the iteration fails to terminate in finitely many
steps. -/
private theorem resesopIter_not_terminate_tau_one_witness :
    let a₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let a₁ : EuclideanSpace ℝ (Fin 2) := !₂[-(3 / 5 : ℝ), 4 / 5]
    let A : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun i ↦ if i = 0 then innerSL ℝ a₀ else innerSL ℝ a₁
    let vδ : Fin 2 → ℝ := ![1, 1]
    let η : Fin 2 → ℝ := ![0, 0]
    let δ : Fin 2 → ℝ := ![1, 1]
    let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let c := resesopIter A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀
    (∀ k : ℕ,
      c (2 * k + 1) = !₂[0, -((9 / 25 : ℝ) ^ k)] ∧
      c (2 * k + 2) = !₂[-(12 / 25 : ℝ) * (9 / 25 : ℝ) ^ k, -((9 / 25 : ℝ) ^ (k + 1))]) ∧
      (∀ n ≥ 1, 1 < ‖A (resesopModIdx 2 n) (c n) - vδ (resesopModIdx 2 n)‖) ∧
      ¬ ∃ nStar : ℕ, ∀ n ≥ nStar, c n = c nStar := by
  dsimp only
  set a₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set a₁ : EuclideanSpace ℝ (Fin 2) := !₂[-(3 / 5 : ℝ), 4 / 5]
  let A : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun i ↦ if i = 0 then innerSL ℝ a₀ else innerSL ℝ a₁
  let vδ : Fin 2 → ℝ := ![1, 1]
  let η : Fin 2 → ℝ := ![0, 0]
  let δ : Fin 2 → ℝ := ![1, 1]
  set c₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  set c := resesopIter A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀
  have hmod_even : ∀ m : ℕ, resesopModIdx 2 (2 * m) = 0 := fun m ↦ by
    ext
    simp [resesopModIdx_val]
  have hmod_odd : ∀ m : ℕ, resesopModIdx 2 (2 * m + 1) = 1 := fun m ↦ by
    ext
    simp [resesopModIdx_val]
  have ha₀_norm : ‖a₀‖ ^ 2 = 1 := by
    dsimp only [a₀]
    rw [norm_sq_euc2]
    norm_num
  have ha₁_norm : ‖a₁‖ ^ 2 = 1 := by
    dsimp only [a₁]
    rw [norm_sq_euc2]
    norm_num
  have hc_succ : ∀ n, c (n + 1) = resesopTilde A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ n :=
    fun n ↦ (resesopIter_succ A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ n).trans
      (PaperLib.NormedSpace.generalizedProj_eq_self (Set.mem_univ _))
  have hstep0 : c 1 = !₂[0, -1] := by
    have hr0 : ‖A (resesopModIdx 2 0) (c 0) - vδ (resesopModIdx 2 0)‖ ≤
        1 * (η (resesopModIdx 2 0) * 0 + δ (resesopModIdx 2 0)) := by
      have h0 : resesopModIdx 2 0 = 0 := rfl
      rw [h0]
      have hc0 : c 0 = c₀ := rfl
      rw [hc0]
      change ‖(innerSL ℝ a₀) c₀ - 1‖ ≤ 1 * (0 * 0 + 1)
      rw [innerSL_euc2_apply]
      simp [a₀, c₀]
    have htilde0 := resesopTilde_eq_of_inactive A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ hr0
    rw [hc_succ 0, htilde0]
    rfl
  have hpair : ∀ k : ℕ,
      c (2 * k + 1) = !₂[0, -((9 / 25 : ℝ) ^ k)] ∧
      c (2 * k + 2) = !₂[-(12 / 25 : ℝ) * (9 / 25 : ℝ) ^ k, -((9 / 25 : ℝ) ^ (k + 1))] := by
    intro k
    induction k with
    | zero =>
      have hc1 : c (2 * 0 + 1) = !₂[0, -((9 / 25 : ℝ) ^ 0)] := by
        simpa using hstep0
      refine ⟨hc1, ?_⟩
      have hmod1 : resesopModIdx 2 1 = 1 := hmod_odd 0
      have hr1 : A 1 (c 1) - vδ 1 = -(9 / 5 : ℝ) := by
        rw [hstep0]
        change (innerSL ℝ a₁) !₂[0, -1] - 1 = -(9 / 5 : ℝ)
        rw [innerSL_euc2_apply]
        simp [a₁]
        norm_num
      have hact1 : 1 * (η (resesopModIdx 2 1) * 0 + δ (resesopModIdx 2 1)) <
          ‖A (resesopModIdx 2 1) (c 1) - vδ (resesopModIdx 2 1)‖ := by
        rw [hmod1, hr1]
        simp only [η, δ, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
        norm_num
      have hdir1 : resesopDir (A (resesopModIdx 2 1)) (vδ (resesopModIdx 2 1)) (c 1) =
          (-(9 / 5 : ℝ)) • a₁ := by
        rw [hmod1, resesopDir_def, hr1]
        change (innerSL ℝ a₁).adjoint (-(9 / 5 : ℝ)) = (-(9 / 5 : ℝ)) • a₁
        exact adjoint_innerSL_apply_real a₁ _
      have hdir1_ne : resesopDir (A (resesopModIdx 2 1)) (vδ (resesopModIdx 2 1)) (c 1) ≠ 0 := by
        rw [hdir1]
        intro h
        rcases smul_eq_zero.mp h with h0 | ha0_zero
        · norm_num at h0
        · rw [ha0_zero, norm_zero, zero_pow two_ne_zero] at ha₁_norm
          norm_num at ha₁_norm
      have hform := resesopTilde_singleton_eq A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀
        (n := 1) rfl le_rfl (by rw [hmod1]; simp [η, δ]) hact1 hdir1_ne
      dsimp only at hform
      rw [hmod1] at hform hdir1
      rw [hr1] at hform
      have hnorm_dir1 : ‖(-(9 / 5 : ℝ)) • a₁‖ ^ 2 = (-(9 / 5 : ℝ)) ^ 2 := by
        rw [norm_smul, mul_pow, ha₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
      rw [show (2 * 0 + 2 : ℕ) = 1 + 1 from rfl, hc_succ 1, hform, hdir1, hnorm_dir1,
        show resesopIter A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ 1 = c 1 from rfl, hstep0]
      ext j
      fin_cases j
      · simp [a₁, η, δ]
        norm_num
      · simp [a₁, η, δ]
        norm_num
    | succ k ih =>
      set y : ℝ := (9 / 25 : ℝ) ^ k
      have hy_pos : 0 < y := pow_pos (by norm_num) k
      have hprev2 : c (2 * k + 2) = !₂[-(12 / 25 : ℝ) * y, -((9 / 25 : ℝ) * y)] := by
        simpa [y, pow_succ'] using ih.2
      have hc_next1 : c (2 * (k + 1) + 1) = !₂[0, -((9 / 25 : ℝ) ^ (k + 1))] := by
        have hidx : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
        have hmod : resesopModIdx 2 (2 * k + 2) = 0 := by
          simpa [Nat.mul_add] using hmod_even (k + 1)
        have hr : A 0 (c (2 * k + 2)) - vδ 0 = -(12 / 25 : ℝ) * y - 1 := by
          rw [hprev2]
          change (innerSL ℝ a₀) !₂[-(12 / 25 : ℝ) * y, -((9 / 25 : ℝ) * y)] - 1 =
            -(12 / 25 : ℝ) * y - 1
          rw [innerSL_euc2_apply]
          simp [a₀]
        set r := -(12 / 25 : ℝ) * y - 1
        have hr_neg : r < -1 := by
          dsimp only [r]
          linarith
        have hr_abs : ‖r‖ = -r := by
          rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
        have hact : 1 * (η (resesopModIdx 2 (2 * k + 2)) * 0 + δ (resesopModIdx 2 (2 * k + 2))) <
            ‖A (resesopModIdx 2 (2 * k + 2)) (c (2 * k + 2)) -
              vδ (resesopModIdx 2 (2 * k + 2))‖ := by
          rw [hmod, hr]
          change 1 * (0 * 0 + 1) < ‖r‖
          rw [hr_abs]
          linarith
        have hdir : resesopDir (A (resesopModIdx 2 (2 * k + 2)))
            (vδ (resesopModIdx 2 (2 * k + 2))) (c (2 * k + 2)) = r • a₀ := by
          rw [hmod, resesopDir_def, hr]
          change (innerSL ℝ a₀).adjoint r = r • a₀
          exact adjoint_innerSL_apply_real a₀ r
        have hdir_ne : resesopDir (A (resesopModIdx 2 (2 * k + 2)))
            (vδ (resesopModIdx 2 (2 * k + 2))) (c (2 * k + 2)) ≠ 0 := by
          rw [hdir]
          intro h
          rcases smul_eq_zero.mp h with hr0 | ha0z
          · linarith
          · rw [ha0z, norm_zero, zero_pow two_ne_zero] at ha₀_norm
            norm_num at ha₀_norm
        have hform := resesopTilde_singleton_eq A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀
          (n := 2 * k + 2) rfl le_rfl (by rw [hmod]; simp [η, δ]) hact hdir_ne
        dsimp only at hform
        rw [hmod] at hform hdir
        rw [hr] at hform
        have hnorm_dir : ‖r • a₀‖ ^ 2 = r ^ 2 := by
          rw [norm_smul, mul_pow, ha₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
        have hcoeff : ‖r‖ * (‖r‖ - (η 0 * 0 + δ 0)) / r ^ 2 * r = r + 1 := by
          have hr_ne : r ≠ 0 := by linarith
          have hηδ : η 0 * 0 + δ 0 = 1 := by simp [η, δ]
          rw [hηδ, hr_abs]
          field_simp
          ring
        rw [hidx, hc_succ (2 * k + 2), hform, hdir, hnorm_dir, smul_smul, hcoeff,
          show resesopIter A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ (2 * k + 2) = c (2 * k + 2)
            from rfl, hprev2]
        ext j
        fin_cases j
        · simp [a₀, r]
        · simp [a₀, r, pow_succ']
          ring
      refine ⟨hc_next1, ?_⟩
      set y₁ : ℝ := (9 / 25 : ℝ) ^ (k + 1)
      have hy₁_pos : 0 < y₁ := pow_pos (by norm_num) (k + 1)
      have hidx2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by ring
      have hmod2 : resesopModIdx 2 (2 * (k + 1) + 1) = 1 := hmod_odd (k + 1)
      have hr2 : A 1 (c (2 * (k + 1) + 1)) - vδ 1 = -(4 / 5 : ℝ) * y₁ - 1 := by
        rw [hc_next1]
        change (innerSL ℝ a₁) !₂[0, -y₁] - 1 = -(4 / 5 : ℝ) * y₁ - 1
        rw [innerSL_euc2_apply]
        simp only [a₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      set r₂ := -(4 / 5 : ℝ) * y₁ - 1
      have hr2_neg : r₂ < -1 := by
        dsimp only [r₂]
        linarith
      have hr2_abs : ‖r₂‖ = -r₂ := by
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
      have hact2 : 1 * (η (resesopModIdx 2 (2 * (k + 1) + 1)) * 0 +
            δ (resesopModIdx 2 (2 * (k + 1) + 1))) <
          ‖A (resesopModIdx 2 (2 * (k + 1) + 1)) (c (2 * (k + 1) + 1)) -
            vδ (resesopModIdx 2 (2 * (k + 1) + 1))‖ := by
        rw [hmod2, hr2]
        change 1 * (0 * 0 + 1) < ‖r₂‖
        rw [hr2_abs]
        linarith
      have hdir2 : resesopDir (A (resesopModIdx 2 (2 * (k + 1) + 1)))
          (vδ (resesopModIdx 2 (2 * (k + 1) + 1))) (c (2 * (k + 1) + 1)) = r₂ • a₁ := by
        rw [hmod2, resesopDir_def, hr2]
        change (innerSL ℝ a₁).adjoint r₂ = r₂ • a₁
        exact adjoint_innerSL_apply_real a₁ r₂
      have hdir2_ne : resesopDir (A (resesopModIdx 2 (2 * (k + 1) + 1)))
          (vδ (resesopModIdx 2 (2 * (k + 1) + 1))) (c (2 * (k + 1) + 1)) ≠ 0 := by
        rw [hdir2]
        intro h
        rcases smul_eq_zero.mp h with hr0 | ha1z
        · linarith
        · rw [ha1z, norm_zero, zero_pow two_ne_zero] at ha₁_norm
          norm_num at ha₁_norm
      have hform2 := resesopTilde_singleton_eq A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀
        (n := 2 * (k + 1) + 1) rfl le_rfl (by rw [hmod2]; simp [η, δ]) hact2 hdir2_ne
      dsimp only at hform2
      rw [hmod2] at hform2 hdir2
      rw [hr2] at hform2
      have hnorm_dir2 : ‖r₂ • a₁‖ ^ 2 = r₂ ^ 2 := by
        rw [norm_smul, mul_pow, ha₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have hcoeff2 : ‖r₂‖ * (‖r₂‖ - (η 1 * 0 + δ 1)) / r₂ ^ 2 * r₂ = r₂ + 1 := by
        have hr_ne : r₂ ≠ 0 := by linarith
        have hηδ : η 1 * 0 + δ 1 = 1 := by simp [η, δ]
        rw [hηδ, hr2_abs]
        field_simp
        ring
      rw [hidx2, hc_succ (2 * (k + 1) + 1), hform2, hdir2, hnorm_dir2, smul_smul, hcoeff2,
        show resesopIter A vδ η δ 0 1 Set.univ (fun n ↦ {n}) c₀ (2 * (k + 1) + 1) =
          c (2 * (k + 1) + 1) from rfl, hc_next1]
      ext j
      fin_cases j
      · simp [a₁, r₂, y₁]
        ring
      · simp [a₁, r₂, y₁, pow_succ']
        ring
  have hact_all : ∀ n ≥ 1, 1 < ‖A (resesopModIdx 2 n) (c n) - vδ (resesopModIdx 2 n)‖ := by
    intro n hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    have hn_eq : n = m + 1 := by omega
    rw [hn_eq]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_eq : k + k + 1 = 2 * k + 1 := by ring
      rw [hk_eq, hmod_odd k, (hpair k).1]
      change 1 < ‖(innerSL ℝ a₁) !₂[0, -((9 / 25 : ℝ) ^ k)] - 1‖
      rw [innerSL_euc2_apply]
      simp only [a₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      have hy_pos : (0 : ℝ) < (9 / 25 : ℝ) ^ k := pow_pos (by norm_num) k
      have hneg : (-(3 / 5 : ℝ)) * 0 + 4 / 5 * -((9 / 25 : ℝ) ^ k) - 1 < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    · have hk_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      have hidx_eq : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hk_eq, hmod_even (k + 1), hidx_eq, (hpair k).2]
      change 1 < ‖(innerSL ℝ a₀) !₂[-(12 / 25 : ℝ) * (9 / 25 : ℝ) ^ k,
        -((9 / 25 : ℝ) ^ (k + 1))] - 1‖
      rw [innerSL_euc2_apply]
      simp only [a₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      have hy_pos : (0 : ℝ) < (9 / 25 : ℝ) ^ k := pow_pos (by norm_num) k
      have hneg : (1 : ℝ) * (-(12 / 25 : ℝ) * (9 / 25 : ℝ) ^ k) +
          0 * -((9 / 25 : ℝ) ^ (k + 1)) - 1 < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
  refine ⟨hpair, hact_all, ?_⟩
  rintro ⟨nStar, hconst⟩
  have h1 : c (2 * nStar + 1) = c nStar := hconst (2 * nStar + 1) (by omega)
  have h2 : c (2 * (nStar + 1) + 1) = c nStar := hconst (2 * (nStar + 1) + 1) (by omega)
  have heq : c (2 * nStar + 1) = c (2 * (nStar + 1) + 1) := h1.trans h2.symm
  rw [(hpair nStar).1, (hpair (nStar + 1)).1] at heq
  have hcoord : -((9 / 25 : ℝ) ^ nStar) = -((9 / 25 : ℝ) ^ (nStar + 1)) := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    simpa using this
  have hy_pos : (0 : ℝ) < (9 / 25 : ℝ) ^ nStar := pow_pos (by norm_num) nStar
  rw [pow_succ'] at hcoord
  linarith

/-- **Sharpness of `‖cStar‖ ≤ ρ`**: there exist `A, Aη : ℝ →L[ℝ] ℝ`, exact solution
`(v, cStar)` with `A cStar = v`, perturbed data `(η, vδ, δ)` with `‖A - Aη‖ ≤ η` and
`‖v - vδ‖ ≤ δ`, radius `ρ < ‖cStar‖`, and initial point `c : ℝ` such that `cStar` fails to belong
to `resesopStripe Aη vδ η δ ρ c`. -/
theorem exists_not_mem_resesopStripe_of_norm_gt_rho :
    ∃ (A Aη : ℝ →L[ℝ] ℝ) (v vδ c cStar : ℝ) (η δ ρ : ℝ),
      0 ≤ η ∧ 0 ≤ δ ∧ 0 ≤ ρ ∧
        A cStar = v ∧ ‖A - Aη‖ ≤ η ∧ ‖v - vδ‖ ≤ δ ∧ ρ < ‖cStar‖ ∧
        cStar ∉ resesopStripe Aη vδ η δ ρ c := by
  let A := ContinuousLinearMap.id ℝ ℝ
  let Aη := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hnorm_A : ‖A - Aη‖ = 1 := by
    have hsub : A - Aη = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [A, Aη]
      ring
    rw [hsub, norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs]
    norm_num
  have hnot_mem : (2 : ℝ) ∉ resesopStripe Aη (2 : ℝ) 1 0 1 (0 : ℝ) := by
    rw [mem_resesopStripe_iff, resesopDir_def, resesopCenter_def, resesopWidth_def]
    have hzero : Aη 0 - 2 = -2 := by simp [Aη]
    have hadj : Aη.adjoint (-2 : ℝ) = -4 := by
      have hinner : ⟪(1 : ℝ), Aη.adjoint (-2 : ℝ)⟫_ℝ = ⟪Aη (1 : ℝ), (-2 : ℝ)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right Aη (1 : ℝ) (-2 : ℝ)
      simp only [Aη, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one] at hinner
      linarith
    rw [hzero, hadj]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
    norm_num
  refine ⟨A, Aη, 2, 2, 0, 2, 1, 0, 1, zero_le_one, le_rfl, zero_le_one, rfl, hnorm_A.le,
    by simp, by norm_num, hnot_mem⟩

end Witnesses

end PaperLib.Optimization
