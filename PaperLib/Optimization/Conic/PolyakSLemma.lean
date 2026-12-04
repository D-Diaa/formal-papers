/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.BrickmanSphere

import TauCeti.Analysis.InnerProductSpace.Positive.Definite

/-!
# Polyak's Two-Constraint Real $\mathcal{S}$-Lemma

In dimension `N ≥ 3`, Brickman's unit-sphere convexity theorem yields Polyak's exact
two-constraint real $\mathcal{S}$-lemma (1998) for homogeneous-plus-constant quadratic forms under
Slater strict feasibility and existence of a positive definite linear combination of the two
constraint operators. All results in this module are proved under standard Lean axioms.

1. **Operator form and Loewner LMI characterization**: for symmetric continuous linear operators
   `A₀, A₁, A₂ : E →L[ℝ] E` on a real inner product space of dimension at least `3`, normalizing a
   positive definite combination `b₁ • A₁ + b₂ • A₂` to the identity exhibits the joint quadratic
   triple range as a convex cone translate in `ℝ³`, and open-cone Hahn--Banach separation proves
   exact equivalence between the two-constraint quadratic implication and nonnegative multiplier
   domination (`Optimization.polyak_sLemma_clm_iff`), together with decoupled Loewner LMI
   splitting (`Optimization.polyak_sLemma_clm_lmi_iff`).
2. **Real symmetric matrix form**: transferring via `Matrix.toEuclideanLin` yields the matrix
   two-constraint $\mathcal{S}$-lemma (`Optimization.polyak_sLemma_iff`) and its positive
   semidefinite LMI equivalence (`Optimization.polyak_sLemma_lmi_iff`).
3. **Non-vacuity and sharpness witnesses**: an indefinite `Fin 3` positive witness
   (`Optimization.exists_polyak_sLemma_witness_fin_three`), a `Fin 2` counterexample showing that
   the two-constraint $\mathcal{S}$-lemma can fail under Slater strict feasibility without a
   positive definite pencil combination (`Optimization.exists_two_quad_sLemma_sharpness_fin_two`),
   and a `Fin 3` counterexample showing necessity of a positive definite pencil combination even
   when `3 ≤ N` and Slater strict feasibility holds
   (`Optimization.exists_polyak_posDef_sharpness_fin_three`).

## Main declarations

- `Optimization.polyak_sLemma_clm_iff`: Polyak's two-constraint real $\mathcal{S}$-lemma for
  symmetric continuous linear operators when `3 ≤ Module.finrank ℝ E`.
- `Optimization.polyak_sLemma_clm_lmi_iff`: decoupled operator LMI characterization
  `A₀ ≤ a₁ • A₁ + a₂ • A₂ ∧ α₀ ≤ a₁ * α₁ + a₂ * α₂` of multiplier domination.
- `Optimization.polyak_sLemma_iff`: Polyak's two-constraint real $\mathcal{S}$-lemma for real
  symmetric `n × n` matrices when `3 ≤ Fintype.card n`.
- `Optimization.polyak_sLemma_lmi_iff`: decoupled `(a₁ • A₁ + a₂ • A₂ - A₀).PosSemidef` LMI
  characterization for real symmetric matrices.
- `Optimization.exists_polyak_sLemma_witness_fin_three`: non-vacuity witness on `Fin 3` with two
  indefinite constraints admitting a positive definite combination.
- `Optimization.exists_two_quad_sLemma_sharpness_fin_two`: `Fin 2` counterexample under Slater
  strict feasibility without a positive definite pencil combination.
- `Optimization.exists_polyak_posDef_sharpness_fin_three`: `Fin 3` sharpness witness showing the
  positive definite pencil hypothesis cannot be omitted.
-/

public section
noncomputable section
open Set
open scoped InnerProductSpace Matrix

namespace Optimization

private lemma convex_cone_of_convex {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K₀ : Set F} (hK₀ : Convex ℝ K₀) (hne : K₀.Nonempty) :
    Convex ℝ {q : F | ∃ r : ℝ, 0 ≤ r ∧ ∃ p ∈ K₀, q = r • p} := by
  rintro _ ⟨r₁, hr₁, p₁, hp₁, rfl⟩ _ ⟨r₂, hr₂, p₂, hp₂, rfl⟩ a b ha hb _
  let s : ℝ := a * r₁ + b * r₂
  rcases eq_or_lt_of_le (by positivity : 0 ≤ s) with hs0 | hspos
  · have ha1 : a * r₁ = 0 := by have := mul_nonneg ha hr₁; have := mul_nonneg hb hr₂; linarith
    have hb2 : b * r₂ = 0 := by linarith
    exact ⟨0, le_rfl, hne.some, hne.some_mem, by
      rw [smul_smul, smul_smul, ha1, hb2, zero_smul, zero_smul, zero_smul, add_zero]⟩
  · refine ⟨s, hspos.le, (a * r₁ / s) • p₁ + (b * r₂ / s) • p₂,
      hK₀ hp₁ hp₂ (div_nonneg (mul_nonneg ha hr₁) hspos.le)
        (div_nonneg (mul_nonneg hb hr₂) hspos.le) (by field_simp [hspos.ne']; rfl), ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hspos.ne', mul_div_cancel₀ _ hspos.ne']

private lemma convex_triple_sphere_of_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    {B₀ B₁ B₂ : E →L[ℝ] E} (hB₀ : (B₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hB₂ : (B₂ : E →ₗ[ℝ] E).IsSymmetric) {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0)
    (hunit : ∀ u : E, ‖u‖ = 1 → b₁ * ⟪u, B₁ u⟫_ℝ + b₂ * ⟪u, B₂ u⟫_ℝ = 1) :
    Convex ℝ ((fun u : E ↦ (⟪u, B₀ u⟫_ℝ, ⟪u, B₁ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ)) '' Metric.sphere 0 1) := by
  let S₀₂ := (fun u : E ↦ (⟪u, B₀ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ)) '' Metric.sphere 0 1
  have hS₀₂ := ContinuousLinearMap.convex_image_sphere_inner_pair hdim hB₀ hB₂
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, -(b₂ / b₁) * p.2, p.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  have hEq : (fun u : E ↦ (⟪u, B₀ u⟫_ℝ, ⟪u, B₁ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ)) '' Metric.sphere 0 1 =
      (fun q : ℝ × ℝ × ℝ ↦ ((0, 1 / b₁, 0) : ℝ × ℝ × ℝ) + q) '' (L '' S₀₂) := by
    ext ⟨y₀, y₁, y₂⟩; constructor
    · rintro ⟨u, hu, heq⟩
      obtain ⟨rfl, rfl, rfl⟩ : ⟪u, B₀ u⟫_ℝ = y₀ ∧ ⟪u, B₁ u⟫_ℝ = y₁ ∧ ⟪u, B₂ u⟫_ℝ = y₂ := by
        simpa [Prod.ext_iff] using heq
      have hlin := hunit u (by simpa using hu)
      refine ⟨L (⟪u, B₀ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ), mem_image_of_mem _ ⟨u, hu, rfl⟩, ?_⟩
      ext <;> dsimp [L]; · simp
      · field_simp [hb₁]; linarith
      · simp
    · rintro ⟨_, ⟨⟨p₀, p₂⟩, ⟨u, hu, hp⟩, rfl⟩, hq⟩
      obtain ⟨rfl, rfl⟩ : ⟪u, B₀ u⟫_ℝ = p₀ ∧ ⟪u, B₂ u⟫_ℝ = p₂ := by simpa [Prod.ext_iff] using hp
      have hlin := hunit u (by simpa using hu)
      refine ⟨u, hu, ?_⟩; rw [← hq]; ext <;> dsimp [L]; · simp
      · field_simp [hb₁]; linarith
      · simp
  rw [hEq]; exact (hS₀₂.linear_image L).translate _

private lemma strongDual_triple_eval (f : StrongDual ℝ (ℝ × ℝ × ℝ)) (u v w : ℝ) :
    f (u, v, w) = f (1, 0, 0) * u + f (0, 1, 0) * v + f (0, 0, 1) * w := by
  have hdec : (u, v, w) = u • (1, 0, 0) + v • (0, 1, 0) + w • (0, 0, 1) := by ext <;> simp
  conv_lhs => rw [hdec]
  simp only [map_add, map_smul, smul_eq_mul]; ring

private lemma hahn_banach_open_triple_coeffs {f : StrongDual ℝ (ℝ × ℝ × ℝ)} {c : ℝ}
    (hfU : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 → p.2.1 < 0 → p.2.2 < 0 → f p < c) :
    f (1, 0, 0) ≤ 0 ∧ 0 ≤ f (0, 1, 0) ∧ 0 ≤ f (0, 0, 1) ∧ 0 ≤ c := by
  let c₀ := f (1, 0, 0); let c₁ := f (0, 1, 0); let c₂ := f (0, 0, 1)
  have hc₀ : c₀ ≤ 0 := by
    by_contra! hp
    have hlt := hfU ((|c| + |c₁| + |c₂| + 1) / c₀, -1, -1) (div_pos (by positivity) hp)
      (by norm_num) (by norm_num)
    rw [strongDual_triple_eval, mul_div_cancel₀ _ hp.ne', mul_neg_one, mul_neg_one] at hlt
    linarith [le_abs_self c, le_abs_self c₁, le_abs_self c₂]
  have hneg_side : ∀ (mkP : ℝ → ℝ × ℝ × ℝ) (ci cj : ℝ),
      (∀ t > 0, 0 < (mkP t).1 ∧ (mkP t).2.1 < 0 ∧ (mkP t).2.2 < 0) →
      (∀ t : ℝ, f (mkP t) = c₀ - cj - ci * t) → 0 ≤ ci := fun mkP ci cj hp hfp ↦ by
    by_contra! hn
    have ht : 0 < (|c| + |c₀| + |cj| + 1) / (-ci) := div_pos (by positivity) (by linarith)
    obtain ⟨h0, h1, h2⟩ := hp _ ht; have hlt := hfU _ h0 h1 h2
    rw [hfp, show c₀ - cj - ci * ((|c| + |c₀| + |cj| + 1) / (-ci)) =
      c₀ - cj + (|c| + |c₀| + |cj| + 1) by field_simp [hn.ne]; ring] at hlt
    linarith [le_abs_self c, neg_abs_le c₀, le_abs_self cj]
  have hc₁ : 0 ≤ c₁ := hneg_side (fun t ↦ (1, -t, -1)) c₁ c₂
    (fun _ ht ↦ ⟨zero_lt_one, neg_lt_zero.mpr ht, by norm_num⟩)
    fun _ ↦ by rw [strongDual_triple_eval]; dsimp [c₀, c₁, c₂]; ring
  have hc₂ : 0 ≤ c₂ := hneg_side (fun t ↦ (1, -1, -t)) c₂ c₁
    (fun _ ht ↦ ⟨zero_lt_one, by norm_num, neg_lt_zero.mpr ht⟩)
    fun _ ↦ by rw [strongDual_triple_eval]; dsimp [c₀, c₁, c₂]; ring
  refine ⟨hc₀, hc₁, hc₂, ?_⟩
  by_contra! hn
  let M := |c₀| + |c₁| + |c₂| + 1; let t := (-c) / (2 * M); have hM : 0 < M := by positivity
  have hlt := hfU (t, -t, -t) (div_pos (by linarith) (by positivity))
    (neg_lt_zero.mpr (div_pos (by linarith) (by positivity)))
    (neg_lt_zero.mpr (div_pos (by linarith) (by positivity)))
  rw [strongDual_triple_eval] at hlt
  have hbd : -(M * t) ≤ c₀ * t + c₁ * -t + c₂ * -t := by
    nlinarith [neg_abs_le c₀, le_abs_self c₁, le_abs_self c₂]
  have hMt : M * t = (-c) / 2 := by dsimp [t]; field_simp [hM.ne']
  linarith

private lemma nonneg_of_forall_quad_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b) : 0 ≤ a := by
  by_contra! ha
  let t := Real.sqrt ((|b| + 1) / (-a)); have hval := h t
  rw [Real.sq_sqrt (div_nonneg (by positivity) (by linarith)),
    show (|b| + 1) / (-a) * a = -(|b| + 1) by field_simp [ha.ne]] at hval
  linarith [le_abs_self b]

private lemma inner_matrix_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Polyak's two-constraint $\mathcal{S}$-lemma (`N ≥ 3`, operator form)**: on a
finite-dimensional real inner product space `E` with `3 ≤ Module.finrank ℝ E`, under Slater strict
feasibility and existence of a positive definite pencil combination `b₁ • A₁ + b₂ • A₂`, the
two-constraint quadratic implication holds if and only if nonnegative multipliers `a₁, a₂ ≥ 0`
exist. -/
theorem polyak_sLemma_clm_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E) {A₀ A₁ A₂ : E →L[ℝ] E}
    (hA₀ : (A₀ : E →ₗ[ℝ] E).IsSymmetric) (hA₁ : (A₁ : E →ₗ[ℝ] E).IsSymmetric)
    (hA₂ : (A₂ : E →ₗ[ℝ] E).IsSymmetric) {α₀ α₁ α₂ : ℝ}
    (hSlater : ∃ x₀ : E, ⟪x₀, A₁ x₀⟫_ℝ + α₁ < 0 ∧ ⟪x₀, A₂ x₀⟫_ℝ + α₂ < 0)
    (hPosDef : ∃ b₁ b₂ : ℝ, ∀ x : E, x ≠ 0 → 0 < ⟪x, (b₁ • A₁ + b₂ • A₂) x⟫_ℝ) :
    (∀ x : E, ⟪x, A₁ x⟫_ℝ + α₁ ≤ 0 → ⟪x, A₂ x⟫_ℝ + α₂ ≤ 0 → ⟪x, A₀ x⟫_ℝ + α₀ ≤ 0) ↔
      ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧
        ∀ x : E, ⟪x, A₀ x⟫_ℝ + α₀ ≤ a₁ * (⟪x, A₁ x⟫_ℝ + α₁) + a₂ * (⟪x, A₂ x⟫_ℝ + α₂) := by
  classical
  refine ⟨fun himp ↦ ?_, fun ⟨a₁, ha₁, a₂, ha₂, hle⟩ x hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨b₁, b₂, hb⟩ := hPosDef; let S := b₁ • A₁ + b₂ • A₂
    have hSsymm : (S : E →ₗ[ℝ] E).IsSymmetric :=
      (hA₁.smul (star_trivial b₁)).add (hA₂.smul (star_trivial b₂))
    obtain ⟨e, he⟩ := TauCeti.exists_continuousLinearEquiv_inner_map_map S hSsymm fun v hv ↦ by
      rw [RCLike.re_to_real, hSsymm.apply_clm v v]; exact hb v hv
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let eCLM : E →L[ℝ] E := (e : E →L[ℝ] E)
    let B₀ := eCLM.adjoint ∘L A₀ ∘L eCLM; let B₁ := eCLM.adjoint ∘L A₁ ∘L eCLM
    let B₂ := eCLM.adjoint ∘L A₂ ∘L eCLM
    have hB_symm : ∀ {A : E →L[ℝ] E}, (A : E →ₗ[ℝ] E).IsSymmetric →
        ((eCLM.adjoint ∘L A ∘L eCLM : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun {A} hA x y ↦ by
      change ⟪eCLM.adjoint (A (eCLM x)), y⟫_ℝ = ⟪x, eCLM.adjoint (A (eCLM y))⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      exact hA (eCLM x) (eCLM y)
    have hB_pair : ∀ x : E, (⟪e x, A₀ (e x)⟫_ℝ, ⟪e x, A₁ (e x)⟫_ℝ, ⟪e x, A₂ (e x)⟫_ℝ) =
        (⟪x, B₀ x⟫_ℝ, ⟪x, B₁ x⟫_ℝ, ⟪x, B₂ x⟫_ℝ) := fun x ↦ by
      simp only [B₀, B₁, B₂, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]; rfl
    have hS_unit : ∀ u : E, ‖u‖ = 1 → b₁ * ⟪u, B₁ u⟫_ℝ + b₂ * ⟪u, B₂ u⟫_ℝ = 1 := fun u hu ↦ by
      have hp1 := congrArg (fun p ↦ p.2.1) (hB_pair u)
      have hp2 := congrArg (fun p ↦ p.2.2) (hB_pair u); dsimp only at hp1 hp2
      rw [← hp1, ← hp2]
      calc b₁ * ⟪e u, A₁ (e u)⟫_ℝ + b₂ * ⟪e u, A₂ (e u)⟫_ℝ
          = ⟪e u, S (e u)⟫_ℝ := by simp [S, inner_add_right, real_inner_smul_right]
        _ = ⟪S (e u), e u⟫_ℝ := (hSsymm.apply_clm (e u) (e u)).symm
        _ = ⟪u, u⟫_ℝ := he u u
        _ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    obtain ⟨x, y, hxy⟩ :=
      (Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ E)).exists_pair_ne
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, v₀ ≠ 0 :=
      if hx : x = 0 then ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩ else ⟨x, hx⟩
    have hb_ne : b₁ ≠ 0 ∨ b₂ ≠ 0 := by
      by_contra! hb0; have h0 := hb v₀ hv₀; simp [hb0.1, hb0.2] at h0
    let u₀ := ‖v₀‖⁻¹ • v₀
    have hu₀ : u₀ ∈ Metric.sphere (0 : E) 1 := by simp [u₀, norm_smul, norm_ne_zero_iff.mpr hv₀]
    let K₀ := (fun u : E ↦ (⟪u, B₀ u⟫_ℝ, ⟪u, B₁ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ)) '' Metric.sphere 0 1
    have hK₀_conv : Convex ℝ K₀ := by
      rcases hb_ne with hb₁ | hb₂
      · exact convex_triple_sphere_of_linear hdim (hB_symm hA₀) (hB_symm hA₂) hb₁ hS_unit
      · let swap23 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
          { toFun := fun p ↦ (p.1, p.2.2, p.2.1)
            map_add' := fun _ _ ↦ by ext <;> simp
            map_smul' := fun _ _ ↦ by ext <;> simp }
        have hconv_sw := convex_triple_sphere_of_linear hdim (B₁ := B₂) (hB_symm hA₀) (hB_symm hA₁)
          (b₂ := b₁) hb₂ fun u hu ↦ by linarith [hS_unit u hu]
        have hK₀_eq : K₀ = swap23 ''
            ((fun u : E ↦ (⟪u, B₀ u⟫_ℝ, ⟪u, B₂ u⟫_ℝ, ⟪u, B₁ u⟫_ℝ)) '' Metric.sphere 0 1) := by
          ext p; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩⟩
        rw [hK₀_eq]; exact hconv_sw.linear_image swap23
    let K₁ := Set.range fun x : E ↦ (⟪x, B₀ x⟫_ℝ, ⟪x, B₁ x⟫_ℝ, ⟪x, B₂ x⟫_ℝ)
    have hK₁_conv : Convex ℝ K₁ := by
      have hK₁_eq : K₁ = {q : ℝ × ℝ × ℝ | ∃ r : ℝ, 0 ≤ r ∧ ∃ p ∈ K₀, q = r • p} := by
        ext q; constructor
        · rintro ⟨x, rfl⟩; by_cases hx : x = 0
          · exact ⟨0, le_rfl, _, ⟨u₀, hu₀, rfl⟩, by simp [hx]⟩
          · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx; let u := ‖x‖⁻¹ • x
            refine ⟨‖x‖ ^ 2, sq_nonneg _, _, ⟨u, by simp [u, norm_smul, hxn.ne'], rfl⟩, ?_⟩
            conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, hxn.ne']]
            ext <;> simp [map_smul, real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
        · rintro ⟨r, hr, _, ⟨u, _, rfl⟩, rfl⟩
          exact ⟨Real.sqrt r • u, by ext <;> simp [map_smul, real_inner_smul_left,
            real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hr]⟩
      exact hK₁_eq ▸ convex_cone_of_convex hK₀_conv ⟨_, mem_image_of_mem _ hu₀⟩
    let K := Set.range fun x : E ↦ (⟪x, A₀ x⟫_ℝ + α₀, ⟪x, A₁ x⟫_ℝ + α₁, ⟪x, A₂ x⟫_ℝ + α₂)
    have hK_conv : Convex ℝ K := by
      have hK_eq : K = (fun p : ℝ × ℝ × ℝ ↦ ((α₀, α₁, α₂) : ℝ × ℝ × ℝ) + p) '' K₁ := by
        ext q; constructor
        · rintro ⟨x, rfl⟩; refine ⟨_, ⟨e.symm x, rfl⟩, ?_⟩; dsimp only
          rw [← hB_pair (e.symm x), ContinuousLinearEquiv.apply_symm_apply]; ext <;> simp [add_comm]
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨e x, ?_⟩; dsimp only; rw [← hB_pair x]
          ext <;> simp [add_comm]
      rw [hK_eq]; exact hK₁_conv.translate _
    let U : Set (ℝ × ℝ × ℝ) := (Set.Ioi 0) ×ˢ ((Set.Iio 0) ×ˢ (Set.Iio 0))
    have hdisj : Disjoint U K := by
      rw [Set.disjoint_left]; rintro ⟨y₀, y₁, y₂⟩ ⟨hy₀, hy₁, hy₂⟩ ⟨x, hx⟩
      linarith [himp x (by linarith [congrArg (fun p ↦ p.2.1) hx, show y₁ < 0 from hy₁])
        (by linarith [congrArg (fun p ↦ p.2.2) hx, show y₂ < 0 from hy₂]),
        congrArg Prod.fst hx, show 0 < y₀ from hy₀]
    obtain ⟨f, c, hfU, hfK⟩ := geometric_hahn_banach_open
      ((convex_Ioi (0 : ℝ)).prod ((convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ))))
      (isOpen_Ioi.prod (isOpen_Iio.prod isOpen_Iio)) hK_conv hdisj
    obtain ⟨hc₀_le, hc₁_ge, hc₂_ge, hc_ge⟩ :=
      hahn_banach_open_triple_coeffs fun p hp0 hp1 hp2 ↦ hfU p ⟨hp0, hp1, hp2⟩
    let c₀ := f (1, 0, 0); let c₁ := f (0, 1, 0); let c₂ := f (0, 0, 1)
    have hc₀_lt : c₀ < 0 := by
      refine lt_of_le_of_ne hc₀_le fun h0 ↦ ?_
      obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater
      have hKx₀ := hfK _ ⟨x₀, rfl⟩; rw [strongDual_triple_eval] at hKx₀
      change c ≤ c₀ * _ + c₁ * _ + c₂ * _ at hKx₀; rw [h0, zero_mul, zero_add] at hKx₀
      have hc₁_z : c₁ = 0 := by
        by_contra hc1; linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hc₁_ge (Ne.symm hc1)) hx₀₁,
          mul_nonpos_of_nonneg_of_nonpos hc₂_ge hx₀₂.le]
      have hc₂_z : c₂ = 0 := by
        by_contra hc2; rw [hc₁_z, zero_mul, zero_add] at hKx₀
        linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hc₂_ge (Ne.symm hc2)) hx₀₂]
      rw [hc₁_z, hc₂_z, zero_mul, zero_mul, add_zero] at hKx₀
      have hU := hfU (1, -1, -1) ⟨zero_lt_one, by norm_num, by norm_num⟩
      rw [strongDual_triple_eval] at hU; change c₀ * 1 + c₁ * (-1) + c₂ * (-1) < c at hU
      rw [h0, hc₁_z, hc₂_z] at hU; norm_num at hU; linarith
    have hnegc₀ : 0 < -c₀ := by linarith
    refine ⟨c₁ / (-c₀), div_nonneg hc₁_ge hnegc₀.le, c₂ / (-c₀), div_nonneg hc₂_ge hnegc₀.le,
      fun x ↦ ?_⟩
    have hKx := hfK _ ⟨x, rfl⟩; rw [strongDual_triple_eval] at hKx
    have hcomb := le_trans hc_ge hKx
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hnegc₀]; linarith
  · linarith [hle x, mul_nonpos_of_nonneg_of_nonpos ha₁ hx₁, mul_nonpos_of_nonneg_of_nonpos ha₂ hx₂]

/-- **Decoupled LMI characterization of multiplier domination (operator form)**:
for symmetric `A₀, A₁, A₂ : E →L[ℝ] E`, pointwise multiplier domination holds if and only if
`A₀ ≤ a₁ • A₁ + a₂ • A₂` and `α₀ ≤ a₁ * α₁ + a₂ * α₂`. -/
theorem polyak_sLemma_clm_lmi_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A₀ A₁ A₂ : E →L[ℝ] E} (hA₀ : (A₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hA₁ : (A₁ : E →ₗ[ℝ] E).IsSymmetric) (hA₂ : (A₂ : E →ₗ[ℝ] E).IsSymmetric)
    {α₀ α₁ α₂ a₁ a₂ : ℝ} :
    (∀ x : E, ⟪x, A₀ x⟫_ℝ + α₀ ≤ a₁ * (⟪x, A₁ x⟫_ℝ + α₁) + a₂ * (⟪x, A₂ x⟫_ℝ + α₂)) ↔
      A₀ ≤ a₁ • A₁ + a₂ • A₂ ∧ α₀ ≤ a₁ * α₁ + a₂ * α₂ := by
  have hsymm : ((a₁ • A₁ + a₂ • A₂ - A₀ : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    ((hA₁.smul (star_trivial a₁)).add (hA₂.smul (star_trivial a₂))).sub hA₀
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun h ↦ ⟨⟨hsymm, fun x ↦ ?_⟩, by simpa using h 0⟩, fun ⟨⟨_, hpos⟩, _⟩ x ↦ ?_⟩
  · rw [hsymm.apply_clm x x]
    refine nonneg_of_forall_quad_nonneg (b := a₁ * α₁ + a₂ * α₂ - α₀) fun t ↦ ?_
    have ht := h (t • x); simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
      sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right] at ht ⊢; linarith
  · have hx := hpos x; rw [hsymm.apply_clm x x] at hx
    simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
      real_inner_smul_right] at hx; linarith

/-- **Polyak's two-constraint $\mathcal{S}$-lemma (`N ≥ 3`, matrix form)**: for real symmetric
matrices `A₀, A₁, A₂ : Matrix n n ℝ` with `3 ≤ Fintype.card n`, Slater strict feasibility, and
`∃ b₁ b₂, (b₁ • A₁ + b₂ • A₂).PosDef`, the quadratic implication holds if and only if nonnegative
multipliers `a₁, a₂ ≥ 0` exist. -/
theorem polyak_sLemma_iff {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {α₀ α₁ α₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ + α₁ < 0 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ + α₂ < 0)
    (hPosDef : ∃ b₁ b₂ : ℝ, (b₁ • A₁ + b₂ • A₂).PosDef) :
    (∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x + α₁ ≤ 0 → x ⬝ᵥ A₂ *ᵥ x + α₂ ≤ 0 → x ⬝ᵥ A₀ *ᵥ x + α₀ ≤ 0) ↔
      ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧
        ∀ x : n → ℝ,
          x ⬝ᵥ A₀ *ᵥ x + α₀ ≤ a₁ * (x ⬝ᵥ A₁ *ᵥ x + α₁) + a₂ * (x ⬝ᵥ A₂ *ᵥ x + α₂) := by
  classical
  have hTev : ∀ (M : Matrix n n ℝ) (u : EuclideanSpace ℝ n),
      ⟪u, M.toEuclideanLin.toContinuousLinearMap u⟫_ℝ = u.ofLp ⬝ᵥ M *ᵥ u.ofLp := fun M u ↦ by
    change ⟪u, M.toEuclideanLin u⟫_ℝ = _; exact inner_matrix_toEuclideanLin M u
  have hTev' : ∀ (M : Matrix n n ℝ) (x : n → ℝ),
      ⟪WithLp.toLp 2 x, M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 x)⟫_ℝ =
        x ⬝ᵥ M *ᵥ x := fun M x ↦ hTev M (WithLp.toLp 2 x)
  have hTsymm : ∀ {M : Matrix n n ℝ}, M.IsSymm → (M.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric := fun hM ↦
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater; obtain ⟨b₁, b₂, hb⟩ := hPosDef
  have heqv := polyak_sLemma_clm_iff (α₀ := α₀) (by simpa [finrank_euclideanSpace] using hn)
    (hTsymm hA₀) (hTsymm hA₁) (hTsymm hA₂)
    ⟨WithLp.toLp 2 x₀, by rw [hTev' A₁]; exact hx₀₁, by rw [hTev' A₂]; exact hx₀₂⟩
    ⟨b₁, b₂, fun u hu ↦ by
      have heq : ⟪u, (b₁ • A₁.toEuclideanLin.toContinuousLinearMap +
          b₂ • A₂.toEuclideanLin.toContinuousLinearMap) u⟫_ℝ =
          u.ofLp ⬝ᵥ (b₁ • A₁ + b₂ • A₂) *ᵥ u.ofLp := by
        simp only [add_apply, smul_apply, inner_add_right,
          real_inner_smul_right, hTev, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [heq]; simpa using hb.dotProduct_mulVec_pos (fun h0 ↦ hu (WithLp.ofLp_injective 2 h0))⟩
  refine ⟨fun h ↦ ?_, fun ⟨a₁, ha₁, a₂, ha₂, hdom⟩ x hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, hdom⟩ := heqv.mp fun u hu₁ hu₂ ↦ by
      rw [hTev A₀ u]; exact h u.ofLp (by rwa [← hTev A₁ u]) (by rwa [← hTev A₂ u])
    exact ⟨a₁, ha₁, a₂, ha₂, fun x ↦ by
      have h1 := hdom (WithLp.toLp 2 x); rwa [hTev' A₀, hTev' A₁, hTev' A₂] at h1⟩
  · have hE := heqv.mpr ⟨a₁, ha₁, a₂, ha₂, fun u ↦ by
      rw [hTev A₀, hTev A₁, hTev A₂]; exact hdom u.ofLp⟩
    have h1 := hE (WithLp.toLp 2 x) (by rw [hTev' A₁]; exact hx₁) (by rw [hTev' A₂]; exact hx₂)
    rwa [hTev' A₀] at h1

/-- **Decoupled LMI characterization of multiplier domination (matrix form)**:
for real symmetric matrices `A₀, A₁, A₂`, pointwise multiplier domination holds if and only if
`(a₁ • A₁ + a₂ • A₂ - A₀).PosSemidef` and `α₀ ≤ a₁ * α₁ + a₂ * α₂`. -/
theorem polyak_sLemma_lmi_iff {n : Type*} [Fintype n] {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) {α₀ α₁ α₂ a₁ a₂ : ℝ} :
    (∀ x : n → ℝ, x ⬝ᵥ A₀ *ᵥ x + α₀ ≤ a₁ * (x ⬝ᵥ A₁ *ᵥ x + α₁) + a₂ * (x ⬝ᵥ A₂ *ᵥ x + α₂)) ↔
      (a₁ • A₁ + a₂ • A₂ - A₀).PosSemidef ∧ α₀ ≤ a₁ * α₁ + a₂ * α₂ := by
  have hsymm : (a₁ • A₁ + a₂ • A₂ - A₀).IsSymm := ((hA₁.smul a₁).add (hA₂.smul a₂)).sub hA₀
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm, and_iff_right hsymm]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, by simpa using h 0⟩, fun ⟨hpsd, _⟩ x ↦ ?_⟩
  · rw [star_trivial]; refine nonneg_of_forall_quad_nonneg (b := a₁ * α₁ + a₂ * α₂ - α₀) fun t ↦ ?_
    have ht := h (t • x); simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at ht ⊢; linarith
  · have hx := hpsd x; rw [star_trivial] at hx
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hx; linarith

private lemma two_quad_sharpness_aux (x₀ x₁ : ℝ)
    (hx₁ : x₀ ^ 2 + 4 * x₀ * x₁ - 3 * x₁ ^ 2 ≤ 0)
    (hx₂ : -3 * x₀ ^ 2 + 4 * x₀ * x₁ + x₁ ^ 2 ≤ 0) : 2 * x₀ * x₁ ≤ 0 := by
  by_contra! hpos
  let u := x₀ ^ 2 - x₁ ^ 2; let v := 2 * x₀ * x₁; let r := x₀ ^ 2 + x₁ ^ 2
  have huvr : (2 * u) ^ 2 + (2 * v) ^ 2 = 4 * r ^ 2 := by dsimp [u, v, r]; ring
  have hr2v : 0 ≤ r - 2 * v := by dsimp [v, r]; linarith
  have h4u : (2 * u) ^ 2 ≤ (r - 2 * v) ^ 2 := by
    have h1 : 2 * u ≤ r - 2 * v := by dsimp [u, v, r]; linarith
    have h2 : -2 * u ≤ r - 2 * v := by dsimp [u, v, r]; linarith
    nlinarith
  have hr0 : r = 0 := sq_eq_zero_iff.mp (le_antisymm (by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * v) hr2v]) (sq_nonneg r))
  have hle : 2 * x₀ * x₁ ≤ x₀ ^ 2 + x₁ ^ 2 := by nlinarith [sq_nonneg (x₀ - x₁)]
  dsimp [r] at hr0; linarith

/-- Positive `Fin 3` witness for Polyak's two-constraint $\mathcal{S}$-lemma: two indefinite
symmetric `3 × 3` constraint matrices admitting a positive definite combination and strict Slater
point, for which the quadratic implication holds and is certified by nonnegative multipliers. -/
theorem exists_polyak_sLemma_witness_fin_three :
    ∃ (A₀ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (α₀ α₁ α₂ : ℝ),
      A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧ ¬ A₁.PosSemidef ∧ ¬ A₂.PosSemidef ∧
      (∃ x₀ : Fin 3 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ + α₁ < 0 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ + α₂ < 0) ∧
      (∃ b₁ b₂ : ℝ, (b₁ • A₁ + b₂ • A₂).PosDef) ∧
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x + α₁ ≤ 0 → x ⬝ᵥ A₂ *ᵥ x + α₂ ≤ 0 →
        x ⬝ᵥ A₀ *ᵥ x + α₀ ≤ 0) ∧
      ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧
        ∀ x : Fin 3 → ℝ,
          x ⬝ᵥ A₀ *ᵥ x + α₀ ≤ a₁ * (x ⬝ᵥ A₁ *ᵥ x + α₁) + a₂ * (x ⬝ᵥ A₂ *ᵥ x + α₂) := by
  let A₀ := Matrix.diagonal (![0, 5, 1] : Fin 3 → ℝ)
  let A₁ := Matrix.diagonal (![1, 1, -1] : Fin 3 → ℝ)
  let A₂ := Matrix.diagonal (![-1, 1, 2] : Fin 3 → ℝ)
  have hA₀ := Matrix.isSymm_diagonal (![0, 5, 1] : Fin 3 → ℝ)
  have hA₁ := Matrix.isSymm_diagonal (![1, 1, -1] : Fin 3 → ℝ)
  have hA₂ := Matrix.isSymm_diagonal (![-1, 1, 2] : Fin 3 → ℝ)
  have hnot1 : ¬ A₁.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![0, 0, 1]
    simp [A₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three] at hq; norm_num at hq
  have hnot2 : ¬ A₂.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![1, 0, 0]
    simp [A₂, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three] at hq; norm_num at hq
  have hSl : ∃ x₀ : Fin 3 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ + (-1) < 0 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ + (-1) < 0 :=
    ⟨0, by simp, by simp⟩
  have hPD : ∃ b₁ b₂ : ℝ, (b₁ • A₁ + b₂ • A₂).PosDef :=
    ⟨3, 2, Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr ((hA₁.smul 3).add (hA₂.smul 2))) fun x hx ↦ by
        have hq : star x ⬝ᵥ ((3 : ℝ) • A₁ + (2 : ℝ) • A₂) *ᵥ x =
            x 0 ^ 2 + 5 * x 1 ^ 2 + x 2 ^ 2 := by
          simp [A₁, A₂, dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
        rw [hq]; by_contra! hle
        have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])⟩
  have himp : ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x + (-1) ≤ 0 → x ⬝ᵥ A₂ *ᵥ x + (-1) ≤ 0 →
      x ⬝ᵥ A₀ *ᵥ x + (-5) ≤ 0 := fun x hx₁ hx₂ ↦ by
    simp only [A₀, A₁, A₂, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx₁ hx₂ ⊢; nlinarith [sq_nonneg (x 0)]
  exact ⟨A₀, A₁, A₂, -5, -1, -1, hA₀, hA₁, hA₂, hnot1, hnot2, hSl, hPD, himp,
    (polyak_sLemma_iff (n := Fin 3) (by decide) hA₀ hA₁ hA₂ hSl hPD).mp himp⟩

/-- `Fin 2` non-PSD sharpness witness showing that when `A₁, A₂` are indefinite without a positive
definite combination, the two-constraint $\mathcal{S}$-lemma can fail under Slater strict
feasibility. -/
theorem exists_two_quad_sLemma_sharpness_fin_two :
    ∃ (A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ), A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      (∃ x₀ : Fin 2 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ < 0 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 0) ∧
      (∀ x : Fin 2 → ℝ, x ⬝ᵥ A₁ *ᵥ x ≤ 0 → x ⬝ᵥ A₂ *ᵥ x ≤ 0 → x ⬝ᵥ A₀ *ᵥ x ≤ 0) ∧
      ¬ ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧
        ∀ x : Fin 2 → ℝ, x ⬝ᵥ A₀ *ᵥ x ≤ a₁ * (x ⬝ᵥ A₁ *ᵥ x) + a₂ * (x ⬝ᵥ A₂ *ᵥ x) := by
  let A₀ := Matrix.of (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ)
  let A₁ := Matrix.of (![![1, 2], ![2, -3]] : Fin 2 → Fin 2 → ℝ)
  let A₂ := Matrix.of (![![-3, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
  have hq₀ : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A₀ *ᵥ x = 2 * x 0 * x 1 := fun x ↦ by
    simp [A₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hq₁ : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A₁ *ᵥ x = x 0 ^ 2 + 4 * x 0 * x 1 - 3 * x 1 ^ 2 := fun x ↦ by
    simp [A₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hq₂ : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A₂ *ᵥ x = -3 * x 0 ^ 2 + 4 * x 0 * x 1 + x 1 ^ 2 := fun x ↦ by
    simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  refine ⟨A₀, A₁, A₂, by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂],
    ⟨![1, -1], by rw [hq₁]; norm_num, by rw [hq₂]; norm_num⟩, fun x hx₁ hx₂ ↦ by
      rw [hq₀]; exact two_quad_sharpness_aux (x 0) (x 1) (hq₁ x ▸ hx₁) (hq₂ x ▸ hx₂),
    fun ⟨a₁, _, a₂, _, hle⟩ ↦ ?_⟩
  have ht1 := hle ![1, 0]; have ht2 := hle ![0, 1]; have ht3 := hle ![1, 1]
  rw [hq₀, hq₁, hq₂] at ht1 ht2 ht3; norm_num at ht1 ht2 ht3; linarith

/-- `Fin 3` sharpness witness showing `∃ b₁ b₂, (b₁ • A₁ + b₂ • A₂).PosDef` is necessary in
Polyak's two-constraint $\mathcal{S}$-lemma even when `3 ≤ N` and Slater strict feasibility
holds. -/
theorem exists_polyak_posDef_sharpness_fin_three :
    ∃ (A₀ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ), A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      (¬ ∃ b₁ b₂ : ℝ, (b₁ • A₁ + b₂ • A₂).PosDef) ∧
      (∃ x₀ : Fin 3 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ < 0 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 0) ∧
      (∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x ≤ 0 → x ⬝ᵥ A₂ *ᵥ x ≤ 0 → x ⬝ᵥ A₀ *ᵥ x ≤ 0) ∧
      ¬ ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧
        ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₀ *ᵥ x ≤ a₁ * (x ⬝ᵥ A₁ *ᵥ x) + a₂ * (x ⬝ᵥ A₂ *ᵥ x) := by
  let A₀ := Matrix.of (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
  let A₁ := Matrix.of (![![1, 2, 0], ![2, -3, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ)
  let A₂ := Matrix.of (![![-3, 2, 0], ![2, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ)
  have hq₀ : ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₀ *ᵥ x = 2 * x 0 * x 1 := fun x ↦ by
    simp [A₀, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  have hq₁ : ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x = x 0 ^ 2 + 4 * x 0 * x 1 - 3 * x 1 ^ 2 + x 2 ^ 2 :=
    fun x ↦ by simp [A₁, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  have hq₂ : ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₂ *ᵥ x = -3 * x 0 ^ 2 + 4 * x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2 :=
    fun x ↦ by simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  refine ⟨A₀, A₁, A₂, by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂], ?_,
    ⟨![1, -1, 0], by rw [hq₁]; norm_num, by rw [hq₂]; norm_num⟩, ?_,
    fun ⟨a₁, _, a₂, _, hle⟩ ↦ ?_⟩
  · rintro ⟨b₁, b₂, hb⟩
    have h1 := hb.dotProduct_mulVec_pos (x := ![1, 0, 0]) fun h ↦ by simpa using congrFun h 0
    have h2 := hb.dotProduct_mulVec_pos (x := ![0, 1, 0]) fun h ↦ by simpa using congrFun h 1
    have h3 := hb.dotProduct_mulVec_pos (x := ![1, 1, 0]) fun h ↦ by simpa using congrFun h 0
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hq₁, hq₂] at h1 h2 h3; norm_num at h1 h2 h3; linarith
  · intro x hx₁ hx₂; rw [hq₀]
    exact two_quad_sharpness_aux (x 0) (x 1) (by linarith [hq₁ x ▸ hx₁, sq_nonneg (x 2)])
      (by linarith [hq₂ x ▸ hx₂, sq_nonneg (x 2)])
  · have ht1 := hle ![1, 0, 0]; have ht2 := hle ![0, 1, 0]; have ht3 := hle ![1, 1, 0]
    rw [hq₀, hq₁, hq₂] at ht1 ht2 ht3; norm_num at ht1 ht2 ht3; linarith

end Optimization
