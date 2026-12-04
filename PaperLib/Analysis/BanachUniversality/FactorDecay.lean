/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.CotypeLp
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Factorization Decay Through $\ell_1$-Sums of $\ell_r^d$ Spaces

Proves the key trace-factorization decay bound needed for the Johnson–Szankowski theorem: if an
operator on `Zα` factors through a subspace `Zβ ≤ lp G 1` where `G m = ℓ_{r m}^{d m}` and all
tail coordinates `m ∉ F` satisfy `2 ≤ r m ≤ q ≤ 4`, then the normalized trace over an
`N`-element system `u` with upper Rademacher bound `N^{1/p}` decays like
`D * N^{1/p - 1} + 6 * N^{1/p - 1/q}`, where `D = ∑ m ∈ F, d m`.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Discrete Jensen inequality for `x ↦ x ^ q` (`1 ≤ q`) over a nonempty `Finset`. -/
theorem finset_mean_rpow_le {ι : Type*} (s : Finset ι) (hs : 0 < s.card) {q : ℝ} (hq : 1 ≤ q)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ q ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ q := by
  let c : ℝ := s.card
  have hc_pos : 0 < c := Nat.cast_pos.mpr hs
  let m : ℝ := c⁻¹ * ∑ i ∈ s, f i
  change m ^ q ≤ c⁻¹ * ∑ i ∈ s, f i ^ q
  have hm_nonneg : 0 ≤ m :=
    mul_nonneg (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg hf)
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow (by linarith)]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q)
  · rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp [m, c]
    · let q' : ℝ := q / (q - 1)
      have hpq : q.HolderConjugate q' := by
        refine Real.holderConjugate_iff.mpr ⟨hq_gt, ?_⟩
        dsimp [q']
        have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_gt.ne'
        field_simp [hq0]
        ring
      have hpt : ∀ i ∈ s, f i / m ≤ (f i / m) ^ q / q + 1 / q' := fun i hi ↦ by
        have h := Real.young_inequality (f i / m) (1 : ℝ) hpq
        rw [mul_one, abs_of_nonneg (div_nonneg (hf i hi) hm_pos.le), abs_one, Real.one_rpow] at h
        exact h
      have havg : c⁻¹ * ∑ i ∈ s, f i / m ≤
          c⁻¹ * ∑ i ∈ s, ((f i / m) ^ q / q + 1 / q') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hc_pos.le)
      have hlhs : c⁻¹ * ∑ i ∈ s, f i / m = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
        have : c⁻¹ * (∑ i ∈ s, f i) * m⁻¹ = m * m⁻¹ := rfl
        rw [this, mul_inv_cancel₀ hm_pos.ne']
      have hrhs : c⁻¹ * ∑ i ∈ s, ((f i / m) ^ q / q + 1 / q') =
          (c⁻¹ * ∑ i ∈ s, f i ^ q) / (m ^ q * q) + 1 / q' := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hdiv : ∀ i ∈ s, (f i / m) ^ q / q = f i ^ q / (m ^ q * q) := fun i hi ↦ by
          rw [Real.div_rpow (hf i hi) hm_pos.le, div_div]
        rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, mul_add]
        have hcancel : c⁻¹ * (c * (1 / q')) = 1 / q' := by
          field_simp [hc_pos.ne']
        rw [hcancel]
        ring
      rw [hlhs, hrhs] at havg
      have hq' : 1 - 1 / q' = 1 / q := by
        have := hpq.inv_add_inv_eq_one
        simp only [one_div]
        linarith
      have h1 : 1 / q ≤ (c⁻¹ * ∑ i ∈ s, f i ^ q) / (m ^ q * q) := by linarith
      have hmq_pos : 0 < m ^ q := Real.rpow_pos_of_pos hm_pos q
      have hq_pos : 0 < q := by linarith
      rw [le_div_iff₀ (mul_pos hmq_pos hq_pos)] at h1
      nlinarith [show (1 / q) * (m ^ q * q) = m ^ q by field_simp]

/-- Hölder inequality against constant `1`: `∑ a_j ≤ N^(1 - 1/q) * (∑ a_j^q)^(1/q)`. -/
theorem sum_le_card_rpow {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∑ j : Fin N, a j ≤ (N : ℝ) ^ (1 - 1 / q) * (∑ j : Fin N, a j ^ q) ^ (1 / q) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqpos : 0 < q := by linarith
  have hmean := finset_mean_rpow_le (Finset.univ : Finset (Fin N))
    (by simpa using hN) hq a (fun j _ ↦ ha j)
  simp only [Finset.card_univ, Fintype.card_fin] at hmean
  have hnonneg1 : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, a j :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun j _ ↦ ha j)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg1 q) hmean (inv_nonneg.mpr hqpos.le)
  rw [← Real.rpow_mul hnonneg1, mul_inv_cancel₀ hqpos.ne', Real.rpow_one] at hrpow
  rw [Real.mul_rpow (inv_nonneg.mpr hNpos.le)
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha j) q)] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow hNpos.le
  have hlhs : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j : Fin N, a j) = ∑ j : Fin N, a j := by
    field_simp [hNpos.ne']
  have hrhs : (N : ℝ) * ((N : ℝ)⁻¹ ^ q⁻¹ * (∑ j : Fin N, a j ^ q) ^ q⁻¹) =
      (N : ℝ) ^ (1 - 1 / q) * (∑ j : Fin N, a j ^ q) ^ (1 / q) := by
    rw [Real.inv_rpow hNpos.le, ← mul_assoc, one_div]
    congr 1
    rw [← Real.rpow_neg hNpos.le]
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos, sub_eq_add_neg]
  linarith

/-- For `1 ≤ r`, the `PiLp r` norm on `Fin d → ℝ` is at most the `ℓ₁` norm. -/
theorem piLp_norm_le_sum_abs {d : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (v : PiLp (ENNReal.ofReal r) (fun _ : Fin d ↦ ℝ)) :
    ‖v‖ ≤ ∑ t : Fin d, |v t| := by
  have hrpos : 0 < r := by linarith
  have hfact : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hrpos.le
  have htoReal_pos : 0 < (ENNReal.ofReal r).toReal := by rw [htoReal]; exact hrpos
  rw [PiLp.norm_eq_sum htoReal_pos]
  simp only [htoReal, Real.norm_eq_abs, one_div]
  have hsum := sum_rpow_le_rpow_sum (Finset.univ : Finset (Fin d)) hr (fun t ↦ |v t|)
    (fun t _ ↦ abs_nonneg _)
  have hnonneg : 0 ≤ ∑ t : Fin d, |v t| ^ r :=
    Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hnonneg2 : 0 ≤ ∑ t : Fin d, |v t| := Finset.sum_nonneg fun t _ ↦ abs_nonneg _
  have hle := Real.rpow_le_rpow hnonneg hsum (inv_nonneg.mpr hrpos.le)
  rwa [← Real.rpow_mul hnonneg2, mul_inv_cancel₀ hrpos.ne', Real.rpow_one] at hle

/-- A Rademacher sum upper bound implies the corresponding `ℓ₁` bound for any continuous linear
functional. -/
theorem sum_abs_functional_le_rademacher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (g : E →L[ℝ] ℝ) (u : Fin N → E) {R : ℝ}
    (hu : ∀ ε : Fin N → Bool, ‖rademacherSum u ε‖ ≤ R) :
    ∑ j : Fin N, |g (u j)| ≤ ‖g‖ * R := by
  classical
  let ε : Fin N → Bool := fun j ↦ decide (0 ≤ g (u j))
  have hsign : ∀ j : Fin N, boolSign (ε j) * g (u j) = |g (u j)| := fun j ↦ by
    by_cases h : 0 ≤ g (u j)
    · simp [ε, h, boolSign_true, abs_of_nonneg h]
    · have hlt : g (u j) < 0 := lt_of_not_ge h
      simp [ε, h, boolSign_false, abs_of_neg hlt]
  have hsum : ∑ j : Fin N, |g (u j)| = g (rademacherSum u ε) := by
    rw [rademacherSum_def]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (hsign j).symm
  rw [hsum]
  calc g (rademacherSum u ε)
      ≤ |g (rademacherSum u ε)| := le_abs_self _
    _ ≤ ‖g‖ * ‖rademacherSum u ε‖ := g.le_opNorm _
    _ ≤ ‖g‖ * R := mul_le_mul_of_nonneg_left (hu ε) (norm_nonneg g)

/-- **Trace-factorization decay bound**: if an operator `A ∘ B` on `Zα` factors through a
subspace `Zβ ≤ lp G 1` (`G m = ℓ_{r m}^{d m}`) where all coordinates `m ∉ F` satisfy
`2 ≤ r m ≤ q ≤ 4`, and `u` has Rademacher sum norm `≤ C_u * N^{1/p}`, then the normalized trace
is bounded by `C * M₀^2 * C_u * (D * N^{1/p - 1} + 6 * N^{1/p - 1/q})`. -/
theorem factor_trace_bound
    {I : Type*} (d : I → ℕ) (r : I → ℝ) (hr1 : ∀ m, 1 ≤ r m)
    [∀ m, Fact (1 ≤ ENNReal.ofReal (r m))]
    (F : Finset I) {q : ℝ} (hq2 : 2 ≤ q) (hq4 : q ≤ 4)
    (hr_tail : ∀ m ∉ F, 2 ≤ r m ∧ r m ≤ q)
    (Zβ : Submodule ℝ (lp (fun m : I ↦ PiLp (ENNReal.ofReal (r m)) (fun _ : Fin (d m) ↦ ℝ)) 1))
    {Zα : Type*} [NormedAddCommGroup Zα] [NormedSpace ℝ Zα]
    {N : ℕ} (hN : 0 < N) (u : Fin N → Zα) (φ : Fin N → StrongDual ℝ Zα)
    {C C_u p M₀ : ℝ} (hC : 0 ≤ C) (hCu : 0 ≤ C_u) (hM₀ : 0 ≤ M₀)
    (hφ : ∀ j, ‖φ j‖ ≤ C)
    (hu : ∀ ε : Fin N → Bool, ‖rademacherSum u ε‖ ≤ C_u * (N : ℝ) ^ (1 / p))
    (A : Zβ →L[ℝ] Zα) (B : Zα →L[ℝ] Zβ) (hA : ‖A‖ ≤ M₀) (hB : ‖B‖ ≤ M₀) :
    |(∑ j : Fin N, φ j (A (B (u j)))) / (N : ℝ)| ≤
      C * M₀ ^ 2 * C_u *
        (((∑ m ∈ F, d m : ℕ) : ℝ) * (N : ℝ) ^ (1 / p - 1) + 6 * (N : ℝ) ^ (1 / p - 1 / q)) := by
  classical
  let G : I → Type _ := fun m ↦ PiLp (ENNReal.ofReal (r m)) (fun _ : Fin (d m) ↦ ℝ)
  let Q : Type _ := {m : I // m ∉ F}
  have hq1 : 1 ≤ q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Step 1: Hahn-Banach extension of each `φ j ∘ A : Zβ →L[ℝ] ℝ` to `lp G 1`.
  have hExt : ∀ j : Fin N, ∃ Ψ : lp G 1 →L[ℝ] ℝ,
      (∀ z : Zβ, Ψ z.1 = φ j (A z)) ∧ ‖Ψ‖ ≤ C * M₀ := fun j ↦ by
    let ψ : Zβ →L[ℝ] ℝ := (φ j).comp A
    obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq Zβ ψ
    refine ⟨Ψ, fun z ↦ hΨ_ext z, ?_⟩
    rw [hΨ_norm]
    calc ‖ψ‖ ≤ ‖φ j‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * M₀ := mul_le_mul (hφ j) hA (norm_nonneg _) hC
  choose Ψ hΨ_eq hΨ_norm using hExt
  -- Step 2: Define bounded linear prefix and tail projections from `lp G 1`.
  have hsum_norm : ∀ x : lp G 1, Summable (fun m : I ↦ ‖x m‖) := fun x ↦ by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) x).summable
  let projFLM : lp G 1 →ₗ[ℝ] lp G 1 :=
    { toFun := fun x ↦ ⟨fun m ↦ if m ∈ F then x m else 0, by
        change Memℓp (fun m ↦ if m ∈ F then x m else 0) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        refine summable_of_ne_finset_zero (s := F) fun m hm ↦ ?_
        simp [hm]⟩
      map_add' := fun x y ↦ by
        ext m
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hm : m ∈ F <;> simp [hm]
      map_smul' := fun c x ↦ by
        ext m
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hm : m ∈ F <;> simp [hm] }
  let projF : lp G 1 →L[ℝ] lp G 1 :=
    projFLM.mkContinuous 1 fun x ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      refine Summable.tsum_le_tsum (fun m ↦ ?_) ?_ (hsum_norm x)
      · change ‖if m ∈ F then x m else 0‖ ≤ ‖x m‖
        by_cases hm : m ∈ F <;> simp [hm]
      · refine summable_of_ne_finset_zero (s := F) fun m hm ↦ ?_
        change ‖if m ∈ F then x m else 0‖ = 0
        simp [hm]
  let tailVecLM : lp G 1 →ₗ[ℝ] lp (fun m : Q ↦ G m.1) 1 :=
    { toFun := fun x ↦ ⟨fun m : Q ↦ x m.1, by
        change Memℓp (fun m : Q ↦ x m.1) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        exact (hsum_norm x).subtype _⟩
      map_add' := fun x y ↦ by ext m; rfl
      map_smul' := fun c x ↦ by ext m; rfl }
  have htail_le : ∀ x : lp G 1, ‖tailVecLM x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    change (∑' m : Q, ‖x m.1‖) ≤ ∑' m : I, ‖x m‖
    have heq : (∑' m : Q, ‖x m.1‖) =
        ∑' m : I, ({m : I | m ∉ F} : Set I).indicator (fun m ↦ ‖x m‖) m :=
      tsum_subtype ({m : I | m ∉ F} : Set I) (fun m ↦ ‖x m‖)
    rw [heq]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) ?_ (hsum_norm x)
    · by_cases hm : m ∈ ({m : I | m ∉ F} : Set I) <;> simp [Set.indicator, hm]
    · exact (hsum_norm x).indicator _
  let tailVec : lp G 1 →L[ℝ] lp (fun m : Q ↦ G m.1) 1 :=
    tailVecLM.mkContinuous 1 htail_le
  let projQ : lp G 1 →L[ℝ] lp G 1 := ContinuousLinearMap.id ℝ (lp G 1) - projF
  have hprojQ_norm : ∀ x : lp G 1, ‖projQ x‖ = ‖tailVec x‖ := fun x ↦ by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    have hfun : (fun m : I ↦ ‖(projQ x) m‖) =
        ({m : I | m ∉ F} : Set I).indicator (fun m ↦ ‖x m‖) := by
      ext m
      change ‖(x - projF x) m‖ = _
      rw [lp.coeFn_sub, Pi.sub_apply]
      change ‖x m - (if m ∈ F then x m else 0)‖ = _
      by_cases hm : m ∈ F <;> simp [Set.indicator, hm]
    change (∑' m : I, ‖(projQ x) m‖) = ∑' m : Q, ‖x m.1‖
    have heq : (∑' m : Q, ‖x m.1‖) =
        ∑' m : I, ({m : I | m ∉ F} : Set I).indicator (fun m ↦ ‖x m‖) m :=
      tsum_subtype ({m : I | m ∉ F} : Set I) (fun m ↦ ‖x m‖)
    rw [hfun, heq]
  have htailVec_op : ‖tailVec‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le tailVecLM zero_le_one htail_le
  -- Step 3: Prefix bound on `∑ j, ‖projF (B (u j)).1‖`.
  let prefixSum : ℝ := ∑ j : Fin N, ‖projF (B (u j)).1‖
  have hprefix_norm : ∀ x : lp G 1, ‖projF x‖ = ∑ m ∈ F, ‖x m‖ := fun x ↦ by
    rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    have hfun : (fun m : I ↦ ‖(projF x) m‖) = fun m : I ↦ if m ∈ F then ‖x m‖ else 0 := by
      ext m
      change ‖if m ∈ F then x m else 0‖ = _
      by_cases hm : m ∈ F <;> simp [hm]
    rw [hfun, tsum_eq_sum (s := F) fun m hm ↦ by simp [hm]]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  have hcoord_bound : ∀ (m : I) (t : Fin (d m)),
      ∑ j : Fin N, |((B (u j)).1 m) t| ≤ M₀ * (C_u * (N : ℝ) ^ (1 / p)) := fun m t ↦ by
    let coordLM : Zα →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ ((B z).1 m) t
        map_add' := fun x y ↦ by simp
        map_smul' := fun c x ↦ by simp }
    have hcoord_le : ∀ z : Zα, ‖coordLM z‖ ≤ M₀ * ‖z‖ := fun z ↦ by
      have h1 : |((B z).1 m) t| ≤ ‖(B z).1 m‖ := by
        have h := PiLp.norm_apply_le ((B z).1 m) t
        simpa [Real.norm_eq_abs] using h
      have h2 : ‖(B z).1 m‖ ≤ ‖(B z).1‖ :=
        lp.norm_apply_le_norm one_ne_zero (B z).1 m
      have h3 : ‖(B z).1‖ ≤ M₀ * ‖z‖ :=
        le_trans (B.le_opNorm z) (mul_le_mul_of_nonneg_right hB (norm_nonneg z))
      exact le_trans (by simpa [coordLM, Real.norm_eq_abs] using h1) (le_trans h2 h3)
    let coord : Zα →L[ℝ] ℝ := coordLM.mkContinuous M₀ hcoord_le
    have hcoord_norm : ‖coord‖ ≤ M₀ :=
      LinearMap.mkContinuous_norm_le coordLM hM₀ hcoord_le
    have hsum := sum_abs_functional_le_rademacher coord u hu
    refine le_trans hsum (mul_le_mul_of_nonneg_right hcoord_norm ?_)
    exact mul_nonneg hCu (Real.rpow_nonneg hNpos.le _)
  have hprefix_le : prefixSum ≤
      ((∑ m ∈ F, d m : ℕ) : ℝ) * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) := by
    calc prefixSum
        = ∑ j : Fin N, ∑ m ∈ F, ‖(B (u j)).1 m‖ :=
          Finset.sum_congr rfl fun j _ ↦ hprefix_norm _
      _ ≤ ∑ j : Fin N, ∑ m ∈ F, ∑ t : Fin (d m), |((B (u j)).1 m) t| := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          exact piLp_norm_le_sum_abs (hr1 m) ((B (u j)).1 m)
      _ = ∑ m ∈ F, ∑ t : Fin (d m), ∑ j : Fin N, |((B (u j)).1 m) t| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ ≤ ∑ m ∈ F, ∑ _t : Fin (d m), (M₀ * (C_u * (N : ℝ) ^ (1 / p))) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦ hcoord_bound m t
      _ = ((∑ m ∈ F, d m : ℕ) : ℝ) * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul, Nat.cast_sum]
  -- Step 4: Tail cotype-`q` bound on `∑ j, ‖projQ (B (u j)).1‖`.
  let y : Fin N → lp (fun m : Q ↦ G m.1) 1 := fun j ↦ tailVec (B (u j)).1
  have hcotype_m : ∀ (m : Q) (z : Fin N → G m.1),
      (∑ j : Fin N, ‖z j‖ ^ q) ^ (1 / q) ≤
        6 * ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum z ε‖) := fun m z ↦ by
    have hm := hr_tail m.1 m.2
    exact piLp_cotype_l1 hm.1 hm.2 hq4 z
  have htail_cotype := lp_one_cotype_l1 hq1 (by norm_num) hcotype_m y
  have hrad_y : ∀ ε : Fin N → Bool,
      ‖rademacherSum y ε‖ ≤ M₀ * (C_u * (N : ℝ) ^ (1 / p)) := fun ε ↦ by
    have hmap : rademacherSum y ε = tailVec (B (rademacherSum u ε)).1 := by
      rw [rademacherSum_def, rademacherSum_def]
      simp only [y, map_sum, map_smul]
      ext m
      simp
    rw [hmap]
    calc ‖tailVec (B (rademacherSum u ε)).1‖
        ≤ ‖tailVec‖ * ‖(B (rademacherSum u ε)).1‖ := tailVec.le_opNorm _
      _ ≤ 1 * (‖B‖ * ‖rademacherSum u ε‖) := by
          refine mul_le_mul htailVec_op (B.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hB (hu ε) (norm_nonneg _) hM₀) zero_le_one
      _ = M₀ * (C_u * (N : ℝ) ^ (1 / p)) := one_mul _
  have hrad_avg : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖ ≤
      M₀ * (C_u * (N : ℝ) ^ (1 / p)) := by
    calc (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum y ε‖
        ≤ (2 ^ N : ℝ)⁻¹ * ∑ _ε : Fin N → Bool, (M₀ * (C_u * (N : ℝ) ^ (1 / p))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hrad_y ε) (by positivity)
      _ = M₀ * (C_u * (N : ℝ) ^ (1 / p)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  have htail_rpow : (∑ j : Fin N, ‖y j‖ ^ q) ^ (1 / q) ≤
      6 * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) :=
    le_trans htail_cotype (mul_le_mul_of_nonneg_left hrad_avg (by norm_num))
  have htail_sum : ∑ j : Fin N, ‖projQ (B (u j)).1‖ ≤
      (N : ℝ) ^ (1 - 1 / q) * (6 * (M₀ * (C_u * (N : ℝ) ^ (1 / p)))) := by
    have heq : ∑ j : Fin N, ‖projQ (B (u j)).1‖ = ∑ j : Fin N, ‖y j‖ :=
      Finset.sum_congr rfl fun j _ ↦ hprojQ_norm _
    rw [heq]
    have hholder := sum_le_card_rpow hN hq1 (fun j ↦ ‖y j‖) (fun j ↦ norm_nonneg _)
    exact le_trans hholder (mul_le_mul_of_nonneg_left htail_rpow (Real.rpow_nonneg hNpos.le _))
  -- Step 5: Combine prefix and tail bounds via `Ψ j`.
  have hterm : ∀ j : Fin N, |φ j (A (B (u j)))| ≤
      C * M₀ * (‖projF (B (u j)).1‖ + ‖projQ (B (u j)).1‖) := fun j ↦ by
    have hsplit : (B (u j)).1 = projF (B (u j)).1 + projQ (B (u j)).1 := by
      simp [projQ]
    rw [← hΨ_eq j (B (u j))]
    conv_lhs => rw [hsplit, map_add]
    calc |Ψ j (projF (B (u j)).1) + Ψ j (projQ (B (u j)).1)|
        ≤ |Ψ j (projF (B (u j)).1)| + |Ψ j (projQ (B (u j)).1)| := abs_add_le _ _
      _ ≤ ‖Ψ j‖ * ‖projF (B (u j)).1‖ + ‖Ψ j‖ * ‖projQ (B (u j)).1‖ :=
          add_le_add ((Ψ j).le_opNorm _) ((Ψ j).le_opNorm _)
      _ = ‖Ψ j‖ * (‖projF (B (u j)).1‖ + ‖projQ (B (u j)).1‖) := by ring
      _ ≤ C * M₀ * (‖projF (B (u j)).1‖ + ‖projQ (B (u j)).1‖) :=
          mul_le_mul_of_nonneg_right (hΨ_norm j) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ j : Fin N, φ j (A (B (u j)))|
      ≤ ∑ j : Fin N, |φ j (A (B (u j)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, C * M₀ * (‖projF (B (u j)).1‖ + ‖projQ (B (u j)).1‖) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = C * M₀ * (prefixSum + ∑ j : Fin N, ‖projQ (B (u j)).1‖) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, prefixSum]
    _ ≤ C * M₀ * (((∑ m ∈ F, d m : ℕ) : ℝ) * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) +
          (N : ℝ) ^ (1 - 1 / q) * (6 * (M₀ * (C_u * (N : ℝ) ^ (1 / p))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hprefix_le htail_sum) (mul_nonneg hC hM₀)
    _ = C * M₀ ^ 2 * C_u *
          (((∑ m ∈ F, d m : ℕ) : ℝ) * (N : ℝ) ^ (1 / p - 1) + 6 * (N : ℝ) ^ (1 / p - 1 / q)) *
          (N : ℝ) := by
        have hp1 : (N : ℝ) ^ (1 / p) = (N : ℝ) ^ (1 / p - 1) * (N : ℝ) := by
          conv_lhs => rw [show (1 / p : ℝ) = (1 / p - 1) + 1 by ring]
          rw [Real.rpow_add hNpos, Real.rpow_one]
        have hpq : (N : ℝ) ^ (1 - 1 / q) * (N : ℝ) ^ (1 / p) =
            (N : ℝ) ^ (1 / p - 1 / q) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos]
          conv_rhs =>
            arg 2
            rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        calc C * M₀ * (((∑ m ∈ F, d m : ℕ) : ℝ) * (M₀ * (C_u * (N : ℝ) ^ (1 / p))) +
              (N : ℝ) ^ (1 - 1 / q) * (6 * (M₀ * (C_u * (N : ℝ) ^ (1 / p)))))
            = C * M₀ ^ 2 * C_u *
                (((∑ m ∈ F, d m : ℕ) : ℝ) * (N : ℝ) ^ (1 / p) +
                  6 * ((N : ℝ) ^ (1 - 1 / q) * (N : ℝ) ^ (1 / p))) := by ring
          _ = C * M₀ ^ 2 * C_u *
                (((∑ m ∈ F, d m : ℕ) : ℝ) * (N : ℝ) ^ (1 / p) +
                  6 * ((N : ℝ) ^ (1 / p - 1 / q) * (N : ℝ))) := by rw [hpq]
          _ = C * M₀ ^ 2 * C_u *
                (((∑ m ∈ F, d m : ℕ) : ℝ) * ((N : ℝ) ^ (1 / p - 1) * (N : ℝ)) +
                  6 * ((N : ℝ) ^ (1 / p - 1 / q) * (N : ℝ))) := by rw [hp1]
          _ = C * M₀ ^ 2 * C_u *
                (((∑ m ∈ F, d m : ℕ) : ℝ) * (N : ℝ) ^ (1 / p - 1) +
                  6 * (N : ℝ) ^ (1 / p - 1 / q)) * (N : ℝ) := by ring

end JohnsonSzankowski

end NormedSpace
