/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.DavieSpace

/-!
# Rademacher Bounds for Davie's Space

Proves average Rademacher upper bounds for `ℓ_p^L` vectors and for the block vectors
`davieU α k` in Davie's space (`α : DavieParam`).

## Main results

- `NormedSpace.JohnsonSzankowski.piLp_rademacher_avg_le`: average Rademacher `ℓ_p^L` norm bound
  `3 * L ^ (1 / p)` for `1 ≤ p ≤ 4` when each coordinate vector has `ℓ_2` norm at most `1`.
- `NormedSpace.JohnsonSzankowski.davieU_rademacher_avg_le`: uniform average Rademacher bound
  `(2 ^ d k)⁻¹ * ∑ ε, ‖rademacherSum (davieU α k) ε‖ ≤ 10 * (d k) ^ (1 / α.1)`.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

private theorem lp_norm_le_sum_support {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)]
    (s : Finset ℕ) (z : lp F 1) (hz : ∀ m ∉ s, z m = 0) :
    ‖z‖ ≤ ∑ m ∈ s, ‖z m‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rw [tsum_eq_sum (s := s) fun m hm ↦ by simp [hz m hm]]

private theorem rademacherSum_piLp_apply {L N : ℕ} {p : ℝ}
    (v : Fin N → PiLp (ENNReal.ofReal p) (fun _ : Fin L ↦ ℝ)) (ε : Fin N → Bool) (z : Fin L) :
    (rademacherSum v ε) z = ∑ x : Fin N, boolSign (ε x) * v x z := by
  rw [rademacherSum_def]
  have hadd : ∀ (s : Finset (Fin N))
      (f : Fin N → PiLp (ENNReal.ofReal p) (fun _ : Fin L ↦ ℝ)),
      (∑ x ∈ s, f x) z = ∑ x ∈ s, f x z := fun s f ↦ by
    induction s using Finset.induction with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hadd]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]

/-- Average Rademacher `ℓ_p^L` norm bound when each coordinate vector has `ℓ_2` norm `≤ 1`. -/
theorem piLp_rademacher_avg_le {L N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp4 : p ≤ 4)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : Fin L → Fin N → ℝ)
    (hc : ∀ z : Fin L, ∑ x : Fin N, c z x ^ 2 ≤ 1) :
    (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool,
        ‖rademacherSum (fun x : Fin N ↦
          (WithLp.equiv (ENNReal.ofReal p) (Fin L → ℝ)).symm (fun z ↦ c z x)) ε‖ ≤
      3 * (L : ℝ) ^ (1 / p) := by
  let v : Fin N → PiLp (ENNReal.ofReal p) (fun _ : Fin L ↦ ℝ) := fun x ↦
    (WithLp.equiv (ENNReal.ofReal p) (Fin L → ℝ)).symm (fun z ↦ c z x)
  have hp_pos : 0 < p := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hnorm_p : ∀ ε : Fin N → Bool,
      ‖rademacherSum v ε‖ ^ p = ∑ z : Fin L, |∑ x : Fin N, boolSign (ε x) * c z x| ^ p :=
    fun ε ↦ by
      rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp_pos)]
      simp only [htoReal, Real.norm_eq_abs, one_div]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ ↦ by positivity),
        inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [rademacherSum_piLp_apply]
      rfl
  have h2pow : (0 : ℝ) < 2 ^ N := by positivity
  have hj1 := bool_mean_rpow_le hp1 (fun ε ↦ ‖rademacherSum v ε‖) (fun _ ↦ norm_nonneg _)
  have hcoord : ∀ z : Fin L,
      (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, |∑ x : Fin N, boolSign (ε x) * c z x| ^ p ≤
        3 ^ p := fun z ↦ by
    have hq : 1 ≤ 4 / p := (one_le_div hp_pos).mpr hp4
    have hj2 := bool_mean_rpow_le hq (fun ε ↦ |∑ x : Fin N, boolSign (ε x) * c z x| ^ p)
      (fun _ ↦ by positivity)
    have h4pow : ∀ ε : Fin N → Bool,
        (|∑ x : Fin N, boolSign (ε x) * c z x| ^ p) ^ (4 / p) =
          |∑ x : Fin N, boolSign (ε x) * c z x| ^ 4 := fun ε ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne', ← Real.rpow_natCast]
      norm_num
    rw [Finset.sum_congr rfl fun ε _ ↦ h4pow ε] at hj2
    have hkh := kahane_l4_l2 (c z)
    have hl2 : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum (c z) ε‖ ^ 2 ≤ 1 := by
      have heq : ∀ ε : Fin N → Bool, ‖rademacherSum (c z) ε‖ ^ 2 =
          (∑ x : Fin N, boolSign (ε x) * c z x) ^ 2 := fun ε ↦ by
        rw [rademacherSum_def]
        simp [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_congr rfl fun ε _ ↦ heq ε, rademacher_l2_scalar]
      exact hc z
    have hsqrt_le : Real.sqrt ((2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool,
        |∑ x : Fin N, boolSign (ε x) * c z x| ^ 4) ≤ 3 := by
      have heq4 : ∀ ε : Fin N → Bool, |∑ x : Fin N, boolSign (ε x) * c z x| ^ 4 =
          ‖rademacherSum (c z) ε‖ ^ 4 := fun ε ↦ by
        rw [rademacherSum_def]
        simp [smul_eq_mul, Real.norm_eq_abs]
      rw [Finset.sum_congr rfl fun ε _ ↦ heq4 ε]
      exact le_trans hkh (by linarith)
    have hl4 : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool,
        |∑ x : Fin N, boolSign (ε x) * c z x| ^ 4 ≤ 9 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hmean_p_nn : 0 ≤ (2 ^ N : ℝ)⁻¹ *
        ∑ ε : Fin N → Bool, |∑ x : Fin N, boolSign (ε x) * c z x| ^ p :=
      mul_nonneg (inv_nonneg.mpr h2pow.le) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hmean_p_nn (4 / p))
      (le_trans hj2 hl4) (by positivity : (0 : ℝ) ≤ p / 4)
    have hexp : (4 / p) * (p / 4) = 1 := by field_simp
    rw [← Real.rpow_mul hmean_p_nn, hexp, Real.rpow_one] at hrpow
    have h9 : (9 : ℝ) ^ (p / 4) ≤ 3 ^ p := by
      have h9eq : (9 : ℝ) ^ (p / 4) = (3 : ℝ) ^ (p / 2) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [h9eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith)
    exact le_trans hrpow h9
  have hsum_p : (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum v ε‖ ^ p ≤
      (L : ℝ) * 3 ^ p := by
    calc (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum v ε‖ ^ p
        = (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ∑ z : Fin L,
            |∑ x : Fin N, boolSign (ε x) * c z x| ^ p := by
          rw [Finset.sum_congr rfl fun ε _ ↦ hnorm_p ε]
      _ = ∑ z : Fin L, (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool,
            |∑ x : Fin N, boolSign (ε x) * c z x| ^ p := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _z : Fin L, (3 : ℝ) ^ p := Finset.sum_le_sum fun z _ ↦ hcoord z
      _ = (L : ℝ) * 3 ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmean_nn : 0 ≤ (2 ^ N : ℝ)⁻¹ * ∑ ε : Fin N → Bool, ‖rademacherSum v ε‖ :=
    mul_nonneg (inv_nonneg.mpr h2pow.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nn p)
    (le_trans hj1 hsum_p) (inv_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul hmean_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hfin
  refine le_trans hfin (le_of_eq ?_)
  rw [Real.mul_rpow (Nat.cast_nonneg L) (Real.rpow_nonneg (by norm_num) p),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv_cancel₀ hp_pos.ne',
    Real.rpow_one, one_div]
  ring

private theorem hadamard_τ_l2_le (k : ℕ) (z : Fin (d (k + 1))) :
    ∑ x : Fin (d k),
      ((d k : ℝ)⁻¹ * ∑ j : Fin (2 * M k), hadamardMat k (τIdx k j) x *
        boolSign (θSign k j) *
        hadamardMat (k + 1) (σIdx (k + 1) (πIdx k j)) z) ^ 2 ≤ 1 := by
  let a : Fin (2 * M k) → ℝ := fun j ↦
    boolSign (θSign k j) * hadamardMat (k + 1) (σIdx (k + 1) (πIdx k j)) z
  have ha_sq : ∀ j, a j ^ 2 = 1 := fun j ↦ by
    dsimp [a]
    rw [mul_pow, boolSign_sq, one_mul, ← sq_abs, abs_hadamardMat, one_pow]
  have hexp : ∀ x : Fin (d k),
      ((d k : ℝ)⁻¹ * ∑ j : Fin (2 * M k),
        hadamardMat k (τIdx k j) x * a j) ^ 2 =
      (d k : ℝ)⁻¹ ^ 2 * ∑ j1 : Fin (2 * M k), ∑ j2 : Fin (2 * M k),
        a j1 * a j2 * (hadamardMat k (τIdx k j1) x * hadamardMat k (τIdx k j2) x) := fun x ↦ by
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ ↦ by ring
  have hsum : ∑ x : Fin (d k),
      ((d k : ℝ)⁻¹ * ∑ j : Fin (2 * M k), hadamardMat k (τIdx k j) x * a j) ^ 2 =
      (d k : ℝ)⁻¹ * (2 * M k : ℝ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hexp x, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ j1 : Fin (2 * M k), ∑ x : Fin (d k), ∑ j2 : Fin (2 * M k),
          a j1 * a j2 * (hadamardMat k (τIdx k j1) x * hadamardMat k (τIdx k j2) x) =
        ∑ j1 : Fin (2 * M k), ∑ j2 : Fin (2 * M k),
          a j1 * a j2 *
            (∑ x : Fin (d k), hadamardMat k (τIdx k j1) x * hadamardMat k (τIdx k j2) x) := by
      refine Finset.sum_congr rfl fun j1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j2 _ ↦ by rw [← Finset.mul_sum]
    rw [hswap]
    have hdiag : ∀ j1 : Fin (2 * M k), ∑ j2 : Fin (2 * M k),
        a j1 * a j2 *
          (∑ x : Fin (d k), hadamardMat k (τIdx k j1) x * hadamardMat k (τIdx k j2) x) =
        (d k : ℝ) := fun j1 ↦ by
      have hterm : ∀ j2 : Fin (2 * M k),
          a j1 * a j2 *
            (∑ x : Fin (d k), hadamardMat k (τIdx k j1) x * hadamardMat k (τIdx k j2) x) =
          if j2 = j1 then (d k : ℝ) else 0 := fun j2 ↦ by
        rw [hadamardMat_row_ortho k (τIdx k j1) (τIdx k j2)]
        by_cases hj : j2 = j1
        · subst hj
          simp only [↓reduceIte]
          have hd_eq : (12 * 2 ^ k : ℝ) = (d k : ℝ) := by dsimp [d]; push_cast; ring
          rw [hd_eq, show a j2 * a j2 * (d k : ℝ) = a j2 ^ 2 * (d k : ℝ) by ring, ha_sq, one_mul]
        · have hne : τIdx k j1 ≠ τIdx k j2 := fun h ↦ hj (τIdx_inj k h).symm
          simp [hne, hj]
      rw [Finset.sum_congr rfl fun j2 _ ↦ hterm j2, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun j1 _ ↦ hdiag j1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    have hdk : (0 : ℝ) < d k := Nat.cast_pos.mpr (d_pos k)
    field_simp [hdk.ne']
  have hle1 : (d k : ℝ)⁻¹ * (2 * M k : ℝ) ≤ 1 := by
    have hdk : (0 : ℝ) < d k := Nat.cast_pos.mpr (d_pos k)
    rw [inv_mul_le_iff₀ hdk, mul_one]
    have hle : 2 * M k ≤ d k := by rw [d_def, M_def]; omega
    exact_mod_cast hle
  simpa [a, mul_assoc] using hsum.le.trans hle1

private theorem hadamard_σ_l2_le (m : ℕ) (z : Fin (d m)) :
    ∑ x : Fin (d (m + 1)),
      ((d (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
        hadamardMat (m + 1) (σIdx (m + 1) a) x *
        boolSign (θSign m ((πIdx m).symm a)) *
        hadamardMat m (τIdx m ((πIdx m).symm a)) z) ^ 2 ≤ 1 := by
  let b : Fin (M (m + 1)) → ℝ := fun a ↦
    boolSign (θSign m ((πIdx m).symm a)) * hadamardMat m (τIdx m ((πIdx m).symm a)) z
  have hb_sq : ∀ a, b a ^ 2 = 1 := fun a ↦ by
    dsimp [b]
    rw [mul_pow, boolSign_sq, one_mul, ← sq_abs, abs_hadamardMat, one_pow]
  have hexp : ∀ x : Fin (d (m + 1)),
      ((d (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
        hadamardMat (m + 1) (σIdx (m + 1) a) x * b a) ^ 2 =
      (d (m + 1) : ℝ)⁻¹ ^ 2 * ∑ a1 : Fin (M (m + 1)), ∑ a2 : Fin (M (m + 1)),
        b a1 * b a2 *
          (hadamardMat (m + 1) (σIdx (m + 1) a1) x * hadamardMat (m + 1) (σIdx (m + 1) a2) x) :=
    fun x ↦ by
      rw [mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ ↦ by ring
  have hsum : ∑ x : Fin (d (m + 1)),
      ((d (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
        hadamardMat (m + 1) (σIdx (m + 1) a) x * b a) ^ 2 =
      (d (m + 1) : ℝ)⁻¹ * (M (m + 1) : ℝ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ hexp x, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ a1 : Fin (M (m + 1)), ∑ x : Fin (d (m + 1)), ∑ a2 : Fin (M (m + 1)),
          b a1 * b a2 *
            (hadamardMat (m + 1) (σIdx (m + 1) a1) x *
              hadamardMat (m + 1) (σIdx (m + 1) a2) x) =
        ∑ a1 : Fin (M (m + 1)), ∑ a2 : Fin (M (m + 1)),
          b a1 * b a2 *
            (∑ x : Fin (d (m + 1)),
              hadamardMat (m + 1) (σIdx (m + 1) a1) x *
                hadamardMat (m + 1) (σIdx (m + 1) a2) x) := by
      refine Finset.sum_congr rfl fun a1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ ↦ by rw [← Finset.mul_sum]
    rw [hswap]
    have hdiag : ∀ a1 : Fin (M (m + 1)), ∑ a2 : Fin (M (m + 1)),
        b a1 * b a2 *
          (∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a1) x *
              hadamardMat (m + 1) (σIdx (m + 1) a2) x) =
        (d (m + 1) : ℝ) := fun a1 ↦ by
      have hterm : ∀ a2 : Fin (M (m + 1)),
          b a1 * b a2 *
            (∑ x : Fin (d (m + 1)),
              hadamardMat (m + 1) (σIdx (m + 1) a1) x *
                hadamardMat (m + 1) (σIdx (m + 1) a2) x) =
          if a2 = a1 then (d (m + 1) : ℝ) else 0 := fun a2 ↦ by
        rw [hadamardMat_row_ortho (m + 1) (σIdx (m + 1) a1) (σIdx (m + 1) a2)]
        by_cases ha : a2 = a1
        · subst ha
          simp only [↓reduceIte]
          have hd_eq : (12 * 2 ^ (m + 1) : ℝ) = (d (m + 1) : ℝ) := by
            rw [d_def]; push_cast; ring
          rw [hd_eq, show b a2 * b a2 * (d (m + 1) : ℝ) = b a2 ^ 2 * (d (m + 1) : ℝ) by ring,
            hb_sq, one_mul]
        · have hne : σIdx (m + 1) a1 ≠ σIdx (m + 1) a2 := fun h ↦ ha (σIdx_inj (m + 1) h).symm
          simp [hne, ha]
      rw [Finset.sum_congr rfl fun a2 _ ↦ hterm a2, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun a1 _ ↦ hdiag a1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdm : (0 : ℝ) < d (m + 1) := Nat.cast_pos.mpr (d_pos (m + 1))
    field_simp [hdm.ne']
  have hle1 : (d (m + 1) : ℝ)⁻¹ * (M (m + 1) : ℝ) ≤ 1 := by
    have hdm : (0 : ℝ) < d (m + 1) := Nat.cast_pos.mpr (d_pos (m + 1))
    rw [inv_mul_le_iff₀ hdm, mul_one]
    have hle : M (m + 1) ≤ d (m + 1) := by rw [d_def, M_def]; omega
    exact_mod_cast hle
  simpa [b, mul_assoc] using hsum.le.trans hle1

private theorem rademacherSum_davieU_coord (α : DavieParam) (k r : ℕ) (ε : Fin (d k) → Bool) :
    (rademacherSum (davieU α k) ε).1 r = rademacherSum (fun x ↦ (davieU α k x).1 r) ε := by
  rw [rademacherSum_def, rademacherSum_def]
  simp only [Submodule.coe_sum, SetLike.val_smul, lp_finset_sum_apply,
    lp.coeFn_smul, Pi.smul_apply]

private theorem norm_rademacherSum_davieU_self (α : DavieParam) (k : ℕ) (ε : Fin (d k) → Bool) :
    ‖(rademacherSum (davieU α k) ε).1 k‖ = (d k : ℝ) ^ (1 / α.1) := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have htoReal : (ENNReal.ofReal α.1).toReal = α.1 := ENNReal.toReal_ofReal hα.le
  rw [rademacherSum_davieU_coord, PiLp.norm_eq_sum (by rw [htoReal]; exact hα)]
  simp only [htoReal, Real.norm_eq_abs, one_div]
  have hval : ∀ y : Fin (d k), |rademacherSum (fun x ↦ (davieU α k x).1 k) ε y| = 1 := fun y ↦ by
    rw [rademacherSum_piLp_apply]
    have hterm : ∀ x : Fin (d k),
        boolSign (ε x) * ((davieU α k x).1 k) y = if x = y then boolSign (ε y) else 0 := fun x ↦ by
      rw [davieU_coord_self]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
    simp [abs_boolSign]
  simp only [hval, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private theorem davieU_zero_coord_one (α : DavieParam) (x : Fin (d 0)) (w : Fin (d 1)) :
    ((davieU α 0 x).1 1) w = (d 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0),
      hadamardMat 0 (τIdx 0 j) x * boolSign (θSign 0 j) *
        hadamardMat 1 (σIdx 1 (πIdx 0 j)) w := by
  rw [davieU_zero]
  simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
  have h0 : ∀ a : Fin (M 0), ((davieG0 α a).1 1) w = 0 := fun a ↦ by
    rw [davieG0_coord_ne α a (by omega)]
    rfl
  simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0,
    mul_zero, Finset.sum_const_zero, zero_add, davieGVec_coord_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem davieU_zero_coord_ne (α : DavieParam) (x : Fin (d 0)) {r : ℕ}
    (hr : r ∉ ({0, 1} : Finset ℕ)) : (davieU α 0 x).1 r = 0 := by
  have hr0 : r ≠ 0 := by intro h; subst h; simp at hr
  have hr1 : r ≠ 1 := by intro h; subst h; simp at hr
  ext y
  rw [davieU_zero]
  simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    PiLp.zero_apply]
  rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
  have h1 : ∀ a : Fin (M 0), ((davieG0 α a).1 r) y = 0 := fun a ↦ by
    rw [davieG0_coord_ne α a hr0]
    rfl
  have h2 : ∀ j : Fin (2 * M 0), ((davieGVec α 0 j).1 r) y = 0 := fun j ↦ by
    rw [davieGVec_coord_ne α 0 j hr0 hr1]
    rfl
  simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h1, h2,
    mul_zero, Finset.sum_const_zero, add_zero]

private theorem davieU_succ_coord_pred (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1)))
    (w : Fin (d m)) :
    ((davieU α (m + 1) x).1 m) w = (d (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
      hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a)) *
        hadamardMat m (τIdx m ((πIdx m).symm a)) w := by
  rw [davieU_succ]
  simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
  have h0 : ∀ j : Fin (2 * M (m + 1)), ((davieGVec α (m + 1) j).1 m) w = 0 := fun j ↦ by
    rw [davieGVec_coord_ne α (m + 1) j (by omega) (by omega)]
    rfl
  simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0,
    mul_zero, Finset.sum_const_zero, add_zero, davieGVec_coord_self]

private theorem davieU_succ_coord_succ (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1)))
    (w : Fin (d (m + 2))) :
    ((davieU α (m + 1) x).1 (m + 2)) w = (d (m + 1) : ℝ)⁻¹ * ∑ j : Fin (2 * M (m + 1)),
      hadamardMat (m + 1) (τIdx (m + 1) j) x * boolSign (θSign (m + 1) j) *
        hadamardMat (m + 2) (σIdx (m + 2) (πIdx (m + 1) j)) w := by
  rw [davieU_succ]
  simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
  have h0 : ∀ a : Fin (M (m + 1)),
      ((davieGVec α m ((πIdx m).symm a)).1 (m + 2)) w = 0 := fun a ↦ by
    rw [davieGVec_coord_ne α m ((πIdx m).symm a) (by omega) (by omega)]
    rfl
  simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0,
    mul_zero, Finset.sum_const_zero, zero_add, davieGVec_coord_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem davieU_succ_coord_ne (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1))) {r : ℕ}
    (hr : r ∉ ({m, m + 1, m + 2} : Finset ℕ)) : (davieU α (m + 1) x).1 r = 0 := by
  have hrm : r ≠ m := by intro h; subst h; simp at hr
  have hrm1 : r ≠ m + 1 := by intro h; subst h; simp at hr
  have hrm2 : r ≠ m + 2 := by intro h; subst h; simp at hr
  ext y
  rw [davieU_succ]
  simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    PiLp.zero_apply]
  rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
  have h1 : ∀ a : Fin (M (m + 1)),
      ((davieGVec α m ((πIdx m).symm a)).1 r) y = 0 := fun a ↦ by
    rw [davieGVec_coord_ne α m ((πIdx m).symm a) hrm hrm1]
    rfl
  have h2 : ∀ j : Fin (2 * M (m + 1)), ((davieGVec α (m + 1) j).1 r) y = 0 := fun j ↦ by
    rw [davieGVec_coord_ne α (m + 1) j hrm1 hrm2]
    rfl
  simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h1, h2,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- Uniform average Rademacher bound
`(2 ^ d k)⁻¹ ∑ ε, ‖rademacherSum (davieU α k) ε‖ ≤ 10 (d k)^(1/α)`. -/
theorem davieU_rademacher_avg_le (α : DavieParam) (k : ℕ) :
    (2 ^ d k : ℝ)⁻¹ * ∑ ε : Fin (d k) → Bool, ‖rademacherSum (davieU α k) ε‖ ≤
      10 * (d k : ℝ) ^ (1 / α.1) := by
  have hp1 : (1 : ℝ) ≤ α.1 := by linarith [α.2.1]
  have hp4 : α.1 ≤ 4 := by linarith [α.2.2]
  have hα_pos : 0 < α.1 := by linarith [α.2.1]
  have hinv_nn : 0 ≤ (1 / α.1 : ℝ) := by positivity
  have hinv_le : (1 / α.1 : ℝ) ≤ 1 := (div_le_one hα_pos).mpr hp1
  have h2rpow : (2 : ℝ) ^ (1 / α.1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv_le
  have hd_succ_rpow : ∀ n : ℕ, (d (n + 1) : ℝ) ^ (1 / α.1) ≤ 2 * (d n : ℝ) ^ (1 / α.1) := fun n ↦ by
    have hdeq : (d (n + 1) : ℝ) = 2 * (d n : ℝ) := by
      dsimp [d]; push_cast; ring
    rw [hdeq, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hd_mono : ∀ n : ℕ, (d n : ℝ) ^ (1 / α.1) ≤ (d (n + 1) : ℝ) ^ (1 / α.1) := fun n ↦ by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hinv_nn
    have hle : d n ≤ d (n + 1) := by dsimp [d]; omega
    exact_mod_cast hle
  cases k with
  | zero =>
      have hnorm_le : ∀ ε : Fin (d 0) → Bool,
          ‖rademacherSum (davieU α 0) ε‖ ≤
            ‖(rademacherSum (davieU α 0) ε).1 0‖ +
              ‖(rademacherSum (davieU α 0) ε).1 1‖ := fun ε ↦ by
        change ‖(rademacherSum (davieU α 0) ε).1‖ ≤ _
        have hsupp : ∀ r ∉ ({0, 1} : Finset ℕ),
            (rademacherSum (davieU α 0) ε).1 r = 0 := fun r hr ↦ by
          rw [rademacherSum_davieU_coord, rademacherSum_def]
          exact Finset.sum_eq_zero fun x _ ↦ by
            rw [davieU_zero_coord_ne α x hr, smul_zero]
        have hsum := lp_norm_le_sum_support {0, 1} (rademacherSum (davieU α 0) ε).1 hsupp
        simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] using hsum
      have havg0 : (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool,
          ‖(rademacherSum (davieU α 0) ε).1 0‖ = (d 0 : ℝ) ^ (1 / α.1) := by
        simp only [norm_rademacherSum_davieU_self, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ d 0 := by positivity
        field_simp [h2pos.ne']
      let c1 : Fin (d 1) → Fin (d 0) → ℝ := fun w x ↦
        (d 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x * boolSign (θSign 0 j) *
          hadamardMat 1 (σIdx 1 (πIdx 0 j)) w
      have hcoord1 : ∀ ε : Fin (d 0) → Bool, (rademacherSum (davieU α 0) ε).1 1 =
          rademacherSum (fun x : Fin (d 0) ↦
            (WithLp.equiv (ENNReal.ofReal α.1) (Fin (d 1) → ℝ)).symm
              (fun w ↦ c1 w x)) ε := fun ε ↦ by
        rw [rademacherSum_davieU_coord]
        ext w
        rw [rademacherSum_piLp_apply, rademacherSum_piLp_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact davieU_zero_coord_one α x w
      have havg1 : (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool,
          ‖(rademacherSum (davieU α 0) ε).1 1‖ ≤ 3 * (d 1 : ℝ) ^ (1 / α.1) := by
        rw [Finset.sum_congr rfl fun ε _ ↦ congrArg norm (hcoord1 ε)]
        exact piLp_rademacher_avg_le hp1 hp4 c1 (hadamard_τ_l2_le 0)
      have hsum_avg : (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool,
          ‖rademacherSum (davieU α 0) ε‖ ≤
            (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool,
              ‖(rademacherSum (davieU α 0) ε).1 0‖ +
            (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool,
              ‖(rademacherSum (davieU α 0) ε).1 1‖ := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hnorm_le ε) (by positivity)
      calc (2 ^ d 0 : ℝ)⁻¹ * ∑ ε : Fin (d 0) → Bool, ‖rademacherSum (davieU α 0) ε‖
          ≤ (d 0 : ℝ) ^ (1 / α.1) + 3 * (d 1 : ℝ) ^ (1 / α.1) := by linarith
        _ ≤ (d 0 : ℝ) ^ (1 / α.1) + 3 * (2 * (d 0 : ℝ) ^ (1 / α.1)) := by
            linarith [hd_succ_rpow 0]
        _ ≤ 10 * (d 0 : ℝ) ^ (1 / α.1) := by
            have hnn : 0 ≤ (d 0 : ℝ) ^ (1 / α.1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
  | succ m =>
      have hnorm_le : ∀ ε : Fin (d (m + 1)) → Bool,
          ‖rademacherSum (davieU α (m + 1)) ε‖ ≤
            ‖(rademacherSum (davieU α (m + 1)) ε).1 m‖ +
              (‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 1)‖ +
                ‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 2)‖) := fun ε ↦ by
        change ‖(rademacherSum (davieU α (m + 1)) ε).1‖ ≤ _
        have hsupp : ∀ r ∉ ({m, m + 1, m + 2} : Finset ℕ),
            (rademacherSum (davieU α (m + 1)) ε).1 r = 0 := fun r hr ↦ by
          rw [rademacherSum_davieU_coord, rademacherSum_def]
          exact Finset.sum_eq_zero fun x _ ↦ by
            rw [davieU_succ_coord_ne α m x hr, smul_zero]
        have hsum := lp_norm_le_sum_support {m, m + 1, m + 2}
          (rademacherSum (davieU α (m + 1)) ε).1 hsupp
        rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : m + 1 ≠ m + 2)] at hsum
        exact hsum
      let cm : Fin (d m) → Fin (d (m + 1)) → ℝ := fun w x ↦
        (d (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
          hadamardMat (m + 1) (σIdx (m + 1) a) x *
            boolSign (θSign m ((πIdx m).symm a)) *
            hadamardMat m (τIdx m ((πIdx m).symm a)) w
      have hcoordm : ∀ ε : Fin (d (m + 1)) → Bool, (rademacherSum (davieU α (m + 1)) ε).1 m =
          rademacherSum (fun x : Fin (d (m + 1)) ↦
            (WithLp.equiv (ENNReal.ofReal α.1) (Fin (d m) → ℝ)).symm
              (fun w ↦ cm w x)) ε := fun ε ↦ by
        rw [rademacherSum_davieU_coord]
        ext w
        rw [rademacherSum_piLp_apply, rademacherSum_piLp_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact davieU_succ_coord_pred α m x w
      have havgm : (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
          ‖(rademacherSum (davieU α (m + 1)) ε).1 m‖ ≤ 3 * (d m : ℝ) ^ (1 / α.1) := by
        rw [Finset.sum_congr rfl fun ε _ ↦ congrArg norm (hcoordm ε)]
        exact piLp_rademacher_avg_le hp1 hp4 cm (hadamard_σ_l2_le m)
      have havg_self : (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
          ‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 1)‖ = (d (m + 1) : ℝ) ^ (1 / α.1) := by
        simp only [norm_rademacherSum_davieU_self, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ d (m + 1) := by positivity
        field_simp [h2pos.ne']
      let cm2 : Fin (d (m + 2)) → Fin (d (m + 1)) → ℝ := fun w x ↦
        (d (m + 1) : ℝ)⁻¹ * ∑ j : Fin (2 * M (m + 1)),
          hadamardMat (m + 1) (τIdx (m + 1) j) x * boolSign (θSign (m + 1) j) *
            hadamardMat (m + 2) (σIdx (m + 2) (πIdx (m + 1) j)) w
      have hcoordm2 : ∀ ε : Fin (d (m + 1)) → Bool,
          (rademacherSum (davieU α (m + 1)) ε).1 (m + 2) =
          rademacherSum (fun x : Fin (d (m + 1)) ↦
            (WithLp.equiv (ENNReal.ofReal α.1) (Fin (d (m + 2)) → ℝ)).symm
              (fun w ↦ cm2 w x)) ε := fun ε ↦ by
        rw [rademacherSum_davieU_coord]
        ext w
        rw [rademacherSum_piLp_apply, rademacherSum_piLp_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact davieU_succ_coord_succ α m x w
      have havgm2 : (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
          ‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 2)‖ ≤
            3 * (d (m + 2) : ℝ) ^ (1 / α.1) := by
        rw [Finset.sum_congr rfl fun ε _ ↦ congrArg norm (hcoordm2 ε)]
        exact piLp_rademacher_avg_le hp1 hp4 cm2 (hadamard_τ_l2_le (m + 1))
      have hsum_avg : (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
          ‖rademacherSum (davieU α (m + 1)) ε‖ ≤
            (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
              ‖(rademacherSum (davieU α (m + 1)) ε).1 m‖ +
            ((2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
              ‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 1)‖ +
            (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
              ‖(rademacherSum (davieU α (m + 1)) ε).1 (m + 2)‖) := by
        rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hnorm_le ε) (by positivity)
      calc (2 ^ d (m + 1) : ℝ)⁻¹ * ∑ ε : Fin (d (m + 1)) → Bool,
            ‖rademacherSum (davieU α (m + 1)) ε‖
          ≤ 3 * (d m : ℝ) ^ (1 / α.1) + (d (m + 1) : ℝ) ^ (1 / α.1) +
              3 * (d (m + 2) : ℝ) ^ (1 / α.1) := by linarith
        _ ≤ 3 * (d (m + 1) : ℝ) ^ (1 / α.1) + (d (m + 1) : ℝ) ^ (1 / α.1) +
              3 * (2 * (d (m + 1) : ℝ) ^ (1 / α.1)) := by
            linarith [hd_mono m, hd_succ_rpow (m + 1)]
        _ = 10 * (d (m + 1) : ℝ) ^ (1 / α.1) := by ring

end JohnsonSzankowski

end NormedSpace
