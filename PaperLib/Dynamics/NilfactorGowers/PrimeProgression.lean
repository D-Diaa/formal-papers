module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
public import PaperLib.Dynamics.NilfactorGowers.DenseSzemeredi
public import PaperLib.Dynamics.NilfactorGowers.PrimeMajorant
public import PaperLib.Dynamics.NilfactorGowers.RelativeCounting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Szemerédi Theorem in the Primes via W-Trick and Transference

This module assembles the final ingredients of the Green–Tao proof:

1. `Dynamics.dense_zmodAPCount_pos` (Szemerédi's theorem + Varnavides counting on `ZMod N`),
2. `Dynamics.exists_nat_arithProg_of_genLinearForms` (relative transference + counting lemma),
3. `Dynamics.hasGenLinearFormsCond_gyMajorant` (Goldston–Yıldırım pseudorandom majorant),
4. Chebyshev's lower bound `Chebyshev.pi_ge_of_four_le` and W-trick pigeonholing over coprime
   residue classes modulo a primorial `W = primorial w`.

## Main declaration

* `Dynamics.exists_prime_arithProg_of_frequently_dense`: if a set `A ⊆ ℕ` satisfies
  `α * π(X) ≤ prefixCardIcc (A ∩ {p | Nat.Prime p}) X` for arbitrarily large `X`, then `A`
  contains `k`-term arithmetic progressions of primes with positive step for every `k ≥ 3`.
-/

@[expose] public section

namespace Dynamics

open Finset

/-! ### Section 1: Elementary Helper Bounds -/

private lemma coprime_residues_card {W : ℕ} (hW : 2 ≤ W) :
    ((Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W)).card = W.totient := by
  have hEq : (Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W) =
      (Finset.range W).filter W.Coprime := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hbW⟩, hcop⟩
      exact ⟨hbW, hcop.symm⟩
    · rintro ⟨hbW, hcop⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp [Nat.Coprime] at hcop
        omega
      exact ⟨⟨Nat.pos_of_ne_zero hb0, hbW⟩, hcop.symm⟩
  rw [hEq, Nat.totient_eq_card_coprime]

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {E : ℕ} (hE : 1 ≤ E) :
    (x ^ (1 / (E : ℝ))) ^ E = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hE0 : (E : ℝ) ≠ 0 := by positivity
  simp [hE0]

private lemma wTricked_div_le_gyMajorant {m W N R b : ℕ} [NeZero N] {κ : ℝ}
    (hm : 1 ≤ m) (hW : 1 ≤ W) (hb : 1 ≤ b) (hN : 1 < N) (hκ : 0 < κ)
    (hRN : (N : ℝ) ^ κ ≤ (R : ℝ)) (hWNb : W * N + b ≤ N ^ 2) (x : ZMod N) :
    ZMod.wTrickedVonMangoldt W N R b x / ((2 / κ) * gyNormConst m) ≤
      gyMajorant m W N R b x := by
  have hnorm_pos : 0 < gyNormConst m := gyNormConst_pos hm
  have hC_pos : 0 < (2 / κ) * gyNormConst m := by positivity
  have hχ0 : gyCutoff m 0 ≠ 0 := by rw [gyCutoff_zero]; norm_num
  have hχ : ∀ t : ℝ, 1 < t → gyCutoff m t = 0 := fun t ht ↦
    gyCutoff_eq_zero_of_ge_one hm ht.le
  have hbound := ZMod.wTrickedVonMangoldt_le_two_div_mul_sieveMajorant
    hW hb hN hκ hRN hWNb hχ0 hχ x
  rw [gyCutoff_zero, one_pow, mul_one] at hbound
  rw [gyMajorant_def, div_le_iff₀ hC_pos]
  calc ZMod.wTrickedVonMangoldt W N R b x
      ≤ (2 / κ) * ZMod.sieveMajorant W N R b (gyCutoff m) x := hbound
    _ = (gyNormConst m)⁻¹ * ZMod.sieveMajorant W N R b (gyCutoff m) x *
          ((2 / κ) * gyNormConst m) := by
        field_simp [hnorm_pos.ne', hκ.ne']

private lemma cutoff_bound {α κ : ℝ} {W k N R X : ℕ}
    (hα : 0 < α) (hW : 1 ≤ W) (hk : 1 ≤ k) (hN2 : 2 ≤ N) (hX16 : 16 ≤ X)
    (hκ_le : κ ≤ 1 / 2) (hR_le : (R : ℝ) ≤ 2 * (N : ℝ) ^ κ)
    (hN_le : N ≤ 2 * k * X)
    (hX_cut : (4 * (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) / ((α / 2) * Real.log 2)) ^ 4 ≤
      (X : ℝ)) :
    ((max (W * R + W) (Nat.sqrt X) : ℕ) : ℝ) ≤
      (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_real : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_real
  have hX_sqrt_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow hX_real.le (by norm_num)
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by
      have h1 : Nat.sqrt X ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
      exact_mod_cast h1
    have hsq2 : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
    nlinarith [sq_nonneg ((X : ℝ) ^ (1 / 2 : ℝ) - (Nat.sqrt X : ℝ)),
      Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ)]
  have hWR_le : ((W * R + W : ℕ) : ℝ) ≤
      (4 * (W : ℝ) * (k : ℝ) + (W : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hN_le_2kX : (N : ℝ) ≤ 2 * (k : ℝ) * (X : ℝ) := by exact_mod_cast hN_le
    have hN_rpow_le : (N : ℝ) ^ κ ≤ (2 * (k : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h2k_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
      have h2k_rpow : (2 * (k : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (k : ℝ) := by
        calc (2 * (k : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2k_ge1 (by norm_num)
          _ = 2 * (k : ℝ) := Real.rpow_one _
      calc (N : ℝ) ^ κ
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_real.le hκ_le
        _ ≤ (2 * (k : ℝ) * (X : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_2kX (by norm_num)
        _ = (2 * (k : ℝ)) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (Nat.cast_nonneg X)
        _ ≤ (2 * (k : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2k_rpow (by positivity)
    have hWR1 : (W : ℝ) * (R : ℝ) ≤
        (4 * (W : ℝ) * (k : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc (W : ℝ) * (R : ℝ)
          ≤ (W : ℝ) * (2 * (N : ℝ) ^ κ) :=
            mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ ≤ (W : ℝ) * (2 * ((2 * (k : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
        _ = (4 * (W : ℝ) * (k : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hW_le : (W : ℝ) ≤ (W : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      le_mul_of_one_le_right (by positivity) hX_sqrt_ge1
    push_cast
    linarith
  have hL_rpow : ((max (W * R + W) (Nat.sqrt X) : ℕ) : ℝ) ≤
      (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_max]
    refine max_le (by linarith) ?_
    calc (Nat.sqrt X : ℝ) ≤ 1 * (X : ℝ) ^ (1 / 2 : ℝ) := by simpa using hsqrt_le
      _ ≤ (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ 4 * (W : ℝ) * (k : ℝ) + (W : ℝ) := by positivity
          linarith
  have hlogX_le : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  let K : ℝ := 4 * (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) / ((α / 2) * Real.log 2)
  have hK_nn : 0 ≤ K := by positivity
  have hK_le : K ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : (K ^ 4) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hX_cut (by norm_num)
    have h3 : (K ^ 4) ^ (1 / 4 : ℝ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_nn]; norm_num
    linarith
  have hmul_le : ((max (W * R + W) (Nat.sqrt X) : ℕ) : ℝ) * Real.log (X : ℝ) ≤
      (α / 2) * Real.log 2 * (X : ℝ) := by
    have hX_split :
        (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      norm_num
    have hK_eq : 4 * (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) =
        K * ((α / 2) * Real.log 2) := by
      dsimp only [K]
      have hden : (α / 2) * Real.log 2 ≠ 0 := by positivity
      field_simp [hden]
    calc ((max (W * R + W) (Nat.sqrt X) : ℕ) : ℝ) * Real.log (X : ℝ)
        ≤ ((4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) * (X : ℝ) ^ (1 / 2 : ℝ)) *
            (4 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hL_rpow hlogX_le hlogX_pos.le (by positivity)
      _ = (4 * (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1)) *
            ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = ((α / 2) * Real.log 2) *
            ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * K) := by
          rw [hK_eq]; ring
      _ ≤ ((α / 2) * Real.log 2) *
            ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by
          gcongr
      _ = (α / 2) * Real.log 2 * (X : ℝ) := by rw [hX_split]
  rw [le_div_iff₀ hlogX_pos]
  linarith

/-! ### Section 2: W-Trick Pigeonhole Average and Diagonal Vanishing -/

private lemma exists_residue_avg_ge {A : Set ℕ} [DecidablePred (· ∈ A)] {α C_env : ℝ}
    (hα : 0 < α) (hC : 0 < C_env)
    {W N R M X : ℕ} [NeZero N]
    (hW : 2 ≤ W) (hM_eq : M = X / W + 1) (hMN : M ≤ N)
    (hX16 : 16 ≤ X)
    (hbig : (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤
      (((Finset.Icc 1 X).filter fun p ↦
        p ∈ A ∧ Nat.Prime p ∧ max (W * R + W) (Nat.sqrt X) < p).card : ℝ)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < W ∧ Nat.Coprime b W ∧
      (α * Real.log 2 / (4 * C_env)) * ((X : ℝ) / ((W : ℝ) * (N : ℝ))) ≤
        zmodAvgGF (fun x : ZMod N ↦
          if (W * x.val + b) ∈ A ∧ x.val < M then
            ZMod.wTrickedVonMangoldt W N R b x / C_env
          else 0) := by
  let L_cut : ℕ := max (W * R + W) (Nat.sqrt X)
  let B : Finset ℕ := (Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W)
  let S_big : Finset ℕ := (Finset.Icc 1 X).filter fun p ↦
    p ∈ A ∧ Nat.Prime p ∧ L_cut < p
  let f : ℕ → ZMod N → ℝ := fun b x ↦
    if (W * x.val + b) ∈ A ∧ x.val < M then
      ZMod.wTrickedVonMangoldt W N R b x / C_env
    else 0
  have hW_pos : 0 < W := by omega
  have hW_real : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hN_pos : 0 < N := NeZero.pos N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have htot_pos : 0 < W.totient := Nat.totient_pos.mpr hW_pos
  have hX_real : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_real
  -- Step 1: Lower bound `∑ p ∈ S_big, (φ(W) / W) * log p`.
  have hsum_S_ge : ((W.totient : ℝ) / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ) ≤
      ∑ p ∈ S_big, ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) := by
    have hterm : ∀ p ∈ S_big,
        ((W.totient : ℝ) / (W : ℝ)) * ((1 / 2 : ℝ) * Real.log (X : ℝ)) ≤
          ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) := by
      intro p hp
      have hp_gt : L_cut < p := (Finset.mem_filter.mp hp).2.2.2
      have hp_sqrt : Nat.sqrt X < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
      have hX_lt_sq : X < p ^ 2 := by
        have h1 : X < (Nat.sqrt X + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt X
        have h2 : (Nat.sqrt X + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_sqrt 2
        omega
      have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.log (p : ℝ) := by
        have hX_le : (X : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hX_lt_sq.le
        calc Real.log (X : ℝ)
            ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by positivity) hX_le
          _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; ring
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ((W.totient : ℝ) / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)
        = ((α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ)) *
            (((W.totient : ℝ) / (W : ℝ)) * ((1 / 2 : ℝ) * Real.log (X : ℝ))) := by
          field_simp [hlogX_pos.ne', hW_real.ne']; ring
      _ ≤ (S_big.card : ℝ) *
            (((W.totient : ℝ) / (W : ℝ)) * ((1 / 2 : ℝ) * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = ∑ _p ∈ S_big,
            ((W.totient : ℝ) / (W : ℝ)) * ((1 / 2 : ℝ) * Real.log (X : ℝ)) := by
          simp [Finset.sum_const]
      _ ≤ ∑ p ∈ S_big, ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) :=
          Finset.sum_le_sum hterm
  -- Step 2: Embed `S_big` into `B × ZMod N` via `p ↦ (p % W, p / W)`.
  let g : ℕ → ℕ × ZMod N := fun p ↦ (p % W, ((p / W : ℕ) : ZMod N))
  have hg_maps : ∀ p ∈ S_big, g p ∈ B ×ˢ (Finset.univ : Finset (ZMod N)) := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hp_prime : Nat.Prime p := hpf.2.2.1
    have hp_gt : L_cut < p := hpf.2.2.2
    have hp_gt_W : W < p := by
      have : W * R + W ≤ L_cut := le_max_left _ _
      omega
    have hnot_dvd : ¬ p ∣ W := fun hdvd ↦ not_le_of_gt hp_gt_W (Nat.le_of_dvd hW_pos hdvd)
    have hcop_pW : Nat.Coprime p W := hp_prime.coprime_iff_not_dvd.mpr hnot_dvd
    have hcop_mod : Nat.Coprime (p % W) W := by
      rw [Nat.Coprime, ← Nat.gcd_rec W p]
      exact hcop_pW.symm
    have hmod_pos : 1 ≤ p % W := by
      by_contra h0
      have hrem : p % W = 0 := by omega
      rw [hrem] at hcop_mod
      simp [Nat.Coprime] at hcop_mod
      omega
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hmod_pos, Nat.mod_lt p hW_pos⟩, hcop_mod⟩, Finset.mem_univ _⟩
  have hg_inj : Set.InjOn g (S_big : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1X : p₁ ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have h2X : p₂ ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2
    have hmod : p₁ % W = p₂ % W := congrArg Prod.fst hEq
    have hdiv_z : ((p₁ / W : ℕ) : ZMod N) = ((p₂ / W : ℕ) : ZMod N) := congrArg Prod.snd hEq
    have h1lt : p₁ / W < N := by
      have : p₁ / W ≤ X / W := Nat.div_le_div_right h1X
      omega
    have h2lt : p₂ / W < N := by
      have : p₂ / W ≤ X / W := Nat.div_le_div_right h2X
      omega
    have hdiv : p₁ / W = p₂ / W := by
      have hv := congrArg ZMod.val hdiv_z
      rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
    have hd1 := Nat.div_add_mod p₁ W
    have hd2 := Nat.div_add_mod p₂ W
    rw [← hd1, ← hd2, hdiv, hmod]
  have hg_val : ∀ p ∈ S_big,
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) = f (g p).1 (g p).2 * C_env := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpX : p ≤ X := (Finset.mem_Icc.mp hpf.1).2
    have hpA : p ∈ A := hpf.2.1
    have hpP : Nat.Prime p := hpf.2.2.1
    have hp_gt : W * R + W < p := lt_of_le_of_lt (le_max_left _ _) hpf.2.2.2
    have hdiv_ltM : p / W < M := by
      have : p / W ≤ X / W := Nat.div_le_div_right hpX
      omega
    have hdiv_ltN : p / W < N := lt_of_lt_of_le hdiv_ltM hMN
    have hval_eq : (((p / W : ℕ) : ZMod N)).val = p / W := ZMod.val_natCast_of_lt hdiv_ltN
    have hrecon : W * (p / W) + p % W = p := Nat.div_add_mod p W
    have hR_le : R ≤ p / W := by
      have hmod_lt : p % W < W := Nat.mod_lt p hW_pos
      nlinarith
    simp only [g, f, hval_eq, hrecon, hpA, hdiv_ltM, and_self, ↓reduceIte]
    rw [div_mul_cancel₀ _ hC.ne', ZMod.wTrickedVonMangoldt_of_le (by rwa [hval_eq]),
      hval_eq, hrecon, Nat.primeVonMangoldt_of_prime hpP]
  have hsum_le_B : ∑ p ∈ S_big, ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) ≤
      ∑ b ∈ B, ∑ x : ZMod N, f b x * C_env := by
    have h1 : ∑ p ∈ S_big, ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ) =
        ∑ q ∈ S_big.image g, f q.1 q.2 * C_env := by
      rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h ↦ hg_inj hp₁ hp₂ h)]
      exact Finset.sum_congr rfl hg_val
    have hsub : S_big.image g ⊆ B ×ˢ (Finset.univ : Finset (ZMod N)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact hg_maps p hp
    have hnonneg : ∀ q ∈ B ×ˢ (Finset.univ : Finset (ZMod N)), 0 ≤ f q.1 q.2 * C_env := by
      intro q _
      refine mul_nonneg ?_ hC.le
      dsimp only [f]
      split_ifs
      · exact div_nonneg (ZMod.wTrickedVonMangoldt_nonneg (by omega) R q.1 q.2) hC.le
      · exact le_rfl
    calc ∑ p ∈ S_big, ((W.totient : ℝ) / (W : ℝ)) * Real.log (p : ℝ)
        = ∑ q ∈ S_big.image g, f q.1 q.2 * C_env := h1
      _ ≤ ∑ q ∈ B ×ˢ (Finset.univ : Finset (ZMod N)), f q.1 q.2 * C_env :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ hnonneg q hq
      _ = ∑ b ∈ B, ∑ x : ZMod N, f b x * C_env := Finset.sum_product B Finset.univ _
  -- Step 3: Pigeonhole over the `φ(W)` coprime residues `b ∈ B`.
  have hB_card : B.card = W.totient := coprime_residues_card hW
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; exact htot_pos)
  have hsum_B_ge : (B.card : ℝ) * ((1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)) ≤
      ∑ b ∈ B, ∑ x : ZMod N, f b x * C_env := by
    have hEq : (B.card : ℝ) * ((1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)) =
        ((W.totient : ℝ) / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ) := by
      rw [hB_card]; ring
    rw [hEq]
    exact hsum_S_ge.trans hsum_le_B
  have hex : ∃ b ∈ B, (1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ) ≤
      ∑ x : ZMod N, f b x * C_env := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ B, ∑ x : ZMod N, f b x * C_env <
        ∑ _b ∈ B, ((1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hB_nonempty hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  rcases hex with ⟨b, hbB, hb_ge⟩
  have hbf := Finset.mem_filter.mp hbB
  have hb_ico := Finset.mem_Ico.mp hbf.1
  refine ⟨b, hb_ico.1, hb_ico.2, hbf.2, ?_⟩
  have hsum_mul : ∑ x : ZMod N, f b x * C_env = (∑ x : ZMod N, f b x) * C_env :=
    (Finset.sum_mul Finset.univ (f b) C_env).symm
  rw [hsum_mul] at hb_ge
  rw [zmodAvgGF_def]
  have hdiv : ((1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)) / (C_env * (N : ℝ)) ≤
      (∑ x : ZMod N, f b x) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_real]
    have h1 : (1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ) * (N : ℝ) ≤
        (∑ x : ZMod N, f b x) * C_env * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hb_ge hN_real.le
    linarith
  have hEq_lhs : (α * Real.log 2 / (4 * C_env)) * ((X : ℝ) / ((W : ℝ) * (N : ℝ))) =
      ((1 / (W : ℝ)) * (α * Real.log 2 / 4) * (X : ℝ)) / (C_env * (N : ℝ)) := by
    field_simp [hC.ne', hW_real.ne', hN_real.ne']
  rw [hEq_lhs]
  exact hdiv

private lemma diag_sum_lt {k W N R b : ℕ} [NeZero N] {C_env c : ℝ}
    (hk : 3 ≤ k) (hW : 1 ≤ W) (hN2 : 2 ≤ N) (hWNb : W * N + b ≤ N ^ 2)
    (hC : 0 < C_env) (hc : 0 < c)
    (hN_large : ((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2 < (N : ℝ))
    {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ ZMod.wTrickedVonMangoldt W N R b x / C_env) :
    (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2) < c / 2 := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    have hε : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
    have h := Real.log_le_rpow_div (Nat.cast_nonneg N) hε
    rwa [div_div_eq_mul_div, div_one, mul_comm] at h
  have hpt : ∀ a : ZMod N,
      f a ≤ (4 * (k : ℝ) / C_env) * (N : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    intro a
    have hwa : ZMod.wTrickedVonMangoldt W N R b a ≤ 2 * Real.log (N : ℝ) := by
      rw [ZMod.wTrickedVonMangoldt_def]
      split_ifs with hR
      · have htot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
          have h1 : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
          exact (div_le_one (by positivity : (0 : ℝ) < (W : ℝ))).mpr h1
        have hvm_le : Nat.primeVonMangoldt (W * a.val + b) ≤ 2 * Real.log (N : ℝ) := by
          have hle_N2 : W * a.val + b ≤ N ^ 2 := by
            have ha_lt : a.val < N := ZMod.val_lt a
            have : W * a.val ≤ W * N := Nat.mul_le_mul_left W ha_lt.le
            omega
          by_cases hp : (W * a.val + b).Prime
          · rw [Nat.primeVonMangoldt_of_prime hp]
            have hpos_val : (0 : ℝ) < ((W * a.val + b : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
            have hcast : ((W * a.val + b : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hle_N2
            calc Real.log ((W * a.val + b : ℕ) : ℝ)
                ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hpos_val hcast
              _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; ring
          · rw [Nat.primeVonMangoldt_of_not_prime hp]
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
            have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg this
            linarith
        calc ((W.totient : ℝ) / (W : ℝ)) * Nat.primeVonMangoldt (W * a.val + b)
            ≤ 1 * Nat.primeVonMangoldt (W * a.val + b) :=
              mul_le_mul_of_nonneg_right htot_le (Nat.primeVonMangoldt_nonneg _)
          _ = Nat.primeVonMangoldt (W * a.val + b) := one_mul _
          _ ≤ 2 * Real.log (N : ℝ) := hvm_le
      · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg this
        linarith
    calc f a ≤ ZMod.wTrickedVonMangoldt W N R b a / C_env := (hf a).2
      _ ≤ (2 * Real.log (N : ℝ)) / C_env := div_le_div_of_nonneg_right hwa hC.le
      _ ≤ (2 * (2 * (k : ℝ) * (N : ℝ) ^ (1 / (2 * (k : ℝ))))) / C_env := by gcongr
      _ = (4 * (k : ℝ) / C_env) * (N : ℝ) ^ (1 / (2 * (k : ℝ))) := by ring
  have hpow : ∀ a : ZMod N,
      (f a) ^ k ≤ (4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ) := by
    intro a
    have hrpow : ((N : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ k = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_real.le]
      congr 1
      field_simp [hk_pos.ne']
    calc (f a) ^ k
        ≤ ((4 * (k : ℝ) / C_env) * (N : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ k :=
          pow_le_pow_left₀ (hf a).1 (hpt a) k
      _ = (4 * (k : ℝ) / C_env) ^ k * ((N : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ k := mul_pow _ _ k
      _ = (4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hrpow]
  have hsum_le : (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2) ≤
      (4 * (k : ℝ) / C_env) ^ k / (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsum1 : ∑ a : ZMod N, (f a) ^ k ≤
        (N : ℝ) * ((4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      calc ∑ a : ZMod N, (f a) ^ k
          ≤ ∑ _a : ZMod N, ((4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun a _ ↦ hpow a
        _ = (N : ℝ) * ((4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ)) := by
            simp [Finset.sum_const, ZMod.card]
    have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hN_real]; norm_num
    have hsqrt_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_real _
    calc (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2)
        ≤ ((N : ℝ) * ((4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ))) /
            ((N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsum1 (by positivity)
      _ = (4 * (k : ℝ) / C_env) ^ k / (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [div_eq_div_iff (by positivity) hsqrt_pos.ne']
          calc (N : ℝ) * ((4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ (1 / 2 : ℝ)) *
                (N : ℝ) ^ (1 / 2 : ℝ)
              = (4 * (k : ℝ) / C_env) ^ k * (N : ℝ) *
                ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = (4 * (k : ℝ) / C_env) ^ k * (N : ℝ) ^ 2 := by rw [hsq]; ring
  have hsqrt_gt : (4 * (k : ℝ) / C_env) ^ k / (c / 2) < (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_real.le]; norm_num
    have hnn : 0 ≤ (4 * (k : ℝ) / C_env) ^ k / (c / 2) := by positivity
    have hsqrt_nn : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN_real.le _
    nlinarith [sq_nonneg ((N : ℝ) ^ (1 / 2 : ℝ) - (4 * (k : ℝ) / C_env) ^ k / (c / 2))]
  have hfinal : (4 * (k : ℝ) / C_env) ^ k / (N : ℝ) ^ (1 / 2 : ℝ) < c / 2 := by
    have hsqrt_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_real _
    rw [div_lt_iff₀ hsqrt_pos]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < c / 2)] at hsqrt_gt
    linarith
  exact lt_of_le_of_lt hsum_le hfinal

/-! ### Section 3: Relative Szemerédi Theorem in the Primes (`k ≥ 3`) -/

/-- **Green–Tao relative Szemerédi theorem for `k ≥ 3`** from frequent positive relative
density in the primes. -/
theorem exists_prime_arithProg_of_frequently_dense {A : Set ℕ} {α : ℝ} (hα : 0 < α)
    (hfreq : ∀ X₀ : ℕ, ∃ X ≥ X₀,
      α * (Nat.primeCounting X : ℝ) ≤
        (prefixCardIcc (A ∩ {p | Nat.Prime p}) X : ℝ))
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ Nat.Prime (a + i * d) := by
  classical
  -- Step 1: Fix structural constants depending only on `k` and `α`.
  let T : ℕ := k * 2 ^ (k - 1)
  have hT1 : 1 ≤ T := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let m : ℕ := 16 * T + 4
  have hm1 : 1 ≤ m := by omega
  let E : ℕ := 4 * T + 3
  have hE2 : 2 ≤ E := by omega
  let κ : ℝ := 1 / (E : ℝ)
  have hκ : 0 < κ := by positivity
  let C_env : ℝ := (2 / κ) * gyNormConst m
  have hC_pos : 0 < C_env := mul_pos (by positivity) (gyNormConst_pos hm1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := α * Real.log 2 / (16 * (k : ℝ) * C_env)
  have hδ : 0 < δ := by positivity
  -- Step 2: Obtain dense Szemerédi constant, transference threshold, and W-trick parameters.
  obtain ⟨c, N₀, hc, hdense⟩ := dense_zmodAPCount_pos k hk (half_pos hδ)
  obtain ⟨η, hη, htrans⟩ := exists_nat_arithProg_of_genLinearForms k hk hδ hc N₀ hdense
  obtain ⟨w₀, hw⟩ := hasGenLinearFormsCond_gyMajorant (2 * k) T k hη
  let w : ℕ := max w₀ 2
  let W : ℕ := primorial w
  have hW_pos : 0 < W := primorial_pos w
  have hW2 : 2 ≤ W := by
    have h2dvd : 2 ∣ W := (Nat.prime_two.dvd_primorial_iff).mpr (le_max_right w₀ 2)
    exact Nat.le_of_dvd hW_pos h2dvd
  have hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W := fun p hp hpw ↦
    (hp.dvd_primorial_iff).mpr hpw
  obtain ⟨R₀, hR₀⟩ := hw w (le_max_left w₀ 2) (by omega) hW_dvd
  -- Step 3: Compute an explicit threshold `X₀` and pick `X ≥ X₀` with dense primes in `A`.
  let F : ℕ := (k - 1).factorial
  have hF_pos : 0 < F := Nat.factorial_pos (k - 1)
  let K_cut : ℝ := 4 * (4 * (W : ℝ) * (k : ℝ) + (W : ℝ) + 1) / ((α / 2) * Real.log 2)
  let X_cut : ℕ := Nat.ceil (K_cut ^ 4) + 16
  let N_diag : ℕ := Nat.ceil (((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2) + 2
  let N_min : ℕ := max (max N₀ (max (W + 1) N_diag))
    (max (R₀ ^ E) (2 ^ ((4 * T + 2) * E)))
  let X₀ : ℕ := max X_cut (max (W * N_min) (W * (k + F + 1)))
  obtain ⟨X, hX_ge, hX_dense⟩ := hfreq X₀
  have hX16 : 16 ≤ X := by omega
  have hX_cut : X_cut ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_Nmin : W * N_min ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge
  have hX_WN : W * (k + F + 1) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge
  -- Step 4: Define `M`, `N`, `R` from `X` and verify all arithmetic hypotheses.
  let M : ℕ := X / W + 1
  let N : ℕ := (k * M / F + 1) * F + 1
  have hkMN : k * M ≤ N := by
    have hlt : k * M < (k * M / F + 1) * F := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hF_pos
    omega
  have hMN : M ≤ N := le_trans (Nat.le_mul_of_pos_left M (by omega)) hkMN
  have hN_min : N_min ≤ N := by
    have hdiv : N_min ≤ X / W :=
      (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hX_Nmin)
    omega
  have hN₀ : N₀ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_min
  have hW1_N : W + 1 ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN_min
  have hN_diag : N_diag ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN_min
  have hR₀E_N : R₀ ^ E ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_min
  have h2pow_N : 2 ^ ((4 * T + 2) * E) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_min
  have hN2 : 2 ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hN_cop : Nat.Coprime N F := by
    dsimp only [N]
    rw [add_comm, mul_comm _ F, Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_mul_left_right,
      Nat.gcd_one_right]
  have hWN_le : W * N ≤ 2 * k * X := by
    have hN_ub : N ≤ k * M + F + 1 := by
      have h1 : (k * M / F) * F ≤ k * M := Nat.div_mul_le_self (k * M) F
      dsimp only [N]
      nlinarith
    have hWdiv : W * (X / W) ≤ X := Nat.mul_div_le X W
    have hWM : W * (k * M) ≤ k * X + W * k := by
      dsimp only [M]
      nlinarith
    have hkX : W * (k + F + 1) ≤ k * X := le_trans hX_WN (Nat.le_mul_of_pos_left X (by omega))
    nlinarith
  let R : ℕ := Nat.floor ((N : ℝ) ^ κ) + 1
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_rpow_gt1 : (1 : ℝ) < (N : ℝ) ^ κ := Real.one_lt_rpow hN_real hκ
  have hRN : (N : ℝ) ^ κ ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ κ)
    dsimp only [R]; push_cast; linarith
  have hR_le_2 : (R : ℝ) ≤ 2 * (N : ℝ) ^ κ := by
    have hfl : (Nat.floor ((N : ℝ) ^ κ) : ℝ) ≤ (N : ℝ) ^ κ := Nat.floor_le (by positivity)
    dsimp only [R]; push_cast; linarith
  have hR2 : 2 ≤ R := by
    have h1 : 1 ≤ Nat.floor ((N : ℝ) ^ κ) :=
      Nat.le_floor (by rw [Nat.cast_one]; exact hN_rpow_gt1.le)
    omega
  have hR₀_le : R₀ ≤ R := by
    have hpow_le : ((R₀ : ℝ) ^ E) ≤ (N : ℝ) := by exact_mod_cast hR₀E_N
    have hrpow : (R₀ : ℝ) ≤ (N : ℝ) ^ κ := by
      have h1 : ((R₀ : ℝ) ^ E) ^ κ ≤ (N : ℝ) ^ κ :=
        Real.rpow_le_rpow (by positivity) hpow_le hκ.le
      have h2 : ((R₀ : ℝ) ^ E) ^ κ = (R₀ : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R₀)]
        have hE0 : (E : ℝ) ≠ 0 := by positivity
        dsimp only [κ]; simp [hE0]
      linarith
    have hlt : (R₀ : ℝ) < (R : ℝ) := lt_of_le_of_lt hrpow (by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ κ)
      dsimp only [R]; push_cast; exact this)
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hR_pow_N : R ^ (4 * T + 2) ≤ N := by
    have h2_le : ((2 : ℝ) ^ (4 * T + 2)) ≤ (N : ℝ) ^ κ := by
      have hpow : (((2 : ℝ) ^ (4 * T + 2)) ^ E) ≤ (N : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast h2pow_N
      have h1 : (((2 : ℝ) ^ (4 * T + 2)) ^ E) ^ κ ≤ (N : ℝ) ^ κ :=
        Real.rpow_le_rpow (by positivity) hpow hκ.le
      have h2 : (((2 : ℝ) ^ (4 * T + 2)) ^ E) ^ κ = (2 : ℝ) ^ (4 * T + 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hE0 : (E : ℝ) ≠ 0 := by positivity
        dsimp only [κ]; simp [hE0]
      linarith
    have hreal : ((R : ℝ) ^ (4 * T + 2)) ≤ (N : ℝ) := by
      calc (R : ℝ) ^ (4 * T + 2)
          ≤ (2 * (N : ℝ) ^ κ) ^ (4 * T + 2) := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_2 _
        _ = (2 : ℝ) ^ (4 * T + 2) * ((N : ℝ) ^ κ) ^ (4 * T + 2) := mul_pow _ _ _
        _ ≤ (N : ℝ) ^ κ * ((N : ℝ) ^ κ) ^ (4 * T + 2) :=
            mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = ((N : ℝ) ^ κ) ^ E := by
            conv_rhs => rw [show E = (4 * T + 2) + 1 by rfl, pow_succ']
        _ = (N : ℝ) := rpow_inv_nat_pow (Nat.cast_nonneg N) (by omega)
    exact_mod_cast hreal
  -- Step 5: Bound the truncation cutoff `L_cut` and apply Chebyshev's lower bound.
  let L_cut : ℕ := max (W * R + W) (Nat.sqrt X)
  have hκ_le : κ ≤ 1 / 2 := by
    dsimp only [κ]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact_mod_cast hE2
  have hN_le_2kX : N ≤ 2 * k * X := le_trans (Nat.le_mul_of_pos_left N hW_pos) hWN_le
  have hK_cut_le_X : K_cut ^ 4 ≤ (X : ℝ) := by
    have h1 : K_cut ^ 4 ≤ (Nat.ceil (K_cut ^ 4) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (K_cut ^ 4) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (K_cut ^ 4) ≤ X)
    linarith
  have hL_cut_le : (L_cut : ℝ) ≤ (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) :=
    cutoff_bound hα (by omega) (by omega) hN2 hX16 hκ_le hR_le_2 hN_le_2kX hK_cut_le_X
  have hbig : (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤
      (((Finset.Icc 1 X).filter fun p ↦
        p ∈ A ∧ Nat.Prime p ∧ L_cut < p).card : ℝ) := by
    have hcheb : (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ (Nat.primeCounting X : ℝ) :=
      Chebyshev.pi_ge_of_four_le (by omega)
    have hpref_eq : prefixCardIcc (A ∩ {p | Nat.Prime p}) X =
        ((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p).card := by
      rw [prefixCardIcc_eq_card_filter]
      rfl
    rw [hpref_eq] at hX_dense
    have hall : α * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) ≤
        (((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p).card : ℝ) :=
      (mul_le_mul_of_nonneg_left hcheb hα.le).trans hX_dense
    have hdiff_card : ((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p).card ≤
        ((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p ∧ L_cut < p).card + L_cut := by
      let S₁ := (Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p
      let S₂ := (Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p ∧ L_cut < p
      have hsub : S₁ ⊆ S₂ ∪ Finset.Icc 1 L_cut := by
        intro p hp
        have hpf := Finset.mem_filter.mp hp
        by_cases hgt : L_cut < p
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf.1, hpf.2.1, hpf.2.2, hgt⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpf.1).1, not_lt.mp hgt⟩)
      calc S₁.card ≤ (S₂ ∪ Finset.Icc 1 L_cut).card := Finset.card_le_card hsub
        _ ≤ S₂.card + (Finset.Icc 1 L_cut).card := Finset.card_union_le _ _
        _ = S₂.card + L_cut := by rw [Nat.card_Icc]; omega
    have hdiff_real : (((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p).card : ℝ) ≤
        (((Finset.Icc 1 X).filter fun p ↦ p ∈ A ∧ Nat.Prime p ∧ L_cut < p).card : ℝ) +
          (L_cut : ℝ) := by exact_mod_cast hdiff_card
    have hhalf : α * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) =
        (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) +
          (α / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by ring
    linarith
  -- Step 6: Pigeonhole to pick a good coprime residue `b`, then invoke relative transference.
  obtain ⟨b, hb1, hbW, hb_cop, havg_b⟩ :=
    exists_residue_avg_ge hα hC_pos hW2 rfl hMN hX16 hbig
  let ν : ZMod N → ℝ := gyMajorant m W N R b
  let f : ZMod N → ℝ := fun x ↦
    if (W * x.val + b) ∈ A ∧ x.val < M then
      ZMod.wTrickedVonMangoldt W N R b x / C_env
    else 0
  have hWNb : W * N + b ≤ N ^ 2 := by
    have hbN : b ≤ N := by omega
    have h1 : W * N + b ≤ (W + 1) * N := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left hbN (W * N)
    calc W * N + b ≤ (W + 1) * N := h1
      _ ≤ N * N := Nat.mul_le_mul_right N hW1_N
      _ = N ^ 2 := (sq N).symm
  have hν_nonneg : ∀ z, 0 ≤ ν z := fun z ↦ gyMajorant_nonneg hm1 (by omega) hR2 b z
  have hν_glf : HasGenLinearFormsCond (2 * k) T k η ν :=
    hR₀ hR₀_le hR_pow_N hb1 hb_cop
  have hf_bound : ∀ x, 0 ≤ f x ∧ f x ≤ ν x := by
    intro x
    dsimp only [f]
    split_ifs with hcond
    · exact ⟨div_nonneg (ZMod.wTrickedVonMangoldt_nonneg (by omega) R b x) hC_pos.le,
        wTricked_div_le_gyMajorant hm1 (by omega) hb1 (by omega) hκ hRN hWNb x⟩
    · exact ⟨le_rfl, hν_nonneg x⟩
  have hf_supp : ∀ x, 0 < f x → x.val < M := by
    intro x hx
    dsimp only [f] at hx
    split_ifs at hx with hcond
    · exact hcond.2
    · exact absurd hx (lt_irrefl 0)
  have hf_avg : δ ≤ zmodAvgGF f := by
    have hXWN : (1 : ℝ) / (2 * (k : ℝ)) ≤ (X : ℝ) / ((W : ℝ) * (N : ℝ)) := by
      have hcast : (W : ℝ) * (N : ℝ) ≤ 2 * (k : ℝ) * (X : ℝ) := by exact_mod_cast hWN_le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hle : δ ≤ (α * Real.log 2 / (4 * C_env)) * ((X : ℝ) / ((W : ℝ) * (N : ℝ))) := by
      calc δ = α * Real.log 2 / (16 * (k : ℝ) * C_env) := rfl
        _ ≤ (α * Real.log 2 / (4 * C_env)) * (1 / (2 * (k : ℝ))) := by
            have h1 : (α * Real.log 2 / (4 * C_env)) * (1 / (2 * (k : ℝ))) =
                α * Real.log 2 / (8 * (k : ℝ) * C_env) := by ring
            rw [h1]
            have hnum : 0 < α * Real.log 2 := by positivity
            have h8 : 0 < 8 * (k : ℝ) * C_env := by positivity
            have h16 : 8 * (k : ℝ) * C_env ≤ 16 * (k : ℝ) * C_env := by linarith
            exact div_le_div_of_nonneg_left hnum.le h8 h16
        _ ≤ (α * Real.log 2 / (4 * C_env)) * ((X : ℝ) / ((W : ℝ) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hXWN (by positivity)
    exact hle.trans havg_b
  have hdiag : (∑ a : ZMod N, (f a) ^ k) / ((N : ℝ) ^ 2) < c / 2 := by
    have hN_large : ((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2 < (N : ℝ) := by
      have h1 : ((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2 ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
      have hlt_diag : Nat.ceil (((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2) + 1 < N :=
        lt_of_lt_of_le (Nat.lt_succ_self _) hN_diag
      have h2 : (Nat.ceil (((4 * (k : ℝ) / C_env) ^ k / (c / 2)) ^ 2) : ℝ) + 1 < (N : ℝ) := by
        exact_mod_cast hlt_diag
      linarith
    refine diag_sum_lt (R := R) hk (by omega) hN2 hWNb hC_pos hc hN_large fun x ↦ ?_
    dsimp only [f]
    split_ifs
    · exact ⟨div_nonneg (ZMod.wTrickedVonMangoldt_nonneg (by omega) R b x) hC_pos.le, le_rfl⟩
    · exact ⟨le_rfl, div_nonneg (ZMod.wTrickedVonMangoldt_nonneg (by omega) R b x) hC_pos.le⟩
  obtain ⟨a, d, hd, hap⟩ :=
    htrans hN₀ hN_cop hkMN hν_nonneg hν_glf hf_bound hf_supp hf_avg hdiag
  -- Step 7: Lift the `k`-AP `(a + i * d)` back to `(W * a + b) + i * (W * d)` in `A ∩ Primes`.
  refine ⟨W * a + b, W * d, Nat.mul_pos hW_pos hd, fun i hi ↦ ?_⟩
  obtain ⟨hltM, hpos⟩ := hap i hi
  have hltN : a + i * d < N := lt_of_lt_of_le hltM hMN
  let x : ZMod N := ((a + i * d : ℕ) : ZMod N)
  have hx_val : x.val = a + i * d := ZMod.val_natCast_of_lt hltN
  have hrecon : (W * a + b) + i * (W * d) = W * x.val + b := by rw [hx_val]; ring
  rw [hrecon]
  dsimp only [f] at hpos
  split_ifs at hpos with hcond
  · have hwm_pos : 0 < ZMod.wTrickedVonMangoldt W N R b x :=
      (div_pos_iff_of_pos_right hC_pos).mp hpos
    exact ⟨hcond.1, ((ZMod.wTrickedVonMangoldt_pos_iff (by omega) x).mp hwm_pos).2⟩
  · exact absurd hpos (lt_irrefl 0)

end Dynamics
