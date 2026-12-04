/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Right-Coset Decomposition and Exact Degree of $T_1(p^2)$

Constructs the complete system of $p(1 + p + p^2 + p^3)$ upper-triangular right-coset
representatives for the degree-$p^2$ Andrianov Hecke operator
$T_1(p^2) = \Gamma_0^{(2)}(N) \mathrm{diag}(1, p, p^2, p) \Gamma_0^{(2)}(N)$ at every good prime
$p \nmid N$:
* Explicit factorizations inside $\Gamma_0^{(2)}(N) \mathrm{diag}(1, p, p^2, p) \Gamma_0^{(2)}(N)$
  across the three Hermite normal-form strata of sizes $p + 1$, $p^2 - 1$, and $p^3 + p^4$.
* Pairwise disjointness of all $p(1 + p + p^2 + p^3)$ right cosets.
* Injective row-$0$ projective-phase invariant
  $\Gamma_{g_1} \backslash \Gamma_0^{(2)}(N) \hookrightarrow \mathbb{P}^3(\mathbb{F}_p) \times
  \mathbb{F}_p$ proving both finiteness and the sharp upper bound
  $\deg T_1(p^2) \le p(1 + p + p^2 + p^3)$.
* Complete exhaustiveness and exact degree identity
  $\deg T_1(p^2) = p(1 + p + p^2 + p^3)$ by finite pigeonhole.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften **286**, Springer-Verlag, Berlin, 1987, Chapters 3--4.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter IV.
-/

public section

noncomputable section

open Matrix Subgroup
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoset
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree

/-! ### 1. Explicit Right-Coset Representatives and Disjointness for $T_1(p^2)$ -/

section HeckeT1Cosets

/-- Index type for the $p(1 + p + p^2 + p^3)$ right cosets of $T_1(p^2)$. -/
inductive PetT1Idx (p : ℕ) : Type
  | a0 : PetT1Idx p
  | a1 (a : Fin p) : PetT1Idx p
  | b1 (c : Fin (p - 1)) : PetT1Idx p
  | b2 (c : Fin (p - 1)) (t : Fin p) : PetT1Idx p
  | c1 (b₀ : Fin (p ^ 2)) (b₁ : Fin p) : PetT1Idx p
  | c2 (a : Fin p) (b₀ : Fin (p ^ 2)) (b₁ : Fin p) : PetT1Idx p
  deriving DecidableEq

/-- Canonical equivalence of `PetT1Idx p` with a finite sum of products. -/
@[expose]
def petT1IdxEquiv (p : ℕ) :
    PetT1Idx p ≃
      Unit ⊕ Fin p ⊕ Fin (p - 1) ⊕ (Fin (p - 1) × Fin p) ⊕
        (Fin (p ^ 2) × Fin p) ⊕ (Fin p × Fin (p ^ 2) × Fin p) where
  toFun
    | .a0 => Sum.inl ()
    | .a1 a => Sum.inr (Sum.inl a)
    | .b1 c => Sum.inr (Sum.inr (Sum.inl c))
    | .b2 c t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t))))
    | .c1 b₀ b₁ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b₀, b₁)))))
    | .c2 a b₀ b₁ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b₀, b₁)))))
  invFun
    | Sum.inl () => .a0
    | Sum.inr (Sum.inl a) => .a1 a
    | Sum.inr (Sum.inr (Sum.inl c)) => .b1 c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t)))) => .b2 c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b₀, b₁))))) => .c1 b₀ b₁
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b₀, b₁))))) => .c2 a b₀ b₁
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | a | c | ⟨c, t⟩ | ⟨b₀, b₁⟩ | ⟨a, b₀, b₁⟩ <;> rfl

instance instFintypeT1CosetIndex (p : ℕ) : Fintype (PetT1Idx p) :=
  Fintype.ofEquiv _ (petT1IdxEquiv p).symm

theorem card_petT1Idx {p : ℕ} (hp : 1 ≤ p) :
    Fintype.card (PetT1Idx p) = p * (1 + p + p ^ 2 + p ^ 3) := by
  rw [Fintype.card_congr (petT1IdxEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  zify [hp]; ring

/-- Explicit upper-triangular right-coset representatives for $T_1(p^2)$ of similitude $p^2$. -/
@[expose]
def petT1Rep (p : ℕ) (hp : 0 < p) : PetT1Idx p → GSp4Pos ℚ
  | .a0 =>
      upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ) ^ 2] 0 !![(p : ℚ), 0; 0, 1]
        ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two])
        (by simp)
  | .a1 a =>
      upperTriGSp4 !![(p : ℚ) ^ 2, 0; -(a.1 : ℚ) * (p : ℚ), (p : ℚ)] 0
        !![1, (a.1 : ℚ); 0, (p : ℚ)] ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two]; ring)
        (by simp)
  | .b1 c =>
      upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ)] !![0, 0; 0, ((c.1 + 1 : ℕ) : ℚ)]
        !![(p : ℚ), 0; 0, (p : ℚ)] ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
  | .b2 c t =>
      let cv : ℚ := ((c.1 + 1 : ℕ) : ℚ)
      let tv : ℚ := (t.1 : ℚ)
      upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ)]
        !![cv, cv * tv; cv * tv, cv * tv ^ 2]
        !![(p : ℚ), 0; 0, (p : ℚ)] ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm])
  | .c1 b₀ b₁ =>
      upperTriGSp4 !![1, 0; 0, (p : ℚ)]
        !![(b₀.1 : ℚ), (b₁.1 : ℚ); (p : ℚ) * (b₁.1 : ℚ), 0]
        !![(p : ℚ) ^ 2, 0; 0, (p : ℚ)] ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two] <;> ring)
  | .c2 a b₀ b₁ =>
      upperTriGSp4 !![(p : ℚ), 0; -(a.1 : ℚ), 1]
        !![0, (p : ℚ) * (b₁.1 : ℚ);
           (b₁.1 : ℚ), (a.1 : ℚ) * (b₁.1 : ℚ) + (b₀.1 : ℚ)]
        !![(p : ℚ), (a.1 : ℚ) * (p : ℚ); 0, (p : ℚ) ^ 2]
        ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp) 2)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two]; ring)
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_two] <;> ring)

theorem t1CosetRep_a0_val (p : ℕ) (hp : 0 < p) :
    (petT1Rep p hp .a0).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; 0, (p : ℚ) ^ 2] 0 0 !![(p : ℚ), 0; 0, 1] := rfl

theorem t1CosetRep_a1_val (p : ℕ) (hp : 0 < p) (a : Fin p) :
    (petT1Rep p hp (.a1 a)).1 =
      Matrix.fromBlocks !![(p : ℚ) ^ 2, 0; -(a.1 : ℚ) * (p : ℚ), (p : ℚ)] 0 0
        !![1, (a.1 : ℚ); 0, (p : ℚ)] := rfl

theorem t1CosetRep_b1_val (p : ℕ) (hp : 0 < p) (c : Fin (p - 1)) :
    (petT1Rep p hp (.b1 c)).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; 0, (p : ℚ)] !![0, 0; 0, ((c.1 + 1 : ℕ) : ℚ)] 0
        !![(p : ℚ), 0; 0, (p : ℚ)] := rfl

theorem t1CosetRep_b2_val (p : ℕ) (hp : 0 < p) (c : Fin (p - 1)) (t : Fin p) :
    (petT1Rep p hp (.b2 c t)).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; 0, (p : ℚ)]
        !![((c.1 + 1 : ℕ) : ℚ), ((c.1 + 1 : ℕ) : ℚ) * (t.1 : ℚ);
           ((c.1 + 1 : ℕ) : ℚ) * (t.1 : ℚ), ((c.1 + 1 : ℕ) : ℚ) * (t.1 : ℚ) ^ 2] 0
        !![(p : ℚ), 0; 0, (p : ℚ)] := rfl

theorem t1CosetRep_c1_val (p : ℕ) (hp : 0 < p) (b₀ : Fin (p ^ 2)) (b₁ : Fin p) :
    (petT1Rep p hp (.c1 b₀ b₁)).1 =
      Matrix.fromBlocks !![1, 0; 0, (p : ℚ)]
        !![(b₀.1 : ℚ), (b₁.1 : ℚ); (p : ℚ) * (b₁.1 : ℚ), 0] 0
        !![(p : ℚ) ^ 2, 0; 0, (p : ℚ)] := rfl

theorem t1CosetRep_c2_val (p : ℕ) (hp : 0 < p) (a : Fin p) (b₀ : Fin (p ^ 2)) (b₁ : Fin p) :
    (petT1Rep p hp (.c2 a b₀ b₁)).1 =
      Matrix.fromBlocks !![(p : ℚ), 0; -(a.1 : ℚ), 1]
        !![0, (p : ℚ) * (b₁.1 : ℚ);
           (b₁.1 : ℚ), (a.1 : ℚ) * (b₁.1 : ℚ) + (b₀.1 : ℚ)] 0
        !![(p : ℚ), (a.1 : ℚ) * (p : ℚ); 0, (p : ℚ) ^ 2] := rfl

@[simp]
theorem petT1Rep_similitude (p : ℕ) (hp : 0 < p) (i : PetT1Idx p) :
    gspSimilitude (petT1Rep p hp i).1 = (p : ℚ) ^ 2 := by
  cases i <;> refine gspSimilitude_eq_of_eq ?_ <;>
    (dsimp only [petT1Rep]; rw [upperTriGSp4_val, symplectic_fromBlocks_iff])
  · exact ⟨by simp, by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]⟩
  · exact ⟨by simp, by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]; ring⟩
  · exact ⟨by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm],
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]⟩
  · exact ⟨by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm],
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]⟩
  · exact ⟨by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two] <;> ring,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]⟩
  · exact ⟨by simp,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two] <;> ring,
      by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two]; ring⟩

private lemma b_block_factor (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (c : Fin (p - 1)) :
    ∃ g₁ g₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ g₂.1 =
        upperTriGSp4 !![(p : ℚ), 0; 0, (p : ℚ)] !![((c.1 + 1 : ℕ) : ℚ), 0; 0, 0]
          !![(p : ℚ), 0; 0, (p : ℚ)] ((p : ℚ) ^ 2) (pow_pos (Nat.cast_pos.mpr hp.pos) 2)
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, pow_two])
          (by ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, mul_comm]) := by
  have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hN
  have hc_ndvd : ¬ p ∣ (c.1 + 1) := by
    intro hd; have := Nat.le_of_dvd (Nat.succ_pos _) hd; omega
  have hcopc : Nat.Coprime p (N * (c.1 + 1)) :=
    hcop.mul_right (hp.coprime_iff_not_dvd.mpr hc_ndvd)
  let d₂ : ℤ := Nat.gcdA p (N * (c.1 + 1))
  let c₂ : ℤ := -Nat.gcdB p (N * (c.1 + 1))
  have hb : (p : ℤ) * d₂ - (N : ℤ) * ((c.1 + 1 : ℕ) : ℤ) * c₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab p (N * (c.1 + 1))
    rw [hcopc.gcd_eq_one, Nat.cast_one] at h
    dsimp only [d₂, c₂]; push_cast at h ⊢; linarith
  have hbQ : (p : ℚ) * (d₂ : ℚ) - (N : ℚ) * ((c.1 + 1 : ℕ) : ℚ) * (c₂ : ℚ) = 1 := by
    exact_mod_cast hb
  let g₁ := gamma0Embed0 N 1 0 (-(p : ℤ) * c₂) 1 (by ring)
  let g₂ := gamma0Embed0 N (p : ℤ) ((c.1 + 1 : ℕ) : ℤ) c₂ d₂ (by linarith)
  refine ⟨g₁, g₂, ?_⟩
  apply Subtype.ext
  change (g₁.1.1.map (Int.castRingHom ℚ) * (petDiagT1 p hp.pos).1) *
      g₂.1.1.map (Int.castRingHom ℚ) = _
  simp only [g₁, g₂, gamma0Embed0_val, heckeDiagT1_val, upperTriGSp4_val,
    Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
  push_cast at hbQ
  congr 1
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · ext r s; fin_cases r <;> fin_cases s
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext r s; fin_cases r <;> fin_cases s
    · change _ = (p : ℚ)
      trans (-(N : ℚ) * (p : ℚ) * (c₂ : ℚ) * ((c.1 : ℚ) + 1) + (p : ℚ) ^ 2 * (d₂ : ℚ))
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_add]; ring
      · linear_combination (p : ℚ) * hbQ
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every `petT1Rep` lies in $\Gamma_0^{(2)}(N) \cdot \mathrm{diag}(1,p,p^2,p) \cdot
\Gamma_0^{(2)}(N)$ at every good prime $p \nmid N$. -/
theorem petT1Rep_mem_doubleCoset (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (i : PetT1Idx p) :
    ∃ γ₁ γ₂ : Gamma0Siegel N,
      sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
        petT1Rep p hp.pos i := by
  have hsiSwap : ((sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹).1 =
      sympInvMat (sp4IntToGSp4Pos ℚ (gamma0Swap N).1).1 := by
    rw [gsp4Pos_inv_val, gspSimilitude_sp4Int_rat, inv_one, one_smul]
  cases i with
  | a0 =>
    obtain ⟨γ₁, γ₂, h⟩ := sympInv_mem_doubleCoset_T1 N p hp hN
    refine ⟨gamma0Swap N * γ₁, γ₂ * (gamma0Swap N)⁻¹, ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (gamma0Swap N * γ₁).1 * petDiagT1 p hp.pos *
        sp4IntToGSp4Pos ℚ (γ₂ * (gamma0Swap N)⁻¹).1 =
        sp4IntToGSp4Pos ℚ (gamma0Swap N).1 * sympInv (petDiagT1 p hp.pos) *
          (sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      rw [← h]; group
    rw [hmul, sympInv_heckeDiagT1]
    apply Subtype.ext
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hsiSwap]
    change ((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * _) *
        sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) = _
    simp only [gamma0Swap_val, heckeDiag_val, petT1Rep, upperTriGSp4_val,
      Matrix.fromBlocks_map, sympInvMat_fromBlocks, Matrix.fromBlocks_multiply]
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
  | a1 a =>
    obtain ⟨γ₁, γ₂, h⟩ := sympInv_mem_doubleCoset_T1 N p hp hN
    let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1] (by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨γ₁, γ₂ * l, ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 p hp.pos *
        sp4IntToGSp4Pos ℚ (γ₂ * l).1 =
        sympInv (petDiagT1 p hp.pos) * sp4IntToGSp4Pos ℚ l.1 := by
      simp only [Subgroup.coe_mul, map_mul, ← mul_assoc, h]
    rw [hmul, sympInv_heckeDiagT1]
    apply Subtype.ext
    change _ * l.1.1.map (Int.castRingHom ℚ) = _
    simp only [l, gamma0Levi_val, heckeDiag_val, petT1Rep, upperTriGSp4_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    have hpa : (p : ℚ) * (a.1 : ℚ) = (a.1 : ℚ) * (p : ℚ) := mul_comm _ _
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hpa])
  | b1 c =>
    obtain ⟨g₁, g₂, hmid⟩ := b_block_factor N p hp hN c
    refine ⟨gamma0Swap N * g₁, g₂ * (gamma0Swap N)⁻¹, ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (gamma0Swap N * g₁).1 * petDiagT1 p hp.pos *
        sp4IntToGSp4Pos ℚ (g₂ * (gamma0Swap N)⁻¹).1 =
        sp4IntToGSp4Pos ℚ (gamma0Swap N).1 *
          (sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ g₂.1) *
          (sp4IntToGSp4Pos ℚ (gamma0Swap N).1)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group
    rw [hmul, hmid]
    apply Subtype.ext
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hsiSwap]
    change ((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * _) *
        sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) = _
    simp only [gamma0Swap_val, petT1Rep, upperTriGSp4_val,
      Matrix.fromBlocks_map, sympInvMat_fromBlocks, Matrix.fromBlocks_multiply]
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
  | b2 c t =>
    obtain ⟨g₁, g₂, hmid⟩ := b_block_factor N p hp hN c
    let vL := gamma0Levi N !![1, 0; (t.1 : ℤ), 1] !![1, -(t.1 : ℤ); 0, 1] (by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    let vR := gamma0Levi N !![1, 0; -(t.1 : ℤ), 1] !![1, (t.1 : ℤ); 0, 1] (by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨vL * g₁, g₂ * vR, ?_⟩
    have hmul : sp4IntToGSp4Pos ℚ (vL * g₁).1 * petDiagT1 p hp.pos *
        sp4IntToGSp4Pos ℚ (g₂ * vR).1 =
        sp4IntToGSp4Pos ℚ vL.1 *
          (sp4IntToGSp4Pos ℚ g₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ g₂.1) *
          sp4IntToGSp4Pos ℚ vR.1 := by
      simp only [Subgroup.coe_mul, map_mul]; group
    rw [hmul, hmid]
    apply Subtype.ext
    change (vL.1.1.map (Int.castRingHom ℚ) * _) * vR.1.1.map (Int.castRingHom ℚ) = _
    simp only [vL, vR, gamma0Levi_val, petT1Rep, upperTriGSp4_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring)
  | c1 b₀ b₁ =>
    let u := gamma0Upper N !![(b₀.1 : ℤ), (b₁.1 : ℤ); (b₁.1 : ℤ), 0]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    refine ⟨1, u, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_one, map_one, one_mul]
    change (petDiagT1 p hp.pos).1 * u.1.1.map (Int.castRingHom ℚ) = _
    simp only [u, gamma0Upper_val, heckeDiagT1_val, petT1Rep, upperTriGSp4_val,
      Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
  | c2 a b₀ b₁ =>
    let u := gamma0Upper N !![(b₀.1 : ℤ), -(b₁.1 : ℤ); -(b₁.1 : ℤ), 0]
      (by ext r s; fin_cases r <;> fin_cases s <;> rfl)
    let l := gamma0Levi N !![1, 0; -(a.1 : ℤ), 1] !![1, (a.1 : ℤ); 0, 1] (by
      ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply])
    refine ⟨gamma0Swap N, u * (gamma0Swap N)⁻¹ * l, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, gsp4Pos_mul_val, hsiSwap]
    change (((gamma0Swap N).1.1.map (Int.castRingHom ℚ) * (petDiagT1 p hp.pos).1) *
        (u.1.1.map (Int.castRingHom ℚ) *
          sympInvMat ((gamma0Swap N).1.1.map (Int.castRingHom ℚ)) *
          l.1.1.map (Int.castRingHom ℚ))) = _
    simp only [u, l, gamma0Swap_val, gamma0Upper_val, gamma0Levi_val, heckeDiagT1_val,
      petT1Rep, upperTriGSp4_val, Matrix.fromBlocks_map, sympInvMat_fromBlocks,
      Matrix.fromBlocks_multiply]
    have hba : (b₁.1 : ℚ) * (a.1 : ℚ) = (a.1 : ℚ) * (b₁.1 : ℚ) := mul_comm _ _
    have hpa : (p : ℚ) * (a.1 : ℚ) = (a.1 : ℚ) * (p : ℚ) := mul_comm _ _
    congr 1 <;> (
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hba, hpa])

/-- Pairwise disjointness of all $p(1 + p + p^2 + p^3)$ right cosets of $T_1(p^2)$. -/
theorem t1CosetRep_disjoint (N p : ℕ) (hp : Nat.Prime p) (i j : PetT1Idx p)
    (h : petT1Rep p hp.pos i * (petT1Rep p hp.pos j)⁻¹ ∈ gamma0SiegelRat N) : i = j := by
  have hp0 : 0 < p := hp.pos
  have hp2 : 0 < p ^ 2 := pow_pos hp0 2
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  obtain ⟨γ, _, hγ⟩ := h
  have hent : ∀ r s, ∃ z : ℤ,
      (petT1Rep p hp0 i * (petT1Rep p hp0 j)⁻¹).1 r s = (z : ℚ) := fun r s ↦
    ⟨γ.1 r s, by rw [← hγ]; rfl⟩
  have hEntry : ∀ r s,
      (petT1Rep p hp0 i * (petT1Rep p hp0 j)⁻¹).1 r s =
        ((petT1Rep p hp0 i).1 * sympInvMat (petT1Rep p hp0 j).1) r s / ((p : ℚ) ^ 2) :=
    fun r s ↦ by
      rw [gsp4Pos_mul_val, gsp4Pos_inv_val, petT1Rep_similitude, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hndvd : ¬ (p : ℤ) ∣ (1 : ℤ) := fun hd ↦ by
    have := Int.le_of_dvd zero_lt_one hd; have := hp.one_lt; omega
  have hfail1 : ∀ r s,
      (petT1Rep p hp0 i * (petT1Rep p hp0 j)⁻¹).1 r s = (1 : ℚ) / (p : ℚ) → False := by
    intro r s heq
    obtain ⟨z, hz⟩ := hent r s
    exact hndvd ((rat_div_nat_int_iff hp0 1).mp ⟨z, by simpa [heq] using hz⟩)
  have hfail2 : ∀ r s,
      (petT1Rep p hp0 i * (petT1Rep p hp0 j)⁻¹).1 r s =
        (1 : ℚ) / ((p : ℚ) ^ 2) → False := by
    intro r s heq
    obtain ⟨z, hz⟩ := hent r s
    have h1 : (1 : ℚ) / (p : ℚ) = ((p : ℤ) * z : ℚ) := by
      push_cast; rw [← hz, heq]; field_simp [hpQ]
    exact hndvd ((rat_div_nat_int_iff hp0 1).mp ⟨(p : ℤ) * z, by simpa using h1⟩)
  have hfin1 : ∀ {x y : Fin (p - 1)},
      (p : ℤ) ∣ ((x.1 + 1 : ℕ) : ℤ) - ((y.1 + 1 : ℕ) : ℤ) → x = y := by
    intro x y hd
    apply Fin.ext
    have hx : (x.1 : ℤ) < (p : ℤ) - 1 := by omega
    have hy : (y.1 : ℤ) < (p : ℤ) - 1 := by omega
    obtain ⟨k, hk⟩ := hd
    push_cast at hk
    have hk0 : k = 0 := by nlinarith
    subst hk0; omega
  cases i <;> cases j
  · rfl
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail2 (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · rename_i a₁ a₂
    obtain ⟨z, hz⟩ := hent (Sum.inr 0) (Sum.inr 1)
    rw [hEntry] at hz
    have hdiv : (((a₁.1 : ℤ) - (a₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z : ℚ) := by
      rw [← hz]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    rw [fin_eq_of_dvd_sub
      ((rat_div_nat_int_iff hp0 ((a₁.1 : ℤ) - (a₂.1 : ℤ))).mp ⟨z, hdiv⟩)]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail2 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · rename_i c₁ c₂
    obtain ⟨z, hz⟩ := hent (Sum.inl 1) (Sum.inr 1)
    rw [hEntry] at hz
    have hdiv :
        ((((c₁.1 + 1 : ℕ) : ℤ) - ((c₂.1 + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (p : ℚ) =
          (z : ℚ) := by
      rw [← hz]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    rw [hfin1 ((rat_div_nat_int_iff hp0
      (((c₁.1 + 1 : ℕ) : ℤ) - ((c₂.1 + 1 : ℕ) : ℤ))).mp ⟨z, hdiv⟩)]
  · rename_i c₁ c₂ t₂
    obtain ⟨z, hz⟩ := hent (Sum.inl 0) (Sum.inr 0)
    rw [hEntry] at hz
    have hdiv : ((-((c₂.1 + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z : ℚ) := by
      rw [← hz]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    have hd : (p : ℤ) ∣ ((c₂.1 + 1 : ℕ) : ℤ) :=
      dvd_neg.mp ((rat_div_nat_int_iff hp0 (-((c₂.1 + 1 : ℕ) : ℤ))).mp ⟨z, hdiv⟩)
    have hdN : p ∣ (c₂.1 + 1) := Int.ofNat_dvd.mp hd
    have := Nat.le_of_dvd (Nat.succ_pos _) hdN; omega
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · rename_i c₁ t₁ c₂
    obtain ⟨z, hz⟩ := hent (Sum.inl 0) (Sum.inr 0)
    rw [hEntry] at hz
    have hdiv : ((((c₁.1 + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z : ℚ) := by
      rw [← hz]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
    have hdN : p ∣ (c₁.1 + 1) :=
      Int.ofNat_dvd.mp ((rat_div_nat_int_iff hp0 ((c₁.1 + 1 : ℕ) : ℤ)).mp ⟨z, hdiv⟩)
    have := Nat.le_of_dvd (Nat.succ_pos _) hdN; omega
  · rename_i c₁ t₁ c₂ t₂
    obtain ⟨z0, hz0⟩ := hent (Sum.inl 0) (Sum.inr 0)
    obtain ⟨z1, hz1⟩ := hent (Sum.inl 0) (Sum.inr 1)
    rw [hEntry] at hz0 hz1
    have hdiv0 :
        ((((c₁.1 + 1 : ℕ) : ℤ) - ((c₂.1 + 1 : ℕ) : ℤ) : ℤ) : ℚ) / (p : ℚ) =
        (z0 : ℚ) := by
      rw [← hz0]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    have hc : c₁ = c₂ :=
      hfin1 ((rat_div_nat_int_iff hp0
        (((c₁.1 + 1 : ℕ) : ℤ) - ((c₂.1 + 1 : ℕ) : ℤ))).mp ⟨z0, hdiv0⟩)
    subst hc
    have hdiv1 :
        ((((c₁.1 + 1 : ℕ) : ℤ) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)) : ℤ) : ℚ) / (p : ℚ) =
        (z1 : ℚ) := by
      rw [← hz1]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    have hd1 : (p : ℤ) ∣ ((c₁.1 + 1 : ℕ) : ℤ) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)) :=
      (rat_div_nat_int_iff hp0
        (((c₁.1 + 1 : ℕ) : ℤ) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)))).mp ⟨z1, hdiv1⟩
    have hc_ndvd : ¬ (p : ℤ) ∣ ((c₁.1 + 1 : ℕ) : ℤ) := fun hd ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos _) (Int.ofNat_dvd.mp hd); omega
    have hdt : (p : ℤ) ∣ (t₁.1 : ℤ) - (t₂.1 : ℤ) := by
      have hdN : p ∣ (c₁.1 + 1) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)).natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr hd1
        rwa [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h
      exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp hdN).resolve_left fun h ↦
        hc_ndvd (Int.ofNat_dvd.mpr h))
    rw [fin_eq_of_dvd_sub hdt]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 1) (Sum.inr 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail2 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · rename_i b₀ b₁ c₀ c₁
    obtain ⟨z0, hz0⟩ := hent (Sum.inl 0) (Sum.inr 0)
    obtain ⟨z1, hz1⟩ := hent (Sum.inl 0) (Sum.inr 1)
    rw [hEntry] at hz0 hz1
    have hdiv0 :
        (((b₀.1 : ℤ) - (c₀.1 : ℤ) : ℤ) : ℚ) / ((p ^ 2 : ℕ) : ℚ) = (z0 : ℚ) := by
      rw [← hz0]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    have hdiv1 : (((b₁.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z1 : ℚ) := by
      rw [← hz1]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    rw [fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp2 ((b₀.1 : ℤ) - (c₀.1 : ℤ))).mp ⟨z0, hdiv0⟩),
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((b₁.1 : ℤ) - (c₁.1 : ℤ))).mp ⟨z1, hdiv1⟩)]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail2 (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  · exfalso; refine hfail1 (Sum.inl 0) (Sum.inl 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inl 1) (Sum.inl 1) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · exfalso; refine hfail1 (Sum.inr 0) (Sum.inr 0) ?_
    rw [hEntry]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]
  · rename_i a₁ b₀ b₁ a₂ c₀ c₁
    obtain ⟨za, hza⟩ := hent (Sum.inr 0) (Sum.inr 1)
    rw [hEntry] at hza
    have hdiva : (((a₁.1 : ℤ) - (a₂.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (za : ℚ) := by
      rw [← hza]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    have ha : a₁ = a₂ :=
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((a₁.1 : ℤ) - (a₂.1 : ℤ))).mp ⟨za, hdiva⟩)
    subst ha
    obtain ⟨z1, hz1⟩ := hent (Sum.inl 0) (Sum.inr 1)
    obtain ⟨z0, hz0⟩ := hent (Sum.inl 1) (Sum.inr 1)
    rw [hEntry] at hz1 hz0
    have hdiv1 : (((b₁.1 : ℤ) - (c₁.1 : ℤ) : ℤ) : ℚ) / (p : ℚ) = (z1 : ℚ) := by
      rw [← hz1]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; field_simp [hpQ]; ring
    have hb1 : b₁ = c₁ :=
      fin_eq_of_dvd_sub
        ((rat_div_nat_int_iff hp0 ((b₁.1 : ℤ) - (c₁.1 : ℤ))).mp ⟨z1, hdiv1⟩)
    subst hb1
    have hdiv0 :
        (((b₀.1 : ℤ) - (c₀.1 : ℤ) : ℤ) : ℚ) / ((p ^ 2 : ℕ) : ℚ) = (z0 : ℚ) := by
      rw [← hz0]; simp [petT1Rep, upperTriGSp4_val, sympInvMat_fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two]; ring
    rw [fin_eq_of_dvd_sub
      ((rat_div_nat_int_iff hp2 ((b₀.1 : ℤ) - (c₀.1 : ℤ))).mp ⟨z0, hdiv0⟩)]

/-! ### 2. Projective-Phase Invariant $\mathbb{P}^3(\mathbb{F}_p) \times \mathbb{F}_p$ and
Exact Degree of $T_1(p^2)$ -/

/-- Projective space $\mathbb{P}^3(\mathbb{F}_p)$ represented by normalized pivot coordinates. -/
inductive Proj3Line (p : ℕ) : Type
  | p0 (a b c : ZMod p) : Proj3Line p
  | p1 (b c : ZMod p) : Proj3Line p
  | p2 (c : ZMod p) : Proj3Line p
  | p3 : Proj3Line p
  deriving DecidableEq

/-- Canonical equivalence of `Proj3Line p` with $(ZMod\ p)^3 \oplus (ZMod\ p)^2 \oplus
ZMod\ p \oplus 1$. -/
@[expose]
def proj3LineEquiv (p : ℕ) :
    Proj3Line p ≃ (ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit where
  toFun
    | .p0 a b c => Sum.inl (a, b, c)
    | .p1 b c => Sum.inr (Sum.inl (b, c))
    | .p2 c => Sum.inr (Sum.inr (Sum.inl c))
    | .p3 => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (a, b, c) => .p0 a b c
    | Sum.inr (Sum.inl (b, c)) => .p1 b c
    | Sum.inr (Sum.inr (Sum.inl c)) => .p2 c
    | Sum.inr (Sum.inr (Sum.inr ())) => .p3
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b, c⟩ | ⟨b, c⟩ | c | ⟨⟩ <;> rfl

instance instFintypeProj3Line (p : ℕ) [NeZero p] : Fintype (Proj3Line p) :=
  Fintype.ofEquiv _ (proj3LineEquiv p).symm

theorem card_proj3Line (p : ℕ) [NeZero p] :
    Fintype.card (Proj3Line p) = 1 + p + p ^ 2 + p ^ 3 := by
  rw [Fintype.card_congr (proj3LineEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, ZMod.card]
  ring

/-- Standard symplectic skew-symmetric form $v J w^{\mathsf{T}}$ on $\mathbb{Z}^4$. -/
@[expose]
def sympFormInt (v w : Fin 2 ⊕ Fin 2 → ℤ) : ℤ :=
  v (Sum.inl 0) * w (Sum.inr 0) + v (Sum.inl 1) * w (Sum.inr 1) -
    v (Sum.inr 0) * w (Sum.inl 0) - v (Sum.inr 1) * w (Sum.inl 1)

@[simp]
theorem sympFormInt_self (v : Fin 2 ⊕ Fin 2 → ℤ) : sympFormInt v v = 0 := by
  unfold sympFormInt; ring

theorem sympFormInt_antisymm (v w : Fin 2 ⊕ Fin 2 → ℤ) :
    sympFormInt v w = -sympFormInt w v := by
  unfold sympFormInt; ring

/-- Canonical integer lift of a line in $\mathbb{P}^3(\mathbb{F}_p)$. -/
@[expose]
def proj3LineLift {p : ℕ} : Proj3Line p → (Fin 2 ⊕ Fin 2 → ℤ)
  | .p0 a b c => Sum.elim ![1, (a.val : ℤ)] ![(b.val : ℤ), (c.val : ℤ)]
  | .p1 b c => Sum.elim ![0, 1] ![(b.val : ℤ), (c.val : ℤ)]
  | .p2 c => Sum.elim ![0, 0] ![1, (c.val : ℤ)]
  | .p3 => Sum.elim ![0, 0] ![0, 1]

/-- Normalized projective line in $\mathbb{P}^3(\mathbb{F}_p)$ of a vector $v \in \mathbb{Z}^4$. -/
@[expose]
def proj3LineOf (p : ℕ) (v : Fin 2 ⊕ Fin 2 → ℤ) : Proj3Line p :=
  let v0 : ZMod p := v (Sum.inl 0)
  let v1 : ZMod p := v (Sum.inl 1)
  let v2 : ZMod p := v (Sum.inr 0)
  let v3 : ZMod p := v (Sum.inr 1)
  if v0 ≠ 0 then .p0 (v1 * v0⁻¹) (v2 * v0⁻¹) (v3 * v0⁻¹)
  else if v1 ≠ 0 then .p1 (v2 * v1⁻¹) (v3 * v1⁻¹)
  else if v2 ≠ 0 then .p2 (v3 * v2⁻¹)
  else .p3

/-- Pivot entry of $v \in \mathbb{Z}^4$ corresponding to `proj3LineOf p v`. -/
@[expose]
def proj3PivotVal (p : ℕ) (v : Fin 2 ⊕ Fin 2 → ℤ) : ℤ :=
  if (v (Sum.inl 0) : ZMod p) ≠ 0 then v (Sum.inl 0)
  else if (v (Sum.inl 1) : ZMod p) ≠ 0 then v (Sum.inl 1)
  else if (v (Sum.inr 0) : ZMod p) ≠ 0 then v (Sum.inr 0)
  else v (Sum.inr 1)

/-- Phase invariant in $\mathbb{F}_p$ capturing the $\bmod p^2$ symplectic pairing along a line in
$\mathbb{P}^3(\mathbb{F}_p)$. -/
@[expose]
def proj3Phase (p : ℕ) (v : Fin 2 ⊕ Fin 2 → ℤ) : ZMod p :=
  let L := proj3LineOf p v
  let w := proj3LineLift L
  let u := proj3PivotVal p v
  let z : Fin 2 ⊕ Fin 2 → ℤ := fun k ↦ (v k - u * w k) / (p : ℤ)
  ((u : ZMod p)⁻¹) * (sympFormInt w z : ZMod p)

private lemma row0_primitive_mod_p (p : ℕ) [Fact p.Prime] (γ : symplecticGroup (Fin 2) ℤ) :
    ∃ k : Fin 2 ⊕ Fin 2, (γ.1 (Sum.inl 0) k : ZMod p) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 : (γ.1 * Matrix.J (Fin 2) ℤ * γ.1ᵀ) (Sum.inl 0) (Sum.inr 0) = -1 := by
    rw [SymplecticGroup.mem_iff.mp γ.2]; simp [Matrix.J]
  have hmod := congrArg (Int.castRingHom (ZMod p)) h1
  have hzero : ((γ.1 * Matrix.J (Fin 2) ℤ * γ.1ᵀ) (Sum.inl 0) (Sum.inr 0) : ZMod p) = 0 := by
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_mul]) _
  change ((γ.1 * Matrix.J (Fin 2) ℤ * γ.1ᵀ) (Sum.inl 0) (Sum.inr 0) : ZMod p) = ((-1 : ℤ) : ZMod p)
    at hmod
  rw [hzero] at hmod
  have h10 : (-1 : ZMod p) = 0 := by simpa using hmod.symm
  exact zero_ne_one (neg_eq_zero.mp h10).symm

private lemma proj3_decomp (p : ℕ) [Fact p.Prime] (v : Fin 2 ⊕ Fin 2 → ℤ)
    (hv : ∃ k, (v k : ZMod p) ≠ 0) :
    let L := proj3LineOf p v
    let w := proj3LineLift L
    let u := proj3PivotVal p v
    (u : ZMod p) ≠ 0 ∧ ∀ k, v k = u * w k + (p : ℤ) * ((v k - u * w k) / (p : ℤ)) := by
  have hdiv : ∀ (a : ℤ), (a : ZMod p) = 0 → a = (p : ℤ) * (a / (p : ℤ)) := fun a ha ↦
    (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)).symm
  dsimp only
  by_cases h0 : (v (Sum.inl 0) : ZMod p) ≠ 0
  · refine ⟨by simp [proj3PivotVal, h0], fun k ↦ ?_⟩
    have hd :
        ((v k - proj3PivotVal p v * proj3LineLift (proj3LineOf p v) k : ℤ) : ZMod p) = 0 := by
      rcases k with k | k <;> fin_cases k
      · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0]
      · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0]; field_simp [h0]; ring
      · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0]; field_simp [h0]; ring
      · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0]; field_simp [h0]; ring
    linarith [hdiv _ hd]
  · push Not at h0
    by_cases h1 : (v (Sum.inl 1) : ZMod p) ≠ 0
    · refine ⟨by simp [proj3PivotVal, h0, h1], fun k ↦ ?_⟩
      have hd :
          ((v k - proj3PivotVal p v * proj3LineLift (proj3LineOf p v) k : ℤ) : ZMod p) = 0 := by
        rcases k with k | k <;> fin_cases k
        · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1]
        · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1]
        · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1]; field_simp [h1]; ring
        · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1]; field_simp [h1]; ring
      linarith [hdiv _ hd]
    · push Not at h1
      by_cases h2 : (v (Sum.inr 0) : ZMod p) ≠ 0
      · refine ⟨by simp [proj3PivotVal, h0, h1, h2], fun k ↦ ?_⟩
        have hd :
            ((v k - proj3PivotVal p v * proj3LineLift (proj3LineOf p v) k : ℤ) : ZMod p) = 0 := by
          rcases k with k | k <;> fin_cases k
          · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1, h2]
          · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1, h2]
          · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1, h2]
          · simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1, h2]; field_simp [h2]; ring
        linarith [hdiv _ hd]
      · push Not at h2
        have h3 : (v (Sum.inr 1) : ZMod p) ≠ 0 := by
          obtain ⟨k, hk⟩ := hv
          rcases k with k | k <;> fin_cases k
          · exact absurd h0 hk
          · exact absurd h1 hk
          · exact absurd h2 hk
          · exact hk
        refine ⟨by simpa [proj3PivotVal, h0, h1, h2] using h3, fun k ↦ ?_⟩
        have hd :
            ((v k - proj3PivotVal p v * proj3LineLift (proj3LineOf p v) k : ℤ) : ZMod p) = 0 := by
          rcases k with k | k <;> fin_cases k <;>
            simp [proj3LineOf, proj3PivotVal, proj3LineLift, h0, h1, h2]
        linarith [hdiv _ hd]

private lemma heckeDegree_T1_le_aux (N p : ℕ) [hpFact : Fact p.Prime] :
    Finite (gamma0SiegelRat N ⧸
      (gammaConjInterRat N (petDiagT1 p hpFact.out.pos)).subgroupOf (gamma0SiegelRat N)) ∧
      heckeDegree N (petDiagT1 p hpFact.out.pos) ≤ p * (1 + p + p ^ 2 + p ^ 3) := by
  have hp : Nat.Prime p := hpFact.out
  let g₁ := petDiagT1 p hp.pos
  let H := (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N)
  have hlift : ∀ a : gamma0SiegelRat N, ∃ u : Gamma0Siegel N, sp4IntToGSp4Pos ℚ u.1 = a.1 :=
    fun a ↦ by obtain ⟨u, hu, heq⟩ := a.2; exact ⟨⟨u, hu⟩, heq⟩
  choose uOf huOf using hlift
  let invMap : (gamma0SiegelRat N ⧸ H) → Proj3Line p × ZMod p := fun q ↦
    let v : Fin 2 ⊕ Fin 2 → ℤ := (uOf (Quotient.out q)⁻¹).1.1 (Sum.inl 0)
    (proj3LineOf p v, proj3Phase p v)
  have hinj : Function.Injective invMap := by
    intro q₁ q₂ heq
    set a₁ := Quotient.out q₁
    set a₂ := Quotient.out q₂
    set u₁ := uOf a₁⁻¹
    set u₂ := uOf a₂⁻¹
    set v₁ : Fin 2 ⊕ Fin 2 → ℤ := u₁.1.1 (Sum.inl 0)
    set v₂ : Fin 2 ⊕ Fin 2 → ℤ := u₂.1.1 (Sum.inl 0)
    have hL : proj3LineOf p v₁ = proj3LineOf p v₂ := congrArg Prod.fst heq
    have hP : proj3Phase p v₁ = proj3Phase p v₂ := congrArg Prod.snd heq
    obtain ⟨hu₁0, hdec₁⟩ := proj3_decomp p v₁ (row0_primitive_mod_p p u₁.1)
    obtain ⟨hu₂0, hdec₂⟩ := proj3_decomp p v₂ (row0_primitive_mod_p p u₂.1)
    let L := proj3LineOf p v₁
    let w := proj3LineLift L
    let c₁ := proj3PivotVal p v₁
    let c₂ := proj3PivotVal p v₂
    let z₁ : Fin 2 ⊕ Fin 2 → ℤ := fun k ↦ (v₁ k - c₁ * w k) / (p : ℤ)
    let z₂ : Fin 2 ⊕ Fin 2 → ℤ := fun k ↦ (v₂ k - c₂ * w k) / (p : ℤ)
    have hdec₂' : ∀ k, v₂ k = c₂ * w k + (p : ℤ) * z₂ k := fun k ↦ by
      simpa [L, w, c₂, z₂, hL] using hdec₂ k
    let δ : Gamma0Siegel N := u₁ * u₂⁻¹
    have hδrow0 : ∀ k, ((δ.1.1 (Sum.inl 0) k : ℤ) : ZMod p) =
        ((c₁ : ZMod p) * (c₂ : ZMod p)⁻¹) *
          ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (Sum.inl 0) k : ZMod p) := by
      intro k
      have hmul :
          δ.1.1 (Sum.inl 0) k =
            ∑ j, v₁ j * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1 j k :=
        rfl
      have hmul2 : ∑ j, v₂ j * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1 j k =
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (Sum.inl 0) k := by
        have h1 : (u₂.1.1 * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1) (Sum.inl 0) k =
            (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (Sum.inl 0) k := by
          have := congrArg Subtype.val (mul_inv_cancel u₂.1)
          exact congrArg (fun M : Matrix _ _ ℤ ↦ M (Sum.inl 0) k) this
        exact h1
      rw [hmul, Int.cast_sum]
      have hv12 :
          ∀ j, (v₁ j : ZMod p) = ((c₁ : ZMod p) * (c₂ : ZMod p)⁻¹) * (v₂ j : ZMod p) :=
        fun j ↦ by
          have h1 : (v₁ j : ZMod p) = (c₁ : ZMod p) * (w j : ZMod p) := by
            have := congrArg (Int.castRingHom (ZMod p)) (hdec₁ j)
            simpa [c₁, w, L] using this
          have h2 : (v₂ j : ZMod p) = (c₂ : ZMod p) * (w j : ZMod p) := by
            have := congrArg (Int.castRingHom (ZMod p)) (hdec₂' j)
            simpa [c₂, w] using this
          rw [h1, h2]; dsimp only [c₁, c₂]; field_simp [hu₂0]
      calc
        ∑ j, ((v₁ j * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1 j k : ℤ) : ZMod p)
            = ((c₁ : ZMod p) * (c₂ : ZMod p)⁻¹) *
                ∑ j,
                  ((v₂ j * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1 j k : ℤ) : ZMod p) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Int.cast_mul, Int.cast_mul, hv12 j, mul_assoc]
        _ = ((c₁ : ZMod p) * (c₂ : ZMod p)⁻¹) *
              ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (Sum.inl 0) k : ZMod p) := by
              rw [← Int.cast_sum, hmul2]
    have ha00 : (δ.1.1 (Sum.inl 0) (Sum.inl 0) : ZMod p) ≠ 0 := by
      rw [hδrow0 (Sum.inl 0)]; dsimp only [c₁, c₂]; simp [hu₁0, hu₂0]
    have hp_a01 : (p : ℤ) ∣ δ.1.1 (Sum.inl 0) (Sum.inl 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by rw [hδrow0 (Sum.inl 1)]; simp)
    have hp_b01 : (p : ℤ) ∣ δ.1.1 (Sum.inl 0) (Sum.inr 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by rw [hδrow0 (Sum.inr 1)]; simp)
    have hp_b00_p : (p : ℤ) ∣ δ.1.1 (Sum.inl 0) (Sum.inr 0) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by rw [hδrow0 (Sum.inr 0)]; simp)
    have hδ02 : δ.1.1 (Sum.inl 0) (Sum.inr 0) = -sympFormInt v₁ v₂ := by
      have hinv : (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1 = sympInvMat u₂.1.1 :=
        SymplecticGroup.coe_inv u₂.1
      change (u₁.1.1 * (u₂⁻¹ : symplecticGroup (Fin 2) ℤ).1) (Sum.inl 0) (Sum.inr 0) = _
      rw [hinv, ← Matrix.fromBlocks_toBlocks u₂.1.1, sympInvMat_fromBlocks]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Matrix.neg_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂, Matrix.of_apply, sympFormInt, v₁, v₂]
      ring
    have hp2_b00 : (p : ℤ) ^ 2 ∣ δ.1.1 (Sum.inl 0) (Sum.inr 0) := by
      rw [hδ02, dvd_neg]
      have hexp : sympFormInt v₁ v₂ =
          (p : ℤ) * (c₁ * sympFormInt w z₂ - c₂ * sympFormInt w z₁) +
            (p : ℤ) ^ 2 * sympFormInt z₁ z₂ := by
        unfold sympFormInt
        rw [hdec₁ (Sum.inl 0), hdec₁ (Sum.inl 1), hdec₁ (Sum.inr 0), hdec₁ (Sum.inr 1),
          hdec₂' (Sum.inl 0), hdec₂' (Sum.inl 1), hdec₂' (Sum.inr 0), hdec₂' (Sum.inr 1)]
        dsimp only [c₁, c₂, w, L, z₁, z₂]; ring
      rw [hexp]
      have hmid : (p : ℤ) ∣ (c₁ * sympFormInt w z₂ - c₂ * sympFormInt w z₁) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hP' : (c₁ : ZMod p)⁻¹ * (sympFormInt w z₁ : ZMod p) =
            (c₂ : ZMod p)⁻¹ * (sympFormInt w z₂ : ZMod p) := by
          simpa [proj3Phase, L, w, c₁, c₂, z₁, z₂, hL] using hP
        have hmul := congrArg (fun x : ZMod p ↦ (c₁ : ZMod p) * (c₂ : ZMod p) * x) hP'
        have hl : (c₁ : ZMod p) * (c₂ : ZMod p) *
            ((c₁ : ZMod p)⁻¹ * (sympFormInt w z₁ : ZMod p)) =
            (c₂ : ZMod p) * (sympFormInt w z₁ : ZMod p) := by
          dsimp only [c₁, c₂]; field_simp [hu₁0]
        have hr : (c₁ : ZMod p) * (c₂ : ZMod p) *
            ((c₂ : ZMod p)⁻¹ * (sympFormInt w z₂ : ZMod p)) =
            (c₁ : ZMod p) * (sympFormInt w z₂ : ZMod p) := by
          dsimp only [c₁, c₂]; field_simp [hu₂0]
        rw [hl, hr] at hmul
        push_cast; exact sub_eq_zero.mpr hmul.symm
      obtain ⟨k, hk⟩ := hmid
      refine ⟨k + sympFormInt z₁ z₂, ?_⟩
      rw [hk]; ring
    have hsp0 : ∀ r : Fin 2 ⊕ Fin 2, r ≠ Sum.inr 0 →
        (δ.1.1 * Matrix.J (Fin 2) ℤ * δ.1.1ᵀ) (Sum.inl 0) r = 0 := fun r hr ↦ by
      rw [SymplecticGroup.mem_iff.mp δ.1.2]
      rcases r with r | r <;> fin_cases r
      · simp [Matrix.J]
      · simp [Matrix.J]
      · exact absurd rfl hr
      · simp [Matrix.J]
    have hp_b10 : (p : ℤ) ∣ δ.1.1 (Sum.inl 1) (Sum.inr 0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 := congrArg (Int.castRingHom (ZMod p)) (hsp0 (Sum.inl 1) (by decide))
      have h01 : (δ.1.1 (Sum.inl 0) (Sum.inl 1) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_a01
      have hb00 : (δ.1.1 (Sum.inl 0) (Sum.inr 0) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_b00_p
      have hb01 : (δ.1.1 (Sum.inl 0) (Sum.inr 1) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_b01
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
        Matrix.transpose_apply, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_neg,
        Int.cast_zero, Int.cast_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        h01, hb00, hb01] at h0
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr ha00)
    have hp_d10 : (p : ℤ) ∣ δ.1.1 (Sum.inr 1) (Sum.inr 0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 := congrArg (Int.castRingHom (ZMod p)) (hsp0 (Sum.inr 1) (by decide))
      have h01 : (δ.1.1 (Sum.inl 0) (Sum.inl 1) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_a01
      have hb00 : (δ.1.1 (Sum.inl 0) (Sum.inr 0) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_b00_p
      have hb01 : (δ.1.1 (Sum.inl 0) (Sum.inr 1) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_b01
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J,
        Matrix.transpose_apply, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_neg,
        Int.cast_zero, Int.cast_one, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        h01, hb00, hb01] at h0
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr ha00)
    have hconj : g₁ * (a₁.1⁻¹ * a₂.1) * g₁⁻¹ ∈ gamma0SiegelRat N := by
      have hδeq : a₁.1⁻¹ * a₂.1 = sp4IntToGSp4Pos ℚ δ.1 := by
        change a₁.1⁻¹ * a₂.1 = sp4IntToGSp4Pos ℚ (u₁.1 * u₂.1⁻¹)
        dsimp only [u₁, u₂]
        rw [map_mul, map_inv, huOf a₁⁻¹, huOf a₂⁻¹]
        simp
      rw [hδeq]
      obtain ⟨k01, hk01⟩ := hp_a01
      obtain ⟨k02, hk02⟩ := hp2_b00
      obtain ⟨k03, hk03⟩ := hp_b01
      obtain ⟨k12, hk12⟩ := hp_b10
      obtain ⟨k32, hk32⟩ := hp_d10
      let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.fromBlocks
        !![δ.1.1 (Sum.inl 0) (Sum.inl 0), k01;
           (p : ℤ) * δ.1.1 (Sum.inl 1) (Sum.inl 0), δ.1.1 (Sum.inl 1) (Sum.inl 1)]
        !![k02, k03; k12, δ.1.1 (Sum.inl 1) (Sum.inr 1)]
        !![(p : ℤ) ^ 2 * δ.1.1 (Sum.inr 0) (Sum.inl 0),
           (p : ℤ) * δ.1.1 (Sum.inr 0) (Sum.inl 1);
           (p : ℤ) * δ.1.1 (Sum.inr 1) (Sum.inl 0), δ.1.1 (Sum.inr 1) (Sum.inl 1)]
        !![δ.1.1 (Sum.inr 0) (Sum.inr 0), (p : ℤ) * δ.1.1 (Sum.inr 0) (Sum.inr 1);
           k32, δ.1.1 (Sum.inr 1) (Sum.inr 1)]
      have hsim1 : gspSimilitude (g₁ * sp4IntToGSp4Pos ℚ δ.1 * g₁⁻¹).1 = 1 := by
        have hδ1 : gspSimilitude (sp4IntToGSp4Pos ℚ δ.1).1 = 1 := gspSimilitude_sp4Int_rat δ.1
        have hg1 : gspSimilitude (g₁ * g₁⁻¹).1 = 1 := by
          rw [mul_inv_cancel]; exact gspSimilitude_one
        rw [gspSimilitude_mul, gspSimilitude_mul, hδ1, mul_one]
        rwa [gspSimilitude_mul] at hg1
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
      refine mem_gamma0SiegelRat_of_intMat hsim1 M ?_ ?_
      · have hg1inv : g₁⁻¹.1 = ((p : ℚ) ^ 2)⁻¹ • sympInvMat g₁.1 := by
          rw [gsp4Pos_inv_val]; simp [g₁, heckeDiagT1_similitude]
        rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hg1inv]
        change (g₁.1 * δ.1.1.map (Int.castRingHom ℚ)) *
            (((p : ℚ) ^ 2)⁻¹ • sympInvMat g₁.1) = _
        rw [← Matrix.fromBlocks_toBlocks δ.1.1, Matrix.mul_smul]
        simp only [M, g₁, heckeDiagT1_val, sympInvMat_fromBlocks, Matrix.fromBlocks_map,
          Matrix.fromBlocks_multiply]
        ext r s; rcases r with r | r <;> rcases s with s | s <;>
          fin_cases r <;> fin_cases s <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
            Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, hk01, hk02, hk03, hk12, hk32] <;>
          field_simp [hpQ]
      · intro r s
        fin_cases r <;> fin_cases s <;>
          simp only [M, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
        · exact dvd_mul_of_dvd_right (δ.2 0 0) _
        · exact dvd_mul_of_dvd_right (δ.2 0 1) _
        · exact dvd_mul_of_dvd_right (δ.2 1 0) _
        · exact δ.2 1 1
    have heqQ : QuotientGroup.mk (s := H) a₁ = QuotientGroup.mk (s := H) a₂ := by
      rw [QuotientGroup.eq]
      change a₁.1⁻¹ * a₂.1 ∈ gammaConjInterRat N g₁
      exact mem_gammaConjInterRat_iff.mpr
        ⟨(gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).inv_mem a₁.2) a₂.2, hconj⟩
    simpa [a₁, a₂, Quotient.out_eq] using heqQ
  refine ⟨Finite.of_injective invMap hinj, ?_⟩
  rw [heckeDegree_eq_natCard]
  have hle := Nat.card_le_card_of_injective invMap hinj
  rw [@Nat.card_eq_fintype_card (Proj3Line p × ZMod p) _, Fintype.card_prod,
    card_proj3Line p, ZMod.card] at hle
  linarith

/-- Exact finiteness and upper bound $\deg T_1(p^2) \le p(1 + p + p^2 + p^3)$ via the injective
row-$0$ projective-phase invariant $\Gamma_{g_1} \backslash \Gamma \hookrightarrow
\mathbb{P}^3(\mathbb{F}_p) \times \mathbb{F}_p$. -/
theorem heckeDegree_T1_le (N p : ℕ) (hp : Nat.Prime p) :
    Finite (gamma0SiegelRat N ⧸
      (gammaConjInterRat N (petDiagT1 p hp.pos)).subgroupOf (gamma0SiegelRat N)) ∧
      heckeDegree N (petDiagT1 p hp.pos) ≤ p * (1 + p + p ^ 2 + p ^ 3) :=
  @heckeDegree_T1_le_aux N p ⟨hp⟩

private lemma surjective_of_injective_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (hcard : Fintype.card β ≤ Fintype.card α) :
    Function.Surjective f := by
  have h1 : Fintype.card α ≤ Fintype.card β := Fintype.card_le_of_injective f hf
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by omega⟩).2

/-- Exhaustiveness of `petT1Rep` for every good prime $p \nmid N$ by finite pigeonhole against
the $\mathbb{P}^3(\mathbb{F}_p) \times \mathbb{F}_p$ upper bound. -/
theorem t1CosetRep_exhaustive (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    {γ : GSp4Pos ℚ} (hγ : γ ∈ gamma0SiegelRat N) :
    ∃ i : PetT1Idx p, petDiagT1 p hp.pos * γ * (petT1Rep p hp.pos i)⁻¹ ∈
      gamma0SiegelRat N := by
  let g₁ := petDiagT1 p hp.pos
  let H := (gammaConjInterRat N g₁).subgroupOf (gamma0SiegelRat N)
  choose γ₁ γ₂ hfac using petT1Rep_mem_doubleCoset N p hp hN
  let toQ : PetT1Idx p → (gamma0SiegelRat N ⧸ H) := fun i ↦
    QuotientGroup.mk ⟨(sp4IntToGSp4Pos ℚ (γ₂ i).1)⁻¹,
      (gamma0SiegelRat N).inv_mem ⟨(γ₂ i).1, (γ₂ i).2, rfl⟩⟩
  have hinj : Function.Injective toQ := by
    intro i j hij
    rw [QuotientGroup.eq] at hij
    have hgi :
        g₁ * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * (sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹) *
          g₁⁻¹ ∈ gamma0SiegelRat N := by
      have h := (mem_gammaConjInterRat_iff.mp hij).2
      simpa [mul_assoc] using h
    refine t1CosetRep_disjoint N p hp i j ?_
    rw [← hfac i, ← hfac j]
    have hrew : sp4IntToGSp4Pos ℚ (γ₁ i).1 * g₁ * sp4IntToGSp4Pos ℚ (γ₂ i).1 *
        (sp4IntToGSp4Pos ℚ (γ₁ j).1 * g₁ * sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹ =
        sp4IntToGSp4Pos ℚ (γ₁ i).1 *
          (g₁ * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * (sp4IntToGSp4Pos ℚ (γ₂ j).1)⁻¹) *
            g₁⁻¹) *
          (sp4IntToGSp4Pos ℚ (γ₁ j).1)⁻¹ := by group
    rw [hrew]
    exact (gamma0SiegelRat N).mul_mem
      ((gamma0SiegelRat N).mul_mem ⟨(γ₁ i).1, (γ₁ i).2, rfl⟩ hgi)
      ((gamma0SiegelRat N).inv_mem ⟨(γ₁ j).1, (γ₁ j).2, rfl⟩)
  obtain ⟨hfinQ, hcard_le⟩ := heckeDegree_T1_le N p hp
  have hcard_le' : Nat.card (gamma0SiegelRat N ⧸ H) ≤ Fintype.card (PetT1Idx p) := by
    rw [card_petT1Idx hp.one_lt.le]
    exact hcard_le
  have hsurj : Function.Surjective toQ :=
    @surjective_of_injective_of_card_le _ _ _ (@Fintype.ofFinite _ hfinQ) toQ hinj
      (by rwa [← @Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ hfinQ)])
  obtain ⟨i, hi⟩ := hsurj (QuotientGroup.mk ⟨γ⁻¹, (gamma0SiegelRat N).inv_mem hγ⟩)
  refine ⟨i, ?_⟩
  rw [QuotientGroup.eq] at hi
  have hgi :
      g₁ * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * γ⁻¹) * g₁⁻¹ ∈ gamma0SiegelRat N := by
    have h := (mem_gammaConjInterRat_iff.mp hi).2
    simpa [mul_assoc] using h
  have hrew : g₁ * γ * (petT1Rep p hp.pos i)⁻¹ =
      (g₁ * (sp4IntToGSp4Pos ℚ (γ₂ i).1 * γ⁻¹) * g₁⁻¹)⁻¹ *
        (sp4IntToGSp4Pos ℚ (γ₁ i).1)⁻¹ := by
    dsimp only [g₁]; rw [← hfac i]; group
  rw [hrew]
  exact (gamma0SiegelRat N).mul_mem ((gamma0SiegelRat N).inv_mem hgi)
    ((gamma0SiegelRat N).inv_mem ⟨(γ₁ i).1, (γ₁ i).2, rfl⟩)

/-- Exact degree of $T_1(p^2)$ at any good prime $p \nmid N$:
$\deg T_1(p^2) = p(1 + p + p^2 + p^3)$. -/
theorem heckeDegree_T1 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    heckeDegree N (petDiagT1 p hp.pos) = p * (1 + p + p ^ 2 + p ^ 3) := by
  rw [heckeDegree_eq_card_of_reps (petT1Rep p hp.pos)
    (petT1Rep_mem_doubleCoset N p hp hN)
    (t1CosetRep_disjoint N p hp)
    (fun _ hγ ↦ t1CosetRep_exhaustive N p hp hN hγ)]
  exact card_petT1Idx hp.one_lt.le

end HeckeT1Cosets

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree
