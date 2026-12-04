/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeSnf

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-Prime Similitude-$p^3$ Product Decomposition for $T(p) \circ T_1(p^2)$

Combines the $2 \times 2$ Cauchy-Binet minor divisibility of `petT1Rep` with the Smith normal
form classification in `SiegelHeckeSnf` to prove:
* Every product `petT1Rep p hp.pos j * tpCosetRep p hp.pos i` at a good prime $p \nmid N$
  lies in $\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N) \cup
  \Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$.
* Disjointness of $\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N)$ and
  $\Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$.
* Constant right-coset multiplicity decomposition of $T(p) \circ T_1(p^2)$ into a nonnegative
  integer combination $m_1 T(H_1(p)) + m_2 T(H_2(p))$ of the two involution-closed double cosets.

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
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeDegree
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeCoprime
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeSnf
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeComm

section SamePrimeDecomposition

private lemma tpCosetRep_is_intMat (p : ℕ) (hp : 0 < p) (i : TpCosetIndex p) :
    ∃ A B D : Matrix (Fin 2) (Fin 2) ℤ,
      (tpCosetRep p hp i).1 = (Matrix.fromBlocks A B 0 D).map (Int.castRingHom ℚ) := by
  cases i with
  | m1 =>
    refine ⟨!![(p : ℤ), 0; 0, (p : ℤ)], 0, !![1, 0; 0, 1], ?_⟩
    rw [Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [tpCosetRep_m1_val]
  | m2 b =>
    refine ⟨!![1, 0; 0, (p : ℤ)], !![(b.1 : ℤ), 0; 0, 0], !![(p : ℤ), 0; 0, 1], ?_⟩
    rw [Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [tpCosetRep_m2_val]
  | m3 a b =>
    refine ⟨!![(p : ℤ), 0; -(a.1 : ℤ), 1], !![0, 0; 0, (b.1 : ℤ)],
      !![1, (a.1 : ℤ); 0, (p : ℤ)], ?_⟩
    rw [Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [tpCosetRep_m3_val]
  | m4 b₀ b₁ b₂ =>
    refine ⟨!![1, 0; 0, 1], !![(b₀.1 : ℤ), (b₁.1 : ℤ); (b₁.1 : ℤ), (b₂.1 : ℤ)],
      !![(p : ℤ), 0; 0, (p : ℤ)], ?_⟩
    rw [Matrix.fromBlocks_map]
    ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
      simp [tpCosetRep_m4_val]

private lemma minor2_dvd_of_outer_mod_p (p : ℕ)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
    (u v : (Fin 2 ⊕ Fin 2) → ZMod p)
    (huv : ∀ r c, (M r c : ZMod p) = u r * v c) :
    ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣ minor2 M r₁ r₂ c₁ c₂ := by
  intro r₁ r₂ c₁ c₂
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [minor2_apply, Int.cast_sub, Int.cast_mul, huv]
  ring

private lemma t1CosetRep_is_intMat_minor2_dvd (p : ℕ) (hp : 0 < p) (j : PetT1Idx p) :
    ∃ A B D : Matrix (Fin 2) (Fin 2) ℤ,
      (petT1Rep p hp j).1 = (Matrix.fromBlocks A B 0 D).map (Int.castRingHom ℚ) ∧
      ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣ minor2 (Matrix.fromBlocks A B 0 D) r₁ r₂ c₁ c₂ := by
  cases j with
  | a0 =>
    refine ⟨!![(p : ℤ), 0; 0, (p : ℤ) ^ 2], 0, !![(p : ℤ), 0; 0, 1], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim 0 ![0, 1]) (Sum.elim 0 ![0, 1]) fun r c ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_a0_val]
    · rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;> simp
  | a1 a =>
    refine ⟨!![(p : ℤ) ^ 2, 0; -(a.1 : ℤ) * (p : ℤ), (p : ℤ)], 0,
      !![1, (a.1 : ℤ); 0, (p : ℤ)], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim 0 ![1, 0]) (Sum.elim 0 ![1, (a.1 : ZMod p)])
        fun r c ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_a1_val]
    · rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;> simp
  | b1 c =>
    refine ⟨!![(p : ℤ), 0; 0, (p : ℤ)], !![0, 0; 0, ((c.1 + 1 : ℕ) : ℤ)],
      !![(p : ℤ), 0; 0, (p : ℤ)], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim ![0, 1] 0)
        (Sum.elim 0 ![0, ((c.1 + 1 : ℕ) : ZMod p)]) fun r s ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_b1_val]
    · rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;> simp
  | b2 c t =>
    let cv : ℤ := ((c.1 + 1 : ℕ) : ℤ)
    let tv : ℤ := (t.1 : ℤ)
    refine ⟨!![(p : ℤ), 0; 0, (p : ℤ)], !![cv, cv * tv; cv * tv, cv * tv ^ 2],
      !![(p : ℤ), 0; 0, (p : ℤ)], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim ![1, (tv : ZMod p)] 0)
        (Sum.elim 0 ![(cv : ZMod p), (cv : ZMod p) * (tv : ZMod p)]) fun r s ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_b2_val, cv, tv]
    · rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [cv, tv] <;> ring
  | c1 b₀ b₁ =>
    refine ⟨!![1, 0; 0, (p : ℤ)], !![(b₀.1 : ℤ), (b₁.1 : ℤ); (p : ℤ) * (b₁.1 : ℤ), 0],
      !![(p : ℤ) ^ 2, 0; 0, (p : ℤ)], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim ![1, 0] 0)
        (Sum.elim ![1, 0] ![(b₀.1 : ZMod p), (b₁.1 : ZMod p)]) fun r s ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_c1_val]
    · rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;> simp
  | c2 a b₀ b₁ =>
    refine ⟨!![(p : ℤ), 0; -(a.1 : ℤ), 1],
      !![0, (p : ℤ) * (b₁.1 : ℤ); (b₁.1 : ℤ), (a.1 : ℤ) * (b₁.1 : ℤ) + (b₀.1 : ℤ)],
      !![(p : ℤ), (a.1 : ℤ) * (p : ℤ); 0, (p : ℤ) ^ 2], ?_,
      minor2_dvd_of_outer_mod_p p _ (Sum.elim ![0, 1] 0)
        (Sum.elim ![-(a.1 : ZMod p), 1]
          ![(b₁.1 : ZMod p), (a.1 : ZMod p) * (b₁.1 : ZMod p) + (b₀.1 : ZMod p)]) fun r s ↦ ?_⟩
    · rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [t1CosetRep_c2_val]
    · rcases r with r | r <;> rcases s with s | s <;> fin_cases r <;> fin_cases s <;> simp

private lemma mul_eq_one_comm_int2 {U U' : Matrix (Fin 2) (Fin 2) ℤ} (h : U * U' = 1) :
    U' * U = 1 := by
  have hdet : U.det * U'.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one] at this
  have hdet0 : U.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hadj : U.det • U' = Matrix.adjugate U := by
    calc
      U.det • U' = (U.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * U' := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (Matrix.adjugate U * U) * U' := by rw [Matrix.adjugate_mul]
      _ = Matrix.adjugate U * (U * U') := by rw [Matrix.mul_assoc]
      _ = Matrix.adjugate U := by rw [h, Matrix.mul_one]
  have hmul : U.det • (U' * U) = U.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [← Matrix.smul_mul, hadj, Matrix.adjugate_mul]
  ext r s
  have hrs := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M r s) hmul
  simp only [Matrix.smul_apply, smul_eq_mul] at hrs
  exact mul_left_cancel₀ hdet0 hrs

/-- Every product `petT1Rep p hp.pos j * tpCosetRep p hp.pos i` at a good prime $p \nmid N$
lies in $\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N) \cup
\Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$. -/
theorem prod_t1_tp_mem_H1_or_H2 (N p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (j : PetT1Idx p) (i : TpCosetIndex p) :
    (∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
          petT1Rep p hp.pos j * tpCosetRep p hp.pos i) ∨
    (∃ γ₁ γ₂ : Gamma0Siegel N,
        sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 =
          petT1Rep p hp.pos j * tpCosetRep p hp.pos i) := by
  obtain ⟨A₁, B₁, D₁, hM1, hmin1⟩ := t1CosetRep_is_intMat_minor2_dvd p hp.pos j
  obtain ⟨A₂, B₂, D₂, hM2⟩ := tpCosetRep_is_intMat p hp.pos i
  let A : Matrix (Fin 2) (Fin 2) ℤ := A₁ * A₂
  let B : Matrix (Fin 2) (Fin 2) ℤ := A₁ * B₂ + B₁ * D₂
  let D : Matrix (Fin 2) (Fin 2) ℤ := D₁ * D₂
  have hPeq : (petT1Rep p hp.pos j * tpCosetRep p hp.pos i).1 =
      (Matrix.fromBlocks A B 0 D).map (Int.castRingHom ℚ) := by
    rw [gsp4Pos_mul_val, hM1, hM2, ← Matrix.map_mul, Matrix.fromBlocks_multiply]
    simp [A, B, D]
  have hPsim : gspSimilitude (petT1Rep p hp.pos j * tpCosetRep p hp.pos i).1 = (p : ℚ) ^ 3 := by
    rw [gspSimilitude_mul, petT1Rep_similitude, tpCosetRep_similitude]; ring
  have hPsp := (symplectic_fromBlocks_iff (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
    0 (D.map (Int.castRingHom ℚ)) ((p : ℚ) ^ 3)).mp (by
      have h := (petT1Rep p hp.pos j * tpCosetRep p hp.pos i).2.2
      rw [hPsim, hPeq, Matrix.fromBlocks_map, Matrix.map_zero (Int.castRingHom ℚ) (map_zero _)] at h
      exact h)
  have hAD : Aᵀ * D = ((p : ℤ) ^ 3) • 1 := by
    have hQ := hPsp.2.2
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at hQ
    ext r s
    have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) hQ
    have h1 : ((Aᵀ * D) r s : ℚ) = (((p : ℤ) ^ 3 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) r s : ℚ) := by
      by_cases h : r = s <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h] using hrs
    exact_mod_cast h1
  have hBD : Bᵀ * D = Dᵀ * B := by
    have hQ := hPsp.2.1
    ext r s
    have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) hQ
    have h1 : ((Bᵀ * D) r s : ℚ) = ((Dᵀ * B) r s : ℚ) := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hrs
    exact_mod_cast h1
  have hDdet : D.det.natAbs ∣ p ^ 6 := by
    have hdet := congrArg Matrix.det hAD
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hdet
    have hnat : A.det.natAbs * D.det.natAbs = p ^ 6 := by
      have := congrArg Int.natAbs hdet
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at this
      simpa [← pow_mul] using this
    exact ⟨A.det.natAbs, by linarith⟩
  obtain ⟨U, U', V, V', a, b, hU, hV, hab, _, hUDV⟩ := snf_2x2_pow_prime hp D hDdet
  have hUU' : U' * U = 1 := mul_eq_one_comm_int2 hU
  have hVV' : V' * V = 1 := mul_eq_one_comm_int2 hV
  let lL := gamma0Levi N U'ᵀ U (by rw [Matrix.transpose_transpose, hUU'])
  let lR := gamma0Levi N V'ᵀ V (by rw [Matrix.transpose_transpose, hVV'])
  let A' : Matrix (Fin 2) (Fin 2) ℤ := U'ᵀ * A * V'ᵀ
  let B' : Matrix (Fin 2) (Fin 2) ℤ := U'ᵀ * B * V
  let D' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(p : ℤ) ^ a, (p : ℤ) ^ b]
  have hAD' : A'ᵀ * D' = ((p : ℤ) ^ 3) • 1 := by
    dsimp only [A', D']
    rw [← hUDV]
    calc
      (U'ᵀ * A * V'ᵀ)ᵀ * (U * D * V)
          = V' * (Aᵀ * (U' * U) * D) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V' * (((p : ℤ) ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * V := by
            rw [hUU', Matrix.mul_one, hAD]
      _ = ((p : ℤ) ^ 3) • 1 := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV']
  have hb3 : b ≤ 3 := by
    have h11 := congrArg (fun M : Matrix _ _ ℤ ↦ M 1 1) hAD'
    simp [D', Matrix.mul_apply, Fin.sum_univ_two] at h11
    have hdvd : (p : ℤ) ^ b ∣ (p : ℤ) ^ 3 := ⟨A' 1 1, by linarith⟩
    have hdvdN : p ^ b ∣ p ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_pow] using this
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvdN
  have hp0 : 0 < p := hp.pos
  have hA'eq : A' = Matrix.diagonal ![(p : ℤ) ^ (3 - a), (p : ℤ) ^ (3 - b)] := by
    ext r s
    have hrs := congrArg (fun M : Matrix _ _ ℤ ↦ M s r) hAD'
    fin_cases r <;> fin_cases s
    · have hrs' : A' 0 0 * (p : ℤ) ^ a = (p : ℤ) ^ 3 := by
        simpa [D', Matrix.mul_apply, Fin.sum_univ_two] using hrs
      have hpaz : (p : ℤ) ^ a ≠ 0 := pow_ne_zero a (by omega)
      suffices A' 0 0 = (p : ℤ) ^ (3 - a) by simpa using this
      refine mul_right_cancel₀ hpaz ?_
      rw [hrs', ← pow_add, Nat.sub_add_cancel (le_trans hab hb3)]
    · have hrs' : A' 0 1 * (p : ℤ) ^ a = 0 := by
        simpa [D', Matrix.mul_apply, Fin.sum_univ_two, -mul_eq_zero] using hrs
      have h0 : A' 0 1 = 0 := (mul_eq_zero.mp hrs').resolve_right (pow_ne_zero a (by omega))
      simpa using h0
    · have hrs' : A' 1 0 * (p : ℤ) ^ b = 0 := by
        simpa [D', Matrix.mul_apply, Fin.sum_univ_two, -mul_eq_zero] using hrs
      have h0 : A' 1 0 = 0 := (mul_eq_zero.mp hrs').resolve_right (pow_ne_zero b (by omega))
      simpa using h0
    · have hrs' : A' 1 1 * (p : ℤ) ^ b = (p : ℤ) ^ 3 := by
        simpa [D', Matrix.mul_apply, Fin.sum_univ_two] using hrs
      have hpbz : (p : ℤ) ^ b ≠ 0 := pow_ne_zero b (by omega)
      suffices A' 1 1 = (p : ℤ) ^ (3 - b) by simpa using this
      refine mul_right_cancel₀ hpbz ?_
      rw [hrs', ← pow_add, Nat.sub_add_cancel hb3]
  have hB'D' : B'ᵀ * D' = D' * B' := by
    dsimp only [B', D']
    rw [← hUDV]
    calc
      (U'ᵀ * B * V)ᵀ * (U * D * V)
          = Vᵀ * (Bᵀ * (U' * U) * D) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * (Dᵀ * (Uᵀ * U'ᵀ) * B) * V := by
            rw [hUU', Matrix.mul_one, hBD, ← Matrix.transpose_mul, hUU', Matrix.transpose_one,
              Matrix.mul_one]
      _ = (U * D * V)ᵀ * (U'ᵀ * B * V) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U * D * V) * (U'ᵀ * B * V) := by
            rw [hUDV, Matrix.diagonal_transpose]
  have hminP : ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣ minor2 (Matrix.fromBlocks A B 0 D) r₁ r₂ c₁ c₂ := by
    have hmul : Matrix.fromBlocks A B 0 D =
        Matrix.fromBlocks A₁ B₁ 0 D₁ * Matrix.fromBlocks A₂ B₂ 0 D₂ := by
      rw [Matrix.fromBlocks_multiply]; simp [A, B, D]
    rw [hmul]
    exact minor2_mul_dvd_of_left hmin1
  have hminP' : ∀ r₁ r₂ c₁ c₂, (p : ℤ) ∣ minor2 (Matrix.fromBlocks A' B' 0 D') r₁ r₂ c₁ c₂ := by
    have hmul : Matrix.fromBlocks A' B' 0 D' =
        lL.1.1 * Matrix.fromBlocks A B 0 D * lR.1.1 := by
      simp only [lL, lR, gamma0Levi_val, Matrix.fromBlocks_multiply]
      simp [A', B', D', hUDV]
    rw [hmul]
    exact minor2_mul_dvd_of_left (minor2_mul_dvd_of_right hminP)
  rw [hA'eq] at hminP'
  have hconj : sp4IntToGSp4Pos ℚ lL.1 * (petT1Rep p hp.pos j * tpCosetRep p hp.pos i) *
      sp4IntToGSp4Pos ℚ lR.1 =
      upperTriGSp4 (Matrix.diagonal ![(p : ℚ) ^ (3 - a), (p : ℚ) ^ (3 - b)])
        (B'.map (Int.castRingHom ℚ)) (Matrix.diagonal ![(p : ℚ) ^ a, (p : ℚ) ^ b])
        ((p : ℚ) ^ 3) (pow_pos (Nat.cast_pos.mpr hp.pos) 3)
        (by
          ext r s; fin_cases r <;> fin_cases s <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_add,
              Nat.sub_add_cancel (le_trans hab hb3), Nat.sub_add_cancel hb3])
        (by
          have h := congrArg (fun M : Matrix _ _ ℤ ↦ M.map (Int.castRingHom ℚ)) hB'D'
          rw [Matrix.map_mul, Matrix.map_mul] at h
          ext r s; have hrs := congrArg (fun M : Matrix _ _ ℚ ↦ M r s) h
          fin_cases r <;> fin_cases s <;>
            simpa [D', Matrix.mul_apply, Fin.sum_univ_two] using hrs) := by
    apply Subtype.ext
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hPeq]
    change (lL.1.1.map (Int.castRingHom ℚ) * (Matrix.fromBlocks A B 0 D).map (Int.castRingHom ℚ)) *
        lR.1.1.map (Int.castRingHom ℚ) = _
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    have hmul : lL.1.1 * Matrix.fromBlocks A B 0 D * lR.1.1 =
        Matrix.fromBlocks A' B' 0 D' := by
      simp only [lL, lR, gamma0Levi_val, Matrix.fromBlocks_multiply]
      simp [A', B', D', hUDV]
    rw [hmul, hA'eq, Matrix.fromBlocks_map, Matrix.map_zero (Int.castRingHom ℚ) (map_zero _)]
    dsimp only [D']
    congr 1 <;> (ext r s; fin_cases r <;> fin_cases s <;> simp)
  rcases similitude_p3_diag_mem_H1_or_H2 N p hp hN a b hab hb3 B' hB'D' hminP' with
    h1 | h2
  · left; exact doubleCoset_trans h1 (doubleCoset_symm ⟨lL, lR, hconj⟩)
  · right; exact doubleCoset_trans h2 (doubleCoset_symm ⟨lL, lR, hconj⟩)

/-- The double cosets $\Gamma_0^{(2)}(N) H_1(p) \Gamma_0^{(2)}(N)$ and
$\Gamma_0^{(2)}(N) H_2(p) \Gamma_0^{(2)}(N)$ are disjoint for every prime $p$. -/
theorem heckeDiagH1_disjoint_H2 (N p : ℕ) (hp : Nat.Prime p)
    (γ₁ γ₂ : Gamma0Siegel N) :
    sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 ≠
      heckeDiagH2 p hp.pos := by
  intro heq
  have h00 := congrArg (fun x : GSp4Pos ℚ ↦ x.1 (Sum.inl 0) (Sum.inl 0)) heq
  have hdvd : ∃ k : ℤ,
      (sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1).1
        (Sum.inl 0) (Sum.inl 0) = ((p : ℤ) * k : ℚ) := by
    let H1Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
      Matrix.fromBlocks (Matrix.diagonal ![(1 : ℤ), 1]) 0 0 (Matrix.diagonal ![(p : ℤ), p])
    have hH1 : (heckeDiagH1 p hp.pos).1 = (p : ℚ) • H1Z.map (Int.castRingHom ℚ) := by
      dsimp only [H1Z]
      rw [Matrix.fromBlocks_map]
      ext r s; rcases r with r | r <;> rcases s with s | s <;>
        fin_cases r <;> fin_cases s <;> simp [heckeDiagH1_val, pow_two]
    refine ⟨(γ₁.1.1 * H1Z * γ₂.1.1) (Sum.inl 0) (Sum.inl 0), ?_⟩
    rw [gsp4Pos_mul_val, gsp4Pos_mul_val, hH1]
    change (γ₁.1.1.map (Int.castRingHom ℚ) * ((p : ℚ) • H1Z.map (Int.castRingHom ℚ)) *
        γ₂.1.1.map (Int.castRingHom ℚ)) (Sum.inl 0) (Sum.inl 0) = _
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    simp
  obtain ⟨k, hk⟩ := hdvd
  rw [h00] at hk
  have h1 : (1 : ℚ) = ((p : ℤ) * k : ℚ) := by simpa [heckeDiagH2_val] using hk
  have h1Z : (1 : ℤ) = (p : ℤ) * k := by exact_mod_cast h1
  have := Int.le_of_dvd zero_lt_one ⟨k, h1Z⟩
  have := hp.one_lt; omega

/-- Right-invariance of double-coset multiplicities and exact decomposition of the product
$T(p) \circ T_1(p^2)$ into the two involution-closed double cosets $H_1(p)$ and $H_2(p)$:
for any left-$\Gamma_0^{(2)}(N)$-invariant map $f : \mathrm{GSp}_4^+(\mathbb{Q}) \to V$,
$\sum_{i, j} f(N_j M_i) = m_1 \sum_{q \in \Gamma \⧸ \Gamma_{H_1}} f(H_1 q^{-1}) +
  m_2 \sum_{q \in \Gamma \⧸ \Gamma_{H_2}} f(H_2 q^{-1})$. -/
theorem exists_samePrime_mult_decomp (N p : ℕ) (hNpos : 0 < N) (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    [Fintype (gamma0SiegelRat N ⧸
      (gammaConjInterRat N (heckeDiagH1 p hp.pos)).subgroupOf (gamma0SiegelRat N))]
    [Fintype (gamma0SiegelRat N ⧸
      (gammaConjInterRat N (heckeDiagH2 p hp.pos)).subgroupOf (gamma0SiegelRat N))] :
    ∃ m₁ m₂ : ℕ, ∀ {V : Type*} [AddCommMonoid V] (f : GSp4Pos ℚ → V),
      (∀ γ ∈ gamma0SiegelRat N, ∀ x : GSp4Pos ℚ, f (γ * x) = f x) →
      ∑ i : TpCosetIndex p, ∑ j : PetT1Idx p,
          f (petT1Rep p hp.pos j * tpCosetRep p hp.pos i) =
        m₁ • (∑ q : gamma0SiegelRat N ⧸
            (gammaConjInterRat N (heckeDiagH1 p hp.pos)).subgroupOf (gamma0SiegelRat N),
            f (heckeDiagH1 p hp.pos * (Quotient.out q).1⁻¹)) +
        m₂ • (∑ q : gamma0SiegelRat N ⧸
            (gammaConjInterRat N (heckeDiagH2 p hp.pos)).subgroupOf (gamma0SiegelRat N),
            f (heckeDiagH2 p hp.pos * (Quotient.out q).1⁻¹)) := by
  let Γ := gamma0SiegelRat N
  let H₁ := (gammaConjInterRat N (heckeDiagH1 p hp.pos)).subgroupOf Γ
  let H₂ := (gammaConjInterRat N (heckeDiagH2 p hp.pos)).subgroupOf Γ
  -- Right multiplication by δ ∈ Γ permutes TpCosetIndex and PetT1Idx
  have hpermT : ∀ δ ∈ Γ, ∀ i : TpCosetIndex p,
      ∃ i' : TpCosetIndex p, tpCosetRep p hp.pos i * δ * (tpCosetRep p hp.pos i')⁻¹ ∈ Γ := by
    intro δ hδ i
    obtain ⟨γ₁, γ₂, hfac⟩ := tpCosetRep_mem_doubleCoset N p hp hN i
    have hγ₂δ : sp4IntToGSp4Pos ℚ γ₂.1 * δ ∈ Γ := Γ.mul_mem ⟨γ₂.1, γ₂.2, rfl⟩ hδ
    obtain ⟨i', hi'⟩ := tpCosetRep_exhaustive N p hp hγ₂δ
    refine ⟨i', ?_⟩
    rw [← hfac]
    have hrew : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 * δ *
        (tpCosetRep p hp.pos i')⁻¹ =
        sp4IntToGSp4Pos ℚ γ₁.1 *
          (petDiagT p hp.pos * (sp4IntToGSp4Pos ℚ γ₂.1 * δ) * (tpCosetRep p hp.pos i')⁻¹) := by
      group
    rw [hrew]; exact Γ.mul_mem ⟨γ₁.1, γ₁.2, rfl⟩ hi'
  have hpermT1 : ∀ δ ∈ Γ, ∀ j : PetT1Idx p,
      ∃ j' : PetT1Idx p, petT1Rep p hp.pos j * δ * (petT1Rep p hp.pos j')⁻¹ ∈ Γ := by
    intro δ hδ j
    obtain ⟨γ₁, γ₂, hfac⟩ := petT1Rep_mem_doubleCoset N p hp hN j
    have hγ₂δ : sp4IntToGSp4Pos ℚ γ₂.1 * δ ∈ Γ := Γ.mul_mem ⟨γ₂.1, γ₂.2, rfl⟩ hδ
    obtain ⟨j', hj'⟩ := t1CosetRep_exhaustive N p hp hN hγ₂δ
    refine ⟨j', ?_⟩
    rw [← hfac]
    have hrew : sp4IntToGSp4Pos ℚ γ₁.1 * petDiagT1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 * δ *
        (petT1Rep p hp.pos j')⁻¹ =
        sp4IntToGSp4Pos ℚ γ₁.1 *
          (petDiagT1 p hp.pos * (sp4IntToGSp4Pos ℚ γ₂.1 * δ) * (petT1Rep p hp.pos j')⁻¹) := by
      group
    rw [hrew]; exact Γ.mul_mem ⟨γ₁.1, γ₁.2, rfl⟩ hj'
  -- Build a bijection on TpCosetIndex × PetT1Idx for right multiplication by δ ∈ Γ
  have hbijProd : ∀ δ ∈ Γ, ∃ σ : (TpCosetIndex p × PetT1Idx p) ≃
      (TpCosetIndex p × PetT1Idx p),
      ∀ ij : TpCosetIndex p × PetT1Idx p,
        (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) * δ *
          (petT1Rep p hp.pos (σ ij).2 * tpCosetRep p hp.pos (σ ij).1)⁻¹ ∈ Γ := by
    intro δ hδ
    choose π hπ using hpermT δ hδ
    have hπinj : Function.Injective π := by
      intro i₁ i₂ heq
      refine tpCosetRep_disjoint N p hp.one_lt i₁ i₂ ?_
      have h1 := hπ i₁
      have h2 := hπ i₂
      rw [heq] at h1
      have hrew : tpCosetRep p hp.pos i₁ * (tpCosetRep p hp.pos i₂)⁻¹ =
          (tpCosetRep p hp.pos i₁ * δ * (tpCosetRep p hp.pos (π i₂))⁻¹) *
            (tpCosetRep p hp.pos i₂ * δ * (tpCosetRep p hp.pos (π i₂))⁻¹)⁻¹ := by group
      rw [hrew]; exact Γ.mul_mem h1 (Γ.inv_mem h2)
    let eπ : TpCosetIndex p ≃ TpCosetIndex p :=
      Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπinj)
    have hσ_ex : ∀ i : TpCosetIndex p,
        ∃ e : PetT1Idx p ≃ PetT1Idx p, ∀ j : PetT1Idx p,
          petT1Rep p hp.pos j * (tpCosetRep p hp.pos i * δ * (tpCosetRep p hp.pos (eπ i))⁻¹) *
            (petT1Rep p hp.pos (e j))⁻¹ ∈ Γ := fun i ↦ by
      let γi := tpCosetRep p hp.pos i * δ * (tpCosetRep p hp.pos (eπ i))⁻¹
      have hγi : γi ∈ Γ := hπ i
      choose τ hτ using hpermT1 γi hγi
      have hτinj : Function.Injective τ := by
        intro j₁ j₂ heq
        refine t1CosetRep_disjoint N p hp j₁ j₂ ?_
        have h1 := hτ j₁
        have h2 := hτ j₂
        rw [heq] at h1
        have hrew : petT1Rep p hp.pos j₁ * (petT1Rep p hp.pos j₂)⁻¹ =
            (petT1Rep p hp.pos j₁ * γi * (petT1Rep p hp.pos (τ j₂))⁻¹) *
              (petT1Rep p hp.pos j₂ * γi * (petT1Rep p hp.pos (τ j₂))⁻¹)⁻¹ := by group
        rw [hrew]; exact Γ.mul_mem h1 (Γ.inv_mem h2)
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj), hτ⟩
    choose eτ heτ using hσ_ex
    let σ : (TpCosetIndex p × PetT1Idx p) ≃ (TpCosetIndex p × PetT1Idx p) :=
      { toFun := fun ij ↦ (eπ ij.1, eτ ij.1 ij.2)
        invFun := fun ij ↦ (eπ.symm ij.1, (eτ (eπ.symm ij.1)).symm ij.2)
        left_inv := fun ⟨i, j⟩ ↦ by simp
        right_inv := fun ⟨i, j⟩ ↦ by simp }
    refine ⟨σ, fun ⟨i, j⟩ ↦ ?_⟩
    simp only [σ, Equiv.coe_fn_mk]
    have hrew : (petT1Rep p hp.pos j * tpCosetRep p hp.pos i) * δ *
        (petT1Rep p hp.pos (eτ i j) * tpCosetRep p hp.pos (eπ i))⁻¹ =
        petT1Rep p hp.pos j * (tpCosetRep p hp.pos i * δ * (tpCosetRep p hp.pos (eπ i))⁻¹) *
          (petT1Rep p hp.pos (eτ i j))⁻¹ := by group
    rw [hrew]; exact heτ i j
  -- Classify every pair (i, j) into either Sum.inl q₁ (for H₁) or Sum.inr q₂ (for H₂)
  have hcls : ∀ ij : TpCosetIndex p × PetT1Idx p,
      ∃ cls : (Γ ⧸ H₁) ⊕ (Γ ⧸ H₂),
        match cls with
        | Sum.inl q₁ => (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹ ∈ Γ
        | Sum.inr q₂ => (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ ∈ Γ := by
    rintro ⟨i, j⟩
    rcases prod_t1_tp_mem_H1_or_H2 N p hp hN j i with ⟨γ₁, γ₂, hfac⟩ | ⟨γ₁, γ₂, hfac⟩
    · let a : Γ := ⟨(sp4IntToGSp4Pos ℚ γ₂.1)⁻¹, Γ.inv_mem ⟨γ₂.1, γ₂.2, rfl⟩⟩
      let q₁ : Γ ⧸ H₁ := QuotientGroup.mk a
      refine ⟨Sum.inl q₁, ?_⟩
      dsimp only
      have hqa : a⁻¹ * Quotient.out q₁ ∈ H₁ := QuotientGroup.eq.mp (Quotient.out_eq q₁).symm
      have hconj : heckeDiagH1 p hp.pos * (a.1⁻¹ * (Quotient.out q₁).1) *
          (heckeDiagH1 p hp.pos)⁻¹ ∈ Γ := (mem_gammaConjInterRat_iff.mp hqa).2
      rw [← hfac]
      have hrew : sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH1 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 *
          (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹ =
          sp4IntToGSp4Pos ℚ γ₁.1 *
            (heckeDiagH1 p hp.pos * (a.1⁻¹ * (Quotient.out q₁).1) *
              (heckeDiagH1 p hp.pos)⁻¹) := by
        dsimp only [a]; group
      rw [hrew]; exact Γ.mul_mem ⟨γ₁.1, γ₁.2, rfl⟩ hconj
    · let a : Γ := ⟨(sp4IntToGSp4Pos ℚ γ₂.1)⁻¹, Γ.inv_mem ⟨γ₂.1, γ₂.2, rfl⟩⟩
      let q₂ : Γ ⧸ H₂ := QuotientGroup.mk a
      refine ⟨Sum.inr q₂, ?_⟩
      dsimp only
      have hqa : a⁻¹ * Quotient.out q₂ ∈ H₂ := QuotientGroup.eq.mp (Quotient.out_eq q₂).symm
      have hconj : heckeDiagH2 p hp.pos * (a.1⁻¹ * (Quotient.out q₂).1) *
          (heckeDiagH2 p hp.pos)⁻¹ ∈ Γ := (mem_gammaConjInterRat_iff.mp hqa).2
      rw [← hfac]
      have hrew : sp4IntToGSp4Pos ℚ γ₁.1 * heckeDiagH2 p hp.pos * sp4IntToGSp4Pos ℚ γ₂.1 *
          (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ =
          sp4IntToGSp4Pos ℚ γ₁.1 *
            (heckeDiagH2 p hp.pos * (a.1⁻¹ * (Quotient.out q₂).1) *
              (heckeDiagH2 p hp.pos)⁻¹) := by
        dsimp only [a]; group
      rw [hrew]; exact Γ.mul_mem ⟨γ₁.1, γ₁.2, rfl⟩ hconj
  choose clsOf hclsOf using hcls
  -- Fiber cardinality depends only on H₁ vs H₂
  let fib1 : (Γ ⧸ H₁) → Finset (TpCosetIndex p × PetT1Idx p) :=
    fun q₁ ↦ @Finset.filter _ (fun ij ↦ clsOf ij = Sum.inl q₁) (Classical.decPred _) Finset.univ
  let fib2 : (Γ ⧸ H₂) → Finset (TpCosetIndex p × PetT1Idx p) :=
    fun q₂ ↦ @Finset.filter _ (fun ij ↦ clsOf ij = Sum.inr q₂) (Classical.decPred _) Finset.univ
  have hcls_unique1 : ∀ (ij : TpCosetIndex p × PetT1Idx p) (q₁ : Γ ⧸ H₁),
      clsOf ij = Sum.inl q₁ ↔
        (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
          (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹ ∈ Γ := by
    intro ij q₁
    constructor
    · intro heq; have h := hclsOf ij; rw [heq] at h; exact h
    · intro hmem
      have h := hclsOf ij
      cases hc : clsOf ij with
      | inl q₁' =>
        rw [hc] at h
        congr 1
        have hdiff : heckeDiagH1 p hp.pos * ((Quotient.out q₁').1⁻¹ * (Quotient.out q₁).1) *
            (heckeDiagH1 p hp.pos)⁻¹ ∈ Γ := by
          have hrew : heckeDiagH1 p hp.pos * ((Quotient.out q₁').1⁻¹ * (Quotient.out q₁).1) *
              (heckeDiagH1 p hp.pos)⁻¹ =
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH1 p hp.pos * (Quotient.out q₁').1⁻¹)⁻¹)⁻¹ *
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹) := by group
          rw [hrew]; exact Γ.mul_mem (Γ.inv_mem h) hmem
        have hmk : QuotientGroup.mk (s := H₁) (Quotient.out q₁') =
            QuotientGroup.mk (s := H₁) (Quotient.out q₁) := by
          rw [QuotientGroup.eq]
          exact mem_gammaConjInterRat_iff.mpr
            ⟨Γ.mul_mem (Γ.inv_mem (Quotient.out q₁').2) (Quotient.out q₁).2, hdiff⟩
        simpa [Quotient.out_eq] using hmk
      | inr q₂' =>
        exfalso; rw [hc] at h
        have hprod : (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹) *
            (heckeDiagH2 p hp.pos * (Quotient.out q₂').1⁻¹)⁻¹ ∈ Γ := by
          have hrew : (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹) *
              (heckeDiagH2 p hp.pos * (Quotient.out q₂').1⁻¹)⁻¹ =
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹)⁻¹ *
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH2 p hp.pos * (Quotient.out q₂').1⁻¹)⁻¹) := by group
          rw [hrew]; exact Γ.mul_mem (Γ.inv_mem hmem) h
        obtain ⟨u, hu, huEq⟩ := Γ.inv_mem hprod
        obtain ⟨v, hv, hvEq⟩ := Γ.mul_mem (Γ.inv_mem (Quotient.out q₁).2) (Quotient.out q₂').2
        refine heckeDiagH1_disjoint_H2 N p hp ⟨u, hu⟩ ⟨v, hv⟩ ?_
        rw [huEq, hvEq]; group
  have hcls_unique2 : ∀ (ij : TpCosetIndex p × PetT1Idx p) (q₂ : Γ ⧸ H₂),
      clsOf ij = Sum.inr q₂ ↔
        (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
          (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ ∈ Γ := by
    intro ij q₂
    constructor
    · intro heq; have h := hclsOf ij; rw [heq] at h; exact h
    · intro hmem
      have h := hclsOf ij
      cases hc : clsOf ij with
      | inl q₁' =>
        exfalso; rw [hc] at h
        have hprod : (heckeDiagH1 p hp.pos * (Quotient.out q₁').1⁻¹) *
            (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ ∈ Γ := by
          have hrew : (heckeDiagH1 p hp.pos * (Quotient.out q₁').1⁻¹) *
              (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ =
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH1 p hp.pos * (Quotient.out q₁').1⁻¹)⁻¹)⁻¹ *
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹) := by group
          rw [hrew]; exact Γ.mul_mem (Γ.inv_mem h) hmem
        obtain ⟨u, hu, huEq⟩ := Γ.inv_mem hprod
        obtain ⟨v, hv, hvEq⟩ := Γ.mul_mem (Γ.inv_mem (Quotient.out q₁').2) (Quotient.out q₂).2
        refine heckeDiagH1_disjoint_H2 N p hp ⟨u, hu⟩ ⟨v, hv⟩ ?_
        rw [huEq, hvEq]; group
      | inr q₂' =>
        rw [hc] at h
        congr 1
        have hdiff : heckeDiagH2 p hp.pos * ((Quotient.out q₂').1⁻¹ * (Quotient.out q₂).1) *
            (heckeDiagH2 p hp.pos)⁻¹ ∈ Γ := by
          have hrew : heckeDiagH2 p hp.pos * ((Quotient.out q₂').1⁻¹ * (Quotient.out q₂).1) *
              (heckeDiagH2 p hp.pos)⁻¹ =
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH2 p hp.pos * (Quotient.out q₂').1⁻¹)⁻¹)⁻¹ *
              ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
                (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹) := by group
          rw [hrew]; exact Γ.mul_mem (Γ.inv_mem h) hmem
        have hmk : QuotientGroup.mk (s := H₂) (Quotient.out q₂') =
            QuotientGroup.mk (s := H₂) (Quotient.out q₂) := by
          rw [QuotientGroup.eq]
          exact mem_gammaConjInterRat_iff.mpr
            ⟨Γ.mul_mem (Γ.inv_mem (Quotient.out q₂').2) (Quotient.out q₂).2, hdiff⟩
        simpa [Quotient.out_eq] using hmk
  let m₁ : ℕ := (fib1 (QuotientGroup.mk 1)).card
  let m₂ : ℕ := (fib2 (QuotientGroup.mk 1)).card
  have hcard1 : ∀ q₁ : Γ ⧸ H₁, (fib1 q₁).card = m₁ := fun q₁ ↦ by
    let δ : GSp4Pos ℚ := (Quotient.out q₁).1 *
      (Quotient.out (QuotientGroup.mk (s := H₁) (1 : Γ))).1⁻¹
    have hδ : δ ∈ Γ := Γ.mul_mem (Quotient.out q₁).2
      (Γ.inv_mem (Quotient.out (QuotientGroup.mk (s := H₁) (1 : Γ))).2)
    obtain ⟨σ, hσ⟩ := hbijProd δ hδ
    refine Finset.card_bij (fun ij _ ↦ σ ij) (fun ij hij ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun ij' hij' ↦ ?_)
    · simp only [fib1, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rw [hcls_unique1] at hij ⊢
      have hrew : (petT1Rep p hp.pos (σ ij).2 * tpCosetRep p hp.pos (σ ij).1) *
          (heckeDiagH1 p hp.pos * (Quotient.out (QuotientGroup.mk (s := H₁) 1)).1⁻¹)⁻¹ =
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) * δ *
            (petT1Rep p hp.pos (σ ij).2 * tpCosetRep p hp.pos (σ ij).1)⁻¹)⁻¹ *
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹) := by
        dsimp only [δ]; group
      rw [hrew]; exact Γ.mul_mem (Γ.inv_mem (hσ ij)) hij
    · refine ⟨σ.symm ij', ?_, σ.apply_symm_apply ij'⟩
      simp only [fib1, Finset.mem_filter, Finset.mem_univ, true_and] at hij' ⊢
      rw [hcls_unique1] at hij' ⊢
      have hσs := hσ (σ.symm ij')
      rw [σ.apply_symm_apply] at hσs
      have hrew : (petT1Rep p hp.pos (σ.symm ij').2 * tpCosetRep p hp.pos (σ.symm ij').1) *
          (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹ =
          ((petT1Rep p hp.pos (σ.symm ij').2 * tpCosetRep p hp.pos (σ.symm ij').1) * δ *
            (petT1Rep p hp.pos ij'.2 * tpCosetRep p hp.pos ij'.1)⁻¹) *
          ((petT1Rep p hp.pos ij'.2 * tpCosetRep p hp.pos ij'.1) *
            (heckeDiagH1 p hp.pos * (Quotient.out (QuotientGroup.mk (s := H₁) 1)).1⁻¹)⁻¹) := by
        dsimp only [δ]; group
      rw [hrew]; exact Γ.mul_mem hσs hij'
  have hcard2 : ∀ q₂ : Γ ⧸ H₂, (fib2 q₂).card = m₂ := fun q₂ ↦ by
    let δ : GSp4Pos ℚ := (Quotient.out q₂).1 *
      (Quotient.out (QuotientGroup.mk (s := H₂) (1 : Γ))).1⁻¹
    have hδ : δ ∈ Γ := Γ.mul_mem (Quotient.out q₂).2
      (Γ.inv_mem (Quotient.out (QuotientGroup.mk (s := H₂) (1 : Γ))).2)
    obtain ⟨σ, hσ⟩ := hbijProd δ hδ
    refine Finset.card_bij (fun ij _ ↦ σ ij) (fun ij hij ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun ij' hij' ↦ ?_)
    · simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rw [hcls_unique2] at hij ⊢
      have hrew : (petT1Rep p hp.pos (σ ij).2 * tpCosetRep p hp.pos (σ ij).1) *
          (heckeDiagH2 p hp.pos * (Quotient.out (QuotientGroup.mk (s := H₂) 1)).1⁻¹)⁻¹ =
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) * δ *
            (petT1Rep p hp.pos (σ ij).2 * tpCosetRep p hp.pos (σ ij).1)⁻¹)⁻¹ *
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹) := by
        dsimp only [δ]; group
      rw [hrew]; exact Γ.mul_mem (Γ.inv_mem (hσ ij)) hij
    · refine ⟨σ.symm ij', ?_, σ.apply_symm_apply ij'⟩
      simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hij' ⊢
      rw [hcls_unique2] at hij' ⊢
      have hσs := hσ (σ.symm ij')
      rw [σ.apply_symm_apply] at hσs
      have hrew : (petT1Rep p hp.pos (σ.symm ij').2 * tpCosetRep p hp.pos (σ.symm ij').1) *
          (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹ =
          ((petT1Rep p hp.pos (σ.symm ij').2 * tpCosetRep p hp.pos (σ.symm ij').1) * δ *
            (petT1Rep p hp.pos ij'.2 * tpCosetRep p hp.pos ij'.1)⁻¹) *
          ((petT1Rep p hp.pos ij'.2 * tpCosetRep p hp.pos ij'.1) *
            (heckeDiagH2 p hp.pos * (Quotient.out (QuotientGroup.mk (s := H₂) 1)).1⁻¹)⁻¹) := by
        dsimp only [δ]; group
      rw [hrew]; exact Γ.mul_mem hσs hij'
  have _ := hNpos
  refine ⟨m₁, m₂, fun {V} _ f hf ↦ ?_⟩
  rw [← Fintype.sum_prod_type']
  have hpart := (@Finset.sum_fiberwise _ _ _ _ (Classical.decEq _) _
    (Finset.univ : Finset (TpCosetIndex p × PetT1Idx p))
    clsOf (fun ij ↦ f (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1))).symm
  rw [hpart, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    have hconst : ∀ ij ∈ fib1 q₁,
        f (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) =
          f (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹) := fun ij hij ↦ by
      simp only [fib1, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hγ := (hcls_unique1 ij q₁).mp hij
      have hmul : petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1 =
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹)⁻¹) *
          (heckeDiagH1 p hp.pos * (Quotient.out q₁).1⁻¹) := by group
      rw [hmul, hf _ hγ]
    have hfibEq : @Finset.filter _ (fun ij ↦ clsOf ij = Sum.inl q₁)
        (fun ij ↦ Classical.decEq _ (clsOf ij) (Sum.inl q₁)) Finset.univ = fib1 q₁ := by
      ext ij; simp [fib1]
    rw [hfibEq, Finset.sum_congr rfl hconst, Finset.sum_const, hcard1 q₁]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    have hconst : ∀ ij ∈ fib2 q₂,
        f (petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) =
          f (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹) := fun ij hij ↦ by
      simp only [fib2, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hγ := (hcls_unique2 ij q₂).mp hij
      have hmul : petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1 =
          ((petT1Rep p hp.pos ij.2 * tpCosetRep p hp.pos ij.1) *
            (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹)⁻¹) *
          (heckeDiagH2 p hp.pos * (Quotient.out q₂).1⁻¹) := by group
      rw [hmul, hf _ hγ]
    have hfibEq : @Finset.filter _ (fun ij ↦ clsOf ij = Sum.inr q₂)
        (fun ij ↦ Classical.decEq _ (clsOf ij) (Sum.inr q₂)) Finset.univ = fib2 q₂ := by
      ext ij; simp [fib2]
    rw [hfibEq, Finset.sum_congr rfl hconst, Finset.sum_const, hcard2 q₂]

end SamePrimeDecomposition

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHeckeComm
