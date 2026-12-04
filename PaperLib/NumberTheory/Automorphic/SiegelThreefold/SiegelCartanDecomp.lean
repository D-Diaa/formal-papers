/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelCartanBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cartan and Iwasawa Decompositions, Bruhat--Tits Alcove, and Haar Volumes for $\mathrm{GSp}_4$

Establishes the Cartan double-coset decomposition, Iwasawa decomposition, Bruhat--Tits alcove
geometry, extended affine Weyl length function, Borel modular character, and Macdonald--Iwahori--
Matsumoto Haar volume formulas for $\mathrm{GSp}_4(\mathbb{Q}_p)$ over $K_p =
\mathrm{GSp}_4(\mathbb{Z}_p)$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Double-Coset Distinctness and Full Cartan Decomposition**:
   proves $K_p t_v K_p = K_p t_u K_p \iff v = u$ for dominant cocharacters $v, u \in X_*(T)^+$
   using $p$-adic entry and $2 \times 2$-minor norms, and proves
   $\mathrm{GSp}_4(\mathbb{Q}_p) = \bigsqcup_{v \in X_*(T)^+} K_p t_v K_p$ via explicit
   integral symplectic shear reductions.
2. **Iwasawa Decomposition $G = B K_p$**:
   proves that every $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$ factors as $g = t_v u k$ with
   $v \in X_*(T)$, $u \in N(\mathbb{Q}_p)$, and $k \in K_p$, uniquely up to right translation of
   $u$ by $N(\mathbb{Z}_p)$.
3. **Bruhat--Tits Alcove, Extended Affine Weyl Group, and Affine Length**:
   defines the fundamental alcove $\mathcal{A}_0 = \{(x_1, x_2) \mid 0 < x_2 < x_1 < 1/2\}$,
   the extended affine Weyl group $\widetilde{W} = X_*(T) \rtimes W(C_2)$, and the
   Iwahori--Matsumoto affine length function $\ell_{\mathrm{aff}}$, proving $\ell_{\mathrm{aff}}(w)
   = \ell(w)$, $\ell_{\mathrm{aff}}(t_v) = \langle 2\rho, v \rangle$ on $X_*(T)^+$,
   $\ell_{\mathrm{aff}}(s_0) = 1$, $\ell_{\mathrm{aff}}(\omega_{\mathrm{aff}}) = 0$, and
   inversion invariance $\ell_{\mathrm{aff}}(x^{-1}) = \ell_{\mathrm{aff}}(x)$.
4. **Modular Character $\delta_B$ and Macdonald / Iwahori--Matsumoto Haar Volumes**:
   constructs $\delta_B : B(\mathbb{Q}_p) \to \mathbb{R}^\times$, evaluates $\delta_B(t_v) =
   p^{-\langle 2\rho, v \rangle}$, and proves the Macdonald Haar volume identity
   $\mathrm{vol}(K_p t_v K_p)/\mathrm{vol}(K_p) = p^{\langle 2\rho, v \rangle} W(p^{-1}) /
   W_v(p^{-1}) = W(p)^{-1} \sum_{x \in W t_v W} p^{\ell_{\mathrm{aff}}(x)}$ on $X_*(T)^+$.

## Main definitions

* `cartanMinor2`, `CartanInAlcove`, `CartanAffWeyl`, `cartanAffS0`, `cartanAffOmega`,
  `cartanAffLength`, `cartanModularChar`, `cartanWeylStab`, `cartanStabPoincare`,
  `cartanCosetIndex`, `cartanCosetIndexNat`, `cartanAffDoubleCoset`.

## Main results

* `cartan_padic_factor_unit`, `cartanCocharMat_entry_norm_le`, `cartanCocharMat_minor2_norm_le`,
  `cartan_doubleCoset_eq_iff`, `cartan_decomp_existsUnique`, `cartan_iwasawa_decomp`,
  `cartan_iwasawa_unique`.
* `cartanInAlcove_properties`, `cartanAffLength_basics`, `cartanAffLength_inv`,
  `cartanModularChar_eval`, `cartanCosetIndex_eq_nat`, `cartan_iwahori_matsumoto_volume`,
  `cartanCosetIndex_generators`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS **18** (1963), 5--69, doi:10.1007/bf02684781.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke
  rings of $p$-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5--48,
  doi:10.1007/bf02684396.
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Publications of the
  Ramanujan Institute **2** (1971); Springer reprint (2026), doi:10.1007/978-3-032-15671-6.

## Tags

Cartan decomposition, Iwasawa decomposition, Bruhat-Tits alcove, affine Weyl length, Haar volume
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. $p$-Adic Minor Bounds, Double-Coset Distinctness, Cartan & Iwasawa Decompositions -/

section CartanAndIwasawa

/-- Ultrametric entry-norm preservation under left and right multiplication by $K_p$. -/
theorem cartan_entry_norm_mul_compact {p : ℕ} [Fact p.Prime] {g k1 k2 : CartanGSp4 ℚ_[p]}
    (hk1 : k1 ∈ cartanCompactSubgroup p) (hk2 : k2 ∈ cartanCompactSubgroup p) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ i j, ‖g.mat i j‖ ≤ B) :
    ∀ i j, ‖(k1 * g * k2).mat i j‖ ≤ B := by
  rw [cartanCompactSubgroup_mem_iff] at hk1 hk2
  have hL : ∀ i j, ‖(k1 * g).mat i j‖ ≤ B := by
    intro i j
    rw [cartanGSp4_mul_mat, Matrix.mul_apply]
    refine cartan_padic_sum_fin4_le _ fun r ↦ ?_
    rw [norm_mul]
    exact le_trans (mul_le_mul (hk1.2 i r) (hg r j) (norm_nonneg _) zero_le_one) (by linarith)
  intro i j
  rw [cartanGSp4_mul_mat, Matrix.mul_apply]
  refine cartan_padic_sum_fin4_le _ fun r ↦ ?_
  rw [norm_mul]
  exact le_trans (mul_le_mul (hL i r) (hk2.2 r j) (norm_nonneg _) hB) (by linarith)

/-- Explicit $2 \times 2$ minor of a $4 \times 4$ matrix. -/
@[expose]
def cartanMinor2 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (i1 i2 j1 j2 : Fin 4) :
    R :=
  M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1

/-- Evaluation equation for `cartanMinor2`. -/
theorem cartanMinor2_eq {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (i1 i2 j1 j2 : Fin 4) :
    cartanMinor2 M i1 i2 j1 j2 = M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1 := rfl

private lemma cartanMinor2_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R)
    (i1 i2 j1 j2 : Fin 4) :
    cartanMinor2 (A * B) i1 i2 j1 j2 =
      ∑ r : Fin 4, ∑ s : Fin 4, A i1 r * A i2 s * cartanMinor2 B r s j1 j2 := by
  unfold cartanMinor2; simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring

/-- Ultrametric $2 \times 2$-minor norm preservation under left and right multiplication by $K_p$.
-/
theorem cartan_minor2_norm_mul_compact {p : ℕ} [Fact p.Prime] {g k1 k2 : CartanGSp4 ℚ_[p]}
    (hk1 : k1 ∈ cartanCompactSubgroup p) (hk2 : k2 ∈ cartanCompactSubgroup p) {B : ℝ}
    (hg : ∀ i1 i2 j1 j2, ‖cartanMinor2 g.mat i1 i2 j1 j2‖ ≤ B) :
    ∀ i1 i2 j1 j2, ‖cartanMinor2 (k1 * g * k2).mat i1 i2 j1 j2‖ ≤ B := by
  rw [cartanCompactSubgroup_mem_iff] at hk1 hk2
  have hL : ∀ i1 i2 j1 j2, ‖cartanMinor2 (k1 * g).mat i1 i2 j1 j2‖ ≤ B := by
    intro i1 i2 j1 j2
    rw [cartanGSp4_mul_mat, cartanMinor2_mul]
    refine cartan_padic_sum_fin4_le _ fun r ↦ cartan_padic_sum_fin4_le _ fun s ↦ ?_
    rw [norm_mul, norm_mul]
    have h12 : ‖k1.mat i1 r‖ * ‖k1.mat i2 s‖ ≤ 1 :=
      le_trans (mul_le_mul (hk1.2 i1 r) (hk1.2 i2 s) (norm_nonneg _) zero_le_one) (by norm_num)
    exact le_trans (mul_le_mul h12 (hg r s j1 j2) (norm_nonneg _) zero_le_one) (by linarith)
  have hT : ∀ (M : Matrix (Fin 4) (Fin 4) ℚ_[p]) i1 i2 j1 j2,
      cartanMinor2 Mᵀ i1 i2 j1 j2 = cartanMinor2 M j1 j2 i1 i2 := by
    intro M i1 i2 j1 j2; simp [cartanMinor2]; ring
  intro i1 i2 j1 j2
  have heq : cartanMinor2 (k1 * g * k2).mat i1 i2 j1 j2 =
      cartanMinor2 (k2.matᵀ * (k1 * g).matᵀ) j1 j2 i1 i2 := by
    rw [← Matrix.transpose_mul, hT]; rfl
  rw [heq, cartanMinor2_mul]
  refine cartan_padic_sum_fin4_le _ fun r ↦ cartan_padic_sum_fin4_le _ fun s ↦ ?_
  rw [norm_mul, norm_mul]
  have h12 : ‖k2.matᵀ j1 r‖ * ‖k2.matᵀ j2 s‖ ≤ 1 :=
    le_trans (mul_le_mul (hk2.2 r j1) (hk2.2 s j2) (norm_nonneg _) zero_le_one) (by norm_num)
  have hgm : ‖cartanMinor2 (k1 * g).matᵀ r s i1 i2‖ ≤ B := by
    rw [hT]; exact hL i1 i2 r s
  exact le_trans (mul_le_mul h12 hgm (norm_nonneg _) zero_le_one) (by linarith)

/-- Entry-norm bound for a dominant Cartan representative $t_v$: all entries have norm
$\le p^{v.a - v.c}$. -/
theorem cartanCocharMat_entry_norm_le {p : ℕ} [Fact p.Prime] {v : CartanCochar}
    (hdom : CartanIsDominant v) (i j : Fin 4) :
    ‖(cartanCocharMat p v).mat i j‖ ≤ (p : ℝ) ^ (v.a - v.c) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1.le
  rw [cartanIsDominant_iff] at hdom
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ k : Fin 4, ‖(cartanCocharMat p v).mat k k‖ ≤ (p : ℝ) ^ (v.a - v.c) := by
      intro k; match k with
      | 0 | 1 | 2 | 3 =>
        simp only [cartanCocharMat_mat_apply, ↓reduceIte, cartanVec4_eval,
          cartan_norm_primeUnit_zpow]
        exact zpow_le_zpow_right₀ hp1.le (by omega)
    exact hdiag i
  · have h0 : (cartanCocharMat p v).mat i j = 0 := by simp [cartanCocharMat_mat_apply, hij]
    rw [h0, norm_zero]
    exact zpow_nonneg hp0 _

/-- $2 \times 2$-minor norm bound for a dominant Cartan representative $t_v$: all $2 \times 2$
minors have norm $\le p^{v.a + v.b - 2 v.c}$. -/
theorem cartanCocharMat_minor2_norm_le {p : ℕ} [Fact p.Prime] {v : CartanCochar}
    (hdom : CartanIsDominant v) (i1 i2 j1 j2 : Fin 4) :
    ‖cartanMinor2 (cartanCocharMat p v).mat i1 i2 j1 j2‖ ≤
      (p : ℝ) ^ (v.a + v.b - 2 * v.c) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1.le
  rw [cartanIsDominant_iff] at hdom
  by_cases hi : i1 = i2
  · subst hi
    rw [cartanMinor2, mul_comm ((cartanCocharMat p v).mat i1 j2), sub_self, norm_zero]
    exact zpow_nonneg hp0 _
  have hdiag : ∀ i j : Fin 4, i ≠ j → (cartanCocharMat p v).mat i j = 0 := fun i j h ↦ by
    simp [cartanCocharMat_mat_apply, h]
  have hpair : ∀ r s : Fin 4, r ≠ s →
      ‖(cartanCocharMat p v).mat r r * (cartanCocharMat p v).mat s s‖ ≤
        (p : ℝ) ^ (v.a + v.b - 2 * v.c) := by
    intro r s hrs
    rw [norm_mul]
    match r, s with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl hrs
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [cartanCocharMat_mat_apply, cartanVec4_eval, ↓reduceIte,
        cartan_norm_primeUnit_zpow, ← zpow_add₀ (ne_of_gt (lt_trans zero_lt_one hp1))]
      exact zpow_le_zpow_right₀ hp1.le (by omega)
  unfold cartanMinor2
  by_cases h1 : i1 = j1 ∧ i2 = j2
  · rcases h1 with ⟨rfl, rfl⟩
    rw [hdiag i1 i2 hi, zero_mul, sub_zero]
    exact hpair i1 i2 hi
  · by_cases h2 : i1 = j2 ∧ i2 = j1
    · rcases h2 with ⟨rfl, rfl⟩
      rw [hdiag i1 i2 hi, zero_mul, zero_sub, norm_neg]
      exact hpair i1 i2 hi
    · have hz1 : (cartanCocharMat p v).mat i1 j1 * (cartanCocharMat p v).mat i2 j2 = 0 := by
        by_cases ha : i1 = j1
        · rw [hdiag i2 j2 (fun h ↦ h1 ⟨ha, h⟩), mul_zero]
        · rw [hdiag i1 j1 ha, zero_mul]
      have hz2 : (cartanCocharMat p v).mat i1 j2 * (cartanCocharMat p v).mat i2 j1 = 0 := by
        by_cases ha : i1 = j2
        · rw [hdiag i2 j1 (fun h ↦ h2 ⟨ha, h⟩), mul_zero]
        · rw [hdiag i1 j2 ha, zero_mul]
      rw [hz1, hz2, sub_self, norm_zero]
      exact zpow_nonneg hp0 _

/-- Double-coset distinctness on $X_*(T)^+$: two dominant Cartan representatives lie in the same
$K_p$-double coset if and only if they are equal. -/
theorem cartan_doubleCoset_eq_iff {p : ℕ} [Fact p.Prime] {v u : CartanCochar}
    (hv : CartanIsDominant v) (hu : CartanIsDominant u) :
    (∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
      k1 * cartanCocharMat p v * k2 = cartanCocharMat p u) ↔ v = u := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := zero_le_one.trans hp1.le
  have hle_of_eq : ∀ {w1 w2 : CartanCochar}, CartanIsDominant w1 → CartanIsDominant w2 →
      (∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
        k1 * cartanCocharMat p w1 * k2 = cartanCocharMat p w2) →
      w2.c = w1.c ∧ w2.a ≤ w1.a ∧ w2.a + w2.b ≤ w1.a + w1.b := by
    rintro w1 w2 h1 _ ⟨k1, hk1, k2, hk2, heq⟩
    have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
    have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
    have hc : w2.c = w1.c := by
      have hsim : ‖((cartanCocharMat p w2).sim : ℚ_[p])‖ =
          ‖((k1 * cartanCocharMat p w1 * k2).sim : ℚ_[p])‖ := by rw [heq]
      simp only [cartanGSp4_mul_sim, Units.val_mul, norm_mul, hk1'.1, hk2'.1, one_mul, mul_one,
        cartanCocharMat_sim] at hsim
      rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow] at hsim
      have : -w2.c = -w1.c := (zpow_right_strictMono₀ hp1).injective hsim
      omega
    have hentry := cartan_entry_norm_mul_compact hk1 hk2 (zpow_nonneg hp0 _)
      (cartanCocharMat_entry_norm_le h1) 2 2
    rw [heq] at hentry
    simp only [cartanCocharMat_mat_apply, cartanVec4_eval, ↓reduceIte] at hentry
    rw [cartan_norm_primeUnit_zpow, neg_sub] at hentry
    have ha_le : w2.a - w2.c ≤ w1.a - w1.c := (zpow_le_zpow_iff_right₀ hp1).mp hentry
    have hmin := cartan_minor2_norm_mul_compact hk1 hk2
      (cartanCocharMat_minor2_norm_le h1) 2 3 2 3
    rw [heq] at hmin
    have h23 : ‖cartanMinor2 (cartanCocharMat p w2).mat 2 3 2 3‖ =
        (p : ℝ) ^ (w2.a + w2.b - 2 * w2.c) := by
      simp only [cartanMinor2, cartanCocharMat_mat_apply, cartanVec4_eval,
        ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero, norm_mul]
      rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow,
        ← zpow_add₀ (ne_of_gt (lt_trans zero_lt_one hp1))]
      congr 1; omega
    rw [h23] at hmin
    have hab_le : w2.a + w2.b - 2 * w2.c ≤ w1.a + w1.b - 2 * w1.c :=
      (zpow_le_zpow_iff_right₀ hp1).mp hmin
    exact ⟨hc, by omega, by omega⟩
  constructor
  · intro h
    have h1 := hle_of_eq hv hu h
    rcases h with ⟨k1, hk1, k2, hk2, heq⟩
    have hrev : ∃ k1' ∈ cartanCompactSubgroup p, ∃ k2' ∈ cartanCompactSubgroup p,
        k1' * cartanCocharMat p u * k2' = cartanCocharMat p v := by
      refine ⟨k1⁻¹, (cartanCompactSubgroup p).inv_mem hk1, k2⁻¹,
        (cartanCompactSubgroup p).inv_mem hk2, ?_⟩
      rw [← heq]; group
    have h2 := hle_of_eq hu hv hrev
    ext <;> omega
  · rintro rfl
    exact ⟨1, (cartanCompactSubgroup p).one_mem, 1, (cartanCompactSubgroup p).one_mem, by simp⟩

/-- Every nonzero element of $\mathbb{Q}_p$ factors as a power of $p$ times a $p$-adic unit. -/
theorem cartan_padic_factor_unit {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ (e : ℤ) (u : ℚ_[p]ˣ), ‖(u : ℚ_[p])‖ = 1 ∧
      x = ((cartanPrimeUnit p ^ e : ℚ_[p]ˣ) : ℚ_[p]) * u := by
  let e : ℤ := x.valuation
  have hnorm : ‖x‖ = (p : ℝ) ^ (-e) := Padic.norm_eq_zpow_neg_valuation hx
  let v : ℚ_[p] := ((cartanPrimeUnit p ^ (-e) : ℚ_[p]ˣ) : ℚ_[p]) * x
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_mul, hnorm]
    rw [cartan_norm_primeUnit_zpow, neg_neg]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
  have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  refine ⟨e, Units.mk0 v hv_ne, hv_norm, ?_⟩
  simp only [Units.val_mk0, v, ← mul_assoc]
  have h1 : ((cartanPrimeUnit p ^ e : ℚ_[p]ˣ) : ℚ_[p]) *
      ((cartanPrimeUnit p ^ (-e) : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [h1, one_mul]

private def cartanShear10 {K : Type*} [Field K] (a : K) : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 a 1 0 0)
    (cartanVec4 0 0 1 (-a)) (cartanVec4 0 0 0 1)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ_eq, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four]

private def cartanShear30 {K : Type*} [Field K] (a : K) : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 1 0 0)
    (cartanVec4 0 a 1 0) (cartanVec4 a 0 0 1)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ_eq, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four]

private def cartanShear20 {K : Type*} [Field K] (a : K) : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 1 0 0)
    (cartanVec4 a 0 1 0) (cartanVec4 0 0 0 1)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ_eq, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four]

private def cartanShear31 {K : Type*} [Field K] (a : K) : CartanGSp4 K where
  mat := cartanMat4 (cartanVec4 1 0 0 0) (cartanVec4 0 1 0 0)
    (cartanVec4 0 0 1 0) (cartanVec4 0 a 0 1)
  sim := 1
  isGSp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cartanSympJ_eq, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four]

private lemma cartanShears_mem_compact {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) :
    cartanShear10 a ∈ cartanCompactSubgroup p ∧
      cartanShear30 a ∈ cartanCompactSubgroup p ∧
      cartanShear20 a ∈ cartanCompactSubgroup p ∧
      cartanShear31 a ∈ cartanCompactSubgroup p := by
  simp only [cartanCompactSubgroup_mem_iff]
  refine ⟨⟨by simp [cartanShear10], fun i j ↦ ?_⟩, ⟨by simp [cartanShear30], fun i j ↦ ?_⟩,
    ⟨by simp [cartanShear20], fun i j ↦ ?_⟩, ⟨by simp [cartanShear31], fun i j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [cartanShear10, cartanVec4_eval, ha]
  · fin_cases i <;> fin_cases j <;> simp [cartanShear30, cartanVec4_eval, ha]
  · fin_cases i <;> fin_cases j <;> simp [cartanShear20, cartanVec4_eval, ha]
  · fin_cases i <;> fin_cases j <;> simp [cartanShear31, cartanVec4_eval, ha]

private lemma cartan_clear_col0 {p : ℕ} [Fact p.Prime] {g : CartanGSp4 ℚ_[p]}
    (h00 : g.mat 0 0 ≠ 0) (hcol : ∀ i : Fin 4, ‖g.mat i 0‖ ≤ ‖g.mat 0 0‖) :
    ∃ k ∈ cartanCompactSubgroup p,
      k.mat 0 0 = 1 ∧ k.mat 0 1 = 0 ∧ k.mat 0 2 = 0 ∧ k.mat 0 3 = 0 ∧
      (k * g).mat 0 0 = g.mat 0 0 ∧ (k * g).mat 1 0 = 0 ∧
      (k * g).mat 2 0 = 0 ∧ (k * g).mat 3 0 = 0 := by
  have hdiv : ∀ x : ℚ_[p], ‖x‖ ≤ ‖g.mat 0 0‖ → ‖-(x / g.mat 0 0)‖ ≤ 1 := by
    intro x hx; rw [norm_neg, norm_div]
    exact (div_le_one (norm_pos_iff.mpr h00)).mpr hx
  let s1 := cartanShear10 (-(g.mat 1 0 / g.mat 0 0))
  let s3 := cartanShear30 (-(g.mat 3 0 / g.mat 0 0))
  have hs1 : s1 ∈ cartanCompactSubgroup p := (cartanShears_mem_compact (hdiv _ (hcol 1))).1
  have hs3 : s3 ∈ cartanCompactSubgroup p := (cartanShears_mem_compact (hdiv _ (hcol 3))).2.1
  let g1 := s3 * s1 * g
  have hg1_00 : g1.mat 0 0 = g.mat 0 0 := by
    simp [g1, s1, s3, cartanShear10, cartanShear30, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hg1_10 : g1.mat 1 0 = 0 := by
    simp only [g1, s1, s3, cartanGSp4_mul_mat, cartanShear10, cartanShear30, cartanMat4_apply,
      cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue]
    field_simp [h00]; ring
  have hg1_30 : g1.mat 3 0 = 0 := by
    simp only [g1, s1, s3, cartanGSp4_mul_mat, cartanShear10, cartanShear30, cartanMat4_apply,
      cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue]
    field_simp [h00]; ring
  have hg1_20 : ‖g1.mat 2 0‖ ≤ ‖g.mat 0 0‖ := by
    have hk := (cartanCompactSubgroup_mem_iff _).mp ((cartanCompactSubgroup p).mul_mem hs3 hs1)
    rw [show g1.mat 2 0 = ∑ r : Fin 4, (s3 * s1).mat 2 r * g.mat r 0 by
      simp [g1, Matrix.mul_apply]]
    refine cartan_padic_sum_fin4_le _ fun r ↦ ?_
    rw [norm_mul]
    exact le_trans (mul_le_mul (hk.2 2 r) (hcol r) (norm_nonneg _) zero_le_one) (by linarith)
  let s2 := cartanShear20 (-(g1.mat 2 0 / g.mat 0 0))
  have hs2 : s2 ∈ cartanCompactSubgroup p := (cartanShears_mem_compact (hdiv _ hg1_20)).2.2.1
  have hEq : s2 * s3 * s1 * g = s2 * g1 := by simp only [g1, mul_assoc]
  refine ⟨s2 * s3 * s1,
    (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hs2 hs3) hs1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s1, s2, s3, cartanShear10, cartanShear20, cartanShear30, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four]
  · simp [s1, s2, s3, cartanShear10, cartanShear20, cartanShear30, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four]
  · simp [s1, s2, s3, cartanShear10, cartanShear20, cartanShear30, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four]
  · simp [s1, s2, s3, cartanShear10, cartanShear20, cartanShear30, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four]
  · rw [hEq]; simp [s2, cartanShear20, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four, hg1_00]
  · rw [hEq]; simp [s2, cartanShear20, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four, hg1_10]
  · rw [hEq]; simp only [s2, cartanGSp4_mul_mat, cartanShear20, cartanMat4_apply, cartanVec4_eval,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.isValue, hg1_00]
    field_simp [h00]; ring
  · rw [hEq]; simp [s2, cartanShear20, cartanVec4_eval, Matrix.mul_apply,
      Fin.sum_univ_four, hg1_30]

private lemma cartan_move_max_to_00 {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
      (k1 * g * k2).mat 0 0 ≠ 0 ∧
      ∀ i j, ‖(k1 * g * k2).mat i j‖ ≤ ‖(k1 * g * k2).mat 0 0‖ := by
  have hne : ∃ i j : Fin 4, g.mat i j ≠ 0 := by
    by_contra h; push Not at h
    have hg0 : g.mat = 0 := by ext i j; exact h i j
    have hsim := g.isGSp
    rw [cartanIsGSp4_iff] at hsim
    rw [hg0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul] at hsim
    have h02 : (0 : Matrix (Fin 4) (Fin 4) ℚ_[p]) 0 2 =
        ((g.sim : ℚ_[p]) • cartanSympJ ℚ_[p]) 0 2 :=
      congrFun (congrFun hsim 0) 2
    simp [cartanSympJ_eq, cartanVec4_eval] at h02
    exact g.sim.ne_zero h02.symm
  rcases Finset.exists_max_image Finset.univ (fun q : Fin 4 × Fin 4 ↦ ‖g.mat q.1 q.2‖)
      Finset.univ_nonempty with ⟨⟨i0, j0⟩, _, hmax⟩
  have hij_ne : g.mat i0 j0 ≠ 0 := by
    rcases hne with ⟨i1, j1, h1⟩
    intro h0; have hle := hmax (i1, j1) (Finset.mem_univ _); rw [h0, norm_zero] at hle
    exact h1 (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  rcases cartanWeylMat_row_to_zero (p := p) i0 with ⟨wL, hwL⟩
  rcases cartanWeylMat_row_to_zero (p := p) j0 with ⟨wR, hwR⟩
  let k1 := cartanWeylMat ℚ_[p] wL
  let k2 := cartanTranspose (cartanWeylMat ℚ_[p] wR)
  have hk1 : k1 ∈ cartanCompactSubgroup p := cartanWeylMat_mem_compact wL
  have hk2 : k2 ∈ cartanCompactSubgroup p :=
    cartanCompactSubgroup_transpose (cartanWeylMat_mem_compact wR)
  have hnorm00 : ‖(k1 * g * k2).mat 0 0‖ = ‖g.mat i0 j0‖ := by
    have hT : (k1 * g * k2).mat 0 0 = ((cartanWeylMat ℚ_[p] wR).mat * (k1 * g).matᵀ) 0 0 := by
      simp [k2, Matrix.mul_apply, Fin.sum_univ_four, mul_comm]
    rw [hT, hwR, Matrix.transpose_apply, cartanGSp4_mul_mat, hwL]
  refine ⟨k1, hk1, k2, hk2, ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hnorm00
    exact hij_ne (norm_eq_zero.mp hnorm00.symm)
  · rw [hnorm00]
    exact cartan_entry_norm_mul_compact hk1 hk2 (norm_nonneg _)
      (fun i j ↦ hmax (i, j) (Finset.mem_univ _))

/-- Full Cartan decomposition of $\mathrm{GSp}_4(\mathbb{Q}_p)$: every
$g \in \mathrm{GSp}_4(\mathbb{Q}_p)$ lies in $K_p t_v K_p$ for a unique dominant
$v \in X_*(T)^+$. -/
theorem cartan_decomp_existsUnique {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    ∃! v : CartanCochar, CartanIsDominant v ∧
      ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
        g = k1 * cartanCocharMat p v * k2 := by
  suffices hex : ∃ v : CartanCochar, CartanIsDominant v ∧
      ∃ k1 ∈ cartanCompactSubgroup p, ∃ k2 ∈ cartanCompactSubgroup p,
        g = k1 * cartanCocharMat p v * k2 by
    rcases hex with ⟨v, hv, k1, hk1, k2, hk2, hgeq⟩
    refine ⟨v, ⟨hv, k1, hk1, k2, hk2, hgeq⟩, ?_⟩
    rintro u ⟨hu, l1, hl1, l2, hl2, hgeq'⟩
    have hrel : (l1⁻¹ * k1) * cartanCocharMat p v * (k2 * l2⁻¹) = cartanCocharMat p u := by
      calc (l1⁻¹ * k1) * cartanCocharMat p v * (k2 * l2⁻¹)
          = l1⁻¹ * (k1 * cartanCocharMat p v * k2) * l2⁻¹ := by group
        _ = l1⁻¹ * (l1 * cartanCocharMat p u * l2) * l2⁻¹ := by rw [← hgeq, hgeq']
        _ = cartanCocharMat p u := by group
    exact ((cartan_doubleCoset_eq_iff hv hu).mp
      ⟨l1⁻¹ * k1, (cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hl1) hk1,
       k2 * l2⁻¹, (cartanCompactSubgroup p).mul_mem hk2 ((cartanCompactSubgroup p).inv_mem hl2),
       hrel⟩).symm
  -- Step 1: isolate (0,0) and hence (2,2) by symplectic orthogonality
  rcases cartan_move_max_to_00 g with ⟨u1, hu1, u2, hu2, h00, hmax⟩
  set g0 := u1 * g * u2
  rcases cartan_clear_col0 h00 (fun i ↦ hmax i 0) with
    ⟨v1, hv1, _, _, _, _, hg1_00, hg1_10, hg1_20, hg1_30⟩
  set g1 := v1 * g0
  have hg1_max : ∀ i j, ‖g1.mat i j‖ ≤ ‖g1.mat 0 0‖ := by
    rw [hg1_00]
    have h' := cartan_entry_norm_mul_compact hv1 (cartanCompactSubgroup p).one_mem
      (norm_nonneg _) hmax
    simpa [g1, g0, mul_one] using h'
  have hg1T_00 : (cartanTranspose g1).mat 0 0 ≠ 0 := by
    rw [cartanTranspose_mat]; exact show g1.mat 0 0 ≠ 0 by rwa [hg1_00]
  rcases cartan_clear_col0 hg1T_00 (fun i ↦ by
      rw [cartanTranspose_mat]; exact hg1_max 0 i) with
    ⟨v2T, hv2T, hv2T00, hv2T01, hv2T02, hv2T03, hh00T, hh01, hh02, hh03⟩
  let v2 := cartanTranspose v2T
  have hv2 : v2 ∈ cartanCompactSubgroup p := cartanCompactSubgroup_transpose hv2T
  let h := g1 * v2
  have hhT : cartanTranspose h = v2T * cartanTranspose g1 := by
    have hL := (cartanTranspose_laws g1 v2).2.1
    rw [hL, show cartanTranspose v2 = v2T from (cartanTranspose_laws v2T 1).2.2.1]
  have h00_ne : h.mat 0 0 ≠ 0 := by
    have : (cartanTranspose h).mat 0 0 = h.mat 0 0 := by simp
    rw [← this, hhT, hh00T]; exact hg1T_00
  have h01 : h.mat 0 1 = 0 := by
    have : (cartanTranspose h).mat 1 0 = h.mat 0 1 := by simp
    rw [← this, hhT]; exact hh01
  have h02 : h.mat 0 2 = 0 := by
    have : (cartanTranspose h).mat 2 0 = h.mat 0 2 := by simp
    rw [← this, hhT]; exact hh02
  have h03 : h.mat 0 3 = 0 := by
    have : (cartanTranspose h).mat 3 0 = h.mat 0 3 := by simp
    rw [← this, hhT]; exact hh03
  have h10 : h.mat 1 0 = 0 := by
    simp [h, v2, Matrix.mul_apply, Fin.sum_univ_four,
      hg1_10, hv2T00, hv2T01, hv2T02, hv2T03]
  have h20 : h.mat 2 0 = 0 := by
    simp [h, v2, Matrix.mul_apply, Fin.sum_univ_four,
      hg1_20, hv2T00, hv2T01, hv2T02, hv2T03]
  have h30 : h.mat 3 0 = 0 := by
    simp [h, v2, Matrix.mul_apply, Fin.sum_univ_four,
      hg1_30, hv2T00, hv2T01, hv2T02, hv2T03]
  have hrow2 : h.mat 2 1 = 0 ∧ h.mat 2 3 = 0 := by
    have e1 := congrFun (congrFun h.isGSp 0) 1
    have e3 := congrFun (congrFun h.isGSp 0) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, h10, h20, h30, zero_mul, mul_zero, add_zero, zero_add, mul_one] at e1 e3
    exact ⟨(mul_eq_zero.mp e1).resolve_left h00_ne, (mul_eq_zero.mp e3).resolve_left h00_ne⟩
  have hcol2 : h.mat 1 2 = 0 ∧ h.mat 3 2 = 0 := by
    have hGT := (cartanTranspose h).isGSp
    have e1 := congrFun (congrFun hGT 0) 1
    have e3 := congrFun (congrFun hGT 0) 3
    simp only [cartanTranspose_mat, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, h01, h02, h03, zero_mul, mul_zero,
      add_zero, zero_add, mul_one] at e1 e3
    exact ⟨(mul_eq_zero.mp e1).resolve_left h00_ne, (mul_eq_zero.mp e3).resolve_left h00_ne⟩
  -- Step 2: diagonalize the 2x2 block in indices {1, 3} using s2 and shear31
  have h13_nz : h.mat 1 1 ≠ 0 ∨ h.mat 1 3 ≠ 0 ∨ h.mat 3 1 ≠ 0 ∨ h.mat 3 3 ≠ 0 := by
    by_contra hall; push Not at hall
    have e13 := congrFun (congrFun h.isGSp 1) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, h01, hrow2.1, hall.1, hall.2.2.1, zero_mul, add_zero, mul_one] at e13
    exact h.sim.ne_zero e13.symm
  have hswap13 : ∃ wL ∈ cartanCompactSubgroup p, ∃ wR ∈ cartanCompactSubgroup p,
      let q := wL * h * wR
      q.mat 0 0 = h.mat 0 0 ∧
      q.mat 1 0 = 0 ∧ q.mat 2 0 = 0 ∧ q.mat 3 0 = 0 ∧
      q.mat 0 1 = 0 ∧ q.mat 0 2 = 0 ∧ q.mat 0 3 = 0 ∧
      q.mat 2 1 = 0 ∧ q.mat 2 3 = 0 ∧ q.mat 1 2 = 0 ∧ q.mat 3 2 = 0 ∧
      q.mat 1 1 ≠ 0 ∧ ‖q.mat 3 1‖ ≤ ‖q.mat 1 1‖ ∧ ‖q.mat 1 3‖ ≤ ‖q.mat 1 1‖ := by
    have hS2 : cartanWeylS2Mat ℚ_[p] ∈ cartanCompactSubgroup p :=
      (cartanWeylMat_generators ℚ_[p]).2 ▸ cartanWeylMat_mem_compact .s2
    let S2 := cartanWeylS2Mat ℚ_[p]
    have hS2T : cartanTranspose S2 ∈ cartanCompactSubgroup p := cartanCompactSubgroup_transpose hS2
    have h1 := (cartanCompactSubgroup p).one_mem
    have hnz : ∀ x : ℚ_[p], ‖h.mat 1 1‖ ≤ ‖x‖ → ‖h.mat 1 3‖ ≤ ‖x‖ →
        ‖h.mat 3 1‖ ≤ ‖x‖ → ‖h.mat 3 3‖ ≤ ‖x‖ → x ≠ 0 := by
      intro x hx1 hx2 hx3 hx4 hx0
      rw [hx0, norm_zero] at hx1 hx2 hx3 hx4
      rcases h13_nz with hz | hz | hz | hz
      · exact hz (norm_eq_zero.mp (le_antisymm hx1 (norm_nonneg _)))
      · exact hz (norm_eq_zero.mp (le_antisymm hx2 (norm_nonneg _)))
      · exact hz (norm_eq_zero.mp (le_antisymm hx3 (norm_nonneg _)))
      · exact hz (norm_eq_zero.mp (le_antisymm hx4 (norm_nonneg _)))
    have hle1 : max ‖h.mat 1 1‖ ‖h.mat 1 3‖ ≤
        max (max ‖h.mat 1 1‖ ‖h.mat 1 3‖) (max ‖h.mat 3 1‖ ‖h.mat 3 3‖) := le_max_left _ _
    have hle2 : max ‖h.mat 3 1‖ ‖h.mat 3 3‖ ≤
        max (max ‖h.mat 1 1‖ ‖h.mat 1 3‖) (max ‖h.mat 3 1‖ ‖h.mat 3 3‖) := le_max_right _ _
    rcases max_choice (max ‖h.mat 1 1‖ ‖h.mat 1 3‖) (max ‖h.mat 3 1‖ ‖h.mat 3 3‖) with hm | hm
    · rcases max_choice ‖h.mat 1 1‖ ‖h.mat 1 3‖ with ha | ha
      · have h13 : ‖h.mat 1 3‖ ≤ ‖h.mat 1 1‖ := by linarith [le_max_right ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h31 : ‖h.mat 3 1‖ ≤ ‖h.mat 1 1‖ := by linarith [le_max_left ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        have h33 : ‖h.mat 3 3‖ ≤ ‖h.mat 1 1‖ := by linarith [le_max_right ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        refine ⟨1, h1, 1, h1, ?_⟩
        simp [h10, h20, h30, h01, h02, h03, hrow2.1, hrow2.2, hcol2.1, hcol2.2,
          hnz _ le_rfl h13 h31 h33, h31, h13]
      · have h11 : ‖h.mat 1 1‖ ≤ ‖h.mat 1 3‖ := by linarith [le_max_left ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h31 : ‖h.mat 3 1‖ ≤ ‖h.mat 1 3‖ := by linarith [le_max_left ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        have h33 : ‖h.mat 3 3‖ ≤ ‖h.mat 1 3‖ := by linarith [le_max_right ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        refine ⟨1, h1, cartanTranspose S2, hS2T, ?_⟩
        simp [S2, cartanWeylS2Mat_mat, cartanVec4_eval, Matrix.mul_apply,
          Fin.sum_univ_four, h10, h20, h30, h01, h02, h03, hrow2.1, hrow2.2, hcol2.1, hcol2.2,
          hnz _ h11 le_rfl h31 h33, h11, h33]
    · rcases max_choice ‖h.mat 3 1‖ ‖h.mat 3 3‖ with hb | hb
      · have h11 : ‖h.mat 1 1‖ ≤ ‖h.mat 3 1‖ := by linarith [le_max_left ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h13 : ‖h.mat 1 3‖ ≤ ‖h.mat 3 1‖ := by linarith [le_max_right ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h33 : ‖h.mat 3 3‖ ≤ ‖h.mat 3 1‖ := by linarith [le_max_right ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        refine ⟨S2, hS2, 1, h1, ?_⟩
        simp [S2, cartanWeylS2Mat_mat, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four,
          h10, h20, h30, h01, h02, h03, hrow2.1, hrow2.2, hcol2.1, hcol2.2,
          hnz _ h11 h13 le_rfl h33, h11, h33]
      · have h11 : ‖h.mat 1 1‖ ≤ ‖h.mat 3 3‖ := by linarith [le_max_left ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h13 : ‖h.mat 1 3‖ ≤ ‖h.mat 3 3‖ := by linarith [le_max_right ‖h.mat 1 1‖ ‖h.mat 1 3‖]
        have h31 : ‖h.mat 3 1‖ ≤ ‖h.mat 3 3‖ := by linarith [le_max_left ‖h.mat 3 1‖ ‖h.mat 3 3‖]
        refine ⟨S2, hS2, cartanTranspose S2, hS2T, ?_⟩
        simp [S2, cartanWeylS2Mat_mat, cartanVec4_eval, Matrix.mul_apply,
          Fin.sum_univ_four, h10, h20, h30, h01, h02, h03, hrow2.1, hrow2.2, hcol2.1, hcol2.2,
          hnz _ h11 h13 h31 le_rfl, h13, h31]
  rcases hswap13 with ⟨wL, hwL, wR, hwR, hq00, hq10, hq20, hq30, hq01, hq02, hq03,
    hq21, hq23, hq12, hq32, hq11_ne, hq31_le, hq13_le⟩
  set q := wL * h * wR
  let shL := cartanShear31 (-(q.mat 3 1 / q.mat 1 1))
  let shR := cartanTranspose (cartanShear31 (-(q.mat 1 3 / q.mat 1 1)))
  have hshL : shL ∈ cartanCompactSubgroup p :=
    (cartanShears_mem_compact (by
      rw [norm_neg, norm_div]; exact (div_le_one (norm_pos_iff.mpr hq11_ne)).mpr hq31_le)).2.2.2
  have hshR : shR ∈ cartanCompactSubgroup p :=
    cartanCompactSubgroup_transpose (cartanShears_mem_compact (by
      rw [norm_neg, norm_div]; exact (div_le_one (norm_pos_iff.mpr hq11_ne)).mpr hq13_le)).2.2.2
  let d := shL * q * shR
  have hd_diag : ∀ i j : Fin 4, i ≠ j → d.mat i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (simp [d, shL, shR, cartanShear31, cartanVec4_eval,
          Matrix.mul_apply, Fin.sum_univ_four, hq10, hq20, hq30, hq01, hq02, hq03,
          hq21, hq23, hq12, hq32, mul_div_cancel₀ _ hq11_ne, div_mul_cancel₀ _ hq11_ne])
  have hd00 : d.mat 0 0 ≠ 0 := by
    have : d.mat 0 0 = h.mat 0 0 := by
      simp [d, shL, shR, cartanShear31, cartanVec4_eval,
        Matrix.mul_apply, Fin.sum_univ_four, hq00]
    rw [this]; exact h00_ne
  have hd11 : d.mat 1 1 ≠ 0 := by
    have : d.mat 1 1 = q.mat 1 1 := by
      simp [d, shL, shR, cartanShear31, cartanVec4_eval,
        Matrix.mul_apply, Fin.sum_univ_four]
    rw [this]; exact hq11_ne
  have hd_vals := cartanBorel_diag_ne_zero (b := d) ((cartanBorelSubgroup_mem_iff d).mpr
    ⟨hd_diag 1 0 (by decide), hd_diag 2 0 (by decide), hd_diag 3 0 (by decide),
     hd_diag 2 1 (by decide), hd_diag 3 1 (by decide), hd_diag 2 3 (by decide)⟩)
  -- Step 3: pull out p-adic units and Weyl-conjugate to X_*(T)^+
  rcases cartan_padic_factor_unit d.sim.ne_zero with ⟨ec, uc, huc, heq_c⟩
  rcases cartan_padic_factor_unit hd00 with ⟨ea, ua, hua, heq_a⟩
  rcases cartan_padic_factor_unit hd11 with ⟨eb, ub, hub, heq_b⟩
  let udiag := cartanDiag uc ua ub
  have hudiag : udiag ∈ cartanCompactSubgroup p := by
    rw [cartanCompactSubgroup_mem_iff]
    refine ⟨by simpa [udiag] using huc, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [udiag, cartanDiag_mat_apply, cartanVec4_eval, huc, hua, hub]
  have hd_eq : d = udiag * cartanCocharMat p ⟨ea, eb, ec⟩ := by
    ext1
    · ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp [udiag, cartanCocharMat_mat_apply, cartanDiag_mat_apply, cartanVec4_eval,
            Matrix.mul_apply, heq_a, mul_comm]
        · simp [udiag, cartanCocharMat_mat_apply, cartanDiag_mat_apply, cartanVec4_eval,
            Matrix.mul_apply, heq_b, mul_comm]
        · change d.mat 2 2 = (udiag * cartanCocharMat p ⟨ea, eb, ec⟩).mat 2 2
          have h2 : (udiag * cartanCocharMat p ⟨ea, eb, ec⟩).mat 2 2 =
              ((uc * ua⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) *
                ((cartanPrimeUnit p ^ (ec - ea) : ℚ_[p]ˣ) : ℚ_[p]) := by
            simp [udiag, cartanCocharMat_mat_apply, cartanDiag_mat_apply, cartanVec4_eval,
              Matrix.mul_apply]
          rw [h2, hd_vals.2.2.1, heq_c, heq_a, zpow_sub]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp [ua.ne_zero, (cartanPrimeUnit p ^ ea).ne_zero]
        · change d.mat 3 3 = (udiag * cartanCocharMat p ⟨ea, eb, ec⟩).mat 3 3
          have h3 : (udiag * cartanCocharMat p ⟨ea, eb, ec⟩).mat 3 3 =
              ((uc * ub⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) *
                ((cartanPrimeUnit p ^ (ec - eb) : ℚ_[p]ˣ) : ℚ_[p]) := by
            simp [udiag, cartanCocharMat_mat_apply, cartanDiag_mat_apply, cartanVec4_eval,
              Matrix.mul_apply]
          rw [h3, hd_vals.2.2.2, heq_c, heq_b, zpow_sub]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp [ub.ne_zero, (cartanPrimeUnit p ^ eb).ne_zero]
      · rw [hd_diag i j hij]
        fin_cases i <;> fin_cases j <;>
          simp [udiag, cartanCocharMat_mat_apply, cartanDiag_mat_apply, cartanVec4_eval,
            Matrix.mul_apply] at hij ⊢
    · apply Units.ext
      simp only [cartanGSp4_mul_sim, Units.val_mul, udiag, cartanCocharMat_sim, cartanDiag_sim,
        heq_c]
      ring
  rcases (cartan_existsUnique_dominant_conjugate ⟨ea, eb, ec⟩).exists with ⟨v, hv, w, hw⟩
  let kw := cartanWeylMat ℚ_[p] w
  have hkw : kw ∈ cartanCompactSubgroup p := cartanWeylMat_mem_compact w
  have hconj : cartanCocharMat p ⟨ea, eb, ec⟩ = kw⁻¹ * cartanCocharMat p v * kw := by
    have hc := cartanWeylMat_conj_cochar p w ⟨ea, eb, ec⟩
    rw [hw] at hc
    calc cartanCocharMat p ⟨ea, eb, ec⟩
        = kw⁻¹ * (kw * cartanCocharMat p ⟨ea, eb, ec⟩ * kw⁻¹) * kw := by group
      _ = kw⁻¹ * cartanCocharMat p v * kw := by rw [hc]
  let L := shL * wL * v1 * u1
  let R := u2 * v2 * wR * shR
  have hL : L ∈ cartanCompactSubgroup p :=
    (cartanCompactSubgroup p).mul_mem
      ((cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hshL hwL) hv1) hu1
  have hR : R ∈ cartanCompactSubgroup p :=
    (cartanCompactSubgroup p).mul_mem
      ((cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hu2 hv2) hwR) hshR
  have hLgR : L * g * R = d := by simp only [L, R, d, q, h, g1, g0, mul_assoc]
  refine ⟨v, hv, L⁻¹ * udiag * kw⁻¹,
    (cartanCompactSubgroup p).mul_mem
      ((cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).inv_mem hL) hudiag)
      ((cartanCompactSubgroup p).inv_mem hkw),
    kw * R⁻¹,
    (cartanCompactSubgroup p).mul_mem hkw ((cartanCompactSubgroup p).inv_mem hR), ?_⟩
  calc g = L⁻¹ * (L * g * R) * R⁻¹ := by group
    _ = L⁻¹ * (udiag * (kw⁻¹ * cartanCocharMat p v * kw)) * R⁻¹ := by rw [hLgR, hd_eq, hconj]
    _ = (L⁻¹ * udiag * kw⁻¹) * cartanCocharMat p v * (kw * R⁻¹) := by group

/-- Iwasawa decomposition $G = B K_p$: every $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$ factors as
$g = t_v \cdot u(x, s_1, s_2, s_3) \cdot k$ with $v \in X_*(T)$ and $k \in K_p$. -/
theorem cartan_iwasawa_decomp {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    ∃ (v : CartanCochar) (x s1 s2 s3 : ℚ_[p]) (k : CartanGSp4 ℚ_[p]),
      k ∈ cartanCompactSubgroup p ∧ g = cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * k := by
  -- First prove G = K_p * B on g⁻¹, then invert to obtain G = B * K_p
  suffices hKB : ∀ y : CartanGSp4 ℚ_[p],
      ∃ k ∈ cartanCompactSubgroup p, k * y ∈ cartanBorelSubgroup ℚ_[p] by
    rcases hKB g⁻¹ with ⟨k0, hk0, hb0⟩
    have hb : g * k0⁻¹ ∈ cartanBorelSubgroup ℚ_[p] := by
      have hinv := (cartanBorelSubgroup ℚ_[p]).inv_mem hb0
      simpa [mul_inv_rev] using hinv
    rcases cartanBorel_factor hb with ⟨t1, t2, x, s1, s2, s3, hfac⟩
    rcases cartan_padic_factor_unit (g * k0⁻¹).sim.ne_zero with ⟨ec, uc, huc, heq_c⟩
    rcases cartan_padic_factor_unit t1.ne_zero with ⟨ea, ua, hua, heq_a⟩
    rcases cartan_padic_factor_unit t2.ne_zero with ⟨eb, ub, hub, heq_b⟩
    let udiag := cartanDiag uc ua ub
    have hudiag : udiag ∈ cartanCompactSubgroup p := by
      rw [cartanCompactSubgroup_mem_iff]
      refine ⟨by simpa [udiag] using huc, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [udiag, cartanDiag_mat_apply, cartanVec4_eval, huc, hua, hub]
    have hdiag_eq : cartanDiag (g * k0⁻¹).sim t1 t2 = cartanCocharMat p ⟨ea, eb, ec⟩ * udiag := by
      rw [cartanCocharMat_eq_diag, (cartanDiag_mul_and_transpose _ _ _ _ _ _).1]
      congr 1
      · apply Units.ext; exact heq_c
      · apply Units.ext; exact heq_a
      · apply Units.ext; exact heq_b
    let x' := ((ua * ub⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x
    let s1' := ((ua * ua * uc⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * s1
    let s2' := ((ua * ub * uc⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * s2
    let s3' := ((ub * ub * uc⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * s3
    have hcomm : udiag * cartanUnipMat x s1 s2 s3 = cartanUnipMat x' s1' s2' s3' * udiag := by
      have hc := cartanDiag_conj_unipMat uc ua ub x s1 s2 s3
      calc udiag * cartanUnipMat x s1 s2 s3
          = (udiag * cartanUnipMat x s1 s2 s3 * udiag⁻¹) * udiag := by group
        _ = cartanUnipMat x' s1' s2' s3' * udiag := by rw [hc]
    refine ⟨⟨ea, eb, ec⟩, x', s1', s2', s3', udiag * k0,
      (cartanCompactSubgroup p).mul_mem hudiag hk0, ?_⟩
    calc g = (g * k0⁻¹) * k0 := by group
      _ = (cartanCocharMat p ⟨ea, eb, ec⟩ * udiag * cartanUnipMat x s1 s2 s3) * k0 := by
            rw [hfac, hdiag_eq]
      _ = cartanCocharMat p ⟨ea, eb, ec⟩ * (udiag * cartanUnipMat x s1 s2 s3) * k0 := by group
      _ = cartanCocharMat p ⟨ea, eb, ec⟩ * cartanUnipMat x' s1' s2' s3' * (udiag * k0) := by
            rw [hcomm]; group
  intro y
  have hcol0_nz : ∃ i : Fin 4, y.mat i 0 ≠ 0 := by
    by_contra h; push Not at h
    have e02 := congrFun (congrFun y.isGSp 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, h 0, h 1, h 2, h 3, zero_mul, add_zero, mul_one] at e02
    exact y.sim.ne_zero e02.symm
  rcases Finset.exists_max_image Finset.univ (fun i : Fin 4 ↦ ‖y.mat i 0‖) Finset.univ_nonempty
    with ⟨i0, _, hi0_max⟩
  have hi0_ne : y.mat i0 0 ≠ 0 := by
    rcases hcol0_nz with ⟨i1, h1⟩
    intro h0; have hle := hi0_max i1 (Finset.mem_univ _); rw [h0, norm_zero] at hle
    exact h1 (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  rcases cartanWeylMat_row_to_zero (p := p) i0 with ⟨wL, hwL⟩
  let y1 := cartanWeylMat ℚ_[p] wL * y
  have hwL_mem : cartanWeylMat ℚ_[p] wL ∈ cartanCompactSubgroup p := cartanWeylMat_mem_compact wL
  have hwL_mem' := (cartanCompactSubgroup_mem_iff _).mp hwL_mem
  have hy1_00 : y1.mat 0 0 ≠ 0 := by
    intro h0; have hn := hwL y.mat 0; rw [show ((cartanWeylMat ℚ_[p] wL).mat * y.mat) 0 0 =
      y1.mat 0 0 from rfl, h0, norm_zero] at hn
    exact hi0_ne (norm_eq_zero.mp hn.symm)
  have hy1_col : ∀ i : Fin 4, ‖y1.mat i 0‖ ≤ ‖y1.mat 0 0‖ := by
    intro i
    have hn : ‖y1.mat 0 0‖ = ‖y.mat i0 0‖ := hwL y.mat 0
    rw [hn, show y1.mat i 0 = ∑ r : Fin 4, (cartanWeylMat ℚ_[p] wL).mat i r * y.mat r 0 by
      simp [y1, Matrix.mul_apply]]
    refine cartan_padic_sum_fin4_le _ fun r ↦ ?_
    rw [norm_mul]
    exact le_trans (mul_le_mul (hwL_mem'.2 i r) (hi0_max r (Finset.mem_univ _))
      (norm_nonneg _) zero_le_one) (by linarith)
  rcases cartan_clear_col0 hy1_00 hy1_col with ⟨k1, hk1, _, _, _, _, hy2_00, hy2_10, hy2_20, hy2_30⟩
  set y2 := k1 * y1
  have hy2_00_ne : y2.mat 0 0 ≠ 0 := by rwa [hy2_00]
  have hy2_row2 : y2.mat 2 1 = 0 ∧ y2.mat 2 3 = 0 := by
    have e1 := congrFun (congrFun y2.isGSp 0) 1
    have e3 := congrFun (congrFun y2.isGSp 0) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, hy2_10, hy2_20, hy2_30, zero_mul, mul_zero, add_zero, zero_add, mul_one] at e1 e3
    exact ⟨(mul_eq_zero.mp e1).resolve_left hy2_00_ne, (mul_eq_zero.mp e3).resolve_left hy2_00_ne⟩
  have hy2_13_nz : y2.mat 1 1 ≠ 0 ∨ y2.mat 3 1 ≠ 0 := by
    by_contra h; push Not at h
    have e13 := congrFun (congrFun y2.isGSp 1) 3
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      cartanSympJ_eq, cartanMat4_apply, cartanVec4_eval, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, hy2_row2.1, hy2_row2.2, h.1, h.2, zero_mul, mul_zero, add_zero,
      mul_one] at e13
    exact y2.sim.ne_zero e13.symm
  have hstep13 : ∃ k2 ∈ cartanCompactSubgroup p,
      let z := k2 * y2
      z.mat 1 0 = 0 ∧ z.mat 2 0 = 0 ∧ z.mat 3 0 = 0 ∧ z.mat 2 1 = 0 ∧ z.mat 2 3 = 0 ∧
      z.mat 1 1 ≠ 0 ∧ ‖z.mat 3 1‖ ≤ ‖z.mat 1 1‖ := by
    by_cases hle : ‖y2.mat 3 1‖ ≤ ‖y2.mat 1 1‖
    · have hne : y2.mat 1 1 ≠ 0 := by
        rcases hy2_13_nz with h1 | h3
        · exact h1
        · intro h0; rw [h0, norm_zero] at hle
          exact h3 (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
      exact ⟨1, (cartanCompactSubgroup p).one_mem, by
        simp [hy2_10, hy2_20, hy2_30, hy2_row2.1, hy2_row2.2, hne, hle]⟩
    · push Not at hle
      have hne : y2.mat 3 1 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle; linarith [norm_nonneg (y2.mat 1 1)]
      refine ⟨cartanWeylS2Mat ℚ_[p],
        (cartanWeylMat_generators ℚ_[p]).2 ▸ cartanWeylMat_mem_compact .s2, ?_⟩
      simp [cartanWeylS2Mat_mat, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four,
        hy2_10, hy2_20, hy2_30, hy2_row2.1, hy2_row2.2, hne, hle.le]
  rcases hstep13 with ⟨k2, hk2, hz10, hz20, hz30, hz21, hz23, hz11_ne, hz31_le⟩
  set z := k2 * y2
  let sh := cartanShear31 (-(z.mat 3 1 / z.mat 1 1))
  have hsh : sh ∈ cartanCompactSubgroup p :=
    (cartanShears_mem_compact (by
      rw [norm_neg, norm_div]; exact (div_le_one (norm_pos_iff.mpr hz11_ne)).mpr hz31_le)).2.2.2
  refine ⟨sh * k2 * k1 * cartanWeylMat ℚ_[p] wL,
    (cartanCompactSubgroup p).mul_mem
      ((cartanCompactSubgroup p).mul_mem ((cartanCompactSubgroup p).mul_mem hsh hk2) hk1) hwL_mem,
    ?_⟩
  have hEq : sh * k2 * k1 * cartanWeylMat ℚ_[p] wL * y = sh * z := by
    simp only [z, y2, y1, mul_assoc]
  rw [hEq, cartanBorelSubgroup_mem_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sh, cartanShear31, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, hz10]
  · simp [sh, cartanShear31, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, hz20]
  · simp [sh, cartanShear31, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four,
      hz10, hz30]
  · simp [sh, cartanShear31, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, hz21]
  · simp only [sh, cartanGSp4_mul_mat, cartanShear31, cartanMat4_apply, cartanVec4_eval,
      Matrix.mul_apply,
      Fin.sum_univ_four, Fin.isValue]
    field_simp [hz11_ne]; ring
  · simp [sh, cartanShear31, cartanVec4_eval, Matrix.mul_apply, Fin.sum_univ_four, hz23]

/-- Uniqueness of the cocharacter and unipotent coset in the Iwasawa decomposition $G = B K_p$:
$t_v u K_p = t_{v'} u' K_p \iff v = v' \land u^{-1} u' \in K_p$. -/
theorem cartan_iwasawa_unique {p : ℕ} [Fact p.Prime] (v v' : CartanCochar)
    (x s1 s2 s3 x' s1' s2' s3' : ℚ_[p]) :
    (∃ k ∈ cartanCompactSubgroup p,
      cartanCocharMat p v * cartanUnipMat x s1 s2 s3 * k =
        cartanCocharMat p v' * cartanUnipMat x' s1' s2' s3') ↔
      v = v' ∧ (cartanUnipMat x s1 s2 s3)⁻¹ * cartanUnipMat x' s1' s2' s3' ∈
        cartanCompactSubgroup p := by
  constructor
  · rintro ⟨k, hk, heq⟩
    have hrel : (cartanUnipMat x' s1' s2' s3')⁻¹ * cartanCocharMat p (v - v') *
        cartanUnipMat x s1 s2 s3 = k⁻¹ := by
      have hsub : cartanCocharMat p (v - v') = (cartanCocharMat p v')⁻¹ * cartanCocharMat p v := by
        rw [sub_eq_add_neg, (cartanCocharMat_hom p v (-v')).2.1,
          (cartanCocharMat_hom p v' 0).2.2.1]
        have hcomm : cartanCocharMat p v * cartanCocharMat p (-v') =
            cartanCocharMat p (-v') * cartanCocharMat p v := by
          rw [← (cartanCocharMat_hom p v (-v')).2.1, ← (cartanCocharMat_hom p (-v') v).2.1,
            add_comm]
        rw [← (cartanCocharMat_hom p v' 0).2.2.1, hcomm]
      rw [hsub]
      calc (cartanUnipMat x' s1' s2' s3')⁻¹ * ((cartanCocharMat p v')⁻¹ * cartanCocharMat p v) *
            cartanUnipMat x s1 s2 s3
          = (cartanCocharMat p v' * cartanUnipMat x' s1' s2' s3')⁻¹ *
              (cartanCocharMat p v * cartanUnipMat x s1 s2 s3) := by group
        _ = k⁻¹ := by rw [← heq]; group
    have hkinv : k⁻¹ ∈ cartanCompactSubgroup p := (cartanCompactSubgroup p).inv_mem hk
    have hkinv' := (cartanCompactSubgroup_mem_iff _).mp hkinv
    have htv_mem : cartanCocharMat p (v - v') ∈ cartanCompactSubgroup p := by
      have hsim : ‖((cartanCocharMat p (v - v')).sim : ℚ_[p])‖ = 1 := by
        have h1 := hkinv'.1
        rw [← hrel] at h1
        simpa using h1
      have hdiag_eq : ∀ i : Fin 4,
          ((cartanUnipMat x' s1' s2' s3')⁻¹ * cartanCocharMat p (v - v') *
            cartanUnipMat x s1 s2 s3).mat i i = (cartanCocharMat p (v - v')).mat i i := by
        intro i
        rw [(cartanUnipMat_laws x' s1' s2' s3' 0 0 0 0).2.2]
        fin_cases i <;>
          simp [cartanUnipMat_mat, cartanCocharMat_mat_apply, cartanVec4_eval,
            Matrix.mul_apply, Fin.sum_univ_four]
      rw [cartanCompactSubgroup_mem_iff]
      refine ⟨hsim, fun i j ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; rw [← hdiag_eq i, hrel]; exact hkinv'.2 i i
      · simp [cartanCocharMat_mat_apply, hij]
    have hv_eq : v = v' := sub_eq_zero.mp ((cartanCocharMat_mem_compact_iff p (v - v')).mp htv_mem)
    subst hv_eq
    refine ⟨rfl, ?_⟩
    have hu : (cartanUnipMat x s1 s2 s3)⁻¹ * cartanUnipMat x' s1' s2' s3' = k := by
      have h1 : cartanCocharMat p v * (cartanUnipMat x s1 s2 s3 * k) =
          cartanCocharMat p v * cartanUnipMat x' s1' s2' s3' := by
        simpa [mul_assoc] using heq
      have h2 := mul_left_cancel h1
      calc (cartanUnipMat x s1 s2 s3)⁻¹ * cartanUnipMat x' s1' s2' s3'
          = (cartanUnipMat x s1 s2 s3)⁻¹ * (cartanUnipMat x s1 s2 s3 * k) := by rw [← h2]
        _ = k := by group
    rwa [hu]
  · rintro ⟨rfl, hu⟩
    exact ⟨(cartanUnipMat x s1 s2 s3)⁻¹ * cartanUnipMat x' s1' s2' s3', hu, by group⟩

end CartanAndIwasawa

/-! ### 2. Bruhat--Tits Alcove, Extended Affine Weyl Group, Modular Character, and Haar Volumes -/

section AlcoveAndVolume

/-- Fundamental Bruhat--Tits alcove $\mathcal{A}_0 = \{(x_1, x_2) \in \mathbb{R}^2 \mid
0 < x_2 < x_1 < 1/2\}$ for type $\widetilde{C}_2$. -/
@[expose]
def CartanInAlcove (x1 x2 : ℝ) : Prop :=
  0 < x2 ∧ x2 < x1 ∧ 2 * x1 < 1

/-- The fundamental Bruhat--Tits alcove $\mathcal{A}_0$ is nonempty, convex, and bounded inside
$(0, 1/2)^2$. -/
theorem cartanInAlcove_properties :
    CartanInAlcove (1 / 3) (1 / 6) ∧
      (∀ x1 x2 y1 y2 t : ℝ, CartanInAlcove x1 x2 → CartanInAlcove y1 y2 →
        0 ≤ t → t ≤ 1 → CartanInAlcove ((1 - t) * x1 + t * y1) ((1 - t) * x2 + t * y2)) ∧
      (∀ x1 x2 : ℝ, CartanInAlcove x1 x2 → 0 < x1 ∧ x1 < 1 / 2 ∧ 0 < x2 ∧ x2 < 1 / 2) := by
  refine ⟨by unfold CartanInAlcove; norm_num, ?_, ?_⟩
  · rintro x1 x2 y1 y2 t ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩ ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · refine ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro x1 x2 ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h1, by linarith⟩

/-- Extended affine Weyl group $\widetilde{W} = X_*(T) \rtimes W(C_2)$ of $\mathrm{GSp}_4$. -/
@[ext]
structure CartanAffWeyl where
  /-- Cocharacter translation component. -/
  trans : CartanCochar
  /-- Finite Weyl component. -/
  weyl : CartanWeyl
  deriving DecidableEq

instance instGroupCartanAffWeyl : Group CartanAffWeyl where
  one := ⟨0, 1⟩
  mul x y := ⟨x.trans + x.weyl • y.trans, x.weyl * y.weyl⟩
  inv x := ⟨-(x.weyl⁻¹ • x.trans), x.weyl⁻¹⟩
  mul_assoc a b c := by
    ext : 1
    · change a.trans + a.weyl • b.trans + (a.weyl * b.weyl) • c.trans =
        a.trans + a.weyl • (b.trans + b.weyl • c.trans)
      have hlin : a.weyl • (b.trans + b.weyl • c.trans) =
          a.weyl • b.trans + a.weyl • (b.weyl • c.trans) := by
        cases a.weyl <;> ext <;> simp [cartanWeyl_smul_eval] <;> ring
      rw [hlin, mul_smul, add_assoc]
    · exact mul_assoc _ _ _
  one_mul a := by
    ext : 1
    · change (0 : CartanCochar) + (1 : CartanWeyl) • a.trans = a.trans
      rw [one_smul, zero_add]
    · exact one_mul _
  mul_one a := by
    ext : 1
    · change a.trans + a.weyl • (0 : CartanCochar) = a.trans
      have h0 : a.weyl • (0 : CartanCochar) = 0 := by
        cases a.weyl <;> ext <;> simp [cartanWeyl_smul_eval]
      rw [h0, add_zero]
    · exact mul_one _
  inv_mul_cancel a := by
    ext : 1
    · change -(a.weyl⁻¹ • a.trans) + a.weyl⁻¹ • a.trans = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel _

/-- Affine simple reflection $s_0 = t_{(1, 0, 0)} s_{2\alpha_1+\alpha_2}$ across $2 x_1 = 1$. -/
@[expose]
def cartanAffS0 : CartanAffWeyl := ⟨⟨1, 0, 0⟩, .s121⟩

/-- Length-zero fundamental group generator $\omega_{\mathrm{aff}} = t_{(1, 1, 1)} s_{212} \in
\Omega$ of $\widetilde{W}(\mathrm{GSp}_4)$. -/
@[expose]
def cartanAffOmega : CartanAffWeyl := ⟨⟨1, 1, 1⟩, .s212⟩

/-- Iwahori--Matsumoto affine length function on $\widetilde{W} = X_*(T) \rtimes W(C_2)$:
$\ell_{\mathrm{aff}}(t_v w) = \sum_{\alpha > 0, w^{-1}\alpha > 0} |\langle \alpha, v \rangle|
+ \sum_{\alpha > 0, w^{-1}\alpha < 0} |\langle \alpha, v \rangle - 1|$. -/
@[expose]
def cartanAffLength (x : CartanAffWeyl) : ℕ :=
  ∑ α : CartanPosRoot,
    if cartanWeylInvRootPos x.weyl α then
      (cartanPairing α.root x.trans).natAbs
    else
      (cartanPairing α.root x.trans - 1).natAbs

private def cartanInvPosBool : CartanWeyl → CartanPosRoot → Bool
  | .e, _ => true
  | .s1, .alpha1 => false | .s1, _ => true
  | .s2, .alpha2 => false | .s2, _ => true
  | .s12, .alpha1 => false | .s12, .alpha212 => false | .s12, _ => true
  | .s21, .alpha2 => false | .s21, .alpha12 => false | .s21, _ => true
  | .s121, .alpha2 => true | .s121, _ => false
  | .s212, .alpha1 => true | .s212, _ => false
  | .w0, _ => false

private lemma cartanWeylInvRootPos_eq (w : CartanWeyl) (α : CartanPosRoot) :
    cartanWeylInvRootPos w α = cartanInvPosBool w α := by
  cases w <;> cases α <;> decide

private lemma cartanAffLength_unfold (v : CartanCochar) (w : CartanWeyl) :
    cartanAffLength ⟨v, w⟩ =
      (if cartanInvPosBool w .alpha1 then (v.a - v.b).natAbs else (v.a - v.b - 1).natAbs) +
      (if cartanInvPosBool w .alpha2 then (2 * v.b - v.c).natAbs
        else (2 * v.b - v.c - 1).natAbs) +
      (if cartanInvPosBool w .alpha12 then (v.a + v.b - v.c).natAbs
        else (v.a + v.b - v.c - 1).natAbs) +
      (if cartanInvPosBool w .alpha212 then (2 * v.a - v.c).natAbs
        else (2 * v.a - v.c - 1).natAbs) := by
  unfold cartanAffLength
  simp_rw [cartanWeylInvRootPos_eq]
  change ∑ α ∈ ({CartanPosRoot.alpha1, .alpha2, .alpha12, .alpha212} : Finset CartanPosRoot),
    (if cartanInvPosBool w α then (cartanPairing α.root v).natAbs
      else (cartanPairing α.root v - 1).natAbs) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cartanRootDatum_eval, cartanRootDatum_eval 0 0, one_mul, neg_mul, zero_mul, zero_add,
    add_zero]
  have e1 : v.a + -v.b = v.a - v.b := by ring
  have e2 : 2 * v.b + -v.c = 2 * v.b - v.c := by ring
  have e3 : v.a + v.b + -v.c = v.a + v.b - v.c := by ring
  have e4 : 2 * v.a + -v.c = 2 * v.a - v.c := by ring
  rw [e1, e2, e3, e4]; omega

/-- Basic values of the Iwahori--Matsumoto affine length function:
$\ell_{\mathrm{aff}}(w) = \ell(w)$, $\ell_{\mathrm{aff}}(t_v) = \langle 2\rho, v \rangle$
for dominant $v$, $\ell_{\mathrm{aff}}(s_0) = 1$, and $\ell_{\mathrm{aff}}(\omega_{\mathrm{aff}})
= 0$. -/
theorem cartanAffLength_basics (w : CartanWeyl) {v : CartanCochar} (hv : CartanIsDominant v) :
    cartanAffLength ⟨0, w⟩ = cartanWeylLength w ∧
      (cartanAffLength ⟨v, .e⟩ : ℤ) = cartanPairing cartanTwoRho v ∧
      cartanAffLength cartanAffS0 = 1 ∧
      cartanAffLength cartanAffOmega = 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · cases w <;> decide
  · rw [cartanIsDominant_iff] at hv
    rw [cartanAffLength_unfold]
    simp only [cartanInvPosBool, ↓reduceIte, cartanRootDatum_eval, cartanRootDatum_eval 0 0]
    have h1 : ((v.a - v.b).natAbs : ℤ) = v.a - v.b := Int.natAbs_of_nonneg (by omega)
    have h2 : ((2 * v.b - v.c).natAbs : ℤ) = 2 * v.b - v.c := Int.natAbs_of_nonneg (by omega)
    have h3 : ((v.a + v.b - v.c).natAbs : ℤ) = v.a + v.b - v.c := Int.natAbs_of_nonneg (by omega)
    have h4 : ((2 * v.a - v.c).natAbs : ℤ) = 2 * v.a - v.c := Int.natAbs_of_nonneg (by omega)
    simp only [Nat.cast_add, h1, h2, h3, h4]
    ring

/-- Inversion invariance of the affine length function: $\ell_{\mathrm{aff}}(x^{-1}) =
\ell_{\mathrm{aff}}(x)$. -/
theorem cartanAffLength_inv (x : CartanAffWeyl) :
    cartanAffLength x⁻¹ = cartanAffLength x := by
  rcases x with ⟨⟨a, b, c⟩, w⟩
  change cartanAffLength ⟨-(w⁻¹ • ⟨a, b, c⟩), w⁻¹⟩ = cartanAffLength ⟨⟨a, b, c⟩, w⟩
  cases w <;>
    (rw [cartanAffLength_unfold, cartanAffLength_unfold];
     simp [cartanWeyl_length_inv_eval, cartanWeyl_smul_eval,
       cartanInvPosBool];
     omega)

/-- Modular character $\delta_B(b) = \prod_{\alpha \in \Phi^+} |\alpha(b)|_p =
|b_{0,0}|_p^4 |b_{1,1}|_p^2 |\mu(b)|_p^{-3}$ on the Borel subgroup $B(\mathbb{Q}_p)$. -/
noncomputable def cartanModularChar (p : ℕ) [Fact p.Prime] : cartanBorelSubgroup ℚ_[p] →* ℝ where
  toFun b := ‖b.val.mat 0 0‖ ^ 4 * ‖b.val.mat 1 1‖ ^ 2 * ‖(b.val.sim : ℚ_[p])‖ ^ (-3 : ℤ)
  map_one' := by simp
  map_mul' a b := by
    have ha := (cartanBorelSubgroup_mem_iff a.val).mp a.prop
    have hb := (cartanBorelSubgroup_mem_iff b.val).mp b.prop
    have h00 : (a.val * b.val).mat 0 0 = a.val.mat 0 0 * b.val.mat 0 0 := by
      rcases hb with ⟨b10, b20, b30, _, _, _⟩
      simp [Matrix.mul_apply, Fin.sum_univ_four, b10, b20, b30]
    have h11 : (a.val * b.val).mat 1 1 = a.val.mat 1 1 * b.val.mat 1 1 := by
      rcases ha with ⟨a10, _, _, _, _, _⟩
      rcases hb with ⟨_, _, _, b21, b31, _⟩
      simp [Matrix.mul_apply, Fin.sum_univ_four, a10, b21, b31]
    change ‖(a.val * b.val).mat 0 0‖ ^ 4 * ‖(a.val * b.val).mat 1 1‖ ^ 2 *
        ‖((a.val * b.val).sim : ℚ_[p])‖ ^ (-3 : ℤ) = _
    rw [h00, h11, cartanGSp4_mul_sim, Units.val_mul, norm_mul, norm_mul, norm_mul,
      mul_pow, mul_pow, mul_zpow]
    ring

/-- Evaluation of the modular character on $t_v$, $N(\mathbb{Q}_p)$, and $B(\mathbb{Z}_p)$. -/
theorem cartanModularChar_eval (p : ℕ) [Fact p.Prime] (v : CartanCochar) :
    (∀ h : cartanCocharMat p v ∈ cartanBorelSubgroup ℚ_[p],
      cartanModularChar p ⟨cartanCocharMat p v, h⟩ =
        (p : ℝ) ^ (-cartanPairing cartanTwoRho v)) ∧
    (∀ x s1 s2 s3 : ℚ_[p], ∀ h : cartanUnipMat x s1 s2 s3 ∈ cartanBorelSubgroup ℚ_[p],
      cartanModularChar p ⟨cartanUnipMat x s1 s2 s3, h⟩ = 1) ∧
    (∀ b : cartanBorelSubgroup ℚ_[p], b.val ∈ cartanCompactSubgroup p →
      cartanModularChar p b = 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro _
    simp only [cartanModularChar, MonoidHom.coe_mk, OneHom.coe_mk, cartanCocharMat_mat_apply,
      cartanCocharMat_sim, cartanVec4_eval, ↓reduceIte, cartanRootDatum_eval,
      cartanRootDatum_eval 0 0]
    rw [cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow, cartan_norm_primeUnit_zpow,
      ← zpow_natCast ((p : ℝ) ^ (-v.a)) 4, ← zpow_natCast ((p : ℝ) ^ (-v.b)) 2,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hp0, ← zpow_add₀ hp0]
    congr 1; ring
  · intro x s1 s2 s3 _
    simp [cartanModularChar, cartanUnipMat_mat, cartanVec4_eval]
  · intro b hb
    rw [cartanCompactSubgroup_mem_iff] at hb
    have hdiag := cartanBorel_diag_ne_zero b.prop
    have h0le : ‖b.val.mat 0 0‖ ≤ 1 := hb.2 0 0
    have h2le : ‖b.val.mat 2 2‖ ≤ 1 := hb.2 2 2
    rw [hdiag.2.2.1, norm_mul, hb.1, one_mul, norm_inv] at h2le
    have h0ge : 1 ≤ ‖b.val.mat 0 0‖ := (inv_le_one₀ (norm_pos_iff.mpr hdiag.1)).mp h2le
    have h0eq : ‖b.val.mat 0 0‖ = 1 := le_antisymm h0le h0ge
    have h1le : ‖b.val.mat 1 1‖ ≤ 1 := hb.2 1 1
    have h3le : ‖b.val.mat 3 3‖ ≤ 1 := hb.2 3 3
    rw [hdiag.2.2.2, norm_mul, hb.1, one_mul, norm_inv] at h3le
    have h1ge : 1 ≤ ‖b.val.mat 1 1‖ := (inv_le_one₀ (norm_pos_iff.mpr hdiag.2.1)).mp h3le
    have h1eq : ‖b.val.mat 1 1‖ = 1 := le_antisymm h1le h1ge
    simp [cartanModularChar, h0eq, h1eq, hb.1]

/-- Stabilizer subgroup $W_v = \{w \in W(C_2) \mid w \cdot v = v\}$ as a `Finset`. -/
@[expose]
def cartanWeylStab (v : CartanCochar) : Finset CartanWeyl :=
  Finset.univ.filter fun w ↦ w • v = v

/-- Poincaré polynomial $W_v(t) = \sum_{w \in W_v} t^{\ell(w)}$ of the stabilizer. -/
@[expose]
def cartanStabPoincare {R : Type*} [CommSemiring R] (v : CartanCochar) (t : R) : R :=
  ∑ w ∈ cartanWeylStab v, t ^ cartanWeylLength w

/-- Rational Macdonald Haar volume ratio / double-coset index
$\mathrm{vol}(K_p t_v K_p) / \mathrm{vol}(K_p) =
p^{\langle 2\rho, v \rangle} W(p^{-1}) / W_v(p^{-1})$. -/
@[expose]
def cartanCosetIndex (p : ℕ) (v : CartanCochar) : ℚ :=
  (p : ℚ) ^ cartanPairing cartanTwoRho v *
    (∑ w : CartanWeyl, (p : ℚ)⁻¹ ^ cartanWeylLength w) /
    cartanStabPoincare v (p : ℚ)⁻¹

/-- Closed-form natural-number double-coset index $[K_p : K_p \cap t_v K_p t_v^{-1}]$
on dominant cocharacters across the four stabilizer strata. -/
@[expose]
def cartanCosetIndexNat (p : ℕ) (v : CartanCochar) : ℕ :=
  let m1 := (v.a - v.b).toNat
  let m2 := (2 * v.b - v.c).toNat
  if m1 = 0 ∧ m2 = 0 then 1
  else if m1 = 0 then p ^ (3 * m2 - 3) * (p + 1) * (p ^ 2 + 1)
  else if m2 = 0 then p ^ (4 * m1 - 3) * (p + 1) * (p ^ 2 + 1)
  else p ^ (4 * m1 + 3 * m2 - 4) * (p + 1) ^ 2 * (p ^ 2 + 1)

private lemma cartanWeylStab_strata {v : CartanCochar} :
    (v.a = v.b ∧ 2 * v.b = v.c → cartanWeylStab v = Finset.univ) ∧
    (v.a = v.b ∧ 2 * v.b > v.c → cartanWeylStab v = {.e, .s1}) ∧
    (v.a > v.b ∧ 2 * v.b = v.c → cartanWeylStab v = {.e, .s2}) ∧
    (v.a > v.b ∧ 2 * v.b > v.c → cartanWeylStab v = {.e}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  all_goals
    ext w
    cases w <;>
      simp [cartanWeylStab, cartanWeyl_smul_eval, CartanCochar.ext_iff] <;>
      omega

/-- Exact equality between the rational Macdonald Haar volume formula and the integer coset index
for every dominant cocharacter $v \in X_*(T)^+$ and every $p \ge 1$. -/
theorem cartanCosetIndex_eq_nat {p : ℕ} (hp : 0 < p) {v : CartanCochar}
    (hv : CartanIsDominant v) :
    cartanCosetIndex p v = (cartanCosetIndexNat p v : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have h1p : (1 : ℚ) + (p : ℚ)⁻¹ ≠ 0 := by positivity
  have h1p2 : (1 : ℚ) + ((p : ℚ)⁻¹) ^ 2 ≠ 0 := by positivity
  have hst := cartanWeylStab_strata (v := v)
  rw [cartanIsDominant_iff] at hv
  unfold cartanCosetIndex cartanCosetIndexNat
  rw [cartanWeyl_poincare_poly]
  have h2rho : cartanPairing cartanTwoRho v = 4 * (v.a - v.b) + 3 * (2 * v.b - v.c) := by
    simp [cartanRootDatum_eval, cartanRootDatum_eval 0 0]; ring
  set m1 : ℕ := (v.a - v.b).toNat
  set m2 : ℕ := (2 * v.b - v.c).toNat
  have hm1 : (m1 : ℤ) = v.a - v.b := Int.toNat_of_nonneg (by omega)
  have hm2 : (m2 : ℤ) = 2 * v.b - v.c := Int.toNat_of_nonneg (by omega)
  have h2rho_nat : cartanPairing cartanTwoRho v = ((4 * m1 + 3 * m2 : ℕ) : ℤ) := by
    rw [h2rho]; push_cast; omega
  rw [h2rho_nat, zpow_natCast]
  by_cases h1 : m1 = 0 <;> by_cases h2 : m2 = 0
  · have heq1 : v.a = v.b := by omega
    have heq2 : 2 * v.b = v.c := by omega
    simp only [h1, h2, and_self, ↓reduceIte, mul_zero, add_zero, pow_zero, one_mul, Nat.cast_one]
    have hsp : cartanStabPoincare v (p : ℚ)⁻¹ = (1 + (p : ℚ)⁻¹) ^ 2 * (1 + (p : ℚ)⁻¹ ^ 2) := by
      unfold cartanStabPoincare; rw [hst.1 ⟨heq1, heq2⟩]; exact cartanWeyl_poincare_poly _
    rw [hsp, div_self (mul_ne_zero (pow_ne_zero 2 h1p) h1p2)]
  · have heq1 : v.a = v.b := by omega
    have hgt2 : 2 * v.b > v.c := by omega
    simp only [h1, h2, and_false, ↓reduceIte, mul_zero, zero_add]
    have hsp : cartanStabPoincare v (p : ℚ)⁻¹ = 1 + (p : ℚ)⁻¹ := by
      unfold cartanStabPoincare; rw [hst.2.1 ⟨heq1, hgt2⟩]
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]; simp [cartanWeyl_length_inv_eval]
    rw [hsp]
    have hexp : 3 * m2 = (3 * m2 - 3) + 3 := by omega
    rw [hexp, pow_add]; push_cast; field_simp [hpq, h1p]
  · have hgt1 : v.a > v.b := by omega
    have heq2 : 2 * v.b = v.c := by omega
    simp only [h1, h2, false_and, ↓reduceIte, mul_zero, add_zero]
    have hsp : cartanStabPoincare v (p : ℚ)⁻¹ = 1 + (p : ℚ)⁻¹ := by
      unfold cartanStabPoincare; rw [hst.2.2.1 ⟨hgt1, heq2⟩]
      rw [Finset.sum_insert (by decide), Finset.sum_singleton]; simp [cartanWeyl_length_inv_eval]
    rw [hsp]
    have hexp : 4 * m1 = (4 * m1 - 3) + 3 := by omega
    rw [hexp, pow_add]; push_cast; field_simp [hpq, h1p]
  · have hgt1 : v.a > v.b := by omega
    have hgt2 : 2 * v.b > v.c := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    have hsp : cartanStabPoincare v (p : ℚ)⁻¹ = 1 := by
      unfold cartanStabPoincare; rw [hst.2.2.2 ⟨hgt1, hgt2⟩]; simp [cartanWeyl_length_inv_eval]
    rw [hsp, div_one]
    have hexp : 4 * m1 + 3 * m2 = (4 * m1 + 3 * m2 - 4) + 4 := by omega
    rw [hexp, pow_add]; push_cast; field_simp [hpq]

/-- Affine double coset $W t_v W \subset \widetilde{W}$ as a finite set. -/
@[expose]
def cartanAffDoubleCoset (v : CartanCochar) : Finset CartanAffWeyl :=
  (Finset.univ ×ˢ Finset.univ).image fun q : CartanWeyl × CartanWeyl ↦
    ⟨q.1 • v, q.1 * q.2⟩

/-- Helper lemma factoring $\sum_{w \in W} p^{\ell_{\mathrm{aff}}(\mu, w)}$ from an offset
function `d : CartanWeyl → ℕ`. -/
private lemma cartan_sum_affLength_of_fn (p : ℕ) (μ : CartanCochar) (B : ℕ) (d : CartanWeyl → ℕ)
    (hd : ∀ w : CartanWeyl, cartanAffLength ⟨μ, w⟩ = B + d w) :
    (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨μ, w⟩) =
      (p : ℚ) ^ B * ((p : ℚ) ^ d .e + (p : ℚ) ^ d .s1 + (p : ℚ) ^ d .s2 + (p : ℚ) ^ d .s12 +
        (p : ℚ) ^ d .s21 + (p : ℚ) ^ d .s121 + (p : ℚ) ^ d .s212 + (p : ℚ) ^ d .w0) := by
  simp_rw [hd, pow_add, ← Finset.mul_sum, cartanWeyl_sum_univ]

private def cartanOffsetTbl (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ) : CartanWeyl → ℕ
  | .e => d0 | .s1 => d1 | .s2 => d2 | .s12 => d3
  | .s21 => d4 | .s121 => d5 | .s212 => d6 | .w0 => d7

private lemma cartan_weyl_smul_inj_reg {v : CartanCochar} (h1 : v.b < v.a) (h2 : v.c < 2 * v.b) :
    Function.Injective (fun w : CartanWeyl ↦ w • v) := by
  intro w1 w2 hw
  cases w1 <;> cases w2 <;>
    simp [cartanWeyl_smul_eval, CartanCochar.ext_iff] at hw ⊢ <;> omega

private lemma cartan_im_s4_a (p : ℕ) {v : CartanCochar} (m1 m2 : ℕ)
    (hm1 : (m1 : ℤ) = v.a - v.b) (hm2 : (m2 : ℤ) = 2 * v.b - v.c)
    (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) :
    (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.e • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s1 • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s2 • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s12 • v, w⟩) =
      (p : ℚ) ^ (4 * m1 + 3 * m2 - 4) * ((1 + (p : ℚ)) ^ 4 * (1 + (p : ℚ) ^ 2)) := by
  let B := 4 * m1 + 3 * m2 - 4
  have hE := cartan_sum_affLength_of_fn p (CartanWeyl.e • v) B (cartanOffsetTbl 4 3 3 2 2 1 1 0)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have hS1 := cartan_sum_affLength_of_fn p (CartanWeyl.s1 • v) B (cartanOffsetTbl 4 5 3 4 2 3 1 2)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have hS2 := cartan_sum_affLength_of_fn p (CartanWeyl.s2 • v) B (cartanOffsetTbl 4 3 5 2 4 1 3 2)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have hS12 := cartan_sum_affLength_of_fn p (CartanWeyl.s12 • v) B (cartanOffsetTbl 4 5 3 6 2 5 3 4)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  rw [hE, hS1, hS2, hS12]; simp only [cartanOffsetTbl]; ring

private lemma cartan_im_s4_b (p : ℕ) {v : CartanCochar} (m1 m2 : ℕ)
    (hm1 : (m1 : ℤ) = v.a - v.b) (hm2 : (m2 : ℤ) = 2 * v.b - v.c)
    (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) :
    (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s21 • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s121 • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.s212 • v, w⟩) +
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanAffLength ⟨CartanWeyl.w0 • v, w⟩) =
      (p : ℚ) ^ (4 * m1 + 3 * m2 - 4) * ((p : ℚ) ^ 2 * (1 + (p : ℚ)) ^ 4 * (1 + (p : ℚ) ^ 2)) := by
  let B := 4 * m1 + 3 * m2 - 4
  have h21 := cartan_sum_affLength_of_fn p (CartanWeyl.s21 • v) B (cartanOffsetTbl 4 3 5 2 6 3 5 4)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have h121 := cartan_sum_affLength_of_fn p (CartanWeyl.s121 • v) B
    (cartanOffsetTbl 4 5 3 6 4 7 5 6) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have h212 := cartan_sum_affLength_of_fn p (CartanWeyl.s212 • v) B
    (cartanOffsetTbl 4 3 5 4 6 5 7 6) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  have hW0 := cartan_sum_affLength_of_fn p (CartanWeyl.w0 • v) B (cartanOffsetTbl 4 5 5 6 6 7 7 8)
    fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
    simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;> omega
  rw [h21, h121, h212, hW0]; simp only [cartanOffsetTbl]; ring

/-- Iwahori--Matsumoto Haar volume theorem: for every dominant cocharacter $v \in X_*(T)^+$
and every $p \ge 1$, the normalized affine-length sum over $W t_v W$ equals the Macdonald
Haar volume ratio $\mathrm{vol}(K_p t_v K_p) / \mathrm{vol}(K_p)$. -/
theorem cartan_iwahori_matsumoto_volume {p : ℕ} (hp : 0 < p) {v : CartanCochar}
    (hv : CartanIsDominant v) :
    (∑ x ∈ cartanAffDoubleCoset v, (p : ℚ) ^ cartanAffLength x) /
      (∑ w : CartanWeyl, (p : ℚ) ^ cartanWeylLength w) =
    cartanCosetIndex p v := by
  have hpos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hWp_ne : (∑ w : CartanWeyl, (p : ℚ) ^ cartanWeylLength w) ≠ 0 := by
    rw [cartanWeyl_poincare_poly]; positivity
  rw [cartanCosetIndex_eq_nat hp hv, div_eq_iff hWp_ne, cartanWeyl_poincare_poly]
  have hfiber : cartanAffDoubleCoset v =
      ((Finset.univ.image (fun w : CartanWeyl ↦ w • v)) ×ˢ
        (Finset.univ : Finset CartanWeyl)).image (fun q ↦ ⟨q.1, q.2⟩) := by
    ext ⟨μ, w⟩
    simp only [cartanAffDoubleCoset, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and, and_true, Prod.exists, CartanAffWeyl.ext_iff]
    constructor
    · rintro ⟨w1, w2, rfl, rfl⟩; exact ⟨w1 • v, w1 * w2, ⟨w1, rfl⟩, rfl, rfl⟩
    · rintro ⟨μ', w', ⟨w1, rfl⟩, hμ, hw⟩
      exact ⟨w1, w1⁻¹ * w', hμ, by rw [← hw]; group⟩
  rw [hfiber, Finset.sum_image (by intro x _ y _ h; cases x; cases y; cases h; rfl),
    Finset.sum_product]
  rw [cartanIsDominant_iff] at hv
  unfold cartanCosetIndexNat
  dsimp only
  set m1 : ℕ := (v.a - v.b).toNat
  set m2 : ℕ := (2 * v.b - v.c).toNat
  have hm1 : (m1 : ℤ) = v.a - v.b := Int.toNat_of_nonneg (by omega)
  have hm2 : (m2 : ℤ) = 2 * v.b - v.c := Int.toNat_of_nonneg (by omega)
  by_cases h1 : m1 = 0 <;> by_cases h2 : m2 = 0
  · have horb : Finset.univ.image (fun w : CartanWeyl ↦ w • v) = {v} := by
      ext μ; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        cases w <;> ext <;> simp [cartanWeyl_smul_eval] <;> omega
      · rintro rfl; exact ⟨.e, rfl⟩
    rw [horb, Finset.sum_singleton]
    have hlen : ∀ w : CartanWeyl, cartanAffLength ⟨v, w⟩ = cartanWeylLength w := by
      intro w; rw [cartanAffLength_unfold]
      cases w <;> simp [cartanInvPosBool, cartanWeyl_length_inv_eval] <;> omega
    simp_rw [hlen, cartanWeyl_poincare_poly]
    simp [h1, h2]
  · have horb : Finset.univ.image (fun w : CartanWeyl ↦ w • v) =
        {v, CartanWeyl.s2 • v, CartanWeyl.s12 • v, CartanWeyl.w0 • v} := by
      ext μ; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        cases w
        · left; rfl
        · left; ext <;> simp [cartanWeyl_smul_eval] <;> omega
        · right; left; rfl
        · right; right; left; rfl
        · right; left; ext <;> simp [cartanWeyl_smul_eval] <;> omega
        · right; right; left; ext <;> simp [cartanWeyl_smul_eval] <;> omega
        · right; right; right; ext <;>
            simp [cartanWeyl_smul_eval] <;> omega
        · right; right; right; rfl
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨.e, rfl⟩
        · exact ⟨.s2, rfl⟩
        · exact ⟨.s12, rfl⟩
        · exact ⟨.w0, rfl⟩
    rw [horb]
    have hne : v ≠ CartanWeyl.s2 • v ∧ v ≠ CartanWeyl.s12 • v ∧ v ≠ CartanWeyl.w0 • v ∧
        CartanWeyl.s2 • v ≠ CartanWeyl.s12 • v ∧ CartanWeyl.s2 • v ≠ CartanWeyl.w0 • v ∧
        CartanWeyl.s12 • v ≠ CartanWeyl.w0 • v := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro h; rw [CartanCochar.ext_iff] at h
        simp [cartanWeyl_smul_eval] at h; omega
    rw [Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]
    have hE := cartan_sum_affLength_of_fn p v (3 * m2 - 3) (cartanOffsetTbl 3 4 2 3 1 2 0 1)
      fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl] <;> omega
    have hS2 := cartan_sum_affLength_of_fn p (CartanWeyl.s2 • v) (3 * m2 - 3)
      (cartanOffsetTbl 3 2 4 1 5 2 4 3) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    have hS12 := cartan_sum_affLength_of_fn p (CartanWeyl.s12 • v) (3 * m2 - 3)
      (cartanOffsetTbl 3 4 2 5 3 6 4 5) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    have hW0 := cartan_sum_affLength_of_fn p (CartanWeyl.w0 • v) (3 * m2 - 3)
      (cartanOffsetTbl 3 4 4 5 5 6 6 7) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    rw [hE, hS2, hS12, hW0]
    simp only [cartanOffsetTbl, h1, h2, and_false, ↓reduceIte]
    push_cast; ring
  · have horb : Finset.univ.image (fun w : CartanWeyl ↦ w • v) =
        {v, CartanWeyl.s1 • v, CartanWeyl.s21 • v, CartanWeyl.s121 • v} := by
      ext μ; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl⟩
        cases w
        · left; rfl
        · right; left; rfl
        · left; ext <;> simp [cartanWeyl_smul_eval]; omega
        · right; left; ext <;> simp [cartanWeyl_smul_eval]; omega
        · right; right; left; rfl
        · right; right; right; rfl
        · right; right; left; ext <;> simp [cartanWeyl_smul_eval]; omega
        · right; right; right; ext <;>
            simp [cartanWeyl_smul_eval]; omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨.e, rfl⟩
        · exact ⟨.s1, rfl⟩
        · exact ⟨.s21, rfl⟩
        · exact ⟨.s121, rfl⟩
    rw [horb]
    have hne : v ≠ CartanWeyl.s1 • v ∧ v ≠ CartanWeyl.s21 • v ∧ v ≠ CartanWeyl.s121 • v ∧
        CartanWeyl.s1 • v ≠ CartanWeyl.s21 • v ∧ CartanWeyl.s1 • v ≠ CartanWeyl.s121 • v ∧
        CartanWeyl.s21 • v ≠ CartanWeyl.s121 • v := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro h; rw [CartanCochar.ext_iff] at h
        simp [cartanWeyl_smul_eval] at h; omega
    rw [Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]
    have hE := cartan_sum_affLength_of_fn p v (4 * m1 - 3) (cartanOffsetTbl 3 2 4 1 3 0 2 1)
      fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl] <;> omega
    have hS1 := cartan_sum_affLength_of_fn p (CartanWeyl.s1 • v) (4 * m1 - 3)
      (cartanOffsetTbl 3 4 2 5 1 4 2 3) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    have hS21 := cartan_sum_affLength_of_fn p (CartanWeyl.s21 • v) (4 * m1 - 3)
      (cartanOffsetTbl 3 2 4 3 5 4 6 5) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    have hS121 := cartan_sum_affLength_of_fn p (CartanWeyl.s121 • v) (4 * m1 - 3)
      (cartanOffsetTbl 3 4 4 5 5 6 6 7) fun w ↦ by cases w <;> rw [cartanAffLength_unfold] <;>
        simp [cartanInvPosBool, cartanOffsetTbl, cartanWeyl_smul_eval] <;>
        omega
    rw [hE, hS1, hS21, hS121]
    simp only [cartanOffsetTbl, h1, h2, false_and, ↓reduceIte]
    push_cast; ring
  · simp only [h1, h2, and_self, ↓reduceIte]
    have hinj := cartan_weyl_smul_inj_reg (v := v) (by omega) (by omega)
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h), cartanWeyl_sum_univ]
    have hA := cartan_im_s4_a p m1 m2 hm1 hm2 h1 h2
    have hB := cartan_im_s4_b p m1 m2 hm1 hm2 h1 h2
    have hre : ∀ a b c d e f g h : ℚ,
        a + b + c + d + e + f + g + h = (a + b + c + d) + (e + f + g + h) := by intros; ring
    rw [hre, hA, hB]; push_cast; ring

/-- Positivity of the Macdonald double-coset index $\mathrm{vol}(K_p t_v K_p) / \mathrm{vol}(K_p)
> 0$ on dominant cocharacters $v \in X_*(T)^+$ for every $p \ge 1$. -/
theorem cartanCosetIndex_pos {p : ℕ} (hp : 0 < p) {v : CartanCochar} (hv : CartanIsDominant v) :
    0 < cartanCosetIndex p v := by
  rw [cartanCosetIndex_eq_nat hp hv]
  unfold cartanCosetIndexNat; dsimp only
  split_ifs <;> positivity

/-- Explicit double-coset indices / Haar volumes for the canonical $\mathrm{GSp}_4$ generators
$R_p = (1, 1, 2)$, $T(p) = (1, 1, 1)$, $T_1(p^2) = (2, 1, 2)$, and $T_0(p^2) = (2, 2, 2)$. -/
theorem cartanCosetIndex_generators {p : ℕ} (hp : 0 < p) :
    cartanCosetIndex p ⟨1, 1, 2⟩ = 1 ∧
      cartanCosetIndex p ⟨1, 1, 1⟩ = ((p + 1) * (p ^ 2 + 1) : ℚ) ∧
      cartanCosetIndex p ⟨2, 1, 2⟩ = (p * (p + 1) * (p ^ 2 + 1) : ℚ) ∧
      cartanCosetIndex p ⟨2, 2, 2⟩ = (p ^ 3 * (p + 1) * (p ^ 2 + 1) : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [cartanCosetIndex_eq_nat hp (by decide)]; simp [cartanCosetIndexNat])

end AlcoveAndVolume

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
