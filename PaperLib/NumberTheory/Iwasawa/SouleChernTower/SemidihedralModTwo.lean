/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralRes

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow

/-!
# Semidihedral Sylow `2`-Embedding and Degree-`3` Torus Detection for `GL_2(𝔽_q)`

Embeds `SemidihedralGroup a` (`a = v_2(q+1) - 2`) as a Sylow `2`-subgroup of `GL_2(Fq)` whenever
`|Fq| ≡ 3 (mod 4)` (using the nonsplit quadratic torus `Ksub ≃ 𝔽_{q^2}ˣ` and reflection
`s = diag(1, -1)` with Frobenius conjugation `s A s = A^q` via `Commute.add_pow_prime_pow_eq'`),
factors its `KleinTwo` subgroup through `diagonalTorusHom Fq 2`, and combines with
`SemidihedralRes.map_t2ToSd_H3_injective` to prove `map_diagonalTorusHom_gl2_H3_injective`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Section 9.
-/

public noncomputable section

open CategoryTheory Limits Matrix Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralAlg
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralRes
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralModTwo

/-! ### 5. Sylow `2`-Embedding `SD_{2^{a+4}} ↪ GL_2(𝔽_q)` (`q ≡ 3 mod 4`) and Main Theorem -/

private lemma isCyclic_of_embed_domain_sd {G R : Type} [CommGroup G] [Finite G]
    [CommRing R] [IsDomain R] [Finite R] (f : G →* Rˣ) (hf : Function.Injective f) :
    IsCyclic G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype R := Fintype.ofFinite R
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hcard_le : (Finset.univ.filter fun a : G ↦ a ^ n = 1).card ≤
      (Finset.univ.filter fun u : Rˣ ↦ u ^ n = 1).card := by
    rw [← Finset.card_image_of_injective _ hf]
    refine Finset.card_le_card fun u hu ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, by rw [← map_pow, ha.2, map_one]⟩
  have hsub : (Finset.univ.filter fun u : Rˣ ↦ u ^ n = 1).image Units.val ⊆
      (Polynomial.nthRoots n (1 : R)).toFinset := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter] at hu
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    exact congrArg Units.val hu.2
  calc (Finset.univ.filter fun a : G ↦ a ^ n = 1).card
      ≤ (Finset.univ.filter fun u : Rˣ ↦ u ^ n = 1).card := hcard_le
    _ = ((Finset.univ.filter fun u : Rˣ ↦ u ^ n = 1).image Units.val).card :=
          (Finset.card_image_of_injective _ Units.val_injective).symm
    _ ≤ (Polynomial.nthRoots n (1 : R)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.nthRoots n (1 : R)).card := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n (1 : R)

private lemma exists_orderOf_eq_of_isCyclic_dvd_sd {G : Type} [Group G] [Finite G] [IsCyclic G]
    {d : ℕ} (hdvd : d ∣ Nat.card G) : ∃ g : G, orderOf g = d := by
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hk; exact Nat.card_pos.ne' hk
  refine ⟨g₀ ^ k, ?_⟩
  rw [orderOf_pow' g₀ hkpos.ne', hg₀, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel d hkpos]

private lemma not_sq_eq_neg_one_mod3 {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) (a : Fq) : a ^ 2 ≠ -1 := by
  classical
  have h2 : (2 : Fq) ≠ 0 := by
    intro h2z
    have hring : ringChar Fq = 2 := by
      have hdv : ringChar Fq ∣ 2 := (ringChar.spec Fq 2).1 (by simpa using h2z)
      have hp : (ringChar Fq).Prime := (CharP.char_is_prime_or_zero Fq (ringChar Fq)).resolve_right
        (fun h0 ↦ by rw [h0] at hdv; exact absurd hdv (by decide))
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdv
    have _ : CharP Fq 2 := by rw [← hring]; exact ringChar.charP Fq
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq 2
    have hev : 2 ∣ Fintype.card Fq := by
      rw [hk]; exact dvd_pow_self 2 k.pos.ne'
    omega
  intro ha
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at ha; exact zero_ne_one (neg_eq_zero.1 ha.symm).symm
  let u : Fqˣ := Units.mk0 a ha0
  have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using ha)
  have hu4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2]; simp
  have hord : orderOf u = 4 := by
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hne1 : orderOf u ≠ 1 := fun h1 ↦ by
      have : u = 1 := orderOf_eq_one_iff.1 h1
      rw [this, one_pow] at hu2
      have h' : (1 : Fq) = -1 := by simpa using congrArg Units.val hu2
      exact h2 (by linear_combination h')
    have hne2 : orderOf u ≠ 2 := fun h2' ↦ by
      have : u ^ 2 = 1 := by rw [← h2', pow_orderOf_eq_one]
      rw [hu2] at this
      have h' : (-1 : Fq) = 1 := by simpa using congrArg Units.val this
      exact h2 (by linear_combination -h')
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf u := orderOf_pos u
    interval_cases h : orderOf u <;> simp_all
  have hdvd_card : orderOf u ∣ Fintype.card Fqˣ := orderOf_dvd_card
  rw [hord, Fintype.card_units] at hdvd_card; omega

private lemma mkM_pow_card {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) (x y : Fq) :
    (!![x, -y; y, x] : Matrix (Fin 2) (Fin 2) Fq) ^ Fintype.card Fq = !![x, y; -y, x] := by
  let q := Fintype.card Fq
  let p := ringChar Fq
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero Fq p).resolve_right fun h0 ↦ by
    have _ : CharP Fq 0 := by rw [← h0]; exact ringChar.charP Fq
    have _ : CharZero Fq := CharP.charP_to_charZero Fq
    exact (Infinite.of_injective ((↑) : ℕ → Fq) Nat.cast_injective).not_finite inferInstance
  have _ : CharP Fq p := ringChar.charP Fq
  obtain ⟨f, _, hqpf⟩ := FiniteField.card Fq p
  let Imat : Matrix (Fin 2) (Fin 2) Fq := !![(0 : Fq), -1; 1, 0]
  have hImat2 : Imat * Imat = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Imat, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : (!![x, -y; y, x] : Matrix (Fin 2) (Fin 2) Fq) =
      x • (1 : Matrix (Fin 2) (Fin 2) Fq) + y • Imat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Imat]
  have hcomm : Commute (x • (1 : Matrix (Fin 2) (Fin 2) Fq)) (y • Imat) := by
    change (x • (1 : Matrix (Fin 2) (Fin 2) Fq)) * (y • Imat) =
      (y • Imat) * (x • (1 : Matrix (Fin 2) (Fin 2) Fq))
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm x y]
  have hadd := hcomm.add_pow_prime_pow_eq' hp_prime (f : ℕ)
  have hp0 : (p : Matrix (Fin 2) (Fin 2) Fq) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.natCast_apply]
  rw [hp0, zero_mul, add_zero, ← hqpf] at hadd
  have hxq : x ^ q = x := FiniteField.pow_card x
  have hyq : y ^ q = y := FiniteField.pow_card y
  have hImatq : Imat ^ q = -Imat := by
    have hqodd : q = 2 * (q / 2) + 1 := by omega
    have hhalf_odd : Odd (q / 2) := ⟨q / 4, by omega⟩
    rw [hqodd, pow_succ, pow_mul, sq, hImat2, Odd.neg_one_pow hhalf_odd, neg_one_mul]
  rw [hsplit, hadd, smul_pow, one_pow, smul_pow, hxq, hyq, hImatq, smul_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Imat]

private lemma exists_nonsplit_gen_mod3 {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) :
    let a := (Fintype.card Fq + 1).factorization 2 - 2
    ∃ (G : GL (Fin 2) Fq) (x y : Fq),
      (G : Matrix (Fin 2) (Fin 2) Fq) = !![x, -y; y, x] ∧
      orderOf G = 2 ^ (a + 3) ∧
      (∀ r : ℕ, ∃ xr yr : Fq,
        ((G ^ r : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) = !![xr, -yr; yr, xr]) := by
  classical
  let q := Fintype.card Fq
  have hq3' : q % 4 = 3 := hq3
  have hqge : 3 ≤ q := by have := Fintype.one_lt_card (α := Fq); omega
  have hqm1_v2 : (q - 1).factorization 2 = 1 := by
    have hd1 : 2 ^ 1 ∣ q - 1 := by omega
    have hnd2 : ¬ 2 ^ 2 ∣ q - 1 := by omega
    have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
    have hlt : ¬ 2 ≤ (q - 1).factorization 2 := fun h ↦
      hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
    omega
  have hqp1_ge2 : 2 ≤ (q + 1).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 (by omega)
  let a := (q + 1).factorization 2 - 2
  have hqp1_v2 : (q + 1).factorization 2 = a + 2 := by omega
  have hq2m1_v2 : (q ^ 2 - 1).factorization 2 = a + 3 := by
    have hmul : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    have h := congrArg (fun f : ℕ →₀ ℕ ↦ f 2)
      (Nat.factorization_mul (show q - 1 ≠ 0 by omega) (show q + 1 ≠ 0 by omega))
    rw [← hmul, Finsupp.add_apply, hqm1_v2, hqp1_v2] at h; omega
  let mkM : Fq → Fq → Matrix (Fin 2) (Fin 2) Fq := fun x y ↦ !![x, -y; y, x]
  have hMmul : ∀ x₁ y₁ x₂ y₂ : Fq,
      mkM x₁ y₁ * mkM x₂ y₂ =
        mkM (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
    intro x₁ y₁ x₂ y₂
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mkM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hMdet : ∀ x y : Fq, (mkM x y).det = x ^ 2 + y ^ 2 := fun x y ↦ by
    simp [mkM, Matrix.det_fin_two]; ring
  have hMsum0 : ∀ x y : Fq, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y hxy ↦ by
    by_cases hy : y = 0
    · subst hy; exact ⟨by simpa using hxy, rfl⟩
    · exfalso
      have hsq : (x * y⁻¹) ^ 2 = -1 := by
        have : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left hxy
        rw [mul_pow, this, inv_pow]; field_simp
      exact not_sq_eq_neg_one_mod3 hq3 (x * y⁻¹) hsq
  let Ksub : Subgroup (GL (Fin 2) Fq) :=
    { carrier := {A | ∃ x y : Fq, (A : Matrix (Fin 2) (Fin 2) Fq) = mkM x y}
      one_mem' := ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]⟩
      mul_mem' := fun {A B} ⟨x₁, y₁, hA⟩ ⟨x₂, y₂, hB⟩ ↦
        ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, by
          change (A : Matrix (Fin 2) (Fin 2) Fq) * B = _; rw [hA, hB, hMmul]⟩
      inv_mem' := fun {A} ⟨x, y, hA⟩ ↦ by
        have hd : x ^ 2 + y ^ 2 ≠ 0 := by rw [← hMdet, ← hA]; exact A.det.ne_zero
        refine ⟨x * (x ^ 2 + y ^ 2)⁻¹, -y * (x ^ 2 + y ^ 2)⁻¹, ?_⟩
        have hmul : (A : Matrix (Fin 2) (Fin 2) Fq) *
            mkM (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹) = 1 := by
          rw [hA, hMmul]
          have h1 : x * (x * (x ^ 2 + y ^ 2)⁻¹) - y * (-y * (x ^ 2 + y ^ 2)⁻¹) = 1 := by
            field_simp; ring
          have h2' : x * (-y * (x ^ 2 + y ^ 2)⁻¹) + y * (x * (x ^ 2 + y ^ 2)⁻¹) = 0 := by
            field_simp; ring
          rw [h1, h2']; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]
        have hinv : (A : Matrix (Fin 2) (Fin 2) Fq) * (A⁻¹ : GL (Fin 2) Fq) = 1 := A.mul_inv
        have hinvL : ((A⁻¹ : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) * A = 1 := A.inv_mul
        have := congrArg (((A⁻¹ : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) * ·)
          (hinv.trans hmul.symm)
        simpa [← mul_assoc, hinvL] using this }
  have hKcomm : ∀ A B : Ksub, A * B = B * A := by
    rintro ⟨A, x₁, y₁, hA⟩ ⟨B, x₂, y₂, hB⟩
    apply Subtype.ext; apply Units.ext
    change (A : Matrix (Fin 2) (Fin 2) Fq) * B = (B : Matrix (Fin 2) (Fin 2) Fq) * A
    rw [hA, hB, hMmul, hMmul]; congr 1 <;> ring
  have hKcard : Nat.card Ksub = q ^ 2 - 1 := by
    let e : Ksub ≃ {p : Fq × Fq // p ≠ (0, 0)} :=
      { toFun := fun A ↦ ⟨((A.1 : Matrix (Fin 2) (Fin 2) Fq) 0 0,
          (A.1 : Matrix (Fin 2) (Fin 2) Fq) 1 0), by
          obtain ⟨x, y, hA⟩ := A.2
          intro h0
          have hx : x = 0 := by simpa [hA, mkM] using (Prod.ext_iff.1 h0).1
          have hy : y = 0 := by simpa [hA, mkM] using (Prod.ext_iff.1 h0).2
          have hd : (A.1 : Matrix (Fin 2) (Fin 2) Fq).det = 0 := by
            rw [hA, hMdet, hx, hy]; simp
          exact A.1.det.ne_zero hd⟩
        invFun := fun ⟨⟨x, y⟩, hne⟩ ↦ by
          have hd : IsUnit (mkM x y).det := isUnit_iff_ne_zero.2 fun h0 ↦ by
            rw [hMdet] at h0; obtain ⟨hx, hy⟩ := hMsum0 x y h0; exact hne (Prod.ext hx hy)
          exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (mkM x y) hd.ne_zero, x, y, rfl⟩
        left_inv := fun ⟨A, x, y, hA⟩ ↦ by
          apply Subtype.ext; apply Units.ext
          change mkM ((A : Matrix (Fin 2) (Fin 2) Fq) 0 0)
            ((A : Matrix (Fin 2) (Fin 2) Fq) 1 0) = A
          rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]
        right_inv := fun ⟨⟨x, y⟩, hne⟩ ↦ by apply Subtype.ext; simp [mkM] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_prod, Fintype.card_subtype_eq, sq]
  have hKcyclic : IsCyclic Ksub := by
    let cgK : CommGroup Ksub := { (inferInstance : Group Ksub) with mul_comm := hKcomm }
    let Kring : Subring (Matrix (Fin 2) (Fin 2) Fq) :=
      { carrier := {M | ∃ x y : Fq, M = mkM x y}
        mul_mem' := fun {A B} ⟨x₁, y₁, hA⟩ ⟨x₂, y₂, hB⟩ ↦
          ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, by rw [hA, hB, hMmul]⟩
        one_mem' := ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]⟩
        add_mem' := fun {A B} ⟨x₁, y₁, hA⟩ ⟨x₂, y₂, hB⟩ ↦
          ⟨x₁ + x₂, y₁ + y₂, by
            rw [hA, hB]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]; ring⟩
        zero_mem' := ⟨0, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]⟩
        neg_mem' := fun {A} ⟨x, y, hA⟩ ↦
          ⟨-x, -y, by rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]⟩ }
    let R_K : CommRing Kring :=
      { (inferInstance : Ring Kring) with
        mul_comm := fun ⟨A, x₁, y₁, hA⟩ ⟨B, x₂, y₂, hB⟩ ↦ Subtype.ext (by
          change A * B = B * A; rw [hA, hB, hMmul, hMmul]
          congr 1; · ring
          · ring) }
    have hKnt : Nontrivial Kring := ⟨⟨1, 0, fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0) (congrArg Subtype.val h)
      simp at h00⟩⟩
    have hKnzd : @NoZeroDivisors Kring R_K.toMul R_K.toZero :=
      ⟨fun {u v} huv ↦ by
        obtain ⟨x₁, y₁, hu⟩ := u.2; obtain ⟨x₂, y₂, hv⟩ := v.2
        have hd : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) = 0 := by
          have h0 : (u.1 * v.1).det = 0 := by
            have : u.1 * v.1 = 0 := congrArg Subtype.val huv; rw [this, Matrix.det_zero]
          rwa [Matrix.det_mul, hu, hv, hMdet, hMdet] at h0
        rcases mul_eq_zero.1 hd with h | h
        · left; obtain ⟨hx, hy⟩ := hMsum0 x₁ y₁ h
          exact Subtype.ext
            (by rw [hu, hx, hy]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM])
        · right; obtain ⟨hx, hy⟩ := hMsum0 x₂ y₂ h
          exact Subtype.ext
            (by rw [hv, hx, hy]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM])⟩
    have hKdom : @IsDomain Kring R_K.toSemiring :=
      @NoZeroDivisors.to_isDomain Kring R_K.toRing hKnt hKnzd
    let emb : Ksub →* @Units Kring R_K.toMonoid :=
      { toFun := fun A ↦
          Units.mkOfMulEqOne ⟨(A.1 : Matrix (Fin 2) (Fin 2) Fq), A.2⟩
            ⟨((A.1⁻¹ : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq), Ksub.inv_mem A.2⟩
            (Subtype.ext A.1.mul_inv)
        map_one' := Units.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Units.ext (Subtype.ext rfl) }
    have hemb_inj : Function.Injective emb := fun A B h ↦
      Subtype.ext (Units.ext (congrArg (fun u : Kringˣ ↦ u.1.1) h))
    exact @isCyclic_of_embed_domain_sd Ksub Kring cgK inferInstance R_K hKdom inferInstance
      emb hemb_inj
  have hdvd_K : 2 ^ (a + 3) ∣ Nat.card Ksub := by
    rw [hKcard, ← hq2m1_v2]; exact Nat.ordProj_dvd (q ^ 2 - 1) 2
  obtain ⟨G0, hG0⟩ := exists_orderOf_eq_of_isCyclic_dvd_sd (G := Ksub) hdvd_K
  obtain ⟨x, y, hGmat⟩ := G0.2
  exact ⟨G0.1, x, y, hGmat,
    (orderOf_injective Ksub.subtype Subtype.val_injective G0).trans hG0,
    fun r ↦ (G0 ^ r).2⟩

private lemma sd_embed_of_nonsplit_gen {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) (h2 : (2 : Fq) ≠ 0) (a : ℕ)
    (hqp1_v2 : (Fintype.card Fq + 1).factorization 2 = a + 2)
    (G : GL (Fin 2) Fq) (x y : Fq)
    (hGmat : (G : Matrix (Fin 2) (Fin 2) Fq) = !![x, -y; y, x])
    (hGord : orderOf G = 2 ^ (a + 3))
    (hGpow_form : ∀ r : ℕ, ∃ xr yr : Fq,
      ((G ^ r : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) = !![xr, -yr; yr, xr]) :
    ∃ (ι : SemidihedralGroup a →* GL (Fin 2) Fq) (τ : KleinTwo →* (Fin 2 → Fqˣ)),
      Function.Injective ι ∧
      ι.comp (t2ToSd a) = (diagonalTorusHom Fq 2).comp τ := by
  classical
  let q := Fintype.card Fq
  have hGpow_ord : G ^ (2 ^ (a + 3)) = 1 := by rw [← hGord, pow_orderOf_eq_one]
  let S : GL (Fin 2) Fq := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : Fq), 0; 0, -1] (by
    simp [Matrix.det_fin_two])
  have hS2 : S * S = 1 := by
    apply Units.ext
    change !![(1 : Fq), 0; 0, -1] * !![(1 : Fq), 0; 0, -1] = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hSGS : S * G * S = G ^ (2 ^ (a + 2) - 1) := by
    have hq_mod : ∃ t : ℕ, q = t * 2 ^ (a + 3) + (2 ^ (a + 2) - 1) := by
      have hdvd : 2 ^ (a + 2) ∣ q + 1 := by rw [← hqp1_v2]; exact Nat.ordProj_dvd (q + 1) 2
      have hndvd : ¬ 2 ^ (a + 3) ∣ q + 1 := by
        rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega), hqp1_v2]; omega
      obtain ⟨k, hk⟩ := hdvd
      have hk_odd : Odd k := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev; obtain ⟨t, rfl⟩ := hev
        exact hndvd ⟨t, by rw [hk, show 2 ^ (a + 3) = 2 ^ (a + 2) * 2 by ring]; ring⟩
      obtain ⟨t, rfl⟩ := hk_odd
      refine ⟨t, ?_⟩
      have h1 : 1 ≤ 2 ^ (a + 2) := Nat.one_le_pow _ _ (by decide)
      have h23 : 2 ^ (a + 3) = 2 ^ (a + 2) * 2 := by ring
      have hq1 : q + 1 = t * 2 ^ (a + 3) + 2 ^ (a + 2) := by rw [hk, h23]; ring
      omega
    obtain ⟨t, ht⟩ := hq_mod
    have hGq : G ^ q = G ^ (2 ^ (a + 2) - 1) := by
      rw [ht, pow_add, mul_comm t, pow_mul, hGpow_ord, one_pow, one_mul]
    rw [← hGq]; apply Units.ext
    have hGpow_coe : ((G ^ q : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) =
        (!![x, -y; y, x] : Matrix (Fin 2) (Fin 2) Fq) ^ q := by
      rw [Units.val_pow_eq_pow_val, hGmat]
    change (S : Matrix (Fin 2) (Fin 2) Fq) * G * S = _
    rw [hGpow_coe, mkM_pow_card hq3 x y, hGmat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hGhalf : ((G ^ (2 ^ (a + 2)) : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) = -1 := by
    obtain ⟨xh, yh, hmat⟩ := hGpow_form (2 ^ (a + 2))
    have hsq : (!![xh, -yh; yh, xh] : Matrix (Fin 2) (Fin 2) Fq) * !![xh, -yh; yh, xh] = 1 := by
      have h1 : (G ^ (2 ^ (a + 2))) * (G ^ (2 ^ (a + 2))) = 1 := by
        rw [← pow_add, show 2 ^ (a + 2) + 2 ^ (a + 2) = 2 ^ (a + 3) by ring, hGpow_ord]
      have hval := congrArg Units.val h1
      simpa [hmat] using hval
    have hne1 : (!![xh, -yh; yh, xh] : Matrix (Fin 2) (Fin 2) Fq) ≠ 1 := fun h1 ↦ by
      have hpow1 : G ^ (2 ^ (a + 2)) = 1 := Units.ext (hmat.trans h1)
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      rw [hGord] at hdvd
      have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
      have hlt : 2 ^ (a + 2) < 2 ^ (a + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hxy : xh ^ 2 - yh ^ 2 = 1 ∧ 2 * xh * yh = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0) hsq
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 1 0) hsq
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
      exact ⟨by linear_combination h00, by linear_combination h10⟩
    have hy0 : yh = 0 := by
      rcases mul_eq_zero.1 hxy.2 with hx2 | hy
      · have hx0 : xh = 0 := (mul_eq_zero.1 hx2).resolve_left h2
        exfalso; apply not_sq_eq_neg_one_mod3 hq3 yh
        linear_combination -hxy.1 + (by rw [hx0]; ring : xh ^ 2 = 0)
      · exact hy
    have hxm1 : xh = -1 := by
      have hx2 : xh ^ 2 = 1 := by linear_combination hxy.1 + (by rw [hy0]; ring : yh ^ 2 = 0)
      rcases sq_eq_one_iff.1 hx2 with rfl | rfl
      · exfalso; apply hne1; rw [hy0]; ext i j; fin_cases i <;> fin_cases j <;> simp
      · rfl
    rw [hmat, hxm1, hy0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hGp : ∀ i j : ZMod (2 ^ (a + 3)), G ^ i.val * G ^ j.val = G ^ (i + j).val := fun i j ↦ by
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (i.val + j.val) (2 ^ (a + 3))
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hGpow_ord, one_pow, one_mul]
  have hGpowS : ∀ i : ZMod (2 ^ (a + 3)), G ^ i.val * S = S * G ^ (sdR a * i).val := fun i ↦ by
    have h1 : S * G ^ i.val * S = (S * G * S) ^ i.val := by
      induction i.val with
      | zero => simp [hS2]
      | succ k ih =>
        have hstep : S * (G ^ k * G) * S = (S * G ^ k * S) * (S * G * S) := by
          calc S * (G ^ k * G) * S = S * G ^ k * (S * S) * G * S := by rw [hS2, mul_one]; group
            _ = (S * G ^ k * S) * (S * G * S) := by group
        rw [pow_succ, hstep, ih, pow_succ]
    have h2' : G ^ i.val * S = S * (S * G * S) ^ i.val := by
      rw [← h1]; calc G ^ i.val * S = (S * S) * G ^ i.val * S := by rw [hS2, one_mul]
        _ = S * (S * G ^ i.val * S) := by group
    rw [h2', hSGS, ← pow_mul]
    congr 1
    have hdiv := Nat.div_add_mod ((2 ^ (a + 2) - 1) * i.val) (2 ^ (a + 3))
    have hval : (sdR a * i).val = ((2 ^ (a + 2) - 1) * i.val) % (2 ^ (a + 3)) := by
      calc (sdR a * i).val
          = (((2 ^ (a + 2) - 1 : ℕ) * i.val : ℕ) : ZMod (2 ^ (a + 3))).val := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val]; rfl
        _ = _ := ZMod.val_natCast (2 ^ (a + 3)) _
    rw [hval]
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hGpow_ord, one_pow, one_mul]
  let ι : SemidihedralGroup a →* GL (Fin 2) Fq :=
    { toFun := fun x ↦ (if x.e then S else 1) * G ^ x.i.val
      map_one' := by change (1 : GL (Fin 2) Fq) * G ^ (0 : ZMod (2 ^ (a + 3))).val = 1; simp
      map_mul' := fun x y ↦ by
        rcases x with ⟨ex, ix⟩; rcases y with ⟨ey, iy⟩
        cases ex <;> cases ey
        · change 1 * G ^ (ix + iy).val = (1 * G ^ ix.val) * (1 * G ^ iy.val)
          simp [hGp]
        · change S * G ^ (sdR a * ix + iy).val = (1 * G ^ ix.val) * (S * G ^ iy.val)
          rw [one_mul, ← mul_assoc, hGpowS, mul_assoc, hGp]
        · change S * G ^ (ix + iy).val = (S * G ^ ix.val) * (1 * G ^ iy.val)
          rw [one_mul, mul_assoc, hGp]
        · change 1 * G ^ (sdR a * ix + iy).val = (S * G ^ ix.val) * (S * G ^ iy.val)
          rw [one_mul, mul_assoc, ← mul_assoc (G ^ ix.val), hGpowS, ← mul_assoc, ← mul_assoc,
            hS2, one_mul, hGp] }
  have hS_not_K : ∀ r : ℕ, G ^ r ≠ S := fun r h ↦ by
    obtain ⟨xr, yr, hXr⟩ := hGpow_form r
    have heq : (!![xr, -yr; yr, xr] : Matrix (Fin 2) (Fin 2) Fq) =
        (S : Matrix (Fin 2) (Fin 2) Fq) := hXr.symm.trans (congrArg Units.val h)
    have h00 : xr = 1 := by
      simpa [S] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0) heq
    have h11 : xr = -1 := by
      simpa [S] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 1 1) heq
    rw [h00] at h11
    exact h2 (by linear_combination h11)
  have hGinj : ∀ i j : ZMod (2 ^ (a + 3)), G ^ i.val = G ^ j.val → i = j := fun i j h ↦ by
    have hdiff : G ^ (i - j).val = 1 := by
      have hneg : G ^ (-j).val = (G ^ j.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [hGp, neg_add_cancel, ZMod.val_zero, pow_zero])
      rw [sub_eq_add_neg, ← hGp, hneg, h, mul_inv_cancel]
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hGord] at hdvd
    exact sub_eq_zero.1
      ((ZMod.val_eq_zero (i - j)).1 (Nat.eq_zero_of_dvd_of_lt hdvd (i - j).val_lt))
  have hinj : Function.Injective ι := by
    intro ⟨ex, ix⟩ ⟨ey, iy⟩ h
    cases ex <;> cases ey
    · simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
        one_mul] at h
      exact SemidihedralGroup.ext rfl (hGinj ix iy h)
    · exfalso
      simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
        one_mul] at h
      have hneg : G ^ (-iy).val = (G ^ iy.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [hGp, neg_add_cancel, ZMod.val_zero, pow_zero])
      exact hS_not_K (ix - iy).val (by
        rw [sub_eq_add_neg, ← hGp, hneg]; exact mul_inv_eq_iff_eq_mul.2 h)
    · exfalso
      simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
        one_mul] at h
      have hneg : G ^ (-ix).val = (G ^ ix.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [hGp, neg_add_cancel, ZMod.val_zero, pow_zero])
      exact hS_not_K (iy - ix).val (by
        rw [sub_eq_add_neg, ← hGp, hneg]; exact mul_inv_eq_iff_eq_mul.2 h.symm)
    · simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte] at h
      exact SemidihedralGroup.ext rfl (hGinj ix iy (mul_left_cancel h))
  let sgn : Multiplicative (ZMod 2) →* Fqˣ :=
    { toFun := fun u ↦ if u.toAdd = 1 then (-1 : Fqˣ) else 1
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have hu : u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2) := by
          generalize h : u.toAdd = z; fin_cases z
          · left; exact Multiplicative.toAdd.injective h
          · right; exact Multiplicative.toAdd.injective h
        have hv : v = 1 ∨ v = Multiplicative.ofAdd (1 : ZMod 2) := by
          generalize h : v.toAdd = z; fin_cases z
          · left; exact Multiplicative.toAdd.injective h
          · right; exact Multiplicative.toAdd.injective h
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp }
  let τ : KleinTwo →* (Fin 2 → Fqˣ) :=
    { toFun := fun p i ↦ sgn p.2 * (if i = 1 then sgn p.1 else 1)
      map_one' := by funext i; simp
      map_mul' := fun p q ↦ by
        funext i; fin_cases i
        · simp [map_mul]
        · simp only [Prod.snd_mul, Prod.fst_mul, map_mul]
          exact mul_mul_mul_comm _ _ _ _ }
  have hfac : ι.comp (t2ToSd a) = (diagonalTorusHom Fq 2).comp τ := by
    apply MonoidHom.ext; intro ⟨p1, p2⟩
    have hp1 : p1 = 1 ∨ p1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : p1.toAdd = z; fin_cases z
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hp2 : p2 = 1 ∨ p2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      generalize h : p2.toAdd = z; fin_cases z
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    have hval_half : (((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3)))).val = 2 ^ (a + 2) :=
      ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    apply Units.ext
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
    · change ((1 * G ^ (0 : ZMod (2 ^ (a + 3))).val : GL (Fin 2) Fq) :
          Matrix (Fin 2) (Fin 2) Fq) = _
      simp only [ZMod.val_zero, pow_zero, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [τ, sgn, coe_diagonalTorusHom]
    · change ((1 * G ^ (((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3)))).val : GL (Fin 2) Fq) :
          Matrix (Fin 2) (Fin 2) Fq) = _
      rw [one_mul, hval_half, hGhalf]
      ext i j; fin_cases i <;> fin_cases j <;> simp [τ, sgn, coe_diagonalTorusHom]
    · change ((S * G ^ (0 : ZMod (2 ^ (a + 3))).val : GL (Fin 2) Fq) :
          Matrix (Fin 2) (Fin 2) Fq) = _
      simp only [ZMod.val_zero, pow_zero, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, τ, sgn, coe_diagonalTorusHom]
    · change ((S * G ^ (((2 ^ (a + 2) : ℕ) : ZMod (2 ^ (a + 3)))).val : GL (Fin 2) Fq) :
          Matrix (Fin 2) (Fin 2) Fq) = _
      rw [hval_half]
      change (S : Matrix (Fin 2) (Fin 2) Fq) *
        ((G ^ (2 ^ (a + 2)) : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) = _
      rw [hGhalf]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, τ, sgn, coe_diagonalTorusHom, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨ι, τ, hinj, hfac⟩

/-- **Sylow `2`-Embedding of `SD_{2^{a+4}}` into `GL_2(𝔽_q)` (`q ≡ 3 mod 4`)**:
embeds `SemidihedralGroup a` (`a = v_2(q+1) - 2`) as a Sylow `2`-subgroup of `GL_2(Fq)` whose
elementary abelian `KleinTwo` subgroup factors through `diagonalTorusHom Fq 2`
(`\label{thm:sct-smt-sylow}`). -/
theorem exists_sd_sylow_embed_gl2 {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) :
    ∃ (a : ℕ) (ι : SemidihedralGroup a →* GL (Fin 2) Fq)
      (τ : KleinTwo →* (Fin 2 → Fqˣ)),
      Function.Injective ι ∧
      Nat.card (SemidihedralGroup a) = 2 ^ (Nat.card (GL (Fin 2) Fq)).factorization 2 ∧
      ι.comp (t2ToSd a) = (diagonalTorusHom Fq 2).comp τ := by
  classical
  let q := Fintype.card Fq
  have hq3' : q % 4 = 3 := hq3
  have hqge : 3 ≤ q := by have := Fintype.one_lt_card (α := Fq); omega
  have h2 : (2 : Fq) ≠ 0 := by
    intro h2z
    have hring : ringChar Fq = 2 := by
      have hdv : ringChar Fq ∣ 2 := (ringChar.spec Fq 2).1 (by simpa using h2z)
      have hp : (ringChar Fq).Prime := (CharP.char_is_prime_or_zero Fq (ringChar Fq)).resolve_right
        (fun h0 ↦ by rw [h0] at hdv; exact absurd hdv (by decide))
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdv
    have _ : CharP Fq 2 := by rw [← hring]; exact ringChar.charP Fq
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq 2
    have hev : 2 ∣ q := by
      rw [show q = Fintype.card Fq from rfl, hk]; exact dvd_pow_self 2 k.pos.ne'
    omega
  have hcardGL : Nat.card (GL (Fin 2) Fq) = q * (q - 1) * (q ^ 2 - 1) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    change (q ^ 2 - 1) * (q ^ 2 - q) = q * (q - 1) * (q ^ 2 - 1)
    have hq2 : q ≤ q ^ 2 := by nlinarith
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith, hq2]; ring
  have hqm1_v2 : (q - 1).factorization 2 = 1 := by
    have hd1 : 2 ^ 1 ∣ q - 1 := by omega
    have hnd2 : ¬ 2 ^ 2 ∣ q - 1 := by omega
    have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
    have hlt : ¬ 2 ≤ (q - 1).factorization 2 := fun h ↦
      hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
    omega
  have hqp1_ge2 : 2 ≤ (q + 1).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 (by omega)
  let a := (q + 1).factorization 2 - 2
  have hqp1_v2 : (q + 1).factorization 2 = a + 2 := by omega
  have hq2m1_v2 : (q ^ 2 - 1).factorization 2 = a + 3 := by
    have hmul : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    have h := congrArg (fun f : ℕ →₀ ℕ ↦ f 2)
      (Nat.factorization_mul (show q - 1 ≠ 0 by omega) (show q + 1 ≠ 0 by omega))
    rw [← hmul, Finsupp.add_apply, hqm1_v2, hqp1_v2] at h; omega
  have hGL_v2 : (Nat.card (GL (Fin 2) Fq)).factorization 2 = a + 4 := by
    have hqodd : ¬ 2 ∣ q := by omega
    have hq2pos : q ^ 2 - 1 ≠ 0 := by
      have : 9 ≤ q ^ 2 := by nlinarith
      omega
    rw [hcardGL, Nat.factorization_mul (mul_ne_zero (by omega) (by omega)) hq2pos,
      Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqodd, hqm1_v2, hq2m1_v2]; omega
  obtain ⟨G, x, y, hGmat, hGord, hGpow_form⟩ := exists_nonsplit_gen_mod3 (Fq := Fq) hq3
  obtain ⟨ι, τ, hinj, hfac⟩ :=
    sd_embed_of_nonsplit_gen hq3 h2 a hqp1_v2 G x y hGmat hGord hGpow_form
  exact ⟨a, ι, τ, hinj, by rw [natCard_semidihedralGroup, hGL_v2], hfac⟩

private lemma map_id_injective_of_sylow_embed {G H : Type} [Group G] [Group H] [Finite G]
    (ι : H →* G) (hinj : Function.Injective ι)
    (hcard : Nat.card H = 2 ^ (Nat.card G).factorization 2) (n : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) G (ZMod 2))
        (B := Rep.trivial (ZMod 2) H (ZMod 2))
        ι (𝟙 _) n) := by
  classical
  have hcardR : Nat.card ι.range = 2 ^ (Nat.card G).factorization 2 := by
    rw [← hcard]
    exact (Nat.card_congr (Equiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)).symm
  let P : Sylow 2 G := Sylow.ofCard ι.range hcardR
  have hP_inj : Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) G (ZMod 2))
        (B := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
        (P : Subgroup G).subtype (𝟙 _) n) := by
    have h2grp : IsAddPGroup 2 (Rep.trivial (ZMod 2) G (ZMod 2)) :=
      fun x ↦ ⟨1, by
        rw [pow_one]
        change (2 : ℕ) • (x : ZMod 2) = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2z, zero_smul]⟩
    exact TauCeti.groupCohomology.map_sylow_injective_of_isAddPGroup _ n 2 P h2grp
  let eP : H ≃* (P : Subgroup G) :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hcomp := groupCohomology.map_comp
    (P : Subgroup G).subtype eP.toMonoidHom
    (A := Rep.trivial (ZMod 2) G (ZMod 2))
    (B := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
    (C := Rep.trivial (ZMod 2) H (ZMod 2))
    (𝟙 _) (𝟙 _) n
  have hcg : groupCohomology.map
      (A := Rep.trivial (ZMod 2) G (ZMod 2))
      (B := Rep.trivial (ZMod 2) H (ZMod 2))
      ι (𝟙 _) n =
      groupCohomology.map
        (A := Rep.trivial (ZMod 2) G (ZMod 2))
        (B := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
        (P : Subgroup G).subtype (𝟙 _) n ≫
      groupCohomology.map
        (A := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
        (B := Rep.trivial (ZMod 2) H (ZMod 2))
        eP.toMonoidHom (𝟙 _) n := by
    rw [← hcomp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) rfl n
  let iso := groupCohomology.mapIso
    (A := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
    (B := Rep.trivial (ZMod 2) H (ZMod 2))
    eP (LinearEquiv.refl (ZMod 2) (ZMod 2)) (fun _ ↦ rfl) n
  have heq : groupCohomology.map
      (A := Rep.trivial (ZMod 2) (P : Subgroup G) (ZMod 2))
      (B := Rep.trivial (ZMod 2) H (ZMod 2))
      eP.toMonoidHom (𝟙 _) n = iso.inv :=
    groupCohomology.map_congr rfl rfl n
  rw [hcg, heq]
  exact iso.symm.toLinearEquiv.injective.comp hP_inj

/-- **Degree-`3` Maximal-Torus Detection for `GL_2(𝔽_q)` (`q ≡ 3 mod 4`)**:
for every finite field `Fq` with `|Fq| ≡ 3 (mod 4)`, restriction along `diagonalTorusHom Fq 2`
is injective on `H^3(GL_2(Fq); ZMod 2)` (`\label{thm:sct-smt-main}`). -/
theorem map_diagonalTorusHom_gl2_H3_injective {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
        (diagonalTorusHom Fq 2) (𝟙 _) 3) := by
  classical
  obtain ⟨a, ι, τ, hinj, hcard, hfac⟩ := exists_sd_sylow_embed_gl2 (Fq := Fq) hq3
  have hι_inj := map_id_injective_of_sylow_embed ι hinj hcard 3
  have hcomp_inj : Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
        (ι.comp (t2ToSd a)) (𝟙 _) 3) := by
    have hcomp := groupCohomology.map_comp ι (t2ToSd a)
      (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2))
      (C := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
      (𝟙 _) (𝟙 _) 3
    have hcg : groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
        (ι.comp (t2ToSd a)) (𝟙 _) 3 =
        groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2))
          ι (𝟙 _) 3 ≫
        groupCohomology.map
          (A := Rep.trivial (ZMod 2) (SemidihedralGroup a) (ZMod 2))
          (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
          (t2ToSd a) (𝟙 _) 3 := by
      rw [← hcomp]
      exact groupCohomology.map_congr rfl rfl 3
    rw [hcg]
    exact (map_t2ToSd_H3_injective a).comp hι_inj
  have hcomp_T := groupCohomology.map_comp (diagonalTorusHom Fq 2) τ
    (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
    (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
    (C := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
    (𝟙 _) (𝟙 _) 3
  have hcg_T : groupCohomology.map
      (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
      (ι.comp (t2ToSd a)) (𝟙 _) 3 =
      groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
        (diagonalTorusHom Fq 2) (𝟙 _) 3 ≫
      groupCohomology.map
        (A := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
        (B := Rep.trivial (ZMod 2) KleinTwo (ZMod 2))
        τ (𝟙 _) 3 := by
    rw [← hcomp_T]
    exact groupCohomology.map_congr hfac rfl 3
  rw [hcg_T] at hcomp_inj
  exact Function.Injective.of_comp hcomp_inj

/-! ### 6. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `SemidihedralModTwo`:
1. `|SemidihedralGroup 0| = 16` (`SD_{16}`);
2. `res_{T_2}^{GL_2(𝔽_3)}` and `res_{T_2}^{GL_2(𝔽_7)}` are injective on `H^3(-; ZMod 2)`;
3. Sharpness: `SemidihedralGroup 0` is non-abelian (`sdS 0 * sdG 0 ≠ sdG 0 * sdS 0`)
   (`\label{prop:sct-smt-ground}`). -/
theorem ground_and_sharpness_semidihedralModTwo :
    Nat.card (SemidihedralGroup 0) = 16 ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 2 → (ZMod 3)ˣ) (ZMod 2))
          (diagonalTorusHom (ZMod 3) 2) (𝟙 _) 3) ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 7)) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 2 → (ZMod 7)ˣ) (ZMod 2))
          (diagonalTorusHom (ZMod 7) 2) (𝟙 _) 3) ∧
      sdS 0 * sdG 0 ≠ sdG 0 * sdS 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine ⟨by rw [natCard_semidihedralGroup]; norm_num,
    map_diagonalTorusHom_gl2_H3_injective (Fq := ZMod 3) (by decide),
    map_diagonalTorusHom_gl2_H3_injective (Fq := ZMod 7) (by decide), ?_⟩
  intro h
  have hi := congrArg (fun x : SemidihedralGroup 0 ↦ x.i) h
  have hne : (1 : ZMod 8) ≠ (3 : ZMod 8) := by decide
  exact hne hi

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SemidihedralModTwo
