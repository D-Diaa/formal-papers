/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatFusionMaps

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow

/-!
# Mod-`2` Cohomology Bounds for `SL_2(𝔽_q)` and `GL_2(𝔽_q)` (`q` Odd)

Establishes sharp mod-`2` cohomology upper bounds for `SL_2(𝔽_q)` and `GL_2(𝔽_q)` for every finite
field `Fq` of odd cardinality `q` under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`):

1. **Inner-Conjugation Invariance (`groupCohomology_map_conj`)**:
   inner automorphisms induce the identity on `H^k(G; ZMod 2)` via the bar resolution.
2. **Hurwitz Normalizers and Sylow `2`-Embedding in `SL_2(𝔽_q)`**:
   constructs an injective Sylow `2`-embedding `QuaternionGroup (2 * m) ↪ SL_2(𝔽_q)` (`8 m =
   (q^2 - 1)_2`) in both `q ≡ 1 (mod 4)` (diagonal + Weyl matrix) and `q ≡ 3 (mod 4)` (explicit
   norm-`1` matrices `!![a, -b; b, a]` and traceless reflection `!![u, v; v, -u]` with
   `u^2 + v^2 = -1`), together with the explicit Hurwitz normalizer `g = 2⁻¹(I + i + j + ij) ∈
   SL_2(𝔽_q)` for every `Q_8 ↪ SL_2(𝔽_q)`. Combining `QuatFusionMaps` and `Sylow` yields
   `finrank H^k(SL_2(𝔽_q); ZMod 2) ≤ sl2ModTwoBetti k` (`0` for `k ≡ 1, 2 mod 4`, `≤ 1` for
   `k ≡ 0, 3 mod 4`).
3. **Unified `Coind_{SL_2}^{G_2}` Two-SES Bound for `GL_2(𝔽_q)` (`q` Odd)**:
   applies Shapiro's lemma (`groupCohomology.coindIso`) and two short exact sequences on
   `Coind_{SL_2}^{G_2}(ZMod 2)` (`G_2 = det⁻¹(𝔽_qˣ[2^∞])`, odd index in `GL_2(𝔽_q)`) to prove
   `dim_{ZMod 2} H^k(GL_2(𝔽_q); ZMod 2) ≤ gl2ModTwoBetti k` for every odd `q` and every `k`,
   matching the exact Poincaré series `(1 + X)(1 + X^3) / ((1 - X^2)(1 - X^4))`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 8–9.
-/

public noncomputable section

open CategoryTheory Limits Matrix Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FreeMatComplex
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuatFusionMaps
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuaternionModTwo

/-! ### 1. Mod-`2` Betti Sequences and Inner-Conjugation Invariance -/

/-- Mod-`2` Betti bound for `SL_2(𝔽_q)` (`q` odd): `1` in degrees `0, 3 (mod 4)` and `0` in
degrees `1, 2 (mod 4)` (`\label{def:sct-qmt-betti}`). -/
@[expose] def sl2ModTwoBetti (k : ℕ) : ℕ :=
  if k % 4 = 0 ∨ k % 4 = 3 then 1 else 0

/-- Exact mod-`2` Betti sequence for `GL_2(𝔽_q)` (`q` odd), matching
`(1 + X)(1 + X^3) / ((1 - X^2)(1 - X^4))` (`\label{def:sct-qmt-betti}`). -/
@[expose] def gl2ModTwoBetti (k : ℕ) : ℕ :=
  2 * (k / 4) + if k % 4 = 3 then 2 else 1

theorem gl2ModTwoBetti_eq (k : ℕ) :
    gl2ModTwoBetti k = 2 * (k / 4) + if k % 4 = 3 then 2 else 1 := rfl

theorem gl2ModTwoBetti_zero : gl2ModTwoBetti 0 = 1 := by
  simp [gl2ModTwoBetti]

theorem gl2ModTwoBetti_succ (k : ℕ) :
    gl2ModTwoBetti (k + 1) = gl2ModTwoBetti k + sl2ModTwoBetti (k + 1) := by
  simp only [gl2ModTwoBetti, sl2ModTwoBetti]
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · have h1' : (k + 1) % 4 = 1 := by omega
    have hd : (k + 1) / 4 = k / 4 := by omega
    simp [h0, h1', hd]
  · have h1' : (k + 1) % 4 = 2 := by omega
    have hd : (k + 1) / 4 = k / 4 := by omega
    simp [h1, h1', hd]
  · have h1' : (k + 1) % 4 = 3 := by omega
    have hd : (k + 1) / 4 = k / 4 := by omega
    simp [h2, h1', hd]
  · have h1' : (k + 1) % 4 = 0 := by omega
    have hd : (k + 1) / 4 = k / 4 + 1 := by omega
    simp [h3, h1', hd]; omega

private def trivResId {H G : Type} [Group H] [Group G] (f : H →* G) :
    Rep.res f (Rep.trivial (ZMod 2) G (ZMod 2)) ⟶ Rep.trivial (ZMod 2) H (ZMod 2) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- Inner automorphisms induce the identity on mod-`2` group cohomology
(`\label{lem:sct-qmt-conj}`). -/
theorem groupCohomology_map_conj {G : Type} [Group G] (g : G) (k : ℕ) :
    groupCohomology.map (MulAut.conj g).toMonoidHom
      (𝟙 (Rep.res (MulAut.conj g).toMonoidHom (Rep.trivial (ZMod 2) G (ZMod 2)))) k = 𝟙 _ :=
  (groupCohomology.map_congr (A := Rep.trivial (ZMod 2) G (ZMod 2))
    (B := Rep.trivial (ZMod 2) G (ZMod 2)) rfl rfl k).trans
    (Iwasawa.SouleChern.Simplicial.groupCohomology_map_conj_eq_id (k := ZMod 2) g k)

private lemma groupCohomology_map_comp_conj_eq {H G : Type} [Group H] [Group G]
    (ι : H →* G) (φ : H →* H) (g : G) (hconj : ∀ x : H, g * ι x * g⁻¹ = ι (φ x))
    (k : ℕ) (z : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) k) :
    groupCohomology.map φ (trivResId φ) k (groupCohomology.map ι (trivResId ι) k z) =
      groupCohomology.map ι (trivResId ι) k z := by
  have hhom : ι.comp φ = (MulAut.conj g).toMonoidHom.comp ι :=
    MonoidHom.ext fun x ↦ (hconj x).symm
  let idG : Rep.res (MulAut.conj g).toMonoidHom (Rep.trivial (ZMod 2) G (ZMod 2)) ⟶
      Rep.trivial (ZMod 2) G (ZMod 2) :=
    𝟙 (Rep.res (MulAut.conj g).toMonoidHom (Rep.trivial (ZMod 2) G (ZMod 2)))
  have hL := groupCohomology.map_comp ι φ (trivResId ι) (trivResId φ) k
  have hR := groupCohomology.map_comp (MulAut.conj g).toMonoidHom ι idG (trivResId ι) k
  have h1 : Rep.resMap φ (trivResId ι) ≫ trivResId φ = trivResId (ι.comp φ) := by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
  have h2 : Rep.resMap ι idG ≫ trivResId ι = trivResId ((MulAut.conj g).toMonoidHom.comp ι) := by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl
  rw [h1] at hL; rw [h2] at hR
  have hcg : groupCohomology.map (ι.comp φ) (trivResId (ι.comp φ)) k =
      groupCohomology.map ((MulAut.conj g).toMonoidHom.comp ι)
        (trivResId ((MulAut.conj g).toMonoidHom.comp ι)) k :=
    groupCohomology.map_congr hhom rfl k
  have hconj_id : groupCohomology.map (MulAut.conj g).toMonoidHom idG k =
      𝟙 (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) k) := by
    refine (groupCohomology.map_congr (f := (MulAut.conj g).toMonoidHom) rfl rfl k).trans ?_
    exact groupCohomology_map_conj g k
  have hmap : groupCohomology.map ι (trivResId ι) k ≫ groupCohomology.map φ (trivResId φ) k =
      groupCohomology.map ι (trivResId ι) k := by
    calc groupCohomology.map ι (trivResId ι) k ≫ groupCohomology.map φ (trivResId φ) k
        = groupCohomology.map (ι.comp φ) (trivResId (ι.comp φ)) k := hL.symm
      _ = groupCohomology.map ((MulAut.conj g).toMonoidHom.comp ι)
            (trivResId ((MulAut.conj g).toMonoidHom.comp ι)) k := hcg
      _ = groupCohomology.map (MulAut.conj g).toMonoidHom idG k ≫
            groupCohomology.map ι (trivResId ι) k := hR
      _ = 𝟙 _ ≫ groupCohomology.map ι (trivResId ι) k := by rw [hconj_id]
      _ = groupCohomology.map ι (trivResId ι) k := Category.id_comp _
  exact congrArg (fun ψ ↦ ψ z) hmap

/-! ### 2. Hurwitz Normalizers and Sylow `2`-Embedding in `SL_2(𝔽_q)` -/

private lemma two_ne_zero_of_odd_card {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) : (2 : Fq) ≠ 0 := by
  intro h2
  have hring : ringChar Fq = 2 := by
    have hch := ringChar.spec Fq 2
    have hdv : ringChar Fq ∣ 2 := hch.1 (by simpa using h2)
    have hprime : (ringChar Fq).Prime :=
      (CharP.char_is_prime_or_zero Fq (ringChar Fq)).resolve_right
        (fun h0 ↦ by rw [h0] at hdv; exact absurd hdv (by decide))
    exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 hdv
  have _ : CharP Fq 2 := by rw [← hring]; exact ringChar.charP Fq
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq 2
  have hev : Even (Fintype.card Fq) := by
    rw [hk]
    have hpos : 0 < (k : ℕ) := k.pos
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨r, hr⟩
    rw [hr, pow_succ]; exact ⟨2 ^ r, by ring⟩
  exact Nat.not_even_iff_odd.2 hodd hev

private lemma matrix_fin2_cayley {Fq : Type} [Field Fq] (M : Matrix (Fin 2) (Fin 2) Fq) :
    M * M = (M 0 0 + M 1 1) • M - M.det • (1 : Matrix (Fin 2) (Fin 2) Fq) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private lemma sl2_eq_neg_one_of_sq_eq_one_of_ne_one {Fq : Type} [Field Fq]
    (h2 : (2 : Fq) ≠ 0) (Z : SpecialLinearGroup (Fin 2) Fq)
    (hsq : Z * Z = 1) (hne : Z ≠ 1) : (Z : Matrix (Fin 2) (Fin 2) Fq) = -1 := by
  have hMsq : (Z : Matrix (Fin 2) (Fin 2) Fq) * (Z : Matrix (Fin 2) (Fin 2) Fq) = 1 :=
    congrArg Subtype.val hsq
  have hch := matrix_fin2_cayley (Z : Matrix (Fin 2) (Fin 2) Fq)
  rw [hMsq, Z.prop, one_smul] at hch
  have htr : ((Z : Matrix (Fin 2) (Fin 2) Fq) 0 0 + (Z : Matrix (Fin 2) (Fin 2) Fq) 1 1) •
      (Z : Matrix (Fin 2) (Fin 2) Fq) = (2 : Fq) • (1 : Matrix (Fin 2) (Fin 2) Fq) := by
    calc _ = (1 : Matrix (Fin 2) (Fin 2) Fq) + 1 := by
            have := congrArg (· + (1 : Matrix (Fin 2) (Fin 2) Fq)) hch.symm
            simpa [sub_add_cancel] using this
      _ = (2 : Fq) • 1 := by rw [two_smul]
  have htr_ne : (Z : Matrix (Fin 2) (Fin 2) Fq) 0 0 + (Z : Matrix (Fin 2) (Fin 2) Fq) 1 1 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at htr
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Fq ↦ A 0 0) htr
    simp at h00; exact h2 h00.symm
  let c : Fq := (2 : Fq) *
    ((Z : Matrix (Fin 2) (Fin 2) Fq) 0 0 + (Z : Matrix (Fin 2) (Fin 2) Fq) 1 1)⁻¹
  have hZeq : (Z : Matrix (Fin 2) (Fin 2) Fq) = c • 1 := by
    have := congrArg (((Z : Matrix (Fin 2) (Fin 2) Fq) 0 0 +
      (Z : Matrix (Fin 2) (Fin 2) Fq) 1 1)⁻¹ • ·) htr
    rw [inv_smul_smul₀ htr_ne, smul_smul, mul_comm] at this
    exact this
  have hc2 : c * c = 1 := by
    have hdet := Z.prop
    rw [hZeq] at hdet
    simpa [Matrix.det_smul, Matrix.det_one, sq] using hdet
  rcases mul_self_eq_one_iff.1 hc2 with hc1 | hcm1
  · exact absurd (Subtype.ext (by rw [hZeq, hc1, one_smul]; rfl)) hne
  · rw [hZeq, hcm1, neg_smul, one_smul]

private lemma exists_hurwitz_conj_q8 {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq))
    (ι : QuaternionGroup 2 →* SpecialLinearGroup (Fin 2) Fq)
    (hinj : Function.Injective ι) :
    ∃ g : SpecialLinearGroup (Fin 2) Fq,
      ∀ x : QuaternionGroup 2, g * ι x * g⁻¹ = ι (q8C3Aut x) := by
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_card hodd
  have hzm1 : (ι (QuaternionGroup.a 2) : Matrix (Fin 2) (Fin 2) Fq) = -1 := by
    apply sl2_eq_neg_one_of_sq_eq_one_of_ne_one h2
    · rw [← map_mul, QuaternionGroup.a_mul_a]; exact map_one ι
    · intro h1
      exact (by decide : QuaternionGroup.a (2 : ZMod 4) ≠ 1) (hinj (h1.trans (map_one ι).symm))
  let I : Matrix (Fin 2) (Fin 2) Fq := (ι (QuaternionGroup.a 1)).1
  let J : Matrix (Fin 2) (Fin 2) Fq := (ι (QuaternionGroup.xa 0)).1
  let K : Matrix (Fin 2) (Fin 2) Fq := (ι (QuaternionGroup.xa 3)).1
  have hI2 : I * I = -1 := by
    change (ι (QuaternionGroup.a 1) * ι (QuaternionGroup.a 1)).1 = -1
    rw [← map_mul, QuaternionGroup.a_mul_a]; exact hzm1
  have hJ2 : J * J = -1 := by
    change (ι (QuaternionGroup.xa 0) * ι (QuaternionGroup.xa 0)).1 = -1
    rw [← map_mul, QuaternionGroup.xa_mul_xa]; simpa using hzm1
  have hK2 : K * K = -1 := by
    change (ι (QuaternionGroup.xa 3) * ι (QuaternionGroup.xa 3)).1 = -1
    rw [← map_mul, QuaternionGroup.xa_mul_xa]; simpa using hzm1
  have hIJ : I * J = K := by
    change (ι (QuaternionGroup.a 1) * ι (QuaternionGroup.xa 0)).1 = _
    rw [← map_mul, QuaternionGroup.a_mul_xa]; rfl
  have hJI : J * I = -K := by
    have hmul : J * I = (ι (QuaternionGroup.a 2) * ι (QuaternionGroup.xa 3)).1 := by
      change (ι (QuaternionGroup.xa 0) * ι (QuaternionGroup.a 1)).1 = _
      rw [← map_mul, ← map_mul, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
      congr 2
    rw [hmul]; change (ι (QuaternionGroup.a 2)).1 * K = -K; rw [hzm1, neg_one_mul]
  have hJK : J * K = I := by
    change (ι (QuaternionGroup.xa 0) * ι (QuaternionGroup.xa 3)).1 = _
    rw [← map_mul, QuaternionGroup.xa_mul_xa]; rfl
  have hKJ : K * J = -I := by
    have hmul : K * J = (ι (QuaternionGroup.a 2) * ι (QuaternionGroup.a 1)).1 := by
      change (ι (QuaternionGroup.xa 3) * ι (QuaternionGroup.xa 0)).1 = _
      rw [← map_mul, ← map_mul, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
      congr 2
    rw [hmul]; change (ι (QuaternionGroup.a 2)).1 * I = -I; rw [hzm1, neg_one_mul]
  have hKI : K * I = J := by
    change (ι (QuaternionGroup.xa 3) * ι (QuaternionGroup.a 1)).1 = _
    rw [← map_mul, QuaternionGroup.xa_mul_a]; rfl
  have hIK : I * K = -J := by
    have hmul : I * K = (ι (QuaternionGroup.a 2) * ι (QuaternionGroup.xa 0)).1 := by
      change (ι (QuaternionGroup.a 1) * ι (QuaternionGroup.xa 3)).1 = _
      rw [← map_mul, ← map_mul, QuaternionGroup.a_mul_xa, QuaternionGroup.a_mul_xa]
      congr 2
    rw [hmul]; change (ι (QuaternionGroup.a 2)).1 * J = -J; rw [hzm1, neg_one_mul]
  have htr_zero : ∀ A : SpecialLinearGroup (Fin 2) Fq,
      (A : Matrix (Fin 2) (Fin 2) Fq) * (A : Matrix (Fin 2) (Fin 2) Fq) = -1 →
        (A : Matrix (Fin 2) (Fin 2) Fq) 0 0 + (A : Matrix (Fin 2) (Fin 2) Fq) 1 1 = 0 := by
    intro A hA2
    have hch := matrix_fin2_cayley (A : Matrix (Fin 2) (Fin 2) Fq)
    rw [hA2, A.prop, one_smul] at hch
    have h0 : ((A : Matrix (Fin 2) (Fin 2) Fq) 0 0 + (A : Matrix (Fin 2) (Fin 2) Fq) 1 1) •
        (A : Matrix (Fin 2) (Fin 2) Fq) = 0 := by
      have := congrArg (· + (1 : Matrix (Fin 2) (Fin 2) Fq)) hch.symm
      simpa [sub_add_cancel] using this
    by_contra hne
    have hA0 : (A : Matrix (Fin 2) (Fin 2) Fq) = 0 := by
      have := congrArg (((A : Matrix (Fin 2) (Fin 2) Fq) 0 0 +
        (A : Matrix (Fin 2) (Fin 2) Fq) 1 1)⁻¹ • ·) h0
      rwa [inv_smul_smul₀ hne, smul_zero] at this
    have hdet := A.prop; rw [hA0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  have htrI : I 0 0 + I 1 1 = 0 := htr_zero _ hI2
  have htrJ : J 0 0 + J 1 1 = 0 := htr_zero _ hJ2
  have htrK : K 0 0 + K 1 1 = 0 := htr_zero _ hK2
  let Gmat : Matrix (Fin 2) (Fin 2) Fq := (2 : Fq)⁻¹ • (1 + I + J + K)
  have hGtr : Gmat 0 0 + Gmat 1 1 = 1 := by
    simp only [Gmat, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
    have hsum : (1 + I 0 0 + J 0 0 + K 0 0) + (1 + I 1 1 + J 1 1 + K 1 1) = 2 := by
      calc _ = (1 + 1) + (I 0 0 + I 1 1) + (J 0 0 + J 1 1) + (K 0 0 + K 1 1) := by ring
        _ = 2 := by rw [htrI, htrJ, htrK]; ring
    rw [← mul_add, hsum, inv_mul_cancel₀ h2]
  have hGsq : Gmat * Gmat = Gmat - 1 := by
    have hS2 : (1 + I + J + K) * (1 + I + J + K) =
        (2 : Fq) • (1 + I + J + K) - (4 : Fq) • 1 := by
      simp only [add_mul, mul_add, one_mul, mul_one, hI2, hJ2, hK2, hIJ, hJI, hJK, hKJ, hKI, hIK]
      have h4 : (4 : Fq) • (1 : Matrix (Fin 2) (Fin 2) Fq) = 1 + 1 + 1 + 1 := by
        rw [show (4 : Fq) = 1 + 1 + 1 + 1 by ring]; simp [add_smul]
      rw [two_smul, h4]; abel
    calc Gmat * Gmat = ((2 : Fq)⁻¹ * (2 : Fq)⁻¹) • ((1 + I + J + K) * (1 + I + J + K)) := by
            simp only [Gmat, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ((2 : Fq)⁻¹ * (2 : Fq)⁻¹) • ((2 : Fq) • (1 + I + J + K) - (4 : Fq) • 1) := by rw [hS2]
      _ = Gmat - 1 := by
            rw [smul_sub, smul_smul, smul_smul]
            have h1 : (2 : Fq)⁻¹ * (2 : Fq)⁻¹ * (2 : Fq) = (2 : Fq)⁻¹ := by field_simp
            have h2' : (2 : Fq)⁻¹ * (2 : Fq)⁻¹ * (4 : Fq) = 1 := by
              have h4' : (4 : Fq) = 2 * 2 := by ring
              rw [h4']; field_simp
            rw [h1, h2', one_smul]
  have hGdet : Gmat.det = 1 := by
    have hch := matrix_fin2_cayley Gmat
    rw [hGsq, hGtr, one_smul] at hch
    have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Fq ↦ A 0 0) hch
    simp at h1; exact h1.symm
  let g : SpecialLinearGroup (Fin 2) Fq := ⟨Gmat, hGdet⟩
  have hGI : Gmat * I = J * Gmat := by
    simp only [Gmat, smul_mul_assoc, mul_smul_comm]
    congr 1
    simp only [add_mul, mul_add, one_mul, mul_one, hI2, hJ2, hJI, hKI, hJK]
    abel
  have hGJ : Gmat * J = K * Gmat := by
    simp only [Gmat, smul_mul_assoc, mul_smul_comm]
    congr 1
    simp only [add_mul, mul_add, one_mul, mul_one, hJ2, hK2, hIJ, hKJ, hKI]
    abel
  have hgI : g * ι (QuaternionGroup.a 1) * g⁻¹ = ι (QuaternionGroup.xa 0) :=
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext hGI)
  have hgJ : g * ι (QuaternionGroup.xa 0) * g⁻¹ = ι (QuaternionGroup.xa 3) :=
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext hGJ)
  refine ⟨g, fun x ↦ ?_⟩
  have hmul : ∀ u v : QuaternionGroup 2,
      g * ι u * g⁻¹ = ι (q8C3Aut u) → g * ι v * g⁻¹ = ι (q8C3Aut v) →
        g * ι (u * v) * g⁻¹ = ι (q8C3Aut (u * v)) := fun u v hu hv ↦ by
    rw [map_mul, map_mul, map_mul, ← hu, ← hv]; group
  have ha0 : g * ι (QuaternionGroup.a 0) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.a 0)) := by
    have h1 : QuaternionGroup.a (0 : ZMod 4) = (1 : QuaternionGroup 2) := rfl
    rw [h1, map_one, map_one, map_one]; group
  have ha1 : g * ι (QuaternionGroup.a 1) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.a 1)) := by
    rw [q8C3Aut_a_one]; exact hgI
  have ha2 : g * ι (QuaternionGroup.a 2) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.a 2)) :=
    hmul (QuaternionGroup.a 1) (QuaternionGroup.a 1) ha1 ha1
  have ha3 : g * ι (QuaternionGroup.a 3) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.a 3)) :=
    hmul (QuaternionGroup.a 2) (QuaternionGroup.a 1) ha2 ha1
  have hxa0 : g * ι (QuaternionGroup.xa 0) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.xa 0)) := by
    rw [q8C3Aut_xa_zero]; exact hgJ
  have hxa1 : g * ι (QuaternionGroup.xa 1) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.xa 1)) :=
    hmul (QuaternionGroup.xa 0) (QuaternionGroup.a 1) hxa0 ha1
  have hxa2 : g * ι (QuaternionGroup.xa 2) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.xa 2)) :=
    hmul (QuaternionGroup.xa 0) (QuaternionGroup.a 2) hxa0 ha2
  have hxa3 : g * ι (QuaternionGroup.xa 3) * g⁻¹ = ι (q8C3Aut (QuaternionGroup.xa 3)) :=
    hmul (QuaternionGroup.xa 0) (QuaternionGroup.a 3) hxa0 ha3
  cases x with
  | a i => fin_cases i <;> assumption
  | xa i => fin_cases i <;> assumption

private lemma exists_orderOf_eq_of_isCyclic_dvd {G : Type} [Group G] [Finite G] [IsCyclic G]
    {d : ℕ} (hd : 0 < d) (hdvd : d ∣ Nat.card G) : ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  refine ⟨g ^ (Nat.card G / d), ?_⟩
  have hq : 0 < Nat.card G / d := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) hd
  rw [orderOf_pow' g hq.ne', hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
  exact Nat.div_div_self hdvd (Nat.card_pos (α := G)).ne'

private lemma exists_add_sq_eq {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) (c : Fq) : ∃ a b : Fq, a ^ 2 + b ^ 2 = c := by
  classical
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_card hodd
  let S : Finset Fq := Finset.univ.image (fun x : Fq ↦ x ^ 2)
  let T : Finset Fq := Finset.univ.image (fun y : Fq ↦ c - y ^ 2)
  have hcardS : Fintype.card Fq < 2 * S.card := by
    have hfib : ∀ s ∈ S, (Finset.univ.filter fun x : Fq ↦ x ^ 2 = s).card ≤ 2 := fun s _ ↦ by
      by_cases hs : ∃ x₀ : Fq, x₀ ^ 2 = s
      · obtain ⟨x₀, rfl⟩ := hs
        have hsub : (Finset.univ.filter fun x : Fq ↦ x ^ 2 = x₀ ^ 2) ⊆
            ({x₀, -x₀} : Finset Fq) := by
          intro x hx; rw [Finset.mem_filter] at hx
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx.2 with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hx ↦ hs ⟨x, hx⟩)]; omega
    have h0 : (Finset.univ.filter fun x : Fq ↦ x ^ 2 = 0).card = 1 := by
      have heq : (Finset.univ.filter fun x : Fq ↦ x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    have h0mem : (0 : Fq) ∈ S := Finset.mem_image.2 ⟨(0 : Fq), Finset.mem_univ _, by simp⟩
    have hsum : Fintype.card Fq =
        ∑ s ∈ S, (Finset.univ.filter fun x : Fq ↦ x ^ 2 = s).card := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_image (fun x : Fq ↦ x ^ 2) Finset.univ]
    rw [hsum, ← Finset.add_sum_erase _ _ h0mem, h0]
    have hle : ∑ s ∈ S.erase 0, (Finset.univ.filter fun x : Fq ↦ x ^ 2 = s).card ≤
        ∑ _s ∈ S.erase 0, 2 :=
      Finset.sum_le_sum fun s hs ↦ hfib s (Finset.mem_of_mem_erase hs)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hle
    have hSpos : 1 ≤ S.card := Finset.card_pos.2 ⟨0, h0mem⟩
    omega
  have hcardT : T.card = S.card := by
    have hT : T = S.image (fun z ↦ c - z) := by rw [Finset.image_image]; rfl
    rw [hT, Finset.card_image_of_injective _ (fun x y h ↦ by linear_combination -h)]
  have hnonempty : (S ∩ T).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hu : (S ∪ T).card = S.card + T.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hempty)
    have hle : (S ∪ T).card ≤ Fintype.card Fq := Finset.card_le_univ _
    omega
  obtain ⟨z, hz⟩ := hnonempty
  rw [Finset.mem_inter] at hz
  obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hz.1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hz.2
  exact ⟨a, b, by rw [ha, ← hb]; ring⟩

private lemma not_isSquare_neg_one_of_mod_four_eq_three {Fq : Type} [Field Fq] [Fintype Fq]
    (h3 : Fintype.card Fq % 4 = 3) (a : Fq) : a ^ 2 ≠ -1 := by
  classical
  intro ha
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_card ⟨Fintype.card Fq / 2, by omega⟩
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at ha
    exact zero_ne_one (neg_eq_zero.1 ha.symm).symm
  let u : Fqˣ := Units.mk0 a ha0
  have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using ha)
  have hu4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2]; simp
  have hord : orderOf u = 4 := by
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hne1 : orderOf u ≠ 1 := fun h1 ↦ by
      have : u = 1 := orderOf_eq_one_iff.1 h1
      rw [this, one_pow] at hu2
      have h1m1 : (1 : Fq) = -1 := congrArg Units.val hu2
      exact h2 (by linear_combination h1m1)
    have hne2 : orderOf u ≠ 2 := fun h2' ↦ by
      have : u ^ 2 = 1 := by rw [← h2', pow_orderOf_eq_one]
      rw [hu2] at this
      have h1m1 : (-1 : Fq) = 1 := congrArg Units.val this
      exact h2 (by linear_combination -h1m1)
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < orderOf u := orderOf_pos u
    interval_cases h : orderOf u <;> simp_all
  have hdvd_card : orderOf u ∣ Fintype.card Fqˣ := orderOf_dvd_card
  rw [hord, Fintype.card_units] at hdvd_card
  omega

private lemma isCyclic_of_embed_domain {G R : Type} [CommGroup G] [Finite G]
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

private lemma exists_quaternion_gens_mod3 {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) (hq3 : Fintype.card Fq % 4 = 3)
    (m : ℕ) [NeZero m] (hdvd_qp : 2 * (2 * m) ∣ Fintype.card Fq + 1) :
    ∃ X Y : SpecialLinearGroup (Fin 2) Fq,
      orderOf X = 2 * (2 * m) ∧ Y * Y = X ^ (2 * m) ∧
      Y * X * Y⁻¹ = X⁻¹ ∧ ∀ r : ℕ, X ^ r ≠ Y := by
  classical
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_card hodd
  let q := Fintype.card Fq
  have hq2 : 3 ≤ q := by
    have := Fintype.one_lt_card (α := Fq); rcases hodd with ⟨t, ht⟩; omega
  let mkM : Fq → Fq → Matrix (Fin 2) (Fin 2) Fq := fun x y ↦ !![x, -y; y, x]
  have hMmul : ∀ x₁ y₁ x₂ y₂ : Fq,
      mkM x₁ y₁ * mkM x₂ y₂ = mkM (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by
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
      exact not_isSquare_neg_one_of_mod_four_eq_three hq3 (x * y⁻¹) hsq
  let Ksub : Subgroup (GL (Fin 2) Fq) :=
    { carrier := {A | ∃ x y : Fq, (A : Matrix (Fin 2) (Fin 2) Fq) = mkM x y}
      one_mem' := ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]⟩
      mul_mem' := fun {A B} ⟨x₁, y₁, hA⟩ ⟨x₂, y₂, hB⟩ ↦
        ⟨x₁ * x₂ - y₁ * y₂, x₁ * y₂ + y₁ * x₂, by
          change (A : Matrix (Fin 2) (Fin 2) Fq) * B = _; rw [hA, hB, hMmul]⟩
      inv_mem' := fun {A} ⟨x, y, hA⟩ ↦ by
        have hd : x ^ 2 + y ^ 2 ≠ 0 := by
          rw [← hMdet, ← hA]; exact A.det.ne_zero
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
  have hKcomm : ∀ A B : Ksub, A * B = B * A := fun ⟨A, x₁, y₁, hA⟩ ⟨B, x₂, y₂, hB⟩ ↦ by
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
        right_inv := fun ⟨⟨x, y⟩, hne⟩ ↦ by
          apply Subtype.ext; simp [mkM] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_prod, Fintype.card_subtype_eq, sq]
  let detK : Ksub →* Fqˣ := Matrix.GeneralLinearGroup.det.comp Ksub.subtype
  have hdetK_surj : Function.Surjective detK := fun u ↦ by
    obtain ⟨x, y, hxy⟩ := exists_add_sq_eq hodd (u : Fq)
    have hd : (mkM x y).det ≠ 0 := by rw [hMdet, hxy]; exact u.ne_zero
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (mkM x y) hd, x, y, rfl⟩, ?_⟩
    apply Units.ext; change (mkM x y).det = u; rw [hMdet, hxy]
  have hScard : Nat.card detK.ker = q + 1 := by
    have hmul := Subgroup.card_mul_index detK.ker
    have hidx : detK.ker.index = Nat.card Fqˣ := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detK hdetK_surj).toEquiv
    rw [hidx, hKcard, Nat.card_eq_fintype_card (α := Fqˣ), Fintype.card_units] at hmul
    have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hScyclic : IsCyclic detK.ker := by
    let cgS : CommGroup detK.ker :=
      { (inferInstance : Group detK.ker) with
        mul_comm := fun a b ↦ Subtype.ext (hKcomm a.1 b.1) }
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
          change A * B = B * A; rw [hA, hB, hMmul, hMmul]; congr 1 <;> ring) }
    have hKnt : Nontrivial Kring := ⟨⟨1, 0, fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0) (congrArg Subtype.val h)
      simp at h00⟩⟩
    have hKnzd : @NoZeroDivisors Kring R_K.toMul R_K.toZero :=
      ⟨fun {a b} hab ↦ by
        obtain ⟨x₁, y₁, ha⟩ := a.2; obtain ⟨x₂, y₂, hb⟩ := b.2
        have hd : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) = 0 := by
          have h0 : (a.1 * b.1).det = 0 := by
            have : a.1 * b.1 = 0 := congrArg Subtype.val hab
            rw [this, Matrix.det_zero]
          rwa [Matrix.det_mul, ha, hb, hMdet, hMdet] at h0
        rcases mul_eq_zero.1 hd with h | h
        · left; obtain ⟨hx, hy⟩ := hMsum0 x₁ y₁ h
          exact Subtype.ext (by
            rw [ha, hx, hy]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM])
        · right; obtain ⟨hx, hy⟩ := hMsum0 x₂ y₂ h
          exact Subtype.ext (by
            rw [hb, hx, hy]; ext i j; fin_cases i <;> fin_cases j <;> simp [mkM])⟩
    have hKdom : @IsDomain Kring R_K.toSemiring :=
      @NoZeroDivisors.to_isDomain Kring R_K.toRing hKnt hKnzd
    let emb : detK.ker →* @Units Kring R_K.toMonoid :=
      { toFun := fun A ↦
          Units.mkOfMulEqOne ⟨(A.1.1 : Matrix (Fin 2) (Fin 2) Fq), A.1.2⟩
            ⟨((A.1.1⁻¹ : GL (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq), Ksub.inv_mem A.1.2⟩
            (Subtype.ext A.1.1.mul_inv)
        map_one' := Units.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Units.ext (Subtype.ext rfl) }
    have hemb_inj : Function.Injective emb := fun A B h ↦
      Subtype.ext (Subtype.ext (Units.ext (congrArg (fun u : Kringˣ ↦ u.1.1) h)))
    exact @isCyclic_of_embed_domain detK.ker Kring cgS inferInstance R_K hKdom
      inferInstance emb hemb_inj
  have hdvd_S : 2 * (2 * m) ∣ Nat.card detK.ker := by rwa [hScard]
  have hmpos : 0 < m := NeZero.pos m
  obtain ⟨X0, hX0⟩ := exists_orderOf_eq_of_isCyclic_dvd (G := detK.ker) (by omega) hdvd_S
  let toSL : detK.ker →* SpecialLinearGroup (Fin 2) Fq :=
    { toFun := fun u ↦ ⟨(u.1.1 : Matrix (Fin 2) (Fin 2) Fq), congrArg Units.val u.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have htoSL_inj : Function.Injective toSL := fun a b h ↦
    Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))
  let X : SpecialLinearGroup (Fin 2) Fq := toSL X0
  have hXord : orderOf X = 2 * (2 * m) := (orderOf_injective toSL htoSL_inj X0).trans hX0
  have hXm1 :
      ((X ^ (2 * m) : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) = -1 := by
    apply sl2_eq_neg_one_of_sq_eq_one_of_ne_one h2
    · rw [← pow_add, show 2 * m + 2 * m = 2 * (2 * m) by ring, ← hXord, pow_orderOf_eq_one]
    · intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hXord] at hdvd
      have h2m_pos : 0 < 2 * m := Nat.mul_pos (by decide) hmpos
      have hle := Nat.le_of_dvd h2m_pos hdvd
      have hlt : 2 * m < 2 * (2 * m) := by omega
      exact Nat.not_le.2 hlt hle
  obtain ⟨u, v, huv⟩ := exists_add_sq_eq hodd (-1 : Fq)
  let Y : SpecialLinearGroup (Fin 2) Fq :=
    ⟨!![u, v; v, -u], by simp [Matrix.det_fin_two]; linear_combination -huv⟩
  have hY2 : Y * Y = X ^ (2 * m) := by
    apply Subtype.ext
    change Y.1 * Y.1 = ((X ^ (2 * m) : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq)
    rw [hXm1]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two, ← sq, huv]
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Y, Matrix.mul_apply, Fin.sum_univ_two, ← sq]; linear_combination huv
  obtain ⟨x₀, y₀, hX0mat⟩ := X0.1.2
  have hXinv : ((X⁻¹ : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) =
      mkM x₀ (-y₀) := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    have hXmat : X.1 = mkM x₀ y₀ := hX0mat
    rw [hXmat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkM]
  have hYXY : Y * X * Y⁻¹ = X⁻¹ := by
    apply mul_inv_eq_iff_eq_mul.2; apply Subtype.ext
    change Y.1 * (X0.1.1 : Matrix (Fin 2) (Fin 2) Fq) =
      ((X⁻¹ : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) * Y.1
    rw [hX0mat, hXinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, mkM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdisj : ∀ r : ℕ, X ^ r ≠ Y := fun r h ↦ by
    have hmem : (X0 ^ r).1.1 ∈ Ksub := (X0 ^ r).1.2
    obtain ⟨xr, yr, hXr⟩ := hmem
    have heq : mkM xr yr = Y.1 := by
      have hpow : toSL (X0 ^ r) = Y := by rwa [map_pow]
      exact hXr.symm.trans (congrArg Subtype.val hpow)
    have h00 : xr = u := by
      simpa [mkM, Y] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0) heq
    have h11 : xr = -u := by
      simpa [mkM, Y] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 1 1) heq
    have h01 : -yr = v := by
      simpa [mkM, Y] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 1) heq
    have h10 : yr = v := by
      simpa [mkM, Y] using congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 1 0) heq
    have hu0 : u = 0 := by
      have : (2 : Fq) * u = 0 := by linear_combination h11 - h00
      exact (mul_eq_zero.1 this).resolve_left h2
    have hv0 : v = 0 := by
      have : (2 : Fq) * v = 0 := by linear_combination -(h10 + h01)
      exact (mul_eq_zero.1 this).resolve_left h2
    rw [hu0, hv0] at huv; simp at huv
  exact ⟨X, Y, hXord, hY2, hYXY, hdisj⟩

private lemma exists_quaternion_embed_sl2 {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) :
    ∃ (m : ℕ) (_ : NeZero m) (ι : QuaternionGroup (2 * m) →* SpecialLinearGroup (Fin 2) Fq),
      Function.Injective ι ∧
      Nat.card (QuaternionGroup (2 * m)) =
        2 ^ (Nat.card (SpecialLinearGroup (Fin 2) Fq)).factorization 2 := by
  classical
  have h2 : (2 : Fq) ≠ 0 := two_ne_zero_of_odd_card hodd
  let q := Fintype.card Fq
  have hq2 : 3 ≤ q := by
    have := Fintype.one_lt_card (α := Fq); rcases hodd with ⟨t, ht⟩; omega
  have hq2ge : 9 ≤ q ^ 2 := by nlinarith
  have hq2pos : 0 < q ^ 2 - 1 := by omega
  have hcardSL : Nat.card (SpecialLinearGroup (Fin 2) Fq) = q * (q ^ 2 - 1) := by
    rw [Matrix.card_SL_field (𝔽 := Fq) (n := 2), Fin.prod_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    change ((q ^ 2 - 1) * (q ^ 2 - q)) / (q - 1) = q * (q ^ 2 - 1)
    have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = (q * (q ^ 2 - 1)) * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith, show q ≤ q ^ 2 by nlinarith]
      ring
    rw [hfac, Nat.mul_div_cancel _ (by omega)]
  have h8 : 8 ∣ q ^ 2 - 1 := by
    rcases hodd with ⟨t, ht⟩
    refine ⟨t * (t + 1) / 2, ?_⟩
    have hev : Even (t * (t + 1)) := Nat.even_mul_succ_self t
    obtain ⟨s, hs⟩ := hev
    have hq2' : q ^ 2 - 1 = 4 * (t * (t + 1)) := by
      zify [show 1 ≤ q ^ 2 by nlinarith]
      change (Fintype.card Fq : ℤ) ^ 2 - 1 = _
      rw [ht]; push_cast; ring
    omega
  have hq_odd : ¬ 2 ∣ q := by rcases hodd with ⟨t, ht⟩; omega
  have hfacSL : (Nat.card (SpecialLinearGroup (Fin 2) Fq)).factorization 2 =
      (q ^ 2 - 1).factorization 2 := by
    rw [hcardSL, Nat.factorization_mul (by omega) hq2pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_odd, zero_add]
  have h3le : 3 ≤ (q ^ 2 - 1).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq2pos.ne').1
      (show 2 ^ 3 ∣ q ^ 2 - 1 from h8)
  let a := (q ^ 2 - 1).factorization 2 - 1
  have ha2 : 2 ≤ a := by omega
  let m := 2 ^ (a - 2)
  have _ : NeZero m := ⟨(pow_pos (by omega : 0 < 2) (a - 2)).ne'⟩
  have h8m : 8 * m = 2 ^ (Nat.card (SpecialLinearGroup (Fin 2) Fq)).factorization 2 := by
    rw [hfacSL]; change 2 ^ 3 * 2 ^ (a - 2) = _; rw [← pow_add]; congr 1; omega
  have hcardQ : Nat.card (QuaternionGroup (2 * m)) =
      2 ^ (Nat.card (SpecialLinearGroup (Fin 2) Fq)).factorization 2 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, ← h8m]; ring
  have h4m : 2 * (2 * m) = 2 ^ a := by
    change 2 * (2 * 2 ^ (a - 2)) = _; rw [← mul_assoc, show 2 * 2 = 2 ^ 2 by rfl, ← pow_add]
    congr 1; omega
  have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by rcases hodd with ⟨t, ht⟩; omega
  have hbuild : ∀ (X Y : SpecialLinearGroup (Fin 2) Fq),
      orderOf X = 2 * (2 * m) → Y * Y = X ^ (2 * m) →
      Y * X * Y⁻¹ = X⁻¹ → (∀ r : ℕ, X ^ r ≠ Y) →
      ∃ ι : QuaternionGroup (2 * m) →* SpecialLinearGroup (Fin 2) Fq,
        Function.Injective ι := by
    intro X Y hordX hY2 hYXY hdisj
    have hXord : X ^ (2 * (2 * m)) = 1 := by rw [← hordX, pow_orderOf_eq_one]
    have hXp : ∀ i j : ZMod (2 * (2 * m)),
        X ^ i.val * X ^ j.val = X ^ (i + j).val := fun i j ↦ by
      rw [← pow_add, ZMod.val_add]
      have hdiv := Nat.div_add_mod (i.val + j.val) (2 * (2 * m))
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hXord, one_pow, one_mul]
    have hXneg : ∀ i : ZMod (2 * (2 * m)), X ^ (-i).val = (X ^ i.val)⁻¹ := fun i ↦ by
      apply eq_inv_of_mul_eq_one_left
      rw [hXp, neg_add_cancel, ZMod.val_zero, pow_zero]
    have hYpow : ∀ i : ZMod (2 * (2 * m)), X ^ i.val * Y = Y * X ^ (-i).val := fun i ↦ by
      rw [hXneg]
      have hstep : Y⁻¹ * X * Y = X⁻¹ := by
        have h1 : X = Y⁻¹ * X⁻¹ * Y := by
          calc X = Y⁻¹ * (Y * X * Y⁻¹) * Y := by group
            _ = Y⁻¹ * X⁻¹ * Y := by rw [hYXY]
        have h2' := congrArg Inv.inv h1
        simpa [_root_.mul_inv_rev, mul_assoc] using h2'.symm
      have h1 : Y⁻¹ * X ^ i.val * Y = (X ^ i.val)⁻¹ := by
        have hconj_n : ∀ n : ℕ, Y⁻¹ * X ^ n * Y = (Y⁻¹ * X * Y) ^ n := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            calc Y⁻¹ * X ^ (n + 1) * Y
                = (Y⁻¹ * X ^ n * Y) * (Y⁻¹ * X * Y) := by rw [pow_succ]; group
              _ = (Y⁻¹ * X * Y) ^ (n + 1) := by rw [ih, pow_succ]
        rw [hconj_n, hstep, inv_pow]
      calc X ^ i.val * Y = Y * (Y⁻¹ * X ^ i.val * Y) := by group
        _ = Y * (X ^ i.val)⁻¹ := by rw [h1]
    have hY2_cast : Y * Y = X ^ (((2 * m : ℕ) : ZMod (2 * (2 * m)))).val := by
      have hmpos : 0 < m := NeZero.pos m
      have hval : ((2 * m : ℕ) : ZMod (2 * (2 * m))).val = 2 * m :=
        ZMod.val_natCast_of_lt (by omega)
      rw [hval]; exact hY2
    let ι : QuaternionGroup (2 * m) →* SpecialLinearGroup (Fin 2) Fq :=
      { toFun := fun g ↦ match g with
          | QuaternionGroup.a i => X ^ i.val
          | QuaternionGroup.xa i => Y * X ^ i.val
        map_one' := by change X ^ (0 : ZMod (2 * (2 * m))).val = 1; simp
        map_mul' := fun g₁ g₂ ↦ by
          cases g₁ with
          | a i =>
            cases g₂ with
            | a j =>
              change X ^ (i + j).val = X ^ i.val * X ^ j.val
              exact (hXp i j).symm
            | xa j =>
              change Y * X ^ (j - i).val = X ^ i.val * (Y * X ^ j.val)
              calc Y * X ^ (j - i).val
                  = Y * X ^ (-i + j).val := by congr 2; ring_nf
                _ = Y * (X ^ (-i).val * X ^ j.val) := by rw [← hXp]
                _ = (Y * X ^ (-i).val) * X ^ j.val := (mul_assoc _ _ _).symm
                _ = (X ^ i.val * Y) * X ^ j.val := by rw [hYpow i]
                _ = X ^ i.val * (Y * X ^ j.val) := mul_assoc _ _ _
          | xa i =>
            cases g₂ with
            | a j =>
              change Y * X ^ (i + j).val = (Y * X ^ i.val) * X ^ j.val
              rw [mul_assoc, hXp]
            | xa j =>
              change X ^ (((2 * m : ℕ) : ZMod (2 * (2 * m))) + j - i).val =
                (Y * X ^ i.val) * (Y * X ^ j.val)
              calc X ^ (((2 * m : ℕ) : ZMod (2 * (2 * m))) + j - i).val
                  = X ^ ((2 * m : ℕ) : ZMod (2 * (2 * m))).val * X ^ (-i).val * X ^ j.val := by
                      rw [hXp, hXp]; congr 2; ring
                _ = (Y * Y) * X ^ (-i).val * X ^ j.val := by rw [← hY2_cast]
                _ = (Y * (X ^ i.val * Y)) * X ^ j.val := by rw [hYpow i]; group
                _ = (Y * X ^ i.val) * (Y * X ^ j.val) := by group }
    have hinj : Function.Injective ι := by
      have hmpos : 0 < m := NeZero.pos m
      have _ : NeZero (2 * (2 * m)) := ⟨by omega⟩
      have hXinj : ∀ i j : ZMod (2 * (2 * m)), X ^ i.val = X ^ j.val → i = j := fun i j h ↦ by
        have hdiff : X ^ (i - j).val = 1 := by
          rw [sub_eq_add_neg, ← hXp, hXneg, h, mul_inv_cancel]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hordX] at hdvd
        have hlt := (i - j).val_lt
        have hz : (i - j).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact sub_eq_zero.1 ((ZMod.val_eq_zero (i - j)).1 hz)
      intro g₁ g₂ h
      cases g₁ with
      | a i =>
        cases g₂ with
        | a j => exact congrArg QuaternionGroup.a (hXinj i j h)
        | xa j =>
          change X ^ i.val = Y * X ^ j.val at h
          have h' : X ^ (i - j).val = Y := by
            rw [sub_eq_add_neg, ← hXp, hXneg]; exact mul_inv_eq_iff_eq_mul.2 h
          exact absurd h' (hdisj _)
      | xa i =>
        cases g₂ with
        | a j =>
          change Y * X ^ i.val = X ^ j.val at h
          have h' : X ^ (j - i).val = Y := by
            rw [sub_eq_add_neg, ← hXp, hXneg]; exact mul_inv_eq_iff_eq_mul.2 h.symm
          exact absurd h' (hdisj _)
        | xa j => exact congrArg QuaternionGroup.xa (hXinj i j (mul_left_cancel h))
    exact ⟨ι, hinj⟩
  rcases hqmod with hq1 | hq3
  · have hqp2 : (q + 1).factorization 2 = 1 := by
      have hd1 : 2 ^ 1 ∣ q + 1 := by omega
      have hnd2 : ¬ 2 ^ 2 ∣ q + 1 := by omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
      have hlt : ¬ 2 ≤ (q + 1).factorization 2 := fun h ↦
        hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
      omega
    have hfacm : (q - 1).factorization 2 = a := by
      have hmul : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have h := Nat.factorization_mul (show q - 1 ≠ 0 by omega) (show q + 1 ≠ 0 by omega)
      have h2' := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
      rw [← hmul, Finsupp.add_apply, hqp2] at h2'; omega
    have hdvd_qm1 : 2 * (2 * m) ∣ Nat.card Fqˣ := by
      rw [h4m, Nat.card_eq_fintype_card, Fintype.card_units, ← hfacm]
      exact Nat.ordProj_dvd (q - 1) 2
    have hmpos : 0 < m := NeZero.pos m
    obtain ⟨ζ, hζ⟩ := exists_orderOf_eq_of_isCyclic_dvd (G := Fqˣ) (by omega) hdvd_qm1
    have hζm : ζ ^ (2 * m) = -1 := by
      have hsq : (ζ ^ (2 * m)) ^ 2 = 1 := by
        rw [← pow_mul, show 2 * m * 2 = 2 * (2 * m) by ring, ← hζ, pow_orderOf_eq_one]
      rcases mul_self_eq_one_iff.1 (by simpa [sq] using congrArg Units.val hsq) with h1 | hm1
      · exfalso
        have hpow1 : ζ ^ (2 * m) = 1 := Units.ext h1
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [hζ] at hdvd; have := NeZero.pos m
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      · exact Units.ext hm1
    let X : SpecialLinearGroup (Fin 2) Fq :=
      ⟨!![(ζ : Fq), 0; 0, (ζ⁻¹ : Fq)], by simp [Matrix.det_fin_two]⟩
    let Y : SpecialLinearGroup (Fin 2) Fq := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    have hXpow : ∀ r : ℕ,
        ((X ^ r : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) =
          !![(ζ : Fq) ^ r, 0; 0, (ζ⁻¹ : Fq) ^ r] := fun r ↦ by
      induction r with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ r ih =>
        change ((X ^ r : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) * X.1 = _
        rw [ih]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [X, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    have hordX : orderOf X = 2 * (2 * m) := by
      rw [← hζ]
      refine orderOf_eq_orderOf_iff.2 fun r ↦ ?_
      constructor
      · intro h
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 0 0)
          ((hXpow r).symm.trans (congrArg Subtype.val h))
        exact Units.ext (by simpa using h00)
      · intro h
        apply Subtype.ext; rw [hXpow r]
        have h1 : (ζ : Fq) ^ r = 1 := congrArg Units.val h
        ext i j; fin_cases i <;> fin_cases j <;> simp [h1, inv_pow]
    have hY2 : Y * Y = X ^ (2 * m) := by
      apply Subtype.ext
      change Y.1 * Y.1 = ((X ^ (2 * m) : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq)
      rw [hXpow (2 * m)]
      have h1 : (ζ : Fq) ^ (2 * m) = -1 := congrArg Units.val hζm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Matrix.mul_apply, Fin.sum_univ_two, h1, inv_pow]
    have hYXY : Y * X * Y⁻¹ = X⁻¹ := by
      apply mul_inv_eq_iff_eq_mul.2; apply Subtype.ext
      have hXinv : ((X⁻¹ : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) =
          !![(ζ⁻¹ : Fq), 0; 0, (ζ : Fq)] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp [X]
      change Y.1 * X.1 = ((X⁻¹ : SpecialLinearGroup (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq) * Y.1
      rw [hXinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
    have hdisj : ∀ r : ℕ, X ^ r ≠ Y := fun r h ↦ by
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Fq ↦ M 1 0)
        ((hXpow r).symm.trans (congrArg Subtype.val h))
      simp [Y] at h01
    obtain ⟨ι, hinj⟩ := hbuild X Y hordX hY2 hYXY hdisj
    exact ⟨m, inferInstance, ι, hinj, hcardQ⟩
  · have hqm2 : (q - 1).factorization 2 = 1 := by
      have hd1 : 2 ^ 1 ∣ q - 1 := by omega
      have hnd2 : ¬ 2 ^ 2 ∣ q - 1 := by omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 hd1
      have hlt : ¬ 2 ≤ (q - 1).factorization 2 := fun h ↦
        hnd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h)
      omega
    have hfacp : (q + 1).factorization 2 = a := by
      have hmul : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      have h := Nat.factorization_mul (show q - 1 ≠ 0 by omega) (show q + 1 ≠ 0 by omega)
      have h2' := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h
      rw [← hmul, Finsupp.add_apply, hqm2] at h2'; omega
    have hdvd_qp : 2 * (2 * m) ∣ q + 1 := by
      rw [h4m, ← hfacp]; exact Nat.ordProj_dvd (q + 1) 2
    obtain ⟨X, Y, hXord, hY2, hYXY, hdisj⟩ := exists_quaternion_gens_mod3 hodd hq3 m hdvd_qp
    obtain ⟨ι, hinj⟩ := hbuild X Y hXord hY2 hYXY hdisj
    exact ⟨m, inferInstance, ι, hinj, hcardQ⟩

private lemma finite_groupCohomology {G : Type} [Group G] [Finite G]
    (A : Rep (ZMod 2) G) [Finite A] (k : ℕ) :
    Module.Finite (ZMod 2) (groupCohomology A k) := by
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Finite ((inhomogeneousCochains A).X k) :=
    (inferInstance : Finite ((Fin k → G) → A))
  have _ : Module.Finite (ZMod 2) ((inhomogeneousCochains A).X k) := Module.Finite.of_finite
  have _ : Module.Finite (ZMod 2) ((inhomogeneousCochains A).cycles k) :=
    Module.Finite.of_injective ((inhomogeneousCochains A).iCycles k).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective ((inhomogeneousCochains A).homologyπ k).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- Sharp mod-`2` cohomology upper bound for `SL_2(𝔽_q)` (`q` odd):
`dim_{ZMod 2} H^k(SL_2(𝔽_q); ZMod 2) ≤ sl2ModTwoBetti k` (`0` for `k ≡ 1, 2 mod 4`, `≤ 1` for
`k ≡ 0, 3 mod 4`) (`\label{thm:sct-qmt-sl2}`). -/
theorem finrank_groupCohomology_sl2_le {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) (k : ℕ) :
    Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) k) ≤
        sl2ModTwoBetti k := by
  obtain ⟨m, hm, ι, hinj, hcardQ⟩ := exists_quaternion_embed_sl2 (Fq := Fq) hodd
  have _ : NeZero (2 * m) := ⟨(Nat.mul_pos (by omega) (NeZero.pos m)).ne'⟩
  have hcardR : Nat.card ι.range =
      2 ^ (Nat.card (SpecialLinearGroup (Fin 2) Fq)).factorization 2 := by
    rw [← hcardQ]
    exact Nat.card_congr (Equiv.ofBijective ι.rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
  let P : Sylow 2 (SpecialLinearGroup (Fin 2) Fq) := Sylow.ofCard ι.range hcardR
  have hP_inj : Function.Injective
      (groupCohomology.map (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype
        (𝟙 (Rep.res (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype
          (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)))) k) := by
    have h2grp : IsAddPGroup 2 (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) :=
      fun x ↦ ⟨1, by
        rw [pow_one]
        change (2 : ℕ) • (x : ZMod 2) = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2z, zero_smul]⟩
    exact TauCeti.groupCohomology.map_sylow_injective_of_isAddPGroup _ k 2 P h2grp
  let eP : QuaternionGroup (2 * m) ≃* (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)) :=
    MulEquiv.ofBijective (ι.rangeRestrict)
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hι_inj : Function.Injective (groupCohomology.map ι (trivResId ι) k) := by
    have hfac : ι = (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype.comp eP.toMonoidHom :=
      MonoidHom.ext fun _ ↦ rfl
    let φ₁ : Rep.res (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype
        (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) ⟶
        Rep.trivial (ZMod 2) (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)) (ZMod 2) :=
      𝟙 (Rep.res (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype
        (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)))
    let φ₂ : Rep.res eP.toMonoidHom
        (Rep.trivial (ZMod 2) (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)) (ZMod 2)) ⟶
        Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2) := trivResId eP.toMonoidHom
    have hcomp := groupCohomology.map_comp
      (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype eP.toMonoidHom φ₁ φ₂ k
    have hcg : groupCohomology.map ι (trivResId ι) k =
        groupCohomology.map ((P : Subgroup (SpecialLinearGroup (Fin 2) Fq)).subtype.comp
          eP.toMonoidHom) ((Rep.resFunctor eP.toMonoidHom).map φ₁ ≫ φ₂) k :=
      groupCohomology.map_congr hfac rfl k
    have heP_iso : Function.Injective (groupCohomology.map eP.toMonoidHom φ₂ k) := by
      let iso := groupCohomology.mapIso (A := Rep.trivial (ZMod 2)
          (P : Subgroup (SpecialLinearGroup (Fin 2) Fq)) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2))
        eP (LinearEquiv.refl (ZMod 2) (ZMod 2)) (fun _ ↦ rfl) k
      have heq : groupCohomology.map eP.toMonoidHom φ₂ k = iso.inv :=
        groupCohomology.map_congr rfl rfl k
      rw [heq]; exact iso.symm.toLinearEquiv.injective
    rw [hcg, hcomp]; exact heP_iso.comp hP_inj
  have hmod : (k % 4 = 0 ∨ k % 4 = 3) ∨ (k % 4 = 1 ∨ k % 4 = 2) := by omega
  rcases hmod with h03 | h12
  · have _ : Module.Finite (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (QuaternionGroup (2 * m)) (ZMod 2)) k) :=
      finite_groupCohomology _ k
    have hle := LinearMap.finrank_le_finrank_of_injective hι_inj
    rw [finrank_groupCohomology_quaternionGroup (2 * m) ⟨m, by omega⟩ k] at hle
    rcases h03 with h0 | h3
    · simpa [sl2ModTwoBetti, qRank_of_mod4_zero h0, h0] using hle
    · simpa [sl2ModTwoBetti, qRank_of_mod4_three h3, h3] using hle
  · have hkill : ∀ (j : QuaternionGroup 2 →* QuaternionGroup (2 * m)), Function.Injective j →
        ∀ z : groupCohomology (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) k,
          groupCohomology.map j (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k
            (groupCohomology.map ι (trivResId ι) k z) = 0 := fun j hj z ↦ by
      obtain ⟨g, hg⟩ := exists_hurwitz_conj_q8 hodd (ι.comp j) (hinj.comp hj)
      have hcomp := groupCohomology.map_comp ι j (trivResId ι)
        (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k
      have hfix := groupCohomology_map_comp_conj_eq (ι.comp j) q8C3Aut.toMonoidHom g hg k z
      have hfix' : groupCohomology.map q8C3Aut.toMonoidHom
          (𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))) k
          (groupCohomology.map (ι.comp j) (trivResId (ι.comp j)) k z) =
          groupCohomology.map (ι.comp j) (trivResId (ι.comp j)) k z := by
        have hcg := groupCohomology.map_congr
          (A := Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2))
          (f := q8C3Aut.toMonoidHom)
          (φ := 𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)))
          (ψ := trivResId q8C3Aut.toMonoidHom) rfl rfl k
        exact (congrArg (fun ψ ↦
          ψ (groupCohomology.map (ι.comp j) (trivResId (ι.comp j)) k z)) hcg).trans hfix
      have h0' := eq_zero_of_map_q8C3Aut_eq k h12 _ hfix'
      have hres : (Rep.resFunctor j).map (trivResId ι) ≫
          𝟙 (Rep.trivial (ZMod 2) (QuaternionGroup 2) (ZMod 2)) = trivResId (ι.comp j) := by
        apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
        apply LinearMap.ext; intro _; rfl
      rw [hres] at hcomp
      exact (congrArg (fun φ ↦ φ z) hcomp).symm.trans h0'
    have hzero : ∀ z : groupCohomology
        (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) k, z = 0 := fun z ↦ by
      apply hι_inj; rw [map_zero]
      exact eq_zero_of_map_q8Incl₀_and_q8Incl₁_eq_zero m k h12 _
        (hkill (q8Incl₀ m) (q8Incl₀_injective m) z)
        (hkill (q8Incl₁ m) (q8Incl₁_injective m) z)
    have _ : Subsingleton (groupCohomology
        (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2)) k) :=
      subsingleton_iff.2 fun a b ↦ (hzero a).trans (hzero b).symm
    rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _

/-! ### 3. Unified `Coind_{SL_2}^{G_2}` Two-SES Bound for `GL_2(𝔽_q)` (`q` Odd) -/

private lemma finrank_le_add_of_exact_moduleCat {S : ShortComplex (ModuleCat (ZMod 2))}
    (hS : S.Exact)
    [Module.Finite (ZMod 2) S.X₁] [Module.Finite (ZMod 2) S.X₂] [Module.Finite (ZMod 2) S.X₃] :
    Module.finrank (ZMod 2) S.X₂ ≤
      Module.finrank (ZMod 2) S.X₁ + Module.finrank (ZMod 2) S.X₃ := by
  have hker : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    S.moduleCat_exact_iff_range_eq_ker.1 hS
  have hrk2 := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have hrk1 := LinearMap.finrank_range_add_finrank_ker S.f.hom
  have hle3 : Module.finrank (ZMod 2) (LinearMap.range S.g.hom) ≤ Module.finrank (ZMod 2) S.X₃ :=
    Submodule.finrank_le _
  rw [← hker] at hrk2
  omega

private lemma finrank_groupCohomology_le_of_cyclic_quotient
    {G U : Type} [Group G] [Finite G] [CommGroup U] [Finite U] [IsCyclic U]
    (detG : G →* U) (hsurj : Function.Surjective detG)
    (hker : ∀ n : ℕ, Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) detG.ker (ZMod 2)) n) ≤ sl2ModTwoBetti n)
    (k : ℕ) :
    Module.finrank (ZMod 2) (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) k) ≤
      gl2ModTwoBetti k := by
  classical
  let S2 : Subgroup G := detG.ker
  let N := Nat.card U
  have hNpos : 0 < N := Nat.card_pos
  obtain ⟨u₀, hu₀⟩ := (inferInstance : IsCyclic U)
  have hord_u₀ : orderOf u₀ = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu₀]
  obtain ⟨g₀, hg₀⟩ := hsurj u₀
  have hcoset : ∀ x : G, ∃ r : ℕ, r < N ∧ ∃ s : S2, x = s.1 * g₀ ^ r := fun x ↦ by
    have hmem : detG x ∈ Subgroup.zpowers u₀ := hu₀ (detG x)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    let r := (m % (N : ℤ)).toNat
    have hr_lt : r < N := by
      have h1 := Int.emod_lt_of_pos m (Int.natCast_pos.2 hNpos)
      have h2 := Int.emod_nonneg m (Int.natCast_pos.2 hNpos).ne'
      omega
    have hr_eq : u₀ ^ r = detG x := by
      have h1 : u₀ ^ (r : ℤ) = u₀ ^ m := by
        rw [zpow_eq_zpow_iff_modEq, hord_u₀]
        have h2 := Int.emod_nonneg m (Int.natCast_pos.2 hNpos).ne'
        have : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg h2
        rw [this]; exact Int.mod_modEq m (N : ℤ)
      rw [← zpow_natCast, h1, hm]
    refine ⟨r, hr_lt, ⟨x * (g₀ ^ r)⁻¹, ?_⟩, by group⟩
    change detG (x * (g₀ ^ r)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hg₀, hr_eq, mul_inv_cancel]
  have hg₀N : g₀ ^ N ∈ S2 := by
    change detG (g₀ ^ N) = 1
    rw [map_pow, hg₀, ← hord_u₀, pow_orderOf_eq_one]
  let M : Rep (ZMod 2) G := Rep.coind S2.subtype (Rep.trivial (ZMod 2) S2 (ZMod 2))
  let trivG : Rep (ZMod 2) G := Rep.trivial (ZMod 2) G (ZMod 2)
  have hM_S2 : ∀ (f : M) (s : S2) (x : G), f.1 (s.1 * x) = f.1 x := fun f s x ↦ f.2 s x
  have hM_right_S2 : ∀ (f : M) (x : G) (s : S2), f.1 (x * s.1) = f.1 x := fun f x s ↦ by
    have hconj : x * s.1 * x⁻¹ ∈ S2 := by
      change detG (x * s.1 * x⁻¹) = 1
      rw [map_mul, map_mul, map_inv, s.2, mul_one, mul_inv_cancel]
    have heq : x * s.1 = (⟨x * s.1 * x⁻¹, hconj⟩ : S2).1 * x := by group
    rw [heq]; exact hM_S2 f _ x
  have hM_comm : ∀ (f : M) (x y z : G), f.1 (x * y * z) = f.1 (x * z * y) := fun f x y z ↦ by
    let c : S2 := ⟨(x * y * z) * (x * z * y)⁻¹, by
      change detG ((x * y * z) * (x * z * y)⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_mul, map_mul]
      have : detG x * detG y * detG z = detG x * detG z * detG y := by
        rw [mul_assoc, mul_comm (detG y) (detG z), ← mul_assoc]
      rw [this, mul_inv_cancel]⟩
    have heq : x * y * z = c.1 * (x * z * y) := by simp [c]; group
    rw [heq]; exact hM_S2 f c _
  have hM_pow : ∀ (f : M) (i j : ℕ), i % N = j % N → f.1 (g₀ ^ i) = f.1 (g₀ ^ j) := by
    intro f i j hij
    have hstep : ∀ t : ℕ, f.1 (g₀ ^ t) = f.1 (g₀ ^ (t % N)) := fun t ↦ by
      have hdiv := Nat.div_add_mod t N
      conv_lhs => rw [← hdiv, pow_add, pow_mul]
      have hmem : (g₀ ^ N) ^ (t / N) ∈ S2 := Subgroup.pow_mem S2 hg₀N _
      exact hM_S2 f ⟨_, hmem⟩ _
    rw [hstep i, hstep j, hij]
  let ε : M ⟶ trivG := Rep.ofHom
    { toLinearMap :=
        { toFun := fun f ↦ ∑ i ∈ Finset.range N, f.1 (g₀ ^ i)
          map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by simp [Finset.mul_sum] }
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext; intro f
        obtain ⟨r, _, s, hg⟩ := hcoset g
        change ∑ i ∈ Finset.range N, f.1 (g₀ ^ i * g) =
          ∑ i ∈ Finset.range N, f.1 (g₀ ^ i)
        rw [hg]
        have hterm : ∀ i ∈ Finset.range N, f.1 (g₀ ^ i * (s.1 * g₀ ^ r)) =
            f.1 (g₀ ^ ((i + r) % N)) := fun i _ ↦ by
          have heq : g₀ ^ i * (s.1 * g₀ ^ r) = g₀ ^ i * s.1 * g₀ ^ r := (mul_assoc _ _ _).symm
          rw [heq, hM_comm f (g₀ ^ i) s.1 (g₀ ^ r), hM_right_S2 f _ s, ← pow_add]
          exact hM_pow f (i + r) ((i + r) % N) (Nat.mod_mod _ _).symm
        rw [Finset.sum_congr rfl hterm]
        let e : Fin N ≃ Fin N :=
          { toFun := fun i ↦ ⟨(i.1 + r) % N, Nat.mod_lt _ hNpos⟩
            invFun := fun i ↦ ⟨(i.1 + (N - r % N)) % N, Nat.mod_lt _ hNpos⟩
            left_inv := fun i ↦ Fin.ext (by
              dsimp only
              have hi := i.isLt; have hr : r % N < N := Nat.mod_lt _ hNpos
              have hmod : ((i.1 + r) % N + (N - r % N)) % N = (i.1 + r + (N - r % N)) % N := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hmod]
              have hsum : i.1 + r + (N - r % N) = i.1 + (r / N + 1) * N := by
                have hdm : N * (r / N) + r % N = r := Nat.div_add_mod r N
                have hsub : r % N + (N - r % N) = N := Nat.add_sub_of_le (le_of_lt hr)
                calc i.1 + r + (N - r % N)
                    = i.1 + (N * (r / N) + r % N) + (N - r % N) := by rw [hdm]
                  _ = i.1 + N * (r / N) + (r % N + (N - r % N)) := by ring
                  _ = i.1 + N * (r / N) + N := by rw [hsub]
                  _ = i.1 + (r / N + 1) * N := by ring
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi])
            right_inv := fun i ↦ Fin.ext (by
              dsimp only
              have hi := i.isLt; have hr : r % N < N := Nat.mod_lt _ hNpos
              have hmod : ((i.1 + (N - r % N)) % N + r) % N = (i.1 + (N - r % N) + r) % N := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hmod]
              have hsum : i.1 + (N - r % N) + r = i.1 + (r / N + 1) * N := by
                have hdm : N * (r / N) + r % N = r := Nat.div_add_mod r N
                have hsub : r % N + (N - r % N) = N := Nat.add_sub_of_le (le_of_lt hr)
                calc i.1 + (N - r % N) + r
                    = i.1 + (N - r % N) + (N * (r / N) + r % N) := by rw [hdm]
                  _ = i.1 + N * (r / N) + (r % N + (N - r % N)) := by ring
                  _ = i.1 + N * (r / N) + N := by rw [hsub]
                  _ = i.1 + (r / N + 1) * N := by ring
              rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]) }
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f.1 (g₀ ^ ((i + r) % N))) N,
          ← Fin.sum_univ_eq_sum_range (fun i ↦ f.1 (g₀ ^ i)) N]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl }
  have hε_surj : Function.Surjective ε.hom := fun c ↦ by
    let δ : M := ⟨fun x ↦ if x ∈ S2 then c else 0, fun s x ↦ by
      have hiff : s.1 * x ∈ S2 ↔ x ∈ S2 := S2.mul_mem_cancel_left s.2
      simp [hiff]⟩
    refine ⟨δ, ?_⟩
    change ∑ i ∈ Finset.range N, (if g₀ ^ i ∈ S2 then c else 0) = c
    rw [Finset.sum_eq_single 0]
    · simp [S2.one_mem]
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      exact ite_eq_right fun hmem ↦ by
        have hpow1 : u₀ ^ i = 1 := by
          have h1 : detG (g₀ ^ i) = 1 := hmem
          rwa [map_pow, hg₀] at h1
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [hord_u₀] at hdvd
        exact absurd (Nat.eq_zero_of_dvd_of_lt hdvd hi) hi0
    · intro hm; exact absurd (Finset.mem_range.2 hNpos) hm
  let Ksub_mod : Submodule (ZMod 2) M := LinearMap.ker ε.hom.toLinearMap
  have hKinv : ∀ g : G, ∀ f ∈ Ksub_mod, M.ρ g f ∈ Ksub_mod := fun g f hf ↦ by
    change ε (M.ρ g f) = 0
    have h1 : ε (M.ρ g f) = ε f := congrArg (fun l ↦ l f) (ε.hom.2 g)
    rw [h1]; exact hf
  let K : Rep (ZMod 2) G := Rep.of
    { toFun := fun g ↦
        { toFun := fun f ↦ ⟨M.ρ g f.1, hKinv g f.1 f.2⟩
          map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c a ↦ Subtype.ext (map_smul _ _ _) }
      map_one' := by
        apply LinearMap.ext; intro f; apply Subtype.ext
        exact LinearMap.congr_fun (map_one M.ρ) f.1
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro f; apply Subtype.ext
        exact LinearMap.congr_fun (map_mul M.ρ g₁ g₂) f.1 }
  let ιK : K ⟶ M := Rep.ofHom ⟨Ksub_mod.subtype, fun _ ↦ rfl⟩
  let constM : trivG ⟶ M := Rep.ofHom
    { toLinearMap :=
        { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ _ ↦ rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext rfl
          map_smul' := fun _ _ ↦ Subtype.ext rfl }
      isIntertwining' := fun _ ↦ rfl }
  let TM : M ⟶ K := Rep.ofHom
    { toLinearMap :=
        { toFun := fun f ↦ ⟨M.ρ g₀ f - f, by
            change ε (M.ρ g₀ f - f) = 0
            rw [map_sub]
            have h1 : ε (M.ρ g₀ f) = ε f := congrArg (fun l ↦ l f) (ε.hom.2 g₀)
            rw [h1, sub_self]⟩
          map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
          map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext; intro f; apply Subtype.ext; apply Subtype.ext; funext x
        change f.1 (x * g₀ * g) - f.1 (x * g) = f.1 (x * g * g₀) - f.1 (x * g)
        rw [hM_comm f x g₀ g] }
  have hS1 : (ShortComplex.mk ιK ε (by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro f; exact f.2)).ShortExact :=
    { exact := by
        rw [rep_shortComplex_exact_iff]
        intro f hf; exact ⟨⟨f, hf⟩, rfl⟩
      mono_f := (Rep.mono_iff_injective ιK).2 Subtype.val_injective
      epi_g := (Rep.epi_iff_surjective ε).2 hε_surj }
  have hconst_TM : constM ≫ TM = 0 := by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
    apply LinearMap.ext; intro c; apply Subtype.ext; apply Subtype.ext; funext x
    change c - c = 0; exact sub_self c
  have hTM_surj : Function.Surjective TM.hom := fun ⟨f, hf⟩ ↦ by
    have hidx_uniq : ∀ (r₁ r₂ : ℕ) (s₁ s₂ : S2), r₁ < N → r₂ < N →
        s₁.1 * g₀ ^ r₁ = s₂.1 * g₀ ^ r₂ → r₁ = r₂ := by
      intro r₁ r₂ s₁ s₂ hr₁ hr₂ heq
      have hd := congrArg detG heq
      have hs1 : detG s₁.1 = 1 := s₁.2
      have hs2 : detG s₂.1 = 1 := s₂.2
      simp only [map_mul, map_pow, hs1, hs2, one_mul, hg₀] at hd
      have hpow : u₀ ^ (r₁ : ℤ) = u₀ ^ (r₂ : ℤ) := by simpa using hd
      rw [zpow_eq_zpow_iff_modEq, hord_u₀] at hpow
      have hnat : r₁ ≡ r₂ [MOD N] := Int.natCast_modEq_iff.1 hpow
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hnat
    let rOf : G → ℕ := fun x ↦ (hcoset x).choose
    have hrOf_lt : ∀ x : G, rOf x < N := fun x ↦ (hcoset x).choose_spec.1
    have hsOf : ∀ x : G, ∃ s : S2, x = s.1 * g₀ ^ rOf x := fun x ↦ (hcoset x).choose_spec.2
    let hfun : G → ZMod 2 := fun x ↦ ∑ j ∈ Finset.range (rOf x), f.1 (g₀ ^ j)
    have hh_S2 : ∀ (s : S2) (x : G), hfun (s.1 * x) = hfun x := fun s x ↦ by
      obtain ⟨s₁, hs₁⟩ := hsOf (s.1 * x)
      obtain ⟨s₂, hs₂⟩ := hsOf x
      have heq_s : s₁.1 * g₀ ^ rOf (s.1 * x) = (s.1 * s₂.1) * g₀ ^ rOf x := by
        refine hs₁.symm.trans ?_
        conv_lhs => rw [hs₂]
        exact (mul_assoc _ _ _).symm
      have hr : rOf (s.1 * x) = rOf x := hidx_uniq _ _ s₁ ⟨s.1 * s₂.1, S2.mul_mem s.2 s₂.2⟩
        (hrOf_lt _) (hrOf_lt _) heq_s
      simp [hfun, hr]
    let hM : M := ⟨hfun, hh_S2⟩
    refine ⟨hM, Subtype.ext (Subtype.ext (funext fun x ↦ ?_))⟩
    change hfun (x * g₀) - hfun x = f.1 x
    obtain ⟨s, hs⟩ := hsOf x
    have hfx : f.1 x = f.1 (g₀ ^ (rOf x)) := by
      conv_lhs => rw [hs]
      exact hM_S2 f s _
    have hx_g0 : x * g₀ = s.1 * g₀ ^ (rOf x + 1) := by
      conv_lhs => rw [hs]
      rw [mul_assoc, pow_succ]
    by_cases hlast : rOf x + 1 < N
    · obtain ⟨s', hs'⟩ := hsOf (x * g₀)
      have hr' : rOf (x * g₀) = rOf x + 1 :=
        hidx_uniq _ _ s' s (hrOf_lt _) hlast (hs'.symm.trans hx_g0)
      simp only [hfun, hr', Finset.sum_range_succ, add_sub_cancel_left, hfx]
    · have hreq : rOf x + 1 = N := by have := hrOf_lt x; omega
      obtain ⟨s', hs'⟩ := hsOf (x * g₀)
      have hmem' : x * g₀ ∈ S2 := by rw [hx_g0, hreq]; exact S2.mul_mem s.2 hg₀N
      have hr' : rOf (x * g₀) = 0 :=
        hidx_uniq _ _ s' ⟨x * g₀, hmem'⟩ (hrOf_lt _) hNpos
          (by rw [pow_zero, mul_one]; exact hs'.symm)
      have hsum_f : ∑ j ∈ Finset.range (rOf x), f.1 (g₀ ^ j) + f.1 (g₀ ^ (rOf x)) = 0 := by
        rw [← Finset.sum_range_succ, hreq]; exact hf
      have hneg_eq : -(∑ j ∈ Finset.range (rOf x), f.1 (g₀ ^ j)) = f.1 (g₀ ^ (rOf x)) := by
        have h1 := eq_neg_of_add_eq_zero_left hsum_f
        rw [h1, neg_neg]
      simp only [hfun, hr', Finset.range_zero, Finset.sum_empty, zero_sub, hneg_eq, hfx]
  have hS2 : (ShortComplex.mk constM TM hconst_TM).ShortExact :=
    { exact := by
        rw [rep_shortComplex_exact_iff]
        intro f hf
        have hstep : ∀ x : G, f.1 (x * g₀) = f.1 x := fun x ↦ by
          have h0 : (TM f).1.1 x = 0 := congrArg (fun u : K ↦ u.1.1 x) hf
          exact sub_eq_zero.1 h0
        have hpow : ∀ r : ℕ, f.1 (g₀ ^ r) = f.1 1 := fun r ↦ by
          induction r with
          | zero => simp
          | succ r ih => rw [pow_succ, hstep, ih]
        refine ⟨f.1 1, Subtype.ext (funext fun x ↦ ?_)⟩
        obtain ⟨r, _, s, hx⟩ := hcoset x
        change f.1 1 = f.1 x
        rw [hx, hM_S2 f s _, hpow r]
      mono_f := (Rep.mono_iff_injective constM).2 fun a b h ↦
        congrArg (fun f : M ↦ f.1 1) h
      epi_g := (Rep.epi_iff_surjective TM).2 hTM_surj }
  have hM_bound : ∀ n : ℕ, Module.finrank (ZMod 2) (groupCohomology M n) ≤ sl2ModTwoBetti n := by
    intro n
    let isoShap := groupCohomology.coindIso (Rep.trivial (ZMod 2) S2 (ZMod 2)) n
    rw [isoShap.toLinearEquiv.finrank_eq]
    exact hker n
  have _ : Finite M := inferInstance
  have _ : Finite K := inferInstance
  have hbound : ∀ n : ℕ,
      Module.finrank (ZMod 2) (groupCohomology trivG n) ≤ gl2ModTwoBetti n ∧
        Module.finrank (ZMod 2) (groupCohomology K n) ≤ gl2ModTwoBetti n := by
    intro n; induction n with
    | zero =>
      have htriv0 : Module.finrank (ZMod 2) (groupCohomology trivG 0) = 1 := by
        rw [(groupCohomology.H0Iso trivG).toLinearEquiv.finrank_eq]
        have heq : (trivG.ρ.invariants : Submodule (ZMod 2) (ZMod 2)) = ⊤ :=
          eq_top_iff.2 fun _ _ _ ↦ rfl
        rw [heq, finrank_top, Module.finrank_self]
      have hK0 : Module.finrank (ZMod 2) (groupCohomology K 0) ≤ 1 := by
        rw [(groupCohomology.H0Iso K).toLinearEquiv.finrank_eq]
        have hinj0 : Function.Injective (fun f : K.ρ.invariants ↦ f.1.1.1 1) := by
          intro a b hab
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext x
          have ha : a.1.1.1 x = a.1.1.1 1 := by
            have h := congrArg (fun u : K ↦ u.1.1 1) (a.2 x)
            change a.1.1.1 (1 * x) = a.1.1.1 1 at h
            rwa [one_mul] at h
          have hb : b.1.1.1 x = b.1.1.1 1 := by
            have h := congrArg (fun u : K ↦ u.1.1 1) (b.2 x)
            change b.1.1.1 (1 * x) = b.1.1.1 1 at h
            rwa [one_mul] at h
          rw [ha, hb]; exact hab
        let f0 : K.ρ.invariants →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun f ↦ f.1.1.1 1
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hle := LinearMap.finrank_le_finrank_of_injective (f := f0) hinj0
        simpa [Module.finrank_self] using hle
      exact ⟨by rw [htriv0, gl2ModTwoBetti_zero], by rw [gl2ModTwoBetti_zero]; exact hK0⟩
    | succ n ih =>
      have h1 : Module.finrank (ZMod 2) (groupCohomology K (n + 1)) ≤
          Module.finrank (ZMod 2) (groupCohomology trivG n) +
            Module.finrank (ZMod 2) (groupCohomology M (n + 1)) :=
        @finrank_le_add_of_exact_moduleCat _
          (groupCohomology.mapShortComplex₁_exact hS1 rfl)
          (finite_groupCohomology trivG n) (finite_groupCohomology K (n + 1))
          (finite_groupCohomology M (n + 1))
      have h2 : Module.finrank (ZMod 2) (groupCohomology trivG (n + 1)) ≤
          Module.finrank (ZMod 2) (groupCohomology K n) +
            Module.finrank (ZMod 2) (groupCohomology M (n + 1)) :=
        @finrank_le_add_of_exact_moduleCat _
          (groupCohomology.mapShortComplex₁_exact hS2 rfl)
          (finite_groupCohomology K n) (finite_groupCohomology trivG (n + 1))
          (finite_groupCohomology M (n + 1))
      have hMn := hM_bound (n + 1)
      rw [gl2ModTwoBetti_succ]
      exact ⟨by omega, by omega⟩
  exact (hbound k).1

/-- Sharp mod-`2` cohomology upper bound for `GL_2(𝔽_q)` (`q` odd):
`dim_{ZMod 2} H^k(GL_2(𝔽_q); ZMod 2) ≤ gl2ModTwoBetti k` for all `k` (`\label{thm:sct-qmt-gl2}`). -/
theorem finrank_groupCohomology_gl2_le {Fq : Type} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) (k : ℕ) :
    Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) k) ≤
        gl2ModTwoBetti k := by
  classical
  let U2 : Subgroup Fqˣ := unitLPrimary 2 Fq
  let G2 : Subgroup (GL (Fin 2) Fq) := U2.comap Matrix.GeneralLinearGroup.det
  have hdet_surj : Function.Surjective (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ) :=
    fun u ↦ ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : Fq), 0; 0, 1] (by simp), by
      apply Units.ext; simp [Matrix.det_fin_two]⟩
  have hfac2 : (Fintype.card Fq - 1).factorization 2 = padicValNat 2 (Fintype.card Fq - 1) :=
    (Nat.padicValNat_def.trans (Nat.factorization_def _ Nat.prime_two).symm).symm
  have hG2_idx_coprime : Nat.Coprime G2.index 2 := by
    have hidx : G2.index = U2.index := by
      rw [Subgroup.index_comap_of_surjective _ hdet_surj]
    rw [hidx]
    have hmul := Subgroup.card_mul_index U2
    rw [natCard_unitLPrimary 2 Fq, Nat.card_eq_fintype_card, Fintype.card_units] at hmul
    have hndvd : ¬ 2 ∣ U2.index := fun h2 ↦ by
      have hpow : 2 ^ ((Fintype.card Fq - 1).factorization 2 + 1) ∣ Fintype.card Fq - 1 := by
        calc 2 ^ ((Fintype.card Fq - 1).factorization 2 + 1)
            = 2 ^ padicValNat 2 (Fintype.card Fq - 1) * 2 := by rw [hfac2, pow_succ]
          _ ∣ 2 ^ padicValNat 2 (Fintype.card Fq - 1) * U2.index := mul_dvd_mul_left _ h2
          _ = Fintype.card Fq - 1 := hmul
      have hpos : 0 < Fintype.card Fq - 1 := by
        have := Fintype.one_lt_card (α := Fq); omega
      exact Nat.pow_succ_factorization_not_dvd hpos.ne' Nat.prime_two hpow
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hndvd |>.symm
  have hG2_inj : Function.Injective
      (groupCohomology.map G2.subtype
        (𝟙 (Rep.res G2.subtype (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)))) k) := by
    have h2 : ∀ x : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) k,
        (2 : ℕ) • x = 0 := fun x ↦ by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x]
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2z, zero_smul]
    exact fun a b hab ↦ sub_eq_zero.1
      (TauCeti.groupCohomology.eq_zero_of_nsmul_eq_zero_of_map_eq_zero
        G2 hG2_idx_coprime (h2 (a - b)) (by rw [map_sub, hab, sub_self]))
  let detG2 : G2 →* U2 :=
    { toFun := fun g ↦ ⟨Matrix.GeneralLinearGroup.det g.1, g.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  have hdetG2_surj : Function.Surjective detG2 := fun ⟨u, hu⟩ ↦ by
    obtain ⟨A, hA⟩ := hdet_surj u
    exact ⟨⟨A, show Matrix.GeneralLinearGroup.det A ∈ U2 by rw [hA]; exact hu⟩, Subtype.ext hA⟩
  let eS2 : detG2.ker ≃* SpecialLinearGroup (Fin 2) Fq :=
    { toFun := fun s ↦
        ⟨(s.1.1 : Matrix (Fin 2) (Fin 2) Fq), congrArg Units.val (congrArg Subtype.val s.2)⟩
      invFun := fun A ↦
        ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A.1 (by rw [A.2]; exact one_ne_zero), by
          change Matrix.GeneralLinearGroup.det _ ∈ U2
          have hd : Matrix.GeneralLinearGroup.det
              (Matrix.GeneralLinearGroup.mkOfDetNeZero A.1
                (by rw [A.2]; exact one_ne_zero)) = 1 :=
            Units.ext (by simp [A.2])
          rw [hd]; exact U2.one_mem⟩, by
          change detG2 _ = 1
          exact Subtype.ext (Units.ext A.2)⟩
      left_inv := fun s ↦ Subtype.ext (Subtype.ext (Units.ext rfl))
      right_inv := fun A ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hker_bound : ∀ n : ℕ, Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) detG2.ker (ZMod 2)) n) ≤ sl2ModTwoBetti n := fun n ↦ by
    let isoSL := groupCohomology.mapIso
      (A := Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2) detG2.ker (ZMod 2))
      eS2 (LinearEquiv.refl (ZMod 2) (ZMod 2)) (fun _ ↦ rfl) n
    rw [isoSL.toLinearEquiv.finrank_eq]
    exact finrank_groupCohomology_sl2_le hodd n
  have _ := finite_groupCohomology
    (Rep.res G2.subtype (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))) k
  exact (LinearMap.finrank_le_finrank_of_injective hG2_inj).trans
    (finrank_groupCohomology_le_of_cyclic_quotient detG2 hdetG2_surj hker_bound k)

/-! ### 4. Ground Witnesses and Sharpness -/

/-- Ground witnesses and sharpness for `QuaternionModTwo`:
1. `H^1(SL_2(𝔽_3); ZMod 2) = 0`, `H^2(SL_2(𝔽_3); ZMod 2) = 0`,
   `dim_{ZMod 2} H^3(GL_2(𝔽_3); ZMod 2) ≤ 2`, `dim_{ZMod 2} H^4(GL_2(𝔽_5); ZMod 2) ≤ 3`;
2. Sharpness: `dim_{ZMod 2} H^0(GL_2(𝔽_3); ZMod 2) = 1 = gl2ModTwoBetti 0`
   (`\label{prop:sct-qmt-ground}`). -/
theorem ground_and_sharpness_quaternionModTwo :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) (ZMod 3)) (ZMod 2)) 1) =
        0 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (SpecialLinearGroup (Fin 2) (ZMod 3)) (ZMod 2)) 2) =
        0 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2)) 3) ≤ 2 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 5)) (ZMod 2)) 4) ≤ 3 ∧
      Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2)) 0) = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hodd3 : Odd (Fintype.card (ZMod 3)) := ⟨1, by decide⟩
  have hodd5 : Odd (Fintype.card (ZMod 5)) := ⟨2, by decide⟩
  refine ⟨Nat.eq_zero_of_le_zero (finrank_groupCohomology_sl2_le hodd3 1),
    Nat.eq_zero_of_le_zero (finrank_groupCohomology_sl2_le hodd3 2),
    finrank_groupCohomology_gl2_le hodd3 3,
    finrank_groupCohomology_gl2_le hodd5 4, ?_⟩
  have h0_iso :=
    (groupCohomology.H0Iso (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2))).toLinearEquiv
  rw [h0_iso.finrank_eq]
  have heq : ((Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2)).ρ.invariants :
      Submodule (ZMod 2) (ZMod 2)) = ⊤ := eq_top_iff.2 fun _ _ _ ↦ rfl
  rw [heq, finrank_top, Module.finrank_self]

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuaternionModTwo
