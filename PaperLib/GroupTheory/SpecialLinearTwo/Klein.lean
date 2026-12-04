/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Klein's Classification of Finite Simple Subgroups of `PGL(2, ℂ)` and Real Non-Embeddings

This module establishes Felix Klein's classification of finite non-abelian simple subgroups of
`PGL(2, ℂ)` together with the corresponding real non-embedding obstructions and cyclic/dihedral
embeddings:

1. **Cyclic embeddings (`PGL(2, k)` and `PGL(2, ℂ)`)**: every primitive `m`-th root of unity
   `ζ` (`0 < m`) in a field `k` yields an injective homomorphism
   `Multiplicative (ZMod m) →* PGL(2, k)`, and in particular every finite cyclic group embeds
   into `PGL(2, ℂ)`.
2. **Real non-embeddings**: neither the Klein four-group `Multiplicative (ZMod 2) ×
   Multiplicative (ZMod 2)` embeds into `PSL(2, ℝ)` (proved via the explicit quadratic
   positivity identity `-(b*q)*(2*a*p + b*r + c*q) + b^2*(p^2 + q*r + 1) + q^2*(a^2 + b*c + 1)
   = (b^2 + q^2) + (a*q - b*p)^2`), nor `alternatingGroup (Fin 5)` embeds into `PGL(2, ℝ)`
   (as every homomorphism `A₅ →* PGL(2, ℝ)` lands in `signDet.ker = PSL(2, ℝ)`).
3. **Sharpness witnesses**: `Multiplicative (ZMod 2)` embeds into `PSL(2, ℝ)` and
   `Equiv.Perm (Fin 3)` (`S₃`) embeds into `PGL(2, ℝ)`.
4. **Klein's theorem**: every finite non-abelian simple subgroup of `PGL(2, ℂ)` (and every finite
   non-abelian simple group embedding into `PGL(2, ℂ)`) is isomorphic to
   `alternatingGroup (Fin 5)`.

## Main declarations

* `Matrix.ProjectiveLinearGroup.exists_injective_zmod_monoidHom_of_isPrimitiveRoot`,
  `Matrix.ProjectiveLinearGroup.exists_injective_zmod_monoidHom_complex`: cyclic embeddings into
  `PGL(2, k)` and `PGL(2, ℂ)`.
* `Matrix.ProjectiveSpecialLinearGroup.isEmpty_kleinFour_monoidHom_real`: non-embedding of the
  Klein four-group into `PSL(2, ℝ)`.
* `Matrix.ProjectiveLinearGroup.isEmpty_alternatingGroup_fin_five_monoidHom_real`: non-embedding
  of `alternatingGroup (Fin 5)` into `PGL(2, ℝ)`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_injective_zmod_two_monoidHom_real`,
  `Matrix.ProjectiveLinearGroup.exists_injective_perm_fin_three_monoidHom_real`: sharpness
  witnesses embedding `C₂` into `PSL(2, ℝ)` and `S₃` into `PGL(2, ℝ)`.
* `Matrix.ProjectiveLinearGroup.exists_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup`,
  `Matrix.ProjectiveLinearGroup.nonempty_mulEquiv_alternatingGroup_fin_five_of_subgroup`: Klein's
  theorem on finite non-abelian simple subgroups of `PGL(2, ℂ)`.
-/

public section

open scoped MatrixGroups commutatorElement
open OnePoint

private lemma injective_zmod_hom_of_orderOf {G : Type*} [Group G] {x : G} {m : ℕ}
    (hord : orderOf x = m) :
    ∃ φ : Multiplicative (ZMod m) →* G, Function.Injective φ := by
  let g : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  have hg : ∀ y : Subgroup.zpowers x, y ∈ Subgroup.zpowers g := fun ⟨y, n, hn⟩ ↦
    ⟨n, Subtype.ext hn⟩
  let e := zmodMulEquivOfGenerator hg (by rw [Nat.card_zpowers, hord])
  exact ⟨(Subgroup.zpowers x).subtype.comp e.toMonoidHom,
    (Subgroup.zpowers x).subtype_injective.comp e.injective⟩

/-! ### 1. Cyclic embeddings into `PGL(2, k)` and `PGL(2, ℂ)` -/

namespace Matrix.ProjectiveLinearGroup

/-- Any primitive `m`-th root of unity `ζ` (`0 < m`) in a field `k` yields an injective group
homomorphism `Multiplicative (ZMod m) →* PGL(2, k)` via the diagonal matrix `diag(ζ, 1)`. -/
theorem exists_injective_zmod_monoidHom_of_isPrimitiveRoot
    {k : Type*} [Field k] {ζ : k} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ φ : Multiplicative (ZMod m) →* Matrix.ProjGenLinGroup (Fin 2) k,
      Function.Injective φ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  let D : GL (Fin 2) k :=
    { val := Matrix.diagonal ![ζ, 1]
      inv := Matrix.diagonal ![ζ⁻¹, 1]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [hζ0]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [hζ0] }
  let x : PGL(2, k) := ProjGenLinGroup.mk D
  have hDpow : ∀ n : ℕ, ((D ^ n : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      Matrix.diagonal ![ζ ^ n, 1] := fun n ↦ by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, pow_succ]
  have hord : orderOf x = m := by
    refine (orderOf_eq_iff hm).mpr ⟨?_, fun n hnm hn0 ↦ ?_⟩
    · rw [show x ^ m = ProjGenLinGroup.mk (D ^ m) by simp [x, map_pow],
        ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_entries]
      simp [hDpow, hζ.pow_eq_one]
    · intro h1
      rw [show x ^ n = ProjGenLinGroup.mk (D ^ n) by simp [x, map_pow],
        ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_entries] at h1
      have h00 : ζ ^ n = 1 := by simpa [hDpow] using h1.2.2
      exact absurd (Nat.le_of_dvd hn0 ((hζ.pow_eq_one_iff_dvd n).mp h00)) hnm.not_ge
  exact injective_zmod_hom_of_orderOf hord

/-- For every positive natural number `m`, there exists an injective homomorphism
`Multiplicative (ZMod m) →* PGL(2, ℂ)`. -/
theorem exists_injective_zmod_monoidHom_complex {m : ℕ} (hm : 0 < m) :
    ∃ φ : Multiplicative (ZMod m) →* Matrix.ProjGenLinGroup (Fin 2) ℂ,
      Function.Injective φ :=
  exists_injective_zmod_monoidHom_of_isPrimitiveRoot hm (Complex.isPrimitiveRoot_exp m hm.ne')

end Matrix.ProjectiveLinearGroup

/-! ### 2. Real non-embedding of `V₄` and `A₅`, and sharpness witnesses -/

namespace Matrix.ProjectiveSpecialLinearGroup

private lemma sl2_real_sq_eq_one_imp_mk_eq_one {C : SL(2, ℝ)} (hC : C ^ 2 = 1) :
    (C : PSL(2, ℝ)) = 1 := by
  have hC2 : (C : Matrix (Fin 2) (Fin 2) ℝ) * C = 1 := by
    rw [← SpecialLinearGroup.coe_mul, ← pow_two, hC, SpecialLinearGroup.coe_one]
  set a := (C : Matrix (Fin 2) (Fin 2) ℝ) 0 0; set b := (C : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (C : Matrix (Fin 2) (Fin 2) ℝ) 1 0; set d := (C : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := C.fin_two_mul_sub_mul_eq_one
  have h00 : a ^ 2 + b * c = 1 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hC2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    linear_combination this
  have h01 : b * (a + d) = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hC2
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne hne] at this
    linear_combination this
  have h10 : c * (a + d) = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hC2
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne hne] at this
    linear_combination this
  have had : a + d ≠ 0 := fun h0 ↦ by
    have hd : d = -a := eq_neg_of_add_eq_zero_right h0; rw [hd] at hdet; linarith
  have hb : b = 0 := (mul_eq_zero.mp h01).resolve_right had
  have hc : c = 0 := (mul_eq_zero.mp h10).resolve_right had
  have ha2 : a ^ 2 = 1 := by simpa [hb] using h00
  have hd_eq : d = a := by rw [hb, zero_mul, sub_zero] at hdet; nlinarith [sq_nonneg (a - d)]
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff]
  rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
  · left; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hb, hc, hd_eq]
  · right; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hb, hc, hd_eq]

private lemma sl2_real_sq_eq_neg_one_quad {A : SL(2, ℝ)} (hA : A ^ 2 = -1) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 + 1 = 0 := by
  have hA2 : (A : Matrix (Fin 2) (Fin 2) ℝ) * A = -1 := by
    rw [← SpecialLinearGroup.coe_mul, ← pow_two, hA, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hA2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq] at this
  linear_combination this

private lemma sl2_real_sq_eq_neg_one_of_mk {A : SL(2, ℝ)}
    (hne : (A : PSL(2, ℝ)) ≠ 1) (hsq : (A : PSL(2, ℝ)) ^ 2 = 1) : A ^ 2 = -1 := by
  have hmem : A ^ 2 ∈ Subgroup.center SL(2, ℝ) := by
    rwa [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hneg
  · exact absurd (sl2_real_sq_eq_one_imp_mk_eq_one h1) hne
  · exact hneg

/-- There is no injective group homomorphism from the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` into `PSL(2, ℝ)`. -/
theorem isEmpty_kleinFour_monoidHom_real :
    IsEmpty { φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ // Function.Injective φ } := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_⟩
  let x₁ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let x₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  let g₁ : PSL(2, ℝ) := φ x₁; let g₂ : PSL(2, ℝ) := φ x₂
  have hx₁_ne : x₁ ≠ 1 := by decide
  have hx₂_ne : x₂ ≠ 1 := by decide
  have hx₁₂_ne : x₁ * x₂ ≠ 1 := by decide
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ hx₁_ne (hφ (h.trans (map_one φ).symm))
  have hg₂_ne : g₂ ≠ 1 := fun h ↦ hx₂_ne (hφ (h.trans (map_one φ).symm))
  have hg₁₂_ne : g₁ * g₂ ≠ 1 := fun h ↦ hx₁₂_ne (hφ (by rwa [map_mul, map_one]))
  have hg₁_sq : g₁ ^ 2 = 1 := by rw [← map_pow, show x₁ ^ 2 = 1 by decide, map_one]
  have hg₂_sq : g₂ ^ 2 = 1 := by rw [← map_pow, show x₂ ^ 2 = 1 by decide, map_one]
  have hcomm : g₁ * g₂ = g₂ * g₁ := by rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective g₂
  have hA2 : A ^ 2 = -1 := sl2_real_sq_eq_neg_one_of_mk (hA.symm ▸ hg₁_ne) (hA.symm ▸ hg₁_sq)
  have hB2 : B ^ 2 = -1 := sl2_real_sq_eq_neg_one_of_mk (hB.symm ▸ hg₂_ne) (hB.symm ▸ hg₂_sq)
  have hAB_anti : A * B = -(B * A) := by
    have hmk : ((A * B : SL(2, ℝ)) : PSL(2, ℝ)) = (B * A : SL(2, ℝ)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA, hB, hcomm]
    rcases mk_eq_mk_iff.mp hmk with heq | hneg
    · exfalso
      have hsq1 : (A * B) ^ 2 = 1 := by
        calc (A * B) ^ 2 = A * (B * A) * B := by rw [pow_two]; group
          _ = A * (A * B) * B := by rw [heq]
          _ = A ^ 2 * B ^ 2 := by rw [pow_two, pow_two]; group
          _ = 1 := by rw [hA2, hB2]; simp
      have h1 : g₁ * g₂ = 1 := by
        rw [← hA, ← hB, ← QuotientGroup.mk_mul]; exact sl2_real_sq_eq_one_imp_mk_eq_one hsq1
      exact hg₁₂_ne h1
    · rw [hneg, neg_neg]
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0; set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0; set p := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set q := (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1; set r := (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have hanti00 : 2 * a * p + b * r + c * q = 0 := by
    have hmat := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hAB_anti
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.mul_apply, Fin.sum_univ_two] at hmat
    change a * p + b * r = -(p * a + q * c) at hmat; linear_combination hmat
  have hid : -(b * q) * (2 * a * p + b * r + c * q) + b ^ 2 * (p ^ 2 + q * r + 1) +
      q ^ 2 * (a ^ 2 + b * c + 1) = (b ^ 2 + q ^ 2) + (a * q - b * p) ^ 2 := by ring
  rw [hanti00, sl2_real_sq_eq_neg_one_quad hB2, sl2_real_sq_eq_neg_one_quad hA2,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hid
  have hbq0 : b ^ 2 + q ^ 2 = 0 := by nlinarith [sq_nonneg (a * q - b * p)]
  have hb0 : b = 0 := by nlinarith [sq_nonneg q]
  have hqA := sl2_real_sq_eq_neg_one_quad hA2
  change a ^ 2 + b * c + 1 = 0 at hqA; rw [hb0, zero_mul, add_zero] at hqA
  nlinarith [sq_nonneg a]

/-- Sharpness witness: the cyclic group `Multiplicative (ZMod 2)` embeds into `PSL(2, ℝ)` via the
order-2 rotation `[[0, -1], [1, 0]]`. -/
theorem exists_injective_zmod_two_monoidHom_real :
    ∃ φ : Multiplicative (ZMod 2) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      Function.Injective φ := by
  let Jmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ match i.1, j.1 with
      | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let J : SL(2, ℝ) := ⟨Jmat, by simp [Jmat, Matrix.det_fin_two]⟩
  let x : PSL(2, ℝ) := (J : PSL(2, ℝ))
  have hJ2 : J ^ 2 = -1 := by
    apply Subtype.ext; rw [pow_two, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hx2 : x ^ 2 = 1 := by
    change (J : PSL(2, ℝ)) ^ 2 = 1
    rw [← QuotientGroup.mk_pow, hJ2, QuotientGroup.eq_one_iff]
    exact SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
  have hx1 : x ≠ 1 := fun h ↦ by
    rw [QuotientGroup.eq_one_iff, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h1 | h1 <;>
    · have := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h1
      simp [J, Jmat] at this
  exact injective_zmod_hom_of_orderOf (orderOf_eq_prime hx2 hx1)

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjectiveLinearGroup

private def kleinFourToAltFive :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* alternatingGroup (Fin 5) :=
  let a : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let b : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  { toFun := fun p ↦ (if p.1 = 1 then 1 else a) * (if p.2 = 1 then 1 else b)
    map_one' := by decide
    map_mul' := fun p q ↦ by revert p q; decide }

private lemma kleinFourToAltFive_injective : Function.Injective kleinFourToAltFive := by
  decide

/-- There is no injective group homomorphism `alternatingGroup (Fin 5) →* PGL(2, ℝ)`. -/
theorem isEmpty_alternatingGroup_fin_five_monoidHom_real :
    IsEmpty { φ : alternatingGroup (Fin 5) →* Matrix.ProjGenLinGroup (Fin 2) ℝ //
      Function.Injective φ } := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  let sgn : alternatingGroup (Fin 5) →* SignTypeˣ := ProjGenLinGroup.signDet.comp φ
  have hker_top : sgn.ker = ⊤ := by
    rcases hsimp.eq_bot_or_eq_top_of_normal sgn.ker with hbot | htop
    · exfalso
      have hle : Nat.card (alternatingGroup (Fin 5)) ≤ Nat.card SignTypeˣ :=
        Nat.card_le_card_of_injective sgn ((MonoidHom.ker_eq_bot_iff sgn).mp hbot)
      have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
        rw [nat_card_alternatingGroup, Nat.card_fin]; decide
      have h2 : Nat.card SignTypeˣ = 2 := by
        have e2 : SignTypeˣ ≃ Bool :=
          { toFun := fun u ↦ decide (u = 1)
            invFun := fun b ↦ if b then 1 else -1
            left_inv := fun u ↦ by
              rcases SignType.trichotomy u.val with hu | hu | hu
              · have hu' : u = -1 := Units.ext hu
                subst hu'; simp [Units.ext_iff]
              · exact absurd hu u.ne_zero
              · have hu' : u = 1 := Units.ext hu
                subst hu'; simp
            right_inv := fun b ↦ by cases b <;> simp [Units.ext_iff] }
        rw [Nat.card_congr e2]; simp
      omega
    · exact htop
  have hrange : φ.range ≤ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
    rintro _ ⟨g, rfl⟩
    have hsgn : ProjGenLinGroup.signDet (φ g) = 1 := by
      have hg : g ∈ sgn.ker := by rw [hker_top]; exact Subgroup.mem_top g
      exact MonoidHom.mem_ker.mp hg
    obtain ⟨M, hM⟩ := ProjGenLinGroup.mk_surjective (φ g)
    have hsgn_val : SignType.sign M.det.val = 1 := by
      rw [← ProjGenLinGroup.val_signDet_mk M, hM]; exact congrArg Units.val hsgn
    have hdet_pos : 0 < M.det.val := sign_eq_one_iff.mp hsgn_val
    let r : ℝ := Real.sqrt M.det.val
    let ru : ℝˣ := Units.mk0 r (Real.sqrt_pos.mpr hdet_pos).ne'
    have hru : ru ^ 2 = M.det := Units.ext (by simpa [ru, r] using Real.sq_sqrt hdet_pos.le)
    let S : SL(2, ℝ) := ⟨ru⁻¹.1 • M.1, by
      rw [Matrix.det_smul, Fintype.card_fin, Units.val_inv_eq_inv_val, inv_pow,
        ← Units.val_pow_eq_pow_val, hru, ← GeneralLinearGroup.val_det_apply]
      exact inv_mul_cancel₀ M.det_ne_zero⟩
    have hS : (SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)) S = ProjGenLinGroup.mk M := by
      rw [SpecialLinearGroup.toPGL, MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨ru, Units.ext ?_⟩
      change (S : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.scalar (Fin 2) (ru : ℝ) =
        (M : Matrix (Fin 2) (Fin 2) ℝ)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;>
        field_simp [ru.ne_zero]
    exact ⟨QuotientGroup.mk S, by rw [ProjectiveSpecialLinearGroup.toPGL_mk]; exact hS.trans hM⟩
  let toPGL_sub := ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)
  let e : toPGL_sub.range ≃* PSL(2, ℝ) :=
    (MulEquiv.ofBijective toPGL_sub.rangeRestrict
      ⟨fun _ _ h ↦ ProjectiveSpecialLinearGroup.toPGL_injective (congrArg Subtype.val h),
        toPGL_sub.rangeRestrict_surjective⟩).symm
  let ψ : alternatingGroup (Fin 5) →* PSL(2, ℝ) :=
    e.toMonoidHom.comp (φ.codRestrict toPGL_sub.range fun g ↦ hrange ⟨g, rfl⟩)
  have hψ_inj : Function.Injective ψ := fun a b hab ↦
    hφ (congrArg Subtype.val (e.injective hab))
  exact Matrix.ProjectiveSpecialLinearGroup.isEmpty_kleinFour_monoidHom_real.false
    ⟨ψ.comp kleinFourToAltFive, hψ_inj.comp kleinFourToAltFive_injective⟩

private def permThreeBasisVec (j : Fin 2) (k : Fin 3) : ℤ :=
  if j = 0 then (if k = 0 then 1 else if k = 2 then -1 else 0)
  else (if k = 1 then 1 else if k = 2 then -1 else 0)

private lemma permThreeBasisVec_sum (j : Fin 2) :
    ∑ k : Fin 3, permThreeBasisVec j k = 0 := by
  fin_cases j <;> decide

private lemma permThreeBasisVec_coords {w : Fin 3 → ℤ} (hw : ∑ k : Fin 3, w k = 0)
    (k : Fin 3) :
    w k = w 0 * permThreeBasisVec 0 k + w 1 * permThreeBasisVec 1 k := by
  have hw2 : w 2 = -w 0 - w 1 := by rw [Fin.sum_univ_three] at hw; linarith
  fin_cases k <;> simp [permThreeBasisVec, hw2]; ring

private def permThreeMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ permThreeBasisVec j (σ⁻¹ i.castSucc)

private lemma permThreeMat_one : permThreeMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma permThreeMat_mul (σ τ : Equiv.Perm (Fin 3)) :
    permThreeMat (σ * τ) = permThreeMat σ * permThreeMat τ := by
  ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [permThreeMat, Matrix.of_apply]
  have hw : ∑ m : Fin 3, permThreeBasisVec k (τ⁻¹ m) = 0 := by
    rw [Equiv.sum_comp τ⁻¹ (permThreeBasisVec k)]; exact permThreeBasisVec_sum k
  have hc := permThreeBasisVec_coords hw (σ⁻¹ i.castSucc)
  simpa [mul_comm, mul_inv_rev] using hc

private def permThreeGL (σ : Equiv.Perm (Fin 3)) : GL (Fin 2) ℝ where
  val := (permThreeMat σ).map (Int.castRingHom ℝ)
  inv := (permThreeMat σ⁻¹).map (Int.castRingHom ℝ)
  val_inv := by
    rw [← Matrix.map_mul, ← permThreeMat_mul, mul_inv_cancel, permThreeMat_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  inv_val := by
    rw [← Matrix.map_mul, ← permThreeMat_mul, inv_mul_cancel, permThreeMat_one,
      Matrix.map_one _ (map_zero _) (map_one _)]

/-- Sharpness witness: the symmetric group `S₃` (`Equiv.Perm (Fin 3)`) embeds into `PGL(2, ℝ)`
via its reduced 2-dimensional permutation representation. -/
theorem exists_injective_perm_fin_three_monoidHom_real :
    ∃ φ : Equiv.Perm (Fin 3) →* Matrix.ProjGenLinGroup (Fin 2) ℝ, Function.Injective φ := by
  let homGL : Equiv.Perm (Fin 3) →* GL (Fin 2) ℝ :=
    { toFun := permThreeGL
      map_one' := Units.ext (by
        change (permThreeMat 1).map (Int.castRingHom ℝ) = 1
        rw [permThreeMat_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun σ τ ↦ Units.ext (by
        change (permThreeMat (σ * τ)).map (Int.castRingHom ℝ) =
          (permThreeMat σ).map (Int.castRingHom ℝ) * (permThreeMat τ).map (Int.castRingHom ℝ)
        rw [permThreeMat_mul, Matrix.map_mul]) }
  let φ : Equiv.Perm (Fin 3) →* PGL(2, ℝ) := ProjGenLinGroup.mk.comp homGL
  refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun σ hσ ↦ ?_⟩
  rw [MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.mem_center_iff_entries] at hσ
  have h01 : permThreeMat σ 0 1 = 0 := by simpa [homGL, permThreeGL] using hσ.1
  have h10 : permThreeMat σ 1 0 = 0 := by simpa [homGL, permThreeGL] using hσ.2.1
  have hdiag : permThreeMat σ 0 0 = permThreeMat σ 1 1 := by
    simpa [homGL, permThreeGL] using hσ.2.2
  exact (by decide : ∀ τ : Equiv.Perm (Fin 3),
    permThreeMat τ 0 1 = 0 → permThreeMat τ 1 0 = 0 →
    permThreeMat τ 0 0 = permThreeMat τ 1 1 → τ = 1) σ h01 h10 hdiag

end Matrix.ProjectiveLinearGroup

/-! ### 3. Klein's theorem on finite non-abelian simple subgroups of `PGL(2, ℂ)` -/

namespace Matrix.ProjectiveLinearGroup

private lemma sl2_complex_commutator_upper_eq_one {A B : SL(2, ℂ)}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧
      ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  have hdetA : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    have := A.fin_two_mul_sub_mul_eq_one; rwa [hA, mul_zero, sub_zero] at this
  have hdetB : (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    have := B.fin_two_mul_sub_mul_eq_one; rwa [hB, mul_zero, sub_zero] at this
  have h10 : ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, SpecialLinearGroup.inv_apply_one_zero,
      SpecialLinearGroup.inv_apply_one_one, SpecialLinearGroup.inv_apply_zero_zero,
      neg_zero, mul_zero, zero_mul, add_zero]
  have hdiag : ∀ a b : Fin 2, (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) →
      ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) a b = 1 := fun a b hab ↦ by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [commutatorElement_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, SpecialLinearGroup.inv_apply_one_zero,
        SpecialLinearGroup.inv_apply_one_one, SpecialLinearGroup.inv_apply_zero_zero,
        SpecialLinearGroup.inv_apply_zero_one, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
      calc _ = ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1) *
            ((B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by ring
        _ = 1 := by rw [hdetA, hdetB, mul_one]
  exact ⟨h10, hdiag 0 0 (Or.inl ⟨rfl, rfl⟩), hdiag 1 1 (Or.inr ⟨rfl, rfl⟩)⟩

private lemma isMulCommutative_of_stab_index_le_two_psl2_complex
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (ψ : G →* PSL(2, ℂ)) (hψ : Function.Injective ψ) {x : OnePoint ℂ}
    (hidx : (@MulAction.stabilizer G (OnePoint ℂ) _
      (MulAction.compHom (OnePoint ℂ) ψ) x).index ≤ 2) :
    IsMulCommutative G := by
  classical
  let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
  let H := MulAction.stabilizer G x
  have hidx' : H.index ≤ 2 := hidx
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have h12 : H.index = 1 ∨ H.index = 2 := by omega
  rcases h12 with h1 | h2
  · have hH_top : H = ⊤ := Subgroup.index_eq_one.mp h1
    have hfix : ∀ g : G, ψ g • x = x := fun g ↦ by
      have hg : g ∈ H := by rw [hH_top]; exact Subgroup.mem_top g
      exact hg
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, ℂ) (∞ : OnePoint ℂ) x
    have hfix_inf : ∀ g : G, (σ⁻¹ * ψ g * σ) • (∞ : OnePoint ℂ) = ∞ := fun g ↦ by
      rw [mul_smul, mul_smul, hσ, hfix g, ← hσ, inv_smul_smul]
    refine IsMulCommutative.of_comm fun g₁ g₂ ↦ ?_
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (σ⁻¹ * ψ g₁ * σ)
    obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (σ⁻¹ * ψ g₂ * σ)
    have hA10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mp (hA.symm ▸ hfix_inf g₁)
    have hB10 : (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff B).mp (hB.symm ▸ hfix_inf g₂)
    obtain ⟨hc10, hc00, hc11⟩ := sl2_complex_commutator_upper_eq_one hA10 hB10
    have hpar_eq : ((⁅A, B⁆ : SL(2, ℂ)) : PSL(2, ℂ)) =
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom
          (((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
      have hmk := Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom ⁅A, B⁆ hc10
        (hc00.trans hc11.symm)
      simpa [hc00] using hmk
    have hconj_comm : ((⁅A, B⁆ : SL(2, ℂ)) : PSL(2, ℂ)) = σ⁻¹ * ψ ⁅g₁, g₂⁆ * σ := by
      change (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) ⁅A, B⁆ = _
      rw [map_commutatorElement]
      change ⁅(A : PSL(2, ℂ)), (B : PSL(2, ℂ))⁆ = _
      rw [hA, hB, commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv]
      group
    have hfin_ord : orderOf ((⁅A, B⁆ : SL(2, ℂ)) : PSL(2, ℂ)) ≠ 0 := by
      have hfin := ((MulAut.conj σ⁻¹).toMonoidHom.comp ψ).isOfFinOrder
        (isOfFinOrder_of_finite ⁅g₁, g₂⁆)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv] at hfin
      rw [hconj_comm]
      exact (orderOf_pos_iff.mpr hfin).ne'
    have h01 : ((⁅A, B⁆ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      by_contra hne
      have hpar : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
          ((⁅A, B⁆ : SL(2, ℂ)) : PSL(2, ℂ)) := by
        rw [hpar_eq]
        exact Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr hne
      exact hfin_ord hpar.orderOf_eq_zero
    have hcomm1 : σ⁻¹ * ψ ⁅g₁, g₂⁆ * σ = 1 := by
      rw [← hconj_comm, hpar_eq, h01, AddChar.map_zero_eq_one]
    have hψ1 : ψ ⁅g₁, g₂⁆ = 1 := by
      calc ψ ⁅g₁, g₂⁆ = σ * (σ⁻¹ * ψ ⁅g₁, g₂⁆ * σ) * σ⁻¹ := by group
        _ = 1 := by rw [hcomm1]; group
    have hg1 : ⁅g₁, g₂⁆ = 1 := hψ (hψ1.trans (map_one ψ).symm)
    rw [commutatorElement_def] at hg1
    calc g₁ * g₂ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * g₂ * g₁ := by group
      _ = g₂ * g₁ := by rw [hg1, one_mul]
  · have hH_norm : H.Normal := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
    · have hcard2 : Nat.card G = 2 := by rw [← Subgroup.index_bot, ← hbot, h2]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic G := isCyclic_of_prime_card hcard2
      exact IsCyclic.isMulCommutative
    · exfalso; rw [htop, Subgroup.index_top] at h2; omega

private lemma card_eq_12_24_60_of_three_reciprocals {N n₁ n₂ n₃ : ℕ}
    (h2₁ : 2 ≤ n₁) (h2₂ : 2 ≤ n₂) (h2₃ : 2 ≤ n₃)
    (hle₁ : n₁ ≤ n₂) (hle₂ : n₂ ≤ n₃) (hNpos : 0 < N) (hneq : N ≠ 2 * n₃)
    (hsum : (1 : ℚ) / n₁ + 1 / n₂ + 1 / n₃ = 1 + 2 / N) :
    N = 12 ∨ N = 24 ∨ N = 60 := by
  have hNne : (N : ℚ) ≠ 0 := by positivity
  have hgt1 : (1 : ℚ) < 1 / n₁ + 1 / n₂ + 1 / n₃ := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have hn₁ : n₁ = 2 := by
    by_contra hne; have hge : 3 ≤ n₁ := by omega
    have h1 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (3 : ℚ) ≤ n₁)
    have h2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans hle₁ : (3 : ℚ) ≤ n₂)
    have h3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans (hle₁.trans hle₂) : (3 : ℚ) ≤ n₃)
    linarith
  subst hn₁
  have hn₂_cases : n₂ = 2 ∨ n₂ = 3 := by
    by_contra hne; have hge : 4 ≤ n₂ := by omega
    have h2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (4 : ℚ) ≤ n₂)
    have h3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hge.trans hle₂ : (4 : ℚ) ≤ n₃)
    have h2' : (1 : ℚ) / (2 : ℕ) = 1 / 2 := by norm_num
    linarith
  rcases hn₂_cases with rfl | rfl
  · norm_num at hsum
    have hn₃_ne : (n₃ : ℚ) ≠ 0 := by positivity
    have hEq : (N : ℚ) = 2 * (n₃ : ℚ) := by field_simp [hn₃_ne, hNne] at hsum; linarith
    exact absurd (by exact_mod_cast hEq) hneq
  · have hn₃_cases : n₃ = 3 ∨ n₃ = 4 ∨ n₃ = 5 := by
      by_contra hne; have hge : 6 ≤ n₃ := by omega
      have h3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge : (6 : ℚ) ≤ n₃)
      have h2' : (1 : ℚ) / (2 : ℕ) + 1 / (3 : ℕ) = 5 / 6 := by norm_num
      linarith
    rcases hn₃_cases with rfl | rfl | rfl
    · left; exact_mod_cast
        (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; left; exact_mod_cast
        (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
    · right; right; exact_mod_cast
        (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)

private lemma card_eq_12_24_60_unordered {N a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hN : 0 < N)
    (ha_nh : N ≠ 2 * a) (hb_nh : N ≠ 2 * b) (hc_nh : N ≠ 2 * c)
    (hsum : (1 : ℚ) / a + 1 / b + 1 / c = 1 + 2 / N) :
    N = 12 ∨ N = 24 ∨ N = 60 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact card_eq_12_24_60_of_three_reciprocals ha hb hc hab hbc hN hc_nh hsum
    · rcases le_total a c with hac | hca
      · exact card_eq_12_24_60_of_three_reciprocals ha hc hb hac hcb hN hb_nh (by linarith)
      · exact card_eq_12_24_60_of_three_reciprocals hc ha hb hca hab hN hb_nh (by linarith)
  · rcases le_total a c with hac | hca
    · exact card_eq_12_24_60_of_three_reciprocals hb ha hc hba hac hN hc_nh (by linarith)
    · rcases le_total b c with hbc | hcb
      · exact card_eq_12_24_60_of_three_reciprocals hb hc ha hbc hca hN ha_nh (by linarith)
      · exact card_eq_12_24_60_of_three_reciprocals hc hb ha hcb hba hN ha_nh (by linarith)

private lemma natCard_mem_12_24_60_of_fixedBy_two {G S : Type*}
    [Group G] [Fintype G] [Finite S] [MulAction G S]
    (hG2 : 2 ≤ Fintype.card G)
    (hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hS_act : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x)
    (hidx_gt2 : ∀ x : S, 2 < (MulAction.stabilizer G x).index) :
    Fintype.card G = 12 ∨ Fintype.card G = 24 ∨ Fintype.card G = 60 := by
  classical
  let Ω := Quotient (MulAction.orbitRel G S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hform := Matrix.SpecialLinearGroup.burnside_generalized_orbit_formula
    (G := G) (X := S) ∅ (by simp) (by simp) (fun g hg _ ↦ hS_fix2 g hg)
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hform
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    obtain ⟨g, hg1, hgx⟩ := hS_act ω.out
    have : Nontrivial (MulAction.stabilizer G ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hstab_pos : ∀ ω : Ω, 0 < Nat.card (MulAction.stabilizer G ω.out) := fun ω ↦ by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hstab_lt_G : ∀ ω : Ω, Nat.card (MulAction.stabilizer G ω.out) < Fintype.card G := fun ω ↦ by
    have := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Nat.card_eq_fintype_card (α := G)] at this
    have := hidx_gt2 ω.out; have := hstab_pos ω; nlinarith
  have hstab_not_half : ∀ ω : Ω,
      Fintype.card G ≠ 2 * Nat.card (MulAction.stabilizer G ω.out) := fun ω h2 ↦ by
    have := Subgroup.card_mul_index (MulAction.stabilizer G ω.out)
    rw [Nat.card_eq_fintype_card (α := G), h2] at this
    have := hidx_gt2 ω.out; have := hstab_pos ω; nlinarith
  have hΩ_le3 : Fintype.card Ω ≤ 3 := by
    have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
        ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
      calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
            have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer G ω.out) := by
              exact_mod_cast hstab_ge2 ω
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
    have hpos : (0 : ℚ) < 2 / (Fintype.card G : ℚ) := by
      have := Fintype.card_pos (α := G); positivity
    have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
    omega
  have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
    by_contra hlt2; push Not at hlt2
    have h1_le : (1 : ℚ) ≤ (2 : ℚ) - 2 / (Fintype.card G : ℚ) := by
      have : (2 : ℚ) ≤ Fintype.card G := by exact_mod_cast hG2
      linarith [(div_le_one (by linarith : (0 : ℚ) < Fintype.card G)).mpr this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fintype.card Ω ≤ 1) with h0 | h1
    · have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h0
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hform; linarith
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h1
      have hsum1 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) =
          1 - 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) := by
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_one]
      have hpos : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer G (e.symm 0).out) : ℚ) := by
        have := hstab_pos (e.symm 0); positivity
      linarith
  rcases (show Fintype.card Ω = 2 ∨ Fintype.card Ω = 3 by omega) with h2 | h3
  · exfalso; obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two] at hform
    have hlt0 := one_div_lt_one_div_of_lt (by exact_mod_cast hstab_pos (e.symm 0))
      (by exact_mod_cast hstab_lt_G (e.symm 0) : (Nat.card _ : ℚ) < Fintype.card G)
    have hlt1 := one_div_lt_one_div_of_lt (by exact_mod_cast hstab_pos (e.symm 1))
      (by exact_mod_cast hstab_lt_G (e.symm 1) : (Nat.card _ : ℚ) < Fintype.card G)
    linarith [show (2 : ℚ) / Fintype.card G = 1 / Fintype.card G + 1 / Fintype.card G by ring]
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h3
    set a := Nat.card (MulAction.stabilizer G (e.symm 0).out)
    set b := Nat.card (MulAction.stabilizer G (e.symm 1).out)
    set c := Nat.card (MulAction.stabilizer G (e.symm 2).out)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three] at hform
    exact card_eq_12_24_60_unordered (hstab_ge2 (e.symm 0)) (hstab_ge2 (e.symm 1))
      (hstab_ge2 (e.symm 2)) Fintype.card_pos (hstab_not_half (e.symm 0))
      (hstab_not_half (e.symm 1)) (hstab_not_half (e.symm 2)) (by linarith)

private lemma pow_factorization_eq {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hd : p ^ k ∣ n) (hnd : ¬ p ^ (k + 1) ∣ n) :
    p ^ n.factorization p = p ^ k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have hnot : ¬ k + 1 ≤ n.factorization p := fun h ↦
    hnd ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  rw [show n.factorization p = k by omega]

private lemma injective_toPermHom_quotient_of_isSimpleGroup {G : Type*} [Group G]
    [IsSimpleGroup G] {M : Subgroup G} (hM : M ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ M)) := by
  let φ := MulAction.toPermHom G (G ⧸ M)
  refine (MonoidHom.ker_eq_bot_iff φ).mp ?_
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
  · exact hbot
  · exfalso
    have hle : (⊤ : Subgroup G) ≤ M := fun g _ ↦ by
      have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
      have h1 : φ g (QuotientGroup.mk (1 : G) : G ⧸ M) = QuotientGroup.mk (1 : G) := by
        rw [MonoidHom.mem_ker.mp hg]; rfl
      have h2 : (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk (1 : G) := by
        simpa [φ, MulAction.toPermHom_apply] using h1
      exact M.inv_mem (QuotientGroup.eq.mp h2) |> fun h ↦ by simpa using h
    exact hM (top_le_iff.mp hle)

private lemma natCard_dvd_index_factorial_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {M : Subgroup G} (hM : M ≠ ⊤) :
    Nat.card G ∣ M.index.factorial := by
  have hinj := injective_toPermHom_quotient_of_isSimpleGroup hM
  have hcard_eq : Nat.card G = Nat.card (MulAction.toPermHom G (G ⧸ M)).range :=
    Nat.card_congr (Equiv.ofBijective (MulAction.toPermHom G (G ⧸ M)).rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
        (MulAction.toPermHom G (G ⧸ M)).rangeRestrict_surjective⟩)
  rw [hcard_eq]
  have hdvd := Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ M)).range
  rwa [Nat.card_perm, ← Subgroup.index_eq_card] at hdvd

private lemma natCard_ne_12_and_ne_24_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] : Nat.card G ≠ 12 ∧ Nat.card G ≠ 24 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hkill : ∀ k : ℕ, (k = 2 ∨ k = 3) → Nat.card G = 2 ^ k * 3 → False := fun k hk hcard ↦ by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have hP : Nat.card P = 2 ^ k := by
      rw [P.card_eq_multiplicity, hcard]
      rcases hk with rfl | rfl
      · exact pow_factorization_eq Nat.prime_two (n := 12) (k := 2) (by decide) (by decide)
          (by decide)
      · exact pow_factorization_eq Nat.prime_two (n := 24) (k := 3) (by decide) (by decide)
          (by decide)
    have hidx : P.toSubgroup.index = 3 := by
      have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) (by linarith)
    have hM : P.toSubgroup ≠ ⊤ := fun ht ↦ by rw [ht, Subgroup.index_top] at hidx; omega
    have hdvd := natCard_dvd_index_factorial_of_isSimpleGroup hM; rw [hcard, hidx] at hdvd
    rcases hk with rfl | rfl <;> exact absurd hdvd (by decide)
  exact ⟨fun h ↦ hkill 2 (Or.inl rfl) h, fun h ↦ hkill 3 (Or.inr rfl) h⟩

private lemma card_biUnion_sylow_erase_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p k : ℕ} [∀ P : Sylow p G, DecidablePred (· ∈ P.toSubgroup)]
    (hP : ∀ P : Sylow p G, Nat.card P = k)
    (hdisj : ∀ P₁ P₂ : Sylow p G, P₁ ≠ P₂ → P₁.toSubgroup ⊓ P₂.toSubgroup = ⊥) :
    ((Finset.univ : Finset (Sylow p G)).biUnion
      fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1).card =
      Nat.card (Sylow p G) * (k - 1) := by
  let f : Sylow p G → Finset G := fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1
  have hf_card : ∀ P : Sylow p G, (f P).card = k - 1 := fun P ↦ by
    have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ P.toSubgroup) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.toSubgroup.one_mem⟩
    rw [Finset.card_erase_of_mem h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hP P]
  have hf_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G))) f := by
    intro P₁ _ P₂ _ hne; change _root_.Disjoint (f P₁) (f P₂); rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_erase.mp hx1; have h2 := Finset.mem_erase.mp hx2
    have hmem : x ∈ P₁.toSubgroup ⊓ P₂.toSubgroup :=
      ⟨(Finset.mem_filter.mp h1.2).2, (Finset.mem_filter.mp h2.2).2⟩
    rw [hdisj P₁ P₂ hne, Subgroup.mem_bot] at hmem; exact h1.1 hmem
  change (Finset.univ.biUnion f).card = _
  rw [Finset.card_biUnion hf_disj, Finset.sum_congr rfl (fun P _ ↦ hf_card P),
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

private lemma exists_sylow_two_inter_ne_bot_of_card_60 {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60)
    (hP2 : ∀ P : Sylow 2 G, Nat.card P = 4) (hn2 : Nat.card (Sylow 2 G) = 15)
    (hP5 : ∀ P : Sylow 5 G, Nat.card P = 5) (hn5 : Nat.card (Sylow 5 G) = 6) :
    ∃ P₁ P₂ : Sylow 2 G, P₁ ≠ P₂ ∧ (P₁.toSubgroup ⊓ P₂.toSubgroup) ≠ ⊥ := by
  classical
  cases nonempty_fintype G
  by_contra hdisj_all; push Not at hdisj_all
  let f2 : Sylow 2 G → Finset G := fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1
  let f5 : Sylow 5 G → Finset G := fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1
  have hdisj5 : ∀ P₁ P₂ : Sylow 5 G, P₁ ≠ P₂ → P₁.toSubgroup ⊓ P₂.toSubgroup = ⊥ := by
    intro P₁ P₂ hne; let D := P₁.toSubgroup ⊓ P₂.toSubgroup
    have hdvd : Nat.card D ∣ 5 := by rw [← hP5 P₁]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with hD1 | hD5
    · exact Subgroup.eq_bot_of_card_eq D hD1
    · exfalso
      have heq1 := Subgroup.eq_of_le_of_card_ge (inf_le_left : D ≤ P₁.toSubgroup)
        (by rw [hD5, hP5 P₁])
      have heq2 := Subgroup.eq_of_le_of_card_ge (inf_le_right : D ≤ P₂.toSubgroup)
        (by rw [hD5, hP5 P₂])
      exact hne (Sylow.ext (heq1.symm.trans heq2))
  have hS2_card : (Finset.univ.biUnion f2).card = 45 := by
    rw [card_biUnion_sylow_erase_one hP2 hdisj_all, hn2]
  have hS5_card : (Finset.univ.biUnion f5).card = 24 := by
    rw [card_biUnion_sylow_erase_one hP5 hdisj5, hn5]
  have hdisj25 : _root_.Disjoint (Finset.univ.biUnion f2) (Finset.univ.biUnion f5) := by
    rw [Finset.disjoint_left]; intro x hx2 hx5
    obtain ⟨P2, _, hP2x⟩ := Finset.mem_biUnion.mp hx2
    obtain ⟨P5, _, hP5x⟩ := Finset.mem_biUnion.mp hx5
    have h1 := Finset.mem_erase.mp hP2x; have h2 := Finset.mem_erase.mp hP5x
    have hd2 : orderOf x ∣ 4 :=
      hP2 P2 ▸ Subgroup.orderOf_dvd_natCard _ (Finset.mem_filter.mp h1.2).2
    have hd5 : orderOf x ∣ 5 :=
      hP5 P5 ▸ Subgroup.orderOf_dvd_natCard _ (Finset.mem_filter.mp h2.2).2
    have hord5 : orderOf x = 5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5).resolve_left
      (mt orderOf_eq_one_iff.mp h2.1)
    rw [hord5] at hd2; omega
  have hsum_le : (Finset.univ.biUnion f2).card + (Finset.univ.biUnion f5).card ≤ 60 := by
    rw [← Finset.card_union_of_disjoint hdisj25]
    exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, hcard])
  omega

private lemma normalizer_sylow_two_inter_index_five {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hcard : Nat.card G = 60)
    (hidx_ge5 : ∀ M : Subgroup G, M ≠ ⊤ → 5 ≤ M.index)
    (hP2 : ∀ P : Sylow 2 G, Nat.card P = 4)
    {P₁ P₂ : Sylow 2 G} (hPne : P₁ ≠ P₂) (hDne : (P₁.toSubgroup ⊓ P₂.toSubgroup) ≠ ⊥) :
    (Subgroup.normalizer ((P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) : Set G)).index = 5 := by
  let D : Subgroup G := P₁.toSubgroup ⊓ P₂.toSubgroup
  have hD_card : Nat.card D = 2 := by
    have hdvd : Nat.card D ∣ 4 := by rw [← hP2 P₁]; exact Subgroup.card_dvd_of_le inf_le_left
    have hgt1 : 1 < Nat.card D := by
      by_contra hle; exact hDne (Subgroup.eq_bot_of_card_eq D (le_antisymm (by omega) Nat.card_pos))
    have hlt4 : Nat.card D < 4 := by
      by_contra hge
      have h4 : Nat.card D = 4 := le_antisymm (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have heq1 := Subgroup.eq_of_le_of_card_ge (inf_le_left : D ≤ P₁.toSubgroup)
        (by rw [h4, hP2 P₁])
      have heq2 := Subgroup.eq_of_le_of_card_ge (inf_le_right : D ≤ P₂.toSubgroup)
        (by rw [h4, hP2 P₂])
      exact hPne (Sylow.ext (heq1.symm.trans heq2))
    have hle4 := Nat.le_of_dvd (by omega) hdvd
    have hne3 : Nat.card D ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
    omega
  have hle_norm : ∀ P : Sylow 2 G, D ≤ P.toSubgroup →
      P.toSubgroup ≤ Subgroup.normalizer (D : Set G) := fun P hDP ↦ by
    have hcardD : Nat.card (D.subgroupOf P.toSubgroup) = 2 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDP)).trans hD_card
    have hidx2 : (D.subgroupOf P.toSubgroup).index = 2 := by
      have hmul := Subgroup.card_mul_index (D.subgroupOf P.toSubgroup)
      rw [hcardD, hP2 P] at hmul; omega
    have hnorm := Subgroup.normal_of_index_eq_two hidx2
    intro g hg; rw [Subgroup.mem_normalizer_iff]; intro d; constructor
    · intro hd; exact hnorm.conj_mem ⟨d, hDP hd⟩ hd ⟨g, hg⟩
    · intro hd
      have h : (⟨g, hg⟩⁻¹ * ⟨g * d * g⁻¹, hDP hd⟩ * ⟨g, hg⟩ : P.toSubgroup) ∈
          D.subgroupOf P.toSubgroup := by
        simpa using hnorm.conj_mem ⟨g * d * g⁻¹, hDP hd⟩ hd ⟨g, hg⟩⁻¹
      rw [Subgroup.mem_subgroupOf] at h
      have hval : ((⟨g, hg⟩⁻¹ * ⟨g * d * g⁻¹, hDP hd⟩ * ⟨g, hg⟩ : P.toSubgroup) : G) = d := by
        change g⁻¹ * (g * d * g⁻¹) * g = d; group
      rwa [hval] at h
  have hP1_le := hle_norm P₁ inf_le_left; have hP2_le := hle_norm P₂ inf_le_right
  have hND_ne_top : Subgroup.normalizer (D : Set G) ≠ ⊤ := fun htop ↦ by
    have : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hb | ht
    · rw [hb, Subgroup.card_bot] at hD_card; omega
    · rw [ht, Subgroup.card_top, hcard] at hD_card; omega
  have h4_dvd_ND : 4 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
    rw [← hP2 P₁]; exact Subgroup.card_dvd_of_le hP1_le
  have h4_lt_ND : 4 < Nat.card (Subgroup.normalizer (D : Set G)) := by
    by_contra hle
    have h4 : Nat.card (Subgroup.normalizer (D : Set G)) = 4 :=
      le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h4_dvd_ND)
    have heq1 := Subgroup.eq_of_le_of_card_ge hP1_le (by rw [h4, hP2 P₁])
    have heq2 := Subgroup.eq_of_le_of_card_ge hP2_le (by rw [h4, hP2 P₂])
    exact hPne (Sylow.ext (heq1.trans heq2.symm))
  have hND_idx_ge5 : 5 ≤ (Subgroup.normalizer (D : Set G)).index := hidx_ge5 _ hND_ne_top
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (D : Set G)); rw [hcard] at hmul
  obtain ⟨k, hk⟩ := h4_dvd_ND; rw [hk] at hmul
  have hk2 : 2 ≤ k := by omega
  have h15 : k * (Subgroup.normalizer (D : Set G)).index = 15 := by
    have : 4 * (k * (Subgroup.normalizer (D : Set G)).index) = 4 * 15 := by
      calc 4 * (k * (Subgroup.normalizer (D : Set G)).index)
          = 4 * k * (Subgroup.normalizer (D : Set G)).index := by ring
        _ = 4 * 15 := by rw [hmul]
    omega
  change (Subgroup.normalizer (D : Set G)).index = 5
  have hk_le3 : k ≤ 3 := by nlinarith
  interval_cases k <;> omega

private lemma exists_index_five_of_isSimpleGroup_card_60 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hcard : Nat.card G = 60) :
    ∃ M : Subgroup G, M.index = 5 := by
  classical
  cases nonempty_fintype G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hidx_ge5 : ∀ M : Subgroup G, M ≠ ⊤ → 5 ≤ M.index := fun M hMtop ↦ by
    by_contra hlt
    have hdvd := natCard_dvd_index_factorial_of_isSimpleGroup hMtop
    rw [hcard] at hdvd; have hle4 : M.index ≤ 4 := by omega
    interval_cases h : M.index <;> simp_all [Nat.factorial]
  have hP2 : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P ↦ P.card_eq_multiplicity.trans <|
    hcard ▸ pow_factorization_eq Nat.prime_two (n := 60) (k := 2)
      (by decide) (by decide) (by decide)
  have hP5 : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P ↦ P.card_eq_multiplicity.trans <|
    hcard ▸ pow_factorization_eq (p := 5) (n := 60) (k := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hge5_syl : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      1 < Nat.card P → Nat.card P < 60 → 5 ≤ Nat.card (Sylow p G) := by
    intro p _ P hP1 hP60; rw [P.card_eq_index_normalizer]; apply hidx_ge5; intro htop
    have : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · rw [hb, Subgroup.card_bot] at hP1; omega
    · rw [ht, Subgroup.card_top, hcard] at hP60; omega
  have hn2_cases : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have hidx : P.toSubgroup.index = 15 := by
      have := Subgroup.card_mul_index P.toSubgroup; rw [hP2 P, hcard] at this; omega
    have hdvd : Nat.card (Sylow 2 G) ∣ 15 := hidx ▸ P.card_dvd_index
    have hge5 := hge5_syl 2 P (by rw [hP2 P]; omega) (by rw [hP2 P]; omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : Nat.card (Sylow 2 G) <;> simp_all
  rcases hn2_cases with hn2_5 | hn2_15
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    exact ⟨Subgroup.normalizer (P : Set G), by rw [← P.card_eq_index_normalizer, hn2_5]⟩
  · have hn5_eq6 : Nat.card (Sylow 5 G) = 6 := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
      have hidx : P.toSubgroup.index = 12 := by
        have := Subgroup.card_mul_index P.toSubgroup; rw [hP5 P, hcard] at this; omega
      have hdvd : Nat.card (Sylow 5 G) ∣ 12 := hidx ▸ P.card_dvd_index
      have hmod := card_sylow_modEq_one 5 G
      have hge5 := hge5_syl 5 P (by rw [hP5 P]; omega) (by rw [hP5 P]; omega)
      have hle := Nat.le_of_dvd (by omega) hdvd; rw [Nat.ModEq] at hmod
      interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
    obtain ⟨P₁, P₂, hPne, hDne⟩ :=
      exists_sylow_two_inter_ne_bot_of_card_60 hcard hP2 hn2_15 hP5 hn5_eq6
    exact ⟨Subgroup.normalizer ((P₁.toSubgroup ⊓ P₂.toSubgroup : Subgroup G) : Set G),
      normalizer_sylow_two_inter_index_five hcard hidx_ge5 hP2 hPne hDne⟩

private lemma nonempty_mulEquiv_alternatingGroup_fin_five_of_index_five
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (hcard : Nat.card G = 60)
    {M : Subgroup G} (hMidx : M.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  cases nonempty_fintype G
  have hQcard : Nat.card (G ⧸ M) = 5 := by rw [← Subgroup.index_eq_card, hMidx]
  let e : (G ⧸ M) ≃ Fin 5 := Finite.equivFinOfCardEq hQcard
  let pc : Equiv.Perm (G ⧸ M) ≃* Equiv.Perm (Fin 5) :=
    { toEquiv := Equiv.permCongr e
      map_mul' := fun a b ↦ by ext x; simp [Equiv.permCongr_apply] }
  let φ : G →* Equiv.Perm (Fin 5) := pc.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ M))
  have hM : M ≠ ⊤ := fun htop ↦ by rw [htop, Subgroup.index_top] at hMidx; omega
  have hinj : Function.Injective φ :=
    pc.injective.comp (injective_toPermHom_quotient_of_isSimpleGroup hM)
  have hle_alt : φ.range ≤ alternatingGroup (Fin 5) := fun σ hσ ↦ by
    by_contra hnot
    let Kker : Subgroup G := (Equiv.Perm.sign.comp φ).ker
    have := (Equiv.Perm.sign.comp φ).normal_ker
    have hKne_top : Kker ≠ ⊤ := fun htop ↦ by
      obtain ⟨g, rfl⟩ := hσ
      have hg : g ∈ Kker := by rw [htop]; exact Subgroup.mem_top g
      exact hnot (Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hg))
    have hKbot : Kker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal Kker).resolve_right hKne_top
    have hle2 := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp hKbot)
    have hZ2 : Nat.card (ℤˣ) = 2 := by
      have e2 : ℤˣ ≃ Bool :=
        { toFun := fun u ↦ decide (u = 1)
          invFun := fun b ↦ if b then 1 else -1
          left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
          right_inv := fun b ↦ by cases b <;> decide }
      rw [Nat.card_congr e2]; simp
    rw [hcard, hZ2] at hle2; omega
  let ψ : G →* alternatingGroup (Fin 5) := φ.codRestrict (alternatingGroup (Fin 5))
    fun g ↦ hle_alt ⟨g, rfl⟩
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  exact ⟨MulEquiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr
    ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
      by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hA5_card]⟩)⟩

/-- **Klein's theorem on finite non-abelian simple subgroups of `PGL(2, ℂ)`**: every finite
non-abelian simple group admitting an injective homomorphism into `PGL(2, ℂ)` is isomorphic to the
alternating group `alternatingGroup (Fin 5)`. -/
theorem exists_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    (φ : G →* Matrix.ProjGenLinGroup (Fin 2) ℂ) (hφ : Function.Injective φ) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  cases nonempty_fintype G
  let ψ : G →* PSL(2, ℂ) :=
    (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)).toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ :=
    (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (n := Fin 2) (F := ℂ)).injective.comp
      hφ
  let _ : MulAction G (OnePoint ℂ) := MulAction.compHom (OnePoint ℂ) ψ
  have hfix2_full : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy (OnePoint ℂ) (ψ g)) = 2 := by
    intro g hg1
    have hψne : ψ g ≠ 1 := fun h ↦ hg1 (hψ_inj (h.trans (map_one ψ).symm))
    have hfin : orderOf (ψ g) ≠ 0 :=
      (orderOf_pos_iff.mpr (ψ.isOfFinOrder (isOfFinOrder_of_finite g))).ne'
    have hnpar : ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ψ g) :=
      fun hp ↦ hfin hp.orderOf_eq_zero
    exact (Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed hψne).2 hnpar
  let S : Set (OnePoint ℂ) := { x : OnePoint ℂ | ∃ g : G, g ≠ 1 ∧ g • x = x }
  have hS_fin : S.Finite := Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite ({ g : G | g ≠ 1 } : Set G)) fun g hg ↦
      Set.finite_of_ncard_pos (by rw [← Nat.card_coe_set_eq, hfix2_full g hg]; omega))
    fun x ⟨g, hg1, hgx⟩ ↦ Set.mem_biUnion hg1 hgx
  let _ : Finite S := hS_fin.to_subtype
  let _ : MulAction G S :=
    { smul := fun g x ↦ ⟨g • x.1, by
        obtain ⟨h, hh1, hhx⟩ := x.2
        exact ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
            _ = 1 := by rw [h1]; group), by simp only [mul_smul, inv_smul_smul, hhx]⟩⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
  have hS_fix2 : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2 := fun g hg1 ↦ by
    rw [← hfix2_full g hg1]
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : MulAction.fixedBy S g ↦
        (⟨x.1.1, congrArg Subtype.val x.2⟩ : MulAction.fixedBy (OnePoint ℂ) (ψ g)))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (fun z : MulAction.fixedBy (OnePoint ℂ) (ψ g) ↦ z.1) h)),
       fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩)
  have hS_act : ∀ x : S, ∃ g : G, g ≠ 1 ∧ g • x = x := fun x ↦
    let ⟨g, hg1, hgx⟩ := x.2; ⟨g, hg1, Subtype.ext hgx⟩
  have hidx_gt2 : ∀ x : S, 2 < (MulAction.stabilizer G x).index := fun x ↦ by
    by_contra hle; push Not at hle
    have hstab_eq : MulAction.stabilizer G x =
        (@MulAction.stabilizer G (OnePoint ℂ) _ (MulAction.compHom (OnePoint ℂ) ψ) x.1) := by
      ext g; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    rw [hstab_eq] at hle
    exact hnc (isMulCommutative_of_stab_index_le_two_psl2_complex ψ hψ_inj hle)
  have hG2 : 2 ≤ Fintype.card G := (inferInstance : IsSimpleGroup G).toNontrivial |>
    fun _ ↦ Fintype.one_lt_card
  have hcard_mem := natCard_mem_12_24_60_of_fixedBy_two hG2 hS_fix2 hS_act hidx_gt2
  rw [← Nat.card_eq_fintype_card] at hcard_mem
  have hne := natCard_ne_12_and_ne_24_of_isSimpleGroup (G := G)
  have hcard60 : Nat.card G = 60 := by omega
  obtain ⟨M, hM⟩ := exists_index_five_of_isSimpleGroup_card_60 hcard60
  exact nonempty_mulEquiv_alternatingGroup_fin_five_of_index_five hcard60 hM

/-- **Klein's theorem (subgroup form)**: every finite non-abelian simple subgroup of `PGL(2, ℂ)` is
isomorphic to `alternatingGroup (Fin 5)`. -/
theorem nonempty_mulEquiv_alternatingGroup_fin_five_of_subgroup
    (G : Subgroup (Matrix.ProjGenLinGroup (Fin 2) ℂ))
    [Finite G] [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) :=
  exists_mulEquiv_alternatingGroup_fin_five_of_isSimpleGroup hnc G.subtype G.subtype_injective

end Matrix.ProjectiveLinearGroup
