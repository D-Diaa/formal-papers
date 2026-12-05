/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homeomorph.Gluing
public import PaperLib.Topology.Homeomorph.Support
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Real

/-!
# Montesinos $\mathrm{SL}_2(\mathbb{Z})$ Parity and Closed-Piece Collar Gluing

This module provides Montesinos $\mathrm{SL}_2(\mathbb{Z})$ parity for lens-space slopes and
closed-piece / collar-gluing homeomorphism helpers on top of
`PaperLib.Topology.Homeomorph.{Gluing, Support}`.

## Main declarations

* `PaperLib.Matrix.HasEvenEntrySum`, `PaperLib.Matrix.SpecialLinearGroup.IsMontesinosEven`,
  `PaperLib.Matrix.SpecialLinearGroup.isMontesinosEven_iff_even_diag_or_offDiag`,
  `PaperLib.Matrix.SpecialLinearGroup.isMontesinosEven_iff_even_mul`,
  `PaperLib.Matrix.SpecialLinearGroup.montesinosEvenSubgroup`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_isMontesinosEven_colZero_iff`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_isMontesinosEven_lensSpace`.
* `PaperLib.Homeomorph.glueOfClosed`, `PaperLib.Homeomorph.extendByIdOfClosed`,
  `PaperLib.Homeomorph.extendByIdOfClosedMulEquiv`, `PaperLib.Homeomorph.extendByIdOfClosedHom`,
  `PaperLib.Homeomorph.glueTwistAbsorb`, `PaperLib.Homeomorph.glueTwistSymm`,
  `PaperLib.Homeomorph.glueTwistConjugate`, `PaperLib.Homeomorph.extendCollarHomeomorph`.
-/

public section

open Set Topology

/-! ### 1. Montesinos $\mathrm{SL}_2(\mathbb{Z})$ Parity and Lens-Space Bézout Parity -/

namespace PaperLib.Matrix

open scoped _root_.Matrix

/-- A `2 × 2` integer matrix has even entry sum if `A 0 0 + A 0 1 + A 1 0 + A 1 1` is even. -/
def HasEvenEntrySum (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Even (A 0 0 + A 0 1 + A 1 0 + A 1 1)

@[simp, grind =] theorem hasEvenEntrySum_iff (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) :
    HasEvenEntrySum A ↔ Even (A 0 0 + A 0 1 + A 1 0 + A 1 1) := by rfl

theorem hasEvenEntrySum_one :
    HasEvenEntrySum (1 : _root_.Matrix (Fin 2) (Fin 2) ℤ) := ⟨1, by simp⟩

theorem hasEvenEntrySum_neg (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) :
    HasEvenEntrySum (-A) ↔ HasEvenEntrySum A := by
  simp only [hasEvenEntrySum_iff, _root_.Matrix.neg_apply]
  rw [show -A 0 0 + -A 0 1 + -A 1 0 + -A 1 1 = -(A 0 0 + A 0 1 + A 1 0 + A 1 1) by ring, even_neg]

theorem hasEvenEntrySum_transpose (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) :
    HasEvenEntrySum Aᵀ ↔ HasEvenEntrySum A := by
  simp only [hasEvenEntrySum_iff, _root_.Matrix.transpose_apply]
  rw [show A 0 0 + A 1 0 + A 0 1 + A 1 1 = A 0 0 + A 0 1 + A 1 0 + A 1 1 by ring]

namespace SpecialLinearGroup

/-- An element `A ∈ SL₂(ℤ)` is *Montesinos-even* if the sum of its four entries is even. -/
def IsMontesinosEven (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  HasEvenEntrySum (A : _root_.Matrix (Fin 2) (Fin 2) ℤ)

@[simp, grind =] theorem isMontesinosEven_iff (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsMontesinosEven A ↔ Even (A 0 0 + A 0 1 + A 1 0 + A 1 1) := by rfl

private lemma det_fin_two_eq_one (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.prop; rwa [_root_.Matrix.det_fin_two] at h

private lemma mod_two_det_one {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ((a % 2) * (d % 2) - (b % 2) * (c % 2)) % 2 = 1 % 2 := by
  have h1 : (a % 2) * (d % 2) - (b % 2) * (c % 2) ≡ a * d - b * c [ZMOD 2] :=
    ((Int.mod_modEq a 2).mul (Int.mod_modEq d 2)).sub
      ((Int.mod_modEq b 2).mul (Int.mod_modEq c 2))
  rwa [hdet] at h1

/-- On `SL₂(ℤ)`, Montesinos parity holds iff either both diagonal entries are even or both
off-diagonal entries are even. -/
theorem isMontesinosEven_iff_even_diag_or_offDiag
    (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsMontesinosEven A ↔
      (Even (A 0 0) ∧ Even (A 1 1)) ∨ (Even (A 0 1) ∧ Even (A 1 0)) := by
  have hmod := mod_two_det_one (det_fin_two_eq_one A)
  rw [isMontesinosEven_iff]; simp only [Int.even_iff]
  rcases Int.emod_two_eq_zero_or_one (A 0 0) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (A 0 1) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 0) with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 1) with hd | hd <;>
  simp only [ha, hb, hc, hd] at hmod <;> omega

/-- On `SL₂(ℤ)`, Montesinos parity holds iff both column entry products are even. -/
theorem isMontesinosEven_iff_even_mul (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsMontesinosEven A ↔ Even (A 0 0 * A 1 0) ∧ Even (A 0 1 * A 1 1) := by
  have hmod := mod_two_det_one (det_fin_two_eq_one A)
  rw [isMontesinosEven_iff_even_diag_or_offDiag, Int.even_mul, Int.even_mul]
  simp only [Int.even_iff]
  rcases Int.emod_two_eq_zero_or_one (A 0 0) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (A 0 1) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 0) with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 1) with hd | hd <;>
  simp only [ha, hb, hc, hd] at hmod <;> omega

theorem isMontesinosEven_one :
    IsMontesinosEven (1 : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) := hasEvenEntrySum_one

theorem isMontesinosEven_neg (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsMontesinosEven (-A) ↔ IsMontesinosEven A :=
  hasEvenEntrySum_neg (A : _root_.Matrix (Fin 2) (Fin 2) ℤ)

theorem isMontesinosEven_inv (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsMontesinosEven A⁻¹ ↔ IsMontesinosEven A := by
  have hinv : A⁻¹ 0 0 + A⁻¹ 0 1 + A⁻¹ 1 0 + A⁻¹ 1 1 =
      (A 0 0 + A 0 1 + A 1 0 + A 1 1) - 2 * (A 0 1 + A 1 0) := by
    rw [_root_.Matrix.SpecialLinearGroup.SL2_inv_expl A]; simp; ring
  rw [isMontesinosEven_iff, isMontesinosEven_iff, hinv, Int.even_sub]; simp

/-- Montesinos parity is closed under multiplication in `SL₂(ℤ)`. -/
theorem IsMontesinosEven.mul {A B : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : IsMontesinosEven A) (hB : IsMontesinosEven B) : IsMontesinosEven (A * B) := by
  rw [isMontesinosEven_iff_even_diag_or_offDiag] at hA hB ⊢
  simp only [_root_.Matrix.SpecialLinearGroup.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  rcases hA with ⟨hA00, hA11⟩ | ⟨hA01, hA10⟩ <;> rcases hB with ⟨hB00, hB11⟩ | ⟨hB01, hB10⟩
  · exact Or.inr ⟨(hA00.mul_right _).add (hB11.mul_left _),
      (hB00.mul_left _).add (hA11.mul_right _)⟩
  · exact Or.inl ⟨(hA00.mul_right _).add (hB10.mul_left _),
      (hB01.mul_left _).add (hA11.mul_right _)⟩
  · exact Or.inl ⟨(hB00.mul_left _).add (hA01.mul_right _),
      (hA10.mul_right _).add (hB11.mul_left _)⟩
  · exact Or.inr ⟨(hB01.mul_left _).add (hA01.mul_right _),
      (hA10.mul_right _).add (hB10.mul_left _)⟩

/-- The Montesinos-even (theta) subgroup `Γ_θ ≤ SL₂(ℤ)` of matrices with even entry sum. -/
def montesinosEvenSubgroup : Subgroup (_root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {A | IsMontesinosEven A}
  one_mem' := isMontesinosEven_one
  mul_mem' hA hB := hA.mul hB
  inv_mem' hA := (isMontesinosEven_inv _).mpr hA

@[simp, grind =] theorem mem_montesinosEvenSubgroup_iff
    {A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ} :
    A ∈ montesinosEvenSubgroup ↔ IsMontesinosEven A := by rfl

/-- Every Montesinos-even matrix in `SL₂(ℤ)` has odd first-column sum `A 0 0 + A 1 0`. -/
theorem odd_colZero_add_of_isMontesinosEven {A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : IsMontesinosEven A) : Odd (A 0 0 + A 1 0) := by
  have hmod := mod_two_det_one (det_fin_two_eq_one A)
  rw [isMontesinosEven_iff_even_diag_or_offDiag] at hA
  simp only [Int.even_iff, Int.odd_iff] at hA ⊢
  rcases Int.emod_two_eq_zero_or_one (A 0 0) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (A 0 1) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 0) with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one (A 1 1) with hd | hd <;>
  simp only [ha, hb, hc, hd] at hmod hA <;> omega

/-- The first column of any matrix in `SL₂(ℤ)` is coprime. -/
theorem gcd_colZero_eq_one (A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Int.gcd (A 0 0) (A 1 0) = 1 := by
  have hdvd : (Int.gcd (A 0 0) (A 1 0) : ℤ) ∣ 1 := by
    have hsub : (Int.gcd (A 0 0) (A 1 0) : ℤ) ∣ A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    rwa [det_fin_two_eq_one A] at hsub
  exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hdvd)

private def mkSL2 (a b c d : ℤ) (h : a * d - b * c = 1) :
    _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨_root_.Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d,
    by simp [_root_.Matrix.det_fin_two, h]⟩

/-- **Montesinos `SL₂(ℤ)` Bézout parity existence**: given coprime integers `p, q` with
`Odd (p + q)`, there exists a Montesinos-even `A ∈ SL₂(ℤ)` with first column `(p, q)`. -/
theorem exists_isMontesinosEven_of_gcd_eq_one_of_odd_add {p q : ℤ}
    (hgcd : Int.gcd p q = 1) (hodd : Odd (p + q)) :
    ∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsMontesinosEven A ∧ A 0 0 = p ∧ A 1 0 = q := by
  have hbez : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
    have h := Int.gcd_eq_gcd_ab p q; rw [hgcd] at h; simpa using h.symm
  let pStar : ℤ := Int.gcdA p q; let qStar : ℤ := -Int.gcdB p q
  have hdet1 : p * pStar - qStar * q = 1 := by dsimp only [pStar, qStar]; linarith
  have hdet2 : p * (pStar + q) - (qStar + p) * q = 1 := by linarith
  rcases Int.even_or_odd (p + qStar + q + pStar) with hev | hodd1
  · refine ⟨mkSL2 p qStar q pStar hdet1, ?_, rfl, rfl⟩
    rw [isMontesinosEven_iff]; simpa [mkSL2] using hev
  · refine ⟨mkSL2 p (qStar + p) q (pStar + q) hdet2, ?_, rfl, rfl⟩
    rw [isMontesinosEven_iff]
    have hsum : p + (qStar + p) + q + (pStar + q) = (p + qStar + q + pStar) + (p + q) := by ring
    simpa [mkSL2, hsum] using hodd1.add_odd hodd

/-- Exact characterization of first columns of Montesinos-even matrices in `SL₂(ℤ)`. -/
theorem exists_isMontesinosEven_colZero_iff (p q : ℤ) :
    (∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
        IsMontesinosEven A ∧ A 0 0 = p ∧ A 1 0 = q) ↔
      Int.gcd p q = 1 ∧ Odd (p + q) :=
  ⟨fun ⟨A, hA, hp, hq⟩ ↦ ⟨hp ▸ hq ▸ gcd_colZero_eq_one A,
      hp ▸ hq ▸ odd_colZero_add_of_isMontesinosEven hA⟩,
   fun ⟨hgcd, hodd⟩ ↦ exists_isMontesinosEven_of_gcd_eq_one_of_odd_add hgcd hodd⟩

/-- For any coprime `p, q`, at least one of `(p, q)` and `(p, p + q)` is coprime with odd sum. -/
theorem exists_odd_add_lensSpace_rep {p q : ℤ} (hgcd : Int.gcd p q = 1) :
    ∃ q' : ℤ, (q' = q ∨ q' = p + q) ∧ Int.gcd p q' = 1 ∧ Odd (p + q') := by
  rcases Int.even_or_odd (p + q) with hev | hodd
  · refine ⟨p + q, Or.inr rfl, by rw [add_comm, Int.gcd_add_self_right, hgcd], ?_⟩
    rcases Int.even_or_odd q with ⟨q', rfl⟩ | ⟨q', rfl⟩
    · exfalso; rcases hev with ⟨k, hk⟩
      have hbez : (1 : ℤ) = p * Int.gcdA p (q' + q') + (q' + q') * Int.gcdB p (q' + q') := by
        have h := Int.gcd_eq_gcd_ab p (q' + q'); rw [hgcd] at h; simpa using h
      generalize Int.gcdA p (q' + q') = a, Int.gcdB p (q' + q') = b at hbez
      have hp : p = 2 * (k - q') := by omega
      rw [hp] at hbez
      have h2 : (1 : ℤ) = 2 * ((k - q') * a + q' * b) := by linarith
      omega
    · exact ⟨p + q', by ring⟩
  · exact ⟨q, Or.inl rfl, hgcd, hodd⟩

/-- **Lens-space Montesinos parity theorem**: for any coprime `p, q`, there exist
`q' ∈ {q, p + q}` and a Montesinos-even `A ∈ SL₂(ℤ)` with first column `(p, q')`. -/
theorem exists_isMontesinosEven_lensSpace {p q : ℤ} (hgcd : Int.gcd p q = 1) :
    ∃ q' : ℤ, ∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (q' = q ∨ q' = p + q) ∧ IsMontesinosEven A ∧ A 0 0 = p ∧ A 1 0 = q' := by
  obtain ⟨q', hq', hgcd', hodd'⟩ := exists_odd_add_lensSpace_rep hgcd
  obtain ⟨A, hA, h0, h1⟩ := exists_isMontesinosEven_of_gcd_eq_one_of_odd_add hgcd' hodd'
  exact ⟨q', A, hq', hA, h0, h1⟩

/-- The swap matrix `S = [[0, -1], [1, 0]] ∈ SL₂(ℤ)` witnesses `montesinosEvenSubgroup ≠ ⊥`. -/
theorem montesinosEvenSubgroup_ne_bot : montesinosEvenSubgroup ≠ ⊥ := by
  let S := mkSL2 0 (-1) 1 0 (by norm_num)
  have hS : S ∈ montesinosEvenSubgroup := ⟨0, by simp [S, mkSL2]⟩
  intro hbot; rw [hbot, Subgroup.mem_bot] at hS
  have h00 : S 0 0 = (1 : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0 :=
    congrArg (fun M : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ ↦ M 0 0) hS
  norm_num [S, mkSL2] at h00

/-- The shear matrix `T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)` witnesses `montesinosEvenSubgroup ≠ ⊤`. -/
theorem montesinosEvenSubgroup_ne_top : montesinosEvenSubgroup ≠ ⊤ := by
  let T := mkSL2 1 1 0 1 (by norm_num)
  have hT : ¬ IsMontesinosEven T := by
    rw [isMontesinosEven_iff]; rintro ⟨k, hk⟩; simp [T, mkSL2] at hk; omega
  intro htop; exact hT (by rw [← mem_montesinosEvenSubgroup_iff, htop]; trivial)

/-- Explicit Montesinos-even `SL₂(ℤ)` witnesses for `L(2, 1)`, `L(3, 1)` (via `(3, 4)`),
`L(3, 2)`, and `L(5, 2)`. -/
private theorem montesinosEven_lensSpace_witnesses :
    (∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsMontesinosEven A ∧ A 0 0 = 2 ∧ A 1 0 = 1) ∧
    (∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsMontesinosEven A ∧ A 0 0 = 3 ∧ A 1 0 = 4) ∧
    (∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsMontesinosEven A ∧ A 0 0 = 3 ∧ A 1 0 = 2) ∧
    (∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsMontesinosEven A ∧ A 0 0 = 5 ∧ A 1 0 = 2) :=
  ⟨⟨mkSL2 2 3 1 2 (by norm_num), ⟨4, by simp [mkSL2]⟩, rfl, rfl⟩,
   ⟨mkSL2 3 2 4 3 (by norm_num), ⟨6, by simp [mkSL2]⟩, rfl, rfl⟩,
   ⟨mkSL2 3 4 2 3 (by norm_num), ⟨6, by simp [mkSL2]⟩, rfl, rfl⟩,
   ⟨mkSL2 5 2 2 1 (by norm_num), ⟨5, by simp [mkSL2]⟩, rfl, rfl⟩⟩

end SpecialLinearGroup

end PaperLib.Matrix

/-! ### 2. Closed-Piece Homeomorphism Extension and Collar Gluing -/

namespace PaperLib.Homeomorph

open _root_.Homeomorph

section GlueOfClosed

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} {A' B' : Set Y}
  (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
  (hA' : IsClosed A') (hB' : IsClosed B') (hAB' : A' ∪ B' = univ)
  (e₁ : A ≃ₜ A') (e₂ : B ≃ₜ B')
  (h_agree : ∀ (x : X) (hxA : x ∈ A) (hxB : x ∈ B), (e₁ ⟨x, hxA⟩ : Y) = (e₂ ⟨x, hxB⟩ : Y))
  (h_seam₁ : ∀ x : A, (x : X) ∈ B ↔ (e₁ x : Y) ∈ B')

/-- Binary closed-cover gluing `X ≃ₜ Y` from `e₁ : A ≃ₜ A'` and `e₂ : B ≃ₜ B'` agreeing on
`A ∩ B` and preserving the seam `x ∈ B ↔ e₁ x ∈ B'`. -/
noncomputable def glueOfClosed : X ≃ₜ Y :=
  glueClosedUnion hA hB hAB hA' hB' hAB' e₁ e₂ h_agree fun y hyA' hyB' ↦ by
    let x : A := e₁.symm ⟨y, hyA'⟩
    have hx_eq : e₁ x = ⟨y, hyA'⟩ := e₁.apply_symm_apply ⟨y, hyA'⟩
    have hxB : (x : X) ∈ B := (h_seam₁ x).mpr (by simpa [hx_eq] using hyB')
    have he₂ : e₂ ⟨x, hxB⟩ = ⟨y, hyB'⟩ :=
      Subtype.ext <| (h_agree x x.2 hxB).symm.trans (congrArg Subtype.val hx_eq)
    exact (congrArg Subtype.val (e₂.symm_apply_eq.mpr he₂.symm)).symm

@[simp] theorem glueOfClosed_apply_left {x : X} (hx : x ∈ A) :
    glueOfClosed hA hB hAB hA' hB' hAB' e₁ e₂ h_agree h_seam₁ x = e₁ ⟨x, hx⟩ :=
  glueClosedUnion_apply_left _ _ _ _ _ _ _ _ _ _ hx

@[simp] theorem glueOfClosed_apply_right {x : X} (hx : x ∈ B) :
    glueOfClosed hA hB hAB hA' hB' hAB' e₁ e₂ h_agree h_seam₁ x = e₂ ⟨x, hx⟩ :=
  glueClosedUnion_apply_right _ _ _ _ _ _ _ _ _ _ hx

@[simp] theorem glueOfClosed_symm_apply_left {y : Y} (hy : y ∈ A') :
    (glueOfClosed hA hB hAB hA' hB' hAB' e₁ e₂ h_agree h_seam₁).symm y = e₁.symm ⟨y, hy⟩ :=
  glueClosedUnion_symm_apply_left _ _ _ _ _ _ _ _ _ _ hy

@[simp] theorem glueOfClosed_symm_apply_right {y : Y} (hy : y ∈ B') :
    (glueOfClosed hA hB hAB hA' hB' hAB' e₁ e₂ h_agree h_seam₁).symm y = e₂.symm ⟨y, hy⟩ :=
  glueClosedUnion_symm_apply_right _ _ _ _ _ _ _ _ _ _ hy

theorem eq_glueOfClosed_of_apply_eq {E : X ≃ₜ Y}
    (hE₁ : ∀ x : A, E x = e₁ x) (hE₂ : ∀ x : B, E x = e₂ x) :
    E = glueOfClosed hA hB hAB hA' hB' hAB' e₁ e₂ h_agree h_seam₁ :=
  eq_glueClosedUnion_of_apply_eq _ _ _ _ _ _ _ _ _ _ hE₁ hE₂

end GlueOfClosed

section ExtendByIdOfClosed

variable {X : Type*} [TopologicalSpace X] {A B : Set X}
  (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)

/-- Given a closed cover `A ∪ B = univ` of `X` and `φ : A ≃ₜ A` fixing `A ∩ B` pointwise,
`extendByIdOfClosed` extends `φ` by the identity on `B` to `X ≃ₜ X`. -/
noncomputable def extendByIdOfClosed (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) : X ≃ₜ X :=
  glueClosedUnion hA hB hAB hA hB hAB φ (_root_.Homeomorph.refl B) hφ fun x hxA hxB ↦
    congrArg Subtype.val (φ.symm_apply_eq.mpr (Subtype.ext (hφ x hxA hxB) : φ ⟨x, hxA⟩ = _).symm)

@[simp] theorem extendByIdOfClosed_apply_left (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) {x : X} (hx : x ∈ A) :
    extendByIdOfClosed hA hB hAB φ hφ x = φ ⟨x, hx⟩ :=
  glueClosedUnion_apply_left _ _ _ _ _ _ _ _ _ _ hx

@[simp] theorem extendByIdOfClosed_apply_right (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) {x : X} (hx : x ∈ B) :
    extendByIdOfClosed hA hB hAB φ hφ x = x :=
  glueClosedUnion_apply_right _ _ _ _ _ _ _ _ _ _ hx

@[simp] theorem extendByIdOfClosed_symm_apply_left (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) {x : X} (hx : x ∈ A) :
    (extendByIdOfClosed hA hB hAB φ hφ).symm x = φ.symm ⟨x, hx⟩ :=
  glueClosedUnion_symm_apply_left _ _ _ _ _ _ _ _ _ _ hx

@[simp] theorem extendByIdOfClosed_symm_apply_right (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) {x : X} (hx : x ∈ B) :
    (extendByIdOfClosed hA hB hAB φ hφ).symm x = x :=
  glueClosedUnion_symm_apply_right _ _ _ _ _ _ _ _ _ _ hx

theorem extendByIdOfClosed_mem_fixingSubgroup (φ : A ≃ₜ A)
    (hφ : ∀ (x : X) (hxA : x ∈ A), x ∈ B → (φ ⟨x, hxA⟩ : X) = x) :
    extendByIdOfClosed hA hB hAB φ hφ ∈ fixingSubgroup B :=
  mem_fixingSubgroup_iff.mpr fun _ hx ↦ extendByIdOfClosed_apply_right hA hB hAB φ hφ hx

private lemma image_eq_self_of_mem_fixingSubgroup_cover {A B : Set X} (hAB : A ∪ B = univ)
    {ψ : X ≃ₜ X} (hψ : ψ ∈ fixingSubgroup B) : ψ '' A = A := by
  have hfix : ∀ x ∈ B, ψ x = x := mem_fixingSubgroup_iff.mp hψ
  have hfix_inv : ∀ x ∈ B, ψ.symm x = x := fun x hx ↦ ψ.symm_apply_eq.mpr (hfix x hx).symm
  ext y; constructor
  · rintro ⟨x, hxA, rfl⟩; by_contra hnotA
    have hψB : ψ x ∈ B := (hAB.symm ▸ mem_univ (ψ x)).elim (fun h ↦ (hnotA h).elim) id
    exact hnotA ((by simpa using hfix_inv (ψ x) hψB : x = ψ x) ▸ hxA)
  · intro hyA; refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩; by_contra hnotA
    have hψB : ψ.symm y ∈ B := (hAB.symm ▸ mem_univ (ψ.symm y)).elim (fun h ↦ (hnotA h).elim) id
    exact hnotA ((by simpa using hfix (ψ.symm y) hψB : y = ψ.symm y) ▸ hyA)

/-- Extension by identity on `B` gives `fixingSubgroup ((↑) ⁻¹' B : Set A) ≃* fixingSubgroup B`. -/
noncomputable def extendByIdOfClosedMulEquiv :
    fixingSubgroup ((↑) ⁻¹' B : Set A) ≃* fixingSubgroup B where
  toFun φ := ⟨extendByIdOfClosed hA hB hAB φ.1 fun x hxA hxB ↦
      congrArg Subtype.val (mem_fixingSubgroup_iff.mp φ.2 ⟨x, hxA⟩ hxB),
    extendByIdOfClosed_mem_fixingSubgroup hA hB hAB φ.1 _⟩
  invFun ψ := ⟨restrictSetHomeomorph ψ.1 (image_eq_self_of_mem_fixingSubgroup_cover hAB ψ.2),
    mem_fixingSubgroup_iff.mpr fun x hxB ↦ Subtype.ext <| by
      rw [coe_restrictSetHomeomorph_apply]; exact mem_fixingSubgroup_iff.mp ψ.2 x.1 hxB⟩
  left_inv φ := by
    ext x; change (restrictSetHomeomorph _ _ x : X) = φ.1 x
    rw [coe_restrictSetHomeomorph_apply, extendByIdOfClosed_apply_left]
  right_inv ψ := by
    ext x; rcases hAB.symm ▸ mem_univ x with hxA | hxB
    · rw [extendByIdOfClosed_apply_left hA hB hAB _ _ hxA, coe_restrictSetHomeomorph_apply]
    · exact (extendByIdOfClosed_apply_right hA hB hAB _ _ hxB).trans
        (mem_fixingSubgroup_iff.mp ψ.2 x hxB).symm
  map_mul' φ₁ φ₂ := by
    ext x; rcases hAB.symm ▸ mem_univ x with hxA | hxB
    · change extendByIdOfClosed hA hB hAB (φ₁.1 * φ₂.1) _ x =
        extendByIdOfClosed hA hB hAB φ₁.1 _ (extendByIdOfClosed hA hB hAB φ₂.1 _ x)
      rw [extendByIdOfClosed_apply_left hA hB hAB (φ₁.1 * φ₂.1) _ hxA,
        extendByIdOfClosed_apply_left hA hB hAB φ₂.1 _ hxA,
        extendByIdOfClosed_apply_left hA hB hAB φ₁.1 _ (φ₂.1 ⟨x, hxA⟩).2]; rfl
    · change extendByIdOfClosed hA hB hAB (φ₁.1 * φ₂.1) _ x =
        extendByIdOfClosed hA hB hAB φ₁.1 _ (extendByIdOfClosed hA hB hAB φ₂.1 _ x)
      simp only [extendByIdOfClosed_apply_right hA hB hAB _ _ hxB]

/-- Injective group homomorphism extending `fixingSubgroup ((↑) ⁻¹' B : Set A)` into `X ≃ₜ X`. -/
noncomputable def extendByIdOfClosedHom : fixingSubgroup ((↑) ⁻¹' B : Set A) →* (X ≃ₜ X) :=
  (fixingSubgroup B).subtype.comp (extendByIdOfClosedMulEquiv hA hB hAB).toMonoidHom

@[simp] theorem extendByIdOfClosedHom_apply_left (φ : fixingSubgroup ((↑) ⁻¹' B : Set A))
    {x : X} (hx : x ∈ A) : extendByIdOfClosedHom hA hB hAB φ x = φ.1 ⟨x, hx⟩ :=
  extendByIdOfClosed_apply_left hA hB hAB φ.1 _ hx

@[simp] theorem extendByIdOfClosedHom_apply_right (φ : fixingSubgroup ((↑) ⁻¹' B : Set A))
    {x : X} (hx : x ∈ B) : extendByIdOfClosedHom hA hB hAB φ x = x :=
  extendByIdOfClosed_apply_right hA hB hAB φ.1 _ hx

theorem extendByIdOfClosedHom_injective : Function.Injective (extendByIdOfClosedHom hA hB hAB) :=
  Subtype.val_injective.comp (extendByIdOfClosedMulEquiv hA hB hAB).injective

end ExtendByIdOfClosed

section GlueTwistAbsorb

variable {S X₁ X₂ Y Y' : Type*} [TopologicalSpace S] [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y] [TopologicalSpace Y']
  {ι₁ : S → X₁} {ι₂ : S → X₂} {i₁ : X₁ → Y} {i₂ : X₂ → Y} {i₁' : X₁ → Y'} {i₂' : X₂ → Y'}
  (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) (hY : range i₁ ∪ range i₂ = univ)
  (hi₁' : IsClosedEmbedding i₁') (hi₂' : IsClosedEmbedding i₂')
  (hY' : range i₁' ∪ range i₂' = univ)
  (β : S ≃ₜ S) (βHat : X₂ ≃ₜ X₂) (hβHat : ∀ s : S, βHat (ι₂ s) = ι₂ (β s))
  (hseam : ∀ x₁ x₂, i₁ x₁ = i₂ x₂ ↔ ∃ s : S, ι₁ s = x₁ ∧ ι₂ s = x₂)
  (hseam' : ∀ x₁ x₂, i₁' x₁ = i₂' x₂ ↔ ∃ s : S, ι₁ (β s) = x₁ ∧ ι₂ s = x₂)

/-- **Boundary-twist absorption**: if `Y` is glued along `id`, `Y'` along `β : S ≃ₜ S`, and `β`
extends to `βHat : X₂ ≃ₜ X₂`, then gluing `refl X₁` and `βHat` yields `Y' ≃ₜ Y`. -/
noncomputable def glueTwistAbsorb : Y' ≃ₜ Y :=
  have hcomp : IsSeamCompatible i₁' i₂' i₁ i₂ (_root_.Homeomorph.refl X₁) βHat := by
    rw [isSeamCompatible_iff]; intro x₁ x₂; simp only [_root_.Homeomorph.refl_apply, id_eq]
    rw [hseam' x₁ x₂, hseam x₁ (βHat x₂)]
    exact ⟨fun ⟨s, h1, h2⟩ ↦ ⟨β s, h1, by rw [← h2, hβHat]⟩,
      fun ⟨s', h1, h2⟩ ↦ ⟨β.symm s', by simp [h1],
        βHat.injective (by rw [hβHat, β.apply_symm_apply, h2])⟩⟩
  hcomp.glue hi₁' hi₂' hY' hi₁ hi₂ hY

@[simp] theorem glueTwistAbsorb_apply_left (x₁ : X₁) :
    glueTwistAbsorb hi₁ hi₂ hY hi₁' hi₂' hY' β βHat hβHat hseam hseam' (i₁' x₁) = i₁ x₁ :=
  IsSeamCompatible.glue_apply_left _ _ _ _ _ _ _ x₁

@[simp] theorem glueTwistAbsorb_apply_right (x₂ : X₂) :
    glueTwistAbsorb hi₁ hi₂ hY hi₁' hi₂' hY' β βHat hβHat hseam hseam' (i₂' x₂) = i₂ (βHat x₂) :=
  IsSeamCompatible.glue_apply_right _ _ _ _ _ _ _ x₂

theorem glueTwistAbsorb_image_union (H₁ : Set X₁) (H₂ : Set X₂) :
    glueTwistAbsorb hi₁ hi₂ hY hi₁' hi₂' hY' β βHat hβHat hseam hseam' ''
      (i₁' '' H₁ ∪ i₂' '' H₂) = i₁ '' H₁ ∪ i₂ '' (βHat '' H₂) := by
  rw [image_union, ← image_comp, ← image_comp, ← image_comp]; congr 1 <;> ext y <;> simp

end GlueTwistAbsorb

section GlueTwistSymm

variable {S X₁ X₂ Y Y' : Type*} [TopologicalSpace S] [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y] [TopologicalSpace Y']
  {ι₁ : S → X₁} {ι₂ : S → X₂} {i₁ : X₁ → Y} {i₂ : X₂ → Y} {i₁' : X₁ → Y'} {i₂' : X₂ → Y'}
  (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) (hY : range i₁ ∪ range i₂ = univ)
  (hi₁' : IsClosedEmbedding i₁') (hi₂' : IsClosedEmbedding i₂')
  (hY' : range i₁' ∪ range i₂' = univ) (β : S ≃ₜ S)
  (hseam : ∀ x₁ x₂, i₁ x₁ = i₂ x₂ ↔ ∃ s : S, ι₁ (β s) = x₁ ∧ ι₂ s = x₂)
  (hseam' : ∀ x₁ x₂, i₁' x₁ = i₂' x₂ ↔ ∃ s : S, ι₁ s = x₁ ∧ ι₂ (β.symm s) = x₂)

/-- **Inversion symmetry of twisted gluing**: gluing along `ι₁ (β s) = ι₂ s` is canonically
homeomorphic to gluing along `ι₁ s = ι₂ (β⁻¹ s)`. -/
noncomputable def glueTwistSymm : Y ≃ₜ Y' :=
  have hcomp : IsSeamCompatible i₁ i₂ i₁' i₂'
      (_root_.Homeomorph.refl X₁) (_root_.Homeomorph.refl X₂) := by
    rw [isSeamCompatible_iff]; intro x₁ x₂
    simp only [_root_.Homeomorph.refl_apply, id_eq]; rw [hseam, hseam']
    exact ⟨fun ⟨s, h1, h2⟩ ↦ ⟨β s, h1, by simp [h2]⟩,
      fun ⟨s, h1, h2⟩ ↦ ⟨β.symm s, by simp [h1], h2⟩⟩
  hcomp.glue hi₁ hi₂ hY hi₁' hi₂' hY'

@[simp] theorem glueTwistSymm_apply_left (x₁ : X₁) :
    glueTwistSymm hi₁ hi₂ hY hi₁' hi₂' hY' β hseam hseam' (i₁ x₁) = i₁' x₁ :=
  IsSeamCompatible.glue_apply_left _ _ _ _ _ _ _ x₁

@[simp] theorem glueTwistSymm_apply_right (x₂ : X₂) :
    glueTwistSymm hi₁ hi₂ hY hi₁' hi₂' hY' β hseam hseam' (i₂ x₂) = i₂' x₂ :=
  IsSeamCompatible.glue_apply_right _ _ _ _ _ _ _ x₂

end GlueTwistSymm

section GlueTwistConjugate

variable {S X₁ X₂ Y : Type*} [TopologicalSpace S] [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y] {ι₁ : S → X₁} {ι₂ : S → X₂} {i₁ : X₁ → Y} {i₂ : X₂ → Y}
  (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) (hY : range i₁ ∪ range i₂ = univ)
  (β : S ≃ₜ S) (αHat : X₁ ≃ₜ X₁) (βHat : X₂ ≃ₜ X₂)
  (hαHat : ∀ s : S, αHat (ι₁ s) = ι₁ (β.symm s))
  (hβHat : ∀ s : S, βHat (ι₂ s) = ι₂ (β s))
  (hseam : ∀ x₁ x₂, i₁ x₁ = i₂ x₂ ↔ ∃ s : S, ι₁ s = x₁ ∧ ι₂ s = x₂)

/-- **Subset transfer across a glued seam**: given extensions `αHat` of `β⁻¹` and `βHat` of `β`,
the glued space `Y` admits a self-homeomorphism carrying `i₁ '' H₁ ∪ i₂ '' (βHat '' H₂)` onto
`i₁ '' (αHat '' H₁) ∪ i₂ '' H₂`. -/
noncomputable def glueTwistConjugate : Y ≃ₜ Y :=
  have hcomp : IsSeamCompatible i₁ i₂ i₁ i₂ αHat βHat.symm := by
    rw [isSeamCompatible_iff]; intro x₁ x₂; rw [hseam x₁ x₂, hseam (αHat x₁) (βHat.symm x₂)]
    constructor
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨β.symm s, (hαHat s).symm,
        (βHat.symm_apply_eq.mpr (by rw [hβHat, β.apply_symm_apply])).symm⟩
    · rintro ⟨s', hs₁, hs₂⟩
      refine ⟨β s', αHat.injective (by rw [hαHat, β.symm_apply_apply, hs₁]),
        βHat.symm.injective ?_⟩
      rw [← hs₂]; exact βHat.symm_apply_eq.mpr (hβHat s').symm
  hcomp.glue hi₁ hi₂ hY hi₁ hi₂ hY

@[simp] theorem glueTwistConjugate_apply_left (x₁ : X₁) :
    glueTwistConjugate hi₁ hi₂ hY β αHat βHat hαHat hβHat hseam (i₁ x₁) = i₁ (αHat x₁) :=
  IsSeamCompatible.glue_apply_left _ _ _ _ _ _ _ x₁

@[simp] theorem glueTwistConjugate_apply_right (x₂ : X₂) :
    glueTwistConjugate hi₁ hi₂ hY β αHat βHat hαHat hβHat hseam (i₂ x₂) = i₂ (βHat.symm x₂) :=
  IsSeamCompatible.glue_apply_right _ _ _ _ _ _ _ x₂

theorem glueTwistConjugate_image_union (H₁ : Set X₁) (H₂ : Set X₂) :
    glueTwistConjugate hi₁ hi₂ hY β αHat βHat hαHat hβHat hseam ''
      (i₁ '' H₁ ∪ i₂ '' (βHat '' H₂)) = i₁ '' (αHat '' H₁) ∪ i₂ '' H₂ := by
  rw [image_union, ← image_comp, ← image_comp]; congr 1
  · ext y; simp only [mem_image, Function.comp_apply, glueTwistConjugate_apply_left]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨αHat x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  · ext y; simp only [mem_image, Function.comp_apply, glueTwistConjugate_apply_right]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by simpa using h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨βHat x, ⟨x, hx, rfl⟩, by simpa using h⟩⟩

end GlueTwistConjugate

section ExtendCollar

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  {C K : Set W} (hC : IsClosed C) (hK : IsClosed K) (hCK : C ∪ K = univ)
  (c : C ≃ₜ S × Icc (0 : ℝ) 1)
  (hseam : ∀ x : C, (x : W) ∈ K ↔ (c x).2 = ⟨1, by norm_num, le_rfl⟩)
  (β : S ≃ₜ S) (βHat : K ≃ₜ K)
  (hmatch : ∀ (x : W) (hxC : x ∈ C) (hxK : x ∈ K),
    (c.symm (β (c ⟨x, hxC⟩).1, (c ⟨x, hxC⟩).2) : W) = (βHat ⟨x, hxK⟩ : W))

/-- **Collar-plus-core extension**: given a closed cover `C ∪ K = univ` of `W` with collar
`c : C ≃ₜ S × Icc (0 : ℝ) 1` whose inner face `S × {1}` is `C ∩ K`, any `β : S ≃ₜ S` extending
to `βHat : K ≃ₜ K` along the inner face glues with `β × id` on `C` to `W ≃ₜ W`. -/
noncomputable def extendCollarHomeomorph : W ≃ₜ W :=
  let eC : C ≃ₜ C := (c.trans (β.prodCongr (_root_.Homeomorph.refl _))).trans c.symm
  glueOfClosed hC hK hCK hC hK hCK eC βHat hmatch fun x ↦ by
    rw [hseam x, hseam (eC x)]; simp [eC]

@[simp] theorem extendCollarHomeomorph_apply_collar {x : W} (hx : x ∈ C) :
    extendCollarHomeomorph hC hK hCK c hseam β βHat hmatch x =
      c.symm (β (c ⟨x, hx⟩).1, (c ⟨x, hx⟩).2) := by
  dsimp only [extendCollarHomeomorph]
  exact glueOfClosed_apply_left hC hK hCK hC hK hCK _ βHat hmatch _ hx

@[simp] theorem extendCollarHomeomorph_apply_core {x : W} (hx : x ∈ K) :
    extendCollarHomeomorph hC hK hCK c hseam β βHat hmatch x = βHat ⟨x, hx⟩ := by
  dsimp only [extendCollarHomeomorph]
  exact glueOfClosed_apply_right hC hK hCK hC hK hCK _ βHat hmatch _ hx

end ExtendCollar

/-! ### 3. Concrete Gluing Witnesses on $\mathbb{R} = (-\infty, 0] \cup [0, \infty)$ -/

section RealWitnesses

private lemma Iic_union_Ici_zero : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by ext x; simp

private noncomputable def negHalfDouble : Iic (0 : ℝ) ≃ₜ Iic (0 : ℝ) where
  toFun x := ⟨2 * x.1, mem_Iic.mpr (by linarith [mem_Iic.mp x.2])⟩
  invFun y := ⟨y.1 / 2, mem_Iic.mpr (by linarith [mem_Iic.mp y.2])⟩
  left_inv x := Subtype.ext (by ring)
  right_inv y := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const 2).subtype_mk _

/-- Piecewise-linear self-homeomorphism of `ℝ` doubling `(-∞, 0]` and fixing `[0, ∞)` pointwise. -/
noncomputable def negDoubleRealHomeomorph : ℝ ≃ₜ ℝ :=
  extendByIdOfClosed isClosed_Iic isClosed_Ici Iic_union_Ici_zero negHalfDouble fun x hx₁ hx₂ ↦ by
    have hx0 : x = 0 := le_antisymm hx₁ hx₂; simp [negHalfDouble, hx0]

/-- Non-vacuity witness for `extendByIdOfClosed` on `ℝ = (-∞, 0] ∪ [0, ∞)`. -/
private theorem negDoubleRealHomeomorph_witness :
    negDoubleRealHomeomorph (-1) = -2 ∧ negDoubleRealHomeomorph 1 = 1 ∧
    negDoubleRealHomeomorph ∈ fixingSubgroup (Ici (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [negDoubleRealHomeomorph]
    rw [extendByIdOfClosed_apply_left isClosed_Iic isClosed_Ici Iic_union_Ici_zero negHalfDouble _
      (by norm_num : (-1 : ℝ) ∈ Iic 0)]; norm_num [negHalfDouble]
  · exact extendByIdOfClosed_apply_right isClosed_Iic isClosed_Ici Iic_union_Ici_zero negHalfDouble
      _ (by norm_num : (1 : ℝ) ∈ Ici 0)
  · exact extendByIdOfClosed_mem_fixingSubgroup isClosed_Iic isClosed_Ici Iic_union_Ici_zero
      negHalfDouble _

end RealWitnesses

end PaperLib.Homeomorph
