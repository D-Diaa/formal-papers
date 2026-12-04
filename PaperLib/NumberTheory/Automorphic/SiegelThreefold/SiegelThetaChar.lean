/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelThetaOps

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine-Symplectic Action of $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \cong S_{6}$ on Theta Characteristics

Builds on `SiegelThetaOps` to establish the symplectic symmetry group of genus-$2$ theta
characteristics (Igusa, *Theta Functions*, Ch. V, §6; Bruinier–van der Geer–Harder–Zagier):

1. **Affine-Symplectic Action**: defines $M \cdot m = M m + \delta(M)$ with
   $\delta(M) = (\mathrm{diag}(A B^{\top}), \mathrm{diag}(C D^{\top}))$, proves $q(\delta(M)) = 0$
   and parity preservation $q(M \cdot m) = q(m)$, constructs the `MulAction`, and shows
   invariance of triple bits, Göpel tetrads (even and mixed), and Rosenhain systems.
2. **Symplectic Transvections and $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \simeq^{*} S_{6}$**: defines
   $T_{v}(x) = x + \langle x, v \rangle v$, proves $T_{o_{1} + o_{2}}$ induces the transposition
   $(o_{1}\;o_{2})$ on the $6$ odd characteristics, and proves
   `sp4ZMod2EquivPermFin6 : symplecticGroup (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 6)` (order $720$).
3. **Transitivity**: proves $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $6$ odd
   characteristics, $10$ even characteristics, $15$ even Göpel tetrads, $45$ mixed Göpel tetrads,
   and $15$ non-all-odd Rosenhain fundamental systems.
-/

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Affine-Symplectic Action of $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ -/

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The canonical affine shift $\delta(M) = (\mathrm{diag}(A B^{\top}), \mathrm{diag}(C D^{\top}))$
of $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \mathrm{Sp}_{4}(\mathbb{F}_{2})$. -/
@[expose]
def sp4ZMod2Shift (M : symplecticGroup (Fin 2) (ZMod 2)) : ThetaChar2 :=
  let A := M.1.toBlocks₁₁; let B := M.1.toBlocks₁₂
  let C := M.1.toBlocks₂₁; let D := M.1.toBlocks₂₂
  (((A * Bᵀ) 0 0, (A * Bᵀ) 1 1), ((C * Dᵀ) 0 0, (C * Dᵀ) 1 1))

/-- The affine-symplectic action $M \cdot m = M m + \delta(M)$ of
$\mathrm{Sp}_{4}(\mathbb{F}_{2})$ on genus-$2$ theta characteristics. -/
@[expose]
def sp4ZMod2Act (M : symplecticGroup (Fin 2) (ZMod 2)) (m : ThetaChar2) : ThetaChar2 :=
  vecToThetaChar (M.1 *ᵥ thetaCharToVec m) + sp4ZMod2Shift M

private lemma dotProduct_mulVec_left {α : Type*} [Fintype α]
    (A : Matrix α α (ZMod 2)) (u v : α → ZMod 2) :
    dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]

private lemma linearPart_preserves_weil (M : symplecticGroup (Fin 2) (ZMod 2))
    (m n : ThetaChar2) :
    thetaWeilBit (vecToThetaChar (M.1 *ᵥ thetaCharToVec m))
      (vecToThetaChar (M.1 *ᵥ thetaCharToVec n)) = thetaWeilBit m n := by
  rw [thetaWeilBit_eq_dotProduct_J, thetaWeilBit_eq_dotProduct_J,
    thetaCharToVec_vecToThetaChar, thetaCharToVec_vecToThetaChar,
    dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (SymplecticGroup.mem_iff').mp M.2]

private lemma linearPart_bijective (M : symplecticGroup (Fin 2) (ZMod 2)) :
    Function.Bijective (fun m : ThetaChar2 => vecToThetaChar (M.1 *ᵥ thetaCharToVec m)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun m => vecToThetaChar (M⁻¹.1 *ᵥ thetaCharToVec m),
      fun m => by
        simp only [thetaCharToVec_vecToThetaChar, Matrix.mulVec_mulVec]
        change vecToThetaChar ((M⁻¹ * M).1 *ᵥ thetaCharToVec m) = m
        rw [inv_mul_cancel]; simp,
      fun m => by
        simp only [thetaCharToVec_vecToThetaChar, Matrix.mulVec_mulVec]
        change vecToThetaChar ((M * M⁻¹).1 *ᵥ thetaCharToVec m) = m
        rw [mul_inv_cancel]; simp⟩

private lemma neg_J_zmod2 : (-Matrix.J (Fin 2) (ZMod 2)) = Matrix.J (Fin 2) (ZMod 2) := by
  ext i j; simp only [Matrix.neg_apply]
  rcases zmod2_cases' (Matrix.J (Fin 2) (ZMod 2) i j) with h | h <;> rw [h] <;> decide

private lemma shift_unique_of_preserves_parity (M : symplecticGroup (Fin 2) (ZMod 2))
    {δ₁ δ₂ : ThetaChar2}
    (h₁ : ∀ m : ThetaChar2,
      thetaParityBit (vecToThetaChar (M.1 *ᵥ thetaCharToVec m) + δ₁) = thetaParityBit m)
    (h₂ : ∀ m : ThetaChar2,
      thetaParityBit (vecToThetaChar (M.1 *ᵥ thetaCharToVec m) + δ₂) = thetaParityBit m) :
    δ₁ = δ₂ := by
  have hq1 : thetaParityBit δ₁ = 0 := by simpa using h₁ 0
  have hq2 : thetaParityBit δ₂ = 0 := by simpa using h₂ 0
  have hdiff : δ₁ + δ₂ = 0 := thetaWeilBit_nondegenerate fun v => by
    obtain ⟨m, hm⟩ := (linearPart_bijective M).surjective v
    change vecToThetaChar (M.1 *ᵥ thetaCharToVec m) = v at hm
    have hm1 := h₁ m; have hm2 := h₂ m
    rw [hm, thetaParityBit_add, hq1, add_zero] at hm1
    rw [hm, thetaParityBit_add, hq2, add_zero] at hm2
    rw [thetaWeilBit_comm, thetaWeilBit_add_right]
    exact (by decide : ∀ a b c : ZMod 2, a + b = a + c → b + c = 0) _ _ _ (hm1.trans hm2.symm)
  rw [← thetaChar2_add_cancel_right δ₁ δ₂, hdiff, zero_add]

private lemma thetaParityBit_inv_add_eq_weil_shift (M : symplecticGroup (Fin 2) (ZMod 2))
    (u : ThetaChar2) :
    thetaParityBit (vecToThetaChar (M⁻¹.1 *ᵥ thetaCharToVec u)) +
      thetaParityBit u = thetaWeilBit u (sp4ZMod2Shift M) := by
  let L : ThetaChar2 → ZMod 2 := fun w =>
    thetaParityBit (vecToThetaChar (M⁻¹.1 *ᵥ thetaCharToVec w)) + thetaParityBit w
  have hL_add : ∀ w₁ w₂ : ThetaChar2, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ => by
    simp only [L, thetaCharToVec_add, Matrix.mulVec_add, vecToThetaChar_add,
      thetaParityBit_add, linearPart_preserves_weil M⁻¹]
    exact (by decide : ∀ a b c d e : ZMod 2, (a + b + e) + (c + d + e) = (a + c) + (b + d))
      _ _ _ _ _
  have hL_smul : ∀ (c : ZMod 2) (w : ThetaChar2), L (c • w) = c * L w := fun c w => by
    rcases zmod2_cases' c with rfl | rfl <;> simp [L]
  have hM_inv : M⁻¹.1 =
      Matrix.fromBlocks M.1.toBlocks₂₂ᵀ M.1.toBlocks₁₂ᵀ M.1.toBlocks₂₁ᵀ M.1.toBlocks₁₁ᵀ := by
    have hcoe : M⁻¹.1 = (-Matrix.J (Fin 2) (ZMod 2)) * M.1ᵀ * Matrix.J (Fin 2) (ZMod 2) :=
      SymplecticGroup.coe_inv M
    rw [hcoe, neg_J_zmod2]
    conv_lhs => rw [← M.1.fromBlocks_toBlocks]
    rw [Matrix.fromBlocks_transpose, Matrix.J, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    have hneg1 : (-1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
      ext i j; simp only [Matrix.neg_apply, Matrix.one_apply]; split_ifs <;> decide
    rw [hneg1]; simp
  have h_b : ∀ e : ThetaChar2,
      e = ((1, 0), (0, 0)) ∨ e = ((0, 1), (0, 0)) ∨ e = ((0, 0), (1, 0)) ∨ e = ((0, 0), (0, 1)) →
      L e = thetaWeilBit e (sp4ZMod2Shift M) := by
    rintro e (rfl | rfl | rfl | rfl) <;>
      simp only [L, thetaParityBit_eq, sp4ZMod2Shift, thetaWeilBit_eq, vecToThetaChar_eq,
        thetaCharToVec_inl_zero, thetaCharToVec_inl_one, thetaCharToVec_inr_zero,
        thetaCharToVec_inr_one, hM_inv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Matrix.mul_apply, mul_zero, mul_one, add_zero, zero_add] <;> ring
  have hdecomp : u = u.1.1 • ((1, 0), (0, 0)) + u.1.2 • ((0, 1), (0, 0)) +
      u.2.1 • ((0, 0), (1, 0)) + u.2.2 • ((0, 0), (0, 1)) := by
    rcases u with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext <;> simp
  change L u = thetaWeilBit u (sp4ZMod2Shift M); rw [hdecomp]
  simp only [hL_add, hL_smul, thetaWeilBit_add_left, thetaWeilBit_smul_left,
    h_b _ (Or.inl rfl), h_b _ (Or.inr (Or.inl rfl)),
    h_b _ (Or.inr (Or.inr (Or.inl rfl))), h_b _ (Or.inr (Or.inr (Or.inr rfl)))]

private lemma thetaParityBit_sp4ZMod2Act_add_shift (M : symplecticGroup (Fin 2) (ZMod 2))
    (m : ThetaChar2) :
    thetaParityBit (sp4ZMod2Act M m) = thetaParityBit m + thetaParityBit (sp4ZMod2Shift M) := by
  unfold sp4ZMod2Act; rw [thetaParityBit_add]
  have hinv := thetaParityBit_inv_add_eq_weil_shift M (vecToThetaChar (M.1 *ᵥ thetaCharToVec m))
  have hcancel : vecToThetaChar (M⁻¹.1 *ᵥ
      thetaCharToVec (vecToThetaChar (M.1 *ᵥ thetaCharToVec m))) = m := by
    simp only [thetaCharToVec_vecToThetaChar, Matrix.mulVec_mulVec]
    change vecToThetaChar ((M⁻¹ * M).1 *ᵥ thetaCharToVec m) = m
    rw [inv_mul_cancel]; simp
  rw [hcancel] at hinv; rw [← hinv]
  exact (by decide : ∀ a b c : ZMod 2, a + b + (c + a) = c + b) _ _ _

@[simp]
theorem thetaParityBit_sp4ZMod2Shift (M : symplecticGroup (Fin 2) (ZMod 2)) :
    thetaParityBit (sp4ZMod2Shift M) = 0 := by
  have hbij : Function.Bijective (sp4ZMod2Act M) :=
    (Function.bijective_iff_has_inverse.mpr ⟨fun x => x + sp4ZMod2Shift M,
      fun x => thetaChar2_add_cancel_right x _,
      fun x => thetaChar2_add_cancel_right x _⟩).comp (linearPart_bijective M)
  rcases zmod2_cases' (thetaParityBit (sp4ZMod2Shift M)) with hq | hq
  · exact hq
  · exfalso
    have himg : evenThetaChars.image (sp4ZMod2Act M) ⊆ oddThetaChars := fun y hy => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      rw [mem_oddThetaChars, isOddThetaChar_iff, thetaParityBit_sp4ZMod2Act_add_shift,
        (isEvenThetaChar_iff m).mp (mem_evenThetaChars.mp hm), hq, zero_add]
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hbij.injective, card_evenThetaChars,
      card_oddThetaChars] at hle; omega

/-- The affine-symplectic action preserves the Arf parity bit $q(M \cdot m) = q(m)$. -/
@[simp]
theorem thetaParityBit_sp4ZMod2Act (M : symplecticGroup (Fin 2) (ZMod 2)) (m : ThetaChar2) :
    thetaParityBit (sp4ZMod2Act M m) = thetaParityBit m := by
  rw [thetaParityBit_sp4ZMod2Act_add_shift, thetaParityBit_sp4ZMod2Shift, add_zero]

theorem sp4ZMod2Act_preserves_even (M : symplecticGroup (Fin 2) (ZMod 2)) {m : ThetaChar2} :
    IsEvenThetaChar (sp4ZMod2Act M m) ↔ IsEvenThetaChar m := by
  simp only [isEvenThetaChar_iff, thetaParityBit_sp4ZMod2Act]

theorem sp4ZMod2Act_preserves_odd (M : symplecticGroup (Fin 2) (ZMod 2)) {m : ThetaChar2} :
    IsOddThetaChar (sp4ZMod2Act M m) ↔ IsOddThetaChar m := by
  simp only [isOddThetaChar_iff, thetaParityBit_sp4ZMod2Act]

@[simp]
theorem sp4ZMod2Act_one (m : ThetaChar2) : sp4ZMod2Act 1 m = m := by
  have hshift : sp4ZMod2Shift 1 = 0 := by
    have h12 : (1 : symplecticGroup (Fin 2) (ZMod 2)).1.toBlocks₁₂ = 0 := by
      ext i j; simp [Matrix.toBlocks₁₂]
    have h21 : (1 : symplecticGroup (Fin 2) (ZMod 2)).1.toBlocks₂₁ = 0 := by
      ext i j; simp [Matrix.toBlocks₂₁]
    unfold sp4ZMod2Shift; rw [h12, h21]; simp
  simp [sp4ZMod2Act, hshift]

theorem sp4ZMod2Act_mul (M₁ M₂ : symplecticGroup (Fin 2) (ZMod 2)) (m : ThetaChar2) :
    sp4ZMod2Act (M₁ * M₂) m = sp4ZMod2Act M₁ (sp4ZMod2Act M₂ m) := by
  let δ₂ := vecToThetaChar (M₁.1 *ᵥ thetaCharToVec (sp4ZMod2Shift M₂)) + sp4ZMod2Shift M₁
  have hrhs : ∀ n : ThetaChar2,
      sp4ZMod2Act M₁ (sp4ZMod2Act M₂ n) =
        vecToThetaChar ((M₁ * M₂).1 *ᵥ thetaCharToVec n) + δ₂ := fun n => by
    simp only [sp4ZMod2Act, δ₂, thetaCharToVec_add, Matrix.mulVec_add, vecToThetaChar_add,
      thetaCharToVec_vecToThetaChar, Matrix.mulVec_mulVec, add_assoc]; rfl
  have hδ := shift_unique_of_preserves_parity (M₁ * M₂) (thetaParityBit_sp4ZMod2Act (M₁ * M₂))
    fun n => by rw [← hrhs n, thetaParityBit_sp4ZMod2Act, thetaParityBit_sp4ZMod2Act]
  rw [hrhs m, ← hδ]; rfl

instance : MulAction (symplecticGroup (Fin 2) (ZMod 2)) ThetaChar2 where
  smul := sp4ZMod2Act
  one_smul := sp4ZMod2Act_one
  mul_smul := sp4ZMod2Act_mul

theorem sp4ZMod2Act_add_lin (M : symplecticGroup (Fin 2) (ZMod 2)) (a b : ThetaChar2) :
    sp4ZMod2Act M (a + b) = vecToThetaChar (M.1 *ᵥ thetaCharToVec a) + sp4ZMod2Act M b := by
  simp only [sp4ZMod2Act, thetaCharToVec_add, Matrix.mulVec_add, vecToThetaChar_add, add_assoc]

theorem sp4ZMod2Act_add_diff (M : symplecticGroup (Fin 2) (ZMod 2)) (m n : ThetaChar2) :
    sp4ZMod2Act M m + sp4ZMod2Act M n = vecToThetaChar (M.1 *ᵥ thetaCharToVec (m + n)) := by
  simp only [sp4ZMod2Act, thetaCharToVec_add, Matrix.mulVec_add, vecToThetaChar_add]
  rw [add_assoc, add_left_comm (sp4ZMod2Shift M), ← add_assoc, thetaChar2_add_self, add_zero]

theorem thetaTripleBit_sp4ZMod2Act (M : symplecticGroup (Fin 2) (ZMod 2))
    (m₁ m₂ m₃ : ThetaChar2) :
    thetaTripleBit (sp4ZMod2Act M m₁) (sp4ZMod2Act M m₂) (sp4ZMod2Act M m₃) =
      thetaTripleBit m₁ m₂ m₃ := by
  rw [thetaTripleBit_eq_weil, thetaTripleBit_eq_weil, sp4ZMod2Act_add_diff, sp4ZMod2Act_add_diff,
    linearPart_preserves_weil]

theorem sp4ZMod2Act_add3 (M : symplecticGroup (Fin 2) (ZMod 2)) (a b c : ThetaChar2) :
    sp4ZMod2Act M (a + b + c) = sp4ZMod2Act M a + sp4ZMod2Act M b + sp4ZMod2Act M c := by
  simp only [sp4ZMod2Act, thetaCharToVec_add, Matrix.mulVec_add, vecToThetaChar_add]
  have h3 : sp4ZMod2Shift M + sp4ZMod2Shift M + sp4ZMod2Shift M = sp4ZMod2Shift M := by
    rw [thetaChar2_add_self, zero_add]
  conv_lhs => rw [← h3]
  abel

theorem sp4ZMod2Act_bijective (M : symplecticGroup (Fin 2) (ZMod 2)) :
    Function.Bijective (sp4ZMod2Act M) :=
  Function.bijective_iff_has_inverse.mpr ⟨sp4ZMod2Act M⁻¹,
    fun m => by rw [← sp4ZMod2Act_mul, inv_mul_cancel, sp4ZMod2Act_one],
    fun m => by rw [← sp4ZMod2Act_mul, mul_inv_cancel, sp4ZMod2Act_one]⟩

theorem sp4ZMod2Act_preserves_gopelTetrad (M : symplecticGroup (Fin 2) (ZMod 2))
    {G : Finset ThetaChar2} (hG : IsGopelTetrad G) :
    IsGopelTetrad (G.image (sp4ZMod2Act M)) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (sp4ZMod2Act_bijective M).injective, hG.1],
    ?_, ?_⟩
  · intro x hx y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [← sp4ZMod2Act_add3]; exact Finset.mem_image.mpr ⟨a + b + c, hG.2.1 a ha b hb c hc, rfl⟩
  · intro x hx y hy z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [isSyzygeticTriple_iff, thetaTripleBit_sp4ZMod2Act]; exact hG.2.2 a ha b hb c hc

theorem sp4ZMod2Act_preserves_evenGopelTetrad (M : symplecticGroup (Fin 2) (ZMod 2))
    {G : Finset ThetaChar2} (hG : IsEvenGopelTetrad G) :
    IsEvenGopelTetrad (G.image (sp4ZMod2Act M)) :=
  ⟨sp4ZMod2Act_preserves_gopelTetrad M hG.1, fun _ hx => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (sp4ZMod2Act_preserves_even M).mpr (hG.2 a ha)⟩

theorem sp4ZMod2Act_preserves_mixedGopelTetrad (M : symplecticGroup (Fin 2) (ZMod 2))
    {G : Finset ThetaChar2} (hG : IsMixedGopelTetrad G) :
    IsMixedGopelTetrad (G.image (sp4ZMod2Act M)) := by
  refine ⟨sp4ZMod2Act_preserves_gopelTetrad M hG.1, ?_⟩
  have hfilt : (G.image (sp4ZMod2Act M)).filter IsEvenThetaChar =
      (G.filter IsEvenThetaChar).image (sp4ZMod2Act M) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ha, hax⟩, hev⟩ => ⟨a, ⟨ha, (sp4ZMod2Act_preserves_even M).mp (hax ▸ hev)⟩, hax⟩,
      fun ⟨a, ⟨ha, hev⟩, hax⟩ => ⟨⟨a, ha, hax⟩, hax ▸ (sp4ZMod2Act_preserves_even M).mpr hev⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ (sp4ZMod2Act_bijective M).injective, hG.2]

theorem sp4ZMod2Act_preserves_rosenhain (M : symplecticGroup (Fin 2) (ZMod 2))
    {F : Finset ThetaChar2} (hF : IsRosenhainSystem F) :
    IsRosenhainSystem (F.image (sp4ZMod2Act M)) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (sp4ZMod2Act_bijective M).injective, hF.1], ?_⟩
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  rw [isAzygeticTriple_iff, thetaTripleBit_sp4ZMod2Act]
  exact hF.2 a ha b hb c hc (fun h => hxy (congrArg _ h)) (fun h => hxz (congrArg _ h))
    (fun h => hyz (congrArg _ h))

/-- The homomorphism $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \to \mathrm{Perm}(\mathrm{Odd})$ induced
by the parity-preserving action on the $6$ odd theta characteristics. -/
@[expose]
def sp4ZMod2ToPermOdd : symplecticGroup (Fin 2) (ZMod 2) →* Equiv.Perm OddThetaChar2 where
  toFun M :=
    { toFun := fun o => ⟨sp4ZMod2Act M o.1, (sp4ZMod2Act_preserves_odd M).mpr o.2⟩
      invFun := fun o => ⟨sp4ZMod2Act M⁻¹ o.1, (sp4ZMod2Act_preserves_odd M⁻¹).mpr o.2⟩
      left_inv := fun o => Subtype.ext (by
        change sp4ZMod2Act M⁻¹ (sp4ZMod2Act M o.1) = o.1
        rw [← sp4ZMod2Act_mul, inv_mul_cancel, sp4ZMod2Act_one])
      right_inv := fun o => Subtype.ext (by
        change sp4ZMod2Act M (sp4ZMod2Act M⁻¹ o.1) = o.1
        rw [← sp4ZMod2Act_mul, mul_inv_cancel, sp4ZMod2Act_one]) }
  map_one' := Equiv.ext fun o => Subtype.ext (sp4ZMod2Act_one o.1)
  map_mul' M₁ M₂ := Equiv.ext fun o => Subtype.ext (sp4ZMod2Act_mul M₁ M₂ o.1)

/-- The homomorphism $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \to \mathrm{Perm}(\mathrm{Even})$ induced
by the parity-preserving action on the $10$ even theta characteristics. -/
@[expose]
def sp4ZMod2ToPermEven : symplecticGroup (Fin 2) (ZMod 2) →* Equiv.Perm EvenThetaChar2 where
  toFun M :=
    { toFun := fun e => ⟨sp4ZMod2Act M e.1, (sp4ZMod2Act_preserves_even M).mpr e.2⟩
      invFun := fun e => ⟨sp4ZMod2Act M⁻¹ e.1, (sp4ZMod2Act_preserves_even M⁻¹).mpr e.2⟩
      left_inv := fun e => Subtype.ext (by
        change sp4ZMod2Act M⁻¹ (sp4ZMod2Act M e.1) = e.1
        rw [← sp4ZMod2Act_mul, inv_mul_cancel, sp4ZMod2Act_one])
      right_inv := fun e => Subtype.ext (by
        change sp4ZMod2Act M (sp4ZMod2Act M⁻¹ e.1) = e.1
        rw [← sp4ZMod2Act_mul, mul_inv_cancel, sp4ZMod2Act_one]) }
  map_one' := Equiv.ext fun e => Subtype.ext (sp4ZMod2Act_one e.1)
  map_mul' M₁ M₂ := Equiv.ext fun e => Subtype.ext (sp4ZMod2Act_mul M₁ M₂ e.1)

/-! ### Section 2: Transvections and $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \simeq^{*} S_{6}$ -/

/-- The symplectic transvection matrix $T_{v}(x) = x + \langle x, v \rangle v$. -/
@[expose]
def symplecticTransvectionMat (v : ThetaChar2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  1 + Matrix.vecMulVec (thetaCharToVec v) (Matrix.J (Fin 2) (ZMod 2) *ᵥ thetaCharToVec v)

private lemma symplecticTransvectionMat_mulVec (v x : ThetaChar2) :
    symplecticTransvectionMat v *ᵥ thetaCharToVec x =
      thetaCharToVec x + thetaWeilBit x v • thetaCharToVec v := by
  ext i
  simp only [symplecticTransvectionMat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [thetaWeilBit_comm x v, thetaWeilBit_eq_dotProduct_J]
  have hsym : dotProduct (thetaCharToVec v) (Matrix.J (Fin 2) (ZMod 2) *ᵥ thetaCharToVec x) =
      dotProduct (Matrix.J (Fin 2) (ZMod 2) *ᵥ thetaCharToVec v) (thetaCharToVec x) := by
    rw [dotProduct_mulVec_left, Matrix.J_transpose, neg_J_zmod2, dotProduct_comm]
  rw [hsym, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.vecMulVec_apply]; ring

theorem symplecticTransvectionMat_mem (v : ThetaChar2) :
    symplecticTransvectionMat v ∈ symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  have hpair : ∀ x y : ThetaChar2,
      dotProduct (thetaCharToVec x)
        (((symplecticTransvectionMat v)ᵀ * Matrix.J (Fin 2) (ZMod 2) *
          symplecticTransvectionMat v) *ᵥ thetaCharToVec y) =
        dotProduct (thetaCharToVec x) (Matrix.J (Fin 2) (ZMod 2) *ᵥ thetaCharToVec y) := by
    intro x y
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← dotProduct_mulVec_left, symplecticTransvectionMat_mulVec, symplecticTransvectionMat_mulVec,
      ← thetaCharToVec_smul, ← thetaCharToVec_smul, ← thetaCharToVec_add, ← thetaCharToVec_add,
      ← thetaWeilBit_eq_dotProduct_J, ← thetaWeilBit_eq_dotProduct_J,
      thetaWeilBit_add_left, thetaWeilBit_add_right, thetaWeilBit_add_right,
      thetaWeilBit_smul_left, thetaWeilBit_smul_right, thetaWeilBit_smul_left,
      thetaWeilBit_smul_right, thetaWeilBit_self, mul_zero, mul_zero, add_zero,
      thetaWeilBit_comm v y]
    exact (by decide : ∀ a b c : ZMod 2, a + c * b + b * c = a) _ _ _
  ext i j
  have hij := hpair (vecToThetaChar (Pi.single i 1)) (vecToThetaChar (Pi.single j 1))
  simp only [thetaCharToVec_vecToThetaChar, single_dotProduct, Matrix.mulVec_single,
    one_mul, MulOpposite.op_one, one_smul, Matrix.col_apply] at hij
  exact hij

/-- The symplectic transvection $T_{v}$ as an element of $\mathrm{Sp}_{4}(\mathbb{F}_{2})$. -/
@[expose]
def symplecticTransvection (v : ThetaChar2) : symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨symplecticTransvectionMat v, symplecticTransvectionMat_mem v⟩

/-- Explicit affine action of a symplectic transvection:
$T_{v} \cdot m = m + (\langle m, v \rangle + q(v) + 1) v$. -/
theorem sp4ZMod2Act_symplecticTransvection (v m : ThetaChar2) :
    sp4ZMod2Act (symplecticTransvection v) m =
      m + (thetaWeilBit m v + thetaParityBit v + 1) • v := by
  let δcand : ThetaChar2 := (thetaParityBit v + 1) • v
  have hlin : ∀ x : ThetaChar2,
      vecToThetaChar ((symplecticTransvection v).1 *ᵥ thetaCharToVec x) =
        x + thetaWeilBit x v • v := fun x => by
    change vecToThetaChar (symplecticTransvectionMat v *ᵥ thetaCharToVec x) = _
    rw [symplecticTransvectionMat_mulVec, ← thetaCharToVec_smul, ← thetaCharToVec_add,
      vecToThetaChar_thetaCharToVec]
  have hq_cand : ∀ x : ThetaChar2,
      thetaParityBit (vecToThetaChar ((symplecticTransvection v).1 *ᵥ thetaCharToVec x) +
        δcand) = thetaParityBit x := fun x => by
    rw [hlin x, show x + thetaWeilBit x v • v + δcand =
        x + (thetaWeilBit x v + thetaParityBit v + 1) • v by simp only [δcand, add_smul, add_assoc],
      thetaParityBit_add, thetaParityBit_smul, thetaWeilBit_smul_right]
    exact (by decide : ∀ a b c : ZMod 2, a + (b + c + 1) * c + (b + c + 1) * b = a) _ _ _
  have hshift := shift_unique_of_preserves_parity (symplecticTransvection v)
    (thetaParityBit_sp4ZMod2Act (symplecticTransvection v)) hq_cand
  rw [sp4ZMod2Act, hlin m, hshift]; simp only [δcand, add_smul, add_assoc]

/-- For distinct odd characteristics $o_{1}, o_{2}$, the transvection $T_{o_{1} + o_{2}}$ induces
the transposition $(o_{1}\;o_{2})$ on the $6$ odd theta characteristics. -/
theorem sp4ZMod2ToPermOdd_transvection_eq_swap {o₁ o₂ : OddThetaChar2} (hne : o₁ ≠ o₂) :
    sp4ZMod2ToPermOdd (symplecticTransvection (o₁.1 + o₂.1)) = Equiv.swap o₁ o₂ := by
  refine Equiv.ext fun o => Subtype.ext ?_
  change sp4ZMod2Act (symplecticTransvection (o₁.1 + o₂.1)) o.1 = (Equiv.swap o₁ o₂ o).1
  rw [sp4ZMod2Act_symplecticTransvection]
  have h1 : ∀ w : ZMod 2, w + (1 + 1 + w) + 1 = 1 := by decide
  by_cases ho1 : o = o₁
  · subst ho1; rw [Equiv.swap_apply_left, thetaWeilBit_add_right, thetaWeilBit_self, zero_add,
      thetaParityBit_add, (isOddThetaChar_iff _).mp o.2, (isOddThetaChar_iff _).mp o₂.2, h1,
      one_smul, thetaChar2_add_cancel_left]
  · by_cases ho2 : o = o₂
    · subst ho2; rw [Equiv.swap_apply_right, thetaWeilBit_add_right, thetaWeilBit_self, add_zero,
        thetaParityBit_add, (isOddThetaChar_iff _).mp o₁.2, (isOddThetaChar_iff _).mp o.2,
        thetaWeilBit_comm o.1 o₁.1, h1, one_smul, add_comm o₁.1 o.1, thetaChar2_add_cancel_left]
    · rw [Equiv.swap_apply_of_ne_of_ne ho1 ho2]
      have hev : thetaParityBit (o.1 + (o₁.1 + o₂.1)) = 0 := by
        have h := sum_three_odd_isEven o.2 o₁.2 o₂.2 (fun h => ho1 (Subtype.ext h))
          (fun h => ho2 (Subtype.ext h)) (fun h => hne (Subtype.ext h))
        rwa [isEvenThetaChar_iff, add_assoc] at h
      rw [thetaParityBit_add, (isOddThetaChar_iff _).mp o.2] at hev
      have h0 : thetaWeilBit o.1 (o₁.1 + o₂.1) + thetaParityBit (o₁.1 + o₂.1) + 1 = 0 := by
        rw [← hev]; ring
      rw [h0, zero_smul, add_zero]

theorem sp4ZMod2ToPermOdd_injective : Function.Injective sp4ZMod2ToPermOdd := by
  rw [injective_iff_map_eq_one]; intro M hM
  have hfixOdd : ∀ o ∈ oddThetaChars, sp4ZMod2Act M o = o := fun o ho =>
    congrArg (fun p : Equiv.Perm OddThetaChar2 => (p ⟨o, mem_oddThetaChars.mp ho⟩).1) hM
  have hfixLin : ∀ x : ThetaChar2, vecToThetaChar (M.1 *ᵥ thetaCharToVec x) = x := by
    intro x; by_cases hx : x = 0
    · subst hx; simp
    · obtain ⟨P, ⟨hPsub, hPcard, hPsum⟩, _⟩ := exists_unique_odd_pair_sum hx
      obtain ⟨o₁, o₂, hne, rfl⟩ := Finset.card_eq_two.mp hPcard
      rw [Finset.sum_pair hne] at hPsum
      rw [← hPsum, ← sp4ZMod2Act_add_diff M o₁ o₂,
        hfixOdd o₁ (hPsub (by simp)), hfixOdd o₂ (hPsub (by simp))]
  apply Subtype.ext; ext i j
  have hj := congrArg (fun w => thetaCharToVec w i) (hfixLin (vecToThetaChar (Pi.single j 1)))
  simp only [thetaCharToVec_vecToThetaChar, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, Pi.single_apply] at hj
  simpa [Matrix.one_apply] using hj

theorem sp4ZMod2ToPermOdd_surjective : Function.Surjective sp4ZMod2ToPermOdd := fun σ => by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, map_one _⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨M, rfl⟩ := ih
    exact ⟨symplecticTransvection (x.1 + y.1) * M, by
      rw [map_mul, sp4ZMod2ToPermOdd_transvection_eq_swap hxy]⟩

/-- The classical isomorphism
$\mathrm{Sp}_{4}(\mathbb{F}_{2}) \simeq^{*} \mathrm{Perm}(\mathrm{Odd})$. -/
@[expose]
noncomputable def sp4ZMod2EquivPermOdd :
    symplecticGroup (Fin 2) (ZMod 2) ≃* Equiv.Perm OddThetaChar2 :=
  MulEquiv.ofBijective sp4ZMod2ToPermOdd
    ⟨sp4ZMod2ToPermOdd_injective, sp4ZMod2ToPermOdd_surjective⟩

/-- The classical isomorphism $\mathrm{Sp}_{4}(\mathbb{F}_{2}) \simeq^{*} S_{6}$. -/
@[expose]
noncomputable def sp4ZMod2EquivPermFin6 :
    symplecticGroup (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 6) :=
  sp4ZMod2EquivPermOdd.trans
    { toEquiv := Equiv.permCongr oddCharEquivFin6.symm
      map_mul' := fun σ τ => by ext i; simp }

/-- Exact group order: $|\mathrm{Sp}_{4}(\mathbb{F}_{2})| = 6! = 720$. -/
theorem card_sp4ZMod2 : Nat.card (symplecticGroup (Fin 2) (ZMod 2)) = 720 := by
  rw [Nat.card_congr sp4ZMod2EquivPermFin6.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]; decide

/-- Action compatibility between `sp4ZMod2Act` and `sp4ZMod2EquivPermFin6` on odd
characteristics. -/
theorem sp4ZMod2Act_oddCharFin6 (M : symplecticGroup (Fin 2) (ZMod 2)) (i : Fin 6) :
    sp4ZMod2Act M (oddCharFin6 i) = oddCharFin6 (sp4ZMod2EquivPermFin6 M i) := by
  have h := congrArg Subtype.val
    (oddCharEquivFin6.apply_symm_apply (sp4ZMod2ToPermOdd M (oddCharEquivFin6 i)))
  exact h.symm

@[simp]
theorem sp4ZMod2Act_symm_permFin6 (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    sp4ZMod2Act (sp4ZMod2EquivPermFin6.symm σ) (oddCharFin6 i) = oddCharFin6 (σ i) := by
  rw [sp4ZMod2Act_oddCharFin6, sp4ZMod2EquivPermFin6.apply_symm_apply]

/-! ### Section 3: Transitivity on Odd/Even Characteristics, Göpel Tetrads, and Rosenhain Systems -/

private lemma exists_perm_image_eq {α : Type*} [Finite α] [DecidableEq α]
    {S₁ S₂ : Finset α} (hcard : S₁.card = S₂.card) :
    ∃ σ : Equiv.Perm α, S₁.image σ = S₂ := by
  cases nonempty_fintype α
  let eq1 : { x : α // x ∈ S₁ } ≃ { x : α // x ∈ S₂ } := Fintype.equivOfCardEq (by simp [hcard])
  let eq2 : { x : α // x ∉ S₁ } ≃ { x : α // x ∉ S₂ } := Fintype.equivOfCardEq <| by
    simp only [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun x : α => x ∉ S₁) = S₁ᶜ := by ext x; simp
    have h2 : (Finset.univ.filter fun x : α => x ∉ S₂) = S₂ᶜ := by ext x; simp
    rw [h1, h2, Finset.card_compl, Finset.card_compl, hcard]
  refine ⟨(Equiv.sumCompl (· ∈ S₁)).symm.trans
    ((Equiv.sumCongr eq1 eq2).trans (Equiv.sumCompl (· ∈ S₂))), ?_⟩
  ext y; simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun hy => ⟨(eq1.symm ⟨y, hy⟩).1, (eq1.symm ⟨y, hy⟩).2, ?_⟩⟩
  · rw [← hxy]; simp [Equiv.sumCompl_symm_apply_of_pos hx]
  · simp [Equiv.sumCompl_symm_apply_of_pos (eq1.symm ⟨y, hy⟩).2]

private lemma syntheme_equiv_ordered {P : Finset (Finset (Fin 6))} (hP : IsSyntheme6 P)
    {u v : Finset (Fin 6)} (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) :
    ∃ p : Equiv.Perm (Fin 6),
      u = {p 0, p 1} ∧ v = {p 2, p 3} ∧ P = {{p 0, p 1}, {p 2, p 3}, {p 4, p 5}} := by
  have hv' : v ∈ P.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hP.1])
  have hwP : w ∈ P := Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w))
  have huw : u ≠ w :=
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w))).symm
  have hvw : v ≠ w := (Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w)).symm
  have hPeq : P = {u, v, w} := by rw [← Finset.insert_erase hu, ← Finset.insert_erase hv', hw]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP.2.1 u hu)
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (hP.2.1 v hv)
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.mp (hP.2.1 w hwP)
  have d1 := Finset.disjoint_left.mp (hP.2.2 _ hu _ hv huv)
  have d2 := Finset.disjoint_left.mp (hP.2.2 _ hu _ hwP huw)
  have d3 := Finset.disjoint_left.mp (hP.2.2 _ hv _ hwP hvw)
  have hinj : Function.Injective ![a, b, c, d, e, f] := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨Equiv.ofBijective ![a, b, c, d, e, f]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩), rfl, rfl, hPeq⟩

/-- $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $6$ odd theta characteristics. -/
theorem sp4ZMod2_transitive_odd (o₁ o₂ : OddThetaChar2) :
    ∃ M : symplecticGroup (Fin 2) (ZMod 2), sp4ZMod2Act M o₁.1 = o₂.1 := by
  obtain ⟨M, hM⟩ := sp4ZMod2ToPermOdd_surjective (Equiv.swap o₁ o₂)
  exact ⟨M, (congrArg (fun p : Equiv.Perm OddThetaChar2 => (p o₁).1) hM).trans
    (by simp [Equiv.swap_apply_left])⟩

/-- $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $10$ even theta characteristics. -/
theorem sp4ZMod2_transitive_even (e₁ e₂ : EvenThetaChar2) :
    ∃ M : symplecticGroup (Fin 2) (ZMod 2), sp4ZMod2Act M e₁.1 = e₂.1 := by
  set S₁ := (partitionHalf6EquivEven.symm e₁).1; set S₂ := (partitionHalf6EquivEven.symm e₂).1
  have hS1 : S₁.card = 3 := (partitionHalf6EquivEven.symm e₁).2.1
  obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq (hS1.trans (partitionHalf6EquivEven.symm e₂).2.1.symm)
  change S₁.image σ = S₂ at hσ_img
  have he1 : ∑ i ∈ S₁, oddCharFin6 i = e₁.1 := sum_partitionHalf6EquivEven_symm e₁
  have he2 : ∑ i ∈ S₂, oddCharFin6 i = e₂.1 := sum_partitionHalf6EquivEven_symm e₂
  obtain ⟨a, b, c, hab, hac, hbc, hS1eq⟩ := Finset.card_eq_three.mp hS1
  refine ⟨sp4ZMod2EquivPermFin6.symm σ, ?_⟩
  have hsum1 : e₁.1 = oddCharFin6 a + oddCharFin6 b + oddCharFin6 c := by
    rw [← he1, hS1eq, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]
  have hsum2 : e₂.1 = oddCharFin6 (σ a) + oddCharFin6 (σ b) + oddCharFin6 (σ c) := by
    rw [← he2, ← hσ_img, hS1eq, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      Finset.sum_insert (by simp [σ.injective.ne hab, σ.injective.ne hac]),
      Finset.sum_insert (by simp [σ.injective.ne hbc]), Finset.sum_singleton, add_assoc]
  rw [hsum1, sp4ZMod2Act_add3, sp4ZMod2Act_symm_permFin6, sp4ZMod2Act_symm_permFin6,
    sp4ZMod2Act_symm_permFin6, hsum2]

/-- $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $15$ even Göpel tetrads. -/
theorem sp4ZMod2_transitive_evenGopelTetrads {G₁ G₂ : Finset ThetaChar2}
    (hG₁ : IsEvenGopelTetrad G₁) (hG₂ : IsEvenGopelTetrad G₂) :
    ∃ M : symplecticGroup (Fin 2) (ZMod 2), G₁.image (sp4ZMod2Act M) = G₂ := by
  obtain ⟨P₁, hP₁, rfl⟩ := synthemeToEvenGopel_bijOn.surjOn (mem_evenGopelTetrads.mpr hG₁)
  obtain ⟨P₂, hP₂, rfl⟩ := synthemeToEvenGopel_bijOn.surjOn (mem_evenGopelTetrads.mpr hG₂)
  have hP1' := mem_synthemes6.mp hP₁; have hP2' := mem_synthemes6.mp hP₂
  obtain ⟨u₁, v₁, _, huv1, _, _, hP13⟩ := Finset.card_eq_three.mp hP1'.1
  obtain ⟨u₂, v₂, _, huv2, _, _, hP23⟩ := Finset.card_eq_three.mp hP2'.1
  obtain ⟨p₁, _, _, hp1⟩ :=
    syntheme_equiv_ordered hP1' (by rw [hP13]; simp) (by rw [hP13]; simp) huv1
  obtain ⟨p₂, _, _, hp2⟩ :=
    syntheme_equiv_ordered hP2' (by rw [hP23]; simp) (by rw [hP23]; simp) huv2
  let σ : Equiv.Perm (Fin 6) := p₁.symm.trans p₂
  have hσ (k : Fin 6) : σ (p₁ k) = p₂ k := by
    change p₂ (p₁.symm (p₁ k)) = p₂ k; rw [p₁.symm_apply_apply]
  have hσ_pairs : P₁.image (Finset.image σ) = P₂ := by
    rw [hp1, hp2]; simp only [Finset.image_insert, Finset.image_singleton, hσ]
  let M := sp4ZMod2EquivPermFin6.symm σ
  have hM_sum3 : ∀ S : Finset (Fin 6), S.card = 3 →
      sp4ZMod2Act M (∑ i ∈ S, oddCharFin6 i) = ∑ i ∈ S.image σ, oddCharFin6 i := fun S hSc => by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hSc
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, ← add_assoc, sp4ZMod2Act_add3, sp4ZMod2Act_symm_permFin6,
      sp4ZMod2Act_symm_permFin6, sp4ZMod2Act_symm_permFin6, Finset.image_insert,
      Finset.image_insert, Finset.image_singleton,
      Finset.sum_insert (by simp [σ.injective.ne hxy, σ.injective.ne hxz]),
      Finset.sum_insert (by simp [σ.injective.ne hyz]), Finset.sum_singleton, add_assoc]
  refine ⟨M, ?_⟩
  ext m; rw [Finset.mem_image, mem_synthemeToEvenGopel_of_isSyntheme hP2']
  constructor
  · rintro ⟨m₀, hm₀, rfl⟩
    obtain ⟨hm₀ev, S, hSc, hSi, rfl⟩ := (mem_synthemeToEvenGopel_of_isSyntheme hP1').mp hm₀
    refine ⟨(sp4ZMod2Act_preserves_even M).mpr hm₀ev, S.image σ,
      by rw [Finset.card_image_of_injective _ σ.injective, hSc],
      fun e he => ?_, (hM_sum3 S hSc).symm⟩
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (hσ_pairs ▸ he)
    rw [← Finset.image_inter S e₀ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact hSi e₀ he₀
  · rintro ⟨hmev, S, hSc, hSi, rfl⟩
    let S₀ := S.image σ.symm
    have hS0c : S₀.card = 3 := by rw [Finset.card_image_of_injective _ σ.symm.injective, hSc]
    have hS0img : S₀.image σ = S := by ext i; simp [S₀]
    refine ⟨∑ i ∈ S₀, oddCharFin6 i,
      (mem_synthemeToEvenGopel_of_isSyntheme hP1').mpr ⟨?_, S₀, hS0c, fun e₀ he₀ => ?_, rfl⟩,
      by rw [hM_sum3 S₀ hS0c, hS0img]⟩
    · rw [← sp4ZMod2Act_preserves_even M, hM_sum3 S₀ hS0c, hS0img]; exact hmev
    · have h1 := hSi (e₀.image σ) (hσ_pairs ▸ Finset.mem_image_of_mem _ he₀)
      rw [← hS0img, ← Finset.image_inter S₀ e₀ σ.injective,
        Finset.card_image_of_injective _ σ.injective] at h1; exact h1

/-- $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $15$ non-all-odd Rosenhain
fundamental systems (those containing $2$ odd and $4$ even characteristics). -/
theorem sp4ZMod2_transitive_nonOddRosenhain {F₁ F₂ : Finset ThetaChar2}
    (hF₁ : IsRosenhainSystem F₁) (hF₂ : IsRosenhainSystem F₂)
    (hne₁ : F₁ ≠ oddThetaChars) (hne₂ : F₂ ≠ oddThetaChars) :
    ∃ M : symplecticGroup (Fin 2) (ZMod 2), F₁.image (sp4ZMod2Act M) = F₂ := by
  obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp
    ((isRosenhainSystem_iff_mem_rosenhainSystems F₁).mp hF₁)
  obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp
    ((isRosenhainSystem_iff_mem_rosenhainSystems F₂).mp hF₂)
  obtain ⟨P₁, ⟨hP1sub, hP1card, hP1sum⟩, _⟩ :=
    exists_unique_odd_pair_sum (show m₁ ≠ 0 from fun h => hne₁ (by subst h; ext x; simp))
  obtain ⟨P₂, ⟨hP2sub, hP2card, hP2sum⟩, _⟩ :=
    exists_unique_odd_pair_sum (show m₂ ≠ 0 from fun h => hne₂ (by subst h; ext x; simp))
  obtain ⟨a₁, b₁, hab1, rfl⟩ := Finset.card_eq_two.mp hP1card
  obtain ⟨a₂, b₂, hab2, rfl⟩ := Finset.card_eq_two.mp hP2card
  rw [Finset.sum_pair hab1] at hP1sum; rw [Finset.sum_pair hab2] at hP2sum
  let oa₁ : OddThetaChar2 := ⟨a₁, mem_oddThetaChars.mp (hP1sub (by simp))⟩
  let ob₁ : OddThetaChar2 := ⟨b₁, mem_oddThetaChars.mp (hP1sub (by simp))⟩
  let oa₂ : OddThetaChar2 := ⟨a₂, mem_oddThetaChars.mp (hP2sub (by simp))⟩
  let ob₂ : OddThetaChar2 := ⟨b₂, mem_oddThetaChars.mp (hP2sub (by simp))⟩
  have hne1 : oa₁ ≠ ob₁ := fun h => hab1 (congrArg Subtype.val h)
  have hne2 : oa₂ ≠ ob₂ := fun h => hab2 (congrArg Subtype.val h)
  obtain ⟨σ, hσ_img⟩ := exists_perm_image_eq (show ({oa₁, ob₁} : Finset OddThetaChar2).card =
      ({oa₂, ob₂} : Finset OddThetaChar2).card by rw [Finset.card_pair hne1, Finset.card_pair hne2])
  let M := sp4ZMod2EquivPermOdd.symm σ
  have hM_odd : ∀ o : OddThetaChar2, sp4ZMod2Act M o.1 = (σ o).1 := fun o =>
    congrArg (fun p : Equiv.Perm OddThetaChar2 => (p o).1) (sp4ZMod2EquivPermOdd.apply_symm_apply σ)
  have hM_m1 : vecToThetaChar (M.1 *ᵥ thetaCharToVec m₁) = m₂ := by
    rw [← hP1sum, ← sp4ZMod2Act_add_diff M a₁ b₁]
    change sp4ZMod2Act M oa₁.1 + sp4ZMod2Act M ob₁.1 = m₂
    rw [hM_odd oa₁, hM_odd ob₁]
    have hsum := congrArg (fun T : Finset OddThetaChar2 => ∑ o ∈ T, o.1) hσ_img
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h),
      Finset.sum_pair hne1, Finset.sum_pair hne2] at hsum
    exact hsum.trans hP2sum
  refine ⟨M, ?_⟩
  ext x; simp only [Finset.mem_image, mem_oddThetaChars]
  refine ⟨fun ⟨_, ⟨o, ho, rfl⟩, hx⟩ => ?_, fun ⟨o, ho, hx⟩ => ⟨m₁ + sp4ZMod2Act M⁻¹ o,
    ⟨sp4ZMod2Act M⁻¹ o, (sp4ZMod2Act_preserves_odd M⁻¹).mpr ho, rfl⟩, ?_⟩⟩
  · rw [← hx, sp4ZMod2Act_add_lin, hM_m1]
    exact ⟨sp4ZMod2Act M o, (sp4ZMod2Act_preserves_odd M).mpr ho, rfl⟩
  · rw [← hx, sp4ZMod2Act_add_lin, hM_m1, ← sp4ZMod2Act_mul, mul_inv_cancel, sp4ZMod2Act_one]

/-- $\mathrm{Sp}_{4}(\mathbb{F}_{2})$ acts transitively on the $45$ mixed Göpel tetrads. -/
theorem sp4ZMod2_transitive_mixedGopelTetrads {G₁ G₂ : Finset ThetaChar2}
    (hG₁ : IsMixedGopelTetrad G₁) (hG₂ : IsMixedGopelTetrad G₂) :
    ∃ M : symplecticGroup (Fin 2) (ZMod 2), G₁.image (sp4ZMod2Act M) = G₂ := by
  have repr : ∀ {G : Finset ThetaChar2}, IsMixedGopelTetrad G →
      ∃ p : Equiv.Perm (Fin 6),
        G = {oddCharFin6 (p 0), oddCharFin6 (p 1),
          oddCharFin6 (p 0) + oddCharFin6 (p 2) + oddCharFin6 (p 3),
          oddCharFin6 (p 1) + oddCharFin6 (p 2) + oddCharFin6 (p 3)} := by
    intro G hG
    obtain ⟨m, K, hK, rfl⟩ := (isGopelTetrad_iff_coset G).mp hG.1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_gopelSubgroups.mpr hK)
    set P := synthemeFin15 i
    have hP : IsSyntheme6 P := mem_synthemes6.mp (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hoddCard : ((synthemeToGopelSubgroup P).image (m + ·) |>.filter IsOddThetaChar).card = 2 :=
      by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (synthemeToGopelSubgroup P).image (m + ·)) (p := IsEvenThetaChar)
        have hf :
            ((synthemeToGopelSubgroup P).image (m + ·)).filter (fun z => ¬ IsEvenThetaChar z) =
            ((synthemeToGopelSubgroup P).image (m + ·)).filter IsOddThetaChar := by
          ext z; simp [isOddThetaChar_iff_not_even]
        rw [hf, hG.2, hG.1.1] at hpart; omega
    obtain ⟨o₁, o₂, ho12, hoddEq⟩ := Finset.card_eq_two.mp hoddCard
    have ho1 := Finset.mem_filter.mp (hoddEq ▸ Finset.mem_insert_self o₁ {o₂})
    have ho2 := Finset.mem_filter.mp
      (hoddEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o₂))
    have hsumK : o₁ + o₂ ∈ synthemeToGopelSubgroup P := by
      rw [← gopelSubgroupOf_coset m hK]; exact add_mem_gopelSubgroupOf ho1.1 ho2.1
    have hne0 : o₁ + o₂ ≠ 0 := fun h =>
      ho12 (by rw [← thetaChar2_add_cancel_right o₁ o₂, h, zero_add])
    rw [synthemeToGopelSubgroup_eq] at hsumK
    obtain ⟨u, huP, huSum⟩ := Finset.mem_image.mp
      ((Finset.mem_insert.mp hsumK).resolve_left hne0)
    obtain ⟨j₁, j₂, hj12, rfl⟩ := Finset.card_eq_two.mp (hP.2.1 u huP)
    have hu_eq : ({o₁, o₂} : Finset ThetaChar2) = {oddCharFin6 j₁, oddCharFin6 j₂} := by
      have hu := exists_unique_odd_pair_sum hne0
      refine hu.unique ⟨fun z hz => ?_, Finset.card_pair ho12, Finset.sum_pair ho12⟩
        ⟨fun z hz => ?_, Finset.card_pair (oddCharFin6_injective.ne hj12),
          by rw [Finset.sum_pair (oddCharFin6_injective.ne hj12), ← Finset.sum_pair hj12, huSum]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_oddThetaChars.mpr ho1.2
        · exact mem_oddThetaChars.mpr ho2.2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact mem_oddThetaChars.mpr (oddCharFin6_isOdd _)
    obtain ⟨v, hvP, huv⟩ : ∃ v ∈ P, ({j₁, j₂} : Finset (Fin 6)) ≠ v := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (P.erase {j₁, j₂}).card by
        rw [Finset.card_erase_of_mem huP, hP.1]; omega)
      exact ⟨v, Finset.mem_of_mem_erase hv, (Finset.ne_of_mem_erase hv).symm⟩
    obtain ⟨p, hp01, _, hpP⟩ := syntheme_equiv_ordered hP huP hvP huv
    have hKeq : synthemeToGopelSubgroup P =
        {0, oddCharFin6 (p 0) + oddCharFin6 (p 1),
          oddCharFin6 (p 2) + oddCharFin6 (p 3),
          oddCharFin6 (p 4) + oddCharFin6 (p 5)} := by
      rw [synthemeToGopelSubgroup_eq, hpP, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton,
        Finset.sum_pair (p.injective.ne (by decide : (0 : Fin 6) ≠ 1)),
        Finset.sum_pair (p.injective.ne (by decide : (2 : Fin 6) ≠ 3)),
        Finset.sum_pair (p.injective.ne (by decide : (4 : Fin 6) ≠ 5))]
    have hsum6 : oddCharFin6 (p 0) + oddCharFin6 (p 1) + oddCharFin6 (p 2) + oddCharFin6 (p 3) +
        oddCharFin6 (p 4) + oddCharFin6 (p 5) = 0 := by
      have h0 : ∑ k : Fin 6, oddCharFin6 (p k) = 0 := by
        rw [Equiv.sum_comp p oddCharFin6]; exact sum_oddCharFin6
      simpa [Fin.sum_univ_six, add_assoc] using h0
    have hp0_mem : oddCharFin6 (p 0) ∈ (synthemeToGopelSubgroup P).image (m + ·) := by
      have hm0 : oddCharFin6 (p 0) ∈ ({oddCharFin6 j₁, oddCharFin6 j₂} : Finset ThetaChar2) := by
        have : p 0 ∈ ({j₁, j₂} : Finset (Fin 6)) := by rw [hp01]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with h | h <;> simp [h]
      rw [← hu_eq, Finset.mem_insert, Finset.mem_singleton] at hm0
      rcases hm0 with h | h <;> [exact h ▸ ho1.1; exact h ▸ ho2.1]
    obtain ⟨k₀, hk₀, hmk⟩ := Finset.mem_image.mp hp0_mem
    have hcoset : (synthemeToGopelSubgroup P).image (m + ·) =
        (synthemeToGopelSubgroup P).image (oddCharFin6 (p 0) + ·) := by
      ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨k₀ + x, hK.2.2.1 k₀ hk₀ x hx, by
          rw [← hmk, add_assoc m k₀, thetaChar2_add_cancel_left]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨k₀ + x, hK.2.2.1 k₀ hk₀ x hx, by rw [← hmk, add_assoc]⟩
    refine ⟨p, ?_⟩
    rw [hcoset, hKeq, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, add_zero, thetaChar2_add_cancel_left]
    have hlast : oddCharFin6 (p 0) + (oddCharFin6 (p 4) + oddCharFin6 (p 5)) =
        oddCharFin6 (p 1) + oddCharFin6 (p 2) + oddCharFin6 (p 3) := by
      have := congrArg (· + (oddCharFin6 (p 1) + oddCharFin6 (p 2) + oddCharFin6 (p 3))) hsum6
      rw [zero_add] at this
      have hrearr : oddCharFin6 (p 0) + oddCharFin6 (p 1) + oddCharFin6 (p 2) +
          oddCharFin6 (p 3) + oddCharFin6 (p 4) + oddCharFin6 (p 5) +
          (oddCharFin6 (p 1) + oddCharFin6 (p 2) + oddCharFin6 (p 3)) =
          oddCharFin6 (p 0) + (oddCharFin6 (p 4) + oddCharFin6 (p 5)) +
          ((oddCharFin6 (p 1) + oddCharFin6 (p 1)) +
           (oddCharFin6 (p 2) + oddCharFin6 (p 2)) +
           (oddCharFin6 (p 3) + oddCharFin6 (p 3))) := by abel
      rw [hrearr] at this
      simpa only [thetaChar2_add_self, add_zero] using this
    rw [hlast, add_assoc (oddCharFin6 (p 0)), add_assoc (oddCharFin6 (p 1))]
  obtain ⟨p₁, hG1eq⟩ := repr hG₁
  obtain ⟨p₂, hG2eq⟩ := repr hG₂
  let σ : Equiv.Perm (Fin 6) := p₁.symm.trans p₂
  have hσ (k : Fin 6) : σ (p₁ k) = p₂ k := by
    change p₂ (p₁.symm (p₁ k)) = p₂ k; rw [p₁.symm_apply_apply]
  refine ⟨sp4ZMod2EquivPermFin6.symm σ, ?_⟩
  rw [hG1eq, hG2eq]
  simp only [Finset.image_insert, Finset.image_singleton, sp4ZMod2Act_add3,
    sp4ZMod2Act_symm_permFin6, hσ]

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
