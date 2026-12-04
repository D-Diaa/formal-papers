/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.PadicGL.CliffordFourier
public import PaperLib.RepresentationTheory.PadicGL.FrobeniusReciprocity
public import PaperLib.RepresentationTheory.PadicGL.KlingenInduction
public import PaperLib.RepresentationTheory.PadicGL.Rank4Clifford

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect

/-!
# Unconditional Klingen Mirabolic Criterion

Under standard Lean axioms, unconditional proof of Dijols--Prasad's general-rank Klingen mirabolic
distinction criterion (Dijols--Prasad 2019, Prop. 1 & Cor. 1):

1. **Symplectic and symplectic-mirabolic unimodularity**:
   `PadicGL.isUnimodularGroup_antiDiagSymplectic`, `PadicGL.isClosed_mirabolicInSymplectic`, and
   `PadicGL.isUnimodularGroup_mirabolicInSymplectic`.
2. **Unconditional general-rank Klingen mirabolic criterion**:
   `PadicGL.dijolsPrasad_klingen_exists_char_of_isSmooth`.

## Main declarations

* `PadicGL.isUnimodularGroup_antiDiagSymplectic`, `PadicGL.isClosed_mirabolicInSymplectic`,
  `PadicGL.isUnimodularGroup_mirabolicInSymplectic`
* `PadicGL.dijolsPrasad_klingen_exists_char_of_isSmooth`
-/

@[expose] public section

open Matrix Finset MeasureTheory ValuativeRel
open scoped NNReal Pointwise Topology

namespace PadicGL

open scoped PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 1: Symplectic unimodularity and Klingen matrix helpers -/

section KlingenUnimodularity

private lemma klingenSuperdiagSum_succ_mul {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (b : Bool) (ε' : Fin (r - 1) → Bool)
    (n₀ : AutomorphicForm.maxUnipotentSubgroup R (2 * r))
    (x y : Fin (2 * r) → R) (z : R) :
    klingenSuperdiagSum (r + 1)
      (fun k : Fin ((r + 1) - 1) ↦ if hk : k.1 = 0 then b else ε' ⟨k.1 - 1, by omega⟩)
      (klingenMiddleHom r n₀.1 * klingenUnit r x y z).val =
      (if b then x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ else 0) +
        klingenSuperdiagSum r ε' n₀.1.val := by
  let u₁ : AutomorphicForm.maxUnipotentSubgroup R (2 * (r + 1)) :=
    ⟨klingenMiddleHom r n₀.1, klingenMiddleHom_mem_maxUnipotent r n₀.2⟩
  let u₂ : AutomorphicForm.maxUnipotentSubgroup R (2 * (r + 1)) :=
    ⟨klingenUnit r x y z, klingenUnit_mem_maxUnipotent r x y z⟩
  let ε_cast : Fin ((r + 1) - 1) → Bool := fun k ↦
    if hk : k.1 = 0 then b else ε' ⟨k.1 - 1, by omega⟩
  change klingenSuperdiagSum (r + 1) ε_cast (u₁ * u₂).1.val = _
  rw [klingenSuperdiagSum_mul]
  let e : Fin ((r + 1) - 1) ≃ Fin ((r - 1) + 1) := finCongr (by omega)
  have h1 : klingenSuperdiagSum (r + 1) ε_cast u₁.1.val = klingenSuperdiagSum r ε' n₀.1.val := by
    rw [klingenSuperdiagSum_def, klingenSuperdiagSum_def, ← Equiv.sum_comp e.symm,
      Fin.sum_univ_succ]
    have h0 : (if ε_cast (e.symm 0) then
        u₁.1.val ⟨(e.symm 0).1, by omega⟩ ⟨(e.symm 0).1 + 1, by omega⟩ +
          u₁.1.val ⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩
            ⟨2 * (r + 1) - (e.symm 0).1 - 1, by omega⟩ else 0) = 0 := by
      have ha : u₁.1.val ⟨(e.symm 0).1, by omega⟩ ⟨(e.symm 0).1 + 1, by omega⟩ = 0 := by
        change klingenMiddleMat r n₀.1.val ⟨0, by omega⟩ ⟨1, by omega⟩ = 0
        rw [klingenMiddleMat_def]
        have hn : ¬(0 < (⟨0, by omega⟩ : Fin (2 * (r + 1))).1 ∧
            (⟨0, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1) := by simp
        have hne : (⟨0, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨1, by omega⟩ := by simp
        rw [dite_eq_right_iff.mpr fun h ↦ (hn h).elim, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      have hb : u₁.1.val ⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩
          ⟨2 * (r + 1) - (e.symm 0).1 - 1, by omega⟩ = 0 := by
        change klingenMiddleMat r n₀.1.val ⟨2 * r, by omega⟩ ⟨2 * r + 1, by omega⟩ = 0
        rw [klingenMiddleMat_def]
        have hi : 0 < (⟨2 * r, by omega⟩ : Fin (2 * (r + 1))).1 ∧
            (⟨2 * r, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1 := ⟨by simp; omega, by simp⟩
        have hj : ¬(0 < (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + 1))).1 ∧
            (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1) := by simp
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      rw [ha, hb, add_zero, ite_self]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkval : (e.symm k.succ).1 = k.1 + 1 := rfl
    have hek : ε_cast (e.symm k.succ) = ε' k := by
      have hne : (e.symm k.succ).1 ≠ 0 := by omega
      simp only [ε_cast, hne, ↓reduceDIte]; congr 1
    rw [hek]; split_ifs
    · have ha : u₁.1.val ⟨(e.symm k.succ).1, by omega⟩ ⟨(e.symm k.succ).1 + 1, by omega⟩ =
          n₀.1.val ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ :=
        klingenMiddleHom_mid_apply r n₀.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      have hb : u₁.1.val ⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩
          ⟨2 * (r + 1) - (e.symm k.succ).1 - 1, by omega⟩ =
          n₀.1.val ⟨2 * r - k.1 - 2, by omega⟩ ⟨2 * r - k.1 - 1, by omega⟩ := by
        have hidx1 : (⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩ : Fin (2 * (r + 1))) =
            ⟨(⟨2 * r - k.1 - 2, by omega⟩ : Fin (2 * r)).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [hkval]; omega)
        have hidx2 : (⟨2 * (r + 1) - (e.symm k.succ).1 - 1, by omega⟩ : Fin (2 * (r + 1))) =
            ⟨(⟨2 * r - k.1 - 1, by omega⟩ : Fin (2 * r)).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [hkval]; omega)
        change (klingenMiddleHom r n₀.1).val _ _ = _
        rw [hidx1, hidx2]; exact klingenMiddleHom_mid_apply r n₀.1 _ _
      rw [ha, hb]
    · rfl
  have h2 : klingenSuperdiagSum (r + 1) ε_cast u₂.1.val =
      if b then x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ else 0 := by
    rw [klingenSuperdiagSum_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin (r - 1),
        (if ε_cast (e.symm i.succ) then
          u₂.1.val ⟨(e.symm i.succ).1, by omega⟩ ⟨(e.symm i.succ).1 + 1, by omega⟩ +
            u₂.1.val ⟨2 * (r + 1) - (e.symm i.succ).1 - 2, by omega⟩
              ⟨2 * (r + 1) - (e.symm i.succ).1 - 1, by omega⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkval : (e.symm k.succ).1 = k.1 + 1 := rfl
      have hk2 := k.2
      have ha : u₂.1.val ⟨(e.symm k.succ).1, by omega⟩ ⟨(e.symm k.succ).1 + 1, by omega⟩ = 0 := by
        change klingenUnitMat r x y z ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ = 0
        rw [klingenUnitMat_def]
        have hne : (⟨k.1 + 1, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨k.1 + 2, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hi0 : (⟨k.1 + 1, by omega⟩ : Fin (2 * (r + 1))).1 ≠ 0 := by simp
        have him : 0 < (⟨k.1 + 1, by omega⟩ : Fin (2 * (r + 1))).1 ∧
            (⟨k.1 + 1, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1 := by simp; omega
        have hj : (⟨k.1 + 2, by omega⟩ : Fin (2 * (r + 1))).1 ≠ 2 * r + 1 := by simp; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
          dite_eq_left_of_eq_true (eq_true him), ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      have hb : u₂.1.val ⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩
          ⟨2 * (r + 1) - (e.symm k.succ).1 - 1, by omega⟩ = 0 := by
        change klingenUnitMat r x y z _ _ = 0
        rw [klingenUnitMat_def]
        have hne : (⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩ : Fin (2 * (r + 1))) ≠
            ⟨2 * (r + 1) - (e.symm k.succ).1 - 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp [hkval] at this; omega
        have hi0 : (⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 ≠ 0 := by
          dsimp [hkval]; omega
        have him : 0 < (⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 ∧
            (⟨2 * (r + 1) - (e.symm k.succ).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 <
              2 * r + 1 := ⟨by dsimp [hkval]; omega, by dsimp [hkval]; omega⟩
        have hj : (⟨2 * (r + 1) - (e.symm k.succ).1 - 1, by omega⟩ : Fin (2 * (r + 1))).1 ≠
            2 * r + 1 := by dsimp [hkval]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
          dite_eq_left_of_eq_true (eq_true him), ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      rw [ha, hb, add_zero, ite_self]
    rw [hrest, add_zero]
    have he0 : (e.symm 0).1 = 0 := rfl
    have he0_b : ε_cast (e.symm 0) = b := by simp only [ε_cast, he0, ↓reduceDIte]
    have ha : u₂.1.val ⟨(e.symm 0).1, by omega⟩ ⟨(e.symm 0).1 + 1, by omega⟩ =
        x ⟨0, by omega⟩ := by
      change klingenUnitMat r x y z ⟨0, by omega⟩ ⟨1, by omega⟩ = x ⟨0, by omega⟩
      rw [klingenUnitMat_def]
      have hne : (⟨0, by omega⟩ : Fin (2 * (r + 1))) ≠ ⟨1, by omega⟩ := by simp
      have hi0 : (⟨0, by omega⟩ : Fin (2 * (r + 1))).1 = 0 := rfl
      have hjm : 0 < (⟨1, by omega⟩ : Fin (2 * (r + 1))).1 ∧
          (⟨1, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1 := ⟨by simp, by simp; omega⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_left_iff.mpr fun h ↦ (h hi0).elim,
        dite_eq_left_of_eq_true (eq_true hjm)]; rfl
    have hb : u₂.1.val ⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩
        ⟨2 * (r + 1) - (e.symm 0).1 - 1, by omega⟩ = y ⟨2 * r - 1, by omega⟩ := by
      change klingenUnitMat r x y z _ _ = y ⟨2 * r - 1, by omega⟩
      rw [klingenUnitMat_def]
      have hne : (⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩ : Fin (2 * (r + 1))) ≠
          ⟨2 * (r + 1) - (e.symm 0).1 - 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp [he0] at this; omega
      have hi0 : (⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 ≠ 0 := by
        dsimp [he0]; omega
      have him : 0 < (⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 ∧
          (⟨2 * (r + 1) - (e.symm 0).1 - 2, by omega⟩ : Fin (2 * (r + 1))).1 < 2 * r + 1 :=
        ⟨by dsimp [he0]; omega, by dsimp [he0]; omega⟩
      have hj : (⟨2 * (r + 1) - (e.symm 0).1 - 1, by omega⟩ : Fin (2 * (r + 1))).1 =
          2 * r + 1 := by dsimp [he0]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hi0 h).elim,
        dite_eq_left_of_eq_true (eq_true him), ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
      exact congrArg y (Fin.ext (by dsimp [he0]; omega))
    rw [he0_b, ha, hb]
  rw [h1, h2, add_comm]

private lemma continuous_klingenUnit_row {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) :
    Continuous (fun a : Fin (2 * r) → F ↦ klingenUnit r a 0 0) := by
  have hmat : ∀ sgn : (Fin (2 * r) → F) → (Fin (2 * r) → F), Continuous sgn →
      Continuous (fun a : Fin (2 * r) → F ↦ klingenUnitMat r (sgn a) 0 0) := fun sgn hsgn ↦ by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [klingenUnitMat_def]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact continuous_const
    · simp only [hij, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hmid : 0 < j.1 ∧ j.1 < 2 * r + 1
        · simp only [hmid]; exact (continuous_apply ⟨j.1 - 1, by omega⟩).comp hsgn
        · simp only [hmid, ↓reduceDIte]; exact continuous_const
      · simp only [hi0, ↓reduceIte]
        by_cases hmid : 0 < i.1 ∧ i.1 < 2 * r + 1
        · simp only [hmid]; split_ifs <;> exact continuous_const
        · simp only [hmid, ↓reduceDIte]; exact continuous_const
  refine Units.continuous_iff.mpr ⟨hmat id continuous_id, (hmat Neg.neg continuous_neg).congr ?_⟩
  intro a; change klingenUnitMat r (-a) 0 0 = klingenUnitMat r (-a) (-(0 : Fin (2 * r) → F))
    (a ⬝ᵥ (0 : Fin (2 * r) → F) - 0)
  rw [neg_zero, dotProduct_zero, sub_zero]

private lemma klingenUnit_decomp_row_mul_uPrime {F : Type*} [Field F] (r : ℕ)
    (x y : Fin (2 * r) → F) (z : F) :
    klingenUnit r x y z =
      klingenUnit r (x + antiDiagJ F r *ᵥ y) 0 0 *
        klingenUnit r (-(antiDiagJ F r *ᵥ y)) y (z - (x + antiDiagJ F r *ᵥ y) ⬝ᵥ y) ∧
    klingenUnit r (-(antiDiagJ F r *ᵥ y)) y (z - (x + antiDiagJ F r *ᵥ y) ⬝ᵥ y) ∈
      klingenUPrime F r := by
  refine ⟨?_, ⟨⟨_, _, _, rfl⟩, (klingenUnit_mem_symplecticMirabolic_iff r _ _ _).mpr ?_⟩⟩
  · rw [klingenUnit_mul, zero_add]; congr 1
    · abel
    · ring
  · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, antiDiagJ_mul_self, Matrix.neg_mulVec,
      Matrix.one_mulVec, neg_neg]

private lemma klingenEnvelope_first_last_inv {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {g : GL (Fin (2 * r)) F} (hg : g ∈ klingenEnvelope F r) (x y : Fin (2 * r) → F) :
    (g.invᵀ *ᵥ x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ ∧
      (g.val *ᵥ y) ⟨2 * r - 1, by omega⟩ = y ⟨2 * r - 1, by omega⟩ := by
  have hg_inv : g⁻¹ ∈ klingenEnvelope F r := (klingenEnvelope F r).inv_mem hg
  refine ⟨?_, ?_⟩
  · have hcol : g.inv *ᵥ Pi.single ⟨0, by omega⟩ 1 = Pi.single ⟨0, by omega⟩ 1 :=
      hg_inv.2 (by omega)
    calc (g.invᵀ *ᵥ x) ⟨0, by omega⟩
        = (x ᵥ* g.inv) ⟨0, by omega⟩ := by rw [Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (g.inv *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
          simp only [Matrix.vecMul, dotProduct, Matrix.mulVec_single_one]; rfl
      _ = x ⟨0, by omega⟩ := by rw [hcol, dotProduct_single_one]
  · have hrow := hg.1 (by omega)
    calc (g.val *ᵥ y) ⟨2 * r - 1, by omega⟩
        = ∑ j : Fin (2 * r), g.val ⟨2 * r - 1, by omega⟩ j * y j := rfl
      _ = y ⟨2 * r - 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨2 * r - 1, by omega⟩]
          · rw [hrow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul]
          · intro j _ hj
            have hne : j.1 ≠ 2 * r - 1 := fun h0 ↦ hj (Fin.ext (by dsimp; omega))
            rw [hrow, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Unimodularity of $\mathrm{Sp}_{2r}(F)$ over a nonarchimedean local field $F$. -/
theorem isUnimodularGroup_antiDiagSymplectic {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) :
    let _ : LocallyCompactSpace (antiDiagSymplectic F r) :=
      (isClosed_antiDiagSymplectic F r).locallyCompactSpace
    MeasureTheory.IsUnimodularGroup (antiDiagSymplectic F r) := by
  intro _ s
  obtain ⟨a, ha0, hasq⟩ := exists_unit_sq_ne_one_local F
  let e := (antiDiagSymplecticEquivGLSymplecticFin F r).symm
  have hmem : e.symm s ∈ commutator (TauCeti.GLSymplecticFin r F) := by
    rw [TauCeti.GLSymplecticFin.commutator_eq_top ha0 hasq]; trivial
  rw [← e.apply_symm_apply s]
  exact modularChar_eq_one_of_mem_commutator e.toMonoidHom hmem

/-- Closedness of $P(\mathrm{Sp}_{2r}(F))$ inside $\mathrm{Sp}_{2r}(F)$. -/
theorem isClosed_mirabolicInSymplectic (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) :
    IsClosed (((symplecticMirabolic F r).subgroupOf (antiDiagSymplectic F r) :
      Subgroup (antiDiagSymplectic F r)) : Set (antiDiagSymplectic F r)) :=
  (isClosed_symplecticMirabolic F r).preimage continuous_subtype_val

/-- Unimodularity of $P(\mathrm{Sp}_{2r}(F))$ ($r \ge 1$) inside $\mathrm{Sp}_{2r}(F)$. -/
theorem isUnimodularGroup_mirabolicInSymplectic (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ} (hr : 1 ≤ r) :
    let _ : LocallyCompactSpace (antiDiagSymplectic F r) :=
      (isClosed_antiDiagSymplectic F r).locallyCompactSpace
    let _ : LocallyCompactSpace ((symplecticMirabolic F r).subgroupOf (antiDiagSymplectic F r)) :=
      (isClosed_mirabolicInSymplectic F r).locallyCompactSpace
    MeasureTheory.IsUnimodularGroup
      ((symplecticMirabolic F r).subgroupOf (antiDiagSymplectic F r)) := by
  cases r with
  | zero => omega
  | succ m =>
    intro _ _ n
    let Nm := (symplecticMirabolic F (m + 1)).subgroupOf (antiDiagSymplectic F (m + 1))
    obtain ⟨g, u', hfac⟩ := symplecticMirabolic_succ_factor m (h := n.1.1) n.2
    let midN : antiDiagSymplectic F m →* Nm :=
      { toFun s :=
          have hs := klingenMiddleHom_mem_symplecticMirabolic m s.2
          ⟨⟨klingenMiddleHom m s.1, hs.1⟩, hs⟩
        map_one' := Subtype.ext <| Subtype.ext (map_one (klingenMiddleHom m))
        map_mul' a b := Subtype.ext <| Subtype.ext (map_mul (klingenMiddleHom m) a.1 b.1) }
    obtain ⟨a, ha0, hasq⟩ := exists_unit_sq_ne_one_local F
    let e := (antiDiagSymplecticEquivGLSymplecticFin F m).symm
    have hg_comm : e.symm g ∈ commutator (TauCeti.GLSymplecticFin m F) := by
      rw [TauCeti.GLSymplecticFin.commutator_eq_top ha0 hasq]; trivial
    have hg_mod : Measure.modularCharacter (midN g) = 1 := by
      rw [← e.apply_symm_apply g]
      exact modularChar_eq_one_of_mem_commutator (midN.comp e.toMonoidHom) hg_comm
    rcases u'.2.1 with ⟨x, y, z, hu'_eq⟩
    have hy_eq : y = antiDiagJ F m *ᵥ x :=
      (klingenUnit_mem_symplecticMirabolic_iff m x y z).mp (hu'_eq ▸ u'.2.2)
    have hxy_zero : x ⬝ᵥ y = 0 := by rw [hy_eq]; exact dotProduct_antiDiagJ_self m x
    let uHom : Multiplicative F →* Nm :=
      { toFun t :=
          let c : F := Multiplicative.toAdd t
          have hsp : klingenUnit m (c • x) (c • y) (c • z) ∈ symplecticMirabolic F (m + 1) :=
            (klingenUnit_mem_symplecticMirabolic_iff m _ _ _).mpr
              (by rw [hy_eq, Matrix.mulVec_smul])
          ⟨⟨klingenUnit m (c • x) (c • y) (c • z), hsp.1⟩, hsp⟩
        map_one' := Subtype.ext <| Subtype.ext <| by
          simp only [toAdd_one, zero_smul, klingenUnit_one]; rfl
        map_mul' t₁ t₂ := Subtype.ext <| Subtype.ext <| by
          change klingenUnit m (Multiplicative.toAdd (t₁ * t₂) • x)
              (Multiplicative.toAdd (t₁ * t₂) • y) (Multiplicative.toAdd (t₁ * t₂) • z) =
            klingenUnit m (Multiplicative.toAdd t₁ • x) (Multiplicative.toAdd t₁ • y)
              (Multiplicative.toAdd t₁ • z) *
            klingenUnit m (Multiplicative.toAdd t₂ • x) (Multiplicative.toAdd t₂ • y)
              (Multiplicative.toAdd t₂ • z)
          rw [klingenUnit_mul, toAdd_mul, add_smul, add_smul, add_smul, smul_dotProduct,
            dotProduct_smul, hxy_zero, smul_zero, smul_zero, add_zero] }
    have huHom_cont : Continuous (fun t : F ↦ uHom (Multiplicative.ofAdd t)) := by
      have hmat : ∀ sgn : F → F, Continuous sgn →
          Continuous (fun t : F ↦
            klingenUnitMat m (sgn t • x) (sgn t • y) (sgn t • z)) := fun sgn hsgn ↦ by
        refine continuous_matrix fun i j ↦ ?_
        simp_rw [klingenUnitMat_def]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]; exact continuous_const
        · simp only [hij, ↓reduceIte]
          by_cases hi0 : i.1 = 0
          · simp only [hi0, ↓reduceIte]
            by_cases hmid : 0 < j.1 ∧ j.1 < 2 * m + 1 <;>
              simp only [hmid, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] <;>
              exact hsgn.mul continuous_const
          · simp only [hi0, ↓reduceIte]
            by_cases hmid : 0 < i.1 ∧ i.1 < 2 * m + 1
            · simp only [hmid]
              by_cases hj : j.1 = 2 * m + 1
              · simp only [hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
                exact hsgn.mul continuous_const
              · simp only [hj, ↓reduceIte]; exact continuous_const
            · simp only [hmid, ↓reduceDIte]; exact continuous_const
      refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.mpr
        ⟨hmat id continuous_id, (hmat Neg.neg continuous_neg).congr fun t ↦ ?_⟩) _) _
      change klingenUnitMat m ((-t) • x) ((-t) • y) ((-t) • z) =
        klingenUnitMat m (-(t • x)) (-(t • y)) ((t • x) ⬝ᵥ (t • y) - t • z)
      rw [neg_smul, neg_smul, neg_smul, smul_dotProduct, dotProduct_smul, hxy_zero,
        smul_zero, smul_zero, zero_sub]
    let L0 : Subgroup (Multiplicative F) := 𝒪[F].toAddSubgroup.toSubgroup
    have hcomp : IsCompact ((L0.map uHom : Subgroup Nm) : Set Nm) := by
      have himg : ((L0.map uHom : Subgroup Nm) : Set Nm) =
          (fun t : F ↦ uHom (Multiplicative.ofAdd t)) '' (𝒪[F] : Set F) := by
        ext p; exact ⟨fun ⟨t, ht, hp⟩ ↦ ⟨Multiplicative.toAdd t, ht, hp⟩,
          fun ⟨t, ht, hp⟩ ↦ ⟨Multiplicative.ofAdd t, ht, hp⟩⟩
      rw [himg]; exact (IsNonarchimedeanLocalField.isCompact_closedBall F 1).image huHom_cont
    have hu'_mod : Measure.modularCharacter (uHom (Multiplicative.ofAdd 1)) = 1 :=
      modularCharacter_eq_one_of_mem_compactSubgroup hcomp
        ⟨Multiplicative.ofAdd 1, (1 : 𝒪[F]).2, rfl⟩
    have hn_eq : n = midN g * uHom (Multiplicative.ofAdd 1) := by
      apply Subtype.ext; apply Subtype.ext
      change n.1.1 = klingenMiddleHom m g.1 * klingenUnit m ((1 : F) • x) ((1 : F) • y)
        ((1 : F) • z)
      rw [one_smul, one_smul, one_smul, ← hu'_eq, hfac]
    rw [hn_eq, map_mul, hg_mod, hu'_mod, mul_one]

end KlingenUnimodularity

/-! ### Section 2: General-rank Klingen mirabolic criterion and pillar discharge -/

section KlingenCriterionProof

private lemma isSmooth_quotient_comp {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ G V} (hτ : τ.IsSmooth) {φ : H →* G} (hφ : Continuous φ)
    (K : Submodule ℂ V) (hK : ∀ h : H, K ≤ K.comap (τ (φ h))) :
    (Representation.quotient (MonoidHom.comp τ φ) K hK).IsSmooth := by
  let τH : Representation ℂ H V := MonoidHom.comp τ φ
  have hp : τH.IsSmooth := Representation.isSmooth_iff.mpr fun v ↦ by
    obtain ⟨U, hU⟩ := Representation.isSmooth_iff.mp hτ v
    exact ⟨U.comap φ hφ, fun h hh ↦ hU (φ h) hh⟩
  exact hp.of_surjective { toLinearMap := K.mkQ, isIntertwining' _ := rfl }
    (Submodule.mkQ_surjective K)

private def klingenMidEnv {F : Type*} [CommRing F] (r : ℕ) :
    klingenEnvelope F r →* klingenEnvelope F (r + 1) where
  toFun g := ⟨klingenMiddleHom r g.1, klingenMiddleHom_mem_klingenEnvelope r g.1⟩
  map_one' := Subtype.ext (map_one (klingenMiddleHom r))
  map_mul' a b := Subtype.ext (map_mul (klingenMiddleHom r) a.1 b.1)

private def klingenMidSp {F : Type*} [CommRing F] (r : ℕ) :
    antiDiagSymplectic F r →* klingenEnvelope F (r + 1) where
  toFun s := ⟨klingenMiddleHom r s.1,
    symplecticMirabolic_le_klingenEnvelope F (r + 1)
      (klingenMiddleHom_mem_symplecticMirabolic r s.2)⟩
  map_one' := Subtype.ext (map_one (klingenMiddleHom r))
  map_mul' a b := Subtype.ext (map_mul (klingenMiddleHom r) a.1 b.1)

private def klingenRowEnv {F : Type*} [CommRing F] (r : ℕ) (a : Fin (2 * r) → F) :
    klingenEnvelope F (r + 1) :=
  ⟨klingenUnit r a 0 0, klingenU_le_klingenEnvelope F r ⟨a, 0, 0, rfl⟩⟩

private lemma klingenMidSp_inv_UPrime {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (s : antiDiagSymplectic F r) :
    twistedCoinvariantsSubmodule ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ≤
      (twistedCoinvariantsSubmodule ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1)))
        1 τ).comap (τ (klingenMidSp r s)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u', v, rfl⟩
  rcases u'.2 with ⟨⟨x, y, z, hu'⟩, hu'_sp⟩
  change u'.1.1 = klingenUnit r x y z at hu'
  change u'.1.1 ∈ symplecticMirabolic F (r + 1) at hu'_sp
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.one_apply, one_smul]
  have hnorm : klingenMidSp r s * u'.1 * (klingenMidSp r s)⁻¹ ∈
      (klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1)) := by
    change klingenMiddleHom r s.1 * u'.1.1 * (klingenMiddleHom r s.1)⁻¹ ∈ klingenUPrime F r
    rw [hu', klingenMiddleHom_conj_klingenUnit]
    refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    have hmid_sp := klingenMiddleHom_mem_symplecticMirabolic r s.2
    rw [← klingenMiddleHom_conj_klingenUnit, ← hu']
    exact (symplecticMirabolic F (r + 1)).mul_mem
      ((symplecticMirabolic F (r + 1)).mul_mem hmid_sp hu'_sp)
      ((symplecticMirabolic F (r + 1)).inv_mem hmid_sp)
  have hact : τ (klingenMidSp r s) (τ u'.1 v) =
      τ (klingenMidSp r s * u'.1 * (klingenMidSp r s)⁻¹) (τ (klingenMidSp r s) v) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
  rw [hact]
  have hm := sub_mem_twistedCoinvariantsSubmodule
    ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ
    ⟨_, hnorm⟩ (τ (klingenMidSp r s) v)
  rwa [MonoidHom.one_apply, one_smul] at hm

private lemma klingenRowEnv_inv_UPrime {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (a : Fin (2 * r) → F) :
    twistedCoinvariantsSubmodule ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ≤
      (twistedCoinvariantsSubmodule ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1)))
        1 τ).comap (τ (klingenRowEnv r a)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u', v, rfl⟩
  rcases u'.2 with ⟨⟨x, y, z, hu'⟩, hu'_sp⟩
  change u'.1.1 = klingenUnit r x y z at hu'
  change u'.1.1 ∈ symplecticMirabolic F (r + 1) at hu'_sp
  have hy : y = antiDiagJ F r *ᵥ x :=
    (klingenUnit_mem_symplecticMirabolic_iff r x y z).mp (hu' ▸ hu'_sp)
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.one_apply, one_smul]
  have hcomm : klingenRowEnv r a * u'.1 * (klingenRowEnv r a)⁻¹ ∈
      (klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1)) := by
    change klingenUnit r a 0 0 * u'.1.1 * (klingenUnit r a 0 0)⁻¹ ∈ klingenUPrime F r
    rw [hu', klingenUnit_inv, neg_zero, dotProduct_zero, sub_zero, klingenUnit_mul,
      klingenUnit_mul, add_zero, zero_add, add_zero, show a + x + -a = x by abel]
    exact ⟨⟨x, y, _, rfl⟩, (klingenUnit_mem_symplecticMirabolic_iff r _ _ _).mpr hy⟩
  have hact : τ (klingenRowEnv r a) (τ u'.1 v) =
      τ (klingenRowEnv r a * u'.1 * (klingenRowEnv r a)⁻¹) (τ (klingenRowEnv r a) v) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
  rw [hact]
  have hm := sub_mem_twistedCoinvariantsSubmodule
    ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ
    ⟨_, hcomm⟩ (τ (klingenRowEnv r a) v)
  rwa [MonoidHom.one_apply, one_smul] at hm

private def klingenSpCoinvRep {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) :
    Representation ℂ (antiDiagSymplectic F r)
      (twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ) :=
  Representation.quotient (MonoidHom.comp τ (klingenMidSp r)) _ (klingenMidSp_inv_UPrime τ)

private def klingenRowAction {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (a : Fin (2 * r) → F) :
    twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ →ₗ[ℂ]
      twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ :=
  Submodule.mapQ _ _ (τ (klingenRowEnv r a)) (klingenRowEnv_inv_UPrime τ a)

private lemma klingenMirabolic_le_ker {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1) :
    twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ≤
      LinearMap.ker Λ₀.toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u', v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, MonoidHom.one_apply, one_smul]
  have hint := Representation.IntertwiningMap.isIntertwining _ _ Λ₀ ⟨u'.1, u'.2.2⟩ v
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
    MonoidHom.one_apply, one_mul] at hint
  change Λ₀ (τ u'.1 v) - Λ₀ v = 0
  rw [hint, sub_self]

private def klingenMirabolicLift {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1) :
    twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ →ₗ[ℂ]
      ℂ :=
  (twistedCoinvariantsSubmodule
    ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).liftQ
    Λ₀.toLinearMap (klingenMirabolic_le_ker τ Λ₀)

private lemma klingenMirabolicLift_sp_inv {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (s : antiDiagSymplectic F r)
    (w : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ) :
    klingenMirabolicLift τ Λ₀ (klingenSpCoinvRep τ s w) = klingenMirabolicLift τ Λ₀ w := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
  have hint := Representation.IntertwiningMap.isIntertwining _ _ Λ₀
    ⟨klingenMidSp r s, klingenMiddleHom_mem_symplecticMirabolic r s.2⟩ v
  simp only [charRep_apply, MonoidHom.one_apply, one_mul] at hint
  exact hint

private lemma klingenMirabolicLift_zero_imp_U_inv {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ψ : AddChar F ℂ)
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (hker_zero : ∀ z ∈ twistedSpan (klingenRowAction τ) ψ 0, klingenMirabolicLift τ Λ₀ z = 0)
    (x y : Fin (2 * r) → F) (z : F) (v : V) :
    Λ₀ (τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v) = Λ₀ v := by
  obtain ⟨hdecomp, hu'_mem⟩ := klingenUnit_decomp_row_mul_uPrime r x y z
  let u_p : klingenEnvelope F (r + 1) := ⟨_, klingenU_le_klingenEnvelope F r hu'_mem.1⟩
  have hmul_eq : (⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ :
      klingenEnvelope F (r + 1)) = klingenRowEnv r (x + antiDiagJ F r *ᵥ y) * u_p :=
    Subtype.ext hdecomp
  let q_up := (twistedCoinvariantsSubmodule
    ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).mkQ (τ u_p v)
  have hspan := sub_mem_twistedSpan (klingenRowAction τ) ψ 0 (x + antiDiagJ F r *ᵥ y) q_up
  rw [dotPair_zero_left, AddChar.map_zero_eq_one, one_smul] at hspan
  have hz0 := hker_zero _ hspan
  rw [map_sub, sub_eq_zero] at hz0
  have hlhs : klingenMirabolicLift τ Λ₀
      (klingenRowAction τ (x + antiDiagJ F r *ᵥ y) q_up) =
      Λ₀ (τ (klingenRowEnv r (x + antiDiagJ F r *ᵥ y)) (τ u_p v)) := rfl
  have hrhs : klingenMirabolicLift τ Λ₀ q_up = Λ₀ (τ u_p v) := rfl
  rw [hlhs, hrhs] at hz0
  rw [hmul_eq, map_mul, mul_apply_eq_comp, hz0]
  have hint := Representation.IntertwiningMap.isIntertwining _ _ Λ₀ ⟨u_p, hu'_mem.2⟩ v
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
    MonoidHom.one_apply, one_mul] using hint

private lemma klingenMidEnv_inv_KU {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (g : klingenEnvelope F r) :
    twistedCoinvariantsSubmodule ((klingenU F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ≤
      (twistedCoinvariantsSubmodule ((klingenU F r).subgroupOf (klingenEnvelope F (r + 1)))
        1 τ).comap (τ (klingenMidEnv r g)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, v, rfl⟩
  rcases u.2 with ⟨x, y, z, hu_eq⟩
  change u.1.1 = klingenUnit r x y z at hu_eq
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, MonoidHom.one_apply, one_smul]
  have hconj_mem : klingenMidEnv r g * u.1 * (klingenMidEnv r g)⁻¹ ∈
      (klingenU F r).subgroupOf (klingenEnvelope F (r + 1)) := by
    change klingenMiddleHom r g.1 * u.1.1 * (klingenMiddleHom r g.1)⁻¹ ∈ klingenU F r
    rw [hu_eq, klingenMiddleHom_conj_klingenUnit]; exact ⟨_, _, _, rfl⟩
  have hact : τ (klingenMidEnv r g) (τ u.1 v) =
      τ (klingenMidEnv r g * u.1 * (klingenMidEnv r g)⁻¹) (τ (klingenMidEnv r g) v) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Representation.inv_self_apply]
  rw [hact]
  have hmem := sub_mem_twistedCoinvariantsSubmodule
    ((klingenU F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ
    ⟨_, hconj_mem⟩ (τ (klingenMidEnv r g) v)
  rwa [MonoidHom.one_apply, one_smul] at hmem

private def klingenSpBeta {F : Type*} [Field F] (r : ℕ) (s : antiDiagSymplectic F r) :
    (Fin (2 * r) → F) →ₗ[F] (Fin (2 * r) → F) :=
  Matrix.mulVecLin s.1.invᵀ

private lemma klingenSpBeta_one {F : Type*} [Field F] (r : ℕ) :
    klingenSpBeta (F := F) r 1 = LinearMap.id :=
  LinearMap.ext fun a ↦ funext fun i ↦ by simp [klingenSpBeta]

private lemma klingenSpBeta_mul {F : Type*} [Field F] (r : ℕ) (s₁ s₂ : antiDiagSymplectic F r) :
    klingenSpBeta r (s₁ * s₂) = (klingenSpBeta r s₁).comp (klingenSpBeta r s₂) :=
  LinearMap.ext fun a ↦ funext fun i ↦ by
    change ((s₁ * s₂).1.invᵀ *ᵥ a) i = (s₁.1.invᵀ *ᵥ (s₂.1.invᵀ *ᵥ a)) i
    have hinv : (s₁ * s₂).1.inv = s₂.1.inv * s₁.1.inv :=
      congrArg Units.inv (Subgroup.coe_mul (antiDiagSymplectic F r) s₁ s₂)
    rw [hinv, Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma continuous_klingenSpBeta {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) (a : Fin (2 * r) → F) :
    Continuous (fun s : antiDiagSymplectic F r ↦ klingenSpBeta r s a) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun s : antiDiagSymplectic F r ↦ ∑ j : Fin (2 * r), s.1.inv j i * a j)
  have hsum : ∀ m : ℕ, ∀ f : Fin m → antiDiagSymplectic F r → F, (∀ k, Continuous (f k)) →
      Continuous (fun s ↦ ∑ k : Fin m, f k s) := by
    intro m; induction m with
    | zero => intro _ _; simp_rw [Fin.sum_univ_zero]; exact continuous_const
    | succ m ihm =>
      intro f hf; simp_rw [Fin.sum_univ_castSucc]
      exact (ihm _ fun k ↦ hf k.castSucc).add (hf (Fin.last m))
  exact hsum (2 * r) _ fun j ↦
    ((continuous_apply i).comp ((continuous_apply j).comp
      ((Units.continuous_coe_inv (M := Matrix (Fin (2 * r)) (Fin (2 * r)) F)).comp
        continuous_subtype_val))).mul continuous_const

private lemma klingenRowAction_intertwine {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (s : antiDiagSymplectic F r) (a : Fin (2 * r) → F)
    (w : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ) :
    klingenSpCoinvRep τ s (klingenRowAction τ a w) =
      klingenRowAction τ (klingenSpBeta r s a) (klingenSpCoinvRep τ s w) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
  change Submodule.Quotient.mk (τ (klingenMidSp r s) (τ (klingenRowEnv r a) v)) =
    Submodule.Quotient.mk (τ (klingenRowEnv r (s.1.invᵀ *ᵥ a)) (τ (klingenMidSp r s) v))
  have hconj : klingenMidSp r s * klingenRowEnv r a =
      klingenRowEnv r (s.1.invᵀ *ᵥ a) * klingenMidSp r s := by
    apply Subtype.ext
    change klingenMiddleHom r s.1 * klingenUnit r a 0 0 =
      klingenUnit r (s.1.invᵀ *ᵥ a) 0 0 * klingenMiddleHom r s.1
    have hc := klingenMiddleHom_conj_klingenUnit r s.1 a 0 0
    rw [Matrix.mulVec_zero] at hc
    rw [← hc, inv_mul_cancel_right]
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]

private lemma klingenEnvelope_step_false (F : Type u) [Field F] [TopologicalSpace F]
    (ψ : AddChar F ℂ) {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ {V' : Type v} [AddCommGroup V'] [Module ℂ V']
      (τ' : Representation ℂ (klingenEnvelope F r) V'),
      τ'.IsSmooth →
      IsTrivDistinguished ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)) τ' →
      ∃ ε' : Fin (r - 1) → Bool,
        IsDistinguished
          ((AutomorphicForm.maxUnipotentSubgroup F (2 * r)).subgroupOf (klingenEnvelope F r))
          ((klingenUnipotentChar r ψ ε').comp
            (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F r)).toMonoidHom)
          τ')
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (hτ_smooth : τ.IsSmooth)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (hΛ₀_ne : Λ₀ ≠ 0)
    (hker_zero : ∀ z ∈ twistedSpan (klingenRowAction τ) ψ 0, klingenMirabolicLift τ Λ₀ z = 0) :
    ∃ ε : Fin ((r + 1) - 1) → Bool,
      IsDistinguished
        ((AutomorphicForm.maxUnipotentSubgroup F (2 * (r + 1))).subgroupOf
          (klingenEnvelope F (r + 1)))
        ((klingenUnipotentChar (r + 1) ψ ε).comp
          (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F (r + 1))).toMonoidHom)
        τ := by
  classical
  have hmidEnv_cont : Continuous (klingenMidEnv (F := F) r) :=
    Continuous.subtype_mk ((continuous_klingenMiddleHom r).comp continuous_subtype_val) _
  have hΛ₀_U := klingenMirabolicLift_zero_imp_U_inv ψ τ Λ₀ hker_zero
  let K_U := twistedCoinvariantsSubmodule
    ((klingenU F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ
  let τ₀ := Representation.quotient (MonoidHom.comp τ (klingenMidEnv r)) K_U
    (klingenMidEnv_inv_KU τ)
  have hτ₀_smooth : τ₀.IsSmooth :=
    isSmooth_quotient_comp hτ_smooth hmidEnv_cont K_U (klingenMidEnv_inv_KU τ)
  have hKU_le_ker : K_U ≤ LinearMap.ker Λ₀.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    rcases u.2 with ⟨x, y, z, hu_eq⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, MonoidHom.one_apply, one_smul]
    change Λ₀ (τ u.1 v) - Λ₀ v = 0
    have hu_sub : u.1 = ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ :=
      Subtype.ext hu_eq
    rw [hu_sub, hΛ₀_U x y z v, sub_self]
  let φ₀ : V ⧸ K_U →ₗ[ℂ] ℂ := K_U.liftQ Λ₀.toLinearMap hKU_le_ker
  have hφ₀_mk : ∀ v : V, φ₀ (K_U.mkQ v) = Λ₀ v := fun _ ↦ rfl
  have hτ₀_dist :
      IsTrivDistinguished ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)) τ₀ := by
    rw [isTrivDistinguished_iff, isDistinguished_iff_exists_ne_zero]
    refine ⟨{ toLinearMap := φ₀
              isIntertwining' p := LinearMap.ext fun q ↦ ?_ },
      fun h0 ↦ hΛ₀_ne <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
        congrArg (fun f : HomSpace _ τ₀ 1 ↦ f (K_U.mkQ v)) h0⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_U q
    have hact : (τ₀.comp ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)).subtype p)
        (K_U.mkQ v) = K_U.mkQ (τ (klingenMidEnv r p.1) v) := rfl
    have hrhs : charRep (1 : (symplecticMirabolic F r).subgroupOf (klingenEnvelope F r) →* ℂ)
        p (φ₀ (K_U.mkQ v)) = φ₀ (K_U.mkQ v) := one_mul _
    change φ₀ ((τ₀.comp ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)).subtype p)
        (K_U.mkQ v)) = charRep 1 p (φ₀ (K_U.mkQ v))
    rw [hact, hrhs, hφ₀_mk, hφ₀_mk]
    have hint := Representation.IntertwiningMap.isIntertwining _ _ Λ₀
      ⟨klingenMidEnv r p.1, klingenMiddleHom_mem_symplecticMirabolic r p.2.1⟩ v
    simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
      MonoidHom.one_apply, one_mul] using hint
  obtain ⟨ε', hε'⟩ := ih τ₀ hτ₀_smooth hτ₀_dist
  rw [isDistinguished_iff_exists_ne_zero] at hε'
  obtain ⟨Λ', hΛ'_ne⟩ := hε'
  let ε_succ : Fin ((r + 1) - 1) → Bool := fun k ↦
    if hk : k.1 = 0 then false else ε' ⟨k.1 - 1, by omega⟩
  refine ⟨ε_succ, ?_⟩
  rw [isDistinguished_iff_exists_ne_zero]
  refine ⟨{ toLinearMap := Λ'.toLinearMap.comp K_U.mkQ
            isIntertwining' u := LinearMap.ext fun v ↦ ?_ },
    fun h0 ↦ hΛ'_ne <| Representation.IntertwiningMap.ext <| LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_U q
      exact congrArg (fun f ↦ f.toLinearMap v) h0⟩
  obtain ⟨n₀, x, y, z, hfac⟩ := maxUnipotent_succ_factor r u.2
  let n₀_env : (AutomorphicForm.maxUnipotentSubgroup F (2 * r)).subgroupOf
      (klingenEnvelope F r) :=
    ⟨⟨n₀.1, maxUnipotent_le_klingenEnvelope F r n₀.2⟩, n₀.2⟩
  let u_kling : (klingenU F r).subgroupOf (klingenEnvelope F (r + 1)) :=
    ⟨⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩, ⟨x, y, z, rfl⟩⟩
  have hu_eq : u.1 = klingenMidEnv r n₀_env.1 * u_kling.1 := Subtype.ext hfac
  have hmk_u : K_U.mkQ (τ u_kling.1 v) = K_U.mkQ v := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hm := sub_mem_twistedCoinvariantsSubmodule
      ((klingenU F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ u_kling v
    rwa [MonoidHom.one_apply, one_smul] at hm
  have hΛ' := Representation.IntertwiningMap.isIntertwining _ _ Λ' n₀_env (K_U.mkQ v)
  simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    charRep_apply, klingenUnipotentChar_apply] at hΛ' ⊢
  change Λ' (K_U.mkQ (τ u.1 v)) =
    ψ (klingenSuperdiagSum (r + 1) ε_succ u.1.1.val) * Λ' (K_U.mkQ v)
  rw [hu_eq, map_mul, mul_apply_eq_comp,
    show K_U.mkQ (τ (klingenMidEnv r n₀_env.1) (τ u_kling.1 v)) =
      τ₀ n₀_env.1 (K_U.mkQ (τ u_kling.1 v)) from rfl,
    hmk_u, hΛ']
  congr 1; congr 1
  have hsum := klingenSuperdiagSum_succ_mul hr false ε' n₀ x y z
  rw [show (if (false : Bool) then x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ else 0) = 0 from rfl,
    zero_add] at hsum
  have hlhs : klingenSuperdiagSum r ε'
      ((Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F r)).toMonoidHom
        n₀_env).1.val = klingenSuperdiagSum r ε' n₀.1.val := rfl
  have hrhs : klingenSuperdiagSum (r + 1) ε_succ
      (klingenMidEnv r n₀_env.1 * u_kling.1).1.val =
      klingenSuperdiagSum (r + 1) ε_succ
        (klingenMiddleHom r n₀.1 * klingenUnit r x y z).val := rfl
  rw [hlhs, hrhs, hsum]

private lemma klingenRowEnv_zero {F : Type*} [CommRing F] (r : ℕ) :
    klingenRowEnv (F := F) r 0 = 1 :=
  Subtype.ext (klingenUnit_one r)

private lemma klingenRowEnv_add {F : Type*} [CommRing F] (r : ℕ) (a₁ a₂ : Fin (2 * r) → F) :
    klingenRowEnv r (a₁ + a₂) = klingenRowEnv r a₁ * klingenRowEnv r a₂ :=
  Subtype.ext <| by
    change klingenUnit r (a₁ + a₂) 0 0 = klingenUnit r a₁ 0 0 * klingenUnit r a₂ 0 0
    rw [klingenUnit_mul, add_zero, dotProduct_zero, add_zero, add_zero]

private lemma continuous_klingenRowEnv {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) : Continuous (klingenRowEnv (F := F) r) :=
  Continuous.subtype_mk (continuous_klingenUnit_row r) _

private lemma klingenSpCoinvRep_isSmooth {F : Type*} [Field F] [TopologicalSpace F]
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (klingenEnvelope F (r + 1)) V} (hτ : τ.IsSmooth) :
    (klingenSpCoinvRep τ).IsSmooth :=
  isSmooth_quotient_comp hτ
    (Continuous.subtype_mk ((continuous_klingenMiddleHom r).comp continuous_subtype_val) _)
    _ (klingenMidSp_inv_UPrime τ)

private lemma klingenRowAction_zero {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) :
    klingenRowAction τ 0 = LinearMap.id := by
  apply Submodule.linearMap_qext; ext v
  change Submodule.Quotient.mk (τ (klingenRowEnv r 0) v) = Submodule.Quotient.mk v
  rw [klingenRowEnv_zero, map_one]; rfl

private lemma klingenRowAction_add {F : Type*} [Field F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (a₁ a₂ : Fin (2 * r) → F) :
    klingenRowAction τ (a₁ + a₂) = (klingenRowAction τ a₁).comp (klingenRowAction τ a₂) := by
  apply Submodule.linearMap_qext; ext v
  change Submodule.Quotient.mk (τ (klingenRowEnv r (a₁ + a₂)) v) =
    Submodule.Quotient.mk (τ (klingenRowEnv r a₁) (τ (klingenRowEnv r a₂) v))
  rw [klingenRowEnv_add, map_mul, mul_apply_eq_comp]

private lemma klingenRowAction_isSmooth {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (klingenEnvelope F (r + 1)) V}
    (hτ : τ.IsSmooth)
    (w : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ) :
    ∃ n : ℤ, ∀ u ∈ TauCeti.localLatticeBox F (2 * r) n, klingenRowAction τ u w = w := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨U_op, hU_op⟩ := Representation.isSmooth_iff.mp hτ v
  have hnhds : klingenRowEnv r ⁻¹' (U_op : Set (klingenEnvelope F (r + 1))) ∈
      𝓝 (0 : Fin (2 * r) → F) :=
    (continuous_klingenRowEnv r).continuousAt.preimage_mem_nhds
      (U_op.isOpen.mem_nhds (by rw [klingenRowEnv_zero]; exact U_op.one_mem))
  obtain ⟨n_lvl, hn_lvl⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hnhds
  exact ⟨n_lvl, fun u hu ↦ by
    change Submodule.Quotient.mk (τ (klingenRowEnv r u) v) = Submodule.Quotient.mk v
    rw [hU_op (klingenRowEnv r u) (hn_lvl hu)]⟩

private def klingenE0 (F : Type*) [Field F] (r : ℕ) (hr : 1 ≤ r) : Fin (2 * r) → F :=
  Pi.single ⟨0, by omega⟩ 1

private lemma klingenE0_ne_zero (F : Type*) [Field F] (r : ℕ) (hr : 1 ≤ r) :
    klingenE0 F r hr ≠ 0 := fun h0 ↦ one_ne_zero (α := F) <| by
  have h := congrFun h0 ⟨0, by omega⟩
  dsimp only [klingenE0] at h; rwa [Pi.single_eq_same, Pi.zero_apply] at h

private def klingenSpOrb (F : Type*) [Field F] (r : ℕ) (hr : 1 ≤ r)
    (s : antiDiagSymplectic F r) : Fin (2 * r) → F :=
  s.1.inv *ᵥ klingenE0 F r hr

private lemma klingenSpOrb_pair {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (s : antiDiagSymplectic F r) (a : Fin (2 * r) → F) :
    dotPair (2 * r) (klingenE0 F r hr) (klingenSpBeta r s a) =
      dotPair (2 * r) (klingenSpOrb F r hr s) a := by
  dsimp only [klingenE0, klingenSpOrb]
  rw [dotPair_single_left, one_mul, dotPair_def]
  change (s.1.invᵀ *ᵥ a) ⟨0, by omega⟩ =
    ∑ i : Fin (2 * r), (s.1.inv *ᵥ Pi.single ⟨0, by omega⟩ (1 : F)) i * a i
  have hcol : s.1.inv *ᵥ Pi.single ⟨0, by omega⟩ (1 : F) = fun i ↦ s.1.inv i ⟨0, by omega⟩ :=
    Matrix.mulVec_single_one s.1.inv ⟨0, by omega⟩
  rw [hcol]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private abbrev klingenMirabolicInSp (F : Type*) [Field F] (r : ℕ) :
    Subgroup (antiDiagSymplectic F r) :=
  (symplecticMirabolic F r).subgroupOf (antiDiagSymplectic F r)

private lemma mem_klingenMirabolicInSp_iff {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (s : antiDiagSymplectic F r) :
    s ∈ klingenMirabolicInSp F r ↔ klingenSpOrb F r hr s = klingenE0 F r hr := by
  change (s.1 ∈ antiDiagSymplectic F r ∧
    ∀ hr2 : 0 < 2 * r, s.1.val *ᵥ Pi.single ⟨0, hr2⟩ 1 = Pi.single ⟨0, hr2⟩ 1) ↔
    s.1.inv *ᵥ klingenE0 F r hr = klingenE0 F r hr
  refine ⟨fun ⟨_, hfix⟩ ↦ ?_, fun hinv ↦ ⟨s.2, fun hr2 ↦ ?_⟩⟩
  · dsimp only [klingenE0]
    calc s.1.inv *ᵥ Pi.single ⟨0, by omega⟩ (1 : F)
        = s.1.inv *ᵥ (s.1.val *ᵥ Pi.single ⟨0, by omega⟩ 1) := by rw [hfix (by omega)]
      _ = (s.1.inv * s.1.val) *ᵥ Pi.single ⟨0, by omega⟩ 1 := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single ⟨0, by omega⟩ 1 := by rw [s.1.inv_val, Matrix.one_mulVec]
  · have heq : Pi.single ⟨0, hr2⟩ (1 : F) = klingenE0 F r hr := rfl
    rw [heq]
    calc s.1.val *ᵥ klingenE0 F r hr
        = s.1.val *ᵥ (s.1.inv *ᵥ klingenE0 F r hr) := by rw [hinv]
      _ = (s.1.val * s.1.inv) *ᵥ klingenE0 F r hr := by rw [Matrix.mulVec_mulVec]
      _ = klingenE0 F r hr := by rw [s.1.val_inv, Matrix.one_mulVec]

private lemma klingenStalk_invariant {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ}
    (hr : 1 ≤ r) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (n_s : klingenMirabolicInSp F r) :
    twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr) ≤
      (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)).comap
        (klingenSpCoinvRep τ n_s.1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, klingenRowAction_intertwine]
  have hpair : dotPair (2 * r) (klingenE0 F r hr) (klingenSpBeta r n_s.1 a) =
      dotPair (2 * r) (klingenE0 F r hr) a := by
    rw [klingenSpOrb_pair, (mem_klingenMirabolicInSp_iff hr n_s.1).mp n_s.2]
  rw [← hpair]
  exact sub_mem_twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)
    (klingenSpBeta r n_s.1 a) (klingenSpCoinvRep τ n_s.1 w)

private lemma klingenKer_invariant {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (s : antiDiagSymplectic F r) :
    twistedSpan (klingenRowAction τ) ψ 0 ≤
      (twistedSpan (klingenRowAction τ) ψ 0).comap (klingenSpCoinvRep τ s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, w, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, klingenRowAction_intertwine]
  have hpair : dotPair (2 * r) (0 : Fin (2 * r) → F) (klingenSpBeta r s a) =
      dotPair (2 * r) 0 a := by rw [dotPair_zero_left, dotPair_zero_left]
  rw [← hpair]
  exact sub_mem_twistedSpan (klingenRowAction τ) ψ 0
    (klingenSpBeta r s a) (klingenSpCoinvRep τ s w)

private abbrev klingenStalkRep {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ} (hr : 1 ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) :
    Representation ℂ (klingenMirabolicInSp F r)
      (twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ⧸
        twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)) :=
  Representation.quotient
    (MonoidHom.comp (klingenSpCoinvRep τ) (klingenMirabolicInSp F r).subtype)
    (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)) (klingenStalk_invariant ψ hr τ)

private lemma klingenStalkRep_isSmooth {F : Type u} [Field F]
    [TopologicalSpace F] (ψ : AddChar F ℂ) {r : ℕ} (hr : 1 ≤ r)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (klingenEnvelope F (r + 1)) V} (hτ : τ.IsSmooth) :
    (klingenStalkRep ψ hr τ).IsSmooth :=
  ((klingenSpCoinvRep_isSmooth hτ).comp_subtype (klingenMirabolicInSp F r)).of_surjective
    { toLinearMap := (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)).mkQ
      isIntertwining' _ := rfl }
    (Submodule.mkQ_surjective _)

private abbrev klingenKerRep {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) :
    Representation ℂ (antiDiagSymplectic F r) (twistedSpan (klingenRowAction τ) ψ 0) :=
  Representation.subrepresentation (klingenSpCoinvRep τ)
    (twistedSpan (klingenRowAction τ) ψ 0) (klingenKer_invariant ψ τ)

private def klingenKerFunctional {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1) :
    Representation.IntertwiningMap (klingenKerRep ψ τ)
      (charRep (1 : antiDiagSymplectic F r →* ℂ)) where
  toLinearMap := (klingenMirabolicLift τ Λ₀).comp (twistedSpan (klingenRowAction τ) ψ 0).subtype
  isIntertwining' s := LinearMap.ext fun z ↦ by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, charRep_apply,
      MonoidHom.one_apply, one_mul]
    exact klingenMirabolicLift_sp_inv τ Λ₀ s z.1

private def klingenProjToStalk {F : Type*} [Field F] (ψ : AddChar F ℂ) {r : ℕ} (hr : 1 ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) :
    V →ₗ[ℂ]
      twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ⧸
        twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr) :=
  (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)).mkQ.comp
    (twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).mkQ

private lemma comp_ne_zero_of_surjective {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    {f : M₂ →ₗ[ℂ] M₃} {g : M₁ →ₗ[ℂ] M₂} (hf : f ≠ 0) (hg : Function.Surjective g) :
    f.comp g ≠ 0 := fun h0 ↦ hf <| LinearMap.ext fun y ↦ by
  obtain ⟨x, rfl⟩ := hg y
  exact congrArg (fun h : M₁ →ₗ[ℂ] M₃ ↦ h x) h0

private lemma intertwining_comp_equiv_ne_zero {G : Type*} [Group G]
    {W₁ W₂ W₃ : Type*} [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃]
    {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂} {ρ₃ : Representation ℂ G W₃}
    (Ψ : ρ₁.Equiv ρ₂) {ℓ : Representation.IntertwiningMap ρ₁ ρ₃} (hℓ : ℓ ≠ 0) :
    ℓ.comp Ψ.symm.toIntertwiningMap ≠ 0 :=
  fun h0 ↦ hℓ <| Representation.IntertwiningMap.ext <| LinearMap.ext fun z ↦ by
    have h := congrArg (fun f : Representation.IntertwiningMap ρ₂ ρ₃ ↦ f (Ψ z)) h0
    change ℓ (Ψ.symm (Ψ z)) = 0 at h
    rwa [Ψ.symm_apply_apply] at h

private lemma klingenEnvelope_exists_stalk_functional (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {r : ℕ} (hr : 1 ≤ r)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (hτ_smooth : τ.IsSmooth)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (z₀ : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ)
    (hz₀_mem : z₀ ∈ twistedSpan (klingenRowAction τ) ψ 0)
    (hz₀_ne : klingenMirabolicLift τ Λ₀ z₀ ≠ 0) :
    ∃ lam₀ : Representation.IntertwiningMap (klingenStalkRep ψ hr τ)
      (charRep (1 : klingenMirabolicInSp F r →* ℂ)), lam₀ ≠ 0 := by
  classical
  have hS_prof := isLocallyProfinite_of_isClosed_subgroup (isLocallyProfinite_gl F (2 * r))
    (isClosed_antiDiagSymplectic F r)
  have _ : T2Space (antiDiagSymplectic F r) := hS_prof.1
  have _ : LocallyCompactSpace (antiDiagSymplectic F r) :=
    (isClosed_antiDiagSymplectic F r).locallyCompactSpace
  have _ : TotallyDisconnectedSpace (antiDiagSymplectic F r) := hS_prof.totallyDisconnectedSpace
  have _ : SecondCountableTopology (antiDiagSymplectic F r) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hρ_smooth : (klingenSpCoinvRep τ).IsSmooth := klingenSpCoinvRep_isSmooth hτ_smooth
  obtain ⟨Ψ, _⟩ := abstract_clifford_equiv hψ (klingenSpCoinvRep τ) hρ_smooth
    (klingenRowAction τ) (klingenRowAction_zero τ) (klingenRowAction_add τ)
    (klingenRowAction_isSmooth hτ_smooth) (klingenSpBeta r) (klingenSpBeta_one r)
    (klingenSpBeta_mul r) (continuous_klingenSpBeta r) (klingenRowAction_intertwine τ)
    (klingenE0 F r hr) (klingenE0_ne_zero F r hr) (klingenSpOrb F r hr) (klingenSpOrb_pair hr)
    (klingenMirabolicInSp F r) (mem_klingenMirabolicInSp_iff hr)
    (antiDiagSymplectic_local_sections F hr) (klingenStalk_invariant ψ hr τ)
    (klingenKer_invariant ψ τ)
  have hstalk_smooth : (klingenStalkRep ψ hr τ).IsSmooth := klingenStalkRep_isSmooth ψ hr hτ_smooth
  have hℓ_ker_ne : klingenKerFunctional ψ τ Λ₀ ≠ 0 := fun h0 ↦ hz₀_ne <|
    congrArg (fun f : Representation.IntertwiningMap (klingenKerRep ψ τ) (charRep 1) ↦
      f ⟨z₀, hz₀_mem⟩) h0
  let ℓ_ind : Representation.IntertwiningMap
      (Representation.compactSmoothInd (klingenMirabolicInSp F r) (klingenStalkRep ψ hr τ))
      (charRep (1 : antiDiagSymplectic F r →* ℂ)) :=
    (klingenKerFunctional ψ τ Λ₀).comp Ψ.symm.toIntertwiningMap
  have hℓ_ind_ne : ℓ_ind ≠ 0 := intertwining_comp_equiv_ne_zero Ψ hℓ_ker_ne
  let hK_closed := isClosed_mirabolicInSymplectic F r
  have _ : LocallyCompactSpace (klingenMirabolicInSp F r) := hK_closed.locallyCompactSpace
  let frob := frobeniusReciprocityCompactSmoothInd (isUnimodularGroup_antiDiagSymplectic (F := F) r)
    hK_closed hstalk_smooth
  let lam_mod := frob ℓ_ind
  have hlam_mod_ne : lam_mod ≠ 0 :=
    fun h0 ↦ hℓ_ind_ne (frob.injective (h0.trans (map_zero frob).symm))
  have hN_uni := isUnimodularGroup_mirabolicInSymplectic F hr
  have hmodN_one : ∀ n_s : klingenMirabolicInSp F r, modularCharComplex _ n_s = 1 := fun n_s ↦ by
    rw [modularCharComplex_apply]
    have h1 : (Measure.modularCharacter n_s : ℝ) = 1 := by
      exact_mod_cast (hN_uni n_s : Measure.modularCharacter n_s = 1)
    rw [h1, Complex.ofReal_one]
  refine ⟨{ toLinearMap := lam_mod.toLinearMap
            isIntertwining' n_s := LinearMap.ext fun q ↦ by
              have hint := Representation.IntertwiningMap.isIntertwining _ _ lam_mod n_s q
              change lam_mod ((klingenStalkRep ψ hr τ) n_s q) =
                (charRep (1 : klingenMirabolicInSp F r →* ℂ) n_s) (lam_mod q)
              simpa only [charRep_apply, hmodN_one n_s, MonoidHom.one_apply, one_mul] using hint },
    fun h0 ↦ hlam_mod_ne <| Representation.IntertwiningMap.ext <|
      congrArg (fun f : Representation.IntertwiningMap (klingenStalkRep ψ hr τ) (charRep 1) ↦
        f.toLinearMap) h0⟩

private lemma mkQ_eq_of_sub_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) {x y : W} (h : x - y ∈ S) : S.mkQ x = S.mkQ y := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h

private lemma mkQ_eq_smul_of_sub_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (S : Submodule ℂ W) {x y : W} {c : ℂ} (h : x - c • y ∈ S) : S.mkQ x = c • S.mkQ y := by
  rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h

private lemma klingenProjToStalk_apply {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (ψ : AddChar F ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (v : V) :
    klingenProjToStalk ψ hr τ v =
      (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)).mkQ
        ((twistedCoinvariantsSubmodule
          ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).mkQ v) := rfl

private lemma klingenProjToStalk_uPrime {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (ψ : AddChar F ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (u' : klingenEnvelope F (r + 1)) (hu' : u'.1 ∈ klingenUPrime F r) (v : V) :
    klingenProjToStalk ψ hr τ (τ u' v) = klingenProjToStalk ψ hr τ v := by
  have hmem : τ u' v - v ∈ twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ := by
    have hm := sub_mem_twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ ⟨u', hu'⟩ v
    rwa [MonoidHom.one_apply, one_smul] at hm
  have hmk := mkQ_eq_of_sub_mem
    (twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ) hmem
  rw [klingenProjToStalk_apply, klingenProjToStalk_apply, hmk]

private lemma klingenRowAction_mkQ {F : Type*} [Field F] {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (a : Fin (2 * r) → F) (v : V) :
    klingenRowAction τ a ((twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).mkQ v) =
    (twistedCoinvariantsSubmodule
      ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ).mkQ
      (τ (klingenRowEnv r a) v) := rfl

private lemma klingenProjToStalk_row {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (ψ : AddChar F ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V)
    (a : Fin (2 * r) → F) (v : V) :
    klingenProjToStalk ψ hr τ (τ (klingenRowEnv r a) v) =
      ψ (a ⟨0, by omega⟩) • klingenProjToStalk ψ hr τ v := by
  have hpair : dotPair (2 * r) (klingenE0 F r hr) a = a ⟨0, by omega⟩ := by
    dsimp only [klingenE0]; rw [dotPair_single_left, one_mul]
  let S₁ := twistedCoinvariantsSubmodule
    ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ
  let S₂ := twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr)
  have hmem : klingenRowAction τ a (S₁.mkQ v) - ψ (a ⟨0, by omega⟩) • S₁.mkQ v ∈ S₂ := by
    rw [← hpair]
    exact sub_mem_twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr) a (S₁.mkQ v)
  have hq : S₂.mkQ (klingenRowAction τ a (S₁.mkQ v)) = ψ (a ⟨0, by omega⟩) • S₂.mkQ (S₁.mkQ v) :=
    mkQ_eq_smul_of_sub_mem S₂ hmem
  exact (congrArg S₂.mkQ (klingenRowAction_mkQ τ a v).symm).trans hq

private lemma klingenEnvelope_exists_xi_functional (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {r : ℕ} (hr : 1 ≤ r)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (hτ_smooth : τ.IsSmooth)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (z₀ : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ)
    (hz₀_mem : z₀ ∈ twistedSpan (klingenRowAction τ) ψ 0)
    (hz₀_ne : klingenMirabolicLift τ Λ₀ z₀ ≠ 0) :
    ∃ Λ₁ : V →ₗ[ℂ] ℂ, Λ₁ ≠ 0 ∧
      (∀ (x y : Fin (2 * r) → F) (z : F) (v : V),
        Λ₁ (τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v) =
          ψ (x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩) * Λ₁ v) ∧
      (∀ (n_s : (symplecticMirabolic F r).subgroupOf (antiDiagSymplectic F r)) (v : V),
        Λ₁ (τ (klingenMidSp r n_s.1) v) = Λ₁ v) := by
  classical
  obtain ⟨lam₀, hlam₀_ne⟩ := klingenEnvelope_exists_stalk_functional F ψ hψ hr τ hτ_smooth
    Λ₀ z₀ hz₀_mem hz₀_ne
  let Λ₁ : V →ₗ[ℂ] ℂ := lam₀.toLinearMap.comp (klingenProjToStalk ψ hr τ)
  have hproj_surj : Function.Surjective (klingenProjToStalk ψ hr τ) :=
    (Submodule.mkQ_surjective (twistedSpan (klingenRowAction τ) ψ (klingenE0 F r hr))).comp
      (Submodule.mkQ_surjective
        (twistedCoinvariantsSubmodule
          ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ))
  have hlam₀_lin_ne : lam₀.toLinearMap ≠ 0 :=
    fun h0 ↦ hlam₀_ne (Representation.IntertwiningMap.ext h0)
  have hΛ₁_ne : Λ₁ ≠ 0 := comp_ne_zero_of_surjective hlam₀_lin_ne hproj_surj
  refine ⟨Λ₁, hΛ₁_ne, fun x y z v ↦ ?_, fun n_s v ↦ ?_⟩
  · obtain ⟨hdecomp, hu'_mem⟩ := klingenUnit_decomp_row_mul_uPrime r x y z
    let a := x + antiDiagJ F r *ᵥ y
    let u_p : klingenEnvelope F (r + 1) := ⟨_, klingenU_le_klingenEnvelope F r hu'_mem.1⟩
    have hmul_eq : (⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ :
        klingenEnvelope F (r + 1)) = klingenRowEnv r a * u_p := Subtype.ext hdecomp
    have ha0 : a ⟨0, by omega⟩ = x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ := by
      simp only [a, Pi.add_apply, Matrix.mulVec, dotProduct]
      congr 1
      rw [Finset.sum_eq_single ⟨2 * r - 1, by omega⟩]
      · simp [antiDiagJ_apply, show 0 < r by omega]
      · intro j _ hj
        have hne : j.1 ≠ 2 * r - 1 := fun h0 ↦ hj (Fin.ext (by dsimp; omega))
        simp [antiDiagJ_apply, show 0 < r by omega, hne]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hrow := klingenProjToStalk_row hr ψ τ a (τ u_p v)
    have hu := klingenProjToStalk_uPrime hr ψ τ u_p hu'_mem v
    have hproj1 : klingenProjToStalk ψ hr τ (τ (klingenRowEnv r a) (τ u_p v)) =
        ψ (a ⟨0, by omega⟩) • klingenProjToStalk ψ hr τ v :=
      hrow.trans (congrArg (ψ (a ⟨0, by omega⟩) • ·) hu)
    have hproj : klingenProjToStalk ψ hr τ (τ (klingenRowEnv r a) (τ u_p v)) =
        ψ (x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩) • klingenProjToStalk ψ hr τ v :=
      hproj1.trans (congrArg (fun c : F ↦ ψ c • klingenProjToStalk ψ hr τ v) ha0)
    have hact : τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v =
        τ (klingenRowEnv r a) (τ u_p v) := by
      rw [hmul_eq, map_mul, mul_apply_eq_comp]
    have hstep1 : Λ₁ (τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v) =
        lam₀.toLinearMap (klingenProjToStalk ψ hr τ (τ (klingenRowEnv r a) (τ u_p v))) :=
      congrArg Λ₁ hact
    exact hstep1.trans <| (congrArg lam₀.toLinearMap hproj).trans <|
      (lam₀.toLinearMap.map_smul _ _).trans (smul_eq_mul _ _)
  · have hint := Representation.IntertwiningMap.isIntertwining _ _ lam₀ n_s
      (klingenProjToStalk ψ hr τ v)
    change Λ₁ (τ (klingenMidSp r n_s.1) v) =
      (charRep (1 : klingenMirabolicInSp F r →* ℂ) n_s) (Λ₁ v) at hint
    simpa only [charRep_apply, MonoidHom.one_apply, one_mul] using hint

private lemma klingenEnvelope_step_true (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ {V' : Type v} [AddCommGroup V'] [Module ℂ V']
      (τ' : Representation ℂ (klingenEnvelope F r) V'),
      τ'.IsSmooth →
      IsTrivDistinguished ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)) τ' →
      ∃ ε' : Fin (r - 1) → Bool,
        IsDistinguished
          ((AutomorphicForm.maxUnipotentSubgroup F (2 * r)).subgroupOf (klingenEnvelope F r))
          ((klingenUnipotentChar r ψ ε').comp
            (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F r)).toMonoidHom)
          τ')
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (klingenEnvelope F (r + 1)) V) (hτ_smooth : τ.IsSmooth)
    (Λ₀ : HomSpace ((symplecticMirabolic F (r + 1)).subgroupOf (klingenEnvelope F (r + 1))) τ 1)
    (z₀ : twistedCoinvariants ((klingenUPrime F r).subgroupOf (klingenEnvelope F (r + 1))) 1 τ)
    (hz₀_mem : z₀ ∈ twistedSpan (klingenRowAction τ) ψ 0)
    (hz₀_ne : klingenMirabolicLift τ Λ₀ z₀ ≠ 0) :
    ∃ ε : Fin ((r + 1) - 1) → Bool,
      IsDistinguished
        ((AutomorphicForm.maxUnipotentSubgroup F (2 * (r + 1))).subgroupOf
          (klingenEnvelope F (r + 1)))
        ((klingenUnipotentChar (r + 1) ψ ε).comp
          (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F (r + 1))).toMonoidHom)
        τ := by
  classical
  obtain ⟨Λ₁, hΛ₁_ne, hΛ₁_U, hΛ₁_N⟩ :=
    klingenEnvelope_exists_xi_functional F ψ hψ hr τ hτ_smooth Λ₀ z₀ hz₀_mem hz₀_ne
  have hmidEnv_cont : Continuous (klingenMidEnv (F := F) r) :=
    Continuous.subtype_mk ((continuous_klingenMiddleHom r).comp continuous_subtype_val) _
  let S_ξ : Set V := {w : V | ∃ (x y : Fin (2 * r) → F) (z : F) (v : V),
    w = τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v -
      ψ (x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩) • v}
  let K_ξ : Submodule ℂ V := Submodule.span ℂ S_ξ
  have hEnv₀_inv_Kξ : ∀ g : klingenEnvelope F r,
      K_ξ ≤ K_ξ.comap (τ (klingenMidEnv r g)) := fun g ↦ by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, z, v, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul]
    have hact : τ (klingenMidEnv r g)
        (τ ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩ v) =
        τ ⟨klingenUnit r (g.1.invᵀ *ᵥ x) (g.1.val *ᵥ y) z,
            klingenU_le_klingenEnvelope F r ⟨_, _, _, rfl⟩⟩ (τ (klingenMidEnv r g) v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2; apply Subtype.ext
      change klingenMiddleHom r g.1 * klingenUnit r x y z =
        klingenUnit r (g.1.invᵀ *ᵥ x) (g.1.val *ᵥ y) z * klingenMiddleHom r g.1
      rw [← klingenMiddleHom_conj_klingenUnit, inv_mul_cancel_right]
    obtain ⟨hx0, hyL⟩ := klingenEnvelope_first_last_inv hr g.2 x y
    rw [hact, ← hx0, ← hyL]
    exact Submodule.subset_span ⟨g.1.invᵀ *ᵥ x, g.1.val *ᵥ y, z, τ (klingenMidEnv r g) v, rfl⟩
  let τ₁ : Representation ℂ (klingenEnvelope F r) (V ⧸ K_ξ) :=
    Representation.quotient (MonoidHom.comp τ (klingenMidEnv r)) K_ξ hEnv₀_inv_Kξ
  have hτ₁_smooth : τ₁.IsSmooth :=
    isSmooth_quotient_comp hτ_smooth hmidEnv_cont K_ξ hEnv₀_inv_Kξ
  have hKξ_le_ker : K_ξ ≤ LinearMap.ker Λ₁ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, z, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
      hΛ₁_U x y z v, sub_self]
  let φ₁ : V ⧸ K_ξ →ₗ[ℂ] ℂ := K_ξ.liftQ Λ₁ hKξ_le_ker
  have hφ₁_mk : ∀ v : V, φ₁ (K_ξ.mkQ v) = Λ₁ v := fun _ ↦ rfl
  have hτ₁_dist :
      IsTrivDistinguished ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)) τ₁ := by
    rw [isTrivDistinguished_iff, isDistinguished_iff_exists_ne_zero]
    refine ⟨{ toLinearMap := φ₁
              isIntertwining' p := LinearMap.ext fun q ↦ ?_ },
      fun h0 ↦ hΛ₁_ne <| LinearMap.ext fun v ↦
        congrArg (fun f : HomSpace _ τ₁ 1 ↦ f (K_ξ.mkQ v)) h0⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_ξ q
    have hact : (τ₁.comp ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)).subtype p)
        (K_ξ.mkQ v) = K_ξ.mkQ (τ (klingenMidEnv r p.1) v) := rfl
    have hrhs : charRep (1 : (symplecticMirabolic F r).subgroupOf (klingenEnvelope F r) →* ℂ)
        p (φ₁ (K_ξ.mkQ v)) = φ₁ (K_ξ.mkQ v) := one_mul _
    change φ₁ ((τ₁.comp ((symplecticMirabolic F r).subgroupOf (klingenEnvelope F r)).subtype p)
        (K_ξ.mkQ v)) = charRep 1 p (φ₁ (K_ξ.mkQ v))
    rw [hact, hrhs, hφ₁_mk, hφ₁_mk]
    exact hΛ₁_N ⟨⟨p.1.1, p.2.1⟩, p.2⟩ v
  obtain ⟨ε', hε'⟩ := ih τ₁ hτ₁_smooth hτ₁_dist
  rw [isDistinguished_iff_exists_ne_zero] at hε'
  obtain ⟨Λ', hΛ'_ne⟩ := hε'
  let ε_succ : Fin ((r + 1) - 1) → Bool := fun k ↦
    if hk : k.1 = 0 then true else ε' ⟨k.1 - 1, by omega⟩
  refine ⟨ε_succ, ?_⟩
  rw [isDistinguished_iff_exists_ne_zero]
  refine ⟨{ toLinearMap := Λ'.toLinearMap.comp K_ξ.mkQ
            isIntertwining' u := LinearMap.ext fun v ↦ ?_ },
    fun h0 ↦ hΛ'_ne <| Representation.IntertwiningMap.ext <| LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective K_ξ q
      exact congrArg (fun f ↦ f.toLinearMap v) h0⟩
  obtain ⟨n₀, x, y, z, hfac⟩ := maxUnipotent_succ_factor r u.2
  let n₀_env : (AutomorphicForm.maxUnipotentSubgroup F (2 * r)).subgroupOf
      (klingenEnvelope F r) :=
    ⟨⟨n₀.1, maxUnipotent_le_klingenEnvelope F r n₀.2⟩, n₀.2⟩
  let u_kling : klingenEnvelope F (r + 1) :=
    ⟨klingenUnit r x y z, klingenU_le_klingenEnvelope F r ⟨x, y, z, rfl⟩⟩
  have hu_eq : u.1 = klingenMidEnv r n₀_env.1 * u_kling := Subtype.ext hfac
  have hmk_u : K_ξ.mkQ (τ u_kling v) =
      ψ (x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩) • K_ξ.mkQ v := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x, y, z, v, rfl⟩
  have hΛ' := Representation.IntertwiningMap.isIntertwining _ _ Λ' n₀_env (K_ξ.mkQ v)
  simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    charRep_apply, klingenUnipotentChar_apply] at hΛ' ⊢
  change Λ' (K_ξ.mkQ (τ u.1 v)) =
    ψ (klingenSuperdiagSum (r + 1) ε_succ u.1.1.val) * Λ' (K_ξ.mkQ v)
  rw [hu_eq, map_mul, mul_apply_eq_comp,
    show K_ξ.mkQ (τ (klingenMidEnv r n₀_env.1) (τ u_kling v)) =
      τ₁ n₀_env.1 (K_ξ.mkQ (τ u_kling v)) from rfl,
    hmk_u, map_smul, map_smul, smul_eq_mul, hΛ', ← mul_assoc,
    mul_comm (ψ (x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩)), ← AddChar.map_add_eq_mul]
  congr 1; congr 1
  have hsum := klingenSuperdiagSum_succ_mul hr true ε' n₀ x y z
  rw [show (if (true : Bool) then x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ else 0) =
      x ⟨0, by omega⟩ + y ⟨2 * r - 1, by omega⟩ from rfl,
    add_comm _ (klingenSuperdiagSum r ε' n₀.1.val)] at hsum
  have hlhs : klingenSuperdiagSum r ε'
      ((Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F r)).toMonoidHom
        n₀_env).1.val = klingenSuperdiagSum r ε' n₀.1.val := rfl
  have hrhs : klingenSuperdiagSum (r + 1) ε_succ
      (klingenMidEnv r n₀_env.1 * u_kling).1.val =
      klingenSuperdiagSum (r + 1) ε_succ
        (klingenMiddleHom r n₀.1 * klingenUnit r x y z).val := rfl
  rw [hlhs, hrhs, hsum]

private lemma klingenEnvelope_induction (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : AddChar F ℂ)
    (hψ : TauCeti.IsSmoothUnitaryAddChar ψ) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
        (τ : Representation ℂ (klingenEnvelope F n) V),
        τ.IsSmooth →
        IsTrivDistinguished ((symplecticMirabolic F n).subgroupOf (klingenEnvelope F n)) τ →
        ∃ ε : Fin (n - 1) → Bool,
          IsDistinguished
            ((AutomorphicForm.maxUnipotentSubgroup F (2 * n)).subgroupOf (klingenEnvelope F n))
            ((klingenUnipotentChar n ψ ε).comp
              (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_klingenEnvelope F n)).toMonoidHom)
            τ := by
  classical
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro V _ _ τ _ hdist
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    rw [isTrivDistinguished_iff, isDistinguished_iff_exists_ne_zero] at hdist
    obtain ⟨Λ, hΛ_ne⟩ := hdist
    rw [isDistinguished_iff_exists_ne_zero]
    refine ⟨{ toLinearMap := Λ.toLinearMap, isIntertwining' u := LinearMap.ext fun v ↦ ?_ },
      fun h0 ↦ hΛ_ne <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
        congrArg (fun f ↦ f.toLinearMap v) h0⟩
    have hu_sp : u.1 ∈ (symplecticMirabolic F 1).subgroupOf (klingenEnvelope F 1) := by
      change u.1.1 ∈ symplecticMirabolic F 1
      rw [symplecticMirabolic_one_eq_maxUnipotent F]; exact u.2
    have hΛ := Representation.IntertwiningMap.isIntertwining _ _ Λ ⟨u.1, hu_sp⟩ v
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply, MonoidHom.one_apply,
      klingenUnipotentChar_one] at hΛ ⊢
    exact hΛ
  | succ r hr ih =>
    intro V _ _ τ hτ_smooth hdist
    rw [isTrivDistinguished_iff, isDistinguished_iff_exists_ne_zero] at hdist
    obtain ⟨Λ₀, hΛ₀_ne⟩ := hdist
    by_cases hker_zero :
        ∀ z ∈ twistedSpan (klingenRowAction τ) ψ 0, klingenMirabolicLift τ Λ₀ z = 0
    · exact klingenEnvelope_step_false F ψ hr ih τ hτ_smooth Λ₀ hΛ₀_ne hker_zero
    · push Not at hker_zero
      obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hker_zero
      exact klingenEnvelope_step_true F ψ hψ hr ih τ hτ_smooth Λ₀ z₀ hz₀_mem hz₀_ne

/-- **Dijols--Prasad Klingen Mirabolic Criterion**:
over any nonarchimedean local field $F$, every smooth $P(\mathrm{Sp}_{2n}(F))$-distinguished
representation $\sigma$ of $\mathrm{GL}_{2n}(F)$ ($n \ge 1$) admits a nonzero Klingen degenerate
Whittaker functional on $N_{2n}(F)$ for some selector $\boldsymbol{\epsilon} \in \{0, 1\}^{n-1}$. -/
theorem dijolsPrasad_klingen_exists_char_of_isSmooth
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 1 ≤ n) (ψ : AddChar F ℂ) (hψ : TauCeti.IsSmoothUnitaryAddChar ψ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin (2 * n)) F) V) (hσ : σ.IsSmooth)
    (hdist : IsTrivDistinguished (symplecticMirabolic F n) σ) :
    ∃ ε : Fin (n - 1) → Bool,
      IsDistinguished (AutomorphicForm.maxUnipotentSubgroup F (2 * n))
        (klingenUnipotentChar n ψ ε) σ := by
  let τ : Representation ℂ (klingenEnvelope F n) V :=
    MonoidHom.comp σ (klingenEnvelope F n).subtype
  have hτ_smooth : τ.IsSmooth := hσ.comp_subtype (klingenEnvelope F n)
  have hτ_dist :
      IsTrivDistinguished ((symplecticMirabolic F n).subgroupOf (klingenEnvelope F n)) τ := by
    rw [isTrivDistinguished_iff, isDistinguished_iff_exists_ne_zero] at hdist ⊢
    obtain ⟨Λ, hΛ⟩ := hdist
    exact ⟨{ toLinearMap := Λ.toLinearMap
             isIntertwining' p := LinearMap.ext fun v ↦
               Representation.IntertwiningMap.isIntertwining _ _ Λ ⟨p.1.1, p.2⟩ v },
      fun h0 ↦ hΛ <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
        congrArg (fun f ↦ f.toLinearMap v) h0⟩
  obtain ⟨ε, hε⟩ := klingenEnvelope_induction F ψ hψ n hn τ hτ_smooth hτ_dist
  rw [isDistinguished_iff_exists_ne_zero] at hε
  obtain ⟨Λ, hΛ⟩ := hε
  refine ⟨ε, (isDistinguished_iff_exists_ne_zero _ _ _).mpr ?_⟩
  exact ⟨{ toLinearMap := Λ.toLinearMap
           isIntertwining' u := LinearMap.ext fun v ↦
             Representation.IntertwiningMap.isIntertwining _ _ Λ
               ⟨⟨u.1, maxUnipotent_le_klingenEnvelope F n u.2⟩, u.2⟩ v },
    fun h0 ↦ hΛ <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
      congrArg (fun f ↦ f.toLinearMap v) h0⟩

end KlingenCriterionProof

end PadicGL
