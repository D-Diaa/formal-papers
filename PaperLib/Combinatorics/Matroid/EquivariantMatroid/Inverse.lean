/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.KazhdanLusztig
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import PaperLib.Combinatorics.Matroid.OrlikSolomon.Brieskorn
import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Finite
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Equivariant Inverse Kazhdan–Lusztig Polynomials and Proudfoot's Inversion Identity

Construction (under standard Lean axioms) and theory of the equivariant inverse Kazhdan–Lusztig
polynomial `PaperLib.Matroid.equivariantInvKLPoly` ($Q_M^W(t)$), including Proudfoot's left and
right KLS inversion identities, the positive-rank specialization, the rank-$0$ sharpness witness,
functoriality, flat-lattice isomorphism invariance, trivial-factor splitting, and the Boolean
formula $Q_{B_k}^{\mathfrak{S}_k}(t) = \mathrm{sgn}_{\mathfrak{S}_k}$.

## Main definitions
- `PaperLib.Matroid.equivariantInvKLPoly`.

## Main results
- `PaperLib.Matroid.equivariantInvKLPoly_of_rank_eq_zero`,
  `PaperLib.Matroid.coeff_equivariantInvKLPoly_eq_zero_of_le`.
- `PaperLib.Matroid.proudfoot_inversion_left`, `PaperLib.Matroid.proudfoot_inversion_right`,
  `PaperLib.Matroid.proudfoot_inversion_left_of_rank_pos`,
  `PaperLib.Matroid.proudfoot_inversion_right_of_rank_pos`,
  `PaperLib.Matroid.exists_rank_zero_proudfoot_inversion_ne_zero`.
- `PaperLib.Matroid.equivariantInvKLPoly_map_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantInvKLPoly_compHom`,
  `PaperLib.Matroid.equivariantInvKLPoly_eq_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantInvKLPoly_prod_of_trivial_fst`,
  `PaperLib.Matroid.equivariantInvKLPoly_freeOn_univ_perm`.

## References
- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan–Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267–294,
  doi:10.1016/j.jcta.2017.03.007.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. **299** (2016), 36–70, doi:10.1016/j.aim.2016.05.005.
- R. P. Stanley, *Subdivisions and local $h$-vectors*, J. Amer. Math. Soc. **5** (1992), 805–851,
  doi:10.2307/2152711.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
-/

public section

open Set Set.Notation TauCeti Polynomial
open scoped Pointwise Matroid PaperLib.Matroid.Flat

namespace PaperLib
open PosetKLS

namespace Matroid
open scoped PaperLib.Matroid
universe u₁ u₂

section EquivariantInvKL

/-- Auxiliary rank-bounded recursion for `PaperLib.Matroid.equivariantInvKLPoly`. -/
noncomputable def invKLAux {α : Type u₂} : (n : ℕ) → ∀ {W : Type u₁} [Group W] [Finite W]
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M],
    M.rank ≤ n → Polynomial (TauCeti.repRing ℂ W)
  | 0, _, _, _, _, _, _, _, _, _ => 1
  | n + 1, W, _, _, M, _, _, _, _, _ =>
    if M.rank = 0 then 1
    else by
      classical
      let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite M.Flat
      let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ F < ⊤)
        smul_lt_top_iff)
      exact -polyOrbitIndSum W (polyRestrictSubMulAction
        (invariantSubMulAction (W := W) (fun F : M.Flat ↦ F < ⊤) smul_lt_top_iff)
        fun F ↦ if hF : F < ⊤ then
          (-1 : ℤ) ^ (M.rank - M.rk (F : Set α)) •
            (invKLAux n (M ↾ (F : Set α)) (by
              have hlt : M.rk (F : Set α) < M.rank := by
                have hgr := grade_strictMono (𝕆 := ℕ) hF
                rwa [_root_.Matroid.Flat.grade_nat_eq_rk, _root_.Matroid.Flat.grade_nat_eq_rk,
                  _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] at hgr
              rw [restrict_flat_rank]; omega) *
              equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))
        else 0)

lemma invKLAux_evalChar_and_map {α : Type u₂} (n : ℕ) :
    (∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α] [M.Finite]
        [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n) (w : W),
        Polynomial.map (evalChar W w) (invKLAux n M hn) =
          (-1 : ℤ) ^ M.rank • posetRightKLSIA (strictMono_fixedFlatsRk M w) ⊥ ⊤) ∧
    (∀ {H W : Type u₁} [Group H] [Finite H] [Group W] [Finite W] (φ : H →* W)
        (N M : _root_.Matroid α) [MulAction H α] [MulAction W α] [N.Finite] [N.Loopless]
        [Equivariant H N] [M.Finite] [M.Loopless] [Equivariant W M] (hN : N.rank ≤ n)
        (hM : M.rank ≤ n) (e : N.Flat ≃o M.Flat),
        (∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) →
        Polynomial.map (TauCeti.repRingRes ℂ φ) (invKLAux n M hM) = invKLAux n N hN) := by
  classical induction n with
  | zero =>
    have h0 : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ 0) (w : W),
        Polynomial.map (evalChar W w) (invKLAux 0 M hn) =
          (-1 : ℤ) ^ M.rank • posetRightKLSIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ := by
      intro W _ _ M _ _ _ _ hn w; have hr0 : M.rank = 0 := Nat.eq_zero_of_le_zero hn
      dsimp only [invKLAux]
      rw [Polynomial.map_one, hr0, pow_zero, one_zsmul,
        fixedFlats_bot_eq_top_of_rank_zero M w hr0, posetRightKLSIA_self]
    refine ⟨h0, fun φ N M _ _ _ _ _ _ _ _ hN hM _ _ ↦ eq_of_map_evalChar fun h ↦ ?_⟩
    rw [Polynomial.map_map, evalChar_comp_repRingRes, h0 M hM (φ h), h0 N hN h,
      fixedFlats_bot_eq_top_of_rank_zero M (φ h) (by omega),
      fixedFlats_bot_eq_top_of_rank_zero N h (by omega), posetRightKLSIA_self,
      posetRightKLSIA_self, show M.rank = 0 by omega, show N.rank = 0 by omega]
  | succ n ih =>
    have hchar : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n + 1) (w : W),
        Polynomial.map (evalChar W w) (invKLAux (n + 1) M hn) =
          (-1 : ℤ) ^ M.rank • posetRightKLSIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ := by
      intro W _ _ M _ _ _ _ hn w; dsimp only [invKLAux]; split_ifs with h0
      · rw [Polynomial.map_one, h0, pow_zero, one_zsmul, fixedFlats_bot_eq_top_of_rank_zero M w h0,
          posetRightKLSIA_self]
      · let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
        let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ F < ⊤)
          smul_lt_top_iff)
        have hlt_bt : (⊥ : FixedFlats W M w) < ⊤ :=
          (fixedFlats_bot_lt_top_iff M w).mpr (Nat.pos_of_ne_zero h0)
        let f : (F : M.Flat) → Polynomial (TauCeti.repRing ℂ (MulAction.stabilizer W F)) := fun F ↦
          if hF : F < ⊤ then
            (-1 : ℤ) ^ (M.rank - M.rk (F : Set α)) •
              (invKLAux n (M ↾ (F : Set α)) (by
                have hlt : M.rk (F : Set α) < M.rank := by
                  have hgr := grade_strictMono (𝕆 := ℕ) hF
                  rwa [_root_.Matroid.Flat.grade_nat_eq_rk, _root_.Matroid.Flat.grade_nat_eq_rk,
                    _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground] at hgr
                rw [restrict_flat_rank]; omega) *
                equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))
          else 0
        have hf_conj : IsPolyConjEquivariant f := fun g F ↦ by
          dsimp only [f]; by_cases hF : F < ⊤
          · rw [dite_eq_left hF, dite_eq_left ((smul_lt_top_iff g F).mpr hF), polynomial_map_zsmul,
              Polynomial.map_mul]; congr 2
            · rw [rk_smul_flat]
            · exact ih.2 (conjStabilizerEquiv g F).toMonoidHom (M ↾ (F : Set α))
                (M ↾ ((g • F : M.Flat) : Set α)) _ _ (conjRestrictFlatIso M g F)
                (conjRestrictFlatIso_equiv M g F)
            · exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv g F).toMonoidHom
                (conjContractFlatIso M g F) (conjContractFlatIso_equiv M g F)
          · rw [dite_eq_right hF, dite_eq_right (mt (smul_lt_top_iff g F).mp hF),
              Polynomial.map_zero]
        have hmul := congrFun (DFunLike.congr_fun
          (posetRightKLSIA_mul_posetKLIA (strictMono_fixedFlatsRk M w)) ⊥) ⊤
        rw [IncidenceAlgebra.one_apply, ite_eq_right hlt_bt.ne, IncidenceAlgebra.mul_apply,
          ← Finset.insert_erase (Finset.right_mem_Icc.mpr (bot_le : (⊥ : FixedFlats W M w) ≤ ⊤)),
          Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_right, posetKLIA_self, mul_one,
          add_eq_zero_iff_eq_neg] at hmul
        rw [Polynomial.map_neg, evalChar_polyOrbitIndSum_pred smul_lt_top_iff hf_conj w
            (Finset.Ico ⊥ ⊤) (fun y ↦ by
              simp only [Finset.mem_Ico]
              exact ⟨fun h ↦ h.2, fun (h : y.1 < ⊤) ↦ ⟨bot_le, h⟩⟩),
          hmul, smul_neg, neg_inj, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_; dsimp only [f]
        have hR := posetRightKLSIA_orderEmb_convex (fixedFlatsRestrictEmb M y)
          (fixedFlatsRestrictEmb_convex M y)
          (strictMono_fixedFlatsRk (M ↾ (y.1 : Set α))
            (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
          (strictMono_fixedFlatsRk M w)
          (fun {u v} _ ↦ by rw [fixedFlatsRestrictEmb_rk, fixedFlatsRestrictEmb_rk]) ⊥ ⊤
        rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hR
        have hK := posetKLIA_orderEmb_convex (fixedFlatsContractEmb M y)
          (fixedFlatsContractEmb_convex M y)
          (strictMono_fixedFlatsRk (M ／ (y.1 : Set α))
            (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
          (strictMono_fixedFlatsRk M w)
          (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub M y) _ (a := ⊥) (b := ⊤) le_rfl
        rw [fixedFlatsContractEmb_bot, fixedFlatsContractEmb_top] at hK
        rw [dite_eq_left (show y.1 < ⊤ from (Finset.mem_Ico.mp hy).2), polynomial_map_zsmul,
          Polynomial.map_mul, ih.1, map_evalChar_equivariantKLPoly, restrict_flat_rank, hR, hK,
          smul_mul_assoc, smul_smul, ← pow_add]
        have hle : M.rk (y.1 : Set α) ≤ M.rank := M.rk_le_rank _
        rw [show M.rank - M.rk (y.1 : Set α) + M.rk (y.1 : Set α) = M.rank by omega]
    refine ⟨hchar, fun φ N M _ _ _ _ _ _ _ _ hN hM e he ↦ eq_of_map_evalChar fun h ↦ ?_⟩
    rw [Polynomial.map_map, evalChar_comp_repRingRes, hchar M hM (φ h), hchar N hN h,
      flatOrderIso_rank_eq e]
    let e' := fixedFlatsOrderIso φ e he h
    have hR := posetRightKLSIA_orderEmb_convex e'.toOrderEmbedding
      (fixedFlatsOrderIso_convex φ e he h) (strictMono_fixedFlatsRk N h)
      (strictMono_fixedFlatsRk M (φ h)) (fixedFlatsOrderIso_rk φ e he h) ⊥ ⊤
    simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using
      congrArg ((-1 : ℤ) ^ N.rank • ·) hR

/-- **Equivariant inverse Kazhdan–Lusztig polynomial** $Q_M^W(t) \in
(\mathrm{Rep}_{\mathbb{C}}(W))[t]$. -/
noncomputable def equivariantInvKLPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] :
    Polynomial (TauCeti.repRing ℂ W) := invKLAux M.rank M le_rfl

lemma map_evalChar_equivariantInvKLPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] (w : W) :
    Polynomial.map (evalChar W w) (equivariantInvKLPoly W M) =
      (-1 : ℤ) ^ M.rank • posetRightKLSIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ :=
  (invKLAux_evalChar_and_map M.rank).1 M le_rfl w

/-- On rank-$0$ matroids, `equivariantInvKLPoly W M = 1`. -/
@[simp] theorem equivariantInvKLPoly_of_rank_eq_zero (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (h0 : M.rank = 0) : equivariantInvKLPoly W M = 1 :=
  eq_of_map_evalChar fun w ↦ by
    rw [map_evalChar_equivariantInvKLPoly, Polynomial.map_one, h0, pow_zero, one_zsmul,
      fixedFlats_bot_eq_top_of_rank_zero M w h0, posetRightKLSIA_self]

/-- Degree bound for `equivariantInvKLPoly`: for `0 < M.rank`, `[t^d] Q_M^W = 0` when
`M.rank ≤ 2 * d`. -/
theorem coeff_equivariantInvKLPoly_eq_zero_of_le (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (hpos : 0 < M.rank) {d : ℕ} (hd : M.rank ≤ 2 * d) :
    (equivariantInvKLPoly W M).coeff d = 0 := by
  apply TauCeti.repRingCharacter_injective; ext w
  rw [← evalChar_apply, ← Polynomial.coeff_map, map_evalChar_equivariantInvKLPoly, map_zero,
    Pi.zero_apply, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul, mul_eq_zero]; right
  refine coeff_posetRightKLSIA_eq_zero_of_le (strictMono_fixedFlatsRk M w) _ le_rfl
    ((fixedFlats_bot_lt_top_iff M w).mpr hpos) _ ?_
  rwa [fixedFlats_rank_sub_bot M w]

/-- Functorial pullback and flat-lattice isomorphism invariance for `equivariantInvKLPoly`. -/
theorem equivariantInvKLPoly_map_of_flatOrderIso {H W : Type*} [Group H] [Finite H] [Group W]
    [Finite W] {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α} [MulAction H β]
    [MulAction W α] [N.Finite] [N.Loopless] [Equivariant H N] [M.Finite] [M.Loopless]
    [Equivariant W M] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) :
    Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantInvKLPoly W M) =
      equivariantInvKLPoly H N := by
  classical refine eq_of_map_evalChar fun h ↦ ?_
  rw [Polynomial.map_map, evalChar_comp_repRingRes, map_evalChar_equivariantInvKLPoly,
    map_evalChar_equivariantInvKLPoly, flatOrderIso_rank_eq e]
  let e' := fixedFlatsOrderIso φ e he h
  have hR := posetRightKLSIA_orderEmb_convex e'.toOrderEmbedding
    (fixedFlatsOrderIso_convex φ e he h) (strictMono_fixedFlatsRk N h)
    (strictMono_fixedFlatsRk M (φ h)) (fixedFlatsOrderIso_rk φ e he h) ⊥ ⊤
  simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using
    congrArg ((-1 : ℤ) ^ N.rank • ·) hR

/-- **General left Proudfoot KLS inversion identity** for all finite loopless equivariant
matroids. -/
theorem proudfoot_inversion_left (W : Type*) [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype M.Flat] :
    polyOrbitIndSum W (fun F : M.Flat ↦
      have : (M ↾ (F : Set α)).Finite :=
        M.restrict_finite (M.ground_finite.subset F.subset_ground)
      (-1 : ℤ) ^ M.rk (F : Set α) •
        (equivariantInvKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) =
      if M.rank = 0 then 1 else 0 := by
  classical
  have hconj : IsPolyConjEquivariant (fun F : M.Flat ↦
      (-1 : ℤ) ^ M.rk (F : Set α) •
        (equivariantInvKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) := fun w F ↦ by
    rw [polynomial_map_zsmul, rk_smul_flat, Polynomial.map_mul]; congr 2
    · exact equivariantInvKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
        (conjRestrictFlatIso M w F) (conjRestrictFlatIso_equiv M w F)
    · exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
        (conjContractFlatIso M w F) (conjContractFlatIso_equiv M w F)
  refine eq_of_map_evalChar fun w ↦ ?_
  rw [evalChar_polyOrbitIndSum_Icc hconj w]
  have hsum : (∑ y ∈ Finset.Icc (⊥ : FixedFlats W M w) ⊤,
      Polynomial.map (evalChar _ ⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩)
        ((-1 : ℤ) ^ M.rk (y.1 : Set α) •
          (equivariantInvKLPoly (MulAction.stabilizer W y.1) (M ↾ (y.1 : Set α)) *
           equivariantKLPoly (MulAction.stabilizer W y.1) (M ／ (y.1 : Set α))))) =
      (posetRightKLSIA (strictMono_fixedFlatsRk M w) *
        posetKLIA (strictMono_fixedFlatsRk M w)) ⊥ ⊤ := by
    rw [IncidenceAlgebra.mul_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hR := posetRightKLSIA_orderEmb_convex (fixedFlatsRestrictEmb M y)
      (fixedFlatsRestrictEmb_convex M y)
      (strictMono_fixedFlatsRk (M ↾ (y.1 : Set α))
        (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
      (strictMono_fixedFlatsRk M w)
      (fun {u v} _ ↦ by rw [fixedFlatsRestrictEmb_rk, fixedFlatsRestrictEmb_rk]) ⊥ ⊤
    rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hR
    have hK := posetKLIA_orderEmb_convex (fixedFlatsContractEmb M y)
      (fixedFlatsContractEmb_convex M y)
      (strictMono_fixedFlatsRk (M ／ (y.1 : Set α))
        (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
      (strictMono_fixedFlatsRk M w)
      (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub M y) _ (a := ⊥) (b := ⊤) le_rfl
    rw [fixedFlatsContractEmb_bot, fixedFlatsContractEmb_top] at hK
    rw [polynomial_map_zsmul, Polynomial.map_mul, map_evalChar_equivariantInvKLPoly,
      map_evalChar_equivariantKLPoly, restrict_flat_rank, hR, hK,
      smul_mul_assoc, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  rw [hsum, posetRightKLSIA_mul_posetKLIA, IncidenceAlgebra.one_apply]
  by_cases h0 : M.rank = 0
  · rw [ite_eq_left h0, fixedFlats_bot_eq_top_of_rank_zero M w h0, ite_eq_left rfl,
      Polynomial.map_one]
  · rw [ite_eq_right h0, ite_eq_right ((fixedFlats_bot_lt_top_iff M w).mpr
      (Nat.pos_of_ne_zero h0)).ne, Polynomial.map_zero]

/-- **General right Proudfoot KLS inversion identity** for all finite loopless equivariant
matroids. -/
theorem proudfoot_inversion_right (W : Type*) [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype M.Flat] :
    polyOrbitIndSum W (fun F : M.Flat ↦
      have : (M ↾ (F : Set α)).Finite :=
        M.restrict_finite (M.ground_finite.subset F.subset_ground)
      (-1 : ℤ) ^ (M ／ (F : Set α)).rank •
        (equivariantKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantInvKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) =
      if M.rank = 0 then 1 else 0 := by
  classical
  have hconj : IsPolyConjEquivariant (fun F : M.Flat ↦
      (-1 : ℤ) ^ (M ／ (F : Set α)).rank •
        (equivariantKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantInvKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) := fun w F ↦ by
    rw [polynomial_map_zsmul, Polynomial.map_mul]; congr 1
    · rw [contract_flat_rank, contract_flat_rank, rk_smul_flat]
    · congr 1
      · exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
          (conjRestrictFlatIso M w F) (conjRestrictFlatIso_equiv M w F)
      · exact equivariantInvKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
          (conjContractFlatIso M w F) (conjContractFlatIso_equiv M w F)
  refine eq_of_map_evalChar fun w ↦ ?_
  rw [evalChar_polyOrbitIndSum_Icc hconj w]
  have hsum : (∑ y ∈ Finset.Icc (⊥ : FixedFlats W M w) ⊤,
      Polynomial.map (evalChar _ ⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩)
        ((-1 : ℤ) ^ (M ／ (y.1 : Set α)).rank •
          (equivariantKLPoly (MulAction.stabilizer W y.1) (M ↾ (y.1 : Set α)) *
           equivariantInvKLPoly (MulAction.stabilizer W y.1) (M ／ (y.1 : Set α))))) =
      (posetKLIA (strictMono_fixedFlatsRk M w) *
        posetRightKLSIA (strictMono_fixedFlatsRk M w)) ⊥ ⊤ := by
    rw [IncidenceAlgebra.mul_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hK := posetKLIA_orderEmb_convex (fixedFlatsRestrictEmb M y)
      (fixedFlatsRestrictEmb_convex M y)
      (strictMono_fixedFlatsRk (M ↾ (y.1 : Set α))
        (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
      (strictMono_fixedFlatsRk M w)
      (fun {u v} _ ↦ by rw [fixedFlatsRestrictEmb_rk, fixedFlatsRestrictEmb_rk]) _
      (a := ⊥) (b := ⊤) le_rfl
    rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hK
    have hR := posetRightKLSIA_orderEmb_convex (fixedFlatsContractEmb M y)
      (fixedFlatsContractEmb_convex M y)
      (strictMono_fixedFlatsRk (M ／ (y.1 : Set α))
        (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
      (strictMono_fixedFlatsRk M w)
      (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub M y) ⊥ ⊤
    rw [fixedFlatsContractEmb_bot, fixedFlatsContractEmb_top] at hR
    rw [polynomial_map_zsmul, Polynomial.map_mul, map_evalChar_equivariantKLPoly,
      map_evalChar_equivariantInvKLPoly, hK, hR,
      mul_smul_comm, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  rw [hsum, posetKLIA_mul_posetRightKLSIA, IncidenceAlgebra.one_apply]
  by_cases h0 : M.rank = 0
  · rw [ite_eq_left h0, fixedFlats_bot_eq_top_of_rank_zero M w h0, ite_eq_left rfl,
      Polynomial.map_one]
  · rw [ite_eq_right h0, ite_eq_right ((fixedFlats_bot_lt_top_iff M w).mpr
      (Nat.pos_of_ne_zero h0)).ne, Polynomial.map_zero]

/-- Positive-rank left Proudfoot inversion identity. -/
theorem proudfoot_inversion_left_of_rank_pos (W : Type*) [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype M.Flat] (hpos : 0 < M.rank) :
    polyOrbitIndSum W (fun F : M.Flat ↦
      have : (M ↾ (F : Set α)).Finite :=
        M.restrict_finite (M.ground_finite.subset F.subset_ground)
      (-1 : ℤ) ^ M.rk (F : Set α) •
        (equivariantInvKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) = 0 := by
  rw [proudfoot_inversion_left, ite_eq_right hpos.ne']

/-- Positive-rank right Proudfoot inversion identity. -/
theorem proudfoot_inversion_right_of_rank_pos (W : Type*) [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype M.Flat] (hpos : 0 < M.rank) :
    polyOrbitIndSum W (fun F : M.Flat ↦
      have : (M ↾ (F : Set α)).Finite :=
        M.restrict_finite (M.ground_finite.subset F.subset_ground)
      (-1 : ℤ) ^ (M ／ (F : Set α)).rank •
        (equivariantKLPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
         equivariantInvKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)))) = 0 := by
  rw [proudfoot_inversion_right, ite_eq_right hpos.ne']

/-- **Rank-$0$ sharpness witness** for Proudfoot's inversion identity: on the empty matroid over
`Fin 0` with trivial `Unit`-action, the orbit-induction sum equals `1 ≠ 0`. -/
theorem exists_rank_zero_proudfoot_inversion_ne_zero :
    ∃ (α : Type) (M : _root_.Matroid α) (instAct : MulAction Unit α) (instFin : M.Finite)
      (instLoop : M.Loopless) (instEq : @Equivariant Unit _ α M instAct)
      (instFlat : Fintype M.Flat),
      M.rank = 0 ∧
      @polyOrbitIndSum Unit _ _ M.Flat instFlat
        (@Flat.instMulAction Unit _ α M instAct instEq)
        (fun F : M.Flat ↦
          (-1 : ℤ) ^ M.rk (F : Set α) •
            (@equivariantInvKLPoly (↥(@MulAction.stabilizer Unit M.Flat _
                (@Flat.instMulAction Unit _ α M instAct instEq) F)) _ _ _
              (M ↾ (F : Set α)) _ (M.restrict_finite (instFin.ground_finite.subset F.subset_ground))
              (by let _ := instLoop; exact inferInstance)
              (@Equivariant.restrictStabilizer Unit _ α M instAct instEq F) *
             @equivariantKLPoly (↥(@MulAction.stabilizer Unit M.Flat _
                (@Flat.instMulAction Unit _ α M instAct instEq) F)) _ _ _
              (M ／ (F : Set α)) _ (@_root_.Matroid.contract_finite _ M _ instFin) _
              (@Equivariant.contractStabilizer Unit _ α M instAct instEq F))) ≠ 0 := by
  classical
  let instAct : MulAction Unit (Fin 0) :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have instEq : @Equivariant Unit _ (Fin 0) (_root_.Matroid.emptyOn (Fin 0)) instAct :=
    @Equivariant.of_trivial (Fin 0) Unit _ (_root_.Matroid.emptyOn (Fin 0)) instAct (fun _ _ ↦ rfl)
  have instLoop : (_root_.Matroid.emptyOn (Fin 0)).Loopless := by
    rw [_root_.Matroid.loopless_iff_forall_not_isLoop]; intro x; exact x.elim0
  have hr0 : (_root_.Matroid.emptyOn (Fin 0)).rank = 0 := by
    rw [_root_.Matroid.rank_def, _root_.Matroid.eRank_emptyOn, ENat.toNat_zero]
  refine ⟨Fin 0, _root_.Matroid.emptyOn (Fin 0), instAct, inferInstance, instLoop, instEq,
    inferInstance, hr0, ?_⟩
  have h := @proudfoot_inversion_left Unit _ _ (Fin 0) (_root_.Matroid.emptyOn (Fin 0))
    instAct inferInstance instLoop instEq inferInstance
  rw [ite_eq_left hr0] at h
  intro hz; rw [hz] at h; exact zero_ne_one h
end EquivariantInvKL

section InvarianceAndBooleanInvKL

/-- Pullback of `equivariantInvKLPoly` along a group homomorphism `φ : H →* W`. -/
theorem equivariantInvKLPoly_compHom {H W : Type*} [Group H] [Finite H] [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (φ : H →* W) :
    let _ : MulAction H α := MulAction.compHom α φ
    have _ : Equivariant H M := Equivariant.compHom M φ
    equivariantInvKLPoly H M =
      Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantInvKLPoly W M) :=
  let _ : MulAction H α := MulAction.compHom α φ
  have _ : Equivariant H M := Equivariant.compHom M φ
  (equivariantInvKLPoly_map_of_flatOrderIso φ (OrderIso.refl M.Flat) (fun _ _ ↦ rfl)).symm

/-- Equivariant flat-lattice isomorphism invariance of `equivariantInvKLPoly`. -/
theorem equivariantInvKLPoly_eq_of_flatOrderIso (W : Type*) [Group W] [Finite W] {α β : Type*}
    {M : _root_.Matroid α} {N : _root_.Matroid β} [MulAction W α] [MulAction W β] [M.Finite]
    [M.Loopless] [Equivariant W M] [N.Finite] [N.Loopless] [Equivariant W N] (e : M.Flat ≃o N.Flat)
    (he : ∀ (w : W) (F : M.Flat), e (w • F) = w • e F) :
    equivariantInvKLPoly W M = equivariantInvKLPoly W N := by
  simpa using (equivariantInvKLPoly_map_of_flatOrderIso (MonoidHom.id W) e he).symm

/-- If the `H`-factor of `H × K` fixes every flat of `M`, `equivariantInvKLPoly (H × K) M`
inflates `equivariantInvKLPoly K M` along `MonoidHom.snd H K`. -/
theorem equivariantInvKLPoly_prod_of_trivial_fst (H K : Type*) [Group H] [Finite H] [Group K]
    [Finite K] {α : Type*} (M : _root_.Matroid α) [MulAction (H × K) α] [M.Finite] [M.Loopless]
    [Equivariant (H × K) M] (htriv : ∀ (h : H) (F : M.Flat), (h, (1 : K)) • F = F) :
    let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
    have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
    equivariantInvKLPoly (H × K) M =
      Polynomial.map (TauCeti.repRingRes ℂ (MonoidHom.snd H K))
        (equivariantInvKLPoly K M) := by
  let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
  have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
  refine (equivariantInvKLPoly_map_of_flatOrderIso (MonoidHom.snd H K)
    (OrderIso.refl M.Flat) fun ⟨h, k⟩ F ↦ ?_).symm
  refine SetLike.coe_injective ?_; change ((h, k) • (F : Set α)) = ((1 : H), k) • (F : Set α)
  rw [show (h, k) = ((1 : H), k) * (h, (1 : K)) by ext <;> simp, mul_smul]
  congr 1; exact congrArg SetLike.coe (htriv h F)

private lemma sum_fixed_finset_neg_one_pow_mul_sign {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (σ : Equiv.Perm α) :
    (∑ F : Finset α,
      if hF : ∀ x : α, σ x ∈ F ↔ x ∈ F then
        (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ)
      else 0) = 0 := by
  classical
  let a₀ : α := Classical.arbitrary α
  let O₀ : Finset α := Finset.univ.filter (fun x ↦ σ.SameCycle a₀ x)
  have ha₀ : a₀ ∈ O₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ a₀⟩
  have hO₀ : ∀ x : α, σ x ∈ O₀ ↔ x ∈ O₀ := fun x ↦ by
    simp only [O₀, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.sameCycle_apply_right]
  have hO₀_sub_or_disj : ∀ (F : Finset α), (∀ x, σ x ∈ F ↔ x ∈ F) → O₀ ⊆ F ∨ Disjoint O₀ F := by
    intro F hF
    have hFpow : ∀ (k : ℤ) (y : α), (σ ^ k) y ∈ F ↔ y ∈ F := fun k y ↦ by
      refine Int.induction_on k (by simp)
        (fun m ih ↦ by rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hF, ih])
        (fun m ih ↦ by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
            ← hF (σ⁻¹ ((σ ^ (-m : ℤ)) y)), Equiv.Perm.inv_def, Equiv.apply_symm_apply σ _, ih])
    by_cases hne : (O₀ ∩ F).Nonempty
    · left; obtain ⟨y, hy⟩ := hne; obtain ⟨hyO, hyF⟩ := Finset.mem_inter.mp hy
      have hay : σ.SameCycle a₀ y := (Finset.mem_filter.mp hyO).2
      intro x hxO
      obtain ⟨k, rfl⟩ := hay.symm.trans (Finset.mem_filter.mp hxO).2
      exact (hFpow k y).mpr hyF
    · right; exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hO₀_val : (-1 : ℂ) ^ O₀.card * ((Equiv.Perm.sign (σ.subtypePerm hO₀) : ℤ) : ℂ) = -1 := by
    let eO : O₀ ≃ {y : α // σ.SameCycle a₀ y} :=
      { toFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsc : ∀ x : α, σ.SameCycle a₀ (σ x) ↔ σ.SameCycle a₀ x :=
      fun _ ↦ Equiv.Perm.sameCycle_apply_right
    have hconj : eO.permCongr (σ.subtypePerm hO₀) = Equiv.Perm.subtypePerm σ hsc := by
      ext y; rfl
    have hofSub : Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm σ hsc) = σ.cycleOf a₀ := by
      ext x; rw [Equiv.Perm.cycleOf_apply]; split_ifs with hx
      · exact Equiv.Perm.ofSubtype_apply_of_mem _ hx
      · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
    have hsign_eq : Equiv.Perm.sign (σ.subtypePerm hO₀) = Equiv.Perm.sign (σ.cycleOf a₀) := by
      rw [← Equiv.Perm.sign_permCongr eO, hconj, ← Equiv.Perm.sign_ofSubtype, hofSub]
    rw [hsign_eq]
    by_cases hfix : σ a₀ = a₀
    · have hO₁ : O₀ = {a₀} := Finset.ext fun x ↦ by
        simp only [O₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ hx ▸ Equiv.Perm.SameCycle.refl σ a₀⟩
        have hpow : ∀ m : ℤ, (σ ^ m) a₀ = a₀ := fun m ↦ Int.induction_on m rfl
          (fun m ih ↦ by rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix])
          (fun m ih ↦ by
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
              ih, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm])
        exact hk.symm.trans (hpow k)
      rw [hO₁, Finset.card_singleton, pow_one,
        (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hfix, Equiv.Perm.sign_one]; norm_num
    · have hcyc := Equiv.Perm.isCycle_cycleOf σ hfix
      have hsupp : (σ.cycleOf a₀).support = O₀ := Finset.ext fun x ↦ by
        simp only [Equiv.Perm.mem_support, ne_eq, Equiv.Perm.cycleOf_apply, O₀, Finset.mem_filter,
          Finset.mem_univ, true_and]
        split_ifs with hsc
        · exact ⟨fun _ ↦ hsc, fun _ hfx ↦ hfix (hsc.apply_eq_self_iff.mpr hfx)⟩
        · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hsc⟩
      rw [hcyc.sign, hsupp]; push_cast
      calc (-1 : ℂ) ^ O₀.card * -(-1 : ℂ) ^ O₀.card
          = -(((-1 : ℂ) ^ O₀.card) ^ 2) := by ring
        _ = -1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  let sDisj := Finset.univ.filter fun F : Finset α ↦ (∀ x, σ x ∈ F ↔ x ∈ F) ∧ Disjoint O₀ F
  let sSub := Finset.univ.filter fun F : Finset α ↦ (∀ x, σ x ∈ F ↔ x ∈ F) ∧ O₀ ⊆ F
  have hsplit : (∑ F : Finset α,
      if hF : ∀ x : α, σ x ∈ F ↔ x ∈ F then
        (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ) else 0) =
      (∑ F ∈ sDisj, if hF : ∀ x, σ x ∈ F ↔ x ∈ F then
        (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ) else 0) +
      (∑ F ∈ sSub, if hF : ∀ x, σ x ∈ F ↔ x ∈ F then
        (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ) else 0) := by
    have hfilt : (∑ F : Finset α,
        if hF : ∀ x : α, σ x ∈ F ↔ x ∈ F then
          (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ) else 0) =
        ∑ F ∈ Finset.univ.filter (fun F : Finset α ↦ ∀ x, σ x ∈ F ↔ x ∈ F),
          if hF : ∀ x : α, σ x ∈ F ↔ x ∈ F then
            (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hF) : ℤ) : ℂ) else 0 :=
      (Finset.sum_filter_of_ne fun F _ hne ↦ by
        by_contra hF; exact hne (dite_eq_right hF)).symm
    have hdisj_sets : Disjoint sDisj sSub := Finset.disjoint_left.mpr fun F h1 h2 ↦ by
      have hd := (Finset.mem_filter.mp h1).2.2
      have hs := (Finset.mem_filter.mp h2).2.2
      exact Finset.disjoint_left.mp hd ha₀ (hs ha₀)
    have hunion : sDisj ∪ sSub = Finset.univ.filter (fun F : Finset α ↦ ∀ x, σ x ∈ F ↔ x ∈ F) := by
      ext F; simp only [sDisj, sSub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hF ↦ (hO₀_sub_or_disj F hF).elim (fun h ↦ Or.inr ⟨hF, h⟩) (fun h ↦ Or.inl ⟨hF, h⟩)⟩
    rw [hfilt, ← hunion, Finset.sum_union hdisj_sets]
  rw [hsplit, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun F _ ↦ F ∪ O₀) (fun F hF ↦ ?_) (fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_)
    (fun G hG ↦ ?_) (fun F hF ↦ ?_)
  · obtain ⟨hinv, _⟩ := (Finset.mem_filter.mp hF).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ by
      simp only [Finset.mem_union, hinv x, hO₀ x], Finset.subset_union_right⟩
  · have h1 := (Finset.mem_filter.mp hF₁).2.2
    have h2 := (Finset.mem_filter.mp hF₂).2.2
    have := congrArg (· \ O₀) hEq
    simpa [Finset.union_sdiff_cancel_right h1.symm,
      Finset.union_sdiff_cancel_right h2.symm] using this
  · obtain ⟨hinv, hsub⟩ := (Finset.mem_filter.mp hG).2
    refine ⟨G \ O₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ by
      simp only [Finset.mem_sdiff, hinv x, hO₀ x], disjoint_sdiff_self_right⟩,
      Finset.sdiff_union_of_subset hsub⟩
  · obtain ⟨hinv, hdisj⟩ := (Finset.mem_filter.mp hF).2
    have hinvU : ∀ x, σ x ∈ F ∪ O₀ ↔ x ∈ F ∪ O₀ := fun x ↦ by
      simp only [Finset.mem_union, hinv x, hO₀ x]
    rw [dite_eq_left hinv, dite_eq_left hinvU, Finset.card_union_of_disjoint hdisj.symm]
    let eSum : (↥F ⊕ ↥O₀) ≃ ↥(F ∪ O₀) :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩)
          (fun y ↦ ⟨y.1, Finset.mem_union_right _ y.2⟩)
        invFun := fun z ↦ if hz : z.1 ∈ F then Sum.inl ⟨z.1, hz⟩
          else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
        left_inv := fun z ↦ by
          cases z with
          | inl x => simp
          | inr y => simp [Finset.disjoint_left.mp hdisj y.2]
        right_inv := fun z ↦ by dsimp only; split_ifs <;> rfl }
    have hperm : eSum.permCongr
        (Equiv.Perm.sumCongr (σ.subtypePerm hinv) (σ.subtypePerm hO₀)) = σ.subtypePerm hinvU := by
      ext ⟨z, hz⟩; by_cases hzf : z ∈ F <;> simp [eSum, hzf]
    have hs := Equiv.Perm.sign_permCongr eSum
      ((σ.subtypePerm hinv).sumCongr (σ.subtypePerm hO₀))
    rw [hperm] at hs
    rw [hs, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul, pow_add]
    calc (-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hinv) : ℤ) : ℂ)
        = ((-1 : ℂ) ^ F.card * ((Equiv.Perm.sign (σ.subtypePerm hinv) : ℤ) : ℂ)) *
            (-((-1 : ℂ) ^ O₀.card * ((Equiv.Perm.sign (σ.subtypePerm hO₀) : ℤ) : ℂ))) := by
              rw [hO₀_val, neg_neg, mul_one]
      _ = -((-1 : ℂ) ^ F.card * (-1 : ℂ) ^ O₀.card *
            (((Equiv.Perm.sign (σ.subtypePerm hinv) : ℤ) : ℂ) *
              ((Equiv.Perm.sign (σ.subtypePerm hO₀) : ℤ) : ℂ))) := by ring

private lemma equivariantInvKLPoly_freeOn_univ_perm_aux :
    ∀ (n : ℕ) {α : Type u₁} [Fintype α] [DecidableEq α], Fintype.card α = n →
      equivariantInvKLPoly (Equiv.Perm α) (_root_.Matroid.freeOn (Set.univ : Set α)) =
        Polynomial.C (TauCeti.SplitK0.of
          (FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ α))) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α _ _ hcard
    let M := _root_.Matroid.freeOn (Set.univ : Set α)
    have hrank : M.rank = n := by
      rw [← hcard, _root_.Matroid.rank_def, _root_.Matroid.eRank_freeOn, Set.encard_univ,
        ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hEmpty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      rw [equivariantInvKLPoly_of_rank_eq_zero (Equiv.Perm α) M hrank]
      ext d; apply TauCeti.repRingCharacter_injective; ext σ
      rw [Subsingleton.elim σ 1, Polynomial.coeff_C, Polynomial.coeff_one]
      split_ifs <;> simp
    · have hpos : 0 < M.rank := by omega
      have hNonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      classical
      let _ : Fintype M.Flat := Fintype.ofFinite _
      have hinv := proudfoot_inversion_left_of_rank_pos (Equiv.Perm α) M hpos
      have hconj : IsPolyConjEquivariant (fun F : M.Flat ↦
          (-1 : ℤ) ^ M.rk (F : Set α) •
            (equivariantInvKLPoly (MulAction.stabilizer (Equiv.Perm α) F) (M ↾ (F : Set α)) *
             equivariantKLPoly (MulAction.stabilizer (Equiv.Perm α) F) (M ／ (F : Set α)))) := by
        intro w F; rw [polynomial_map_zsmul, rk_smul_flat, Polynomial.map_mul]; congr 2
        · exact equivariantInvKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
            (conjRestrictFlatIso M w F) (conjRestrictFlatIso_equiv M w F)
        · exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
            (conjContractFlatIso M w F) (conjContractFlatIso_equiv M w F)
      ext d; apply TauCeti.repRingCharacter_injective; ext σ
      have hchar := congrArg (fun p : Polynomial (TauCeti.repRing ℂ (Equiv.Perm α)) ↦
        (Polynomial.map (evalChar (Equiv.Perm α) σ) p).coeff d) hinv
      rw [evalChar_polyOrbitIndSum_Icc hconj σ, Polynomial.map_zero, Polynomial.coeff_zero,
        Polynomial.finsetSum_coeff] at hchar
      let toFlat : Finset α → M.Flat := fun S ↦ ⟨(S : Set α), by
        rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.freeOn_closure_eq, Set.inter_univ]⟩
      let eFlat : Finset α ≃ M.Flat :=
        { toFun := toFlat
          invFun := fun F ↦ (F : Set α).toFinset
          left_inv := fun S ↦ by ext x; simp [toFlat]
          right_inv := fun F ↦ SetLike.coe_injective <| by simp [toFlat] }
      have hrk_S : ∀ S : Finset α, M.rk (eFlat S : Set α) = S.card := fun S ↦ by
        change (_root_.Matroid.freeOn (Set.univ : Set α)).rk (S : Set α) = S.card
        rw [(_root_.Matroid.freeOn_indep (Set.subset_univ (S : Set α))).rk_eq_ncard,
          Set.ncard_coe_finset]
      have hsmul_S :
          ∀ (S : Finset α), σ • eFlat S = eFlat S ↔ ∀ x : α, σ x ∈ S ↔ x ∈ S := fun S ↦ by
        constructor
        · intro h x; have hx := SetLike.ext_iff.mp h (σ x)
          change σ x ∈ ((σ • eFlat S : M.Flat) : Set α) ↔ σ x ∈ (S : Set α) at hx
          rw [coe_smul_flat, show (eFlat S : Set α) = (S : Set α) from rfl,
            Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply] at hx
          exact hx.symm
        · intro h; apply SetLike.ext; intro x
          change x ∈ ((σ • eFlat S : M.Flat) : Set α) ↔ x ∈ (S : Set α)
          rw [coe_smul_flat, show (eFlat S : Set α) = (S : Set α) from rfl,
            Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, Equiv.Perm.inv_def]
          change σ.symm x ∈ S ↔ x ∈ S; rw [← h (σ.symm x), Equiv.apply_symm_apply σ x]
      have hterm_all : ∀ S : Finset α,
          (if hF : σ • eFlat S = eFlat S then
            (Polynomial.map (evalChar _ ⟨σ, MulAction.mem_stabilizer_iff.mpr hF⟩)
              ((-1 : ℤ) ^ M.rk (eFlat S : Set α) •
                (equivariantInvKLPoly (MulAction.stabilizer (Equiv.Perm α) (eFlat S))
                  (M ↾ (eFlat S : Set α)) *
                 equivariantKLPoly (MulAction.stabilizer (Equiv.Perm α) (eFlat S))
                  (M ／ (eFlat S : Set α))))).coeff d
          else 0) =
          if S = Finset.univ then
            (-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
              ((equivariantInvKLPoly (Equiv.Perm α) M).coeff d) σ
          else
            if hS : ∀ x : α, σ x ∈ S ↔ x ∈ S then
              if d = 0 then (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ)
              else 0
            else 0 := by
        intro S
        have hKL_one : equivariantKLPoly (MulAction.stabilizer (Equiv.Perm α) (eFlat S))
            (M ／ (eFlat S : Set α)) = 1 := by
          let eC := flatContractOrderIsoIci M (eFlat S)
          have hcompC : ComplementedLattice (M ／ (eFlat S : Set α)).Flat := ⟨fun a ↦ by
            obtain ⟨c, hc⟩ := exists_isCompl (eC a).1
            refine ⟨eC.symm ⟨eFlat S ⊔ c, Set.mem_Ici.mpr le_sup_left⟩, ⟨?_, ?_⟩⟩
            · rw [disjoint_iff, ← eC.injective.eq_iff, eC.map_inf, eC.apply_symm_apply, eC.map_bot]
              apply Subtype.ext; change (eC a).1 ⊓ (eFlat S ⊔ c) = eFlat S
              rw [inf_sup_left, inf_of_le_right (eC a).2, hc.inf_eq_bot, sup_bot_eq]
            · rw [codisjoint_iff, ← eC.injective.eq_iff, eC.map_sup, eC.apply_symm_apply,
                eC.map_top]
              apply Subtype.ext; change (eC a).1 ⊔ (eFlat S ⊔ c) = ⊤
              rw [← sup_assoc, show (eC a).1 ⊔ eFlat S = (eC a).1 from sup_of_le_left (eC a).2,
                hc.sup_eq_top]⟩
          exact equivariantKLPoly_eq_one_of_isBoolean _ (M ／ (eFlat S : Set α)) fun a b c ↦ by
            rw [← eC.map_rel_iff, eC.map_inf, eC.map_sup, eC.map_sup, eC.map_sup, eC.map_inf]
            exact le_sup_inf (x := (eC a).1) (y := (eC b).1) (z := (eC c).1)
        by_cases hU : S = Finset.univ
        · subst hU
          have heU : eFlat Finset.univ = ⊤ := SetLike.coe_injective (by simp [eFlat, toFlat, M])
          have hσU : σ • eFlat Finset.univ = eFlat Finset.univ := by rw [heU, Flat.smul_top]
          rw [ite_eq_left rfl, dite_eq_left hσU, hKL_one, mul_one, polynomial_map_zsmul,
            AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, evalChar_apply, zsmul_eq_mul,
            Int.cast_pow, Int.cast_neg, Int.cast_one,
            show M.rk (eFlat Finset.univ : Set α) = n by rw [hrk_S, Finset.card_univ, hcard]]
          congr 1
          let φtop : MulAction.stabilizer (Equiv.Perm α) (eFlat Finset.univ) →* Equiv.Perm α :=
            Subgroup.subtype _
          have hMtop : (M ↾ (eFlat Finset.univ : Set α)) = M := by
            rw [heU, _root_.Matroid.Flat.coe_top, _root_.Matroid.restrict_ground_eq_self]
          let eTopFlat : (M ↾ (eFlat Finset.univ : Set α)).Flat ≃o M.Flat :=
            { toFun := fun G ↦
                ⟨G.1,
                  (congrArg (fun N : _root_.Matroid α ↦ N.IsFlat (G : Set α)) hMtop).mp G.isFlat⟩
              invFun := fun G ↦
                ⟨G.1,
                  (congrArg (fun N : _root_.Matroid α ↦ N.IsFlat (G : Set α)) hMtop).mpr G.isFlat⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          have hinvTop := equivariantInvKLPoly_map_of_flatOrderIso φtop eTopFlat (fun _ _ ↦ rfl)
          rw [← hinvTop, Polynomial.coeff_map]
          erw [TauCeti.repRingCharacter_repRingRes_apply]; rfl
        · rw [ite_eq_right hU]
          by_cases hF : σ • eFlat S = eFlat S
          · have hS : ∀ x : α, σ x ∈ S ↔ x ∈ S := (hsmul_S S).mp hF
            rw [dite_eq_left hF, dite_eq_left hS, hKL_one, mul_one, polynomial_map_zsmul,
              AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, evalChar_apply,
              zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hrk_S]
            let φS : MulAction.stabilizer (Equiv.Perm α) (eFlat S) →* Equiv.Perm ↥S :=
              { toFun := fun u ↦ (u : Equiv.Perm α).subtypePerm fun x ↦ by
                  have hx := SetLike.ext_iff.mp (MulAction.mem_stabilizer_iff.mp u.2)
                    ((u : Equiv.Perm α) x)
                  change (u : Equiv.Perm α) x ∈ (((u : Equiv.Perm α) • eFlat S : M.Flat) : Set α) ↔
                    (u : Equiv.Perm α) x ∈ (S : Set α) at hx
                  rw [coe_smul_flat, show (eFlat S : Set α) = (S : Set α) from rfl,
                    Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, Equiv.Perm.inv_def,
                    Equiv.symm_apply_apply] at hx
                  exact hx.symm
                map_one' := by ext ⟨x, _⟩; rfl
                map_mul' := fun _ _ ↦ by ext ⟨x, _⟩; rfl }
            let eResFlat : (M ↾ (eFlat S : Set α)).Flat ≃o
                (_root_.Matroid.freeOn (Set.univ : Set ↥S)).Flat :=
              { toFun := fun G ↦ ⟨Subtype.val ⁻¹' (G : Set α), by
                  rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.freeOn_closure_eq,
                    Set.inter_univ]⟩
                invFun := fun H ↦ ⟨Subtype.val '' (H : Set ↥S), by
                  rw [restrict_flat_isFlat_iff]
                  exact ⟨Subtype.coe_image_subset (S : Set α) _, by
                    rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.freeOn_closure_eq,
                      Set.inter_univ]⟩⟩
                left_inv := fun G ↦ SetLike.coe_injective <| by
                  have hGS := ((restrict_flat_isFlat_iff M (eFlat S)).mp G.isFlat).1
                  change Subtype.val '' (Subtype.val ⁻¹' (G : Set α)) = (G : Set α)
                  rw [Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
                  exact hGS
                right_inv := fun H ↦
                  SetLike.coe_injective <| Set.preimage_image_eq _ Subtype.val_injective
                map_rel_iff' := fun {G₁ G₂} ↦ by
                  change Subtype.val ⁻¹' (G₁ : Set α) ⊆ Subtype.val ⁻¹' (G₂ : Set α) ↔
                    (G₁ : Set α) ⊆ (G₂ : Set α)
                  exact ⟨fun h x hx ↦
                    @h ⟨x, ((restrict_flat_isFlat_iff M (eFlat S)).mp G₁.isFlat).1 hx⟩ hx,
                    fun h ⟨_, _⟩ hx1 ↦ h hx1⟩ }
            have heRes : ∀ (u : MulAction.stabilizer (Equiv.Perm α) (eFlat S))
                (G : (M ↾ (eFlat S : Set α)).Flat),
                eResFlat (u • G) = φS u • eResFlat G := fun u G ↦ SetLike.coe_injective <| by
              ext ⟨x, hx⟩
              change x ∈ ((u • G : (M ↾ (eFlat S : Set α)).Flat) : Set α) ↔
                (⟨x, hx⟩ : ↥S) ∈ ((φS u • eResFlat G :
                  (_root_.Matroid.freeOn (Set.univ : Set ↥S)).Flat) : Set ↥S)
              rw [coe_smul_flat, Set.mem_smul_set_iff_inv_smul_mem,
                coe_smul_flat, Set.mem_smul_set_iff_inv_smul_mem]
              rfl
            have hlt_card : S.card < n := by
              rw [← hcard, ← Finset.card_univ]
              exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hU)
            have hQ_S := equivariantInvKLPoly_map_of_flatOrderIso φS eResFlat heRes
            rw [ih S.card hlt_card (Fintype.card_coe S)] at hQ_S
            rw [← hQ_S, Polynomial.coeff_map]
            erw [TauCeti.repRingCharacter_repRingRes_apply]
            rw [Polynomial.coeff_C]
            split_ifs with hd0
            · rw [TauCeti.repRingCharacter_of, FDRep.char_ofLinearCharacter,
                TauCeti.coe_signLinearCharacter_apply]
              rfl
            · rw [map_zero, Pi.zero_apply, mul_zero]
          · rw [dite_eq_right hF, dite_eq_right (mt (hsmul_S S).mpr hF)]
      have hIcc_sum :
          (∑ y ∈ Finset.Icc (⊥ : FixedFlats (Equiv.Perm α) M σ) ⊤,
            (Polynomial.map (evalChar _ ⟨σ, MulAction.mem_stabilizer_iff.mpr y.2⟩)
              ((-1 : ℤ) ^ M.rk (y.1 : Set α) •
                (equivariantInvKLPoly (MulAction.stabilizer (Equiv.Perm α) y.1)
                  (M ↾ (y.1 : Set α)) *
                 equivariantKLPoly (MulAction.stabilizer (Equiv.Perm α) y.1)
                  (M ／ (y.1 : Set α))))).coeff d) =
          ∑ S : Finset α, if hF : σ • eFlat S = eFlat S then
            (Polynomial.map (evalChar _ ⟨σ, MulAction.mem_stabilizer_iff.mpr hF⟩)
              ((-1 : ℤ) ^ M.rk (eFlat S : Set α) •
                (equivariantInvKLPoly (MulAction.stabilizer (Equiv.Perm α) (eFlat S))
                  (M ↾ (eFlat S : Set α)) *
                 equivariantKLPoly (MulAction.stabilizer (Equiv.Perm α) (eFlat S))
                  (M ／ (eFlat S : Set α))))).coeff d
          else 0 := by
        symm
        rw [(Finset.sum_filter_of_ne (p := fun S : Finset α ↦ σ • eFlat S = eFlat S)
          fun S _ hne ↦ by by_contra hF; exact hne (dite_eq_right hF)).symm]
        refine Finset.sum_bij (fun S hS ↦ ⟨eFlat S, (Finset.mem_filter.mp hS).2⟩)
          (fun _ _ ↦ Finset.mem_Icc.mpr ⟨bot_le, le_top⟩)
          (fun _ _ _ _ h ↦ eFlat.injective (congrArg Subtype.val h))
          (fun y _ ↦ ⟨eFlat.symm y.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [eFlat.apply_symm_apply] using y.2⟩,
            Subtype.ext (eFlat.apply_symm_apply y.1)⟩)
          fun S hS ↦ by rw [dite_eq_left (Finset.mem_filter.mp hS).2]
      rw [hIcc_sum] at hchar
      simp_rw [hterm_all] at hchar
      by_cases hd0 : d = 0
      · subst hd0
        have htot := sum_fixed_finset_neg_one_pow_mul_sign σ
        have hdiff : ((-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
            ((equivariantInvKLPoly (Equiv.Perm α) M).coeff 0) σ -
            (-1 : ℂ) ^ n * ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
          have huniv : ∀ x : α, σ x ∈ (Finset.univ : Finset α) ↔ x ∈ Finset.univ := fun _ ↦
            ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩
          let eUniv : ↥(Finset.univ : Finset α) ≃ α :=
            { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          have hsignU : Equiv.Perm.sign (σ.subtypePerm huniv) = Equiv.Perm.sign σ := by
            rw [← Equiv.Perm.sign_permCongr eUniv]; congr 1
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun S : Finset α ↦ if hS : ∀ x, σ x ∈ S ↔ x ∈ S then
              (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ) else 0)
            (Finset.mem_univ (Finset.univ : Finset α))
          have hsplit' := Finset.add_sum_erase Finset.univ
            (fun S : Finset α ↦ if S = Finset.univ then
              (-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
                ((equivariantInvKLPoly (Equiv.Perm α) M).coeff 0) σ
            else if hS : ∀ x, σ x ∈ S ↔ x ∈ S then
              (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ) else 0)
            (Finset.mem_univ (Finset.univ : Finset α))
          simp only [ite_true] at hsplit'
          rw [dite_eq_left huniv, Finset.card_univ, hcard, hsignU] at hsplit
          have htail : Finset.sum (Finset.univ.erase Finset.univ)
              (fun S : Finset α ↦ if S = Finset.univ then
                (-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
                  ((equivariantInvKLPoly (Equiv.Perm α) M).coeff 0) σ
              else if hS : ∀ x, σ x ∈ S ↔ x ∈ S then
                (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ) else 0) =
              Finset.sum (Finset.univ.erase Finset.univ)
              (fun S : Finset α ↦ if hS : ∀ x, σ x ∈ S ↔ x ∈ S then
                (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ) else 0) :=
            Finset.sum_congr rfl fun S hS ↦ ite_eq_right (Finset.mem_erase.mp hS).1
          rw [htail] at hsplit'
          simp only [ite_true] at hchar
          rw [hchar] at hsplit'; rw [htot] at hsplit
          have hd0' := congrArg₂ (· - ·) hsplit' hsplit
          rw [sub_self, add_sub_add_right_eq_sub] at hd0'
          exact hd0'
        have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        have heq : TauCeti.repRingCharacter ℂ (Equiv.Perm α)
            ((equivariantInvKLPoly (Equiv.Perm α) M).coeff 0) σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
          mul_left_cancel₀ hpow_ne (sub_eq_zero.mp hdiff)
        rw [heq, Polynomial.coeff_C, ite_eq_left rfl, TauCeti.repRingCharacter_of,
          FDRep.char_ofLinearCharacter, TauCeti.coe_signLinearCharacter_apply]
      · have hzero : (∑ S : Finset α, if S = Finset.univ then
            (-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
              ((equivariantInvKLPoly (Equiv.Perm α) M).coeff d) σ
          else if hS : ∀ x, σ x ∈ S ↔ x ∈ S then
            if d = 0 then (-1 : ℂ) ^ S.card * ((Equiv.Perm.sign (σ.subtypePerm hS) : ℤ) : ℂ)
            else 0 else 0) =
            (-1 : ℂ) ^ n * TauCeti.repRingCharacter ℂ (Equiv.Perm α)
              ((equivariantInvKLPoly (Equiv.Perm α) M).coeff d) σ := by
          rw [Finset.sum_eq_single Finset.univ (fun S _ hS ↦ by simp [hS, hd0])
            (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
        rw [hzero] at hchar
        have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        rw [mul_eq_zero] at hchar
        rw [hchar.resolve_left hpow_ne, Polynomial.coeff_C, ite_eq_right hd0, map_zero,
          Pi.zero_apply]

/-- For the Boolean matroid $B_k$ on `Fin k`, the $\mathfrak{S}_k$-equivariant inverse KL
polynomial is the degree-$0$ sign representation $\mathrm{sgn}_{\mathfrak{S}_k}$. -/
theorem equivariantInvKLPoly_freeOn_univ_perm (k : ℕ) :
    equivariantInvKLPoly (Equiv.Perm (Fin k)) (_root_.Matroid.freeOn (Set.univ : Set (Fin k))) =
      Polynomial.C (TauCeti.SplitK0.of
        (FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin k)))) :=
  equivariantInvKLPoly_freeOn_univ_perm_aux k (Fintype.card_fin k)

end InvarianceAndBooleanInvKL
end Matroid
end PaperLib
