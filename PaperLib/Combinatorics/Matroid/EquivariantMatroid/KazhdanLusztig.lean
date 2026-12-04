/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.Incidence

import PaperLib.Combinatorics.Matroid.OrlikSolomon.Brieskorn
import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Equivariant Kazhdan–Lusztig and $Z$-Polynomials

Construction (under standard Lean axioms) and characterization of the equivariant Kazhdan–Lusztig
polynomial `PaperLib.Matroid.equivariantKLPoly` and $Z$-polynomial
`PaperLib.Matroid.equivariantZPoly` for a finite group `W` acting equivariantly on a finite
loopless matroid `M : _root_.Matroid α`, together with global existence/uniqueness, functoriality,
flat-lattice isomorphism invariance, trivial-factor splitting, and vanishing of higher terms on
Boolean flat lattices.

## Main definitions
- `PaperLib.Matroid.equivariantKLPoly`, `PaperLib.Matroid.equivariantZPoly`,
  `PaperLib.Matroid.Flat.instDistribLatticeFreeOn`,
  `PaperLib.Matroid.Flat.instComplementedLatticeFreeOn`.

## Main results
- `PaperLib.Matroid.equivariantZPoly_def`,
  `PaperLib.Matroid.equivariantKLPoly_of_rank_eq_zero`,
  `PaperLib.Matroid.equivariantZPoly_of_rank_eq_zero`,
  `PaperLib.Matroid.coeff_equivariantKLPoly_eq_zero_of_le`,
  `PaperLib.Matroid.coeff_equivariantKLPoly_zero`,
  `PaperLib.Matroid.two_mul_natDegree_equivariantKLPoly_lt`,
  `PaperLib.Matroid.isPalindromicOfDeg_equivariantZPoly`,
  `PaperLib.Matroid.coeff_equivariantZPoly_rank`,
  `PaperLib.Matroid.natDegree_equivariantZPoly`, `PaperLib.Matroid.degree_equivariantZPoly`.
- `PaperLib.Matroid.eq_equivariantKLPoly_of_isPalindromicOfDeg`,
  `PaperLib.Matroid.existsUnique_equivariantKLPoly_and_ZPoly`.
- `PaperLib.Matroid.equivariantKLPoly_map_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantZPoly_map_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantKLPoly_compHom`, `PaperLib.Matroid.equivariantZPoly_compHom`,
  `PaperLib.Matroid.equivariantKLPoly_eq_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantZPoly_eq_of_flatOrderIso`,
  `PaperLib.Matroid.equivariantKLPoly_prod_of_trivial_fst`,
  `PaperLib.Matroid.equivariantZPoly_prod_of_trivial_fst`,
  `PaperLib.Matroid.equivariantKLPoly_eq_one_of_isBoolean`,
  `PaperLib.Matroid.equivariantKLPoly_eq_one_of_boolean`.

## References
- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan–Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267–294,
  doi:10.1016/j.jcta.2017.03.007.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. **299** (2016), 36–70, doi:10.1016/j.aim.2016.05.005.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- N. White (ed.), *Matroid Applications*, Encyclopedia Math. Appl. **40**, Cambridge Univ. Press,
  1992, doi:10.1017/cbo9780511662041.
-/

public section

open Set Set.Notation TauCeti Polynomial
open scoped Pointwise Matroid

namespace PaperLib
open PosetKLS

namespace Matroid
open scoped PaperLib.Matroid PaperLib.Matroid.Flat
universe u₁ u₂

section EquivariantKLAndZ

/-- Auxiliary rank-bounded recursion for `PaperLib.Matroid.equivariantKLPoly`. -/
noncomputable def klAux {α : Type u₂} : (n : ℕ) → ∀ {W : Type u₁} [Group W] [Finite W]
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M],
    M.rank ≤ n → Polynomial (TauCeti.repRing ℂ W)
  | 0, _, _, _, _, _, _, _, _, _ => 1
  | n + 1, W, _, _, M, _, _, _, _, _ =>
    if M.rank = 0 then 1
    else by
      classical
      let _ := Fintype.ofFinite W
      let _ := Fintype.ofFinite M.Flat
      let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
        bot_lt_smul_iff)
      let _ : DecidablePred (fun F : M.Flat ↦ ⊥ < F) := Classical.decPred _
      exact negLowerHalf M.rank (polyOrbitIndSum W (polyRestrictSubMulAction
        (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F) bot_lt_smul_iff)
        fun F ↦ if hF : ⊥ < F then
          equivariantIncidenceCharPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
            klAux n (M ／ (F : Set α)) (by
              have hpos : 0 < M.rk (F : Set α) := by
                have := grade_strictMono (𝕆 := ℕ) hF
                simpa [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty] using this
              rw [contract_flat_rank]; omega)
        else 0))

lemma klAux_evalChar_and_map {α : Type u₂} (n : ℕ) :
    (∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α] [M.Finite]
        [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n) (w : W),
        Polynomial.map (evalChar W w) (klAux n M hn) =
          posetKLIA (strictMono_fixedFlatsRk M w) ⊥ ⊤) ∧
    (∀ {H W : Type u₁} [Group H] [Finite H] [Group W] [Finite W] (φ : H →* W)
        (N M : _root_.Matroid α) [MulAction H α] [MulAction W α] [N.Finite] [N.Loopless]
        [Equivariant H N] [M.Finite] [M.Loopless] [Equivariant W M] (hN : N.rank ≤ n)
        (hM : M.rank ≤ n) (e : N.Flat ≃o M.Flat),
        (∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) →
        Polynomial.map (TauCeti.repRingRes ℂ φ) (klAux n M hM) = klAux n N hN) := by
  classical induction n with
  | zero =>
    have h0 : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ 0) (w : W),
        Polynomial.map (evalChar W w) (klAux 0 M hn) =
          posetKLIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ := by
      intro W _ _ M _ _ _ _ hn w; dsimp only [klAux]
      rw [Polynomial.map_one, fixedFlats_bot_eq_top_of_rank_zero M w (by omega), posetKLIA_self]
    refine ⟨h0, fun φ N M _ _ _ _ _ _ _ _ hN hM _ _ ↦ eq_of_map_evalChar fun h ↦ ?_⟩
    rw [Polynomial.map_map, evalChar_comp_repRingRes, h0 M hM (φ h), h0 N hN h,
      fixedFlats_bot_eq_top_of_rank_zero M (φ h) (by omega),
      fixedFlats_bot_eq_top_of_rank_zero N h (by omega), posetKLIA_self, posetKLIA_self]
  | succ n ih =>
    have hchar : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
        [M.Finite] [M.Loopless] [Equivariant W M] (hn : M.rank ≤ n + 1) (w : W),
        Polynomial.map (evalChar W w) (klAux (n + 1) M hn) =
          posetKLIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ := by
      intro W _ _ M _ _ _ _ hn w; dsimp only [klAux]; split_ifs with h0
      · rw [Polynomial.map_one, fixedFlats_bot_eq_top_of_rank_zero M w h0, posetKLIA_self]
      · let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
        let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
          bot_lt_smul_iff)
        have hlt_bt : (⊥ : FixedFlats W M w) < ⊤ :=
          (fixedFlats_bot_lt_top_iff M w).mpr (Nat.pos_of_ne_zero h0)
        let f : (F : M.Flat) → Polynomial (TauCeti.repRing ℂ (MulAction.stabilizer W F)) := fun F ↦
          if hF : ⊥ < F then
            equivariantIncidenceCharPoly (MulAction.stabilizer W F) (M ↾ (F : Set α)) *
              klAux n (M ／ (F : Set α)) (by
                have hpos : 0 < M.rk (F : Set α) := by
                  have := grade_strictMono (𝕆 := ℕ) hF
                  simpa [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty] using this
                rw [contract_flat_rank]; omega)
          else 0
        have hf_conj : IsPolyConjEquivariant f := fun g F ↦ by
          dsimp only [f]; by_cases hF : ⊥ < F
          · rw [dite_eq_left hF, dite_eq_left ((bot_lt_smul_iff g F).mpr hF), Polynomial.map_mul]
            congr 1
            · exact equivariantIncidenceCharPoly_map_of_flatOrderIso
                (conjStabilizerEquiv g F).toMonoidHom (conjRestrictFlatIso M g F)
                (conjRestrictFlatIso_equiv M g F)
            · exact ih.2 (conjStabilizerEquiv g F).toMonoidHom (M ／ (F : Set α))
                (M ／ ((g • F : M.Flat) : Set α)) _ _ (conjContractFlatIso M g F)
                (conjContractFlatIso_equiv M g F)
          · rw [dite_eq_right hF, dite_eq_right (mt (bot_lt_smul_iff g F).mp hF),
              Polynomial.map_zero]
        rw [negLowerHalf_map, posetKLIA_of_lt _ hlt_bt, fixedFlats_rank_sub_bot M w,
          evalChar_polyOrbitIndSum_pred bot_lt_smul_iff hf_conj w (Finset.Ioc ⊥ ⊤)
            (fun y ↦ by
              simp only [Finset.mem_Ioc]
              exact ⟨fun h ↦ h.1, fun (h : ⊥ < y.1) ↦ ⟨h, le_top⟩⟩)]
        congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_; dsimp only [f]
        have hC := posetCharPolyIA_orderEmb_convex (rkP := fixedFlatsRk) (rkQ := fixedFlatsRk)
          (fixedFlatsRestrictEmb M y) (fixedFlatsRestrictEmb_convex M y)
          (fun {u v} _ ↦ by rw [fixedFlatsRestrictEmb_rk, fixedFlatsRestrictEmb_rk]) ⊥ ⊤
        rw [fixedFlatsRestrictEmb_bot, fixedFlatsRestrictEmb_top] at hC
        have hK := posetKLIA_orderEmb_convex (fixedFlatsContractEmb M y)
          (fixedFlatsContractEmb_convex M y)
          (strictMono_fixedFlatsRk (M ／ (y.1 : Set α))
            (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
          (strictMono_fixedFlatsRk M w)
          (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub M y) _ (a := ⊥) (b := ⊤) le_rfl
        rw [fixedFlatsContractEmb_bot, fixedFlatsContractEmb_top] at hK
        rw [dite_eq_left (show ⊥ < y.1 from (Finset.mem_Ioc.mp hy).1), Polynomial.map_mul,
          map_evalChar_equivariantIncidenceCharPoly, ih.1, hC, hK]
    refine ⟨hchar, fun φ N M _ _ _ _ _ _ _ _ hN hM e he ↦ eq_of_map_evalChar fun h ↦ ?_⟩
    rw [Polynomial.map_map, evalChar_comp_repRingRes, hchar M hM (φ h), hchar N hN h]
    let e' := fixedFlatsOrderIso φ e he h
    have hK := posetKLIA_orderEmb_convex e'.toOrderEmbedding
      (fixedFlatsOrderIso_convex φ e he h) (strictMono_fixedFlatsRk N h)
      (strictMono_fixedFlatsRk M (φ h)) (fixedFlatsOrderIso_rk φ e he h) _ (a := ⊥) (b := ⊤)
      le_rfl
    simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using hK

/-- **Equivariant Kazhdan–Lusztig polynomial** $P_M^W(t) \in (\mathrm{Rep}_{\mathbb{C}}(W))[t]$. -/
noncomputable def equivariantKLPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] :
    Polynomial (TauCeti.repRing ℂ W) := klAux M.rank M le_rfl

/-- **Equivariant $Z$-polynomial** $Z_M^W(t) = \sum_{[F]} t^{\mathrm{rk}(F)}
\mathrm{Ind}_{W_F}^W P_{M/F}^{W_F}(t)$. -/
noncomputable def equivariantZPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [Equivariant W M] :
    Polynomial (TauCeti.repRing ℂ W) := by
  classical let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite M.Flat
  exact polyOrbitIndSum W fun F : M.Flat ↦
    Polynomial.X ^ M.rk (F : Set α) *
      equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α))

lemma map_evalChar_equivariantKLPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] (w : W) :
    Polynomial.map (evalChar W w) (equivariantKLPoly W M) =
      posetKLIA (strictMono_fixedFlatsRk M w) ⊥ ⊤ :=
  (klAux_evalChar_and_map M.rank).1 M le_rfl w

/-- Functorial pullback and flat-lattice isomorphism invariance for `equivariantKLPoly`. -/
theorem equivariantKLPoly_map_of_flatOrderIso {H W : Type*} [Group H] [Finite H] [Group W]
    [Finite W] {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α} [MulAction H β]
    [MulAction W α] [N.Finite] [N.Loopless] [Equivariant H N] [M.Finite] [M.Loopless]
    [Equivariant W M] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) :
    Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantKLPoly W M) = equivariantKLPoly H N := by
  classical refine eq_of_map_evalChar fun h ↦ ?_
  rw [Polynomial.map_map, evalChar_comp_repRingRes, map_evalChar_equivariantKLPoly,
    map_evalChar_equivariantKLPoly]
  let e' := fixedFlatsOrderIso φ e he h
  have hK := posetKLIA_orderEmb_convex e'.toOrderEmbedding
    (fixedFlatsOrderIso_convex φ e he h) (strictMono_fixedFlatsRk N h)
    (strictMono_fixedFlatsRk M (φ h)) (fixedFlatsOrderIso_rk φ e he h) _ (a := ⊥) (b := ⊤) le_rfl
  simpa only [OrderIso.coe_toOrderEmbedding, e'.map_bot, e'.map_top] using hK

private lemma isPolyConjEquivariant_equivariantZPoly_integrand (W : Type*) [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [Equivariant W M] :
    IsPolyConjEquivariant (fun F : M.Flat ↦
      Polynomial.X ^ M.rk (F : Set α) *
        equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α))) := fun w F ↦ by
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, rk_smul_flat]; congr 1
  exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
    (conjContractFlatIso M w F) (conjContractFlatIso_equiv M w F)

lemma map_evalChar_equivariantZPoly (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M] (w : W) :
    Polynomial.map (evalChar W w) (equivariantZPoly W M) =
      (zetaX (fixedFlatsRk (W := W) (M := M) (w := w)) *
        posetKLIA (strictMono_fixedFlatsRk M w)) ⊥ ⊤ := by
  classical
  let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
  rw [equivariantZPoly, evalChar_polyOrbitIndSum_Icc
      (isPolyConjEquivariant_equivariantZPoly_integrand W M) w, IncidenceAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_evalChar_equivariantKLPoly]
  have hrk : fixedFlatsRk y - fixedFlatsRk (⊥ : FixedFlats W M w) = M.rk (y.1 : Set α) := by
    change M.rk (y.1 : Set α) - M.rk ((⊥ : M.Flat) : Set α) = _
    rw [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty, Nat.sub_zero]
  have hK := posetKLIA_orderEmb_convex (fixedFlatsContractEmb M y)
    (fixedFlatsContractEmb_convex M y)
    (strictMono_fixedFlatsRk (M ／ (y.1 : Set α))
      (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ : MulAction.stabilizer W y.1)))
    (strictMono_fixedFlatsRk M w) (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub M y) _
    (a := ⊥) (b := ⊤) le_rfl
  rw [fixedFlatsContractEmb_bot, fixedFlatsContractEmb_top] at hK
  rw [← hrk, ← zetaX_apply (bot_le : (⊥ : FixedFlats W M w) ≤ y), hK]

/-- Orbit-induction sum expansion of `equivariantZPoly`. -/
theorem equivariantZPoly_def (W : Type*) [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [Equivariant W M] [Fintype M.Flat] :
    equivariantZPoly W M = polyOrbitIndSum W fun F : M.Flat ↦
      Polynomial.X ^ M.rk (F : Set α) *
        equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)) := by
  classical rw [equivariantZPoly]; congr!

section KLZBasic
variable (W : Type*) [Group W] {α : Type*} (M : _root_.Matroid α) [MulAction W α]
  [M.Finite] [M.Loopless] [Equivariant W M]

/-- On rank-$0$ matroids, `equivariantKLPoly W M = 1`. -/
@[simp] theorem equivariantKLPoly_of_rank_eq_zero [Finite W] (h0 : M.rank = 0) :
    equivariantKLPoly W M = 1 :=
  eq_of_map_evalChar fun w ↦ by
    rw [map_evalChar_equivariantKLPoly, Polynomial.map_one,
      fixedFlats_bot_eq_top_of_rank_zero M w h0, posetKLIA_self]

/-- On rank-$0$ matroids, `equivariantZPoly W M = 1`. -/
@[simp] theorem equivariantZPoly_of_rank_eq_zero [Finite W] (h0 : M.rank = 0) :
    equivariantZPoly W M = 1 := by
  classical
  exact eq_of_map_evalChar fun w ↦ by
    rw [map_evalChar_equivariantZPoly, Polynomial.map_one,
      fixedFlats_bot_eq_top_of_rank_zero M w h0, IncidenceAlgebra.mul_apply, Finset.Icc_self,
      Finset.sum_singleton, zetaX_apply le_rfl, Nat.sub_self, pow_zero, posetKLIA_self, mul_one]

/-- Degree bound for `equivariantKLPoly`: for `0 < M.rank`, `[t^d] P_M^W = 0` when
`M.rank ≤ 2 * d`. -/
theorem coeff_equivariantKLPoly_eq_zero_of_le [Finite W] (hpos : 0 < M.rank) {d : ℕ}
    (hd : M.rank ≤ 2 * d) : (equivariantKLPoly W M).coeff d = 0 := by
  apply TauCeti.repRingCharacter_injective; ext w
  rw [← evalChar_apply, ← Polynomial.coeff_map, map_evalChar_equivariantKLPoly, map_zero,
    Pi.zero_apply]
  refine coeff_posetKLIA_eq_zero_of_le (strictMono_fixedFlatsRk M w)
    ((fixedFlats_bot_lt_top_iff M w).mpr hpos) ?_
  rwa [fixedFlats_rank_sub_bot M w]

/-- Constant term of `equivariantKLPoly W M` is the trivial representation `1`. -/
@[simp] theorem coeff_equivariantKLPoly_zero [Finite W] : (equivariantKLPoly W M).coeff 0 = 1 := by
  apply TauCeti.repRingCharacter_injective; ext w
  rw [← evalChar_apply, ← Polynomial.coeff_map, map_evalChar_equivariantKLPoly, map_one,
    Pi.one_apply]
  exact coeff_posetKLIA_zero (strictMono_fixedFlatsRk M w) bot_le

/-- `equivariantKLPoly W M` is nonzero for every finite group `W` and finite loopless `M`. -/
@[simp] theorem equivariantKLPoly_ne_zero [Finite W] : equivariantKLPoly W M ≠ 0 := fun h ↦ by
  have h0 := coeff_equivariantKLPoly_zero W M; rw [h, Polynomial.coeff_zero] at h0
  exact one_ne_zero h0.symm

/-- Strict half-rank `natDegree` bound `2 * natDegree (equivariantKLPoly W M) < M.rank` when
`0 < M.rank`. -/
theorem two_mul_natDegree_equivariantKLPoly_lt [Finite W] (hpos : 0 < M.rank) :
    2 * (equivariantKLPoly W M).natDegree < M.rank := by
  by_contra hle; push Not at hle; by_cases h0 : (equivariantKLPoly W M).natDegree = 0
  · rw [h0, mul_zero] at hle; omega
  · exact (Polynomial.leadingCoeff_ne_zero.mpr (equivariantKLPoly_ne_zero W M))
      (coeff_equivariantKLPoly_eq_zero_of_le W M hpos hle)

/-- `equivariantZPoly W M` is palindromic of degree `M.rank`. -/
theorem isPalindromicOfDeg_equivariantZPoly [Finite W] :
    IsPalindromicOfDeg M.rank (equivariantZPoly W M) := by
  rw [isPalindromicOfDeg_iff_polyRev]
  exact eq_of_map_evalChar fun w ↦ by
    rw [polyRev_map, map_evalChar_equivariantZPoly]
    have hpal := (isPalindromicOfDeg_iff_polyRev _ _).mp
      (zetaX_mul_posetKLIA_palindromic (strictMono_fixedFlatsRk M w)
        (bot_le : (⊥ : FixedFlats W M w) ≤ ⊤))
    rwa [← fixedFlats_rank_sub_bot M w]

/-- Top coefficient of `equivariantZPoly W M` at degree `M.rank` is `1`. -/
@[simp] theorem coeff_equivariantZPoly_rank [Finite W] :
    (equivariantZPoly W M).coeff M.rank = 1 := by
  classical
  rw [← Nat.sub_zero M.rank, ← (isPalindromicOfDeg_equivariantZPoly W M).2 0 (Nat.zero_le _)]
  apply TauCeti.repRingCharacter_injective; ext w
  rw [← evalChar_apply, ← Polynomial.coeff_map, map_evalChar_equivariantZPoly, map_one,
    Pi.one_apply, IncidenceAlgebra.mul_apply, Polynomial.finsetSum_coeff,
    ← Finset.insert_erase (Finset.left_mem_Icc.mpr (bot_le : (⊥ : FixedFlats W M w) ≤ ⊤)),
    Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_left, zetaX_apply le_rfl,
    Nat.sub_self, pow_zero, one_mul, coeff_posetKLIA_zero (strictMono_fixedFlatsRk M w) bot_le,
    Finset.sum_eq_zero (fun x hx ↦ ?_), add_zero]
  have hrk : 0 < fixedFlatsRk x - fixedFlatsRk (⊥ : FixedFlats W M w) := by
    have := strictMono_fixedFlatsRk M w (Finset.mem_Ioc.mp hx).1; omega
  rw [zetaX_apply (Finset.mem_Ioc.mp hx).1.le, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (Nat.not_le_of_gt hrk)

/-- Natural-number degree of `equivariantZPoly W M` equals `M.rank`. -/
@[simp] theorem natDegree_equivariantZPoly [Finite W] :
    (equivariantZPoly W M).natDegree = M.rank :=
  le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦
      (isPalindromicOfDeg_equivariantZPoly W M).1 _ hd)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_equivariantZPoly_rank]; exact one_ne_zero))

/-- Degree of `equivariantZPoly W M` equals `M.rank`. -/
@[simp] theorem degree_equivariantZPoly [Finite W] : (equivariantZPoly W M).degree = M.rank := by
  rw [Polynomial.degree_eq_natDegree (fun h ↦ by
    have := coeff_equivariantZPoly_rank W M; rw [h, Polynomial.coeff_zero] at this
    exact one_ne_zero this.symm), natDegree_equivariantZPoly]
end KLZBasic

private lemma equivariantZPoly_eq_kl_add_proper {W : Type*} [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
      (bot_lt_smul_iff (W := W) (M := M)))] :
    equivariantZPoly W M = equivariantKLPoly W M + polyOrbitIndSum W
      (polyRestrictSubMulAction
        (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
          (bot_lt_smul_iff (W := W) (M := M)))
        fun F : M.Flat ↦ Polynomial.X ^ M.rk (F : Set α) *
          equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α))) := by
  classical
  let _ : Fintype M.Flat := Fintype.ofFinite _
  have hf := isPolyConjEquivariant_equivariantZPoly_integrand W M
  rw [equivariantZPoly_def, polyOrbitIndSum_split_invariant (W := W) (ι := M.Flat)
    (bot_lt_smul_iff (W := W) (M := M)) hf, add_comm]
  refine congrArg₂ (· + ·) (eq_of_map_evalChar fun w ↦ ?_) (by congr!)
  rw [evalChar_polyOrbitIndSum_pred (fun g F ↦ not_congr (bot_lt_smul_iff g F)) hf w {⊥}
      (fun y ↦ by
        rw [Finset.mem_singleton, Subtype.ext_iff, bot_lt_iff_ne_bot, not_not]; exact Iff.rfl),
    Finset.sum_singleton]
  have hMbot : M ／ ((⊥ : M.Flat) : Set α) = M := by
    rw [Flat.coe_bot_of_loopless, _root_.Matroid.contract_empty]
  have hKLbot := equivariantKLPoly_map_of_flatOrderIso (MulAction.stabilizer W (⊥ : M.Flat)).subtype
    ({ toFun := fun G ↦ ⟨(G : Set α), by simpa [hMbot] using G.coe_isFlat⟩
       invFun := fun G ↦ ⟨(G : Set α), by simpa [hMbot] using G.coe_isFlat⟩
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } :
      (M ／ ((⊥ : M.Flat) : Set α)).Flat ≃o M.Flat) (fun _ _ ↦ rfl)
  change Polynomial.map (evalChar (MulAction.stabilizer W (⊥ : M.Flat))
      ⟨w, MulAction.mem_stabilizer_iff.mpr (Flat.smul_bot w)⟩)
      (Polynomial.X ^ M.rk ((⊥ : M.Flat) : Set α) *
        equivariantKLPoly (MulAction.stabilizer W (⊥ : M.Flat)) (M ／ ((⊥ : M.Flat) : Set α))) =
    Polynomial.map (evalChar W w) (equivariantKLPoly W M)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  conv_lhs => lhs; rw [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty, pow_zero]
  rw [one_mul, ← hKLbot, Polynomial.map_map, evalChar_comp_repRingRes]; rfl

/-- Local step uniqueness of `equivariantKLPoly`. -/
theorem eq_equivariantKLPoly_of_isPalindromicOfDeg {W : Type*} [Group W] [Fintype W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [Fintype (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
      (bot_lt_smul_iff (W := W) (M := M)))]
    (P₀ : Polynomial (TauCeti.repRing ℂ W))
    (h0 : M.rank = 0 → P₀ = 1)
    (hdeg : 0 < M.rank → ∀ d : ℕ, M.rank ≤ 2 * d → P₀.coeff d = 0)
    (hpal : IsPalindromicOfDeg M.rank (P₀ + polyOrbitIndSum W
      (polyRestrictSubMulAction
        (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
          (bot_lt_smul_iff (W := W) (M := M)))
        fun F : M.Flat ↦ Polynomial.X ^ M.rk (F : Set α) *
          equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α))))) :
    P₀ = equivariantKLPoly W M := by
  classical rcases Nat.eq_zero_or_pos M.rank with hr0 | hpos
  · rw [h0 hr0, equivariantKLPoly_of_rank_eq_zero W M hr0]
  · have hZ := isPalindromicOfDeg_equivariantZPoly W M
    rw [equivariantZPoly_eq_kl_add_proper M] at hZ
    have hdiff := hpal.sub hZ; rw [add_sub_add_right_eq_sub] at hdiff
    exact sub_eq_zero.mp (eq_zero_of_isPalindromicOfDeg_of_coeff_eq_zero_of_le hdiff fun d hd ↦ by
      rw [Polynomial.coeff_sub, hdeg hpos d hd, coeff_equivariantKLPoly_eq_zero_of_le W M hpos hd,
        sub_zero])

/-- Global existence and uniqueness of `equivariantKLPoly` and `equivariantZPoly`
(Ferroni–Matherne–Vecchi), invariant under group isomorphisms. -/
theorem existsUnique_equivariantKLPoly_and_ZPoly {α : Type u₂} :
    ∃! PZ : ∀ {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α] [M.Finite]
        [M.Loopless] [Equivariant W M],
        Polynomial (TauCeti.repRing ℂ W) × Polynomial (TauCeti.repRing ℂ W),
      (∀ {H W : Type u₁} [Group H] [Finite H] [Group W] [Finite W] (φ : H ≃* W)
          (M : _root_.Matroid α) [MulAction H α] [MulAction W α] [M.Finite] [M.Loopless]
          [Equivariant H M] [Equivariant W M],
          (∀ (h : H) (a : α), h • a = φ h • a) →
          (PZ (W := H) M).1 =
            Polynomial.map (TauCeti.repRingRes ℂ φ.toMonoidHom) (PZ (W := W) M).1) ∧
      ∀ {W : Type u₁} [Group W] [Fintype W] (M : _root_.Matroid α) [MulAction W α] [M.Finite]
          [M.Loopless] [Equivariant W M],
        (M.rank = 0 → PZ (W := W) M = (1, 1)) ∧
        (0 < M.rank → ∀ d : ℕ, M.rank ≤ 2 * d → (PZ (W := W) M).1.coeff d = 0) ∧
        (∀ [Fintype M.Flat],
        (PZ (W := W) M).2 = polyOrbitIndSum W (fun F : M.Flat ↦
          Polynomial.X ^ M.rk (F : Set α) *
            (PZ (W := MulAction.stabilizer W F) (M ／ (F : Set α))).1)) ∧
        IsPalindromicOfDeg M.rank (PZ (W := W) M).2 ∧
        (PZ (W := W) M).2.natDegree = M.rank := by
  refine ⟨fun {W} _ _ M _ _ _ _ ↦ (equivariantKLPoly W M, equivariantZPoly W M),
    ⟨fun {H W} _ _ _ _ φ M _ _ _ _ _ _ hsmul ↦ by
        refine (equivariantKLPoly_map_of_flatOrderIso φ.toMonoidHom (OrderIso.refl M.Flat)
          fun h F ↦ SetLike.coe_injective <| Set.ext fun a ↦ ?_).symm
        change a ∈ (h • F : M.Flat) ↔ a ∈ (φ h • F : M.Flat)
        rw [Flat.mem_smul_iff, Flat.mem_smul_iff, show h⁻¹ • a = (φ h)⁻¹ • a by
          rw [eq_inv_smul_iff, ← hsmul, smul_inv_smul]],
     fun {W} _ _ M _ _ _ _ ↦ ⟨fun h0 ↦ Prod.ext (equivariantKLPoly_of_rank_eq_zero W M h0)
      (equivariantZPoly_of_rank_eq_zero W M h0),
      fun hpos _ hd ↦ coeff_equivariantKLPoly_eq_zero_of_le W M hpos hd,
      by intro _; exact equivariantZPoly_def W M, isPalindromicOfDeg_equivariantZPoly W M,
      natDegree_equivariantZPoly W M⟩⟩, ?_⟩
  rintro PZ ⟨hiso, hPZ⟩
  have hcong : ∀ {H : Type u₁} [Group H] [Finite H] {M₁ M₂ : _root_.Matroid α} [MulAction H α]
      [M₁.Finite] [M₁.Loopless] [Equivariant H M₁] [M₂.Finite] [M₂.Loopless] [Equivariant H M₂],
      M₁ = M₂ → (PZ (W := H) M₁).1 = (PZ (W := H) M₂).1 := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl; rfl
  have huniq : ∀ (n : ℕ) {W : Type u₁} [Group W] [Finite W] (M : _root_.Matroid α) [MulAction W α]
      [M.Finite] [M.Loopless] [Equivariant W M], M.rank ≤ n →
      PZ (W := W) M = (equivariantKLPoly W M, equivariantZPoly W M) := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W _ _ M _ _ _ _ _
      classical
      let _ : Fintype W := Fintype.ofFinite _; let _ : Fintype M.Flat := Fintype.ofFinite _
      let _ := Fintype.ofFinite (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
        (bot_lt_smul_iff (W := W) (M := M)))
      let _ : Fintype (MulAction.orbitRel.Quotient W M.Flat) := Fintype.ofFinite _
      let q0 : MulAction.orbitRel.Quotient W M.Flat := Quotient.mk _ (⊥ : M.Flat)
      have hq0_out : q0.out = ⊥ := by
        obtain ⟨_, hw⟩ := Quotient.exact (Quotient.out_eq' q0); simpa [Flat.smul_bot] using hw.symm
      have hstab : MulAction.stabilizer W q0.out = ⊤ := by
        rw [hq0_out]; ext; simp
      have hMbot : M ／ (q0.out : Set α) = M := by
        rw [hq0_out, Flat.coe_bot_of_loopless, _root_.Matroid.contract_empty]
      have hrk0 : M.rk (q0.out : Set α) = 0 := by
        rw [hq0_out, Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty]
      let eTop : MulAction.stabilizer W q0.out ≃* W :=
        (MulEquiv.subgroupCongr hstab).trans Subgroup.topEquiv
      have hbot_ind (P : Polynomial (TauCeti.repRing ℂ W)) :
          polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q0.out))
            (Polynomial.X ^ M.rk (q0.out : Set α) *
              Polynomial.map (TauCeti.repRingRes ℂ eTop.toMonoidHom) P) = P := by
        rw [hrk0, pow_zero, one_mul]; ext d
        rw [coeff_polyMapAddHom, Polynomial.coeff_map]
        exact repRingInd_eq_of_eq_top hstab eTop (fun _ ↦ rfl) (P.coeff d)
      have hsub_ih : ∀ (F : M.Flat), ⊥ < F →
          (PZ (W := MulAction.stabilizer W F) (M ／ (F : Set α))).1 =
            equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α)) := fun F hF ↦ by
        have hpos : 0 < M.rk (F : Set α) := by
          have := grade_strictMono (𝕆 := ℕ) hF
          simpa [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty] using this
        have := contract_flat_rank M F; have := M.rk_le_rank F
        exact congrArg Prod.fst (ih (M ／ (F : Set α)).rank (by omega) _ le_rfl)
      have hbot_PZ : polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q0.out))
          (Polynomial.X ^ M.rk (q0.out : Set α) *
            (PZ (W := MulAction.stabilizer W q0.out) (M ／ (q0.out : Set α))).1) =
          (PZ (W := W) M).1 := by
        have : Equivariant (MulAction.stabilizer W q0.out) M :=
          Equivariant.compHom M (MulAction.stabilizer W q0.out).subtype
        rw [hcong hMbot, hiso eTop M (fun _ _ ↦ rfl)]; exact hbot_ind (PZ (W := W) M).1
      have hbot_KL : polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q0.out))
          (Polynomial.X ^ M.rk (q0.out : Set α) *
            equivariantKLPoly (MulAction.stabilizer W q0.out) (M ／ (q0.out : Set α))) =
          equivariantKLPoly W M := by
        have : Equivariant (MulAction.stabilizer W q0.out) M :=
          Equivariant.compHom M (MulAction.stabilizer W q0.out).subtype
        rw [(equivariantKLPoly_map_of_flatOrderIso eTop.toMonoidHom
          ({ toFun := fun G ↦ ⟨(G : Set α), by simpa [hMbot] using G.coe_isFlat⟩
             invFun := fun G ↦ ⟨(G : Set α), by simpa [hMbot] using G.coe_isFlat⟩
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } :
            (M ／ (q0.out : Set α)).Flat ≃o M.Flat) (fun _ _ ↦ rfl)).symm]
        exact hbot_ind (equivariantKLPoly W M)
      have htail : (∑ q ∈ Finset.univ.erase q0,
          polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q.out))
            (Polynomial.X ^ M.rk (q.out : Set α) *
              (PZ (W := MulAction.stabilizer W q.out) (M ／ (q.out : Set α))).1)) =
          equivariantZPoly W M - equivariantKLPoly W M := by
        have hsum_eq : (∑ q ∈ Finset.univ.erase q0,
            polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q.out))
              (Polynomial.X ^ M.rk (q.out : Set α) *
                (PZ (W := MulAction.stabilizer W q.out) (M ／ (q.out : Set α))).1)) =
            ∑ q ∈ Finset.univ.erase q0,
              polyMapAddHom (TauCeti.repRingInd ℂ (MulAction.stabilizer W q.out))
                (Polynomial.X ^ M.rk (q.out : Set α) *
                  equivariantKLPoly (MulAction.stabilizer W q.out) (M ／ (q.out : Set α))) :=
          Finset.sum_congr rfl fun q hq ↦ by
            have hne : q.out ≠ ⊥ := fun hb ↦ (Finset.mem_erase.mp hq).1 <| by
              rw [← Quotient.out_eq' q, hb]
            rw [hsub_ih q.out (bot_lt_iff_ne_bot.mpr hne)]
        rw [hsum_eq, equivariantZPoly_def, polyOrbitIndSum_def,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q0), hbot_KL, add_sub_cancel_left]
      have hPZ2 : (PZ (W := W) M).2 =
          (PZ (W := W) M).1 + (equivariantZPoly W M - equivariantKLPoly W M) := by
        rw [(hPZ M).2.2.1, polyOrbitIndSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q0),
          hbot_PZ, htail]
      have hP : (PZ (W := W) M).1 = equivariantKLPoly W M := by
        refine eq_equivariantKLPoly_of_isPalindromicOfDeg M (PZ (W := W) M).1
          (fun h0 ↦ congrArg Prod.fst ((hPZ M).1 h0)) (hPZ M).2.1 ?_
        have hsub : equivariantZPoly W M - equivariantKLPoly W M = polyOrbitIndSum W
            (polyRestrictSubMulAction
              (invariantSubMulAction (W := W) (fun F : M.Flat ↦ ⊥ < F)
                (bot_lt_smul_iff (W := W) (M := M)))
              fun F : M.Flat ↦ Polynomial.X ^ M.rk (F : Set α) *
                equivariantKLPoly (MulAction.stabilizer W F) (M ／ (F : Set α))) := by
          rw [equivariantZPoly_eq_kl_add_proper M, add_sub_cancel_left]
        rw [← hsub, ← hPZ2]; exact (hPZ M).2.2.2.1
      exact Prod.ext hP (by rw [hPZ2, hP, add_sub_cancel])
  funext W _ _ M _ _ _ _; exact huniq M.rank M le_rfl
end EquivariantKLAndZ

section InvarianceAndBooleanKL
/-- Functorial pullback and flat-lattice isomorphism invariance for `equivariantZPoly`. -/
theorem equivariantZPoly_map_of_flatOrderIso {H W : Type*} [Group H] [Finite H] [Group W]
    [Finite W] {α β : Type*} {N : _root_.Matroid β} {M : _root_.Matroid α} [MulAction H β]
    [MulAction W α] [N.Finite] [N.Loopless] [Equivariant H N] [M.Finite] [M.Loopless]
    [Equivariant W M] (φ : H →* W) (e : N.Flat ≃o M.Flat)
    (he : ∀ (h : H) (F : N.Flat), e (h • F) = φ h • e F) :
    Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantZPoly W M) = equivariantZPoly H N := by
  classical
  ext d; apply TauCeti.repRingCharacter_injective; ext h
  rw [Polynomial.coeff_map, TauCeti.repRingCharacter_repRingRes_apply, ← evalChar_apply,
    ← Polynomial.coeff_map, map_evalChar_equivariantZPoly, ← evalChar_apply,
    ← Polynomial.coeff_map, map_evalChar_equivariantZPoly, IncidenceAlgebra.mul_apply,
    IncidenceAlgebra.mul_apply, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  let e' := fixedFlatsOrderIso φ e he h
  refine (Finset.sum_bij (fun y _ ↦ e' y) (fun _ _ ↦ Finset.mem_Icc.mpr ⟨bot_le, le_top⟩)
    (fun _ _ _ _ h ↦ e'.injective h)
    (fun z _ ↦ ⟨e'.symm z, Finset.mem_Icc.mpr ⟨bot_le, le_top⟩, e'.apply_symm_apply z⟩)
    fun y _ ↦ ?_).symm
  have hP := posetKLIA_orderEmb_convex e'.toOrderEmbedding (fixedFlatsOrderIso_convex φ e he h)
    (strictMono_fixedFlatsRk N h) (strictMono_fixedFlatsRk M (φ h))
    (fixedFlatsOrderIso_rk φ e he h) _ (a := y) (b := ⊤) le_rfl
  simp only [OrderIso.coe_toOrderEmbedding, e'.map_top] at hP
  rw [zetaX_apply bot_le, zetaX_apply bot_le, ← e'.map_bot,
    fixedFlatsOrderIso_rk φ e he h bot_le, hP]

/-- Pullback of `equivariantKLPoly` along a group homomorphism `φ : H →* W`. -/
theorem equivariantKLPoly_compHom {H W : Type*} [Group H] [Finite H] [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (φ : H →* W) :
    let _ : MulAction H α := MulAction.compHom α φ
    have _ : Equivariant H M := Equivariant.compHom M φ
    equivariantKLPoly H M = Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantKLPoly W M) :=
  let _ : MulAction H α := MulAction.compHom α φ
  have _ : Equivariant H M := Equivariant.compHom M φ
  (equivariantKLPoly_map_of_flatOrderIso φ (OrderIso.refl M.Flat) (fun _ _ ↦ rfl)).symm

/-- Pullback of `equivariantZPoly` along a group homomorphism `φ : H →* W`. -/
theorem equivariantZPoly_compHom {H W : Type*} [Group H] [Finite H] [Group W] [Finite W]
    {α : Type*} (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    (φ : H →* W) :
    let _ : MulAction H α := MulAction.compHom α φ
    have _ : Equivariant H M := Equivariant.compHom M φ
    equivariantZPoly H M = Polynomial.map (TauCeti.repRingRes ℂ φ) (equivariantZPoly W M) :=
  let _ : MulAction H α := MulAction.compHom α φ
  have _ : Equivariant H M := Equivariant.compHom M φ
  (equivariantZPoly_map_of_flatOrderIso φ (OrderIso.refl M.Flat) (fun _ _ ↦ rfl)).symm

/-- Equivariant flat-lattice isomorphism invariance of `equivariantKLPoly`. -/
theorem equivariantKLPoly_eq_of_flatOrderIso (W : Type*) [Group W] [Finite W] {α β : Type*}
    {M : _root_.Matroid α} {N : _root_.Matroid β} [MulAction W α] [MulAction W β] [M.Finite]
    [M.Loopless] [Equivariant W M] [N.Finite] [N.Loopless] [Equivariant W N] (e : M.Flat ≃o N.Flat)
    (he : ∀ (w : W) (F : M.Flat), e (w • F) = w • e F) :
    equivariantKLPoly W M = equivariantKLPoly W N := by
  simpa using (equivariantKLPoly_map_of_flatOrderIso (MonoidHom.id W) e he).symm

/-- Equivariant flat-lattice isomorphism invariance of `equivariantZPoly`. -/
theorem equivariantZPoly_eq_of_flatOrderIso (W : Type*) [Group W] [Finite W] {α β : Type*}
    {M : _root_.Matroid α} {N : _root_.Matroid β} [MulAction W α] [MulAction W β] [M.Finite]
    [M.Loopless] [Equivariant W M] [N.Finite] [N.Loopless] [Equivariant W N] (e : M.Flat ≃o N.Flat)
    (he : ∀ (w : W) (F : M.Flat), e (w • F) = w • e F) :
    equivariantZPoly W M = equivariantZPoly W N := by
  simpa using (equivariantZPoly_map_of_flatOrderIso (MonoidHom.id W) e he).symm

/-- If the `H`-factor of `H × K` fixes every flat of `M`, `equivariantKLPoly (H × K) M`
inflates `equivariantKLPoly K M` along `MonoidHom.snd H K`. -/
theorem equivariantKLPoly_prod_of_trivial_fst (H K : Type*) [Group H] [Finite H] [Group K]
    [Finite K] {α : Type*} (M : _root_.Matroid α) [MulAction (H × K) α] [M.Finite] [M.Loopless]
    [Equivariant (H × K) M] (htriv : ∀ (h : H) (F : M.Flat), (h, (1 : K)) • F = F) :
    let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
    have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
    equivariantKLPoly (H × K) M =
      Polynomial.map (TauCeti.repRingRes ℂ (MonoidHom.snd H K)) (equivariantKLPoly K M) := by
  let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
  have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
  refine (equivariantKLPoly_map_of_flatOrderIso (MonoidHom.snd H K)
    (OrderIso.refl M.Flat) fun ⟨h, k⟩ F ↦ ?_).symm
  refine SetLike.coe_injective ?_; change ((h, k) • (F : Set α)) = ((1 : H), k) • (F : Set α)
  rw [show (h, k) = ((1 : H), k) * (h, (1 : K)) by ext <;> simp, mul_smul]
  congr 1; exact congrArg SetLike.coe (htriv h F)

/-- If the `H`-factor of `H × K` fixes every flat of `M`, `equivariantZPoly (H × K) M`
inflates `equivariantZPoly K M` along `MonoidHom.snd H K`. -/
theorem equivariantZPoly_prod_of_trivial_fst (H K : Type*) [Group H] [Finite H] [Group K]
    [Finite K] {α : Type*} (M : _root_.Matroid α) [MulAction (H × K) α] [M.Finite] [M.Loopless]
    [Equivariant (H × K) M] (htriv : ∀ (h : H) (F : M.Flat), (h, (1 : K)) • F = F) :
    let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
    have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
    equivariantZPoly (H × K) M =
      Polynomial.map (TauCeti.repRingRes ℂ (MonoidHom.snd H K)) (equivariantZPoly K M) := by
  let _ : MulAction K α := MulAction.compHom α (MonoidHom.inr H K)
  have _ : Equivariant K M := Equivariant.compHom M (MonoidHom.inr H K)
  refine (equivariantZPoly_map_of_flatOrderIso (MonoidHom.snd H K)
    (OrderIso.refl M.Flat) fun ⟨h, k⟩ F ↦ ?_).symm
  refine SetLike.coe_injective ?_; change ((h, k) • (F : Set α)) = ((1 : H), k) • (F : Set α)
  rw [show (h, k) = ((1 : H), k) * (h, (1 : K)) by ext <;> simp, mul_smul]
  congr 1; exact congrArg SetLike.coe (htriv h F)

private noncomputable def booleanContractOrderIso {L : Type*} [DistribLattice L] [BoundedOrder L]
    [ComplementedLattice L] (a : L) :
    Set.Ici a ≃o Set.Iic (Classical.choose (exists_isCompl a)) :=
  have ha := Classical.choose_spec (exists_isCompl a)
  { toFun := fun k ↦ ⟨k.1 ⊓ Classical.choose (exists_isCompl a), inf_le_right⟩
    invFun := fun h ↦ ⟨a ⊔ h.1, le_sup_left⟩
    left_inv := fun k ↦ Subtype.ext <| by
      change a ⊔ (k.1 ⊓ Classical.choose (exists_isCompl a)) = k.1
      rw [sup_inf_left, ha.sup_eq_top, inf_top_eq, sup_of_le_right k.2]
    right_inv := fun h ↦ Subtype.ext <| by
      change (a ⊔ h.1) ⊓ Classical.choose (exists_isCompl a) = h.1
      rw [inf_sup_right, ha.inf_eq_bot, bot_sup_eq, inf_of_le_left h.2]
    map_rel_iff' := fun {k₁ k₂} ↦ ⟨fun h ↦ by
      have h' := sup_le_sup_left (show k₁.1 ⊓ _ ≤ k₂.1 ⊓ _ from h) a
      rwa [sup_inf_left, ha.sup_eq_top, inf_top_eq, sup_of_le_right k₁.2,
        sup_inf_left, ha.sup_eq_top, inf_top_eq, sup_of_le_right k₂.2] at h',
      fun h ↦ inf_le_inf_right _ h⟩ }

/-- If `M.Flat` is complemented and distributive (`(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`), then
`equivariantKLPoly W M = 1`. -/
theorem equivariantKLPoly_eq_one_of_isBoolean (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [ComplementedLattice M.Flat]
    (hdistrib : ∀ x y z : M.Flat, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z) :
    equivariantKLPoly W M = 1 := by
  classical
  have haux : ∀ (n : ℕ) {G : Type _} [Group G] [Finite G] (N : _root_.Matroid α) [MulAction G α]
      [N.Finite] [N.Loopless] [Equivariant G N] [ComplementedLattice N.Flat],
      (∀ x y z : N.Flat, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z) → N.rank ≤ n →
      equivariantKLPoly G N = 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G _ _ N _ _ _ _ _ hdistN hNn
      rcases Nat.eq_zero_or_pos N.rank with h0 | hpos
      · exact equivariantKLPoly_of_rank_eq_zero G N h0
      · let dN : DistribLattice N.Flat := { le_sup_inf := hdistN }
        have h_inf_sup : ∀ a b c : N.Flat, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
          @inf_sup_left N.Flat dN
        have hcompl_uniq : ∀ x y₁ y₂ : N.Flat, IsCompl x y₁ → IsCompl x y₂ → y₁ = y₂ :=
          fun x y₁ y₂ h₁ h₂ ↦ le_antisymm
            (calc y₁ = y₁ ⊓ ⊤ := (inf_top_eq y₁).symm
              _ = y₁ ⊓ (x ⊔ y₂) := by rw [h₂.sup_eq_top]
              _ = (y₁ ⊓ x) ⊔ (y₁ ⊓ y₂) := h_inf_sup y₁ x y₂
              _ = ⊥ ⊔ (y₁ ⊓ y₂) := by rw [inf_comm y₁ x, h₁.inf_eq_bot]
              _ = y₁ ⊓ y₂ := bot_sup_eq _
              _ ≤ y₂ := inf_le_right)
            (calc y₂ = y₂ ⊓ ⊤ := (inf_top_eq y₂).symm
              _ = y₂ ⊓ (x ⊔ y₁) := by rw [h₁.sup_eq_top]
              _ = (y₂ ⊓ x) ⊔ (y₂ ⊓ y₁) := h_inf_sup y₂ x y₁
              _ = ⊥ ⊔ (y₂ ⊓ y₁) := by rw [inf_comm y₂ x, h₂.inf_eq_bot]
              _ = y₂ ⊓ y₁ := bot_sup_eq _
              _ ≤ y₁ := inf_le_right)
        let complF (F : N.Flat) : N.Flat := Classical.choose (exists_isCompl F)
        have hcomplF : ∀ F, IsCompl F (complF F) := fun F ↦ Classical.choose_spec (exists_isCompl F)
        have hcompl_invol : ∀ F, complF (complF F) = F := fun F ↦
          hcompl_uniq (complF F) (complF (complF F)) F (hcomplF _) (hcomplF F).symm
        have hcompl_smul : ∀ (g : G) (F : N.Flat), g • complF F = complF (g • F) := fun g F ↦ by
          refine hcompl_uniq (g • F) (g • complF F) (complF (g • F)) ⟨?_, ?_⟩ (hcomplF _)
          · rw [disjoint_iff, ← Flat.smul_inf, (hcomplF F).inf_eq_bot, Flat.smul_bot]
          · rw [codisjoint_iff, ← Flat.smul_sup, (hcomplF F).sup_eq_top, Flat.smul_top]
        have hcompl_rk : ∀ F, N.rk (complF F : Set α) = N.rank - N.rk (F : Set α) := fun F ↦ by
          let eCF := ((flatContractOrderIsoIci N F).trans
            (@booleanContractOrderIso N.Flat dN inferInstance _ F)).trans
            (flatRestrictOrderIsoIic N (complF F)).symm
          have hr := Flat.rk_map_of_orderIso eCF (⊤ : (N ／ (F : Set α)).Flat)
          rw [eCF.map_top, _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground,
            _root_.Matroid.Flat.coe_top, _root_.Matroid.rk_ground,
              contract_flat_rank,
            restrict_flat_rank] at hr
          exact hr
        have hcompl_eq_bot : ∀ F, complF F = ⊥ ↔ F = ⊤ := fun F ↦
          ⟨fun h ↦ by
            have := hcompl_invol F
            rw [h, ← hcompl_uniq ⊥ ⊤ (complF ⊥) isCompl_bot_top (hcomplF ⊥)] at this
            exact this.symm,
           fun h ↦ by subst h; exact hcompl_uniq ⊤ (complF ⊤) ⊥ (hcomplF ⊤) isCompl_top_bot⟩
        have hcompl_eq_top : ∀ F, complF F = ⊤ ↔ F = ⊥ := fun F ↦ by
          rw [← hcompl_eq_bot (complF F), hcompl_invol]
        refine eq_of_map_evalChar fun w ↦ ?_
        rw [map_evalChar_equivariantKLPoly, Polynomial.map_one, ← sub_eq_zero]
        refine eq_zero_of_isPalindromicOfDeg_of_coeff_eq_zero_of_le (r := N.rank) ?_ fun d hd ↦ ?_
        · have hpalZ : IsPalindromicOfDeg N.rank
              ((zetaX (fixedFlatsRk (W := G) (M := N) (w := w)) *
                posetKLIA (strictMono_fixedFlatsRk N w)) ⊥ ⊤) := by
            have h := zetaX_mul_posetKLIA_palindromic (strictMono_fixedFlatsRk N w)
              (bot_le : (⊥ : FixedFlats G N w) ≤ ⊤)
            rwa [fixedFlats_rank_sub_bot N w] at h
          have hlt_bt : (⊥ : FixedFlats G N w) < ⊤ := (fixedFlats_bot_lt_top_iff N w).mpr hpos
          have htop_mem : (⊤ : FixedFlats G N w) ∈ Finset.Ioc ⊥ ⊤ :=
            Finset.mem_Ioc.mpr ⟨hlt_bt, le_rfl⟩
          have hZ_split : (zetaX (fixedFlatsRk (W := G) (M := N) (w := w)) *
              posetKLIA (strictMono_fixedFlatsRk N w)) ⊥ ⊤ =
              posetKLIA (strictMono_fixedFlatsRk N w) ⊥ ⊤ + Polynomial.X ^ N.rank +
              ∑ y ∈ (Finset.Ioc (⊥ : FixedFlats G N w) ⊤).erase ⊤,
                (Polynomial.X ^ N.rk (y.1 : Set α) : Polynomial ℂ) := by
            have hIoc_split : Finset.Ioc (⊥ : FixedFlats G N w) ⊤ =
                insert ⊤ ((Finset.Ioc (⊥ : FixedFlats G N w) ⊤).erase ⊤) :=
              (Finset.insert_erase htop_mem).symm
            rw [IncidenceAlgebra.mul_apply,
              ← Finset.insert_erase (Finset.left_mem_Icc.mpr hlt_bt.le),
              Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_left, zetaX_apply le_rfl,
              Nat.sub_self, pow_zero, one_mul]
            conv_lhs =>
              rw [hIoc_split, Finset.sum_insert (Finset.notMem_erase _ _), zetaX_apply hlt_bt.le,
                fixedFlats_rank_sub_bot N w, posetKLIA_self, mul_one]
            rw [add_comm (Polynomial.X ^ N.rank), ← add_assoc, add_right_comm]
            congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
            obtain ⟨_, hy_ioc⟩ := Finset.mem_erase.mp hy
            have hy_bot : ⊥ < y.1 := (Finset.mem_Ioc.mp hy_ioc).1
            have hy_pos : 0 < N.rk (y.1 : Set α) := by
              have := grade_strictMono (𝕆 := ℕ) hy_bot
              simpa [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty] using this
            let eC := flatContractOrderIsoIci N y.1
            have hcompC : ComplementedLattice (N ／ (y.1 : Set α)).Flat := ⟨fun a ↦ by
              obtain ⟨c, hc⟩ := exists_isCompl (eC a).1
              refine ⟨eC.symm ⟨y.1 ⊔ c, Set.mem_Ici.mpr le_sup_left⟩, ⟨?_, ?_⟩⟩
              · rw [disjoint_iff, ← eC.injective.eq_iff, eC.map_inf, eC.apply_symm_apply,
                  eC.map_bot]; apply Subtype.ext
                change (eC a).1 ⊓ (y.1 ⊔ c) = y.1
                rw [h_inf_sup, inf_of_le_right (eC a).2, hc.inf_eq_bot, sup_bot_eq]
              · rw [codisjoint_iff, ← eC.injective.eq_iff, eC.map_sup, eC.apply_symm_apply,
                  eC.map_top]; apply Subtype.ext
                change (eC a).1 ⊔ (y.1 ⊔ c) = ⊤
                rw [← sup_assoc, show (eC a).1 ⊔ y.1 = (eC a).1 from sup_of_le_left (eC a).2,
                  hc.sup_eq_top]⟩
            have hih_y : equivariantKLPoly (MulAction.stabilizer G y.1) (N ／ (y.1 : Set α)) = 1 :=
              ih (N ／ (y.1 : Set α)).rank (by rw [contract_flat_rank]; omega)
                (N ／ (y.1 : Set α)) (fun a b c ↦ by
                  rw [← eC.map_rel_iff, eC.map_inf, eC.map_sup, eC.map_sup, eC.map_sup, eC.map_inf]
                  exact hdistN (eC a).1 (eC b).1 (eC c).1) le_rfl
            have hP_y : posetKLIA (strictMono_fixedFlatsRk N w) y ⊤ = 1 := by
              rw [← fixedFlatsContractEmb_bot N y, ← fixedFlatsContractEmb_top N y,
                posetKLIA_orderEmb_convex (fixedFlatsContractEmb N y)
                  (fixedFlatsContractEmb_convex N y)
                  (strictMono_fixedFlatsRk (N ／ (y.1 : Set α))
                    (w := (⟨w, MulAction.mem_stabilizer_iff.mpr y.2⟩ :
                      MulAction.stabilizer G y.1)))
                  (strictMono_fixedFlatsRk N w)
                  (fun {u v} _ ↦ fixedFlatsContractEmb_rk_sub N y) _ le_rfl,
                ← map_evalChar_equivariantKLPoly, hih_y, Polynomial.map_one]
            have hrk_y :
                fixedFlatsRk y - fixedFlatsRk (⊥ : FixedFlats G N w) = N.rk (y.1 : Set α) := by
              change N.rk (y.1 : Set α) - N.rk ((⊥ : N.Flat) : Set α) = _
              rw [Flat.coe_bot_of_loopless, _root_.Matroid.rk_empty, Nat.sub_zero]
            rw [zetaX_apply (Finset.mem_Ioc.mp hy_ioc).1.le, hrk_y, hP_y, mul_one]
          have hpal_mid : IsPalindromicOfDeg N.rank
              (∑ y ∈ (Finset.Ioc (⊥ : FixedFlats G N w) ⊤).erase ⊤,
                (Polynomial.X ^ N.rk (y.1 : Set α) : Polynomial ℂ)) := by
            rw [isPalindromicOfDeg_iff_polyRev, polyRev_sum]
            refine Finset.sum_bij (fun y _ ↦ ⟨complF y.1, by rw [hcompl_smul, y.2]⟩)
              (fun y hy ↦ by
                obtain ⟨hy_ne, hy_ioc⟩ := Finset.mem_erase.mp hy
                refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_Ioc.mp hy_ioc).1.ne'
                    (Subtype.ext ((hcompl_eq_top y.1).mp (congrArg Subtype.val h))),
                  Finset.mem_Ioc.mpr ⟨bot_lt_iff_ne_bot.mpr
                    (fun hbot ↦ hy_ne
                      (Subtype.ext ((hcompl_eq_bot y.1).mp (congrArg Subtype.val hbot)))),
                    le_top⟩⟩)
              (fun y₁ _ y₂ _ h ↦ Subtype.ext <| by
                simpa [hcompl_invol] using congrArg (fun z : FixedFlats G N w ↦ complF z.1) h)
              (fun z hz ↦ by
                obtain ⟨hz_ne, hz_ioc⟩ := Finset.mem_erase.mp hz
                refine ⟨⟨complF z.1, by rw [hcompl_smul, z.2]⟩,
                  Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_Ioc.mp hz_ioc).1.ne'
                      (Subtype.ext ((hcompl_eq_top z.1).mp (congrArg Subtype.val h))),
                    Finset.mem_Ioc.mpr ⟨bot_lt_iff_ne_bot.mpr
                      (fun hbot ↦ hz_ne
                        (Subtype.ext ((hcompl_eq_bot z.1).mp (congrArg Subtype.val hbot)))),
                      le_top⟩⟩,
                  Subtype.ext (hcompl_invol z.1)⟩)
              fun y _ ↦ by rw [polyRev_X_pow (N.rk_le_rank y.1), hcompl_rk]
          have h1X : IsPalindromicOfDeg N.rank (1 + Polynomial.X ^ N.rank : Polynomial ℂ) := by
            rw [isPalindromicOfDeg_iff_polyRev, polyRev_add, ← Polynomial.C_1, polyRev_C,
              polyRev_X_pow le_rfl, Nat.sub_self, pow_zero, Polynomial.C_1,
              ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul, add_comm]
          have hsub : posetKLIA (strictMono_fixedFlatsRk N w) ⊥ ⊤ - 1 =
              (zetaX (fixedFlatsRk (W := G) (M := N) (w := w)) *
                posetKLIA (strictMono_fixedFlatsRk N w)) ⊥ ⊤ -
              ((1 + Polynomial.X ^ N.rank) +
                ∑ y ∈ (Finset.Ioc (⊥ : FixedFlats G N w) ⊤).erase ⊤,
                  (Polynomial.X ^ N.rk (y.1 : Set α) : Polynomial ℂ)) := by
            rw [hZ_split]; ring
          rw [hsub]; exact hpalZ.sub (h1X.add hpal_mid)
        · rw [Polynomial.coeff_sub, Polynomial.coeff_one]
          rcases eq_or_ne d 0 with rfl | hd0
          · rw [coeff_posetKLIA_zero (strictMono_fixedFlatsRk N w) bot_le, ite_eq_left rfl,
              sub_self]
          · have hlt_bt : (⊥ : FixedFlats G N w) < ⊤ := (fixedFlats_bot_lt_top_iff N w).mpr hpos
            rw [coeff_posetKLIA_eq_zero_of_le (strictMono_fixedFlatsRk N w) hlt_bt
              (by rwa [fixedFlats_rank_sub_bot]), ite_eq_right hd0, sub_zero]
  exact haux M.rank M hdistrib le_rfl

/-- If `M.Flat` is a Boolean lattice (`DistribLattice` + `ComplementedLattice` compatible with
`M.Flat`'s lattice structure), then `equivariantKLPoly W M = 1`. -/
theorem equivariantKLPoly_eq_one_of_boolean (W : Type*) [Group W] [Finite W] {α : Type*}
    (M : _root_.Matroid α) [MulAction W α] [M.Finite] [M.Loopless] [Equivariant W M]
    [ComplementedLattice M.Flat] [instD : DistribLattice M.Flat]
    (hd : instD.toLattice = _root_.Matroid.Flat.instCompleteLattice.toLattice := by rfl) :
    equivariantKLPoly W M = 1 := by
  refine equivariantKLPoly_eq_one_of_isBoolean W M ?_
  have h_eq := congrArg (fun (L : Lattice M.Flat) ↦ ∀ x y z : M.Flat,
    @LE.le _ L.toLE (@Min.min _ L.toMin (@Max.max _ L.toMax x y) (@Max.max _ L.toMax x z))
      (@Max.max _ L.toMax x (@Min.min _ L.toMin y z))) hd
  exact h_eq.mp fun x y z ↦ @le_sup_inf _ instD x y z

/-- `_root_.Matroid.freeOn E`'s flat lattice is distributive. -/
scoped instance Flat.instDistribLatticeFreeOn {α : Type*} (E : Set α) :
    DistribLattice (_root_.Matroid.freeOn E).Flat :=
  DistribLattice.ofInfSupLe fun F₁ F₂ F₃ ↦ by
    have hsup : ∀ A B : (_root_.Matroid.freeOn E).Flat,
        ((A ⊔ B : (_root_.Matroid.freeOn E).Flat) : Set α) = (A : Set α) ∪ (B : Set α) :=
      fun A B ↦ by
        rw [_root_.Matroid.Flat.coe_sup, _root_.Matroid.freeOn_closure_eq,
          Set.union_inter_distrib_right,
          Set.inter_eq_self_of_subset_left (show (A : Set α) ⊆ E from A.subset_ground),
          Set.inter_eq_self_of_subset_left (show (B : Set α) ⊆ E from B.subset_ground)]
    change ((F₁ ⊓ (F₂ ⊔ F₃) : (_root_.Matroid.freeOn E).Flat) : Set α) ⊆
      (((F₁ ⊓ F₂) ⊔ (F₁ ⊓ F₃) : (_root_.Matroid.freeOn E).Flat) : Set α)
    rw [_root_.Matroid.Flat.coe_inf, hsup, hsup, _root_.Matroid.Flat.coe_inf,
      _root_.Matroid.Flat.coe_inf]
    exact (Set.inter_union_distrib_left (F₁ : Set α) F₂ F₃).subset

/-- `_root_.Matroid.freeOn E`'s flat lattice is complemented. -/
scoped instance Flat.instComplementedLatticeFreeOn {α : Type*} (E : Set α) :
    ComplementedLattice (_root_.Matroid.freeOn E).Flat where
  exists_isCompl F := by
    let F' : (_root_.Matroid.freeOn E).Flat := ⟨E \ (F : Set α), by
      rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.freeOn_closure_eq]
      exact Set.inter_eq_self_of_subset_left Set.sdiff_subset⟩
    refine ⟨F', ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, ← SetLike.coe_set_eq, _root_.Matroid.Flat.coe_inf,
        _root_.Matroid.Flat.coe_bot, _root_.Matroid.loops, _root_.Matroid.freeOn_closure_eq,
        Set.empty_inter]
      exact Set.inter_sdiff_self (F : Set α) E
    · rw [codisjoint_iff, ← SetLike.coe_set_eq, _root_.Matroid.Flat.coe_sup,
        _root_.Matroid.Flat.coe_top, _root_.Matroid.freeOn_ground,
        _root_.Matroid.freeOn_closure_eq, Set.union_comm,
        show (F' : Set α) = E \ (F : Set α) from rfl, Set.sdiff_union_self,
        Set.union_eq_left.mpr (show (F : Set α) ⊆ E from F.subset_ground), Set.inter_self]

end InvarianceAndBooleanKL
end Matroid
end PaperLib
