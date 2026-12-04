/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicSq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Algebraic Image Characterization of `dyadicOddQToElemTwo`

Proves diagonal vanishing (`diagVanishing_eSq_symm`) from `S_N`-symmetry and `PairFourCond`, and
deduces via Solomon's theorem (`GlCohomSolomon.mem_range_solomonHom_iff`) that every symmetric
polynomial in `(ZMod 2)[w_1, …, w_N]` (`N ≥ 2`) satisfying `PairFourCond` lies in
`Set.range (dyadicOddQToElemTwo N)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7, Theorem 5.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section DyadicThreeImageAlg

/-- **Core Diagonal-Vanishing Lemma**: if `P : MvPolynomial (Fin N) (ZMod 2)` (`N ≥ 2`) is
symmetric and satisfies `PairFourCond h2 P`, then `DiagVanishing ((eSq N).symm P)`! -/
theorem diagVanishing_eSq_symm {N : ℕ} (h2 : 2 ≤ N) {P : MvPolynomial (Fin N) (ZMod 2)}
    (hsym : P.IsSymmetric) (h4 : PairFourCond h2 P) :
    DiagVanishing ((eSq N).symm P) := by
  let f := (eSq N).symm P
  have hinv : IsPermInvariant f := isPermInvariant_eSq_symm hsym
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  -- First reduce to `i = p0, j = p1` by `S_N`-symmetry:
  suffices h01 : ∀ I : Finset (Fin N), p0 ∈ I → p1 ∈ I → evalPairEq p0 p1 (f.coeff I) = 0 by
    intro I i hi j hj hij
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap p0 i
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ p1) j
    let σ : Equiv.Perm (Fin N) := σ₂ * σ₁
    have hσ0 : σ p0 = i := by
      dsimp only [σ, σ₂, σ₁, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
      · intro hEq
        have := congrArg σ₁ hEq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val this.symm)
      · exact hij
    have hσ1 : σ p1 = j := by
      dsimp only [σ, σ₂, σ₁, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_left]
    let J := I.map σ⁻¹.toEmbedding
    have h0J : p0 ∈ J := Finset.mem_map.mpr ⟨i, hi, by simp [← hσ0]⟩
    have h1J : p1 ∈ J := Finset.mem_map.mpr ⟨j, hj, by simp [← hσ1]⟩
    have hcoeff := congrArg (fun x : PolyExtAlg (ZMod 2) N ↦ x.coeff I)
      (isPermInvariant_iff.mp hinv σ)
    rw [permAct_coeff] at hcoeff
    have hsign : ((permSetSign σ J : ℤ) : MvPolynomial (Fin N) (ZMod 2)) = 1 := by
      rcases Int.units_eq_one_or (permSetSign σ J) with h | h
      · rw [h]; simp
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
    have hI_eq : f.coeff I = MvPolynomial.rename σ (f.coeff J) := by
      simpa [J, hsign] using hcoeff.symm
    have hev_comm : (evalPairEq (R := ZMod 2) i j).comp (MvPolynomial.rename σ) =
        (MvPolynomial.rename σ).comp (evalPairEq p0 p1) := by
      refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evalPairEq_X]
      by_cases ha : a = p1
      · subst ha; rw [ite_eq_left rfl, ite_eq_left hσ1, MvPolynomial.rename_X, hσ0]
      · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha (σ.injective (h.trans hσ1.symm))),
          MvPolynomial.rename_X]
    rw [hI_eq, ← AlgHom.comp_apply, hev_comm, AlgHom.comp_apply, h01 J h0J h1J, map_zero]
  -- Now prove `h01`: expand `evalEq01 h2 P` via `P = eSq N f`!
  let τ : Equiv.Perm (Fin N) := Equiv.swap p0 p1
  have hτ_coeff : ∀ K : Finset (Fin N),
      f.coeff K = MvPolynomial.rename τ (f.coeff (K.map τ.toEmbedding)) := fun K ↦ by
    have h := congrArg (fun x : PolyExtAlg (ZMod 2) N ↦ x.coeff K) (isPermInvariant_iff.mp hinv τ)
    rw [permAct_coeff] at h
    have hsign : ((permSetSign τ (K.map τ⁻¹.toEmbedding) : ℤ) : MvPolynomial (Fin N) (ZMod 2)) =
        1 := by
      rcases Int.units_eq_one_or (permSetSign τ (K.map τ⁻¹.toEmbedding)) with h' | h'
      · rw [h']; simp
      · rw [h', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
    rw [hsign, one_mul] at h
    have hinv_eq : τ⁻¹ = τ := Equiv.symm_swap p0 p1
    rw [hinv_eq] at h
    exact h.symm
  have hcomm_sq : (evalEq01 h2).comp (sqPolyHom (Fin N)) =
      (sqPolyHom (Option (Fin (N - 2)))).comp (evalEq01 h2) := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    simp only [AlgHom.comp_apply, sqPolyHom_X, evalEq01_X, map_pow]
    split_ifs <;> simp
  have hsq_ev : ∀ q : MvPolynomial (Fin N) (ZMod 2),
      evalEq01 h2 (sqPolyHom (Fin N) q) = sqPolyHom _ (evalEq01 h2 q) := fun q ↦ by
    rw [← AlgHom.comp_apply, hcomm_sq, AlgHom.comp_apply]
  have hp0_val : p0.val = 0 := rfl
  have hp1_val : p1.val = 1 := rfl
  let emb2 : Fin (N - 2) ↪ Fin N :=
    ⟨fun k ↦ ⟨k.val + 2, by omega⟩,
     fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hemb2 : ∀ k : Fin (N - 2), (emb2 k).val = k.val + 2 := fun _ ↦ rfl
  have hP_eq : evalEq01 h2 P =
      ∑ J : Finset (Fin (N - 2)),
        (sqPolyHom _ (evalEq01 h2 (f.coeff (J.map emb2))) +
          (MvPolynomial.X none : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) ^ 2 *
          sqPolyHom _ (evalEq01 h2 (f.coeff (insert p0 (insert p1 (J.map emb2)))))) *
        ∏ j ∈ J, MvPolynomial.X (some j) := by
    have hP0 : P = eSq N f := (LinearEquiv.apply_symm_apply (eSq N) P).symm
    conv_lhs => rw [hP0, eSq_apply, map_sum]
    -- Partition `Finset (Fin N)` by `J := {j : Fin (N - 2) | emb2 j ∈ K}` and `(p0 ∈ K, p1 ∈ K)`:
    let projJ : Finset (Fin N) → Finset (Fin (N - 2)) :=
      fun K ↦ Finset.univ.filter fun j ↦ emb2 j ∈ K
    rw [← Finset.sum_fiberwise_of_maps_to (g := projJ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    let J0 : Finset (Fin N) := J.map emb2
    let J1 : Finset (Fin N) := insert p0 J0
    let J2 : Finset (Fin N) := insert p1 J0
    let J3 : Finset (Fin N) := insert p0 (insert p1 J0)
    have hp0_not : p0 ∉ J0 := by
      simp only [J0, Finset.mem_map]
      rintro ⟨k, _, hk⟩; have hvk := congrArg Fin.val hk; rw [hemb2, hp0_val] at hvk; omega
    have hp1_not : p1 ∉ J0 := by
      simp only [J0, Finset.mem_map]
      rintro ⟨k, _, hk⟩; have hvk := congrArg Fin.val hk; rw [hemb2, hp1_val] at hvk; omega
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg Fin.val h; rw [hp0_val, hp1_val] at this; omega
    have hfib : Finset.univ.filter (fun K : Finset (Fin N) ↦ projJ K = J) =
        {J0, J1, J2, J3} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hK
        have hsub : ∀ a : Fin N, a ≠ p0 → a ≠ p1 → (a ∈ K ↔ a ∈ J0) := fun a ha0 ha1 ↦ by
          have ha2 : 2 ≤ a.val := by
            by_contra hlt; push Not at hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
            · exact ha0 (Fin.ext (by rw [hp0_val]; omega))
            · exact ha1 (Fin.ext (by rw [hp1_val]; omega))
          have ha_emb : emb2 ⟨a.val - 2, by omega⟩ = a :=
            Fin.ext (by rw [hemb2]; dsimp only; omega)
          have hmem : a ∈ J0 ↔ ⟨a.val - 2, by omega⟩ ∈ J := by
            simp only [J0, Finset.mem_map]
            constructor
            · rintro ⟨k, hk, hka⟩
              have : k = ⟨a.val - 2, by omega⟩ := Fin.ext (by
                have hvk := congrArg Fin.val hka; rw [hemb2] at hvk; dsimp only; omega)
              rwa [← this]
            · intro h; exact ⟨⟨a.val - 2, by omega⟩, h, ha_emb⟩
          rw [hmem, ← hK]
          simp only [projJ, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ha_emb]
        by_cases h0 : p0 ∈ K <;> by_cases h1 : p1 ∈ K
        · right; right; right; ext a
          by_cases ha0 : a = p0
          · subst ha0; simp [J3, h0]
          · by_cases ha1 : a = p1
            · subst ha1; simp [J3, h1]
            · simp [J3, ha0, ha1, hsub a ha0 ha1]
        · right; left; ext a
          by_cases ha0 : a = p0
          · subst ha0; simp [J1, h0]
          · by_cases ha1 : a = p1
            · subst ha1; simp [J1, h1, hp1_not, hp01.symm]
            · simp [J1, ha0, hsub a ha0 ha1]
        · right; right; left; ext a
          by_cases ha0 : a = p0
          · subst ha0; simp [J2, h0, hp0_not, hp01]
          · by_cases ha1 : a = p1
            · subst ha1; simp [J2, h1]
            · simp [J2, ha1, hsub a ha0 ha1]
        · left; ext a
          by_cases ha0 : a = p0
          · subst ha0; simp [h0, hp0_not]
          · by_cases ha1 : a = p1
            · subst ha1; simp [h1, hp1_not]
            · exact hsub a ha0 ha1
      · have hne_p0 : ∀ k : Fin (N - 2), emb2 k ≠ p0 := fun k h ↦ by
          have := congrArg Fin.val h; rw [hemb2, hp0_val] at this; omega
        have hne_p1 : ∀ k : Fin (N - 2), emb2 k ≠ p1 := fun k h ↦ by
          have := congrArg Fin.val h; rw [hemb2, hp1_val] at this; omega
        rintro (rfl | rfl | rfl | rfl)
        · ext k; simp [projJ, J0]
        · ext k; simp [projJ, J1, J0, hne_p0 k]
        · ext k; simp [projJ, J2, J0, hne_p1 k]
        · ext k; simp [projJ, J3, J0, hne_p0 k, hne_p1 k]
    rw [hfib]
    have h01' : J0 ≠ J1 := fun h ↦ hp0_not (h ▸ Finset.mem_insert_self p0 J0)
    have h02' : J0 ≠ J2 := fun h ↦ hp1_not (h ▸ Finset.mem_insert_self p1 J0)
    have h03' : J0 ≠ J3 := fun h ↦ hp0_not (h ▸ Finset.mem_insert_self p0 _)
    have h12' : J1 ≠ J2 := fun h ↦ by
      have : p0 ∈ J2 := h ▸ Finset.mem_insert_self p0 J0
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hp01 h'
      · exact hp0_not h'
    have h13' : J1 ≠ J3 := fun h ↦ by
      have : p1 ∈ J1 := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p1 J0)
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hp01 h'.symm
      · exact hp1_not h'
    have h23' : J2 ≠ J3 := fun h ↦ by
      have : p0 ∈ J2 := h.symm ▸ Finset.mem_insert_self p0 _
      rcases Finset.mem_insert.mp this with h' | h'
      · exact hp01 h'
      · exact hp0_not h'
    rw [Finset.sum_insert (by simp [h01', h02', h03']),
      Finset.sum_insert (by simp [h12', h13']),
      Finset.sum_insert (by simp [h23']), Finset.sum_singleton]
    -- Show the `J1` and `J2` terms are equal (so they cancel mod 2!):
    have hJ12_cancel : evalEq01 h2 (sqPolyHom (Fin N) (f.coeff J1) * ∏ i ∈ J1, MvPolynomial.X i) =
        evalEq01 h2 (sqPolyHom (Fin N) (f.coeff J2) * ∏ i ∈ J2, MvPolynomial.X i) := by
      have hmap12 : J1.map τ.toEmbedding = J2 := by
        ext a; simp only [J1, J2, J0, Finset.mem_map, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl | ⟨k, hk, rfl⟩, rfl⟩
          · left; simp [τ]
          · right; refine ⟨k, hk, ?_⟩
            have hne0 : emb2 k ≠ p0 := fun h ↦ by
              have := congrArg Fin.val h; rw [hemb2, hp0_val] at this; omega
            have hne1 : emb2 k ≠ p1 := fun h ↦ by
              have := congrArg Fin.val h; rw [hemb2, hp1_val] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact ⟨p0, Or.inl rfl, by simp [τ]⟩
          · refine ⟨emb2 k, Or.inr ⟨k, hk, rfl⟩, ?_⟩
            have hne0 : emb2 k ≠ p0 := fun h ↦ by
              have := congrArg Fin.val h; rw [hemb2, hp0_val] at this; omega
            have hne1 : emb2 k ≠ p1 := fun h ↦ by
              have := congrArg Fin.val h; rw [hemb2, hp1_val] at this; omega
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
      have hfc12 : evalEq01 h2 (f.coeff J1) = evalEq01 h2 (f.coeff J2) := by
        rw [hτ_coeff J1, hmap12]
        have hcomp : (evalEq01 h2).comp (MvPolynomial.rename τ) = evalEq01 h2 := by
          refine MvPolynomial.algHom_ext fun a ↦ ?_
          rw [AlgHom.comp_apply, MvPolynomial.rename_X, evalEq01_X, evalEq01_X]
          by_cases ha0 : a = p0
          · subst ha0; simp [τ, p0, p1]
          · by_cases ha1 : a = p1
            · subst ha1; simp [τ, p0, p1]
            · simp [τ, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
        rw [← AlgHom.comp_apply, hcomp]
      rw [map_mul, map_mul, hsq_ev, hsq_ev, hfc12]
      congr 1
      rw [Finset.prod_insert hp0_not, Finset.prod_insert hp1_not, map_mul, map_mul]
      congr 1
      simp [evalEq01_X, p0, p1]
    have hprodJ0 : evalEq01 h2 (∏ i ∈ J0, MvPolynomial.X i) =
        ∏ j ∈ J, MvPolynomial.X (some j) := by
      rw [Finset.prod_map, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [evalEq01_X, dite_eq_right (by rw [hemb2]; omega : ¬ (emb2 j).val < 2)]
      rfl
    have hprodJ3 : evalEq01 h2 (∏ i ∈ J3, MvPolynomial.X i) =
        (MvPolynomial.X none : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) ^ 2 *
          ∏ j ∈ J, MvPolynomial.X (some j) := by
      have hp0_not' : p0 ∉ insert p1 J0 := by simp [hp01, hp0_not]
      rw [Finset.prod_insert hp0_not', Finset.prod_insert hp1_not, map_mul, map_mul, hprodJ0,
        ← mul_assoc, sq]
      congr 1; simp [evalEq01_X, p0, p1]
    have hcancel : ∀ a b c : MvPolynomial (Option (Fin (N - 2))) (ZMod 2),
        a + (b + (b + c)) = a + c := fun a b c ↦ by
      have h2R : (2 : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) = 0 := by
        rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
      have hb0 : b + b = 0 := by rw [← two_mul, h2R, zero_mul]
      have : a + (b + (b + c)) = (a + c) + (b + b) := by abel
      rw [this, hb0, add_zero]
    rw [hJ12_cancel, hcancel, map_mul, map_mul, hprodJ0, hprodJ3, hsq_ev, hsq_ev]
    ring
  -- Now extract `evalEq01 h2 (f.coeff I) = 0` for any `I` with `p0, p1 ∈ I`:
  intro I h0I h1I
  let J₀ : Finset (Fin (N - 2)) := Finset.univ.filter fun j ↦ emb2 j ∈ I
  have hI_eq : I = insert p0 (insert p1 (J₀.map emb2)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_map, J₀, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha0 : a = p0
    · subst ha0; simp [h0I]
    · by_cases ha1 : a = p1
      · subst ha1; simp [h1I]
      · have ha2 : 2 ≤ a.val := by
          by_contra hlt; push Not at hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
          · exact ha0 (Fin.ext (by rw [hp0_val]; omega))
          · exact ha1 (Fin.ext (by rw [hp1_val]; omega))
        have ha_emb : emb2 ⟨a.val - 2, by omega⟩ = a :=
          Fin.ext (by rw [hemb2]; dsimp only; omega)
        simp only [ha0, ha1, false_or]
        constructor
        · intro ha; exact ⟨⟨a.val - 2, by omega⟩, by rwa [ha_emb], ha_emb⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
  -- First show `evalEq01 h2 (f.coeff I) = 0`!
  have hev0 : evalEq01 h2 (f.coeff I) = 0 := by
    apply sqPolyHom_injective (Option (Fin (N - 2)))
    rw [map_zero]
    by_contra hne
    have hsupp_ne : (sqPolyHom _ (evalEq01 h2 (f.coeff I))).support.Nonempty :=
      MvPolynomial.support_nonempty.mpr hne
    obtain ⟨α, hα⟩ := hsupp_ne
    -- Every `α` in `support (sqPolyHom (evalEq01 (f.coeff I)))` satisfies `4 ∣ α none` and
    -- `2 ∣ α (some j)`.
    have hτI : I.map τ.toEmbedding = I := by
      ext a; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hx0 : x = p0
        · subst hx0; simpa [τ] using h1I
        · by_cases hx1 : x = p1
          · subst hx1; simpa [τ] using h0I
          · simpa [τ, Equiv.swap_apply_of_ne_of_ne hx0 hx1] using hx
      · intro ha; refine ⟨τ a, ?_, Equiv.swap_apply_self p0 p1 a⟩
        by_cases ha0 : a = p0
        · subst ha0; simpa [τ] using h1I
        · by_cases ha1 : a = p1
          · subst ha1; simpa [τ] using h0I
          · simpa [τ, Equiv.swap_apply_of_ne_of_ne ha0 ha1] using ha
    have hfI_swap : MvPolynomial.rename τ (f.coeff I) = f.coeff I := by
      have h := hτ_coeff I; rw [hτI] at h; exact h.symm
    have hα_div : 4 ∣ α none ∧ ∀ j : Fin (N - 2), 2 ∣ α (some j) := by
      rw [MvPolynomial.as_sum (evalEq01 h2 (f.coeff I)), map_sum] at hα
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hα) with ⟨e, he, hαe⟩
      rw [sqPolyHom_monomial] at hαe
      have hα_eq : α = 2 • e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hαe)
      rw [hα_eq]
      refine ⟨?_, fun j ↦ ⟨e (some j), by simp [two_mul]⟩⟩
      rcases evalEq01_even_of_swap_inv h2 hfI_swap e he with ⟨t, ht⟩
      exact ⟨t, by simp [ht]; ring⟩
    -- Define `β := α + single none 2 + ∑ j ∈ J₀, single (some j) 1`:
    let indJ : Finset (Fin (N - 2)) → (Option (Fin (N - 2)) →₀ ℕ) := fun J ↦
      Finsupp.equivFunOnFinite.symm fun x ↦ Option.elim x 0 fun j ↦ if j ∈ J then 1 else 0
    let β : Option (Fin (N - 2)) →₀ ℕ := α + Finsupp.single none 2 + indJ J₀
    have hβ_ndvd : ¬ 4 ∣ β none := by
      have hbn : β none = α none + 2 := by
        change α none + Finsupp.single none 2 none + 0 = α none + 2
        simp
      rw [hbn]; rcases hα_div.1 with ⟨t, ht⟩; omega
    have hβ_zero : (evalEq01 h2 P).coeff β = 0 := by
      by_contra hne'
      exact hβ_ndvd (h4 β (MvPolynomial.mem_support_iff.mpr hne'))
    -- Compute `(evalEq01 h2 P).coeff β` from `hP_eq`: only the `J = J₀`, second summand survives.
    have hβ_val : (evalEq01 h2 P).coeff β =
        (sqPolyHom _ (evalEq01 h2 (f.coeff I))).coeff α := by
      rw [hP_eq, MvPolynomial.coeff_sum]
      have hcoeff_add : ∀ p q : MvPolynomial (Option (Fin (N - 2))) (ZMod 2),
          (p + q).coeff β = p.coeff β + q.coeff β := fun p q ↦
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) β
      have hmonJ : ∀ J : Finset (Fin (N - 2)),
          (∏ j ∈ J, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin (N - 2))) (ZMod 2))) =
            MvPolynomial.monomial (indJ J) 1 := fun J ↦ by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_option]
        have h0 : (MvPolynomial.X none : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) ^ (0 : ℕ) =
            1 := pow_zero _
        change _ = (MvPolynomial.X none) ^ (0 : ℕ) * _
        rw [h0, one_mul]
        symm
        rw [← Finset.prod_subset (Finset.subset_univ J)]
        · refine Finset.prod_congr rfl fun j hj ↦ by
            change (MvPolynomial.X (some j) : _) ^ (if j ∈ J then 1 else 0) = _
            rw [ite_eq_left hj, pow_one]
        · intro j _ hj
          change (MvPolynomial.X (some j) : _) ^ (if j ∈ J then 1 else 0) = 1
          rw [ite_eq_right hj, pow_zero]
      have hmul_mon : ∀ (q : MvPolynomial (Option (Fin (N - 2))) (ZMod 2))
          (γ : Option (Fin (N - 2)) →₀ ℕ),
          (q * MvPolynomial.monomial γ 1).coeff β =
            if ∀ v, γ v ≤ β v then q.coeff (β - γ) else 0 := fun q γ ↦ by
        conv_lhs => rw [MvPolynomial.as_sum q, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hterm : ∀ e ∈ q.support,
            (MvPolynomial.monomial e (q.coeff e) * MvPolynomial.monomial γ 1).coeff β =
              if e + γ = β then q.coeff e else 0 := fun e _ ↦ by
          rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        rw [Finset.sum_congr rfl hterm]
        by_cases hle : ∀ v, γ v ≤ β v
        · rw [ite_eq_left hle]
          have hiff : ∀ e : Option (Fin (N - 2)) →₀ ℕ, e + γ = β ↔ e = β - γ := fun e ↦ by
            constructor
            · intro h; ext v; have hv := DFunLike.congr_fun h v
              have := hle v; simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hv ⊢; omega
            · rintro rfl; ext v; have := hle v
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega
          simp_rw [hiff]
          rw [Finset.sum_ite_eq']
          by_cases hmem : β - γ ∈ q.support
          · rw [ite_eq_left hmem]
          · rw [ite_eq_right hmem]; exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        · rw [ite_eq_right hle]
          refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun hEq ↦ hle fun v ↦ ?_
          have hv := DFunLike.congr_fun hEq v; simp only [Finsupp.add_apply] at hv; omega
      have hsq_even : ∀ (q : MvPolynomial (Option (Fin (N - 2))) (ZMod 2))
          (e : Option (Fin (N - 2)) →₀ ℕ),
          (sqPolyHom _ q).coeff e ≠ 0 → ∀ v, 2 ∣ e v := fun q e he v ↦ by
        have hmem : e ∈ (sqPolyHom _ q).support := MvPolynomial.mem_support_iff.mpr he
        rw [MvPolynomial.as_sum q, map_sum] at hmem
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hmem) with ⟨u, _, hue⟩
        rw [sqPolyHom_monomial] at hue
        have heq : e = 2 • u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hue)
        rw [heq]; exact ⟨u v, by simp [two_mul]⟩
      rw [Finset.sum_eq_single J₀]
      · rw [add_mul, hcoeff_add, hmonJ J₀]
        -- First summand vanishes because `f.coeff (J₀.map emb2)` is `swap`-invariant (`4 ∣ none`).
        have hterm1 : (sqPolyHom _ (evalEq01 h2 (f.coeff (J₀.map emb2))) *
            MvPolynomial.monomial (indJ J₀) 1).coeff β = 0 := by
          rw [hmul_mon]
          split_ifs with hle
          · by_contra hne'
            have hmem : β - indJ J₀ ∈
                (sqPolyHom _ (evalEq01 h2 (f.coeff (J₀.map emb2)))).support :=
              MvPolynomial.mem_support_iff.mpr hne'
            have hτJ0 : (J₀.map emb2).map τ.toEmbedding = J₀.map emb2 := by
              ext a; simp only [Finset.mem_map]
              constructor
              · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
                refine ⟨k, hk, ?_⟩
                have hne0 : emb2 k ≠ p0 := fun h ↦ by
                  have := congrArg Fin.val h; rw [hemb2, hp0_val] at this; omega
                have hne1 : emb2 k ≠ p1 := fun h ↦ by
                  have := congrArg Fin.val h; rw [hemb2, hp1_val] at this; omega
                exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
              · rintro ⟨k, hk, rfl⟩
                refine ⟨emb2 k, ⟨k, hk, rfl⟩, ?_⟩
                have hne0 : emb2 k ≠ p0 := fun h ↦ by
                  have := congrArg Fin.val h; rw [hemb2, hp0_val] at this; omega
                have hne1 : emb2 k ≠ p1 := fun h ↦ by
                  have := congrArg Fin.val h; rw [hemb2, hp1_val] at this; omega
                exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
            have hsw : MvPolynomial.rename τ (f.coeff (J₀.map emb2)) = f.coeff (J₀.map emb2) := by
              have h := hτ_coeff (J₀.map emb2); rw [hτJ0] at h; exact h.symm
            rw [MvPolynomial.as_sum (evalEq01 h2 (f.coeff (J₀.map emb2))), map_sum] at hmem
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hmem) with ⟨e, he, hbe⟩
            rw [sqPolyHom_monomial] at hbe
            have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hbe)
            have hdiv4 : 4 ∣ β none := by
              have h1 := DFunLike.congr_fun heq none
              change β none - 0 = 2 * e none at h1
              rcases evalEq01_even_of_swap_inv h2 hsw e he with ⟨t, ht⟩
              exact ⟨t, by omega⟩
            exact hβ_ndvd hdiv4
          · rfl
        rw [hterm1, zero_add]
        -- Second summand: `(X none ^ 2 * sqPolyHom ...) * mon J₀` at `β` equals `coeff α`!
        have hX2 : (MvPolynomial.X none : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) ^ 2 =
            MvPolynomial.monomial (Finsupp.single none 2) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hX2, mul_comm (MvPolynomial.monomial (Finsupp.single none 2) 1), mul_assoc,
          MvPolynomial.monomial_mul_monomial, mul_one, hmul_mon]
        have hle : ∀ v, (Finsupp.single (none : Option (Fin (N - 2))) (2 : ℕ) + indJ J₀) v ≤ β v :=
          fun v ↦ by dsimp only [β]; simp only [Finsupp.add_apply]; omega
        rw [ite_eq_left hle]
        have hsub : β - (Finsupp.single (none : Option (Fin (N - 2))) (2 : ℕ) + indJ J₀) = α := by
          ext v; dsimp only [β]; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
        rw [hsub, ← hI_eq]
      · intro J _ hJne
        rw [add_mul, hcoeff_add, hmonJ J]
        have hpart0 : ∀ (q : MvPolynomial (Option (Fin (N - 2))) (ZMod 2))
            (c0 : ℕ),
            (MvPolynomial.monomial (Finsupp.single (none : Option (Fin (N - 2))) c0) (1 : ZMod 2) *
              sqPolyHom (Option (Fin (N - 2))) q *
              MvPolynomial.monomial (indJ J) (1 : ZMod 2)).coeff β = 0 := fun q c0 ↦ by
          rw [mul_comm (MvPolynomial.monomial (Finsupp.single (none : Option (Fin (N - 2))) c0)
            (1 : ZMod 2)), mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one, hmul_mon]
          split_ifs with hle
          · by_contra hne'
            have hdiff : ∃ j : Fin (N - 2), (j ∈ J) ≠ (j ∈ J₀) := by
              by_contra hall; push Not at hall; exact hJne (Finset.ext fun j ↦ by simp [hall j])
            rcases hdiff with ⟨j, hj⟩
            have hev := hsq_even q _ hne' (some j)
            have hval : (β - (Finsupp.single (none : Option (Fin (N - 2))) c0 + indJ J)) (some j) =
                α (some j) + (if j ∈ J₀ then 1 else 0) - (if j ∈ J then 1 else 0) := by
              change (α (some j) + Finsupp.single none 2 (some j) +
                (if j ∈ J₀ then 1 else 0)) - (Finsupp.single none c0 (some j) +
                (if j ∈ J then 1 else 0)) = _
              simp
            rw [hval] at hev
            rcases hα_div.2 j with ⟨t, ht⟩
            by_cases hJ1 : j ∈ J <;> by_cases hJ2 : j ∈ J₀
            · exact hj (by simp [hJ1, hJ2])
            · simp only [hJ1, hJ2, ↓reduceIte] at hev
              have hle_j := hle (some j)
              change Finsupp.single none c0 (some j) + (if j ∈ J then 1 else 0) ≤
                α (some j) + Finsupp.single none 2 (some j) + (if j ∈ J₀ then 1 else 0) at hle_j
              simp only [Finsupp.single_eq_of_ne (Option.some_ne_none j),
                zero_add, add_zero, hJ1, hJ2, ↓reduceIte] at hle_j
              rcases hev with ⟨u, hu⟩; omega
            · simp only [hJ1, hJ2, ↓reduceIte] at hev; rcases hev with ⟨u, hu⟩; omega
            · exact hj (by simp [hJ1, hJ2])
          · rfl
        have h1' := hpart0 (evalEq01 h2 (f.coeff (J.map emb2))) 0
        have h2' := hpart0 (evalEq01 h2 (f.coeff (insert p0 (insert p1 (J.map emb2))))) 2
        have hm0 : (MvPolynomial.monomial (Finsupp.single (none : Option (Fin (N - 2))) 0)
            (1 : ZMod 2)) = 1 := by
          simp [MvPolynomial.monomial_zero']
        have hm2 : (MvPolynomial.monomial (Finsupp.single none 2) (1 : ZMod 2)) =
            (MvPolynomial.X none : MvPolynomial (Option (Fin (N - 2))) (ZMod 2)) ^ 2 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hm0, one_mul] at h1'
        rw [hm2] at h2'
        rw [h1', h2', add_zero]
      · intro h; exact absurd (Finset.mem_univ J₀) h
    rw [hβ_val] at hβ_zero
    exact MvPolynomial.mem_support_iff.mp hα hβ_zero
  -- Convert `evalEq01 h2 (f.coeff I) = 0` to `evalPairEq p0 p1 (f.coeff I) = 0`:
  let toFin : Option (Fin (N - 2)) → Fin N
    | none => p0
    | some j => emb2 j
  have hfac : evalPairEq (R := ZMod 2) p0 p1 = (MvPolynomial.rename toFin).comp (evalEq01 h2) := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    rw [AlgHom.comp_apply, evalPairEq_X, evalEq01_X]
    by_cases ha0 : a = p0
    · subst ha0; simp [toFin, p0, p1]
    · by_cases ha1 : a = p1
      · subst ha1; simp [toFin, p0, p1]
      · have ha2 : ¬ a.val < 2 := by
          intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
          · exact ha0 (Fin.ext (by rw [hp0_val]; omega))
          · exact ha1 (Fin.ext (by rw [hp1_val]; omega))
        rw [ite_eq_right ha1, dite_eq_right ha2, MvPolynomial.rename_X]
        congr 1; apply Fin.ext; dsimp only [toFin]; rw [hemb2]; dsimp only; omega
  rw [hfac, AlgHom.comp_apply, hev0, map_zero]

/-- **Master Pure-Algebraic Image Characterization (`N ≥ 2`)**: every symmetric polynomial
`P : MvPolynomial (Fin N) (ZMod 2)` satisfying `PairFourCond h2 P` lies in
`Set.range (dyadicOddQToElemTwo N)`! -/
theorem mem_range_dyadicOddQToElemTwo_of_symm_and_pairFour {N : ℕ} (h2 : 2 ≤ N)
    (P : MvPolynomial (Fin N) (ZMod 2)) (hsym : P.IsSymmetric) (h4 : PairFourCond h2 P) :
    P ∈ Set.range (dyadicOddQToElemTwo N) := by
  have hpb_incl : ∀ p : MvPolynomial (Fin N) (ZMod 2),
      PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.polyIncl p) =
        PolyExtAlg.polyIncl (esymmPolyHom (ZMod 2) N p) := fun p ↦ by
    apply PolyExtAlg.ext; intro L
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
    split_ifs <;> simp
  have hadd0 : ∀ u : MvPolynomial (Fin N) (ZMod 2), u + u = 0 := fun u ↦ by
    have h2R : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [← two_mul, h2R, zero_mul]
  -- Strong induction on the maximum exterior degree `k` of `(eSq N).symm P`!
  suffices hind : ∀ (k : ℕ) (Q : MvPolynomial (Fin N) (ZMod 2)),
      Q.IsSymmetric → PairFourCond h2 Q →
      (∀ I : Finset (Fin N), k < I.card → ((eSq N).symm Q).coeff I = 0) →
      Q ∈ Set.range (dyadicOddQToElemTwo N) by
    exact hind N P hsym h4 fun I hI ↦ absurd hI (not_lt.mpr (by
      have := Finset.card_le_univ I; simpa using this))
  intro k
  induction k with
  | zero =>
    intro Q hQsym _ hQdeg
    -- `((eSq N).symm Q)` is purely polynomial (`I = ∅` only) and `S_N`-symmetric!
    have hcoeff0_sym : (((eSq N).symm Q).coeff ∅).IsSymmetric := fun σ ↦ by
      have h := congrArg (fun x : PolyExtAlg (ZMod 2) N ↦ x.coeff ∅)
        (isPermInvariant_iff.mp (isPermInvariant_eSq_symm hQsym) σ)
      rw [permAct_coeff] at h
      have hsign : ((permSetSign σ ((∅ : Finset (Fin N)).map σ⁻¹.toEmbedding) : ℤ) :
          MvPolynomial (Fin N) (ZMod 2)) = 1 := by
        rcases Int.units_eq_one_or
            (permSetSign σ ((∅ : Finset (Fin N)).map σ⁻¹.toEmbedding)) with h' | h'
        · rw [h']; simp
        · rw [h', Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
      rw [hsign, Finset.map_empty, one_mul] at h
      exact h
    obtain ⟨p, hp⟩ := (mem_range_esymmPolyHom_iff (ZMod 2) N _).mpr hcoeff0_sym
    refine ⟨MvPolynomial.aeval (dyadicC N) p, ?_⟩
    rw [← eSq_solomonHom_polyIncl N p, solomonHom_apply, hpb_incl,
      PolyExtAlg.extMap_polyIncl, hp]
    have hf0 : PolyExtAlg.polyIncl (((eSq N).symm Q).coeff ∅) = (eSq N).symm Q := by
      apply PolyExtAlg.ext; intro I
      rw [PolyExtAlg.polyIncl_coeff]
      by_cases hI : I = ∅
      · subst hI; simp
      · rw [ite_eq_right hI, hQdeg I (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI))]
    rw [hf0, LinearEquiv.apply_symm_apply]
  | succ k ih =>
    intro Q hQsym hQ4 hQdeg
    let f := (eSq N).symm Q
    have hfinv : IsPermInvariant f := isPermInvariant_eSq_symm hQsym
    have hfdiag : DiagVanishing f := diagVanishing_eSq_symm h2 hQsym hQ4
    -- Extract the homogeneous exterior-degree `k + 1` slice `fTop`:
    let fTop : PolyExtAlg (ZMod 2) N :=
      ⟨fun I ↦ if I.card = k + 1 then f.coeff I else 0⟩
    have hfTop_inv : IsPermInvariant fTop := by
      rw [isPermInvariant_iff]; intro σ; apply PolyExtAlg.ext; intro I
      rw [permAct_coeff]
      have hcard : (I.map σ⁻¹.toEmbedding).card = I.card := Finset.card_map _
      have h1 := congrArg (fun x : PolyExtAlg (ZMod 2) N ↦ x.coeff I)
        (isPermInvariant_iff.mp hfinv σ)
      rw [permAct_coeff] at h1
      change ((permSetSign σ (I.map σ⁻¹.toEmbedding) : ℤ) : MvPolynomial (Fin N) (ZMod 2)) *
          MvPolynomial.rename σ (if (I.map σ⁻¹.toEmbedding).card = k + 1 then
            f.coeff (I.map σ⁻¹.toEmbedding) else 0) =
          if I.card = k + 1 then f.coeff I else 0
      rw [hcard]
      by_cases hc : I.card = k + 1
      · rw [ite_eq_left hc, ite_eq_left hc]; exact h1
      · rw [ite_eq_right hc, ite_eq_right hc, map_zero, mul_zero]
    have hfTop_diag : DiagVanishing fTop := by
      intro I i hi j hj hij
      change evalPairEq i j (if I.card = k + 1 then f.coeff I else 0) = 0
      split_ifs
      · exact hfdiag I i hi j hj hij
      · exact map_zero _
    -- Apply `GlCohomSolomon.mem_range_solomonHom_iff` to `fTop`!
    obtain ⟨g, hg⟩ := (mem_range_solomonHom_iff fTop).mpr ⟨hfTop_inv, hfTop_diag⟩
    -- Project `g` to its homogeneous degree `k + 1` part `gTop`:
    let gTop : PolyExtAlg (ZMod 2) N := ⟨fun J ↦ if J.card = k + 1 then g.coeff J else 0⟩
    have hgTop_eq : solomonHom (ZMod 2) N gTop = fTop := by
      apply PolyExtAlg.ext; intro I
      have hsol_card : ∀ (u : PolyExtAlg (ZMod 2) N) (K : Finset (Fin N)),
          (solomonHom (ZMod 2) N u).coeff K =
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin N) ↦ J.card = K.card),
              (solomonHom (ZMod 2) N (PolyExtAlg.single J (u.coeff J))).coeff K := fun u K ↦ by
        conv_lhs => rw [PolyExtAlg.eq_sum_single u, map_sum, PolyExtAlg.sum_coeff]
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun J : Finset (Fin N) ↦ J.card = K.card) Finset.univ)]
        intro J _ hnot
        have hne : K.card ≠ J.card := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ J, h.symm⟩)
        rw [solomonHom_apply, PolyExtAlg.single_eq_polyIncl_mul, map_mul, map_mul,
          hpb_incl, PolyExtAlg.extMap_polyIncl, ← PolyExtAlg.yMonom_eq_single]
        have hpb_ym : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.yMonom J) =
            PolyExtAlg.yMonom J := by
          apply PolyExtAlg.ext; intro L; rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yMonom_coeff]
          split_ifs <;> simp
        rw [hpb_ym, PolyExtAlg.polyIncl_mul_coeff,
          PolyExtAlg.extMap_yMonom_coeff_card_ne _ K J hne, mul_zero]
      rw [hsol_card gTop I, ← hg, hsol_card g I]
      by_cases hI : I.card = k + 1
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hJc : J.card = k + 1 := (Finset.mem_filter.mp hJ).2.trans hI
        change (solomonHom (ZMod 2) N (PolyExtAlg.single J
            (if J.card = k + 1 then g.coeff J else 0))).coeff I = _
        rw [ite_eq_left hJc]
      · have h0L : ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin N) ↦ J.card = I.card),
            (solomonHom (ZMod 2) N (PolyExtAlg.single J (gTop.coeff J))).coeff I = 0 :=
          Finset.sum_eq_zero fun J hJ ↦ by
            have hJc : J.card ≠ k + 1 := fun h ↦ hI ((Finset.mem_filter.mp hJ).2.symm.trans h)
            change (solomonHom (ZMod 2) N (PolyExtAlg.single J
              (if J.card = k + 1 then g.coeff J else 0))).coeff I = 0
            rw [ite_eq_right hJc, PolyExtAlg.single_zero, map_zero, PolyExtAlg.zero_coeff]
        rw [h0L, ← hsol_card g I, hg]
        change (0 : MvPolynomial (Fin N) (ZMod 2)) = if I.card = k + 1 then f.coeff I else 0
        rw [ite_eq_right hI]
    -- Lift `gTop` into `DyadicOddQAlg N`!
    let aLift : DyadicOddQAlg N :=
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin N) ↦ J.card = k + 1),
        MvPolynomial.aeval (dyadicC N) (gTop.coeff J) * ∏ j ∈ J, dyadicE N j
    let QLift : MvPolynomial (Fin N) (ZMod 2) := dyadicOddQToElemTwo N aLift
    -- `(eSq N).symm QLift` has `coeff I = 0` for `I.card > k + 1` and `= f.coeff I` for `k + 1`.
    have hLift_prod : ∀ J : Finset (Fin N),
        (∀ I, J.card < I.card →
          ((eSq N).symm (dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j))).coeff I = 0) ∧
        (∀ I, I.card = J.card →
          ((eSq N).symm (dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j))).coeff I =
            (solomonHom (ZMod 2) N (PolyExtAlg.yMonom J)).coeff I) := fun J ↦ by
      induction J using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, map_one (dyadicOddQToElemTwo N), PolyExtAlg.yMonom_empty,
          map_one (solomonHom (ZMod 2) N)]
        have h1 : (eSq N).symm (1 : MvPolynomial (Fin N) (ZMod 2)) = 1 := by
          apply (eSq N).injective
          rw [LinearEquiv.apply_symm_apply]
          have h1' : (1 : PolyExtAlg (ZMod 2) N) = PolyExtAlg.polyIncl 1 :=
            (map_one (PolyExtAlg.polyIncl (R := ZMod 2) (m := N))).symm
          rw [h1', eSq_polyIncl, map_one]
        rw [h1]
        exact ⟨fun I hI ↦ by
            have hne : I ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hI)
            change (PolyExtAlg.single (∅ : Finset (Fin N))
              (1 : MvPolynomial (Fin N) (ZMod 2))).coeff I = 0
            rw [PolyExtAlg.single_coeff, ite_eq_right hne],
          fun _ _ ↦ rfl⟩
      | insert a s has ih =>
        rw [Finset.prod_insert has, map_mul, Finset.card_insert_of_notMem has]
        have hya : dyadicOddQToElemTwo N (dyadicE N a) =
            eSq N (solomonHom (ZMod 2) N (PolyExtAlg.yGen a)) := (eSq_solomonHom_yGen N a).symm
        have hya_deg : ∀ I, 1 < I.card → (solomonHom (ZMod 2) N (PolyExtAlg.yGen a)).coeff I = 0 :=
          fun I hI ↦ by
            rw [solomonHom_apply]
            have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.yGen a) =
                PolyExtAlg.yMonom {a} := by
              apply PolyExtAlg.ext; intro L
              rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff, PolyExtAlg.yMonom_coeff]
              split_ifs <;> simp
            rw [hpb, PolyExtAlg.extMap_yMonom_coeff_card_ne _ I {a} (by simp; omega)]
        set u := (eSq N).symm (dyadicOddQToElemTwo N (∏ j ∈ s, dyadicE N j))
        have hu_eq : dyadicOddQToElemTwo N (∏ j ∈ s, dyadicE N j) = eSq N u :=
          (LinearEquiv.apply_symm_apply (eSq N) _).symm
        rw [hya, hu_eq]
        have htop := eSq_symm_mul_top (k₁ := 1) (k₂ := s.card) hya_deg ih.1
        have _hadd1 : 1 + s.card = s.card + 1 := Nat.add_comm 1 s.card
        refine ⟨fun I hI ↦ htop.1 I (by omega), fun I hI ↦ ?_⟩
        rw [htop.2 I (by omega)]
        -- Compare `(solomonHom (yGen a) * u).coeff I` with `(solomonHom (yMonom (insert a s)))`:
        have hym : (PolyExtAlg.yMonom (insert a s) : PolyExtAlg (ZMod 2) N) =
            PolyExtAlg.yGen a * PolyExtAlg.yMonom s := by
          rw [PolyExtAlg.yGen_mul_yMonom_of_notMem has]
          have hsign : ((finExtSign {a} s : ℤ) : ZMod 2) = 1 := by
            rcases Int.units_eq_one_or (finExtSign {a} s) with h | h
            · rw [h]; rfl
            · rw [h]; rfl
          rw [hsign, one_smul]
        rw [hym, map_mul, PolyExtAlg.mul_coeff, PolyExtAlg.mul_coeff]
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        by_cases hL1 : L.card = 1
        · have hdiff : (I \ L).card = s.card := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hL)]; omega
          rw [ih.2 (I \ L) hdiff]
        · by_cases hL0 : L.card = 0
          · have hL_emp : L = ∅ := Finset.card_eq_zero.mp hL0
            subst hL_emp
            have h0 : (solomonHom (ZMod 2) N (PolyExtAlg.yGen a)).coeff ∅ = 0 := by
              rw [solomonHom_apply]
              have hpb : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N) (PolyExtAlg.yGen a) =
                  PolyExtAlg.yMonom {a} := by
                apply PolyExtAlg.ext; intro M
                rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff, PolyExtAlg.yMonom_coeff]
                split_ifs <;> simp
              rw [hpb, PolyExtAlg.extMap_yMonom_coeff_card_ne _ ∅ {a} (by simp)]
            rw [h0, mul_zero, zero_mul, zero_mul]
          · rw [hya_deg L (by omega), mul_zero, zero_mul, zero_mul]
    have hQLift_deg : ∀ I : Finset (Fin N), k + 1 < I.card →
        ((eSq N).symm QLift).coeff I = 0 := fun I hI ↦ by
      dsimp only [QLift, aLift]; rw [map_sum, map_sum, PolyExtAlg.sum_coeff]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJc : J.card = k + 1 := (Finset.mem_filter.mp hJ).2
      rw [map_mul, ← eSq_solomonHom_polyIncl N (gTop.coeff J)]
      set u := (eSq N).symm (dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j))
      rw [show dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j) = eSq N u from
        (LinearEquiv.apply_symm_apply (eSq N) _).symm]
      have h0deg : ∀ L, 0 < L.card →
          (solomonHom (ZMod 2) N (PolyExtAlg.polyIncl (gTop.coeff J))).coeff L = 0 := fun L hL ↦ by
        rw [solomonHom_apply, hpb_incl, PolyExtAlg.extMap_polyIncl,
          PolyExtAlg.polyIncl_coeff,
          ite_eq_right (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hL))]
      exact (eSq_symm_mul_top (k₁ := 0) (k₂ := k + 1) h0deg
        (fun L hL ↦ (hLift_prod J).1 L (by omega))).1 I (by omega)
    have hQLift_top : ∀ I : Finset (Fin N), I.card = k + 1 →
        ((eSq N).symm QLift).coeff I = f.coeff I := fun I hI ↦ by
      have hfg : f.coeff I = (solomonHom (ZMod 2) N gTop).coeff I := by
        rw [hgTop_eq]; change f.coeff I = if I.card = k + 1 then f.coeff I else 0
        rw [ite_eq_left hI]
      rw [hfg]
      dsimp only [QLift, aLift]; rw [map_sum, map_sum, PolyExtAlg.sum_coeff]
      conv_rhs => rw [PolyExtAlg.eq_sum_single gTop, map_sum, PolyExtAlg.sum_coeff]
      rw [← Finset.sum_subset (Finset.filter_subset (fun J : Finset (Fin N) ↦ J.card = k + 1)
        Finset.univ)]
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hJc : J.card = k + 1 := (Finset.mem_filter.mp hJ).2
        rw [map_mul, ← eSq_solomonHom_polyIncl N (gTop.coeff J)]
        set u := (eSq N).symm (dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j))
        rw [show dyadicOddQToElemTwo N (∏ j ∈ J, dyadicE N j) = eSq N u from
          (LinearEquiv.apply_symm_apply (eSq N) _).symm]
        have h0deg : ∀ L, 0 < L.card →
            (solomonHom (ZMod 2) N (PolyExtAlg.polyIncl (gTop.coeff J))).coeff L = 0 :=
          fun L hL ↦ by
            rw [solomonHom_apply, hpb_incl, PolyExtAlg.extMap_polyIncl,
              PolyExtAlg.polyIncl_coeff,
              ite_eq_right (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hL))]
        rw [(eSq_symm_mul_top (k₁ := 0) (k₂ := k + 1) h0deg
            (fun L hL ↦ (hLift_prod J).1 L (by omega))).2 I (by omega)]
        rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single, map_mul,
          PolyExtAlg.mul_coeff, PolyExtAlg.mul_coeff]
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        by_cases hL0 : L = ∅
        · subst hL0; rw [Finset.sdiff_empty, (hLift_prod J).2 I (by omega)]
        · rw [h0deg L (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL0)),
            mul_zero, zero_mul, zero_mul]
      · intro J _ hnot
        have hJc : J.card ≠ k + 1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ J, h⟩)
        change (solomonHom (ZMod 2) N (PolyExtAlg.single J
          (if J.card = k + 1 then g.coeff J else 0))).coeff I = 0
        rw [ite_eq_right hJc, PolyExtAlg.single_zero, map_zero, PolyExtAlg.zero_coeff]
    -- Apply IH to `Q + QLift` (which has exterior degree `≤ k`!)
    have hQLift_sym : QLift.IsSymmetric := by
      dsimp only [QLift]
      -- `dyadicOddQToElemTwo N` lands in symmetric polynomials!
      have hsym_im : ∀ x : DyadicOddQAlg N, (dyadicOddQToElemTwo N x).IsSymmetric := fun x σ ↦ by
        have hC : ∀ j : Fin N, MvPolynomial.rename σ (dyadicOddQToElemTwo N (dyadicC N j)) =
            dyadicOddQToElemTwo N (dyadicC N j) := fun j ↦ by
          rw [dyadicOddQToElemTwo_dyadicC, map_pow, esymmExt_eq,
            MvPolynomial.esymm_isSymmetric (Fin N) (ZMod 2) (j.val + 1) σ]
        have hE : ∀ j : Fin N, MvPolynomial.rename σ (dyadicOddQToElemTwo N (dyadicE N j)) =
            dyadicOddQToElemTwo N (dyadicE N j) := fun j ↦ by
          rw [← eSq_solomonHom_yGen N j]
          have hcomm_ren : MvPolynomial.rename σ
              (eSq N (solomonHom (ZMod 2) N (PolyExtAlg.yGen j))) =
              eSq N (permAct σ (solomonHom (ZMod 2) N (PolyExtAlg.yGen j))) := by
            rw [eSq_apply, eSq_apply, map_sum]
            symm
            refine Finset.sum_bij (fun I _ ↦ I.map σ⁻¹.toEmbedding) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro I₁ _ I₂ _ hEq; exact Finset.map_injective σ⁻¹.toEmbedding hEq
            · intro J _; exact ⟨J.map σ.toEmbedding, Finset.mem_univ _, by
                ext x; simp [Equiv.Perm.inv_def]⟩
            · intro I _
              rw [permAct_coeff, map_mul, map_mul, map_prod]
              have hsign : ((permSetSign σ (I.map σ⁻¹.toEmbedding) : ℤ) :
                  MvPolynomial (Fin N) (ZMod 2)) = 1 := by
                rcases Int.units_eq_one_or (permSetSign σ (I.map σ⁻¹.toEmbedding)) with h | h
                · rw [h]; simp
                · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
                  rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C,
                    show (-1 : ZMod 2) = 1 from rfl]
              rw [hsign, map_one, one_mul]
              have hsq_ren : (sqPolyHom (Fin N)).comp (MvPolynomial.rename σ) =
                  (MvPolynomial.rename σ).comp (sqPolyHom (Fin N)) := by
                refine MvPolynomial.algHom_ext fun a ↦ by simp [sqPolyHom_X]
              rw [← AlgHom.comp_apply, hsq_ren, AlgHom.comp_apply, Finset.prod_map]
              congr 1; refine Finset.prod_congr rfl fun a _ ↦ by simp [MvPolynomial.rename_X]
          rw [hcomm_ren, isPermInvariant_iff.mp (isPermInvariant_solomonHom _) σ]
        exact AlgHom.congr_fun
          (dyadicOddQAlg_hom_ext (f := (MvPolynomial.rename σ).comp (dyadicOddQToElemTwo N))
            (g := dyadicOddQToElemTwo N) hC hE) x
      exact hsym_im aLift
    have hrem_mem : Q + QLift ∈ Set.range (dyadicOddQToElemTwo N) := by
      refine ih (Q + QLift) (fun σ ↦ by rw [map_add, hQsym σ, hQLift_sym σ])
        (pairFourCond_add h2 hQ4 (pairFourCond_dyadicOddQToElemTwo h2 aLift)) fun I hI ↦ ?_
      rw [map_add, PolyExtAlg.add_coeff]
      by_cases hc : I.card = k + 1
      · rw [hQLift_top I hc, hadd0]
      · rw [hQdeg I (by omega), hQLift_deg I (by omega), add_zero]
    rcases hrem_mem with ⟨aRem, haRem⟩
    refine ⟨aRem + aLift, ?_⟩
    rw [map_add, haRem]
    change Q + QLift + QLift = Q
    rw [add_assoc, hadd0, add_zero]

end DyadicThreeImageAlg

end PaperLib.Algebra.KTheory.QuillenFiniteField
