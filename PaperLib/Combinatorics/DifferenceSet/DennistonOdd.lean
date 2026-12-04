module

public import PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers
public import TauCeti.FieldTheory.Finite.Frobenius

import Mathlib.FieldTheory.Finite.Basic

/-!
# Odd-Characteristic Denniston Partial Difference Sets and Frobenius Stabilizers

This module completes the formalization of the odd-characteristic (and arbitrary-prime)
Denniston partial difference set construction of Davis, Huczynska, Johnson, and Polhill (2023) on
`(F × E, +) ≅ C_p^{3m}`, where `E / F` is a quadratic extension of finite fields (`|F| = p ^ m`,
`|E| = p ^ (2 * m)`), building on `PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers`:

1. **Horizontal and general difference counts (`a ≠ 0`)**:
   using the quadratic norm-fiber identities from `DennistonOddFibers`, we compute `addDiffCount`
   on `oddDennistonFinset p F E` for shifts `(a, 0)` (`a ≠ 0`) and `(a, b)` (`a ≠ 0`, `b ≠ 0`).
2. **Type II regular partial difference set theorems**:
   `oddDennistonFinset p F E` is proved to be a Type II regular partial difference set in
   `(F × E, +)` with parameters
   `(|F| ^ 3, (|F| - 1) * ((p - 1) * (|F| + 1) + 1), |F| - p + (p * |F| - |F| + p) * (p - 2),
   (p * |F| - |F| + p) * (p - 1))`, together with the expanded prime-power parameter form when
   `|F| = p ^ m`, `|E| = p ^ (2 * m)`.
3. **Simultaneous Frobenius stabilizer automorphisms**:
   for every `k : ℕ`, the simultaneous `p ^ k`-power Frobenius automorphism
   `oddDennistonFrobeniusAddAut p F E k : (x, y) ↦ (x ^ p ^ k, y ^ p ^ k)` fixes
   `oddDennistonFinset p F E` setwise (`map_oddDennistonFrobeniusAddAut_oddDennistonFinset`).
   When `|F| = p ^ (p * t)` and `|E| = p ^ (2 * (p * t))`, the specialization `k = 2 * t` has
   order dividing `p` (`oddDennistonFrobeniusAddAut_nsmul_prime_eq_zero`).

## Main declarations

- `Finset.isPartialDifferenceSet_oddDennistonFinset`,
  `Finset.isRegularPDS_oddDennistonFinset`, `Finset.isTypeIIPDS_oddDennistonFinset`,
  `Finset.isTypeIIPDS_oddDennistonFinset_pow`: Type II regular PDS theorems for
  `oddDennistonFinset p F E`.
- `Finset.oddDennistonFrobeniusAddAut`,
  `Finset.map_oddDennistonFrobeniusAddAut_oddDennistonFinset`,
  `Finset.oddDennistonFrobeniusAddAut_nsmul_prime_eq_zero`: simultaneous Frobenius stabilizer
  automorphisms and order-`p` specialization for `m = p * t`.
-/

@[expose] public section

namespace Finset

section OddDennistonPDS

variable (p : ℕ) [hp : Fact p.Prime] {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
  [CharP F p] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]

private lemma card_primeSubfieldFinset_erase_zero :
    #((primeSubfieldFinset F p).erase 0) = p - 1 := by
  have h0P : (0 : F) ∈ primeSubfieldFinset F p :=
    (mem_primeSubfieldFinset_iff p 0).mpr (memPrimeSubfield_zero p)
  rw [card_erase_of_mem h0P, card_primeSubfieldFinset]

private lemma card_oddDennistonFinset_diff_b0
    (hE : Fintype.card E = Fintype.card F ^ 2) {a : F} (ha : a ≠ 0) :
    addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (a, 0) =
      Fintype.card F - p + (p * Fintype.card F - Fintype.card F + p) * (p - 2) := by
  classical
  have hp1 : 1 ≤ p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_le_q : p ≤ Fintype.card F := prime_le_card_field p (F := F)
  let P : Finset F := primeSubfieldFinset F p
  let P0 : Finset F := P.erase 0
  have hP0card : #P0 = p - 1 := card_primeSubfieldFinset_erase_zero p
  let S0 : Finset (E × F) :=
    ((univ : Finset E) ×ˢ (univ : Finset F)).filter fun q ↦
      q.2 ≠ 0 ∧ q.2 + a ≠ 0 ∧
      memPrimeSubfield p (q.2⁻¹ * Algebra.norm F q.1) ∧
      memPrimeSubfield p ((q.2 + a)⁻¹ * Algebra.norm F q.1)
  have hdiff : addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (a, 0) = #S0 := by
    rw [addDiffCount_eq_card_filter_sub]
    refine card_bij (fun pq _ ↦ (pq.2.2, pq.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
      rw [mem_filter, mem_product, mem_oddDennistonFinset_iff, mem_oddDennistonFinset_iff] at h
      obtain ⟨⟨⟨hx₁, h₁⟩, ⟨hx₂, h₂⟩⟩, hsub⟩ := h
      simp only [Prod.mk_sub_mk, Prod.mk.injEq] at hsub
      have hx12 : x₁ = x₂ + a := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hsub.1
      have hy12 : y₁ = y₂ := sub_eq_zero.mp hsub.2
      rw [hx12, hy12] at h₁ hx₁
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hx₂, hx₁, h₂, h₁⟩
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h₁ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ h₂ hEq
      have hx : x₂ = x₂' := congrArg Prod.snd hEq
      have hy : y₂ = y₂' := congrArg Prod.fst hEq
      subst hx hy
      rw [mem_filter] at h₁ h₂
      exact Prod.ext (sub_left_injective (h₁.2.trans h₂.2.symm)) rfl
    · rintro ⟨y, x⟩ h
      rcases mem_filter.mp h with ⟨_, hx0, hxa, hxP, hxaP⟩
      refine ⟨((x + a, y), (x, y)), ?_, rfl⟩
      rw [mem_filter, mem_product, mem_oddDennistonFinset_iff, mem_oddDennistonFinset_iff]
      exact ⟨⟨⟨hxa, hxaP⟩, ⟨hx0, hxP⟩⟩,
        Prod.ext (add_sub_cancel_left x a) (sub_self y)⟩
  rw [hdiff]
  have hsplit := card_filter_add_card_filter_not (s := S0) (fun q : E × F ↦ q.1 = 0)
  have h0_card : #(S0.filter fun q ↦ q.1 = 0) = Fintype.card F - 2 := by
    have hrew : S0.filter (fun q ↦ q.1 = 0) =
        (((univ : Finset F).erase 0).erase (-a)).image (fun x ↦ (0, x)) := by
      ext ⟨y, x⟩
      simp only [S0, mem_filter, mem_product, mem_univ, true_and, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨hx0, hxa, _, _⟩, rfl⟩
        exact ⟨x, ⟨fun hneg ↦ hxa (by rw [hneg, neg_add_cancel]), hx0, trivial⟩, rfl⟩
      · rintro ⟨x', ⟨hneg, hx0, _⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
        refine ⟨⟨hx0, fun hxa ↦ hneg (eq_neg_of_add_eq_zero_left hxa), ?_, ?_⟩, rfl⟩ <;>
          simp [memPrimeSubfield_zero]
    rw [hrew, card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    have hmem1 : (0 : F) ∈ (univ : Finset F) := mem_univ _
    have hmem2 : (-a : F) ∈ (univ : Finset F).erase 0 :=
      mem_erase.mpr ⟨neg_ne_zero.mpr ha, mem_univ _⟩
    rw [card_erase_of_mem hmem2, card_erase_of_mem hmem1, card_univ]
    omega
  have hnz_card : #(S0.filter fun q ↦ q.1 ≠ 0) = (p - 1) * (p - 2) * (Fintype.card F + 1) := by
    let offP0 := (P0 ×ˢ P0).filter fun uv : F × F ↦ uv.1 ≠ uv.2
    have hbij : #(S0.filter fun q ↦ q.1 ≠ 0) =
        #(offP0.sigma fun uv ↦ (univ : Finset E).filter fun y ↦
          Algebra.norm F y = (a * uv.1 * uv.2) / (uv.2 - uv.1)) := by
      refine card_bij (fun q _ ↦ ⟨((q.2 + a)⁻¹ * Algebra.norm F q.1,
          q.2⁻¹ * Algebra.norm F q.1), q.1⟩) ?_ ?_ ?_
      · rintro ⟨y, x⟩ h
        rcases mem_filter.mp h with ⟨hS, hy0⟩
        rcases mem_filter.mp hS with ⟨_, hx0, hxa, hxP, hxaP⟩
        dsimp at hy0 hx0 hxa hxP hxaP
        have hNy : Algebra.norm F y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0
        have hu : (x + a)⁻¹ * Algebra.norm F y ∈ P0 :=
          mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hxa) hNy,
            (mem_primeSubfieldFinset_iff p _).mpr hxaP⟩
        have hv : x⁻¹ * Algebra.norm F y ∈ P0 :=
          mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hx0) hNy,
            (mem_primeSubfieldFinset_iff p _).mpr hxP⟩
        have huv : (x + a)⁻¹ * Algebra.norm F y ≠ x⁻¹ * Algebra.norm F y := by
          intro heq
          have : (x + a)⁻¹ = x⁻¹ := mul_right_cancel₀ hNy heq
          exact ha (by linear_combination inv_injective this)
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩,
          mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        dsimp
        have hdenom : x⁻¹ * Algebra.norm F y - (x + a)⁻¹ * Algebra.norm F y ≠ 0 :=
          sub_ne_zero.mpr huv.symm
        rw [eq_div_iff hdenom]
        field_simp [hx0, hxa]
        ring
      · rintro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hEq
        have hy : y₁ = y₂ := by simpa using congrArg Sigma.snd hEq
        subst hy
        have hfst : ((x₁ + a)⁻¹ * Algebra.norm F y₁, x₁⁻¹ * Algebra.norm F y₁) =
            ((x₂ + a)⁻¹ * Algebra.norm F y₁, x₂⁻¹ * Algebra.norm F y₁) := congrArg Sigma.fst hEq
        have hNy : Algebra.norm F y₁ ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE y₁).not.mpr (mem_filter.mp h₁).2
        have hxinv : x₁⁻¹ = x₂⁻¹ := mul_right_cancel₀ hNy (congrArg Prod.snd hfst)
        exact Prod.ext rfl (inv_injective hxinv)
      · rintro ⟨⟨u, v⟩, y⟩ h
        rcases mem_sigma.mp h with ⟨huv_mem, hy_mem⟩
        rcases mem_filter.mp huv_mem with ⟨huv_prod, huv⟩
        rcases mem_product.mp huv_prod with ⟨hu, hv⟩
        have hy : Algebra.norm F y = a * u * v / (v - u) := (mem_filter.mp hy_mem).2
        have hu0 : u ≠ 0 := ne_of_mem_erase hu
        have hv0 : v ≠ 0 := ne_of_mem_erase hv
        have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
        let x := a * u / (v - u)
        have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero ha hu0) hvu0
        have hxa : x + a ≠ 0 := by
          have h1 : x + a = a * v / (v - u) := by dsimp [x]; field_simp [hvu0]; ring
          rw [h1]; exact div_ne_zero (mul_ne_zero ha hv0) hvu0
        have hNy : Algebra.norm F y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hu0) hv0) hvu0
        have hy0 : y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mp hNy
        refine ⟨(y, x), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
            hx0, hxa, ?_, ?_⟩, hy0⟩
          · have h1 : x⁻¹ * Algebra.norm F y = v := by
              rw [hy]; dsimp [x]; field_simp [ha, hu0, hv0, hvu0]
            rw [h1]; exact (mem_primeSubfieldFinset_iff p v).mp (mem_erase.mp hv).2
          · have h1 : (x + a)⁻¹ * Algebra.norm F y = u := by
              rw [hy]; dsimp [x]; field_simp [ha, hu0, hv0, hvu0]; ring
            rw [h1]; exact (mem_primeSubfieldFinset_iff p u).mp (mem_erase.mp hu).2
        · refine Sigma.ext (Prod.ext ?_ ?_) (by simp)
          · rw [hy]; dsimp [x]; field_simp [ha, hu0, hv0, hvu0]; ring
          · rw [hy]; dsimp [x]; field_simp [ha, hu0, hv0, hvu0]
    rw [hbij, card_sigma]
    have hterm : ∀ uv ∈ offP0,
        #((univ : Finset E).filter fun y ↦
          Algebra.norm F y = (a * uv.1 * uv.2) / (uv.2 - uv.1)) = Fintype.card F + 1 := by
      rintro ⟨u, v⟩ huv
      rw [mem_filter, mem_product] at huv
      exact card_norm_fiber_of_ne_zero (F := F) (E := E) hE
        (div_ne_zero (mul_ne_zero (mul_ne_zero ha (ne_of_mem_erase huv.1.1))
          (ne_of_mem_erase huv.1.2)) (sub_ne_zero.mpr huv.2.symm))
    have hoff_card : #offP0 = (p - 1) * (p - 2) := by
      have hc := card_filter_prod_offDiag P0
      rw [hP0card, show p - 1 - 1 = p - 2 by omega] at hc
      exact hc
    have hcongr : ∑ uv ∈ offP0, #((univ : Finset E).filter fun y ↦
          Algebra.norm F y = (a * uv.1 * uv.2) / (uv.2 - uv.1)) =
        ∑ _uv ∈ offP0, (Fintype.card F + 1) := sum_congr rfl hterm
    rw [hcongr, sum_const, hoff_card, smul_eq_mul]
  have hq2 : 2 ≤ Fintype.card F := le_trans hp2 hp_le_q
  have hle_pq : Fintype.card F ≤ p * Fintype.card F := Nat.le_mul_of_pos_left _ hp1
  rw [← hsplit, h0_card, hnz_card]
  zify [hp1, hp2, hp_le_q, hq2, hle_pq]
  ring

omit [DecidableEq E] in
private lemma card_oddDennistonNormDiffPairs [DecidablePred (memPrimeSubfield p (F := F))]
    (hE : Fintype.card E = Fintype.card F ^ 2) {a : F} (ha : a ≠ 0) {b : E} (hb : b ≠ 0) :
    #((((primeSubfieldFinset F p).erase 0 ×ˢ (primeSubfieldFinset F p).erase 0) ×ˢ
        (univ : Finset E)).filter fun t ↦
      t.1.1 * Algebra.norm F (t.2 + b) - t.1.2 * Algebra.norm F t.2 = a) =
      (p - 1) * Fintype.card F + (p - 1) * (p - 2) * (Fintype.card F + 1) -
        (if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then (p - 2) * Fintype.card F else 0) := by
  classical
  have hp1 : 1 ≤ p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  let P0 : Finset F := (primeSubfieldFinset F p).erase 0
  have hP0card : #P0 = p - 1 := card_primeSubfieldFinset_erase_zero p
  have hNb : Algebra.norm F b ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE b).not.mpr hb
  let offPairs := (P0 ×ˢ P0).filter fun uv : F × F ↦ uv.1 ≠ uv.2
  have hoffPairs_card : #offPairs = (p - 1) * (p - 2) := by
    have hc := card_filter_prod_offDiag P0
    rw [hP0card, show p - 1 - 1 = p - 2 by omega] at hc
    exact hc
  have hzero_pairs :
      #(offPairs.filter fun uv ↦ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) =
        if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then p - 2 else 0 := by
    set r := a⁻¹ * Algebra.norm F b
    have hr0 : r ≠ 0 := mul_ne_zero (inv_ne_zero ha) hNb
    have hcond_iff : ∀ uv : F × F, uv.1 ≠ 0 → uv.2 ≠ 0 → uv.1 ≠ uv.2 →
        (a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0 ↔ uv.1⁻¹ - uv.2⁻¹ = r) := by
      intro ⟨u, v⟩ hu0 hv0 huv
      have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
      dsimp [r]
      constructor <;> intro h <;> field_simp [hu0, hv0, huv0, ha] at h ⊢ <;> linear_combination -h
    split_ifs with hmem
    · have hrP0 : r ∈ P0 := mem_erase.mpr ⟨hr0, (mem_primeSubfieldFinset_iff p r).mpr hmem⟩
      have hbij : #(offPairs.filter fun uv ↦
          a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) =
          #(P0.erase r) := by
        refine card_bij (fun uv _ ↦ uv.1⁻¹) ?_ ?_ ?_
        · rintro ⟨u, v⟩ h
          rcases mem_filter.mp h with ⟨huv_mem, hzero⟩
          rcases mem_filter.mp huv_mem with ⟨huv_prod, huv⟩
          rcases mem_product.mp huv_prod with ⟨hu, hv⟩
          have hu0 : u ≠ 0 := ne_of_mem_erase hu
          have hv0 : v ≠ 0 := ne_of_mem_erase hv
          have heq := (hcond_iff (u, v) hu0 hv0 huv).mp hzero
          refine mem_erase.mpr ⟨fun hur ↦ hv0 ?_, mem_erase.mpr ⟨inv_ne_zero hu0,
            (mem_primeSubfieldFinset_iff p _).mpr
              (memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p u).mp (mem_erase.mp hu).2))⟩⟩
          exact inv_eq_zero.mp (by linear_combination -heq + hur)
        · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
          rcases mem_filter.mp h₁ with ⟨huv₁, hz₁⟩
          rcases mem_filter.mp huv₁ with ⟨hp₁, hne₁⟩
          rcases mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
          rcases mem_filter.mp h₂ with ⟨huv₂, hz₂⟩
          rcases mem_filter.mp huv₂ with ⟨hp₂, hne₂⟩
          rcases mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
          have hu : u₁ = u₂ := inv_injective hEq
          have heq₁ := (hcond_iff (u₁, v₁) (ne_of_mem_erase hu₁) (ne_of_mem_erase hv₁) hne₁).mp hz₁
          have heq₂ := (hcond_iff (u₂, v₂) (ne_of_mem_erase hu₂) (ne_of_mem_erase hv₂) hne₂).mp hz₂
          have hv : v₁ = v₂ := inv_injective (by rw [← hu] at heq₂; linear_combination heq₂ - heq₁)
          exact Prod.ext hu hv
        · intro x hx
          rcases mem_erase.mp hx with ⟨hxr, hxP0⟩
          rcases mem_erase.mp hxP0 with ⟨hx0, hxP_mem⟩
          have hxP : memPrimeSubfield p x := (mem_primeSubfieldFinset_iff p x).mp hxP_mem
          let u := x⁻¹
          let v := (x - r)⁻¹
          have hu0 : u ≠ 0 := inv_ne_zero hx0
          have hxr0 : x - r ≠ 0 := sub_ne_zero.mpr hxr
          have hv0 : v ≠ 0 := inv_ne_zero hxr0
          have huv : u ≠ v := fun heq ↦ hr0 (by linear_combination inv_injective heq)
          have huP0 : u ∈ P0 :=
            mem_erase.mpr ⟨hu0, (mem_primeSubfieldFinset_iff p u).mpr (memPrimeSubfield_inv p hxP)⟩
          have hvP0 : v ∈ P0 := mem_erase.mpr ⟨hv0, (mem_primeSubfieldFinset_iff p v).mpr
            (memPrimeSubfield_inv p (memPrimeSubfield_sub p hxP hmem))⟩
          refine ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨huP0, hvP0⟩, huv⟩, ?_⟩,
            inv_inv x⟩
          rw [hcond_iff (u, v) hu0 hv0 huv]
          dsimp [u, v]; rw [inv_inv, inv_inv]; ring
      rw [hbij, card_erase_of_mem hrP0, hP0card]
      omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨u, v⟩ huv_mem hzero
      rcases mem_filter.mp huv_mem with ⟨huv_prod, huv⟩
      rcases mem_product.mp huv_prod with ⟨hu, hv⟩
      have heq := (hcond_iff (u, v) (ne_of_mem_erase hu) (ne_of_mem_erase hv) huv).mp hzero
      apply hmem
      show memPrimeSubfield p r
      rw [← heq]
      exact memPrimeSubfield_sub p
        (memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p u).mp (mem_erase.mp hu).2))
        (memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p v).mp (mem_erase.mp hv).2))
  have hsigma := card_prod_filter_eq_sum_sigma (P0 ×ˢ P0) (univ : Finset E)
    (fun uv y ↦ uv.1 * Algebra.norm F (y + b) - uv.2 * Algebra.norm F y = a)
  have hpart := sum_filter_add_sum_filter_not (P0 ×ˢ P0)
    (fun uv : F × F ↦ uv.1 = uv.2)
    (fun uv : F × F ↦ #((univ : Finset E).filter fun y ↦
      uv.1 * Algebra.norm F (y + b) - uv.2 * Algebra.norm F y = a))
  have hdiag_sum :
      ∑ uv ∈ (P0 ×ˢ P0).filter (fun uv : F × F ↦ uv.1 = uv.2),
          #((univ : Finset E).filter fun y ↦
            uv.1 * Algebra.norm F (y + b) - uv.2 * Algebra.norm F y = a) =
        (p - 1) * Fintype.card F := by
    rw [filter_prod_diag_eq_image, sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)]
    dsimp only
    have hcongr : ∑ u ∈ P0, #((univ : Finset E).filter fun y ↦
          u * Algebra.norm F (y + b) - u * Algebra.norm F y = a) =
        ∑ _u ∈ P0, Fintype.card F :=
      sum_congr rfl fun u hu ↦ card_filter_norm_sub_eq_self p hE (ne_of_mem_erase hu) hb a
    rw [hcongr, sum_const, hP0card, smul_eq_mul]
  have hoff_sum :
      ∑ uv ∈ offPairs,
          #((univ : Finset E).filter fun y ↦
            uv.1 * Algebra.norm F (y + b) - uv.2 * Algebra.norm F y = a) =
        (p - 1) * (p - 2) * (Fintype.card F + 1) -
          (if memPrimeSubfield p (a⁻¹ * Algebra.norm F b)
           then (p - 2) * Fintype.card F else 0) := by
    have hcongr : ∑ uv ∈ offPairs,
        #((univ : Finset E).filter fun y ↦
          uv.1 * Algebra.norm F (y + b) - uv.2 * Algebra.norm F y = a) =
        ∑ uv ∈ offPairs,
          (if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
           then 1 else Fintype.card F + 1) :=
      sum_congr rfl fun uv huv ↦
        card_filter_norm_sub_eq_of_ne p hE (mem_filter.mp huv).2 b a
    rw [hcongr]
    have hsplit_ite := sum_filter_add_sum_filter_not offPairs
      (fun uv : F × F ↦ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0)
      (fun uv : F × F ↦
        if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
        then 1 else Fintype.card F + 1)
    have hs1 : ∑ uv ∈ offPairs.filter (fun uv : F × F ↦
          a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0),
          (if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
           then 1 else Fintype.card F + 1) =
        #(offPairs.filter fun uv : F × F ↦
          a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) * 1 := by
      have hc : ∑ uv ∈ offPairs.filter (fun uv : F × F ↦
            a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0),
            (if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
             then 1 else Fintype.card F + 1) =
          ∑ _uv ∈ offPairs.filter (fun uv : F × F ↦
            a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0), 1 :=
        sum_congr rfl fun uv huv ↦ by
          have hz := (mem_filter.mp huv).2
          simp only [hz, ↓reduceIte]
      rw [hc, sum_const, smul_eq_mul]
    have hs2 : ∑ uv ∈ offPairs.filter (fun uv : F × F ↦
          ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0),
          (if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
           then 1 else Fintype.card F + 1) =
        #(offPairs.filter fun uv : F × F ↦
          ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) * (Fintype.card F + 1) := by
      have hc : ∑ uv ∈ offPairs.filter (fun uv : F × F ↦
            ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0),
            (if a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0
             then 1 else Fintype.card F + 1) =
          ∑ _uv ∈ offPairs.filter (fun uv : F × F ↦
            ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0), (Fintype.card F + 1) :=
        sum_congr rfl fun uv huv ↦ by
          have hnz := (mem_filter.mp huv).2
          simp only [hnz, ↓reduceIte]
      rw [hc, sum_const, smul_eq_mul]
    have hcard_off := card_filter_add_card_filter_not (s := offPairs)
      (fun uv : F × F ↦ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0)
    rw [hoffPairs_card] at hcard_off
    rw [← hsplit_ite, hs1, hs2, hzero_pairs]
    split_ifs with hmem
    · have hle : p - 2 ≤ (p - 1) * (p - 2) := Nat.le_mul_of_pos_left _ (by omega)
      have hz_card : #(offPairs.filter fun uv : F × F ↦
          a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) = p - 2 := by
        simpa [hmem] using hzero_pairs
      have h2 : #(offPairs.filter fun uv : F × F ↦
          ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) =
          (p - 1) * (p - 2) - (p - 2) := by omega
      have hle_sub : (p - 2) * Fintype.card F ≤ (p - 1) * (p - 2) * (Fintype.card F + 1) := by
        nlinarith
      rw [h2]
      zify [hp1, hp2, hle, hle_sub]
      ring
    · have hz_card : #(offPairs.filter fun uv : F × F ↦
          a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) = 0 := by
        simpa [hmem] using hzero_pairs
      have h2 : #(offPairs.filter fun uv : F × F ↦
          ¬ a + (uv.1 * uv.2 / (uv.1 - uv.2)) * Algebra.norm F b = 0) =
          (p - 1) * (p - 2) := by omega
      rw [h2]; simp
  have hoff_eq : (P0 ×ˢ P0).filter (fun uv : F × F ↦ ¬ uv.1 = uv.2) = offPairs := rfl
  change #(((P0 ×ˢ P0) ×ˢ (univ : Finset E)).filter _) = _
  rw [hsigma, ← hpart, hdiag_sum, hoff_eq, hoff_sum]
  split_ifs
  · have hle : (p - 2) * Fintype.card F ≤ (p - 1) * (p - 2) * (Fintype.card F + 1) := by
      have h1 : p - 2 ≤ (p - 1) * (p - 2) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    omega
  · simp

omit [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Field E] [Fintype E] [DecidableEq E] [Algebra F E] hp in
private lemma oddDenniston_diff_arith_mem {q n : ℕ} (hp2 : 2 ≤ p) (hpq : p ≤ q)
    (hn : (p - 1) * q + (p - 1) * (p - 2) * (q + 1) - (p - 2) * q = n + 2 * (p - 1)) :
    (p - 2) + (p - 2) + n = q - p + (p * q - q + p) * (p - 2) := by
  have hp1 : 1 ≤ p := by omega
  have hq2 : 2 ≤ q := le_trans hp2 hpq
  have hle_pq : q ≤ p * q := Nat.le_mul_of_pos_left q hp1
  have hle1 : (p - 2) * q ≤ (p - 1) * q + (p - 1) * (p - 2) * (q + 1) := by
    have h1 : (p - 2) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  zify [hp1, hp2, hpq, hq2, hle_pq, hle1] at hn ⊢
  linear_combination -hn

omit [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Field E] [Fintype E] [DecidableEq E] [Algebra F E] hp in
private lemma oddDenniston_diff_arith_notMem {q : ℕ} (hp2 : 2 ≤ p) :
    (p - 1) + (p - 1) + ((p - 1) * q + (p - 1) * (p - 2) * (q + 1)) =
      (p * q - q + p) * (p - 1) := by
  have hp1 : 1 ≤ p := by omega
  have hle_pq : q ≤ p * q := Nat.le_mul_of_pos_left q hp1
  zify [hp1, hp2, hle_pq]
  ring

private lemma card_oddDennistonFinset_diff_a_ne_zero [DecidablePred (memPrimeSubfield p (F := F))]
    (hE : Fintype.card E = Fintype.card F ^ 2) {a : F} (ha : a ≠ 0) (b : E) :
    addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (a, b) =
      if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then
        Fintype.card F - p + (p * Fintype.card F - Fintype.card F + p) * (p - 2)
      else
        (p * Fintype.card F - Fintype.card F + p) * (p - 1) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hmem0 : memPrimeSubfield p (a⁻¹ * Algebra.norm F (0 : E)) := by
      rw [Algebra.norm_zero, mul_zero]; exact memPrimeSubfield_zero p
    simp only [hmem0, ↓reduceIte]
    exact card_oddDennistonFinset_diff_b0 p hE ha
  · have hp1 : 1 ≤ p := hp.out.pos
    have hp2 : 2 ≤ p := hp.out.two_le
    have hp_le_q : p ≤ Fintype.card F := prime_le_card_field p (F := F)
    let P0 : Finset F := (primeSubfieldFinset F p).erase 0
    have hP0card : #P0 = p - 1 := card_primeSubfieldFinset_erase_zero p
    have hNb : Algebra.norm F b ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE b).not.mpr hb0
    have hNneg : Algebra.norm F (-b) = Algebra.norm F b :=
      norm_neg_of_card_sq (F := F) (E := E) hE b
    let S_all : Finset (E × F) :=
      ((univ : Finset E) ×ˢ (univ : Finset F)).filter fun q ↦
        q.2 ≠ 0 ∧ q.2 + a ≠ 0 ∧
        (q.2⁻¹ * Algebra.norm F q.1) ^ p = q.2⁻¹ * Algebra.norm F q.1 ∧
        ((q.2 + a)⁻¹ * Algebra.norm F (q.1 + b)) ^ p = (q.2 + a)⁻¹ * Algebra.norm F (q.1 + b)
    let E_rest : Finset E := ((univ : Finset E).erase 0).erase (-b)
    let T_uvy : Finset ((F × F) × E) := ((P0 ×ˢ P0) ×ˢ E_rest).filter fun t ↦
      t.1.1 * Algebra.norm F (t.2 + b) - t.1.2 * Algebra.norm F t.2 = a
    have hdiff_all : addDiffCount (oddDennistonFinset p F E) (oddDennistonFinset p F E) (a, b) =
        #S_all := by
      rw [addDiffCount_eq_card_filter_sub]
      refine card_bij (fun pq _ ↦ (pq.2.2, pq.2.1)) ?_ ?_ ?_
      · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
        rw [mem_filter, mem_product, mem_oddDennistonFinset_iff, mem_oddDennistonFinset_iff] at h
        obtain ⟨⟨⟨hx₁, h₁⟩, ⟨hx₂, h₂⟩⟩, hsub⟩ := h
        simp only [Prod.mk_sub_mk, Prod.mk.injEq] at hsub
        have hx12 : x₁ = x₂ + a := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hsub.1
        have hy12 : y₁ = y₂ + b := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hsub.2
        rw [hx12, hy12] at h₁ hx₁
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          hx₂, hx₁, (memPrimeSubfield_iff_pow_eq p _).mp h₂,
          (memPrimeSubfield_iff_pow_eq p _).mp h₁⟩
      · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h₁ ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ h₂ hEq
        have hx : x₂ = x₂' := congrArg Prod.snd hEq
        have hy : y₂ = y₂' := congrArg Prod.fst hEq
        subst hx hy
        rw [mem_filter] at h₁ h₂
        exact Prod.ext (sub_left_injective (h₁.2.trans h₂.2.symm)) rfl
      · rintro ⟨y, x⟩ h
        rcases mem_filter.mp h with ⟨_, hx0, hxa, hxP, hxaP⟩
        refine ⟨((x + a, y + b), (x, y)), ?_, rfl⟩
        rw [mem_filter, mem_product, mem_oddDennistonFinset_iff, mem_oddDennistonFinset_iff]
        exact ⟨⟨⟨hxa, (memPrimeSubfield_iff_pow_eq p _).mpr hxaP⟩,
          ⟨hx0, (memPrimeSubfield_iff_pow_eq p _).mpr hxP⟩⟩,
          Prod.ext (add_sub_cancel_left x a) (add_sub_cancel_left y b)⟩
    have hS_split : #S_all = #(S_all.filter fun q ↦ q.1 = 0) +
        #(S_all.filter fun q ↦ q.1 = -b) + #(S_all.filter fun q ↦ q.1 ≠ 0 ∧ q.1 ≠ -b) := by
      have h1 := card_filter_add_card_filter_not (s := S_all) (fun q : E × F ↦ q.1 = 0 ∨ q.1 = -b)
      have hdisj : Disjoint (S_all.filter fun q ↦ q.1 = 0) (S_all.filter fun q ↦ q.1 = -b) := by
        rw [disjoint_left]; rintro ⟨y, x⟩ h1 h2
        exact hb0 (neg_eq_zero.mp ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2).symm)
      have hunion : S_all.filter (fun q ↦ q.1 = 0 ∨ q.1 = -b) =
          (S_all.filter fun q ↦ q.1 = 0) ∪ (S_all.filter fun q ↦ q.1 = -b) := by
        ext q; simp only [mem_filter, mem_union]; tauto
      have hrest : S_all.filter (fun q ↦ ¬ (q.1 = 0 ∨ q.1 = -b)) =
          S_all.filter (fun q ↦ q.1 ≠ 0 ∧ q.1 ≠ -b) := by
        ext q; simp only [mem_filter, not_or]
      rw [hunion, card_union_of_disjoint hdisj, hrest] at h1
      exact h1.symm
    have hy0_card : #(S_all.filter fun q ↦ q.1 = 0) =
        if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then p - 2 else p - 1 := by
      have hbij : #(S_all.filter fun q ↦ q.1 = 0) =
          #(P0.filter fun c ↦ c ≠ a⁻¹ * Algebra.norm F b) := by
        refine card_bij (fun q _ ↦ (q.2 + a)⁻¹ * Algebra.norm F b) ?_ ?_ ?_
        · rintro ⟨y, x⟩ h
          rcases mem_filter.mp h with ⟨hS, rfl⟩
          rcases mem_filter.mp hS with ⟨_, hx0, hxa, _, hN₁⟩
          rw [zero_add] at hN₁
          refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hxa) hNb,
            mem_filter.mpr ⟨mem_univ _, hN₁⟩⟩, fun heq ↦ ?_⟩
          have hinv : (x + a)⁻¹ = a⁻¹ := mul_right_cancel₀ hNb heq
          exact hx0 (add_eq_right.mp (inv_injective hinv))
        · rintro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hEq
          have hx : x₁ = x₂ := add_right_cancel (inv_injective (mul_right_cancel₀ hNb hEq))
          exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) hx
        · intro c hc
          rcases mem_filter.mp hc with ⟨hcP0, hca⟩
          rcases mem_erase.mp hcP0 with ⟨hc0, hcP_mem⟩
          have hcP : c ^ p = c := (mem_filter.mp hcP_mem).2
          let x := Algebra.norm F b * c⁻¹ - a
          have hxa_eq : x + a = Algebra.norm F b * c⁻¹ := sub_add_cancel _ _
          have hxa0 : x + a ≠ 0 := by rw [hxa_eq]; exact mul_ne_zero hNb (inv_ne_zero hc0)
          have hx0 : x ≠ 0 := fun hx ↦ hca <| by
            have h1 : Algebra.norm F b * c⁻¹ = a := by rw [← hxa_eq, hx, zero_add]
            calc c = (c * (Algebra.norm F b * c⁻¹)) * a⁻¹ := by rw [h1, mul_inv_cancel_right₀ ha]
              _ = Algebra.norm F b * a⁻¹ := by rw [mul_comm (Algebra.norm F b) c⁻¹,
                  mul_inv_cancel_left₀ hc0]
              _ = a⁻¹ * Algebra.norm F b := mul_comm _ _
          refine ⟨(0, x), ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              hx0, hxa0, ?_, ?_⟩, rfl⟩
            · rw [Algebra.norm_zero, mul_zero, zero_pow hp.out.ne_zero]
            · rw [zero_add, hxa_eq, show (Algebra.norm F b * c⁻¹)⁻¹ * Algebra.norm F b = c by
                field_simp [hNb, hc0]]
              exact hcP
          · rw [hxa_eq]; field_simp [hNb, hc0]
      rw [hbij]
      split_ifs with hmem
      · have hmemP0 : a⁻¹ * Algebra.norm F b ∈ P0 :=
          mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero ha) hNb,
            (mem_primeSubfieldFinset_iff p _).mpr hmem⟩
        have hrew : P0.filter (fun c ↦ c ≠ a⁻¹ * Algebra.norm F b) =
            P0.erase (a⁻¹ * Algebra.norm F b) := by
          ext c; simp only [mem_filter, mem_erase]; tauto
        rw [hrew, card_erase_of_mem hmemP0, hP0card]
        omega
      · have hrew : P0.filter (fun c ↦ c ≠ a⁻¹ * Algebra.norm F b) = P0 := by
          rw [filter_eq_self]
          intro c hc heq
          apply hmem
          rw [← heq]
          exact (mem_primeSubfieldFinset_iff p c).mp (mem_erase.mp hc).2
        rw [hrew, hP0card]
    have hyb_card : #(S_all.filter fun q ↦ q.1 = -b) =
        if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then p - 2 else p - 1 := by
      have hbij : #(S_all.filter fun q ↦ q.1 = -b) =
          #(P0.filter fun c ↦ c ≠ (-a)⁻¹ * Algebra.norm F b) := by
        refine card_bij (fun q _ ↦ q.2⁻¹ * Algebra.norm F b) ?_ ?_ ?_
        · rintro ⟨y, x⟩ h
          rcases mem_filter.mp h with ⟨hS, rfl⟩
          rcases mem_filter.mp hS with ⟨_, hx0, hxa, hN₂, _⟩
          rw [hNneg] at hN₂
          refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hx0) hNb,
            mem_filter.mpr ⟨mem_univ _, hN₂⟩⟩, fun heq ↦ hxa ?_⟩
          have hinv : x⁻¹ = (-a)⁻¹ := mul_right_cancel₀ hNb heq
          rw [inv_injective hinv, neg_add_cancel]
        · rintro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hEq
          have hx : x₁ = x₂ := inv_injective (mul_right_cancel₀ hNb hEq)
          exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) hx
        · intro c hc
          rcases mem_filter.mp hc with ⟨hcP0, hca⟩
          rcases mem_erase.mp hcP0 with ⟨hc0, hcP_mem⟩
          have hcP : c ^ p = c := (mem_filter.mp hcP_mem).2
          let x := Algebra.norm F b * c⁻¹
          have hx0 : x ≠ 0 := mul_ne_zero hNb (inv_ne_zero hc0)
          have hxa0 : x + a ≠ 0 := fun h0 ↦ hca <| by
            have h1 : Algebra.norm F b * c⁻¹ = -a := add_eq_zero_iff_eq_neg.mp h0
            have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha
            calc c = (c * (Algebra.norm F b * c⁻¹)) * (-a)⁻¹ := by
                  rw [h1, mul_inv_cancel_right₀ hna0]
              _ = Algebra.norm F b * (-a)⁻¹ := by
                  rw [mul_comm (Algebra.norm F b) c⁻¹, mul_inv_cancel_left₀ hc0]
              _ = (-a)⁻¹ * Algebra.norm F b := mul_comm _ _
          refine ⟨(-b, x), ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              hx0, hxa0, ?_, ?_⟩, rfl⟩
            · rw [hNneg, show x⁻¹ * Algebra.norm F b = c by dsimp [x]; field_simp [hNb, hc0]]
              exact hcP
            · rw [neg_add_cancel, Algebra.norm_zero, mul_zero, zero_pow hp.out.ne_zero]
          · dsimp [x]; field_simp [hNb, hc0]
      rw [hbij]
      split_ifs with hmem
      · have hmem_neg : memPrimeSubfield p ((-a)⁻¹ * Algebra.norm F b) := by
          rw [inv_neg, neg_mul]; exact memPrimeSubfield_neg p hmem
        have hmemP0 : (-a)⁻¹ * Algebra.norm F b ∈ P0 :=
          mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr ha)) hNb,
            (mem_primeSubfieldFinset_iff p _).mpr hmem_neg⟩
        have hrew : P0.filter (fun c ↦ c ≠ (-a)⁻¹ * Algebra.norm F b) =
            P0.erase ((-a)⁻¹ * Algebra.norm F b) := by
          ext c; simp only [mem_filter, mem_erase]; tauto
        rw [hrew, card_erase_of_mem hmemP0, hP0card]
        omega
      · have hrew : P0.filter (fun c ↦ c ≠ (-a)⁻¹ * Algebra.norm F b) = P0 := by
          rw [filter_eq_self]
          intro c hc heq
          apply hmem
          have h1 : a⁻¹ * Algebra.norm F b = -c := by
            rw [heq, inv_neg, neg_mul, neg_neg]
          rw [h1]
          exact memPrimeSubfield_neg p ((mem_primeSubfieldFinset_iff p c).mp (mem_erase.mp hc).2)
        rw [hrew, hP0card]
    let T_all : Finset ((F × F) × E) := ((P0 ×ˢ P0) ×ˢ (univ : Finset E)).filter fun t ↦
      t.1.1 * Algebra.norm F (t.2 + b) - t.1.2 * Algebra.norm F t.2 = a
    have hT_all_val : #T_all =
        (p - 1) * Fintype.card F + (p - 1) * (p - 2) * (Fintype.card F + 1) -
          (if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then (p - 2) * Fintype.card F else 0) :=
      card_oddDennistonNormDiffPairs p hE ha hb0
    have hT_split : #T_all = #T_uvy +
        #(T_all.filter fun t ↦ t.2 = 0 ∨ t.2 = -b) := by
      have hpart := card_filter_add_card_filter_not (s := T_all)
        (fun t : (F × F) × E ↦ t.2 = 0 ∨ t.2 = -b)
      have h1 : T_all.filter (fun t : (F × F) × E ↦ ¬ (t.2 = 0 ∨ t.2 = -b)) = T_uvy := by
        ext ⟨⟨u, v⟩, y⟩
        simp only [T_all, T_uvy, E_rest, mem_filter, mem_product, mem_erase, mem_univ, not_or]
        tauto
      rw [h1] at hpart
      omega
    have hT_bdry : #(T_all.filter fun t ↦ t.2 = 0 ∨ t.2 = -b) =
        if memPrimeSubfield p (a⁻¹ * Algebra.norm F b) then 2 * (p - 1) else 0 := by
      have hdisj : Disjoint (T_all.filter fun t ↦ t.2 = 0) (T_all.filter fun t ↦ t.2 = -b) := by
        rw [disjoint_left]; rintro ⟨uv, y⟩ h1 h2
        exact hb0 (neg_eq_zero.mp ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2).symm)
      have hunion : (T_all.filter fun t ↦ t.2 = 0 ∨ t.2 = -b) =
          (T_all.filter fun t ↦ t.2 = 0) ∪ (T_all.filter fun t ↦ t.2 = -b) := by
        ext t; simp only [mem_filter, mem_union]; tauto
      rw [hunion, card_union_of_disjoint hdisj]
      split_ifs with hmem
      · have h0card : #(T_all.filter fun t ↦ t.2 = 0) = p - 1 := by
          have hbij : #(T_all.filter fun t ↦ t.2 = 0) = #P0 := by
            refine card_bij (fun t _ ↦ t.1.2) ?_ ?_ ?_
            · rintro ⟨⟨u, v⟩, y⟩ h
              exact (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1).2
            · rintro ⟨⟨u₁, v₁⟩, y₁⟩ h₁ ⟨⟨u₂, v₂⟩, y₂⟩ h₂ (rfl : v₁ = v₂)
              rcases mem_filter.mp h₁ with ⟨hT₁, rfl⟩
              rcases mem_filter.mp h₂ with ⟨hT₂, rfl⟩
              have heq₁ := (mem_filter.mp hT₁).2
              have heq₂ := (mem_filter.mp hT₂).2
              dsimp at heq₁ heq₂
              rw [zero_add, Algebra.norm_zero, mul_zero, sub_zero] at heq₁ heq₂
              exact Prod.ext (Prod.ext (mul_right_cancel₀ hNb (heq₁.trans heq₂.symm)) rfl) rfl
            · intro v hv
              have huP0 : a * (Algebra.norm F b)⁻¹ ∈ P0 := by
                refine mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero hNb),
                  (mem_primeSubfieldFinset_iff p _).mpr ?_⟩
                rw [show a * (Algebra.norm F b)⁻¹ = (a⁻¹ * Algebra.norm F b)⁻¹ by
                  field_simp [ha, hNb]]
                exact memPrimeSubfield_inv p hmem
              refine ⟨((a * (Algebra.norm F b)⁻¹, v), 0), ?_, rfl⟩
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨huP0, hv⟩,
                mem_univ _⟩, ?_⟩, rfl⟩
              dsimp
              rw [zero_add, Algebra.norm_zero, mul_zero, sub_zero, inv_mul_cancel_right₀ hNb]
          rw [hbij, hP0card]
        have hbcard : #(T_all.filter fun t ↦ t.2 = -b) = p - 1 := by
          have hbij : #(T_all.filter fun t ↦ t.2 = -b) = #P0 := by
            refine card_bij (fun t _ ↦ t.1.1) ?_ ?_ ?_
            · rintro ⟨⟨u, v⟩, y⟩ h
              exact (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1
            · rintro ⟨⟨u₁, v₁⟩, y₁⟩ h₁ ⟨⟨u₂, v₂⟩, y₂⟩ h₂ (rfl : u₁ = u₂)
              rcases mem_filter.mp h₁ with ⟨hT₁, rfl⟩
              rcases mem_filter.mp h₂ with ⟨hT₂, rfl⟩
              have heq₁ := (mem_filter.mp hT₁).2
              have heq₂ := (mem_filter.mp hT₂).2
              dsimp at heq₁ heq₂
              rw [neg_add_cancel, Algebra.norm_zero, mul_zero, zero_sub, hNneg] at heq₁ heq₂
              have hv : v₁ = v₂ := mul_right_cancel₀ hNb (neg_inj.mp (heq₁.trans heq₂.symm))
              exact Prod.ext (Prod.ext rfl hv) rfl
            · intro u hu
              have hvP0 : (-a) * (Algebra.norm F b)⁻¹ ∈ P0 := by
                refine mem_erase.mpr ⟨mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hNb),
                  (mem_primeSubfieldFinset_iff p _).mpr ?_⟩
                rw [show (-a) * (Algebra.norm F b)⁻¹ = -(a⁻¹ * Algebra.norm F b)⁻¹ by
                  field_simp [ha, hNb]]
                exact memPrimeSubfield_neg p (memPrimeSubfield_inv p hmem)
              refine ⟨((u, (-a) * (Algebra.norm F b)⁻¹), -b), ?_, rfl⟩
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu, hvP0⟩,
                mem_univ _⟩, ?_⟩, rfl⟩
              dsimp
              rw [neg_add_cancel, Algebra.norm_zero, mul_zero, zero_sub, hNneg]
              field_simp [hNb]
          rw [hbij, hP0card]
        rw [h0card, hbcard]; ring
      · have h0empty : T_all.filter (fun t ↦ t.2 = 0) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro ⟨⟨u, v⟩, y⟩ h hy0
          dsimp at hy0; subst hy0
          rcases mem_filter.mp h with ⟨hprod, heq⟩
          have hu : u ∈ P0 := (mem_product.mp (mem_product.mp hprod).1).1
          dsimp at heq
          rw [zero_add, Algebra.norm_zero, mul_zero, sub_zero] at heq
          apply hmem
          have hu0 : u ≠ 0 := ne_of_mem_erase hu
          have h1 : a⁻¹ * Algebra.norm F b = u⁻¹ := by
            calc a⁻¹ * Algebra.norm F b = a⁻¹ * (u⁻¹ * (u * Algebra.norm F b)) := by
                  rw [inv_mul_cancel_left₀ hu0]
              _ = a⁻¹ * (u⁻¹ * a) := by rw [heq]
              _ = u⁻¹ := by rw [mul_left_comm, inv_mul_cancel₀ ha, mul_one]
          rw [h1]
          exact memPrimeSubfield_inv p
            ((mem_primeSubfieldFinset_iff p u).mp (mem_erase.mp hu).2)
        have hbempty : T_all.filter (fun t ↦ t.2 = -b) = ∅ := by
          rw [filter_eq_empty_iff]
          rintro ⟨⟨u, v⟩, y⟩ h hyb
          dsimp at hyb; subst hyb
          rcases mem_filter.mp h with ⟨hprod, heq⟩
          have hv : v ∈ P0 := (mem_product.mp (mem_product.mp hprod).1).2
          dsimp at heq
          rw [neg_add_cancel, Algebra.norm_zero, mul_zero, zero_sub, hNneg] at heq
          apply hmem
          have hv0 : v ≠ 0 := ne_of_mem_erase hv
          have h1 : a⁻¹ * Algebra.norm F b = -v⁻¹ := by
            have heq' : v * Algebra.norm F b = -a := neg_eq_iff_eq_neg.mp heq
            calc a⁻¹ * Algebra.norm F b = a⁻¹ * (v⁻¹ * (v * Algebra.norm F b)) := by
                  rw [inv_mul_cancel_left₀ hv0]
              _ = a⁻¹ * (v⁻¹ * (-a)) := by rw [heq']
              _ = -(v⁻¹ * (a⁻¹ * a)) := by ring
              _ = -v⁻¹ := by rw [inv_mul_cancel₀ ha, mul_one]
          rw [h1]
          exact memPrimeSubfield_neg p
            (memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p v).mp (mem_erase.mp hv).2))
        rw [h0empty, hbempty, card_empty]
    have hrest_bij : #(S_all.filter fun q ↦ q.1 ≠ 0 ∧ q.1 ≠ -b) = #T_uvy := by
      refine card_bij (fun q _ ↦ ((((q.2 + a)⁻¹ * Algebra.norm F (q.1 + b))⁻¹,
          (q.2⁻¹ * Algebra.norm F q.1)⁻¹), q.1)) ?_ ?_ ?_
      · rintro ⟨y, x⟩ h
        rcases mem_filter.mp h with ⟨hS, hy0, hyb⟩
        rcases mem_filter.mp hS with ⟨_, hx0, hxa, hxP, hxaP⟩
        have hNy : Algebra.norm F y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0
        have hNyb : Algebra.norm F (y + b) ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE _).not.mpr fun h0 ↦
            hyb (eq_neg_of_add_eq_zero_left h0)
        have huP0 : ((x + a)⁻¹ * Algebra.norm F (y + b))⁻¹ ∈ P0 :=
          mem_erase.mpr ⟨inv_ne_zero (mul_ne_zero (inv_ne_zero hxa) hNyb),
            (mem_primeSubfieldFinset_iff p _).mpr
              (memPrimeSubfield_inv p ((memPrimeSubfield_iff_pow_eq p _).mpr hxaP))⟩
        have hvP0 : (x⁻¹ * Algebra.norm F y)⁻¹ ∈ P0 :=
          mem_erase.mpr ⟨inv_ne_zero (mul_ne_zero (inv_ne_zero hx0) hNy),
            (mem_primeSubfieldFinset_iff p _).mpr
              (memPrimeSubfield_inv p ((memPrimeSubfield_iff_pow_eq p _).mpr hxP))⟩
        have hy_rest : y ∈ E_rest := mem_erase.mpr ⟨hyb, mem_erase.mpr ⟨hy0, mem_univ _⟩⟩
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨huP0, hvP0⟩, hy_rest⟩, ?_⟩
        field_simp [hNyb, hNy]
        ring
      · rintro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hEq
        have hy : y₁ = y₂ := congrArg Prod.snd hEq
        subst hy
        have hv : (x₁⁻¹ * Algebra.norm F y₁)⁻¹ = (x₂⁻¹ * Algebra.norm F y₁)⁻¹ :=
          congrArg (fun t ↦ t.1.2) hEq
        have hNy : Algebra.norm F y₁ ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE y₁).not.mpr (mem_filter.mp h₁).2.1
        exact Prod.ext rfl (inv_injective (mul_right_cancel₀ hNy (inv_injective hv)))
      · rintro ⟨⟨u, v⟩, y⟩ h
        rcases mem_filter.mp h with ⟨hprod, huv_eq⟩
        rcases mem_product.mp hprod with ⟨huv_prod, hy_rest⟩
        rcases mem_product.mp huv_prod with ⟨hu, hv⟩
        rcases mem_erase.mp hy_rest with ⟨hyb, hy_er0⟩
        have hy0 : y ≠ 0 := ne_of_mem_erase hy_er0
        have hu0 : u ≠ 0 := ne_of_mem_erase hu
        have hv0 : v ≠ 0 := ne_of_mem_erase hv
        have hNy : Algebra.norm F y ≠ 0 := (norm_eq_zero_iff (F := F) (E := E) hE y).not.mpr hy0
        have hNyb : Algebra.norm F (y + b) ≠ 0 :=
          (norm_eq_zero_iff (F := F) (E := E) hE _).not.mpr fun h0 ↦
            hyb (eq_neg_of_add_eq_zero_left h0)
        let x := v * Algebra.norm F y
        have hx0 : x ≠ 0 := mul_ne_zero hv0 hNy
        have hxa_eq : x + a = u * Algebra.norm F (y + b) := by dsimp [x]; linear_combination -huv_eq
        have hxa : x + a ≠ 0 := by rw [hxa_eq]; exact mul_ne_zero hu0 hNyb
        refine ⟨(y, x), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
            hx0, hxa, ?_, ?_⟩, hy0, hyb⟩
          · rw [← memPrimeSubfield_iff_pow_eq p,
              show x⁻¹ * Algebra.norm F y = v⁻¹ by dsimp [x]; field_simp [hv0, hNy]]
            exact memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p v).mp (mem_erase.mp hv).2)
          · rw [← memPrimeSubfield_iff_pow_eq p, hxa_eq,
              show (u * Algebra.norm F (y + b))⁻¹ * Algebra.norm F (y + b) = u⁻¹ by
                field_simp [hu0, hNyb]]
            exact memPrimeSubfield_inv p ((mem_primeSubfieldFinset_iff p u).mp (mem_erase.mp hu).2)
        · refine Prod.ext (Prod.ext ?_ ?_) rfl
          · rw [hxa_eq]; field_simp [hu0, hNyb]
          · dsimp [x]; field_simp [hv0, hNy]
    rw [hdiff_all, hS_split, hrest_bij, hy0_card, hyb_card]
    rw [hT_bdry, hT_all_val] at hT_split
    split_ifs with hmem
    · simp only [hmem, ↓reduceIte] at hT_split
      exact oddDenniston_diff_arith_mem p hp2 hp_le_q hT_split
    · simp only [hmem, ↓reduceIte, Nat.sub_zero, add_zero] at hT_split
      rw [← hT_split]
      exact oddDenniston_diff_arith_notMem p hp2

/-- **Odd-characteristic Denniston partial difference set theorem**
(Davis–Huczynska–Johnson–Polhill): for a prime `p` and quadratic extension `E / F` of finite
fields (`CharP F p`, `|E| = |F| ^ 2`), `oddDennistonFinset p F E` is an additive partial difference
set in `F × E` with parameters `(|F| ^ 3, (|F| - 1) * ((p - 1) * (|F| + 1) + 1),
|F| - p + (p * |F| - |F| + p) * (p - 2), (p * |F| - |F| + p) * (p - 1))`. -/
theorem isPartialDifferenceSet_oddDennistonFinset
    (hE : Fintype.card E = Fintype.card F ^ 2) :
    (oddDennistonFinset p F E).IsPartialDifferenceSet
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) * ((p - 1) * (Fintype.card F + 1) + 1))
      (Fintype.card F - p + (p * Fintype.card F - Fintype.card F + p) * (p - 2))
      ((p * Fintype.card F - Fintype.card F + p) * (p - 1)) := by
  classical
  refine ⟨by rw [Fintype.card_prod, hE]; ring, card_oddDennistonFinset p hE, ?_⟩
  rintro ⟨a, b⟩ hab
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h0 ↦ hab (Prod.ext rfl h0)
    have hnot : ((0 : F), b) ∉ oddDennistonFinset p F E := by simp
    exact ⟨fun hmem ↦ (hnot hmem).elim, fun _ ↦ card_oddDennistonFinset_diff_a0 p hE hb⟩
  · have hdiff := card_oddDennistonFinset_diff_a_ne_zero p hE ha b
    constructor
    · intro hmem
      have hP := ((mem_oddDennistonFinset_iff p (a, b)).mp hmem).2
      simpa [hP] using hdiff
    · intro hnot
      have hP : ¬ memPrimeSubfield p (a⁻¹ * Algebra.norm F b) :=
        fun h ↦ hnot ((mem_oddDennistonFinset_iff p (a, b)).mpr ⟨ha, h⟩)
      simpa [hP] using hdiff

/-- `oddDennistonFinset p F E` is a regular partial difference set in `(F × E, +)`. -/
theorem isRegularPDS_oddDennistonFinset (hE : Fintype.card E = Fintype.card F ^ 2) :
    (oddDennistonFinset p F E).IsRegularPDS
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) * ((p - 1) * (Fintype.card F + 1) + 1))
      (Fintype.card F - p + (p * Fintype.card F - Fintype.card F + p) * (p - 2))
      ((p * Fintype.card F - Fintype.card F + p) * (p - 1)) :=
  ⟨isPartialDifferenceSet_oddDennistonFinset p hE,
    zero_notMem_oddDennistonFinset p, isNegClosed_oddDennistonFinset p hE⟩

/-- `oddDennistonFinset p F E` is a Type II regular partial difference set in `(F × E, +)`. -/
theorem isTypeIIPDS_oddDennistonFinset (hE : Fintype.card E = Fintype.card F ^ 2) :
    (oddDennistonFinset p F E).IsTypeIIPDS
      (Fintype.card F ^ 3)
      ((Fintype.card F - 1) * ((p - 1) * (Fintype.card F + 1) + 1))
      (Fintype.card F - p + (p * Fintype.card F - Fintype.card F + p) * (p - 2))
      ((p * Fintype.card F - Fintype.card F + p) * (p - 1)) := by
  refine ⟨isRegularPDS_oddDennistonFinset p hE, ?_⟩
  have hp_le_q : p ≤ Fintype.card F := prime_le_card_field p (F := F)
  have hdisc := isSquare_pdsDiscriminant_denniston (q := Fintype.card F) (m := p)
    hp.out.two_le hp_le_q
  have hp1 : 1 ≤ p := hp.out.pos
  have hle_pq : Fintype.card F ≤ p * Fintype.card F := Nat.le_mul_of_pos_left _ hp1
  have harc : (p - 1) * (Fintype.card F + 1) + 1 = p * Fintype.card F - Fintype.card F + p := by
    zify [hp1, hp_le_q, hle_pq]; ring
  have harc' : (Fintype.card F + 1) * (p - 1) + 1 = p * Fintype.card F - Fintype.card F + p := by
    rw [mul_comm]; exact harc
  rw [harc', mul_comm (p * Fintype.card F - Fintype.card F + p) (Fintype.card F - 1)] at hdisc
  rwa [harc]

/-- Expanded prime-power form of the odd-characteristic Denniston Type II PDS theorem for
`|F| = p ^ m` and `|E| = p ^ (2 * m)`. -/
theorem isTypeIIPDS_oddDennistonFinset_pow {m : ℕ}
    (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = p ^ (2 * m)) :
    (oddDennistonFinset p F E).IsTypeIIPDS
      (p ^ (3 * m))
      ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
      (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
      ((p ^ (m + 1) - p ^ m + p) * (p - 1)) := by
  have hcard : Fintype.card E = Fintype.card F ^ 2 := by
    rw [hE, hF, ← pow_mul, mul_comm 2 m]
  have hII := isTypeIIPDS_oddDennistonFinset p hcard
  have hv : (p ^ m) ^ 3 = p ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have hp1 : 1 ≤ p := hp.out.pos
  have hpm : p ^ m ≤ p ^ m * p := Nat.le_mul_of_pos_right _ hp1
  have h1 : (p - 1) * (p ^ m + 1) + 1 = p ^ (m + 1) - p ^ m + p := by
    rw [pow_succ]; zify [hp1, hpm]; ring
  have h2 : p * p ^ m - p ^ m + p = p ^ (m + 1) - p ^ m + p := by
    rw [pow_succ, mul_comm p (p ^ m)]
  rwa [hF, hv, h1, h2, mul_comm (p ^ m - 1) (p ^ (m + 1) - p ^ m + p)] at hII

end OddDennistonPDS

section FrobeniusStabilizer

variable (p : ℕ) [hp : Fact p.Prime]

/-- Simultaneous `p ^ k`-power Frobenius additive automorphism `(x, y) ↦ (x ^ p ^ k, y ^ p ^ k)`
on `F × E`. -/
noncomputable def oddDennistonFrobeniusAddAut (F E : Type*) [Field F] [Fintype F] [CharP F p]
    [Field E] [Fintype E] [CharP E p] (k : ℕ) : AddAut (F × E) :=
  AddEquiv.prodCongr (iterateFrobeniusEquiv F p k).toAddEquiv
    (iterateFrobeniusEquiv E p k).toAddEquiv

@[simp, grind =]
lemma oddDennistonFrobeniusAddAut_apply {F E : Type*} [Field F] [Fintype F] [CharP F p]
    [Field E] [Fintype E] [CharP E p] (k : ℕ) (q : F × E) :
    oddDennistonFrobeniusAddAut p F E k q = (q.1 ^ p ^ k, q.2 ^ p ^ k) := rfl

/-- For every `k : ℕ`, `oddDennistonFrobeniusAddAut p F E k` fixes `oddDennistonFinset p F E`
setwise. -/
theorem map_oddDennistonFrobeniusAddAut_oddDennistonFinset
    {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    [Field E] [Fintype E] [CharP E p] [Algebra F E]
    (hE : Fintype.card E = Fintype.card F ^ 2) (k : ℕ) :
    (oddDennistonFinset p F E).map (oddDennistonFrobeniusAddAut p F E k).toEmbedding =
      oddDennistonFinset p F E := by
  have hnorm_pow : ∀ y : E, Algebra.norm F (y ^ p ^ k) = (Algebra.norm F y) ^ p ^ k := by
    intro y
    apply (algebraMap F E).injective
    rw [algebraMap_norm_eq_pow_succ (F := F) (E := E) hE (y ^ p ^ k), map_pow,
      algebraMap_norm_eq_pow_succ (F := F) (E := E) hE y,
      ← pow_mul, ← pow_mul, mul_comm (p ^ k) (Fintype.card F + 1)]
  have hmem_iff : ∀ q : F × E,
      oddDennistonFrobeniusAddAut p F E k q ∈ oddDennistonFinset p F E ↔
        q ∈ oddDennistonFinset p F E := by
    rintro ⟨x, y⟩
    simp only [oddDennistonFrobeniusAddAut_apply, mem_oddDennistonFinset_iff,
      pow_ne_zero_iff (pow_ne_zero k hp.out.ne_zero)]
    refine and_congr_right fun _ ↦ ?_
    rw [hnorm_pow, ← inv_pow, ← mul_pow, memPrimeSubfield_iff_pow_eq, memPrimeSubfield_iff_pow_eq,
      ← pow_mul, mul_comm (p ^ k) p, pow_mul]
    exact (iterateFrobeniusEquiv F p k).injective.eq_iff
  ext q
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨q', hq', rfl⟩; exact (hmem_iff q').mpr hq'
  · intro hq
    refine ⟨(oddDennistonFrobeniusAddAut p F E k).symm q, ?_,
      (oddDennistonFrobeniusAddAut p F E k).apply_symm_apply q⟩
    exact (hmem_iff _).mp (by rwa [(oddDennistonFrobeniusAddAut p F E k).apply_symm_apply q])

/-- When `|F| = p ^ (p * t)` and `|E| = p ^ (2 * (p * t))`, the simultaneous `p ^ (2 * t)`-power
Frobenius automorphism has order dividing `p`:
`p • oddDennistonFrobeniusAddAut p F E (2 * t) = 0`. -/
theorem oddDennistonFrobeniusAddAut_nsmul_prime_eq_zero
    {F E : Type*} [Field F] [Fintype F] [CharP F p] [Field E] [Fintype E] [CharP E p]
    {t : ℕ} (hF : Fintype.card F = p ^ (p * t)) (hE : Fintype.card E = p ^ (2 * (p * t))) :
    p • oddDennistonFrobeniusAddAut p F E (2 * t) = 0 := by
  have hnsmul_apply : ∀ (j : ℕ) (q : F × E),
      (j • oddDennistonFrobeniusAddAut p F E (2 * t)) q =
        (q.1 ^ p ^ (2 * t * j), q.2 ^ p ^ (2 * t * j)) := by
    intro j
    induction j with
    | zero => intro q; simp
    | succ j ih =>
      intro q
      rw [succ_nsmul, AddAut.add_apply, ih, oddDennistonFrobeniusAddAut_apply]
      have hexp : 2 * t + 2 * t * j = 2 * t * (j + 1) := by ring
      ext <;> dsimp <;> rw [← pow_mul, ← pow_add, hexp]
  ext q
  · rw [hnsmul_apply, AddAut.zero_apply]
    have hexp : p ^ (2 * t * p) = (Fintype.card F) ^ 2 := by
      rw [hF, ← pow_mul, show p * t * 2 = 2 * t * p by ring]
    rw [hexp, sq, pow_mul, FiniteField.pow_card, FiniteField.pow_card]
  · rw [hnsmul_apply, AddAut.zero_apply]
    have hexp : p ^ (2 * t * p) = Fintype.card E := by
      rw [hE, show 2 * (p * t) = 2 * t * p by ring]
    rw [hexp, FiniteField.pow_card]

end FrobeniusStabilizer

end Finset
