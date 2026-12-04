module

public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
public import TauCeti.InformationTheory.Coding.Reindex
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.TypeII
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Weight Distribution and Dodecad Projection for `[24, 12, 8]` Type II Binary Codes

This module establishes the Pless power-moment weight enumerator formulas and the dodecad
coordinate-projection structure for arbitrary `[24, 12, 8]` Type II binary linear codes:

1. **Exact weight distribution and dodecad existence**:
   Using linear surjectivity of single-coordinate and two-coordinate evaluations on `C = C^⊥`, we
   compute `∑_{c ∈ C} w(c) = 49152` and `∑_{c ∈ C} w(c)(w(c) - 1) = 565248`, deducing `A_8 = 759`,
   `A_12 = 2576`, `A_16 = 759`, and the existence of a dodecad (`hammingNorm d = 12`).
2. **Dodecad projection structure**:
   Aligning a dodecad with `{0..11}` places both `leftDodecad = (1^12 | 0^12)` and
   `rightDodecad = (0^12 | 1^12)` in `C`, identifies the left projection of `C` with the
   11-dimensional even-weight code on `Fin 12`, and attaches to every even-weight vector `x` on
   `Fin 12` a unique `y` on `Fin 12` with `y 11 = 0` and `Fin.append x y ∈ C`.

## Main declarations

* `TauCeti.BinaryGolay.finrank_eq_twelve_of_isTypeII`,
  `TauCeti.BinaryGolay.card_eq_4096_of_isTypeII`,
  `TauCeti.BinaryGolay.hammingNorm_mem_of_isTypeII`.
* `TauCeti.BinaryGolay.card_weight_eight_of_isTypeII`,
  `TauCeti.BinaryGolay.card_weight_twelve_of_isTypeII`,
  `TauCeti.BinaryGolay.exists_dodecad_of_isTypeII`.
* `TauCeti.BinaryGolay.leftDodecad`, `TauCeti.BinaryGolay.rightDodecad`,
  `TauCeti.BinaryGolay.exists_unique_right_of_even_left`,
  `TauCeti.BinaryGolay.hammingNorm_right_eq_six_of_left_two`.
-/

public section

open Function Matrix Module Submodule
open scoped BigOperators

namespace TauCeti.BinaryGolay

private lemma zmod2_dichotomy : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private lemma zmod2_eq_one_of_ne_zero {b : ZMod 2} (hb : b ≠ 0) : b = 1 :=
  (zmod2_dichotomy b).resolve_left hb

private lemma pi_add_self_eq_zero {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (u i)

private lemma pi_eq_of_add_eq_zero {ι : Type*} {u v : ι → ZMod 2} (h : u + v = 0) : u = v := by
  ext i; exact CharTwo.add_eq_zero.mp (congrFun h i)

/-! ### 1. Exact weight distribution and dodecad existence for `[24, 12, 8]` Type II codes -/

section WeightDistribution

/-- Every Type II binary code on `Fin 24` has dimension `12` over `ZMod 2`. -/
theorem finrank_eq_twelve_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) :
    Module.finrank (ZMod 2) C = 12 := by
  have h := hC.isSelfDual.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h
  omega

/-- Every Type II binary code on `Fin 24` has cardinality `4096`. -/
theorem card_eq_4096_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) :
    Nat.card C = 4096 := by
  have hnat := hC.isSelfDual.natCard_eq
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, Fintype.card_fin] at hnat
  norm_num at hnat
  exact hnat

/-- Complementarity of Hamming weight under adding the all-ones vector in `(ZMod 2)^n`. -/
theorem hammingNorm_one_add {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm ((1 : Fin n → ZMod 2) + x) + hammingNorm x = n := by
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  have hpt : ∀ i : Fin n,
      (if ((1 : Fin n → ZMod 2) + x) i ≠ 0 then 1 else 0) +
        (if x i ≠ 0 then 1 else 0) = 1 := by
    intro i
    change (if 1 + x i ≠ 0 then 1 else 0) + (if x i ≠ 0 then 1 else 0) = 1
    rcases zmod2_dichotomy (x i) with h | h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
  simp

/-- Every codeword of a `[24, 12, 8]` Type II binary code has Hamming weight in
`{0, 8, 12, 16, 24}`. -/
theorem hammingNorm_mem_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    {c : Fin 24 → ZMod 2} (hc : c ∈ C) :
    hammingNorm c ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
  have hdvd : 4 ∣ hammingNorm c := BinaryCode.isDoublyEven_iff.mp hC.isDoublyEven c hc
  have hle24 : hammingNorm c ≤ 24 := by
    simpa using hammingNorm_le_card_fintype (x := c)
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hge8 : 8 ≤ hammingNorm c := hmin c hc hc0
    by_cases hc1 : c = 1
    · subst hc1
      have h24 : hammingNorm (1 : Fin 24 → ZMod 2) = 24 := by
        simpa using hammingNorm_one_add (0 : Fin 24 → ZMod 2)
      simp [h24]
    · have hone_add_mem : (1 : Fin 24 → ZMod 2) + c ∈ C :=
        C.add_mem (BinaryCode.one_mem_of_isSelfDual hC.isSelfDual) hc
      have hone_add_ne : (1 : Fin 24 → ZMod 2) + c ≠ 0 := by
        intro h0
        apply hc1
        ext i
        have hi : (1 : ZMod 2) + c i = 0 := congrFun h0 i
        rcases zmod2_dichotomy (c i) with hci | hci
        · rw [hci] at hi; exact absurd hi (by decide)
        · exact hci
      have hge8' : 8 ≤ hammingNorm ((1 : Fin 24 → ZMod 2) + c) :=
        hmin _ hone_add_mem hone_add_ne
      have hsum := hammingNorm_one_add c
      have hle16 : hammingNorm c ≤ 16 := by omega
      obtain ⟨k, hk⟩ := hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

private lemma card_coord_eq_one_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)} [Fintype C]
    (hC : BinaryCode.IsTypeII C) (i : Fin 24) :
    (Finset.univ.filter fun c : C ↦ c.1 i ≠ 0).card = 2048 := by
  classical
  let v₁ : C := ⟨1, BinaryCode.one_mem_of_isSelfDual hC.isSelfDual⟩
  let S₀ : Finset C := Finset.univ.filter fun c : C ↦ c.1 i = 0
  let S₁ : Finset C := Finset.univ.filter fun c : C ↦ c.1 i ≠ 0
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun c _ ↦ c + v₁) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change c.1 i + 1 ≠ 0
      rw [hc.2, zero_add]; decide
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨c + v₁, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change c.1 i + 1 = 0
        rw [zmod2_eq_one_of_ne_zero hc.2]; decide
      · ext j
        change c.1 j + 1 + 1 = c.1 j
        rcases zmod2_dichotomy (c.1 j) with h | h <;> rw [h] <;> decide
  have htot : S₀.card + S₁.card = Fintype.card C := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
      (p := fun c : C ↦ c.1 i = 0)
    rw [Finset.card_univ] at h
    exact h
  have hcard : Fintype.card C = 4096 := by
    simpa [Nat.card_eq_fintype_card] using card_eq_4096_of_isTypeII hC
  change S₁.card = 2048
  omega

private lemma first_moment_hammingNorm {C : LinearCode (ZMod 2) (Fin 24)} [Fintype C]
    (hC : BinaryCode.IsTypeII C) :
    ∑ c : C, hammingNorm c.1 = 49152 := by
  have hexpand : ∀ c : C, hammingNorm c.1 = ∑ i : Fin 24, if c.1 i ≠ 0 then 1 else 0 :=
    fun _ ↦ by simp [hammingNorm, Finset.card_filter]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hcol : ∀ i : Fin 24, (∑ x : C, if x.1 i ≠ 0 then 1 else 0) = 2048 := by
    intro i
    rw [← Finset.card_filter]
    exact card_coord_eq_one_of_isTypeII hC i
  rw [Finset.sum_congr rfl fun i _ ↦ hcol i]
  simp

private lemma surjective_pair_eval_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    {i j : Fin 24} (hij : i ≠ j) :
    Function.Surjective (fun c : C ↦ (c.1 i, c.1 j)) := by
  let φ : C →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    { toFun := fun c ↦ (c.1 i, c.1 j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change Function.Surjective φ
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  have hex_ann : ∃ a b : ZMod 2, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ c : C, a * c.1 i + b * c.1 j = 0 := by
    by_contra! hall
    obtain ⟨c₁, hc₁⟩ := hall 1 0 (Or.inl one_ne_zero)
    obtain ⟨c₂, hc₂⟩ := hall 0 1 (Or.inr one_ne_zero)
    obtain ⟨c₃, hc₃⟩ := hall 1 1 (Or.inl one_ne_zero)
    simp only [one_mul, zero_mul, add_zero, zero_add] at hc₁ hc₂ hc₃
    have hspan : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨u, v⟩ -
      have hi1 : c₁.1 i = 1 := zmod2_eq_one_of_ne_zero hc₁
      have hj2 : c₂.1 j = 1 := zmod2_eq_one_of_ne_zero hc₂
      by_cases hj1 : c₁.1 j = 0
      · by_cases hi2 : c₂.1 i = 0
        · refine ⟨u • c₁ + v • c₂, ?_⟩
          ext <;> simp [φ, hi1, hj1, hi2, hj2]
        · have hi2' : c₂.1 i = 1 := zmod2_eq_one_of_ne_zero hi2
          refine ⟨(u - v) • c₁ + v • c₂, ?_⟩
          ext <;> simp [φ, hi1, hj1, hi2', hj2]
      · have hj1' : c₁.1 j = 1 := zmod2_eq_one_of_ne_zero hj1
        by_cases hi2 : c₂.1 i = 0
        · refine ⟨u • c₁ + (v - u) • c₂, ?_⟩
          ext <;> simp [φ, hi1, hj1', hi2, hj2]
        · have hc3_cases : (c₃.1 i = 1 ∧ c₃.1 j = 0) ∨ (c₃.1 i = 0 ∧ c₃.1 j = 1) := by
            rcases zmod2_dichotomy (c₃.1 i) with h3i | h3i <;>
              rcases zmod2_dichotomy (c₃.1 j) with h3j | h3j
            · exfalso; apply hc₃; simp [h3i, h3j]
            · exact Or.inr ⟨h3i, h3j⟩
            · exact Or.inl ⟨h3i, h3j⟩
            · exfalso; apply hc₃; rw [h3i, h3j]; decide
          rcases hc3_cases with ⟨h3i, h3j⟩ | ⟨h3i, h3j⟩
          · refine ⟨v • c₁ + (u - v) • c₃, ?_⟩
            ext <;> simp [φ, hi1, hj1', h3i, h3j]
          · refine ⟨u • c₁ + (v - u) • c₃, ?_⟩
            ext <;> simp [φ, hi1, hj1', h3i, h3j]
    exact hne_top hspan
  obtain ⟨a, b, hab_ne, hann⟩ := hex_ann
  let w : Fin 24 → ZMod 2 := a • Pi.single i 1 + b • Pi.single j 1
  have hw_ne : w ≠ 0 := by
    rcases hab_ne with ha | hb
    · intro h0
      have hi := congrFun h0 i
      change a * (Pi.single i (1 : ZMod 2) : Fin 24 → ZMod 2) i +
        b * (Pi.single j (1 : ZMod 2) : Fin 24 → ZMod 2) i = 0 at hi
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_one, mul_zero, add_zero] at hi
      exact ha hi
    · intro h0
      have hj := congrFun h0 j
      change a * (Pi.single i (1 : ZMod 2) : Fin 24 → ZMod 2) j +
        b * (Pi.single j (1 : ZMod 2) : Fin 24 → ZMod 2) j = 0 at hj
      rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, zero_add, mul_one] at hj
      exact hb hj
  have hw_dual : w ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have h := hann ⟨c, hc⟩
    simpa [w, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, mul_comm] using h
  have hwC : w ∈ C := hC.isSelfDual.euclideanDual_eq ▸ hw_dual
  have hsingle : ∀ (u : ZMod 2) (k : Fin 24),
      hammingNorm (u • Pi.single k (1 : ZMod 2)) ≤ 1 := by
    intro u k
    rw [hammingNorm]
    refine (Finset.card_le_card (t := {k}) ?_).trans (by simp)
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_singleton]
    by_contra hmk
    exact hm.2 (by simp [Pi.single_eq_of_ne hmk])
  have hw_wt_le : hammingNorm w ≤ 2 :=
    (hammingNorm_add_le _ _).trans (add_le_add (hsingle a i) (hsingle b j))
  have hw_ge8 := hmin w hwC hw_ne
  omega

private lemma card_pair_eq_one_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)} [Fintype C]
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    {i j : Fin 24} (hij : i ≠ j) :
    (Finset.univ.filter fun c : C ↦ c.1 i ≠ 0 ∧ c.1 j ≠ 0).card = 1024 := by
  classical
  let φ : C →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    { toFun := fun c ↦ (c.1 i, c.1 j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := surjective_pair_eval_of_isTypeII hC hmin hij
  have hrng : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrng, finrank_top, finrank_eq_twelve_of_isTypeII hC] at hdim_sum
  have hdim2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by simp
  rw [hdim2] at hdim_sum
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = 10 := by omega
  have hker_card : Fintype.card (LinearMap.ker φ) = 1024 := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ)
    rw [Nat.card_eq_fintype_card (α := LinearMap.ker φ), Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card, hker_dim] at hnat
    norm_num at hnat
    convert hnat
    exact LinearMap.mem_ker
  obtain ⟨c₀, hc₀⟩ := hsurj (1, 1)
  have hbij : (Finset.univ.filter fun c : C ↦ c.1 i ≠ 0 ∧ c.1 j ≠ 0).card =
      (Finset.univ : Finset (LinearMap.ker φ)).card := by
    refine Finset.card_bij
      (fun c hc ↦ ⟨c - c₀, by
        rw [Finset.mem_filter] at hc
        rw [LinearMap.mem_ker, map_sub, hc₀, sub_eq_zero]
        exact Prod.ext (zmod2_eq_one_of_ne_zero hc.2.1) (zmod2_eq_one_of_ne_zero hc.2.2)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ _ c₂ _ h ↦ sub_left_inj.mp (congrArg Subtype.val h))
      ?_
    intro k _
    refine ⟨k.1 + c₀, ?_, by ext; simp⟩
    rw [Finset.mem_filter]
    have hk0 : φ k.1 = (0, 0) := k.2
    have hki : k.1.1 i = 0 := congrArg Prod.fst hk0
    have hkj : k.1.1 j = 0 := congrArg Prod.snd hk0
    have hc₀i : c₀.1 i = 1 := congrArg Prod.fst hc₀
    have hc₀j : c₀.1 j = 1 := congrArg Prod.snd hc₀
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · change k.1.1 i + c₀.1 i ≠ 0; rw [hki, hc₀i]; decide
    · change k.1.1 j + c₀.1 j ≠ 0; rw [hkj, hc₀j]; decide
  rw [hbij, Finset.card_univ, hker_card]

private lemma second_moment_hammingNorm {C : LinearCode (ZMod 2) (Fin 24)} [Fintype C]
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    ∑ c : C, hammingNorm c.1 * (hammingNorm c.1 - 1) = 565248 := by
  have hpt : ∀ x : Fin 24 → ZMod 2,
      hammingNorm x * (hammingNorm x - 1) =
        ∑ i : Fin 24, ∑ j ∈ Finset.univ.erase i,
          if x i ≠ 0 ∧ x j ≠ 0 then 1 else 0 := by
    intro x
    let S := Finset.univ.filter fun i : Fin 24 ↦ x i ≠ 0
    have hS : hammingNorm x = S.card := rfl
    rw [hS]
    have h1 : ∀ i : Fin 24,
        (∑ j ∈ Finset.univ.erase i, if x i ≠ 0 ∧ x j ≠ 0 then 1 else 0) =
          if x i ≠ 0 then (S.erase i).card else 0 := by
      intro i
      by_cases hxi : x i ≠ 0
      · rw [ite_eq_left hxi]
        have hstep : (∑ j ∈ Finset.univ.erase i, if x i ≠ 0 ∧ x j ≠ 0 then 1 else 0) =
            ∑ j ∈ Finset.univ.erase i, if x j ≠ 0 then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ if_congr ⟨And.right, fun h ↦ ⟨hxi, h⟩⟩ rfl rfl
        rw [hstep, ← Finset.card_filter]
        congr 1
        ext j
        simp [S, Finset.mem_erase]
      · rw [ite_eq_right hxi]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hxi h.1
    simp_rw [h1]
    rw [← Finset.sum_filter]
    have hScard : ∀ i ∈ S, (S.erase i).card = S.card - 1 :=
      fun i hi ↦ Finset.card_erase_of_mem hi
    rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin 24,
      (∑ c : C, ∑ j ∈ Finset.univ.erase i, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0) =
        23 * 1024 := by
    intro i
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.univ.erase i,
        (∑ c : C, if c.1 i ≠ 0 ∧ c.1 j ≠ 0 then 1 else 0) = 1024 := by
      intro j hj
      rw [← Finset.card_filter]
      exact card_pair_eq_one_of_isTypeII hC hmin (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ houter i]
  simp

private lemma weight_counts_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    Nat.card {c : C // hammingNorm c.1 = 8} = 759 ∧
    Nat.card {c : C // hammingNorm c.1 = 12} = 2576 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let S (k : ℕ) : Finset C := Finset.univ.filter fun c : C ↦ hammingNorm c.1 = k
  let v₁ : C := ⟨1, BinaryCode.one_mem_of_isSelfDual hC.isSelfDual⟩
  have hcardC : Fintype.card C = 4096 := by
    simpa [Nat.card_eq_fintype_card] using card_eq_4096_of_isTypeII hC
  have hS0 : (S 0).card = 1 := by
    have h_eq : S 0 = {(0 : C)} := by
      ext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hammingNorm_eq_zero, Subtype.ext_iff, ZeroMemClass.coe_zero]
    rw [h_eq, Finset.card_singleton]
  have hS24 : (S 24).card = 1 := by
    have h_eq : S 24 = {v₁} := by
      ext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h24 ↦ ?_, ?_⟩
      · ext i
        have h0 : hammingNorm ((1 : Fin 24 → ZMod 2) + c.1) = 0 := by
          have := hammingNorm_one_add c.1; omega
        have hi := congrFun (hammingNorm_eq_zero.mp h0) i
        change (1 : ZMod 2) + c.1 i = 0 at hi
        rcases zmod2_dichotomy (c.1 i) with hc | hc
        · rw [hc] at hi; exact absurd hi (by decide)
        · exact hc
      · rintro rfl; simpa [v₁] using hammingNorm_one_add (0 : Fin 24 → ZMod 2)
    rw [h_eq, Finset.card_singleton]
  have h8_16 : (S 8).card = (S 16).card := by
    refine Finset.card_bij (fun c _ ↦ v₁ + c) ?_ (fun _ _ _ _ h ↦ add_left_cancel h) ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      have hsum := hammingNorm_one_add c.1
      exact ⟨Finset.mem_univ _, by change hammingNorm (1 + c.1) = 16; omega⟩
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨v₁ + c, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hsum := hammingNorm_one_add c.1
        exact ⟨Finset.mem_univ _, by change hammingNorm (1 + c.1) = 8; omega⟩
      · ext j
        change (1 : ZMod 2) + (1 + c.1 j) = c.1 j
        rcases zmod2_dichotomy (c.1 j) with h | h <;> rw [h] <;> decide
  have hdisj : ∀ {a b : ℕ}, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab; rw [Finset.disjoint_left]; intro c ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hunion : (Finset.univ : Finset C) = S 0 ∪ S 8 ∪ S 12 ∪ S 16 ∪ S 24 := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, S, Finset.mem_filter, true_and]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    have hm := hammingNorm_mem_of_isTypeII hC hmin c.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hd1 : Disjoint (S 0) (S 8) := hdisj (by decide)
  have hd2 : Disjoint (S 0 ∪ S 8) (S 12) :=
    Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
  have hd3 : Disjoint (S 0 ∪ S 8 ∪ S 12) (S 16) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩
  have hd4 : Disjoint (S 0 ∪ S 8 ∪ S 12 ∪ S 16) (S 24) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩,
          hdisj (by decide)⟩,
        hdisj (by decide)⟩
  have hcard_tot : (S 0).card + (S 8).card + (S 12).card + (S 16).card + (S 24).card = 4096 := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_univ, hcardC, Finset.card_union_of_disjoint hd4,
      Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at hc
    exact hc.symm
  have hsq_eval : (∑ c : C, ((hammingNorm c.1 : ℤ) - 12) ^ 2) = 24576 := by
    have hid : ∀ n : ℕ, ((n : ℤ) - 12) ^ 2 = ((n * (n - 1) : ℕ) : ℤ) - 23 * (n : ℤ) + 144 := by
      intro n; cases n with | zero => norm_num | succ m => push_cast; ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, second_moment_hammingNorm hC hmin, first_moment_hammingNorm hC,
      Finset.sum_const, Finset.card_univ, hcardC]
    norm_num
  have hsq_split : (∑ c : C, ((hammingNorm c.1 : ℤ) - 12) ^ 2) =
      144 * ((S 0).card : ℤ) + 16 * ((S 8).card : ℤ) + 0 * ((S 12).card : ℤ) +
        16 * ((S 16).card : ℤ) + 144 * ((S 24).card : ℤ) := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    have hs : ∀ (k : ℕ) (v : ℤ),
        (∀ c ∈ S k, ((hammingNorm c.1 : ℤ) - 12) ^ 2 = v) →
        (∑ c ∈ S k, ((hammingNorm c.1 : ℤ) - 12) ^ 2) = v * ((S k).card : ℤ) := by
      intro k v hv; rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hs 0 144 (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]; norm_num),
      hs 8 16 (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]; norm_num),
      hs 12 0 (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]; norm_num),
      hs 16 16 (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]; norm_num),
      hs 24 144 (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]; norm_num)]
  rw [hsq_eval] at hsq_split
  rw [hS0, hS24, ← h8_16] at hsq_split hcard_tot
  have hc8 : (S 8).card = 759 := by omega
  have hc12 : (S 12).card = 2576 := by omega
  have hnat_eq : ∀ k : ℕ, Nat.card {c : C // hammingNorm c.1 = k} = (S k).card := by
    intro k
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hnat_eq 8, hnat_eq 12]
  exact ⟨hc8, hc12⟩

/-- Every `[24, 12, 8]` Type II binary code has exactly `759` octads (`hammingNorm c = 8`). -/
theorem card_weight_eight_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    Nat.card {c : C // hammingNorm c.1 = 8} = 759 :=
  (weight_counts_of_isTypeII hC hmin).1

/-- Every `[24, 12, 8]` Type II binary code has exactly `2576` dodecads (`hammingNorm c = 12`). -/
theorem card_weight_twelve_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    Nat.card {c : C // hammingNorm c.1 = 12} = 2576 :=
  (weight_counts_of_isTypeII hC hmin).2

/-- Every `[24, 12, 8]` Type II binary code contains at least one dodecad (`hammingNorm d = 12`). -/
theorem exists_dodecad_of_isTypeII {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    ∃ d ∈ C, hammingNorm d = 12 := by
  have hpos : 0 < Nat.card {c : C // hammingNorm c.1 = 12} := by
    rw [card_weight_twelve_of_isTypeII hC hmin]; decide
  have hne : Nonempty {c : C // hammingNorm c.1 = 12} := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨⟨c, hc12⟩⟩ := hne
  exact ⟨c.1, c.2, hc12⟩

end WeightDistribution

/-! ### 2. Coordinate-permutation helpers and dodecad projection structure -/

section DodecadProjection

/-- Any binary vector of Hamming weight `k` on `Fin n` can be permuted onto the indicator of
`{i | i.val < k}`. -/
theorem exists_perm_of_hammingNorm_eq {n k : ℕ} {u : Fin n → ZMod 2}
    (hu : hammingNorm u = k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, u (σ i) = if i.val < k then 1 else 0 := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ u i ≠ 0
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 0
  have hcard1 : S₁.card = k := hu
  have htot : S₀.card + S₁.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ u i = 0)
    simpa [S₀, S₁] using h
  have hkn : k ≤ n := by omega
  have hcard0 : S₀.card = n - k := by omega
  let e₁ : Fin k ≃ S₁ := (S₁.equivFinOfCardEq hcard1).symm
  let e₀ : Fin (n - k) ≃ S₀ := (S₀.equivFinOfCardEq hcard0).symm
  let f : Fin n → Fin n := fun i ↦
    if hi : i.val < k then (e₁ ⟨i.val, hi⟩).1
    else (e₀ ⟨i.val - k, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := e₁.injective (Subtype.ext hij)
      exact Fin.ext (Fin.mk.inj_iff.mp heq)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h1 := (Finset.mem_filter.mp (e₁ ⟨i.val, hi⟩).2).2
      have h0 := (Finset.mem_filter.mp (e₀ ⟨j.val - k, by omega⟩).2).2
      exact absurd (hij ▸ h1) (not_not.mpr h0)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h0 := (Finset.mem_filter.mp (e₀ ⟨i.val - k, by omega⟩).2).2
      have h1 := (Finset.mem_filter.mp (e₁ ⟨j.val, hj⟩).2).2
      exact absurd (hij ▸ h0) h1
    · simp only [hi, hj, ↓reduceDIte] at hij
      have heq : (⟨i.val - k, by omega⟩ : Fin (n - k)) = ⟨j.val - k, by omega⟩ :=
        e₀.injective (Subtype.ext hij)
      have hval : i.val - k = j.val - k := Fin.mk.inj_iff.mp heq
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i ↦ ?_⟩
  change u (f i) = if i.val < k then 1 else 0
  dsimp only [f]
  split_ifs with hi
  · exact zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp (e₁ ⟨i.val, hi⟩).2).2
  · exact (Finset.mem_filter.mp (e₀ ⟨i.val - k, by omega⟩).2).2

/-- Hamming weight is invariant under coordinate permutation on `Fin n`. -/
theorem hammingNorm_comp_equiv {n : ℕ} (x : Fin n → ZMod 2) (e : Equiv.Perm (Fin n)) :
    hammingNorm (x ∘ e) = hammingNorm x := by
  simp only [hammingNorm, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using hj.2⟩

/-- Coordinate reindexing preserves the Type II property on `Fin 24`. -/
theorem isTypeII_reindex {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (e : Equiv.Perm (Fin 24)) :
    BinaryCode.IsTypeII (reindex C e) :=
  hC.of_isPermutationEquivalent (isPermutationEquivalent_reindex C e).symm

/-- Coordinate reindexing preserves minimum nonzero Hamming weight `≥ 8`. -/
theorem eight_le_hammingNorm_reindex {C : LinearCode (ZMod 2) (Fin 24)}
    (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) (e : Equiv.Perm (Fin 24)) :
    ∀ y ∈ reindex C e, y ≠ 0 → 8 ≤ hammingNorm y := by
  intro y hy hy0
  obtain ⟨x, hxC, hxy⟩ := mem_reindex.mp hy
  have hx_eq : y = x ∘ e := funext fun j ↦ (hxy j).symm
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [hx_eq, h])
  rw [hx_eq, hammingNorm_comp_equiv]
  exact hmin x hxC hx0

/-- Additivity of `hammingNorm` under `Fin.append`. -/
theorem hammingNorm_append {m n : ℕ} (x : Fin m → ZMod 2) (y : Fin n → ZMod 2) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← finSumFinEquiv.sum_comp]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]

/-- Additivity of `dotProduct` under `Fin.append`. -/
theorem dotProduct_append {m n : ℕ} (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin n → ZMod 2) :
    Fin.append x₁ y₁ ⬝ᵥ Fin.append x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp only [dotProduct]
  rw [← finSumFinEquiv.sum_comp]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]

/-- Coordinatewise addition distributes over `Fin.append`. -/
theorem append_add {m n : ℕ} (x₁ x₂ : Fin m → ZMod 2) (y₁ y₂ : Fin n → ZMod 2) :
    Fin.append x₁ y₁ + Fin.append x₂ y₂ = Fin.append (x₁ + x₂) (y₁ + y₂) := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]

private lemma append_zero_zero {m n : ℕ} :
    Fin.append (0 : Fin m → ZMod 2) (0 : Fin n → ZMod 2) = 0 := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]

private lemma append_one_one {m n : ℕ} :
    Fin.append (1 : Fin m → ZMod 2) (1 : Fin n → ZMod 2) = 1 := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩ <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]

/-- Decomposition of any `Fin 24 → ZMod 2` vector into its left and right `Fin 12` halves. -/
theorem append12_split (v : Fin 24 → ZMod 2) :
    v = Fin.append (fun i : Fin 12 ↦ v (Fin.castAdd 12 i))
      (fun j : Fin 12 ↦ v (Fin.natAdd 12 j)) :=
  (Fin.append_castAdd_natAdd (m := 12) (n := 12) (f := v)).symm

/-- The canonical left dodecad `(1^12 | 0^12)` in `Fin 24 → ZMod 2`. -/
def leftDodecad : Fin 24 → ZMod 2 :=
  Fin.append (1 : Fin 12 → ZMod 2) (0 : Fin 12 → ZMod 2)

/-- Explicit formula for `leftDodecad`. -/
theorem leftDodecad_def :
    leftDodecad = Fin.append (1 : Fin 12 → ZMod 2) (0 : Fin 12 → ZMod 2) := by rfl

/-- The canonical right dodecad `(0^12 | 1^12)` in `Fin 24 → ZMod 2`. -/
def rightDodecad : Fin 24 → ZMod 2 :=
  Fin.append (0 : Fin 12 → ZMod 2) (1 : Fin 12 → ZMod 2)

/-- Explicit formula for `rightDodecad`. -/
theorem rightDodecad_def :
    rightDodecad = Fin.append (0 : Fin 12 → ZMod 2) (1 : Fin 12 → ZMod 2) := by rfl

/-- In a `[24, 12, 8]` Type II code containing `rightDodecad`, any codeword vanishing on `{0..11}`
and at right coordinate `11` vanishes identically on the right half. -/
theorem right_zero_of_left_zero_last_zero {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdR : rightDodecad ∈ C) {y : Fin 12 → ZMod 2}
    (hy11 : y 11 = 0) (hyC : Fin.append (0 : Fin 12 → ZMod 2) y ∈ C) :
    y = 0 := by
  have hwt_mem := hammingNorm_mem_of_isTypeII hC hmin hyC
  rw [hammingNorm_append] at hwt_mem
  have h0_12 : hammingNorm (0 : Fin 12 → ZMod 2) = 0 := by simp
  rw [h0_12, zero_add] at hwt_mem
  have hle11 : hammingNorm y ≤ 11 := by
    have hsub : (Finset.univ.filter fun i : Fin 12 ↦ y i ≠ 0) ⊆ Finset.univ.erase 11 := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_erase.mpr ⟨fun h ↦ hi.2 (h ▸ hy11), Finset.mem_univ i⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwt_mem
  rcases hwt_mem with h0 | h8 | h12 | h16 | h24
  · exact hammingNorm_eq_zero.mp h0
  · exfalso
    have hsum_eq : rightDodecad + Fin.append (0 : Fin 12 → ZMod 2) y =
        Fin.append (0 : Fin 12 → ZMod 2) ((1 : Fin 12 → ZMod 2) + y) := by
      simpa [rightDodecad] using append_add (0 : Fin 12 → ZMod 2) 0 1 y
    have hwt_sum := hammingNorm_mem_of_isTypeII hC hmin (hsum_eq ▸ C.add_mem hdR hyC)
    rw [hammingNorm_append, h0_12, zero_add] at hwt_sum
    have h4 : hammingNorm ((1 : Fin 12 → ZMod 2) + y) = 4 := by
      have := hammingNorm_one_add y; omega
    rw [h4] at hwt_sum
    exact absurd hwt_sum (by decide)
  · omega
  · omega
  · omega

/-- If `leftDodecad ∈ C`, then `rightDodecad ∈ C` and every even-sum vector `x : Fin 12 → ZMod 2`
lifts to a unique codeword `Fin.append x y ∈ C` with `y 11 = 0`. -/
theorem exists_unique_right_of_even_left {C : LinearCode (ZMod 2) (Fin 24)}
    (hC : BinaryCode.IsTypeII C) (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdL : leftDodecad ∈ C) :
    rightDodecad ∈ C ∧
    (∀ (x : Fin 12 → ZMod 2), ∑ i : Fin 12, x i = 0 →
      ∃! y : Fin 12 → ZMod 2, y 11 = 0 ∧ Fin.append x y ∈ C) := by
  classical
  have hone : (1 : Fin 24 → ZMod 2) ∈ C := BinaryCode.one_mem_of_isSelfDual hC.isSelfDual
  have hdR_eq : rightDodecad = (1 : Fin 24 → ZMod 2) + leftDodecad := by
    rw [← append_one_one (m := 12) (n := 12), leftDodecad, append_add,
      pi_add_self_eq_zero, add_zero, rightDodecad]
  have hdR : rightDodecad ∈ C := hdR_eq ▸ C.add_mem hone hdL
  refine ⟨hdR, ?_⟩
  let πL : C →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
    { toFun := fun c i ↦ c.1 (Fin.castAdd 12 i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let _ : Fintype (LinearMap.ker πL) := Fintype.ofFinite (LinearMap.ker πL)
  have hker_card : Fintype.card (LinearMap.ker πL) = 2 := by
    let zR : LinearMap.ker πL := ⟨⟨rightDodecad, hdR⟩, by
      ext i; simp [πL, rightDodecad, Fin.append_left]⟩
    have hne0 : (0 : LinearMap.ker πL) ≠ zR := by
      intro h
      have h0 : (0 : ZMod 2) = rightDodecad (Fin.natAdd 12 (0 : Fin 12)) :=
        congrFun (congrArg (Subtype.val ∘ Subtype.val) h) (Fin.natAdd 12 (0 : Fin 12))
      have h1 : rightDodecad (Fin.natAdd 12 (0 : Fin 12)) = 1 := by
        rw [rightDodecad, Fin.append_right]; rfl
      rw [h1] at h0
      exact absurd h0 (by decide)
    have huniv : (Finset.univ : Finset (LinearMap.ker πL)) = {0, zR} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk0_left : (fun i : Fin 12 ↦ k.1.1 (Fin.castAdd 12 i)) = 0 := k.2
      have hk_split : k.1.1 =
          Fin.append (0 : Fin 12 → ZMod 2) (fun j : Fin 12 ↦ k.1.1 (Fin.natAdd 12 j)) := by
        simpa [hk0_left] using append12_split k.1.1
      rcases zmod2_dichotomy (k.1.1 (Fin.natAdd 12 (11 : Fin 12))) with hlast0 | hlast1
      · left
        have hy0 := right_zero_of_left_zero_last_zero hC hmin hdR hlast0 (hk_split ▸ k.1.2)
        apply Subtype.ext; apply Subtype.ext
        change k.1.1 = 0
        rw [hk_split, hy0, append_zero_zero]
      · right
        have hdiff_split : k.1.1 + rightDodecad =
            Fin.append (0 : Fin 12 → ZMod 2)
              ((fun j : Fin 12 ↦ k.1.1 (Fin.natAdd 12 j)) + 1) := by
          conv_lhs => rw [hk_split, rightDodecad]
          simpa using append_add (0 : Fin 12 → ZMod 2) 0
            (fun j : Fin 12 ↦ k.1.1 (Fin.natAdd 12 j)) 1
        have hy0 := right_zero_of_left_zero_last_zero hC hmin hdR
          (by change k.1.1 (Fin.natAdd 12 (11 : Fin 12)) + 1 = 0; rw [hlast1]; decide)
          (hdiff_split ▸ C.add_mem k.1.2 hdR)
        apply Subtype.ext; apply Subtype.ext
        change k.1.1 = rightDodecad
        apply pi_eq_of_add_eq_zero
        rw [hdiff_split, hy0, append_zero_zero]
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ, Finset.card_pair hne0] at hc
    exact hc
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker πL) = 1 := by
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker πL)
    rw [Nat.card_eq_fintype_card (α := LinearMap.ker πL), Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card, hker_card] at hnat
    have hpow : (2 : ℕ) ^ 1 = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker πL) := by simpa using hnat
    exact (Nat.pow_right_injective (a := 2) (by decide) hpow).symm
  have hrng_dim : Module.finrank (ZMod 2) (LinearMap.range πL) = 11 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker πL
    rw [finrank_eq_twelve_of_isTypeII hC, hker_dim] at hsum; omega
  let sumMap : (Fin 12 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ ∑ i : Fin 12, x i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrng_le_ker : LinearMap.range πL ≤ LinearMap.ker sumMap := by
    rintro x ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    have horth : c.1 ⬝ᵥ leftDodecad = 0 :=
      Submodule.isSelfOrthogonal_iff.mp hC.isSelfDual.isSelfOrthogonal c.1 c.2 leftDodecad hdL
    rw [append12_split c.1, leftDodecad, dotProduct_append] at horth
    change ∑ i : Fin 12, c.1 (Fin.castAdd 12 i) = 0
    simpa [dotProduct] using horth
  have hsum_surj : Function.Surjective sumMap := fun b ↦ ⟨Pi.single 0 b, by simp [sumMap]⟩
  have hker_sum_dim : Module.finrank (ZMod 2) (LinearMap.ker sumMap) = 11 := by
    have hs := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top] at hs
    have h12 : Module.finrank (ZMod 2) (Fin 12 → ZMod 2) = 12 := by simp
    have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := by simp
    omega
  have hrng_eq : LinearMap.range πL = LinearMap.ker sumMap :=
    Submodule.eq_of_le_of_finrank_eq hrng_le_ker (by omega)
  intro x hx
  obtain ⟨c, hc⟩ : x ∈ LinearMap.range πL := by rw [hrng_eq, LinearMap.mem_ker]; exact hx
  let y₀ : Fin 12 → ZMod 2 := fun j ↦ c.1 (Fin.natAdd 12 j)
  have hc_eq : c.1 = Fin.append x y₀ := by
    rw [← hc]
    exact append12_split c.1
  have hy₀_mem : Fin.append x y₀ ∈ C := hc_eq ▸ c.2
  let y : Fin 12 → ZMod 2 := if y₀ 11 = 0 then y₀ else y₀ + 1
  have hy11 : y 11 = 0 := by
    dsimp only [y]; split_ifs with h11
    · exact h11
    · change y₀ 11 + 1 = 0; rw [zmod2_eq_one_of_ne_zero h11]; decide
  have hyC : Fin.append x y ∈ C := by
    dsimp only [y]; split_ifs with h11
    · exact hy₀_mem
    · have hadd : Fin.append x (y₀ + 1) = Fin.append x y₀ + rightDodecad := by
        simpa [rightDodecad] using (append_add x 0 y₀ 1).symm
      exact hadd ▸ C.add_mem hy₀_mem hdR
  refine ⟨y, ⟨hy11, hyC⟩, fun y' ⟨hy'11, hy'C⟩ ↦ ?_⟩
  have hdiff_eq : Fin.append x y' + Fin.append x y =
      Fin.append (0 : Fin 12 → ZMod 2) (y' + y) := by
    rw [append_add]
    congr 1
    exact pi_add_self_eq_zero x
  have hdiff_zero := right_zero_of_left_zero_last_zero hC hmin hdR
    (by simp [hy'11, hy11]) (hdiff_eq ▸ C.add_mem hy'C hyC)
  exact pi_eq_of_add_eq_zero hdiff_zero

/-- Any codeword of `C` whose left half has Hamming weight `2` (in the presence of `rightDodecad`)
has right half of Hamming weight `6`. -/
theorem hammingNorm_right_eq_six_of_left_two {C : LinearCode (ZMod 2) (Fin 24)}
    (hmin : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c)
    (hdR : rightDodecad ∈ C) {x y : Fin 12 → ZMod 2}
    (hx2 : hammingNorm x = 2) (hmem : Fin.append x y ∈ C) :
    hammingNorm y = 6 := by
  have hne1 : Fin.append x y ≠ 0 := by
    intro h0
    have : hammingNorm (Fin.append x y) = 0 := by simp [h0]
    rw [hammingNorm_append, hx2] at this; omega
  have hge8 := hmin _ hmem hne1
  rw [hammingNorm_append, hx2] at hge8
  have hsum_eq : rightDodecad + Fin.append x y = Fin.append x ((1 : Fin 12 → ZMod 2) + y) := by
    simpa [rightDodecad] using append_add (0 : Fin 12 → ZMod 2) x 1 y
  have hmem2 : Fin.append x ((1 : Fin 12 → ZMod 2) + y) ∈ C := hsum_eq ▸ C.add_mem hdR hmem
  have hne2 : Fin.append x ((1 : Fin 12 → ZMod 2) + y) ≠ 0 := by
    intro h0
    have : hammingNorm (Fin.append x ((1 : Fin 12 → ZMod 2) + y)) = 0 := by simp [h0]
    rw [hammingNorm_append, hx2] at this; omega
  have hge8' := hmin _ hmem2 hne2
  rw [hammingNorm_append, hx2] at hge8'
  have h12 := hammingNorm_one_add y
  omega

/-- The extended binary Golay code is nontrivial. -/
instance nontrivial_golayCode : Nontrivial code := by
  refine ⟨⟨0, code.zero_mem⟩, ⟨1, BinaryCode.one_mem_of_isSelfDual isTypeII_code.isSelfDual⟩, ?_⟩
  intro h
  have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) 0
  exact absurd h0 (by decide)

end DodecadProjection

end TauCeti.BinaryGolay
