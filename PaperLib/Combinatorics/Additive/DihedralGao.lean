module

public import PaperLib.Combinatorics.Additive.GaoConstant
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.Combinatorics.Additive.CyclicGaoInverse
import Mathlib.Data.ZMod.Units
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Direct and Inverse Gao's Constant Theorems for `DihedralGroup 3`

This module establishes the direct and inverse Gao's constant theorems for the dihedral group `D₆`
of order `6` (`DihedralGroup 3`) under standard Lean axioms, building on
`PaperLib.Combinatorics.Additive.GaoConstant` and
`PaperLib.Combinatorics.Additive.CyclicGaoInverse`.

Every multiset `S` over `DihedralGroup 3` decomposes uniquely into a rotation multiset `R.map r`
and a reflection multiset `F.map sr`. Since any product-one sequence in `DihedralGroup 3` contains
an even number of reflections, case analysis on `F.card` combined with the cyclic inverse theorem
on `ZMod 3` at length `7 = 3 * 3 - 2` characterizes all `6`-product-one-free sequences of length
`8` and proves `Group.gaoConstant (DihedralGroup 3) = 9`.

## Main declarations

- `Multiset.hasProdOneSubseq_six_of_nine_le_card`: every multiset over `DihedralGroup 3` of
  cardinality at least `9` has a `6`-product-one subsequence.
- `Multiset.not_hasProdOneSubseq_six_iff_dihedral_three`: explicit coordinate characterization of
  `6`-product-one-free multisets of cardinality `8` over `DihedralGroup 3`.
- `Multiset.not_hasProdOneSubseq_six_iff_dihedral_three_presentation`: generator-presentation
  characterization on `DihedralGroup 3`.
- `Multiset.not_hasProdOneSubseq_six_iff_of_mulEquiv_dihedral_three`: generator-presentation
  characterization transferred along `G ≃* DihedralGroup 3`.
- `DihedralGroup.gaoConstant_three`: `Group.gaoConstant (DihedralGroup 3) = 9`.
- `Group.gaoConstant_eq_nine_of_mulEquiv_dihedral_three`: `Group.gaoConstant G = 9` for any
  finite group `G` isomorphic to `DihedralGroup 3`.
- `Multiset.exists_hasProdOneSubseq_six_dihedral_three`,
  `Multiset.exists_not_hasProdOneSubseq_six_dihedral_three_rot`,
  `Multiset.exists_not_hasProdOneSubseq_six_dihedral_three_refl`: non-vacuity and extremal
  witnesses on `DihedralGroup 3`.
-/

@[expose] public section

namespace DihedralGaoHelpers

open DihedralGroup

/-! ### Decomposition into rotations and reflections -/

private lemma exists_rot_refl_decomp (S : Multiset (DihedralGroup 3)) :
    ∃ R F : Multiset (ZMod 3), S = R.map r + F.map sr := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons x S ih =>
    rcases ih with ⟨R, F, rfl⟩
    cases x with
    | r a => exact ⟨a ::ₘ R, F, by simp [Multiset.cons_add]⟩
    | sr a => exact ⟨R, a ::ₘ F, by simp [Multiset.add_cons]⟩

private lemma le_of_map_r_add_sr {R' F' R F : Multiset (ZMod 3)}
    (h : R'.map r + F'.map sr ≤ R.map r + F.map sr) : R' ≤ R ∧ F' ≤ F := by
  classical
  refine ⟨Multiset.le_iff_count.mpr fun a ↦ ?_, Multiset.le_iff_count.mpr fun a ↦ ?_⟩
  · have hcnt := (Multiset.le_iff_count.mp h) (r a)
    have hdisj1 : Multiset.count (r a) (F'.map sr) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact absurd hb (by simp)
    have hdisj2 : Multiset.count (r a) (F.map sr) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact absurd hb (by simp)
    have hr1 : Multiset.count (r a) (R'.map r) = R'.count a :=
      Multiset.count_map_eq_count' r R' (fun _ _ hxy ↦ r.inj hxy) a
    have hr2 : Multiset.count (r a) (R.map r) = R.count a :=
      Multiset.count_map_eq_count' r R (fun _ _ hxy ↦ r.inj hxy) a
    simpa [Multiset.count_add, hdisj1, hdisj2, hr1, hr2] using hcnt
  · have hcnt := (Multiset.le_iff_count.mp h) (sr a)
    have hdisj1 : Multiset.count (sr a) (R'.map r) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact absurd hb (by simp)
    have hdisj2 : Multiset.count (sr a) (R.map r) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨b, _, hb⟩; exact absurd hb (by simp)
    have hf1 : Multiset.count (sr a) (F'.map sr) = F'.count a :=
      Multiset.count_map_eq_count' sr F' (fun _ _ hxy ↦ sr.inj hxy) a
    have hf2 : Multiset.count (sr a) (F.map sr) = F.count a :=
      Multiset.count_map_eq_count' sr F (fun _ _ hxy ↦ sr.inj hxy) a
    simpa [Multiset.count_add, hdisj1, hdisj2, hf1, hf2] using hcnt

private lemma list_prod_map_r_add_sr_parity (l : List (DihedralGroup 3)) {R F : Multiset (ZMod 3)}
    (hl : (l : Multiset (DihedralGroup 3)) = R.map r + F.map sr) :
    (l.map (TauCeti.dihedralReflectionParity 3)).prod =
      Multiplicative.ofAdd (F.card : ZMod 2) := by
  have hmap :
      (l.map (TauCeti.dihedralReflectionParity 3) : Multiset (Multiplicative (ZMod 2))) =
        (R.map fun _ ↦ (1 : Multiplicative (ZMod 2))) +
          F.map fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [← Multiset.map_coe, hl, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    · refine Multiset.map_congr rfl fun a _ ↦ TauCeti.dihedralReflectionParity_r a
    · refine Multiset.map_congr rfl fun a _ ↦ TauCeti.dihedralReflectionParity_sr a
  have hprod :
      (l.map (TauCeti.dihedralReflectionParity 3)).prod =
        ((R.map fun _ ↦ (1 : Multiplicative (ZMod 2))) +
          F.map fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)).prod := by
    rw [← Multiset.prod_coe, hmap]
  rw [hprod, Multiset.prod_add, Multiset.map_const', Multiset.prod_replicate, one_pow, one_mul,
    Multiset.map_const', Multiset.prod_replicate, ← ofAdd_nsmul, nsmul_one]

private lemma even_refl_card_of_isProdOne {R F : Multiset (ZMod 3)}
    (h : (R.map r + F.map sr).IsProdOne) : Even F.card := by
  rcases h with ⟨l, hl, hprod⟩
  have hpar := list_prod_map_r_add_sr_parity l hl
  have hmap1 : (l.map (TauCeti.dihedralReflectionParity 3)).prod = 1 := by
    rw [← map_list_prod, hprod, map_one]
  rw [hmap1] at hpar
  have h0 : (F.card : ZMod 2) = 0 := Multiplicative.ofAdd.injective hpar.symm
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff F.card 2).mp h0)

/-! ### Pure `ZMod 3` multiset and list product helpers -/

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hlt : x.val < 3 := ZMod.val_lt x
  have hcast : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
  · left; rw [hcast, h]; rfl
  · right; left; rw [hcast, h]; rfl
  · right; right; rw [hcast, h]; rfl

private lemma zmod3_eq_three_or {a b c z : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : z = a ∨ z = b ∨ z = c := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | rcases zmod3_cases c with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (rcases zmod3_cases z with rfl | rfl | rfl <;> simp)

private lemma multiset_zmod3_eq_counts (M : Multiset (ZMod 3)) :
    M = Multiset.replicate (M.count 0) 0 + Multiset.replicate (M.count 1) 1 +
      Multiset.replicate (M.count 2) 2 := by
  classical
  ext x
  rcases zmod3_cases x with rfl | rfl | rfl
  · simp [Multiset.count_add, Multiset.count_replicate,
      (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0)]
  · simp [Multiset.count_add, Multiset.count_replicate,
      (by decide : (0 : ZMod 3) ≠ 1), (by decide : (2 : ZMod 3) ≠ 1)]
  · simp [Multiset.count_add, Multiset.count_replicate,
      (by decide : (0 : ZMod 3) ≠ 2), (by decide : (1 : ZMod 3) ≠ 2)]

private lemma card_multiset_zmod3 (M : Multiset (ZMod 3)) :
    M.card = M.count 0 + M.count 1 + M.count 2 := by
  have h := congrArg Multiset.card (multiset_zmod3_eq_counts M)
  simpa using h

private lemma zmod3_distinct_sum_eq_zero {a b c : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : a + b + c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | decide

private lemma zmod3_three_mul_eq_zero (a : ZMod 3) : a + a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod3_ordered_counts (M : Multiset (ZMod 3)) :
    ∃ a b c : ZMod 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      M.count c ≤ M.count b ∧ M.count b ≤ M.count a ∧
      M.card = M.count a + M.count b + M.count c := by
  have hcard := card_multiset_zmod3 M
  by_cases h01 : M.count 0 ≤ M.count 1
  · by_cases h12 : M.count 1 ≤ M.count 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h01, h12, by omega⟩
    · by_cases h02 : M.count 0 ≤ M.count 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h02, by omega, by omega⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h01, by omega⟩
  · by_cases h02 : M.count 0 ≤ M.count 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h02, by omega⟩
    · by_cases h12 : M.count 1 ≤ M.count 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h12, by omega, by omega⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩

private lemma le_of_counts_abc {M : Multiset (ZMod 3)} {a b c : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {na nb nc : ℕ} (ha : na ≤ M.count a) (hb : nb ≤ M.count b) (hc : nc ≤ M.count c) :
    Multiset.replicate na a + Multiset.replicate nb b + Multiset.replicate nc c ≤ M := by
  classical
  rw [Multiset.le_iff_count]
  intro z
  rcases zmod3_eq_three_or hab hac hbc (z := z) with rfl | rfl | rfl
  · simpa [Multiset.count_add, Multiset.count_replicate, hab.symm, hac.symm] using ha
  · simpa [Multiset.count_add, Multiset.count_replicate, hab, hbc.symm] using hb
  · simpa [Multiset.count_add, Multiset.count_replicate, hac, hbc] using hc

private lemma list_prod_map_r (l : List (ZMod 3)) : (l.map r).prod = r l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, r_mul_r]

private lemma hasProdOneSubseq_of_list {S : Multiset (DihedralGroup 3)}
    (l : List (DihedralGroup 3)) (hl : (l : Multiset (DihedralGroup 3)) ≤ S)
    (hlen : l.length = 6) (hprod : l.prod = 1) : S.HasProdOneSubseq 6 :=
  ⟨l, hl, by simpa using hlen, ⟨l, rfl, hprod⟩⟩

private lemma hasProdOneSubseq_two_sr_four_r {R F : Multiset (ZMod 3)}
    {x₁ x₂ y₁ y₂ i j : ZMod 3}
    (hR : (x₁ ::ₘ x₂ ::ₘ y₁ ::ₘ y₂ ::ₘ 0) ≤ R) (hF : (i ::ₘ j ::ₘ 0) ≤ F)
    (hsum : (j - i) + (x₁ + x₂) - (y₁ + y₂) = 0) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [r x₁, r x₂, sr i, r y₁, r y₂, sr j] ?_ rfl ?_
  · have hsub :
        (([r x₁, r x₂, sr i, r y₁, r y₂, sr j] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (x₁ ::ₘ x₂ ::ₘ y₁ ::ₘ y₂ ::ₘ 0).map r + (i ::ₘ j ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      ac_rfl
    rw [hsub]
    exact add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF)
  · simp only [List.prod_cons, List.prod_nil, mul_one, r_mul_r, r_mul_sr, sr_mul_sr]
    have harg : x₁ + (x₂ + (j - y₂ - y₁ - i)) = 0 := by
      calc
        x₁ + (x₂ + (j - y₂ - y₁ - i)) = (j - i) + (x₁ + x₂) - (y₁ + y₂) := by ring
        _ = 0 := hsum
    rw [harg, r_zero]

private lemma hasProdOneSubseq_four_r_two_sr {R F : Multiset (ZMod 3)}
    {x₁ x₂ x₃ x₄ i j : ZMod 3}
    (hR : (x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ x₄ ::ₘ 0) ≤ R) (hF : (i ::ₘ j ::ₘ 0) ≤ F)
    (hsum : (j - i) + (x₁ + x₂ + x₃ + x₄) = 0) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [r x₁, r x₂, r x₃, r x₄, sr i, sr j] ?_ rfl ?_
  · have hsub :
        (([r x₁, r x₂, r x₃, r x₄, sr i, sr j] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ x₄ ::ₘ 0).map r + (i ::ₘ j ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      ac_rfl
    rw [hsub]
    exact add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF)
  · simp only [List.prod_cons, List.prod_nil, mul_one, r_mul_r, sr_mul_sr]
    have harg : x₁ + (x₂ + (x₃ + (x₄ + (j - i)))) = 0 := by
      calc
        x₁ + (x₂ + (x₃ + (x₄ + (j - i)))) = (j - i) + (x₁ + x₂ + x₃ + x₄) := by ring
        _ = 0 := hsum
    rw [harg, r_zero]

private lemma hasProdOneSubseq_six_sr {R F : Multiset (ZMod 3)}
    {i₁ j₁ i₂ j₂ i₃ j₃ : ZMod 3}
    (hF : (i₁ ::ₘ j₁ ::ₘ i₂ ::ₘ j₂ ::ₘ i₃ ::ₘ j₃ ::ₘ 0) ≤ F)
    (hsum : (j₁ - i₁) + (j₂ - i₂) + (j₃ - i₃) = 0) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [sr i₁, sr j₁, sr i₂, sr j₂, sr i₃, sr j₃] ?_ rfl ?_
  · have hsub :
        (([sr i₁, sr j₁, sr i₂, sr j₂, sr i₃, sr j₃] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (i₁ ::ₘ j₁ ::ₘ i₂ ::ₘ j₂ ::ₘ i₃ ::ₘ j₃ ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.map_cons, Multiset.map_zero]
    rw [hsub]
    exact (Multiset.map_le_map hF).trans le_add_self
  · simp only [List.prod_cons, List.prod_nil, mul_one, sr_mul_sr, sr_mul_r]
    have harg : j₁ + (j₂ + (j₃ - i₃) - i₂) - i₁ = 0 := by
      calc
        j₁ + (j₂ + (j₃ - i₃) - i₂) - i₁ =
            (j₁ - i₁) + (j₂ - i₂) + (j₃ - i₃) := by ring
        _ = 0 := hsum
    rw [harg, r_zero]

private lemma hasProdOneSubseq_four_sr_two_r {R F : Multiset (ZMod 3)}
    {i j u v a b : ZMod 3}
    (hR : (a ::ₘ b ::ₘ 0) ≤ R) (hF : (i ::ₘ j ::ₘ u ::ₘ v ::ₘ 0) ≤ F)
    (hsum : (j - i) + (v - u) + (a + b) = 0) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [sr i, sr j, r a, r b, sr u, sr v] ?_ rfl ?_
  · have hsub :
        (([sr i, sr j, r a, r b, sr u, sr v] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (a ::ₘ b ::ₘ 0).map r + (i ::ₘ j ::ₘ u ::ₘ v ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      ac_rfl
    rw [hsub]
    exact add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF)
  · simp only [List.prod_cons, List.prod_nil, mul_one, sr_mul_sr, sr_mul_r, r_mul_r]
    have harg : j + (a + (b + (v - u))) - i = 0 := by
      calc
        j + (a + (b + (v - u))) - i = (j - i) + (v - u) + (a + b) := by ring
        _ = 0 := hsum
    rw [harg, r_zero]

private lemma hasProdOneSubseq_r_sr_r_sr_sr_sr {R F : Multiset (ZMod 3)} {a i u : ZMod 3}
    (hR : (a ::ₘ a ::ₘ 0) ≤ R) (hF : (i ::ₘ i ::ₘ u ::ₘ u ::ₘ 0) ≤ F) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [r a, sr i, r a, sr i, sr u, sr u] ?_ rfl ?_
  · have hsub :
        (([r a, sr i, r a, sr i, sr u, sr u] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (a ::ₘ a ::ₘ 0).map r + (i ::ₘ i ::ₘ u ::ₘ u ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      ac_rfl
    rw [hsub]
    exact add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF)
  · simp only [List.prod_cons, List.prod_nil, mul_one, sr_mul_sr, sub_self, r_zero,
      r_mul_sr, r_mul_r]
    have harg : a + (i - a - i) = 0 := by ring
    rw [harg, r_zero]

private lemma hasProdOneSubseq_four_sr_two_zero {R F : Multiset (ZMod 3)} {i j k : ZMod 3}
    (hR : (0 ::ₘ 0 ::ₘ 0) ≤ R) (hF : (i ::ₘ i ::ₘ j ::ₘ k ::ₘ 0) ≤ F)
    (hsum : j + k - 2 * i = 0) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  refine hasProdOneSubseq_of_list [sr i, sr j, sr i, sr k, r 0, r 0] ?_ rfl ?_
  · have hsub :
        (([sr i, sr j, sr i, sr k, r 0, r 0] : List (DihedralGroup 3)) :
            Multiset (DihedralGroup 3)) =
          (0 ::ₘ 0 ::ₘ 0).map r + (i ::ₘ i ::ₘ j ::ₘ k ::ₘ 0).map sr := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      ac_rfl
    rw [hsub]
    exact add_le_add (Multiset.map_le_map hR) (Multiset.map_le_map hF)
  · simp only [List.prod_cons, List.prod_nil, mul_one, r_zero, sr_mul_sr, sr_mul_r]
    have harg : j + (k - i) - i = 0 := by
      calc
        j + (k - i) - i = j + k - 2 * i := by ring
        _ = 0 := hsum
    rw [harg, r_zero]

private lemma multiset_zmod3_eq_counts_abc (M : Multiset (ZMod 3)) {a b c : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    M = Multiset.replicate (M.count a) a + Multiset.replicate (M.count b) b +
      Multiset.replicate (M.count c) c := by
  classical
  ext z
  rcases zmod3_eq_three_or hab hac hbc (z := z) with rfl | rfl | rfl
  · simp [Multiset.count_add, Multiset.count_replicate, hab.symm, hac.symm]
  · simp [Multiset.count_add, Multiset.count_replicate, hab, hbc.symm]
  · simp [Multiset.count_add, Multiset.count_replicate, hac, hbc]

private lemma zmod3_add_or_sub_eq_zero {d e : ZMod 3} (hd : d ≠ 0) (he : e ≠ 0) :
    d + e = 0 ∨ d - e = 0 := by
  rcases zmod3_cases d with rfl | rfl | rfl <;>
    rcases zmod3_cases e with rfl | rfl | rfl <;>
    first | exact absurd rfl hd | exact absurd rfl he | decide

private lemma zmod3_isUnit_iff_ne {a b : ZMod 3} : IsUnit (a - b) ↔ a ≠ b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl <;>
    decide

private lemma zmod3_two_mul_eq_zero_iff (x : ZMod 3) : (2 : ZMod 3) * x = 0 ↔ x = 0 := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> decide

private lemma zmod3_exists_dup_of_four_le {M : Multiset (ZMod 3)} (hM : 4 ≤ M.card) :
    ∃ a : ZMod 3, (a ::ₘ a ::ₘ 0) ≤ M := by
  rcases zmod3_ordered_counts M with ⟨a, _, _, _, _, _, _, _, hsum⟩
  exact ⟨a, by simpa [Multiset.replicate_succ] using
    Multiset.le_count_iff_replicate_le.mp (by omega : 2 ≤ M.count a)⟩

private lemma zmod3_exists_four_equal_pair_sums {R : Multiset (ZMod 3)} (hR : 5 ≤ R.card) :
    ∃ x₁ x₂ y₁ y₂ : ZMod 3,
      (x₁ ::ₘ x₂ ::ₘ y₁ ::ₘ y₂ ::ₘ 0) ≤ R ∧ x₁ + x₂ = y₁ + y₂ := by
  rcases zmod3_ordered_counts R with ⟨a, b, c, hab, hac, hbc, hcb, hba, hsum⟩
  by_cases ha4 : 4 ≤ R.count a
  · refine ⟨a, a, a, a, ?_, rfl⟩
    simpa [Multiset.replicate_succ] using Multiset.le_count_iff_replicate_le.mp ha4
  · by_cases hb2 : 2 ≤ R.count b
    · refine ⟨a, b, a, b, ?_, rfl⟩
      have hle := le_of_counts_abc hab hac hbc (by omega : 2 ≤ R.count a) hb2 (Nat.zero_le _)
      have hperm : (a ::ₘ b ::ₘ a ::ₘ b ::ₘ 0) =
          Multiset.replicate 2 a + Multiset.replicate 2 b + Multiset.replicate 0 c := by
        simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
          ← Multiset.singleton_add]
        ac_rfl
      rw [hperm]
      exact hle
    · refine ⟨b, c, a, a, ?_, ?_⟩
      · have hle := le_of_counts_abc hab hac hbc
          (by omega : 2 ≤ R.count a) (by omega : 1 ≤ R.count b) (by omega : 1 ≤ R.count c)
        have hperm : (b ::ₘ c ::ₘ a ::ₘ a ::ₘ 0) =
            Multiset.replicate 2 a + Multiset.replicate 1 b + Multiset.replicate 1 c := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
            ← Multiset.singleton_add]
          ac_rfl
        rw [hperm]
        exact hle
      · have h0 := zmod3_distinct_sum_eq_zero hab hac hbc
        have h3 := zmod3_three_mul_eq_zero a
        calc
          b + c = (a + b + c) - a := by ring
          _ = 0 - a := by rw [h0]
          _ = (a + a + a) - a := by rw [h3]
          _ = a + a := by ring

private lemma zmod3_exists_four_distinct_pair_sums {R : Multiset (ZMod 3)} (hR : 4 ≤ R.card)
    (hnonconst : ¬ ∃ a : ZMod 3, R = Multiset.replicate R.card a) :
    ∃ x₁ x₂ y₁ y₂ : ZMod 3,
      (x₁ ::ₘ x₂ ::ₘ y₁ ::ₘ y₂ ::ₘ 0) ≤ R ∧ x₁ + x₂ ≠ y₁ + y₂ := by
  rcases zmod3_exists_dup_of_four_le hR with ⟨a, ha⟩
  rcases Multiset.le_iff_exists_add.mp ha with ⟨R₁, hR₁⟩
  have hb_ex : ∃ b ∈ R₁, b ≠ a := by
    by_contra hall
    push Not at hall
    have hR₁_rep : R₁ = Multiset.replicate R₁.card a :=
      Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hcard : R.card = 2 + R₁.card := by rw [hR₁]; simp; omega
    have hRcard : R = Multiset.replicate (2 + R₁.card) a := by
      rw [hR₁, hR₁_rep]
      simp only [Multiset.replicate_add, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.card_replicate, add_zero, ← Multiset.singleton_add]
    rw [← hcard] at hRcard
    exact hnonconst ⟨a, hRcard⟩
  rcases hb_ex with ⟨b, hbR₁, hba⟩
  rcases Multiset.exists_cons_of_mem hbR₁ with ⟨R₂, rfl⟩
  have hR₂_pos : 0 < R₂.card := by
    have hcard : R.card = R₂.card + 3 := by rw [hR₁]; simp
    omega
  obtain ⟨c, hcR₂⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hR₂_pos)
  rcases Multiset.exists_cons_of_mem hcR₂ with ⟨R₃, rfl⟩
  have hle : ∀ u₁ u₂ v₁ v₂ : ZMod 3,
      (u₁ ::ₘ u₂ ::ₘ v₁ ::ₘ v₂ ::ₘ 0) ≤ a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0 →
      (u₁ ::ₘ u₂ ::ₘ v₁ ::ₘ v₂ ::ₘ 0) ≤ R := by
    intro u₁ u₂ v₁ v₂ hsub
    refine hsub.trans ?_
    have hr : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) ≤ a ::ₘ a ::ₘ 0 + b ::ₘ c ::ₘ R₃ := by
      have heq :
          a ::ₘ a ::ₘ 0 + b ::ₘ c ::ₘ R₃ =
            (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0) + R₃ := by
        simp only [← Multiset.singleton_add, add_zero]
        ac_rfl
      rw [heq]
      exact le_self_add
    rw [hR₁]
    exact hr
  by_cases hca : c = a
  · refine ⟨a, a, a, b, hle a a a b ?_, fun h ↦ hba.symm (add_left_cancel h)⟩
    subst hca
    exact le_of_eq (by simp only [← Multiset.singleton_add]; ac_rfl)
  · by_cases hcb : c = b
    · refine ⟨a, a, b, b, hle a a b b ?_, fun h ↦ hba ?_⟩
      · subst hcb
        exact le_rfl
      · rw [← sub_eq_zero, ← zmod3_two_mul_eq_zero_iff (b - a)]
        calc
          (2 : ZMod 3) * (b - a) = (b + b) - (a + a) := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
    · refine ⟨a, c, a, b, hle a c a b ?_, fun h ↦ hcb (add_left_cancel h)⟩
      exact le_of_eq (by simp only [← Multiset.singleton_add]; ac_rfl)

private lemma zmod3_two_sum_ne_zero_or_replicate_zero {R : Multiset (ZMod 3)} (hR : 3 ≤ R.card)
    (hall : ∀ a b : ZMod 3, (a ::ₘ b ::ₘ 0) ≤ R → a + b = 0) :
    R = Multiset.replicate R.card 0 := by
  refine Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ ?_⟩
  rcases Multiset.exists_cons_of_mem hx with ⟨R₁, rfl⟩
  have hR₁_card : 2 ≤ R₁.card := by simp only [Multiset.card_cons] at hR; omega
  obtain ⟨y, hy⟩ :=
    Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < R₁.card))
  rcases Multiset.exists_cons_of_mem hy with ⟨R₂, rfl⟩
  have hR₂_pos : 0 < R₂.card := by simp only [Multiset.card_cons] at hR₁_card; omega
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hR₂_pos)
  rcases Multiset.exists_cons_of_mem hz with ⟨R₃, rfl⟩
  have hxy : x + y = 0 := hall x y (by
    simp only [← Multiset.singleton_add]
    exact add_le_add le_rfl (add_le_add le_rfl (Multiset.zero_le _)))
  have hxz : x + z = 0 := hall x z (by
    have heq : (x ::ₘ y ::ₘ z ::ₘ R₃) = (x ::ₘ z ::ₘ y ::ₘ R₃) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [heq]
    simp only [← Multiset.singleton_add]
    exact add_le_add le_rfl (add_le_add le_rfl (Multiset.zero_le _)))
  have hyz : y + z = 0 := hall y z (by
    have heq : (x ::ₘ y ::ₘ z ::ₘ R₃) = (y ::ₘ z ::ₘ x ::ₘ R₃) := by
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [heq]
    simp only [← Multiset.singleton_add]
    exact add_le_add le_rfl (add_le_add le_rfl (Multiset.zero_le _)))
  rcases zmod3_cases x with rfl | rfl | rfl <;>
    rcases zmod3_cases y with rfl | rfl | rfl <;>
    rcases zmod3_cases z with rfl | rfl | rfl <;>
    first
    | exact absurd hxy (by decide)
    | exact absurd hxz (by decide)
    | exact absurd hyz (by decide)
    | rfl

private lemma zmod3_six_reflections_case {R F : Multiset (ZMod 3)} (hF : F.card = 6) :
    (R.map r + F.map sr).HasProdOneSubseq 6 ∨
      ∃ a b : ZMod 3, a ≠ b ∧ F = Multiset.replicate 5 a + {b} := by
  rcases zmod3_ordered_counts F with ⟨a, b, c, hab, hac, hbc, hcb, hba, hsum⟩
  rw [hF] at hsum
  by_cases ha6 : F.count a = 6
  · have hFsub : (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ F := by
      simpa [Multiset.replicate_succ] using Multiset.le_count_iff_replicate_le.mp ha6.ge
    exact Or.inl (hasProdOneSubseq_six_sr hFsub (by simp))
  by_cases ha5 : F.count a = 5
  · refine Or.inr ⟨a, b, hab, ?_⟩
    have hc0 : F.count c = 0 := by omega
    have hb1 : F.count b = 1 := by omega
    rw [multiset_zmod3_eq_counts_abc F hab hac hbc, ha5, hb1, hc0]
    simp
  by_cases ha4 : F.count a = 4
  · by_cases hb2 : 2 ≤ F.count b
    · have hFsub : (a ::ₘ b ::ₘ b ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ F := by
        have hle := le_of_counts_abc hab hac hbc ha4.ge hb2 (Nat.zero_le _)
        have hperm : (a ::ₘ b ::ₘ b ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) =
            Multiset.replicate 4 a + Multiset.replicate 2 b + Multiset.replicate 0 c := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
            ← Multiset.singleton_add]
          ac_rfl
        rw [hperm]
        exact hle
      exact Or.inl (hasProdOneSubseq_six_sr hFsub (by ring))
    · have hFsub : (a ::ₘ a ::ₘ a ::ₘ b ::ₘ a ::ₘ c ::ₘ 0) ≤ F := by
        have hle := le_of_counts_abc hab hac hbc ha4.ge (by omega : 1 ≤ F.count b)
          (by omega : 1 ≤ F.count c)
        have hperm : (a ::ₘ a ::ₘ a ::ₘ b ::ₘ a ::ₘ c ::ₘ 0) =
            Multiset.replicate 4 a + Multiset.replicate 1 b + Multiset.replicate 1 c := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
            ← Multiset.singleton_add]
          ac_rfl
        rw [hperm]
        exact hle
      refine Or.inl (hasProdOneSubseq_six_sr hFsub ?_)
      have h0 := zmod3_distinct_sum_eq_zero hab hac hbc
      have h3 := zmod3_three_mul_eq_zero a
      calc
        (a - a) + (b - a) + (c - a) = (a + b + c) - (a + a + a) := by ring
        _ = 0 - 0 := by rw [h0, h3]
        _ = 0 := sub_zero 0
  by_cases ha3 : F.count a = 3
  · by_cases hb3 : F.count b = 3
    · have hFsub : (a ::ₘ b ::ₘ a ::ₘ b ::ₘ a ::ₘ b ::ₘ 0) ≤ F := by
        have hle := le_of_counts_abc hab hac hbc ha3.ge hb3.ge (Nat.zero_le _)
        have hperm : (a ::ₘ b ::ₘ a ::ₘ b ::ₘ a ::ₘ b ::ₘ 0) =
            Multiset.replicate 3 a + Multiset.replicate 3 b + Multiset.replicate 0 c := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
            ← Multiset.singleton_add]
          ac_rfl
        rw [hperm]
        exact hle
      exact Or.inl (hasProdOneSubseq_six_sr hFsub (zmod3_three_mul_eq_zero (b - a)))
    · have hFsub : (a ::ₘ b ::ₘ a ::ₘ b ::ₘ c ::ₘ a ::ₘ 0) ≤ F := by
        have hle := le_of_counts_abc hab hac hbc ha3.ge (by omega : 2 ≤ F.count b)
          (by omega : 1 ≤ F.count c)
        have hperm : (a ::ₘ b ::ₘ a ::ₘ b ::ₘ c ::ₘ a ::ₘ 0) =
            Multiset.replicate 3 a + Multiset.replicate 2 b + Multiset.replicate 1 c := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
            ← Multiset.singleton_add]
          ac_rfl
        rw [hperm]
        exact hle
      refine Or.inl (hasProdOneSubseq_six_sr hFsub ?_)
      have h0 := zmod3_distinct_sum_eq_zero hab hac hbc
      have h3 := zmod3_three_mul_eq_zero b
      calc
        (b - a) + (b - a) + (a - c) = (b + b + b) - (a + b + c) := by ring
        _ = 0 - 0 := by rw [h3, h0]
        _ = 0 := sub_zero 0
  · have hFsub : (a ::ₘ a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ 0) ≤ F := by
      have hle := le_of_counts_abc hab hac hbc
        (by omega : 2 ≤ F.count a) (by omega : 2 ≤ F.count b) (by omega : 2 ≤ F.count c)
      have hperm : (a ::ₘ a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ 0) =
          Multiset.replicate 2 a + Multiset.replicate 2 b + Multiset.replicate 2 c := by
        simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero,
          ← Multiset.singleton_add]
        ac_rfl
      rw [hperm]
      exact hle
    exact Or.inl (hasProdOneSubseq_six_sr hFsub (by ring))

/-! ### Case analysis by number of reflections for `|S| = 8` -/

private lemma hasProdOneSubseq_of_card_rot_ge_eight {R F : Multiset (ZMod 3)} (hR : 8 ≤ R.card) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  let e : Multiplicative (ZMod 3) →* DihedralGroup 3 :=
    { toFun := fun x ↦ r (Multiplicative.toAdd x)
      map_one' := r_zero
      map_mul' := fun x y ↦ (r_mul_r _ _).symm }
  have hcard : 3 * Nat.card (Multiplicative (ZMod 3)) - 1 ≤
      (R.map Multiplicative.ofAdd).card := by
    have hnat : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
    rw [hnat, Multiset.card_map]
    omega
  have hsub := Multiset.hasProdOneSubseq_two_mul_card_of_isCyclic hcard
  have hnat : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  rw [hnat] at hsub
  have hmap : ((R.map Multiplicative.ofAdd).map e) = R.map r := by simp [e]
  exact ((hsub.map e).mono (by rw [hmap]; exact le_self_add))

private lemma hasProdOneSubseq_of_card_refl_eq_two {R F : Multiset (ZMod 3)}
    (hR : R.card = 6) (hF : F.card = 2) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  by_cases hRsum : R.sum = 0
  · obtain ⟨l, rfl⟩ := Quot.exists_rep R
    have hlen : (l.map r).length = 6 := by simpa using hR
    have hprod : (l.map r).prod = 1 := by
      rw [list_prod_map_r]
      have hlsum : l.sum = 0 := by simpa using hRsum
      rw [hlsum, r_zero]
    exact hasProdOneSubseq_of_list (l.map r)
      (by rw [← Multiset.map_coe]; exact le_self_add) hlen hprod
  · have hR_nonconst : ¬ ∃ a : ZMod 3, R = Multiset.replicate R.card a := by
      rintro ⟨a, ha⟩
      apply hRsum
      rw [ha, Multiset.sum_replicate, nsmul_eq_mul, hR,
        show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul]
    rcases Multiset.card_eq_two.mp hF with ⟨i, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      rcases zmod3_exists_four_equal_pair_sums (by omega : 5 ≤ R.card) with
        ⟨x₁, x₂, y₁, y₂, hle, hxy⟩
      exact hasProdOneSubseq_two_sr_four_r hle le_rfl (by simp [hxy])
    · rcases zmod3_exists_four_distinct_pair_sums (by omega : 4 ≤ R.card) hR_nonconst with
        ⟨x₁, x₂, y₁, y₂, hle, hxy⟩
      have hd : (x₁ + x₂) - (y₁ + y₂) ≠ 0 := sub_ne_zero.mpr hxy
      have he : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      rcases zmod3_add_or_sub_eq_zero hd he with hadd | hsub
      · exact hasProdOneSubseq_two_sr_four_r hle le_rfl (by rw [← hadd]; ring)
      · have hswap : (j ::ₘ i ::ₘ 0) ≤ (i ::ₘ j ::ₘ 0) :=
          le_of_eq (by simp only [← Multiset.singleton_add]; ac_rfl)
        exact hasProdOneSubseq_two_sr_four_r hle hswap (by rw [← hsub]; ring)

private lemma not_hasProdOneSubseq_six_of_card_refl_eq_one {R F : Multiset (ZMod 3)}
    (hR : R.card = 7) (hF : F.card = 1) :
    ¬ (R.map r + F.map sr).HasProdOneSubseq 6 ↔
      ∃ a b c : ZMod 3, a ≠ b ∧
        R.map r + F.map sr = Multiset.replicate 5 (r a) + Multiset.replicate 2 (r b) + {sr c} := by
  rcases Multiset.card_eq_one.mp hF with ⟨c, rfl⟩
  have hequiv : (R.map r + ({c} : Multiset (ZMod 3)).map sr).HasProdOneSubseq 6 ↔
      ∃ t ≤ R, t.card = 6 ∧ t.sum = 0 := by
    constructor
    · rintro ⟨T, hTS, hTc, hT1⟩
      rcases exists_rot_refl_decomp T with ⟨R', F', rfl⟩
      rcases le_of_map_r_add_sr hTS with ⟨hR', hF'⟩
      have heven : Even F'.card := even_refl_card_of_isProdOne hT1
      have hF'le1 : F'.card ≤ 1 := by simpa using Multiset.card_le_card hF'
      have hF'0 : F'.card = 0 := by rcases heven with ⟨k, hk⟩; omega
      have hF'eq : F' = 0 := Multiset.card_eq_zero.mp hF'0
      subst hF'eq
      simp only [Multiset.map_zero, add_zero] at hTc hT1
      refine ⟨R', hR', by simpa using hTc, ?_⟩
      rcases hT1 with ⟨l, hl, hprod⟩
      have hl' : ∃ lr : List (ZMod 3), (lr : Multiset (ZMod 3)) = R' ∧ lr.map r = l := by
        clear hTS hR' hTc hprod
        induction l generalizing R' with
        | nil =>
          have hR'0 : R' = 0 := (Multiset.map_eq_zero (f := r)).mp (hl.symm.trans rfl)
          exact ⟨[], by simp [hR'0], rfl⟩
        | cons x tl ih =>
          have hx : x ∈ R'.map r := by rw [← hl]; exact Multiset.mem_cons_self x tl
          rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Multiset.exists_cons_of_mem ha with ⟨R'', rfl⟩
          rw [Multiset.map_cons, ← Multiset.cons_coe, Multiset.cons_inj_right] at hl
          rcases ih R'' hl with ⟨lr, rfl, hlr⟩
          exact ⟨a :: lr, rfl, by simp [hlr]⟩
      rcases hl' with ⟨lr, rfl, rfl⟩
      rw [list_prod_map_r] at hprod
      have hsum : lr.sum = 0 := r.inj (hprod.trans r_zero.symm)
      simpa using hsum
    · rintro ⟨t, htR, htc, htsum⟩
      obtain ⟨lt, rfl⟩ := Quot.exists_rep t
      have hlen : (lt.map r).length = 6 := by simpa using htc
      have hprod : (lt.map r).prod = 1 := by
        rw [list_prod_map_r]
        have hltsum : lt.sum = 0 := by simpa using htsum
        rw [hltsum, r_zero]
      exact hasProdOneSubseq_of_list (lt.map r)
        (by rw [← Multiset.map_coe]; exact (Multiset.map_le_map htR).trans le_self_add)
        hlen hprod
  rw [hequiv, ZMod.not_exists_submultiset_two_mul_card_sum_eq_zero_iff (by decide : 2 ≤ 3)
    (by simpa using hR)]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, c, zmod3_isUnit_iff_ne.mp hab, ?_⟩
    simp
  · rintro ⟨a, b, c', hab, heq⟩
    have hc' : c' = c := by
      have hmem : sr c' ∈ R.map r + ({c} : Multiset (ZMod 3)).map sr := by
        rw [heq]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
      rcases Multiset.mem_add.mp hmem with h | h
      · rcases Multiset.mem_map.mp h with ⟨_, _, hh⟩; exact absurd hh (by simp)
      · exact sr.inj (by simpa using h)
    rw [hc'] at heq
    have hRmap : R.map r = Multiset.replicate 5 (r a) + Multiset.replicate 2 (r b) := by
      have heq' := congrArg (· - {sr c}) heq
      simpa [add_assoc] using heq'
    have hR_eq : R = Multiset.replicate 5 a + Multiset.replicate 2 b := by
      refine Multiset.map_injective (fun _ _ h ↦ r.inj h) ?_
      simpa [Multiset.map_add, Multiset.map_replicate] using hRmap
    exact ⟨a, b, zmod3_isUnit_iff_ne.mpr hab, hR_eq⟩

private lemma not_hasProdOneSubseq_six_of_card_refl_eq_three {R F : Multiset (ZMod 3)}
    (hR : R.card = 5) (hF : F.card = 3) :
    ¬ (R.map r + F.map sr).HasProdOneSubseq 6 ↔
      R.map r + F.map sr = Multiset.replicate 5 1 + {sr 0, sr 1, sr 2} := by
  constructor
  · intro hno
    have hF_nodup : ∀ i : ZMod 3, F.count i ≤ 1 := by
      intro i
      by_contra hgt
      have hi : (i ::ₘ i ::ₘ 0) ≤ F := by
        simpa using Multiset.le_count_iff_replicate_le.mp (by omega : 2 ≤ F.count i)
      rcases zmod3_exists_four_equal_pair_sums (by omega : 5 ≤ R.card) with
        ⟨x₁, x₂, y₁, y₂, hle, hxy⟩
      exact hno (hasProdOneSubseq_two_sr_four_r hle hi (by simp [hxy]))
    have hF_eq : F = {0, 1, 2} := by
      have hcnt := card_multiset_zmod3 F
      have h0 := hF_nodup 0; have h1 := hF_nodup 1; have h2 := hF_nodup 2
      have hc0 : F.count 0 = 1 := by omega
      have hc1 : F.count 1 = 1 := by omega
      have hc2 : F.count 2 = 1 := by omega
      rw [multiset_zmod3_eq_counts F, hc0, hc1, hc2]
      simp [← Multiset.singleton_add, add_assoc]
    have hR_const : ∃ a : ZMod 3, R = Multiset.replicate 5 a := by
      by_contra hnonconst
      have hnonconst' : ¬ ∃ a : ZMod 3, R = Multiset.replicate R.card a := by
        rintro ⟨a, ha⟩; exact hnonconst ⟨a, by simpa [hR] using ha⟩
      rcases zmod3_exists_four_distinct_pair_sums (by omega : 4 ≤ R.card) hnonconst' with
        ⟨x₁, x₂, y₁, y₂, hle, hxy⟩
      set d := (x₁ + x₂) - (y₁ + y₂)
      have hd : d ≠ 0 := sub_ne_zero.mpr hxy
      have hFsub : (0 ::ₘ (-d) ::ₘ 0) ≤ F := by
        rw [hF_eq]
        rcases zmod3_cases d with hd0 | hd1 | hd2
        · exact absurd hd0 hd
        · rw [hd1]; decide
        · rw [hd2]; decide
      exact hno (hasProdOneSubseq_two_sr_four_r hle hFsub (by simp [d]))
    rcases hR_const with ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · subst ha0
      rw [hF_eq]
      simp [r_zero, ← Multiset.singleton_add, add_assoc]
    · exfalso
      have hRsub : (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ Multiset.replicate 5 a := by
        simp [Multiset.replicate_succ]
      have hFsub : (0 ::ₘ (-a) ::ₘ 0) ≤ F := by
        rw [hF_eq]
        rcases zmod3_cases a with rfl | rfl | rfl
        · exact absurd rfl ha0
        · rw [show -(1 : ZMod 3) = 2 by decide]; decide
        · rw [show -(2 : ZMod 3) = 1 by decide]; decide
      exact hno (hasProdOneSubseq_four_r_two_sr hRsub hFsub (by
        have h4 : a + a + a + a = a := by
          rcases zmod3_cases a with rfl | rfl | rfl <;> decide
        rw [h4]; ring))
  · intro heq
    rw [heq]
    rintro ⟨T, hTS, hTc, hT1⟩
    rcases exists_rot_refl_decomp T with ⟨R', F', rfl⟩
    have heq' : Multiset.replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2} =
        (Multiset.replicate 5 (0 : ZMod 3)).map r + ({0, 1, 2} : Multiset (ZMod 3)).map sr := by
      simp [r_zero, ← Multiset.singleton_add, add_assoc]
    rw [heq'] at hTS
    rcases le_of_map_r_add_sr hTS with ⟨hR', hF'⟩
    have hR'c : R'.card ≤ 5 := by simpa using Multiset.card_le_card hR'
    have hF'c : F'.card ≤ 3 := by simpa using Multiset.card_le_card hF'
    have hcard : R'.card + F'.card = 6 := by simpa using hTc
    have heven : Even F'.card := even_refl_card_of_isProdOne hT1
    have hF'2 : F'.card = 2 := by rcases heven with ⟨k, hk⟩; omega
    have hR'_zero : ∀ x ∈ R', x = 0 := fun x hx ↦
      Multiset.eq_of_mem_replicate (Multiset.mem_of_le hR' hx)
    rcases Multiset.card_eq_two.mp hF'2 with ⟨i, j, hF'ij⟩
    have hij : i ≠ j := by
      rintro rfl
      have hcnt := (Multiset.le_iff_count.mp hF') i
      rw [hF'ij] at hcnt
      rcases zmod3_cases i with rfl | rfl | rfl
      · exact absurd hcnt (by decide)
      · exact absurd hcnt (by decide)
      · exact absurd hcnt (by decide)
    rcases hT1 with ⟨l, hl, hprod⟩
    have h1_rot : ∀ x ∈ R'.map r, x = (1 : DihedralGroup 3) := fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [hR'_zero y hy, r_zero]
    have hprod_filt : l.prod = ((l.filter (· ≠ 1)).prod) := by
      clear hTS hTc hR' hF' hR'c hF'c hcard heven hF'2 hR'_zero hF'ij hij hl hprod h1_rot
      induction l with
      | nil => simp
      | cons a tl ih =>
        by_cases ha : a = 1
        · subst ha; simp [ih]
        · simp [ha, ih]
    have hl_filt : (l.filter (· ≠ 1) : Multiset (DihedralGroup 3)) = {sr i, sr j} := by
      have hcoe : ((l.filter (· ≠ 1) : List (DihedralGroup 3)) : Multiset (DihedralGroup 3)) =
          (R'.map r + F'.map sr).filter (· ≠ 1) := by
        rw [← hl]; simp
      rw [hcoe, Multiset.filter_add]
      have hf1 : (R'.map r).filter (· ≠ 1) = 0 := by
        rw [Multiset.filter_eq_nil]; intro x hx; simp [h1_rot x hx]
      have hf2 : (F'.map sr).filter (· ≠ 1) = F'.map sr := by
        rw [Multiset.filter_eq_self]; intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact TauCeti.dihedralSr_ne_one a
      rw [hf1, zero_add, hf2, hF'ij]
      simp [← Multiset.singleton_add]
    have hlen_filt : (l.filter (· ≠ 1)).length = 2 := by
      have := congrArg Multiset.card hl_filt
      simpa using this
    rcases List.length_eq_two.mp hlen_filt with ⟨x, y, hxy⟩
    rw [hxy] at hl_filt hprod_filt
    rw [hprod_filt, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hx_mem : x ∈ ({sr i, sr j} : Multiset (DihedralGroup 3)) := by
      rw [← hl_filt]
      exact Multiset.mem_coe.mpr (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl
    · have hy_eq : y = sr j := by
        have h' := congrArg (· - ({sr i} : Multiset (DihedralGroup 3))) hl_filt
        simpa [← Multiset.singleton_add] using h'
      subst hy_eq
      rw [sr_mul_sr] at hprod
      exact hij (sub_eq_zero.mp (r.inj (hprod.trans r_zero.symm))).symm
    · have hy_eq : y = sr i := by
        have h' := congrArg (· - ({sr j} : Multiset (DihedralGroup 3))) hl_filt
        simpa [← Multiset.singleton_add] using h'
      subst hy_eq
      rw [sr_mul_sr] at hprod
      exact hij (sub_eq_zero.mp (r.inj (hprod.trans r_zero.symm)))

private lemma hasProdOneSubseq_of_card_refl_eq_four {R F : Multiset (ZMod 3)}
    (hR : R.card = 4) (hF : F.card = 4) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  rcases zmod3_exists_dup_of_four_le (by omega : 4 ≤ F.card) with ⟨i, hi⟩
  rcases Multiset.le_iff_exists_add.mp hi with ⟨F', hF'⟩
  have hF'c : F'.card = 2 := by
    have := congrArg Multiset.card hF'
    simpa [hF] using this
  rcases Multiset.card_eq_two.mp hF'c with ⟨u, v, rfl⟩
  by_cases huv : u = v
  · subst huv
    rcases zmod3_exists_dup_of_four_le (by omega : 4 ≤ R.card) with ⟨a, ha⟩
    have hFsub : (i ::ₘ i ::ₘ u ::ₘ u ::ₘ 0) ≤ F := by
      rw [hF']
      exact le_of_eq (by simp only [← Multiset.singleton_add, add_zero]; ac_rfl)
    exact hasProdOneSubseq_r_sr_r_sr_sr_sr ha hFsub
  · by_cases hex : ∃ a b : ZMod 3, (a ::ₘ b ::ₘ 0) ≤ R ∧ a + b ≠ 0
    · rcases hex with ⟨a, b, hab, hab0⟩
      have he : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      rcases zmod3_add_or_sub_eq_zero hab0 he with hadd | hsub
      · have hFsub : (i ::ₘ i ::ₘ u ::ₘ v ::ₘ 0) ≤ F := by
          rw [hF']
          exact le_of_eq (by simp only [← Multiset.singleton_add, add_zero]; ac_rfl)
        exact hasProdOneSubseq_four_sr_two_r hab hFsub (by rw [← hadd]; ring)
      · have hFsub : (i ::ₘ i ::ₘ v ::ₘ u ::ₘ 0) ≤ F := by
          rw [hF']
          exact le_of_eq (by simp only [← Multiset.singleton_add, add_zero]; ac_rfl)
        exact hasProdOneSubseq_four_sr_two_r hab hFsub (by rw [← hsub]; ring)
    · push Not at hex
      have hR_zero : R = Multiset.replicate 4 0 := by
        simpa [hR] using zmod3_two_sum_ne_zero_or_replicate_zero (by omega : 3 ≤ R.card) hex
      have hRsub : (0 ::ₘ 0 ::ₘ 0 ::ₘ 0 ::ₘ 0) ≤ R := by rw [hR_zero]; decide
      exact hasProdOneSubseq_four_r_two_sr hRsub hi (by simp)

private lemma hasProdOneSubseq_of_card_refl_eq_five {R F : Multiset (ZMod 3)}
    (hR : R.card = 3) (hF : F.card = 5) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  rcases zmod3_exists_dup_of_four_le (by omega : 4 ≤ F.card) with ⟨i, hi⟩
  rcases Multiset.le_iff_exists_add.mp hi with ⟨F', hF'⟩
  have hF'c : F'.card = 3 := by
    have := congrArg Multiset.card hF'
    simpa [hF] using this
  by_cases hF'dup : ∃ u : ZMod 3, (u ::ₘ u ::ₘ 0) ≤ F'
  · rcases hF'dup with ⟨u, hu⟩
    have hFsub : (i ::ₘ i ::ₘ u ::ₘ u ::ₘ 0) ≤ F := by
      rw [hF']
      have hadd := add_le_add (le_rfl : (i ::ₘ i ::ₘ 0) ≤ i ::ₘ i ::ₘ 0) hu
      simpa [← Multiset.singleton_add, add_assoc] using hadd
    by_cases hRdup : ∃ a : ZMod 3, (a ::ₘ a ::ₘ 0) ≤ R
    · rcases hRdup with ⟨a, ha⟩
      exact hasProdOneSubseq_r_sr_r_sr_sr_sr ha hFsub
    · have hR_nodup : ∀ a : ZMod 3, R.count a ≤ 1 := by
        intro a
        by_contra hgt
        have h2 : 2 ≤ R.count a := by omega
        exact hRdup ⟨a, by simpa [Multiset.replicate_succ] using
          Multiset.le_count_iff_replicate_le.mp h2⟩
      have hcnt := card_multiset_zmod3 R
      have h0 := hR_nodup 0; have h1 := hR_nodup 1; have h2 := hR_nodup 2
      have hc0 : R.count 0 = 1 := by omega
      have hc1 : R.count 1 = 1 := by omega
      have hc2 : R.count 2 = 1 := by omega
      have hR_eq : R = {0, 1, 2} := by
        rw [multiset_zmod3_eq_counts R, hc0, hc1, hc2]; simp [← Multiset.singleton_add, add_assoc]
      have hR12 : (1 ::ₘ 2 ::ₘ 0) ≤ R := by
        rw [hR_eq]; decide
      exact hasProdOneSubseq_four_sr_two_r hR12 hFsub
        (by rw [sub_self, sub_self, zero_add, zero_add]; decide)
  · have hF'_nodup : ∀ u : ZMod 3, F'.count u ≤ 1 := by
      intro u
      by_contra hgt
      have h2 : 2 ≤ F'.count u := by omega
      exact hF'dup ⟨u, by simpa [Multiset.replicate_succ] using
        Multiset.le_count_iff_replicate_le.mp h2⟩
    have hcnt := card_multiset_zmod3 F'
    have h0 := hF'_nodup 0; have h1 := hF'_nodup 1; have h2 := hF'_nodup 2
    have hc0 : F'.count 0 = 1 := by omega
    have hc1 : F'.count 1 = 1 := by omega
    have hc2 : F'.count 2 = 1 := by omega
    have hF'_eq : F' = {0, 1, 2} := by
      rw [multiset_zmod3_eq_counts F', hc0, hc1, hc2]; simp [← Multiset.singleton_add, add_assoc]
    by_cases hex : ∃ a b : ZMod 3, (a ::ₘ b ::ₘ 0) ≤ R ∧ a + b ≠ 0
    · rcases hex with ⟨a, b, hab, hab0⟩
      set u : ZMod 3 := 0
      set v : ZMod 3 := -(a + b)
      have hv0 : v ≠ 0 := neg_ne_zero.mpr hab0
      have huv : (u ::ₘ v ::ₘ 0) ≤ F' := by
        rw [hF'_eq]
        rcases zmod3_cases v with hv | hv | hv <;> rw [hv]
        · exact absurd hv hv0
        · decide
        · decide
      have hFsub : (i ::ₘ i ::ₘ u ::ₘ v ::ₘ 0) ≤ F := by
        have hperm :
            (i ::ₘ i ::ₘ u ::ₘ v ::ₘ 0) = (i ::ₘ i ::ₘ 0) + (u ::ₘ v ::ₘ 0) := by
          simp only [← Multiset.singleton_add]; ac_rfl
        rw [hperm, hF']
        exact add_le_add le_rfl huv
      exact hasProdOneSubseq_four_sr_two_r hab hFsub (by simp [u, v])
    · push Not at hex
      have hR_zero : R = Multiset.replicate 3 0 := by
        simpa [hR] using zmod3_two_sum_ne_zero_or_replicate_zero (by omega : 3 ≤ R.card) hex
      have hRsub : (0 ::ₘ 0 ::ₘ 0) ≤ R := by rw [hR_zero]; decide
      rcases zmod3_cases i with rfl | rfl | rfl
      · have hle :
            ((0 : ZMod 3) ::ₘ 0 ::ₘ 1 ::ₘ 2 ::ₘ 0) ≤ (0 ::ₘ 0 ::ₘ 0) + F' := by
          rw [hF'_eq]; decide
        have hFsub : ((0 : ZMod 3) ::ₘ 0 ::ₘ 1 ::ₘ 2 ::ₘ 0) ≤ F := by rw [hF']; exact hle
        exact hasProdOneSubseq_four_sr_two_zero hRsub hFsub (by decide)
      · have hle :
            ((1 : ZMod 3) ::ₘ 1 ::ₘ 0 ::ₘ 2 ::ₘ 0) ≤ (1 ::ₘ 1 ::ₘ 0) + F' := by
          rw [hF'_eq]; decide
        have hFsub : ((1 : ZMod 3) ::ₘ 1 ::ₘ 0 ::ₘ 2 ::ₘ 0) ≤ F := by rw [hF']; exact hle
        exact hasProdOneSubseq_four_sr_two_zero hRsub hFsub (by decide)
      · have hle :
            ((2 : ZMod 3) ::ₘ 2 ::ₘ 0 ::ₘ 1 ::ₘ 0) ≤ (2 ::ₘ 2 ::ₘ 0) + F' := by
          rw [hF'_eq]; decide
        have hFsub : ((2 : ZMod 3) ::ₘ 2 ::ₘ 0 ::ₘ 1 ::ₘ 0) ≤ F := by rw [hF']; exact hle
        exact hasProdOneSubseq_four_sr_two_zero hRsub hFsub (by decide)

private lemma hasProdOneSubseq_of_card_refl_eq_six {R F : Multiset (ZMod 3)}
    (hR : R.card = 2) (hF : F.card = 6) :
    (R.map r + F.map sr).HasProdOneSubseq 6 := by
  rcases zmod3_six_reflections_case (R := R) hF with h | ⟨a, b, hab, rfl⟩
  · exact h
  · rcases Multiset.card_eq_two.mp hR with ⟨x, y, rfl⟩
    by_cases hxy : x + y = 0
    · have hF4 : (a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ Multiset.replicate 5 a + {b} := by
        refine le_trans ?_ le_self_add
        simp [Multiset.replicate_succ]
      exact hasProdOneSubseq_four_sr_two_r le_rfl hF4 (by simp [hxy])
    · have hFsub : (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) ≤ Multiset.replicate 5 a + {b} := by
        simp [Multiset.replicate_succ, ← Multiset.singleton_add, add_assoc]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      rcases zmod3_add_or_sub_eq_zero hxy hba with hadd | hsub
      · exact hasProdOneSubseq_four_sr_two_r le_rfl hFsub (by rw [← hadd]; ring)
      · have hFsub' : (a ::ₘ a ::ₘ b ::ₘ a ::ₘ 0) ≤ Multiset.replicate 5 a + {b} := by
          have heq : (a ::ₘ a ::ₘ b ::ₘ a ::ₘ 0) = (a ::ₘ a ::ₘ a ::ₘ b ::ₘ 0) := by
            simp only [← Multiset.singleton_add]; ac_rfl
          rw [heq]; exact hFsub
        exact hasProdOneSubseq_four_sr_two_r le_rfl hFsub' (by rw [← hsub]; ring)

private lemma hasProdOneSubseq_of_card_refl_ge_seven {R F : Multiset (ZMod 3)}
    (hF : 7 ≤ F.card) : (R.map r + F.map sr).HasProdOneSubseq 6 := by
  classical
  obtain ⟨F₇, hF₇_le, hF₇_c⟩ : ∃ F₇ ≤ F, F₇.card = 7 := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep F
    exact ⟨(l.take 7 : List (ZMod 3)), Multiset.coe_le.mpr ((List.take_sublist 7 l).subperm),
      by simp [List.length_take, Nat.min_eq_left (by simpa using hF)]⟩
  rcases zmod3_ordered_counts F₇ with ⟨a, b, c, hab, hac, hbc, hcb, hba, hsum⟩
  rw [hF₇_c] at hsum
  by_cases ha6 : 6 ≤ F₇.count a
  · have hFsub : (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ F := by
      have h6 : (a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0) ≤ F₇ := by
        simpa [Multiset.replicate_succ] using Multiset.le_count_iff_replicate_le.mp ha6
      exact h6.trans hF₇_le
    exact hasProdOneSubseq_six_sr hFsub (by simp)
  · have ha_pos : 0 < F₇.count a := by omega
    have hx_mem : a ∈ F₇ := Multiset.count_pos.mp ha_pos
    set F' := F₇ - {a}
    have hF'c : F'.card = 6 := by
      rw [Multiset.card_sub (Multiset.singleton_le.mpr hx_mem), hF₇_c, Multiset.card_singleton]
    have hF'_le4 : ∀ z : ZMod 3, F'.count z ≤ 4 := by
      intro z
      rw [Multiset.count_sub]
      rcases zmod3_eq_three_or hab hac hbc (z := z) with rfl | rfl | rfl
      · simp only [Multiset.count_singleton_self]; omega
      · simp [hab.symm]; omega
      · simp [hac.symm]; omega
    rcases zmod3_six_reflections_case (R := 0) hF'c with h | ⟨u, v, huv, hF'eq⟩
    · rw [Multiset.map_zero, zero_add] at h
      exact h.mono ((Multiset.map_le_map ((Multiset.sub_le_self F₇ {a}).trans hF₇_le)).trans
        le_add_self)
    · exfalso
      have hcnt_u := congrArg (fun m ↦ m.count u) hF'eq
      simp [huv] at hcnt_u
      have := hF'_le4 u
      omega

/-! ### Equivalence with generator presentation -/

private lemma closure_r_one_sr_zero :
    Subgroup.closure ({r (1 : ZMod 3), sr (0 : ZMod 3)} : Set (DihedralGroup 3)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hr : r (1 : ZMod 3) ∈ Subgroup.closure ({r (1 : ZMod 3), sr (0 : ZMod 3)} : Set _) :=
    Subgroup.subset_closure (by simp)
  have hsr : sr (0 : ZMod 3) ∈ Subgroup.closure ({r (1 : ZMod 3), sr (0 : ZMod 3)} : Set _) :=
    Subgroup.subset_closure (by simp)
  cases g with
  | r i =>
    have hi : (r (1 : ZMod 3)) ^ (i.val : ℕ) = r i := by simp
    rw [← hi]
    exact pow_mem hr i.val
  | sr i =>
    have hi : sr (0 : ZMod 3) * (r (1 : ZMod 3)) ^ (i.val : ℕ) = sr i := by simp [sr_mul_r]
    rw [← hi]
    exact mul_mem hsr (pow_mem hr i.val)

private lemma generators_form_of_dihedral_three (α τ : DihedralGroup 3)
    (hα3 : α ^ 3 = 1) (hclos : Subgroup.closure ({α, τ} : Set (DihedralGroup 3)) = ⊤) :
    (∃ d : ZMod 3, d ≠ 0 ∧ α = r d) ∧ ∃ k : ZMod 3, τ = sr k := by
  have hα_rot : ∃ d : ZMod 3, d ≠ 0 ∧ α = r d := by
    cases α with
    | r d =>
      refine ⟨d, ?_, rfl⟩
      rintro rfl
      rw [r_zero] at hclos
      have hle : Subgroup.closure ({1, τ} : Set (DihedralGroup 3)) ≤ Subgroup.zpowers τ := by
        rw [Subgroup.closure_le]
        rintro x (rfl | hx)
        · exact one_mem _
        · rw [Set.mem_singleton_iff.mp hx]
          exact Subgroup.mem_zpowers τ
      rw [hclos, top_le_iff] at hle
      have hcard := congrArg (fun H : Subgroup (DihedralGroup 3) ↦ Nat.card H) hle
      have hcard_top : Nat.card (⊤ : Subgroup (DihedralGroup 3)) = 6 := by
        rw [Subgroup.card_top, DihedralGroup.nat_card]
      rw [Nat.card_zpowers, hcard_top] at hcard
      have hord : orderOf τ = 2 ∨ orderOf τ = 3 ∨ orderOf τ = 1 := by
        cases τ with
        | sr k => exact Or.inl (orderOf_sr k)
        | r m =>
          have hm3 : (r m) ^ 3 = 1 := by rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
          have hdvd : orderOf (r m) ∣ 3 := orderOf_dvd_of_pow_eq_one hm3
          have hle3 := Nat.le_of_dvd (by decide) hdvd
          rcases (by omega : orderOf (r m) = 1 ∨ orderOf (r m) = 2 ∨ orderOf (r m) = 3) with
            h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      omega
    | sr k =>
      exfalso
      have h3 : (sr k) ^ 3 = sr k := by simp [pow_succ, sr_mul_sr]
      rw [h3] at hα3
      exact TauCeti.dihedralSr_ne_one k hα3
  rcases hα_rot with ⟨d, hd, rfl⟩
  have hτ_sr : ∃ k : ZMod 3, τ = sr k := by
    cases τ with
    | sr k => exact ⟨k, rfl⟩
    | r m =>
      exfalso
      have hle : Subgroup.closure ({r d, r m} : Set (DihedralGroup 3)) ≤
          TauCeti.dihedralRotations 3 := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl) <;> exact TauCeti.r_mem_dihedralRotations _
      rw [hclos] at hle
      exact TauCeti.sr_notMem_dihedralRotations 0 (hle trivial)
  exact ⟨⟨d, hd, rfl⟩, hτ_sr⟩

private lemma sr_triple_eq {k d : ZMod 3} (hd : d ≠ 0) :
    ({sr k, sr (k + d), sr (k + 2 * d)} : Multiset (DihedralGroup 3)) = {sr 0, sr 1, sr 2} := by
  rcases zmod3_cases k with rfl | rfl | rfl <;>
    rcases zmod3_cases d with rfl | rfl | rfl
  · exact absurd rfl hd
  · rw [show (0 + 1 : ZMod 3) = 1 by decide, show (0 + 2 * 1 : ZMod 3) = 2 by decide]
  · rw [show (0 + 2 : ZMod 3) = 2 by decide, show (0 + 2 * 2 : ZMod 3) = 1 by decide]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · exact absurd rfl hd
  · rw [show (1 + 1 : ZMod 3) = 2 by decide, show (1 + 2 * 1 : ZMod 3) = 0 by decide]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · rw [show (1 + 2 : ZMod 3) = 0 by decide, show (1 + 2 * 2 : ZMod 3) = 2 by decide]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · exact absurd rfl hd
  · rw [show (2 + 1 : ZMod 3) = 0 by decide, show (2 + 2 * 1 : ZMod 3) = 1 by decide]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · rw [show (2 + 2 : ZMod 3) = 1 by decide, show (2 + 2 * 2 : ZMod 3) = 0 by decide]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma isUnit_intCast_sub_three_iff (t₁ t₂ : ℤ) :
    IsUnit (((t₁ : ZMod 3) - (t₂ : ZMod 3))) ↔ Int.gcd (t₁ - t₂) 3 = 1 := by
  rw [← Int.cast_sub, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]
  norm_cast

end DihedralGaoHelpers

open DihedralGaoHelpers DihedralGroup

namespace Multiset

/-- **Coordinate inverse theorem for `DihedralGroup 3` at length `8`**: a multiset `S` over
`DihedralGroup 3` of cardinality `8` has no `6`-product-one subsequence if and only if either
`S = replicate 5 (r a) + replicate 2 (r b) + {sr c}` with `a ≠ b` or
`S = replicate 5 1 + {sr 0, sr 1, sr 2}`. -/
theorem not_hasProdOneSubseq_six_iff_dihedral_three {S : Multiset (DihedralGroup 3)}
    (hS : S.card = 8) :
    ¬ S.HasProdOneSubseq 6 ↔
      (∃ a b c : ZMod 3, a ≠ b ∧
        S = replicate 5 (r a) + replicate 2 (r b) + {sr c}) ∨
      S = replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2} := by
  constructor
  · intro hno
    rcases exists_rot_refl_decomp S with ⟨R, F, rfl⟩
    have hcard : R.card + F.card = 8 := by simpa using hS
    rcases (by omega : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 ∨ F.card = 4 ∨
        F.card = 5 ∨ F.card = 6 ∨ 7 ≤ F.card) with
      hF | hF | hF | hF | hF | hF | hF | hF
    · exact absurd (hasProdOneSubseq_of_card_rot_ge_eight (by omega)) hno
    · exact Or.inl ((not_hasProdOneSubseq_six_of_card_refl_eq_one (by omega) hF).mp hno)
    · exact absurd (hasProdOneSubseq_of_card_refl_eq_two (by omega) hF) hno
    · exact Or.inr ((not_hasProdOneSubseq_six_of_card_refl_eq_three (by omega) hF).mp hno)
    · exact absurd (hasProdOneSubseq_of_card_refl_eq_four (by omega) hF) hno
    · exact absurd (hasProdOneSubseq_of_card_refl_eq_five (by omega) hF) hno
    · exact absurd (hasProdOneSubseq_of_card_refl_eq_six (by omega) hF) hno
    · exact absurd (hasProdOneSubseq_of_card_refl_ge_seven hF) hno
  · rintro (⟨a, b, c, hab, rfl⟩ | rfl)
    · have heq : replicate 5 (r a) + replicate 2 (r b) + {sr c} =
          (replicate 5 a + replicate 2 b).map r + ({c} : Multiset (ZMod 3)).map sr := by
        simp
      rw [heq]
      exact (not_hasProdOneSubseq_six_of_card_refl_eq_one (by simp) (by simp)).mpr
        ⟨a, b, c, hab, by simp⟩
    · have heq : replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2} =
          (replicate 5 (0 : ZMod 3)).map r + ({0, 1, 2} : Multiset (ZMod 3)).map sr := by
        simp [r_zero, ← singleton_add, add_assoc]
      rw [heq]
      exact (not_hasProdOneSubseq_six_of_card_refl_eq_three (by simp) (by simp)).mpr heq

/-- **Direct `9`-element product-one theorem for `DihedralGroup 3`**: every multiset over
`DihedralGroup 3` of cardinality at least `9` contains a `6`-product-one subsequence. -/
theorem hasProdOneSubseq_six_of_nine_le_card {S : Multiset (DihedralGroup 3)}
    (hS : 9 ≤ S.card) : S.HasProdOneSubseq 6 := by
  obtain ⟨S₉, hS₉_le, hS₉_c⟩ : ∃ S₉ ≤ S, S₉.card = 9 := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep S
    exact ⟨(l.take 9 : List (DihedralGroup 3)), coe_le.mpr ((List.take_sublist 9 l).subperm),
      by simp [List.length_take, Nat.min_eq_left (by simpa using hS)]⟩
  obtain ⟨x, hx⟩ := exists_mem_of_ne_zero (card_pos.mp (by omega : 0 < S₉.card))
  rcases exists_cons_of_mem hx with ⟨S₀, hS₀_eq⟩
  have hS₀_c : S₀.card = 8 := by rw [hS₀_eq, card_cons] at hS₉_c; omega
  by_cases h0 : S₀.HasProdOneSubseq 6
  · exact h0.mono ((hS₀_eq ▸ le_cons_self S₀ x).trans hS₉_le)
  · suffices S₉.HasProdOneSubseq 6 from this.mono hS₉_le
    rw [hS₀_eq]
    rw [not_hasProdOneSubseq_six_iff_dihedral_three hS₀_c] at h0
    rcases h0 with ⟨a, b, c, hab, hS₀⟩ | hS₀
    · rw [hS₀]
      cases x with
      | r y =>
        have heq : r y ::ₘ (replicate 5 (r a) + replicate 2 (r b) + {sr c}) =
            (y ::ₘ replicate 5 a + replicate 2 b).map r + ({c} : Multiset (ZMod 3)).map sr := by
          simp only [map_add, map_replicate, ← singleton_add]
          ac_rfl
        rw [heq]
        exact hasProdOneSubseq_of_card_rot_ge_eight (by simp)
      | sr d =>
        have hsub : (replicate 4 a + replicate 2 b).map r + ({c, d} : Multiset (ZMod 3)).map sr ≤
            sr d ::ₘ (replicate 5 (r a) + replicate 2 (r b) + {sr c}) := by
          have h45 : replicate 4 a ≤ replicate 5 a := (replicate_le_replicate a).mpr (by omega)
          have hle : (replicate 4 a + replicate 2 b).map r +
              ({c, d} : Multiset (ZMod 3)).map sr ≤
              (replicate 5 a + replicate 2 b).map r + ({c, d} : Multiset (ZMod 3)).map sr :=
            add_le_add (map_le_map (add_le_add h45 le_rfl)) le_rfl
          have heq : sr d ::ₘ (replicate 5 (r a) + replicate 2 (r b) + {sr c}) =
              (replicate 5 a + replicate 2 b).map r +
                ({c, d} : Multiset (ZMod 3)).map sr := by
            simp only [map_add, map_replicate, ← singleton_add]
            ac_rfl
          rw [heq]
          exact hle
        exact (hasProdOneSubseq_of_card_refl_eq_two (R := replicate 4 a + replicate 2 b)
          (F := {c, d}) (by simp) (by simp)).mono hsub
    · rw [hS₀]
      cases x with
      | r y =>
        by_cases hy0 : y = 0
        · subst hy0
          refine hasProdOneSubseq_of_list [1, 1, 1, 1, 1, 1] ?_ rfl (by simp)
          rw [r_zero]
          have h6 : ([1, 1, 1, 1, 1, 1] : List (DihedralGroup 3)) = List.replicate 6 1 := rfl
          rw [h6, coe_replicate, ← singleton_add]
          have hrep : replicate 6 (1 : DihedralGroup 3) = {1} + replicate 5 1 := by
            rw [← replicate_one, ← replicate_add]
          rw [hrep]
          exact add_le_add le_rfl le_self_add
        · have heq : r y ::ₘ (replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2}) =
              (y ::ₘ replicate 5 0).map r + ({0, 1, 2} : Multiset (ZMod 3)).map sr := by
            simp [r_zero, ← singleton_add, add_assoc]
          rw [heq]
          have hRsub : (y ::ₘ 0 ::ₘ 0 ::ₘ 0 ::ₘ 0) ≤ y ::ₘ replicate 5 0 := by
            refine cons_le_cons y ?_
            simp [replicate_succ]
          have hFsub : (0 ::ₘ (-y) ::ₘ 0) ≤ ({0, 1, 2} : Multiset (ZMod 3)) := by
            rcases zmod3_cases y with rfl | rfl | rfl
            · exact absurd rfl hy0
            · rw [show -(1 : ZMod 3) = 2 by decide]; decide
            · rw [show -(2 : ZMod 3) = 1 by decide]; decide
          exact hasProdOneSubseq_four_r_two_sr hRsub hFsub (by simp)
      | sr i =>
        have heq : sr i ::ₘ (replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2}) =
            (replicate 5 (0 : ZMod 3)).map r + (i ::ₘ {0, 1, 2} : Multiset (ZMod 3)).map sr := by
          simp only [← singleton_add]
          ac_rfl
        rw [heq]
        have hRsub : (0 ::ₘ 0 ::ₘ 0 ::ₘ 0 ::ₘ 0) ≤ replicate 5 (0 : ZMod 3) := by decide
        have hFsub : (i ::ₘ i ::ₘ 0) ≤ i ::ₘ ({0, 1, 2} : Multiset (ZMod 3)) := by
          refine cons_le_cons i (singleton_le.mpr ?_)
          rcases zmod3_cases i with rfl | rfl | rfl <;> simp
        exact hasProdOneSubseq_four_r_two_sr hRsub hFsub (by simp)

/-- **Generator-presentation inverse theorem for `DihedralGroup 3` at length `8`**: a multiset
`S` over `DihedralGroup 3` of cardinality `8` has no `6`-product-one subsequence if and only if
there exist dihedral generators `α, τ` of `DihedralGroup 3` (`τ ^ 2 = 1`, `α ^ 3 = 1`,
`α * τ = τ * α⁻¹`, `Subgroup.closure {α, τ} = ⊤`) such that either
`S = replicate 5 (α ^ t₁) + replicate 2 (α ^ t₂) + {τ * α ^ t₃}` with
`Int.gcd (t₁ - t₂) 3 = 1`, or `S = replicate 5 1 + {τ, τ * α, τ * α ^ 2}`. -/
theorem not_hasProdOneSubseq_six_iff_dihedral_three_presentation
    {S : Multiset (DihedralGroup 3)} (hS : S.card = 8) :
    ¬ S.HasProdOneSubseq 6 ↔
      ∃ α τ : DihedralGroup 3,
        τ ^ 2 = 1 ∧ α ^ 3 = 1 ∧ α * τ = τ * α⁻¹ ∧
        Subgroup.closure ({α, τ} : Set (DihedralGroup 3)) = ⊤ ∧
        ((∃ t₁ t₂ t₃ : ℤ, Int.gcd (t₁ - t₂) 3 = 1 ∧
          S = replicate 5 (α ^ t₁) + replicate 2 (α ^ t₂) + {τ * α ^ t₃}) ∨
         S = replicate 5 1 + {τ, τ * α, τ * α ^ 2}) := by
  rw [not_hasProdOneSubseq_six_iff_dihedral_three hS]
  constructor
  · rintro (⟨a, b, c, hab, rfl⟩ | rfl)
    · refine ⟨r 1, sr 0, by simp [sq],
        by rw [r_pow, one_mul, ZMod.natCast_self, r_zero],
        by simp [r_mul_sr, sr_mul_r], closure_r_one_sr_zero,
        Or.inl ⟨a.val, b.val, c.val, ?_, ?_⟩⟩
      · rw [← isUnit_intCast_sub_three_iff, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact zmod3_isUnit_iff_ne.mpr hab
      · simp [sr_mul_r]
    · refine ⟨r 1, sr 0, by simp [sq],
        by rw [r_pow, one_mul, ZMod.natCast_self, r_zero],
        by simp [r_mul_sr, sr_mul_r], closure_r_one_sr_zero, Or.inr ?_⟩
      simp [sr_mul_r]
  · rintro ⟨α, τ, _, hα3, _, hclos, hform⟩
    rcases generators_form_of_dihedral_three α τ hα3 hclos with
      ⟨⟨d, hd, rfl⟩, ⟨k, rfl⟩⟩
    rcases hform with ⟨t₁, t₂, t₃, hgcd, rfl⟩ | rfl
    · refine Or.inl ⟨d * (t₁ : ZMod 3), d * (t₂ : ZMod 3), k + d * (t₃ : ZMod 3), ?_, ?_⟩
      · have hne : (t₁ : ZMod 3) ≠ (t₂ : ZMod 3) :=
          zmod3_isUnit_iff_ne.mp ((isUnit_intCast_sub_three_iff t₁ t₂).mpr hgcd)
        intro heq
        apply hne
        rcases zmod3_cases d with rfl | rfl | rfl
        · exact absurd rfl hd
        · simpa using heq
        · rw [← sub_eq_zero, ← zmod3_two_mul_eq_zero_iff ((t₁ : ZMod 3) - (t₂ : ZMod 3))]
          calc
            (2 : ZMod 3) * ((t₁ : ZMod 3) - (t₂ : ZMod 3)) =
                (2 : ZMod 3) * (t₁ : ZMod 3) - (2 : ZMod 3) * (t₂ : ZMod 3) := by ring
            _ = 0 := sub_eq_zero.mpr heq
      · simp [r_zpow, sr_mul_r]
    · refine Or.inr ?_
      have hsr : ({sr k, sr k * r d, sr k * (r d) ^ 2} : Multiset (DihedralGroup 3)) =
          {sr 0, sr 1, sr 2} := by
        simpa [sr_mul_r, r_pow, Nat.cast_ofNat, ← mul_assoc, mul_comm d 2] using
          sr_triple_eq (k := k) hd
      rw [hsr]

/-- **Generator-presentation inverse theorem for groups isomorphic to `DihedralGroup 3`**:
transferred version of `Multiset.not_hasProdOneSubseq_six_iff_dihedral_three_presentation` along a
multiplicative equivalence `e : G ≃* DihedralGroup 3`. -/
theorem not_hasProdOneSubseq_six_iff_of_mulEquiv_dihedral_three {G : Type*} [Group G]
    (e : G ≃* DihedralGroup 3) {S : Multiset G} (hS : S.card = 8) :
    ¬ S.HasProdOneSubseq 6 ↔
      ∃ α τ : G,
        τ ^ 2 = 1 ∧ α ^ 3 = 1 ∧ α * τ = τ * α⁻¹ ∧
        Subgroup.closure ({α, τ} : Set G) = ⊤ ∧
        ((∃ t₁ t₂ t₃ : ℤ, Int.gcd (t₁ - t₂) 3 = 1 ∧
          S = replicate 5 (α ^ t₁) + replicate 2 (α ^ t₂) + {τ * α ^ t₃}) ∨
         S = replicate 5 1 + {τ, τ * α, τ * α ^ 2}) := by
  rw [← hasProdOneSubseq_map_mulEquiv_iff e,
    not_hasProdOneSubseq_six_iff_dihedral_three_presentation (by simpa using hS)]
  constructor
  · rintro ⟨α', τ', hτ'2, hα'3, hrel, hclos, hform⟩
    refine ⟨e.symm α', e.symm τ', ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_pow, hτ'2, map_one]
    · rw [← map_pow, hα'3, map_one]
    · rw [← map_mul, ← map_inv, ← map_mul, hrel]
    · have him : Subgroup.map e.symm.toMonoidHom
          (Subgroup.closure ({α', τ'} : Set (DihedralGroup 3))) =
          Subgroup.closure ({e.symm α', e.symm τ'} : Set G) := by
        rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, Set.image_pair]
      rw [← him, hclos]
      exact Subgroup.map_top_of_surjective _ e.symm.surjective
    · have hS_eq : S = (S.map e).map e.symm := by simp
      rw [hS_eq]
      rcases hform with ⟨t₁, t₂, t₃, hgcd, hmap⟩ | hmap
      · refine Or.inl ⟨t₁, t₂, t₃, hgcd, ?_⟩
        rw [hmap]
        simp
      · refine Or.inr ?_
        rw [hmap]
        simp [← singleton_add]
  · rintro ⟨α, τ, hτ2, hα3, hrel, hclos, hform⟩
    refine ⟨e α, e τ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_pow, hτ2, map_one]
    · rw [← map_pow, hα3, map_one]
    · rw [← map_mul, ← map_inv, ← map_mul, hrel]
    · have him : Subgroup.map e.toMonoidHom (Subgroup.closure ({α, τ} : Set G)) =
          Subgroup.closure ({e α, e τ} : Set (DihedralGroup 3)) := by
        rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, Set.image_pair]
      rw [← him, hclos]
      exact Subgroup.map_top_of_surjective _ e.surjective
    · rcases hform with ⟨t₁, t₂, t₃, hgcd, rfl⟩ | rfl
      · refine Or.inl ⟨t₁, t₂, t₃, hgcd, ?_⟩
        simp
      · refine Or.inr ?_
        simp [← singleton_add]

/-- Non-vacuity positive witness for `HasProdOneSubseq 6` on `DihedralGroup 3` at length `9`. -/
theorem exists_hasProdOneSubseq_six_dihedral_three :
    ∃ S : Multiset (DihedralGroup 3), S.card = 9 ∧ S.HasProdOneSubseq 6 :=
  ⟨replicate 9 1, by simp, hasProdOneSubseq_six_of_nine_le_card (by simp)⟩

/-- Non-vacuity negative witness from the first extremal family of length `8` over
`DihedralGroup 3`. -/
theorem exists_not_hasProdOneSubseq_six_dihedral_three_rot :
    ∃ S : Multiset (DihedralGroup 3), S.card = 8 ∧ ¬ S.HasProdOneSubseq 6 := by
  let S : Multiset (DihedralGroup 3) := replicate 5 (r 0) + replicate 2 (r 1) + {sr 0}
  refine ⟨S, by simp [S], ?_⟩
  rw [not_hasProdOneSubseq_six_iff_dihedral_three (by simp [S])]
  exact Or.inl ⟨0, 1, 0, by decide, rfl⟩

/-- Non-vacuity negative witness from the second extremal family `1^[5] · sr 0 · sr 1 · sr 2`
over `DihedralGroup 3`. -/
theorem exists_not_hasProdOneSubseq_six_dihedral_three_refl :
    ∃ S : Multiset (DihedralGroup 3), S.card = 8 ∧ ¬ S.HasProdOneSubseq 6 := by
  let S : Multiset (DihedralGroup 3) := replicate 5 (1 : DihedralGroup 3) + {sr 0, sr 1, sr 2}
  refine ⟨S, by simp [S], ?_⟩
  rw [not_hasProdOneSubseq_six_iff_dihedral_three (by simp [S])]
  exact Or.inr rfl

end Multiset

namespace DihedralGroup

/-- **Gao's constant of `D₆` (`DihedralGroup 3`)**: `Group.gaoConstant (DihedralGroup 3) = 9`. -/
theorem gaoConstant_three : Group.gaoConstant (DihedralGroup 3) = 9 := by
  rw [Group.gaoConstant_eq_iff, DihedralGroup.nat_card]
  refine ⟨by decide, fun _ hS ↦ Multiset.hasProdOneSubseq_six_of_nine_le_card hS, ?_⟩
  simpa using Multiset.exists_not_hasProdOneSubseq_six_dihedral_three_refl

end DihedralGroup

namespace Group

/-- Any finite group isomorphic to `DihedralGroup 3` has Gao's constant equal to `9`. -/
theorem gaoConstant_eq_nine_of_mulEquiv_dihedral_three {G : Type*} [Group G] [Finite G]
    (e : G ≃* DihedralGroup 3) : Group.gaoConstant G = 9 :=
  (Group.gaoConstant_congr e).trans DihedralGroup.gaoConstant_three

end Group
