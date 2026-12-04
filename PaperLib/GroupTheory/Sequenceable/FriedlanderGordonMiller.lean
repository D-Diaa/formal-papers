/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sequenceable.Basic
public import PaperLib.GroupTheory.Sequenceable.Subset

import PaperLib.GroupTheory.Sequenceable.AndersonIhrig
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RSeqProof
import PaperLib.GroupTheory.Sequenceable.SmallGroups
import Mathlib.Data.Fintype.BigOperators

/-!
# The Friedlander–Gordon–Miller Abelian R-Sequenceability Theorem

Canonical module for the Friedlander–Gordon–Miller (1978) conjecture proved by
Alspach–Kreher–Pastine (*Australas. J. Combin.* 67 (2017), 11–24, Theorem 1.2): a finite
commutative group is R-sequenceable if and only if it is not binary (equivalently, its Sylow
$2$-subgroup is trivial or non-cyclic).

1. **Standard Lean axioms theory, base cases, and sharpness witnesses**: trivial groups are
   R-sequenceable (`isRSequenceable_of_subsingleton`), every homomorphism from an R-sequenceable
   group into a commutative group has trivial total product
   (`IsRSequenceable.prod_univ_map_eq_one`, `IsRSequenceable.prod_univ_eq_one`), every
   R-sequenceable commutative group fails to be binary (`IsRSequenceable.not_isBinaryGroup`),
   nontrivial finite commutative groups cannot be both sequenceable and R-sequenceable,
   nontrivial base cases on `ZMod 3` and `ZMod 2 × ZMod 2`, and counterexamples showing that
   dropping `¬ IsBinaryGroup G`, `[Finite G]`, or `[CommGroup G]` falsifies the theorem.
2. **Friedlander–Gordon–Miller theorem and corollaries**:
   `CommGroup.isRSequenceable_of_not_isBinaryGroup` (`[AKP]` Theorem 1.2), its additive form,
   the full `iff` characterizations for finite commutative groups, the dichotomy
   `IsSequenceable G ∨ IsRSequenceable G` (combining Gordon / Anderson–Ihrig and `[AKP]`), and
   subset-sequenceability of `(H : Set G) \ {1}` and `(H : Set G) \ {0}` for all finite subgroups
   of commutative groups — all proved unconditionally under standard Lean axioms.

## Main declarations

- `isRSequenceable_of_subsingleton`, `isAddRSequenceable_of_subsingleton`: trivial-group
  R-sequenceability under standard Lean axioms.
- `IsRSequenceable.prod_univ_map_eq_one`, `IsAddRSequenceable.sum_univ_map_eq_zero`,
  `IsRSequenceable.prod_univ_eq_one`, `IsAddRSequenceable.sum_univ_eq_zero`,
  `IsRSequenceable.not_isBinaryGroup`, `IsAddRSequenceable.not_isAddBinaryGroup`,
  `CommGroup.not_isSequenceable_and_isRSequenceable`,
  `AddCommGroup.not_isAddSequenceable_and_isAddRSequenceable`: standard-axioms obstructions and
  necessity half of the FGM theorem.
- `not_isAddBinaryGroup_and_isAddRSequenceable_zmod_three`,
  `not_isAddBinaryGroup_and_isAddRSequenceable_zmod_two_prod`: nontrivial base-case witnesses under
  standard Lean axioms.
- `isAddBinaryGroup_and_not_isAddRSequenceable_zmod_two`,
  `isAddBinaryGroup_and_not_isAddRSequenceable_zmod_four`,
  `infinite_and_not_isAddBinaryGroup_and_not_isAddRSequenceable_int`,
  `not_isRSequenceable_dihedralGroup_three`,
  `not_comm_and_not_isBinaryGroup_and_not_isRSequenceable_dihedralGroup_three`:
  hypothesis-sharpness counterexamples under standard Lean axioms.
- `CommGroup.isRSequenceable_of_not_isBinaryGroup`,
  `AddCommGroup.isAddRSequenceable_of_not_isAddBinaryGroup`,
  `CommGroup.isRSequenceable_iff_not_isBinaryGroup`,
  `AddCommGroup.isAddRSequenceable_iff_not_isAddBinaryGroup`: unconditional `[AKP]` Theorem 1.2 and
  iff characterizations under standard Lean axioms.
- `CommGroup.isSequenceable_or_isRSequenceable`,
  `AddCommGroup.isAddSequenceable_or_isAddRSequenceable`,
  `Subgroup.isSubsetSequenceable_sdiff_one_of_finite`,
  `AddSubgroup.isAddSubsetSequenceable_sdiff_zero_of_finite`: unconditional dichotomy and
  punctured-subgroup subset-sequenceability consequences (combining `[AKP]` with Gordon /
  Anderson–Ihrig).
-/

public section

universe u v

/-! ### 1. Necessity, Product Obstructions, Base Cases, and Sharpness (standard Lean axioms) -/

section NecessityAndSharpness

/-- Every trivial (`Subsingleton`) group is R-sequenceable via the empty sequence on `Fin 0`. -/
@[to_additive isAddRSequenceable_of_subsingleton
  /-- Every trivial (`Subsingleton`) additive group is additively R-sequenceable via the empty
  sequence on `Fin 0`. -/]
theorem isRSequenceable_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    IsRSequenceable G := by
  refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i, ?_⟩
  · ext a
    simp [Subsingleton.elim a 1]
  · ext a
    simp [Subsingleton.elim a 1]

/-- For any R-sequenceable finite group `G` and any homomorphism `f : G →* A` into a commutative
group `A`, the product of `f x` over all `x : G` equals `1`. -/
@[to_additive
  /-- For any additively R-sequenceable finite additive group `G` and any homomorphism `f : G →+ A`
  into an additive commutative group `A`, the sum of `f x` over all `x : G` equals `0`. -/]
theorem IsRSequenceable.prod_univ_map_eq_one {G : Type u} {A : Type v} [Group G] [Fintype G]
    [CommGroup A] (hr : IsRSequenceable G) (f : G →* A) : ∏ x : G, f x = 1 := by
  classical
  obtain ⟨m, g, hg⟩ := hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hcard : Fintype.card G = 1 := hg.card_eq.symm
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    simp [Subsingleton.elim _ (1 : G)]
  · have hcompl : ∏ x : G, f x = ∏ x ∈ Finset.univ.erase (1 : G), f x := by
      rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ f x) (Finset.mem_univ (1 : G)),
        map_one, one_mul]
    have hbij : ∏ x ∈ Finset.univ.erase (1 : G), f x =
        ∏ i : Fin m, f (rConsecutiveQuotient g i) := by
      symm
      refine Finset.prod_bij (fun i _ ↦ rConsecutiveQuotient g i)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨hg.rConsecutiveQuotient_ne_one i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ hg.rConsecutiveQuotient_injective h) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      have hx_rng : x ∈ Set.range (rConsecutiveQuotient g) := by
        rw [hg.range_rConsecutiveQuotient_eq]
        exact (Finset.mem_erase.mp hx).1
      obtain ⟨i, hi⟩ := hx_rng
      exact ⟨i, Finset.mem_univ i, hi⟩
    let σ : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
    have hσ_inj : Function.Injective σ := by
      intro i j hij
      have hv : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
      have hi_lt : i.1 < m := i.2
      have hj_lt : j.1 < m := j.2
      by_cases hi : i.1 + 1 < m
      · by_cases hj : j.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
          exact Fin.ext (by omega)
        · have him : i.1 + 1 < m := hi
          have hjm : j.1 + 1 = m := by omega
          rw [Nat.mod_eq_of_lt him, hjm, Nat.mod_self] at hv
          omega
      · by_cases hj : j.1 + 1 < m
        · have hjm : j.1 + 1 < m := hj
          have him : i.1 + 1 = m := by omega
          rw [him, Nat.mod_self, Nat.mod_eq_of_lt hjm] at hv
          omega
        · exact Fin.ext (by omega)
    have hσ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    rw [hcompl, hbij]
    have hterm : ∀ i : Fin m, f (rConsecutiveQuotient g i) = (f (g i))⁻¹ * f (g (σ i)) := by
      intro i
      rw [rConsecutiveQuotient_apply, map_mul, map_inv]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [Fintype.prod_bijective σ hσ_bij (fun i ↦ f (g (σ i))) (fun i ↦ f (g i)) fun _ ↦ rfl,
      inv_mul_cancel]

/-- In a finite R-sequenceable commutative group `C`, the product of all elements equals `1`. -/
@[to_additive
  /-- In a finite additively R-sequenceable commutative group `C`, the sum of all elements equals
  `0`. -/]
theorem IsRSequenceable.prod_univ_eq_one {C : Type u} [CommGroup C] [Fintype C]
    (hr : IsRSequenceable C) : ∏ x : C, x = 1 :=
  hr.prod_univ_map_eq_one (MonoidHom.id C)

/-- Necessity half of the Friedlander–Gordon–Miller theorem (standard Lean axioms only): every
R-sequenceable commutative group is not binary. -/
theorem IsRSequenceable.not_isBinaryGroup {G : Type u} [CommGroup G] (hr : IsRSequenceable G) :
    ¬ IsBinaryGroup G := by
  classical
  have : Finite G := hr.finite
  cases nonempty_fintype G
  intro hbin
  have hprod_one : ∏ x : G, x = 1 := hr.prod_univ_eq_one
  obtain ⟨g₀, ⟨hg₀_ne, hg₀_sq⟩, huniq⟩ := isBinaryGroup_iff_existsUnique_sq_eq_one.mp hbin
  let S : Finset G := Finset.univ.filter fun x : G ↦ x ^ 2 = 1
  have hcompl_one : ∏ x ∈ Finset.univ \ S, x = 1 := by
    refine Finset.prod_involution (fun x _ ↦ x⁻¹) (fun x _ ↦ mul_inv_cancel x)
      (fun x hx _ ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ inv_inv x)
    · intro hinv
      refine (Finset.mem_sdiff.mp hx).2 <| Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rw [sq]
      nth_rw 1 [← hinv]
      exact inv_mul_cancel x
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_sdiff.mp hx).2 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        by simpa [inv_pow] using (Finset.mem_filter.mp hmem).2⟩
  have hS_eq : S = {1, g₀} := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx2 ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr (huniq x ⟨hx1, hx2⟩)
    · rcases hx with rfl | rfl
      · exact one_pow 2
      · exact hg₀_sq
  have hS_prod : ∏ x ∈ S, x = g₀ := by
    rw [hS_eq, Finset.prod_pair hg₀_ne.symm, one_mul]
  have hsplit := Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun x : G ↦ x)
  rw [hcompl_one, one_mul, hS_prod, hprod_one] at hsplit
  exact hg₀_ne hsplit

/-- Additive necessity half of the Friedlander–Gordon–Miller theorem (standard Lean axioms only):
every additively R-sequenceable commutative group is not additively binary. -/
theorem IsAddRSequenceable.not_isAddBinaryGroup {G : Type u} [AddCommGroup G]
    (hr : IsAddRSequenceable G) : ¬ IsAddBinaryGroup G := by
  rw [← isBinaryGroup_multiplicative_iff]
  exact ((isRSequenceable_multiplicative_iff G).mpr hr).not_isBinaryGroup

/-- No nontrivial commutative group can be both sequenceable and R-sequenceable (standard Lean
axioms only). -/
theorem CommGroup.not_isSequenceable_and_isRSequenceable {G : Type u} [CommGroup G]
    [Nontrivial G] : ¬ (IsSequenceable G ∧ IsRSequenceable G) :=
  fun ⟨hseq, hr⟩ ↦ hr.not_isBinaryGroup hseq.isBinaryGroup

/-- No nontrivial additive commutative group can be both additively sequenceable and additively
R-sequenceable (standard Lean axioms only). -/
theorem AddCommGroup.not_isAddSequenceable_and_isAddRSequenceable {G : Type u} [AddCommGroup G]
    [Nontrivial G] : ¬ (IsAddSequenceable G ∧ IsAddRSequenceable G) :=
  fun ⟨hseq, hr⟩ ↦ hr.not_isAddBinaryGroup hseq.isAddBinaryGroup

/-- Nontrivial odd-order base case (standard Lean axioms): `ZMod 3` is finite, nontrivial, not
additively binary, and additively R-sequenceable. -/
theorem not_isAddBinaryGroup_and_isAddRSequenceable_zmod_three :
    Nontrivial (ZMod 3) ∧ ¬ IsAddBinaryGroup (ZMod 3) ∧ IsAddRSequenceable (ZMod 3) :=
  ⟨inferInstance, not_isAddBinaryGroup_zmod_three, isAddRSequenceable_zmod_three⟩

/-- Nontrivial even-order non-cyclic base case (standard Lean axioms): the Klein four-group
`ZMod 2 × ZMod 2` is finite, nontrivial, not additively binary, and additively R-sequenceable. -/
theorem not_isAddBinaryGroup_and_isAddRSequenceable_zmod_two_prod :
    Nontrivial (ZMod 2 × ZMod 2) ∧ ¬ IsAddBinaryGroup (ZMod 2 × ZMod 2) ∧
      IsAddRSequenceable (ZMod 2 × ZMod 2) :=
  ⟨inferInstance, not_isAddBinaryGroup_zmod_two_prod, isAddRSequenceable_zmod_two_prod⟩

/-- Sharpness of `¬ IsAddBinaryGroup G`: `ZMod 2` is finite, nontrivial, commutative, and
additively binary, yet not additively R-sequenceable. -/
theorem isAddBinaryGroup_and_not_isAddRSequenceable_zmod_two :
    Nontrivial (ZMod 2) ∧ IsAddBinaryGroup (ZMod 2) ∧ ¬ IsAddRSequenceable (ZMod 2) :=
  ⟨inferInstance, isAddBinaryGroup_zmod_two, not_isAddRSequenceable_zmod_two⟩

/-- Sharpness of `¬ IsAddBinaryGroup G` beyond order `2`: `ZMod 4` is finite, nontrivial,
commutative, and additively binary, yet not additively R-sequenceable (its total sum is `2 ≠ 0`). -/
theorem isAddBinaryGroup_and_not_isAddRSequenceable_zmod_four :
    Nontrivial (ZMod 4) ∧ IsAddBinaryGroup (ZMod 4) ∧ ¬ IsAddRSequenceable (ZMod 4) :=
  ⟨⟨⟨0, 1, by decide⟩⟩, isAddBinaryGroup_zmod_four, fun hr ↦ (by decide : ∑ x : ZMod 4, x ≠ 0)
    hr.sum_univ_eq_zero⟩

/-- Sharpness of `[Finite G]`: the infinite abelian group `ℤ` is nontrivial and not additively
binary, yet not additively R-sequenceable. -/
theorem infinite_and_not_isAddBinaryGroup_and_not_isAddRSequenceable_int :
    Infinite ℤ ∧ Nontrivial ℤ ∧ ¬ IsAddBinaryGroup ℤ ∧ ¬ IsAddRSequenceable ℤ := by
  refine ⟨inferInstance, inferInstance, ?_, fun hr ↦ @not_finite ℤ inferInstance hr.finite⟩
  rw [isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
  rintro ⟨x, ⟨hne, h2⟩, _⟩
  rw [two_nsmul] at h2
  exact hne (by omega)

private def dihedralThreeSignHom : DihedralGroup 3 →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd 0
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [DihedralGroup.r_mul_r]
      dsimp
      decide
    · rw [DihedralGroup.r_mul_sr]
      dsimp
      decide
    · rw [DihedralGroup.sr_mul_r]
      dsimp
      decide
    · rw [DihedralGroup.sr_mul_sr]
      dsimp
      decide

/-- The dihedral group $D_6$ (`DihedralGroup 3`) of order $6$ is not R-sequenceable (the sign
homomorphism into `Multiplicative (ZMod 2)` has total product `Multiplicative.ofAdd 1 ≠ 1`). -/
theorem not_isRSequenceable_dihedralGroup_three : ¬ IsRSequenceable (DihedralGroup 3) := by
  intro hr
  have hprod := hr.prod_univ_map_eq_one dihedralThreeSignHom
  have hne : ∏ x : DihedralGroup 3, dihedralThreeSignHom x ≠ 1 := by decide
  exact hne hprod

/-- Sharpness of `[CommGroup G]`: `DihedralGroup 3` ($D_6$) is finite, nontrivial, nonabelian,
and not binary, yet not R-sequenceable (nor sequenceable). -/
theorem not_comm_and_not_isBinaryGroup_and_not_isRSequenceable_dihedralGroup_three :
    (¬ ∀ x y : DihedralGroup 3, x * y = y * x) ∧ Nontrivial (DihedralGroup 3) ∧
      ¬ IsBinaryGroup (DihedralGroup 3) ∧ ¬ IsRSequenceable (DihedralGroup 3) :=
  ⟨by decide, inferInstance, not_isBinaryGroup_dihedralGroup_three,
   not_isRSequenceable_dihedralGroup_three⟩

end NecessityAndSharpness

/-! ### 2. The Friedlander–Gordon–Miller Theorem and Corollaries -/

section FriedlanderGordonMillerTheorem

/-- **Friedlander–Gordon–Miller / Alspach–Kreher–Pastine Theorem** (Friedlander–Gordon–Miller,
1978, Conjecture; Alspach–Kreher–Pastine, *Australas. J. Combin.* 67 (2017), 11–24, Theorem 1.2):
every nontrivial finite commutative group that is not binary (`¬ IsBinaryGroup G`, equivalently
whose Sylow $2$-subgroup is trivial or non-cyclic) is R-sequenceable. -/
theorem CommGroup.isRSequenceable_of_not_isBinaryGroup {G : Type u} [CommGroup G] [Finite G]
    [Nontrivial G] (hnot : ¬ IsBinaryGroup G) : IsRSequenceable G :=
  PaperLib.FriedlanderGordonMiller.isRSequenceable_of_not_isBinaryGroup hnot

/-- Additive form of the Friedlander–Gordon–Miller / Alspach–Kreher–Pastine theorem: every
nontrivial finite additive commutative group that is not additively binary is additively
R-sequenceable. -/
theorem AddCommGroup.isAddRSequenceable_of_not_isAddBinaryGroup {G : Type u} [AddCommGroup G]
    [Finite G] [Nontrivial G] (hnot : ¬ IsAddBinaryGroup G) : IsAddRSequenceable G := by
  have : Nontrivial (Multiplicative G) := Multiplicative.toAdd.surjective.nontrivial
  rw [← isRSequenceable_multiplicative_iff]
  rw [← isBinaryGroup_multiplicative_iff] at hnot
  exact CommGroup.isRSequenceable_of_not_isBinaryGroup hnot

/-- Full characterization of R-sequenceability for finite commutative groups: a finite commutative
group is R-sequenceable if and only if it is not binary. -/
theorem CommGroup.isRSequenceable_iff_not_isBinaryGroup {G : Type u} [CommGroup G] [Finite G] :
    IsRSequenceable G ↔ ¬ IsBinaryGroup G := by
  refine ⟨IsRSequenceable.not_isBinaryGroup, fun hnot ↦ ?_⟩
  rcases subsingleton_or_nontrivial G with _ | _
  · exact isRSequenceable_of_subsingleton
  · exact CommGroup.isRSequenceable_of_not_isBinaryGroup hnot

/-- Full characterization of additive R-sequenceability for finite additive commutative groups: a
finite additive commutative group is additively R-sequenceable if and only if it is not additively
binary. -/
theorem AddCommGroup.isAddRSequenceable_iff_not_isAddBinaryGroup {G : Type u} [AddCommGroup G]
    [Finite G] : IsAddRSequenceable G ↔ ¬ IsAddBinaryGroup G := by
  rw [← isRSequenceable_multiplicative_iff, ← isBinaryGroup_multiplicative_iff]
  exact CommGroup.isRSequenceable_iff_not_isBinaryGroup

/-- Every finite commutative group is either sequenceable or R-sequenceable (combining Gordon's
1961 theorem and the Alspach–Kreher–Pastine 2017 theorem). -/
theorem CommGroup.isSequenceable_or_isRSequenceable (G : Type u) [CommGroup G] [Finite G] :
    IsSequenceable G ∨ IsRSequenceable G := by
  by_cases hbin : IsBinaryGroup G
  · exact Or.inl (CommGroup.isSequenceable_of_isBinaryGroup hbin)
  · exact Or.inr (CommGroup.isRSequenceable_iff_not_isBinaryGroup.mpr hbin)

/-- Every finite additive commutative group is either additively sequenceable or additively
R-sequenceable (combining Gordon's 1961 theorem and the Alspach–Kreher–Pastine 2017 theorem). -/
theorem AddCommGroup.isAddSequenceable_or_isAddRSequenceable (G : Type u) [AddCommGroup G]
    [Finite G] : IsAddSequenceable G ∨ IsAddRSequenceable G := by
  rw [← isSequenceable_multiplicative_iff, ← isRSequenceable_multiplicative_iff]
  exact CommGroup.isSequenceable_or_isRSequenceable (Multiplicative G)

/-- Every finite subgroup `H` of a commutative group `G` has subset-sequenceable punctured carrier
`(H : Set G) \ {1}`. -/
theorem Subgroup.isSubsetSequenceable_sdiff_one_of_finite {G : Type u} [CommGroup G]
    (H : Subgroup G) [Finite H] : IsSubsetSequenceable ((H : Set G) \ {1}) :=
  H.isSubsetSequenceable_sdiff_one (CommGroup.isSequenceable_or_isRSequenceable H)

/-- Every finite additive subgroup `H` of an additive commutative group `G` has additively
subset-sequenceable punctured carrier `(H : Set G) \ {0}`. -/
theorem AddSubgroup.isAddSubsetSequenceable_sdiff_zero_of_finite {G : Type u} [AddCommGroup G]
    (H : AddSubgroup G) [Finite H] : IsAddSubsetSequenceable ((H : Set G) \ {0}) :=
  H.isAddSubsetSequenceable_sdiff_zero (AddCommGroup.isAddSequenceable_or_isAddRSequenceable H)

end FriedlanderGordonMillerTheorem
