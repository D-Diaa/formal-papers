module

public import PaperLib.RingTheory.Ideal.AbsorbingIdeal.OneAbsorbingPrime
public import PaperLib.RingTheory.Ideal.AbsorbingIdeal.TwoAbsorbing
public import PaperLib.RingTheory.Ideal.AbsorbingIdeal.WeaklyPrime

import Mathlib.Algebra.Field.ZMod

/-!
# Cross-Hierarchy Implications and Strict Separations for Absorbing Ideals

This module unifies the zero-excluding generalizations of prime ideals
(`PaperLib.Ideal.IsWeaklyPrime`, `PaperLib.Ideal.IsWeaklyTwoAbsorbing`) with the higher-arity and
nonunit absorbing classes (`Ideal.IsTwoAbsorbing`, `PaperLib.Ideal.IsOneAbsorbingPrime`,
`PaperLib.Ideal.IsOneAbsorbingPrimary`) into a single hierarchy over commutative semirings, and
establishes strict separations and mutual incomparabilities among all six classes on finite
commutative rings:

1. **Unconditional cross-hierarchy implications over commutative semirings**:
   - Every weakly prime ideal is weakly 2-absorbing
     (`PaperLib.Ideal.IsWeaklyPrime.isWeaklyTwoAbsorbing`).
   - Every 1-absorbing prime ideal is 2-absorbing
     (`PaperLib.Ideal.IsOneAbsorbingPrime.isTwoAbsorbing`) and hence weakly 2-absorbing
     (`PaperLib.Ideal.IsOneAbsorbingPrime.isWeaklyTwoAbsorbing`).
   - Every prime ideal is 1-absorbing primary (`PaperLib.Ideal.IsPrime.isOneAbsorbingPrimary`).
2. **General triple-product non-absorption criteria over commutative semirings**:
   - In `R₁ × R₂ × R₃` for nontrivial commutative semirings `R₁, R₂, R₃`, the zero ideal `⊥` is
     neither 1-absorbing primary (`PaperLib.Ideal.not_isOneAbsorbingPrimary_bot_prod_three`) nor
     1-absorbing prime (`PaperLib.Ideal.not_isOneAbsorbingPrime_bot_prod_three`), and the nonzero
     product ideal `⊤ × (⊥ × ⊥)` is neither weakly prime
     (`PaperLib.Ideal.not_isWeaklyPrime_top_prod_bot_prod_bot`), prime
     (`PaperLib.Ideal.not_isPrime_top_prod_bot_prod_bot`), 1-absorbing primary
     (`PaperLib.Ideal.not_isOneAbsorbingPrimary_top_prod_bot_prod_bot`), nor 1-absorbing prime
     (`PaperLib.Ideal.not_isOneAbsorbingPrime_top_prod_bot_prod_bot`).
3. **Finite-ring separation witnesses and complete pairwise comparison**:
   - In `ZMod 8`, `span {4}` is 2-absorbing, weakly 2-absorbing, and 1-absorbing primary while `⊥`
     is not 2-absorbing, establishing mutual incomparability of `PaperLib.Ideal.IsWeaklyPrime` with
     both `PaperLib.Ideal.IsOneAbsorbingPrime` and `Ideal.IsTwoAbsorbing`.
   - In `ZMod 6`, `⊥` is weakly prime, 2-absorbing, and weakly 2-absorbing, yet its radical is not
     prime and `⊥` is neither prime, 1-absorbing prime, nor 1-absorbing primary.
   - In `ZMod 2 × ZMod 2 × ZMod 2`, both `⊥` and the nonzero ideal `⊤ × (⊥ × ⊥)` separate the
     reduced zero-excluding and 2-absorbing classes from the 1-absorbing classes.
   - In `ZMod 16`, `span {8}` is primary and 1-absorbing primary yet neither 2-absorbing nor weakly
     2-absorbing, completing the mutual incomparability of `PaperLib.Ideal.IsOneAbsorbingPrimary`
     with `Ideal.IsTwoAbsorbing` and `PaperLib.Ideal.IsWeaklyTwoAbsorbing`.

## Main declarations

- `PaperLib.Ideal.IsWeaklyPrime.isWeaklyTwoAbsorbing`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.isTwoAbsorbing`,
  `PaperLib.Ideal.IsOneAbsorbingPrime.isWeaklyTwoAbsorbing`,
  `PaperLib.Ideal.IsPrime.isOneAbsorbingPrimary`.
- `PaperLib.Ideal.not_isOneAbsorbingPrimary_bot_prod_three`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_bot_prod_three`,
  `PaperLib.Ideal.top_prod_bot_prod_bot_ne_bot`,
  `PaperLib.Ideal.not_isWeaklyPrime_top_prod_bot_prod_bot`,
  `PaperLib.Ideal.not_isPrime_top_prod_bot_prod_bot`,
  `PaperLib.Ideal.not_isOneAbsorbingPrimary_top_prod_bot_prod_bot`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_top_prod_bot_prod_bot`.
- `PaperLib.Ideal.isTwoAbsorbing_span_four_zmod_eight`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_span_four_zmod_eight`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_span_four_zmod_eight`,
  `PaperLib.Ideal.not_isTwoAbsorbing_bot_zmod_eight`,
  `PaperLib.Ideal.exists_isWeaklyPrime_and_not_isTwoAbsorbing`,
  `PaperLib.Ideal.exists_isWeaklyPrime_and_not_isOneAbsorbingPrime`,
  `PaperLib.Ideal.exists_isOneAbsorbingPrime_and_not_isWeaklyPrime`,
  `PaperLib.Ideal.exists_isTwoAbsorbing_and_not_isWeaklyPrime`,
  `PaperLib.Ideal.exists_isOneAbsorbingPrimary_and_not_isWeaklyPrime`.
- `PaperLib.Ideal.isWeaklyPrime_bot_zmod_six`, `PaperLib.Ideal.isTwoAbsorbing_bot_zmod_six`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_bot_zmod_six`, `PaperLib.Ideal.not_isPrime_bot_zmod_six`,
  `PaperLib.Ideal.not_isPrime_radical_bot_zmod_six`,
  `PaperLib.Ideal.not_isOneAbsorbingPrimary_bot_zmod_six`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_bot_zmod_six`,
  `PaperLib.Ideal.exists_isTwoAbsorbing_and_not_isOneAbsorbingPrime`,
  `PaperLib.Ideal.exists_isTwoAbsorbing_and_not_isOneAbsorbingPrimary`,
  `PaperLib.Ideal.exists_isWeaklyPrime_and_not_isOneAbsorbingPrimary`,
  `PaperLib.Ideal.exists_isWeaklyTwoAbsorbing_and_not_isOneAbsorbingPrimary`.
- `PaperLib.Ideal.isWeaklyPrime_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.not_isPrime_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.not_isOneAbsorbingPrimary_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_bot_zmod_two_prod_three`,
  `PaperLib.Ideal.top_prod_bot_prod_bot_zmod_two_ne_bot`,
  `PaperLib.Ideal.isTwoAbsorbing_top_prod_bot_prod_bot_zmod_two`,
  `PaperLib.Ideal.isWeaklyTwoAbsorbing_top_prod_bot_prod_bot_zmod_two`,
  `PaperLib.Ideal.not_isWeaklyPrime_top_prod_bot_prod_bot_zmod_two`,
  `PaperLib.Ideal.not_isPrime_top_prod_bot_prod_bot_zmod_two`,
  `PaperLib.Ideal.not_isOneAbsorbingPrimary_top_prod_bot_prod_bot_zmod_two`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_top_prod_bot_prod_bot_zmod_two`.
- `PaperLib.Ideal.isPrimary_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.not_isTwoAbsorbing_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.not_isWeaklyPrime_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.not_isOneAbsorbingPrime_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.not_isPrime_span_eight_zmod_sixteen`,
  `PaperLib.Ideal.exists_isOneAbsorbingPrimary_and_not_isWeaklyTwoAbsorbing`,
  `PaperLib.Ideal.exists_isOneAbsorbingPrimary_and_not_isTwoAbsorbing`,
  `PaperLib.Ideal.isTwoAbsorbing_span_four_int`,
  `PaperLib.Ideal.isOneAbsorbingPrimary_and_isTwoAbsorbing_span_four_int`.
-/

public section

open Ideal

namespace PaperLib.Ideal

/-! ### 1. Unconditional cross-hierarchy implications over commutative semirings -/

section CrossHierarchyImplications

variable {R : Type*} [CommSemiring R]

/-- Every weakly prime ideal of a commutative semiring is weakly 2-absorbing. -/
theorem IsWeaklyPrime.isWeaklyTwoAbsorbing {I : Ideal R} (hI : IsWeaklyPrime I) :
    IsWeaklyTwoAbsorbing I := by
  refine isWeaklyTwoAbsorbing_iff.mpr ⟨hI.ne_top, fun a b c hne habc ↦ ?_⟩
  rcases hI.mem_or_mem hne habc with hab | hc
  · exact Or.inl hab
  · exact Or.inr (Or.inl (I.mul_mem_left a hc))

/-- Every 1-absorbing prime ideal of a commutative semiring is 2-absorbing. -/
theorem IsOneAbsorbingPrime.isTwoAbsorbing {I : Ideal R} (hI : IsOneAbsorbingPrime I) :
    I.IsTwoAbsorbing := by
  refine isTwoAbsorbing_iff.mpr ⟨hI.ne_top, fun a b c habc ↦ ?_⟩
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    refine Or.inr (Or.inr ?_)
    have hmem : (↑u⁻¹ : R) * (↑u * b * c) ∈ I := I.mul_mem_left (↑u⁻¹ : R) habc
    rwa [mul_assoc (↑u : R) b c, ← mul_assoc (↑u⁻¹ : R), Units.inv_mul, one_mul] at hmem
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    refine Or.inr (Or.inl ?_)
    have hmem : (↑u⁻¹ : R) * (a * ↑u * c) ∈ I := I.mul_mem_left (↑u⁻¹ : R) habc
    have heq : (↑u⁻¹ : R) * (a * ↑u * c) = a * c := by
      calc
        (↑u⁻¹ : R) * (a * ↑u * c) = (↑u⁻¹ * ↑u) * (a * c) := by ring
        _ = a * c := by rw [Units.inv_mul, one_mul]
    rwa [heq] at hmem
  by_cases hcI : c ∈ I
  · exact Or.inr (Or.inl (I.mul_mem_left a hcI))
  · exact Or.inl (hI.mul_mem_of_notMem ha hb habc hcI)

/-- Every 1-absorbing prime ideal of a commutative semiring is weakly 2-absorbing. -/
theorem IsOneAbsorbingPrime.isWeaklyTwoAbsorbing {I : Ideal R} (hI : IsOneAbsorbingPrime I) :
    IsWeaklyTwoAbsorbing I :=
  IsTwoAbsorbing.isWeaklyTwoAbsorbing hI.isTwoAbsorbing

/-- Every prime ideal of a commutative semiring is 1-absorbing primary. -/
theorem IsPrime.isOneAbsorbingPrimary {I : Ideal R} (hI : I.IsPrime) :
    IsOneAbsorbingPrimary I :=
  (IsPrime.isOneAbsorbingPrime hI).isOneAbsorbingPrimary

end CrossHierarchyImplications

/-! ### 2. General triple-product non-absorption over commutative semirings -/

section TripleProdSeparations

variable {R₁ R₂ R₃ : Type*} [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃]

/-- In a triple product `R₁ × R₂ × R₃` of nontrivial commutative semirings, the zero ideal `⊥` is
never 1-absorbing primary. -/
theorem not_isOneAbsorbingPrimary_bot_prod_three [Nontrivial R₁] [Nontrivial R₂]
    [Nontrivial R₃] : ¬IsOneAbsorbingPrimary (⊥ : Ideal (R₁ × R₂ × R₃)) := by
  intro h
  let a : R₁ × R₂ × R₃ := (0, (1, 1))
  let b : R₁ × R₂ × R₃ := (1, (0, 1))
  let c : R₁ × R₂ × R₃ := (1, (1, 0))
  have ha : ¬IsUnit a := fun hu ↦ not_isUnit_zero (hu.map (RingHom.fst R₁ (R₂ × R₃)))
  have hb : ¬IsUnit b :=
    fun hu ↦ not_isUnit_zero ((hu.map (RingHom.snd R₁ (R₂ × R₃))).map (RingHom.fst R₂ R₃))
  have hc : ¬IsUnit c :=
    fun hu ↦ not_isUnit_zero ((hu.map (RingHom.snd R₁ (R₂ × R₃))).map (RingHom.snd R₂ R₃))
  have habc : a * b * c ∈ (⊥ : Ideal (R₁ × R₂ × R₃)) := by simp [a, b, c]
  rcases h.mem_or_mem ha hb hc habc with hab | ⟨n, hcn⟩
  · rw [Submodule.mem_bot] at hab
    have h₃ : (1 : R₃) * 1 = 0 := congrArg (fun z ↦ z.2.2) hab
    rw [mul_one] at h₃
    exact one_ne_zero h₃
  · rw [Submodule.mem_bot] at hcn
    have h₁ : (RingHom.fst R₁ (R₂ × R₃)) (c ^ n) = 0 := by rw [hcn, map_zero]
    rw [map_pow] at h₁
    change (1 : R₁) ^ n = 0 at h₁
    rw [one_pow] at h₁
    exact one_ne_zero h₁

/-- In a triple product `R₁ × R₂ × R₃` of nontrivial commutative semirings, the zero ideal `⊥` is
never 1-absorbing prime. -/
theorem not_isOneAbsorbingPrime_bot_prod_three [Nontrivial R₁] [Nontrivial R₂]
    [Nontrivial R₃] : ¬IsOneAbsorbingPrime (⊥ : Ideal (R₁ × R₂ × R₃)) :=
  mt IsOneAbsorbingPrime.isOneAbsorbingPrimary not_isOneAbsorbingPrimary_bot_prod_three

/-- For commutative semirings `R₁, R₂, R₃` with `R₁` nontrivial, the product ideal
`⊤ × (⊥ × ⊥)` in `R₁ × R₂ × R₃` is nonzero. -/
theorem top_prod_bot_prod_bot_ne_bot [Nontrivial R₁] :
    (⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃)) ≠ ⊥ := by
  intro hbot
  have hmem : ((1 : R₁), ((0 : R₂), (0 : R₃))) ∈
      (⊥ : Ideal (R₁ × R₂ × R₃)) := by
    rw [← hbot]
    simp [mem_prod]
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-- In a triple product `R₁ × R₂ × R₃` of nontrivial commutative semirings, the product ideal
`⊤ × (⊥ × ⊥)` is never weakly prime. -/
theorem not_isWeaklyPrime_top_prod_bot_prod_bot [Nontrivial R₁] [Nontrivial R₂]
    [Nontrivial R₃] :
    ¬IsWeaklyPrime ((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))) := by
  intro h
  let x : R₁ × R₂ × R₃ := (1, (0, 1))
  let y : R₁ × R₂ × R₃ := (1, (1, 0))
  have hxy0 : x * y ≠ 0 := by
    intro h0
    simp [x, y, Prod.ext_iff] at h0
  have hxy : x * y ∈ (⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃)) := by
    simp [x, y, mem_prod]
  rcases h.mem_or_mem hxy0 hxy with hx | hy
  · simp [x, mem_prod] at hx
  · simp [y, mem_prod] at hy

/-- In a triple product `R₁ × R₂ × R₃` of nontrivial commutative semirings, the product ideal
`⊤ × (⊥ × ⊥)` is never prime. -/
theorem not_isPrime_top_prod_bot_prod_bot [Nontrivial R₁] [Nontrivial R₂] [Nontrivial R₃] :
    ¬((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))).IsPrime :=
  mt IsPrime.isWeaklyPrime not_isWeaklyPrime_top_prod_bot_prod_bot

/-- For commutative semirings `R₁, R₂, R₃` with `R₂` and `R₃` nontrivial, the product ideal
`⊤ × (⊥ × ⊥)` in `R₁ × R₂ × R₃` is never 1-absorbing primary. -/
theorem not_isOneAbsorbingPrimary_top_prod_bot_prod_bot [Nontrivial R₂] [Nontrivial R₃] :
    ¬IsOneAbsorbingPrimary ((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))) := by
  intro h
  let a : R₁ × R₂ × R₃ := (1, (0, 1))
  let c : R₁ × R₂ × R₃ := (1, (1, 0))
  have ha : ¬IsUnit a :=
    fun hu ↦ not_isUnit_zero ((hu.map (RingHom.snd R₁ (R₂ × R₃))).map (RingHom.fst R₂ R₃))
  have hc : ¬IsUnit c :=
    fun hu ↦ not_isUnit_zero ((hu.map (RingHom.snd R₁ (R₂ × R₃))).map (RingHom.snd R₂ R₃))
  have habc : a * a * c ∈ (⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃)) := by
    simp [a, c, mem_prod]
  rcases h.mem_or_mem ha ha hc habc with haa | ⟨n, hcn⟩
  · simp [a, mem_prod] at haa
  · rw [mem_prod] at hcn
    have hcn' := hcn.2
    rw [mem_prod, Submodule.mem_bot] at hcn'
    let π₂ : R₁ × R₂ × R₃ →+* R₂ :=
      (RingHom.fst R₂ R₃).comp (RingHom.snd R₁ (R₂ × R₃))
    have hcn₂ : π₂ (c ^ n) = 0 := hcn'.1
    rw [map_pow] at hcn₂
    simp [π₂, c] at hcn₂

/-- For commutative semirings `R₁, R₂, R₃` with `R₂` and `R₃` nontrivial, the product ideal
`⊤ × (⊥ × ⊥)` in `R₁ × R₂ × R₃` is never 1-absorbing prime. -/
theorem not_isOneAbsorbingPrime_top_prod_bot_prod_bot [Nontrivial R₂] [Nontrivial R₃] :
    ¬IsOneAbsorbingPrime ((⊤ : Ideal R₁).prod ((⊥ : Ideal R₂).prod (⊥ : Ideal R₃))) :=
  mt IsOneAbsorbingPrime.isOneAbsorbingPrimary not_isOneAbsorbingPrimary_top_prod_bot_prod_bot

end TripleProdSeparations

/-! ### 3. Strict separations and mutual incomparability in `ZMod 8` -/

section ZModEightSeparations

/-- In `ZMod 8`, the principal ideal `span {4}` is 2-absorbing. -/
theorem isTwoAbsorbing_span_four_zmod_eight : (span {(4 : ZMod 8)}).IsTwoAbsorbing :=
  isOneAbsorbingPrime_span_four_zmod_eight.isTwoAbsorbing

/-- In `ZMod 8`, the principal ideal `span {4}` is weakly 2-absorbing. -/
theorem isWeaklyTwoAbsorbing_span_four_zmod_eight :
    IsWeaklyTwoAbsorbing (span {(4 : ZMod 8)}) :=
  isOneAbsorbingPrime_span_four_zmod_eight.isWeaklyTwoAbsorbing

/-- In `ZMod 8`, the principal ideal `span {4}` is 1-absorbing primary. -/
theorem isOneAbsorbingPrimary_span_four_zmod_eight :
    IsOneAbsorbingPrimary (span {(4 : ZMod 8)}) :=
  isOneAbsorbingPrime_span_four_zmod_eight.isOneAbsorbingPrimary

/-- In `ZMod 8`, the zero ideal `⊥` is not 2-absorbing, since `2 * 2 * 2 = 0` while
`2 * 2 = 4 ≠ 0`. -/
theorem not_isTwoAbsorbing_bot_zmod_eight : ¬(⊥ : Ideal (ZMod 8)).IsTwoAbsorbing := by
  intro h
  have h222 : (2 : ZMod 8) * 2 * 2 ∈ (⊥ : Ideal (ZMod 8)) := by
    rw [Submodule.mem_bot]
    decide
  have h4 : (2 : ZMod 8) * 2 ∈ (⊥ : Ideal (ZMod 8)) :=
    (h.mul_mem_or h222).elim id (fun h' ↦ h'.elim id id)
  rw [Submodule.mem_bot] at h4
  exact (by decide : (2 : ZMod 8) * 2 ≠ 0) h4

/-- There exists an ideal of `ZMod 8` (namely `⊥`) that is weakly prime but not 2-absorbing. -/
theorem exists_isWeaklyPrime_and_not_isTwoAbsorbing :
    ∃ I : Ideal (ZMod 8), IsWeaklyPrime I ∧ ¬I.IsTwoAbsorbing := by
  have : Fact (1 < 8) := ⟨by decide⟩
  exact ⟨⊥, isWeaklyPrime_bot, not_isTwoAbsorbing_bot_zmod_eight⟩

/-- There exists an ideal of `ZMod 8` (namely `⊥`) that is weakly prime but not 1-absorbing
prime. -/
theorem exists_isWeaklyPrime_and_not_isOneAbsorbingPrime :
    ∃ I : Ideal (ZMod 8), IsWeaklyPrime I ∧ ¬IsOneAbsorbingPrime I := by
  have : Fact (1 < 8) := ⟨by decide⟩
  exact ⟨⊥, isWeaklyPrime_bot, not_isOneAbsorbingPrime_bot_zmod_eight⟩

/-- There exists an ideal of `ZMod 8` (namely `span {4}`) that is 1-absorbing prime but not weakly
prime. -/
theorem exists_isOneAbsorbingPrime_and_not_isWeaklyPrime :
    ∃ I : Ideal (ZMod 8), IsOneAbsorbingPrime I ∧ ¬IsWeaklyPrime I :=
  ⟨span {(4 : ZMod 8)}, isOneAbsorbingPrime_span_four_zmod_eight,
    not_isWeaklyPrime_span_four_zmod8⟩

/-- There exists an ideal of `ZMod 8` (namely `span {4}`) that is 2-absorbing but not weakly
prime. -/
theorem exists_isTwoAbsorbing_and_not_isWeaklyPrime :
    ∃ I : Ideal (ZMod 8), I.IsTwoAbsorbing ∧ ¬IsWeaklyPrime I :=
  ⟨span {(4 : ZMod 8)}, isTwoAbsorbing_span_four_zmod_eight, not_isWeaklyPrime_span_four_zmod8⟩

/-- There exists an ideal of `ZMod 8` (namely `span {4}`) that is 1-absorbing primary but not
weakly prime. -/
theorem exists_isOneAbsorbingPrimary_and_not_isWeaklyPrime :
    ∃ I : Ideal (ZMod 8), IsOneAbsorbingPrimary I ∧ ¬IsWeaklyPrime I :=
  ⟨span {(4 : ZMod 8)}, isOneAbsorbingPrimary_span_four_zmod_eight,
    not_isWeaklyPrime_span_four_zmod8⟩

end ZModEightSeparations

/-! ### 4. Strict separation of 2-absorbing from 1-absorbing prime in `ZMod 6` -/

section ZModSixSeparations

/-- In `ZMod 6`, the zero ideal `⊥` is weakly prime. -/
theorem isWeaklyPrime_bot_zmod_six : IsWeaklyPrime (⊥ : Ideal (ZMod 6)) := by
  have : Fact (1 < 6) := ⟨by decide⟩
  exact isWeaklyPrime_bot

/-- In `ZMod 6`, the zero ideal `⊥` is 2-absorbing (as the image of `span {(6 : ℤ)}`). -/
theorem isTwoAbsorbing_bot_zmod_six : (⊥ : Ideal (ZMod 6)).IsTwoAbsorbing := by
  have hcomap : (⊥ : Ideal (ZMod 6)).comap (Int.castRingHom (ZMod 6)) = span {(6 : ℤ)} := by
    ext n
    simp [mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (isTwoAbsorbing_comap_iff_of_surjective
    (ZMod.ringHom_surjective (Int.castRingHom (ZMod 6)))).mp
    (hcomap ▸ isTwoAbsorbing_span_six_int)

/-- In `ZMod 6`, the zero ideal `⊥` is weakly 2-absorbing. -/
theorem isWeaklyTwoAbsorbing_bot_zmod_six : IsWeaklyTwoAbsorbing (⊥ : Ideal (ZMod 6)) :=
  IsTwoAbsorbing.isWeaklyTwoAbsorbing isTwoAbsorbing_bot_zmod_six

/-- In `ZMod 6`, the zero ideal `⊥` is not prime, since `2 * 3 = 0` with `2 ≠ 0` and `3 ≠ 0`. -/
theorem not_isPrime_bot_zmod_six : ¬(⊥ : Ideal (ZMod 6)).IsPrime := by
  intro hp
  have h23 : (2 : ZMod 6) * 3 ∈ (⊥ : Ideal (ZMod 6)) := by
    rw [Submodule.mem_bot]
    decide
  rcases hp.mem_or_mem h23 with h2 | h3
  · rw [Submodule.mem_bot] at h2
    exact (by decide : (2 : ZMod 6) ≠ 0) h2
  · rw [Submodule.mem_bot] at h3
    exact (by decide : (3 : ZMod 6) ≠ 0) h3

/-- In `ZMod 6`, the radical `(⊥ : Ideal (ZMod 6)).radical` is not prime, showing that the radical
of an ideal that is simultaneously weakly prime and 2-absorbing need not be prime. -/
theorem not_isPrime_radical_bot_zmod_six : ¬(⊥ : Ideal (ZMod 6)).radical.IsPrime := by
  intro hp
  have h23 : (2 : ZMod 6) * 3 ∈ (⊥ : Ideal (ZMod 6)).radical :=
    ⟨1, by rw [pow_one, Submodule.mem_bot]; decide⟩
  rcases hp.mem_or_mem h23 with ⟨n, h2n⟩ | ⟨n, h3n⟩
  · rw [Submodule.mem_bot] at h2n
    have h2_ne : (2 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hg0 : (2 : ZMod 3) ^ n = 0 := by
      have hg := congrArg (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)) h2n
      rwa [map_pow, map_ofNat, map_zero] at hg
    exact pow_ne_zero n h2_ne hg0
  · rw [Submodule.mem_bot] at h3n
    have h3_ne : (3 : ZMod 2) ≠ 0 := by decide
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hf0 : (3 : ZMod 2) ^ n = 0 := by
      have hf := congrArg (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)) h3n
      rwa [map_pow, map_ofNat, map_zero] at hf
    exact pow_ne_zero n h3_ne hf0

/-- In `ZMod 6`, the zero ideal `⊥` is not 1-absorbing primary. -/
theorem not_isOneAbsorbingPrimary_bot_zmod_six :
    ¬IsOneAbsorbingPrimary (⊥ : Ideal (ZMod 6)) :=
  mt IsOneAbsorbingPrimary.isPrime_radical not_isPrime_radical_bot_zmod_six

/-- In `ZMod 6`, the zero ideal `⊥` is not 1-absorbing prime. -/
theorem not_isOneAbsorbingPrime_bot_zmod_six : ¬IsOneAbsorbingPrime (⊥ : Ideal (ZMod 6)) :=
  mt IsOneAbsorbingPrime.isOneAbsorbingPrimary not_isOneAbsorbingPrimary_bot_zmod_six

/-- There exists an ideal of `ZMod 6` (namely `⊥`) that is 2-absorbing but not 1-absorbing
prime. -/
theorem exists_isTwoAbsorbing_and_not_isOneAbsorbingPrime :
    ∃ I : Ideal (ZMod 6), I.IsTwoAbsorbing ∧ ¬IsOneAbsorbingPrime I :=
  ⟨⊥, isTwoAbsorbing_bot_zmod_six, not_isOneAbsorbingPrime_bot_zmod_six⟩

/-- There exists an ideal of `ZMod 6` (namely `⊥`) that is 2-absorbing but not 1-absorbing
primary. -/
theorem exists_isTwoAbsorbing_and_not_isOneAbsorbingPrimary :
    ∃ I : Ideal (ZMod 6), I.IsTwoAbsorbing ∧ ¬IsOneAbsorbingPrimary I :=
  ⟨⊥, isTwoAbsorbing_bot_zmod_six, not_isOneAbsorbingPrimary_bot_zmod_six⟩

/-- There exists an ideal of `ZMod 6` (namely `⊥`) that is weakly prime but not 1-absorbing
primary. -/
theorem exists_isWeaklyPrime_and_not_isOneAbsorbingPrimary :
    ∃ I : Ideal (ZMod 6), IsWeaklyPrime I ∧ ¬IsOneAbsorbingPrimary I :=
  ⟨⊥, isWeaklyPrime_bot_zmod_six, not_isOneAbsorbingPrimary_bot_zmod_six⟩

/-- There exists an ideal of `ZMod 6` (namely `⊥`) that is weakly 2-absorbing but not 1-absorbing
primary. -/
theorem exists_isWeaklyTwoAbsorbing_and_not_isOneAbsorbingPrimary :
    ∃ I : Ideal (ZMod 6), IsWeaklyTwoAbsorbing I ∧ ¬IsOneAbsorbingPrimary I :=
  ⟨⊥, isWeaklyTwoAbsorbing_bot_zmod_six, not_isOneAbsorbingPrimary_bot_zmod_six⟩

end ZModSixSeparations

/-! ### 5. Strict separations in the Boolean product ring `ZMod 2 × ZMod 2 × ZMod 2` -/

section BooleanProdSeparations

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the zero ideal `⊥` is weakly prime. -/
theorem isWeaklyPrime_bot_zmod_two_prod_three :
    IsWeaklyPrime (⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)) :=
  isWeaklyPrime_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the zero ideal `⊥` is not prime. -/
theorem not_isPrime_bot_zmod_two_prod_three :
    ¬(⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)).IsPrime :=
  mt IsPrime.isTwoAbsorbing not_isTwoAbsorbing_bot_zmod_two_prod_three

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the zero ideal `⊥` is not 1-absorbing primary. -/
theorem not_isOneAbsorbingPrimary_bot_zmod_two_prod_three :
    ¬IsOneAbsorbingPrimary (⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)) :=
  not_isOneAbsorbingPrimary_bot_prod_three

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the zero ideal `⊥` is not 1-absorbing prime. -/
theorem not_isOneAbsorbingPrime_bot_zmod_two_prod_three :
    ¬IsOneAbsorbingPrime (⊥ : Ideal (ZMod 2 × ZMod 2 × ZMod 2)) :=
  not_isOneAbsorbingPrime_bot_prod_three

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the product ideal `⊤ × (⊥ × ⊥)` is nonzero. -/
theorem top_prod_bot_prod_bot_zmod_two_ne_bot :
    (⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2))) ≠ ⊥ :=
  top_prod_bot_prod_bot_ne_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is 2-absorbing. -/
theorem isTwoAbsorbing_top_prod_bot_prod_bot_zmod_two :
    ((⊤ : Ideal (ZMod 2)).prod
      ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))).IsTwoAbsorbing := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isTwoAbsorbing_top_prod_bot_prod_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is weakly
2-absorbing. -/
theorem isWeaklyTwoAbsorbing_top_prod_bot_prod_bot_zmod_two :
    IsWeaklyTwoAbsorbing
      ((⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))) :=
  IsTwoAbsorbing.isWeaklyTwoAbsorbing isTwoAbsorbing_top_prod_bot_prod_bot_zmod_two

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is not weakly prime. -/
theorem not_isWeaklyPrime_top_prod_bot_prod_bot_zmod_two :
    ¬IsWeaklyPrime
      ((⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))) :=
  not_isWeaklyPrime_top_prod_bot_prod_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is not prime. -/
theorem not_isPrime_top_prod_bot_prod_bot_zmod_two :
    ¬((⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))).IsPrime :=
  not_isPrime_top_prod_bot_prod_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is not 1-absorbing
primary. -/
theorem not_isOneAbsorbingPrimary_top_prod_bot_prod_bot_zmod_two :
    ¬IsOneAbsorbingPrimary
      ((⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))) :=
  not_isOneAbsorbingPrimary_top_prod_bot_prod_bot

/-- In `ZMod 2 × ZMod 2 × ZMod 2`, the nonzero product ideal `⊤ × (⊥ × ⊥)` is not 1-absorbing
prime. -/
theorem not_isOneAbsorbingPrime_top_prod_bot_prod_bot_zmod_two :
    ¬IsOneAbsorbingPrime
      ((⊤ : Ideal (ZMod 2)).prod ((⊥ : Ideal (ZMod 2)).prod (⊥ : Ideal (ZMod 2)))) :=
  not_isOneAbsorbingPrime_top_prod_bot_prod_bot

end BooleanProdSeparations

/-! ### 6. Incomparability of 1-absorbing primary and weakly 2-absorbing ideals in `ZMod 16` -/

section ZModSixteenSeparations

/-- In `ZMod 16`, the principal ideal `span {8}` is primary. -/
theorem isPrimary_span_eight_zmod_sixteen : (span {(8 : ZMod 16)}).IsPrimary := by
  have hne : span {(8 : ZMod 16)} ≠ ⊤ := by
    rw [ne_eq, span_singleton_eq_top]
    decide
  have hc4 : ∀ b : ZMod 16, ¬IsUnit b → b ^ 4 = 0 := by decide
  refine isPrimary_iff.mpr ⟨hne, fun {a b} hab ↦ ?_⟩
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    exact Or.inl (by simpa using (span {(8 : ZMod 16)}).mul_mem_right (↑u⁻¹ : ZMod 16) hab)
  · refine Or.inr ⟨4, ?_⟩
    rw [hc4 b hb]
    exact zero_mem _

/-- In `ZMod 16`, the principal ideal `span {8}` is 1-absorbing primary. -/
theorem isOneAbsorbingPrimary_span_eight_zmod_sixteen :
    IsOneAbsorbingPrimary (span {(8 : ZMod 16)}) :=
  IsPrimary.isOneAbsorbingPrimary isPrimary_span_eight_zmod_sixteen

/-- In `ZMod 16`, the 1-absorbing primary ideal `span {8}` is not weakly 2-absorbing, since
`0 ≠ 2 * 2 * 2 = 8 ∈ span {8}` while `2 * 2 = 4 ∉ span {8}`. -/
theorem not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen :
    ¬IsWeaklyTwoAbsorbing (span {(8 : ZMod 16)}) := by
  intro h
  have h222_ne : (2 : ZMod 16) * 2 * 2 ≠ 0 := by decide
  have h222_mem : (2 : ZMod 16) * 2 * 2 ∈ span {(8 : ZMod 16)} := by
    have h8 : (2 : ZMod 16) * 2 * 2 = 8 := by decide
    exact h8 ▸ mem_span_singleton_self 8
  have h4 : (2 : ZMod 16) * 2 ∈ span {(8 : ZMod 16)} :=
    (h.mem_or_mem h222_ne h222_mem).elim id (fun h' ↦ h'.elim id id)
  rcases mem_span_singleton.mp h4 with ⟨r, hr⟩
  exact (by decide : ∀ r : ZMod 16, 8 * r ≠ 2 * 2) r hr.symm

/-- In `ZMod 16`, the 1-absorbing primary ideal `span {8}` is not 2-absorbing. -/
theorem not_isTwoAbsorbing_span_eight_zmod_sixteen :
    ¬(span {(8 : ZMod 16)}).IsTwoAbsorbing :=
  mt IsTwoAbsorbing.isWeaklyTwoAbsorbing not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen

/-- In `ZMod 16`, the 1-absorbing primary ideal `span {8}` is not weakly prime. -/
theorem not_isWeaklyPrime_span_eight_zmod_sixteen :
    ¬IsWeaklyPrime (span {(8 : ZMod 16)}) :=
  mt IsWeaklyPrime.isWeaklyTwoAbsorbing not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen

/-- In `ZMod 16`, the 1-absorbing primary ideal `span {8}` is not 1-absorbing prime. -/
theorem not_isOneAbsorbingPrime_span_eight_zmod_sixteen :
    ¬IsOneAbsorbingPrime (span {(8 : ZMod 16)}) :=
  mt IsOneAbsorbingPrime.isWeaklyTwoAbsorbing not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen

/-- In `ZMod 16`, the 1-absorbing primary ideal `span {8}` is not prime. -/
theorem not_isPrime_span_eight_zmod_sixteen : ¬(span {(8 : ZMod 16)}).IsPrime :=
  mt IsPrime.isWeaklyTwoAbsorbing not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen

/-- There exists an ideal of `ZMod 16` (namely `span {8}`) that is 1-absorbing primary but not
weakly 2-absorbing. -/
theorem exists_isOneAbsorbingPrimary_and_not_isWeaklyTwoAbsorbing :
    ∃ I : Ideal (ZMod 16), IsOneAbsorbingPrimary I ∧ ¬IsWeaklyTwoAbsorbing I :=
  ⟨span {(8 : ZMod 16)}, isOneAbsorbingPrimary_span_eight_zmod_sixteen,
    not_isWeaklyTwoAbsorbing_span_eight_zmod_sixteen⟩

/-- There exists an ideal of `ZMod 16` (namely `span {8}`) that is 1-absorbing primary but not
2-absorbing. -/
theorem exists_isOneAbsorbingPrimary_and_not_isTwoAbsorbing :
    ∃ I : Ideal (ZMod 16), IsOneAbsorbingPrimary I ∧ ¬I.IsTwoAbsorbing :=
  ⟨span {(8 : ZMod 16)}, isOneAbsorbingPrimary_span_eight_zmod_sixteen,
    not_isTwoAbsorbing_span_eight_zmod_sixteen⟩

/-- In the non-local Dedekind domain `ℤ`, the principal ideal `span {(4 : ℤ)}` is 2-absorbing. -/
theorem isTwoAbsorbing_span_four_int : (span {(4 : ℤ)}).IsTwoAbsorbing := by
  have hcomap : (span {(4 : ZMod 8)}).comap (Int.castRingHom (ZMod 8)) = span {(4 : ℤ)} := by
    ext n
    simp only [mem_comap, eq_intCast, mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hdvd : ((8 : ℕ) : ℤ) ∣ n - 4 * (k.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hk, sub_self]
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; rfl⟩
  exact hcomap ▸ isTwoAbsorbing_span_four_zmod_eight.comap (Int.castRingHom (ZMod 8))

/-- In the non-local Dedekind domain `ℤ`, `span {(4 : ℤ)}` is simultaneously 1-absorbing primary
and 2-absorbing, yet not 1-absorbing prime. -/
theorem isOneAbsorbingPrimary_and_isTwoAbsorbing_span_four_int :
    IsOneAbsorbingPrimary (span {(4 : ℤ)}) ∧ (span {(4 : ℤ)}).IsTwoAbsorbing ∧
      ¬IsOneAbsorbingPrime (span {(4 : ℤ)}) :=
  ⟨isOneAbsorbingPrimary_span_four_int, isTwoAbsorbing_span_four_int,
    not_isOneAbsorbingPrime_span_four_int⟩

end ZModSixteenSeparations

end PaperLib.Ideal
