module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Defectless

import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Nakayama
import PaperLib.RingTheory.Valuation.Composite
import PaperLib.RingTheory.Valuation.FundamentalInequality
import PaperLib.RingTheory.Valuation.TameField

/-!
# Prime-Ideal Localization and Discrete Rank-One Defectlessness

This module develops two foundational results in valuation theory under standard Lean axioms:

1. **Prime-ideal localization of valuation subrings**: Given a valuation subring `B ⊆ L` and a
   prime ideal `Σ ⊆ B`, the localization `localizationAtPrime B Σ hΣ` is a coarsening of `B`
   whose nonunits coincide with `Σ` and which is nontrivial whenever `Σ ≠ ⊥`. Moreover, every
   coarsening of a Henselian valuation subring is again Henselian.
2. **Defectlessness of rank-one discrete Henselian valuations in characteristic zero**: Every
   rank-one Henselian valuation subring of a field of characteristic zero that is not defectless
   must be non-discrete.

## Main definitions

* `PaperLib.ValuationSubring.localizationAtPrime`: localization of a valuation subring `B` at a
  prime ideal `Σ`.

## Main results

* `PaperLib.ValuationSubring.mem_localizationAtPrime_iff`,
  `PaperLib.ValuationSubring.le_localizationAtPrime`,
  `PaperLib.ValuationSubring.localizationAtPrime_ne_top`,
  `PaperLib.ValuationSubring.mem_nonunits_localizationAtPrime_iff`: structural properties of
  prime-ideal localization.
* `PaperLib.ValuationSubring.henselianLocalRing_of_le`: coarsening preserves Henselianity.
* `PaperLib.ValuationSubring.isNonDiscrete_of_not_isDefectless_charZero`: rank-one discrete
  characteristic-zero Henselian valuation subrings are defectless.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer-Verlag, Berlin, 2005, §2.3 & §3.3,
  DOI `10.1007/3-540-30035-x`.
-/

public section

universe u

open ValuationSubring

namespace PaperLib.ValuationSubring

open IsLocalRing

/-! ### 1. Prime-Ideal Localization and Henselian Coarsening -/

section PrimeLocalization

/-- The localization `B_P` of a valuation subring `B ⊆ L` at a prime ideal `P ⊆ B`, with carrier
`{ y : L | ∃ s : B, s ∉ P ∧ (s : L) * y ∈ B }`. -/
def localizationAtPrime {L : Type u} [_root_.Field L] (B : ValuationSubring L)
    (P : Ideal B) (hP : P.IsPrime) : ValuationSubring L where
  carrier := {y : L | ∃ s : B, s ∉ P ∧ (s : L) * y ∈ B}
  mul_mem' := by
    rintro y₁ y₂ ⟨s₁, hs₁, hy₁⟩ ⟨s₂, hs₂, hy₂⟩
    refine ⟨s₁ * s₂, fun h ↦ (hP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have heq : ((s₁ * s₂ : B) : L) * (y₁ * y₂) = ((s₁ : L) * y₁) * ((s₂ : L) * y₂) := by
      push_cast; ring
    rw [heq]
    exact B.toSubring.mul_mem hy₁ hy₂
  one_mem' := ⟨1, hP.one_notMem, by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨s₁, hs₁, hy₁⟩ ⟨s₂, hs₂, hy₂⟩
    refine ⟨s₁ * s₂, fun h ↦ (hP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have heq : ((s₁ * s₂ : B) : L) * (y₁ + y₂) =
        (s₂ : L) * ((s₁ : L) * y₁) + (s₁ : L) * ((s₂ : L) * y₂) := by
      push_cast; ring
    rw [heq]
    exact B.toSubring.add_mem (B.toSubring.mul_mem s₂.2 hy₁) (B.toSubring.mul_mem s₁.2 hy₂)
  zero_mem' := ⟨1, hP.one_notMem, by simp⟩
  neg_mem' := by
    rintro y ⟨s, hs, hy⟩
    exact ⟨s, hs, by simpa [mul_neg] using B.toSubring.neg_mem hy⟩
  mem_or_inv_mem' y := by
    rcases B.mem_or_inv_mem y with hy | hy
    · exact Or.inl ⟨1, hP.one_notMem, by simpa using hy⟩
    · exact Or.inr ⟨1, hP.one_notMem, by simpa using hy⟩

/-- Membership characterization for `localizationAtPrime`. -/
theorem mem_localizationAtPrime_iff {L : Type u} [_root_.Field L] (B : ValuationSubring L)
    (P : Ideal B) (hP : P.IsPrime) {y : L} :
    y ∈ localizationAtPrime B P hP ↔ ∃ s : B, s ∉ P ∧ (s : L) * y ∈ B :=
  Iff.rfl

/-- Every valuation subring `B` is contained in its localization `localizationAtPrime B P hP`. -/
theorem le_localizationAtPrime {L : Type u} [_root_.Field L] (B : ValuationSubring L)
    (P : Ideal B) (hP : P.IsPrime) : B ≤ localizationAtPrime B P hP :=
  fun y hy ↦ ⟨1, hP.one_notMem, by simpa using hy⟩

/-- Localization of `B` at a nonzero prime ideal `P` is a nontrivial valuation subring. -/
theorem localizationAtPrime_ne_top {L : Type u} [_root_.Field L] (B : ValuationSubring L)
    (P : Ideal B) (hP : P.IsPrime) (hP0 : P ≠ ⊥) : localizationAtPrime B P hP ≠ ⊤ := by
  have hex : ∃ a : B, a ∈ P ∧ a ≠ 0 := by
    by_contra! hall
    apply hP0
    exact le_antisymm (fun x hx ↦ Ideal.mem_bot.mpr (hall x hx)) bot_le
  obtain ⟨a, haP, ha0⟩ := hex
  have haL : (a : L) ≠ 0 := fun h ↦ ha0 (Subtype.ext h)
  intro htop
  have hmem : (a : L)⁻¹ ∈ localizationAtPrime B P hP := by rw [htop]; trivial
  obtain ⟨s, hs, hsy⟩ := (mem_localizationAtPrime_iff B P hP).mp hmem
  let b : B := ⟨(s : L) * (a : L)⁻¹, hsy⟩
  have hs_eq : s = a * b := Subtype.ext <| by
    change (s : L) = (a : L) * ((s : L) * (a : L)⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ haL, mul_one]
  exact hs (hs_eq ▸ P.mul_mem_right b haP)

/-- The nonunits of `localizationAtPrime B P hP` are precisely the elements of `P` viewed in `L`. -/
theorem mem_nonunits_localizationAtPrime_iff {L : Type u} [_root_.Field L] (B : ValuationSubring L)
    (P : Ideal B) (hP : P.IsPrime) {y : L} :
    y ∈ (localizationAtPrime B P hP).nonunits ↔ ∃ s : B, s ∈ P ∧ (s : L) = y := by
  let B_P := localizationAtPrime B P hP
  change y ∈ B_P.nonunits ↔ _
  rw [ValuationSubring.mem_nonunits_iff]
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · exact ⟨0, P.zero_mem, hy0.symm⟩
    · have hinv_not : y⁻¹ ∉ B_P := by
        intro hinv
        have h1 : B_P.valuation y⁻¹ ≤ 1 := (B_P.valuation_le_one_iff y⁻¹).mpr hinv
        rw [map_inv₀] at h1
        have hpos : (0 : B_P.ValueGroup) < B_P.valuation y :=
          zero_lt_iff.mpr (B_P.valuation.ne_zero_iff.mpr hy0)
        exact not_le_of_gt hy ((inv_le_one₀ hpos).mp h1)
      have hinv_notB : y⁻¹ ∉ B := fun h ↦ hinv_not (le_localizationAtPrime B P hP h)
      have hyB : y ∈ B := (B.mem_or_inv_mem y).resolve_right hinv_notB
      refine ⟨⟨y, hyB⟩, ?_, rfl⟩
      by_contra hnot
      exact hinv_not ⟨⟨y, hyB⟩, hnot, by simp [mul_inv_cancel₀ hy0]⟩
  · rintro ⟨s, hsP, rfl⟩
    by_cases hs0 : (s : L) = 0
    · simp [hs0]
    · have hinv_not : (s : L)⁻¹ ∉ B_P := by
        rintro ⟨r, hr, hrt⟩
        let b : B := ⟨(r : L) * (s : L)⁻¹, hrt⟩
        have hr_eq : r = s * b := Subtype.ext <| by
          change (r : L) = (s : L) * ((r : L) * (s : L)⁻¹)
          rw [mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
        exact hr (hr_eq ▸ P.mul_mem_right b hsP)
      have hgt : 1 < B_P.valuation (s : L)⁻¹ :=
        not_le.mp ((B_P.valuation_le_one_iff (s : L)⁻¹).not.mpr hinv_not)
      rw [map_inv₀] at hgt
      have hpos : (0 : B_P.ValueGroup) < B_P.valuation (s : L) :=
        zero_lt_iff.mpr (B_P.valuation.ne_zero_iff.mpr hs0)
      exact (one_lt_inv₀ hpos).mp hgt

/-- Every coarsening `W ≥ A` of a Henselian valuation subring `A` is Henselian. -/
theorem henselianLocalRing_of_le {K : Type u} [_root_.Field K] {A W : ValuationSubring K}
    [HenselianLocalRing A] (hAW : A ≤ W) : HenselianLocalRing W := by
  have hcomp : W.comapResidue (W.mapResidue A hAW) = A := W.comapResidue_mapResidue A hAW
  have hH : HenselianLocalRing (W.comapResidue (W.mapResidue A hAW)) := hcomp.symm ▸ inferInstance
  exact ((henselianLocalRing_comapResidue_iff W (W.mapResidue A hAW)).mp hH).1

end PrimeLocalization

/-! ### 2. Rank-One Discrete Characteristic-Zero Henselian Valuations Are Defectless -/

section DiscreteCharZeroDefectless

private lemma exists_pow_eq_of_discrete_mulArchimedean {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] [hArch : MulArchimedean G] {g₀ : G} (hg₀ : 1 < g₀)
    (hmin : ∀ h : G, 1 < h → g₀ ≤ h) {g : G} (hg : 1 ≤ g) :
    ∃ n : ℕ, g = g₀ ^ n := by
  have hex : ∃ m : ℕ, g < g₀ ^ (m + 1) := by
    obtain ⟨m, hm⟩ := hArch.arch g hg₀
    exact ⟨m, lt_of_le_of_lt hm (by rw [pow_succ]; exact lt_mul_of_one_lt_right' _ hg₀)⟩
  classical
  have hn : g < g₀ ^ (Nat.find hex + 1) := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at hn
    refine ⟨0, ?_⟩
    rw [pow_zero]
    by_contra hne
    have hgt : 1 < g := lt_of_le_of_ne hg (Ne.symm hne)
    exact not_lt_of_ge (hmin g hgt) (by simpa using hn)
  | succ m =>
    rw [hfind] at hn
    have hle : g₀ ^ (m + 1) ≤ g :=
      not_lt.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self m))
    refine ⟨m + 1, ?_⟩
    have h1 : 1 ≤ (g₀ ^ (m + 1))⁻¹ * g := by
      simpa [inv_mul_cancel] using mul_le_mul_left hle (g₀ ^ (m + 1))⁻¹
    have h2 : (g₀ ^ (m + 1))⁻¹ * g < g₀ := by
      have := mul_lt_mul_left hn (g₀ ^ (m + 1))⁻¹
      rwa [mul_comm g _, pow_succ' g₀ (m + 1), mul_assoc g₀ (g₀ ^ (m + 1)) _,
        mul_inv_cancel, mul_one] at this
    have heq1 : (g₀ ^ (m + 1))⁻¹ * g = 1 := by
      by_contra hne
      exact not_lt_of_ge (hmin _ (lt_of_le_of_ne h1 (Ne.symm hne))) h2
    calc g = g₀ ^ (m + 1) * ((g₀ ^ (m + 1))⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = g₀ ^ (m + 1) := by rw [heq1, mul_one]

private lemma isPrincipalIdealRing_of_discrete_rankOne {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [MulArchimedean A.ValueGroupˣ]
    {g₀ : A.ValueGroupˣ} (hg₀ : 1 < g₀) (hmin : ∀ h : A.ValueGroupˣ, 1 < h → g₀ ≤ h) :
    IsPrincipalIdealRing A := by
  obtain ⟨πK, hπK⟩ := A.valuation_surjective ((g₀⁻¹ : A.ValueGroupˣ) : A.ValueGroup)
  have hπ_lt : A.valuation πK < 1 := by
    rw [hπK]
    exact Units.val_lt_val.mpr (inv_lt_one'.mpr hg₀)
  have hπA : πK ∈ A := (A.valuation_le_one_iff _).mp hπ_lt.le
  let π : A := ⟨πK, hπA⟩
  have hπ0 : πK ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπK; exact (g₀⁻¹ : A.ValueGroupˣ).ne_zero hπK.symm
  have hdecomp : ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (u : Aˣ), a = π ^ n * u := fun a ha ↦ by
    have haK : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
    let ga : A.ValueGroupˣ := Units.mk0 (A.valuation (a : K)) (A.valuation.ne_zero_iff.mpr haK)
    have hga_le : ga ≤ 1 := Units.val_le_val.mp ((A.valuation_le_one_iff _).mpr a.2)
    have hinv_ge : 1 ≤ ga⁻¹ := one_le_inv'.mpr hga_le
    obtain ⟨n, hn⟩ := exists_pow_eq_of_discrete_mulArchimedean hg₀ hmin hinv_ge
    have hval_eq : A.valuation (a : K) = A.valuation (πK ^ n) := by
      rw [map_pow, hπK]
      have hga_eq : ga = (g₀⁻¹) ^ n := by
        rw [inv_pow, ← hn, inv_inv]
      exact congrArg Units.val hga_eq
    have hdiv1 : A.valuation ((a : K) / πK ^ n) = 1 := by
      rw [map_div₀, hval_eq, div_self (A.valuation.ne_zero_iff.mpr (pow_ne_zero n hπ0))]
    have huA : (a : K) / πK ^ n ∈ A := (A.valuation_le_one_iff _).mp hdiv1.le
    have hu_unit : IsUnit (⟨(a : K) / πK ^ n, huA⟩ : A) := (A.valuation_eq_one_iff _).mpr hdiv1
    obtain ⟨u, hu⟩ := hu_unit
    refine ⟨n, u, Subtype.ext ?_⟩
    change (a : K) = πK ^ n * (u : A)
    rw [hu]
    change (a : K) = πK ^ n * ((a : K) / πK ^ n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n hπ0)]
  refine ⟨fun I ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact ⟨0, by simp [hbot]⟩
  · have hex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ ∃ u : Aˣ, a = π ^ n * u := by
      have hne : ∃ a ∈ I, a ≠ 0 := by
        by_contra! hall
        exact hbot (le_antisymm (fun x hx ↦ Ideal.mem_bot.mpr (hall x hx)) bot_le)
      obtain ⟨a, haI, ha0⟩ := hne
      obtain ⟨n, u, hu⟩ := hdecomp a ha0
      exact ⟨n, a, haI, ha0, u, hu⟩
    classical
    set n₀ := Nat.find hex
    obtain ⟨a₀, ha₀I, -, u₀, hu₀⟩ := Nat.find_spec hex
    have hπn₀ : π ^ n₀ ∈ I := by
      have : π ^ n₀ = a₀ * (u₀⁻¹ : Aˣ) := by
        rw [hu₀, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact I.mul_mem_right _ ha₀I
    refine ⟨π ^ n₀, le_antisymm (fun a ha ↦ ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hπn₀)⟩
    by_cases ha0 : a = 0
    · rw [ha0]; exact Ideal.zero_mem _
    · obtain ⟨n, u, hu⟩ := hdecomp a ha0
      have hle : n₀ ≤ n := Nat.find_min' hex ⟨a, ha, ha0, u, hu⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨π ^ (n - n₀) * u, ?_⟩
      rw [hu, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

private lemma exists_uniformizer_extension_discrete {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    [MulArchimedean A.ValueGroupˣ] {g₀ : A.ValueGroupˣ} (hg₀ : 1 < g₀)
    (hmin : ∀ h : A.ValueGroupˣ, 1 < h → g₀ ≤ h) :
    let B := A.algebraicExtension L
    let e := A.ramificationIndex B
    ∃ h₀ : B.ValueGroupˣ, 1 < h₀ ∧ (∀ h : B.ValueGroupˣ, 1 < h → h₀ ≤ h) ∧
      h₀ ^ e = ValueGroup.unitMap A B g₀ := by
  intro B e
  have hepos : 0 < e := A.ramificationIndex_pos B
  have hstrict : StrictMono (ValueGroup.unitMap A B) := fun u v huv ↦ by
    change ((ValueGroup.unitMap A B u : B.ValueGroupˣ) : B.ValueGroup) <
      ((ValueGroup.unitMap A B v : B.ValueGroupˣ) : B.ValueGroup)
    rw [ValueGroup.coe_unitMap, ValueGroup.coe_unitMap]
    exact ValueGroup.map_strictMono A B huv
  have hpow_mem : ∀ h : B.ValueGroupˣ, ∃ a : A.ValueGroupˣ, ValueGroup.unitMap A B a = h ^ e :=
    fun h ↦ by
      have := pow_index_mem_range_unitMap (A := A) (B := B) h
      rwa [← ramificationIndexOver_def K B,
        ← A.ramificationIndex_eq_ramificationIndexOver B] at this
  have hpow_nat : ∀ h : B.ValueGroupˣ, 1 < h →
      ∃ n : ℕ, 0 < n ∧ h ^ e = ValueGroup.unitMap A B (g₀ ^ n) := fun h hh ↦ by
    obtain ⟨a, ha⟩ := hpow_mem h
    have ha1 : 1 < a := hstrict.lt_iff_lt.mp <| by
      rw [map_one, ha]
      exact one_lt_pow' hh hepos.ne'
    obtain ⟨n, hn⟩ := exists_pow_eq_of_discrete_mulArchimedean hg₀ hmin ha1.le
    refine ⟨n, ?_, by rw [← ha, hn]⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero] at hn; exact absurd hn.symm ha1.ne
    · exact hpos
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ h : B.ValueGroupˣ, 1 < h ∧
      h ^ e = ValueGroup.unitMap A B (g₀ ^ n) :=
    ⟨e, hepos, ValueGroup.unitMap A B g₀,
      (map_one (ValueGroup.unitMap A B)).symm ▸ hstrict hg₀, by rw [map_pow]⟩
  classical
  set n₀ := Nat.find hex
  obtain ⟨hn₀_pos, h₀, hh₀_gt, hh₀_pow⟩ := Nat.find_spec hex
  have hminB : ∀ h : B.ValueGroupˣ, 1 < h → h₀ ≤ h := fun h hh ↦ by
    obtain ⟨n, hn_pos, hn_eq⟩ := hpow_nat h hh
    have hle : n₀ ≤ n := Nat.find_min' hex ⟨hn_pos, h, hh, hn_eq⟩
    rw [← pow_le_pow_iff_le_of_pos hepos, hh₀_pow, hn_eq]
    exact hstrict.monotone (pow_le_pow_right' hg₀.le hle)
  have hpow_eq : ∀ h : B.ValueGroupˣ, 1 ≤ h → ∃ q : ℕ, h = h₀ ^ q := fun h hh ↦ by
    rcases eq_or_lt_of_le hh with rfl | hgt
    · exact ⟨0, by rw [pow_zero]⟩
    · obtain ⟨n, -, hn_eq⟩ := hpow_nat h hgt
      set q := n / n₀
      set r := n % n₀
      have hdiv : n = n₀ * q + r := (Nat.div_add_mod n n₀).symm
      have hr_lt : r < n₀ := Nat.mod_lt n hn₀_pos
      have hquot_pow : (h * (h₀ ^ q)⁻¹) ^ e = ValueGroup.unitMap A B (g₀ ^ r) := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm q e, pow_mul, hh₀_pow, hn_eq, ← map_pow,
          ← map_inv, ← map_mul, ← pow_mul, hdiv, pow_add, mul_comm (g₀ ^ (n₀ * q)),
          mul_inv_cancel_right]
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
        have hgt1 : 1 < h * (h₀ ^ q)⁻¹ := by
          by_contra hle1; push Not at hle1
          have hpow_le : (h * (h₀ ^ q)⁻¹) ^ e ≤ 1 := by
            simpa using pow_le_pow_left' hle1 e
          rw [hquot_pow] at hpow_le
          have h1lt : (1 : B.ValueGroupˣ) < ValueGroup.unitMap A B (g₀ ^ r) :=
            (map_one (ValueGroup.unitMap A B)).symm ▸ hstrict (one_lt_pow' hg₀ hr_pos.ne')
          exact not_lt_of_ge hpow_le h1lt
        exact Nat.find_min hex hr_lt ⟨hr_pos, h * (h₀ ^ q)⁻¹, hgt1, hquot_pow⟩
      rw [hr0, pow_zero, map_one] at hquot_pow
      have h1 : h * (h₀ ^ q)⁻¹ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt1 | hgt1
        · exact (pow_lt_one' hlt1 hepos.ne').ne hquot_pow
        · exact (one_lt_pow' hgt1 hepos.ne').ne' hquot_pow
      exact ⟨q, eq_of_mul_inv_eq_one h1⟩
  obtain ⟨m, hm⟩ := hpow_eq (ValueGroup.unitMap A B g₀)
    ((map_one (ValueGroup.unitMap A B)).symm ▸ hstrict hg₀).le
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [pow_zero] at hm
      exact absurd hm ((map_one (ValueGroup.unitMap A B)).symm ▸ hstrict hg₀).ne'
    · exact hpos
  have heq_m : m = e := by
    let H := B.valueGroupSubgroup K
    have hH_eq : H = (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range :=
      (ValueGroup.range_unitMap_eq_valueGroupSubgroup A B).symm
    have hH_mem : ∀ z : ℤ, h₀ ^ z ∈ H ↔ (m : ℤ) ∣ z := fun z ↦ by
      rw [hH_eq, MonoidHom.mem_range]
      constructor
      · rintro ⟨a, ha⟩
        have hza : ∃ k : ℤ, a = g₀ ^ k := by
          rcases le_total 1 a with h1 | h1
          · obtain ⟨k, hk⟩ := exists_pow_eq_of_discrete_mulArchimedean hg₀ hmin h1
            exact ⟨k, by simpa using hk⟩
          · obtain ⟨k, hk⟩ := exists_pow_eq_of_discrete_mulArchimedean hg₀ hmin (one_le_inv'.mpr h1)
            refine ⟨-(k : ℤ), ?_⟩
            rw [zpow_neg, zpow_natCast, ← hk, inv_inv]
        obtain ⟨k, rfl⟩ := hza
        change (ValueGroup.unitMap A B) (g₀ ^ k) = h₀ ^ z at ha
        rw [map_zpow, hm, ← zpow_natCast, ← zpow_mul] at ha
        have hzk : (m : ℤ) * k = z := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (1 : B.ValueGroupˣ) < h₀ ^ (z - (m : ℤ) * k) := by
              obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hlt)
              have hsub : z - (m : ℤ) * k = (d + 1 : ℕ) := by omega
              rw [hsub, zpow_natCast]; exact one_lt_pow' hh₀_gt (Nat.succ_ne_zero d)
            rw [zpow_sub, ha, mul_inv_cancel] at h1
            exact lt_irrefl _ h1
          · have h1 : (1 : B.ValueGroupˣ) < h₀ ^ ((m : ℤ) * k - z) := by
              obtain ⟨d, hd⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hgt)
              have hsub : (m : ℤ) * k - z = (d + 1 : ℕ) := by omega
              rw [hsub, zpow_natCast]; exact one_lt_pow' hh₀_gt (Nat.succ_ne_zero d)
            rw [zpow_sub, ha, mul_inv_cancel] at h1
            exact lt_irrefl _ h1
        exact ⟨k, hzk.symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨g₀ ^ k, by
          change (ValueGroup.unitMap A B) (g₀ ^ k) = _
          rw [map_zpow, hm, ← zpow_natCast, ← zpow_mul]⟩
    have hbij : Function.Bijective (fun j : Fin m ↦ QuotientGroup.mk (s := H) (h₀ ^ (j : ℕ))) := by
      refine ⟨fun j₁ j₂ hq ↦ ?_, fun q ↦ QuotientGroup.induction_on q fun g ↦ ?_⟩
      · have hmem : (h₀ ^ (j₁ : ℕ))⁻¹ * h₀ ^ (j₂ : ℕ) ∈ H := QuotientGroup.eq.mp hq
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
          show -(j₁ : ℤ) + (j₂ : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) by ring, hH_mem] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hj1 : ((j₁ : ℕ) : ℤ) < m := Int.ofNat_lt.mpr j₁.isLt
        have hj2 : ((j₂ : ℕ) : ℤ) < m := Int.ofNat_lt.mpr j₂.isLt
        have hk0 : k = 0 := by nlinarith [j₁.isLt, j₂.isLt]
        rw [hk0, mul_zero] at hk
        exact Fin.ext (by omega)
      · have hgz : ∃ z : ℤ, g = h₀ ^ z := by
          rcases le_total 1 g with h1 | h1
          · obtain ⟨k, hk⟩ := hpow_eq g h1; exact ⟨k, by simpa using hk⟩
          · obtain ⟨k, hk⟩ := hpow_eq g⁻¹ (one_le_inv'.mpr h1)
            exact ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, ← hk, inv_inv]⟩
        obtain ⟨z, rfl⟩ := hgz
        have hm_int : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
        have hr_nn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_int.ne'
        have hr_lt : (z % (m : ℤ)).toNat < m := by
          have := Int.emod_lt_of_pos z hm_int; omega
        refine ⟨⟨(z % (m : ℤ)).toNat, hr_lt⟩, QuotientGroup.eq.mpr ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg hr_nn, ← zpow_neg, ← zpow_add,
          show -(z % (m : ℤ)) + z = (m : ℤ) * (z / (m : ℤ)) by
            have := Int.mul_ediv_add_emod z (m : ℤ); omega,
          hH_mem]
        exact ⟨z / (m : ℤ), rfl⟩
    have hcard : Nat.card (B.ValueGroupˣ ⧸ H) = m := by
      rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
    have he_card : e = Nat.card (B.ValueGroupˣ ⧸ H) := by
      dsimp [e]; rw [A.ramificationIndex_eq_ramificationIndexOver, ramificationIndexOver_def,
        Subgroup.index_eq_card]
    omega
  exact ⟨h₀, hh₀_gt, hminB, heq_m ▸ hm.symm⟩

/-- **Defectlessness of rank-one discrete Henselian valuations in characteristic zero.**
If `A` is a rank-one Henselian valuation subring of a field `K` of characteristic zero that is not
defectless, then `A` is non-discrete. -/
theorem isNonDiscrete_of_not_isDefectless_charZero {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) [CharZero K] [HenselianLocalRing A] (hRank : A.HasRankOne)
    (hNotDef : ¬ A.IsDefectless) : A.IsNonDiscrete := by
  by_contra hnd
  obtain ⟨hAne, hArch⟩ := (hasRankOne_iff_ne_top_and_mulArchimedean A).mp hRank
  have hdisc : ∃ g₀ : A.ValueGroupˣ, 1 < g₀ ∧ ∀ h : A.ValueGroupˣ, 1 < h → g₀ ≤ h := by
    rw [isNonDiscrete_iff] at hnd
    push Not at hnd
    obtain ⟨g₀, hg₀, hmin⟩ := hnd hAne
    exact ⟨g₀, hg₀, hmin⟩
  obtain ⟨g₀, hg₀, hmin⟩ := hdisc
  have _ : IsPrincipalIdealRing A := isPrincipalIdealRing_of_discrete_rankOne A hg₀ hmin
  have _ : IsNoetherianRing A := inferInstance
  apply hNotDef
  rw [isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
  intro L _ _ _
  let B := A.algebraicExtension L
  have _ : Algebra.IsSeparable K L := inferInstance
  have hIC : IsIntegralClosure B A L :=
    ⟨Subtype.val_injective, fun {x} ↦ by
      rw [← A.mem_algebraicExtension_iff]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩⟩
  have _ : IsNoetherian A B := IsIntegralClosure.isNoetherian A K L B
  have _ : Module.Finite A B := Module.IsNoetherian.finite A B
  obtain ⟨πK, hπK⟩ := A.valuation_surjective ((g₀⁻¹ : A.ValueGroupˣ) : A.ValueGroup)
  have hπ_lt : A.valuation πK < 1 := by
    rw [hπK]; exact Units.val_lt_val.mpr (inv_lt_one'.mpr hg₀)
  let π : A := ⟨πK, (A.valuation_le_one_iff _).mp hπ_lt.le⟩
  have hπ_max : π ∈ maximalIdeal A := (A.valuation_lt_one_iff π).mpr hπ_lt
  obtain ⟨h₀, hh₀, hminB, hh₀_pow⟩ := exists_uniformizer_extension_discrete (L := L) A hg₀ hmin
  obtain ⟨πBL, hπBL⟩ := B.valuation_surjective ((h₀⁻¹ : B.ValueGroupˣ) : B.ValueGroup)
  have hπB_lt : B.valuation πBL < 1 := by
    rw [hπBL]; exact Units.val_lt_val.mpr (inv_lt_one'.mpr hh₀)
  let πB : B := ⟨πBL, (B.valuation_le_one_iff _).mp hπB_lt.le⟩
  have hπB0 : πBL ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπBL; exact (h₀⁻¹ : B.ValueGroupˣ).ne_zero hπBL.symm
  have hmaxB_dvd : ∀ y : B, y ∈ maximalIdeal B → ∃ z : B, y = πB * z := fun y hy ↦ by
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    · have hyL : (y : L) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
      have hylt : B.valuation (y : L) < 1 := (B.valuation_lt_one_iff y).mp hy
      let gy : B.ValueGroupˣ := Units.mk0 (B.valuation (y : L)) (B.valuation.ne_zero_iff.mpr hyL)
      have hgy_inv : 1 < gy⁻¹ := one_lt_inv'.mpr (Units.val_lt_val.mp hylt)
      have hle : gy ≤ h₀⁻¹ := le_inv_of_le_inv (hminB gy⁻¹ hgy_inv)
      have hdiv_le : B.valuation ((y : L) / πBL) ≤ 1 := by
        rw [map_div₀, hπBL]
        exact (div_le_one₀ (zero_lt_iff.mpr (h₀⁻¹ : B.ValueGroupˣ).ne_zero)).mpr
          (Units.val_le_val.mpr hle)
      refine ⟨⟨(y : L) / πBL, (B.valuation_le_one_iff _).mp hdiv_le⟩, Subtype.ext ?_⟩
      change (y : L) = πBL * ((y : L) / πBL)
      rw [mul_div_cancel₀ _ hπB0]
  set e := A.ramificationIndex B
  set f := A.residueDegree B
  have hπBe_val : B.valuation (πBL ^ e) = B.valuation (algebraMap K L πK) := by
    rw [map_pow, hπBL, ← ValueGroup.map_valuation A B πK, hπK]
    have hinv : (h₀⁻¹) ^ e = ValueGroup.unitMap A B g₀⁻¹ := by
      rw [inv_pow, map_inv, hh₀_pow]
    calc ((h₀⁻¹ : B.ValueGroupˣ) : B.ValueGroup) ^ e
        = (((h₀⁻¹) ^ e : B.ValueGroupˣ) : B.ValueGroup) := by rw [Units.val_pow_eq_pow_val]
      _ = ((ValueGroup.unitMap A B g₀⁻¹ : B.ValueGroupˣ) : B.ValueGroup) := by rw [hinv]
      _ = ValueGroup.map A B ((g₀⁻¹ : A.ValueGroupˣ) : A.ValueGroup) := ValueGroup.coe_unitMap _ _ _
  have hπK0 : πK ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπK; exact (g₀⁻¹ : A.ValueGroupˣ).ne_zero hπK.symm
  have hπK_L0 : algebraMap K L πK ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hπK0
  have hu_val : B.valuation (πBL ^ e / algebraMap K L πK) = 1 := by
    rw [map_div₀, hπBe_val, div_self (B.valuation.ne_zero_iff.mpr hπK_L0)]
  let uB : B := ⟨πBL ^ e / algebraMap K L πK, (B.valuation_le_one_iff _).mp hu_val.le⟩
  have hπBe_eq : πB ^ e = π • uB := Subtype.ext <| by
    rw [SubmonoidClass.coe_pow, Algebra.smul_def, Subring.coe_mul,
      coe_algebraMap_of_hasExtension (A := A) (B := B) π]
    exact (mul_div_cancel₀ _ hπK_L0).symm
  have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
    A.finiteDimensional_residueField B
  let bRes : Module.Basis (Fin f) (ResidueField A) (ResidueField B) :=
    (Module.finBasis (ResidueField A) (ResidueField B)).reindex
      (finCongr (A.residueDegree_def B).symm)
  choose β hβ using fun k : Fin f ↦ residue_surjective (bRes k)
  let gen : Fin e × Fin f → B := fun p ↦ πB ^ (p.1 : ℕ) * β p.2
  let M : Submodule A B := Submodule.span A (Set.range gen)
  have hstep : ∀ m ≤ e, ∀ y : B, ∃ x ∈ M, ∃ w : B, y = x + πB ^ m * w := by
    intro m
    induction m with
    | zero => intro _ y; exact ⟨0, M.zero_mem, y, by simp⟩
    | succ m ih =>
      intro hm y
      obtain ⟨x, hxM, w, hy⟩ := ih (Nat.le_of_succ_le hm) y
      let c : Fin f → ResidueField A := fun k ↦ bRes.repr (residue B w) k
      choose a ha using fun k : Fin f ↦ residue_surjective (c k)
      have hres_diff : residue B (w - ∑ k : Fin f, a k • β k) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        conv_lhs => rw [← bRes.sum_repr (residue B w)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show a k • β k = algebraMap A B (a k) * β k from Algebra.smul_def (a k) (β k),
          map_mul, ← ResidueField.algebraMap_residue, ha k, hβ k]
        exact Algebra.smul_def (c k) (bRes k)
      obtain ⟨w', hw'⟩ := hmaxB_dvd _ ((residue_eq_zero_iff _).mp hres_diff)
      refine ⟨x + ∑ k : Fin f, a k • (πB ^ m * β k), ?_, w', ?_⟩
      · refine M.add_mem hxM (M.sum_mem fun k _ ↦ M.smul_mem (a k) ?_)
        exact Submodule.subset_span ⟨(⟨m, hm⟩, k), rfl⟩
      · have hw_eq : w = (∑ k : Fin f, a k • β k) + πB * w' := eq_add_of_sub_eq' hw'
        rw [hy, hw_eq, mul_add, Finset.mul_sum, ← add_assoc, pow_succ, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul_comm]
  have hsup : (⊤ : Submodule A B) ≤ M ⊔ (maximalIdeal A • ⊤ : Submodule A B) := by
    intro y _
    obtain ⟨x, hxM, w, hy⟩ := hstep e le_rfl y
    rw [hy, hπBe_eq, smul_mul_assoc]
    exact Submodule.add_mem_sup hxM
      (Submodule.smul_mem_smul hπ_max (Submodule.mem_top : uB * w ∈ (⊤ : Submodule A B)))
  have hM_top : M = ⊤ := by
    have hjac : maximalIdeal A ≤ Ring.jacobson A :=
      le_sInf fun J hJ ↦ (IsLocalRing.eq_maximalIdeal ⟨hJ⟩).ge
    exact top_unique (Submodule.le_of_le_smul_of_le_jacobson (Module.Finite.fg_top) hjac hsup)
  have hspanL : Submodule.span K (Set.range fun p : Fin e × Fin f ↦ (gen p : L)) = ⊤ := by
    refine le_antisymm le_top fun z _ ↦ ?_
    have hex_n : ∃ n : ℕ, algebraMap K L (πK ^ n) * z ∈ B := by
      by_cases hz : z ∈ B
      · exact ⟨0, by simpa using hz⟩
      · have hgt : 1 < B.valuation z := not_le.mp ((B.valuation_le_one_iff z).not.mpr hz)
        have hz0 : z ≠ 0 := by rintro rfl; simp at hgt
        have hBarch : MulArchimedean B.ValueGroupˣ :=
          ((hasRankOne_iff_ne_top_and_mulArchimedean B).mp
            (hasRankOne_algebraicExtension A hRank)).2
        have hπ_inv : (1 : B.ValueGroupˣ) <
            (Units.mk0 (B.valuation (algebraMap K L πK))
              (B.valuation.ne_zero_iff.mpr hπK_L0))⁻¹ := by
          refine one_lt_inv'.mpr (Units.val_lt_val.mp ?_)
          change B.valuation (algebraMap K L πK) < 1
          rw [← ValueGroup.map_valuation A B πK, ← map_one (ValueGroup.map A B)]
          exact ValueGroup.map_strictMono A B hπ_lt
        obtain ⟨n, hn⟩ := hBarch.arch
          (Units.mk0 (B.valuation z) (B.valuation.ne_zero_iff.mpr hz0)) hπ_inv
        refine ⟨n, (B.valuation_le_one_iff _).mp ?_⟩
        rw [map_mul, map_pow, map_pow]
        have hle : B.valuation z ≤ (B.valuation (algebraMap K L πK) ^ n)⁻¹ := by
          simpa [inv_pow] using Units.val_le_val.mpr hn
        have hpos : (0 : B.ValueGroup) < B.valuation (algebraMap K L πK) ^ n :=
          zero_lt_iff.mpr (pow_ne_zero n (B.valuation.ne_zero_iff.mpr hπK_L0))
        calc B.valuation (algebraMap K L πK) ^ n * B.valuation z
            ≤ B.valuation (algebraMap K L πK) ^ n * (B.valuation (algebraMap K L πK) ^ n)⁻¹ :=
              mul_le_mul' le_rfl hle
          _ = 1 := mul_inv_cancel₀ hpos.ne'
    obtain ⟨n, hn⟩ := hex_n
    have hmemM : (⟨algebraMap K L (πK ^ n) * z, hn⟩ : B) ∈ M :=
      hM_top ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmemM
    have hcz : algebraMap K L (πK ^ n) * z =
        ∑ p ∈ c.support, algebraMap K L (c p : K) * (gen p : L) := by
      have h1 := congrArg Subtype.val hc
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using h1.symm
    have hzeq : z = ∑ p ∈ c.support, ((πK ^ n)⁻¹ * (c p : K)) • (gen p : L) := by
      have hne : algebraMap K L (πK ^ n) ≠ 0 :=
        (_root_.map_ne_zero (algebraMap K L)).mpr (pow_ne_zero n hπK0)
      apply mul_left_cancel₀ hne
      rw [hcz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Algebra.smul_def, map_mul, map_inv₀]
      calc algebraMap K L (c p : K) * (gen p : L)
          = (algebraMap K L (πK ^ n) * (algebraMap K L (πK ^ n))⁻¹) *
              algebraMap K L (c p : K) * (gen p : L) := by rw [mul_inv_cancel₀ hne, one_mul]
        _ = algebraMap K L (πK ^ n) *
              ((algebraMap K L (πK ^ n))⁻¹ * algebraMap K L (c p : K) * (gen p : L)) := by ring
    rw [hzeq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hfin_le : Module.finrank K L ≤ e * f := by
    have h1 : Module.finrank K L ≤ Fintype.card (Fin e × Fin f) := by
      classical
      rw [← finrank_top K L, ← hspanL]
      exact (finrank_span_le_card _).trans (by
        simpa [Set.toFinset_range] using
          (Finset.card_image_le : (Finset.univ.image fun p : Fin e × Fin f ↦ (gen p : L)).card ≤ _))
    simpa [Fintype.card_prod] using h1
  exact le_antisymm (A.ramificationIndex_mul_residueDegree_le_finrank B) hfin_le

end DiscreteCharZeroDefectless

end PaperLib.ValuationSubring
