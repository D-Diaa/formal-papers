module

public import TauCeti.Algebra.Lie.Weights.Chevalley.System
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Length
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.RootString

/-!
# Root-String Weight Filtrations and Short-Root Chevalley Arithmetic

Combinatorial root-string weight filtrations for positive non-simple roots and divisibility of
Chevalley root-string coefficients under non-simply-laced root length ratios.

The first part develops the predicate `RootPairing.Base.IsNonSimplePosRoot` (`Φ_{++} = Φ_+ \ Π`),
characterizing it by height `≥ 2` and by having two distinct simple roots in its simple-root
expansion, together with the existence of a simple root pairing positively with any positive root.

The second part defines the rank-1 `δ`-string weight multiset `RootPairing.rankOneStringWeights`,
its specialization `RootPairing.Base.stepWeightMultiset` to a simple root `δ ∈ b.support`, and its
iteration `RootPairing.Base.iteratedStepWeights` along a word `w : List b.support`. It proves the
key combinatorial invariance theorem: `-Φ_{++}` is stable under every step pushforward, while for
any simple root `α ∈ b.support`, `iteratedStepWeights w (-α)` consists of `0` (if `α ∈ w`) or `-α`
(if `α ∉ w`) with exact multiplicity `1`, plus weights in `-Φ_{++}`.

The third part proves root-string divisibility for invariant bilinear forms with squared-length
ratio `p ≥ 2` (`p = 2` for `B_n, C_n, F_4` and `p = 3` for `G_2`): a long root pairs with a short
coroot by a multiple of `p`; short plus long is never long; whenever `α` is short and `α + β` is
long, `β` is short, `chainTopCoeff α β = 1`, `chainBotCoeff α β + 1 = p`, and
`p ∣ chainBotCoeff α β + 1` (with an immediate corollary for
`TauCeti.IsChevalleySystem.intStructureConstant`). Moreover, for equal-length roots `α ≠ ±β`, if
`β + 2α` is a root then `pairingIn ℤ β α = -1`, `chainBotCoeff α β = 1`, `chainTopCoeff α β = 2`,
and `B(β + 2α, β + 2α) = 3 B(α, α)` (impossible when `p = 2`), while
`p! ∣ (chainBotCoeff α β + 1).ascFactorial p` controls `p`-fold iterated brackets in
characteristic `p`.

## Main declarations

* `RootPairing.Base.IsNonSimplePosRoot`, `RootPairing.Base.isNonSimplePosRoot_def`,
  `RootPairing.Base.isNonSimplePosRoot_iff`,
  `RootPairing.Base.isNonSimplePosRoot_iff_mem_posRoots`,
  `RootPairing.Base.isNonSimplePosRoot_iff_two_le_height`,
  `RootPairing.Base.isNonSimplePosRoot_add`, `RootPairing.Base.isNonSimplePosRoot_map_iff`,
  `RootPairing.Base.isNonSimplePosRoot_flip_iff`,
  `RootPairing.Base.exists_mem_support_ne_of_posRoot_ne`,
  `RootPairing.Base.isNonSimplePosRoot_iff_exists_two_mem_support`,
  `RootPairing.Base.exists_mem_support_pairingIn_pos`,
  `RootPairing.Base.exists_mem_support_pairing_pos`: positive non-simple roots and support/pairing
  characterizations.
* `RootPairing.rankOneStringWeights`, `RootPairing.rankOneStringWeights_def`,
  `RootPairing.rankOneStringWeights_of_nonneg`, `RootPairing.rankOneStringWeights_of_le_neg_two`,
  `RootPairing.rankOneStringWeights_neg_one`, `RootPairing.rankOneStringWeights_zero`,
  `RootPairing.rankOneStringWeights_neg_two`, `RootPairing.rankOneStringWeights_nodup`: explicit
  rank-1 weight string multisets.
* `RootPairing.Base.root_add_nsmul_isNonSimplePosRoot_of_pairingIn_le_zero`,
  `RootPairing.Base.isNonSimplePosRoot_of_two_le_pairingIn`,
  `RootPairing.Base.root_sub_nsmul_isNonSimplePosRoot_of_two_le_pairingIn`,
  `RootPairing.Base.stepWeightMultiset`, `RootPairing.Base.stepWeightMultiset_def`,
  `RootPairing.Base.iteratedStepWeights`, `RootPairing.Base.iteratedStepWeights_zero`,
  `RootPairing.Base.iteratedStepWeights_neg_root_of_isNonSimplePosRoot`,
  `RootPairing.Base.iteratedStepWeights_neg_root_simple_of_mem`,
  `RootPairing.Base.iteratedStepWeights_neg_root_simple_of_notMem`,
  `RootPairing.Base.count_zero_iteratedStepWeights_neg_root_simple_of_mem`,
  `RootPairing.Base.count_iteratedStepWeights_neg_root_simple_of_notMem`: step pushforward weight
  multisets and iterated word induction.
* `RootPairing.InvariantForm.dvd_pairingIn_of_apply_root_self_eq_natCast_mul`,
  `RootPairing.InvariantForm.apply_root_self_ne_of_root_eq_add_of_natCast_mul`,
  `RootPairing.InvariantForm.apply_root_self_eq_short_of_root_eq_add_of_long`,
  `RootPairing.InvariantForm.apply_root_self_eq_short_of_root_eq_add_eq_long`,
  `RootPairing.InvariantForm.chainBotCoeff_add_one_eq_mul_chainTopCoeff_of_apply_root_self_eq`,
  `RootPairing.InvariantForm.chainCoeff_eq_of_short_add_eq_long`,
  `RootPairing.InvariantForm.dvd_chainBotCoeff_add_one_of_short_add_eq_long`,
  `RootPairing.InvariantForm.dvd_chainBotCoeff_add_one_of_isIrreducible`,
  `RootPairing.InvariantForm.root_add_two_smul_of_length_eq`,
  `RootPairing.InvariantForm.root_add_two_smul_notMem_range_of_two_lengths_two`,
  `RootPairing.factorial_dvd_ascFactorial_chainBotCoeff_add_one`,
  `TauCeti.IsChevalleySystem.dvd_intStructureConstant_of_short_add_eq_long`: short-root Chevalley
  ideal arithmetic and divisibility.
* `TauCeti.DynkinType.exists_isNonSimplePosRoot_A_two`,
  `TauCeti.DynkinType.not_isNonSimplePosRoot_simple_A_two`,
  `TauCeti.DynkinType.iteratedStepWeights_A_two_witness`,
  `TauCeti.DynkinType.dvd_chainBotCoeff_add_one_B_two`,
  `TauCeti.DynkinType.root_add_two_smul_notMem_range_B_two`,
  `TauCeti.DynkinType.dvd_chainBotCoeff_add_one_G_two`,
  `TauCeti.DynkinType.two_step_short_to_long_G_two`,
  `TauCeti.DynkinType.not_three_dvd_ascFactorial_two_G_two`: concrete `A₂`, `B₂`, `G₂` witnesses.
-/

public section

namespace RootPairing

/-! ### Positive Non-Simple Roots -/

namespace Base

section NonSimpleBasic

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- A root index `i` is a **positive non-simple root** relative to a base `b` if it is positive
(`b.IsPos i`) and does not lie in the simple-root support `b.support`. -/
def IsNonSimplePosRoot (i : ι) : Prop :=
  b.IsPos i ∧ i ∉ b.support

/-- Definitional unfolding of `RootPairing.Base.IsNonSimplePosRoot`. -/
lemma isNonSimplePosRoot_def (i : ι) :
    b.IsNonSimplePosRoot i = (b.IsPos i ∧ i ∉ b.support) := (rfl)

/-- Characterization of a positive non-simple root as a positive root outside `b.support`. -/
@[simp, grind =]
theorem isNonSimplePosRoot_iff {i : ι} :
    b.IsNonSimplePosRoot i ↔ b.IsPos i ∧ i ∉ b.support := Iff.rfl

/-- Characterization of `b.IsNonSimplePosRoot` in terms of `TauCeti.posRoots`. -/
theorem isNonSimplePosRoot_iff_mem_posRoots {i : ι} :
    b.IsNonSimplePosRoot i ↔ i ∈ TauCeti.posRoots P b ∧ i ∉ b.support := by
  rw [isNonSimplePosRoot_iff, TauCeti.mem_posRoots]

variable {b} in
/-- Every positive non-simple root is positive. -/
theorem IsNonSimplePosRoot.isPos {i : ι} (h : b.IsNonSimplePosRoot i) : b.IsPos i := h.1

variable {b} in
/-- A positive non-simple root does not belong to `b.support`. -/
theorem IsNonSimplePosRoot.notMem_support {i : ι} (h : b.IsNonSimplePosRoot i) :
    i ∉ b.support := h.2

/-- A root is positive and non-simple if and only if its height relative to `b` is at least `2`. -/
theorem isNonSimplePosRoot_iff_two_le_height {i : ι} :
    b.IsNonSimplePosRoot i ↔ 2 ≤ b.height i := by
  classical
  constructor
  · rintro ⟨hi, hi_not⟩
    have hpos : 0 < b.height i := (b.isPos_iff).mp hi
    by_contra hlt
    have h1 : b.height i = 1 := by omega
    obtain ⟨f, _, hf⟩ :=
      TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b i).mpr hi)
    have hf' : P.root i = ∑ j ∈ b.support, (f j : ℤ) • P.root j := by
      simpa only [natCast_zsmul] using hf
    have hsum : ∑ j ∈ b.support, f j = 1 := by
      have hh := b.height_eq_sum hf'
      rw [h1] at hh
      exact_mod_cast hh.symm
    have hex : ∃ j ∈ b.support, f j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j ∈ b.support, f j = 0 := Finset.sum_eq_zero hnone
      omega
    obtain ⟨j, hj, hfj_ne⟩ := hex
    have hfj_le : f j ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    have hfj : f j = 1 := by omega
    have hrest : ∑ k ∈ b.support.erase j, f k = 0 := by
      have hsplit := Finset.add_sum_erase b.support f hj
      omega
    have hother : ∀ k ∈ b.support, k ≠ j → f k = 0 := fun k hk hkj ↦
      (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
    have hroot : P.root i = P.root j := by
      rw [hf, Finset.sum_eq_single j (fun k hk hkj ↦ by rw [hother k hk hkj, zero_smul])
        (fun h ↦ absurd hj h), hfj, one_smul]
    exact hi_not (P.root.injective hroot ▸ hj)
  · intro h2
    refine ⟨(b.isPos_iff).2 (by omega), fun hi ↦ ?_⟩
    have := b.height_one_of_mem_support hi
    omega

/-- The sum of two positive roots, when it is a root, is positive and non-simple. -/
theorem isNonSimplePosRoot_add {i j k : ι} (hi : b.IsPos i) (hj : b.IsPos j)
    (hk : P.root k = P.root i + P.root j) : b.IsNonSimplePosRoot k := by
  rw [b.isNonSimplePosRoot_iff_two_le_height, b.height_add hk]
  rw [b.isPos_iff] at hi hj
  omega

/-- Transport of positive non-simple roots along an equivalence of root pairings. -/
theorem isNonSimplePosRoot_map_iff {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] {P₂ : RootPairing ι₂ R M₂ N₂} (e : P.Equiv P₂) (i : ι) :
    (b.map e).IsNonSimplePosRoot (e.indexEquiv i) ↔ b.IsNonSimplePosRoot i := by
  classical
  have hpos : (b.map e).IsPos (e.indexEquiv i) ↔ b.IsPos i := by
    rw [← TauCeti.mem_posRoots P₂ (b.map e), ← TauCeti.mem_posRoots P b,
      TauCeti.posRoots_map P b e, e.indexEquiv.injective.mem_set_image]
  simp only [isNonSimplePosRoot_iff, hpos, b.support_map_eq, Finset.mem_image,
    e.indexEquiv.injective.eq_iff, exists_eq_right]

/-- In a finite reduced crystallographic root pairing whose flip is reduced, a root is positive
and non-simple for `b` if and only if it is positive and non-simple for `b.flip`. -/
theorem isNonSimplePosRoot_flip_iff [Finite ι] [IsDomain R] [P.IsCrystallographic]
    [P.IsReduced] [P.flip.IsReduced] (i : ι) :
    b.flip.IsNonSimplePosRoot i ↔ b.IsNonSimplePosRoot i := by
  simp only [isNonSimplePosRoot_iff, Base.isPos_flip_iff, Base.flip_support]

/-- In a reduced root pairing, any positive root `β ≠ δ` expanded as a nonnegative integer
combination of simple roots has a nonzero coefficient on some simple root `γ ≠ δ`. -/
theorem exists_mem_support_ne_of_posRoot_ne [P.IsReduced] {β δ : ι} (hβ : b.IsPos β)
    (hβδ : β ≠ δ) {f : ι → ℕ} (hf : P.root β = ∑ j ∈ b.support, f j • P.root j) :
    ∃ γ ∈ b.support, γ ≠ δ ∧ 0 < f γ := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : ∀ γ ∈ b.support, γ ≠ δ → f γ = 0 := fun γ hγ hγδ ↦
    Nat.eq_zero_of_le_zero (hnone γ hγ hγδ)
  by_cases hδ : δ ∈ b.support
  · have hroot : P.root β = (f δ : R) • P.root δ := by
      rw [hf, Finset.sum_eq_single δ (fun k hk hkδ ↦ by rw [hzero k hk hkδ, zero_smul])
        (fun h ↦ absurd hδ h), Nat.cast_smul_eq_nsmul]
    have hdep : ¬ LinearIndependent R ![P.root β, P.root δ] := by
      rw [LinearIndependent.pair_iff]
      intro hli
      have h0 := hli 1 (-(f δ : R)) (by rw [one_smul, neg_smul, hroot, add_neg_cancel])
      exact one_ne_zero h0.1
    rcases IsReduced.eq_or_eq_neg (P := P) β δ hdep with heq | heq
    · exact hβδ (P.root.injective heq)
    · have hneg : β = P.reflectionPerm δ δ := P.root.injective (by
        rw [heq, root_reflectionPerm, reflection_apply_self])
      have hnotpos : ¬ b.IsPos δ :=
        (TauCeti.mem_negRoots P b δ).mp
          ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b δ).mp (hneg ▸ hβ))
      exact hnotpos (b.isPos_of_mem_support hδ)
  · have hroot : P.root β = 0 := by
      rw [hf]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [hzero k hk (fun h ↦ hδ (h ▸ hk)), zero_smul]
    exact P.ne_zero β hroot

/-- In a reduced root pairing, a root expanded as a nonnegative integer combination of simple roots
is positive and non-simple if and only if at least two distinct simple roots occur with positive
coefficient. -/
theorem isNonSimplePosRoot_iff_exists_two_mem_support [P.IsReduced] {β : ι} {f : ι → ℕ}
    (hf : P.root β = ∑ j ∈ b.support, f j • P.root j) :
    b.IsNonSimplePosRoot β ↔
      ∃ γ₁ ∈ b.support, ∃ γ₂ ∈ b.support, γ₁ ≠ γ₂ ∧ 0 < f γ₁ ∧ 0 < f γ₂ := by
  classical
  constructor
  · rintro ⟨hβ, hβ_not⟩
    have hne0 : ∃ γ₁ ∈ b.support, 0 < f γ₁ := by
      by_contra hnone
      push Not at hnone
      refine P.ne_zero β ?_
      rw [hf]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [Nat.eq_zero_of_le_zero (hnone k hk), zero_smul]
    obtain ⟨γ₁, hγ₁, hfγ₁⟩ := hne0
    have hβγ₁ : β ≠ γ₁ := fun h ↦ hβ_not (h ▸ hγ₁)
    obtain ⟨γ₂, hγ₂, hγ₂₁, hfγ₂⟩ := b.exists_mem_support_ne_of_posRoot_ne hβ hβγ₁ hf
    exact ⟨γ₁, hγ₁, γ₂, hγ₂, hγ₂₁.symm, hfγ₁, hfγ₂⟩
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, hne, hf₁, hf₂⟩
    rw [b.isNonSimplePosRoot_iff_two_le_height]
    have hf' : P.root β = ∑ j ∈ b.support, (f j : ℤ) • P.root j := by
      simpa only [natCast_zsmul] using hf
    rw [b.height_eq_sum hf']
    have hsub : ({γ₁, γ₂} : Finset ι) ⊆ b.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : ∑ j ∈ ({γ₁, γ₂} : Finset ι), (f j : ℤ) ≤ ∑ j ∈ b.support, (f j : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Int.natCast_nonneg _
    rw [Finset.sum_pair hne] at hle
    omega

/-- Every positive root in a finite crystallographic root pairing pairs strictly positively with
some simple coroot: `∃ δ ∈ b.support, 0 < P.pairingIn ℤ β δ`. -/
theorem exists_mem_support_pairingIn_pos [Finite ι] [P.IsCrystallographic] {β : ι}
    (hβ : b.IsPos β) : ∃ δ ∈ b.support, 0 < P.pairingIn ℤ β δ := by
  obtain ⟨δ, hδ, hpos⟩ := hβ.exists_mem_support_pos_pairingIn
  exact ⟨δ, hδ, (P.zero_lt_pairingIn_iff' (S := ℤ)).mp hpos⟩

/-- Every positive root in a finite crystallographic root pairing over a strictly ordered ring
satisfies `0 < P.pairing β δ` for some simple root `δ ∈ b.support`. -/
theorem exists_mem_support_pairing_pos [Finite ι] [PartialOrder R]
    [IsStrictOrderedRing R] [P.IsCrystallographic] {β : ι} (hβ : b.IsPos β) :
    ∃ δ ∈ b.support, 0 < P.pairing β δ := by
  obtain ⟨δ, hδ, hpos⟩ := b.exists_mem_support_pairingIn_pos hβ
  refine ⟨δ, hδ, ?_⟩
  rw [← P.algebraMap_pairingIn ℤ β δ]
  simpa using (Int.cast_pos (R := R)).mpr hpos

/-- A simple root `δ ∈ b.support` and any other positive root `β ∈ Φ_+ \ {δ}` are linearly
independent in a reduced root pairing. -/
theorem linearIndependent_of_isPos_of_mem_support_ne [P.IsReduced] {δ β : ι} (hδ : δ ∈ b.support)
    (hβ : b.IsPos β) (hβδ : β ≠ δ) : LinearIndependent R ![P.root δ, P.root β] := by
  refine IsReduced.linearIndependent P hβδ.symm fun contra ↦ ?_
  have hneg : β = P.reflectionPerm δ δ := P.root.injective (by
    rw [root_reflectionPerm, reflection_apply_self, contra, neg_neg])
  have hnotpos : ¬ b.IsPos δ :=
    (TauCeti.mem_negRoots P b δ).mp
      ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b δ).mp (hneg ▸ hβ))
  exact hnotpos (b.isPos_of_mem_support hδ)

end NonSimpleBasic

end Base

/-! ### Rank-1 Root-String Weight Multisets -/

section RankOneString

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The rank-1 `δ`-string weight multiset of a weight `x ∈ M` with integer coroot pairing `m`:
* `{x - k • P.root δ | 0 ≤ k ≤ m}` when `0 ≤ m`,
* `{x + k • P.root δ | 1 ≤ k ≤ -m - 1}` when `m ≤ -2`,
* `0` (empty) when `m = -1`.

This records the formal character (with multiplicity) of the derived pushforward `R p_{δ*} O(x)`
along a rank-1 `ℙ¹`-fibration associated with the root `δ`. -/
def rankOneStringWeights (δ : ι) (x : M) (m : ℤ) : Multiset M :=
  if 0 ≤ m then
    (Multiset.range (m.toNat + 1)).map fun k ↦ x - k • P.root δ
  else if m ≤ -2 then
    (Multiset.Ico 1 (-m).toNat).map fun k ↦ x + k • P.root δ
  else
    0

/-- Definitional unfolding of `RootPairing.rankOneStringWeights`. -/
lemma rankOneStringWeights_def (δ : ι) (x : M) (m : ℤ) :
    P.rankOneStringWeights δ x m =
      if 0 ≤ m then
        (Multiset.range (m.toNat + 1)).map fun k ↦ x - k • P.root δ
      else if m ≤ -2 then
        (Multiset.Ico 1 (-m).toNat).map fun k ↦ x + k • P.root δ
      else
        0 := (rfl)

/-- Evaluation of `P.rankOneStringWeights` for a nonnegative integer pairing `0 ≤ m`. -/
theorem rankOneStringWeights_of_nonneg (δ : ι) (x : M) {m : ℤ} (hm : 0 ≤ m) :
    P.rankOneStringWeights δ x m =
      (Multiset.range (m.toNat + 1)).map fun k ↦ x - k • P.root δ := by
  rw [rankOneStringWeights_def]
  simp [hm]

/-- Evaluation of `P.rankOneStringWeights` for a pairing `m ≤ -2`. -/
theorem rankOneStringWeights_of_le_neg_two (δ : ι) (x : M) {m : ℤ} (hm : m ≤ -2) :
    P.rankOneStringWeights δ x m =
      (Multiset.Ico 1 (-m).toNat).map fun k ↦ x + k • P.root δ := by
  have hnot : ¬ (0 ≤ m) := by omega
  rw [rankOneStringWeights_def]
  simp [hnot, hm]

/-- At pairing `m = -1`, the rank-1 string weight multiset is empty. -/
@[simp, grind =]
theorem rankOneStringWeights_neg_one (δ : ι) (x : M) :
    P.rankOneStringWeights δ x (-1) = 0 := by
  rw [rankOneStringWeights_def]
  simp

/-- At pairing `m = 0`, the rank-1 string weight multiset is `{x}`. -/
@[simp, grind =]
theorem rankOneStringWeights_zero (δ : ι) (x : M) :
    P.rankOneStringWeights δ x 0 = {x} := by
  rw [rankOneStringWeights_of_nonneg P δ x le_rfl]
  simp

/-- At pairing `m = -2`, the rank-1 string weight multiset is `{x + P.root δ}`. -/
@[simp, grind =]
theorem rankOneStringWeights_neg_two (δ : ι) (x : M) :
    P.rankOneStringWeights δ x (-2) = {x + P.root δ} := by
  rw [rankOneStringWeights_of_le_neg_two P δ x le_rfl]
  have hico : Multiset.Ico 1 2 = {1} := by decide
  simp [hico]

/-- Membership in `P.rankOneStringWeights δ x m` when `0 ≤ m`. -/
theorem mem_rankOneStringWeights_of_nonneg {δ : ι} {x μ : M} {m : ℤ} (hm : 0 ≤ m) :
    μ ∈ P.rankOneStringWeights δ x m ↔ ∃ k : ℕ, (k : ℤ) ≤ m ∧ μ = x - k • P.root δ := by
  rw [rankOneStringWeights_of_nonneg P δ x hm, Multiset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Multiset.mem_range] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Multiset.mem_range.mpr (by omega), rfl⟩

/-- Membership in `P.rankOneStringWeights δ x m` when `m ≤ -2`. -/
theorem mem_rankOneStringWeights_of_le_neg_two {δ : ι} {x μ : M} {m : ℤ} (hm : m ≤ -2) :
    μ ∈ P.rankOneStringWeights δ x m ↔
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℤ) ≤ -m - 1 ∧ μ = x + k • P.root δ := by
  rw [rankOneStringWeights_of_le_neg_two P δ x hm, Multiset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Multiset.mem_Ico] at hk
    exact ⟨k, hk.1, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k, Multiset.mem_Ico.mpr ⟨hk1, by omega⟩, rfl⟩

/-- Every rank-1 string weight multiset has no duplicate elements over a characteristic-zero
domain. -/
theorem rankOneStringWeights_nodup [CharZero R] [IsDomain R] (δ : ι) (x : M) (m : ℤ) :
    (P.rankOneStringWeights δ x m).Nodup := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have hsmul_inj : Function.Injective fun k : ℕ ↦ k • P.root δ := fun a b hab ↦ by
    have hz : (a : ℤ) • P.root δ = (b : ℤ) • P.root δ := by simpa only [natCast_zsmul] using hab
    exact Nat.cast_injective (smul_left_injective ℤ (P.ne_zero δ) hz)
  rw [rankOneStringWeights_def]
  split_ifs with h1 h2
  · exact (Multiset.nodup_range _).map fun a b hab ↦
      hsmul_inj (sub_right_inj.mp hab)
  · exact Multiset.nodup_Ico.map fun a b hab ↦
      hsmul_inj (add_left_cancel hab)
  · exact Multiset.nodup_zero

end RankOneString

/-! ### Step Pushforward Weight Multisets and Iterated Word Induction -/

namespace Base

section StepWeightsBasic

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- The step pushforward weight multiset of `x ∈ M` along a simple root `δ : b.support`:
it evaluates `P.rankOneStringWeights δ x m` at the unique integer `m` with `P.coroot' δ x = (m : R)`
(and returns `0` if `P.coroot' δ x` is not an integer cast). -/
noncomputable def stepWeightMultiset (b : P.Base) (δ : b.support) (x : M) : Multiset M :=
  @dite _ (∃ m : ℤ, P.coroot' δ x = (m : R)) (Classical.propDecidable _)
    (fun h ↦ P.rankOneStringWeights δ x h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `RootPairing.Base.stepWeightMultiset`. -/
lemma stepWeightMultiset_def (b : P.Base) (δ : b.support) (x : M) :
    b.stepWeightMultiset δ x =
      @dite _ (∃ m : ℤ, P.coroot' δ x = (m : R)) (Classical.propDecidable _)
        (fun h ↦ P.rankOneStringWeights δ x h.choose) (fun _ ↦ 0) := (rfl)

/-- When `P.coroot' δ x` is not an integer cast, `b.stepWeightMultiset δ x` is empty. -/
theorem stepWeightMultiset_eq_zero_of_not_exists_int (b : P.Base) (δ : b.support) {x : M}
    (h : ¬ ∃ m : ℤ, P.coroot' δ x = (m : R)) :
    b.stepWeightMultiset δ x = 0 := by
  simp only [stepWeightMultiset_def, h, ↓reduceDIte]

/-- Iterated step pushforward weight multiset along a word `w : List b.support`, applying steps
from right to left (`w = δ :: w'` applies `δ` after `w'`). -/
noncomputable def iteratedStepWeights (b : P.Base) : List b.support → M → Multiset M
  | [], x => {x}
  | δ :: w, x => (b.iteratedStepWeights w x).bind (b.stepWeightMultiset δ)

/-- On the empty word, `b.iteratedStepWeights` returns `{x}`. -/
@[simp, grind =]
theorem iteratedStepWeights_nil (b : P.Base) (x : M) : b.iteratedStepWeights [] x = {x} := (rfl)

/-- On a cons word `δ :: w`, `b.iteratedStepWeights` binds `b.stepWeightMultiset δ` over
`b.iteratedStepWeights w x`. -/
@[simp, grind =]
theorem iteratedStepWeights_cons (b : P.Base) (δ : b.support) (w : List b.support) (x : M) :
    b.iteratedStepWeights (δ :: w) x =
      (b.iteratedStepWeights w x).bind (b.stepWeightMultiset δ) := (rfl)

/-- Concatenation of words corresponds to Kleisli composition of `b.iteratedStepWeights`. -/
theorem iteratedStepWeights_append (b : P.Base) (w₁ w₂ : List b.support) (x : M) :
    b.iteratedStepWeights (w₁ ++ w₂) x =
      (b.iteratedStepWeights w₂ x).bind (b.iteratedStepWeights w₁) := by
  induction w₁ with
  | nil =>
    rw [List.nil_append]
    simp only [iteratedStepWeights_nil]
    induction b.iteratedStepWeights w₂ x using Multiset.induction with
    | empty => simp
    | cons a s ih => rw [Multiset.cons_bind, Multiset.singleton_add, ← ih]
  | cons δ w₁ ih =>
    rw [List.cons_append, iteratedStepWeights_cons, ih]
    simp only [iteratedStepWeights_cons, Multiset.bind_assoc]

end StepWeightsBasic

section StepWeightsCharZero

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Evaluation of `b.stepWeightMultiset δ x` whenever `P.coroot' δ x` is the cast of an integer `m`.
-/
theorem stepWeightMultiset_eq_of_coroot'_eq (δ : b.support) {x : M} {m : ℤ}
    (hm : P.coroot' δ x = (m : R)) :
    b.stepWeightMultiset δ x = P.rankOneStringWeights δ x m := by
  have hex : ∃ n : ℤ, P.coroot' δ x = (n : R) := ⟨m, hm⟩
  simp only [stepWeightMultiset_def, hex, ↓reduceDIte]
  have hchoose : hex.choose = m := Int.cast_injective (hex.choose_spec.symm.trans hm)
  rw [hchoose]

/-- The step pushforward of the zero weight along any simple root is `{0}`. -/
@[simp, grind =]
theorem stepWeightMultiset_zero (δ : b.support) :
    b.stepWeightMultiset δ 0 = {0} := by
  rw [b.stepWeightMultiset_eq_of_coroot'_eq δ (m := 0) (by simp), P.rankOneStringWeights_zero]

/-- The step pushforward of a negated root `-P.root β` evaluates `rankOneStringWeights` at
`-P.pairingIn ℤ β δ`. -/
theorem stepWeightMultiset_neg_root [P.IsCrystallographic] (δ : b.support) (β : ι) :
    b.stepWeightMultiset δ (-P.root β) =
      P.rankOneStringWeights δ (-P.root β) (-P.pairingIn ℤ β δ) := by
  apply b.stepWeightMultiset_eq_of_coroot'_eq
  rw [map_neg, P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ β δ]
  simp

/-- The step pushforward of `-P.root δ` along the same simple root `δ` is `{0}`. -/
@[simp, grind =]
theorem stepWeightMultiset_neg_root_self [P.IsCrystallographic] (δ : b.support) :
    b.stepWeightMultiset δ (-P.root δ) = {0} := by
  rw [b.stepWeightMultiset_neg_root, P.pairingIn_same, P.rankOneStringWeights_neg_two]
  simp

/-- If `P.pairingIn ℤ β δ = 1`, the step pushforward of `-P.root β` along `δ` is empty. -/
theorem stepWeightMultiset_neg_root_eq_zero_of_pairingIn_eq_one [P.IsCrystallographic]
    (δ : b.support) {β : ι} (hβ : P.pairingIn ℤ β δ = 1) :
    b.stepWeightMultiset δ (-P.root β) = 0 := by
  rw [b.stepWeightMultiset_neg_root, hβ, P.rankOneStringWeights_neg_one]

/-- The iterated step pushforward of the zero weight along any word is `{0}`. -/
@[simp, grind =]
theorem iteratedStepWeights_zero (w : List b.support) :
    b.iteratedStepWeights w 0 = {0} := by
  induction w with
  | nil => rfl
  | cons δ w ih => simp [ih]

end StepWeightsCharZero

section KeyLemma

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)

/-- Any positive root `β ≠ δ` pairing with a simple root `δ ∈ b.support` by at least `2` must be
non-simple (`β ∈ Φ_{++}`). -/
theorem isNonSimplePosRoot_of_two_le_pairingIn {δ β : ι} (hδ : δ ∈ b.support)
    (hβ : b.IsPos β) (hβδ : β ≠ δ) (hpair : 2 ≤ P.pairingIn ℤ β δ) :
    b.IsNonSimplePosRoot β := by
  refine ⟨hβ, fun hβ_supp ↦ ?_⟩
  have := b.pairingIn_le_zero_of_ne hβδ hβ_supp hδ
  omega

variable [P.IsReduced]

/-- **Rank-1 `δ`-string in the nonpositive pairing regime**: for `δ ∈ b.support` and
`β ∈ Φ_+ \ {δ}`, every `k : ℕ` with `(k : ℤ) ≤ -P.pairingIn ℤ β δ` yields a positive root
`P.root β + k • P.root δ`, which is non-simple whenever `1 ≤ k` or `b.IsNonSimplePosRoot β`. -/
theorem root_add_nsmul_isNonSimplePosRoot_of_pairingIn_le_zero {δ β : ι} (hδ : δ ∈ b.support)
    (hβ : b.IsPos β) (hβδ : β ≠ δ) {k : ℕ} (hk : (k : ℤ) ≤ -P.pairingIn ℤ β δ) :
    ∃ γ : ι, P.root γ = P.root β + k • P.root δ ∧ b.IsPos γ ∧
      (1 ≤ k → b.IsNonSimplePosRoot γ) ∧ (b.IsNonSimplePosRoot β → b.IsNonSimplePosRoot γ) := by
  have hli := b.linearIndependent_of_isPos_of_mem_support_ne hδ hβ hβδ
  have hsub := P.chainTopCoeff_sub_chainBotCoeff hli
  have hk_top : k ≤ P.chainTopCoeff δ β := by omega
  obtain ⟨γ, hγ⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mpr hk_top
  have hγz : P.root γ = P.root β + (k : ℤ) • P.root δ := by
    simpa only [natCast_zsmul] using hγ
  have hγpos : b.IsPos γ := hβ.add_zsmul hβδ hδ hγz
  have hheight : b.height γ = b.height β + (k : ℤ) := by
    rw [b.height_add_zsmul hγz, b.height_one_of_mem_support hδ, smul_eq_mul, mul_one]
  refine ⟨γ, hγ, hγpos, fun hk1 ↦ ?_, fun hβns ↦ ?_⟩
  · rw [b.isNonSimplePosRoot_iff_two_le_height, hheight]
    rw [b.isPos_iff] at hβ
    omega
  · rw [b.isNonSimplePosRoot_iff_two_le_height] at hβns ⊢
    omega

/-- **Rank-1 `δ`-string in the positive pairing regime**: for `δ ∈ b.support` and `β ∈ Φ_+ \ {δ}`,
every `k : ℕ` with `(k : ℤ) ≤ P.pairingIn ℤ β δ - 1` yields a positive non-simple root
`P.root β - k • P.root δ`. -/
theorem root_sub_nsmul_isNonSimplePosRoot_of_two_le_pairingIn {δ β : ι} (hδ : δ ∈ b.support)
    (hβ : b.IsPos β) (hβδ : β ≠ δ) {k : ℕ} (hk : (k : ℤ) ≤ P.pairingIn ℤ β δ - 1) :
    ∃ γ : ι, P.root γ = P.root β - k • P.root δ ∧ b.IsNonSimplePosRoot γ := by
  have hli := b.linearIndependent_of_isPos_of_mem_support_ne hδ hβ hβδ
  have hsub := P.chainBotCoeff_sub_chainTopCoeff hli
  have hk_bot : k ≤ P.chainBotCoeff δ β := by omega
  have hk1_bot : k + 1 ≤ P.chainBotCoeff δ β := by omega
  obtain ⟨γ, hγ⟩ := (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).mpr hk_bot
  obtain ⟨γ', hγ'⟩ := (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).mpr hk1_bot
  have hγ'z : P.root γ' = P.root β + (-(k + 1 : ℤ)) • P.root δ := by
    rw [hγ', neg_smul, ← sub_eq_add_neg, ← Nat.cast_add_one, natCast_zsmul]
  have hγ'pos : b.IsPos γ' := hβ.add_zsmul hβδ hδ hγ'z
  have hγ_eq : P.root γ = P.root γ' + P.root δ := by
    rw [hγ, hγ', add_smul, one_smul]
    abel
  exact ⟨γ, hγ, b.isNonSimplePosRoot_add hγ'pos (b.isPos_of_mem_support hδ) hγ_eq⟩

/-- **Invariance of `-Φ_{++}` under a single step pushforward**: if `β` is a positive non-simple
root, every weight in `b.stepWeightMultiset δ (-P.root β)` is of the form `-P.root γ` for a
positive non-simple root `γ`. -/
theorem stepWeightMultiset_neg_root_isNonSimplePosRoot (δ : b.support) {β : ι}
    (hβ : b.IsNonSimplePosRoot β) {μ : M} (hμ : μ ∈ b.stepWeightMultiset δ (-P.root β)) :
    ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ := by
  have hβδ : β ≠ δ := fun h ↦ hβ.2 (h ▸ δ.2)
  rw [b.stepWeightMultiset_neg_root] at hμ
  set m : ℤ := -P.pairingIn ℤ β δ
  by_cases hm0 : 0 ≤ m
  · obtain ⟨k, hk, rfl⟩ := (P.mem_rankOneStringWeights_of_nonneg hm0).mp hμ
    obtain ⟨γ, hγ, -, -, hγns⟩ :=
      b.root_add_nsmul_isNonSimplePosRoot_of_pairingIn_le_zero δ.2 hβ.1 hβδ hk
    exact ⟨γ, hγns hβ, by rw [hγ, neg_add, sub_eq_add_neg]⟩
  · by_cases hm2 : m ≤ -2
    · obtain ⟨k, _, hk2, rfl⟩ := (P.mem_rankOneStringWeights_of_le_neg_two hm2).mp hμ
      obtain ⟨γ, hγ, hγns⟩ :=
        b.root_sub_nsmul_isNonSimplePosRoot_of_two_le_pairingIn δ.2 hβ.1 hβδ (k := k) (by omega)
      exact ⟨γ, hγns, by rw [hγ, neg_sub, sub_eq_add_neg, add_comm]⟩
    · have hm1 : m = -1 := by omega
      rw [hm1, P.rankOneStringWeights_neg_one] at hμ
      exact absurd hμ (Multiset.notMem_zero _)

private lemma multiset_range_succ_eq_cons_Ico (n : ℕ) :
    Multiset.range (n + 1) = 0 ::ₘ Multiset.Ico 1 (n + 1) := by
  refine (Multiset.Nodup.ext (Multiset.nodup_range _)
    (Multiset.nodup_cons.mpr ⟨by simp, Multiset.nodup_Ico⟩)).mpr fun a ↦ ?_
  simp only [Multiset.mem_range, Multiset.mem_cons, Multiset.mem_Ico]
  omega

/-- **Step pushforward of a distinct simple root**: for distinct simple roots `α ≠ δ`,
`b.stepWeightMultiset δ (-P.root α)` splits as `(-P.root α) ::ₘ S` where every weight in `S`
belongs to `-Φ_{++}`. -/
theorem stepWeightMultiset_neg_root_simple_ne {α δ : b.support} (hαδ : α ≠ δ) :
    ∃ S : Multiset M,
      (∀ μ ∈ S, ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ) ∧
        b.stepWeightMultiset δ (-P.root α) = (-P.root α) ::ₘ S := by
  have hne : (α : ι) ≠ (δ : ι) := fun h ↦ hαδ (Subtype.ext h)
  have hpair : P.pairingIn ℤ α δ ≤ 0 := b.pairingIn_le_zero_of_ne hne α.2 δ.2
  have hm : 0 ≤ -P.pairingIn ℤ α δ := by omega
  set n : ℕ := (-P.pairingIn ℤ α δ).toNat
  let S : Multiset M :=
    (Multiset.Ico 1 (n + 1)).map fun k ↦ -P.root α - k • P.root δ
  refine ⟨S, fun μ hμ ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hμ
    rw [Multiset.mem_Ico] at hk
    obtain ⟨γ, hγ, -, hγns, -⟩ :=
      b.root_add_nsmul_isNonSimplePosRoot_of_pairingIn_le_zero δ.2
        (b.isPos_of_mem_support α.2) hne (k := k) (by omega)
    exact ⟨γ, hγns hk.1, by rw [hγ, neg_add, sub_eq_add_neg]⟩
  · rw [b.stepWeightMultiset_neg_root, P.rankOneStringWeights_of_nonneg δ (-P.root α) hm,
      multiset_range_succ_eq_cons_Ico n, Multiset.map_cons, zero_smul, sub_zero]

/-- **Iterated word invariance of `-Φ_{++}`**: for any word `w : List b.support` and any positive
non-simple root `β`, every weight in `b.iteratedStepWeights w (-P.root β)` lies in `-Φ_{++}`. -/
theorem iteratedStepWeights_neg_root_of_isNonSimplePosRoot (w : List b.support) {β : ι}
    (hβ : b.IsNonSimplePosRoot β) {μ : M} (hμ : μ ∈ b.iteratedStepWeights w (-P.root β)) :
    ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ := by
  induction w generalizing μ with
  | nil =>
    rw [iteratedStepWeights_nil, Multiset.mem_singleton] at hμ
    exact ⟨β, hβ, hμ⟩
  | cons δ w ih =>
    rw [iteratedStepWeights_cons, Multiset.mem_bind] at hμ
    obtain ⟨ν, hν, hμν⟩ := hμ
    obtain ⟨γ, hγ, rfl⟩ := ih hν
    exact b.stepWeightMultiset_neg_root_isNonSimplePosRoot δ hγ hμν

/-- The zero weight never occurs in `b.iteratedStepWeights w (-P.root β)` for a positive
non-simple root `β`. -/
theorem zero_notMem_iteratedStepWeights_of_isNonSimplePosRoot (w : List b.support) {β : ι}
    (hβ : b.IsNonSimplePosRoot β) : (0 : M) ∉ b.iteratedStepWeights w (-P.root β) := by
  intro h0
  obtain ⟨γ, -, hγ⟩ := b.iteratedStepWeights_neg_root_of_isNonSimplePosRoot w hβ h0
  exact P.ne_zero γ (neg_eq_zero.mp hγ.symm)

private lemma bind_stepWeightMultiset_isNonSimplePosRoot (δ : b.support) {S : Multiset M}
    (hS : ∀ μ ∈ S, ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ) :
    ∀ μ ∈ S.bind (b.stepWeightMultiset δ), ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ := by
  intro μ hμ
  obtain ⟨ν, hν, hμν⟩ := Multiset.mem_bind.mp hμ
  obtain ⟨γ, hγ, rfl⟩ := hS ν hν
  exact b.stepWeightMultiset_neg_root_isNonSimplePosRoot δ hγ hμν

/-- **Iterated word induction for a simple root not occurring in `w`**: if `α ∉ w`, then
`b.iteratedStepWeights w (-P.root α)` splits as `(-P.root α) ::ₘ S` where every weight in `S`
belongs to `-Φ_{++}`. -/
theorem iteratedStepWeights_neg_root_simple_of_notMem {w : List b.support} {α : b.support}
    (hα : α ∉ w) :
    ∃ S : Multiset M,
      (∀ μ ∈ S, ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ) ∧
        b.iteratedStepWeights w (-P.root α) = (-P.root α) ::ₘ S := by
  induction w with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons δ w ih =>
    rw [List.mem_cons, not_or] at hα
    obtain ⟨S, hS, hEq⟩ := ih hα.2
    obtain ⟨R, hR, hstep⟩ := b.stepWeightMultiset_neg_root_simple_ne hα.1
    refine ⟨R + S.bind (b.stepWeightMultiset δ), fun μ hμ ↦ ?_, ?_⟩
    · rcases Multiset.mem_add.mp hμ with hμR | hμS
      · exact hR μ hμR
      · exact b.bind_stepWeightMultiset_isNonSimplePosRoot δ hS μ hμS
    · rw [iteratedStepWeights_cons, hEq, Multiset.cons_bind, hstep, Multiset.cons_add]

/-- **Iterated word induction for a simple root occurring in `w`**: if `α ∈ w`, then
`b.iteratedStepWeights w (-P.root α)` splits as `0 ::ₘ S` where every weight in `S` belongs to
`-Φ_{++}`. -/
theorem iteratedStepWeights_neg_root_simple_of_mem {w : List b.support} {α : b.support}
    (hα : α ∈ w) :
    ∃ S : Multiset M,
      (∀ μ ∈ S, ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ) ∧
        b.iteratedStepWeights w (-P.root α) = 0 ::ₘ S := by
  induction w with
  | nil => simp at hα
  | cons δ w ih =>
    rw [List.mem_cons] at hα
    by_cases hmem : α ∈ w
    · obtain ⟨S, hS, hEq⟩ := ih hmem
      refine ⟨S.bind (b.stepWeightMultiset δ),
        b.bind_stepWeightMultiset_isNonSimplePosRoot δ hS, ?_⟩
      rw [iteratedStepWeights_cons, hEq, Multiset.cons_bind, b.stepWeightMultiset_zero,
        Multiset.singleton_add]
    · have hδα : α = δ := hα.resolve_right hmem
      subst hδα
      obtain ⟨S, hS, hEq⟩ := b.iteratedStepWeights_neg_root_simple_of_notMem hmem
      refine ⟨S.bind (b.stepWeightMultiset α),
        b.bind_stepWeightMultiset_isNonSimplePosRoot α hS, ?_⟩
      rw [iteratedStepWeights_cons, hEq, Multiset.cons_bind, b.stepWeightMultiset_neg_root_self,
        Multiset.singleton_add]

/-- Exact multiplicity of `0` in `b.iteratedStepWeights w (-P.root α)` when `α ∈ w`, together with
`-Φ_{++}` containment of all other weights. -/
theorem count_zero_iteratedStepWeights_neg_root_simple_of_mem [DecidableEq M]
    {w : List b.support} {α : b.support} (hα : α ∈ w) :
    (b.iteratedStepWeights w (-P.root α)).count 0 = 1 ∧
      ∀ μ ∈ b.iteratedStepWeights w (-P.root α), μ ≠ 0 →
        ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ := by
  obtain ⟨S, hS, hEq⟩ := b.iteratedStepWeights_neg_root_simple_of_mem hα
  have h0S : (0 : M) ∉ S := fun h0 ↦ by
    obtain ⟨γ, -, hγ⟩ := hS 0 h0
    exact P.ne_zero γ (neg_eq_zero.mp hγ.symm)
  refine ⟨?_, fun μ hμ hμ0 ↦ ?_⟩
  · rw [hEq, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem h0S]
  · rw [hEq, Multiset.mem_cons] at hμ
    exact hS μ (hμ.resolve_left hμ0)

/-- Exact multiplicities of `-P.root α` and `0` in `b.iteratedStepWeights w (-P.root α)` when
`α ∉ w`, together with `-Φ_{++}` containment of all other weights. -/
theorem count_iteratedStepWeights_neg_root_simple_of_notMem [DecidableEq M]
    {w : List b.support} {α : b.support} (hα : α ∉ w) :
    (b.iteratedStepWeights w (-P.root α)).count (-P.root α) = 1 ∧
      (b.iteratedStepWeights w (-P.root α)).count 0 = 0 ∧
      ∀ μ ∈ b.iteratedStepWeights w (-P.root α), μ ≠ -P.root α →
        ∃ γ : ι, b.IsNonSimplePosRoot γ ∧ μ = -P.root γ := by
  obtain ⟨S, hS, hEq⟩ := b.iteratedStepWeights_neg_root_simple_of_notMem hα
  have hαS : -P.root α ∉ S := fun hmem ↦ by
    obtain ⟨γ, hγns, hγ⟩ := hS (-P.root α) hmem
    have hαγ : (α : ι) = γ := P.root.injective (neg_injective hγ)
    exact hγns.2 (hαγ ▸ α.2)
  have h0S : (0 : M) ∉ S := fun h0 ↦ by
    obtain ⟨γ, -, hγ⟩ := hS 0 h0
    exact P.ne_zero γ (neg_eq_zero.mp hγ.symm)
  have h0ne : (0 : M) ≠ -P.root α := fun h ↦ P.ne_zero α (neg_eq_zero.mp h.symm)
  refine ⟨?_, ?_, fun μ hμ hμα ↦ ?_⟩
  · rw [hEq, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hαS]
  · rw [hEq, Multiset.count_cons_of_ne h0ne, Multiset.count_eq_zero_of_notMem h0S]
  · rw [hEq, Multiset.mem_cons] at hμ
    exact hS μ (hμ.resolve_left hμα)

end KeyLemma

end Base

/-! ### Short-Root Divisibility and Chevalley Ideal Arithmetic -/

section ShortRootArithmetic

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic]

namespace InvariantForm

/-- **Toral divisibility**: if `β` has squared length `p` times that of `α` under an invariant
form `B`, then `p` divides the Cartan integer `P.pairingIn ℤ β α`. -/
theorem dvd_pairingIn_of_apply_root_self_eq_natCast_mul (B : P.InvariantForm) {p : ℕ}
    {α β : ι} (hlen : B.form (P.root β) (P.root β) = (p : R) * B.form (P.root α) (P.root α)) :
    (p : ℤ) ∣ P.pairingIn ℤ β α := by
  have hswap := B.pairing_mul_eq_pairing_mul_swap α β
  rw [hlen] at hswap
  have hcancel : P.pairing β α = P.pairing α β * (p : R) := by
    apply mul_right_cancel₀ (B.ne_zero α)
    linear_combination hswap
  have hint : P.pairingIn ℤ β α = P.pairingIn ℤ α β * (p : ℤ) := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    simpa only [P.algebraMap_pairingIn ℤ, map_mul, map_natCast] using hcancel
  exact ⟨P.pairingIn ℤ α β, by rw [hint, mul_comm]⟩

/-- **Short plus long cannot be long**: if `2 ≤ p`, `β` has squared length `p` times that of `α`,
and `γ = α + β` is a root, then `γ` cannot have the same squared length as `β`. -/
theorem apply_root_self_ne_of_root_eq_add_of_natCast_mul (B : P.InvariantForm) {p : ℕ}
    (hp : 2 ≤ p) {α β γ : ι} (hk : P.root γ = P.root α + P.root β)
    (hlen : B.form (P.root β) (P.root β) = (p : R) * B.form (P.root α) (P.root α)) :
    B.form (P.root γ) (P.root γ) ≠ B.form (P.root β) (P.root β) := by
  intro heq
  have hadd := B.form_root_add_root_self α β
  rw [← hk, heq] at hadd
  have hzero : (1 + P.pairing β α) * B.form (P.root α) (P.root α) = 0 := by
    linear_combination -hadd
  have hpba : P.pairing β α = -1 := by
    have h1 := (mul_eq_zero.mp hzero).resolve_right (B.ne_zero α)
    linear_combination h1
  have hpbaZ : P.pairingIn ℤ β α = -1 := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    simpa only [P.algebraMap_pairingIn ℤ, map_neg, map_one] using hpba
  have hdvd : (p : ℤ) ∣ -1 := hpbaZ ▸ B.dvd_pairingIn_of_apply_root_self_eq_natCast_mul hlen
  have hdvd1 : (p : ℤ) ∣ 1 := dvd_neg.mp hdvd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd1
  omega

/-- Under a two-length invariant form with ratio `p ≥ 2`, the sum of a short root and a long root
(when it is a root) is short. -/
theorem apply_root_self_eq_short_of_root_eq_add_of_long (B : P.InvariantForm) {p : ℕ}
    (hp : 2 ≤ p) {s : R}
    (htwo : ∀ k : ι, B.form (P.root k) (P.root k) = s ∨
      B.form (P.root k) (P.root k) = (p : R) * s)
    {α β γ : ι} (hα : B.form (P.root α) (P.root α) = s)
    (hβ : B.form (P.root β) (P.root β) = (p : R) * s) (hk : P.root γ = P.root α + P.root β) :
    B.form (P.root γ) (P.root γ) = s := by
  have hne := B.apply_root_self_ne_of_root_eq_add_of_natCast_mul hp hk (by rw [hα, hβ])
  rcases htwo γ with hγ | hγ
  · exact hγ
  · exact absurd (hγ.trans hβ.symm) hne

/-- Under a two-length invariant form with ratio `p ≥ 2`, if `α` is short and `γ = α + β` is long,
then `β` must also be short. -/
theorem apply_root_self_eq_short_of_root_eq_add_eq_long (B : P.InvariantForm) {p : ℕ}
    (hp : 2 ≤ p) {s : R}
    (htwo : ∀ k : ι, B.form (P.root k) (P.root k) = s ∨
      B.form (P.root k) (P.root k) = (p : R) * s)
    {α β γ : ι} (hα : B.form (P.root α) (P.root α) = s)
    (hγ : B.form (P.root γ) (P.root γ) = (p : R) * s) (hk : P.root γ = P.root α + P.root β) :
    B.form (P.root β) (P.root β) = s := by
  rcases htwo β with hβ | hβ
  · exact hβ
  · exfalso
    have hne := B.apply_root_self_ne_of_root_eq_add_of_natCast_mul hp hk (by rw [hα, hβ])
    exact hne (hγ.trans hβ.symm)

section FiniteReduced

variable [Finite ι] [P.IsReduced]

/-- Along a root sum `γ = α + β`, if `γ` has squared length `p` times that of `β`, then
`P.chainBotCoeff α β + 1 = p * P.chainTopCoeff α β`. -/
theorem chainBotCoeff_add_one_eq_mul_chainTopCoeff_of_apply_root_self_eq (B : P.InvariantForm)
    {p : ℕ} {α β γ : ι} (hk : P.root γ = P.root α + P.root β)
    (hlen : B.form (P.root γ) (P.root γ) = (p : R) * B.form (P.root β) (P.root β)) :
    P.chainBotCoeff α β + 1 = p * P.chainTopCoeff α β := by
  have hstr := B.chainTopCoeff_mul_apply_root_self_eq hk
  rw [hlen] at hstr
  have hR : ((P.chainBotCoeff α β + 1 : ℕ) : R) = ((p * P.chainTopCoeff α β : ℕ) : R) := by
    apply mul_right_cancel₀ (B.ne_zero β)
    push_cast at hstr ⊢
    linear_combination -hstr
  exact Nat.cast_injective hR

/-- **Short-root Chevalley ideal arithmetic**: under a two-length invariant form with ratio `p ≥ 2`,
if `α` is short and `γ = α + β` is long, then `β` is short, `P.chainTopCoeff α β = 1`,
`P.chainBotCoeff α β + 1 = p`, `p ∣ P.chainBotCoeff α β + 1`, and `p = 2 ∨ p = 3`. -/
theorem chainCoeff_eq_of_short_add_eq_long
    (B : P.InvariantForm) {p : ℕ} (hp : 2 ≤ p) {s : R}
    (htwo : ∀ k : ι, B.form (P.root k) (P.root k) = s ∨
      B.form (P.root k) (P.root k) = (p : R) * s)
    {α β γ : ι} (hα : B.form (P.root α) (P.root α) = s)
    (hγ : B.form (P.root γ) (P.root γ) = (p : R) * s) (hk : P.root γ = P.root α + P.root β) :
    B.form (P.root β) (P.root β) = s ∧
      P.chainTopCoeff α β = 1 ∧
      P.chainBotCoeff α β + 1 = p ∧
      p ∣ P.chainBotCoeff α β + 1 ∧
      (p = 2 ∨ p = 3) := by
  have hβ := B.apply_root_self_eq_short_of_root_eq_add_eq_long hp htwo hα hγ hk
  have hmul :=
    B.chainBotCoeff_add_one_eq_mul_chainTopCoeff_of_apply_root_self_eq hk (by rw [hβ, hγ])
  have htop_ge : 1 ≤ P.chainTopCoeff α β := P.one_le_chainTopCoeff_of_root_add_mem ⟨γ, hk⟩
  have hsum_le : P.chainBotCoeff α β + P.chainTopCoeff α β ≤ 3 :=
    P.chainBotCoeff_add_chainTopCoeff_le_three
  have htop_eq : P.chainTopCoeff α β = 1 := by nlinarith
  have hbot_eq : P.chainBotCoeff α β + 1 = p := by nlinarith
  refine ⟨hβ, htop_eq, hbot_eq, hbot_eq ▸ dvd_refl p, ?_⟩
  omega

/-- Under a two-length invariant form with ratio `p ≥ 2`, if `α` is short and `γ = α + β` is long,
then `p ∣ P.chainBotCoeff α β + 1`. -/
theorem dvd_chainBotCoeff_add_one_of_short_add_eq_long (B : P.InvariantForm) {p : ℕ}
    (hp : 2 ≤ p) {s : R}
    (htwo : ∀ k : ι, B.form (P.root k) (P.root k) = s ∨
      B.form (P.root k) (P.root k) = (p : R) * s)
    {α β γ : ι} (hα : B.form (P.root α) (P.root α) = s)
    (hγ : B.form (P.root γ) (P.root γ) = (p : R) * s) (hk : P.root γ = P.root α + P.root β) :
    p ∣ P.chainBotCoeff α β + 1 :=
  (B.chainCoeff_eq_of_short_add_eq_long hp htwo hα hγ hk).2.2.2.1

/-- In an irreducible finite reduced crystallographic root pairing, if `2 ≤ p`, `γ = α + β`, and
`B(γ, γ) = p * B(α, α)`, then `p ∣ P.chainBotCoeff α β + 1` (without needing an explicit two-length
hypothesis). -/
theorem dvd_chainBotCoeff_add_one_of_isIrreducible [P.IsIrreducible]
    (B : P.InvariantForm) {p : ℕ} (hp : 2 ≤ p) {α β γ : ι}
    (hk : P.root γ = P.root α + P.root β)
    (hlen : B.form (P.root γ) (P.root γ) = (p : R) * B.form (P.root α) (P.root α)) :
    p ∣ P.chainBotCoeff α β + 1 := by
  have hne : B.form (P.root α) (P.root α) ≠ B.form (P.root γ) (P.root γ) := by
    intro heq
    have h1 : ((p : R) - 1) * B.form (P.root α) (P.root α) = 0 := by linear_combination -hlen - heq
    have hp1 : (p : R) = ((1 : ℕ) : R) := by
      simpa only [Nat.cast_one] using
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (B.ne_zero α))
    have : p = 1 := Nat.cast_injective hp1
    omega
  have htwo : ∀ k : ι, B.form (P.root k) (P.root k) = B.form (P.root α) (P.root α) ∨
      B.form (P.root k) (P.root k) = (p : R) * B.form (P.root α) (P.root α) := fun k ↦ by
    simpa only [hlen] using B.apply_eq_or_of_apply_ne hne k
  exact B.dvd_chainBotCoeff_add_one_of_short_add_eq_long hp htwo rfl hlen hk

/-- **Two-step string between equal-length roots**: if `α` and `β` have equal squared length
under `B` with `α ≠ β` and `P.root α ≠ -P.root β`, and `γ = β + 2 • α` is a root, then
`P.pairingIn ℤ β α = -1`, `P.chainBotCoeff α β = 1`, `P.chainTopCoeff α β = 2`, and
`B(γ, γ) = 3 * B(α, α)`. In particular, `γ` is strictly longer than `α` (`G₂` type) and
`3 ∣ (P.chainBotCoeff α β + 1).ascFactorial 2`. -/
theorem root_add_two_smul_of_length_eq (B : P.InvariantForm)
    {α β γ : ι} (hlen : B.form (P.root α) (P.root α) = B.form (P.root β) (P.root β))
    (hne : α ≠ β) (hneg : P.root α ≠ -P.root β) (hγ : P.root γ = P.root β + 2 • P.root α) :
    P.pairingIn ℤ β α = -1 ∧
      P.chainBotCoeff α β = 1 ∧
      P.chainTopCoeff α β = 2 ∧
      B.form (P.root γ) (P.root γ) = 3 * B.form (P.root α) (P.root α) ∧
      3 ∣ (P.chainBotCoeff α β + 1).ascFactorial 2 := by
  have hli : LinearIndependent R ![P.root α, P.root β] :=
    IsReduced.linearIndependent P hne hneg
  have htop_ge : 2 ≤ P.chainTopCoeff α β :=
    (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mp ⟨γ, hγ⟩
  have hsum_le : P.chainBotCoeff α β + P.chainTopCoeff α β ≤ 3 :=
    P.chainBotCoeff_add_chainTopCoeff_le_three
  have hdiff := P.chainBotCoeff_sub_chainTopCoeff hli
  have hpair_mem := P.pairingIn_pairingIn_mem_set_of_length_eq_of_ne hlen hne hneg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair_mem
  have hpair : P.pairingIn ℤ β α = -1 := by omega
  have hbot : P.chainBotCoeff α β = 1 := by omega
  have htop : P.chainTopCoeff α β = 2 := by omega
  have hpairR : P.pairing β α = -1 := by
    rw [← P.algebraMap_pairingIn ℤ, hpair]
    simp
  have hcross := B.two_mul_apply_root_root β α
  rw [hpairR] at hcross
  have hsymm : B.form (P.root α) (P.root β) = B.form (P.root β) (P.root α) := by
    simpa only [RingHom.id_apply] using B.symm.eq (P.root α) (P.root β)
  have hγ_len : B.form (P.root γ) (P.root γ) = 3 * B.form (P.root α) (P.root α) := by
    rw [hγ, two_nsmul]
    simp only [map_add, LinearMap.add_apply]
    linear_combination -hlen + 2 * hcross + 2 * hsymm
  refine ⟨hpair, hbot, htop, hγ_len, ?_⟩
  rw [hbot]
  decide

/-- Under a two-length invariant form with ratio `2` (`B_n, C_n, F_4`), for two equal-length roots
`α ≠ ±β`, `P.root β + 2 • P.root α` is never a root (and `P.chainTopCoeff α β ≤ 1`). -/
theorem root_add_two_smul_notMem_range_of_two_lengths_two (B : P.InvariantForm)
    {s : R}
    (htwo : ∀ k : ι, B.form (P.root k) (P.root k) = s ∨ B.form (P.root k) (P.root k) = 2 * s)
    {α β : ι} (hα : B.form (P.root α) (P.root α) = s)
    (hβ : B.form (P.root β) (P.root β) = s) (hne : α ≠ β) (hneg : P.root α ≠ -P.root β) :
    P.root β + 2 • P.root α ∉ Set.range P.root := by
  rintro ⟨γ, hγ⟩
  have hlen3 :=
    (B.root_add_two_smul_of_length_eq (hα.trans hβ.symm) hne hneg hγ).2.2.2.1
  rw [hα] at hlen3
  have hs0 : s ≠ 0 := hα ▸ B.ne_zero α
  rcases htwo γ with hγs | hγ2s
  · have : (2 : R) * s = 0 := by linear_combination hγs - hlen3
    have h2 : (2 : R) = 0 := (mul_eq_zero.mp this).resolve_right hs0
    exact (two_ne_zero : (2 : R) ≠ 0) h2
  · have : s = 0 := by linear_combination hγ2s - hlen3
    exact hs0 this

end FiniteReduced

end InvariantForm

/-- For every `p : ℕ` and every pair of roots `α, β`, `p!` divides the `p`-fold Chevalley
root-string product `(P.chainBotCoeff α β + 1).ascFactorial p`. In particular, when `1 ≤ p`,
`p ∣ (P.chainBotCoeff α β + 1).ascFactorial p`. -/
theorem factorial_dvd_ascFactorial_chainBotCoeff_add_one [Finite ι] (α β : ι) (p : ℕ) :
    p.factorial ∣ (P.chainBotCoeff α β + 1).ascFactorial p :=
  ⟨(P.chainBotCoeff α β + p).choose p,
    Nat.ascFactorial_eq_factorial_mul_choose (P.chainBotCoeff α β) p⟩

end ShortRootArithmetic

end RootPairing

/-! ### Chevalley System Divisibility Bridge -/

namespace TauCeti.IsChevalleySystem

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {K : Type*} {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- **Short-root Chevalley structure-constant divisibility**: in a Chevalley system for a splitting
Cartan subalgebra `H`, under a two-length invariant form `TauCeti.invForm` with ratio `p ≥ 2`,
whenever `α` is short and `γ = α + β` is long, `p` divides the integer Chevalley structure constant
`hx.intStructureConstant α β γ hγ hαβ`. -/
theorem dvd_intStructureConstant_of_short_add_eq_long
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)
    {p : ℕ} (hp : 2 ≤ p) {s : K}
    (htwo : ∀ δ : H.root, invForm (δ.1 : Module.Dual K H) (δ.1 : Module.Dual K H) = s ∨
      invForm (δ.1 : Module.Dual K H) (δ.1 : Module.Dual K H) = (p : K) * s)
    (α β γ : Weight K H L) (hα : α.IsNonZero) (hβ : β.IsNonZero) (hγ : γ.IsNonZero)
    (hαβ : (γ : H → K) = (α : H → K) + β)
    (hαs : invForm (α : Module.Dual K H) (α : Module.Dual K H) = s)
    (hγl : invForm (γ : Module.Dual K H) (γ : Module.Dual K H) = (p : K) * s) :
    (p : ℤ) ∣ hx.intStructureConstant α β γ hγ hαβ := by
  let ia : H.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
  let ib : H.root := ⟨β, by simpa [LieSubalgebra.root] using hβ⟩
  let ic : H.root := ⟨γ, by simpa [LieSubalgebra.root] using hγ⟩
  have hk : (rootSystem H).root ic = (rootSystem H).root ia + (rootSystem H).root ib := by
    ext h
    exact congrFun hαβ h
  have htwo' : ∀ k : H.root,
      (rootInvariantForm (H := H)).form ((rootSystem H).root k) ((rootSystem H).root k) = s ∨
      (rootInvariantForm (H := H)).form ((rootSystem H).root k) ((rootSystem H).root k) =
        (p : K) * s := fun k ↦ by
    rw [rootInvariantForm_form, rootSystem_root_apply]
    exact htwo k
  have hαs' :
      (rootInvariantForm (H := H)).form ((rootSystem H).root ia) ((rootSystem H).root ia) = s := by
    rw [rootInvariantForm_form, rootSystem_root_apply]
    exact hαs
  have hγl' :
      (rootInvariantForm (H := H)).form ((rootSystem H).root ic) ((rootSystem H).root ic) =
        (p : K) * s := by
    rw [rootInvariantForm_form, rootSystem_root_apply]
    exact hγl
  have hdvd : p ∣ (rootSystem H).chainBotCoeff ia ib + 1 :=
    (rootInvariantForm (H := H)).dvd_chainBotCoeff_add_one_of_short_add_eq_long
      hp htwo' hαs' hγl' hk
  have hli0 : LinearIndependent K ![(rootSystem H).root ia, (rootSystem H).root ib] :=
    (rootSystem H).linearIndependent_of_add_mem_range_root' ⟨ic, hk⟩
  have hli : LinearIndependent K ![(α : Module.Dual K H), (β : Module.Dual K H)] := by
    rwa [rootSystem_root_apply, rootSystem_root_apply] at hli0
  have hbot_eq : (rootSystem H).chainBotCoeff ia ib = chainBotCoeff α β :=
    (rootSystem_chainCoeffs_eq (H := H) hli).2
  rw [hbot_eq] at hdvd
  have hdvdZ : (p : ℤ) ∣ ((chainBotCoeff α β + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hdvd
  rcases hx.intStructureConstant_eq_natCast_or_eq_neg_natCast α β γ hα hβ hγ hαβ with hN | hN
  · rw [hN]
    exact hdvdZ
  · rw [hN]
    exact dvd_neg.mpr hdvdZ

end TauCeti.IsChevalleySystem

/-! ### Domain-Authentic `A₂`, `B₂`, and `G₂` Witnesses -/

namespace TauCeti.DynkinType

/-- In the rational `A₂` root system, there exists a positive non-simple root (`α₀ + α₁`). -/
theorem exists_isNonSimplePosRoot_A_two :
    ∃ k : Fin (A 2).numRoots, ((A 2).rationalBase (by decide)).IsNonSimplePosRoot k := by
  have ht : (A 2).Valid := by decide
  let P := (A 2).rationalRootSystem ht
  let b := (A 2).rationalBase ht
  let e := (A 2).simpleSupportEquiv ht
  let i0 : Fin (A 2).rank := ⟨0, by decide⟩
  let i1 : Fin (A 2).rank := ⟨1, by decide⟩
  have h01 : P.pairingIn ℤ (e i1) (e i0) = -1 := by
    have hc : b.cartanMatrix (e i1) (e i0) = (A 2).cartanMatrix i1 i0 :=
      cartanMatrix_rationalBase (A 2) ht i1 i0
    have hval : (A 2).cartanMatrix i1 i0 = -1 := by
      rw [cartanMatrix_A]
      decide
    rw [hval, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def] at hc
    exact hc
  have hmem : P.root (e i1) + P.root (e i0) ∈ Set.range P.root :=
    P.root_add_root_mem_of_pairingIn_neg (by omega)
      (b.root_ne_neg_of_ne (e i1).2 (e i0).2 (fun h ↦ by
        have := e.injective (Subtype.ext h); exact absurd this (by decide)))
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, b.isNonSimplePosRoot_add (b.isPos_of_mem_support (e i1).2)
    (b.isPos_of_mem_support (e i0).2) hk⟩

/-- Every simple root of the rational `A₂` root system fails `IsNonSimplePosRoot`. -/
theorem not_isNonSimplePosRoot_simple_A_two (k : Fin (A 2).rank) :
    ¬ ((A 2).rationalBase (by decide)).IsNonSimplePosRoot
        (((A 2).simpleSupportEquiv (by decide) k) : Fin (A 2).numRoots) := by
  have ht : (A 2).Valid := by decide
  rw [RootPairing.Base.isNonSimplePosRoot_iff]
  exact fun h ↦ h.2 ((A 2).simpleSupportEquiv ht k).2

/-- In the rational `A₂` root system, iterating the step pushforward on `-α₀` along `[α₁]` retains
`-α₀` with multiplicity `1` and zero multiplicity of `0`, while iterating along `[α₀, α₁]`
produces `0` with multiplicity `1` plus weights in `-Φ_{++}`. -/
theorem iteratedStepWeights_A_two_witness :
    let ht : (A 2).Valid := by decide
    let P := (A 2).rationalRootSystem ht
    let b := (A 2).rationalBase ht
    let e := (A 2).simpleSupportEquiv ht
    let i0 : Fin (A 2).rank := ⟨0, by decide⟩
    let i1 : Fin (A 2).rank := ⟨1, by decide⟩
    (b.iteratedStepWeights [e i1] (-P.root (e i0))).count (-P.root (e i0)) = 1 ∧
      (b.iteratedStepWeights [e i1] (-P.root (e i0))).count 0 = 0 ∧
      (b.iteratedStepWeights [e i0, e i1] (-P.root (e i0))).count 0 = 1 := by
  have ht : (A 2).Valid := by decide
  let P := (A 2).rationalRootSystem ht
  let b := (A 2).rationalBase ht
  let e := (A 2).simpleSupportEquiv ht
  let i0 : Fin (A 2).rank := ⟨0, by decide⟩
  let i1 : Fin (A 2).rank := ⟨1, by decide⟩
  have hne : e i0 ≠ e i1 := fun h ↦ absurd (e.injective h) (by decide)
  have hnotMem : e i0 ∉ ([e i1] : List b.support) := by
    intro h
    rw [List.mem_singleton] at h
    exact hne h
  have hmem : e i0 ∈ ([e i0, e i1] : List b.support) := List.mem_cons_self
  have h1 := b.count_iteratedStepWeights_neg_root_simple_of_notMem hnotMem
  have h2 := b.count_zero_iteratedStepWeights_neg_root_simple_of_mem hmem
  exact ⟨h1.1, h1.2.1, h2.1⟩

/-- In the pinned `B₂` root datum, the short roots `α₁` (`b2Index 1`) and `α₀ + α₁` (`b2Index 2`)
sum to the long root `α₀ + 2α₁` (`b2Index 3`), and `2 ∣ chainBotCoeff (b2Index 1) (b2Index 2) + 1`.
-/
theorem dvd_chainBotCoeff_add_one_B_two :
    (typeBSimplyConnectedRootDatum 2).root (b2Index 3) =
        (typeBSimplyConnectedRootDatum 2).root (b2Index 1) +
          (typeBSimplyConnectedRootDatum 2).root (b2Index 2) ∧
      2 ∣ (typeBSimplyConnectedRootDatum 2).chainBotCoeff (b2Index 1) (b2Index 2) + 1 := by
  let P := typeBSimplyConnectedRootDatum 2
  have hadd : P.root (b2Index 3) = P.root (b2Index 1) + P.root (b2Index 2) := by
    rw [root_b2Index, root_b2Index, root_b2Index]
    decide
  have hsub : P.root (b2Index 2) - P.root (b2Index 1) ∈ Set.range P.root := by
    refine ⟨b2Index 0, ?_⟩
    rw [root_b2Index, root_b2Index, root_b2Index]
    decide
  have htwo : P.root (b2Index 2) - 2 • P.root (b2Index 1) ∉ Set.range P.root := by
    rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := b2Index_bijective.surjective k
    rw [root_b2Index, root_b2Index, root_b2Index] at hk
    revert j
    decide
  have hli := P.linearIndependent_of_add_mem_range_root' ⟨b2Index 3, hadd⟩
  have hge : 1 ≤ P.chainBotCoeff (b2Index 1) (b2Index 2) :=
    (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli (n := 1)).mp (by simpa using hsub)
  have hlt : ¬ (2 ≤ P.chainBotCoeff (b2Index 1) (b2Index 2)) :=
    mt (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli (n := 2)).mpr htwo
  have hbot : P.chainBotCoeff (b2Index 1) (b2Index 2) = 1 := by omega
  exact ⟨hadd, by rw [hbot]⟩

/-- In the pinned `B₂` root datum, adding twice the short root `α₁` (`b2Index 1`) to the short root
`α₀ + α₁` (`b2Index 2`) does not yield a root. -/
theorem root_add_two_smul_notMem_range_B_two :
    (typeBSimplyConnectedRootDatum 2).root (b2Index 2) +
        2 • (typeBSimplyConnectedRootDatum 2).root (b2Index 1) ∉
      Set.range (typeBSimplyConnectedRootDatum 2).root := by
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl⟩ := b2Index_bijective.surjective k
  rw [root_b2Index, root_b2Index, root_b2Index] at hk
  revert j
  decide

/-- In the pinned `G₂` root datum, the short roots `α₁` (index `0`) and `2α₁ + α₂` (index `3`) sum
to the long root `3α₁ + α₂` (index `4`), and `3 ∣ chainBotCoeff 0 3 + 1`. -/
theorem dvd_chainBotCoeff_add_one_G_two :
    g2SimplyConnectedRootDatum.root 4 =
        g2SimplyConnectedRootDatum.root 0 + g2SimplyConnectedRootDatum.root 3 ∧
      3 ∣ g2SimplyConnectedRootDatum.chainBotCoeff 0 3 + 1 := by
  have hadd : g2SimplyConnectedRootDatum.root 4 =
      g2SimplyConnectedRootDatum.root 0 + g2SimplyConnectedRootDatum.root 3 := by
    simp only [g2SimplyConnectedRootDatum_root, g2Root_apply]
    decide
  have hbot : g2SimplyConnectedRootDatum.chainBotCoeff 0 3 = 2 :=
    g2_chainBotCoeff_eq_two_of_short_add_short_eq_long 0 3 4
      (by rw [g2Length_apply]; decide) (by rw [g2Length_apply]; decide) (by rw [hadd, add_comm])
  exact ⟨hadd, by rw [hbot]⟩

/-- In the pinned `G₂` root datum, the short roots `α₁` (index `0`) and `α₁ + α₂` (index `2`)
satisfy `(α₁ + α₂) + 2 • α₁ = 3α₁ + α₂` (index `4`, which is long!), with `chainBotCoeff 0 2 = 1`,
`chainTopCoeff 0 2 = 2`, and `3 ∣ (chainBotCoeff 0 2 + 1).ascFactorial 2`. -/
theorem two_step_short_to_long_G_two :
    g2SimplyConnectedRootDatum.root 4 =
        g2SimplyConnectedRootDatum.root 2 + 2 • g2SimplyConnectedRootDatum.root 0 ∧
      g2Length 0 = 1 ∧ g2Length 2 = 1 ∧ g2Length 4 = 3 ∧
      g2SimplyConnectedRootDatum.chainBotCoeff 0 2 = 1 ∧
      3 ∣ (g2SimplyConnectedRootDatum.chainBotCoeff 0 2 + 1).ascFactorial 2 := by
  have hadd : g2SimplyConnectedRootDatum.root 4 =
      g2SimplyConnectedRootDatum.root 2 + 2 • g2SimplyConnectedRootDatum.root 0 := by
    simp only [g2SimplyConnectedRootDatum_root, g2Root_apply]
    decide
  have hbot : g2SimplyConnectedRootDatum.chainBotCoeff 0 2 = 1 :=
    g2_chainBotCoeff_eq_one_of_short_add_short_eq_short 0 2 3
      (by rw [g2Length_apply]; decide) (by rw [g2Length_apply]; decide)
      (by rw [g2Length_apply]; decide)
      (by simp only [g2SimplyConnectedRootDatum_root, g2Root_apply]; decide)
  refine ⟨hadd, by rw [g2Length_apply]; decide, by rw [g2Length_apply]; decide,
    by rw [g2Length_apply]; decide, hbot, ?_⟩
  rw [hbot]
  decide

/-- Sharpness of the `p`-fold vs `2`-fold bracket power in `G₂` (characteristic `3`): for the short
root `α₁` (index `0`) and long root `α₂` (index `1`), the `α₁`-string through `α₂` has
`chainBotCoeff 0 1 = 0` and `chainTopCoeff 0 1 = 3`, so `3` does **not** divide the `2`-fold
ascending factorial `(0 + 1).ascFactorial 2 = 2` (matching `(ad e_{α₁})^2 (e_{α₂}) ≠ 0` in
characteristic `3`), while `3` divides `(0 + 1).ascFactorial 3 = 6`. -/
theorem not_three_dvd_ascFactorial_two_G_two :
    g2SimplyConnectedRootDatum.chainBotCoeff 0 1 = 0 ∧
      g2SimplyConnectedRootDatum.chainTopCoeff 0 1 = 3 ∧
      ¬ (3 ∣ (g2SimplyConnectedRootDatum.chainBotCoeff 0 1 + 1).ascFactorial 2) ∧
      3 ∣ (g2SimplyConnectedRootDatum.chainBotCoeff 0 1 + 1).ascFactorial 3 := by
  have hadd : g2SimplyConnectedRootDatum.root 0 + g2SimplyConnectedRootDatum.root 1 ∈
      Set.range g2SimplyConnectedRootDatum.root := by
    refine ⟨2, ?_⟩
    simp only [g2SimplyConnectedRootDatum_root, g2Root_apply]
    decide
  obtain ⟨hbot, htop⟩ := g2_chainBotCoeff_eq_zero_and_chainTopCoeff_eq_three_of_short_long 0 1
    (by rw [g2Length_apply]; decide) (by rw [g2Length_apply]; decide) hadd
  refine ⟨hbot, htop, ?_, ?_⟩ <;> rw [hbot] <;> decide

end TauCeti.DynkinType
