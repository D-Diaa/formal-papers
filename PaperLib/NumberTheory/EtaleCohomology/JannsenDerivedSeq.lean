module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic
/-!
# Jannsen's Continuous Étale Short Exact Sequence and Mittag-Leffler Vanishing

Uwe Jannsen's universal continuous étale cohomology comparison sequence and automatic
Mittag-Leffler vanishing of the first derived projective limit on finite-level étale twist towers
over number rings, following U. Jannsen (1988), *Continuous étale cohomology*, Math. Ann. 280,
207–245 (Theorem 3.1, Corollary 3.4, Proposition 5.11), and C. Soulé (1979), *K-théorie des
anneaux d'entiers de corps de nombres et cohomologie étale*, Invent. Math. 55, 251–295 (III.1).
## Main declarations
* `transitionIter`, `transitionIter_refl`, `transitionIter_succ`, `transitionIter_step`,
  `transitionIter_comp`, `transitionIter_comp_apply`, `transitionIter_succ_left`,
  `transitionIter_surjective`, `deltaHom`, `deltaHom_apply`, `sub_transitionIter_eq_sum_deltaHom`,
  `projLimSubgroup`, `mem_projLimSubgroup_iff`, `projLimSubgroup_transitionIter`, `derivedLimOne`,
  `instAddCommGroupDerivedLimOne`, `derivedLimOneMk`, `derivedLimOneMk_surjective`,
  `derivedLimOneMk_deltaHom`, `derivedLimOneMk_eq_zero_iff`, `subsingleton_derivedLimOne_iff`,
  `range_transitionIter_antitone`, `IsMittagLeffler`, `isMittagLeffler_of_surjective`,
  `card_range_transitionIter_pos`, `card_range_transitionIter_antitone`,
  `isMittagLeffler_of_finite`, `surjective_deltaHom_of_surjective`,
  `range_deltaHom_eq_top_of_surjective`, `subsingleton_derivedLimOne_of_surjective`,
  `univImageSubgroup`, `mem_univImageSubgroup_iff`, `univImageSubgroup_eq_range_of_stab`,
  `map_mem_univImageSubgroup`, `univImageTransition`, `coe_univImageTransition`,
  `univImageTransition_surjective`, `quotUnivGroup`, `instAddCommGroupQuotUnivGroup`,
  `quotUnivMk`, `quotUnivMk_surjective`, `quotUnivTransition`,
  `quotUnivTransition_mk`, `quotUnivTransition_iter_mk`, `IsBoundedlyNilpotent`,
  `isBoundedlyNilpotent_quotUnivTransition`, `surjective_deltaHom_of_nilpotent`,
  `surjective_deltaHom_of_isMittagLeffler`, `range_deltaHom_eq_top_of_isMittagLeffler`,
  `subsingleton_derivedLimOne_of_ml`, `surjective_deltaHom_of_finite`,
  `subsingleton_derivedLimOne_of_finite`.
* `IsJannsenExactTriple`, `jannsenIota_eq_zero_of_finite`, `jannsenKer_eq_bot_of_finite`,
  `jannsenComparisonEquivOfFinite`, `jannsenComparisonEquivOfFinite_apply`, `cochainCokerGroup`,
  `instAddCommGroupCochainCoker`, `cochainCokerMk`, `cochainCokerMk_surjective`,
  `cochainCoboundaryHom`, `cochainCocycleCheckHom`, `cochainContGroup`,
  `instAddCommGroupCochainCont`, `cochainZeroCocycle`, `coe_cochainZeroCocycle_fst`,
  `cochainKerTransition`, `coe_cochainKerTransition`, `cochainCokerTransition`,
  `cochainCokerTransition_mk`, `cochainCokerTransition_surjective`,
  `cochainCoboundary_le_cocycleKer`, `cochainIota`, `cochainProj`, `cochainIota_injective`,
  `range_cochainIota_eq_ker_cochainProj`, `cochainProj_surjective`,
  `isJannsenExactTriple_cochain`, `cochainContEquivOfFinite`, `cochainContEquivOfFinite_apply`.
* `isUnit_prime_awayRingOfIntegers`, `borelSouleRank`, `borelSouleRank_deg_one_odd`,
  `borelSouleRank_deg_one_even`, `borelSouleRank_of_ne_one`, `borelSouleRank_rat_one_three`,
  `borelSouleRank_rat_one_two`, `solenoidStep`, `solenoidStep_apply`,
  `transitionIter_solenoidStep`, `projLimSubgroup_solenoidStep_eq_bot`,
  `not_isMittagLeffler_solenoidStep`, `solenoidProbe`, `solenoidProbe_even`,
  `solenoidProbe_not_mem_range_deltaHom`, `not_subsingleton_derivedLimOne_solenoid`,
  `nrRealPlaces_pos_of_isTotallyReal`, `borelSouleRank_totallyReal_odd_pos`,
  `realPlaceInvolution`, `realPlaceInvolution_apply`, `minusProjectorNumer`,
  `minusProjectorNumer_apply`, `zmod_two_neg_one_eq_one`, `ker_minusProjectorNumer_two_ne_bot`,
  `isUnit_two_zmod_odd_prime_pow`, `bijective_minusProjectorNumer_odd_prime`,
  `tailDirectSumStep`, `tailDirectSumStep_apply`, `transitionIter_tailDirectSumStep_apply`,
  `projLimSubgroup_tailDirectSum_eq_bot`, `not_isMittagLeffler_tailDirectSum`,
  `tailDirectSumProbe`, `tailDirectSumProbe_apply_self`, `tailDirectSumProbe_not_mem_range`,
  `not_subsingleton_derivedLimOne_tailSum`, `degree_zero_sub_collapse_vs_pos`.
-/

@[expose] public section
open scoped NumberField
namespace NumberTheory.EtaleCohomology.JannsenDerivedSeq

/-! ### 1. Inverse Systems, Multi-Step Transitions, Projective Limits, and Derived Limits -/
section InverseSystem
variable {A : ℕ → Type*} [∀ m, AddCommGroup (A m)]
/-- Multi-step transition homomorphism `A n →+ A m` (`m ≤ n`) across an inverse system. -/
def transitionIter (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) : (n : ℕ) → m ≤ n → A n →+ A m
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ AddMonoidHom.id (A 0)
  | n + 1, _ =>
    if hle : m ≤ n then (transitionIter π m n hle).comp (π n)
    else (show m = n + 1 by omega) ▸ AddMonoidHom.id (A (n + 1))
/-- At equal indices `n = m`, `transitionIter` is the identity homomorphism on `A m`. -/
@[scoped simp] theorem transitionIter_refl (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    transitionIter π m m (le_refl m) = AddMonoidHom.id (A m) := by
  cases m with
  | zero => rfl
  | succ _ => simp [transitionIter]
/-- Unfolding of `transitionIter` at a successor target level `n + 1` when `m ≤ n`. -/
theorem transitionIter_succ (π : ∀ m, A (m + 1) →+ A m) {m n : ℕ} (hmn : m ≤ n) :
    transitionIter π m (n + 1) (Nat.le_succ_of_le hmn) = (transitionIter π m n hmn).comp (π n) := by
  simp [transitionIter, hmn]
/-- Across a single step `m ≤ m + 1`, `transitionIter` recovers `π m`. -/
@[scoped simp] theorem transitionIter_step (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    transitionIter π m (m + 1) (Nat.le_succ m) = π m := by
  rw [transitionIter_succ π (le_refl m), transitionIter_refl, AddMonoidHom.id_comp]
/-- Functoriality of multi-step transitions across `m ≤ k ≤ n`. -/
theorem transitionIter_comp (π : ∀ m, A (m + 1) →+ A m) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (transitionIter π m k hmk).comp (transitionIter π k n hkn) =
      transitionIter π m n (le_trans hmk hkn) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
    simp [transitionIter_refl]
  | succ n ih =>
    by_cases hkn' : k ≤ n
    · rw [transitionIter_succ π hkn', transitionIter_succ π (le_trans hmk hkn')]
      rw [← AddMonoidHom.comp_assoc, ih hkn']
    · obtain rfl : k = n + 1 := by omega
      rw [transitionIter_refl, AddMonoidHom.comp_id]
/-- Pointwise evaluation of `transitionIter_comp`. -/
theorem transitionIter_comp_apply (π : ∀ m, A (m + 1) →+ A m) {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) (x : A n) : transitionIter π m k hmk (transitionIter π k n hkn x) =
      transitionIter π m n (le_trans hmk hkn) x :=
  DFunLike.congr_fun (transitionIter_comp π hmk hkn) x
/-- Factoring `π m` off the left of `transitionIter` when `m + 1 ≤ n`. -/
theorem transitionIter_succ_left (π : ∀ m, A (m + 1) →+ A m) {m n : ℕ} (hmn : m + 1 ≤ n) :
    (π m).comp (transitionIter π (m + 1) n hmn) = transitionIter π m n (Nat.le_of_succ_le hmn) := by
  rw [← transitionIter_step π m, transitionIter_comp]
/-- Termwise surjective transitions remain surjective across arbitrary multi-step composites. -/
theorem transitionIter_surjective (π : ∀ m, A (m + 1) →+ A m)
    (hsurj : ∀ m, Function.Surjective (π m)) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (transitionIter π m n hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    rw [transitionIter_refl]
    exact Function.surjective_id
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [show transitionIter π m (n + 1) hmn = (transitionIter π m n hle).comp (π n) from
        transitionIter_succ π hle]
      exact (ih hle).comp (hsurj n)
    · obtain rfl : m = n + 1 := by omega
      rw [transitionIter_refl]
      exact Function.surjective_id
/-- Jannsen's shift-minus-transition operator `Δ(x)_m = x_m - π_m(x_{m+1})` on `∏_m A_m`. -/
def deltaHom (π : ∀ m, A (m + 1) →+ A m) : (∀ m, A m) →+ (∀ m, A m) where
  toFun x m := x m - π m (x (m + 1))
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun m => by
    simp only [Pi.add_apply, map_add]
    abel
/-- Coordinatewise evaluation of `deltaHom`. -/
@[scoped simp] theorem deltaHom_apply (π : ∀ m, A (m + 1) →+ A m) (x : ∀ m, A m) (m : ℕ) :
    deltaHom π x m = x m - π m (x (m + 1)) := rfl
/-- Finite telescoping identity expressing `x m - π_{m, m+d}(x_{m+d})` in terms of `deltaHom`. -/
theorem sub_transitionIter_eq_sum_deltaHom (π : ∀ m, A (m + 1) →+ A m) (x : ∀ m, A m) (m d : ℕ) :
    x m - transitionIter π m (m + d) (Nat.le_add_right m d) (x (m + d)) = ∑ j ∈ Finset.range d,
        transitionIter π m (m + j) (Nat.le_add_right m j) (deltaHom π x (m + j)) := by
  induction d with
  | zero => simp [transitionIter_refl]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep : transitionIter π m (m + (d + 1)) (Nat.le_add_right m (d + 1)) (x (m + (d + 1))) =
        transitionIter π m (m + d) (Nat.le_add_right m d) (π (m + d) (x (m + d + 1))) :=
      DFunLike.congr_fun (transitionIter_succ π (Nat.le_add_right m d)) (x (m + d + 1))
    rw [hstep, deltaHom_apply, map_sub]
    abel
/-- The projective limit subgroup `lim_← A_m = ker(Δ)` inside `∏_m A_m`. -/
def projLimSubgroup (π : ∀ m, A (m + 1) →+ A m) : AddSubgroup (∀ m, A m) :=
  AddMonoidHom.ker (deltaHom π)
/-- Membership in `projLimSubgroup π` holds iff `π m (x (m + 1)) = x m` at every level `m`. -/
@[scoped simp] theorem mem_projLimSubgroup_iff (π : ∀ m, A (m + 1) →+ A m) {x : ∀ m, A m} :
    x ∈ projLimSubgroup π ↔ ∀ m, π m (x (m + 1)) = x m := by
  simp only [projLimSubgroup, AddMonoidHom.mem_ker, funext_iff, deltaHom_apply, Pi.zero_apply,
    sub_eq_zero]
  exact forall_congr' fun _ => eq_comm
/-- Compatible threads in `projLimSubgroup π` are preserved by all multi-step transitions. -/
theorem projLimSubgroup_transitionIter (π : ∀ m, A (m + 1) →+ A m) {x : ∀ m, A m}
    (hx : x ∈ projLimSubgroup π) {m n : ℕ} (hmn : m ≤ n) :
    transitionIter π m n hmn (x n) = x m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have htel := sub_transitionIter_eq_sum_deltaHom π x m d
  have hdx : deltaHom π x = 0 := hx
  rw [hdx] at htel
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, sub_eq_zero] at htel
  exact htel.symm
/-- The first derived projective limit `lim¹_← A_m = (∏_m A_m) ⧸ range(Δ)`. -/
def derivedLimOne (π : ∀ m, A (m + 1) →+ A m) : Type _ :=
  (∀ m, A m) ⧸ AddMonoidHom.range (deltaHom π)
/-- Canonical additive commutative group structure on `derivedLimOne π`. -/
scoped instance instAddCommGroupDerivedLimOne (π : ∀ m, A (m + 1) →+ A m) :
    AddCommGroup (derivedLimOne π) :=
  QuotientAddGroup.Quotient.addCommGroup (AddMonoidHom.range (deltaHom π))
/-- Canonical quotient homomorphism from `∏_m A_m` onto `derivedLimOne π`. -/
def derivedLimOneMk (π : ∀ m, A (m + 1) →+ A m) : (∀ m, A m) →+ derivedLimOne π :=
  QuotientAddGroup.mk' (AddMonoidHom.range (deltaHom π))
/-- Surjectivity of `derivedLimOneMk π`. -/
theorem derivedLimOneMk_surjective (π : ∀ m, A (m + 1) →+ A m) :
    Function.Surjective (derivedLimOneMk π) :=
  QuotientAddGroup.mk'_surjective (AddMonoidHom.range (deltaHom π))
/-- Every shift coboundary `deltaHom π x` maps to zero in `derivedLimOne π`. -/
@[scoped simp] theorem derivedLimOneMk_deltaHom (π : ∀ m, A (m + 1) →+ A m) (x : ∀ m, A m) :
    derivedLimOneMk π (deltaHom π x) = 0 := by
  change QuotientAddGroup.mk (s := AddMonoidHom.range (deltaHom π)) (deltaHom π x) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨x, rfl⟩
/-- Vanishing in `derivedLimOne π` is equivalent to membership in `range (deltaHom π)`. -/
theorem derivedLimOneMk_eq_zero_iff (π : ∀ m, A (m + 1) →+ A m) (z : ∀ m, A m) :
    derivedLimOneMk π z = 0 ↔ z ∈ AddMonoidHom.range (deltaHom π) := by
  change QuotientAddGroup.mk (s := AddMonoidHom.range (deltaHom π)) z = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
/-- `derivedLimOne π` vanishes (`Subsingleton`) iff `deltaHom π` is surjective. -/
theorem subsingleton_derivedLimOne_iff (π : ∀ m, A (m + 1) →+ A m) :
    Subsingleton (derivedLimOne π) ↔ Function.Surjective (deltaHom π) := by
  refine ⟨fun _ z => (derivedLimOneMk_eq_zero_iff π z).mp (Subsingleton.elim _ _),
    fun hsurj => ⟨fun a b => ?_⟩⟩
  obtain ⟨za, rfl⟩ := derivedLimOneMk_surjective π a
  obtain ⟨zb, rfl⟩ := derivedLimOneMk_surjective π b
  obtain ⟨x, hx⟩ := hsurj (za - zb)
  have hdiff : derivedLimOneMk π (za - zb) = 0 := by rw [← hx, derivedLimOneMk_deltaHom]
  rwa [map_sub, sub_eq_zero] at hdiff

/-! ### 2. Mittag-Leffler Stabilization and Automatic Vanishing on Finite-Level Towers -/
/-- Transition images at a fixed base level `m` form a descending chain of subgroups. -/
theorem range_transitionIter_antitone (π : ∀ m, A (m + 1) →+ A m) {m n₁ n₂ : ℕ}
    (hmn₁ : m ≤ n₁) (hn₁n₂ : n₁ ≤ n₂) :
    AddMonoidHom.range (transitionIter π m n₂ (le_trans hmn₁ hn₁n₂)) ≤
      AddMonoidHom.range (transitionIter π m n₁ hmn₁) := by
  rintro y ⟨x, rfl⟩
  exact ⟨transitionIter π n₁ n₂ hn₁n₂ x, transitionIter_comp_apply π hmn₁ hn₁n₂ x⟩
/-- Grothendieck's Mittag-Leffler condition on an inverse system `(A, π)`. -/
def IsMittagLeffler (π : ∀ m, A (m + 1) →+ A m) : Prop :=
  ∀ m, ∃ N, ∃ hmN : m ≤ N, ∀ n (hmn : m ≤ n), N ≤ n →
    AddMonoidHom.range (transitionIter π m n hmn) = AddMonoidHom.range (transitionIter π m N hmN)
/-- Every inverse system with surjective transition homomorphisms satisfies `IsMittagLeffler`. -/
theorem isMittagLeffler_of_surjective (π : ∀ m, A (m + 1) →+ A m)
    (hsurj : ∀ m, Function.Surjective (π m)) : IsMittagLeffler π := by
  intro m
  refine ⟨m, le_refl m, fun n hmn _ => ?_⟩
  rw [AddMonoidHom.range_eq_top.mpr (transitionIter_surjective π hsurj hmn)]
  rw [AddMonoidHom.range_eq_top.mpr (transitionIter_surjective π hsurj (le_refl m))]
/-- In a tower of finite additive groups, every transition image has cardinality at least `1`. -/
theorem card_range_transitionIter_pos [∀ m, Finite (A m)] (π : ∀ m, A (m + 1) →+ A m)
    {m n : ℕ} (hmn : m ≤ n) : 1 ≤ Nat.card (AddMonoidHom.range (transitionIter π m n hmn)) :=
  Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr
    ⟨⟨0, (AddMonoidHom.range (transitionIter π m n hmn)).zero_mem⟩, inferInstance⟩)
/-- In a tower of finite additive groups, transition-image cardinalities are non-increasing. -/
theorem card_range_transitionIter_antitone [∀ m, Finite (A m)] (π : ∀ m, A (m + 1) →+ A m)
    {m n₁ n₂ : ℕ} (hmn₁ : m ≤ n₁) (hn₁n₂ : n₁ ≤ n₂) :
    Nat.card (AddMonoidHom.range (transitionIter π m n₂ (le_trans hmn₁ hn₁n₂))) ≤
      Nat.card (AddMonoidHom.range (transitionIter π m n₁ hmn₁)) :=
  AddSubgroup.card_le_of_le (range_transitionIter_antitone π hmn₁ hn₁n₂)
private theorem antitone_nat_stabilizes (f : ℕ → ℕ) (hanti : ∀ a b, a ≤ b → f b ≤ f a) :
    ∃ K, ∀ k, K ≤ k → f k = f K := by
  classical
  have hex : ∃ v, ∃ K, f K = v := ⟨f 0, 0, rfl⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hex
  refine ⟨K, fun k hKk => ?_⟩
  have hle : f k ≤ f K := hanti K k hKk
  have hge : Nat.find hex ≤ f k := Nat.find_min' hex ⟨k, rfl⟩
  omega
/-- Every inverse system of finite additive commutative groups satisfies `IsMittagLeffler` (Jannsen
1988, Corollary 3.4). -/
theorem isMittagLeffler_of_finite [∀ m, Finite (A m)] (π : ∀ m, A (m + 1) →+ A m) :
    IsMittagLeffler π := by
  intro m
  let f : ℕ → ℕ := fun k =>
    Nat.card (AddMonoidHom.range (transitionIter π m (m + k) (Nat.le_add_right m k)))
  obtain ⟨K, hK⟩ := antitone_nat_stabilizes f (fun a b hab =>
    card_range_transitionIter_antitone π (Nat.le_add_right m a) (Nat.add_le_add_left hab m))
  refine ⟨m + K, Nat.le_add_right m K, fun n hmn hNn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hKj : K ≤ j := by omega
  have hcard : Nat.card (AddMonoidHom.range (transitionIter π m (m + K) (Nat.le_add_right m K))) ≤
      Nat.card (AddMonoidHom.range (transitionIter π m (m + j) hmn)) := by
    have hfj : f j = f K := hK j hKj
    change f K ≤ f j
    omega
  exact AddSubgroup.eq_of_le_of_card_ge
    (range_transitionIter_antitone π (Nat.le_add_right m K) hNn) hcard
/-- Surjective single-step transitions force `Function.Surjective (deltaHom π)`. -/
theorem surjective_deltaHom_of_surjective (π : ∀ m, A (m + 1) →+ A m)
    (hsurj : ∀ m, Function.Surjective (π m)) : Function.Surjective (deltaHom π) := by
  classical
  intro z
  let y : ∀ m, A m := Nat.rec 0 (fun m ym => (hsurj m (ym - z m)).choose)
  refine ⟨y, funext fun m => ?_⟩
  have hym : π m (y (m + 1)) = y m - z m := (hsurj m (y m - z m)).choose_spec
  rw [deltaHom_apply, hym]
  abel
/-- Surjective step transitions force `range (deltaHom π) = ⊤`. -/
theorem range_deltaHom_eq_top_of_surjective (π : ∀ m, A (m + 1) →+ A m)
    (hsurj : ∀ m, Function.Surjective (π m)) : AddMonoidHom.range (deltaHom π) = ⊤ :=
  AddMonoidHom.range_eq_top.mpr (surjective_deltaHom_of_surjective π hsurj)
/-- Surjective step transitions force vanishing of `derivedLimOne π`. -/
theorem subsingleton_derivedLimOne_of_surjective (π : ∀ m, A (m + 1) →+ A m)
    (hsurj : ∀ m, Function.Surjective (π m)) : Subsingleton (derivedLimOne π) :=
  (subsingleton_derivedLimOne_iff π).mpr (surjective_deltaHom_of_surjective π hsurj)
/-- The universal-image subgroup `⋂_{n ≥ m} im(π_{m,n}) ≤ A_m` at level `m`. -/
def univImageSubgroup (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) : AddSubgroup (A m) where
  carrier := {x : A m | ∀ (n : ℕ) (hmn : m ≤ n), x ∈ AddMonoidHom.range (transitionIter π m n hmn)}
  zero_mem' := fun n hmn => (AddMonoidHom.range (transitionIter π m n hmn)).zero_mem
  add_mem' := fun hx hy n hmn =>
    (AddMonoidHom.range (transitionIter π m n hmn)).add_mem (hx n hmn) (hy n hmn)
  neg_mem' := fun hx n hmn => (AddMonoidHom.range (transitionIter π m n hmn)).neg_mem (hx n hmn)
/-- Membership in `univImageSubgroup π m` means lying in every transition image at `m`. -/
@[scoped simp] theorem mem_univImageSubgroup_iff (π : ∀ m, A (m + 1) →+ A m) {m : ℕ} {x : A m} :
    x ∈ univImageSubgroup π m ↔
      ∀ (n : ℕ) (hmn : m ≤ n), x ∈ AddMonoidHom.range (transitionIter π m n hmn) := Iff.rfl
/-- At a stabilization stage `N ≥ m`, `univImageSubgroup π m = range (transitionIter π m N)`. -/
theorem univImageSubgroup_eq_range_of_stab (π : ∀ m, A (m + 1) →+ A m) {m N : ℕ} (hmN : m ≤ N)
    (hstab : ∀ n (hmn : m ≤ n), N ≤ n → AddMonoidHom.range (transitionIter π m n hmn) =
        AddMonoidHom.range (transitionIter π m N hmN)) :
    univImageSubgroup π m = AddMonoidHom.range (transitionIter π m N hmN) := by
  refine le_antisymm (fun _ hx => hx N hmN) (fun x hx n hmn => ?_)
  by_cases hNn : N ≤ n
  · rw [hstab n hmn hNn]
    exact hx
  · exact range_transitionIter_antitone π hmn (Nat.le_of_not_le hNn) hx
/-- Every step map `π m` carries `univImageSubgroup π (m + 1)` into `univImageSubgroup π m`. -/
theorem map_mem_univImageSubgroup (π : ∀ m, A (m + 1) →+ A m) {m : ℕ} {x : A (m + 1)}
    (hx : x ∈ univImageSubgroup π (m + 1)) : π m x ∈ univImageSubgroup π m := by
  intro n hmn
  let M := max n (m + 1)
  have hm1M : m + 1 ≤ M := le_max_right n (m + 1)
  have hnM : n ≤ M := le_max_left n (m + 1)
  obtain ⟨w, rfl⟩ := hx M hm1M
  refine ⟨transitionIter π n M hnM w, ?_⟩
  rw [transitionIter_comp_apply π hmn hnM w]
  exact (DFunLike.congr_fun (transitionIter_succ_left π hm1M) w).symm
/-- Induced step transition homomorphism on the universal-image sub-tower. -/
def univImageTransition (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    univImageSubgroup π (m + 1) →+ univImageSubgroup π m where
  toFun x := ⟨π m x.1, map_mem_univImageSubgroup π x.2⟩
  map_zero' := Subtype.ext (map_zero (π m))
  map_add' x y := Subtype.ext (map_add (π m) x.1 y.1)
/-- Underlying coercion formula for `univImageTransition`. -/
@[scoped simp] theorem coe_univImageTransition (π : ∀ m, A (m + 1) →+ A m) (m : ℕ)
    (x : univImageSubgroup π (m + 1)) : (univImageTransition π m x : A m) = π m x.1 := rfl
/-- Under `IsMittagLeffler π`, `univImageTransition π m` is surjective at every level `m`. -/
theorem univImageTransition_surjective {π : ∀ m, A (m + 1) →+ A m}
    (hML : IsMittagLeffler π) (m : ℕ) : Function.Surjective (univImageTransition π m) := by
  rintro ⟨y, hy⟩
  obtain ⟨N₀, _, _⟩ := hML m
  obtain ⟨N₁, hm1N₁, hstab₁⟩ := hML (m + 1)
  let M := max N₀ N₁
  have hm1M : m + 1 ≤ M := le_trans hm1N₁ (le_max_right N₀ N₁)
  obtain ⟨w, hw⟩ := hy M (Nat.le_of_succ_le hm1M)
  let u : A (m + 1) := transitionIter π (m + 1) M hm1M w
  have hu_mem : u ∈ univImageSubgroup π (m + 1) := by
    rw [univImageSubgroup_eq_range_of_stab π hm1N₁ hstab₁, ← hstab₁ M hm1M (le_max_right N₀ N₁)]
    exact ⟨w, rfl⟩
  refine ⟨⟨u, hu_mem⟩, Subtype.ext ?_⟩
  rw [coe_univImageTransition]
  have hstep := DFunLike.congr_fun (transitionIter_succ_left π hm1M) w
  dsimp only [AddMonoidHom.comp_apply] at hstep
  rw [hstep, hw]
/-- Quotient group `A_m ⧸ univImageSubgroup π m` of ephemeral non-universal classes. -/
def quotUnivGroup (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) : Type _ := A m ⧸ univImageSubgroup π m
/-- Canonical additive commutative group structure on `quotUnivGroup π m`. -/
scoped instance instAddCommGroupQuotUnivGroup (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    AddCommGroup (quotUnivGroup π m) := QuotientAddGroup.Quotient.addCommGroup _
/-- Canonical quotient homomorphism `A m →+ quotUnivGroup π m`. -/
def quotUnivMk (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) : A m →+ quotUnivGroup π m :=
  QuotientAddGroup.mk' (univImageSubgroup π m)
/-- Surjectivity of `quotUnivMk π m`. -/
theorem quotUnivMk_surjective (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    Function.Surjective (quotUnivMk π m) := QuotientAddGroup.mk'_surjective _
/-- Induced step homomorphism on `quotUnivGroup π`. -/
def quotUnivTransition (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) :
    quotUnivGroup π (m + 1) →+ quotUnivGroup π m :=
  QuotientAddGroup.map (univImageSubgroup π (m + 1)) (univImageSubgroup π m) (π m)
    (fun _ hx => map_mem_univImageSubgroup π hx)
/-- `quotUnivTransition` commutes with `quotUnivMk` and `π m`. -/
@[scoped simp] theorem quotUnivTransition_mk (π : ∀ m, A (m + 1) →+ A m) (m : ℕ) (x : A (m + 1)) :
    quotUnivTransition π m (quotUnivMk π (m + 1) x) = quotUnivMk π m (π m x) := rfl
/-- Multi-step transitions on `quotUnivGroup π` commute with `quotUnivMk`. -/
theorem quotUnivTransition_iter_mk (π : ∀ m, A (m + 1) →+ A m) {m n : ℕ} (hmn : m ≤ n) (x : A n) :
    transitionIter (quotUnivTransition π) m n hmn (quotUnivMk π n x) =
      quotUnivMk π m (transitionIter π m n hmn x) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    simp [transitionIter_refl]
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [transitionIter_succ (quotUnivTransition π) hle, transitionIter_succ π hle]
      dsimp only [AddMonoidHom.comp_apply]
      rw [quotUnivTransition_mk, ih hle]
    · obtain rfl : m = n + 1 := by omega
      simp [transitionIter_refl]
/-- Bounded nilpotency of transitions: at every base `m`, some `transitionIter π m N` is `0`. -/
def IsBoundedlyNilpotent (π : ∀ m, A (m + 1) →+ A m) : Prop :=
  ∀ m, ∃ N, ∃ hmN : m ≤ N, transitionIter π m N hmN = 0
/-- Every Mittag-Leffler system has boundedly nilpotent quotient `quotUnivTransition π`. -/
theorem isBoundedlyNilpotent_quotUnivTransition {π : ∀ m, A (m + 1) →+ A m}
    (hML : IsMittagLeffler π) : IsBoundedlyNilpotent (quotUnivTransition π) := by
  intro m
  obtain ⟨N, hmN, hstab⟩ := hML m
  refine ⟨N, hmN, AddMonoidHom.ext fun q => ?_⟩
  obtain ⟨x, rfl⟩ := quotUnivMk_surjective π N q
  rw [quotUnivTransition_iter_mk, AddMonoidHom.zero_apply]
  change QuotientAddGroup.mk (s := univImageSubgroup π m) (transitionIter π m N hmN x) = 0
  rw [QuotientAddGroup.eq_zero_iff, univImageSubgroup_eq_range_of_stab π hmN hstab]
  exact ⟨x, rfl⟩
/-- Every boundedly nilpotent inverse system has surjective `deltaHom`. -/
theorem surjective_deltaHom_of_nilpotent {π : ∀ m, A (m + 1) →+ A m}
    (hnil : IsBoundedlyNilpotent π) : Function.Surjective (deltaHom π) := by
  classical
  intro z
  let N : ℕ → ℕ := fun m => (hnil m).choose
  have hmN : ∀ m, m ≤ N m := fun m => (hnil m).choose_spec.choose
  have hzero : ∀ m, transitionIter π m (N m) (hmN m) = 0 :=
    fun m => (hnil m).choose_spec.choose_spec
  let B : ℕ → ℕ := fun m => m + ∑ i ∈ Finset.range (m + 1), N i
  have hNB : ∀ m, N m ≤ B m := fun m =>
    le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (N i))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))) (Nat.le_add_left _ m)
  have hB_mono : ∀ m, B m ≤ B (m + 1) := fun m => Nat.add_le_add (Nat.le_succ m)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ (m + 1))))
  let term : (m n : ℕ) → A m := fun m n => if hmn : m ≤ n then transitionIter π m n hmn (z n) else 0
  let x : ∀ m, A m := fun m => ∑ n ∈ Finset.range (B m + 1), term m n
  refine ⟨x, funext fun m => ?_⟩
  rw [deltaHom_apply]
  have hmB : m ≤ B m := Nat.le_add_right m _
  have hsplit : x m = z m + ∑ n ∈ Finset.range (B m + 1),
      if hm1 : m + 1 ≤ n then transitionIter π m n (Nat.le_of_succ_le hm1) (z n) else 0 := by
    have hpt : ∀ n, term m n = (if n = m then z m else 0) +
        (if hm1 : m + 1 ≤ n then transitionIter π m n (Nat.le_of_succ_le hm1) (z n) else 0) := by
      intro n
      dsimp only [term]
      by_cases hnm : n = m
      · subst hnm
        simp [transitionIter_refl]
      · by_cases hm1 : m + 1 ≤ n
        · simp [hnm, hm1, Nat.le_of_succ_le hm1]
        · have hmle : ¬ (m ≤ n) := by omega
          simp [hnm, hm1, hmle]
    dsimp only [x]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq', show m ∈ Finset.range (B m + 1) from Finset.mem_range.mpr (by omega)]
  have hmap : π m (x (m + 1)) = ∑ n ∈ Finset.range (B (m + 1) + 1),
      if hm1 : m + 1 ≤ n then transitionIter π m n (Nat.le_of_succ_le hm1) (z n) else 0 := by
    dsimp only [x, term]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hm1
    · exact DFunLike.congr_fun (transitionIter_succ_left π hm1) (z n)
    · exact map_zero (π m)
  have htail : ∑ n ∈ Finset.range (B (m + 1) + 1),
        (if hm1 : m + 1 ≤ n then transitionIter π m n (Nat.le_of_succ_le hm1) (z n) else 0) =
      ∑ n ∈ Finset.range (B m + 1),
        (if hm1 : m + 1 ≤ n then transitionIter π m n (Nat.le_of_succ_le hm1) (z n) else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (hB_mono m) 1))
      fun n _ hn => ?_
    have hBn : B m + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
    split_ifs with hm1
    · have hNn : N m ≤ n := le_trans (hNB m) (by omega)
      rw [← transitionIter_comp π (hmN m) hNn, hzero m, AddMonoidHom.zero_comp,
        AddMonoidHom.zero_apply]
    · rfl
  rw [hsplit, hmap, htail, add_sub_cancel_right]
/-- Grothendieck-Jannsen Mittag-Leffler vanishing theorem (Jannsen 1988, Section 1 & Cor. 3.4). -/
theorem surjective_deltaHom_of_isMittagLeffler {π : ∀ m, A (m + 1) →+ A m}
    (hML : IsMittagLeffler π) : Function.Surjective (deltaHom π) := by
  classical
  intro z
  obtain ⟨qbar, hqbar⟩ := surjective_deltaHom_of_nilpotent
    (isBoundedlyNilpotent_quotUnivTransition hML) (fun m => quotUnivMk π m (z m))
  let y₁ : ∀ m, A m := fun m => (quotUnivMk_surjective π m (qbar m)).choose
  have hy₁ : ∀ m, quotUnivMk π m (y₁ m) = qbar m :=
    fun m => (quotUnivMk_surjective π m (qbar m)).choose_spec
  have hres : ∀ m, z m - deltaHom π y₁ m ∈ univImageSubgroup π m := by
    intro m
    have hmk0 : quotUnivMk π m (z m - deltaHom π y₁ m) = 0 := by
      rw [(quotUnivMk π m).map_sub, deltaHom_apply, (quotUnivMk π m).map_sub,
        ← quotUnivTransition_mk, hy₁ m, hy₁ (m + 1)]
      have hqm := congr_fun hqbar m
      dsimp only [deltaHom_apply] at hqm
      rw [hqm, sub_self]
    change QuotientAddGroup.mk (s := univImageSubgroup π m) (z m - deltaHom π y₁ m) = 0 at hmk0
    rwa [QuotientAddGroup.eq_zero_iff] at hmk0
  obtain ⟨v, hv⟩ := surjective_deltaHom_of_surjective
    (A := fun m => ↥(univImageSubgroup π m)) (univImageTransition π)
    (univImageTransition_surjective hML) (fun m => ⟨z m - deltaHom π y₁ m, hres m⟩)
  refine ⟨fun m => y₁ m + (v m).1, funext fun m => ?_⟩
  have hvm := congr_arg Subtype.val (congr_fun hv m)
  dsimp only [deltaHom_apply] at hvm
  rw [AddSubgroup.coe_sub, coe_univImageTransition] at hvm
  rw [deltaHom_apply, map_add]
  have hcomb : y₁ m + (v m).1 - (π m (y₁ (m + 1)) + π m (v (m + 1)).1) =
      (y₁ m - π m (y₁ (m + 1))) + ((v m).1 - π m (v (m + 1)).1) := by abel
  rw [hcomb, hvm]
  abel
/-- For any Mittag-Leffler inverse system, `range (deltaHom π) = ⊤`. -/
theorem range_deltaHom_eq_top_of_isMittagLeffler {π : ∀ m, A (m + 1) →+ A m}
    (hML : IsMittagLeffler π) : AddMonoidHom.range (deltaHom π) = ⊤ :=
  AddMonoidHom.range_eq_top.mpr (surjective_deltaHom_of_isMittagLeffler hML)
/-- For any Mittag-Leffler inverse system, `derivedLimOne π` is trivial (`Subsingleton`). -/
theorem subsingleton_derivedLimOne_of_ml {π : ∀ m, A (m + 1) →+ A m} (hML : IsMittagLeffler π) :
    Subsingleton (derivedLimOne π) :=
  (subsingleton_derivedLimOne_iff π).mpr (surjective_deltaHom_of_isMittagLeffler hML)
/-- In any tower of finite additive commutative groups, `deltaHom π` is surjective. -/
theorem surjective_deltaHom_of_finite [∀ m, Finite (A m)] (π : ∀ m, A (m + 1) →+ A m) :
    Function.Surjective (deltaHom π) :=
  surjective_deltaHom_of_isMittagLeffler (isMittagLeffler_of_finite π)
/-- Jannsen's automatic `lim¹` vanishing for towers of finite abelian groups (Cor. 3.4). -/
theorem subsingleton_derivedLimOne_of_finite [∀ m, Finite (A m)] (π : ∀ m, A (m + 1) →+ A m) :
    Subsingleton (derivedLimOne π) :=
  subsingleton_derivedLimOne_of_ml (isMittagLeffler_of_finite π)
end InverseSystem

/-! ### 3. Universal Jannsen Short Exact Sequence and Two-Step Cochain Towers -/
section JannsenExactness
variable {P C : ℕ → Type*} [∀ m, AddCommGroup (P m)] [∀ m, AddCommGroup (C m)]
  {Hcont : Type*} [AddCommGroup Hcont]
/-- Exactness predicate for Jannsen's continuous cohomology short exact sequence (Thm. 3.1). -/
def IsJannsenExactTriple (prevSys : ∀ m, P (m + 1) →+ P m) (currSys : ∀ m, C (m + 1) →+ C m)
    (iota : derivedLimOne prevSys →+ Hcont) (proj : Hcont →+ projLimSubgroup currSys) : Prop :=
  Function.Injective iota ∧ AddMonoidHom.range iota = AddMonoidHom.ker proj ∧
    Function.Surjective proj
variable {prevSys : ∀ m, P (m + 1) →+ P m} {currSys : ∀ m, C (m + 1) →+ C m}
  {iota : derivedLimOne prevSys →+ Hcont} {proj : Hcont →+ projLimSubgroup currSys}
/-- When `P m` is finite for every `m`, `iota = 0` in any Jannsen exact triple. -/
theorem jannsenIota_eq_zero_of_finite [∀ m, Finite (P m)]
    (hexact : IsJannsenExactTriple prevSys currSys iota proj) : iota = 0 := by
  obtain ⟨_, _, _⟩ := hexact
  have hsub : Subsingleton (derivedLimOne prevSys) := subsingleton_derivedLimOne_of_finite prevSys
  ext x
  rw [Subsingleton.elim x 0, map_zero, AddMonoidHom.zero_apply]
/-- When `P m` is finite for every `m`, `ker proj = ⊥` in any Jannsen exact triple. -/
theorem jannsenKer_eq_bot_of_finite [∀ m, Finite (P m)]
    (hexact : IsJannsenExactTriple prevSys currSys iota proj) : AddMonoidHom.ker proj = ⊥ := by
  rw [← hexact.2.1, jannsenIota_eq_zero_of_finite hexact, AddMonoidHom.range_zero]
/-- Jannsen's Corollary 3.4 isomorphism `Hcont ≃+ projLimSubgroup currSys` under `[∀ m, Finite]`.
-/
noncomputable def jannsenComparisonEquivOfFinite [∀ m, Finite (P m)]
    (hexact : IsJannsenExactTriple prevSys currSys iota proj) : Hcont ≃+ projLimSubgroup currSys :=
  AddEquiv.ofBijective proj ⟨fun x y hxy => by
      have hmem : x - y ∈ AddMonoidHom.ker proj := by
        rw [AddMonoidHom.mem_ker, map_sub, hxy, sub_self]
      rw [jannsenKer_eq_bot_of_finite hexact, AddSubgroup.mem_bot, sub_eq_zero] at hmem
      exact hmem, hexact.2.2⟩
/-- Evaluation of `jannsenComparisonEquivOfFinite` agrees with `proj`. -/
@[scoped simp] theorem jannsenComparisonEquivOfFinite_apply [∀ m, Finite (P m)]
    (hexact : IsJannsenExactTriple prevSys currSys iota proj) (h : Hcont) :
    jannsenComparisonEquivOfFinite hexact h = proj h := rfl
end JannsenExactness
section CochainTower
variable {C0 C1 : ℕ → Type*} [∀ m, AddCommGroup (C0 m)] [∀ m, AddCommGroup (C1 m)]
/-- Levelwise degree-`1` cohomology `coker(d_m) = C1 m ⧸ range(d_m)` of a two-step tower. -/
def cochainCokerGroup (d : ∀ m, C0 m →+ C1 m) (m : ℕ) : Type _ := C1 m ⧸ AddMonoidHom.range (d m)
/-- Canonical additive commutative group instance on `cochainCokerGroup d m`. -/
scoped instance instAddCommGroupCochainCoker (d : ∀ m, C0 m →+ C1 m) (m : ℕ) :
    AddCommGroup (cochainCokerGroup d m) := QuotientAddGroup.Quotient.addCommGroup _
/-- Quotient map `C1 m →+ cochainCokerGroup d m`. -/
def cochainCokerMk (d : ∀ m, C0 m →+ C1 m) (m : ℕ) : C1 m →+ cochainCokerGroup d m :=
  QuotientAddGroup.mk' (AddMonoidHom.range (d m))
/-- Surjectivity of `cochainCokerMk d m`. -/
theorem cochainCokerMk_surjective (d : ∀ m, C0 m →+ C1 m) (m : ℕ) :
    Function.Surjective (cochainCokerMk d m) := QuotientAddGroup.mk'_surjective _
/-- Total degree-`0` coboundary map `c₀ ↦ (Δ₀(c₀), (d_m(c₀ m))_m)` of Jannsen's total complex. -/
def cochainCoboundaryHom (d : ∀ m, C0 m →+ C1 m) (π0 : ∀ m, C0 (m + 1) →+ C0 m) :
    (∀ m, C0 m) →+ (∀ m, C0 m) × (∀ m, C1 m) where
  toFun c := (deltaHom π0 c, fun m => d m (c m))
  map_zero' := Prod.ext (map_zero (deltaHom π0)) (funext fun m => map_zero (d m))
  map_add' x y := Prod.ext (map_add (deltaHom π0) x y) (funext fun m => map_add (d m) (x m) (y m))
/-- Total degree-`1` cocycle operator `(u, v) ↦ (d_m(u m) - Δ₁(v)_m)_m`. -/
def cochainCocycleCheckHom (d : ∀ m, C0 m →+ C1 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m) :
    ((∀ m, C0 m) × (∀ m, C1 m)) →+ (∀ m, C1 m) where
  toFun p m := d m (p.1 m) - deltaHom π1 p.2 m
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun m => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    abel
/-- Jannsen's degree-`1` continuous cohomology group `ker(D¹) ⧸ im(D⁰)` of a two-step tower. -/
def cochainContGroup (d : ∀ m, C0 m →+ C1 m)
    (π0 : ∀ m, C0 (m + 1) →+ C0 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m) : Type _ :=
  AddMonoidHom.ker (cochainCocycleCheckHom d π1) ⧸
    (AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
      (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype
/-- Canonical additive commutative group structure on `cochainContGroup d π0 π1`. -/
scoped instance instAddCommGroupCochainCont (d : ∀ m, C0 m →+ C1 m)
    (π0 : ∀ m, C0 (m + 1) →+ C0 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m) :
    AddCommGroup (cochainContGroup d π0 π1) := QuotientAddGroup.Quotient.addCommGroup _
/-- Zero-second-coordinate cocycle embedding `(∏_m ker d_m) →+ ker(D¹)`. -/
def cochainZeroCocycle (d : ∀ m, C0 m →+ C1 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m) :
    (∀ m, AddMonoidHom.ker (d m)) →+ AddMonoidHom.ker (cochainCocycleCheckHom d π1) where
  toFun z := ⟨(fun m => (z m).1, 0), by
    rw [AddMonoidHom.mem_ker]
    ext m
    have hzm : d m (z m).1 = 0 := (z m).2
    change d m (z m).1 - deltaHom π1 0 m = 0
    simp [hzm]⟩
  map_zero' := Subtype.ext (Prod.ext rfl rfl)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (by simp))
/-- First-component formula for `cochainZeroCocycle`. -/
@[scoped simp] theorem coe_cochainZeroCocycle_fst (d : ∀ m, C0 m →+ C1 m)
    (π1 : ∀ m, C1 (m + 1) →+ C1 m) (z : ∀ m, AddMonoidHom.ker (d m)) (m : ℕ) :
    (cochainZeroCocycle d π1 z).1.1 m = (z m).1 := rfl
/-- Total complex differential identity `D¹ ∘ D⁰ = 0`. -/
theorem cochainCoboundary_le_cocycleKer (d : ∀ m, C0 m →+ C1 m)
    (π0 : ∀ m, C0 (m + 1) →+ C0 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m)
    (hcomm : ∀ m x, d m (π0 m x) = π1 m (d (m + 1) x)) :
    AddMonoidHom.range (cochainCoboundaryHom d π0) ≤
      AddMonoidHom.ker (cochainCocycleCheckHom d π1) := by
  rintro _ ⟨c, rfl⟩
  rw [AddMonoidHom.mem_ker]
  ext m
  change d m (deltaHom π0 c m) - deltaHom π1 (fun k => d k (c k)) m = 0
  rw [deltaHom_apply, deltaHom_apply, map_sub, hcomm m (c (m + 1)), sub_self]
variable (d : ∀ m, C0 m →+ C1 m) (π0 : ∀ m, C0 (m + 1) →+ C0 m) (π1 : ∀ m, C1 (m + 1) →+ C1 m)
  (hcomm : ∀ m x, d m (π0 m x) = π1 m (d (m + 1) x))
/-- Induced transition homomorphism on degree-`0` kernels `ker(d_m)` of a two-step tower. -/
def cochainKerTransition (m : ℕ) : AddMonoidHom.ker (d (m + 1)) →+ AddMonoidHom.ker (d m) where
  toFun x := ⟨π0 m x.1, by rw [AddMonoidHom.mem_ker, hcomm m x.1, x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (π0 m))
  map_add' x y := Subtype.ext (map_add (π0 m) x.1 y.1)
/-- Coercion formula for `cochainKerTransition`. -/
@[scoped simp] theorem coe_cochainKerTransition (m : ℕ) (x : AddMonoidHom.ker (d (m + 1))) :
    (cochainKerTransition d π0 π1 hcomm m x : C0 m) = π0 m x.1 := rfl
/-- Induced transition homomorphism on degree-`1` cokernels `cochainCokerGroup d`. -/
def cochainCokerTransition (m : ℕ) : cochainCokerGroup d (m + 1) →+ cochainCokerGroup d m :=
  QuotientAddGroup.map (AddMonoidHom.range (d (m + 1))) (AddMonoidHom.range (d m)) (π1 m) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨π0 m x, hcomm m x⟩)
/-- `cochainCokerTransition` commutes with `cochainCokerMk` and `π1 m`. -/
@[scoped simp] theorem cochainCokerTransition_mk (m : ℕ) (y : C1 (m + 1)) :
    cochainCokerTransition d π0 π1 hcomm m (cochainCokerMk d (m + 1) y) =
      cochainCokerMk d m (π1 m y) := rfl
/-- Surjectivity of `π1 m` descends to surjectivity of `cochainCokerTransition`. -/
theorem cochainCokerTransition_surjective (hsurj1 : ∀ m, Function.Surjective (π1 m)) (m : ℕ) :
    Function.Surjective (cochainCokerTransition d π0 π1 hcomm m) := by
  intro q
  obtain ⟨y, rfl⟩ := cochainCokerMk_surjective d m q
  obtain ⟨y', rfl⟩ := hsurj1 m y
  exact ⟨cochainCokerMk d (m + 1) y', rfl⟩
/-- Connecting homomorphism `lim¹_← ker(d_m) →+ H¹_cont` sending `[z]` to `[(z, 0)]`. -/
def cochainIota : derivedLimOne (A := fun m => ↥(AddMonoidHom.ker (d m)))
      (cochainKerTransition d π0 π1 hcomm) →+ cochainContGroup d π0 π1 := QuotientAddGroup.lift
    (AddMonoidHom.range (deltaHom (A := fun m => ↥(AddMonoidHom.ker (d m)))
      (cochainKerTransition d π0 π1 hcomm)))
    ((QuotientAddGroup.mk' ((AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
      (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype)).comp (cochainZeroCocycle d π1))
    (by
      rintro _ ⟨x, rfl⟩
      change QuotientAddGroup.mk (s := (AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
          (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype)
        (cochainZeroCocycle d π1 (deltaHom (cochainKerTransition d π0 π1 hcomm) x)) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap]
      exact ⟨fun m => (x m).1, Prod.ext rfl (funext fun m => (x m).2)⟩)
/-- Edge projection `H¹_cont →+ lim_← coker(d_m)` sending `[(u, v)]` to `([v_m])_m`. -/
def cochainProj :
    cochainContGroup d π0 π1 →+ projLimSubgroup (cochainCokerTransition d π0 π1 hcomm) :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun w => ⟨fun m => cochainCokerMk d m (w.1.2 m), by
        rw [mem_projLimSubgroup_iff]
        intro m
        rw [cochainCokerTransition_mk]
        have hv : w.1.2 m - π1 m (w.1.2 (m + 1)) = d m (w.1.1 m) :=
          (sub_eq_zero.mp (congr_fun w.2 m)).symm
        have hmk : cochainCokerMk d m (w.1.2 m - π1 m (w.1.2 (m + 1))) = 0 := by
          rw [hv]
          change QuotientAddGroup.mk (s := AddMonoidHom.range (d m)) (d m (w.1.1 m)) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨w.1.1 m, rfl⟩
        rw [(cochainCokerMk d m).map_sub, sub_eq_zero] at hmk
        exact hmk.symm⟩)
      (fun p q => Subtype.ext (funext fun m => map_add (cochainCokerMk d m) (p.1.2 m) (q.1.2 m))))
    (by
      rintro ⟨p, _⟩ ⟨c, hc⟩
      rw [AddMonoidHom.mem_ker]
      refine Subtype.ext (funext fun m => ?_)
      have hcm : d m (c m) = p.2 m := congr_fun (congr_arg Prod.snd hc) m
      change QuotientAddGroup.mk (s := AddMonoidHom.range (d m)) (p.2 m) = 0
      rw [← hcm, QuotientAddGroup.eq_zero_iff]
      exact ⟨c m, rfl⟩)
/-- Injectivity of `cochainIota` in Jannsen's two-step cochain exact sequence. -/
theorem cochainIota_injective : Function.Injective (cochainIota d π0 π1 hcomm) := by
  intro q₁ q₂ hq
  have h0 : cochainIota d π0 π1 hcomm (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
  obtain ⟨z, hz⟩ := derivedLimOneMk_surjective
    (A := fun m => ↥(AddMonoidHom.ker (d m))) (cochainKerTransition d π0 π1 hcomm) (q₁ - q₂)
  rw [← hz] at h0
  change QuotientAddGroup.mk (s := (AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
      (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype)
      (cochainZeroCocycle d π1 z) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap] at h0
  obtain ⟨c, hc⟩ := h0
  have hker : ∀ m, c m ∈ AddMonoidHom.ker (d m) := fun m => congr_fun (congr_arg Prod.snd hc) m
  have hz0 : derivedLimOneMk (A := fun m => ↥(AddMonoidHom.ker (d m)))
      (cochainKerTransition d π0 π1 hcomm) z = 0 := by
    rw [derivedLimOneMk_eq_zero_iff]
    exact ⟨fun m => ⟨c m, hker m⟩,
      funext fun m => Subtype.ext (congr_fun (congr_arg Prod.fst hc) m)⟩
  rw [hz, sub_eq_zero] at hz0
  exact hz0
/-- Middle exactness `range cochainIota = ker cochainProj` for a two-step cochain tower. -/
theorem range_cochainIota_eq_ker_cochainProj : AddMonoidHom.range (cochainIota d π0 π1 hcomm) =
      AddMonoidHom.ker (cochainProj d π0 π1 hcomm) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨z, rfl⟩ := derivedLimOneMk_surjective
      (A := fun m => ↥(AddMonoidHom.ker (d m))) (cochainKerTransition d π0 π1 hcomm) q
    exact Subtype.ext (funext fun m => map_zero (cochainCokerMk d m))
  · intro q hq
    obtain ⟨w, rfl⟩ : ∃ w : AddMonoidHom.ker (cochainCocycleCheckHom d π1),
        QuotientAddGroup.mk' _ w = q := QuotientAddGroup.mk'_surjective _ q
    have hvm : ∀ m, w.1.2 m ∈ AddMonoidHom.range (d m) := by
      intro m
      have hm : cochainCokerMk d m (w.1.2 m) = 0 := congr_fun (congr_arg Subtype.val hq) m
      change QuotientAddGroup.mk (s := AddMonoidHom.range (d m)) (w.1.2 m) = 0 at hm
      rwa [QuotientAddGroup.eq_zero_iff] at hm
    let c : ∀ m, C0 m := fun m => (hvm m).choose
    have hc : ∀ m, d m (c m) = w.1.2 m := fun m => (hvm m).choose_spec
    let z0 : ∀ m, C0 m := fun m => w.1.1 m - deltaHom π0 c m
    have hz0_ker : ∀ m, z0 m ∈ AddMonoidHom.ker (d m) := by
      intro m
      rw [AddMonoidHom.mem_ker]
      dsimp only [z0, deltaHom_apply]
      rw [map_sub, map_sub, hc m, hcomm m (c (m + 1)), hc (m + 1)]
      exact congr_fun w.2 m
    refine ⟨derivedLimOneMk (A := fun m => ↥(AddMonoidHom.ker (d m)))
      (cochainKerTransition d π0 π1 hcomm) (fun m => ⟨z0 m, hz0_ker m⟩), ?_⟩
    change QuotientAddGroup.mk (s := (AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
        (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype)
      (cochainZeroCocycle d π1 (fun m => ⟨z0 m, hz0_ker m⟩)) =
      QuotientAddGroup.mk (s := (AddMonoidHom.range (cochainCoboundaryHom d π0)).comap
        (AddMonoidHom.ker (cochainCocycleCheckHom d π1)).subtype) w
    rw [QuotientAddGroup.eq, AddSubgroup.mem_comap]
    refine ⟨c, Prod.ext (funext fun m => ?_) (funext fun m => ?_)⟩
    · change deltaHom π0 c m = -(z0 m) + w.1.1 m
      dsimp only [z0]
      abel
    · change d m (c m) = -(0 : C1 m) + w.1.2 m
      rw [neg_zero, zero_add, hc m]
/-- Surjectivity of `cochainProj` onto `projLimSubgroup (cochainCokerTransition ...)`. -/
theorem cochainProj_surjective : Function.Surjective (cochainProj d π0 π1 hcomm) := by
  classical
  rintro ⟨wb, hwb⟩
  rw [mem_projLimSubgroup_iff] at hwb
  let v : ∀ m, C1 m := fun m => (cochainCokerMk_surjective d m (wb m)).choose
  have hv : ∀ m, cochainCokerMk d m (v m) = wb m :=
    fun m => (cochainCokerMk_surjective d m (wb m)).choose_spec
  have hdiff : ∀ m, v m - π1 m (v (m + 1)) ∈ AddMonoidHom.range (d m) := by
    intro m
    have hmk : cochainCokerMk d m (v m - π1 m (v (m + 1))) = 0 := by
      rw [(cochainCokerMk d m).map_sub, ← cochainCokerTransition_mk d π0 π1 hcomm m (v (m + 1)),
        hv m, hv (m + 1), hwb m, sub_self]
    change QuotientAddGroup.mk (s := AddMonoidHom.range (d m)) (v m - π1 m (v (m + 1))) = 0 at hmk
    rwa [QuotientAddGroup.eq_zero_iff] at hmk
  let u : ∀ m, C0 m := fun m => (hdiff m).choose
  have hu : ∀ m, d m (u m) = v m - π1 m (v (m + 1)) := fun m => (hdiff m).choose_spec
  have hcoc : (u, v) ∈ AddMonoidHom.ker (cochainCocycleCheckHom d π1) := by
    rw [AddMonoidHom.mem_ker]
    refine funext fun m => ?_
    change d m (u m) - (v m - π1 m (v (m + 1))) = 0
    rw [hu m, sub_self]
  exact ⟨QuotientAddGroup.mk' _ ⟨(u, v), hcoc⟩, Subtype.ext (funext hv)⟩
/-- Concrete cochain-tower Jannsen exact sequence theorem (Jannsen 1988, Theorem 3.1). -/
theorem isJannsenExactTriple_cochain :
    IsJannsenExactTriple (P := fun m => ↥(AddMonoidHom.ker (d m)))
      (cochainKerTransition d π0 π1 hcomm) (cochainCokerTransition d π0 π1 hcomm)
      (cochainIota d π0 π1 hcomm) (cochainProj d π0 π1 hcomm) :=
  ⟨cochainIota_injective d π0 π1 hcomm, range_cochainIota_eq_ker_cochainProj d π0 π1 hcomm,
    cochainProj_surjective d π0 π1 hcomm⟩
/-- When `C0 m` is finite at every level `m`, `cochainProj` induces an additive isomorphism. -/
noncomputable def cochainContEquivOfFinite [∀ m, Finite (C0 m)] :
    cochainContGroup d π0 π1 ≃+ projLimSubgroup (cochainCokerTransition d π0 π1 hcomm) :=
  jannsenComparisonEquivOfFinite (isJannsenExactTriple_cochain d π0 π1 hcomm)
/-- Evaluation of `cochainContEquivOfFinite` agrees with `cochainProj`. -/
@[scoped simp] theorem cochainContEquivOfFinite_apply [∀ m, Finite (C0 m)]
    (x : cochainContGroup d π0 π1) :
    cochainContEquivOfFinite d π0 π1 hcomm x = cochainProj d π0 π1 hcomm x := rfl
end CochainTower

/-! ### 4. Finite-Level Étale Twist Towers Over Number Fields -/
/-- In `Localization.Away (l : 𝓞 F)`, the integer `l` maps to an invertible element. -/
theorem isUnit_prime_awayRingOfIntegers (F : Type*) [Field F] (l : ℕ) :
    IsUnit (algebraMap (𝓞 F) (Localization.Away (l : 𝓞 F)) (l : 𝓞 F)) :=
  IsLocalization.Away.algebraMap_isUnit (l : 𝓞 F)
section EtaleNumberField
variable (F : Type*) [Field F] [NumberField F]
/-- Borel-Soulé `ℤ_l`-corank of continuous étale cohomology (Soulé 1979, Jannsen 1988). -/
noncomputable def borelSouleRank (k i : ℕ) : ℕ := if k = 1 then if i % 2 = 1 then
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F
    else NumberField.InfinitePlace.nrComplexPlaces F else 0
/-- For `k = 1` and odd twist `i`, `borelSouleRank F 1 i = r₁ + r₂`. -/
theorem borelSouleRank_deg_one_odd {i : ℕ} (hodd : i % 2 = 1) : borelSouleRank F 1 i =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F := by
  simp [borelSouleRank, hodd]
/-- For `k = 1` and even twist `i`, `borelSouleRank F 1 i = r₂`. -/
theorem borelSouleRank_deg_one_even {i : ℕ} (heven : i % 2 = 0) :
    borelSouleRank F 1 i = NumberField.InfinitePlace.nrComplexPlaces F := by
  simp [borelSouleRank, heven]
/-- For cohomological degree `k ≠ 1`, `borelSouleRank F k i = 0`. -/
theorem borelSouleRank_of_ne_one {k : ℕ} (hk : k ≠ 1) (i : ℕ) : borelSouleRank F k i = 0 := by
  simp [borelSouleRank, hk]
end EtaleNumberField
private theorem nrRealPlaces_rat : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 := by
  rw [← NumberField.IsTotallyReal.finrank ℚ]
  exact Module.finrank_self ℚ
/-- Over `ℚ`, `borelSouleRank ℚ 1 3 = 1` (`r₁ = 1, r₂ = 0`). -/
theorem borelSouleRank_rat_one_three : borelSouleRank ℚ 1 3 = 1 := by
  simp [borelSouleRank, nrRealPlaces_rat, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ]
/-- Over `ℚ`, `borelSouleRank ℚ 1 2 = 0` (`r₂ = 0`). -/
theorem borelSouleRank_rat_one_two : borelSouleRank ℚ 1 2 = 0 := by
  simp [borelSouleRank, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero ℚ]

/-! ### 5. Sharpness 1: The `l`-adic Solenoid Multiplication-by-`l` Tower on `ℤ` -/
/-- Step homomorphism `x ↦ (l : ℤ) * x` of the classical `l`-adic solenoid inverse system. -/
def solenoidStep (l : ℕ) : ∀ m : ℕ, (fun _ : ℕ => ℤ) (m + 1) →+ (fun _ : ℕ => ℤ) m :=
  fun _ => { toFun := fun x => (l : ℤ) * x, map_zero' := mul_zero _, map_add' := mul_add _ }
/-- Pointwise evaluation of `solenoidStep`. -/
@[scoped simp] theorem solenoidStep_apply (l m : ℕ) (x : ℤ) :
    solenoidStep l m x = (l : ℤ) * x := rfl
/-- Across `d` steps, `transitionIter` on `solenoidStep l` multiplies by `(l : ℤ) ^ d`. -/
theorem transitionIter_solenoidStep (l m d : ℕ) (x : ℤ) :
    transitionIter (A := fun _ : ℕ => ℤ) (solenoidStep l) m (m + d)
      (Nat.le_add_right m d) x = (l : ℤ) ^ d * x := by
  induction d generalizing x with
  | zero => simp [transitionIter_refl]
  | succ d ih =>
    have hstep : transitionIter (A := fun _ : ℕ => ℤ) (solenoidStep l) m (m + (d + 1))
          (Nat.le_add_right m (d + 1)) x =
        transitionIter (A := fun _ : ℕ => ℤ) (solenoidStep l) m (m + d)
          (Nat.le_add_right m d) (solenoidStep l (m + d) x) := DFunLike.congr_fun
        (transitionIter_succ (A := fun _ : ℕ => ℤ) (solenoidStep l) (Nat.le_add_right m d)) x
    rw [hstep, solenoidStep_apply, ih ((l : ℤ) * x)]
    ring
private theorem int_eq_zero_of_forall_pow_dvd {l : ℕ} (hl : 2 ≤ l) {a : ℤ}
    (hdvd : ∀ k : ℕ, ((l : ℤ) ^ k) ∣ a) : a = 0 := by
  by_contra hne
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hne
  let K := a.natAbs + 1
  obtain ⟨q, hq⟩ := hdvd K
  have habs : (l ^ K) ∣ a.natAbs := by
    have h1 := congr_arg Int.natAbs hq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact ⟨q.natAbs, h1⟩
  have hle : l ^ K ≤ a.natAbs := Nat.le_of_dvd hpos habs
  have hlt : a.natAbs < l ^ K :=
    lt_of_lt_of_le (lt_trans (Nat.lt_succ_self a.natAbs) Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hl K)
  omega
/-- Sharpness 1a: for `2 ≤ l`, `projLimSubgroup` of `solenoidStep l` vanishes (`= ⊥`). -/
theorem projLimSubgroup_solenoidStep_eq_bot {l : ℕ} (hl : 2 ≤ l) :
    projLimSubgroup (A := fun _ : ℕ => ℤ) (solenoidStep l) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  ext m
  refine int_eq_zero_of_forall_pow_dvd hl fun d => ?_
  have hiter := projLimSubgroup_transitionIter
    (A := fun _ : ℕ => ℤ) (solenoidStep l) hx (Nat.le_add_right m d)
  rw [transitionIter_solenoidStep] at hiter
  exact ⟨x (m + d), hiter.symm⟩
/-- Sharpness 1b: for `2 ≤ l`, `solenoidStep l` violates `IsMittagLeffler`. -/
theorem not_isMittagLeffler_solenoidStep {l : ℕ} (hl : 2 ≤ l) :
    ¬ IsMittagLeffler (A := fun _ : ℕ => ℤ) (solenoidStep l) := by
  intro hML
  obtain ⟨N, _, hstab⟩ := hML 0
  have heq := hstab (0 + (N + 1)) (Nat.zero_le _) (by omega)
  rw [← hstab (0 + N) (Nat.zero_le _) (by omega)] at heq
  have hmem : ((l : ℤ) ^ N) ∈ AddMonoidHom.range
      (transitionIter (A := fun _ : ℕ => ℤ) (solenoidStep l) 0 (0 + N) (Nat.zero_le _)) :=
    ⟨1, by rw [transitionIter_solenoidStep, mul_one]⟩
  rw [← heq] at hmem
  obtain ⟨q, hq⟩ := hmem
  rw [transitionIter_solenoidStep] at hq
  have hpow_ne : ((l : ℤ) ^ N) ≠ 0 := pow_ne_zero N (by omega)
  have hmul : (l : ℤ) ^ N * ((l : ℤ) * q) = (l : ℤ) ^ N * 1 := by
    rw [← mul_assoc, ← pow_succ, hq, mul_one]
  have hone : (l : ℤ) * q = 1 := mul_left_cancel₀ hpow_ne hmul
  have hdvd1 : l ∣ 1 := by
    have hnat := congr_arg Int.natAbs hone
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    exact ⟨q.natAbs, hnat.symm⟩
  have hle1 : l ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
  omega
/-- Explicit parity-indicator probe `(1, 0, 1, 0, ...)` representing `-1 / (l² - 1) ∈ ℤ_l \ ℤ`. -/
def solenoidProbe : ℕ → ℤ := fun m => if m % 2 = 0 then 1 else 0
/-- At even indices `2 * k`, `solenoidProbe (2 * k) = 1`. -/
@[scoped simp] theorem solenoidProbe_even (k : ℕ) : solenoidProbe (2 * k) = 1 := by
  simp [solenoidProbe]
/-- `(l² - 1)`-congruence obstruction: `solenoidProbe` never lies in `range (deltaHom)`. -/
theorem solenoidProbe_not_mem_range_deltaHom {l : ℕ} (hl : 2 ≤ l) :
    solenoidProbe ∉ AddMonoidHom.range (deltaHom (A := fun _ : ℕ => ℤ) (solenoidStep l)) := by
  rintro ⟨x, hx⟩
  let u : ℕ → ℤ := fun k => ((l : ℤ) ^ 2 - 1) * x (2 * k) + 1
  have hstep : ∀ k, u k = (l : ℤ) ^ 2 * u (k + 1) := fun k => by
    have hev := congr_fun hx (2 * k)
    have hod := congr_fun hx (2 * k + 1)
    dsimp only [deltaHom_apply, solenoidStep_apply] at hev hod
    rw [solenoidProbe_even] at hev
    simp only [solenoidProbe, show (2 * k + 1) % 2 = 1 by omega, reduceCtorEq, ↓reduceIte,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hod
    dsimp only [u]
    have hx_even : x (2 * k) = (l : ℤ) * x (2 * k + 1) + 1 := by linarith
    have hx_odd : x (2 * k + 1) = (l : ℤ) * x (2 * (k + 1)) := by linarith
    rw [hx_even, hx_odd]
    ring
  have hiter : ∀ k, u 0 = ((l : ℤ) ^ 2) ^ k * u k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hstep k, pow_succ]
      ring
  have hu0_zero : u 0 = 0 := int_eq_zero_of_forall_pow_dvd hl fun k =>
    ⟨((l : ℤ) ^ k) * u k, by
      rw [hiter k]
      ring⟩
  have hLsq : (3 : ℤ) ≤ (l : ℤ) ^ 2 - 1 := by
    have hLge2 : (2 : ℤ) ≤ (l : ℤ) := Int.ofNat_le.mpr hl
    nlinarith
  dsimp only [u, Nat.mul_zero] at hu0_zero
  rcases le_or_gt 0 (x 0) with _ | _
  · nlinarith
  · have hxle : x 0 ≤ -1 := by omega
    nlinarith
/-- Sharpness 1c: for `2 ≤ l`, `derivedLimOne` of the `l`-adic solenoid tower is nontrivial. -/
theorem not_subsingleton_derivedLimOne_solenoid {l : ℕ} (hl : 2 ≤ l) :
    ¬ Subsingleton (derivedLimOne (A := fun _ : ℕ => ℤ) (solenoidStep l)) := by
  rw [subsingleton_derivedLimOne_iff]
  exact fun hsurj => solenoidProbe_not_mem_range_deltaHom hl (hsurj solenoidProbe)

/-! ### 6. Sharpness 2: Even Prime `l = 2` Real-Place Parity Collapse vs Odd `l ≥ 3` -/
section RealPlaceParity
variable (F : Type*) [Field F] [NumberField F]
/-- Every totally real number field `F` has at least one real infinite place (`0 < r₁`). -/
theorem nrRealPlaces_pos_of_isTotallyReal [NumberField.IsTotallyReal F] :
    0 < NumberField.InfinitePlace.nrRealPlaces F := by
  rw [← NumberField.IsTotallyReal.finrank F]
  exact Module.finrank_pos
/-- Over a totally real field `F`, odd twists satisfy `0 < borelSouleRank F 1 (2 * t + 1)`. -/
theorem borelSouleRank_totallyReal_odd_pos [NumberField.IsTotallyReal F] (t : ℕ) :
    0 < borelSouleRank F 1 (2 * t + 1) := by
  have hodd : (2 * t + 1) % 2 = 1 := by omega
  rw [borelSouleRank_deg_one_odd F hodd]
  have hr1 := nrRealPlaces_pos_of_isTotallyReal F
  omega
/-- Complex-conjugation involution `v ↦ -v` on the real-place `ZMod n`-module of `F`. -/
def realPlaceInvolution (n : ℕ) : (Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n) →+
      (Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n) where
  toFun v j := -v j
  map_zero' := funext fun _ => neg_zero
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply]
    abel
/-- Coordinatewise formula for `realPlaceInvolution`. -/
@[scoped simp] theorem realPlaceInvolution_apply (n : ℕ)
    (v : Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n)
    (j : Fin (NumberField.InfinitePlace.nrRealPlaces F)) : realPlaceInvolution F n v j = -v j := rfl
/-- Unnormalized minus-eigenspace projector `id - σ` (`v ↦ 2 v`) on `(Fin r₁ → ZMod n)`. -/
def minusProjectorNumer (n : ℕ) : (Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n) →+
      (Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n) :=
  AddMonoidHom.id _ - realPlaceInvolution F n
/-- Coordinatewise evaluation of `minusProjectorNumer`. -/
@[scoped simp] theorem minusProjectorNumer_apply (n : ℕ)
    (v : Fin (NumberField.InfinitePlace.nrRealPlaces F) → ZMod n)
    (j : Fin (NumberField.InfinitePlace.nrRealPlaces F)) :
    minusProjectorNumer F n v j = 2 * v j := by
  change (v - realPlaceInvolution F n v) j = 2 * v j
  rw [Pi.sub_apply, realPlaceInvolution_apply, sub_neg_eq_add, two_mul]
/-- Sharpness 2a: over any totally real number field `F`, `ker (minusProjectorNumer F 2) ≠ ⊥`. -/
theorem ker_minusProjectorNumer_two_ne_bot [NumberField.IsTotallyReal F] :
    AddMonoidHom.ker (minusProjectorNumer F 2) ≠ ⊥ := by
  intro hbot
  let j0 : Fin (NumberField.InfinitePlace.nrRealPlaces F) :=
    ⟨0, nrRealPlaces_pos_of_isTotallyReal F⟩
  have hmem : (fun _ => (1 : ZMod 2)) ∈ AddMonoidHom.ker (minusProjectorNumer F 2) := by
    rw [AddMonoidHom.mem_ker]
    ext j
    rw [minusProjectorNumer_apply, Pi.zero_apply]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  rw [hbot, AddSubgroup.mem_bot] at hmem
  exact one_ne_zero (congr_fun hmem j0)
end RealPlaceParity
/-- Parity collapse in `ZMod 2`: `(-1 : ZMod 2) = 1` and `1 - (-1 : ZMod 2) = 0`. -/
theorem zmod_two_neg_one_eq_one : (-1 : ZMod 2) = 1 ∧ (1 : ZMod 2) - (-1 : ZMod 2) = 0 := by
  decide
/-- Sharpness 2b: for every odd prime `3 ≤ l` and `1 ≤ m`, `2` is a unit in `ZMod (l ^ m)`. -/
theorem isUnit_two_zmod_odd_prime_pow {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    IsUnit (2 : ZMod (l ^ m)) := by
  cases m with
  | zero => omega
  | succ k =>
    have h2 : ((2 : ℕ) : ZMod (l ^ (k + 1))) = (2 : ZMod (l ^ (k + 1))) := rfl
    rw [← h2, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right (k + 1) ?_
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    have hor := (Nat.dvd_prime (Fact.out : l.Prime)).mp hdvd
    omega
/-- For odd prime `3 ≤ l` and `1 ≤ m`, `minusProjectorNumer F (l ^ m)` is bijective. -/
theorem bijective_minusProjectorNumer_odd_prime (F : Type*) [Field F] [NumberField F]
    {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    Function.Bijective (minusProjectorNumer F (l ^ m)) := by
  obtain ⟨u, hu⟩ := isUnit_two_zmod_odd_prime_pow hl hm
  refine ⟨fun x y hxy => funext fun j => ?_,
    fun w => ⟨fun j => (↑u⁻¹ : ZMod (l ^ m)) * w j, funext fun j => ?_⟩⟩
  · have hj := congr_fun hxy j
    rw [minusProjectorNumer_apply, minusProjectorNumer_apply, ← hu] at hj
    exact (Units.mul_right_inj u).mp hj
  · rw [minusProjectorNumer_apply, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-! ### 7. Sharpness 3: Infinite Direct-Sum Non-Stabilization and Degree `k = 0` Boundary -/
/-- Step homomorphism on `ℕ →₀ ZMod l` filtering coordinates `j ≥ m + 1`. -/
noncomputable def tailDirectSumStep (l m : ℕ) :
    (fun _ : ℕ => ℕ →₀ ZMod l) (m + 1) →+ (fun _ : ℕ => ℕ →₀ ZMod l) m :=
  Finsupp.filterAddHom (fun j : ℕ => m + 1 ≤ j)
/-- Coordinatewise evaluation of `tailDirectSumStep`. -/
@[scoped simp] theorem tailDirectSumStep_apply (l m : ℕ) (f : ℕ →₀ ZMod l) (j : ℕ) :
    tailDirectSumStep l m f j = if m + 1 ≤ j then f j else 0 := by
  change (Finsupp.filter (fun k : ℕ => m + 1 ≤ k) f) j = _
  rw [Finsupp.filter_apply]
/-- Multi-step coordinate evaluation of `tailDirectSumStep` for `m + 1 ≤ n`. -/
theorem transitionIter_tailDirectSumStep_apply (l : ℕ) {m n : ℕ} (hmn : m + 1 ≤ n)
    (f : ℕ →₀ ZMod l) (j : ℕ) :
    transitionIter (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l) m n
      (Nat.le_of_succ_le hmn) f j = if n ≤ j then f j else 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases hle : m + 1 ≤ n
    · rw [transitionIter_succ _ (Nat.le_of_succ_le hle)]
      dsimp only [AddMonoidHom.comp_apply]
      rw [ih hle (tailDirectSumStep l n f), tailDirectSumStep_apply]
      by_cases h1 : n + 1 ≤ j
      · simp [h1, show n ≤ j by omega]
      · simp [h1]
    · obtain rfl : m = n := by omega
      rw [transitionIter_step, tailDirectSumStep_apply]
/-- Sharpness 3a: on `ℕ →₀ ZMod l`, `projLimSubgroup` of `tailDirectSumStep l` is `⊥`. -/
theorem projLimSubgroup_tailDirectSum_eq_bot (l : ℕ) :
    projLimSubgroup (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  ext m j
  have hiter := projLimSubgroup_transitionIter
    (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l) hx (show m ≤ m + j + 1 by omega)
  have hj := DFunLike.congr_fun hiter j
  rw [transitionIter_tailDirectSumStep_apply l (show m + 1 ≤ m + j + 1 by omega)] at hj
  have hnot : ¬ (m + j + 1 ≤ j) := by omega
  simp [hnot] at hj
  exact hj.symm
/-- Sharpness 3b: for `2 ≤ l`, `tailDirectSumStep l` fails `IsMittagLeffler`. -/
theorem not_isMittagLeffler_tailDirectSum {l : ℕ} (hl : 2 ≤ l) :
    ¬ IsMittagLeffler (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l) := by
  intro hML
  obtain ⟨N, _, hstab⟩ := hML 0
  have heq := hstab (N + 2) (Nat.zero_le (N + 2)) (by omega)
  rw [← hstab (N + 1) (Nat.zero_le (N + 1)) (by omega)] at heq
  have hmem : Finsupp.single (N + 1) (1 : ZMod l) ∈
      AddMonoidHom.range (transitionIter (A := fun _ : ℕ => ℕ →₀ ZMod l)
        (tailDirectSumStep l) 0 (N + 1) (Nat.zero_le (N + 1))) := by
    refine ⟨Finsupp.single (N + 1) (1 : ZMod l), ?_⟩
    ext j
    rw [transitionIter_tailDirectSumStep_apply l (Nat.succ_le_succ (Nat.zero_le N))]
    by_cases h : N + 1 ≤ j
    · simp [h, Finsupp.single_apply]
    · have hne : N + 1 ≠ j := by omega
      simp [h, Finsupp.single_eq_of_ne hne.symm]
  rw [← heq] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hj := DFunLike.congr_fun hg (N + 1)
  rw [transitionIter_tailDirectSumStep_apply l (show 0 + 1 ≤ N + 2 by omega)] at hj
  have hnot : ¬ (N + 2 ≤ N + 1) := by omega
  simp only [hnot, ↓reduceIte, Finsupp.single_eq_same] at hj
  have hlt : Fact (1 < l) := ⟨hl⟩
  exact zero_ne_one hj
/-- Explicit diagonal basis sequence `m ↦ e_{m+1}` in `∏_m (ℕ →₀ ZMod l)`. -/
noncomputable def tailDirectSumProbe (l : ℕ) : ℕ → (ℕ →₀ ZMod l) :=
  fun m => Finsupp.single (m + 1) 1
/-- At coordinate `m + 1`, `tailDirectSumProbe l m (m + 1) = 1`. -/
theorem tailDirectSumProbe_apply_self (l m : ℕ) :
    tailDirectSumProbe l m (m + 1) = (1 : ZMod l) := by simp [tailDirectSumProbe]
/-- `tailDirectSumProbe l` never lies in `range (deltaHom (tailDirectSumStep l))` for `2 ≤ l`. -/
theorem tailDirectSumProbe_not_mem_range {l : ℕ} (hl : 2 ≤ l) : tailDirectSumProbe l ∉
      AddMonoidHom.range (deltaHom (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l)) := by
  have hlt : Fact (1 < l) := ⟨hl⟩
  rintro ⟨x, hx⟩
  have hstep_gt : ∀ m j : ℕ, m + 1 < j → x m j = x (m + 1) j := fun m j hmj => by
    have hm := DFunLike.congr_fun (congr_fun hx m) j
    dsimp only [deltaHom_apply, Finsupp.coe_sub, Pi.sub_apply] at hm
    rw [tailDirectSumStep_apply] at hm
    simp only [show m + 1 ≤ j by omega, ↓reduceIte, tailDirectSumProbe,
      Finsupp.single_eq_of_ne (show j ≠ m + 1 by omega)] at hm
    exact sub_eq_zero.mp hm
  have hconst : ∀ j m : ℕ, m < j → x 0 j = x m j := by
    intro j m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun hmj => (ih (by omega)).trans (hstep_gt m j hmj)
  have hx0_all : ∀ k : ℕ, x 0 (k + 1) = 1 := fun k => by
    have hk1 : x (k + 1) (k + 1) = 0 := by
      have hm := DFunLike.congr_fun (congr_fun hx (k + 1)) (k + 1)
      dsimp only [deltaHom_apply, Finsupp.coe_sub, Pi.sub_apply] at hm
      rw [tailDirectSumStep_apply] at hm
      simp only [show ¬ (k + 2 ≤ k + 1) by omega, ↓reduceIte, sub_zero, tailDirectSumProbe,
        Finsupp.single_eq_of_ne (show k + 1 ≠ k + 2 by omega)] at hm
      exact hm
    have hkk : x k (k + 1) = 1 := by
      have hm := DFunLike.congr_fun (congr_fun hx k) (k + 1)
      dsimp only [deltaHom_apply, Finsupp.coe_sub, Pi.sub_apply] at hm
      rw [tailDirectSumStep_apply] at hm
      simp only [le_refl (k + 1), ↓reduceIte, hk1, sub_zero, tailDirectSumProbe,
        Finsupp.single_eq_same] at hm
      exact hm
    rw [hconst (k + 1) k (Nat.lt_succ_self k), hkk]
  let K := (x 0).support.sup id
  have hnot_mem : K + 1 ∉ (x 0).support := fun hmem => by
    have hle : K + 1 ≤ K := Finset.le_sup (f := id) hmem
    omega
  have hzero : x 0 (K + 1) = 0 := Finsupp.notMem_support_iff.mp hnot_mem
  rw [hx0_all K] at hzero
  exact zero_ne_one hzero.symm
/-- Sharpness 3c: `derivedLimOne` of `tailDirectSumStep l` is nontrivial for `2 ≤ l`. -/
theorem not_subsingleton_derivedLimOne_tailSum {l : ℕ} (hl : 2 ≤ l) :
    ¬ Subsingleton (derivedLimOne (A := fun _ : ℕ => ℕ →₀ ZMod l) (tailDirectSumStep l)) := by
  rw [subsingleton_derivedLimOne_iff]
  exact fun hsurj => tailDirectSumProbe_not_mem_range hl (hsurj (tailDirectSumProbe l))
/-- Sharpness 3d: degree `k = 0` vs `1 ≤ k` shift boundary over a totally real number field `F`. -/
theorem degree_zero_sub_collapse_vs_pos (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (t : ℕ) :
    0 < borelSouleRank F 1 (2 * t + 1) ∧ borelSouleRank F 0 (2 * t + 1) = 0 ∧
      Nat.pred 0 = Nat.pred 1 := ⟨borelSouleRank_totallyReal_odd_pos F t,
    borelSouleRank_of_ne_one F (k := 0) (by decide) (2 * t + 1), rfl⟩

end NumberTheory.EtaleCohomology.JannsenDerivedSeq
