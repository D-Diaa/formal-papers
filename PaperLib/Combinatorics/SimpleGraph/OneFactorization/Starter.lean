module

public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Admissible
public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Perfect

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Starters in `ZMod n`, Multiplier Symmetry, Patterned Starters, and Exact-Cover Orbits

Starters in `ZMod n`, their induced $1$-factorizations of `⊤ : SimpleGraph (Option (ZMod n))`,
translation and multiplier automorphisms, orbit-reduced perfection, patterned starters, necessary
admissibility conditions on multiplier subgroups, and exact-cover orbit characterizations.

## Main declarations

- `PaperLib.ZMod.IsStarter`, `PaperLib.ZMod.isStarter_def`, `PaperLib.ZMod.isStarter_iff`,
  `PaperLib.ZMod.IsStarter.card_eq`, `PaperLib.ZMod.IsStarter.odd`,
  `PaperLib.ZMod.IsStarter.scalePairFinset`: starters and scaling API.
- `PaperLib.ZMod.IsStarter.partner`, `PaperLib.ZMod.IsStarter.factorPartner`,
  `PaperLib.ZMod.IsStarter.factor`, `PaperLib.ZMod.IsStarter.factor_adj`,
  `PaperLib.ZMod.IsStarter.isKFactorization`: induced $1$-factorization.
- `PaperLib.ZMod.optionAddEquiv`, `PaperLib.ZMod.IsStarter.optionAddEquiv_mem_autGroup`,
  `PaperLib.ZMod.IsStarter.isPerfectOneFactorization_iff`: translation automorphisms and perfection
  test.
- `PaperLib.ZMod.optionMulEquiv`, `PaperLib.ZMod.IsMultiplierInvariant`,
  `PaperLib.ZMod.IsStarter.map_factor_optionMulEquiv`,
  `PaperLib.ZMod.IsStarter.isHamiltonian_sup_mul_iff`,
  `PaperLib.ZMod.IsStarter.isPerfectOneFactorization_iff_of_orbit_reps`,
  `PaperLib.ZMod.IsStarter.areIsomorphicFactorizations_scalePairFinset`: multiplier automorphisms
  and orbit reduction.
- `PaperLib.ZMod.patternedStarter`, `PaperLib.ZMod.isStarter_patternedStarter`,
  `PaperLib.ZMod.patternedStarter_factor_eq_roundRobin`,
  `PaperLib.ZMod.IsStarter.eq_patternedStarter_of_neg_invariant`,
  `PaperLib.ZMod.IsStarter.isUnit_sub_one_of_perfect`,
  `PaperLib.ZMod.not_isPerfectOneFactorization_patternedStarter_of_not_prime`,
  `PaperLib.ZMod.IsStarter.neg_one_notMem_of_perfect`,
  `PaperLib.ZMod.IsStarter.isAdmissibleMultiplier_of_perfect`: patterned starter and necessary
  admissibility results for perfect starters.
- `PaperLib.ZMod.isStarter_and_isMultiplierInvariant_iff_exact_cover`,
  `PaperLib.ZMod.isStarter_and_isMultiplierInvariant_of_basePairs`: exact-cover characterization and
  base-pair constructor.
-/

public section

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Helpers -/

private lemma mul_left_inv_cancel_units {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((u : ZMod n) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma mul_right_inv_cancel_units {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma isUnit_two_of_odd' {n : ℕ} (hodd : Odd n) : IsUnit (2 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr <| (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    fun h ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hodd

private lemma isHamiltonian_congr' {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.IsHamiltonian) (e : G ≃g G') : G'.IsHamiltonian := fun hW ↦ by
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private lemma map_adj_equiv' {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) (u v : V) :
    (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v :=
  _root_.SimpleGraph.map_adj_apply (f := e.toEmbedding) (G := G) (a := u) (b := v)

private lemma card_toFinset_of_not_isDiag {α : Type*} [DecidableEq α] {e : Sym2 α}
    (he : ¬ e.IsDiag) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.mk_isDiag_iff] at he; rw [Sym2.toFinset_mk_eq, Finset.card_pair he]

private lemma biUnion_pairDiffs_pairOrbit_eq_of_mem {n : ℕ} [NeZero n] {U : Subgroup (ZMod n)ˣ}
    {e p : Sym2 (ZMod n)} {d : ZMod n} (hp : p ∈ pairOrbit U e) (hd : d ∈ pairDiffs p) :
    (pairOrbit U e).biUnion pairDiffs = elemOrbit (negOneSubgroup U) d := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [biUnion_pairDiffs_pairOrbit]
    exact (elemOrbit_eq_of_mem (by
      rw [← biUnion_pairDiffs_pairOrbit]; exact Finset.mem_biUnion.mpr ⟨p, hp, hd⟩)).symm

/-! ### Starters in `ZMod n` -/

section StarterDefs

/-- A finite set `S` of unordered pairs in `ZMod n` is a **starter** if every pair is non-diagonal
and avoids `0`, distinct pairs are vertex-disjoint, every nonzero element lies in some pair, and
every nonzero difference arises from a unique pair. -/
def IsStarter {n : ℕ} (S : Finset (Sym2 (ZMod n))) : Prop :=
  (∀ e ∈ S, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e) ∧
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x : ZMod n, x ∈ e₁ → x ∉ e₂) ∧
  (∀ x : ZMod n, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
  (∀ d : ZMod n, d ≠ 0 → ∃! e : Sym2 (ZMod n), e ∈ S ∧ d ∈ pairDiffs e)

/-- Definitional expansion of `PaperLib.ZMod.IsStarter`. -/
theorem isStarter_def {n : ℕ} (S : Finset (Sym2 (ZMod n))) :
    IsStarter S = ((∀ e ∈ S, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x : ZMod n, x ∈ e₁ → x ∉ e₂) ∧
      (∀ x : ZMod n, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
      (∀ d : ZMod n, d ≠ 0 → ∃! e : Sym2 (ZMod n), e ∈ S ∧ d ∈ pairDiffs e)) := by rfl

/-- Logical characterization of `PaperLib.ZMod.IsStarter`. -/
@[grind =] theorem isStarter_iff {n : ℕ} {S : Finset (Sym2 (ZMod n))} :
    IsStarter S ↔ (∀ e ∈ S, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x : ZMod n, x ∈ e₁ → x ∉ e₂) ∧
      (∀ x : ZMod n, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
      (∀ d : ZMod n, d ≠ 0 → ∃! e : Sym2 (ZMod n), e ∈ S ∧ d ∈ pairDiffs e) := by exact Iff.rfl

variable {n : ℕ} {S : Finset (Sym2 (ZMod n))}

/-- Every pair in a starter is non-diagonal. -/
theorem IsStarter.not_isDiag (hS : IsStarter S) {e : Sym2 (ZMod n)} (he : e ∈ S) :
    ¬ e.IsDiag := by exact (hS.1 e he).1

/-- No pair in a starter contains `0`. -/
theorem IsStarter.zero_notMem (hS : IsStarter S) {e : Sym2 (ZMod n)} (he : e ∈ S) :
    (0 : ZMod n) ∉ e := by exact (hS.1 e he).2

/-- Distinct pairs in a starter are vertex-disjoint. -/
theorem IsStarter.disjoint_of_ne (hS : IsStarter S) {e₁ e₂ : Sym2 (ZMod n)}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hne : e₁ ≠ e₂) {x : ZMod n} (hx : x ∈ e₁) : x ∉ e₂ := by
  exact hS.2.1 e₁ he₁ e₂ he₂ hne x hx

/-- Every nonzero element of `ZMod n` lies in a unique pair of a starter `S`. -/
theorem IsStarter.existsUnique_mem (hS : IsStarter S) {x : ZMod n} (hx : x ≠ 0) :
    ∃! e : Sym2 (ZMod n), e ∈ S ∧ x ∈ e := by
  obtain ⟨e, he, hxe⟩ := hS.2.2.1 x hx
  exact ⟨e, ⟨he, hxe⟩, fun e' ⟨he', hxe'⟩ ↦ by
    by_contra hne; exact hS.disjoint_of_ne he' he hne hxe' hxe⟩

/-- Every nonzero difference in `ZMod n` arises from a unique pair in a starter `S`. -/
theorem IsStarter.existsUnique_diff (hS : IsStarter S) {d : ZMod n} (hd : d ≠ 0) :
    ∃! e : Sym2 (ZMod n), e ∈ S ∧ d ∈ pairDiffs e := by exact hS.2.2.2 d hd

/-- Scaling a starter `S` in `ZMod n` by a unit `u : (ZMod n)ˣ` yields a starter. -/
theorem IsStarter.scalePairFinset (hS : IsStarter S) (u : (ZMod n)ˣ) :
    IsStarter (PaperLib.ZMod.scalePairFinset u S) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ ↦ ?_, fun x hx ↦ ?_, fun d hd ↦ ?_⟩
  · rw [mem_scalePairFinset_iff] at he
    exact ⟨fun h ↦ hS.not_isDiag he (by simpa using h),
      fun h ↦ hS.zero_notMem he (by simpa using h)⟩
  · rw [mem_scalePairFinset_iff] at he₁ he₂
    exact hS.disjoint_of_ne he₁ he₂ (fun h ↦ hne (scalePair_injective u⁻¹ h))
      (by rw [mem_scalePair_iff, inv_inv, mul_right_inv_cancel_units]; exact hx₁)
      (by rw [mem_scalePair_iff, inv_inv, mul_right_inv_cancel_units]; exact hx₂)
  · obtain ⟨e, he, hxe⟩ := hS.2.2.1 _ (fun h ↦ hx (u⁻¹.isUnit.mul_right_eq_zero.mp h))
    exact ⟨scalePair u e, (mem_scalePairFinset_iff u S _).mpr (by simpa using he),
      by rw [mem_scalePair_iff]; exact hxe⟩
  · obtain ⟨e, ⟨he, hde⟩, huniq⟩ :=
      hS.existsUnique_diff (fun h ↦ hd (u⁻¹.isUnit.mul_right_eq_zero.mp h))
    refine ⟨scalePair u e, ⟨(mem_scalePairFinset_iff u S _).mpr (by simpa using he),
      by rw [pairDiffs_scalePair, Finset.mem_image]
         exact ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) * d, hde, mul_right_inv_cancel_units u d⟩⟩, ?_⟩
    rintro e' ⟨he', hde'⟩; rw [mem_scalePairFinset_iff] at he'
    have heq := huniq (scalePair u⁻¹ e') ⟨he', by
      rw [pairDiffs_scalePair, Finset.mem_image]; exact ⟨d, hde', rfl⟩⟩
    simp [← heq]

section StarterCard
variable [NeZero n]
/-- Twice the cardinality of a starter in `ZMod n` equals `n - 1`. -/
theorem IsStarter.card_eq (hS : IsStarter S) : 2 * S.card = n - 1 := by
  have hbi : S.biUnion Sym2.toFinset = Finset.univ.erase (0 : ZMod n) := by
    ext x
    simp only [Finset.mem_biUnion, Sym2.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨e, he, hxe⟩ h0 ↦ hS.zero_notMem he (h0 ▸ hxe), fun hx ↦ hS.2.2.1 x hx⟩
  have hdisj : (S : Set (Sym2 (ZMod n))).PairwiseDisjoint Sym2.toFinset := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hS.disjoint_of_ne he₁ he₂ hne (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂)
  have hcard : (Finset.univ.erase (0 : ZMod n)).card = ∑ e ∈ S, e.toFinset.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
  have hsum : ∑ e ∈ S, e.toFinset.card = 2 * S.card := by
    rw [Finset.sum_congr rfl fun e he ↦ card_toFinset_of_not_isDiag (hS.not_isDiag he),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have herase : (Finset.univ.erase (0 : ZMod n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

/-- The cardinality of a starter in `ZMod n` is `(n - 1) / 2`. -/
theorem IsStarter.card_eq_div_two (hS : IsStarter S) : S.card = (n - 1) / 2 := by
  have := hS.card_eq; omega

/-- If `ZMod n` admits a starter (with `n ≠ 0`), then `n` is odd. -/
theorem IsStarter.odd (hS : IsStarter S) : Odd n := by
  have hpos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hc := hS.card_eq; exact ⟨S.card, by omega⟩
end StarterCard
end StarterDefs

/-! ### Partner Involution and Induced 1-Factorization -/
section InducedFactorization
variable {n : ℕ} {S : Finset (Sym2 (ZMod n))}

/-- The partner involution of a starter `S` on `ZMod n`, sending `0 ↦ 0` and each nonzero `x` to
the unique `y` with `s(x, y) ∈ S`. -/
noncomputable def IsStarter.partner (hS : IsStarter S) (x : ZMod n) : ZMod n :=
  if hx : x = 0 then 0 else Sym2.Mem.other (hS.2.2.1 x hx).choose_spec.2

/-- The starter partner of `0` is `0`. -/
@[simp] theorem IsStarter.partner_zero (hS : IsStarter S) : hS.partner 0 = 0 := by
  simp [IsStarter.partner]

/-- For nonzero `x`, the unordered pair `s(x, hS.partner x)` belongs to `S`. -/
theorem IsStarter.mk_partner_mem (hS : IsStarter S) {x : ZMod n} (hx : x ≠ 0) :
    s(x, hS.partner x) ∈ S := by
  simp only [IsStarter.partner, hx, ↓reduceDIte]
  rw [Sym2.other_spec]; exact (hS.2.2.1 x hx).choose_spec.1

/-- For nonzero `x`, `hS.partner x = y` if and only if `s(x, y) ∈ S`. -/
theorem IsStarter.partner_eq_iff (hS : IsStarter S) {x y : ZMod n} (hx : x ≠ 0) :
    hS.partner x = y ↔ s(x, y) ∈ S := by
  refine ⟨fun h ↦ h ▸ hS.mk_partner_mem hx, fun hxy ↦ ?_⟩
  have huniq := (hS.existsUnique_mem hx).unique
    ⟨hS.mk_partner_mem hx, Sym2.mem_mk_left _ _⟩ ⟨hxy, Sym2.mem_mk_left _ _⟩
  rw [Sym2.eq_iff] at huniq; exact huniq.elim And.right fun ⟨h1, h2⟩ ↦ h2.trans h1

/-- For nonzero `x`, `hS.partner x` is nonzero. -/
theorem IsStarter.partner_ne_zero (hS : IsStarter S) {x : ZMod n} (hx : x ≠ 0) :
    hS.partner x ≠ 0 := fun h0 ↦
  hS.zero_notMem (hS.mk_partner_mem hx) (h0 ▸ Sym2.mem_mk_right x (hS.partner x))

/-- For nonzero `x`, `hS.partner x ≠ x`. -/
theorem IsStarter.partner_ne_self (hS : IsStarter S) {x : ZMod n} (hx : x ≠ 0) :
    hS.partner x ≠ x := fun hEq ↦
  hS.not_isDiag (hS.mk_partner_mem hx) (Sym2.mk_isDiag_iff.mpr hEq.symm)

/-- The starter partner map is an involution on `ZMod n`. -/
@[simp] theorem IsStarter.partner_partner (hS : IsStarter S) (x : ZMod n) :
    hS.partner (hS.partner x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [hS.partner_eq_iff (hS.partner_ne_zero hx), Sym2.eq_swap]; exact hS.mk_partner_mem hx

/-- The difference map `x ↦ x - hS.partner x` is injective on `ZMod n`. -/
theorem IsStarter.partner_sub_injective [NeZero n] (hS : IsStarter S) :
    Function.Injective (fun x : ZMod n ↦ x - hS.partner x) := by
  intro x y hxy; dsimp only at hxy
  by_cases hx : x = 0
  · subst hx; simp only [partner_zero, sub_self] at hxy
    by_contra hy; exact hS.partner_ne_self (Ne.symm hy) (sub_eq_zero.mp hxy.symm).symm
  · by_cases hy : y = 0
    · subst hy; simp only [partner_zero, sub_self] at hxy
      exact absurd (sub_eq_zero.mp hxy).symm (hS.partner_ne_self hx)
    · have hd0 : x - hS.partner x ≠ 0 := sub_ne_zero.mpr (hS.partner_ne_self hx).symm
      have heq := (hS.existsUnique_diff hd0).unique
        ⟨hS.mk_partner_mem hx, by simp⟩ ⟨hS.mk_partner_mem hy, by rw [hxy]; simp⟩
      rw [Sym2.eq_iff] at heq
      exact heq.elim And.left fun ⟨h1, h2⟩ ↦ absurd
        ((isUnit_two_of_odd' hS.odd).mul_right_eq_zero.mp (by linear_combination hxy + h1 - h2)) hd0

/-- The `1`-factor partner involution `factorPartner i` on `Option (ZMod n)` induced by a starter
`S` and translate `i : ZMod n`. -/
noncomputable def IsStarter.factorPartner (hS : IsStarter S) (i : ZMod n) :
    Option (ZMod n) → Option (ZMod n)
  | none => some i
  | some x => if x = i then none else some (hS.partner (x - i) + i)

/-- `factorPartner i` maps `none` to `some i`. -/
@[simp] theorem IsStarter.factorPartner_none (hS : IsStarter S) (i : ZMod n) :
    hS.factorPartner i none = some i := by rfl

/-- `factorPartner i` maps `some i` to `none`. -/
@[simp] theorem IsStarter.factorPartner_some_self (hS : IsStarter S) (i : ZMod n) :
    hS.factorPartner i (some i) = none := by simp [IsStarter.factorPartner]

/-- For `x ≠ i`, `factorPartner i (some x) = some (hS.partner (x - i) + i)`. -/
theorem IsStarter.factorPartner_some_of_ne (hS : IsStarter S) {i x : ZMod n} (hxi : x ≠ i) :
    hS.factorPartner i (some x) = some (hS.partner (x - i) + i) := by
  simp [IsStarter.factorPartner, hxi]

/-- For every `i : ZMod n`, `hS.factorPartner i` is a `1`-factor of
`⊤ : SimpleGraph (Option (ZMod n))`. -/
theorem IsStarter.isOneFactor_factorPartner (hS : IsStarter S) (i : ZMod n) :
    (⊤ : SimpleGraph (Option (ZMod n))).IsOneFactor (hS.factorPartner i) := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rcases v with _ | x
    · simp
    · by_cases hxi : x = i
      · subst hxi; simp
      · have hne : hS.partner (x - i) + i ≠ i := fun h ↦
          hS.partner_ne_zero (sub_ne_zero.mpr hxi) (by linear_combination h)
        rw [hS.factorPartner_some_of_ne hxi, hS.factorPartner_some_of_ne hne]
        simp [hS.partner_partner]
  · rcases v with _ | x
    · simp
    · by_cases hxi : x = i
      · subst hxi; simp
      · rw [hS.factorPartner_some_of_ne hxi]
        exact fun h ↦ hS.partner_ne_self (sub_ne_zero.mpr hxi)
          (by linear_combination -(Option.some.inj h))

/-- The `i`-th `1`-factor `F_i` of `⊤ : SimpleGraph (Option (ZMod n))` induced by a starter `S`. -/
noncomputable def IsStarter.factor (hS : IsStarter S) (i : ZMod n) :
    SimpleGraph (Option (ZMod n)) := (hS.isOneFactor_factorPartner i).toSimpleGraph

/-- Adjacency in `hS.factor i` between `some x` and `some y` holds iff `s(x - i, y - i) ∈ S`. -/
@[simp] theorem IsStarter.factor_adj_some_some (hS : IsStarter S) (i x y : ZMod n) :
    (hS.factor i).Adj (some x) (some y) ↔ s(x - i, y - i) ∈ S := by
  change hS.factorPartner i (some x) = some y ↔ s(x - i, y - i) ∈ S
  by_cases hxi : x = i
  · subst hxi; simp only [factorPartner_some_self, reduceCtorEq, sub_self, false_iff]
    exact fun h ↦ hS.zero_notMem h (Sym2.mem_mk_left _ _)
  · rw [hS.factorPartner_some_of_ne hxi, Option.some.injEq, ← eq_sub_iff_add_eq,
      hS.partner_eq_iff (sub_ne_zero.mpr hxi)]

/-- Adjacency in `hS.factor i` between `none` and `some x` holds iff `x = i`. -/
@[simp] theorem IsStarter.factor_adj_none_some (hS : IsStarter S) (i x : ZMod n) :
    (hS.factor i).Adj none (some x) ↔ x = i := by
  change hS.factorPartner i none = some x ↔ x = i; simp [eq_comm]

/-- Adjacency in `hS.factor i` between `some x` and `none` holds iff `x = i`. -/
@[simp] theorem IsStarter.factor_adj_some_none (hS : IsStarter S) (i x : ZMod n) :
    (hS.factor i).Adj (some x) none ↔ x = i := by
  rw [SimpleGraph.adj_comm, hS.factor_adj_none_some]

/-- `none` is never adjacent to `none` in `hS.factor i`. -/
theorem IsStarter.not_factor_adj_none_none (hS : IsStarter S) (i : ZMod n) :
    ¬ (hS.factor i).Adj none none := (hS.factor i).loopless.irrefl none

/-- Complete case-split characterization of adjacency in `hS.factor i`. -/
theorem IsStarter.factor_adj (hS : IsStarter S) (i : ZMod n) (u v : Option (ZMod n)) :
    (hS.factor i).Adj u v ↔
      (u = none ∧ v = some i) ∨ (u = some i ∧ v = none) ∨
        ∃ x y : ZMod n, u = some x ∧ v = some y ∧ s(x - i, y - i) ∈ S := by
  rcases u with _ | x <;> rcases v with _ | y <;> simp [eq_comm]

/-- The family `hS.factor` induced by a starter `S` in `ZMod n` is a `1`-factorization of
`⊤ : SimpleGraph (Option (ZMod n))`. -/
theorem IsStarter.isKFactorization [NeZero n] (hS : IsStarter S) :
    (⊤ : SimpleGraph (Option (ZMod n))).IsKFactorization 1 hS.factor := by
  refine ⟨fun i ↦ (hS.isOneFactor_factorPartner i).isKFactor_toSimpleGraph, ?_, ?_⟩
  · intro i j hij; rw [SimpleGraph.disjoint_left]; intro u v hiu hjv
    rcases u with _ | x <;> rcases v with _ | y
    · exact hS.not_factor_adj_none_none i hiu
    · rw [hS.factor_adj_none_some] at hiu hjv; exact hij (hiu.symm.trans hjv)
    · rw [hS.factor_adj_some_none] at hiu hjv; exact hij (hiu.symm.trans hjv)
    · rw [hS.factor_adj_some_some] at hiu hjv
      have hp1 := (hS.partner_eq_iff fun h ↦ hS.zero_notMem hiu (h ▸ Sym2.mem_mk_left _ _)).mpr hiu
      have hp2 := (hS.partner_eq_iff fun h ↦ hS.zero_notMem hjv (h ▸ Sym2.mem_mk_left _ _)).mpr hjv
      have hdiff : (x - i) - hS.partner (x - i) = (x - j) - hS.partner (x - j) := by
        rw [hp1, hp2]; ring
      exact hij (by linear_combination -(hS.partner_sub_injective hdiff))
  · refine le_antisymm (iSup_le fun _ ↦ le_top) fun u v huv ↦ ?_
    rw [SimpleGraph.iSup_adj]
    rcases u with _ | x <;> rcases v with _ | y
    · exact absurd rfl huv
    · exact ⟨y, (hS.factor_adj_none_some y y).mpr rfl⟩
    · exact ⟨x, (hS.factor_adj_some_none x x).mpr rfl⟩
    · have hxy : x ≠ y := fun h ↦ huv (congrArg some h)
      obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card
        (fun a : ZMod n ↦ a - hS.partner a)).mpr ⟨hS.partner_sub_injective, rfl⟩).2 (x - y)
      have ha0 : a ≠ 0 := fun h0 ↦ by
        subst h0; simp only [partner_zero, sub_self] at ha; exact hxy (sub_eq_zero.mp ha.symm)
      refine ⟨x - a, (hS.factor_adj_some_some (x - a) x y).mpr ?_⟩
      rw [show x - (x - a) = a by ring, show y - (x - a) = hS.partner a by linear_combination ha]
      exact hS.mk_partner_mem ha0

end InducedFactorization

/-! ### Translation Automorphisms and Perfection Criterion -/
section TranslationSymmetry
variable {n : ℕ}

/-- Translation permutation on `Option (ZMod n)` fixing `none` and mapping
`some x ↦ some (x + a)`. -/
def optionAddEquiv (a : ZMod n) : Option (ZMod n) ≃ Option (ZMod n) :=
  Equiv.optionCongr (Equiv.addRight a)

/-- `optionAddEquiv a` fixes `none`. -/
@[simp, grind =] theorem optionAddEquiv_none (a : ZMod n) : optionAddEquiv a none = none := by rfl

/-- `optionAddEquiv a` maps `some x` to `some (x + a)`. -/
@[simp, grind =] theorem optionAddEquiv_some (a x : ZMod n) :
    optionAddEquiv a (some x) = some (x + a) := by rfl

/-- `optionAddEquiv 0` is the identity equivalence. -/
@[simp] theorem optionAddEquiv_zero : optionAddEquiv (0 : ZMod n) = Equiv.refl _ := by
  ext v; rcases v with _ | x <;> simp

/-- Composition of `optionAddEquiv` adds translation offsets. -/
@[simp] theorem optionAddEquiv_trans (a b : ZMod n) :
    (optionAddEquiv a).trans (optionAddEquiv b) = optionAddEquiv (a + b) := by
  ext v; rcases v with _ | x <;> simp [add_assoc]

/-- The inverse of `optionAddEquiv a` is `optionAddEquiv (-a)`. -/
@[simp] theorem optionAddEquiv_symm (a : ZMod n) :
    (optionAddEquiv a).symm = optionAddEquiv (-a) := by
  refine Equiv.ext fun v ↦ match v with
    | none => rfl
    | some x => by change some ((Equiv.addRight a).symm x) = some (x + -a); simp

/-- Translation by `a` maps `hS.factor i` onto `hS.factor (i + a)`. -/
theorem IsStarter.map_factor_optionAddEquiv {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (a i : ZMod n) :
    (hS.factor i).map (optionAddEquiv a).toEmbedding = hS.factor (i + a) := by
  ext u v
  obtain ⟨u', rfl⟩ := (optionAddEquiv a).surjective u
  obtain ⟨v', rfl⟩ := (optionAddEquiv a).surjective v
  rw [map_adj_equiv']
  rcases u' with _ | x <;> rcases v' with _ | y <;> simp

/-- Every translation `optionAddEquiv a` lies in
`PaperLib.SimpleGraph.factorizationAutGroup hS.factor`. -/
theorem IsStarter.optionAddEquiv_mem_autGroup {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (a : ZMod n) :
    optionAddEquiv a ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor := by
  rw [PaperLib.SimpleGraph.mem_factorizationAutGroup_iff]; ext K
  simp only [Set.mem_range, hS.map_factor_optionAddEquiv]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + a, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j - a, by simpa using hj⟩⟩

/-- Graph isomorphism `hS.factor i ⊔ hS.factor j ≃g hS.factor 0 ⊔ hS.factor (j - i)` induced by
translation by `-i`. -/
def IsStarter.isoSupFactorSub {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (i j : ZMod n) :
    (hS.factor i ⊔ hS.factor j) ≃g (hS.factor 0 ⊔ hS.factor (j - i)) where
  toEquiv := optionAddEquiv (-i)
  map_rel_iff' {u v} := by
    have h1 := hS.map_factor_optionAddEquiv (-i) i
    have h2 := hS.map_factor_optionAddEquiv (-i) j
    rw [add_neg_cancel] at h1; rw [← sub_eq_add_neg] at h2
    rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.sup_adj, ← h1, ← h2,
      map_adj_equiv', map_adj_equiv']

/-- Graph isomorphism `hS.factor 0 ⊔ hS.factor d ≃g hS.factor 0 ⊔ hS.factor (-d)` induced by
translation by `-d`. -/
def IsStarter.isoSupFactorNeg {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (d : ZMod n) :
    (hS.factor 0 ⊔ hS.factor d) ≃g (hS.factor 0 ⊔ hS.factor (-d)) where
  toEquiv := optionAddEquiv (-d)
  map_rel_iff' {u v} := by
    have h1 := hS.map_factor_optionAddEquiv (-d) 0
    have h2 := hS.map_factor_optionAddEquiv (-d) d
    rw [zero_add] at h1; rw [add_neg_cancel] at h2
    rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.sup_adj, ← h1, ← h2,
      map_adj_equiv', map_adj_equiv', or_comm]

/-- The `1`-factorization induced by a starter `S` in `ZMod n` is perfect if and only if
`hS.factor 0 ⊔ hS.factor d` is Hamiltonian for every nonzero `d : ZMod n`. -/
theorem IsStarter.isPerfectOneFactorization_iff [NeZero n] {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) :
    PaperLib.SimpleGraph.IsPerfectOneFactorization
        (⊤ : SimpleGraph (Option (ZMod n))) hS.factor ↔
      ∀ d : ZMod n, d ≠ 0 → (hS.factor 0 ⊔ hS.factor d).IsHamiltonian := by
  rw [PaperLib.SimpleGraph.isPerfectOneFactorization_iff, and_iff_right hS.isKFactorization]
  exact ⟨fun h d hd ↦ h hd.symm, fun h i j hij ↦
    isHamiltonian_congr' (h (j - i) (sub_ne_zero.mpr hij.symm)) (hS.isoSupFactorSub i j).symm⟩
end TranslationSymmetry

/-! ### Multiplier Symmetry -/
section MultiplierSymmetry
variable {n : ℕ}

/-- Multiplication permutation on `Option (ZMod n)` fixing `none` and mapping
`some x ↦ some ((u : ZMod n) * x)`. -/
def optionMulEquiv (u : (ZMod n)ˣ) : Option (ZMod n) ≃ Option (ZMod n) :=
  Equiv.optionCongr (Units.mulLeft u)

/-- `optionMulEquiv u` fixes `none`. -/
@[simp, grind =] theorem optionMulEquiv_none (u : (ZMod n)ˣ) :
    optionMulEquiv u none = none := by rfl

/-- `optionMulEquiv u` maps `some x` to `some ((u : ZMod n) * x)`. -/
@[simp, grind =] theorem optionMulEquiv_some (u : (ZMod n)ˣ) (x : ZMod n) :
    optionMulEquiv u (some x) = some ((u : ZMod n) * x) := by rfl

/-- `optionMulEquiv 1` is the identity equivalence. -/
@[simp] theorem optionMulEquiv_one : optionMulEquiv (1 : (ZMod n)ˣ) = Equiv.refl _ := by
  ext v; rcases v with _ | x <;> simp

/-- Composition of `optionMulEquiv` multiplies the units. -/
@[simp] theorem optionMulEquiv_trans (u v : (ZMod n)ˣ) :
    (optionMulEquiv u).trans (optionMulEquiv v) = optionMulEquiv (v * u) := by
  ext w; rcases w with _ | x <;> simp [mul_assoc]

/-- Product of `optionMulEquiv` in `Equiv.Perm` multiplies the units. -/
@[simp] theorem optionMulEquiv_mul (u v : (ZMod n)ˣ) :
    optionMulEquiv (u * v) = optionMulEquiv u * optionMulEquiv v := by
  ext w; rcases w with _ | x <;> simp [Equiv.Perm.mul_apply, mul_assoc]

/-- The inverse of `optionMulEquiv u` is `optionMulEquiv u⁻¹`. -/
@[simp] theorem optionMulEquiv_symm (u : (ZMod n)ˣ) :
    (optionMulEquiv u).symm = optionMulEquiv u⁻¹ := by
  exact Equiv.ext fun w ↦ match w with | none => rfl | some _ => rfl

/-- A set of pairs `S` in `ZMod n` is **`U`-invariant** (multiplier-invariant under a subgroup
`U ≤ (ZMod n)ˣ`) if `PaperLib.ZMod.scalePairFinset u S = S` for all `u ∈ U`. -/
def IsMultiplierInvariant (U : Subgroup (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) : Prop :=
  ∀ u ∈ U, PaperLib.ZMod.scalePairFinset u S = S

/-- Definitional expansion of `PaperLib.ZMod.IsMultiplierInvariant`. -/
theorem isMultiplierInvariant_def (U : Subgroup (ZMod n)ˣ) (S : Finset (Sym2 (ZMod n))) :
    IsMultiplierInvariant U S = (∀ u ∈ U, PaperLib.ZMod.scalePairFinset u S = S) := by rfl

/-- Logical characterization of `PaperLib.ZMod.IsMultiplierInvariant`. -/
@[grind =] theorem isMultiplierInvariant_iff {U : Subgroup (ZMod n)ˣ}
    {S : Finset (Sym2 (ZMod n))} :
    IsMultiplierInvariant U S ↔ ∀ u ∈ U, PaperLib.ZMod.scalePairFinset u S = S := by exact Iff.rfl

/-- Transporting `hS.factor i` along `optionMulEquiv u` gives
`(hS.scalePairFinset u).factor (u * i)`. -/
theorem IsStarter.map_factor_optionMulEquiv_scale {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (u : (ZMod n)ˣ) (i : ZMod n) :
    (hS.factor i).map (optionMulEquiv u).toEmbedding =
      (hS.scalePairFinset u).factor ((u : ZMod n) * i) := by
  ext a b
  obtain ⟨a', rfl⟩ := (optionMulEquiv u).surjective a
  obtain ⟨b', rfl⟩ := (optionMulEquiv u).surjective b
  rw [map_adj_equiv']
  rcases a' with _ | x <;> rcases b' with _ | y
  · simp
  · simp [u.isUnit.mul_right_injective.eq_iff]
  · simp [u.isUnit.mul_right_injective.eq_iff]
  · simp only [optionMulEquiv_some, factor_adj_some_some, mem_scalePairFinset_iff, scalePair_mk]
    rw [← mul_sub, ← mul_sub, mul_left_inv_cancel_units, mul_left_inv_cancel_units]

/-- Scaling a starter `S` by a unit `c : (ZMod n)ˣ` induces an isomorphic `1`-factorization. -/
theorem IsStarter.areIsomorphicFactorizations_scalePairFinset
    {S : Finset (Sym2 (ZMod n))} (hS : IsStarter S) (c : (ZMod n)ˣ) :
    PaperLib.SimpleGraph.AreIsomorphicFactorizations
      hS.factor (hS.scalePairFinset c).factor := by
  exact PaperLib.SimpleGraph.areIsomorphicFactorizations_iff.mpr
    ⟨⟨optionMulEquiv c, Units.mulLeft c, fun i a b ↦ by
      rw [← map_adj_equiv' (hS.factor i) (optionMulEquiv c) a b,
        hS.map_factor_optionMulEquiv_scale c i]; rfl⟩⟩

/-- If `PaperLib.ZMod.scalePairFinset u S = S`, then `optionMulEquiv u` maps `hS.factor i` onto
`hS.factor (u * i)`. -/
theorem IsStarter.map_factor_optionMulEquiv {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) {u : (ZMod n)ˣ} (hu : PaperLib.ZMod.scalePairFinset u S = S) (i : ZMod n) :
    (hS.factor i).map (optionMulEquiv u).toEmbedding = hS.factor ((u : ZMod n) * i) := by
  have h := hS.map_factor_optionMulEquiv_scale u i
  ext a b; rw [h]
  rcases a with _ | x <;> rcases b with _ | y <;> simp [hu]

/-- If `PaperLib.ZMod.scalePairFinset u S = S`, then `optionMulEquiv u` belongs to
`PaperLib.SimpleGraph.factorizationAutGroup hS.factor`. -/
theorem IsStarter.optionMulEquiv_mem_autGroup {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) {u : (ZMod n)ˣ} (hu : PaperLib.ZMod.scalePairFinset u S = S) :
    optionMulEquiv u ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor := by
  rw [PaperLib.SimpleGraph.mem_factorizationAutGroup_iff]; ext K
  simp only [Set.mem_range, hS.map_factor_optionMulEquiv hu]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(u : ZMod n) * i, hi⟩, fun ⟨j, hj⟩ ↦
    ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) * j, by rw [mul_right_inv_cancel_units]; exact hj⟩⟩

/-- Graph isomorphism `hS.factor 0 ⊔ hS.factor d ≃g hS.factor 0 ⊔ hS.factor (u * d)` for a
multiplier `u` preserving `S`. -/
def IsStarter.isoSupFactorMul {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) {u : (ZMod n)ˣ} (hu : PaperLib.ZMod.scalePairFinset u S = S) (d : ZMod n) :
    (hS.factor 0 ⊔ hS.factor d) ≃g (hS.factor 0 ⊔ hS.factor ((u : ZMod n) * d)) where
  toEquiv := optionMulEquiv u
  map_rel_iff' {a b} := by
    have h0 := hS.map_factor_optionMulEquiv hu 0
    have hd := hS.map_factor_optionMulEquiv hu d
    rw [mul_zero] at h0; rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.sup_adj]
    conv_lhs => rw [← h0, ← hd]
    rw [map_adj_equiv', map_adj_equiv']

/-- If `PaperLib.ZMod.scalePairFinset u S = S`, then `hS.factor 0 ⊔ hS.factor d` is Hamiltonian if
and only if `hS.factor 0 ⊔ hS.factor (u * d)` is Hamiltonian. -/
theorem IsStarter.isHamiltonian_sup_mul_iff [NeZero n] {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) {u : (ZMod n)ˣ} (hu : PaperLib.ZMod.scalePairFinset u S = S) (d : ZMod n) :
    (hS.factor 0 ⊔ hS.factor d).IsHamiltonian ↔
      (hS.factor 0 ⊔ hS.factor ((u : ZMod n) * d)).IsHamiltonian := by
  exact ⟨fun h ↦ isHamiltonian_congr' h (hS.isoSupFactorMul hu d),
   fun h ↦ isHamiltonian_congr' h (hS.isoSupFactorMul hu d).symm⟩

/-- **Orbit-reduced perfection criterion**: if `S` is a `U`-invariant starter and `D` meets every
`⟨-1, U⟩`-orbit on `ZMod n \ {0}` (with all elements of `D` nonzero), then `hS.factor` is perfect
if and only if `hS.factor 0 ⊔ hS.factor d` is Hamiltonian for every `d ∈ D`. -/
theorem IsStarter.isPerfectOneFactorization_iff_of_orbit_reps [NeZero n]
    {U : Subgroup (ZMod n)ˣ} {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (hU : IsMultiplierInvariant U S)
    {D : Set (ZMod n)} (hD_ne : ∀ d ∈ D, d ≠ 0)
    (hD_cover : ∀ x : ZMod n, x ≠ 0 → ∃ d ∈ D, x ∈ elemOrbit (negOneSubgroup U) d) :
    PaperLib.SimpleGraph.IsPerfectOneFactorization
        (⊤ : SimpleGraph (Option (ZMod n))) hS.factor ↔
      ∀ d ∈ D, (hS.factor 0 ⊔ hS.factor d).IsHamiltonian := by
  rw [hS.isPerfectOneFactorization_iff]
  refine ⟨fun h d hd ↦ h d (hD_ne d hd), fun h x hx ↦ ?_⟩
  obtain ⟨d, hdD, hxOrb⟩ := hD_cover x hx
  obtain ⟨g, hg, rfl⟩ := mem_elemOrbit_iff.mp hxOrb
  rcases mem_negOneSubgroup_iff.mp hg with hgU | hngU
  · exact (hS.isHamiltonian_sup_mul_iff (hU g hgU) d).mp (h d hdD)
  · simpa [Units.val_neg] using isHamiltonian_congr'
      ((hS.isHamiltonian_sup_mul_iff (hU (-g) hngU) d).mp (h d hdD)) (hS.isoSupFactorNeg _)
end MultiplierSymmetry

/-! ### Patterned Starter and Necessary Conditions for Perfect Starters -/
section PatternedAndNecessity

/-- The **patterned starter** in `ZMod n`: `{{x, -x} | x ∈ ZMod n \ {0}}`. -/
def patternedStarter (n : ℕ) [NeZero n] : Finset (Sym2 (ZMod n)) :=
  (Finset.univ.erase (0 : ZMod n)).image (fun x : ZMod n ↦ s(x, -x))

/-- Unfolding identity for `PaperLib.ZMod.patternedStarter`. -/
theorem patternedStarter_def (n : ℕ) [NeZero n] :
    patternedStarter n =
      (Finset.univ.erase (0 : ZMod n)).image (fun x : ZMod n ↦ s(x, -x)) := by rfl

/-- Membership characterization for `PaperLib.ZMod.patternedStarter`. -/
@[grind =] theorem mem_patternedStarter_iff {n : ℕ} [NeZero n] {e : Sym2 (ZMod n)} :
    e ∈ patternedStarter n ↔ ∃ x : ZMod n, x ≠ 0 ∧ s(x, -x) = e := by simp [patternedStarter]

/-- For odd `n` (`n ≠ 0`), `patternedStarter n` is a starter in `ZMod n`. -/
theorem isStarter_patternedStarter {n : ℕ} [NeZero n] (hodd : Odd n) :
    IsStarter (patternedStarter n) := by
  have h2 : IsUnit (2 : ZMod n) := isUnit_two_of_odd' hodd
  refine ⟨?_, ?_, fun x hx ↦ ⟨s(x, -x), mem_patternedStarter_iff.mpr ⟨x, hx, rfl⟩,
    Sym2.mem_mk_left x (-x)⟩, ?_⟩
  · intro e he; obtain ⟨x, hx, rfl⟩ := mem_patternedStarter_iff.mp he
    refine ⟨Sym2.mk_isDiag_iff.not.mpr fun heq ↦
        hx (h2.mul_right_eq_zero.mp (by linear_combination heq)), ?_⟩
    rw [Sym2.mem_iff]; push Not; exact ⟨hx.symm, fun h ↦ hx (neg_eq_zero.mp h.symm)⟩
  · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
    obtain ⟨x, _, rfl⟩ := mem_patternedStarter_iff.mp he₁
    obtain ⟨y, _, rfl⟩ := mem_patternedStarter_iff.mp he₂
    rw [Sym2.mem_iff] at hz₁ hz₂; apply hne
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · rw [h]
    · rw [h, neg_neg, Sym2.eq_swap]
    · rw [← h, neg_neg, Sym2.eq_swap]
    · rw [neg_inj.mp h]
  · intro d hd
    let u2 : (ZMod n)ˣ := h2.unit
    let x : ZMod n := ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) * d
    have h2x : (2 : ZMod n) * x = d := mul_right_inv_cancel_units u2 d
    have hx0 : x ≠ 0 := fun h0 ↦ hd (by rw [← h2x, h0, mul_zero])
    refine ⟨s(x, -x), ⟨mem_patternedStarter_iff.mpr ⟨x, hx0, rfl⟩, ?_⟩, ?_⟩
    · rw [pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (by linear_combination -h2x)
    · rintro e ⟨he, hde⟩; obtain ⟨y, _, rfl⟩ := mem_patternedStarter_iff.mp he
      rw [pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton] at hde
      rcases hde with h | h
      · rw [h2.mul_left_cancel (show (2 : ZMod n) * y = (2 : ZMod n) * x by
          linear_combination -h2x - h)]
      · rw [← h2.mul_left_cancel (show (2 : ZMod n) * (-y) = (2 : ZMod n) * x by
          linear_combination -h2x - h), neg_neg, Sym2.eq_swap]

/-- For `n = 2 * m + 1`, the `1`-factorization induced by `patternedStarter (2 * m + 1)` coincides
with `SimpleGraph.roundRobinFactor m`. -/
theorem patternedStarter_factor_eq_roundRobin (m : ℕ) :
    (isStarter_patternedStarter (n := 2 * m + 1) ⟨m, rfl⟩).factor =
      _root_.SimpleGraph.roundRobinFactor m := by
  funext i; ext u v
  have hP := isStarter_patternedStarter (n := 2 * m + 1) ⟨m, rfl⟩
  have hpartner : ∀ x : ZMod (2 * m + 1), hP.partner x = -x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact (hP.partner_eq_iff hx).mpr (mem_patternedStarter_iff.mpr ⟨x, hx, rfl⟩)
  change hP.factorPartner i u = v ↔ _root_.SimpleGraph.roundRobinPartner m i u = v
  suffices hfp : hP.factorPartner i u = _root_.SimpleGraph.roundRobinPartner m i u by rw [hfp]
  rcases u with _ | x
  · rfl
  · by_cases hxi : x = i
    · subst hxi; simp
    · rw [hP.factorPartner_some_of_ne hxi, _root_.SimpleGraph.roundRobinPartner_some_of_ne m hxi,
        hpartner (x - i), Option.some.injEq]; ring

/-- Any starter `S` in `ZMod n` invariant under multiplication by `-1` equals
`patternedStarter n`. -/
theorem IsStarter.eq_patternedStarter_of_neg_invariant {n : ℕ} [NeZero n]
    {S : Finset (Sym2 (ZMod n))} (hS : IsStarter S)
    (hneg : PaperLib.ZMod.scalePairFinset (-1) S = S) :
    S = patternedStarter n := by
  have h2 : IsUnit (2 : ZMod n) := isUnit_two_of_odd' hS.odd
  have hsub : S ⊆ patternedStarter n := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ≠ 0 := fun h ↦ hS.zero_notMem he (h ▸ Sym2.mem_mk_left x y)
      have hxy : x ≠ y := fun h ↦ hS.not_isDiag he (Sym2.mk_isDiag_iff.mpr h)
      have hneg_mem : s(-x, -y) ∈ S := by
        have : scalePair (-1 : (ZMod n)ˣ) s(x, y) ∈ PaperLib.ZMod.scalePairFinset (-1) S :=
          (mem_scalePairFinset_iff (-1) S _).mpr (by simpa using he)
        rw [hneg] at this; simpa [scalePair_mk] using this
      have hd2 : x - y ∈ pairDiffs s(-x, -y) := by
        rw [pairDiffs_mk, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (by ring)
      have heq := (hS.existsUnique_diff (sub_ne_zero.mpr hxy)).unique ⟨he, by simp⟩ ⟨hneg_mem, hd2⟩
      rw [Sym2.eq_iff] at heq
      exact heq.elim (fun ⟨hxneg, _⟩ ↦
        absurd (h2.mul_right_eq_zero.mp (by linear_combination hxneg)) hx)
        (fun ⟨hyneg, _⟩ ↦ mem_patternedStarter_iff.mpr ⟨x, hx, by rw [hyneg, neg_neg]⟩)
  have hcard : S.card = (patternedStarter n).card := by
    have h1 := hS.card_eq; have h2 := (isStarter_patternedStarter hS.odd).card_eq; omega
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

/-- If a starter `S` in `ZMod n` induces a perfect `1`-factorization and `u : (ZMod n)ˣ` satisfies
`u ≠ 1` and `PaperLib.ZMod.scalePairFinset u S = S`, then `(u : ZMod n) - 1` is a unit in
`ZMod n`. -/
theorem IsStarter.isUnit_sub_one_of_perfect {n : ℕ} [NeZero n]
    {S : Finset (Sym2 (ZMod n))} (hS : IsStarter S)
    (hperf : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hS.factor)
    {u : (ZMod n)ˣ} (hu1 : u ≠ 1) (huS : PaperLib.ZMod.scalePairFinset u S = S) :
    IsUnit ((u : ZMod n) - 1) := by
  rw [isUnit_sub_one_iff_forall_prime_dvd (Nat.pos_of_ne_zero (NeZero.ne n))]
  intro p hp hdvd hcast
  have hmul_ne : optionMulEquiv u ≠ 1 := fun h1 ↦ hu1 <| Units.ext <| by
    simpa using Option.some.inj (congrArg (fun f : Equiv.Perm (Option (ZMod n)) ↦ f (some 1)) h1)
  have hno_fix : ∀ x : ZMod n, x ≠ 0 → (u : ZMod n) * x ≠ x := fun x hx hfix ↦
    hmul_ne <| hperf.eq_one_of_three_fixed_points (hS.optionMulEquiv_mem_autGroup huS)
      (Option.some_ne_none (0 : ZMod n)).symm (Option.some_ne_none x).symm
      (fun h ↦ hx (Option.some.inj h).symm) (optionMulEquiv_none u) (by simp) (by simpa using hfix)
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : (k : ZMod n) ≠ 0 := fun h0 ↦ by
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ NeZero.ne n (by rw [hk, hk0, mul_zero])
    have hle : n ≤ k := Nat.le_of_dvd hkpos ((ZMod.natCast_eq_zero_iff k n).mp h0)
    have hp2 : 2 ≤ p := hp.two_le; nlinarith
  have hval_dvd : p ∣ ((u : ZMod n) - 1).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hsub0 : ZMod.castHom ⟨k, hk⟩ (ZMod p) ((u : ZMod n) - 1) = 0 := by
      rw [map_sub, map_one, hcast, sub_self]
    have hnat : ZMod.castHom ⟨k, hk⟩ (ZMod p) ((((u : ZMod n) - 1).val : ℕ) : ZMod n) = 0 := by
      simpa [ZMod.natCast_zmod_val] using hsub0
    simpa only [map_natCast] using hnat
  obtain ⟨m, hm⟩ := hval_dvd
  have hmul0 : ((u : ZMod n) - 1) * (k : ZMod n) = 0 := by
    have h1 : (((u : ZMod n) - 1).val : ZMod n) * (k : ZMod n) = 0 := by
      rw [hm, Nat.cast_mul, mul_right_comm, ← Nat.cast_mul, ← hk, ZMod.natCast_self, zero_mul]
    simpa [ZMod.natCast_zmod_val] using h1
  exact hno_fix (k : ZMod n) hk0 (sub_eq_zero.mp (by linear_combination hmul0))

/-- For any non-identity multiplier `u : (ZMod n)ˣ` preserving a starter `S` that induces a perfect
`1`-factorization, the canonical residue `((u : ZMod n) - 1).val` is coprime to `n`. -/
theorem IsStarter.coprime_sub_one_of_perfect {n : ℕ} [NeZero n]
    {S : Finset (Sym2 (ZMod n))} (hS : IsStarter S)
    (hperf : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hS.factor)
    {u : (ZMod n)ˣ} (hu1 : u ≠ 1) (huS : PaperLib.ZMod.scalePairFinset u S = S) :
    Nat.Coprime ((u : ZMod n) - 1).val n :=
  (isUnit_sub_one_iff_coprime u).mp (hS.isUnit_sub_one_of_perfect hperf hu1 huS)

/-- If `n ≥ 3` is odd and composite (`¬ n.Prime`), then `patternedStarter n` does not induce a
perfect `1`-factorization of `⊤ : SimpleGraph (Option (ZMod n))`. -/
theorem not_isPerfectOneFactorization_patternedStarter_of_not_prime {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    ¬ PaperLib.SimpleGraph.IsPerfectOneFactorization (⊤ : SimpleGraph (Option (ZMod n)))
        (isStarter_patternedStarter hodd).factor := by
  intro hperf
  have hP := isStarter_patternedStarter hodd
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h ↦ hcomp (h ▸ hp))
  have hp0 : (p : ZMod n) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p n).mp h0); omega
  have hconn := (hperf.isHamiltonian_sup hp0.symm).connected
  let A : Set (Option (ZMod n)) :=
    {v | v = none ∨ ∃ k : ℤ, v = some ((k : ZMod n) * (p : ZMod n))}
  have hpartnerP : ∀ x : ZMod n, hP.partner x = -x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact (hP.partner_eq_iff hx).mpr (mem_patternedStarter_iff.mpr ⟨x, hx, rfl⟩)
  have hclosed : ∀ u w : Option (ZMod n),
      (hP.factor 0 ⊔ hP.factor (p : ZMod n)).Adj u w → u ∈ A → w ∈ A := by
    intro u w huw hu; rw [_root_.SimpleGraph.sup_adj] at huw
    rcases hu with rfl | ⟨k, rfl⟩ <;> rcases w with _ | y
    · exact Or.inl rfl
    · rcases huw with h0 | hp_adj
      · rw [hP.factor_adj_none_some] at h0; exact Or.inr ⟨0, by simp [h0]⟩
      · rw [hP.factor_adj_none_some] at hp_adj; exact Or.inr ⟨1, by simp [hp_adj]⟩
    · exact Or.inl rfl
    · rcases huw with h0 | hp_adj
      · rw [hP.factor_adj_some_some, sub_zero, sub_zero] at h0
        have hy := (hP.partner_eq_iff fun h ↦ hP.zero_notMem h0 (h ▸ Sym2.mem_mk_left _ _)).mpr h0
        rw [hpartnerP] at hy; exact Or.inr ⟨-k, by simp [← hy]⟩
      · rw [hP.factor_adj_some_some] at hp_adj
        have hy := (hP.partner_eq_iff fun h ↦
          hP.zero_notMem hp_adj (h ▸ Sym2.mem_mk_left _ _)).mpr hp_adj
        rw [hpartnerP] at hy; exact Or.inr ⟨2 - k, by congr 1; push_cast; linear_combination -hy⟩
  have hreach : ∀ {u w : Option (ZMod n)},
      (hP.factor 0 ⊔ hP.factor (p : ZMod n)).Reachable u w → u ∈ A → w ∈ A := by
    intro u w ⟨walk⟩
    induction walk with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha ↦ ih (hclosed a b hab ha)
  rcases hreach (hconn.preconnected none (some 1)) (Or.inl rfl) with h | ⟨k, hk⟩
  · cases h
  · have hcast := congrArg (ZMod.castHom hpdvd (ZMod p)) (Option.some.inj hk)
    simp only [map_one, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hcast
    have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero hcast

/-- If `n ≥ 3` is odd and composite and a `U`-invariant starter `S` induces a perfect
`1`-factorization, then `-1 ∉ U`. -/
theorem IsStarter.neg_one_notMem_of_perfect {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hcomp : ¬ n.Prime)
    {U : Subgroup (ZMod n)ˣ} {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (hU : IsMultiplierInvariant U S)
    (hperf : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hS.factor) :
    (-1 : (ZMod n)ˣ) ∉ U := by
  intro hneg
  have hEq := hS.eq_patternedStarter_of_neg_invariant (hU (-1) hneg)
  subst hEq; exact not_isPerfectOneFactorization_patternedStarter_of_not_prime hn hS.odd hcomp hperf

/-- For odd composite `n ≥ 3`, every multiplier subgroup `U` preserving a starter `S` that induces
a perfect `1`-factorization is admissible. -/
theorem IsStarter.isAdmissibleMultiplier_of_perfect {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hcomp : ¬ n.Prime) {U : Subgroup (ZMod n)ˣ} {S : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (hU : IsMultiplierInvariant U S)
    (hperf : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hS.factor) :
    IsAdmissibleMultiplier U := by
  exact (isAdmissibleMultiplier_iff U).mpr
    ⟨fun u hu hu1 ↦ hS.isUnit_sub_one_of_perfect hperf hu1 (hU u hu),
     hS.neg_one_notMem_of_perfect hn hcomp hU hperf⟩

end PatternedAndNecessity

/-! ### Exact-Cover Characterization of `U`-Invariant Starters -/

section ExactCover

variable {n : ℕ} [NeZero n]

/-- Sufficient constructor for a `U`-invariant starter from a finset `B` of base pairs satisfying
the exact-cover orbit conditions. -/
theorem isStarter_and_isMultiplierInvariant_of_exact_cover (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U)
    {B : Finset (Sym2 (ZMod n))}
    (hB_valid : ∀ e ∈ B, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e ∧
      ∀ x y : ZMod n, e = s(x, y) → y ∉ elemOrbit U x)
    (hB_verts : ∀ x : ZMod n, x ≠ 0 → ∃! e, e ∈ B ∧ x ∈ pairOrbitVerts U e)
    (hB_diffs : ∀ O ∈ negOneOrbitSet U, ∃! e, e ∈ B ∧ (pairOrbit U e).biUnion pairDiffs = O) :
    IsStarter (B.biUnion (pairOrbit U)) ∧ IsMultiplierInvariant U (B.biUnion (pairOrbit U)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun u hu ↦ by
    ext p; simp only [mem_scalePairFinset_iff, Finset.mem_biUnion]
    exact ⟨fun ⟨e, heB, hp⟩ ↦ ⟨e, heB, by rwa [← scalePairFinset_pairOrbit hu e,
        mem_scalePairFinset_iff]⟩,
      fun ⟨e, heB, hp⟩ ↦ ⟨e, heB, by rwa [← mem_scalePairFinset_iff,
        scalePairFinset_pairOrbit hu e]⟩⟩⟩
  · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨e, heB, hpe⟩
    obtain ⟨u, _, rfl⟩ := mem_pairOrbit_iff.mp hpe
    exact ⟨by simpa using (hB_valid e heB).1, by simpa using (hB_valid e heB).2.1⟩
  · intro p₁ hp₁ p₂ hp₂ hne z hz₁ hz₂
    rcases Finset.mem_biUnion.mp hp₁ with ⟨e₁, he₁B, hp₁e⟩
    rcases Finset.mem_biUnion.mp hp₂ with ⟨e₂, he₂B, hp₂e⟩
    have hz0 : z ≠ 0 := fun h0 ↦ by
      obtain ⟨u, _, rfl⟩ := mem_pairOrbit_iff.mp hp₁e
      exact (hB_valid e₁ he₁B).2.1 (by simpa [h0] using hz₁)
    have heeq : e₁ = e₂ := (hB_verts z hz0).unique
      ⟨he₁B, mem_pairOrbitVerts_iff.mpr ⟨p₁, hp₁e, hz₁⟩⟩
      ⟨he₂B, mem_pairOrbitVerts_iff.mpr ⟨p₂, hp₂e, hz₂⟩⟩
    subst heeq
    induction e₁ using Sym2.ind with
    | _ x y =>
      have hval := hB_valid s(x, y) he₁B
      exact (pairwise_disjoint_pairOrbit_iff hU
        (fun h0 ↦ hval.2.1 (h0 ▸ Sym2.mem_mk_left x y))
        (fun h0 ↦ hval.2.1 (h0 ▸ Sym2.mem_mk_right x y))
        (Sym2.mk_isDiag_iff.not.mp hval.1)).mpr (hval.2.2 x y rfl)
        p₁ hp₁e p₂ hp₂e hne z hz₁ hz₂
  · intro x hx; obtain ⟨e, ⟨heB, hxV⟩, _⟩ := hB_verts x hx
    obtain ⟨p, hpe, hxp⟩ := mem_pairOrbitVerts_iff.mp hxV
    exact ⟨p, Finset.mem_biUnion.mpr ⟨e, heB, hpe⟩, hxp⟩
  · intro d hd
    obtain ⟨e, ⟨heB, heO⟩, hOuniq⟩ :=
      hB_diffs (elemOrbit (negOneSubgroup U) d) (mem_negOneOrbitSet_iff.mpr ⟨d, hd, rfl⟩)
    rcases Finset.mem_biUnion.mp (show d ∈ (pairOrbit U e).biUnion pairDiffs by
      rw [heO]; exact self_mem_elemOrbit _ d) with ⟨p, hpe, hdp⟩
    refine ⟨p, ⟨Finset.mem_biUnion.mpr ⟨e, heB, hpe⟩, hdp⟩, fun q ⟨hqS, hdq⟩ ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hqS with ⟨e', he'B, hqe'⟩
    have heeq : e' = e := hOuniq e' ⟨he'B, biUnion_pairDiffs_pairOrbit_eq_of_mem hqe' hdq⟩
    subst heeq
    induction e' using Sym2.ind with
    | _ x y =>
      by_contra hqp
      exact Finset.disjoint_left.mp (pairwise_disjoint_pairDiffs_pairOrbit hodd hU
        (Sym2.mk_isDiag_iff.not.mp (hB_valid s(x, y) he'B).1) hqe' hpe hqp) hdq hdp

/-- **Exact-cover characterization of `U`-invariant starters**: for odd `n` (`n ≠ 0`) and an
admissible multiplier subgroup `U ≤ (ZMod n)ˣ`, a set `S` is a `U`-invariant starter if and only
if it is the union of `(n - 1) / (2 * Nat.card U)` valid `U`-pair-orbits partitioning
`ZMod n \ {0}` and realizing every `G`-orbit of differences uniquely. -/
theorem isStarter_and_isMultiplierInvariant_iff_exact_cover (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U)
    {S : Finset (Sym2 (ZMod n))} :
    IsStarter S ∧ IsMultiplierInvariant U S ↔
      ∃ B : Finset (Sym2 (ZMod n)),
        B.card = (n - 1) / (2 * Nat.card U) ∧
        (∀ e ∈ B, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e ∧
          ∀ x y : ZMod n, e = s(x, y) → y ∉ elemOrbit U x) ∧
        S = B.biUnion (pairOrbit U) ∧
        (∀ x : ZMod n, x ≠ 0 → ∃! e, e ∈ B ∧ x ∈ pairOrbitVerts U e) ∧
        (∀ O ∈ negOneOrbitSet U, ∃! e, e ∈ B ∧ (pairOrbit U e).biUnion pairDiffs = O) := by
  refine ⟨fun ⟨hS, hUinv⟩ ↦ ?_, fun ⟨B, _, hB_valid, hEq, hB_verts, hB_diffs⟩ ↦
    hEq ▸ isStarter_and_isMultiplierInvariant_of_exact_cover hodd hU hB_valid hB_verts hB_diffs⟩
  let orbs : Finset (Finset (Sym2 (ZMod n))) := S.image (pairOrbit U)
  have horb_ne : ∀ O ∈ orbs, O.Nonempty := fun O hO ↦ by
    rcases Finset.mem_image.mp hO with ⟨p, _, rfl⟩; exact ⟨p, self_mem_pairOrbit U p⟩
  let pick (O : Finset (Sym2 (ZMod n))) : Sym2 (ZMod n) :=
    if h : O.Nonempty then h.choose else s(0, 0)
  have hpick_mem : ∀ O ∈ orbs, pick O ∈ O := fun O hO ↦ by
    simp only [pick, horb_ne O hO, ↓reduceDIte]; exact (horb_ne O hO).choose_spec
  have hpick_orb : ∀ O ∈ orbs, pairOrbit U (pick O) = O := fun O hO ↦ by
    rcases Finset.mem_image.mp hO with ⟨p, _, rfl⟩; exact pairOrbit_eq_of_mem (hpick_mem _ hO)
  let B : Finset (Sym2 (ZMod n)) := orbs.image pick
  have hpairOrb_sub : ∀ e ∈ S, pairOrbit U e ⊆ S := fun e heS p hp ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_pairOrbit_iff.mp hp
    rw [← hUinv u hu, mem_scalePairFinset_iff]; simpa using heS
  have hB_sub : B ⊆ S := fun e heB ↦ by
    rcases Finset.mem_image.mp heB with ⟨O, hO, rfl⟩
    rcases Finset.mem_image.mp hO with ⟨p, hpS, rfl⟩
    exact hpairOrb_sub p hpS (hpick_mem _ hO)
  have hS_eq : S = B.biUnion (pairOrbit U) := by
    ext p; simp only [Finset.mem_biUnion, B, Finset.mem_image]
    refine ⟨fun hpS ↦ ?_, fun ⟨_, ⟨O, hO, rfl⟩, hpe⟩ ↦
      hpairOrb_sub _ (hB_sub (Finset.mem_image.mpr ⟨O, hO, rfl⟩)) hpe⟩
    have hO : pairOrbit U p ∈ orbs := Finset.mem_image.mpr ⟨p, hpS, rfl⟩
    exact ⟨pick (pairOrbit U p), ⟨pairOrbit U p, hO, rfl⟩,
      by rw [hpick_orb _ hO]; exact self_mem_pairOrbit U p⟩
  have hB_disj : (B : Set (Sym2 (ZMod n))).PairwiseDisjoint (pairOrbit U) := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨O₁, hO₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨O₂, hO₂, rfl⟩
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (congrArg pick (((pairOrbit_eq_of_mem hp₁).trans (hpick_orb O₁ hO₁)).symm.trans
        ((pairOrbit_eq_of_mem hp₂).trans (hpick_orb O₂ hO₂))))
  have hB_valid : ∀ e ∈ B, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e ∧
      ∀ x y : ZMod n, e = s(x, y) → y ∉ elemOrbit U x := fun e heB ↦ by
    have heS : e ∈ S := hB_sub heB
    refine ⟨hS.not_isDiag heS, hS.zero_notMem heS, fun x y hxy ↦ ?_⟩; subst hxy
    exact (pairwise_disjoint_pairOrbit_iff hU
      (fun h ↦ hS.zero_notMem heS (h ▸ Sym2.mem_mk_left x y))
      (fun h ↦ hS.zero_notMem heS (h ▸ Sym2.mem_mk_right x y))
      (Sym2.mk_isDiag_iff.not.mp (hS.not_isDiag heS))).mp fun p hp q hq hpq z hz₁ hz₂ ↦
        hS.disjoint_of_ne (hpairOrb_sub _ heS hp) (hpairOrb_sub _ heS hq) hpq hz₁ hz₂
  have hB_verts : ∀ x : ZMod n, x ≠ 0 → ∃! e, e ∈ B ∧ x ∈ pairOrbitVerts U e := fun x hx ↦ by
    obtain ⟨p, hpS, hxp⟩ := hS.2.2.1 x hx
    rcases Finset.mem_biUnion.mp (hS_eq ▸ hpS) with ⟨e, heB, hpe⟩
    refine ⟨e, ⟨heB, mem_pairOrbitVerts_iff.mpr ⟨p, hpe, hxp⟩⟩, fun e' ⟨he'B, hxe'⟩ ↦ ?_⟩
    obtain ⟨p', hp'e', hxp'⟩ := mem_pairOrbitVerts_iff.mp hxe'
    have hpeq : p' = p := (hS.existsUnique_mem hx).unique
      ⟨hpairOrb_sub _ (hB_sub he'B) hp'e', hxp'⟩ ⟨hpairOrb_sub _ (hB_sub heB) hpe, hxp⟩
    subst hpeq; by_contra hne
    exact Finset.disjoint_left.mp (hB_disj he'B heB hne) hp'e' hpe
  have hB_diffs : ∀ O ∈ negOneOrbitSet U,
      ∃! e, e ∈ B ∧ (pairOrbit U e).biUnion pairDiffs = O := fun O hO ↦ by
    obtain ⟨d, hd, rfl⟩ := mem_negOneOrbitSet_iff.mp hO
    obtain ⟨p, ⟨hpS, hdp⟩, huniq⟩ := hS.existsUnique_diff hd
    rcases Finset.mem_biUnion.mp (hS_eq ▸ hpS) with ⟨e, heB, hpe⟩
    refine ⟨e, ⟨heB, biUnion_pairDiffs_pairOrbit_eq_of_mem hpe hdp⟩, fun e' ⟨he'B, he'O⟩ ↦ ?_⟩
    rcases Finset.mem_biUnion.mp (show d ∈ (pairOrbit U e').biUnion pairDiffs by
      rw [he'O]; exact self_mem_elemOrbit _ d) with ⟨p', hp'e', hdp'⟩
    have hpeq : p' = p := huniq p' ⟨hpairOrb_sub _ (hB_sub he'B) hp'e', hdp'⟩
    subst hpeq; by_contra hne
    exact Finset.disjoint_left.mp (hB_disj he'B heB hne) hp'e' hpe
  have hB_card : B.card = (n - 1) / (2 * Nat.card U) := by
    have hScard : S.card = B.card * Nat.card U := by
      rw [hS_eq, Finset.card_biUnion hB_disj,
        Finset.sum_congr rfl fun e heB ↦ card_pairOrbit_eq hU (hB_valid e heB).2.1,
        Finset.sum_const, smul_eq_mul]
    have h2S := hS.card_eq
    have hpos : 0 < 2 * Nat.card U := by have := Nat.card_pos (α := U); omega
    rw [show n - 1 = 2 * Nat.card U * B.card by rw [← h2S, hScard]; ring,
      Nat.mul_div_right _ hpos]
  exact ⟨B, hB_card, hB_valid, hS_eq, hB_verts, hB_diffs⟩

/-- Ergonomic constructor for a `U`-invariant starter from an explicit finset `B` of base pairs:
given valid base pairs of cardinality `(n - 1) / (2 * Nat.card U)` whose vertex orbits are pairwise
disjoint and whose difference orbits are pairwise distinct, `B.biUnion (pairOrbit U)` is a
`U`-invariant starter. -/
theorem isStarter_and_isMultiplierInvariant_of_basePairs (hodd : Odd n)
    {U : Subgroup (ZMod n)ˣ} (hU : IsAdmissibleMultiplier U)
    {B : Finset (Sym2 (ZMod n))}
    (hB_card : B.card = (n - 1) / (2 * Nat.card U))
    (hB_valid : ∀ e ∈ B, ¬ e.IsDiag ∧ (0 : ZMod n) ∉ e ∧
      ∀ x y : ZMod n, e = s(x, y) → y ∉ elemOrbit U x)
    (hB_vdisj : (B : Set (Sym2 (ZMod n))).PairwiseDisjoint (pairOrbitVerts U))
    (hB_dinj : Set.InjOn (fun e ↦ (pairOrbit U e).biUnion pairDiffs) B) :
    IsStarter (B.biUnion (pairOrbit U)) ∧ IsMultiplierInvariant U (B.biUnion (pairOrbit U)) := by
  have hmul_eq := two_mul_card_mul_card_negOneOrbitSet hodd hU
  have hdiv := card_negOneOrbitSet hodd hU
  have hB_verts_union : B.biUnion (pairOrbitVerts U) = Finset.univ.erase (0 : ZMod n) := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases Finset.mem_biUnion.mp hz with ⟨e, heB, hze⟩
      obtain ⟨p, hpe, hzp⟩ := mem_pairOrbitVerts_iff.mp hze
      obtain ⟨u, _, rfl⟩ := mem_pairOrbit_iff.mp hpe
      exact Finset.mem_erase.mpr
        ⟨fun h0 ↦ (hB_valid e heB).2.1 (by simpa [h0] using hzp), Finset.mem_univ _⟩
    · rw [Finset.card_biUnion hB_vdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      have hsum : ∑ e ∈ B, (pairOrbitVerts U e).card = B.card * (2 * Nat.card U) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun e heB ↦ ?_
        induction e using Sym2.ind with
        | _ x y =>
          have hval := hB_valid s(x, y) heB
          exact card_pairOrbitVerts_eq hU
            (fun h ↦ hval.2.1 (h ▸ Sym2.mem_mk_left x y))
            (fun h ↦ hval.2.1 (h ▸ Sym2.mem_mk_right x y)) (hval.2.2 x y rfl)
      rw [hsum, hB_card, ← hdiv, mul_comm, hmul_eq]
  have hB_img : B.image (fun e ↦ (pairOrbit U e).biUnion pairDiffs) = negOneOrbitSet U := by
    refine Finset.eq_of_subset_of_card_le (fun O hO ↦ ?_)
      (by rw [Finset.card_image_of_injOn hB_dinj, hB_card, hdiv])
    rcases Finset.mem_image.mp hO with ⟨e, heB, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [biUnion_pairDiffs_pairOrbit]
      exact mem_negOneOrbitSet_iff.mpr ⟨x - y,
        sub_ne_zero.mpr (Sym2.mk_isDiag_iff.not.mp (hB_valid s(x, y) heB).1), rfl⟩
  refine isStarter_and_isMultiplierInvariant_of_exact_cover hodd hU hB_valid (fun x hx ↦ ?_)
    (fun O hO ↦ ?_)
  · have hx_mem : x ∈ B.biUnion (pairOrbitVerts U) :=
      hB_verts_union.symm ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    rcases Finset.mem_biUnion.mp hx_mem with ⟨e, heB, hxe⟩
    exact ⟨e, ⟨heB, hxe⟩, fun e' ⟨he'B, hxe'⟩ ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hB_vdisj he'B heB hne) hxe' hxe⟩
  · rw [← hB_img, Finset.mem_image] at hO; obtain ⟨e, heB, heO⟩ := hO
    exact ⟨e, ⟨heB, heO⟩, fun e' ⟨he'B, he'O⟩ ↦ hB_dinj he'B heB (he'O.trans heO.symm)⟩

end ExactCover

/-! ### Concrete `[Nontrivial]` Witnesses -/
section Witnesses
/-- Positive witness on `ZMod 3` (`K₄`): `patternedStarter 3` is a starter whose induced
`1`-factorization of `⊤ : SimpleGraph (Option (ZMod 3))` is perfect. -/
private theorem witness_patternedStarter_three_perfect :
    let hP : IsStarter (patternedStarter 3) := isStarter_patternedStarter ⟨1, rfl⟩
    PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod 3))) hP.factor := by
  intro hP
  rw [show hP.factor = _root_.SimpleGraph.roundRobinFactor 1 from
    patternedStarter_factor_eq_roundRobin 1]
  exact PaperLib.SimpleGraph.isPerfectOneFactorization_roundRobinFactor_one

/-- Negative witness on `ZMod 9` (`K₁₀`): `patternedStarter 9` is a starter whose induced
`1`-factorization of `⊤ : SimpleGraph (Option (ZMod 9))` is not perfect. -/
private theorem witness_patternedStarter_nine_not_perfect :
    let hP : IsStarter (patternedStarter 9) := isStarter_patternedStarter ⟨4, rfl⟩
    ¬ PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod 9))) hP.factor :=
  not_isPerfectOneFactorization_patternedStarter_of_not_prime (by decide) ⟨4, rfl⟩ (by decide)

/-- Negative witness for `IsStarter` on `ZMod 3`: the empty pair set fails to cover `1 ≠ 0`. -/
private theorem witness_not_isStarter_empty_three :
    ¬ IsStarter (∅ : Finset (Sym2 (ZMod 3))) := fun hS ↦ by
  obtain ⟨e, he, _⟩ := hS.2.2.1 1 (by decide); exact Finset.notMem_empty e he

/-- Negative witness for `IsMultiplierInvariant` on `ZMod 7`: `{s(1, 2)}` is not invariant under
the order-`3` subgroup `⟨2⟩ ≤ (ZMod 7)ˣ`, since scaling `s(1, 2)` by `2` gives `s(2, 4)`. -/
private theorem witness_not_isMultiplierInvariant_seven :
    ¬ IsMultiplierInvariant (Subgroup.zpowers (Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)))
        ({s(1, 2)} : Finset (Sym2 (ZMod 7))) := fun hU ↦ by
  let u : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
  have hmem : s((2 : ZMod 7), 4) ∈
      PaperLib.ZMod.scalePairFinset u ({s(1, 2)} : Finset (Sym2 (ZMod 7))) :=
    (mem_scalePairFinset_iff u _ _).mpr (by rw [scalePair_mk]; decide)
  rw [hU u (Subgroup.mem_zpowers u)] at hmem; revert hmem; decide
end Witnesses
end PaperLib.ZMod
