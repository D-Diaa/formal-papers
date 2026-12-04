module

public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The Krohn–Rhodes Prime Decomposition Theorem

This module proves the Krohn–Rhodes Prime Decomposition Theorem under standard Lean axioms,
showing that every finite semigroup divides an iterated right wreath product of finite simple
groups and the three-element right flip-flop monoid `FlipFlopRight` ($R_2^1$), together with the
opposite dual decomposition using `FlipFlopLeft` ($L_2^1$).

1. **Base prime classes (`IsSimpleGroupSemigroup`, `IsFiniteSimpleGroupOrFlipFlopRight`,
   `IsFiniteSimpleGroupOrFlipFlopLeft`)**: semigroup-level predicates for finite simple groups
   and flip-flop monoids, finiteness/nonemptiness lemmas, and divisibility transitivity.
2. **Finite group decomposition (`finite_group_coveredByIteratedWreath`)**: strong induction on
   `Nat.card G` via the Kalužnin–Krasner covering `(G, G) ≺ (N, N) ≀ (G ⧸ N, G ⧸ N)` for any
   nontrivial proper normal subgroup `N ⊴ G`.
3. **Reset monoids (`rightZeroAction_coveredByIteratedWreath`)**: binary coordinate encoding
   `X ↪ Fin n → Bool` covering the constant-reset monoid `WithOne (RightZeroSemigroup X)` by an
   iterated direct/wreath product of `FlipFlopRight`.
4. **Full transformation monoid decomposition (`endRight_fin_coveredByIteratedWreath`)**:
   covering `Group ∪ Const` via `C(X) ≀ (Perm X)ᵐᵒᵖ`, and covering `EndRight (Fin (n + 2))` by
   `EndRight (Fin (n + 1)) ≀ (Group ∪ Const)` via `Fin.succAbove` co-rank projection, yielding
   `krohnRhodes_dividesIteratedWreath_right` for every finite semigroup `S : Type u` and its
   opposite dual `krohnRhodes_op_dividesIteratedWreath_right`.

## Main declarations

- `Semigroup.IsSimpleGroupSemigroup`, `Semigroup.IsFiniteSimpleGroupOrFlipFlopRight`,
  `Semigroup.IsFiniteSimpleGroupOrFlipFlopLeft`.
- `Semigroup.finite_group_coveredByIteratedWreath`,
  `Semigroup.rightZeroAction_coveredByIteratedWreath`,
  `Semigroup.groupOrConstSubmonoid_coveredByIteratedWreath`,
  `Semigroup.endRight_fin_coveredByIteratedWreath`.
- `Semigroup.krohnRhodes_dividesIteratedWreath_right`,
  `Semigroup.krohnRhodes_op_dividesIteratedWreath_right`.
- `Semigroup.exists_nontrivial_krohnRhodes_witnesses`.
-/

@[expose] public section

namespace Semigroup

universe u

/-! ### 1. Finite Simple Group and Flip-Flop Base Predicates -/

section BaseClasses

/-- Predicate on a semigroup `T`: `T` is finite and admits a `Group` structure extending its
semigroup multiplication that is simple (`IsSimpleGroup`). -/
def IsSimpleGroupSemigroup (T : Type*) [Semigroup T] : Prop :=
  Finite T ∧ ∃ instG : Group T, instG.toSemigroup = ‹Semigroup T› ∧ @IsSimpleGroup T instG

lemma isSimpleGroupSemigroup_def (T : Type*) [Semigroup T] :
    IsSimpleGroupSemigroup T =
      (Finite T ∧ ∃ instG : Group T, instG.toSemigroup = ‹Semigroup T› ∧ @IsSimpleGroup T instG) :=
  rfl

@[simp, grind =]
theorem isSimpleGroupSemigroup_iff {T : Type*} [Semigroup T] :
    IsSimpleGroupSemigroup T ↔
      Finite T ∧ ∃ instG : Group T, instG.toSemigroup = ‹Semigroup T› ∧ @IsSimpleGroup T instG :=
  Iff.rfl

/-- Every finite simple group satisfies `IsSimpleGroupSemigroup`. -/
theorem IsSimpleGroupSemigroup.of_group (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] :
    IsSimpleGroupSemigroup G :=
  ⟨inferInstance, inferInstance, rfl, inferInstance⟩

private theorem isSimpleGroupSemigroup_of_mulEquiv_group {T₁ G₂ : Type*} [Semigroup T₁]
    [Group G₂] [Finite G₂] [IsSimpleGroup G₂]
    (e : T₁ ≃ G₂) (hmul : ∀ a b : T₁, e (a * b) = e a * e b) :
    IsSimpleGroupSemigroup T₁ := by
  have hfin₁ : Finite T₁ := Finite.of_equiv G₂ e.symm
  let instG₁ : Group T₁ :=
    { toSemigroup := inferInstance
      one := e.symm 1
      one_mul := fun x ↦ e.injective (by
        change e (e.symm 1 * x) = e x
        rw [hmul, e.apply_symm_apply, one_mul])
      mul_one := fun x ↦ e.injective (by
        change e (x * e.symm 1) = e x
        rw [hmul, e.apply_symm_apply, mul_one])
      inv := fun x ↦ e.symm (e x)⁻¹
      inv_mul_cancel := fun x ↦ e.injective (by
        change e (e.symm (e x)⁻¹ * x) = e (e.symm 1)
        rw [hmul, e.apply_symm_apply, inv_mul_cancel, e.apply_symm_apply]) }
  let eGrp : @MulEquiv T₁ G₂ instG₁.toMul _ :=
    { toEquiv := e
      map_mul' := hmul }
  have hsimp₁ : @IsSimpleGroup T₁ instG₁ :=
    @MulEquiv.isSimpleGroup T₁ instG₁ G₂ _ _ eGrp
  exact ⟨hfin₁, instG₁, rfl, hsimp₁⟩

private theorem isSimpleGroupSemigroup_of_mulEquiv_aux {T₁ T₂ : Type*}
    (instS₁ : Semigroup T₁) (instS₂ : Semigroup T₂) (instG₂ : Group T₂)
    (hsem₂ : instG₂.toSemigroup = instS₂) (hfin : Finite T₂)
    (hsimp₂ : @IsSimpleGroup T₂ instG₂)
    (e : @MulEquiv T₁ T₂ instS₁.toMul instS₂.toMul) :
    @IsSimpleGroupSemigroup T₁ instS₁ := by
  subst hsem₂
  let _ := instS₁
  let _ := instG₂
  exact isSimpleGroupSemigroup_of_mulEquiv_group e.toEquiv (fun a b ↦ e.map_mul a b)

/-- `IsSimpleGroupSemigroup` transfers backwards along a multiplicative isomorphism `T₁ ≃* T₂`. -/
theorem IsSimpleGroupSemigroup.of_mulEquiv {T₁ T₂ : Type*} [Semigroup T₁] [Semigroup T₂]
    (e : T₁ ≃* T₂) (h : IsSimpleGroupSemigroup T₂) : IsSimpleGroupSemigroup T₁ := by
  rcases h with ⟨hfin, instG₂, hsem₂, hsimp₂⟩
  exact isSimpleGroupSemigroup_of_mulEquiv_aux ‹Semigroup T₁› ‹Semigroup T₂› instG₂ hsem₂
    hfin hsimp₂ e

/-- Base factor predicate for right Krohn–Rhodes decomposition: finite simple groups together with
`FlipFlopRight` ($R_2^1$). -/
def IsFiniteSimpleGroupOrFlipFlopRight (T : Type) [Semigroup T] : Prop :=
  Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopRight))

lemma isFiniteSimpleGroupOrFlipFlopRight_def (T : Type) [Semigroup T] :
    IsFiniteSimpleGroupOrFlipFlopRight T =
      (Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopRight))) := rfl

@[simp, grind =]
theorem isFiniteSimpleGroupOrFlipFlopRight_iff {T : Type} [Semigroup T] :
    IsFiniteSimpleGroupOrFlipFlopRight T ↔
      Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopRight)) := Iff.rfl

/-- Base factor predicate for left Krohn–Rhodes decomposition: finite simple groups together with
`FlipFlopLeft` ($L_2^1$). -/
def IsFiniteSimpleGroupOrFlipFlopLeft (T : Type) [Semigroup T] : Prop :=
  Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopLeft))

lemma isFiniteSimpleGroupOrFlipFlopLeft_def (T : Type) [Semigroup T] :
    IsFiniteSimpleGroupOrFlipFlopLeft T =
      (Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopLeft))) := rfl

@[simp, grind =]
theorem isFiniteSimpleGroupOrFlipFlopLeft_iff {T : Type} [Semigroup T] :
    IsFiniteSimpleGroupOrFlipFlopLeft T ↔
      Finite T ∧ (IsSimpleGroupSemigroup T ∨ Nonempty (T ≃* FlipFlopLeft)) := Iff.rfl

/-- Any semigroup in `IsFiniteSimpleGroupOrFlipFlopRight` is finite. -/
theorem IsFiniteSimpleGroupOrFlipFlopRight.finite (T : Type) [Semigroup T]
    (h : IsFiniteSimpleGroupOrFlipFlopRight T) : Finite T := h.1

/-- Any semigroup in `IsFiniteSimpleGroupOrFlipFlopRight` is nonempty. -/
theorem IsFiniteSimpleGroupOrFlipFlopRight.nonempty (T : Type) [Semigroup T]
    (h : IsFiniteSimpleGroupOrFlipFlopRight T) : Nonempty T := by
  rcases h.2 with ⟨_, instG, _, _⟩ | hff
  · exact ⟨instG.one⟩
  · rcases hff with ⟨e⟩
    exact ⟨e.symm 1⟩

/-- Every finite simple group belongs to `IsFiniteSimpleGroupOrFlipFlopRight`. -/
theorem IsFiniteSimpleGroupOrFlipFlopRight.of_group (G : Type) [Group G] [Finite G]
    [IsSimpleGroup G] : IsFiniteSimpleGroupOrFlipFlopRight G :=
  ⟨inferInstance, Or.inl (IsSimpleGroupSemigroup.of_group G)⟩

/-- The right flip-flop monoid `FlipFlopRight` belongs to `IsFiniteSimpleGroupOrFlipFlopRight`. -/
theorem IsFiniteSimpleGroupOrFlipFlopRight.flipFlopRight :
    IsFiniteSimpleGroupOrFlipFlopRight FlipFlopRight :=
  ⟨Finite.of_equiv (Option (RightZeroSemigroup Bool))
    (Equiv.refl _), Or.inr ⟨MulEquiv.refl _⟩⟩

/-- Any semigroup in `IsFiniteSimpleGroupOrFlipFlopLeft` is finite. -/
theorem IsFiniteSimpleGroupOrFlipFlopLeft.finite (T : Type) [Semigroup T]
    (h : IsFiniteSimpleGroupOrFlipFlopLeft T) : Finite T := h.1

/-- Any semigroup in `IsFiniteSimpleGroupOrFlipFlopLeft` is nonempty. -/
theorem IsFiniteSimpleGroupOrFlipFlopLeft.nonempty (T : Type) [Semigroup T]
    (h : IsFiniteSimpleGroupOrFlipFlopLeft T) : Nonempty T := by
  rcases h.2 with ⟨_, instG, _, _⟩ | hff
  · exact ⟨instG.one⟩
  · rcases hff with ⟨e⟩
    exact ⟨e.symm 1⟩

/-- If `S₁` divides `S₂` and `S₂` divides an iterated wreath product over `P`, then `S₁` divides
an iterated wreath product over `P`. -/
theorem DividesIteratedWreath.trans_divides {P : ∀ (T : Type), [Semigroup T] → Prop}
    {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    (h₁₂ : Divides S₁ S₂) (h₂ : DividesIteratedWreath P S₂) :
    DividesIteratedWreath P S₁ :=
  let ⟨T, _, hT, hdiv⟩ := h₂
  ⟨T, inferInstance, hT, h₁₂.trans hdiv⟩

end BaseClasses

/-! ### 2. Finite Group Decomposition via Kalužnin–Krasner Covering -/

section GroupDecomposition

private theorem isSimpleGroup_multiplicative_zmod_two :
    IsSimpleGroup (Multiplicative (ZMod 2)) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  exact isSimpleGroup_of_prime_card (hp := ⟨Nat.prime_two⟩) hcard

private theorem covers_kaluzninKrasner {G : Type} [Group G] (N : Subgroup G) [N.Normal] :
    Covers (RightAction.self G)
      (WreathProduct.rightAction (RightAction.self N) (RightAction.self (G ⧸ N))) := by
  classical
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let s : (G ⧸ N) → G := fun q ↦ Classical.choose (hπ q)
  have hs : ∀ q, π (s q) = q := fun q ↦ Classical.choose_spec (hπ q)
  let φ : (↥(Set.univ : Set ((G ⧸ N) × N))) → G := fun p ↦ (p.1.2 : G) * s p.1.1
  refine ⟨Set.univ, φ, fun g ↦ ?_, fun g ↦ ?_⟩
  · let q := π g
    have hmem : g * (s q)⁻¹ ∈ N := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π (g * (s q)⁻¹) = 1
      rw [map_mul, map_inv, hs q, mul_inv_cancel]
    refine ⟨⟨(q, ⟨g * (s q)⁻¹, hmem⟩), trivial⟩, ?_⟩
    change g * (s q)⁻¹ * s q = g
    exact inv_mul_cancel_right g (s q)
  · have hu : ∀ q : G ⧸ N, s q * g * (s (q * π g))⁻¹ ∈ N := by
      intro q
      refine (QuotientGroup.eq_one_iff _).mp ?_
      change π (s q * g * (s (q * π g))⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hs, hs, mul_inv_cancel]
    refine ⟨⟨fun q ↦ ⟨s q * g * (s (q * π g))⁻¹, hu q⟩, π g⟩, fun _ _ ↦ trivial, ?_⟩
    rintro ⟨q, n⟩ _
    change (n : G) * (s q * g * (s (q * π g))⁻¹) * s (q * π g) = (n : G) * s q * g
    rw [mul_assoc (n : G) (s q * g * (s (q * π g))⁻¹) (s (q * π g)), inv_mul_cancel_right,
      mul_assoc]

/-- Every finite group `G : Type`, under its right regular action `RightAction.self G`, is covered
by an iterated wreath product of finite simple groups (in particular over
`IsFiniteSimpleGroupOrFlipFlopRight`). -/
theorem finite_group_coveredByIteratedWreath (G : Type) [Group G] [Finite G] :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (RightAction.self G) := by
  classical
  suffices h : ∀ (n : ℕ) (H : Type) [Group H] [Finite H], Nat.card H = n →
      CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (RightAction.self H) from
    h (Nat.card G) G rfl
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih H _ _ hcard
  have _ : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.toAdd
  by_cases hsub : Subsingleton H
  · have hcov : Covers (RightAction.self H) (RightAction.self (Multiplicative (ZMod 2))) :=
      ⟨Set.univ, fun _ ↦ (1 : H), fun x ↦ ⟨⟨1, trivial⟩, Subsingleton.elim _ _⟩,
        fun _ ↦ ⟨1, fun _ _ ↦ trivial, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    have := isSimpleGroup_multiplicative_zmod_two
    exact CoveredByIteratedWreath.of_covers hcov
      ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance,
        RightAction.self (Multiplicative (ZMod 2)), inferInstance,
        InIteratedWreath.base _ (IsFiniteSimpleGroupOrFlipFlopRight.of_group _), Covers.refl _⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hsimp : IsSimpleGroup H
    · exact ⟨H, H, inferInstance, RightAction.self H, inferInstance,
        InIteratedWreath.base H (IsFiniteSimpleGroupOrFlipFlopRight.of_group H), Covers.refl _⟩
    · have hex : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hnone
        push Not at hnone
        exact hsimp ⟨fun K hK ↦ by
          by_cases hbot : K = ⊥
          · exact Or.inl hbot
          · exact Or.inr (hnone K hK hbot)⟩
      rcases hex with ⟨N, hNnorm, hNbot, hNtop⟩
      have _ : N.Normal := hNnorm
      have _ : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
      have _ : Nontrivial (H ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
      have hprod : Nat.card N * Nat.card (H ⧸ N) = n := by
        rw [← hcard, ← Subgroup.card_mul_index N, Subgroup.index_eq_card]
      have hNgt : 1 < Nat.card N := Finite.one_lt_card
      have hQgt : 1 < Nat.card (H ⧸ N) := Finite.one_lt_card
      have hNlt : Nat.card N < n := by
        rw [← hprod]
        exact lt_mul_of_one_lt_right (by omega) hQgt
      have hQlt : Nat.card (H ⧸ N) < n := by
        rw [← hprod]
        exact lt_mul_of_one_lt_left (by omega) hNgt
      have hcovN := ih (Nat.card N) hNlt N rfl
      have hcovQ := ih (Nat.card (H ⧸ N)) hQlt (H ⧸ N) rfl
      have hcovW := CoveredByIteratedWreath.wreath
        IsFiniteSimpleGroupOrFlipFlopRight.finite
        IsFiniteSimpleGroupOrFlipFlopRight.nonempty
        hcovN hcovQ
      exact CoveredByIteratedWreath.of_covers (covers_kaluzninKrasner N) hcovW

end GroupDecomposition

/-! ### 3. Reset Monoids via Iterated Flip-Flop Products -/

section ResetDecomposition

/-- Right action of `WithOne (RightZeroSemigroup X)` on `X` given by `x * 1 = x` and
`x * ↑r = r.val`. -/
def rightZeroAction (X : Type*) : RightAction (WithOne (RightZeroSemigroup X)) X where
  rmul x s := WithOne.recOneCoe x (fun r ↦ r.val) s
  rmul_assoc x a b := by
    cases a using WithOne.recOneCoe <;> cases b using WithOne.recOneCoe <;> rfl

@[simp, grind =]
lemma rightZeroAction_one {X : Type*} (x : X) : (rightZeroAction X).rmul x 1 = x := rfl

@[simp, grind =]
lemma rightZeroAction_coe {X : Type*} (x : X) (r : RightZeroSemigroup X) :
    (rightZeroAction X).rmul x (r : WithOne (RightZeroSemigroup X)) = r.val := rfl

/-- Coordinatewise right action of `Fin k → FlipFlopRight` on `Fin k → Bool`. -/
def piFlipFlopAction (k : ℕ) : RightAction (Fin k → FlipFlopRight) (Fin k → Bool) where
  rmul v f i := flipFlopRightAction.rmul (v i) (f i)
  rmul_assoc v f g := funext fun i ↦ flipFlopRightAction.rmul_assoc (v i) (f i) (g i)

@[simp, grind =]
lemma piFlipFlopAction_rmul (k : ℕ) (v : Fin k → Bool) (f : Fin k → FlipFlopRight) (i : Fin k) :
    (piFlipFlopAction k).rmul v f i = flipFlopRightAction.rmul (v i) (f i) := rfl

private theorem coveredBy_of_covers_flipFlopRight {S X : Type*} [Semigroup S]
    {act : RightAction S X} (h : Covers act flipFlopRightAction) :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight act :=
  CoveredByIteratedWreath.of_covers h
    ⟨Bool, FlipFlopRight, inferInstance, flipFlopRightAction, inferInstance,
      InIteratedWreath.base FlipFlopRight IsFiniteSimpleGroupOrFlipFlopRight.flipFlopRight,
      Covers.refl _⟩

/-- `piFlipFlopAction k` is covered by an iterated wreath product of `FlipFlopRight` for all
`k : ℕ`. -/
theorem piFlipFlopAction_coveredByIteratedWreath (k : ℕ) :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (piFlipFlopAction k) := by
  induction k with
  | zero =>
    refine coveredBy_of_covers_flipFlopRight ?_
    refine ⟨Set.univ, fun _ ↦ Fin.elim0, fun v ↦ ⟨⟨true, trivial⟩, funext fun i ↦ i.elim0⟩,
      fun _ ↦ ⟨1, fun _ _ ↦ trivial, fun _ _ ↦ funext fun i ↦ i.elim0⟩⟩
  | succ k ih =>
    have hbase : CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight flipFlopRightAction :=
      coveredBy_of_covers_flipFlopRight (Covers.refl _)
    have hw := CoveredByIteratedWreath.wreath
      IsFiniteSimpleGroupOrFlipFlopRight.finite
      IsFiniteSimpleGroupOrFlipFlopRight.nonempty
      ih hbase
    refine CoveredByIteratedWreath.of_covers ?_ hw
    let φ : (↥(Set.univ : Set (Bool × (Fin k → Bool)))) → (Fin (k + 1) → Bool) :=
      fun p ↦ Fin.cons p.1.1 p.1.2
    refine ⟨Set.univ, φ, fun v ↦ ?_, fun f ↦ ?_⟩
    · refine ⟨⟨(v 0, Fin.tail v), trivial⟩, ?_⟩
      change Fin.cons (v 0) (Fin.tail v) = v
      exact Fin.cons_self_tail v
    · refine ⟨⟨fun _ ↦ Fin.tail f, f 0⟩, fun _ _ ↦ trivial, ?_⟩
      rintro ⟨b, v⟩ _
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- For any finite type `X`, the constant-reset monoid `(X, WithOne (RightZeroSemigroup X))` is
covered by an iterated wreath product of `FlipFlopRight` ($R_2^1$). -/
theorem rightZeroAction_coveredByIteratedWreath (X : Type) [Finite X] :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (rightZeroAction X) := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨_⟩ := hne
    let _ : Fintype X := Fintype.ofFinite X
    let n := Fintype.card X
    let e : X ≃ Fin n := Fintype.equivFin X
    let ι : X → (Fin n → Bool) := fun x j ↦ decide (e x = j)
    have hι : Function.Injective ι := by
      intro x₁ x₂ hEq
      have hj := congrFun hEq (e x₁)
      have hj' : decide (e x₁ = e x₁) = decide (e x₂ = e x₁) := hj
      rw [decide_eq_true rfl, eq_comm, decide_eq_true_iff] at hj'
      exact e.injective hj'.symm
    let Y₀ : Set (Fin n → Bool) := Set.range ι
    let φ : Y₀ → X := fun y ↦ Classical.choose y.2
    have hφ_ι : ∀ x : X, φ ⟨ι x, x, rfl⟩ = x := fun x ↦
      hι (Classical.choose_spec (⟨x, rfl⟩ : ι x ∈ Y₀))
    have hcov : Covers (rightZeroAction X) (piFlipFlopAction n) := by
      refine ⟨Y₀, φ, fun x ↦ ⟨⟨ι x, x, rfl⟩, hφ_ι x⟩, fun s ↦ ?_⟩
      cases s using WithOne.recOneCoe with
      | one =>
        refine ⟨fun _ ↦ 1, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · convert hy using 1
          funext i
          rfl
        · have hyEq : (⟨(piFlipFlopAction n).rmul y (fun _ ↦ 1), by
              convert hy using 1; funext i; rfl⟩ : Y₀) = ⟨y, hy⟩ := by
            apply Subtype.ext
            funext i
            rfl
          rw [hyEq]
          rfl
      | coe r =>
        refine ⟨fun i ↦ ((⟨ι r.val i⟩ : RightZeroSemigroup Bool) : FlipFlopRight),
          fun _ _ ↦ ⟨r.val, by funext i; rfl⟩, fun y hy ↦ ?_⟩
        have hyEq : (⟨(piFlipFlopAction n).rmul y
              (fun i ↦ ((⟨ι r.val i⟩ : RightZeroSemigroup Bool) : FlipFlopRight)),
              ⟨r.val, by funext i; rfl⟩⟩ : Y₀) = ⟨ι r.val, r.val, rfl⟩ := by
          apply Subtype.ext
          funext i
          rfl
        rw [hyEq, hφ_ι r.val]
        rfl
    exact CoveredByIteratedWreath.of_covers hcov (piFlipFlopAction_coveredByIteratedWreath n)
  · rw [not_nonempty_iff] at hne
    have hcov : Covers (rightZeroAction X) flipFlopRightAction :=
      ⟨∅, fun y ↦ (Set.mem_empty_iff_false y.1 |>.mp y.2).elim,
        fun x ↦ (hne.false x).elim,
        fun _ ↦ ⟨1, fun _ hy ↦ (Set.mem_empty_iff_false _ |>.mp hy).elim,
          fun _ hy ↦ (Set.mem_empty_iff_false _ |>.mp hy).elim⟩⟩
    exact coveredBy_of_covers_flipFlopRight hcov

end ResetDecomposition

/-! ### 4. Group-or-Reset Submonoid and Full Transformation Monoid Decomposition -/

section TransformationDecomposition

/-- Submonoid of `EndRight X` consisting of all permutations and all constant self-maps of `X`. -/
def groupOrConstSubmonoid (X : Type*) : Submonoid (EndRight X) where
  carrier := {f : EndRight X | Function.Bijective f.unop ∨ ∃ k : X, ∀ x : X, f.unop x = k}
  one_mem' := Or.inl Function.bijective_id
  mul_mem' := by
    rintro f g (hf | ⟨k, hk⟩) (hg | ⟨l, hl⟩)
    · exact Or.inl (hg.comp hf)
    · exact Or.inr ⟨l, fun x ↦ hl (f.unop x)⟩
    · exact Or.inr ⟨g.unop k, fun x ↦ by simp [EndRight.mul_apply, hk x]⟩
    · exact Or.inr ⟨l, fun x ↦ hl (f.unop x)⟩

/-- Covering of `(X, groupOrConstSubmonoid X)` by `(X, WithOne (RightZeroSemigroup X))` wreathed
over `((Equiv.Perm X)ᵐᵒᵖ, (Equiv.Perm X)ᵐᵒᵖ)`. -/
theorem covers_groupOrConstSubmonoid (X : Type*) :
    Covers (EndRight.submonoidRightAction (groupOrConstSubmonoid X))
      (WreathProduct.rightAction (rightZeroAction X) (RightAction.self (Equiv.Perm X)ᵐᵒᵖ)) := by
  let φ : (↥(Set.univ : Set ((Equiv.Perm X)ᵐᵒᵖ × X))) → X := fun p ↦ p.1.1.unop p.1.2
  refine ⟨Set.univ, φ, fun x ↦ ⟨⟨(1, x), trivial⟩, rfl⟩, fun f ↦ ?_⟩
  rcases f.2 with hbij | ⟨k, hk⟩
  · let σ : Equiv.Perm X := Equiv.ofBijective f.1.unop hbij
    refine ⟨⟨fun _ ↦ 1, MulOpposite.op σ⟩, fun _ _ ↦ trivial, ?_⟩
    rintro ⟨g, x⟩ _
    change (g * MulOpposite.op σ).unop x = f.1.unop (g.unop x)
    have hmul : (g * MulOpposite.op σ).unop = σ * g.unop := rfl
    rw [hmul, Equiv.Perm.mul_apply]
    rfl
  · refine ⟨⟨fun g ↦ ((⟨g.unop.symm k⟩ : RightZeroSemigroup X) :
        WithOne (RightZeroSemigroup X)), 1⟩, fun _ _ ↦ trivial, ?_⟩
    rintro ⟨g, x⟩ _
    change (g * 1).unop (g.unop.symm k) = f.1.unop (g.unop x)
    rw [mul_one, g.unop.apply_symm_apply, hk (g.unop x)]

/-- Every finite `(X, groupOrConstSubmonoid X)` is covered by an iterated wreath product of finite
simple groups and `FlipFlopRight`. -/
theorem groupOrConstSubmonoid_coveredByIteratedWreath (X : Type) [Finite X] :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight
      (EndRight.submonoidRightAction (groupOrConstSubmonoid X)) := by
  have _ : Finite (Equiv.Perm X)ᵐᵒᵖ := Finite.of_equiv (Equiv.Perm X) MulOpposite.opEquiv
  have hC := rightZeroAction_coveredByIteratedWreath X
  have hG := finite_group_coveredByIteratedWreath (Equiv.Perm X)ᵐᵒᵖ
  exact CoveredByIteratedWreath.of_covers (covers_groupOrConstSubmonoid X)
    (CoveredByIteratedWreath.wreath
      IsFiniteSimpleGroupOrFlipFlopRight.finite
      IsFiniteSimpleGroupOrFlipFlopRight.nonempty
      hC hG)

/-- Co-rank step for full transformation monoids: `EndRight (Fin (n + 2))` is covered by
`EndRight (Fin (n + 1)) ≀ groupOrConstSubmonoid (Fin (n + 2))`. -/
theorem covers_endRight_fin_succ_succ (n : ℕ) :
    Covers (EndRight.rightAction (Fin (n + 2)))
      (WreathProduct.rightAction (EndRight.rightAction (Fin (n + 1)))
        (EndRight.submonoidRightAction (groupOrConstSubmonoid (Fin (n + 2))))) := by
  classical
  let φ : (↥(Set.univ : Set (Fin (n + 2) × Fin (n + 1)))) → Fin (n + 2) :=
    fun p ↦ p.1.1.succAbove p.1.2
  refine ⟨Set.univ, φ, fun x ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_ne x
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    exact ⟨⟨(i, j), trivial⟩, hj⟩
  · by_cases hbij : Function.Bijective f.unop
    · let b : groupOrConstSubmonoid (Fin (n + 2)) := ⟨f, Or.inl hbij⟩
      let u : Fin (n + 2) → EndRight (Fin (n + 1)) := fun i ↦
        EndRight.of (Fin (n + 1)) fun j ↦
          Classical.choose (Fin.exists_succAbove_eq
            (show f.unop (i.succAbove j) ≠ f.unop i from
              hbij.1.ne (Fin.succAbove_ne i j)))
      refine ⟨⟨u, b⟩, fun _ _ ↦ trivial, ?_⟩
      rintro ⟨i, j⟩ _
      change (f.unop i).succAbove ((u i).unop j) = f.unop (i.succAbove j)
      dsimp only [u]
      rw [EndRight.of_unop]
      exact Classical.choose_spec (Fin.exists_succAbove_eq
        (show f.unop (i.succAbove j) ≠ f.unop i from
          hbij.1.ne (Fin.succAbove_ne i j)))
    · have hnsurj : ¬ Function.Surjective f.unop := fun hsurj ↦
        hbij ((Fintype.bijective_iff_surjective_and_card f.unop).mpr ⟨hsurj, rfl⟩)
      have hex : ∃ k : Fin (n + 2), ∀ x : Fin (n + 2), f.unop x ≠ k := by
        by_contra hnone
        push Not at hnone
        exact hnsurj hnone
      obtain ⟨k, hk⟩ := hex
      let b : groupOrConstSubmonoid (Fin (n + 2)) :=
        ⟨EndRight.of (Fin (n + 2)) (fun _ ↦ k), Or.inr ⟨k, fun _ ↦ rfl⟩⟩
      let u : Fin (n + 2) → EndRight (Fin (n + 1)) := fun i ↦
        EndRight.of (Fin (n + 1)) fun j ↦
          Classical.choose (Fin.exists_succAbove_eq (hk (i.succAbove j)))
      refine ⟨⟨u, b⟩, fun _ _ ↦ trivial, ?_⟩
      rintro ⟨i, j⟩ _
      change k.succAbove ((u i).unop j) = f.unop (i.succAbove j)
      dsimp only [u]
      rw [EndRight.of_unop]
      exact Classical.choose_spec (Fin.exists_succAbove_eq (hk (i.succAbove j)))

/-- Every full right transformation monoid `EndRight (Fin n)` is covered by an iterated wreath
product of finite simple groups and `FlipFlopRight`. -/
theorem endRight_fin_coveredByIteratedWreath (n : ℕ) :
    CoveredByIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight
      (EndRight.rightAction (Fin n)) := by
  induction n with
  | zero =>
    refine coveredBy_of_covers_flipFlopRight ?_
    exact ⟨∅, fun y ↦ (Set.mem_empty_iff_false y.1 |>.mp y.2).elim,
      fun i ↦ i.elim0,
      fun _ ↦ ⟨1, fun _ hy ↦ (Set.mem_empty_iff_false _ |>.mp hy).elim,
        fun _ hy ↦ (Set.mem_empty_iff_false _ |>.mp hy).elim⟩⟩
  | succ m ih =>
    cases m with
    | zero =>
      refine coveredBy_of_covers_flipFlopRight ?_
      refine ⟨Set.univ, fun _ ↦ 0, fun i ↦ ⟨⟨true, trivial⟩, (Fin.eq_zero i).symm⟩,
        fun _ ↦ ⟨1, fun _ _ ↦ trivial, fun _ _ ↦ ?_⟩⟩
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    | succ k =>
      have hM := groupOrConstSubmonoid_coveredByIteratedWreath (Fin (k + 2))
      have hw := CoveredByIteratedWreath.wreath
        IsFiniteSimpleGroupOrFlipFlopRight.finite
        IsFiniteSimpleGroupOrFlipFlopRight.nonempty
        ih hM
      exact CoveredByIteratedWreath.of_covers (covers_endRight_fin_succ_succ k) hw

end TransformationDecomposition

/-! ### 5. Krohn–Rhodes Prime Decomposition Theorem and Dual -/

section KrohnRhodesMain

/-- **Krohn–Rhodes Prime Decomposition Theorem**: every finite semigroup `S : Type u` divides an
iterated right wreath product of finite simple groups and the right flip-flop monoid
`FlipFlopRight` ($R_2^1$). -/
theorem krohnRhodes_dividesIteratedWreath_right (S : Type u) [Semigroup S] [Finite S] :
    DividesIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight S := by
  classical
  have hfinW : Finite (WithOne S) :=
    Finite.of_equiv (Option S)
      { toFun := fun x ↦ WithOne.recOneCoe none some x
        invFun := fun o ↦ Option.elim o (1 : WithOne S) WithOne.coe
        left_inv := fun x ↦ by cases x using WithOne.recOneCoe <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl }
  let _ : Fintype (WithOne S) := Fintype.ofFinite (WithOne S)
  let n := Fintype.card (WithOne S)
  let e : WithOne S ≃ Fin n := Fintype.equivFin (WithOne S)
  let φ : EndRight (WithOne S) →ₙ* EndRight (Fin n) :=
    { toFun := fun f ↦ EndRight.of (Fin n) (e ∘ f.unop ∘ e.symm)
      map_mul' := fun f g ↦ EndRight.ext fun i ↦ by
        change e ((f * g).unop (e.symm i)) = e (g.unop (e.symm (e (f.unop (e.symm i)))))
        rw [EndRight.mul_apply, Equiv.symm_apply_apply] }
  have hφ : Function.Injective φ := by
    intro f g hEq
    apply EndRight.ext
    intro y
    have hi := congrArg (fun k : EndRight (Fin n) ↦ e.symm (k.unop (e y))) hEq
    change e.symm (e (f.unop (e.symm (e y)))) = e.symm (e (g.unop (e.symm (e y)))) at hi
    simpa only [Equiv.symm_apply_apply] using hi
  have hS_to_end : Divides S (EndRight (WithOne S)) :=
    Divides.of_injective (toEndRightHom S) (toEndRightHom_injective S)
  have hend_to_fin : Divides (EndRight (WithOne S)) (EndRight (Fin n)) :=
    Divides.of_injective φ hφ
  have hfin_div : DividesIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (EndRight (Fin n)) :=
    (endRight_fin_coveredByIteratedWreath n).to_dividesIteratedWreath
      (isFaithfulRightAction_endRight (Fin n))
  exact hfin_div.trans_divides (hS_to_end.trans hend_to_fin)

/-- Dual Krohn–Rhodes decomposition via `MulOpposite`: for any finite semigroup `S`, `S` divides
the opposite `Tᵐᵒᵖ` of an iterated right wreath product `T` of finite simple groups and
`FlipFlopRight`. -/
theorem krohnRhodes_op_dividesIteratedWreath_right (S : Type u) [Semigroup S] [Finite S] :
    ∃ (T : Type) (_ : Semigroup T),
      InIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight T ∧ Divides S Tᵐᵒᵖ := by
  have _ : Finite Sᵐᵒᵖ := Finite.of_equiv S MulOpposite.opEquiv
  obtain ⟨T, _, hT, hdiv⟩ := krohnRhodes_dividesIteratedWreath_right Sᵐᵒᵖ
  refine ⟨T, inferInstance, hT, Divides.op_iff.mp ?_⟩
  have heq : T ≃* (Tᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (MulOpposite.op x)
      invFun := fun x ↦ x.unop.unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact hdiv.trans (Divides.of_mulEquiv heq)

private theorem group_right_cancel_aux {T : Type*} (instS : Semigroup T) (instG : Group T)
    (hsem : instG.toSemigroup = instS) {a b c : T}
    (h : @Mul.mul T instS.toMul a c = @Mul.mul T instS.toMul b c) : a = b := by
  subst hsem
  let _ := instG
  exact mul_right_cancel h

/-- Concrete `[Nontrivial]` witnesses for `krohnRhodes_dividesIteratedWreath_right`:
`Equiv.Perm (Fin 3)` ($S_3$) and `FlipFlopLeft` ($L_2^1$) divide iterated right wreath products over
`IsFiniteSimpleGroupOrFlipFlopRight`, while `Multiplicative (ZMod 2)` is a simple-group semigroup
and `FlipFlopRight` is not. -/
theorem exists_nontrivial_krohnRhodes_witnesses :
    DividesIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight (Equiv.Perm (Fin 3)) ∧
      DividesIteratedWreath IsFiniteSimpleGroupOrFlipFlopRight FlipFlopLeft ∧
      IsSimpleGroupSemigroup (Multiplicative (ZMod 2)) ∧
      ¬ IsSimpleGroupSemigroup FlipFlopRight := by
  have _ : Finite FlipFlopLeft :=
    Finite.of_equiv (Option (LeftZeroSemigroup Bool))
      { toFun := fun x ↦ WithOne.recOneCoe none (fun a ↦ some a) x
        invFun := fun o ↦ Option.elim o (1 : FlipFlopLeft) WithOne.coe
        left_inv := fun x ↦ by cases x using WithOne.recOneCoe <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl }
  have _ : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.toAdd
  refine ⟨krohnRhodes_dividesIteratedWreath_right (Equiv.Perm (Fin 3)),
    krohnRhodes_dividesIteratedWreath_right FlipFlopLeft, ?_, ?_⟩
  · have := isSimpleGroup_multiplicative_zmod_two
    exact IsSimpleGroupSemigroup.of_group (Multiplicative (ZMod 2))
  · rintro ⟨_, instG, hsem, _⟩
    let t : FlipFlopRight := ((⟨true⟩ : RightZeroSemigroup Bool) : FlipFlopRight)
    let f : FlipFlopRight := ((⟨false⟩ : RightZeroSemigroup Bool) : FlipFlopRight)
    have hcancel := group_right_cancel_aux inferInstance instG hsem (a := f) (b := t) (c := t) rfl
    exact absurd (congrArg (fun x : FlipFlopRight ↦
      WithOne.recOneCoe (motive := fun _ ↦ Bool) false (fun r ↦ r.val) x) hcancel) (by decide)

end KrohnRhodesMain

end Semigroup
