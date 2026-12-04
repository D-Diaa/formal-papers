module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.Holomorph.BorsInvariant
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.Algebra.Group.TransferInstance

/-!
# Nonabelian Simple-Power Bors Bounds and Characteristically Simple Reductions

For a finite group $G$, the group Bors invariant $\mathfrak{F}(G)$ satisfies submultiplicativity
$\mathfrak{F}(G) \le \mathfrak{F}(N) \cdot \mathfrak{F}(G / N)$ across every characteristic
subgroup $N \le G$ (`Group.borsF_le_mul_of_characteristic`). Consequently, verifying the global
bound $\mathfrak{F}(G) \le |G|$ for all finite groups reduces by strong induction on $|G|$ via a
minimal nontrivial characteristic subgroup to finite characteristically simple groups, which are
either elementary abelian $p$-groups (solvable) or finite direct powers $S^n$ ($n \ge 1$) of a
finite nonabelian simple group $S$.

This module defines the universe-polymorphic `Prop`-packaged statement
`Group.NonabelianSimplePowerBorsBound.{u}` asserting $2 \cdot \mathfrak{F}(S^n) \le |S^n|$ for
every finite nonabelian simple group $S$ and every $n \ge 1$, proves its universe independence via
`ULift` and isomorphism invariance of `Group.borsF`, records a sharpness in Lean with standard
axioms witness showing
that `[Group.IsNonabelianSimple S]` cannot be relaxed to `[IsSimpleGroup S]` (via
`Multiplicative (ZMod 3)`), and establishes the characteristically simple and global reductions in
standard Lean axioms.

## Main declarations

- `Group.NonabelianSimplePowerBorsBound`: `Prop`-packaged statement
  $2 \cdot \mathfrak{F}(S^n) \le |S^n|$ for all finite nonabelian simple groups $S$ and $n \ge 1$.
- `Group.nonabelianSimplePowerBorsBound_def`, `Group.nonabelianSimplePowerBorsBound_iff`:
  definitional unfolding and logical equivalence for `Group.NonabelianSimplePowerBorsBound`.
- `Group.NonabelianSimplePowerBorsBound.of_universe`,
  `Group.nonabelianSimplePowerBorsBound_iff_of_universe`: universe invariance of
  `Group.NonabelianSimplePowerBorsBound`.
- `Group.not_two_mul_borsF_fin_one_pi_le_natCard_multiplicative_zmod_three`: sharpness in Lean with
  standard axioms
  witness showing `[Group.IsNonabelianSimple S]` cannot be relaxed to `[IsSimpleGroup S]`.
- `Group.two_mul_borsF_le_natCard_of_isCharacteristicallySimple_not_isSolvable`: reduction from
  `Group.NonabelianSimplePowerBorsBound` to finite non-solvable characteristically simple groups.
- `Group.borsF_le_natCard_of_isCharacteristicallySimple_of_solvable`: combined bound
  $\mathfrak{F}(M) \le |M|$ for any finite characteristically simple group $M$ given the solvable
  bound on $M$.
- `Group.borsF_le_natCard_of_nonabelianSimplePowerBorsBound_of_solvable_bound`: strong-induction
  reduction deriving $\mathfrak{F}(G) \le |G|$ for all finite groups $G$ from
  `Group.NonabelianSimplePowerBorsBound` and the solvable-group bound $\mathfrak{F}(H) \le |H|$.
-/

public section

namespace Group

/-! ### Nonabelian simple-power Bors bound predicate and universe invariance -/

section PredicateAndUniverse

/-- Every finite direct power $S^n$ ($n \ge 1$) of a finite nonabelian simple group $S$ satisfies
$2 \cdot \mathfrak{F}(S^n) \le |S^n|$, equivalently $\mathfrak{f}(S^n) \le 1/2$. -/
def NonabelianSimplePowerBorsBound.{u} : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [Group.IsNonabelianSimple S] (n : ℕ),
    1 ≤ n → 2 * Group.borsF (Fin n → S) ≤ Nat.card (Fin n → S)

/-- Definitional expansion of `Group.NonabelianSimplePowerBorsBound`. -/
theorem nonabelianSimplePowerBorsBound_def.{u} :
    NonabelianSimplePowerBorsBound.{u} =
      (∀ (S : Type u) [Group S] [Finite S] [Group.IsNonabelianSimple S] (n : ℕ),
        1 ≤ n → 2 * Group.borsF (Fin n → S) ≤ Nat.card (Fin n → S)) := by
  rfl

/-- Logical equivalence unfolding `Group.NonabelianSimplePowerBorsBound`. -/
@[simp, grind =]
theorem nonabelianSimplePowerBorsBound_iff.{u} :
    NonabelianSimplePowerBorsBound.{u} ↔
      ∀ (S : Type u) [Group S] [Finite S] [Group.IsNonabelianSimple S] (n : ℕ),
        1 ≤ n → 2 * Group.borsF (Fin n → S) ≤ Nat.card (Fin n → S) := by
  rfl

/-- `Group.NonabelianSimplePowerBorsBound` transfers across arbitrary universes `u` and `v`. -/
theorem NonabelianSimplePowerBorsBound.of_universe.{u, v}
    (h : NonabelianSimplePowerBorsBound.{u}) : NonabelianSimplePowerBorsBound.{v} := by
  intro S _ _ hS n hn
  obtain ⟨k, ⟨eFin⟩⟩ := Finite.exists_equiv_fin S
  let eSub : {i : ℕ // i < k} ≃ Fin k :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun i ↦ ⟨i.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : ULift.{u} {i : ℕ // i < k} ≃ S := Equiv.ulift.trans (eSub.trans eFin.symm)
  let _ : Group (ULift.{u} {i : ℕ // i < k}) := e.group
  have : Finite (ULift.{u} {i : ℕ // i < k}) := Finite.of_equiv S e.symm
  let eMul : ULift.{u} {i : ℕ // i < k} ≃* S := e.mulEquiv
  have : Group.IsNonabelianSimple (ULift.{u} {i : ℕ // i < k}) :=
    Group.IsNonabelianSimple.of_mulEquiv eMul.symm
  let ePi : (Fin n → ULift.{u} {i : ℕ // i < k}) ≃* (Fin n → S) :=
    MulEquiv.piCongrRight fun _ ↦ eMul
  rw [← ePi.groupBorsF_eq, ← Nat.card_congr ePi.toEquiv]
  exact h (ULift.{u} {i : ℕ // i < k}) n hn

/-- `Group.NonabelianSimplePowerBorsBound` is independent of the universe parameter. -/
theorem nonabelianSimplePowerBorsBound_iff_of_universe.{u, v} :
    NonabelianSimplePowerBorsBound.{u} ↔ NonabelianSimplePowerBorsBound.{v} :=
  ⟨NonabelianSimplePowerBorsBound.of_universe, NonabelianSimplePowerBorsBound.of_universe⟩

end PredicateAndUniverse

/-! ### Sharpness witness on abelian simple groups -/

section SharpnessWitness

/-- Sharpness witness showing `[Group.IsNonabelianSimple S]` cannot be weakened to
`[IsSimpleGroup S]` in `Group.NonabelianSimplePowerBorsBound`: the cyclic group
`Multiplicative (ZMod 3)` is simple of order `3`, yet
$2 \cdot \mathfrak{F}((\mathbb{Z}/3\mathbb{Z})^1) = 6 > 3 = |(\mathbb{Z}/3\mathbb{Z})^1|$. -/
theorem not_two_mul_borsF_fin_one_pi_le_natCard_multiplicative_zmod_three :
    IsSimpleGroup (Multiplicative (ZMod 3)) ∧
      ¬ (2 * Group.borsF (Fin 1 → Multiplicative (ZMod 3)) ≤
        Nat.card (Fin 1 → Multiplicative (ZMod 3))) := by
  have hsimp : IsSimpleGroup (Multiplicative (ZMod 3)) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact isSimpleGroup_of_prime_card (p := 3) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  refine ⟨hsimp, ?_⟩
  let e : (Fin 1 → Multiplicative (ZMod 3)) ≃* Multiplicative (ZMod 3) :=
    MulEquiv.piUnique (fun _ : Fin 1 ↦ Multiplicative (ZMod 3))
  rw [e.groupBorsF_eq, Nat.card_congr e.toEquiv, Group.borsF_multiplicative_zmod_three,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

end SharpnessWitness

/-! ### Characteristically simple and global strong-induction reductions -/

section CharacteristicallySimpleReductions

private lemma exists_characteristic_isCharacteristicallySimple_of_finite (G : Type*) [Group G]
    [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, M.Characteristic ∧ Group.IsCharacteristicallySimple M := by
  obtain ⟨M, ⟨hMchar, hMne⟩, hMmin⟩ :=
    Set.Finite.exists_minimal (Set.toFinite {H : Subgroup G | H.Characteristic ∧ H ≠ ⊥})
      ⟨⊤, inferInstance, bot_ne_top.symm⟩
  refine ⟨M, hMchar, Group.isCharacteristicallySimple_iff.mpr
    ⟨(Subgroup.nontrivial_iff_ne_bot M).mpr hMne, fun K hKchar ↦ ?_⟩⟩
  by_contra hK
  push Not at hK
  have hmap_char : (K.map M.subtype).Characteristic :=
    Subgroup.characteristic_of_characteristic_of_characteristic
  have hmap_ne : K.map M.subtype ≠ ⊥ := fun hbot ↦ by
    rw [Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] at hbot
    exact hK.1 hbot
  have hM_le : M ≤ K.map M.subtype :=
    hMmin ⟨hmap_char, hmap_ne⟩ (Subgroup.map_subtype_le K)
  apply hK.2
  rw [eq_top_iff]
  intro x _
  rcases Subgroup.mem_map.mp (hM_le x.2) with ⟨y, hyK, hyx⟩
  exact Subtype.ext hyx ▸ hyK

/-- Under `Group.NonabelianSimplePowerBorsBound`, every finite non-solvable characteristically
simple group $M$ satisfies $2 \cdot \mathfrak{F}(M) \le |M|$. -/
theorem two_mul_borsF_le_natCard_of_isCharacteristicallySimple_not_isSolvable.{u}
    (hbound : NonabelianSimplePowerBorsBound.{u}) {M : Type u} [Group M] [Finite M]
    [Group.IsCharacteristicallySimple M] (hnsolv : ¬ Group.IsSolvable M) :
    2 * Group.borsF M ≤ Nat.card M := by
  obtain ⟨n, T, hn, hTsimp, ⟨e⟩⟩ :=
    Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi (N := M)
  have hTnonab : Group.IsNonabelianSimple T :=
    ⟨fun hTcomm ↦ hnsolv <| Group.isSolvable_of_comm
      (IsMulCommutative.of_comm fun x y ↦ e.injective <| by
        rw [map_mul, map_mul]
        funext i
        exact hTcomm.is_comm.comm _ _).is_comm.comm⟩
  rw [e.groupBorsF_eq, Nat.card_congr e.toEquiv]
  exact hbound T n hn

/-- Under `Group.NonabelianSimplePowerBorsBound`, any finite characteristically simple group $M$
satisfies $\mathfrak{F}(M) \le |M|$ once this bound holds whenever $M$ is solvable. -/
theorem borsF_le_natCard_of_isCharacteristicallySimple_of_solvable.{u}
    (hbound : NonabelianSimplePowerBorsBound.{u}) {M : Type u} [Group M] [Finite M]
    [Group.IsCharacteristicallySimple M] (hsolv : Group.IsSolvable M → Group.borsF M ≤ Nat.card M) :
    Group.borsF M ≤ Nat.card M := by
  by_cases hM : Group.IsSolvable M
  · exact hsolv hM
  · have h2 := two_mul_borsF_le_natCard_of_isCharacteristicallySimple_not_isSolvable hbound hM
    omega

private lemma borsF_le_natCard_strong_aux.{u}
    (hbound : NonabelianSimplePowerBorsBound.{u})
    (hsolv : ∀ (H : Type u) [Group H] [Finite H] [Group.IsSolvable H],
      Group.borsF H ≤ Nat.card H) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n → Group.borsF G ≤ Nat.card G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hcard
    by_cases hsub : Subsingleton G
    · have : Group.IsSolvable G := Group.isSolvable_of_comm fun _ _ ↦ Subsingleton.elim _ _
      exact hsolv G
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨M, hMchar, hMcs⟩ := exists_characteristic_isCharacteristicallySimple_of_finite G
      have hM_le : Group.borsF M ≤ Nat.card M :=
        borsF_le_natCard_of_isCharacteristicallySimple_of_solvable hbound fun _ ↦ hsolv M
      have hM_gt1 : 1 < Nat.card M := Finite.one_lt_card
      have hQ_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      rw [hcard] at hmul
      have hQ_lt : Nat.card (G ⧸ M) < n := by nlinarith
      exact Group.borsF_le_natCard_of_characteristic M hM_le (ih _ hQ_lt (G ⧸ M) rfl)

/-- Under `Group.NonabelianSimplePowerBorsBound` and the solvable-group bound
$\mathfrak{F}(H) \le |H|$, every finite group $G$ satisfies $\mathfrak{F}(G) \le |G|$. -/
theorem borsF_le_natCard_of_nonabelianSimplePowerBorsBound_of_solvable_bound.{u}
    (hbound : NonabelianSimplePowerBorsBound.{u})
    (hsolv : ∀ (H : Type u) [Group H] [Finite H] [Group.IsSolvable H],
      Group.borsF H ≤ Nat.card H)
    {G : Type u} [Group G] [Finite G] : Group.borsF G ≤ Nat.card G :=
  borsF_le_natCard_strong_aux hbound hsolv (Nat.card G) G rfl

end CharacteristicallySimpleReductions

end Group
