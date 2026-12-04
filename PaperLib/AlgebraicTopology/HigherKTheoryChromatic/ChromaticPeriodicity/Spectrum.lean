/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticNilpotence

/-!
# Chromatic-Type Calculus and Nilpotence Corollaries on Symmetric Spectra

`@[megatheorem_corollary]` consequences of `hopkins_smith_thick_subcategory` and
`nishida_nilpotence` in `TauCeti.SymmetricSpectrum`, together with helper lemmas in Lean with
standard axioms on `IsSmashNilpotent` and `IsFiniteSpectrum`:

- Order-theoretic and lattice properties of `chromaticTower p` (`chromaticTower_strictAnti`,
  `chromaticTower_antitone`, `chromaticTower_le_iff`, `chromaticTower_lt_iff`,
  `chromaticTower_injective`, `exists_finite_of_chromaticType`).
- Canonical `chromaticType` invariant and its algebraic calculus (stably equivalent spectra, circle
  suspension, retracts, derived smash products, and ultrametric mapping-cone formulas).
- Nilpotence corollaries for positive-degree maps between sphere suspensions.

## Main declarations

* `TauCeti.SymmetricSpectrum.{IsSmashNilpotent.comp_left, IsSmashNilpotent.comp_right,
  isFiniteSpectrum_mappingCone}`.
* `TauCeti.SymmetricSpectrum.{chromaticTower_strictAnti, chromaticTower_antitone,
  chromaticTower_le_iff, chromaticTower_lt_iff, chromaticTower_injective,
  chromaticTower_eq_iff, modP_acyclic_lt_chromaticTower, exists_finite_of_chromaticType}`.
* `TauCeti.SymmetricSpectrum.{chromaticType, chromaticType_spec, chromaticType_eq_iff,
  le_chromaticType_iff, chromaticType_le_iff, chromaticType_unit,
  chromaticType_of_stablyEquivalent, chromaticType_suspension, chromaticType_le_of_retract,
  isFiniteSpectrum_smash_of_chromaticTower_one, not_isHomologyAcyclic_modP_smash,
  chromaticType_smash_eq_max, chromaticType_smash_eq_max_of_pos,
  min_chromaticType_le_mappingCone, not_isHomologyAcyclic_modP_mappingCone_of_ne,
  chromaticType_mappingCone_eq_min_of_ne}`.
* `TauCeti.SymmetricSpectrum.{exists_smashPow_stablyNullhomotopic_sphereSuspension,
  isSmashNilpotent_comp_left_of_sphereSuspension, isSmashNilpotent_comp_right_of_sphereSuspension,
  not_exists_section_sphereSuspension_to_unit, not_stablyEquivalent_sphereSuspension_unit,
  not_isStableHomotopyEquivalence_sphereSuspension_to_unit,
  not_isStableHomotopyEquivalence_unit_to_sphereSuspension}`.
-/

public section

namespace TauCeti
namespace SymmetricSpectrum

open CategoryTheory MonoidalCategory Limits PaperLib.SymmetricSpectrum

/-! ### 1. Helper lemmas on `IsSmashNilpotent` and `IsFiniteSpectrum` -/

/-- Smash-nilpotence is closed under precomposition. -/
theorem IsSmashNilpotent.comp_left {W X Y : SymmetricSpectrum} (g : W ⟶ X) {f : X ⟶ Y}
    (hf : IsSmashNilpotent f) : IsSmashNilpotent (g ≫ f) := by
  rw [isSmashNilpotent_def] at hf ⊢
  obtain ⟨k, hk, hnull⟩ := hf
  exact ⟨k, hk, by rw [smashPowMap_comp]; exact hnull.comp_left (smashPowMap g k)⟩

/-- Smash-nilpotence is closed under postcomposition. -/
theorem IsSmashNilpotent.comp_right {X Y Z : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : IsSmashNilpotent f) (h : Y ⟶ Z) : IsSmashNilpotent (f ≫ h) := by
  rw [isSmashNilpotent_def] at hf ⊢
  obtain ⟨k, hk, hnull⟩ := hf
  exact ⟨k, hk, by rw [smashPowMap_comp]; exact hnull.comp_right (smashPowMap h k)⟩

/-- The mapping cone of any morphism between finite symmetric spectra is finite. -/
theorem isFiniteSpectrum_mappingCone {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hX : IsFiniteSpectrum X) (hY : IsFiniteSpectrum Y) : IsFiniteSpectrum (mappingCone f) :=
  (instIsStableThickIsFiniteSpectrum.prop_mappingCone_two_of_three f).1 hX hY

/-! ### 2. Order-theoretic and lattice corollaries of `chromaticTower p` -/

section ChromaticTowerOrder
variable (p : ℕ) [Fact p.Prime]

/-- The Hopkins–Smith chromatic tower `chromaticTower p` is strictly decreasing. -/
@[megatheorem_corollary]
theorem chromaticTower_strictAnti : StrictAnti (chromaticTower p) :=
  strictAnti_nat_of_succ_lt (chromaticTower_succ_lt p)

/-- The Hopkins–Smith chromatic tower `chromaticTower p` is antitone. -/
@[megatheorem_corollary]
theorem chromaticTower_antitone : Antitone (chromaticTower p) :=
  (chromaticTower_strictAnti p).antitone

/-- Order characterization: `chromaticTower p m ≤ chromaticTower p n ↔ n ≤ m`. -/
@[megatheorem_corollary]
theorem chromaticTower_le_iff {m n : ℕ} :
    chromaticTower p m ≤ chromaticTower p n ↔ n ≤ m :=
  (chromaticTower_strictAnti p).le_iff_ge

/-- Strict order characterization: `chromaticTower p m < chromaticTower p n ↔ n < m`. -/
@[megatheorem_corollary]
theorem chromaticTower_lt_iff {m n : ℕ} :
    chromaticTower p m < chromaticTower p n ↔ n < m :=
  (chromaticTower_strictAnti p).lt_iff_gt

/-- All stages of the Hopkins–Smith chromatic tower are pairwise distinct. -/
@[megatheorem_corollary]
theorem chromaticTower_injective : Function.Injective (chromaticTower p) :=
  (chromaticTower_strictAnti p).injective

/-- Equality characterization for stages of the Hopkins–Smith chromatic tower:
`chromaticTower p m = chromaticTower p n ↔ m = n`. -/
@[megatheorem_corollary]
theorem chromaticTower_eq_iff {m n : ℕ} :
    chromaticTower p m = chromaticTower p n ↔ m = n :=
  (chromaticTower_injective p).eq_iff

/-- The `H(ℤ/p)`-acyclic finite spectra are strictly contained in every finite stage. -/
@[megatheorem_corollary]
theorem modP_acyclic_lt_chromaticTower (n : ℕ) :
    IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) < chromaticTower p n :=
  lt_of_le_of_lt (by rw [← iInf_chromaticTower p]; exact iInf_le (chromaticTower p) (n + 1))
    (chromaticTower_succ_lt p n)

/-- Every finite chromatic type `n : ℕ` is realized by a finite symmetric spectrum in
`chromaticTower p n \ chromaticTower p (n + 1)`. -/
@[megatheorem_corollary]
theorem exists_finite_of_chromaticType (n : ℕ) :
    ∃ X : SymmetricSpectrum, chromaticTower p n X ∧ ¬ chromaticTower p (n + 1) X := by
  have hnot : ¬ chromaticTower p n ≤ chromaticTower p (n + 1) :=
    not_le_of_gt (chromaticTower_succ_lt p n)
  exact Classical.byContradiction fun hall ↦ hnot fun X hX ↦
    Classical.byContradiction fun hX' ↦ hall ⟨X, hX, hX'⟩
end ChromaticTowerOrder

/-! ### 3. Canonical `chromaticType` invariant and its algebraic calculus -/

section ChromaticTypeCalculus
variable (p : ℕ) [Fact p.Prime]

/-- The canonical *chromatic type* of a finite non-`H(ℤ/p)`-acyclic symmetric spectrum `X`:
the unique `n : ℕ` with `X ∈ chromaticTower p n \ chromaticTower p (n + 1)`. -/
@[megatheorem_corollary]
noncomputable def chromaticType {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) : ℕ :=
  (existsUnique_chromaticType_of_not_modP_acyclic p hfin hacyc).exists.choose

/-- Defining specification of `chromaticType`. -/
@[megatheorem_corollary]
theorem chromaticType_spec {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) :
    chromaticTower p (chromaticType p hfin hacyc) X ∧
      ¬ chromaticTower p (chromaticType p hfin hacyc + 1) X :=
  (existsUnique_chromaticType_of_not_modP_acyclic p hfin hacyc).exists.choose_spec

/-- Equality characterization of `chromaticType`. -/
@[megatheorem_corollary]
theorem chromaticType_eq_iff {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) {n : ℕ} :
    chromaticType p hfin hacyc = n ↔ chromaticTower p n X ∧ ¬ chromaticTower p (n + 1) X :=
  ⟨fun h ↦ h ▸ chromaticType_spec p hfin hacyc, fun hn ↦
    (existsUnique_chromaticType_of_not_modP_acyclic p hfin hacyc).unique
      (chromaticType_spec p hfin hacyc) hn⟩

/-- Lower-bound characterization: `n ≤ chromaticType X ↔ chromaticTower p n X`. -/
@[megatheorem_corollary]
theorem le_chromaticType_iff {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) {n : ℕ} :
    n ≤ chromaticType p hfin hacyc ↔ chromaticTower p n X := by
  have hspec := chromaticType_spec p hfin hacyc
  refine ⟨fun hle ↦ chromaticTower_antitone p hle X hspec.1, fun hmem ↦ ?_⟩
  exact Classical.byContradiction fun hle ↦
    hspec.2 (chromaticTower_antitone p (Nat.succ_le_of_lt (lt_of_not_ge hle)) X hmem)

/-- Upper-bound characterization: `chromaticType X ≤ n ↔ ¬ chromaticTower p (n + 1) X`. -/
@[megatheorem_corollary]
theorem chromaticType_le_iff {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) {n : ℕ} :
    chromaticType p hfin hacyc ≤ n ↔ ¬ chromaticTower p (n + 1) X := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_chromaticType_iff]

/-- The sphere spectrum `𝕊 = 𝟙_ SymmetricSpectrum` has chromatic type `0` at every prime `p`. -/
@[megatheorem_corollary]
theorem chromaticType_unit :
    chromaticType p isFiniteSpectrum_unit
      (not_isHomologyAcyclic_eilenbergMacLane_unit (ZMod p)) = 0 :=
  (chromaticType_eq_iff p _ _).2 (chromaticType_sphere_eq_zero p)

/-- Chromatic type is invariant under stable equivalence. -/
@[megatheorem_corollary]
theorem chromaticType_of_stablyEquivalent {X Y : SymmetricSpectrum} (hXY : StablyEquivalent X Y)
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y) :
    chromaticType p hfinX hacycX = chromaticType p hfinY hacycY := by
  have hspecY := chromaticType_spec p hfinY hacycY
  have : IsStableThick (chromaticTower p (chromaticType p hfinY hacycY)) :=
    isStableThick_chromaticTower p _
  have : IsStableThick (chromaticTower p (chromaticType p hfinY hacycY + 1)) :=
    isStableThick_chromaticTower p _
  exact (chromaticType_eq_iff p hfinX hacycX).2
    ⟨(IsStableThick.prop_iff_of_stablyEquivalent hXY).2 hspecY.1,
      fun h ↦ hspecY.2 ((IsStableThick.prop_iff_of_stablyEquivalent hXY).1 h)⟩

/-- Chromatic type is invariant under circle suspension `X ↦ X ∧ S^1`. -/
@[megatheorem_corollary]
theorem chromaticType_suspension {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) :
    let hfinS : IsFiniteSpectrum ((levelSmash X).obj PointedSSet.circle) :=
      (instIsStableThickIsFiniteSpectrum.prop_shift_iff X).2 hfin
    let hacycS : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p))
        ((levelSmash X).obj PointedSSet.circle) := fun h ↦
      hacyc ((((isPrimeThickSmashIdeal_def _).1
        (isPrimeThickSmashIdeal_modP_acyclic p)).1.prop_shift_iff X).1 ⟨hfinS, h⟩).2
    chromaticType p hfinS hacycS = chromaticType p hfin hacyc := by
  intro hfinS hacycS
  have hspec := chromaticType_spec p hfin hacyc
  exact (chromaticType_eq_iff p hfinS hacycS).2
    ⟨((isStableThick_chromaticTower p _).prop_shift_iff X).2 hspec.1,
      fun h ↦ hspec.2 (((isStableThick_chromaticTower p _).prop_shift_iff X).1 h)⟩

/-- Retracts in `stableHoCategory` can only increase or preserve chromatic type:
if `X` is a stable retract of `Y`, then `chromaticType Y ≤ chromaticType X`. -/
@[megatheorem_corollary]
theorem chromaticType_le_of_retract {X Y : SymmetricSpectrum}
    (r : Retract (stableHoFunctor.obj X) (stableHoFunctor.obj Y))
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y) :
    chromaticType p hfinY hacycY ≤ chromaticType p hfinX hacycX :=
  (le_chromaticType_iff p hfinX hacycX).2 <|
    (isStableThick_chromaticTower p _).prop_of_retract r (chromaticType_spec p hfinY hacycY).1

/-- Derived smash product of finite spectra where at least one is rationally acyclic
(`chromaticTower p 1`) is unconditionally finite. -/
@[megatheorem_corollary]
theorem isFiniteSpectrum_smash_of_chromaticTower_one {X Y : SymmetricSpectrum}
    (hfinX : IsFiniteSpectrum X) (hfinY : IsFiniteSpectrum Y)
    (h1 : chromaticTower p 1 X ∨ chromaticTower p 1 Y) :
    IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) :=
  chromaticTower_le_isFiniteSpectrum p 1 _ <|
    (((isPrimeThickSmashIdeal_def _).1
      (isPrimeThickSmashIdeal_chromaticTower p le_rfl)).2.2.2 hfinX hfinY).2 h1

/-- Derived smash product of finite non-`H(ℤ/p)`-acyclic spectra (when finite) is
non-`H(ℤ/p)`-acyclic. -/
@[megatheorem_corollary]
theorem not_isHomologyAcyclic_modP_smash {X Y : SymmetricSpectrum}
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hfinZ : IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y)) :
    ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p))
      (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) := fun hZ ↦
  ((((isPrimeThickSmashIdeal_def _).1
      (isPrimeThickSmashIdeal_modP_acyclic p)).2.2.2 hfinX hfinY).1 ⟨hfinZ, hZ⟩).elim
    (fun hX ↦ hacycX hX.2) (fun hY ↦ hacycY hY.2)

/-- **Smash-product chromatic type formula**: for finite non-`H(ℤ/p)`-acyclic spectra `X, Y` whose
derived smash product `Q(X) ⊗ Q(Y)` is finite, `Q(X) ⊗ Q(Y)` is non-`H(ℤ/p)`-acyclic and its
chromatic type equals `max (chromaticType p X) (chromaticType p Y)`. -/
@[megatheorem_corollary]
theorem chromaticType_smash_eq_max {X Y : SymmetricSpectrum}
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hfinZ : IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y)) :
    chromaticType p hfinZ (not_isHomologyAcyclic_modP_smash p hfinX hacycX hfinY hacycY hfinZ) =
      max (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) := by
  set n := max (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) with hn_def
  rw [chromaticType_eq_iff]
  refine ⟨?_, fun hZ ↦ ?_⟩
  · cases hn : n with
    | zero => rw [chromaticTower_zero p]; exact hfinZ
    | succ k =>
      refine (((isPrimeThickSmashIdeal_def _).1
        (isPrimeThickSmashIdeal_chromaticTower p (Nat.succ_pos k))).2.2.2 hfinX hfinY).2 ?_
      rcases max_choice (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) with hX | hY
      · exact Or.inl ((le_chromaticType_iff p hfinX hacycX).1 (hn.symm.trans (hn_def.trans hX)).le)
      · exact Or.inr ((le_chromaticType_iff p hfinY hacycY).1 (hn.symm.trans (hn_def.trans hY)).le)
  · rcases (((isPrimeThickSmashIdeal_def _).1
        (isPrimeThickSmashIdeal_chromaticTower p (Nat.succ_pos n))).2.2.2 hfinX hfinY).1 hZ with
      hX | hY
    · exact (chromaticType_le_iff p hfinX hacycX).1 (le_max_left _ _) hX
    · exact (chromaticType_le_iff p hfinY hacycY).1 (le_max_right _ _) hY

/-- Unconditional smash-product chromatic type formula when at least one factor has positive
chromatic type: `Q(X) ⊗ Q(Y)` is finite, non-`H(ℤ/p)`-acyclic, and has chromatic type
`max (chromaticType p X) (chromaticType p Y)`. -/
@[megatheorem_corollary]
theorem chromaticType_smash_eq_max_of_pos {X Y : SymmetricSpectrum}
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hpos : 1 ≤ chromaticType p hfinX hacycX ∨ 1 ≤ chromaticType p hfinY hacycY) :
    ∃ (hfinZ : IsFiniteSpectrum (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y))
      (hacycZ : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p))
        (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y)),
      chromaticType p hfinZ hacycZ =
        max (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) := by
  have hfinZ := isFiniteSpectrum_smash_of_chromaticTower_one p hfinX hfinY <|
    hpos.imp (le_chromaticType_iff p hfinX hacycX).1 (le_chromaticType_iff p hfinY hacycY).1
  exact ⟨hfinZ, not_isHomologyAcyclic_modP_smash p hfinX hacycX hfinY hacycY hfinZ,
    chromaticType_smash_eq_max p hfinX hacycX hfinY hacycY hfinZ⟩

/-- **Mapping-cone chromatic type lower bound**:
`min (chromaticType X) (chromaticType Y) ≤ chromaticType (mappingCone f)`. -/
@[megatheorem_corollary]
theorem min_chromaticType_le_mappingCone {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hacycC : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) (mappingCone f)) :
    min (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) ≤
      chromaticType p (isFiniteSpectrum_mappingCone f hfinX hfinY) hacycC := by
  rw [le_chromaticType_iff]
  exact ((isStableThick_chromaticTower p _).prop_mappingCone_two_of_three f).1
    ((le_chromaticType_iff p hfinX hacycX).1 (min_le_left _ _))
    ((le_chromaticType_iff p hfinY hacycY).1 (min_le_right _ _))

/-- If `X` and `Y` have distinct chromatic types, `mappingCone f` is non-`H(ℤ/p)`-acyclic. -/
@[megatheorem_corollary]
theorem not_isHomologyAcyclic_modP_mappingCone_of_ne {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hne : chromaticType p hfinX hacycX ≠ chromaticType p hfinY hacycY) :
    ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) (mappingCone f) := by
  intro hC
  have hCmem : ∀ n : ℕ, chromaticTower p n (mappingCone f) := fun n ↦ by
    have hinf : (⨅ k, chromaticTower p k) (mappingCone f) := by
      rw [iInf_chromaticTower p]; exact ⟨isFiniteSpectrum_mappingCone f hfinX hfinY, hC⟩
    rw [iInf_apply, iInf_Prop_eq] at hinf; exact hinf n
  have hiff : ∀ n : ℕ, chromaticTower p n X ↔ chromaticTower p n Y := fun n ↦
    ⟨fun hX ↦ ((isStableThick_chromaticTower p n).prop_mappingCone_two_of_three f).2.1 hX (hCmem n),
     fun hY ↦ ((isStableThick_chromaticTower p n).prop_mappingCone_two_of_three f).2.2 hY (hCmem n)⟩
  have hspecY := chromaticType_spec p hfinY hacycY
  exact hne <| (chromaticType_eq_iff p hfinX hacycX).2
    ⟨(hiff _).2 hspecY.1, fun h ↦ hspecY.2 ((hiff _).1 h)⟩

/-- **Ultrametric mapping-cone chromatic type formula**: when `chromaticType X ≠ chromaticType Y`,
`chromaticType (mappingCone f) = min (chromaticType X) (chromaticType Y)`. -/
@[megatheorem_corollary]
theorem chromaticType_mappingCone_eq_min_of_ne {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hfinX : IsFiniteSpectrum X) (hacycX : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X)
    (hfinY : IsFiniteSpectrum Y) (hacycY : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) Y)
    (hne : chromaticType p hfinX hacycX ≠ chromaticType p hfinY hacycY) :
    chromaticType p (isFiniteSpectrum_mappingCone f hfinX hfinY)
        (not_isHomologyAcyclic_modP_mappingCone_of_ne p f hfinX hacycX hfinY hacycY hne) =
      min (chromaticType p hfinX hacycX) (chromaticType p hfinY hacycY) := by
  apply le_antisymm _ (min_chromaticType_le_mappingCone p f hfinX hacycX hfinY hacycY _)
  rw [chromaticType_le_iff]; intro hC
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le] at hC
    exact (chromaticType_spec p hfinX hacycX).2 <|
      ((isStableThick_chromaticTower p _).prop_mappingCone_two_of_three f).2.2
        ((le_chromaticType_iff p hfinY hacycY).1 (Nat.succ_le_of_lt hlt)) hC
  · rw [min_eq_right hgt.le] at hC
    exact (chromaticType_spec p hfinY hacycY).2 <|
      ((isStableThick_chromaticTower p _).prop_mappingCone_two_of_three f).2.1
        ((le_chromaticType_iff p hfinX hacycX).1 (Nat.succ_le_of_lt hgt)) hC
end ChromaticTypeCalculus

/-! ### 4. Additional corollaries of `nishida_nilpotence` -/

section NilpotenceCorollaries

end NilpotenceCorollaries

end SymmetricSpectrum
end TauCeti
