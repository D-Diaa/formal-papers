module

public import PaperLib.Algebra.Order.EffectAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.FinCases

/-!
# Algebraic $E$-Test Spaces and Gudder's Representation Theorem

This module develops $E$-test spaces in the sense of Gudder (1997), algebraicity via
perspectivity invariance of orthogonality, the induced quotient effect algebra, and Gudder's
representation theorem showing that every nontrivial effect algebra is isomorphic to the quotient
of its canonical algebraic $E$-test space.

## Main declarations

- `PaperLib.EffectAlgebra.ETestSpace`: $E$-test space `(X, T)` with nonempty outcome set `X` and
  comparable-trivial tests `T ⊆ (X → ℕ)` covering every outcome.
- `PaperLib.EffectAlgebra.ETestSpace.events`, `PaperLib.EffectAlgebra.ETestSpace.Event`: events
  dominated by a test.
- `PaperLib.EffectAlgebra.ETestSpace.Orthogonal`, `PaperLib.EffectAlgebra.ETestSpace.Local`,
  `PaperLib.EffectAlgebra.ETestSpace.PerspVia`, `PaperLib.EffectAlgebra.ETestSpace.Persp`:
  orthogonality, locality, witnessed perspectivity, and perspectivity on events.
- `PaperLib.EffectAlgebra.ETestSpace.IsAlgebraic`: algebraic $E$-test spaces in which perspectivity
  preserves orthogonality.
- `PaperLib.EffectAlgebra.ETestSpace.Quotient`, `PaperLib.EffectAlgebra.ETestSpace.pi`,
  `PaperLib.EffectAlgebra.ETestSpace.Quotient.instEffectAlgebra`,
  `PaperLib.EffectAlgebra.ETestSpace.Quotient.instNontrivial`: quotient effect algebra of an
  algebraic $E$-test space.
- `PaperLib.EffectAlgebra.ETestSpace.canonicalTestSpace`,
  `PaperLib.EffectAlgebra.ETestSpace.canonicalIso`: canonical algebraic $E$-test space on
  `P \ {0}` and Gudder's representation isomorphism `Quotient (canonicalTestSpace P) ≃ P`.
- `PaperLib.EffectAlgebra.ETestSpace.twoCoinTestSpace`,
  `PaperLib.EffectAlgebra.ETestSpace.nonAlgebraicTestSpace`: nontrivial witnesses separating
  algebraic (including non-orthomodular) and non-algebraic $E$-test spaces.
-/

public section

namespace PaperLib

namespace EffectAlgebra

/-- In any nontrivial effect algebra, `1 ≠ 0`. -/
theorem one_ne_zero {P : Type*} [EffectAlgebra P] [Nontrivial P] : (1 : P) ≠ 0 := by
  intro h10
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  have ha : a = 0 := le_zero_iff.mp (h10 ▸ le_one a)
  have hb : b = 0 := le_zero_iff.mp (h10 ▸ le_one b)
  exact hab (ha.trans hb.symm)

/-- An *$E$-test space* `(X, tests)` consists of a nonempty outcome set `X` and a collection
`tests ⊆ (X → ℕ)` covering every outcome with positive multiplicity such that comparable tests
are equal. -/
@[ext]
structure ETestSpace (X : Type*) where
  /-- Nonemptiness of the outcome set `X`. -/
  nonempty : Nonempty X
  /-- Collection of tests in `X → ℕ`. -/
  tests : Set (X → ℕ)
  /-- Every outcome `x : X` has positive multiplicity in at least one test. -/
  exists_ne_zero : ∀ x : X, ∃ t ∈ tests, t x ≠ 0
  /-- Comparable tests coincide: `s ≤ t → s = t`. -/
  eq_of_le : ∀ ⦃s t : X → ℕ⦄, s ∈ tests → t ∈ tests → s ≤ t → s = t

namespace ETestSpace

section Basic
variable {X : Type*}

/-- Every $E$-test space has a nonempty set of tests. -/
theorem tests_nonempty (T : ETestSpace X) : T.tests.Nonempty := by
  obtain ⟨x⟩ := T.nonempty
  obtain ⟨t, ht, _⟩ := T.exists_ne_zero x
  exact ⟨t, ht⟩

/-- Every $E$-test space has a nonzero test. -/
theorem exists_mem_tests_ne_zero (T : ETestSpace X) : ∃ t ∈ T.tests, t ≠ 0 := by
  obtain ⟨x⟩ := T.nonempty
  obtain ⟨t, ht, htx⟩ := T.exists_ne_zero x
  exact ⟨t, ht, fun h ↦ htx (congrFun h x)⟩

/-- The zero function is never a test. -/
theorem zero_notMem_tests (T : ETestSpace X) : (0 : X → ℕ) ∉ T.tests := by
  intro h0
  obtain ⟨t, ht, ht0⟩ := T.exists_mem_tests_ne_zero
  exact ht0 (T.eq_of_le h0 ht fun _ ↦ Nat.zero_le _).symm

/-- Every test is nonzero. -/
theorem ne_zero_of_mem_tests {T : ETestSpace X} {t : X → ℕ} (ht : t ∈ T.tests) : t ≠ 0 :=
  fun h ↦ T.zero_notMem_tests (h ▸ ht)

/-- The set of *events* of an $E$-test space `T`: functions `f : X → ℕ` dominated by some test. -/
@[expose]
def events (T : ETestSpace X) : Set (X → ℕ) :=
  {f : X → ℕ | ∃ t ∈ T.tests, f ≤ t}

/-- Type of events of an $E$-test space `T`. -/
abbrev Event (T : ETestSpace X) : Type _ := T.events

/-- Definitional unfolding of `ETestSpace.events`. -/
lemma events_def (T : ETestSpace X) : T.events = {f : X → ℕ | ∃ t ∈ T.tests, f ≤ t} := rfl

/-- Membership characterization for `ETestSpace.events`. -/
@[grind =]
lemma mem_events_iff {T : ETestSpace X} {f : X → ℕ} :
    f ∈ T.events ↔ ∃ t ∈ T.tests, f ≤ t := Iff.rfl

/-- Every test is an event. -/
theorem subset_events (T : ETestSpace X) : T.tests ⊆ T.events :=
  fun t ht ↦ ⟨t, ht, le_rfl⟩

/-- If `t ∈ T.tests`, then `t ∈ T.events`. -/
theorem mem_events_of_mem_tests {T : ETestSpace X} {t : X → ℕ} (ht : t ∈ T.tests) :
    t ∈ T.events :=
  T.subset_events ht

/-- The zero function is always an event. -/
theorem zero_mem_events (T : ETestSpace X) : (0 : X → ℕ) ∈ T.events := by
  obtain ⟨t, ht⟩ := T.tests_nonempty
  exact ⟨t, ht, fun _ ↦ Nat.zero_le _⟩

/-- Events are closed downward in the pointwise order. -/
theorem mem_events_of_le {T : ETestSpace X} {f g : X → ℕ}
    (hfg : f ≤ g) (hg : g ∈ T.events) : f ∈ T.events := by
  obtain ⟨t, ht, hgt⟩ := hg
  exact ⟨t, ht, hfg.trans hgt⟩

/-- The complement `t - f` of an event `f ≤ t` inside a test `t` is an event. -/
theorem sub_mem_events {T : ETestSpace X} {t f : X → ℕ}
    (ht : t ∈ T.tests) (_hft : f ≤ t) : t - f ∈ T.events :=
  ⟨t, ht, tsub_le_self⟩

/-- The zero event in `T.events`. -/
@[expose]
def zeroEvent (T : ETestSpace X) : T.events := ⟨0, T.zero_mem_events⟩

/-- View a test as an element of `T.events`. -/
@[expose]
def Event.ofTest {T : ETestSpace X} {t : X → ℕ} (ht : t ∈ T.tests) : T.events :=
  ⟨t, T.mem_events_of_mem_tests ht⟩

/-- Choice of a test in `T.tests` (canonical up to perspectivity in the quotient). -/
@[expose]
noncomputable def defaultTest (T : ETestSpace X) : T.tests :=
  ⟨T.tests_nonempty.choose, T.tests_nonempty.choose_spec⟩

/-- Two functions `f, g : X → ℕ` are *orthogonal* in `T` (`T.Orthogonal f g`) if `f + g` is an
event of `T`. -/
@[expose]
def Orthogonal (T : ETestSpace X) (f g : X → ℕ) : Prop :=
  f + g ∈ T.events

/-- Definitional unfolding of `ETestSpace.Orthogonal`. -/
lemma orthogonal_def (T : ETestSpace X) (f g : X → ℕ) :
    T.Orthogonal f g = (f + g ∈ T.events) := rfl

/-- Characterization of `ETestSpace.Orthogonal`. -/
@[simp, grind =]
lemma orthogonal_iff {T : ETestSpace X} {f g : X → ℕ} :
    T.Orthogonal f g ↔ f + g ∈ T.events := Iff.rfl

/-- Orthogonality automatically entails event membership of both summands. -/
theorem orthogonal_iff_mem_events {T : ETestSpace X} {f g : X → ℕ} :
    T.Orthogonal f g ↔ f ∈ T.events ∧ g ∈ T.events ∧ f + g ∈ T.events :=
  ⟨fun h ↦ ⟨mem_events_of_le le_self_add h, mem_events_of_le le_add_self h, h⟩,
    fun h ↦ h.2.2⟩

/-- If `T.Orthogonal f g`, then `f + g ∈ T.events`. -/
theorem Orthogonal.add_mem_events {T : ETestSpace X} {f g : X → ℕ} (h : T.Orthogonal f g) :
    f + g ∈ T.events := h

/-- If `T.Orthogonal f g`, then `f ∈ T.events`. -/
theorem Orthogonal.mem_events_left {T : ETestSpace X} {f g : X → ℕ} (h : T.Orthogonal f g) :
    f ∈ T.events :=
  mem_events_of_le le_self_add h

/-- If `T.Orthogonal f g`, then `g ∈ T.events`. -/
theorem Orthogonal.mem_events_right {T : ETestSpace X} {f g : X → ℕ} (h : T.Orthogonal f g) :
    g ∈ T.events :=
  mem_events_of_le le_add_self h

/-- Symmetry of orthogonality in an $E$-test space. -/
@[symm]
theorem Orthogonal.symm {T : ETestSpace X} {f g : X → ℕ} (h : T.Orthogonal f g) :
    T.Orthogonal g f := by
  rwa [orthogonal_def, add_comm]

/-- Symmetric equivalence for orthogonality in an $E$-test space. -/
theorem orthogonal_comm {T : ETestSpace X} {f g : X → ℕ} :
    T.Orthogonal f g ↔ T.Orthogonal g f :=
  ⟨Orthogonal.symm, Orthogonal.symm⟩

instance instSymmOrthogonal (T : ETestSpace X) : Std.Symm T.Orthogonal :=
  ⟨fun _ _ ↦ Orthogonal.symm⟩

/-- Left downward monotonicity of orthogonality. -/
theorem Orthogonal.mono_left {T : ETestSpace X} {f₁ f₂ g : X → ℕ}
    (hf : f₁ ≤ f₂) (h : T.Orthogonal f₂ g) : T.Orthogonal f₁ g :=
  mem_events_of_le (add_le_add_left hf g) h

/-- Right downward monotonicity of orthogonality. -/
theorem Orthogonal.mono_right {T : ETestSpace X} {f g₁ g₂ : X → ℕ}
    (hg : g₁ ≤ g₂) (h : T.Orthogonal f g₂) : T.Orthogonal f g₁ :=
  (h.symm.mono_left hg).symm

/-- `T.Orthogonal 0 f ↔ f ∈ T.events`. -/
@[grind =]
theorem orthogonal_zero_left_iff {T : ETestSpace X} {f : X → ℕ} :
    T.Orthogonal 0 f ↔ f ∈ T.events := by
  simp

/-- `T.Orthogonal f 0 ↔ f ∈ T.events`. -/
@[grind =]
theorem orthogonal_zero_right_iff {T : ETestSpace X} {f : X → ℕ} :
    T.Orthogonal f 0 ↔ f ∈ T.events := by
  simp

/-- Only `0` is orthogonal to a test `t ∈ T.tests`. -/
theorem eq_zero_of_orthogonal_mem_tests {T : ETestSpace X} {t f : X → ℕ}
    (ht : t ∈ T.tests) (h : T.Orthogonal t f) : f = 0 := by
  obtain ⟨s, hs, hle⟩ := h
  have hts : t = s := T.eq_of_le ht hs (le_self_add.trans hle)
  ext x
  have hx := le_antisymm (hts ▸ hle) le_self_add
  have hxi := congrFun hx x
  simp only [Pi.add_apply, Pi.zero_apply] at hxi ⊢
  omega

/-- `T.Orthogonal t f ↔ f = 0` for `t ∈ T.tests`. -/
theorem orthogonal_mem_tests_left_iff {T : ETestSpace X} {t f : X → ℕ} (ht : t ∈ T.tests) :
    T.Orthogonal t f ↔ f = 0 :=
  ⟨eq_zero_of_orthogonal_mem_tests ht,
    fun h ↦ h ▸ orthogonal_zero_right_iff.mpr (T.subset_events ht)⟩

/-- `T.Orthogonal f t ↔ f = 0` for `t ∈ T.tests`. -/
theorem orthogonal_mem_tests_right_iff {T : ETestSpace X} {f t : X → ℕ} (ht : t ∈ T.tests) :
    T.Orthogonal f t ↔ f = 0 := by
  rw [orthogonal_comm, orthogonal_mem_tests_left_iff ht]

/-- If `f ≤ t ∈ T.tests`, then `f` and `t - f` are orthogonal. -/
theorem orthogonal_sub_of_le {T : ETestSpace X} {t f : X → ℕ}
    (ht : t ∈ T.tests) (hft : f ≤ t) : T.Orthogonal f (t - f) := by
  rw [orthogonal_iff, add_tsub_cancel_of_le hft]
  exact T.subset_events ht

/-- Two functions `f, g : X → ℕ` are *locally complementary* in `T` (`T.Local f g`) if
`f + g ∈ T.tests`. -/
@[expose]
def Local (T : ETestSpace X) (f g : X → ℕ) : Prop :=
  f + g ∈ T.tests

/-- Definitional unfolding of `ETestSpace.Local`. -/
lemma local_def (T : ETestSpace X) (f g : X → ℕ) :
    T.Local f g = (f + g ∈ T.tests) := rfl

/-- Characterization of `ETestSpace.Local`. -/
@[simp, grind =]
lemma local_iff {T : ETestSpace X} {f g : X → ℕ} :
    T.Local f g ↔ f + g ∈ T.tests := Iff.rfl

/-- Locality entails event membership of both summands. -/
theorem local_iff_mem_events {T : ETestSpace X} {f g : X → ℕ} :
    T.Local f g ↔ f ∈ T.events ∧ g ∈ T.events ∧ f + g ∈ T.tests :=
  ⟨fun h ↦ ⟨mem_events_of_le le_self_add (T.subset_events h),
    mem_events_of_le le_add_self (T.subset_events h), h⟩, fun h ↦ h.2.2⟩

/-- Locally complementary functions are orthogonal. -/
theorem Local.orthogonal {T : ETestSpace X} {f g : X → ℕ} (h : T.Local f g) :
    T.Orthogonal f g :=
  T.subset_events h

/-- If `T.Local f g`, then `f ∈ T.events`. -/
theorem Local.mem_events_left {T : ETestSpace X} {f g : X → ℕ} (h : T.Local f g) :
    f ∈ T.events :=
  h.orthogonal.mem_events_left

/-- If `T.Local f g`, then `g ∈ T.events`. -/
theorem Local.mem_events_right {T : ETestSpace X} {f g : X → ℕ} (h : T.Local f g) :
    g ∈ T.events :=
  h.orthogonal.mem_events_right

/-- Symmetry of locality. -/
@[symm]
theorem Local.symm {T : ETestSpace X} {f g : X → ℕ} (h : T.Local f g) : T.Local g f := by
  rwa [local_def, add_comm]

/-- Symmetric equivalence for locality. -/
theorem local_comm {T : ETestSpace X} {f g : X → ℕ} : T.Local f g ↔ T.Local g f :=
  ⟨Local.symm, Local.symm⟩

/-- `T.Local 0 f ↔ f ∈ T.tests`. -/
@[grind =]
theorem local_zero_left_iff {T : ETestSpace X} {f : X → ℕ} :
    T.Local 0 f ↔ f ∈ T.tests := by
  simp

/-- `T.Local f 0 ↔ f ∈ T.tests`. -/
@[grind =]
theorem local_zero_right_iff {T : ETestSpace X} {f : X → ℕ} :
    T.Local f 0 ↔ f ∈ T.tests := by
  simp

/-- If `f ≤ t ∈ T.tests`, then `T.Local f (t - f)`. -/
theorem local_sub_of_le {T : ETestSpace X} {t f : X → ℕ}
    (ht : t ∈ T.tests) (hft : f ≤ t) : T.Local f (t - f) := by
  rwa [local_iff, add_tsub_cancel_of_le hft]

/-- `f` and `g` are *perspective via `h`* (`T.PerspVia h f g`) if `f + h ∈ T.tests` and
`g + h ∈ T.tests`. -/
@[expose]
def PerspVia (T : ETestSpace X) (h f g : X → ℕ) : Prop :=
  f + h ∈ T.tests ∧ g + h ∈ T.tests

/-- Definitional unfolding of `ETestSpace.PerspVia`. -/
lemma perspVia_def (T : ETestSpace X) (h f g : X → ℕ) :
    T.PerspVia h f g = (f + h ∈ T.tests ∧ g + h ∈ T.tests) := rfl

/-- Characterization of `ETestSpace.PerspVia`. -/
@[simp, grind =]
lemma perspVia_iff {T : ETestSpace X} {h f g : X → ℕ} :
    T.PerspVia h f g ↔ f + h ∈ T.tests ∧ g + h ∈ T.tests := Iff.rfl

/-- Reformulation of `PerspVia` in terms of `Local`. -/
theorem perspVia_iff_local {T : ETestSpace X} {h f g : X → ℕ} :
    T.PerspVia h f g ↔ T.Local f h ∧ T.Local g h := Iff.rfl

/-- `PerspVia` entails event membership of the witness and both events. -/
theorem perspVia_iff_mem_events {T : ETestSpace X} {h f g : X → ℕ} :
    T.PerspVia h f g ↔
      h ∈ T.events ∧ f ∈ T.events ∧ g ∈ T.events ∧ f + h ∈ T.tests ∧ g + h ∈ T.tests :=
  ⟨fun ⟨hf, hg⟩ ↦ ⟨mem_events_of_le le_add_self (T.subset_events hf),
    mem_events_of_le le_self_add (T.subset_events hf),
    mem_events_of_le le_self_add (T.subset_events hg), hf, hg⟩,
    fun ⟨_, _, _, hf, hg⟩ ↦ ⟨hf, hg⟩⟩

/-- If `T.PerspVia h f g`, then `h ∈ T.events`. -/
theorem PerspVia.mem_events_common {T : ETestSpace X} {h f g : X → ℕ}
    (hp : T.PerspVia h f g) : h ∈ T.events :=
  mem_events_of_le le_add_self (T.subset_events hp.1)

/-- If `T.PerspVia h f g`, then `f ∈ T.events`. -/
theorem PerspVia.mem_events_left {T : ETestSpace X} {h f g : X → ℕ}
    (hp : T.PerspVia h f g) : f ∈ T.events :=
  mem_events_of_le le_self_add (T.subset_events hp.1)

/-- If `T.PerspVia h f g`, then `g ∈ T.events`. -/
theorem PerspVia.mem_events_right {T : ETestSpace X} {h f g : X → ℕ}
    (hp : T.PerspVia h f g) : g ∈ T.events :=
  mem_events_of_le le_self_add (T.subset_events hp.2)

/-- Symmetry of witnessed perspectivity. -/
@[symm]
theorem PerspVia.symm {T : ETestSpace X} {h f g : X → ℕ}
    (hp : T.PerspVia h f g) : T.PerspVia h g f :=
  ⟨hp.2, hp.1⟩

/-- Symmetric equivalence for witnessed perspectivity. -/
theorem perspVia_comm {T : ETestSpace X} {h f g : X → ℕ} :
    T.PerspVia h f g ↔ T.PerspVia h g f :=
  ⟨PerspVia.symm, PerspVia.symm⟩

/-- *Perspectivity* (`T.Persp f g`): there exists a common complement `h` such that
`f + h ∈ T.tests` and `g + h ∈ T.tests`. -/
@[expose]
def Persp (T : ETestSpace X) (f g : X → ℕ) : Prop :=
  ∃ h : X → ℕ, T.PerspVia h f g

/-- Definitional unfolding of `ETestSpace.Persp`. -/
lemma persp_def (T : ETestSpace X) (f g : X → ℕ) :
    T.Persp f g = ∃ h : X → ℕ, T.PerspVia h f g := rfl

/-- Characterization of `ETestSpace.Persp`. -/
@[grind =]
lemma persp_iff {T : ETestSpace X} {f g : X → ℕ} :
    T.Persp f g ↔ ∃ h : X → ℕ, f + h ∈ T.tests ∧ g + h ∈ T.tests := Iff.rfl

/-- Characterization of `Persp` with explicit event membership conditions. -/
theorem persp_iff_exists_mem_events {T : ETestSpace X} {f g : X → ℕ} :
    T.Persp f g ↔
      f ∈ T.events ∧ g ∈ T.events ∧ ∃ h ∈ T.events, f + h ∈ T.tests ∧ g + h ∈ T.tests := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨hh.mem_events_left, hh.mem_events_right, h, hh.mem_events_common, hh.1, hh.2⟩
  · rintro ⟨_, _, h, _, h1, h2⟩
    exact ⟨h, h1, h2⟩

/-- Characterization of `Persp f g` via equal test complements `t₁ - f = t₂ - g`. -/
theorem persp_iff_exists_sub_eq {T : ETestSpace X} {f g : X → ℕ} :
    T.Persp f g ↔
      ∃ t₁ ∈ T.tests, ∃ t₂ ∈ T.tests, f ≤ t₁ ∧ g ≤ t₂ ∧ t₁ - f = t₂ - g := by
  constructor
  · rintro ⟨h, hf, hg⟩
    refine ⟨f + h, hf, g + h, hg, le_self_add, le_self_add, ?_⟩
    ext x
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  · rintro ⟨t₁, ht₁, t₂, ht₂, hf, hg, hsub⟩
    refine ⟨t₁ - f, ?_, ?_⟩
    · rwa [add_tsub_cancel_of_le hf]
    · rwa [hsub, add_tsub_cancel_of_le hg]

/-- If `T.Persp f g`, then `f ∈ T.events`. -/
theorem Persp.mem_events_left {T : ETestSpace X} {f g : X → ℕ} (h : T.Persp f g) :
    f ∈ T.events :=
  let ⟨_, hw⟩ := h; hw.mem_events_left

/-- If `T.Persp f g`, then `g ∈ T.events`. -/
theorem Persp.mem_events_right {T : ETestSpace X} {f g : X → ℕ} (h : T.Persp f g) :
    g ∈ T.events :=
  let ⟨_, hw⟩ := h; hw.mem_events_right

/-- Reflexivity of perspectivity on `T.events`. -/
theorem persp_self_of_mem_events {T : ETestSpace X} {f : X → ℕ} (hf : f ∈ T.events) :
    T.Persp f f := by
  obtain ⟨t, ht, hft⟩ := hf
  exact ⟨t - f, by rwa [add_tsub_cancel_of_le hft], by rwa [add_tsub_cancel_of_le hft]⟩

/-- Reflexivity of perspectivity for subtype events `f : T.events`. -/
theorem persp_refl {T : ETestSpace X} (f : T.events) : T.Persp f.1 f.1 :=
  persp_self_of_mem_events f.2

/-- Symmetry of perspectivity. -/
@[symm]
theorem Persp.symm {T : ETestSpace X} {f g : X → ℕ} (h : T.Persp f g) : T.Persp g f :=
  let ⟨u, hu⟩ := h; ⟨u, hu.symm⟩

/-- Symmetric equivalence for perspectivity. -/
theorem persp_comm {T : ETestSpace X} {f g : X → ℕ} : T.Persp f g ↔ T.Persp g f :=
  ⟨Persp.symm, Persp.symm⟩

instance instSymmPersp (T : ETestSpace X) : Std.Symm T.Persp :=
  ⟨fun _ _ ↦ Persp.symm⟩

/-- Any two tests are perspective (via `0`). -/
theorem persp_of_mem_tests {T : ETestSpace X} {s t : X → ℕ}
    (hs : s ∈ T.tests) (ht : t ∈ T.tests) : T.Persp s t :=
  ⟨0, by simpa using hs, by simpa using ht⟩

/-- An event perspective to `0` must equal `0`. -/
theorem eq_zero_of_persp_zero_left {T : ETestSpace X} {f : X → ℕ} (h : T.Persp 0 f) : f = 0 := by
  obtain ⟨u, hu0, huf⟩ := h
  rw [zero_add] at hu0
  have heq : u = f + u := T.eq_of_le hu0 huf le_add_self
  ext x
  have hx := congrFun heq x
  simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
  omega

/-- `T.Persp 0 f ↔ f = 0`. -/
@[grind =]
theorem persp_zero_left_iff {T : ETestSpace X} {f : X → ℕ} : T.Persp 0 f ↔ f = 0 := by
  refine ⟨eq_zero_of_persp_zero_left, ?_⟩
  rintro rfl
  exact persp_self_of_mem_events T.zero_mem_events

/-- `T.Persp f 0 ↔ f = 0`. -/
@[grind =]
theorem persp_zero_right_iff {T : ETestSpace X} {f : X → ℕ} : T.Persp f 0 ↔ f = 0 := by
  rw [persp_comm, persp_zero_left_iff]

/-- An event perspective to a test is itself a test. -/
theorem mem_tests_of_persp_mem_tests {T : ETestSpace X} {t f : X → ℕ}
    (ht : t ∈ T.tests) (h : T.Persp t f) : f ∈ T.tests := by
  obtain ⟨u, htu, hfu⟩ := h
  have heq : t = t + u := T.eq_of_le ht htu le_self_add
  have hu0 : u = 0 := by
    ext x
    have hx := congrFun heq x
    simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
    omega
  simpa [hu0] using hfu

/-- `T.Persp t f ↔ f ∈ T.tests` whenever `t ∈ T.tests`. -/
theorem persp_mem_tests_left_iff {T : ETestSpace X} {t f : X → ℕ} (ht : t ∈ T.tests) :
    T.Persp t f ↔ f ∈ T.tests :=
  ⟨mem_tests_of_persp_mem_tests ht, fun hf ↦ persp_of_mem_tests ht hf⟩

/-- `T.Persp f t ↔ f ∈ T.tests` whenever `t ∈ T.tests`. -/
theorem persp_mem_tests_right_iff {T : ETestSpace X} {f t : X → ℕ} (ht : t ∈ T.tests) :
    T.Persp f t ↔ f ∈ T.tests := by
  rw [persp_comm, persp_mem_tests_left_iff ht]

/-- `0` is never perspective to any test. -/
theorem not_persp_zero_of_mem_tests {T : ETestSpace X} {t : X → ℕ} (ht : t ∈ T.tests) :
    ¬ T.Persp 0 t := by
  rw [persp_zero_left_iff]
  exact T.ne_zero_of_mem_tests ht

end Basic

/-! ### Algebraic $E$-Test Spaces, Equivalence, and Congruence -/

section Algebraic
variable {X : Type*}

/-- An $E$-test space `T` is *algebraic* (`T.IsAlgebraic`) if perspectivity preserves
orthogonality: `T.Persp f g` and `T.Orthogonal h f` imply `T.Orthogonal h g`. -/
class IsAlgebraic (T : ETestSpace X) : Prop where
  /-- Perspectivity preserves orthogonality to arbitrary events. -/
  orthogonal_of_persp :
    ∀ ⦃f g h : X → ℕ⦄, T.Persp f g → T.Orthogonal h f → T.Orthogonal h g

/-- Characterization of `IsAlgebraic` with explicit event membership assumptions. -/
theorem isAlgebraic_iff {T : ETestSpace X} :
    T.IsAlgebraic ↔
      ∀ ⦃f g h : X → ℕ⦄, f ∈ T.events → g ∈ T.events → h ∈ T.events →
        T.Persp f g → T.Orthogonal h f → T.Orthogonal h g := by
  constructor
  · intro hAlg _ _ _ _ _ _ hfg hhf
    exact hAlg.orthogonal_of_persp hfg hhf
  · intro h
    exact ⟨fun {_ _ _} hfg hhf ↦
      h hfg.mem_events_left hfg.mem_events_right hhf.mem_events_left hfg hhf⟩

/-- Constructor for `IsAlgebraic` from a proof taking explicit event membership hypotheses. -/
theorem IsAlgebraic.of_mem_events {T : ETestSpace X}
    (h : ∀ ⦃f g h : X → ℕ⦄, f ∈ T.events → g ∈ T.events → h ∈ T.events →
      T.Persp f g → T.Orthogonal h f → T.Orthogonal h g) : T.IsAlgebraic :=
  isAlgebraic_iff.mpr h

/-- Under `IsAlgebraic`, perspective events have identical orthogonal complements. -/
theorem IsAlgebraic.orthogonal_iff_of_persp {T : ETestSpace X} [T.IsAlgebraic]
    {f g h : X → ℕ} (hfg : T.Persp f g) : T.Orthogonal h f ↔ T.Orthogonal h g :=
  ⟨IsAlgebraic.orthogonal_of_persp hfg, IsAlgebraic.orthogonal_of_persp hfg.symm⟩

/-- Transitivity of perspectivity in an algebraic $E$-test space. -/
theorem persp_trans {T : ETestSpace X} [T.IsAlgebraic] {f g k : X → ℕ}
    (hfg : T.Persp f g) (hgk : T.Persp g k) : T.Persp f k := by
  obtain ⟨u, hgu, hku⟩ := hgk
  have hug : T.Orthogonal u g := by
    rw [orthogonal_iff, add_comm]
    exact T.subset_events hgu
  have huf : T.Orthogonal u f := IsAlgebraic.orthogonal_of_persp hfg.symm hug
  obtain ⟨t, ht, hfut⟩ := huf.symm
  let v := t - (f + u)
  have hfv : f + (u + v) = t := by
    rw [← add_assoc, add_tsub_cancel_of_le hfut]
  have huvf : T.Orthogonal (u + v) f := by
    rw [orthogonal_iff, add_comm, hfv]
    exact T.subset_events ht
  have huvg : T.Orthogonal (u + v) g := IsAlgebraic.orthogonal_of_persp hfg huvf
  obtain ⟨s, hs, hguvs⟩ := huvg.symm
  have hle₁ : g + u ≤ g + (u + v) := add_le_add_right le_self_add g
  have hgs : g + u = s := T.eq_of_le hgu hs (hle₁.trans hguvs)
  have hguv_eq : g + (u + v) = g + u := le_antisymm (hgs ▸ hguvs) hle₁
  have hv0 : v = 0 := by
    ext x
    have hx := congrFun hguv_eq x
    simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
    omega
  have hft : f + u = t := by
    simpa [hv0] using hfv
  exact ⟨u, hft ▸ ht, hku⟩

/-- Perspectivity is an equivalence relation on `T.events` when `T` is algebraic. -/
theorem persp_equivalence (T : ETestSpace X) [T.IsAlgebraic] :
    Equivalence (fun f g : T.events ↦ T.Persp f.1 g.1) where
  refl f := persp_refl f
  symm h := h.symm
  trans h₁ h₂ := persp_trans h₁ h₂

/-- Left congruence of perspectivity with respect to orthogonality and addition. -/
theorem persp_add_left {T : ETestSpace X} [T.IsAlgebraic] {f₁ f₂ g : X → ℕ}
    (hf : T.Persp f₁ f₂) (hg : T.Orthogonal f₁ g) :
    T.Orthogonal f₂ g ∧ T.Persp (f₁ + g) (f₂ + g) := by
  have hg2 : T.Orthogonal f₂ g := (IsAlgebraic.orthogonal_of_persp hf hg.symm).symm
  refine ⟨hg2, ?_⟩
  obtain ⟨t₁, ht₁, hle₁⟩ := hg
  let u := t₁ - (f₁ + g)
  have h1u : (f₁ + g) + u = t₁ := add_tsub_cancel_of_le hle₁
  have hgu1 : T.Orthogonal (g + u) f₁ := by
    rw [orthogonal_iff, add_comm, ← add_assoc, h1u]
    exact T.subset_events ht₁
  have hgu2 : T.Orthogonal (g + u) f₂ := IsAlgebraic.orthogonal_of_persp hf hgu1
  obtain ⟨t₂, ht₂, hle₂⟩ := hgu2.symm
  let v := t₂ - (f₂ + (g + u))
  have h2v : f₂ + (g + (u + v)) = t₂ := by
    have hassoc : f₂ + (g + (u + v)) = f₂ + (g + u) + v := by ac_rfl
    rw [hassoc, add_tsub_cancel_of_le hle₂]
  have hguv2 : T.Orthogonal (g + (u + v)) f₂ := by
    rw [orthogonal_iff, add_comm, h2v]
    exact T.subset_events ht₂
  have hguv1 : T.Orthogonal (g + (u + v)) f₁ := IsAlgebraic.orthogonal_of_persp hf.symm hguv2
  obtain ⟨s, hs, hles⟩ := hguv1.symm
  have ht1_le : t₁ ≤ f₁ + (g + (u + v)) := by
    have hassoc : f₁ + (g + (u + v)) = ((f₁ + g) + u) + v := by ac_rfl
    rw [hassoc, h1u]
    exact le_self_add
  have ht1_eq_s : t₁ = s := T.eq_of_le ht₁ hs (ht1_le.trans hles)
  have ht1_eq : f₁ + (g + (u + v)) = t₁ := le_antisymm (ht1_eq_s ▸ hles) ht1_le
  have hv0 : v = 0 := by
    ext x
    have hx := congrFun ht1_eq x
    have h1x := congrFun h1u x
    simp only [Pi.add_apply, Pi.zero_apply] at hx h1x ⊢
    omega
  have h2u : (f₂ + g) + u = t₂ := by
    have hassoc : (f₂ + g) + u = f₂ + (g + (u + 0)) := by ac_rfl
    rw [hassoc, ← hv0, h2v]
  exact ⟨u, h1u ▸ ht₁, h2u ▸ ht₂⟩

/-- Right congruence of perspectivity with respect to orthogonality and addition. -/
theorem persp_add_right {T : ETestSpace X} [T.IsAlgebraic] {f g₁ g₂ : X → ℕ}
    (hg : T.Persp g₁ g₂) (hf : T.Orthogonal f g₁) :
    T.Orthogonal f g₂ ∧ T.Persp (f + g₁) (f + g₂) := by
  obtain ⟨h2, hp⟩ := persp_add_left hg hf.symm
  refine ⟨h2.symm, ?_⟩
  simpa [add_comm] using hp

/-- Full congruence of perspectivity for orthogonality and addition. -/
theorem persp_congr {T : ETestSpace X} [T.IsAlgebraic] {f₁ f₂ g₁ g₂ : X → ℕ}
    (hf : T.Persp f₁ f₂) (hg : T.Persp g₁ g₂) (h1 : T.Orthogonal f₁ g₁) :
    T.Orthogonal f₂ g₂ ∧ T.Persp (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨h21, hp1⟩ := persp_add_left hf h1
  obtain ⟨h22, hp2⟩ := persp_add_right hg h21
  exact ⟨h22, persp_trans hp1 hp2⟩

end Algebraic

/-! ### Quotient Effect Algebra of an Algebraic $E$-Test Space -/

section QuotientSection
variable {X : Type*}

/-- The perspectivity setoid on `T.events` when `T` is algebraic. -/
@[expose]
def perspSetoid (T : ETestSpace X) [T.IsAlgebraic] : Setoid T.events where
  r f g := T.Persp f.1 g.1
  iseqv := persp_equivalence T

/-- The quotient `T.Quotient` of `T.events` modulo perspectivity. -/
abbrev Quotient (T : ETestSpace X) [T.IsAlgebraic] : Type _ :=
  _root_.Quotient (perspSetoid T)

/-- The canonical quotient projection `T.pi : T.events → T.Quotient`. -/
@[expose]
def pi (T : ETestSpace X) [T.IsAlgebraic] (f : T.events) : Quotient T :=
  _root_.Quotient.mk (perspSetoid T) f

namespace Quotient

/-- Definitional unfolding of `ETestSpace.pi`. -/
lemma pi_def (T : ETestSpace X) [T.IsAlgebraic] (f : T.events) :
    T.pi f = _root_.Quotient.mk (perspSetoid T) f := rfl

/-- Two events have the same quotient image if and only if they are perspective. -/
@[simp, grind =]
theorem pi_eq_pi_iff {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events} :
    T.pi f = T.pi g ↔ T.Persp f.1 g.1 :=
  _root_.Quotient.eq (r := perspSetoid T)

/-- Surjectivity of `T.pi`. -/
theorem pi_surjective (T : ETestSpace X) [T.IsAlgebraic] : Function.Surjective T.pi :=
  _root_.Quotient.exists_rep

/-- Induction principle on `T.Quotient` via `T.pi`. -/
theorem ind {T : ETestSpace X} [T.IsAlgebraic] {P : Quotient T → Prop}
    (h : ∀ f : T.events, P (T.pi f)) (q : Quotient T) : P q :=
  _root_.Quotient.ind h q

/-- Binary induction principle on `T.Quotient` via `T.pi`. -/
theorem ind₂ {T : ETestSpace X} [T.IsAlgebraic] {P : Quotient T → Quotient T → Prop}
    (h : ∀ f g : T.events, P (T.pi f) (T.pi g)) (p q : Quotient T) : P p q :=
  _root_.Quotient.ind₂ h p q

instance instZero (T : ETestSpace X) [T.IsAlgebraic] : Zero (Quotient T) where
  zero := T.pi T.zeroEvent

noncomputable instance instOne (T : ETestSpace X) [T.IsAlgebraic] : One (Quotient T) where
  one := T.pi (Event.ofTest T.defaultTest.2)

/-- `T.pi ⟨0, T.zero_mem_events⟩ = 0`. -/
theorem pi_zero (T : ETestSpace X) [T.IsAlgebraic] :
    T.pi ⟨0, T.zero_mem_events⟩ = 0 := rfl

/-- Every test projects to `1` in `T.Quotient`. -/
theorem pi_one_of_mem_tests {T : ETestSpace X} [T.IsAlgebraic] {t : X → ℕ}
    (ht : t ∈ T.tests) : T.pi ⟨t, T.mem_events_of_mem_tests ht⟩ = 1 :=
  pi_eq_pi_iff.mpr (persp_of_mem_tests ht T.defaultTest.2)

/-- `T.pi f = 0 ↔ f.1 = 0`. -/
@[simp, grind =]
theorem pi_eq_zero_iff {T : ETestSpace X} [T.IsAlgebraic] {f : T.events} :
    T.pi f = 0 ↔ f.1 = 0 := by
  change T.pi f = T.pi T.zeroEvent ↔ f.1 = 0
  rw [pi_eq_pi_iff]
  change T.Persp f.1 0 ↔ f.1 = 0
  exact persp_zero_right_iff

/-- `T.pi f = 1 ↔ f.1 ∈ T.tests`. -/
@[simp, grind =]
theorem pi_eq_one_iff {T : ETestSpace X} [T.IsAlgebraic] {f : T.events} :
    T.pi f = 1 ↔ f.1 ∈ T.tests := by
  change T.pi f = T.pi (Event.ofTest T.defaultTest.2) ↔ f.1 ∈ T.tests
  rw [pi_eq_pi_iff]
  exact persp_mem_tests_right_iff T.defaultTest.2

/-- Partial addition on `T.Quotient`, defined via `T.pi f ⊕ T.pi g = some (T.pi (f + g))` when
`T.Orthogonal f.1 g.1`. -/
@[expose]
noncomputable def quotientPadd (T : ETestSpace X) [T.IsAlgebraic] :
    Quotient T → Quotient T → Option (Quotient T) :=
  _root_.Quotient.lift₂
    (fun f g ↦ by
      classical
      exact if h : T.Orthogonal f.1 g.1 then some (T.pi ⟨f.1 + g.1, h⟩) else none)
    (fun f₁ g₁ f₂ g₂ hf hg ↦ by
      classical
      have horth : T.Orthogonal f₁.1 g₁.1 ↔ T.Orthogonal f₂.1 g₂.1 :=
        ⟨fun h1 ↦ (persp_congr hf hg h1).1, fun h2 ↦ (persp_congr hf.symm hg.symm h2).1⟩
      by_cases h1 : T.Orthogonal f₁.1 g₁.1 <;> by_cases h2 : T.Orthogonal f₂.1 g₂.1
      · simp only [h1, h2, ↓reduceDIte]
        exact congrArg some (pi_eq_pi_iff.mpr (persp_congr hf hg h1).2)
      · exact absurd (horth.mp h1) h2
      · exact absurd (horth.mpr h2) h1
      · simp only [h1, h2, ↓reduceDIte])

private lemma quotientPadd_pi_of_orthogonal {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events}
    (h : T.Orthogonal f.1 g.1) :
    quotientPadd T (T.pi f) (T.pi g) = some (T.pi ⟨f.1 + g.1, h⟩) := by
  classical
  change (if h' : T.Orthogonal f.1 g.1 then some (T.pi ⟨f.1 + g.1, h'⟩) else none) =
    some (T.pi ⟨f.1 + g.1, h⟩)
  simp only [h, ↓reduceDIte]

private lemma quotientPadd_pi_of_not_orthogonal {T : ETestSpace X} [T.IsAlgebraic]
    {f g : T.events} (h : ¬ T.Orthogonal f.1 g.1) :
    quotientPadd T (T.pi f) (T.pi g) = none := by
  classical
  change (if h' : T.Orthogonal f.1 g.1 then some (T.pi ⟨f.1 + g.1, h'⟩) else none) = none
  simp only [h, ↓reduceDIte]

/-- The `EffectAlgebra` instance on `T.Quotient` when `T` is an algebraic $E$-test space. -/
noncomputable instance instEffectAlgebra (T : ETestSpace X) [T.IsAlgebraic] :
    EffectAlgebra (Quotient T) :=
  EffectAlgebra.ofPadd (quotientPadd T)
    (fun p q ↦ by
      induction p, q using Quotient.ind₂ with
      | _ f g =>
        classical
        by_cases h1 : T.Orthogonal f.1 g.1 <;> by_cases h2 : T.Orthogonal g.1 f.1
        · rw [quotientPadd_pi_of_orthogonal h1, quotientPadd_pi_of_orthogonal h2]
          exact congrArg some (congrArg T.pi (Subtype.ext (add_comm f.1 g.1)))
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rw [quotientPadd_pi_of_not_orthogonal h1, quotientPadd_pi_of_not_orthogonal h2])
    (fun {p q r qr s} hqr hp ↦ by
      induction p using Quotient.ind with
      | _ f =>
        induction q using Quotient.ind with
        | _ g =>
          induction r using Quotient.ind with
          | _ h =>
            by_cases hgh : T.Orthogonal g.1 h.1
            · rw [quotientPadd_pi_of_orthogonal hgh] at hqr
              obtain rfl := Option.some.inj hqr
              by_cases hfgh : T.Orthogonal f.1 (g.1 + h.1)
              · rw [quotientPadd_pi_of_orthogonal hfgh] at hp
                obtain rfl := Option.some.inj hp
                have hfg_h : T.Orthogonal (f.1 + g.1) h.1 := by
                  rw [orthogonal_iff, add_assoc]
                  exact hfgh
                have hfg : T.Orthogonal f.1 g.1 :=
                  mem_events_of_le le_self_add hfg_h
                refine ⟨T.pi ⟨f.1 + g.1, hfg⟩, quotientPadd_pi_of_orthogonal hfg, ?_⟩
                rw [quotientPadd_pi_of_orthogonal hfg_h]
                exact congrArg some (congrArg T.pi (Subtype.ext (add_assoc f.1 g.1 h.1)))
              · rw [quotientPadd_pi_of_not_orthogonal hfgh] at hp
                cases hp
            · rw [quotientPadd_pi_of_not_orthogonal hgh] at hqr
              cases hqr)
    (fun p ↦ by
      induction p using Quotient.ind with
      | _ f =>
        obtain ⟨t, ht, hft⟩ := f.2
        let f' : T.events := ⟨t - f.1, T.sub_mem_events ht hft⟩
        refine ⟨T.pi f', ?_, ?_⟩
        · dsimp only
          have horth : T.Orthogonal f.1 f'.1 := T.orthogonal_sub_of_le ht hft
          rw [quotientPadd_pi_of_orthogonal horth]
          congr 1
          have hsum : f.1 + f'.1 = t := add_tsub_cancel_of_le hft
          calc
            T.pi ⟨f.1 + f'.1, horth⟩ = T.pi ⟨t, T.mem_events_of_mem_tests ht⟩ :=
              congrArg T.pi (Subtype.ext hsum)
            _ = 1 := pi_one_of_mem_tests ht
        · intro q hq
          induction q using Quotient.ind with
          | _ g =>
            by_cases hfg : T.Orthogonal f.1 g.1
            · rw [quotientPadd_pi_of_orthogonal hfg] at hq
              have h1 : T.pi ⟨f.1 + g.1, hfg⟩ = 1 := Option.some.inj hq
              have hmem : f.1 + g.1 ∈ T.tests := pi_eq_one_iff.mp h1
              have hft_mem : f.1 + f'.1 ∈ T.tests := by
                change f.1 + (t - f.1) ∈ T.tests
                rwa [add_tsub_cancel_of_le hft]
              apply pi_eq_pi_iff.mpr
              exact ⟨f.1, by rwa [add_comm], by rwa [add_comm]⟩
            · rw [quotientPadd_pi_of_not_orthogonal hfg] at hq
              cases hq)
    (fun {p} hp ↦ by
      induction p using Quotient.ind with
      | _ f =>
        let t0 : T.events := Event.ofTest T.defaultTest.2
        change (quotientPadd T (T.pi t0) (T.pi f)).isSome at hp
        by_cases htf : T.Orthogonal t0.1 f.1
        · have hf0 : f.1 = 0 := eq_zero_of_orthogonal_mem_tests T.defaultTest.2 htf
          exact pi_eq_zero_iff.mpr hf0
        · rw [quotientPadd_pi_of_not_orthogonal htf] at hp
          cases hp)

/-- The quotient effect algebra of any algebraic $E$-test space is nontrivial (`0 ≠ 1`). -/
instance instNontrivial (T : ETestSpace X) [T.IsAlgebraic] : Nontrivial (Quotient T) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h01
  change T.pi T.zeroEvent = T.pi (Event.ofTest T.defaultTest.2) at h01
  rw [pi_eq_pi_iff] at h01
  exact T.not_persp_zero_of_mem_tests T.defaultTest.2 h01

/-- Partial addition of orthogonal events in `T.Quotient`. -/
theorem padd_pi_of_orthogonal {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events}
    (h : T.Orthogonal f.1 g.1) :
    EffectAlgebra.padd (T.pi f) (T.pi g) = some (T.pi ⟨f.1 + g.1, h⟩) :=
  quotientPadd_pi_of_orthogonal h

/-- Partial addition of non-orthogonal events in `T.Quotient` is `none`. -/
theorem padd_pi_of_not_orthogonal {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events}
    (h : ¬ T.Orthogonal f.1 g.1) :
    EffectAlgebra.padd (T.pi f) (T.pi g) = none :=
  quotientPadd_pi_of_not_orthogonal h

/-- Orthogonality in `T.Quotient` coincides with orthogonality in `T`. -/
@[simp, grind =]
theorem orthogonal_pi_iff {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events} :
    EffectAlgebra.Orthogonal (T.pi f) (T.pi g) ↔ T.Orthogonal f.1 g.1 := by
  change (quotientPadd T (T.pi f) (T.pi g)).isSome ↔ T.Orthogonal f.1 g.1
  by_cases h : T.Orthogonal f.1 g.1
  · rw [quotientPadd_pi_of_orthogonal h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [quotientPadd_pi_of_not_orthogonal h]
    exact ⟨(by intro hsome; cases hsome), fun h' ↦ absurd h' h⟩

/-- Orthogonal sum of events in `T.Quotient`. -/
theorem oadd_pi {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events}
    (h : T.Orthogonal f.1 g.1) :
    EffectAlgebra.oadd (T.pi f) (T.pi g) = T.pi ⟨f.1 + g.1, h⟩ :=
  EffectAlgebra.oadd_eq_of_padd_eq_some (padd_pi_of_orthogonal h)

/-- Orthosupplement of `T.pi f` using any test `t ∈ T.tests` dominating `f.1`. -/
theorem orthCompl_pi {T : ETestSpace X} [T.IsAlgebraic] {f : T.events} {t : X → ℕ}
    (ht : t ∈ T.tests) (hft : f.1 ≤ t) :
    EffectAlgebra.orthCompl (T.pi f) = T.pi ⟨t - f.1, T.sub_mem_events ht hft⟩ := by
  symm
  apply EffectAlgebra.eq_orthCompl_of_padd_eq_one
  have horth : T.Orthogonal f.1 (t - f.1) := T.orthogonal_sub_of_le ht hft
  rw [padd_pi_of_orthogonal horth]
  congr 1
  have hsum : f.1 + (t - f.1) = t := add_tsub_cancel_of_le hft
  calc
    T.pi ⟨f.1 + (t - f.1), horth⟩ = T.pi ⟨t, T.mem_events_of_mem_tests ht⟩ :=
      congrArg T.pi (Subtype.ext hsum)
    _ = 1 := pi_one_of_mem_tests ht

/-- The quotient projection `T.pi` is monotone for the pointwise order on `T.events`. -/
theorem pi_mono {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events} (h : f.1 ≤ g.1) :
    T.pi f ≤ T.pi g := by
  have hgu : (g.1 - f.1) + f.1 = g.1 := tsub_add_cancel_of_le h
  have horth : T.Orthogonal f.1 (g.1 - f.1) := by
    rw [orthogonal_iff, add_comm, hgu]
    exact g.2
  refine EffectAlgebra.le_of_padd_eq_some
    (q := T.pi ⟨g.1 - f.1, mem_events_of_le tsub_le_self g.2⟩) ?_
  rw [padd_pi_of_orthogonal horth]
  exact congrArg some (congrArg T.pi (Subtype.ext (add_tsub_cancel_of_le h)))

/-- Order characterization in `T.Quotient`. -/
theorem pi_le_pi_iff {T : ETestSpace X} [T.IsAlgebraic] {f g : T.events} :
    T.pi f ≤ T.pi g ↔ ∃ u : X → ℕ, T.Orthogonal f.1 u ∧ T.Persp (f.1 + u) g.1 := by
  rw [EffectAlgebra.le_iff_exists_padd]
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.ind with
    | _ u =>
      by_cases hfu : T.Orthogonal f.1 u.1
      · rw [padd_pi_of_orthogonal hfu] at hq
        exact ⟨u.1, hfu, pi_eq_pi_iff.mp (Option.some.inj hq)⟩
      · rw [padd_pi_of_not_orthogonal hfu] at hq
        cases hq
  · rintro ⟨u, hfu, hpersp⟩
    refine ⟨T.pi ⟨u, hfu.mem_events_right⟩, ?_⟩
    rw [padd_pi_of_orthogonal hfu]
    exact congrArg some (pi_eq_pi_iff.mpr hpersp)

end Quotient

/-- Complement-preserving invariance of perspectivity in an algebraic $E$-test space. -/
theorem persp_sub {T : ETestSpace X} [T.IsAlgebraic] {t₁ t₂ f₁ f₂ : X → ℕ}
    (ht₁ : t₁ ∈ T.tests) (ht₂ : t₂ ∈ T.tests) (hf₁ : f₁ ≤ t₁) (hf₂ : f₂ ≤ t₂)
    (hpersp : T.Persp f₁ f₂) : T.Persp (t₁ - f₁) (t₂ - f₂) := by
  let e₁ : T.events := ⟨f₁, ⟨t₁, ht₁, hf₁⟩⟩
  let e₂ : T.events := ⟨f₂, ⟨t₂, ht₂, hf₂⟩⟩
  have hpi : T.pi e₁ = T.pi e₂ := Quotient.pi_eq_pi_iff.mpr hpersp
  have hcomp : EffectAlgebra.orthCompl (T.pi e₁) = EffectAlgebra.orthCompl (T.pi e₂) :=
    congrArg EffectAlgebra.orthCompl hpi
  rw [Quotient.orthCompl_pi ht₁ hf₁, Quotient.orthCompl_pi ht₂ hf₂] at hcomp
  exact Quotient.pi_eq_pi_iff.mp hcomp

end QuotientSection

/-! ### Gudder's Representation Theorem -/

section Representation
variable (P : Type*) [EffectAlgebra P]

/-- Lift a finitely supported multiplicity function on nonzero elements `P \ {0}` to `P →₀ ℕ`. -/
@[expose]
noncomputable def canonicalLift (s : {x : P // x ≠ 0} →₀ ℕ) : P →₀ ℕ :=
  s.mapDomain Subtype.val

/-- Singleton multiplicity representation for any `p : P` (`0` when `p = 0`, `single ⟨p, _⟩ 1`
otherwise). -/
@[expose]
noncomputable def singleNonzeroFinsupp (p : P) : {x : P // x ≠ 0} →₀ ℕ := by
  classical
  exact if hp : p = 0 then 0 else Finsupp.single ⟨p, hp⟩ 1

/-- The canonical tests on `{x : P // x ≠ 0}`: finitely supported multiplicity functions whose
orthogonal sum in `P` equals `1`. -/
@[expose]
def canonicalTests : Set ({x : P // x ≠ 0} → ℕ) :=
  {t | ∃ s : {x : P // x ≠ 0} →₀ ℕ,
    (⇑s : {x : P // x ≠ 0} → ℕ) = t ∧ EffectAlgebra.finsuppOrthSum (canonicalLift P s) = some 1}

variable {P}

private lemma mem_support_canonicalLift_ne_zero {s : {x : P // x ≠ 0} →₀ ℕ} {p : P}
    (hp : p ∈ (canonicalLift P s).support) : p ≠ 0 := by
  intro h0
  subst h0
  rw [Finsupp.mem_support_iff] at hp
  apply hp
  exact Finsupp.mapDomain_of_notMem_range s (0 : P) (by rintro ⟨⟨_, hx⟩, rfl⟩; exact hx rfl)

private lemma canonicalLift_add (s₁ s₂ : {x : P // x ≠ 0} →₀ ℕ) :
    canonicalLift P (s₁ + s₂) = canonicalLift P s₁ + canonicalLift P s₂ :=
  Finsupp.mapDomain_add

private lemma canonicalLift_zero : canonicalLift P (0 : {x : P // x ≠ 0} →₀ ℕ) = 0 :=
  Finsupp.mapDomain_zero

private lemma canonicalLift_injective : Function.Injective (canonicalLift P) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- Evaluating `finsuppOrthSum` on `canonicalLift P (singleNonzeroFinsupp P p)` recovers `p`. -/
theorem canonicalLift_singleNonzeroFinsupp (p : P) :
    EffectAlgebra.finsuppOrthSum (canonicalLift P (singleNonzeroFinsupp P p)) = some p := by
  classical
  by_cases hp : p = 0
  · subst hp
    simp [singleNonzeroFinsupp, canonicalLift_zero]
  · simp [singleNonzeroFinsupp, hp, canonicalLift, Finsupp.mapDomain_single]

private lemma finsupp_le_add_sub {α : Type*} (s₁ s₂ : α →₀ ℕ) (h : (⇑s₁ : α → ℕ) ≤ ⇑s₂) :
    s₁ + (s₂ - s₁) = s₂ := by
  ext x
  exact Nat.add_sub_of_le (h x)

private lemma optPadd_eq_some_iff {a b : Option P} {s : P} :
    EffectAlgebra.optPadd a b = some s ↔
      ∃ x y : P, a = some x ∧ b = some y ∧ EffectAlgebra.padd x y = some s := by
  constructor
  · intro h
    cases a with
    | none => simp at h
    | some x =>
      cases b with
      | none => simp at h
      | some y => exact ⟨x, y, rfl, rfl, h⟩
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact h

variable (P) [Nontrivial P]

/-- The canonical $E$-test space `canonicalTestSpace P` on `P \ {0}` associated with a nontrivial
effect algebra `P`. -/
@[expose]
def canonicalTestSpace : ETestSpace {x : P // x ≠ 0} where
  nonempty := ⟨⟨1, EffectAlgebra.one_ne_zero⟩⟩
  tests := canonicalTests P
  exists_ne_zero x := by
    let s : {x : P // x ≠ 0} →₀ ℕ :=
      Finsupp.single x 1 + singleNonzeroFinsupp P (EffectAlgebra.orthCompl x.1)
    refine ⟨⇑s, ⟨s, rfl, ?_⟩, ?_⟩
    · rw [canonicalLift_add, EffectAlgebra.finsuppOrthSum_add, canonicalLift,
        Finsupp.mapDomain_single, EffectAlgebra.finsuppOrthSum_single,
        EffectAlgebra.paddNSMul_one, canonicalLift_singleNonzeroFinsupp]
      exact EffectAlgebra.padd_orthCompl x.1
    · simp [s, Finsupp.add_apply]
  eq_of_le {t₁ t₂} ht₁ ht₂ hle := by
    obtain ⟨s₁, rfl, hs₁⟩ := ht₁
    obtain ⟨s₂, rfl, hs₂⟩ := ht₂
    have hadd : s₁ + (s₂ - s₁) = s₂ := finsupp_le_add_sub s₁ s₂ hle
    have hsum : EffectAlgebra.optPadd (EffectAlgebra.finsuppOrthSum (canonicalLift P s₁))
        (EffectAlgebra.finsuppOrthSum (canonicalLift P (s₂ - s₁))) = some (1 : P) := by
      rw [← EffectAlgebra.finsuppOrthSum_add, ← canonicalLift_add, hadd]
      exact hs₂
    rw [hs₁] at hsum
    obtain ⟨_, r, h1, hr, hpr⟩ := optPadd_eq_some_iff.mp hsum
    obtain rfl := Option.some.inj h1
    have hr0 : r = 0 :=
      EffectAlgebra.eq_zero_of_padd_one (EffectAlgebra.orthogonal_of_padd_eq_some hpr)
    subst hr0
    have hzero := EffectAlgebra.finsuppOrthSum_eq_some_zero_iff.mp hr
    have hsub0 : canonicalLift P (s₂ - s₁) = 0 := by
      ext p
      by_cases hp : p ∈ (canonicalLift P (s₂ - s₁)).support
      · exact absurd (hzero p hp) (mem_support_canonicalLift_ne_zero hp)
      · exact Finsupp.notMem_support_iff.mp hp
    have hsdiff0 : s₂ - s₁ = 0 :=
      canonicalLift_injective (hsub0.trans canonicalLift_zero.symm)
    have heq : s₁ = s₂ := by
      rw [← hadd, hsdiff0, add_zero]
    rw [heq]

variable {P}

/-- Characterization of events of `canonicalTestSpace P` as finitely supported functions admitting a
defined `finsuppOrthSum` in `P`. -/
theorem mem_canonicalEvents_iff {f : {x : P // x ≠ 0} → ℕ} :
    f ∈ (canonicalTestSpace P).events ↔
      ∃ s : {x : P // x ≠ 0} →₀ ℕ,
        (⇑s : {x : P // x ≠ 0} → ℕ) = f ∧
          (EffectAlgebra.finsuppOrthSum (canonicalLift P s)).isSome := by
  constructor
  · rintro ⟨t, ⟨s_t, rfl, hs_t⟩, hft⟩
    classical
    let s_f : {x : P // x ≠ 0} →₀ ℕ :=
      Finsupp.onFinset s_t.support f fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦
        hx (Nat.le_zero.mp (h0 ▸ hft x))
    have hsf_coe : (⇑s_f : {x : P // x ≠ 0} → ℕ) = f := by
      ext x; rfl
    have hsf_le : (⇑s_f : {x : P // x ≠ 0} → ℕ) ≤ ⇑s_t := by
      rw [hsf_coe]; exact hft
    have hadd : s_f + (s_t - s_f) = s_t := finsupp_le_add_sub s_f s_t hsf_le
    have hsum : EffectAlgebra.optPadd (EffectAlgebra.finsuppOrthSum (canonicalLift P s_f))
        (EffectAlgebra.finsuppOrthSum (canonicalLift P (s_t - s_f))) = some (1 : P) := by
      rw [← EffectAlgebra.finsuppOrthSum_add, ← canonicalLift_add, hadd]
      exact hs_t
    obtain ⟨p, _, hp, _, _⟩ := optPadd_eq_some_iff.mp hsum
    exact ⟨s_f, hsf_coe, by rw [hp]; rfl⟩
  · rintro ⟨s, rfl, his⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp his
    let s_t : {x : P // x ≠ 0} →₀ ℕ := s + singleNonzeroFinsupp P (EffectAlgebra.orthCompl p)
    refine ⟨⇑s_t, ⟨s_t, rfl, ?_⟩, fun x ↦ Nat.le_add_right _ _⟩
    rw [canonicalLift_add, EffectAlgebra.finsuppOrthSum_add, hp,
      canonicalLift_singleNonzeroFinsupp]
    exact EffectAlgebra.padd_orthCompl p

/-- Underlying `Finsupp` representation of an event in `canonicalTestSpace P`. -/
@[expose]
noncomputable def canonicalEventFinsupp (f : (canonicalTestSpace P).events) :
    {x : P // x ≠ 0} →₀ ℕ :=
  (mem_canonicalEvents_iff.mp f.2).choose

/-- Total orthogonal sum `∑ f(x) · x` in `P` of an event `f` of `canonicalTestSpace P`. -/
@[expose]
noncomputable def canonicalEventSum (f : (canonicalTestSpace P).events) : P :=
  (EffectAlgebra.finsuppOrthSum (canonicalLift P (canonicalEventFinsupp f))).get
    (mem_canonicalEvents_iff.mp f.2).choose_spec.2

private lemma coe_canonicalEventFinsupp (f : (canonicalTestSpace P).events) :
    (⇑(canonicalEventFinsupp f) : {x : P // x ≠ 0} → ℕ) = f.1 :=
  (mem_canonicalEvents_iff.mp f.2).choose_spec.1

private lemma finsuppOrthSum_canonicalEventFinsupp (f : (canonicalTestSpace P).events) :
    EffectAlgebra.finsuppOrthSum (canonicalLift P (canonicalEventFinsupp f)) =
      some (canonicalEventSum f) :=
  (Option.some_get _).symm

private lemma canonicalEventFinsupp_eq_of_coe {f : (canonicalTestSpace P).events}
    {s : {x : P // x ≠ 0} →₀ ℕ} (hs : (⇑s : {x : P // x ≠ 0} → ℕ) = f.1) :
    canonicalEventFinsupp f = s :=
  DFunLike.coe_injective ((coe_canonicalEventFinsupp f).trans hs.symm)

/-- Compute `canonicalEventSum f` from any `Finsupp` representative of `f`. -/
theorem canonicalEventSum_eq_of_sum {f : (canonicalTestSpace P).events}
    {s : {x : P // x ≠ 0} →₀ ℕ} (hs : (⇑s : {x : P // x ≠ 0} → ℕ) = f.1)
    {p : P} (hp : EffectAlgebra.finsuppOrthSum (canonicalLift P s) = some p) :
    canonicalEventSum f = p := by
  have h1 := finsuppOrthSum_canonicalEventFinsupp f
  rw [canonicalEventFinsupp_eq_of_coe hs, hp] at h1
  exact Option.some.inj h1.symm

/-- Orthogonality in `canonicalTestSpace P` coincides with orthogonality of sums in `P`. -/
theorem canonicalOrthogonal_iff {f g : (canonicalTestSpace P).events} :
    (canonicalTestSpace P).Orthogonal f.1 g.1 ↔
      EffectAlgebra.Orthogonal (canonicalEventSum f) (canonicalEventSum g) := by
  constructor
  · intro hfg
    let fg : (canonicalTestSpace P).events := ⟨f.1 + g.1, hfg⟩
    have hs : canonicalEventFinsupp f + canonicalEventFinsupp g = canonicalEventFinsupp fg := by
      apply DFunLike.coe_injective
      ext x
      change (canonicalEventFinsupp f) x + (canonicalEventFinsupp g) x =
        (canonicalEventFinsupp fg) x
      rw [coe_canonicalEventFinsupp f, coe_canonicalEventFinsupp g, coe_canonicalEventFinsupp fg]
      rfl
    have hsum : EffectAlgebra.padd (canonicalEventSum f) (canonicalEventSum g) =
        some (canonicalEventSum fg) := by
      calc
        EffectAlgebra.padd (canonicalEventSum f) (canonicalEventSum g)
            = EffectAlgebra.optPadd
                (EffectAlgebra.finsuppOrthSum (canonicalLift P (canonicalEventFinsupp f)))
                (EffectAlgebra.finsuppOrthSum (canonicalLift P (canonicalEventFinsupp g))) := by
              rw [finsuppOrthSum_canonicalEventFinsupp, finsuppOrthSum_canonicalEventFinsupp]
              rfl
        _ = EffectAlgebra.finsuppOrthSum
              (canonicalLift P (canonicalEventFinsupp f + canonicalEventFinsupp g)) := by
            rw [canonicalLift_add, EffectAlgebra.finsuppOrthSum_add]
        _ = some (canonicalEventSum fg) := by
            rw [hs, finsuppOrthSum_canonicalEventFinsupp]
    exact EffectAlgebra.orthogonal_of_padd_eq_some hsum
  · intro horth
    let p := EffectAlgebra.oadd (canonicalEventSum f) (canonicalEventSum g)
    let s : {x : P // x ≠ 0} →₀ ℕ :=
      canonicalEventFinsupp f + canonicalEventFinsupp g +
        singleNonzeroFinsupp P (EffectAlgebra.orthCompl p)
    have hsum : EffectAlgebra.finsuppOrthSum (canonicalLift P s) = some (1 : P) := by
      change EffectAlgebra.finsuppOrthSum
          (canonicalLift P (canonicalEventFinsupp f + canonicalEventFinsupp g +
            singleNonzeroFinsupp P (EffectAlgebra.orthCompl p))) = some 1
      rw [canonicalLift_add, canonicalLift_add, EffectAlgebra.finsuppOrthSum_add,
        EffectAlgebra.finsuppOrthSum_add, finsuppOrthSum_canonicalEventFinsupp,
        finsuppOrthSum_canonicalEventFinsupp, canonicalLift_singleNonzeroFinsupp]
      change EffectAlgebra.optPadd
          (EffectAlgebra.padd (canonicalEventSum f) (canonicalEventSum g))
          (some (EffectAlgebra.orthCompl p)) = some 1
      rw [EffectAlgebra.padd_eq_some_oadd horth]
      exact EffectAlgebra.padd_orthCompl p
    refine ⟨⇑s, ⟨s, rfl, hsum⟩, fun x ↦ ?_⟩
    change f.1 x + g.1 x ≤
      canonicalEventFinsupp f x + canonicalEventFinsupp g x +
        singleNonzeroFinsupp P (EffectAlgebra.orthCompl p) x
    rw [coe_canonicalEventFinsupp f, coe_canonicalEventFinsupp g]
    exact Nat.le_add_right _ _

/-- Additivity of `canonicalEventSum` on orthogonal events. -/
theorem canonicalEventSum_add {f g : (canonicalTestSpace P).events}
    (h : (canonicalTestSpace P).Orthogonal f.1 g.1) :
    canonicalEventSum ⟨f.1 + g.1, h⟩ =
      EffectAlgebra.oadd (canonicalEventSum f) (canonicalEventSum g) := by
  let fg : (canonicalTestSpace P).events := ⟨f.1 + g.1, h⟩
  have hcoe : (⇑(canonicalEventFinsupp f + canonicalEventFinsupp g) :
      {x : P // x ≠ 0} → ℕ) = fg.1 := by
    ext x
    change canonicalEventFinsupp f x + canonicalEventFinsupp g x = f.1 x + g.1 x
    rw [coe_canonicalEventFinsupp f, coe_canonicalEventFinsupp g]
  have hfg_eq : canonicalEventFinsupp fg = canonicalEventFinsupp f + canonicalEventFinsupp g :=
    canonicalEventFinsupp_eq_of_coe hcoe
  have hpadd : EffectAlgebra.padd (canonicalEventSum f) (canonicalEventSum g) =
      some (canonicalEventSum fg) := by
    have hsum := finsuppOrthSum_canonicalEventFinsupp fg
    rw [hfg_eq, canonicalLift_add, EffectAlgebra.finsuppOrthSum_add,
      finsuppOrthSum_canonicalEventFinsupp, finsuppOrthSum_canonicalEventFinsupp] at hsum
    exact hsum
  exact (EffectAlgebra.oadd_eq_of_padd_eq_some hpadd).symm

/-- Perspectivity in `canonicalTestSpace P` coincides with equality of sums in `P`. -/
theorem canonicalPersp_iff {f g : (canonicalTestSpace P).events} :
    (canonicalTestSpace P).Persp f.1 g.1 ↔ canonicalEventSum f = canonicalEventSum g := by
  constructor
  · rintro ⟨h, hfh, hgh⟩
    have hev : h ∈ (canonicalTestSpace P).events :=
      mem_events_of_le le_add_self ((canonicalTestSpace P).subset_events hfh)
    let h' : (canonicalTestSpace P).events := ⟨h, hev⟩
    obtain ⟨s₁, hs₁_coe, hs₁_sum⟩ := hfh
    obtain ⟨s₂, hs₂_coe, hs₂_sum⟩ := hgh
    have hf_orth : (canonicalTestSpace P).Orthogonal f.1 h'.1 :=
      (canonicalTestSpace P).subset_events ⟨s₁, hs₁_coe, hs₁_sum⟩
    have hg_orth : (canonicalTestSpace P).Orthogonal g.1 h'.1 :=
      (canonicalTestSpace P).subset_events ⟨s₂, hs₂_coe, hs₂_sum⟩
    have h1 : canonicalEventSum ⟨f.1 + h'.1, hf_orth⟩ = 1 :=
      canonicalEventSum_eq_of_sum (f := ⟨f.1 + h'.1, hf_orth⟩) hs₁_coe hs₁_sum
    have h2 : canonicalEventSum ⟨g.1 + h'.1, hg_orth⟩ = 1 :=
      canonicalEventSum_eq_of_sum (f := ⟨g.1 + h'.1, hg_orth⟩) hs₂_coe hs₂_sum
    rw [canonicalEventSum_add hf_orth] at h1
    rw [canonicalEventSum_add hg_orth] at h2
    have hfh_orth := canonicalOrthogonal_iff.mp hf_orth
    have hgh_orth := canonicalOrthogonal_iff.mp hg_orth
    exact EffectAlgebra.padd_cancel_right hfh_orth hgh_orth (h1.trans h2.symm)
  · intro heq
    let q := EffectAlgebra.orthCompl (canonicalEventSum f)
    let s_q := singleNonzeroFinsupp P q
    refine ⟨⇑s_q, ?_, ?_⟩
    · refine ⟨canonicalEventFinsupp f + s_q, ?_, ?_⟩
      · ext x
        change canonicalEventFinsupp f x + s_q x = f.1 x + s_q x
        rw [coe_canonicalEventFinsupp f]
      · rw [canonicalLift_add, EffectAlgebra.finsuppOrthSum_add,
          finsuppOrthSum_canonicalEventFinsupp, canonicalLift_singleNonzeroFinsupp]
        exact EffectAlgebra.padd_orthCompl (canonicalEventSum f)
    · refine ⟨canonicalEventFinsupp g + s_q, ?_, ?_⟩
      · ext x
        change canonicalEventFinsupp g x + s_q x = g.1 x + s_q x
        rw [coe_canonicalEventFinsupp g]
      · rw [canonicalLift_add, EffectAlgebra.finsuppOrthSum_add,
          finsuppOrthSum_canonicalEventFinsupp, canonicalLift_singleNonzeroFinsupp, ← heq]
        exact EffectAlgebra.padd_orthCompl (canonicalEventSum f)

/-- The canonical $E$-test space of any nontrivial effect algebra is algebraic. -/
instance instIsAlgebraicCanonicalTestSpace :
    (canonicalTestSpace P).IsAlgebraic := by
  refine IsAlgebraic.of_mem_events ?_
  intro f g h hf hg hh hfg hhf
  let f' : (canonicalTestSpace P).events := ⟨f, hf⟩
  let g' : (canonicalTestSpace P).events := ⟨g, hg⟩
  let h' : (canonicalTestSpace P).events := ⟨h, hh⟩
  have hsum_eq : canonicalEventSum f' = canonicalEventSum g' := canonicalPersp_iff.mp hfg
  have hohf : EffectAlgebra.Orthogonal (canonicalEventSum h') (canonicalEventSum f') :=
    canonicalOrthogonal_iff.mp hhf
  rw [hsum_eq] at hohf
  exact canonicalOrthogonal_iff.mpr hohf

/-- Every singleton multiplicity `singleNonzeroFinsupp P p` defines an event of
`canonicalTestSpace P`. -/
theorem singleNonzeroFinsupp_mem_events (p : P) :
    (⇑(singleNonzeroFinsupp P p) : {x : P // x ≠ 0} → ℕ) ∈
      (canonicalTestSpace P).events :=
  mem_canonicalEvents_iff.mpr
    ⟨singleNonzeroFinsupp P p, rfl, by rw [canonicalLift_singleNonzeroFinsupp]; rfl⟩

variable (P)

/-- Gudder's representation isomorphism: for every nontrivial effect algebra `P`,
`Quotient (canonicalTestSpace P)` is isomorphic to `P`. -/
@[expose]
noncomputable def canonicalIso : EffectAlgIso ((canonicalTestSpace P).Quotient) P where
  toFun := _root_.Quotient.lift canonicalEventSum fun _ _ h ↦ canonicalPersp_iff.mp h
  invFun p :=
    (canonicalTestSpace P).pi ⟨⇑(singleNonzeroFinsupp P p), singleNonzeroFinsupp_mem_events p⟩
  left_inv q := by
    induction q using Quotient.ind with
    | _ f =>
      apply Quotient.pi_eq_pi_iff.mpr
      apply canonicalPersp_iff.mpr
      exact canonicalEventSum_eq_of_sum rfl
        (canonicalLift_singleNonzeroFinsupp (canonicalEventSum f))
  right_inv p :=
    canonicalEventSum_eq_of_sum rfl (canonicalLift_singleNonzeroFinsupp p)
  map_one' := by
    let t0 : (canonicalTestSpace P).events := Event.ofTest (canonicalTestSpace P).defaultTest.2
    change canonicalEventSum t0 = 1
    obtain ⟨s, hs_coe, hs_sum⟩ := (canonicalTestSpace P).defaultTest.2
    exact canonicalEventSum_eq_of_sum hs_coe hs_sum
  map_orthogonal_iff' {a b} := by
    induction a using Quotient.ind with
    | _ f =>
      induction b using Quotient.ind with
      | _ g =>
        change EffectAlgebra.Orthogonal (canonicalEventSum f) (canonicalEventSum g) ↔
          EffectAlgebra.Orthogonal ((canonicalTestSpace P).pi f) ((canonicalTestSpace P).pi g)
        rw [Quotient.orthogonal_pi_iff, canonicalOrthogonal_iff]
  map_oadd' {a b} hab := by
    induction a using Quotient.ind with
    | _ f =>
      induction b using Quotient.ind with
      | _ g =>
        have hfg : (canonicalTestSpace P).Orthogonal f.1 g.1 :=
          Quotient.orthogonal_pi_iff.mp hab
        change _root_.Quotient.lift canonicalEventSum _
            (EffectAlgebra.oadd ((canonicalTestSpace P).pi f) ((canonicalTestSpace P).pi g)) =
          EffectAlgebra.oadd (canonicalEventSum f) (canonicalEventSum g)
        rw [Quotient.oadd_pi hfg]
        exact canonicalEventSum_add hfg

/-- Evaluation of `canonicalIso P` on any quotient class `pi f`. -/
@[simp]
theorem canonicalIso_pi (f : (canonicalTestSpace P).events) :
    canonicalIso P ((canonicalTestSpace P).pi f) = canonicalEventSum f := rfl

end Representation

/-! ### Concrete Witnesses: Algebraic and Non-Algebraic $E$-Test Spaces -/

section Examples

/-- Two-test $E$-test space on `Fin 3` with tests `(2, 0, 0)` and `(0, 1, 1)`, yielding a
nontrivial 5-element algebraic $E$-test space that is not orthomodular. -/
@[expose]
def twoCoinTestSpace : ETestSpace (Fin 3) where
  nonempty := ⟨0⟩
  tests := {fun i ↦ if i = 0 then 2 else 0, fun i ↦ if i = 0 then 0 else 1}
  exists_ne_zero x := by
    fin_cases x
    · exact ⟨fun i ↦ if i = 0 then 2 else 0, Or.inl rfl, by decide⟩
    · exact ⟨fun i ↦ if i = 0 then 0 else 1, Or.inr rfl, by decide⟩
    · exact ⟨fun i ↦ if i = 0 then 0 else 1, Or.inr rfl, by decide⟩
  eq_of_le {s t} hs ht hle := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rfl
    · have h0 := hle 0; simp at h0
    · have h1 := hle 1; simp at h1
    · rfl

/-- `twoCoinTestSpace` is an algebraic $E$-test space. -/
instance instIsAlgebraicTwoCoinTestSpace : twoCoinTestSpace.IsAlgebraic where
  orthogonal_of_persp {f g h} hfg hhf := by
    obtain ⟨u, hfu, hgu⟩ := hfg
    by_cases hfg_eq : f + u = g + u
    · have heq : f = g := by
        ext i
        have hi := congrFun hfg_eq i
        simp only [Pi.add_apply] at hi
        omega
      rwa [← heq]
    · have hu0 : u = 0 := by
        ext i
        have huf : u i ≤ (f + u) i := Nat.le_add_left _ _
        have hug : u i ≤ (g + u) i := Nat.le_add_left _ _
        rcases hfu with hfu0 | hfu1 <;> rcases hgu with hgu0 | hgu1
        · exact absurd (hfu0.trans hgu0.symm) hfg_eq
        · rw [hfu0] at huf; rw [hgu1] at hug
          fin_cases i <;> simp at huf hug ⊢ <;> omega
        · rw [hfu1] at huf; rw [hgu0] at hug
          fin_cases i <;> simp at huf hug ⊢ <;> omega
        · exact absurd (hfu1.trans hgu1.symm) hfg_eq
      rw [hu0, add_zero] at hfu hgu
      have hh0 : h = 0 := eq_zero_of_orthogonal_mem_tests hfu hhf.symm
      rw [hh0]
      exact orthogonal_zero_left_iff.mpr (twoCoinTestSpace.mem_events_of_mem_tests hgu)

/-- `twoCoinTestSpace.Quotient` contains a nonzero self-orthogonal element, showing that an
algebraic $E$-test space quotient need not be an orthomodular poset. -/
theorem twoCoinTestSpace_exists_self_orthogonal_ne_zero :
    ∃ a : twoCoinTestSpace.Quotient, a ≠ 0 ∧ EffectAlgebra.Orthogonal a a := by
  let e : Fin 3 → ℕ := fun i ↦ if i = 0 then 1 else 0
  have hev : e ∈ twoCoinTestSpace.events := by
    refine ⟨fun i ↦ if i = 0 then 2 else 0, Or.inl rfl, fun i ↦ ?_⟩
    fin_cases i <;> decide
  have horth : twoCoinTestSpace.Orthogonal e e := by
    refine ⟨fun i ↦ if i = 0 then 2 else 0, Or.inl rfl, fun i ↦ ?_⟩
    fin_cases i <;> decide
  refine ⟨twoCoinTestSpace.pi ⟨e, hev⟩, ?_, ?_⟩
  · intro h0
    rw [Quotient.pi_eq_zero_iff] at h0
    have h00 := congrFun h0 0
    simp [e] at h00
  · exact Quotient.orthogonal_pi_iff.mpr horth

/-- Minimal 4-outcome Foulis–Randall $E$-test space with tests `{0, 1}`, `{0, 2}`, and `{1, 3}`,
witnessing that `IsAlgebraic` is strictly stronger than being an $E$-test space. -/
@[expose]
def nonAlgebraicTestSpace : ETestSpace (Fin 4) where
  nonempty := ⟨0⟩
  tests :=
    { fun i ↦ if i = 0 ∨ i = 1 then 1 else 0,
      fun i ↦ if i = 0 ∨ i = 2 then 1 else 0,
      fun i ↦ if i = 1 ∨ i = 3 then 1 else 0 }
  exists_ne_zero x := by
    fin_cases x
    · exact ⟨fun i ↦ if i = 0 ∨ i = 1 then 1 else 0, Or.inl rfl, by decide⟩
    · exact ⟨fun i ↦ if i = 0 ∨ i = 1 then 1 else 0, Or.inl rfl, by decide⟩
    · exact ⟨fun i ↦ if i = 0 ∨ i = 2 then 1 else 0, Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨fun i ↦ if i = 1 ∨ i = 3 then 1 else 0, Or.inr (Or.inr rfl), by decide⟩
  eq_of_le {s t} hs ht hle := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · rfl
    · have h1 := hle 1; simp at h1
    · have h0 := hle 0; simp at h0
    · have h2 := hle 2; simp at h2
    · rfl
    · have h0 := hle 0; simp at h0
    · have h3 := hle 3; simp at h3
    · have h1 := hle 1; simp at h1
    · rfl

/-- `nonAlgebraicTestSpace` is not algebraic. -/
theorem not_isAlgebraic_nonAlgebraicTestSpace : ¬ nonAlgebraicTestSpace.IsAlgebraic := by
  intro hAlg
  let f : Fin 4 → ℕ := fun i ↦ if i = 1 then 1 else 0
  let g : Fin 4 → ℕ := fun i ↦ if i = 2 then 1 else 0
  let h : Fin 4 → ℕ := fun i ↦ if i = 0 then 1 else 0
  let k : Fin 4 → ℕ := fun i ↦ if i = 3 then 1 else 0
  have hpersp : nonAlgebraicTestSpace.Persp f g := by
    refine ⟨h, ?_, ?_⟩
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> decide)
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> decide))
  have horth : nonAlgebraicTestSpace.Orthogonal k f :=
    ⟨fun i ↦ if i = 1 ∨ i = 3 then 1 else 0, Or.inr (Or.inr rfl),
      fun i ↦ by fin_cases i <;> decide⟩
  obtain ⟨t, ht, hle⟩ := hAlg.orthogonal_of_persp hpersp horth
  rcases ht with rfl | rfl | rfl
  · have h2 := hle 2; simp [k, g] at h2
  · have h3 := hle 3; simp [k, g] at h3
  · have h2 := hle 2; simp [k, g] at h2

end Examples

end ETestSpace

end EffectAlgebra

end PaperLib
