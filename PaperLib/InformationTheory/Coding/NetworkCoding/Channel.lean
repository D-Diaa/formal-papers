/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Generalized Network Channels, Decoding Balls, and Error-Linear Codes

This module (`PaperLib.InformationTheory.Coding.NetworkCoding.Channel`) develops foundational
abstractions for generalized network channels and codes over arbitrary input, error, and output
alphabets, together with decoding balls, multiplicative and additive error-linearity, and
$K$-linear network channels and codes:

1. **Generalized network channels (`PaperLib.InformationTheory.GeneralizedNetworkChannel`)**:
   channels equipped with a distinguished zero-error element `zeroError`, an error weight
   `weight : E → ℕ` vanishing precisely at `zeroError`, and a deterministic transfer map
   `transfer : C → E → Y`, together with extensionality and weight positivity/nonvanishing
   characterizations.
2. **Generalized network codes (`PaperLib.InformationTheory.GeneralizedNetworkCode`)**: codeword
   subsets `code : Set C` on which the zero-error channel transfer
   `x ↦ ch.transfer x ch.zeroError` is injective.
3. **Decoding balls (`PaperLib.InformationTheory.decodingBall`)**: radius-`c` output balls around
   an input `x`, with membership, monotonicity, singleton collapse at radius `0`, nonemptiness,
   and pairwise disjointness of radius-`0` balls across a generalized network code.
4. **Error-linear channels (`PaperLib.InformationTheory.IsErrorLinear`,
   `PaperLib.InformationTheory.IsAddErrorLinear`)**: multiplicative and additive error-linear
   channels, the `Multiplicative` error-alphabet reinterpretation
   `PaperLib.InformationTheory.GeneralizedNetworkChannel.toMultiplicative`, decoding-ball
   preservation, and transfer of additive error-linearity to multiplicative error-linearity.
5. **$K$-linear network channels and codes (`PaperLib.InformationTheory.IsLinearChannel`,
   `PaperLib.InformationTheory.IsLinearCode`)**: vector-space network channels with $K$-linear
   transfer decomposition, forgetting to additive error-linearity, and submodule network codes.

## Main declarations

- `PaperLib.InformationTheory.GeneralizedNetworkChannel`,
  `PaperLib.InformationTheory.GeneralizedNetworkChannel.ext`,
  `PaperLib.InformationTheory.weight_zeroError`, `PaperLib.InformationTheory.weight_pos_iff`,
  `PaperLib.InformationTheory.weight_ne_zero_iff`: generalized network channels and basic weight
  lemmas.
- `PaperLib.InformationTheory.GeneralizedNetworkCode`,
  `PaperLib.InformationTheory.GeneralizedNetworkCode.ext`,
  `PaperLib.InformationTheory.transfer_zeroError_inj`,
  `PaperLib.InformationTheory.transfer_zeroError_ne`: generalized network codes and zero-error
  injectivity lemmas.
- `PaperLib.InformationTheory.decodingBall`, `PaperLib.InformationTheory.decodingBall_def`,
  `PaperLib.InformationTheory.mem_decodingBall_iff`,
  `PaperLib.InformationTheory.transfer_mem_decodingBall`,
  `PaperLib.InformationTheory.transfer_zeroError_mem_decodingBall`,
  `PaperLib.InformationTheory.decodingBall_mono`, `PaperLib.InformationTheory.decodingBall_zero`,
  `PaperLib.InformationTheory.nonempty_decodingBall`,
  `PaperLib.InformationTheory.pairwiseDisjoint_decodingBall_zero`: decoding balls and radius-`0`
  disjointness.
- `PaperLib.InformationTheory.IsErrorLinear`, `PaperLib.InformationTheory.isErrorLinear_iff`,
  `PaperLib.InformationTheory.IsErrorLinear.hom_one`,
  `PaperLib.InformationTheory.IsErrorLinear.hom_inv`: multiplicatively error-linear channels and
  homomorphism helpers.
- `PaperLib.InformationTheory.IsAddErrorLinear`,
  `PaperLib.InformationTheory.isAddErrorLinear_iff`,
  `PaperLib.InformationTheory.GeneralizedNetworkChannel.toMultiplicative`,
  `PaperLib.InformationTheory.GeneralizedNetworkChannel.toMultiplicative_zeroError`,
  `PaperLib.InformationTheory.GeneralizedNetworkChannel.toMultiplicative_weight`,
  `PaperLib.InformationTheory.GeneralizedNetworkChannel.toMultiplicative_transfer`,
  `PaperLib.InformationTheory.decodingBall_toMultiplicative`,
  `PaperLib.InformationTheory.IsAddErrorLinear.toMultiplicative`: additively error-linear channels
  and conversion to multiplicative error groups.
- `PaperLib.InformationTheory.IsLinearChannel`, `PaperLib.InformationTheory.isLinearChannel_iff`,
  `PaperLib.InformationTheory.IsLinearChannel.toAddErrorLinear`: $K$-linear network channels.
- `PaperLib.InformationTheory.IsLinearCode`, `PaperLib.InformationTheory.isLinearCode_iff`:
  $K$-linear network codes.
-/

public section

namespace PaperLib.InformationTheory

section Channel

variable {C E Y : Type*}

/-- A generalized network channel with input alphabet `C`, error alphabet `E` equipped with a
distinguished zero-error element `zeroError` and weight `weight : E → ℕ` vanishing precisely at
`zeroError`, and deterministic channel transfer map `transfer : C → E → Y`. -/
@[ext]
structure GeneralizedNetworkChannel (C E Y : Type*) where
  /-- The distinguished zero-error element in `E`. -/
  zeroError : E
  /-- Weight function on error patterns `E → ℕ`. -/
  weight : E → ℕ
  /-- Channel transfer map sending `(x, z)` to the received output `transfer x z`. -/
  transfer : C → E → Y
  /-- An error pattern has weight `0` if and only if it equals `zeroError`. -/
  weight_eq_zero_iff : ∀ z : E, weight z = 0 ↔ z = zeroError

/-- The zero-error element of a generalized network channel has weight `0`. -/
@[simp]
lemma weight_zeroError (ch : GeneralizedNetworkChannel C E Y) :
    ch.weight ch.zeroError = 0 :=
  (ch.weight_eq_zero_iff ch.zeroError).mpr rfl

/-- An error pattern has strictly positive weight if and only if it differs from `zeroError`. -/
@[simp]
lemma weight_pos_iff (ch : GeneralizedNetworkChannel C E Y) (z : E) :
    0 < ch.weight z ↔ z ≠ ch.zeroError := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ch.weight_eq_zero_iff]

/-- An error pattern has nonzero weight if and only if it differs from `zeroError`. -/
lemma weight_ne_zero_iff (ch : GeneralizedNetworkChannel C E Y) (z : E) :
    ch.weight z ≠ 0 ↔ z ≠ ch.zeroError :=
  (ch.weight_eq_zero_iff z).not

/-- A generalized network code over a channel `channel : GeneralizedNetworkChannel C E Y`,
consisting of a codeword subset `code : Set C` on which the zero-error channel transfer
`x ↦ channel.transfer x channel.zeroError` is injective. -/
@[ext]
structure GeneralizedNetworkCode (C E Y : Type*) where
  /-- The underlying generalized network channel. -/
  channel : GeneralizedNetworkChannel C E Y
  /-- The set of codewords in `C`. -/
  code : Set C
  /-- Injectivity of the zero-error channel transfer on `code`. -/
  injOn_zero : Set.InjOn (fun x => channel.transfer x channel.zeroError) code

/-- Zero-error channel outputs on `G.code` coincide if and only if the codewords coincide. -/
lemma transfer_zeroError_inj (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) :
    G.channel.transfer x₁ G.channel.zeroError = G.channel.transfer x₂ G.channel.zeroError ↔
      x₁ = x₂ :=
  G.injOn_zero.eq_iff hx₁ hx₂

/-- Distinct codewords in `G.code` produce distinct zero-error channel outputs. -/
lemma transfer_zeroError_ne (G : GeneralizedNetworkCode C E Y) {x₁ x₂ : C}
    (hx₁ : x₁ ∈ G.code) (hx₂ : x₂ ∈ G.code) (hne : x₁ ≠ x₂) :
    G.channel.transfer x₁ G.channel.zeroError ≠ G.channel.transfer x₂ G.channel.zeroError :=
  G.injOn_zero.ne hx₁ hx₂ hne

/-- The radius-`c` decoding ball around input `x : C` for channel `ch`, consisting of all outputs
`ch.transfer x z` reachable under error patterns `z : E` of weight at most `c`. -/
@[expose]
def decodingBall (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) : Set Y :=
  {y | ∃ z : E, ch.weight z ≤ c ∧ ch.transfer x z = y}

/-- Definitional unfolding of `decodingBall`. -/
lemma decodingBall_def (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) :
    decodingBall ch x c = {y | ∃ z : E, ch.weight z ≤ c ∧ ch.transfer x z = y} :=
  rfl

/-- Membership characterization for `decodingBall`. -/
@[grind =]
lemma mem_decodingBall_iff (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) (y : Y) :
    y ∈ decodingBall ch x c ↔ ∃ z : E, ch.weight z ≤ c ∧ ch.transfer x z = y :=
  Iff.rfl

/-- Any channel transfer `ch.transfer x z` with `ch.weight z ≤ c` lies in `decodingBall ch x c`. -/
lemma transfer_mem_decodingBall (ch : GeneralizedNetworkChannel C E Y) (x : C) {c : ℕ}
    (z : E) (hz : ch.weight z ≤ c) :
    ch.transfer x z ∈ decodingBall ch x c :=
  ⟨z, hz, rfl⟩

/-- The zero-error transfer `ch.transfer x ch.zeroError` lies in `decodingBall ch x c` for every
radius `c : ℕ`. -/
lemma transfer_zeroError_mem_decodingBall (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) :
    ch.transfer x ch.zeroError ∈ decodingBall ch x c :=
  transfer_mem_decodingBall ch x ch.zeroError (by simp)

/-- Decoding balls are monotone with respect to the error-weight radius `c`. -/
lemma decodingBall_mono (ch : GeneralizedNetworkChannel C E Y) (x : C) {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) :
    decodingBall ch x c₁ ⊆ decodingBall ch x c₂ := by
  rintro y ⟨z, hz, rfl⟩
  exact transfer_mem_decodingBall ch x z (hz.trans hc)

/-- The radius-`0` decoding ball around `x` is the singleton `{ch.transfer x ch.zeroError}`. -/
@[simp]
lemma decodingBall_zero (ch : GeneralizedNetworkChannel C E Y) (x : C) :
    decodingBall ch x 0 = {ch.transfer x ch.zeroError} := by
  ext y
  simp [mem_decodingBall_iff, ch.weight_eq_zero_iff, eq_comm]

/-- Every decoding ball `decodingBall ch x c` is nonempty. -/
@[simp]
lemma nonempty_decodingBall (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) :
    (decodingBall ch x c).Nonempty :=
  ⟨ch.transfer x ch.zeroError, transfer_zeroError_mem_decodingBall ch x c⟩

/-- The radius-`0` decoding balls centered at codewords of a `GeneralizedNetworkCode` are
pairwise disjoint. -/
lemma pairwiseDisjoint_decodingBall_zero (G : GeneralizedNetworkCode C E Y) :
    G.code.PairwiseDisjoint (fun x => decodingBall G.channel x 0) := by
  intro x₁ hx₁ x₂ hx₂ hne
  simp only [decodingBall_zero, Set.disjoint_singleton]
  exact transfer_zeroError_ne G hx₁ hx₂ hne

end Channel

section ErrorLinear

variable {C E Y : Type*}

/-- A generalized network channel `ch` with multiplicative error group `E` and additive output
group `Y` is **error-linear** if `ch.zeroError = 1`, `ch.transfer x z` decomposes as `f x + h z`
for a homomorphism `h : E → Y` (`h (z₁ * z₂) = h z₁ + h z₂`), `ch.weight` is subadditive and
inversion-invariant, and every error pattern splits multiplicatively across any weight sum. -/
structure IsErrorLinear (ch : GeneralizedNetworkChannel C E Y) [Group E] [AddCommGroup Y] :
    Prop where
  /-- The zero-error element coincides with the identity `1 : E`. -/
  zero_eq_one : ch.zeroError = 1
  /-- Additive decomposition `ch.transfer x z = f x + h z` with multiplicative-to-additive `h`. -/
  exists_hom : ∃ (f : C → Y) (h : E → Y),
    (∀ z₁ z₂ : E, h (z₁ * z₂) = h z₁ + h z₂) ∧ ∀ x z, ch.transfer x z = f x + h z
  /-- Subadditivity of `ch.weight` under group multiplication in `E`. -/
  weight_mul_le : ∀ z₁ z₂ : E, ch.weight (z₁ * z₂) ≤ ch.weight z₁ + ch.weight z₂
  /-- Inversion invariance of `ch.weight` in `E`. -/
  weight_inv : ∀ z : E, ch.weight z⁻¹ = ch.weight z
  /-- Weight-splitting property for group multiplication in `E`. -/
  exists_mul_of_weight_eq_add : ∀ z : E, ∀ c₁ c₂ : ℕ,
    c₁ + c₂ = ch.weight z → ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ * z₂ = z

/-- Logical characterization of `IsErrorLinear`. -/
lemma isErrorLinear_iff (ch : GeneralizedNetworkChannel C E Y) [Group E] [AddCommGroup Y] :
    IsErrorLinear ch ↔
      ch.zeroError = 1 ∧
        (∃ (f : C → Y) (h : E → Y),
          (∀ z₁ z₂ : E, h (z₁ * z₂) = h z₁ + h z₂) ∧ ∀ x z, ch.transfer x z = f x + h z) ∧
        (∀ z₁ z₂ : E, ch.weight (z₁ * z₂) ≤ ch.weight z₁ + ch.weight z₂) ∧
        (∀ z : E, ch.weight z⁻¹ = ch.weight z) ∧
        (∀ z : E, ∀ c₁ c₂ : ℕ, c₁ + c₂ = ch.weight z →
          ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ * z₂ = z) :=
  ⟨fun h => ⟨h.zero_eq_one, h.exists_hom, h.weight_mul_le, h.weight_inv,
    h.exists_mul_of_weight_eq_add⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Any multiplicative-to-additive homomorphism `h : E → Y` sends `1 : E` to `0 : Y`. -/
lemma IsErrorLinear.hom_one {E Y : Type*} [Group E] [AddCommGroup Y] {h : E → Y}
    (hh : ∀ z₁ z₂ : E, h (z₁ * z₂) = h z₁ + h z₂) :
    h 1 = 0 := by
  have h1 : h 1 + h 1 = h 1 + 0 := by
    rw [← hh 1 1, mul_one, add_zero]
  exact add_left_cancel h1

/-- Any multiplicative-to-additive homomorphism `h : E → Y` satisfies `h z⁻¹ = -h z`. -/
lemma IsErrorLinear.hom_inv {E Y : Type*} [Group E] [AddCommGroup Y] {h : E → Y}
    (hh : ∀ z₁ z₂ : E, h (z₁ * z₂) = h z₁ + h z₂) (z : E) :
    h z⁻¹ = -h z := by
  rw [← add_eq_zero_iff_eq_neg, ← hh z⁻¹ z, inv_mul_cancel, IsErrorLinear.hom_one hh]

/-- A generalized network channel `ch` with additive error group `E` and additive output group
`Y` is **additively error-linear** if `ch.zeroError = 0`, `ch.transfer x z = f x + h z` for an
additive group homomorphism `h : E →+ Y`, `ch.weight` is subadditive and negation-invariant, and
every error pattern splits additively across any weight sum. -/
structure IsAddErrorLinear (ch : GeneralizedNetworkChannel C E Y) [AddGroup E] [AddCommGroup Y] :
    Prop where
  /-- The zero-error element coincides with `0 : E`. -/
  zero_eq : ch.zeroError = 0
  /-- Additive decomposition `ch.transfer x z = f x + h z` with `h : E →+ Y`. -/
  exists_hom : ∃ (f : C → Y) (h : E →+ Y), ∀ x z, ch.transfer x z = f x + h z
  /-- Subadditivity of `ch.weight` under addition in `E`. -/
  weight_add_le : ∀ z₁ z₂ : E, ch.weight (z₁ + z₂) ≤ ch.weight z₁ + ch.weight z₂
  /-- Negation invariance of `ch.weight` in `E`. -/
  weight_neg : ∀ z : E, ch.weight (-z) = ch.weight z
  /-- Weight-splitting property for addition in `E`. -/
  exists_add_of_weight_eq_add : ∀ z : E, ∀ c₁ c₂ : ℕ,
    c₁ + c₂ = ch.weight z → ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ + z₂ = z

/-- Logical characterization of `IsAddErrorLinear`. -/
lemma isAddErrorLinear_iff (ch : GeneralizedNetworkChannel C E Y)
    [AddGroup E] [AddCommGroup Y] :
    IsAddErrorLinear ch ↔
      ch.zeroError = 0 ∧
        (∃ (f : C → Y) (h : E →+ Y), ∀ x z, ch.transfer x z = f x + h z) ∧
        (∀ z₁ z₂ : E, ch.weight (z₁ + z₂) ≤ ch.weight z₁ + ch.weight z₂) ∧
        (∀ z : E, ch.weight (-z) = ch.weight z) ∧
        (∀ z : E, ∀ c₁ c₂ : ℕ, c₁ + c₂ = ch.weight z →
          ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ + z₂ = z) :=
  ⟨fun h => ⟨h.zero_eq, h.exists_hom, h.weight_add_le, h.weight_neg,
    h.exists_add_of_weight_eq_add⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Reinterprets a generalized network channel with error alphabet `E` as a generalized network
channel with multiplicative error alphabet `Multiplicative E`. -/
@[expose]
def GeneralizedNetworkChannel.toMultiplicative (ch : GeneralizedNetworkChannel C E Y) :
    GeneralizedNetworkChannel C (Multiplicative E) Y where
  zeroError := Multiplicative.ofAdd ch.zeroError
  weight := fun z => ch.weight (Multiplicative.toAdd z)
  transfer := fun x z => ch.transfer x (Multiplicative.toAdd z)
  weight_eq_zero_iff := fun z => by
    rw [ch.weight_eq_zero_iff]
    rfl

/-- The zero-error element of `ch.toMultiplicative` is `Multiplicative.ofAdd ch.zeroError`. -/
@[simp]
lemma GeneralizedNetworkChannel.toMultiplicative_zeroError
    (ch : GeneralizedNetworkChannel C E Y) :
    ch.toMultiplicative.zeroError = Multiplicative.ofAdd ch.zeroError :=
  rfl

/-- The weight function of `ch.toMultiplicative` evaluates `ch.weight` via
`Multiplicative.toAdd`. -/
@[simp]
lemma GeneralizedNetworkChannel.toMultiplicative_weight
    (ch : GeneralizedNetworkChannel C E Y) (z : Multiplicative E) :
    ch.toMultiplicative.weight z = ch.weight (Multiplicative.toAdd z) :=
  rfl

/-- The transfer map of `ch.toMultiplicative` evaluates `ch.transfer` via
`Multiplicative.toAdd`. -/
@[simp]
lemma GeneralizedNetworkChannel.toMultiplicative_transfer
    (ch : GeneralizedNetworkChannel C E Y) (x : C) (z : Multiplicative E) :
    ch.toMultiplicative.transfer x z = ch.transfer x (Multiplicative.toAdd z) :=
  rfl

/-- Passing to `Multiplicative E` preserves decoding balls. -/
@[simp]
lemma decodingBall_toMultiplicative (ch : GeneralizedNetworkChannel C E Y) (x : C) (c : ℕ) :
    decodingBall ch.toMultiplicative x c = decodingBall ch x c := by
  ext y
  simp [mem_decodingBall_iff]

/-- Passing to `Multiplicative E` turns an additively error-linear channel into a
multiplicatively error-linear channel. -/
lemma IsAddErrorLinear.toMultiplicative {C E Y : Type*} [AddGroup E] [AddCommGroup Y]
    {ch : GeneralizedNetworkChannel C E Y} (hch : IsAddErrorLinear ch) :
    IsErrorLinear ch.toMultiplicative where
  zero_eq_one := by
    simp [hch.zero_eq]
  exists_hom := by
    obtain ⟨f, h, htransfer⟩ := hch.exists_hom
    refine ⟨f, fun z => h (Multiplicative.toAdd z), fun z₁ z₂ => by simp, ?_⟩
    intro x z
    exact htransfer x (Multiplicative.toAdd z)
  weight_mul_le z₁ z₂ := by
    simpa using hch.weight_add_le (Multiplicative.toAdd z₁) (Multiplicative.toAdd z₂)
  weight_inv z := by
    simpa using hch.weight_neg (Multiplicative.toAdd z)
  exists_mul_of_weight_eq_add z c₁ c₂ hc := by
    obtain ⟨z₁, z₂, hz₁, hz₂, hadd⟩ :=
      hch.exists_add_of_weight_eq_add (Multiplicative.toAdd z) c₁ c₂ hc
    exact ⟨Multiplicative.ofAdd z₁, Multiplicative.ofAdd z₂, hz₁, hz₂, by
      simp [← ofAdd_add, hadd]⟩

end ErrorLinear

section Linear

/-- A generalized network channel `ch` between $K$-vector spaces `V`, `E`, and `Y` is
**$K$-linear** if `ch.zeroError = 0`, `ch.transfer x z = f x + h z` for $K$-linear maps
`f : V →ₗ[K] Y` and `h : E →ₗ[K] Y`, `ch.weight` is subadditive and negation-invariant, and
every error pattern splits additively across any weight sum. -/
structure IsLinearChannel (K : Type*) [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (ch : GeneralizedNetworkChannel V E Y) : Prop where
  /-- The zero-error element coincides with `0 : E`. -/
  zero_eq : ch.zeroError = 0
  /-- Linear decomposition `ch.transfer x z = f x + h z` with $K$-linear maps `f` and `h`. -/
  exists_linearMap : ∃ (f : V →ₗ[K] Y) (h : E →ₗ[K] Y), ∀ x z, ch.transfer x z = f x + h z
  /-- Subadditivity of `ch.weight` under addition in `E`. -/
  weight_add_le : ∀ z₁ z₂ : E, ch.weight (z₁ + z₂) ≤ ch.weight z₁ + ch.weight z₂
  /-- Negation invariance of `ch.weight` in `E`. -/
  weight_neg : ∀ z : E, ch.weight (-z) = ch.weight z
  /-- Weight-splitting property for addition in `E`. -/
  exists_add_of_weight_eq_add : ∀ z : E, ∀ c₁ c₂ : ℕ,
    c₁ + c₂ = ch.weight z → ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ + z₂ = z

/-- Logical characterization of `IsLinearChannel`. -/
lemma isLinearChannel_iff (K : Type*) [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (ch : GeneralizedNetworkChannel V E Y) :
    IsLinearChannel K ch ↔
      ch.zeroError = 0 ∧
        (∃ (f : V →ₗ[K] Y) (h : E →ₗ[K] Y), ∀ x z, ch.transfer x z = f x + h z) ∧
        (∀ z₁ z₂ : E, ch.weight (z₁ + z₂) ≤ ch.weight z₁ + ch.weight z₂) ∧
        (∀ z : E, ch.weight (-z) = ch.weight z) ∧
        (∀ z : E, ∀ c₁ c₂ : ℕ, c₁ + c₂ = ch.weight z →
          ∃ z₁ z₂ : E, ch.weight z₁ = c₁ ∧ ch.weight z₂ = c₂ ∧ z₁ + z₂ = z) :=
  ⟨fun h => ⟨h.zero_eq, h.exists_linearMap, h.weight_add_le, h.weight_neg,
    h.exists_add_of_weight_eq_add⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every $K$-linear network channel is additively error-linear. -/
lemma IsLinearChannel.toAddErrorLinear {K : Type*} [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    {ch : GeneralizedNetworkChannel V E Y} (hch : IsLinearChannel K ch) :
    IsAddErrorLinear ch where
  zero_eq := hch.zero_eq
  exists_hom := by
    obtain ⟨f, h, htransfer⟩ := hch.exists_linearMap
    exact ⟨f, h.toAddMonoidHom, htransfer⟩
  weight_add_le := hch.weight_add_le
  weight_neg := hch.weight_neg
  exists_add_of_weight_eq_add := hch.exists_add_of_weight_eq_add

/-- A generalized network code `G` over $K$-vector spaces is **$K$-linear** if its channel is
$K$-linear and `G.code` is the underlying set of a $K$-submodule of `V`. -/
structure IsLinearCode (K : Type*) [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (G : GeneralizedNetworkCode V E Y) : Prop where
  /-- The channel of `G` is $K$-linear. -/
  linearChannel : IsLinearChannel K G.channel
  /-- The codeword set `G.code` is a $K$-submodule of `V`. -/
  isSubmodule : ∃ C₀ : Submodule K V, (C₀ : Set V) = G.code

/-- Logical characterization of `IsLinearCode`. -/
lemma isLinearCode_iff (K : Type*) [Field K] {V E Y : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (G : GeneralizedNetworkCode V E Y) :
    IsLinearCode K G ↔
      IsLinearChannel K G.channel ∧ ∃ C₀ : Submodule K V, (C₀ : Set V) = G.code :=
  ⟨fun h => ⟨h.linearChannel, h.isSubmodule⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end Linear

end PaperLib.InformationTheory
