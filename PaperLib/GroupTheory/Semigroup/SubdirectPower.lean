/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Subdirect Powers of Semigroups and Subdirect Power Type

This module develops subdirect powers of semigroups, the diagonal copy, reduction of countable
subdirect powers to `ℕ → S`, the subdirect power type invariant `PaperLib.Semigroup.sdpType`,
and the proof that finite null semigroups and finite rectangular bands have subdirect power type
`Cardinal.aleph0` (when nontrivial) and `1` (when subsingleton). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Semigroup.IsSubdirectPower`: predicate expressing that every coordinate projection of a
  subsemigroup `T ≤ (X → S)` is surjective onto `S`.
- `PaperLib.Semigroup.diagHom`, `PaperLib.Semigroup.diagSubsemigroup`,
  `PaperLib.Semigroup.diagMulEquiv`: the diagonal homomorphism `S →ₙ* (X → S)` and diagonal
  subsemigroup `Δ_S ≤ (X → S)`.
- `PaperLib.Semigroup.SubdirectPowerNat`, `PaperLib.Semigroup.subdirectIsoSetoid`,
  `PaperLib.Semigroup.SubdirectIsoClass`, `PaperLib.Semigroup.sdpType`: countable subdirect powers
  of `S` inside `ℕ → S`, their isomorphism classes, and the subdirect power type cardinal
  invariant `sdpType S`.
- `PaperLib.Semigroup.IsLeftZeroSemigroup.mulEquivOfEquiv`,
  `PaperLib.Semigroup.IsRightZeroSemigroup.mulEquivOfEquiv`: multiplicative equivalences induced by
  arbitrary bijections between left-zero or right-zero semigroups.

## Main results

- `PaperLib.Semigroup.isSubdirectPower_diagSubsemigroup`,
  `PaperLib.Semigroup.countable_diagSubsemigroup`: the diagonal copy is always a subdirect power,
  and is countable whenever `S` is countable.
- `PaperLib.Semigroup.exists_mulEquiv_subdirectPower_nat_of_countable`: every countable subdirect
  power in `X → S` (`[Nonempty X]`) is isomorphic to a countable subdirect power in `ℕ → S`.
- `PaperLib.Semigroup.exists_subdirectIsoClass_of_isSubdirectPower`,
  `PaperLib.Semigroup.sdpType_le_continuum`, `PaperLib.Semigroup.sdpType_eq_continuum_of_inj`,
  `PaperLib.Semigroup.sdpType_mulEquiv_congr_lift`, `PaperLib.Semigroup.sdpType_mulEquiv_congr`,
  `PaperLib.Semigroup.sdpType_eq_one_of_subsingleton`, `PaperLib.Semigroup.aleph0_le_sdpType`:
  continuum upper bound for finite `S`, invariance under `MulEquiv`, value `1` for subsingletons,
  and `Cardinal.aleph0` lower bound for finite nontrivial semigroups.
- `PaperLib.Semigroup.IsNullSemigroup.nonempty_mulEquiv_of_nonempty_equiv`,
  `PaperLib.Semigroup.IsNullSemigroup.sdpType_le_aleph0`,
  `PaperLib.Semigroup.sdpType_eq_aleph0_of_isNullSemigroup`: classification and `sdpType = ℵ₀`
  for finite nontrivial null semigroups.
- `PaperLib.Semigroup.IsRectangularBand.nonempty_mulEquiv_of_equiv`,
  `PaperLib.Semigroup.IsRectangularBand.nonempty_mulEquiv_of_card_eq`,
  `PaperLib.Semigroup.IsRectangularBand.subsemigroup`, `PaperLib.Semigroup.IsRectangularBand.pi`,
  `PaperLib.Semigroup.IsRectangularBand.sdpType_le_aleph0`,
  `PaperLib.Semigroup.sdpType_eq_aleph0_of_isRectangularBand`: factor-cardinality isomorphism
  classification, closure under subsemigroups and direct powers, and `sdpType = ℵ₀` for finite
  nontrivial rectangular bands.

## References

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer, 1981, `doi:10.1007/978-1-4613-8130-3`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
- A. Clayton and N. Ruškuc, *On the number of countable subdirect powers of finite commutative
  semigroups* (2022).

## Tags

semigroup, subdirect power, subdirect power type, null semigroup, rectangular band
-/

public section

open Semigroup

namespace PaperLib.Semigroup

/-! ### 1. Subdirect Powers and Diagonal Copy -/

section SubdirectPowersAndDiagonal

/-- A subsemigroup `T` of a direct power `X → S` is a *subdirect power* if every coordinate
projection `f ↦ f x` maps `T` surjectively onto `S`. -/
@[expose] def IsSubdirectPower {S X : Type*} [Semigroup S] (T : Subsemigroup (X → S)) : Prop :=
  ∀ x : X, ∀ s : S, ∃ f ∈ T, f x = s

/-- Definitional unfolding of `PaperLib.Semigroup.IsSubdirectPower`. -/
lemma isSubdirectPower_def {S X : Type*} [Semigroup S] (T : Subsemigroup (X → S)) :
    IsSubdirectPower T = ∀ x : X, ∀ s : S, ∃ f ∈ T, f x = s := rfl

/-- Characterization of `PaperLib.Semigroup.IsSubdirectPower` by coordinate surjectivity. -/
@[grind =] theorem isSubdirectPower_iff {S X : Type*} [Semigroup S]
    {T : Subsemigroup (X → S)} :
    IsSubdirectPower T ↔ ∀ x : X, ∀ s : S, ∃ f ∈ T, f x = s := Iff.rfl

/-- The full direct power `⊤ : Subsemigroup (X → S)` is a subdirect power of `S`. -/
theorem isSubdirectPower_top (X S : Type*) [Semigroup S] :
    IsSubdirectPower (⊤ : Subsemigroup (X → S)) := fun _ s ↦
  ⟨fun _ ↦ s, Subsemigroup.mem_top _, rfl⟩

/-- Any subsemigroup containing a subdirect power is itself a subdirect power. -/
theorem IsSubdirectPower.mono {S X : Type*} [Semigroup S] {T U : Subsemigroup (X → S)}
    (hTU : T ≤ U) (hT : IsSubdirectPower T) : IsSubdirectPower U := fun x s ↦
  let ⟨f, hfT, hfx⟩ := hT x s; ⟨f, hTU hfT, hfx⟩

/-- A subdirect power in `X → S` is nonempty whenever `X` and `S` are nonempty. -/
theorem IsSubdirectPower.nonempty {S X : Type*} [Semigroup S] [Nonempty X] [Nonempty S]
    {T : Subsemigroup (X → S)} (hT : IsSubdirectPower T) : Nonempty T :=
  let ⟨f, hf, _⟩ := hT (Classical.arbitrary X) (Classical.arbitrary S); ⟨⟨f, hf⟩⟩

/-- The diagonal semigroup homomorphism `S →ₙ* (X → S)` sending `s` to the constant function
`fun _ ↦ s`. -/
@[expose] def diagHom (X S : Type*) [Semigroup S] : S →ₙ* (X → S) where
  toFun s _ := s
  map_mul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.Semigroup.diagHom`. -/
lemma diagHom_def (X S : Type*) [Semigroup S] :
    diagHom X S = ⟨fun s _ ↦ s, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem diagHom_apply (X S : Type*) [Semigroup S] (s : S) (x : X) :
    diagHom X S s x = s := rfl

/-- When `X` is nonempty, the diagonal homomorphism `diagHom X S` is injective. -/
theorem diagHom_injective (X S : Type*) [Semigroup S] [Nonempty X] :
    Function.Injective (diagHom X S) := fun _ _ h ↦ by
  have h0 := congrFun h (Classical.arbitrary X)
  simpa only [diagHom_apply] using h0

/-- The diagonal subsemigroup `Δ_S ≤ (X → S)`, defined as the range of `diagHom X S`. -/
@[expose] def diagSubsemigroup (X S : Type*) [Semigroup S] : Subsemigroup (X → S) :=
  (diagHom X S).srange

/-- Definitional unfolding of `PaperLib.Semigroup.diagSubsemigroup`. -/
lemma diagSubsemigroup_def (X S : Type*) [Semigroup S] :
    diagSubsemigroup X S = (diagHom X S).srange := rfl

/-- Membership characterization for `PaperLib.Semigroup.diagSubsemigroup`. -/
@[grind =] theorem mem_diagSubsemigroup_iff {X S : Type*} [Semigroup S] {f : X → S} :
    f ∈ diagSubsemigroup X S ↔ ∃ s : S, diagHom X S s = f := Iff.rfl

/-- Every constant map `diagHom X S s` lies in `diagSubsemigroup X S`. -/
theorem diagHom_mem_diagSubsemigroup (X S : Type*) [Semigroup S] (s : S) :
    diagHom X S s ∈ diagSubsemigroup X S := ⟨s, rfl⟩

/-- Canonical multiplicative isomorphism `S ≃* diagSubsemigroup X S` when `X` is nonempty. -/
noncomputable def diagMulEquiv (X S : Type*) [Semigroup S] [Nonempty X] :
    S ≃* diagSubsemigroup X S where
  toFun s := ⟨diagHom X S s, diagHom_mem_diagSubsemigroup X S s⟩
  invFun f := (f : X → S) (Classical.arbitrary X)
  left_inv _ := rfl
  right_inv f := Subtype.ext <| by
    obtain ⟨s, hs⟩ := f.property
    ext x
    have h0 : (f : X → S) (Classical.arbitrary X) = s := by
      rw [← hs, diagHom_apply]
    have hx : (f : X → S) x = s := by
      rw [← hs, diagHom_apply]
    exact h0.trans hx.symm
  map_mul' a b := Subtype.ext (map_mul (diagHom X S) a b)

@[simp, grind =] theorem coe_diagMulEquiv_apply (X S : Type*) [Semigroup S] [Nonempty X]
    (s : S) (x : X) : ((diagMulEquiv X S s : diagSubsemigroup X S) : X → S) x = s := by rfl

@[simp, grind =] theorem diagMulEquiv_symm_diagHom (X S : Type*) [Semigroup S] [Nonempty X]
    (s : S) :
    (diagMulEquiv X S).symm ⟨diagHom X S s, diagHom_mem_diagSubsemigroup X S s⟩ = s := by rfl

/-- Evaluating any element `f` of `diagSubsemigroup X S` at any coordinate `x : X` recovers
`(diagMulEquiv X S).symm f`. -/
theorem diagMulEquiv_symm_apply_eq (X S : Type*) [Semigroup S] [Nonempty X]
    (f : diagSubsemigroup X S) (x : X) :
    (diagMulEquiv X S).symm f = (f : X → S) x := by
  obtain ⟨s, hs⟩ := f.property
  have h1 : (f : X → S) x = s := by rw [← hs, diagHom_apply]
  have h2 : (diagMulEquiv X S).symm f = s := by
    change (f : X → S) (Classical.arbitrary X) = s
    rw [← hs, diagHom_apply]
  exact h2.trans h1.symm

/-- The diagonal subsemigroup `diagSubsemigroup X S` is always a subdirect power of `S`. -/
theorem isSubdirectPower_diagSubsemigroup (X S : Type*) [Semigroup S] :
    IsSubdirectPower (diagSubsemigroup X S) := fun x s ↦
  ⟨diagHom X S s, diagHom_mem_diagSubsemigroup X S s, diagHom_apply X S s x⟩

/-- If `S` is countable, then `diagSubsemigroup X S` is countable. -/
theorem countable_diagSubsemigroup (X S : Type*) [Semigroup S] [Countable S] :
    Countable (diagSubsemigroup X S) :=
  (Set.countable_range (diagHom X S)).to_subtype

end SubdirectPowersAndDiagonal

/-! ### 2. Reduction of Countable Subdirect Powers to `ℕ → S` -/

section ReductionToNat

private def precompMulHom {S X Y : Type*} [Semigroup S] (φ : Y → X) :
    (X → S) →ₙ* (Y → S) where
  toFun f := f ∘ φ
  map_mul' _ _ := rfl

/-- Every countable subdirect power `T` of a semigroup `S` in `X → S` (with `[Nonempty X]`)
is isomorphic to a countable subdirect power `U` of `S` in `ℕ → S`. -/
theorem exists_mulEquiv_subdirectPower_nat_of_countable {S : Type*} {X : Type*} [Semigroup S]
    [Nonempty X] (T : Subsemigroup (X → S)) (hT : IsSubdirectPower T) (hC : Countable T) :
    ∃ U : Subsemigroup (ℕ → S), IsSubdirectPower U ∧ Countable U ∧ Nonempty (T ≃* U) := by
  let P := { p : T × T // p.1 ≠ p.2 }
  obtain ⟨e, he⟩ := exists_surjective_nat (Option P)
  have hsep : ∀ p : P, ∃ x : X, (p.1.1 : X → S) x ≠ (p.1.2 : X → S) x := fun p ↦ by
    by_contra h
    push Not at h
    exact p.2 (Subtype.ext (funext h))
  let pick : Option P → X
    | none => Classical.arbitrary X
    | some p => Classical.choose (hsep p)
  let φ : ℕ → X := pick ∘ e
  let ψ : (X → S) →ₙ* (ℕ → S) := precompMulHom φ
  let U : Subsemigroup (ℕ → S) := T.map ψ
  have hU_sub : IsSubdirectPower U := fun n s ↦ by
    obtain ⟨f, hfT, hfn⟩ := hT (φ n) s
    exact ⟨ψ f, ⟨f, hfT, rfl⟩, hfn⟩
  have hinj : Function.Injective (ψ.subsemigroupMap T) := fun f g hfg ↦ by
    by_contra hne
    let p : P := ⟨(f, g), hne⟩
    obtain ⟨n, hn⟩ := he (some p)
    have hval := congrFun (congrArg Subtype.val hfg) n
    change (f : X → S) (φ n) = (g : X → S) (φ n) at hval
    have hφn : φ n = Classical.choose (hsep p) := by simp only [φ, Function.comp_apply, hn, pick]
    rw [hφn] at hval
    exact Classical.choose_spec (hsep p) hval
  have hIso : T ≃* U := MulEquiv.ofBijective (ψ.subsemigroupMap T)
    ⟨hinj, ψ.subsemigroupMap_surjective T⟩
  have hU_count : Countable U := Countable.of_equiv T hIso.toEquiv
  exact ⟨U, hU_sub, hU_count, ⟨hIso⟩⟩

end ReductionToNat

/-! ### 3. Subdirect Power Type `PaperLib.Semigroup.sdpType` -/

section SdpType

universe u v

/-- The subtype of countable subdirect powers of `S` inside `ℕ → S`. -/
abbrev SubdirectPowerNat (S : Type u) [Semigroup S] : Type u :=
  { T : Subsemigroup (ℕ → S) // IsSubdirectPower T ∧ Countable T }

/-- Isomorphism equivalence relation on `SubdirectPowerNat S`. -/
def subdirectIsoSetoid (S : Type u) [Semigroup S] :
    Setoid (SubdirectPowerNat S) where
  r T₁ T₂ := Nonempty (T₁.1 ≃* T₂.1)
  iseqv :=
    ⟨fun T ↦ ⟨MulEquiv.refl T.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding of `PaperLib.Semigroup.subdirectIsoSetoid`. -/
lemma subdirectIsoSetoid_def (S : Type u) [Semigroup S] (T₁ T₂ : SubdirectPowerNat S) :
    subdirectIsoSetoid S T₁ T₂ = Nonempty (T₁.1 ≃* T₂.1) := by rfl

@[simp, grind =] theorem subdirectIsoSetoid_iff {S : Type u} [Semigroup S]
    {T₁ T₂ : SubdirectPowerNat S} :
    subdirectIsoSetoid S T₁ T₂ ↔ Nonempty (T₁.1 ≃* T₂.1) := by rfl

/-- Isomorphism classes of countable subdirect powers of `S` in `ℕ → S`. -/
def SubdirectIsoClass (S : Type u) [Semigroup S] : Type u :=
  Quotient (subdirectIsoSetoid S)

/-- Definitional equality between `SubdirectIsoClass S` and the quotient of
`subdirectIsoSetoid S`. -/
lemma SubdirectIsoClass.def_eq (S : Type u) [Semigroup S] :
    SubdirectIsoClass S = Quotient (subdirectIsoSetoid S) := by rfl

/-- Canonical quotient map `SubdirectPowerNat S → SubdirectIsoClass S`. -/
def SubdirectIsoClass.mk {S : Type u} [Semigroup S] (T : SubdirectPowerNat S) :
    SubdirectIsoClass S :=
  Quotient.mk (subdirectIsoSetoid S) T

@[simp, grind =] theorem SubdirectIsoClass.mk_eq_iff {S : Type u} [Semigroup S]
    {T₁ T₂ : SubdirectPowerNat S} :
    SubdirectIsoClass.mk T₁ = SubdirectIsoClass.mk T₂ ↔ Nonempty (T₁.1 ≃* T₂.1) :=
  Quotient.eq

/-- Induction principle on `SubdirectIsoClass S` via `SubdirectIsoClass.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem SubdirectIsoClass.inductionOn {S : Type u} [Semigroup S]
    {C : SubdirectIsoClass S → Prop} (c : SubdirectIsoClass S)
    (h : ∀ T : SubdirectPowerNat S, C (SubdirectIsoClass.mk T)) : C c :=
  Quotient.ind h c

/-- The canonical projection `SubdirectIsoClass.mk` is surjective. -/
theorem SubdirectIsoClass.mk_surjective {S : Type u} [Semigroup S] :
    Function.Surjective (SubdirectIsoClass.mk (S := S)) :=
  Quotient.mk_surjective

/-- The *subdirect power type* (`SDP`-type) of a semigroup `S`, defined as the cardinality of
`SubdirectIsoClass S` (isomorphism classes of countable subdirect powers of `S` in `ℕ → S`). -/
noncomputable def sdpType (S : Type u) [Semigroup S] : Cardinal.{u} :=
  Cardinal.mk (SubdirectIsoClass S)

/-- Definitional unfolding of `PaperLib.Semigroup.sdpType`. -/
lemma sdpType_def (S : Type u) [Semigroup S] :
    sdpType S = Cardinal.mk (SubdirectIsoClass S) := by rfl

/-- Every countable subdirect power `T` of a semigroup `S` in `X → S` (for `X : Type v`
with `[Nonempty X]`) represents an isomorphism class `c : SubdirectIsoClass S`. -/
theorem exists_subdirectIsoClass_of_isSubdirectPower {S : Type u} {X : Type v} [Semigroup S]
    [Nonempty X] (T : Subsemigroup (X → S)) (hT : IsSubdirectPower T) (hC : Countable T) :
    ∃ c : SubdirectIsoClass S, ∀ U : SubdirectPowerNat S,
      SubdirectIsoClass.mk U = c → Nonempty (T ≃* U.1) := by
  obtain ⟨U₀, hU₀_sub, hU₀_count, ⟨e₀⟩⟩ :=
    exists_mulEquiv_subdirectPower_nat_of_countable T hT hC
  let W : SubdirectPowerNat S := ⟨U₀, hU₀_sub, hU₀_count⟩
  refine ⟨SubdirectIsoClass.mk W, fun U hU ↦ ?_⟩
  obtain ⟨e₁⟩ := SubdirectIsoClass.mk_eq_iff.mp hU
  exact ⟨e₀.trans e₁.symm⟩

/-- For any finite semigroup `S`, `sdpType S` is at most the continuum `𝔠`. -/
theorem sdpType_le_continuum {S : Type u} [Semigroup S] [Finite S] :
    sdpType S ≤ Cardinal.continuum := by
  rw [sdpType_def, SubdirectIsoClass.def_eq]
  have hq : Cardinal.mk (Quotient (subdirectIsoSetoid S)) ≤
      Cardinal.mk (SubdirectPowerNat S) := Cardinal.mk_quotient_le
  let toCountSet : SubdirectPowerNat S →
      { A : Set (ℕ → S) // Cardinal.mk A ≤ Cardinal.aleph0.{u} } :=
    fun T ↦ ⟨(T.1 : Set (ℕ → S)), by
      have : Countable T.1 := T.2.2
      exact Cardinal.mk_le_aleph0⟩
  have hInj : Function.Injective toCountSet := fun _ _ h ↦
    Subtype.ext (SetLike.coe_injective (congrArg Subtype.val h))
  have h1 : Cardinal.mk (SubdirectPowerNat S) ≤
      Cardinal.mk { A : Set (ℕ → S) // Cardinal.mk A ≤ Cardinal.aleph0.{u} } :=
    Cardinal.mk_le_of_injective hInj
  have h2 : Cardinal.mk { A : Set (ℕ → S) // Cardinal.mk A ≤ Cardinal.aleph0.{u} } ≤
      (max (Cardinal.mk (ℕ → S)) Cardinal.aleph0.{u}) ^ Cardinal.aleph0.{u} :=
    Cardinal.mk_bounded_set_le (ℕ → S) Cardinal.aleph0.{u}
  have hS_le : Cardinal.mk S ≤ Cardinal.aleph0.{u} := Cardinal.mk_le_aleph0
  have hNatS_le : Cardinal.mk (ℕ → S) ≤ Cardinal.continuum.{u} := by
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
      ← Cardinal.aleph0_power_aleph0]
    exact Cardinal.power_le_power_right hS_le
  have hMax_le : max (Cardinal.mk (ℕ → S)) Cardinal.aleph0.{u} ≤ Cardinal.continuum.{u} :=
    max_le hNatS_le Cardinal.aleph0_le_continuum
  have h3 : (max (Cardinal.mk (ℕ → S)) Cardinal.aleph0.{u}) ^ Cardinal.aleph0.{u} ≤
      Cardinal.continuum.{u} := by
    calc (max (Cardinal.mk (ℕ → S)) Cardinal.aleph0.{u}) ^ Cardinal.aleph0.{u}
        ≤ Cardinal.continuum.{u} ^ Cardinal.aleph0.{u} :=
          Cardinal.power_le_power_right hMax_le
      _ = Cardinal.continuum.{u} := Cardinal.continuum_power_aleph0
  exact hq.trans (h1.trans (h2.trans h3))

/-- If a finite semigroup `S` admits a family `F : (ℕ → Bool) → Subsemigroup (ℕ → S)` of
pairwise non-isomorphic countable subdirect powers, then `sdpType S = Cardinal.continuum`. -/
theorem sdpType_eq_continuum_of_inj {S : Type u} [Semigroup S] [Finite S]
    (F : (ℕ → Bool) → Subsemigroup (ℕ → S))
    (hF : ∀ f, IsSubdirectPower (F f) ∧ Countable (F f))
    (hInj : ∀ f g, Nonempty (F f ≃* F g) → f = g) :
    sdpType S = Cardinal.continuum := by
  refine le_antisymm sdpType_le_continuum ?_
  let G : (ℕ → Bool) → SubdirectIsoClass S := fun f ↦ SubdirectIsoClass.mk ⟨F f, hF f⟩
  have hG_inj : Function.Injective G := fun f g hfg ↦
    hInj f g (SubdirectIsoClass.mk_eq_iff.mp hfg)
  have hle : Cardinal.lift.{u} (Cardinal.mk (ℕ → Bool)) ≤
      Cardinal.lift.{0} (Cardinal.mk (SubdirectIsoClass S)) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨G, hG_inj⟩⟩
  have hBool : Cardinal.mk (ℕ → Bool) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.mk_fintype,
      Fintype.card_bool, Nat.cast_ofNat, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [hBool, Cardinal.lift_continuum, Cardinal.lift_uzero, ← sdpType_def] at hle
  exact hle

private def piEquivOfMulEquiv {S₁ : Type u} {S₂ : Type v} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) : (ℕ → S₁) ≃* (ℕ → S₂) where
  toFun f := e ∘ f
  invFun g := e.symm ∘ g
  left_inv f := funext fun n ↦ e.symm_apply_apply (f n)
  right_inv g := funext fun n ↦ e.apply_symm_apply (g n)
  map_mul' f g := funext fun n ↦ map_mul e (f n) (g n)

private lemma isSubdirectPower_map_piEquiv {S₁ : Type u} {S₂ : Type v} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) {T : Subsemigroup (ℕ → S₁)} (hT : IsSubdirectPower T) :
    IsSubdirectPower (T.map (piEquivOfMulEquiv e : (ℕ → S₁) →ₙ* (ℕ → S₂))) := fun n s₂ ↦ by
  obtain ⟨f, hfT, hfn⟩ := hT n (e.symm s₂)
  refine ⟨e ∘ f, ⟨f, hfT, rfl⟩, ?_⟩
  simp only [Function.comp_apply, hfn, e.apply_symm_apply]

/-- Universe-polymorphic congruence of `sdpType` under multiplicative equivalence. -/
theorem sdpType_mulEquiv_congr_lift {S₁ : Type u} {S₂ : Type v} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) : Cardinal.lift.{v} (sdpType S₁) = Cardinal.lift.{u} (sdpType S₂) := by
  let ePi := piEquivOfMulEquiv e
  let ePiInv := piEquivOfMulEquiv e.symm
  have hcomp₁ : (ePiInv : (ℕ → S₂) →ₙ* (ℕ → S₁)).comp (ePi : (ℕ → S₁) →ₙ* (ℕ → S₂)) =
      MulHom.id (ℕ → S₁) := by
    ext f n; exact e.symm_apply_apply (f n)
  have hcomp₂ : (ePi : (ℕ → S₁) →ₙ* (ℕ → S₂)).comp (ePiInv : (ℕ → S₂) →ₙ* (ℕ → S₁)) =
      MulHom.id (ℕ → S₂) := by
    ext g n; exact e.apply_symm_apply (g n)
  let fwd : SubdirectPowerNat S₁ → SubdirectPowerNat S₂ := fun T ↦
    ⟨T.1.map (ePi : (ℕ → S₁) →ₙ* (ℕ → S₂)),
      isSubdirectPower_map_piEquiv e T.2.1,
      have : Countable T.1 := T.2.2
      Countable.of_equiv T.1 (ePi.subsemigroupMap T.1).toEquiv⟩
  let bwd : SubdirectPowerNat S₂ → SubdirectPowerNat S₁ := fun T ↦
    ⟨T.1.map (ePiInv : (ℕ → S₂) →ₙ* (ℕ → S₁)),
      isSubdirectPower_map_piEquiv e.symm T.2.1,
      have : Countable T.1 := T.2.2
      Countable.of_equiv T.1 (ePiInv.subsemigroupMap T.1).toEquiv⟩
  let eqNat : SubdirectPowerNat S₁ ≃ SubdirectPowerNat S₂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun T ↦ Subtype.ext <| by
        change (T.1.map _).map _ = T.1
        rw [Subsemigroup.map_map, hcomp₁, Subsemigroup.map_id]
      right_inv := fun T ↦ Subtype.ext <| by
        change (T.1.map _).map _ = T.1
        rw [Subsemigroup.map_map, hcomp₂, Subsemigroup.map_id] }
  let eqClass : SubdirectIsoClass S₁ ≃ SubdirectIsoClass S₂ :=
    Quotient.congr eqNat fun T₁ T₂ ↦
      ⟨fun ⟨iso⟩ ↦ ⟨(ePi.subsemigroupMap T₁.1).symm.trans
          (iso.trans (ePi.subsemigroupMap T₂.1))⟩,
        fun ⟨iso⟩ ↦ ⟨(ePi.subsemigroupMap T₁.1).trans
          (iso.trans (ePi.subsemigroupMap T₂.1).symm)⟩⟩
  simpa only [sdpType_def] using Cardinal.lift_mk_eq'.mpr ⟨eqClass⟩

/-- Multiplicatively equivalent semigroups in the same universe have equal `sdpType`. -/
theorem sdpType_mulEquiv_congr {S₁ S₂ : Type u} [Semigroup S₁] [Semigroup S₂]
    (e : S₁ ≃* S₂) : sdpType S₁ = sdpType S₂ :=
  Cardinal.lift_inj.mp (sdpType_mulEquiv_congr_lift e)

/-- Every subsingleton semigroup (empty or one-element) has `sdpType S = 1`. -/
theorem sdpType_eq_one_of_subsingleton {S : Type u} [Semigroup S] [Subsingleton S] :
    sdpType S = 1 := by
  have hSubPi : Subsingleton (ℕ → S) := Pi.instSubsingleton
  have hSubPow : Subsingleton (SubdirectPowerNat S) := ⟨fun T₁ T₂ ↦ by
    apply Subtype.ext
    ext f
    rcases isEmpty_or_nonempty S with hEmp | _
    · exact False.elim (hEmp.false (f 0))
    · obtain ⟨g₁, hg₁, _⟩ := T₁.2.1 0 (f 0)
      obtain ⟨g₂, hg₂, _⟩ := T₂.2.1 0 (f 0)
      rw [Subsingleton.elim f g₁]
      have h12 : g₁ = g₂ := Subsingleton.elim g₁ g₂
      exact ⟨fun _ ↦ h12 ▸ hg₂, fun _ ↦ hg₁⟩⟩
  have hSubClass : Subsingleton (SubdirectIsoClass S) :=
    ⟨fun c₁ c₂ ↦ c₁.inductionOn fun T₁ ↦ c₂.inductionOn fun T₂ ↦
      congrArg SubdirectIsoClass.mk (Subsingleton.elim T₁ T₂)⟩
  have hNeClass : Nonempty (SubdirectIsoClass S) :=
    ⟨SubdirectIsoClass.mk ⟨⊤, isSubdirectPower_top ℕ S, inferInstance⟩⟩
  rw [sdpType_def]
  exact Cardinal.mk_eq_one (SubdirectIsoClass S)

private def tailConstSubsemigroup (S : Type u) [Semigroup S] (n : ℕ) :
    Subsemigroup (ℕ → S) where
  carrier := { f : ℕ → S | ∀ k : ℕ, n ≤ k → f k = f n }
  mul_mem' {f g} hf hg k hk := by
    change f k * g k = f n * g n
    rw [hf k hk, hg k hk]

private def tailConstMulEquiv (S : Type u) [Semigroup S] (n : ℕ) :
    tailConstSubsemigroup S n ≃* (Fin (n + 1) → S) where
  toFun f i := f.1 i.1
  invFun v :=
    ⟨fun k ↦ if hk : k < n + 1 then v ⟨k, hk⟩ else v ⟨n, Nat.lt_succ_self n⟩,
     fun k hk ↦ by
       simp only [Nat.lt_succ_self n, ↓reduceDIte]
       split_ifs with hkn
       · have hkeq : k = n := Nat.le_antisymm (Nat.lt_succ_iff.mp hkn) hk
         subst hkeq
         rfl
       · rfl⟩
  left_inv f := Subtype.ext (funext fun k ↦ by
    by_cases hk : k < n + 1
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      exact (f.2 k (by omega)).symm)
  right_inv v := funext fun i ↦ by simp only [i.isLt, ↓reduceDIte]
  map_mul' _ _ := rfl

private lemma isSubdirectPower_tailConstSubsemigroup (S : Type u) [Semigroup S] (n : ℕ) :
    IsSubdirectPower (tailConstSubsemigroup S n) := fun x s ↦
  ⟨diagHom ℕ S s, fun _ _ ↦ rfl, diagHom_apply ℕ S s x⟩

/-- Every finite nontrivial semigroup has `Cardinal.aleph0 ≤ sdpType S`. -/
theorem aleph0_le_sdpType {S : Type u} [Semigroup S] [Finite S] [Nontrivial S] :
    Cardinal.aleph0 ≤ sdpType S := by
  let F : ℕ → SubdirectPowerNat S := fun n ↦
    ⟨tailConstSubsemigroup S n,
      isSubdirectPower_tailConstSubsemigroup S n,
      have : Finite (tailConstSubsemigroup S n) :=
        Finite.of_equiv (Fin (n + 1) → S) (tailConstMulEquiv S n).toEquiv.symm
      inferInstance⟩
  let G : ℕ → SubdirectIsoClass S := fun n ↦ SubdirectIsoClass.mk (F n)
  have hS_gt : 1 < Nat.card S := Finite.one_lt_card
  have hCard : ∀ n : ℕ, Nat.card (F n).1 = (Nat.card S) ^ (n + 1) := fun n ↦ by
    rw [Nat.card_congr (tailConstMulEquiv S n).toEquiv, Nat.card_fun, Nat.card_fin]
  have hG_inj : Function.Injective G := fun m n hmn ↦ by
    obtain ⟨iso⟩ := SubdirectIsoClass.mk_eq_iff.mp hmn
    have hcard_eq := Nat.card_congr iso.toEquiv
    rw [hCard m, hCard n] at hcard_eq
    have hexp := Nat.pow_right_injective hS_gt hcard_eq
    omega
  have hle := Cardinal.lift_mk_le'.mpr ⟨⟨G, hG_inj⟩⟩
  simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero, ← sdpType_def] using hle

end SdpType

/-! ### 4. Countable SDP-Type for Finite Null Semigroups and Finite Rectangular Bands -/

section NullAndRectangularBand

universe u v

private lemma nonempty_equiv_of_enat_card_eq {α : Type u} {β : Type v}
    [Countable α] [Countable β] (h : ENat.card α = ENat.card β) : Nonempty (α ≃ β) := by
  by_cases htop : ENat.card α = ⊤
  · have hInfA : Infinite α := ENat.card_eq_top.mp htop
    have hInfB : Infinite β := ENat.card_eq_top.mp (h.symm.trans htop)
    have hLift : Cardinal.lift.{v} (Cardinal.mk α) = Cardinal.lift.{u} (Cardinal.mk β) := by
      rw [Cardinal.mk_eq_aleph0 α, Cardinal.mk_eq_aleph0 β, Cardinal.lift_aleph0,
        Cardinal.lift_aleph0]
    exact Cardinal.lift_mk_eq'.mp hLift
  · have hFinA : Finite α := ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr htop)
    have hFinB : Finite β := ENat.card_lt_top.mp (lt_top_iff_ne_top.mpr (h ▸ htop))
    have hNat : Nat.card α = Nat.card β := by
      rw [← ENat.toNat_card α, ← ENat.toNat_card β, h]
    exact ⟨(Finite.equivFin α).trans
      ((Fin.castOrderIso hNat).toEquiv.trans (Finite.equivFin β).symm)⟩

/-- Arbitrary direct products of null semigroups are null semigroups. -/
theorem IsNullSemigroup.pi {ι : Type*} {S : ι → Type*} [∀ i, Semigroup (S i)]
    (hS : ∀ i, IsNullSemigroup (S i)) : IsNullSemigroup (∀ i, S i) := by
  choose z hz using fun i ↦ isNullSemigroup_iff.mp (hS i)
  exact isNullSemigroup_iff.mpr ⟨z, fun f g ↦ funext fun i ↦ hz i (f i) (g i)⟩

/-- Any nonempty subsemigroup of a null semigroup is a null semigroup. -/
theorem IsNullSemigroup.subsemigroup {S : Type*} [Semigroup S] (hS : IsNullSemigroup S)
    {T : Subsemigroup S} (hne : (T : Set S).Nonempty) : IsNullSemigroup T := by
  obtain ⟨z, hz⟩ := isNullSemigroup_iff.mp hS
  obtain ⟨a, ha⟩ := hne
  have hzT : z ∈ T := hz a a ▸ T.mul_mem ha ha
  exact isNullSemigroup_iff.mpr ⟨⟨z, hzT⟩, fun x y ↦ Subtype.ext (hz x.1 y.1)⟩

/-- Two equinumerous null semigroups are multiplicatively isomorphic. -/
theorem IsNullSemigroup.nonempty_mulEquiv_of_nonempty_equiv {U : Type*} {V : Type*}
    [Semigroup U] [Semigroup V] (hU : IsNullSemigroup U) (hV : IsNullSemigroup V)
    (he : Nonempty (U ≃ V)) : Nonempty (U ≃* V) := by
  classical
  obtain ⟨e⟩ := he
  obtain ⟨zU, hzU⟩ := isNullSemigroup_iff.mp hU
  obtain ⟨zV, hzV⟩ := isNullSemigroup_iff.mp hV
  let φ : U ≃ V := e.trans (Equiv.swap (e zU) zV)
  have hφz : φ zU = zV := by
    change Equiv.swap (e zU) zV (e zU) = zV
    exact Equiv.swap_apply_left (e zU) zV
  exact ⟨{ φ with
    map_mul' := fun x y ↦ by
      change φ (x * y) = φ x * φ y
      rw [hzU x y, hzV (φ x) (φ y), hφz] }⟩

/-- Every null semigroup `S` (finite or countable) satisfies `sdpType S ≤ Cardinal.aleph0`. -/
theorem IsNullSemigroup.sdpType_le_aleph0 {S : Type u} [Semigroup S] (hS : IsNullSemigroup S) :
    sdpType S ≤ Cardinal.aleph0 := by
  obtain ⟨z, _⟩ := isNullSemigroup_iff.mp hS
  have hPi : IsNullSemigroup (ℕ → S) := IsNullSemigroup.pi fun _ ↦ hS
  let tag : SubdirectIsoClass S → ℕ∞ := fun c ↦
    @ENat.card (Quotient.out c).1
  have hInj : Function.Injective tag := fun c₁ c₂ hc ↦ by
    let T₁ := Quotient.out c₁
    let T₂ := Quotient.out c₂
    have hne₁ : (T₁.1 : Set (ℕ → S)).Nonempty :=
      let ⟨f, hf, _⟩ := T₁.2.1 0 z; ⟨f, hf⟩
    have hne₂ : (T₂.1 : Set (ℕ → S)).Nonempty :=
      let ⟨f, hf, _⟩ := T₂.2.1 0 z; ⟨f, hf⟩
    have hN₁ : IsNullSemigroup T₁.1 := IsNullSemigroup.subsemigroup hPi hne₁
    have hN₂ : IsNullSemigroup T₂.1 := IsNullSemigroup.subsemigroup hPi hne₂
    have hC₁ : Countable T₁.1 := T₁.2.2
    have hC₂ : Countable T₂.1 := T₂.2.2
    have hEqv : Nonempty (T₁.1 ≃ T₂.1) := nonempty_equiv_of_enat_card_eq hc
    have hIso : Nonempty (T₁.1 ≃* T₂.1) :=
      IsNullSemigroup.nonempty_mulEquiv_of_nonempty_equiv hN₁ hN₂ hEqv
    calc c₁ = SubdirectIsoClass.mk T₁ := (Quotient.out_eq c₁).symm
      _ = SubdirectIsoClass.mk T₂ := SubdirectIsoClass.mk_eq_iff.mpr hIso
      _ = c₂ := Quotient.out_eq c₂
  have hle := Cardinal.lift_mk_le'.mpr ⟨⟨tag, hInj⟩⟩
  have hENat : Cardinal.mk ℕ∞ ≤ Cardinal.aleph0.{0} := Cardinal.mk_le_aleph0
  calc sdpType S = Cardinal.lift.{0} (Cardinal.mk (SubdirectIsoClass S)) := by
        rw [sdpType_def, Cardinal.lift_uzero]
    _ ≤ Cardinal.lift.{u} (Cardinal.mk ℕ∞) := hle
    _ ≤ Cardinal.lift.{u} Cardinal.aleph0.{0} := Cardinal.lift_le.mpr hENat
    _ = Cardinal.aleph0.{u} := Cardinal.lift_aleph0

/-- Every finite nontrivial null semigroup has `sdpType S = Cardinal.aleph0`. -/
theorem sdpType_eq_aleph0_of_isNullSemigroup {S : Type u} [Semigroup S] [Finite S] [Nontrivial S]
    (hS : IsNullSemigroup S) : sdpType S = Cardinal.aleph0 :=
  le_antisymm (IsNullSemigroup.sdpType_le_aleph0 hS) aleph0_le_sdpType

/-- Any bijection between two left-zero semigroups is a multiplicative isomorphism. -/
def IsLeftZeroSemigroup.mulEquivOfEquiv {L₁ L₂ : Type*} [Semigroup L₁] [Semigroup L₂]
    (h₁ : IsLeftZeroSemigroup L₁) (h₂ : IsLeftZeroSemigroup L₂) (e : L₁ ≃ L₂) : L₁ ≃* L₂ :=
  { e with
    map_mul' := fun x y ↦ by
      change e (x * y) = e x * e y
      rw [(isLeftZeroSemigroup_iff.mp h₁) x y, (isLeftZeroSemigroup_iff.mp h₂) (e x) (e y)] }

@[simp, grind =] theorem IsLeftZeroSemigroup.mulEquivOfEquiv_apply {L₁ L₂ : Type*}
    [Semigroup L₁] [Semigroup L₂] (h₁ : IsLeftZeroSemigroup L₁) (h₂ : IsLeftZeroSemigroup L₂)
    (e : L₁ ≃ L₂) (x : L₁) : (IsLeftZeroSemigroup.mulEquivOfEquiv h₁ h₂ e) x = e x := by rfl

/-- Any bijection between two right-zero semigroups is a multiplicative isomorphism. -/
def IsRightZeroSemigroup.mulEquivOfEquiv {R₁ R₂ : Type*} [Semigroup R₁] [Semigroup R₂]
    (h₁ : IsRightZeroSemigroup R₁) (h₂ : IsRightZeroSemigroup R₂) (e : R₁ ≃ R₂) : R₁ ≃* R₂ :=
  { e with
    map_mul' := fun x y ↦ by
      change e (x * y) = e x * e y
      rw [(isRightZeroSemigroup_iff.mp h₁) x y, (isRightZeroSemigroup_iff.mp h₂) (e x) (e y)] }

@[simp, grind =] theorem IsRightZeroSemigroup.mulEquivOfEquiv_apply {R₁ R₂ : Type*}
    [Semigroup R₁] [Semigroup R₂] (h₁ : IsRightZeroSemigroup R₁) (h₂ : IsRightZeroSemigroup R₂)
    (e : R₁ ≃ R₂) (x : R₁) : (IsRightZeroSemigroup.mulEquivOfEquiv h₁ h₂ e) x = e x := by rfl

/-- Two rectangular bands `U, V` with equinumerous `leftMulSubsemigroup` and
`rightMulSubsemigroup` factors are multiplicatively isomorphic. -/
theorem IsRectangularBand.nonempty_mulEquiv_of_equiv {U : Type*} {V : Type*}
    [Semigroup U] [Semigroup V] (hU : IsRectangularBand U) (hV : IsRectangularBand V)
    (eU : U) (eV : V)
    (hL : Nonempty (leftMulSubsemigroup eU ≃ leftMulSubsemigroup eV))
    (hR : Nonempty (rightMulSubsemigroup eU ≃ rightMulSubsemigroup eV)) :
    Nonempty (U ≃* V) := by
  obtain ⟨eL⟩ := hL
  obtain ⟨eR⟩ := hR
  let mL : leftMulSubsemigroup eU ≃* leftMulSubsemigroup eV :=
    IsLeftZeroSemigroup.mulEquivOfEquiv
      (hU.isLeftZeroSemigroup_leftMulSubsemigroup eU)
      (hV.isLeftZeroSemigroup_leftMulSubsemigroup eV) eL
  let mR : rightMulSubsemigroup eU ≃* rightMulSubsemigroup eV :=
    IsRightZeroSemigroup.mulEquivOfEquiv
      (hU.isRightZeroSemigroup_rightMulSubsemigroup eU)
      (hV.isRightZeroSemigroup_rightMulSubsemigroup eV) eR
  let mProd : leftMulSubsemigroup eU × rightMulSubsemigroup eU ≃*
      leftMulSubsemigroup eV × rightMulSubsemigroup eV :=
    { Equiv.prodCongr mL.toEquiv mR.toEquiv with
      map_mul' := fun p q ↦ Prod.ext (map_mul mL p.1 q.1) (map_mul mR p.2 q.2) }
  exact ⟨(hU.mulEquivProd eU).trans (mProd.trans (hV.mulEquivProd eV).symm)⟩

/-- Two rectangular bands `U, V : Type u` whose `leftMulSubsemigroup` and `rightMulSubsemigroup`
factors have equal cardinalities are multiplicatively isomorphic. -/
theorem IsRectangularBand.nonempty_mulEquiv_of_card_eq {U V : Type u} [Semigroup U] [Semigroup V]
    (hU : IsRectangularBand U) (hV : IsRectangularBand V) (eU : U) (eV : V)
    (hL : Cardinal.mk (leftMulSubsemigroup eU) = Cardinal.mk (leftMulSubsemigroup eV))
    (hR : Cardinal.mk (rightMulSubsemigroup eU) = Cardinal.mk (rightMulSubsemigroup eV)) :
    Nonempty (U ≃* V) :=
  IsRectangularBand.nonempty_mulEquiv_of_equiv hU hV eU eV (Cardinal.eq.mp hL) (Cardinal.eq.mp hR)

/-- Every subsemigroup of a rectangular band is a rectangular band. -/
theorem IsRectangularBand.subsemigroup {S : Type*} [Semigroup S] (hS : IsRectangularBand S)
    (T : Subsemigroup S) : IsRectangularBand T :=
  isRectangularBand_iff.mpr fun x y ↦ Subtype.ext ((isRectangularBand_iff.mp hS) x.1 y.1)

/-- Arbitrary direct products of rectangular bands are rectangular bands. -/
theorem IsRectangularBand.pi {ι : Type*} {S : ι → Type*} [∀ i, Semigroup (S i)]
    (hS : ∀ i, IsRectangularBand (S i)) : IsRectangularBand (∀ i, S i) :=
  isRectangularBand_iff.mpr fun f g ↦ funext fun i ↦ (isRectangularBand_iff.mp (hS i)) (f i) (g i)

/-- Every rectangular band `S` satisfies `sdpType S ≤ Cardinal.aleph0`. -/
theorem IsRectangularBand.sdpType_le_aleph0 {S : Type u} [Semigroup S] (hS : IsRectangularBand S) :
    sdpType S ≤ Cardinal.aleph0 := by
  rcases isEmpty_or_nonempty S with _ | hNe
  · rw [sdpType_eq_one_of_subsingleton]
    exact Cardinal.one_le_aleph0
  · obtain ⟨s₀⟩ := hNe
    have hPi : IsRectangularBand (ℕ → S) := IsRectangularBand.pi fun _ ↦ hS
    let rep : SubdirectIsoClass S → SubdirectPowerNat S := Quotient.out
    let base : ∀ c : SubdirectIsoClass S, (rep c).1 := fun c ↦
      ⟨Classical.choose ((rep c).2.1 0 s₀), (Classical.choose_spec ((rep c).2.1 0 s₀)).1⟩
    let tag : SubdirectIsoClass S → ℕ∞ × ℕ∞ := fun c ↦
      (ENat.card (leftMulSubsemigroup (base c)), ENat.card (rightMulSubsemigroup (base c)))
    have hInj : Function.Injective tag := fun c₁ c₂ hc ↦ by
      have hL_eq : ENat.card (leftMulSubsemigroup (base c₁)) =
          ENat.card (leftMulSubsemigroup (base c₂)) := congrArg Prod.fst hc
      have hR_eq : ENat.card (rightMulSubsemigroup (base c₁)) =
          ENat.card (rightMulSubsemigroup (base c₂)) := congrArg Prod.snd hc
      have hC₁ : Countable (rep c₁).1 := (rep c₁).2.2
      have hC₂ : Countable (rep c₂).1 := (rep c₂).2.2
      have hL : Nonempty (leftMulSubsemigroup (base c₁) ≃ leftMulSubsemigroup (base c₂)) :=
        nonempty_equiv_of_enat_card_eq hL_eq
      have hR : Nonempty (rightMulSubsemigroup (base c₁) ≃ rightMulSubsemigroup (base c₂)) :=
        nonempty_equiv_of_enat_card_eq hR_eq
      have hIso : Nonempty ((rep c₁).1 ≃* (rep c₂).1) :=
        IsRectangularBand.nonempty_mulEquiv_of_equiv
          (IsRectangularBand.subsemigroup hPi (rep c₁).1)
          (IsRectangularBand.subsemigroup hPi (rep c₂).1) (base c₁) (base c₂) hL hR
      calc c₁ = SubdirectIsoClass.mk (rep c₁) := (Quotient.out_eq c₁).symm
        _ = SubdirectIsoClass.mk (rep c₂) := SubdirectIsoClass.mk_eq_iff.mpr hIso
        _ = c₂ := Quotient.out_eq c₂
    have hle := Cardinal.lift_mk_le'.mpr ⟨⟨tag, hInj⟩⟩
    have hProd : Cardinal.mk (ℕ∞ × ℕ∞) ≤ Cardinal.aleph0.{0} := Cardinal.mk_le_aleph0
    calc sdpType S = Cardinal.lift.{0} (Cardinal.mk (SubdirectIsoClass S)) := by
          rw [sdpType_def, Cardinal.lift_uzero]
      _ ≤ Cardinal.lift.{u} (Cardinal.mk (ℕ∞ × ℕ∞)) := hle
      _ ≤ Cardinal.lift.{u} Cardinal.aleph0.{0} := Cardinal.lift_le.mpr hProd
      _ = Cardinal.aleph0.{u} := Cardinal.lift_aleph0

/-- Every finite nontrivial rectangular band has `sdpType S = Cardinal.aleph0`. -/
theorem sdpType_eq_aleph0_of_isRectangularBand {S : Type u} [Semigroup S] [Finite S]
    [Nontrivial S] (hS : IsRectangularBand S) : sdpType S = Cardinal.aleph0 :=
  le_antisymm (IsRectangularBand.sdpType_le_aleph0 hS) aleph0_le_sdpType

end NullAndRectangularBand

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Examples -/

section ConcreteExamples

/-- Concrete `[Nontrivial]` finite null semigroup evaluation:
`sdpType (FinMonogenic 2 1) = Cardinal.aleph0`. -/
theorem sdpType_finMonogenic_two_one : sdpType (FinMonogenic 2 1) = Cardinal.aleph0 := by
  have := nontrivial_finMonogenic_two_one
  exact sdpType_eq_aleph0_of_isNullSemigroup isNullSemigroup_finMonogenic_two_one

/-- Concrete `[Nontrivial]` finite left-zero rectangular band evaluation:
`sdpType (LeftZeroSemigroup Bool) = Cardinal.aleph0`. -/
theorem sdpType_leftZeroSemigroup_bool : sdpType (LeftZeroSemigroup Bool) = Cardinal.aleph0 :=
  sdpType_eq_aleph0_of_isRectangularBand
    (LeftZeroSemigroup.isLeftZeroSemigroup Bool).isRectangularBand

/-- Concrete `[Nontrivial]` non-left-zero, non-right-zero finite rectangular band evaluation:
`sdpType (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) = Cardinal.aleph0`. -/
theorem sdpType_prod_leftZero_rightZero_bool :
    sdpType (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) = Cardinal.aleph0 :=
  sdpType_eq_aleph0_of_isRectangularBand
    (isRectangularBand_prod (LeftZeroSemigroup.isLeftZeroSemigroup Bool)
      (RightZeroSemigroup.isRightZeroSemigroup Bool))

/-- Concrete `[Nontrivial]` diagonal subdirect power example on `FinMonogenic 2 1`:
`diagSubsemigroup ℕ (FinMonogenic 2 1)` is a countable subdirect power isomorphic to
`FinMonogenic 2 1`. -/
example :
    IsSubdirectPower (diagSubsemigroup ℕ (FinMonogenic 2 1)) ∧
      Countable (diagSubsemigroup ℕ (FinMonogenic 2 1)) ∧
      Nonempty (FinMonogenic 2 1 ≃* diagSubsemigroup ℕ (FinMonogenic 2 1)) :=
  ⟨isSubdirectPower_diagSubsemigroup ℕ (FinMonogenic 2 1),
    countable_diagSubsemigroup ℕ (FinMonogenic 2 1),
    ⟨diagMulEquiv ℕ (FinMonogenic 2 1)⟩⟩

/-- Sharpness of `[Nontrivial S]`: the one-element null semigroup and rectangular band
`FinMonogenic 1 1` satisfies `sdpType (FinMonogenic 1 1) = 1`, showing `[Nontrivial S]` cannot be
dropped from `sdpType_eq_aleph0_of_isNullSemigroup` or `sdpType_eq_aleph0_of_isRectangularBand`. -/
theorem sdpType_finMonogenic_one_one : sdpType (FinMonogenic 1 1) = 1 := by
  have hSub : Subsingleton (FinMonogenic 1 1) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_finMonogenic]; decide)
  exact sdpType_eq_one_of_subsingleton

/-- Negative example: the empty subsemigroup `⊥ : Subsemigroup (ℕ → FinMonogenic 2 1)` is not a
subdirect power. -/
theorem not_isSubdirectPower_bot_finMonogenic_two_one :
    ¬ IsSubdirectPower (⊥ : Subsemigroup (ℕ → FinMonogenic 2 1)) := fun h ↦ by
  obtain ⟨_, hf, _⟩ := h 0 FinMonogenic.gen
  exact Subsemigroup.notMem_bot hf

end ConcreteExamples

end PaperLib.Semigroup
