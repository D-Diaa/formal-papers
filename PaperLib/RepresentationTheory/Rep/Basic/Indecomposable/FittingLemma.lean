/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Indecomposable Modules, Fitting's Decomposition, and Local Endomorphism Rings

This module develops the foundational theory of indecomposable modules, Fitting's decomposition of
endomorphisms of finite-length modules, and Fitting's lemma yielding local endomorphism rings.

## Main declarations

* `PaperLib.Module.Indecomp.IsIndecomposableModule`: universe-polymorphic predicate for an
  indecomposable module, unified with the canonical `TauCeti.IsIndecomposableModule`.
* `PaperLib.Module.Indecomp.isIndecomposableModule_iff_sup_inf`: internal direct-sum
  characterization via `P ⊔ Q = ⊤` and `P ⊓ Q = ⊥`.
* `PaperLib.Module.Indecomp.isIndecomposable_iff_no_nontrivial_idempotent`: characterization of
  indecomposability by absence of nontrivial idempotents in `Module.End R M`.
* `PaperLib.Module.Indecomp.isIndecomposable_of_isSimpleModule`: every simple module is
  indecomposable.
* `PaperLib.Module.Indecomp.fitting_decomposition`: for any endomorphism `f` of a Noetherian and
  Artinian module `M`, there exists `n : ℕ` with `M = ker(f^n) ⊕ im(f^n)` such that `f`
  restricts to a nilpotent endomorphism on `ker(f^n)` and an automorphism on `im(f^n)`.
* `PaperLib.Module.Indecomp.fitting_decomposition_uniqueness`: uniqueness of any `f`-invariant
  splitting into a nilpotent part and an invertible part.
* `PaperLib.Module.Indecomp.fitting_lemma_isNilpotent_or_bijective`: Fitting's lemma for
  indecomposable finite-length modules.
* `PaperLib.Module.Indecomp.isLocalRing_end_of_finiteLength_indecomp`: the endomorphism ring of
  a finite-length indecomposable module is local.
* `PaperLib.Module.Indecomp.isIndecomposable_iff_isLocalRing_end_of_finiteLength`: equivalence
  between indecomposability and locality of `Module.End R M` under finite length.
-/

public section

namespace PaperLib.Module.Indecomp

universe u v w

/-! ### Indecomposable modules over semirings -/

section Semiring

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A module `M` over a semiring `R` is **indecomposable** if it is nontrivial and admits no
nontrivial internal direct-sum decomposition `P ⊔ Q = ⊤`, `P ⊓ Q = ⊥`.

Defined as an abbreviation for the canonical `TauCeti.IsIndecomposableModule` predicate so that
all representation-theoretic and ring-theoretic APIs share a single definitionally identical
notion. -/
abbrev IsIndecomposableModule : Prop :=
  TauCeti.IsIndecomposableModule R M

variable {R M}

/-- Characterization of indecomposability in terms of complementary submodules `IsCompl P Q`. -/
theorem isIndecomposableModule_iff_isCompl :
    IsIndecomposableModule R M ↔
      Nontrivial M ∧ ∀ P Q : Submodule R M, IsCompl P Q → P = ⊥ ∨ Q = ⊥ :=
  TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl

/-- Characterization of indecomposability in terms of internal direct-sum equations
`P ⊔ Q = ⊤` and `P ⊓ Q = ⊥`. -/
theorem isIndecomposableModule_iff_sup_inf :
    IsIndecomposableModule R M ↔
      Nontrivial M ∧ ∀ P Q : Submodule R M, P ⊔ Q = ⊤ → P ⊓ Q = ⊥ → P = ⊥ ∨ Q = ⊥ := by
  rw [isIndecomposableModule_iff_isCompl]
  refine and_congr_right fun _ ↦ ⟨fun h P Q hsup hinf ↦ ?_, fun h P Q hPQ ↦ ?_⟩
  · exact h P Q ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  · exact h P Q hPQ.sup_eq_top hPQ.inf_eq_bot

/-- Indecomposability is invariant under linear equivalences. -/
theorem isIndecomposableModule_congr {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsIndecomposableModule R M ↔ IsIndecomposableModule R N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- A subsingleton (zero) module is never indecomposable. -/
theorem not_isIndecomposableModule_of_subsingleton [Subsingleton M] :
    ¬ IsIndecomposableModule R M := fun h ↦
  let _ := h.nontrivial
  false_of_nontrivial_of_subsingleton M

/-- The direct product of two nontrivial modules is never indecomposable. -/
theorem not_isIndecomposableModule_prod {N : Type w} [AddCommMonoid N] [Module R N]
    [Nontrivial M] [Nontrivial N] :
    ¬ IsIndecomposableModule R (M × N) := by
  intro h
  have hcompl : IsCompl (LinearMap.range (LinearMap.inl R M N))
      (LinearMap.range (LinearMap.inr R M N)) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      have hx : x = 0 := (Prod.ext_iff.mp hn).1.symm
      have hy : y = 0 := (Prod.ext_iff.mp hm).2.symm
      exact Prod.ext hx hy
    · rw [Submodule.eq_top_iff']
      rintro ⟨x, y⟩
      rw [Submodule.mem_sup]
      exact ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩
  rcases h.eq_bot_or_eq_bot hcompl with hM | hN
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have hmem : (x, (0 : N)) ∈ LinearMap.range (LinearMap.inl R M N) := ⟨x, rfl⟩
    rw [hM, Submodule.mem_bot] at hmem
    exact hx (Prod.ext_iff.mp hmem).1
  · obtain ⟨y, hy⟩ := exists_ne (0 : N)
    have hmem : ((0 : M), y) ∈ LinearMap.range (LinearMap.inr R M N) := ⟨y, rfl⟩
    rw [hN, Submodule.mem_bot] at hmem
    exact hy (Prod.ext_iff.mp hmem).2

variable (R) in
/-- Every local semiring is indecomposable as a left module over itself. -/
theorem isIndecomposable_self_of_isLocalRing [IsLocalRing R] :
    IsIndecomposableModule R R :=
  TauCeti.isIndecomposableModule_self R

end Semiring

/-! ### Idempotent characterization and simple modules -/

section RingBasic

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- A module `M` over a ring `R` is indecomposable if and only if it is nontrivial and its
endomorphism ring `Module.End R M` has no nontrivial idempotents (every idempotent equals `0`
or `1`). -/
theorem isIndecomposable_iff_no_nontrivial_idempotent :
    IsIndecomposableModule R M ↔
      Nontrivial M ∧ ∀ e : Module.End R M, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem

/-- Every simple module is indecomposable. -/
theorem isIndecomposable_of_isSimpleModule [IsSimpleModule R M] :
    IsIndecomposableModule R M :=
  TauCeti.IsSimpleModule.isIndecomposableModule

/-- An indecomposable semisimple module is simple. -/
theorem isSimpleModule_of_isSemisimple_isIndecomposable [IsSemisimpleModule R M]
    (h : IsIndecomposableModule R M) : IsSimpleModule R M :=
  h.isSimpleModule

/-- For a semisimple module, indecomposability is equivalent to simplicity. -/
theorem isIndecomposable_iff_isSimple_of_isSemisimple [IsSemisimpleModule R M] :
    IsIndecomposableModule R M ↔ IsSimpleModule R M :=
  ⟨isSimpleModule_of_isSemisimple_isIndecomposable,
    fun h ↦ let _ := h; isIndecomposable_of_isSimpleModule⟩

/-- A module whose endomorphism ring is local is indecomposable (without any finiteness
assumption). -/
theorem isIndecomposable_of_isLocalRing_end [IsLocalRing (Module.End R M)] :
    IsIndecomposableModule R M :=
  TauCeti.isIndecomposableModule_of_isLocalRing_end

end RingBasic

/-! ### Fitting's decomposition of endomorphisms -/

section FittingDecomposition

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Every endomorphism `f` preserves the kernel of any iterate `f ^ n`. -/
theorem mapsTo_ker_pow (f : Module.End R M) (n : ℕ) :
    ∀ x ∈ LinearMap.ker (f ^ n), f x ∈ LinearMap.ker (f ^ n) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hcomm : (f ^ n) (f x) = f ((f ^ n) x) := by
    change (f ^ n * f) x = (f * f ^ n) x
    rw [pow_mul_comm']
  rw [hcomm, hx, map_zero]

/-- Every endomorphism `f` preserves the image of any iterate `f ^ n`. -/
theorem mapsTo_range_pow (f : Module.End R M) (n : ℕ) :
    ∀ x ∈ LinearMap.range (f ^ n), f x ∈ LinearMap.range (f ^ n) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨f y, ?_⟩
  change (f ^ n * f) y = (f * f ^ n) y
  rw [pow_mul_comm']

private theorem restrict_pow_apply {p : Submodule R M} {f : Module.End R M}
    (hp : ∀ x ∈ p, f x ∈ p) (k : ℕ) (x : p) :
    (((f.restrict hp) ^ k) x : M) = (f ^ k) (x : M) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, ih]

/-- The restriction of `f` to `ker (f ^ n)` is nilpotent (its `n`-th power vanishes). -/
theorem isNilpotent_restrict_ker_pow (f : Module.End R M) (n : ℕ) :
    IsNilpotent (f.restrict (mapsTo_ker_pow f n)) := by
  refine ⟨n, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  rw [restrict_pow_apply]
  exact LinearMap.mem_ker.mp x.2

/-- If `ker (f ^ (n + 1)) = ker (f ^ n)`, then `f` restricts to an injective map on
`range (f ^ n)`. -/
theorem injective_restrict_range_pow_of_ker_eq (f : Module.End R M) {n : ℕ}
    (hker : LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n)) :
    Function.Injective (f.restrict (mapsTo_range_pow f n)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨_, y, rfl⟩ hfy
  apply Subtype.ext
  have hmem : y ∈ LinearMap.ker (f ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp]
    exact congrArg Subtype.val hfy
  rw [hker, LinearMap.mem_ker] at hmem
  exact hmem

/-- If `range (f ^ (n + 1)) = range (f ^ n)`, then `f` restricts to a surjective map on
`range (f ^ n)`. -/
theorem surjective_restrict_range_pow_of_range_eq (f : Module.End R M) {n : ℕ}
    (hrange : LinearMap.range (f ^ (n + 1)) = LinearMap.range (f ^ n)) :
    Function.Surjective (f.restrict (mapsTo_range_pow f n)) := by
  rintro ⟨x, hx⟩
  rw [← hrange] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨⟨(f ^ n) y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
  change f ((f ^ n) y) = (f ^ (n + 1)) y
  rw [pow_succ', mul_apply_eq_comp]

/-- **Eventually stable Fitting decomposition**: for any endomorphism `f` of a module that is
both Noetherian and Artinian, for all sufficiently large `n`, `M = ker (f ^ n) ⊕ range (f ^ n)`
with `f` nilpotent on `ker (f ^ n)` and bijective on `range (f ^ n)`. -/
theorem fitting_decomposition_eventually [IsNoetherian R M] [IsArtinian R M]
    (f : Module.End R M) :
    ∀ᶠ n in Filter.atTop,
      IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) ∧
      IsNilpotent (f.restrict (mapsTo_ker_pow f n)) ∧
      Function.Bijective (f.restrict (mapsTo_range_pow f n)) := by
  have hker : ∀ᶠ n in Filter.atTop, LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n) := by
    filter_upwards [f.eventually_iSup_ker_pow_eq,
      (Filter.tendsto_add_atTop_nat 1).eventually f.eventually_iSup_ker_pow_eq] with n hn hn1
    exact hn1.symm.trans hn
  have hrange : ∀ᶠ n in Filter.atTop,
      LinearMap.range (f ^ (n + 1)) = LinearMap.range (f ^ n) := by
    filter_upwards [f.eventually_iInf_range_pow_eq,
      (Filter.tendsto_add_atTop_nat 1).eventually f.eventually_iInf_range_pow_eq] with n hn hn1
    exact hn1.symm.trans hn
  filter_upwards [f.eventually_isCompl_ker_pow_range_pow, hker, hrange] with n hcompl hk hr
  exact ⟨hcompl, isNilpotent_restrict_ker_pow f n,
    injective_restrict_range_pow_of_ker_eq f hk,
    surjective_restrict_range_pow_of_range_eq f hr⟩

/-- **Fitting's decomposition theorem**: for any endomorphism `f` of a module that is both
Noetherian and Artinian, there exists an exponent `n : ℕ` such that
`M = ker (f ^ n) ⊕ range (f ^ n)` internally, `f` restricts to a nilpotent endomorphism on
`ker (f ^ n)`, and `f` restricts to an automorphism (bijective endomorphism) on `range (f ^ n)`. -/
theorem fitting_decomposition [IsNoetherian R M] [IsArtinian R M] (f : Module.End R M) :
    ∃ n : ℕ,
      IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) ∧
      IsNilpotent (f.restrict (mapsTo_ker_pow f n)) ∧
      Function.Bijective (f.restrict (mapsTo_range_pow f n)) :=
  (fitting_decomposition_eventually f).exists

/-- **Fitting's decomposition theorem** stated directly with `IsFiniteLength R M`. -/
theorem fitting_decomposition_of_isFiniteLength (hM : IsFiniteLength R M)
    (f : Module.End R M) :
    ∃ n : ℕ,
      IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) ∧
      IsNilpotent (f.restrict (mapsTo_ker_pow f n)) ∧
      Function.Bijective (f.restrict (mapsTo_range_pow f n)) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  exact fitting_decomposition f

/-- **Uniqueness of the Fitting decomposition**: if `M = P ⊕ Q` is any `f`-invariant internal
direct-sum decomposition such that `f` restricts to a nilpotent endomorphism on `P` and to a
bijective endomorphism on `Q`, then `P = ⨆ n, ker (f ^ n)` and `Q = ⨅ n, range (f ^ n)`.

No Noetherian or Artinian hypothesis is needed for uniqueness. -/
theorem fitting_decomposition_uniqueness (f : Module.End R M) {P Q : Submodule R M}
    (hPQ : IsCompl P Q) (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q)
    (hnil : IsNilpotent (f.restrict hP)) (hbij : Function.Bijective (f.restrict hQ)) :
    P = (⨆ n, LinearMap.ker (f ^ n)) ∧ Q = (⨅ n, LinearMap.range (f ^ n)) := by
  obtain ⟨k, hk⟩ := hnil
  have hPk : ∀ x ∈ P, (f ^ k) x = 0 := by
    intro x hx
    have h0 : (((f.restrict hP) ^ k) ⟨x, hx⟩ : M) = 0 := by
      rw [hk, LinearMap.zero_apply, Submodule.coe_zero]
    rwa [restrict_pow_apply] at h0
  have hQpow_bij : ∀ m : ℕ, Function.Bijective ((f.restrict hQ) ^ m) := by
    intro m
    induction m with
    | zero => exact Function.bijective_id
    | succ m ih =>
      rw [pow_succ']
      exact hbij.comp ih
  constructor
  · apply le_antisymm
    · intro x hx
      exact Submodule.mem_iSup_of_mem k (LinearMap.mem_ker.mpr (hPk x hx))
    · refine iSup_le fun n x hx ↦ ?_
      have hsup : x ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; trivial
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hsup
      let m := max n k
      have hfm_x : (f ^ m) (p + q) = 0 := by
        have hle : n ≤ m := le_max_left n k
        rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp,
          LinearMap.mem_ker.mp hx, map_zero]
      have hfm_p : (f ^ m) p = 0 := by
        have hle : k ≤ m := le_max_right n k
        rw [← Nat.sub_add_cancel hle, pow_add, mul_apply_eq_comp, hPk p hp, map_zero]
      have hfm_q : (f ^ m) q = 0 := by
        rw [map_add, hfm_p, zero_add] at hfm_x
        exact hfm_x
      have hq0 : (⟨q, hq⟩ : Q) = 0 := (hQpow_bij m).1 <| Subtype.ext <| by
        rw [restrict_pow_apply, hfm_q, map_zero, Submodule.coe_zero]
      have hqval : q = 0 := congrArg Subtype.val hq0
      simpa [hqval] using hp
  · apply le_antisymm
    · refine le_iInf fun n y hy ↦ ?_
      obtain ⟨z, hz⟩ := (hQpow_bij n).2 ⟨y, hy⟩
      refine ⟨(z : M), ?_⟩
      have hval := congrArg Subtype.val hz
      rwa [restrict_pow_apply] at hval
    · intro x hx
      have hxk : x ∈ LinearMap.range (f ^ k) :=
        iInf_le (fun n ↦ LinearMap.range (f ^ n)) k hx
      obtain ⟨z, rfl⟩ := hxk
      have hsup : z ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; trivial
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hsup
      rw [map_add, hPk p hp, zero_add]
      have hmem : (((f.restrict hQ) ^ k) ⟨q, hq⟩ : M) ∈ Q := (((f.restrict hQ) ^ k) ⟨q, hq⟩).2
      rwa [restrict_pow_apply] at hmem

end FittingDecomposition

/-! ### Fitting's lemma and local endomorphism rings -/

section FittingLemma

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Fitting's lemma**: every endomorphism of an indecomposable module that is both Noetherian
and Artinian is either nilpotent or bijective. -/
theorem fitting_lemma_isNilpotent_or_bijective [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposableModule R M) (f : Module.End R M) :
    IsNilpotent f ∨ Function.Bijective f :=
  hind.isNilpotent_or_bijective f

/-- **Fitting's lemma** (unit form): every endomorphism of an indecomposable module that is both
Noetherian and Artinian is either nilpotent or a unit of `Module.End R M`. -/
theorem fitting_lemma_isNilpotent_or_isUnit [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposableModule R M) (f : Module.End R M) :
    IsNilpotent f ∨ IsUnit f :=
  hind.isNilpotent_or_isUnit f

/-- On an indecomposable Noetherian and Artinian module, the non-units of `Module.End R M` are
precisely the nilpotent endomorphisms. -/
theorem fitting_lemma_isNilpotent_iff_not_isUnit [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposableModule R M) (f : Module.End R M) :
    IsNilpotent f ↔ ¬ IsUnit f :=
  hind.isNilpotent_iff_not_isUnit f

/-- The endomorphism ring of a finite-length indecomposable module is a local ring. -/
theorem isLocalRing_end_of_finiteLength_indecomp (hM : IsFiniteLength R M)
    (hind : IsIndecomposableModule R M) : IsLocalRing (Module.End R M) :=
  TauCeti.isLocalRing_end_of_isIndecomposable hM hind

/-- The endomorphism ring of a Noetherian and Artinian indecomposable module is a local ring. -/
theorem isLocalRing_end_of_isNoetherian_isArtinian [IsNoetherian R M] [IsArtinian R M]
    (hind : IsIndecomposableModule R M) : IsLocalRing (Module.End R M) :=
  isLocalRing_end_of_finiteLength_indecomp
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hind

/-- For a module of finite length, indecomposability is equivalent to having a local endomorphism
ring. -/
theorem isIndecomposable_iff_isLocalRing_end_of_finiteLength (hM : IsFiniteLength R M) :
    IsIndecomposableModule R M ↔ IsLocalRing (Module.End R M) :=
  TauCeti.isIndecomposableModule_iff_isLocalRing_end hM

end FittingLemma

/-! ### Non-vacuity and sharpness examples -/

section Examples

/-- The rational numbers `ℚ` form an indecomposable `ℚ`-module. -/
theorem isIndecomposable_rat : IsIndecomposableModule ℚ ℚ :=
  isIndecomposable_self_of_isLocalRing ℚ

/-- The product `ℚ × ℚ` is not indecomposable as a `ℚ`-module. -/
theorem not_isIndecomposable_rat_prod : ¬ IsIndecomposableModule ℚ (ℚ × ℚ) :=
  not_isIndecomposableModule_prod

/-- The ring `ZMod 4` is a local ring (its non-units are `0` and `2`, which are nilpotent). -/
private theorem isLocalRing_zmod_four : IsLocalRing (ZMod 4) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a
  · right; exact isUnit_one
  · left; exact isUnit_one
  · right; exact ⟨⟨3, 3, by decide, by decide⟩, by rfl⟩
  · left; exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

/-- `ZMod 4` is an indecomposable module over itself (providing a finite-length indecomposable
non-simple witness). -/
theorem isIndecomposable_zmod_four : IsIndecomposableModule (ZMod 4) (ZMod 4) :=
  let _ := isLocalRing_zmod_four
  isIndecomposable_self_of_isLocalRing (ZMod 4)

/-- `ZMod 4` is not simple as a module over itself, because `2 · ZMod 4` is a proper nonzero
submodule. -/
theorem not_isSimpleModule_zmod_four : ¬ IsSimpleModule (ZMod 4) (ZMod 4) := by
  intro h
  have hsub : Submodule.span (ZMod 4) {(2 : ZMod 4)} = ⊥ ∨
      Submodule.span (ZMod 4) {(2 : ZMod 4)} = ⊤ :=
    IsSimpleOrder.eq_bot_or_eq_top _
  rcases hsub with hbot | htop
  · have h2 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4) (ZMod 4)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton 2)
    rw [Submodule.mem_bot] at h2
    exact (by decide : (2 : ZMod 4) ≠ 0) h2
  · have h1 : (1 : ZMod 4) ∈ Submodule.span (ZMod 4) {(2 : ZMod 4)} := by
      rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h1
    obtain ⟨r, hr⟩ := h1
    fin_cases r <;> exact (by decide : _ ≠ (1 : ZMod 4)) hr

/-- The endomorphism ring `Module.End (ZMod 4) (ZMod 4)` is local (and not a division ring). -/
theorem isLocalRing_end_zmod_four : IsLocalRing (Module.End (ZMod 4) (ZMod 4)) := by
  have hfl : IsFiniteLength (ZMod 4) (ZMod 4) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  exact isLocalRing_end_of_finiteLength_indecomp hfl isIndecomposable_zmod_four

/-- The integers `ℤ` form an indecomposable `ℤ`-module. -/
theorem isIndecomposable_int : IsIndecomposableModule ℤ ℤ := by
  rw [isIndecomposable_iff_no_nontrivial_idempotent]
  refine ⟨inferInstance, fun e he ↦ ?_⟩
  have h1 : e 1 * e 1 = e 1 := by
    have h := DFunLike.congr_fun he 1
    simpa [mul_apply_eq_comp, map_zsmul, zsmul_eq_mul, mul_comm] using h
  have hfac : e 1 * (e 1 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1'
  · left
    apply LinearMap.ext_ring
    exact h0
  · right
    apply LinearMap.ext_ring
    exact sub_eq_zero.mp h1'

/-- Sharpness witness for Fitting's lemma: `ℤ` is indecomposable and Noetherian over `ℤ`, yet
`Module.End ℤ ℤ` is not local (neither `3` nor `1 - 3 = -2` is a unit in `ℤ`). -/
theorem not_isLocalRing_end_int : ¬ IsLocalRing (Module.End ℤ ℤ) := by
  intro hloc
  have hZ : IsLocalRing ℤ := by
    have hOp : IsLocalRing ℤᵐᵒᵖ :=
      .of_surjective' (RingEquiv.moduleEndSelf ℤ).symm.toRingHom
        (RingEquiv.moduleEndSelf ℤ).symm.surjective
    exact .of_surjective' (RingEquiv.opOp ℤ).symm.toRingHom
      (RingEquiv.opOp ℤ).symm.surjective
  have h3 : IsUnit (3 : ℤ) ∨ IsUnit (1 - (3 : ℤ)) :=
    IsLocalRing.isUnit_or_isUnit_one_sub_self 3
  rcases h3 with h | h
  · have := Int.isUnit_iff.mp h; omega
  · have := Int.isUnit_iff.mp h; omega

/-- Non-degenerate Fitting decomposition witness on `ℚ × ℚ`: for the endomorphism
`f (x, y) = (0, y)`, the exponent `n = 1` gives `ker f = ℚ × {0}` (nilpotent part) and
`range f = {0} × ℚ` (automorphism part), neither of which is trivial. -/
theorem fitting_decomposition_snd_example :
    let f : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
    IsCompl (LinearMap.ker (f ^ 1)) (LinearMap.range (f ^ 1)) ∧
    LinearMap.ker (f ^ 1) ≠ ⊥ ∧
    LinearMap.range (f ^ 1) ≠ ⊥ ∧
    IsNilpotent (f.restrict (mapsTo_ker_pow f 1)) ∧
    Function.Bijective (f.restrict (mapsTo_range_pow f 1)) := by
  intro f
  have hker : LinearMap.ker (f ^ 1) = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
    ext ⟨x, y⟩
    simp only [pow_one, LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
      LinearMap.snd_apply, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_eq_zero,
      true_and, f]
    constructor
    · intro hy; exact ⟨x, Prod.ext rfl hy.symm⟩
    · rintro ⟨a, ha⟩; exact (Prod.ext_iff.mp ha).2.symm
  have hrange : LinearMap.range (f ^ 1) = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := by
    ext ⟨x, y⟩
    simp only [pow_one, LinearMap.mem_range, LinearMap.inr_apply]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩; exact ⟨b, h⟩
    · rintro ⟨b, h⟩; exact ⟨(0, b), h⟩
  have hcompl : IsCompl (LinearMap.ker (f ^ 1)) (LinearMap.range (f ^ 1)) := by
    rw [hker, hrange, isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact Prod.ext (Prod.ext_iff.mp hb).1.symm (Prod.ext_iff.mp ha).2.symm
    · rw [Submodule.eq_top_iff']
      rintro ⟨x, y⟩
      rw [Submodule.mem_sup]
      exact ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by simp⟩
  have hker_ne : LinearMap.ker (f ^ 1) ≠ ⊥ := by
    intro h
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.ker (f ^ 1) := by
      rw [hker]; exact ⟨1, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (Prod.ext_iff.mp hmem).1
  have hrange_ne : LinearMap.range (f ^ 1) ≠ ⊥ := by
    intro h
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.range (f ^ 1) := by
      rw [hrange]; exact ⟨1, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (Prod.ext_iff.mp hmem).2
  have hff : f ^ 2 = f ^ 1 := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [f, pow_two]
  refine ⟨hcompl, hker_ne, hrange_ne, isNilpotent_restrict_ker_pow f 1,
    injective_restrict_range_pow_of_ker_eq f (by rw [hff]),
    surjective_restrict_range_pow_of_range_eq f (by rw [hff])⟩

end Examples

end PaperLib.Module.Indecomp
