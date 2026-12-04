module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Atoms
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.CentralIdempotent
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent
import TauCeti.RingTheory.Semisimple.Wedderburn.Uniqueness

/-!
# Semisimple Module Equivalences, Isotypic Idempotents, and Rieffel's Wedderburn–Artin Proof

This module develops the classical structure theory of associative unital semisimple rings in three
self-contained stages over standard Lean axioms, placing all declarations in canonical `Mathlib`
and domain namespaces (`IsSemisimpleRing`, `IsSimpleRing`, `Ideal`, `Ring`, `Matrix`, `ZMod`):

1. **Six-way equivalence for semisimple rings**: For a ring `R` in `Type u`, the following six
   conditions are proved equivalent in `IsSemisimpleRing.sixWay_tfae` (together with individual
   bidirectional equivalences and `IsSemisimpleRing.allModules_projInjSemisimple`):
   (1) the regular left module `R` is a sum of simple left ideals (`IsSemisimpleRing R`);
   (2) `R` is a finite internal direct sum of minimal left ideals;
   (3) every left `R`-module in `Type u` is semisimple;
   (4) every short exact sequence of left `R`-modules in `Type u` splits;
   (5) every left `R`-module in `Type u` is projective;
   (6) every left `R`-module in `Type u` is injective.

2. **Canonical isotypic blocks and unique central block idempotents**:
   Defining `Ring.IsCentralBlockIdempotent`, we prove
   `Ring.isCentralBlockIdempotent_iff_isAtom_twoSidedIdeal`,
   `Ring.isCentralBlockIdempotent_iff_mem_isotypicComponents`,
   `IsSemisimpleRing.isotypicComponents_centralBlockIdempotents`, and
   `Ring.centralBlockIdempotents_unique`: every semisimple ring decomposes canonically into finitely
   many minimal two-sided ideals—equivalently the isotypic components of `R`—cut out by a complete
   family of central block orthogonal idempotents `e : Fin r → R`, unique up to permutation of
   indices, yielding `R ≃+* ∀ i, (he.idem i).Corner` into simple semisimple corners.

3. **Rieffel's 1965 Morita-balanced proof of Artin–Wedderburn, uniqueness, and right–left
   symmetry**:
   For any simple ring `R` possessing a minimal left ideal `L`, we construct Rieffel's rank-one
   `R`-endomorphisms `Ideal.rieffelRightMul L r y : Module.End R L` (`x ↦ x * r * y`), establish the
   balance identity `∑ j, x j * r j = 1` (`IsSimpleRing.rieffel_exists_leftIdeal_rightMul_sum_one`),
   deduce simultaneously that `L` is finite-dimensional over the division ring `D = Module.End R L`
   (`IsSimpleRing.rieffel_finite_over_end`) and that left multiplication yields the
   double-centralizer isomorphism
   `IsSimpleRing.rieffelLeftMulEquivEndEnd : R ≃+* Module.End (Module.End R L) L`.
   From this we derive both simple Artinian
   (`IsSimpleRing.rieffel_simpleArtinian_matrixOverDivRing`) and full semisimple
   (`IsSemisimpleRing.rieffel_piMatrixOverDivRing`) Artin–Wedderburn theorems,
   block uniqueness (`Ring.wedderburnArtin_blocks_unique`), right–left symmetry
   (`IsSemisimpleRing.iff_mulOpposite`, minimal right ideals in `Submodule Rᵐᵒᵖ R`, and opposite
   matrix decompositions), and concrete positive and negative witnesses (`Matrix (Fin 2) (Fin 2) ℚ`,
   `Matrix (Fin 2) (Fin 2) ℚ × ℚ`, and `¬ IsSemisimpleRing (ZMod 4)`).

## Main declarations

- `IsSemisimpleRing.sixWay_tfae`
- `IsSemisimpleRing.allModules_projInjSemisimple`
- `Ring.IsCentralBlockIdempotent`, `Ring.isCentralBlockIdempotent_def`,
  `Ring.isCentralBlockIdempotent_iff`
- `Ring.isCentralBlockIdempotent_iff_isAtom_twoSidedIdeal`
- `Ring.isCentralBlockIdempotent_iff_mem_isotypicComponents`
- `IsSemisimpleRing.isotypicComponents_centralBlockIdempotents`
- `Ring.centralBlockIdempotents_unique`
- `Ideal.rieffelRightMul`, `Ideal.rieffelLeftMulHom`, `Ideal.rieffel_endEnd_eq_leftMul`
- `IsSimpleRing.rieffelLeftMulEquivEndEnd`
- `IsSimpleRing.rieffel_simpleArtinian_matrixOverDivRing`
- `IsSemisimpleRing.rieffel_piMatrixOverDivRing`
- `Ring.wedderburnArtin_blocks_unique`
- `IsSemisimpleRing.iff_mulOpposite`
- `IsSemisimpleRing.iff_finiteDirectSum_minimalRightIdeals`

## References

- M. A. Rieffel, *A general Wedderburn theorem*, Proc. Nat. Acad. Sci. U.S.A. 54 (1965), 1513.
- T. Y. Lam, *A First Course in Noncommutative Rings*, GTM 131, Chapter 1 (§2–§3).
-/

public section

universe u v

/-! ### 1. Six-Way Equivalence for Semisimple Rings -/

namespace IsSemisimpleRing

section SixWayEquivalence

variable (R : Type u) [Ring R]

/-- A ring `R` is semisimple if and only if the supremum of its simple (minimal) left ideals
is `⊤`. -/
theorem iff_sSup_simple_ideals_eq_top :
    IsSemisimpleRing R ↔ sSup {L : Ideal R | IsSimpleModule R L} = ⊤ :=
  sSup_simples_eq_top_iff_isSemisimpleModule.symm

private theorem finiteDirectSum_minimalLeftIdeals_of_isSemisimpleRing [IsSemisimpleRing R] :
    ∃ (n : ℕ) (L : Fin n → Ideal R),
      (∀ i, IsSimpleModule R (L i)) ∧ iSupIndep L ∧ iSup L = ⊤ := by
  classical
  obtain ⟨s, hs_indep, hs_top, hs_simp⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (R := R) (M := R)
  have h1 : (1 : R) ∈ ⨆ L : s, (L : Ideal R) := by rw [← sSup_eq_iSup', hs_top]; trivial
  obtain ⟨f, hf_mem, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  let e : Fin (Fintype.card f.support) ≃ f.support := (Fintype.equivFin f.support).symm
  refine ⟨Fintype.card f.support, fun i ↦ ((e i : s) : Ideal R), fun i ↦ hs_simp _ (e i).1.2,
    ?_, ?_⟩
  · have hinj : Function.Injective (fun i : Fin (Fintype.card f.support) ↦
        ((e i : s) : Ideal R)) := fun i j hij ↦ e.injective (Subtype.ext (Subtype.ext hij))
    intro i
    refine (hs_indep (e i).1.2).mono_right ?_
    rw [iSup_le_iff]; intro j; rw [iSup_le_iff]; intro hji
    exact le_sSup ⟨(e j).1.2, fun h ↦ hji (hinj h)⟩
  · rw [eq_top_iff]
    intro x _
    have hx1 : (1 : R) ∈ ⨆ i : Fin (Fintype.card f.support), ((e i : s) : Ideal R) := by
      rw [← hf_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun a ha ↦ ?_
      have hle : ((a : s) : Ideal R) ≤
          ⨆ i : Fin (Fintype.card f.support), ((e i : s) : Ideal R) := by
        simpa using le_iSup (fun i : Fin (Fintype.card f.support) ↦ ((e i : s) : Ideal R))
          (e.symm ⟨a, ha⟩)
      exact hle (hf_mem a)
    simpa using Submodule.smul_mem _ x hx1

/-- A semisimple ring makes every left module (in any universe) semisimple, projective, and
injective. -/
theorem allModules_projInjSemisimple [IsSemisimpleRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsSemisimpleModule R M ∧ Module.Projective R M ∧ Module.Injective R M :=
  ⟨inferInstance, Module.projective_of_isSemisimpleRing R M,
    Module.injective_of_isSemisimpleRing R M⟩

private theorem every_ses_splits_of_forall_isSemisimpleModule
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSemisimpleModule R M)
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (_hf : Function.Injective f)
    (hg : Function.Surjective g) (_hex : LinearMap.range f = LinearMap.ker g) :
    ∃ s : C →ₗ[R] B, g ∘ₗ s = LinearMap.id := by
  have : IsSemisimpleModule R B := h B
  exact IsSemisimpleModule.lifting_property g hg LinearMap.id

private theorem forall_projective_of_every_ses_splits
    (h : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Injective f → Function.Surjective g →
      LinearMap.range f = LinearMap.ker g → ∃ s : C →ₗ[R] B, g ∘ₗ s = LinearMap.id)
    (M : Type u) [AddCommGroup M] [Module R M] : Module.Projective R M := by
  refine Module.Projective.of_lifting_property'' fun g hg ↦ ?_
  have hex : LinearMap.range (LinearMap.ker g).subtype = LinearMap.ker g :=
    Submodule.range_subtype (LinearMap.ker g)
  exact h (A := LinearMap.ker g) (B := M →₀ R) (C := M)
    (LinearMap.ker g).subtype g Subtype.val_injective hg hex

private theorem isSemisimpleRing_of_forall_projective
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M) :
    IsSemisimpleRing R := by
  have : ComplementedLattice (Submodule R R) := ⟨fun I ↦ by
    have : Module.Projective R (R ⧸ I) := h (R ⧸ I)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
    refine ⟨LinearMap.range s, ?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxI, ⟨y, rfl⟩⟩
      have hy0 : y = 0 := by
        have h1 : I.mkQ (s y) = y := LinearMap.congr_fun hs y
        rw [← h1]
        exact (Submodule.Quotient.mk_eq_zero I).mpr hxI
      simp [hy0]
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hx_ker : x - s (I.mkQ x) ∈ I := by
        rw [← Submodule.Quotient.mk_eq_zero I]
        have h1 : I.mkQ (s (I.mkQ x)) = I.mkQ x := LinearMap.congr_fun hs (I.mkQ x)
        change I.mkQ (x - s (I.mkQ x)) = 0
        rw [map_sub, h1, sub_self]
      rw [show x = (x - s (I.mkQ x)) + s (I.mkQ x) by abel]
      exact Submodule.add_mem_sup hx_ker ⟨I.mkQ x, rfl⟩⟩
  exact IsSemisimpleModule.mk

private theorem isSemisimpleRing_of_forall_injective
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Injective R M) :
    IsSemisimpleRing R := by
  have : ComplementedLattice (Submodule R R) := ⟨fun I ↦ by
    have hI : Module.Injective R I := h I
    obtain ⟨r, hr⟩ := hI.out I.subtype Subtype.val_injective LinearMap.id
    refine ⟨LinearMap.ker r, ?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxI, hxker⟩
      have hid : r (I.subtype ⟨x, hxI⟩) = ⟨x, hxI⟩ := hr ⟨x, hxI⟩
      change r x = ⟨x, hxI⟩ at hid
      have hzero : (⟨x, hxI⟩ : I) = 0 := by rw [← hid]; exact hxker
      exact congrArg Subtype.val hzero
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hmemK : x - (r x : R) ∈ LinearMap.ker r := by
        rw [LinearMap.mem_ker, map_sub]
        have hid : r (I.subtype (r x)) = r x := hr (r x)
        change r x - r (I.subtype (r x)) = 0
        rw [hid, sub_self]
      rw [show x = (r x : R) + (x - (r x : R)) by abel]
      exact Submodule.add_mem_sup (r x).2 hmemK⟩
  exact IsSemisimpleModule.mk

/-- **Six-way textbook equivalence characterizing semisimple rings**. -/
theorem sixWay_tfae :
    List.TFAE
      [ sSup {L : Ideal R | IsSimpleModule R L} = ⊤,
        ∃ (n : ℕ) (L : Fin n → Ideal R),
          (∀ i, IsSimpleModule R (L i)) ∧ iSupIndep L ∧ iSup L = ⊤,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSemisimpleModule R M,
        ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
          [Module R A] [Module R B] [Module R C]
          (f : A →ₗ[R] B) (g : B →ₗ[R] C),
          Function.Injective f → Function.Surjective g →
          LinearMap.range f = LinearMap.ker g → ∃ s : C →ₗ[R] B, g ∘ₗ s = LinearMap.id,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M,
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Injective R M ] := by
  tfae_have 1 → 2 := fun h ↦
    have : IsSemisimpleRing R := (iff_sSup_simple_ideals_eq_top R).mpr h
    finiteDirectSum_minimalLeftIdeals_of_isSemisimpleRing R
  tfae_have 2 → 1 := by
    rintro ⟨n, L, hsimp, _, htop⟩
    rw [eq_top_iff, ← htop, iSup_le_iff]; exact fun i ↦ le_sSup (hsimp i)
  tfae_have 1 → 3 := fun h M _ _ ↦
    have : IsSemisimpleRing R := (iff_sSup_simple_ideals_eq_top R).mpr h
    IsSemisimpleRing.isSemisimpleModule
  tfae_have 3 → 4 := fun h _ _ _ _ _ _ _ _ _ f g hf hg hex ↦
    every_ses_splits_of_forall_isSemisimpleModule R h f g hf hg hex
  tfae_have 4 → 5 := fun h M _ _ ↦ forall_projective_of_every_ses_splits R h M
  tfae_have 5 → 1 := fun h ↦
    have : IsSemisimpleRing R := isSemisimpleRing_of_forall_projective R h
    (iff_sSup_simple_ideals_eq_top R).mp inferInstance
  tfae_have 1 → 6 := fun h M _ _ ↦
    have : IsSemisimpleRing R := (iff_sSup_simple_ideals_eq_top R).mpr h
    Module.injective_of_isSemisimpleRing R M
  tfae_have 6 → 1 := fun h ↦
    have : IsSemisimpleRing R := isSemisimpleRing_of_forall_injective R h
    (iff_sSup_simple_ideals_eq_top R).mp inferInstance
  tfae_finish

/-- A ring `R` is semisimple if and only if it is a finite internal direct sum of minimal left
ideals. -/
theorem iff_finiteDirectSum_minimalLeftIdeals :
    IsSemisimpleRing R ↔
      ∃ (n : ℕ) (L : Fin n → Ideal R),
        (∀ i, IsSimpleModule R (L i)) ∧ iSupIndep L ∧ iSup L = ⊤ :=
  (iff_sSup_simple_ideals_eq_top R).trans ((sixWay_tfae R).out 1 2)

/-- A ring `R` is semisimple if and only if every left `R`-module in `Type u` is semisimple. -/
theorem iff_forall_isSemisimpleModule :
    IsSemisimpleRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSemisimpleModule R M :=
  (iff_sSup_simple_ideals_eq_top R).trans ((sixWay_tfae R).out 1 3)

/-- A ring `R` is semisimple if and only if every short exact sequence of left `R`-modules in
`Type u` splits. -/
theorem iff_every_ses_splits :
    IsSemisimpleRing R ↔
      ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        [Module R A] [Module R B] [Module R C]
        (f : A →ₗ[R] B) (g : B →ₗ[R] C),
        Function.Injective f → Function.Surjective g →
        LinearMap.range f = LinearMap.ker g → ∃ s : C →ₗ[R] B, g ∘ₗ s = LinearMap.id :=
  (iff_sSup_simple_ideals_eq_top R).trans ((sixWay_tfae R).out 1 4)

/-- A ring `R` is semisimple if and only if every left `R`-module in `Type u` is projective. -/
theorem iff_forall_projective :
    IsSemisimpleRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M :=
  (iff_sSup_simple_ideals_eq_top R).trans ((sixWay_tfae R).out 1 5)

/-- A ring `R` is semisimple if and only if every left `R`-module in `Type u` is injective. -/
theorem iff_forall_injective :
    IsSemisimpleRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Injective R M :=
  (iff_sSup_simple_ideals_eq_top R).trans ((sixWay_tfae R).out 1 6)

end SixWayEquivalence

end IsSemisimpleRing

/-! ### 2. Canonical Isotypic Blocks and Unique Central Block Idempotents -/

namespace Ring

section CentralBlockIdempotent

/-- A central block (central primitive) idempotent in a ring `R`: a nonzero central idempotent
`e` that admits no nontrivial central idempotent strictly below it in the absorption order. -/
@[expose] def IsCentralBlockIdempotent {R : Type u} [Ring R] (e : R) : Prop :=
  e ∈ Subring.center R ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f : R, f ∈ Subring.center R → IsIdempotentElem f → f * e = f → f = 0 ∨ f = e

/-- Unapplied definitional equation for `Ring.IsCentralBlockIdempotent`. -/
theorem isCentralBlockIdempotent_def {R : Type u} [Ring R] :
    (IsCentralBlockIdempotent (R := R)) = fun e ↦
      e ∈ Subring.center R ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
        ∀ f : R, f ∈ Subring.center R → IsIdempotentElem f → f * e = f → f = 0 ∨ f = e :=
  rfl

/-- Characterization of `Ring.IsCentralBlockIdempotent`. -/
@[simp]
theorem isCentralBlockIdempotent_iff {R : Type u} [Ring R] (e : R) :
    IsCentralBlockIdempotent e ↔
      e ∈ Subring.center R ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
        ∀ f : R, f ∈ Subring.center R → IsIdempotentElem f → f * e = f → f = 0 ∨ f = e :=
  Iff.rfl

theorem IsCentralBlockIdempotent.mem_center {R : Type u} [Ring R] {e : R}
    (h : IsCentralBlockIdempotent e) : e ∈ Subring.center R := h.1

theorem IsCentralBlockIdempotent.isIdempotentElem {R : Type u} [Ring R] {e : R}
    (h : IsCentralBlockIdempotent e) : IsIdempotentElem e := h.2.1

theorem IsCentralBlockIdempotent.ne_zero {R : Type u} [Ring R] {e : R}
    (h : IsCentralBlockIdempotent e) : e ≠ 0 := h.2.2.1

theorem IsCentralBlockIdempotent.isMulCentral {R : Type u} [Ring R] {e : R}
    (h : IsCentralBlockIdempotent e) : IsMulCentral e :=
  Semigroup.mem_center_iff.mpr fun y ↦ Subring.mem_center_iff.mp h.1 y

theorem IsCentralBlockIdempotent.eq_zero_or_eq {R : Type u} [Ring R] {e f : R}
    (he : IsCentralBlockIdempotent e) (hf_cent : f ∈ Subring.center R)
    (hf_idem : IsIdempotentElem f) (hfe : f * e = f) : f = 0 ∨ f = e :=
  he.2.2.2 f hf_cent hf_idem hfe

theorem not_isCentralBlockIdempotent_zero {R : Type u} [Ring R] :
    ¬ IsCentralBlockIdempotent (0 : R) := fun h ↦ h.2.2.1 rfl

end CentralBlockIdempotent

end Ring

section CentralIdempotentsHelpers

variable {R : Type u} [Ring R]

private theorem asIdeal_injective {I J : TwoSidedIdeal R} (h : I.asIdeal = J.asIdeal) : I = J := by
  ext x
  simpa [TwoSidedIdeal.mem_asIdeal] using congrArg (x ∈ ·) h

private theorem isAtom_twoSidedIdeal_iff_mem_isotypicComponents [IsSemisimpleRing R]
    (I : TwoSidedIdeal R) :
    IsAtom I ↔ I.asIdeal ∈ isotypicComponents R R := by
  let e1 : TwoSidedIdeal R ≃o fullyInvariantSubmodule R R :=
    TwoSidedIdeal.orderIsoIsTwoSided.trans
      { toFun := fun J ↦ ⟨J.1, isFullyInvariant_iff_isTwoSided.mpr J.2⟩
        invFun := fun J ↦ ⟨J.1, isFullyInvariant_iff_isTwoSided.mp J.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  let e : Set (isotypicComponents R R) ≃o TwoSidedIdeal R :=
    (OrderIso.setIsotypicComponents (R := R) (M := R)).trans e1.symm
  have hmap_sing (c : isotypicComponents R R) : (e {c}).asIdeal = c.1 := by
    change (e1 (e {c})).1 = c.1
    simp only [e, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    have h2 : OrderIso.setIsotypicComponents (R := R) (M := R) {c} =
        ⟨c.1, Submodule.IsFullyInvariant.of_mem_isotypicComponents c.2⟩ := by
      change (⨆ x ∈ ({c} : Set (isotypicComponents R R)),
        (⟨x.1, Submodule.IsFullyInvariant.of_mem_isotypicComponents x.2⟩ :
          fullyInvariantSubmodule R R)) = _
      rw [iSup_singleton]
    rw [h2]
  constructor
  · intro hI
    obtain ⟨c, hc⟩ := Set.isAtom_iff.mp ((e.symm.isAtom_iff I).mpr hI)
    have heq : I = e {c} := by simpa using congrArg e hc
    rw [heq, hmap_sing]
    exact c.2
  · intro hmem
    let c : isotypicComponents R R := ⟨I.asIdeal, hmem⟩
    have heq : e {c} = I := asIdeal_injective (hmap_sing c)
    rw [← heq]
    exact (e.isAtom_iff {c}).mpr (Set.isAtom_iff.mpr ⟨c, rfl⟩)

private def centralIdempotentProj {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) : R →+* he.Corner where
  toFun r := he.compress r
  map_one' := Subtype.ext <| by rw [he.val_compress, IsIdempotentElem.Corner.val_one, mul_one,
    he.eq]
  map_mul' r s := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_mul, he.val_compress, he.val_compress, he.val_compress]
    have hc1 : r * e = e * r := Subring.mem_center_iff.mp hcent r
    calc e * (r * s) * e = e * r * s * e := by simp only [mul_assoc]
      _ = e * e * r * s * e := by rw [he.eq]
      _ = e * (r * e) * s * e := by rw [mul_assoc e e r, ← hc1]
      _ = e * r * (e * e * s) * e := by simp only [mul_assoc, he.eq]
      _ = (e * r * e) * (e * s * e) := by simp only [mul_assoc]
  map_zero' := he.compress_zero
  map_add' := he.compress_add

private theorem centralIdempotentProj_apply {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) (r : R) :
    centralIdempotentProj hcent he r = he.compress r := rfl

private theorem centralIdempotentProj_surjective {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) :
    Function.Surjective (centralIdempotentProj hcent he) := fun x ↦ ⟨x.1, he.compress_val x⟩

private theorem mul_eq_self_of_mem_span_centralIdempotent {f : R}
    (hf_cent : f ∈ Subring.center R) (hf_idem : IsIdempotentElem f) {x : R}
    (hx : x ∈ TwoSidedIdeal.span {f}) : x * f = x := by
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {y : R | y * f = y} (zero_mul f)
    (fun hx hy ↦ show (_ + _) * f = _ + _ by rw [add_mul, hx, hy])
    (fun hx ↦ show (-_) * f = -_ by rw [neg_mul, hx])
    (fun {a y} hy ↦ show (a * y) * f = a * y by rw [mul_assoc, hy])
    (fun {y b} hy ↦ show (y * b) * f = y * b by
      rw [mul_assoc, Subring.mem_center_iff.mp hf_cent b, ← mul_assoc, hy])
  have hfJ : f ∈ J := (TwoSidedIdeal.mem_mk' ..).mpr hf_idem.eq
  exact (TwoSidedIdeal.mem_mk' ..).mp
    ((TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hfJ)) hx)

private theorem isCentralBlockIdempotent_of_isAtom_twoSidedIdeal_span {e : R}
    (hcent : e ∈ Subring.center R) (hidem : IsIdempotentElem e)
    (hatom : IsAtom (TwoSidedIdeal.span {e})) : Ring.IsCentralBlockIdempotent e := by
  refine ⟨hcent, hidem, fun he0 ↦ ?_, fun f hf_cent hf_idem hfe ↦ ?_⟩
  · exact hatom.1 (by rw [eq_bot_iff, TwoSidedIdeal.span_le, Set.singleton_subset_iff, he0]; simp)
  · have hle : TwoSidedIdeal.span {f} ≤ TwoSidedIdeal.span {e} := by
      rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, ← hfe]
      exact (TwoSidedIdeal.span {e}).mul_mem_left f e (TwoSidedIdeal.subset_span rfl)
    rcases hatom.le_iff.mp hle with hbot | heq
    · left
      have hf0 : f ∈ (⊥ : TwoSidedIdeal R) := hbot ▸ TwoSidedIdeal.subset_span rfl
      exact (TwoSidedIdeal.mem_bot R).mp hf0
    · right
      have hef : e * f = e := mul_eq_self_of_mem_span_centralIdempotent hf_cent hf_idem
        (heq ▸ TwoSidedIdeal.subset_span rfl)
      rw [← hfe, ← Subring.mem_center_iff.mp hf_cent e, hef]

private theorem eq_of_isCentralBlockIdempotent_mul_ne_zero {a b : R}
    (ha : Ring.IsCentralBlockIdempotent a) (hb : Ring.IsCentralBlockIdempotent b)
    (hab : a * b ≠ 0) : a = b := by
  have hc : a * b ∈ Subring.center R := (Subring.center R).mul_mem ha.mem_center hb.mem_center
  have hi : IsIdempotentElem (a * b) := by
    change (a * b) * (a * b) = a * b
    calc a * b * (a * b) = a * (b * a * b) := by simp only [mul_assoc]
      _ = a * (a * b * b) := by rw [Subring.mem_center_iff.mp ha.mem_center b]
      _ = (a * a) * (b * b) := by simp only [mul_assoc]
      _ = a * b := by rw [ha.isIdempotentElem.eq, hb.isIdempotentElem.eq]
  have h1 : (a * b) * a = a * b := by
    rw [mul_assoc, Subring.mem_center_iff.mp ha.mem_center b, ← mul_assoc, ha.isIdempotentElem.eq]
  have h2 : (a * b) * b = a * b := by rw [mul_assoc, hb.isIdempotentElem.eq]
  exact ((ha.eq_zero_or_eq hc hi h1).resolve_left hab).symm.trans
    ((hb.eq_zero_or_eq hc hi h2).resolve_left hab)

private theorem isSimpleRing_corner_of_isAtom_twoSidedIdeal_span {e : R}
    (hcent : e ∈ Subring.center R) (hidem : IsIdempotentElem e)
    (hatom : IsAtom (TwoSidedIdeal.span {e})) : IsSimpleRing hidem.Corner := by
  have hne : e ≠ 0 :=
    (isCentralBlockIdempotent_of_isAtom_twoSidedIdeal_span hcent hidem hatom).ne_zero
  have : Nontrivial hidem.Corner := ⟨⟨1, 0, fun h ↦
    hne (by simpa [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero]
      using congrArg Subtype.val h)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  let π := centralIdempotentProj hcent hidem
  let I : TwoSidedIdeal R := J.comap π ⊓ TwoSidedIdeal.span {e}
  rcases hatom.le_iff.mp (inf_le_right : I ≤ TwoSidedIdeal.span {e}) with hbot | heq
  · left
    rw [eq_bot_iff]
    intro x hx
    have hx_span : x.1 ∈ TwoSidedIdeal.span {e} := by
      rw [← hidem.mul_corner_val x]
      exact (TwoSidedIdeal.span {e}).mul_mem_right e x.1 (TwoSidedIdeal.subset_span rfl)
    have hx_comap : x.1 ∈ J.comap π := (TwoSidedIdeal.mem_comap π).mpr (by
      rw [centralIdempotentProj_apply, hidem.compress_val x]; exact hx)
    have hx_bot : x.1 ∈ (⊥ : TwoSidedIdeal R) :=
      hbot ▸ (TwoSidedIdeal.mem_inf R).mpr ⟨hx_comap, hx_span⟩
    exact Subtype.ext ((TwoSidedIdeal.mem_bot R).mp hx_bot)
  · right
    rw [eq_top_iff]
    intro x _
    have he_I : e ∈ I := by
      rw [show I = TwoSidedIdeal.span {e} from heq]
      exact TwoSidedIdeal.subset_span rfl
    have h1_J : (1 : hidem.Corner) ∈ J := by
      have hπe : π e ∈ J := (TwoSidedIdeal.mem_comap π).mp ((TwoSidedIdeal.mem_inf R).mp he_I).1
      have hpe1 : π e = 1 := Subtype.ext (by
        rw [centralIdempotentProj_apply, hidem.val_compress, hidem.eq, hidem.eq,
          IsIdempotentElem.Corner.val_one])
      rwa [hpe1] at hπe
    simpa using J.mul_mem_left x 1 h1_J

end CentralIdempotentsHelpers

namespace IsSemisimpleRing

/-- **Canonical decomposition of a semisimple ring into simple isotypic blocks via central block
orthogonal idempotents**. -/
theorem isotypicComponents_centralBlockIdempotents (R : Type u) [Ring R] [IsSemisimpleRing R] :
    ∃ (r : ℕ) (e : Fin r → R) (he : CompleteOrthogonalIdempotents e),
      (∀ i, Ring.IsCentralBlockIdempotent (e i)) ∧
      (∀ i, e i ∈ Subring.center R) ∧
      (∀ i, IsIdempotentElem (e i)) ∧
      (∀ i, e i ≠ 0) ∧
      Pairwise (fun i j ↦ e i * e j = 0) ∧
      ∑ i, e i = 1 ∧
      (∀ i, IsAtom (TwoSidedIdeal.span {e i})) ∧
      (∀ i, (TwoSidedIdeal.span {e i}).asIdeal ∈ isotypicComponents R R) ∧
      Set.range (fun i ↦ (TwoSidedIdeal.span {e i}).asIdeal) = isotypicComponents R R ∧
      iSupIndep (fun i ↦ (TwoSidedIdeal.span {e i}).asIdeal) ∧
      (⨆ i, (TwoSidedIdeal.span {e i}).asIdeal) = ⊤ ∧
      (∀ i, IsSimpleRing (he.idem i).Corner ∧ IsSemisimpleRing (he.idem i).Corner) ∧
      Nonempty (R ≃+* ∀ i : Fin r, (he.idem i).Corner) := by
  classical
  have : IsNoetherian R R := inferInstance
  have : Finite (TauCeti.SimpleSubmoduleClasses R R) := inferInstance
  have : Finite (isotypicComponents R R) :=
    Finite.of_equiv _ (TauCeti.simpleSubmoduleClassesEquiv R R)
  let _hfin : Fintype (isotypicComponents R R) := Fintype.ofFinite _
  let r : ℕ := Fintype.card (isotypicComponents R R)
  let C : Fin r ≃ isotypicComponents R R := (Fintype.equivFin (isotypicComponents R R)).symm
  let I : Fin r → Ideal R := fun i ↦ C i
  have hC_two (i : Fin r) : (I i).IsTwoSided := isFullyInvariant_iff_isTwoSided.mp
    (Submodule.IsFullyInvariant.of_mem_isotypicComponents (C i).2)
  have hC_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
    have hne : I j ≠ I i := fun h ↦ hij (C.injective (Subtype.ext h)).symm
    exact (sSupIndep_isotypicComponents (R := R) (M := R) (C i).2).mono_right
      (le_sSup (show I j ∈ isotypicComponents R R \ {I i} from ⟨(C j).2, hne⟩))
  have htop : (⨆ i : Fin r, I i) = ⊤ := by
    rw [← sSup_isotypicComponents R R, sSup_eq_iSup',
      ← C.iSup_comp (g := fun c : isotypicComponents R R ↦ (c : Ideal R))]
  have h1 : (1 : R) ∈ ⨆ i : Fin r, I i := by rw [htop]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at h1
  obtain ⟨f, hf_mem, hf_sum⟩ := h1
  let e : Fin r → R := fun i ↦ f i
  have he_mem (i : Fin r) : e i ∈ I i := hf_mem i
  have hsum : ∑ i : Fin r, e i = 1 := by
    rw [← hf_sum, Finsupp.sum_fintype f (fun _ x ↦ x) (fun _ ↦ rfl)]
  have hortho : Pairwise (fun i j ↦ e i * e j = 0) := fun i j hij ↦
    (Submodule.mem_bot R).mp ((disjoint_iff.mp (hC_disj hij)).le
      ⟨(hC_two i).mul_mem_of_left (e j) (he_mem i), (I j).mul_mem_left (e i) (he_mem j)⟩)
  have hidem (i : Fin r) : IsIdempotentElem (e i) := by
    change e i * e i = e i
    calc e i * e i = ∑ j : Fin r, e i * e j :=
          (Finset.sum_eq_single i (fun j _ hj ↦ hortho hj.symm) (by simp)).symm
      _ = e i * ∑ j : Fin r, e j := (Finset.mul_sum _ _ _).symm
      _ = e i := by rw [hsum, mul_one]
  let he : CompleteOrthogonalIdempotents e := ⟨⟨hidem, hortho⟩, hsum⟩
  have hcent (i : Fin r) : e i ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro x
    have hleft (j : Fin r) (hj : j ≠ i) : e j * (x * e i) = 0 :=
      (Submodule.mem_bot R).mp ((disjoint_iff.mp (hC_disj hj)).le
        ⟨(hC_two j).mul_mem_of_left _ (he_mem j),
          (I i).mul_mem_left _ ((I i).mul_mem_left x (he_mem i))⟩)
    have hright (j : Fin r) (hj : j ≠ i) : (e i * x) * e j = 0 :=
      (Submodule.mem_bot R).mp ((disjoint_iff.mp (hC_disj hj.symm)).le
        ⟨(hC_two i).mul_mem_of_left _ ((hC_two i).mul_mem_of_left x (he_mem i)),
          (I j).mul_mem_left _ (he_mem j)⟩)
    calc x * e i = (∑ j : Fin r, e j) * (x * e i) := by rw [hsum, one_mul]
      _ = ∑ j : Fin r, e j * (x * e i) := Finset.sum_mul _ _ _
      _ = e i * (x * e i) := Finset.sum_eq_single i (fun j _ hj ↦ hleft j hj) (by simp)
      _ = (e i * x) * e i := (mul_assoc _ _ _).symm
      _ = ∑ j : Fin r, (e i * x) * e j :=
          (Finset.sum_eq_single i (fun j _ hj ↦ hright j hj) (by simp)).symm
      _ = (e i * x) * ∑ j : Fin r, e j := (Finset.mul_sum _ _ _).symm
      _ = e i * x := by rw [hsum, mul_one]
  have hspan_eq (i : Fin r) : (TwoSidedIdeal.span {e i}).asIdeal = I i := by
    apply le_antisymm
    · have := hC_two i
      have hsub : TwoSidedIdeal.span {e i} ≤ (I i).toTwoSided :=
        TwoSidedIdeal.span_le.mpr
          (Set.singleton_subset_iff.mpr (Ideal.mem_toTwoSided.mpr (he_mem i)))
      exact (TwoSidedIdeal.asIdeal.monotone hsub).trans_eq (Ideal.asIdeal_toTwoSided _)
    · intro x hx
      have hx_mul (j : Fin r) (hj : j ≠ i) : x * e j = 0 :=
        (Submodule.mem_bot R).mp ((disjoint_iff.mp (hC_disj hj.symm)).le
          ⟨(hC_two i).mul_mem_of_left (e j) hx, (I j).mul_mem_left x (he_mem j)⟩)
      have hx_eq : x = x * e i := by
        calc x = x * ∑ j : Fin r, e j := by rw [hsum, mul_one]
          _ = ∑ j : Fin r, x * e j := Finset.mul_sum _ _ _
          _ = x * e i := Finset.sum_eq_single i (fun j _ hj ↦ hx_mul j hj) (by simp)
      rw [hx_eq]
      exact TwoSidedIdeal.mem_asIdeal.mpr
        ((TwoSidedIdeal.span {e i}).mul_mem_left x _ (TwoSidedIdeal.subset_span rfl))
  have hatom (i : Fin r) : IsAtom (TwoSidedIdeal.span {e i}) :=
    (isAtom_twoSidedIdeal_iff_mem_isotypicComponents _).mpr (by rw [hspan_eq]; exact (C i).2)
  have hblock (i : Fin r) : Ring.IsCentralBlockIdempotent (e i) :=
    isCentralBlockIdempotent_of_isAtom_twoSidedIdeal_span (hcent i) (hidem i) (hatom i)
  have hiso (i : Fin r) : (TwoSidedIdeal.span {e i}).asIdeal ∈ isotypicComponents R R := by
    rw [hspan_eq]; exact (C i).2
  have hrange : Set.range (fun i ↦ (TwoSidedIdeal.span {e i}).asIdeal) =
      isotypicComponents R R := by
    simp_rw [hspan_eq]
    exact Set.ext fun c ↦ ⟨by rintro ⟨i, rfl⟩; exact (C i).2,
      fun hc ↦ ⟨C.symm ⟨c, hc⟩, by dsimp only [I]; simp⟩⟩
  have hindep : iSupIndep (fun i ↦ (TwoSidedIdeal.span {e i}).asIdeal) := by
    simp_rw [hspan_eq]
    intro i
    refine (sSupIndep_isotypicComponents (R := R) (M := R) (C i).2).mono_right ?_
    rw [iSup_le_iff]; intro j; rw [iSup_le_iff]; intro hji
    exact le_sSup ⟨(C j).2, fun h ↦ hji (C.injective (Subtype.ext h))⟩
  have hsup : (⨆ i, (TwoSidedIdeal.span {e i}).asIdeal) = ⊤ := by simp_rw [hspan_eq]; exact htop
  have hcorners (i : Fin r) :
      IsSimpleRing (he.idem i).Corner ∧ IsSemisimpleRing (he.idem i).Corner :=
    ⟨isSimpleRing_corner_of_isAtom_twoSidedIdeal_span (hcent i) (hidem i) (hatom i),
      RingHom.isSemisimpleRing_of_surjective (centralIdempotentProj (hcent i) (hidem i))
        (centralIdempotentProj_surjective (hcent i) (hidem i))⟩
  exact ⟨r, e, he, hblock, hcent, hidem, fun i ↦ (hblock i).ne_zero, hortho, hsum, hatom, hiso,
    hrange, hindep, hsup, hcorners, ⟨he.ringEquivOfIsMulCentral fun i ↦ (hblock i).isMulCentral⟩⟩

end IsSemisimpleRing

namespace Ring

/-- For a central idempotent `e` in a semisimple ring `R`, being a central block (central
primitive) idempotent is equivalent to `TwoSidedIdeal.span {e}` being a minimal (atomic) two-sided
ideal. -/
theorem isCentralBlockIdempotent_iff_isAtom_twoSidedIdeal {R : Type u} [Ring R]
    [IsSemisimpleRing R] {e : R} (hcent : e ∈ Subring.center R) (hidem : IsIdempotentElem e) :
    IsCentralBlockIdempotent e ↔ IsAtom (TwoSidedIdeal.span {e}) := by
  refine ⟨fun hblock ↦ ?_, isCentralBlockIdempotent_of_isAtom_twoSidedIdeal_span hcent hidem⟩
  obtain ⟨r, b, _, hb_block, _, _, _, _, hsum, hatom, _⟩ :=
    IsSemisimpleRing.isotypicComponents_centralBlockIdempotents R
  have he_sum : e = ∑ i : Fin r, e * b i := by
    calc e = e * ∑ i, b i := by rw [hsum, mul_one]
      _ = ∑ i, e * b i := Finset.mul_sum _ _ _
  have hne : ∃ i : Fin r, e * b i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hblock.ne_zero (by simpa [hall] using he_sum)
  obtain ⟨i, hi⟩ := hne
  rw [eq_of_isCentralBlockIdempotent_mul_ne_zero hblock (hb_block i) hi]
  exact hatom i

/-- For a central idempotent `e` in a semisimple ring `R`, being a central block (central
primitive) idempotent is equivalent to `(TwoSidedIdeal.span {e}).asIdeal` being an isotypic
component of `R`. -/
theorem isCentralBlockIdempotent_iff_mem_isotypicComponents {R : Type u} [Ring R]
    [IsSemisimpleRing R] {e : R} (hcent : e ∈ Subring.center R) (hidem : IsIdempotentElem e) :
    IsCentralBlockIdempotent e ↔ (TwoSidedIdeal.span {e}).asIdeal ∈ isotypicComponents R R :=
  (isCentralBlockIdempotent_iff_isAtom_twoSidedIdeal hcent hidem).trans
    (isAtom_twoSidedIdeal_iff_mem_isotypicComponents (TwoSidedIdeal.span {e}))

/-- **Uniqueness of complete central block orthogonal idempotent decompositions**:
Any two finite complete families of central block orthogonal idempotents in a ring `R` agree
up to a unique permutation of their index sets. -/
theorem centralBlockIdempotents_unique {R : Type u} [Ring R] {r s : ℕ}
    {e : Fin r → R} {f : Fin s → R}
    (he : CompleteOrthogonalIdempotents e) (he_block : ∀ i, IsCentralBlockIdempotent (e i))
    (hf : CompleteOrthogonalIdempotents f) (hf_block : ∀ j, IsCentralBlockIdempotent (f j)) :
    ∃ σ : Fin r ≃ Fin s, ∀ i, f (σ i) = e i := by
  classical
  have hinj : ∀ {n : ℕ} {g : Fin n → R}, OrthogonalIdempotents g →
      (∀ i, g i ≠ 0) → Function.Injective g := fun {_} {g} hg hne i₁ i₂ h ↦ by
    by_contra hij
    exact hne i₁ (calc g i₁ = g i₁ * g i₁ := (hg.idem i₁).eq.symm
      _ = g i₁ * g i₂ := by rw [h]
      _ = 0 := hg.ortho hij)
  have he_inj := hinj he.toOrthogonalIdempotents fun i ↦ (he_block i).ne_zero
  have hf_inj := hinj hf.toOrthogonalIdempotents fun j ↦ (hf_block j).ne_zero
  have hex (i : Fin r) : ∃ j : Fin s, f j = e i := by
    have hsum : e i = ∑ j : Fin s, e i * f j := by rw [← Finset.mul_sum, hf.complete, mul_one]
    have hne : ∃ j : Fin s, e i * f j ≠ 0 := by
      by_contra hall; push Not at hall
      exact (he_block i).ne_zero (by simpa [hall] using hsum)
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, (eq_of_isCentralBlockIdempotent_mul_ne_zero (he_block i) (hf_block j) hj).symm⟩
  let φ : Fin r → Fin s := fun i ↦ (hex i).choose
  have hφ : ∀ i, f (φ i) = e i := fun i ↦ (hex i).choose_spec
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ he_inj (by rw [← hφ i₁, ← hφ i₂, h])
  have hφ_surj : Function.Surjective φ := fun j ↦ by
    have hsum : f j = ∑ i : Fin r, e i * f j := by rw [← Finset.sum_mul, he.complete, one_mul]
    have hne : ∃ i : Fin r, e i * f j ≠ 0 := by
      by_contra hall; push Not at hall
      exact (hf_block j).ne_zero (by simpa [hall] using hsum)
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, hf_inj (by
      rw [hφ i, eq_of_isCentralBlockIdempotent_mul_ne_zero (he_block i) (hf_block j) hi])⟩
  exact ⟨Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ⟩

end Ring

/-! ### 3. Rieffel's Morita-Balanced Proof of Artin–Wedderburn -/

namespace Ideal

section RieffelOps

variable {R : Type u} [Ring R]

/-- Rieffel's rank-one `R`-endomorphism of a left ideal `L`, sending `x ↦ x * r * y` for fixed
`r : R` and `y : L`. -/
@[expose] def rieffelRightMul (L : Ideal R) (r : R) (y : L) : Module.End R L where
  toFun x := ⟨(x : R) * r * (y : R), by
    rw [mul_assoc]
    exact L.mul_mem_left _ (L.mul_mem_left _ y.2)⟩
  map_add' x₁ x₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, add_mul]
  map_smul' a x := by
    apply Subtype.ext
    simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- Evaluation formula for Rieffel's rank-one endomorphism `Ideal.rieffelRightMul`. -/
@[simp]
theorem coe_rieffelRightMul_apply (L : Ideal R) (r : R) (y x : L) :
    (rieffelRightMul L r y x : R) = (x : R) * r * (y : R) :=
  rfl

/-- Left multiplication of `R` on a left ideal `L` commutes with `Module.End R L`, giving a ring
homomorphism `R →+* Module.End (Module.End R L) L`. -/
@[expose] def rieffelLeftMulHom (L : Ideal R) : R →+* Module.End (Module.End R L) L where
  toFun a :=
    { toFun := fun y ↦ a • y
      map_add' := fun y₁ y₂ ↦ smul_add a y₁ y₂
      map_smul' := fun φ y ↦ by
        change a • φ y = φ (a • y)
        exact (φ.map_smul a y).symm }
  map_one' := LinearMap.ext fun y ↦ one_smul R y
  map_mul' a b := LinearMap.ext fun y ↦ mul_smul a b y
  map_zero' := LinearMap.ext fun y ↦ zero_smul R y
  map_add' a b := LinearMap.ext fun y ↦ add_smul a b y

/-- Evaluation formula for `Ideal.rieffelLeftMulHom`. -/
@[simp]
theorem rieffelLeftMulHom_apply (L : Ideal R) (a : R) (y : L) :
    rieffelLeftMulHom L a y = a • y :=
  rfl

/-- **Rieffel's explicit double-centralizer formula**: Given any balance relation
`∑ j, (x j : R) * r j = 1` with `x j ∈ L`, every `f ∈ Module.End (Module.End R L) L` coincides
with left multiplication by `∑ j, (f (x j) : R) * r j`. -/
theorem rieffel_endEnd_eq_leftMul (L : Ideal R) {m : ℕ} {x : Fin m → L} {r : Fin m → R}
    (hsum : ∑ j, (x j : R) * r j = 1) (f : Module.End (Module.End R L) L) (y : L) :
    f y = (∑ j, (f (x j) : R) * r j) • y := by
  have hy : y = ∑ j : Fin m, rieffelRightMul L (r j) y • x j := by
    apply Subtype.ext
    calc (y : R) = 1 * (y : R) := (one_mul _).symm
      _ = (∑ j : Fin m, (x j : R) * r j) * (y : R) := by rw [hsum]
      _ = ∑ j : Fin m, (x j : R) * r j * (y : R) := Finset.sum_mul _ _ _
      _ = ((∑ j : Fin m, rieffelRightMul L (r j) y • x j : L) : R) := by
        rw [Submodule.coe_sum]
        rfl
  apply Subtype.ext
  calc (f y : R)
      = (f (∑ j : Fin m, rieffelRightMul L (r j) y • x j) : R) := by rw [← hy]
    _ = ((∑ j : Fin m, rieffelRightMul L (r j) y • f (x j) : L) : R) := by
        rw [map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ f.map_smul _ _
    _ = ∑ j : Fin m, (f (x j) : R) * r j * (y : R) := by
        rw [Submodule.coe_sum]
        rfl
    _ = (∑ j : Fin m, (f (x j) : R) * r j) * (y : R) := (Finset.sum_mul _ _ _).symm
    _ = (((∑ j : Fin m, (f (x j) : R) * r j) • y : L) : R) := rfl

end RieffelOps

end Ideal

namespace IsSimpleRing

section RieffelProof

variable {R : Type u} [Ring R]

/-- Auxiliary two-sided ideal `L * R` generated by products `x * r` with `x ∈ L` and `r ∈ R`. -/
private def leftIdealRightMulTwoSided (L : Ideal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk'
    {z : R | ∃ l : List (L × R), z = (l.map fun p ↦ (p.1 : R) * p.2).sum}
    ⟨[], by simp⟩
    (by
      rintro x y ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
      exact ⟨l₁ ++ l₂, by simp⟩)
    (by
      rintro x ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (p.1, -p.2), ?_⟩
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, mul_neg, neg_add_rev]
        rw [ih, add_comm])
    (by
      rintro a y ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (a • p.1, p.2), ?_⟩
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih, SetLike.val_smul, smul_eq_mul,
          mul_assoc])
    (by
      rintro x b ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (p.1, p.2 * b), ?_⟩
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, ih, mul_assoc])

/-- Helper converting a list sum to a `Fin l.length` sum. -/
private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → R) :
    (l.map g).sum = ∑ j : Fin l.length, g (l.get j) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    symm
    change ∑ j : Fin (t.length + 1), g ((a :: t).get j) = (List.map g (a :: t)).sum
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.map_cons, List.sum_cons]
    congr 1
    exact ih.symm

/-- **Rieffel's balance identity (`L * R = R`)**: In a simple ring `R` with a minimal (or merely
nonzero) left ideal `L`, the identity `1` is a finite sum `∑ j, x j * r j` with `x j ∈ L` and
`r j ∈ R`. -/
theorem rieffel_exists_leftIdeal_rightMul_sum_one [IsSimpleRing R] (L : Ideal R)
    [IsSimpleModule R L] :
    ∃ (m : ℕ) (x : Fin m → L) (r : Fin m → R), ∑ j, (x j : R) * r j = 1 := by
  have : Nontrivial L := IsSimpleModule.nontrivial R L
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : L)
  have hx₀_ne : (x₀ : R) ≠ 0 := fun h ↦ hx₀ (Subtype.ext h)
  have hx₀_mem : (x₀ : R) ∈ leftIdealRightMulTwoSided L := by
    rw [leftIdealRightMulTwoSided, TwoSidedIdeal.mem_mk']
    exact ⟨[(x₀, 1)], by simp⟩
  have h1_mem : (1 : R) ∈ leftIdealRightMulTwoSided L :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hx₀_ne hx₀_mem
  rw [leftIdealRightMulTwoSided, TwoSidedIdeal.mem_mk'] at h1_mem
  obtain ⟨l, hl⟩ := h1_mem
  refine ⟨l.length, fun j ↦ (l.get j).1, fun j ↦ (l.get j).2, ?_⟩
  rw [← list_sum_map_eq_fin_sum l (fun p ↦ (p.1 : R) * p.2), ← hl]

/-- **Rieffel's finite-dimensionality lemma**: If `∑ j, (x j : R) * r j = 1`, then `{x j}` spans
`L` over `D = Module.End R L`, so `L` is finite-dimensional over `D`. -/
theorem rieffel_finite_over_end [IsSimpleRing R] (L : Ideal R) [IsSimpleModule R L] :
    Module.Finite (Module.End R L) L := by
  obtain ⟨m, x, r, hsum⟩ := rieffel_exists_leftIdeal_rightMul_sum_one L
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range x, Set.finite_range x, ?_⟩)
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ j : Fin m, L.rieffelRightMul (r j) y • x j := by
    apply Subtype.ext
    calc (y : R) = 1 * (y : R) := (one_mul _).symm
      _ = (∑ j : Fin m, (x j : R) * r j) * (y : R) := by rw [hsum]
      _ = ∑ j : Fin m, (x j : R) * r j * (y : R) := Finset.sum_mul _ _ _
      _ = ∑ j : Fin m, (L.rieffelRightMul (r j) y (x j) : R) := rfl
      _ = ((∑ j : Fin m, L.rieffelRightMul (r j) y • x j : L) : R) := by
        rw [Submodule.coe_sum]
        rfl
  rw [hy]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Rieffel's double-centralizer ring isomorphism**: For any simple ring `R` and minimal left
ideal `L`, left multiplication yields a canonical ring isomorphism
`R ≃+* Module.End (Module.End R L) L`. -/
noncomputable def rieffelLeftMulEquivEndEnd [IsSimpleRing R] (L : Ideal R) [IsSimpleModule R L] :
    R ≃+* Module.End (Module.End R L) L :=
  RingEquiv.ofBijective (L.rieffelLeftMulHom) (by
    obtain ⟨m, x, r, hsum⟩ := rieffel_exists_leftIdeal_rightMul_sum_one L
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hsub : ∀ y : L, (a - b) • y = 0 := fun y ↦ by
        rw [sub_smul, sub_eq_zero]
        exact LinearMap.congr_fun hab y
      have hzero : a - b = 0 := by
        calc a - b = (a - b) * 1 := (mul_one _).symm
          _ = (a - b) * ∑ j : Fin m, (x j : R) * r j := by rw [hsum]
          _ = ∑ j : Fin m, ((a - b) * (x j : R)) * r j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
          _ = ∑ j : Fin m, (((a - b) • x j : L) : R) * r j := rfl
          _ = 0 := by simp [hsub]
      exact sub_eq_zero.mp hzero
    · intro f
      refine ⟨∑ j, (f (x j) : R) * r j, ?_⟩
      exact LinearMap.ext fun y ↦ (L.rieffel_endEnd_eq_leftMul hsum f y).symm)

/-- Evaluation formula for `IsSimpleRing.rieffelLeftMulEquivEndEnd`. -/
@[simp]
theorem rieffelLeftMulEquivEndEnd_apply [IsSimpleRing R] (L : Ideal R) [IsSimpleModule R L]
    (a : R) (y : L) :
    rieffelLeftMulEquivEndEnd L a y = a • y := by
  simp [rieffelLeftMulEquivEndEnd]

/-- Canonical ring isomorphism `Module.End D D ≃+* Dᵐᵒᵖ` sending `φ` to `MulOpposite.op (φ 1)`. -/
private def endSelfRingEquivMulOpposite (D : Type*) [Ring D] :
    Module.End D D ≃+* Dᵐᵒᵖ where
  toFun φ := MulOpposite.op (φ 1)
  invFun d :=
    { toFun := fun x ↦ x * d.unop
      map_add' := fun x y ↦ add_mul x y d.unop
      map_smul' := fun c x ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  left_inv φ := LinearMap.ext fun x ↦ by
    change x * φ 1 = φ x
    have := φ.map_smul x (1 : D)
    simpa [smul_eq_mul] using this.symm
  right_inv d := by
    simp
  map_mul' φ ψ := by
    change MulOpposite.op (φ (ψ 1)) = MulOpposite.op (φ 1) * MulOpposite.op (ψ 1)
    have hψ : φ (ψ 1) = ψ 1 * φ 1 := by
      have := φ.map_smul (ψ 1) (1 : D)
      simpa [smul_eq_mul] using this
    rw [hψ, MulOpposite.op_mul]
  map_add' φ ψ := by
    change MulOpposite.op (φ 1 + ψ 1) = MulOpposite.op (φ 1) + MulOpposite.op (ψ 1)
    rw [MulOpposite.op_add]

/-- Conjugation by a linear equivalence induces a ring isomorphism on endomorphism rings. -/
private def endRingEquivOfLinearEquiv {D M N : Type*} [Semiring D]
    [AddCommMonoid M] [AddCommMonoid N] [Module D M] [Module D N] (e : M ≃ₗ[D] N) :
    Module.End D M ≃+* Module.End D N where
  toFun φ := (e.toLinearMap.comp φ).comp e.symm.toLinearMap
  invFun ψ := (e.symm.toLinearMap.comp ψ).comp e.toLinearMap
  left_inv φ := LinearMap.ext fun x ↦ by simp
  right_inv ψ := LinearMap.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := LinearMap.ext fun y ↦ by simp
  map_add' φ₁ φ₂ := LinearMap.ext fun y ↦ by simp

/-- **Rieffel's Wedderburn–Artin theorem for a simple ring with a minimal left ideal**:
Any simple ring `R` possessing a minimal left ideal `L` is isomorphic to a full matrix ring
`Matrix (Fin n) (Fin n) (Module.End R L)ᵐᵒᵖ` with `n ≠ 0`. -/
theorem rieffel_matrixOverDivRing_of_minimalLeftIdeal [IsSimpleRing R]
    (L : Ideal R) [IsSimpleModule R L] :
    ∃ (n : ℕ) (_ : NeZero n),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) (Module.End R L)ᵐᵒᵖ) := by
  classical
  have : Module.Finite (Module.End R L) L := rieffel_finite_over_end L
  have : Nontrivial L := IsSimpleModule.nontrivial R L
  let n : ℕ := Module.finrank (Module.End R L) L
  have hn_pos : 0 < n := Module.finrank_pos (R := Module.End R L) (M := L)
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  let b : Module.Basis (Fin n) (Module.End R L) L := Module.finBasis (Module.End R L) L
  let e₁ : R ≃+* Module.End (Module.End R L) L := rieffelLeftMulEquivEndEnd L
  let e₂ : Module.End (Module.End R L) L ≃+* Module.End (Module.End R L) (Fin n → Module.End R L) :=
    endRingEquivOfLinearEquiv b.equivFun
  let e₃ : Module.End (Module.End R L) (Fin n → Module.End R L) ≃+*
      Matrix (Fin n) (Fin n) (Module.End (Module.End R L) (Module.End R L)) :=
    endVecRingEquivMatrixEnd (Fin n) (Module.End R L) (Module.End R L)
  let e₄ : Matrix (Fin n) (Fin n) (Module.End (Module.End R L) (Module.End R L)) ≃+*
      Matrix (Fin n) (Fin n) (Module.End R L)ᵐᵒᵖ :=
    (endSelfRingEquivMulOpposite (Module.End R L)).mapMatrix
  exact ⟨n, inferInstance, ⟨((e₁.trans e₂).trans e₃).trans e₄⟩⟩

private theorem exists_minimalLeftIdeal_of_isSimpleRing_isArtinianRing
    [IsSimpleRing R] [IsArtinianRing R] :
    ∃ L : Ideal R, IsSimpleModule R L := by
  obtain ⟨L, hL⟩ := IsAtomic.exists_atom (Ideal R)
  exact ⟨L, isSimpleModule_iff_isAtom.mpr hL⟩

end RieffelProof

/-- **Rieffel's Wedderburn–Artin theorem for simple Artinian rings**:
Every simple Artinian ring `R` is isomorphic to `Matrix (Fin n) (Fin n) (Module.End R L)ᵐᵒᵖ`
for some positive `n` and minimal left ideal `L`. -/
theorem rieffel_simpleArtinian_matrixOverDivRing (R : Type u) [Ring R]
    [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (L : Ideal R) (_ : IsSimpleModule R L),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) (Module.End R L)ᵐᵒᵖ) := by
  obtain ⟨L, hL⟩ := exists_minimalLeftIdeal_of_isSimpleRing_isArtinianRing (R := R)
  obtain ⟨n, hn, heq⟩ := rieffel_matrixOverDivRing_of_minimalLeftIdeal L
  exact ⟨n, hn, L, hL, heq⟩

end IsSimpleRing

section CornerIdealLifting

variable {R : Type u} [Ring R]

private def liftCornerIdeal {e : R} (hcent : e ∈ Subring.center R) (he : IsIdempotentElem e)
    (L : Ideal he.Corner) : Ideal R where
  carrier := {r : R | ∃ x : he.Corner, x ∈ L ∧ x.1 = r}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy, IsIdempotentElem.Corner.val_add x y⟩
  zero_mem' := ⟨0, L.zero_mem, IsIdempotentElem.Corner.val_zero⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    refine ⟨centralIdempotentProj hcent he a * x, L.mul_mem_left _ hx, ?_⟩
    rw [IsIdempotentElem.Corner.val_mul, centralIdempotentProj_apply, he.val_compress]
    have hc : a * e = e * a := Subring.mem_center_iff.mp hcent a
    calc e * a * e * x.1 = e * a * (e * x.1) := by rw [mul_assoc]
      _ = e * a * x.1 := by rw [he.mul_corner_val x]
      _ = a * e * x.1 := by rw [hc]
      _ = a * (e * x.1) := by rw [mul_assoc]
      _ = a * x.1 := by rw [he.mul_corner_val x]
      _ = a • x.1 := rfl

private def liftCornerIdealEquiv {e : R} (hcent : e ∈ Subring.center R) (he : IsIdempotentElem e)
    (L : Ideal he.Corner) : liftCornerIdeal hcent he L ≃+ L where
  toFun x := ⟨he.compress x.1, by
    rcases x.2 with ⟨y, hy, hyx⟩
    rwa [show he.compress x.1 = y by rw [← hyx, he.compress_val y]]⟩
  invFun y := ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    rcases x.2 with ⟨y, _, hyx⟩; change (he.compress x.1).1 = x.1; rw [← hyx, he.compress_val y]
  right_inv y := Subtype.ext (he.compress_val y.1)
  map_add' x₁ x₂ := Subtype.ext (he.compress_add x₁.1 x₂.1)

private theorem liftCornerIdealEquiv_smul {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) (L : Ideal he.Corner) (a : R) (x : liftCornerIdeal hcent he L) :
    liftCornerIdealEquiv hcent he L (a • x) =
      centralIdempotentProj hcent he a • liftCornerIdealEquiv hcent he L x := by
  apply Subtype.ext; apply Subtype.ext
  rcases x.2 with ⟨y, _, hyx⟩
  change (he.compress (a * x.1)).1 = (centralIdempotentProj hcent he a * he.compress x.1).1
  rw [← hyx, he.compress_val y, IsIdempotentElem.Corner.val_mul,
    centralIdempotentProj_apply, he.val_compress, he.val_compress]
  calc e * (a * y.1) * e = e * a * (y.1 * e) := by simp only [mul_assoc]
    _ = e * a * (e * y.1) := by rw [he.corner_val_mul y, he.mul_corner_val y]
    _ = (e * a * e) * y.1 := by simp only [mul_assoc]

private theorem liftCornerIdealEquiv_symm_smul {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) (L : Ideal he.Corner) (c : he.Corner) (y : L) :
    (liftCornerIdealEquiv hcent he L).symm (c • y) =
      c.1 • (liftCornerIdealEquiv hcent he L).symm y :=
  Subtype.ext (IsIdempotentElem.Corner.val_mul c y.1)

private theorem isSimpleModule_liftCornerIdeal {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) (L : Ideal he.Corner) [hL : IsSimpleModule he.Corner L] :
    IsSimpleModule R (liftCornerIdeal hcent he L) := by
  let π := centralIdempotentProj hcent he
  have : RingHomSurjective π := ⟨centralIdempotentProj_surjective hcent he⟩
  let l : liftCornerIdeal hcent he L →ₛₗ[π] L :=
    { toFun := liftCornerIdealEquiv hcent he L
      map_add' := map_add _
      map_smul' := liftCornerIdealEquiv_smul hcent he L }
  have hl : Function.Bijective l := (liftCornerIdealEquiv hcent he L).bijective
  exact (@LinearMap.isSimpleModule_iff_of_bijective R he.Corner _ _
    (liftCornerIdeal hcent he L) _ _ L _ _ π ⟨centralIdempotentProj_surjective hcent he⟩ l
    hl).mpr hL

private def endLiftCornerIdealRingEquiv {e : R} (hcent : e ∈ Subring.center R)
    (he : IsIdempotentElem e) (L : Ideal he.Corner) :
    Module.End he.Corner L ≃+* Module.End R (liftCornerIdeal hcent he L) where
  toFun φ :=
    { toFun := fun x ↦
        (liftCornerIdealEquiv hcent he L).symm (φ (liftCornerIdealEquiv hcent he L x))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun a x ↦ by
        rw [liftCornerIdealEquiv_smul hcent he L a x, map_smul,
          liftCornerIdealEquiv_symm_smul hcent he L]
        apply Subtype.ext
        change (centralIdempotentProj hcent he a).1 * (φ (liftCornerIdealEquiv hcent he L x)).1.1 =
          a * (φ (liftCornerIdealEquiv hcent he L x)).1.1
        rw [centralIdempotentProj_apply, he.val_compress]
        have h1 := he.mul_corner_val (φ (liftCornerIdealEquiv hcent he L x)).1
        have hc : a * e = e * a := Subring.mem_center_iff.mp hcent a
        calc e * a * e * (φ _).1.1 = e * a * (e * (φ _).1.1) := by rw [mul_assoc]
          _ = e * a * (φ _).1.1 := by rw [h1]
          _ = a * e * (φ _).1.1 := by rw [hc]
          _ = a * (e * (φ _).1.1) := by rw [mul_assoc]
          _ = a * (φ _).1.1 := by rw [h1] }
  invFun ψ :=
    { toFun := fun y ↦
        liftCornerIdealEquiv hcent he L (ψ ((liftCornerIdealEquiv hcent he L).symm y))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun c y ↦ by
        rw [liftCornerIdealEquiv_symm_smul hcent he L c y, map_smul,
          liftCornerIdealEquiv_smul hcent he L c.1]
        have hpc : centralIdempotentProj hcent he c.1 = c := he.compress_val c
        rw [hpc]
        simp only [RingHom.id_apply] }
  left_inv _ := LinearMap.ext fun _ ↦ by simp
  right_inv _ := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp

end CornerIdealLifting

namespace IsSemisimpleRing

/-- **Full Semisimple Artin–Wedderburn Theorem via Isotypic Idempotents and Rieffel's Proof**:
Every semisimple ring `R` is isomorphic to a finite direct product of matrix rings over the
opposite division rings `(Module.End R (S i))ᵐᵒᵖ` of pairwise non-isomorphic minimal left ideals
`S i` of `R`. -/
theorem rieffel_piMatrixOverDivRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Ideal R),
      (∀ i, NeZero (n i)) ∧
      (∀ i, IsSimpleModule R (S i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) ∧
      Nonempty (R ≃+* ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ) := by
  classical
  obtain ⟨r, e, he, _, hcent, _, _, hortho, _, _, _, _, _, _, hcorners, ⟨hprod⟩⟩ :=
    isotypicComponents_centralBlockIdempotents R
  have hblock : ∀ i : Fin r, ∃ (ni : ℕ) (_ : NeZero ni) (Li : Ideal (he.idem i).Corner)
      (_ : IsSimpleModule (he.idem i).Corner Li),
      Nonempty ((he.idem i).Corner ≃+*
        Matrix (Fin ni) (Fin ni) (Module.End (he.idem i).Corner Li)ᵐᵒᵖ) := fun i ↦ by
    have : IsSimpleRing (he.idem i).Corner := (hcorners i).1
    have : IsSemisimpleRing (he.idem i).Corner := (hcorners i).2
    have : IsArtinianRing (he.idem i).Corner :=
      IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mp inferInstance
    exact IsSimpleRing.rieffel_simpleArtinian_matrixOverDivRing (he.idem i).Corner
  choose n hn L hL hblock_iso using hblock
  let S : Fin r → Ideal R := fun i ↦ liftCornerIdeal (hcent i) (he.idem i) (L i)
  have hS_simp : ∀ i, IsSimpleModule R (S i) := fun i ↦ by
    have : IsSimpleModule (he.idem i).Corner (L i) := hL i
    exact isSimpleModule_liftCornerIdeal (hcent i) (he.idem i) (L i)
  have hS_noniso : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j := by
    intro i j ⟨φ⟩
    by_contra hij
    have : IsSimpleModule R (S i) := hS_simp i
    have : Nontrivial (S i) := IsSimpleModule.nontrivial R (S i)
    obtain ⟨x, hx_ne⟩ := exists_ne (0 : S i)
    have hact_i : e i • x = x := by
      apply Subtype.ext
      rcases x.2 with ⟨y, _, hyx⟩
      change e i * x.1 = x.1
      rw [← hyx]
      exact (he.idem i).mul_corner_val y
    have hact_j : e i • φ x = 0 := by
      apply Subtype.ext
      rcases (φ x).2 with ⟨z, _, hzx⟩
      change e i * (φ x).1 = 0
      rw [← hzx, ← (he.idem j).mul_corner_val z, ← mul_assoc, hortho hij, zero_mul]
    have hφx : φ x = 0 := by
      calc φ x = φ (e i • x) := by rw [hact_i]
        _ = e i • φ x := φ.map_smul (e i) x
        _ = 0 := hact_j
    exact hx_ne (φ.injective (by rw [hφx, map_zero]))
  let blockEquiv : ∀ i : Fin r,
      (he.idem i).Corner ≃+* Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ := fun i ↦
    (hblock_iso i).some.trans
      (endLiftCornerIdealRingEquiv (hcent i) (he.idem i) (L i)).op.mapMatrix
  exact ⟨r, n, S, hn, hS_simp, hS_noniso, ⟨hprod.trans (RingEquiv.piCongrRight blockEquiv)⟩⟩

end IsSemisimpleRing

namespace Ring

/-- **Uniqueness of Artin–Wedderburn blocks**:
Any two matrix-over-division-ring decompositions of a ring `R` have the same number of blocks,
and the matrix sizes and division rings agree up to a permutation of blocks and ring
isomorphisms. -/
theorem wedderburnArtin_blocks_unique {R : Type u} [Ring R] {r s : ℕ}
    {m : Fin r → ℕ} {n : Fin s → ℕ} [∀ i, NeZero (m i)] [∀ j, NeZero (n j)]
    {D : Fin r → Type*} {E : Fin s → Type*}
    [∀ i, DivisionRing (D i)] [∀ j, DivisionRing (E j)]
    (f : R ≃+* ∀ i : Fin r, Matrix (Fin (m i)) (Fin (m i)) (D i))
    (g : R ≃+* ∀ j : Fin s, Matrix (Fin (n j)) (Fin (n j)) (E j)) :
    r = s ∧ ∃ σ : Fin r ≃ Fin s, ∀ i, m i = n (σ i) ∧ Nonempty (D i ≃+* E (σ i)) := by
  have : ∀ i, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (m i))⟩⟩
  have : ∀ j, Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (n j))⟩⟩
  obtain ⟨σ, hσ⟩ := RingEquiv.wedderburn_blocks_unique f g
  have hrs : r = s := by
    simpa [Fintype.card_fin] using Fintype.card_congr σ
  refine ⟨hrs, σ, fun i ↦ ?_⟩
  obtain ⟨hcard, hiso⟩ := hσ i
  simpa [Fintype.card_fin] using And.intro hcard hiso

end Ring

/-! ### 4. Right–Left Symmetry of Semisimple Rings -/

namespace IsSemisimpleRing

section RightLeftSymmetry

/-- Double opposite ring isomorphism `Aᵐᵒᵖᵐᵒᵖ ≃+* A`. -/
private def mulOppositeOpRingEquiv (A : Type*) [Semiring A] : Aᵐᵒᵖᵐᵒᵖ ≃+* A where
  toFun x := x.unop.unop
  invFun x := MulOpposite.op (MulOpposite.op x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical `Rᵐᵒᵖ`-linear equivalence between `R` (with its right multiplication action) and
`Rᵐᵒᵖ` (with its regular left action). -/
private def rightSelfLinearEquivMulOpposite (R : Type u) [Ring R] :
    R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change MulOpposite.op (x * r.unop) = r * MulOpposite.op x
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

/-- Order isomorphisms preserve `iSupIndep`. -/
private theorem iSupIndep_map_orderIso {α β ι : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) {f : ι → α} (hf : iSupIndep f) :
    iSupIndep (fun i ↦ e (f i)) := by
  intro i
  dsimp only
  have h1 : (⨆ j, ⨆ (_ : j ≠ i), e (f j)) = e (⨆ j, ⨆ (_ : j ≠ i), f j) := by
    rw [map_iSup e]
    refine iSup_congr fun j ↦ ?_
    rw [map_iSup e]
  rw [h1, disjoint_iff, ← map_inf e, disjoint_iff.mp (hf i), map_bot]

/-- **Right–left symmetry of semisimplicity**: `R` is (left) semisimple if and only if `Rᵐᵒᵖ` is
(left) semisimple, i.e., `R` is right semisimple. -/
theorem iff_mulOpposite (R : Type u) [Ring R] :
    IsSemisimpleRing R ↔ IsSemisimpleRing Rᵐᵒᵖ :=
  isSemisimpleRing_mulOpposite_iff.symm

/-- A ring `R` is semisimple if and only if `R` is semisimple as a right `R`-module
(`Module Rᵐᵒᵖ R`). -/
theorem iff_isSemisimpleModule_mulOpposite (R : Type u) [Ring R] :
    IsSemisimpleRing R ↔ IsSemisimpleModule Rᵐᵒᵖ R :=
  (iff_mulOpposite R).trans (rightSelfLinearEquivMulOpposite R).isSemisimpleModule_iff.symm

/-- A ring `R` is semisimple if and only if `R` is a finite internal direct sum of minimal right
ideals (`Submodule Rᵐᵒᵖ R`). -/
theorem iff_finiteDirectSum_minimalRightIdeals (R : Type u) [Ring R] :
    IsSemisimpleRing R ↔
      ∃ (n : ℕ) (I : Fin n → Submodule Rᵐᵒᵖ R),
        (∀ i, IsSimpleModule Rᵐᵒᵖ (I i)) ∧ iSupIndep I ∧ iSup I = ⊤ := by
  rw [iff_mulOpposite R, iff_finiteDirectSum_minimalLeftIdeals Rᵐᵒᵖ]
  let e := rightSelfLinearEquivMulOpposite R
  let e_ord : Submodule Rᵐᵒᵖ R ≃o Ideal Rᵐᵒᵖ := Submodule.orderIsoMapComap e
  constructor
  · rintro ⟨n, L, hsimp, hindep, htop⟩
    refine ⟨n, fun i ↦ e_ord.symm (L i), ?_, ?_, ?_⟩
    · intro i
      have hli : (e_ord.symm (L i)) ≃ₗ[Rᵐᵒᵖ] L i := e.submoduleMap (e_ord.symm (L i)) |>.trans
        (LinearEquiv.ofEq _ _ (e_ord.apply_symm_apply (L i)))
      exact hli.isSimpleModule_iff.mpr (hsimp i)
    · exact iSupIndep_map_orderIso e_ord.symm hindep
    · rw [← map_iSup e_ord.symm, htop, map_top]
  · rintro ⟨n, I, hsimp, hindep, htop⟩
    refine ⟨n, fun i ↦ e_ord (I i), ?_, ?_, ?_⟩
    · intro i
      exact (e.submoduleMap (I i)).isSimpleModule_iff.mp (hsimp i)
    · exact iSupIndep_map_orderIso e_ord hindep
    · rw [← map_iSup e_ord, htop, map_top]

/-- Canonical ring isomorphism `(Matrix n n A)ᵐᵒᵖ ≃+* Matrix n n Aᵐᵒᵖ` via transpose. -/
private def matrixMulOppositeRingEquiv (n : Type*) [Fintype n]
    (A : Type*) [Semiring A] :
    (Matrix n n A)ᵐᵒᵖ ≃+* Matrix n n Aᵐᵒᵖ where
  toFun M := Matrix.of fun i j ↦ MulOpposite.op (M.unop j i)
  invFun M := MulOpposite.op (Matrix.of fun i j ↦ (M j i).unop)
  left_inv M := MulOpposite.unop_injective (by ext i j; rfl)
  right_inv M := by ext i j; rfl
  map_mul' M₁ M₂ := by
    ext i j
    simp only [Matrix.of_apply, MulOpposite.unop_mul, Matrix.mul_apply, Finset.op_sum]
    exact Finset.sum_congr rfl fun k _ ↦ MulOpposite.op_mul _ _
  map_add' _ _ := by ext i j; rfl

/-- The opposite ring `Rᵐᵒᵖ` of a semisimple ring `R` decomposes explicitly as a finite product
of matrix rings over the division rings `Module.End R (S i)` corresponding to minimal left ideals
of `R`. -/
theorem mulOpposite_ringEquiv_piMatrixOverDivRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Ideal R),
      (∀ i, NeZero (n i)) ∧
      (∀ i, IsSimpleModule R (S i)) ∧
      Nonempty (Rᵐᵒᵖ ≃+* ∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))) := by
  obtain ⟨r, n, S, hn, hS, _, ⟨e⟩⟩ := rieffel_piMatrixOverDivRing R
  let e_op : Rᵐᵒᵖ ≃+* (∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ)ᵐᵒᵖ :=
    e.op
  let e_pi : (∀ i : Fin r, Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ)ᵐᵒᵖ ≃+*
      ∀ i : Fin r, (Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun f i ↦ MulOpposite.op (f.unop i)
      invFun := fun g ↦ MulOpposite.op fun i ↦ (g i).unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e_mat : ∀ i : Fin r,
      (Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ)ᵐᵒᵖ ≃+*
        Matrix (Fin (n i)) (Fin (n i)) (Module.End R (S i)) := fun i ↦
    (matrixMulOppositeRingEquiv (Fin (n i)) (Module.End R (S i))ᵐᵒᵖ).trans
      (mulOppositeOpRingEquiv (Module.End R (S i))).mapMatrix
  exact ⟨r, n, S, hn, hS, ⟨(e_op.trans e_pi).trans (RingEquiv.piCongrRight e_mat)⟩⟩

end RightLeftSymmetry

end IsSemisimpleRing

/-! ### 5. Concrete Positive and Negative Witnesses -/

namespace Matrix

/-- Non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℚ` is a simple, Artinian, semisimple ring. -/
theorem isSimpleRing_and_isArtinianRing_fin_two_rat :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  have : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  have : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  have : IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mp inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Multi-block non-vacuity witness: `Matrix (Fin 2) (Fin 2) ℚ × ℚ` is semisimple with two
distinct simple blocks, hence not simple. -/
theorem isSemisimpleRing_and_not_isSimpleRing_fin_two_rat_prod_rat :
    IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ × ℚ) ∧
      ¬ IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ × ℚ) := by
  refine ⟨inferInstance, fun hsimp ↦ ?_⟩
  let f : Matrix (Fin 2) (Fin 2) ℚ × ℚ →+* ℚ := RingHom.snd _ _
  have hinj : Function.Injective f := RingHom.injective f
  have h10 : f (1, 0) = f (0, 0) := rfl
  have heq := hinj h10
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := congrArg Prod.fst heq
  exact one_ne_zero h1

end Matrix

namespace ZMod

/-- Negative witness: `ZMod 4` is not a semisimple ring (the nilpotent ideal `(2)` is not
generated by an idempotent). -/
theorem not_isSemisimpleRing_four : ¬ IsSemisimpleRing (ZMod 4) := by
  intro hss
  obtain ⟨e, he_idem, he_span⟩ :=
    IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(2 : ZMod 4)})
  have h2_mem : (2 : ZMod 4) ∈ Ideal.span {e} := by
    rw [← he_span]
    exact Ideal.subset_span rfl
  have he_mem : e ∈ Ideal.span {(2 : ZMod 4)} := by
    rw [he_span]
    exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h2_mem he_mem
  have hidem_01 : ∀ x : ZMod 4, x * x = x → x = 0 ∨ x = 1 := by decide
  rcases hidem_01 e he_idem with rfl | rfl
  · obtain ⟨c, hc⟩ := h2_mem
    rw [zero_mul] at hc
    exact absurd hc (by decide)
  · obtain ⟨c, hc⟩ := he_mem
    have hno : ∀ y : ZMod 4, (1 : ZMod 4) ≠ 2 * y := by decide
    exact hno c hc

end ZMod
