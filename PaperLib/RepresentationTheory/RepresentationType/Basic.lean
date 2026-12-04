/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.CategoryTheory.Skeletal
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Representation Type, Superdecomposability, Generic Modules, and Free Algebras

This module develops foundational Layer 3 infrastructure for representation type of rings and
algebras over a field, focusing on:

1. **Superdecomposable modules** (`Module.IsSuperdecomposable`): nonzero modules having no
   indecomposable direct summand, characterized both submodule-theoretically (every nonzero direct
   summand splits nontrivially) and idempotent-theoretically (every nonzero idempotent in the
   endomorphism ring dominates a strictly smaller nonzero idempotent). In particular,
   superdecomposability is an invariant of the endomorphism ring up to ring isomorphism, excludes
   direct sums of indecomposable modules, and excludes Artinian and finite-dimensional modules.
2. **Generic modules** (`Module.IsGeneric`): indecomposable infinite-dimensional modules over a
   `k`-algebra `A` that have finite length (both Noetherian and Artinian) over their endomorphism
   ring `Module.End A M`. Includes transfer along `A`-linear equivalences and the canonical
   positive witness `RatFunc k` over `k[X]`, alongside the negative witness `k` over `k`.
3. **The four representation-finiteness conditions `(RF1)`–`(RF4)`**:
   - `Algebra.IsPureSemisimple` (`RF1`): every `A`-module is a direct sum of indecomposables;
   - `Algebra.EveryIndecomposableFiniteDimensional` (`RF2`): every indecomposable `A`-module is
     finite-dimensional over `k`;
   - `Algebra.IsRepresentationFinite` (`RF3`): finitely many isomorphism classes of
     finite-dimensional indecomposable `A`-modules;
   - `Algebra.HasFinitelyManyIndecomposables` (`RF4`): finitely many isomorphism classes of all
     indecomposable `A`-modules;
   together with `Algebra.HasFiniteIndecomposableDirectSum`,
   all unconditional implications among `(RF1)`–`(RF4)`, and the unconditional field base case.
4. **Superdecomposable injective envelopes of the free algebra `FreeAlgebra k (Fin 2)`**:
   the two-loop quiver `TauCeti.Quiver.TwoLoop`, the `k`-algebra isomorphism
   `FreeAlgebra.twoLoopPathAlgebraAlgEquiv : FreeAlgebra k (Fin 2) ≃ₐ[k] pathAlgebra k TwoLoop`,
   disjointness of the left ideals `A·(X·a)` and `A·(Y·a)` (`FreeAlgebra.disjoint_leftIdeal_X_Y`),
   and the proof that every injective envelope of `FreeAlgebra k (Fin 2)` as a left module over
   itself is superdecomposable (`TauCeti.IsInjectiveEnvelope.isSuperdecomposable_freeAlgebra`).

## Main declarations

- `Module.IsSuperdecomposable`, `Module.isSuperdecomposable_iff_exists_nontrivial_compl`,
  `Module.isSuperdecomposable_iff_forall_idempotent`,
  `Module.isSuperdecomposable_iff_of_endRingEquiv`,
  `Module.not_isSuperdecomposable_of_directSum_isIndecomposable`,
  `Module.IsSuperdecomposable.not_isArtinian`,
  `Module.IsSuperdecomposable.not_finiteDimensional`
- `Module.IsGeneric`, `Module.IsGeneric.of_linearEquiv`, `Module.ratFunc_linearMap_eq_mulLeft`,
  `Module.isGeneric_ratFunc_polynomial`
- `Algebra.IsPureSemisimple`, `Algebra.EveryIndecomposableFiniteDimensional`,
  `Algebra.IsRepresentationFinite`, `Algebra.HasFinitelyManyIndecomposables`,
  `Algebra.HasFiniteIndecomposableDirectSum`, `Algebra.hasFiniteIndecomposableDirectSum_self`
- `TauCeti.Quiver.TwoLoop`, `FreeAlgebra.twoLoopPathAlgebraAlgEquiv`,
  `FreeAlgebra.disjoint_leftIdeal_X_Y`,
  `TauCeti.IsInjectiveEnvelope.isSuperdecomposable_freeAlgebra`,
  `FreeAlgebra.exists_isSuperdecomposable`
-/

public section

open CategoryTheory DirectSum
open scoped ModuleCat Polynomial

universe u v w

/-! ### Superdecomposable Modules -/

namespace Module

section Superdecomposable

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A left `R`-module `M` is **superdecomposable** if it is nonzero and admits no indecomposable
direct summand. -/
def IsSuperdecomposable : Prop :=
  Nontrivial M ∧
    ∀ N : Submodule R M, (∃ P : Submodule R M, IsCompl N P) → ¬ TauCeti.IsIndecomposableModule R N

variable {R M}

theorem isSuperdecomposable_def :
    IsSuperdecomposable R M ↔
      Nontrivial M ∧
        ∀ N : Submodule R M, (∃ P : Submodule R M, IsCompl N P) →
          ¬ TauCeti.IsIndecomposableModule R N :=
  Iff.rfl

@[simp, grind =]
theorem isSuperdecomposable_iff :
    IsSuperdecomposable R M ↔
      Nontrivial M ∧
        ∀ N : Submodule R M, (∃ P : Submodule R M, IsCompl N P) →
          ¬ TauCeti.IsIndecomposableModule R N :=
  Iff.rfl

theorem IsSuperdecomposable.nontrivial (h : IsSuperdecomposable R M) : Nontrivial M :=
  h.1

theorem IsSuperdecomposable.not_isIndecomposableModule_of_isCompl (h : IsSuperdecomposable R M)
    {N P : Submodule R M} (hNP : IsCompl N P) : ¬ TauCeti.IsIndecomposableModule R N :=
  h.2 N ⟨P, hNP⟩

/-- A superdecomposable module is in particular not indecomposable. -/
theorem IsSuperdecomposable.not_isIndecomposableModule (h : IsSuperdecomposable R M) :
    ¬ TauCeti.IsIndecomposableModule R M := fun hM ↦
  h.2 ⊤ ⟨⊥, isCompl_top_bot⟩ (hM.of_linearEquiv Submodule.topEquiv.symm)

/-- A module is superdecomposable if and only if it is nonzero and every nonzero direct summand
decomposes into two nonzero complementary submodules. -/
theorem isSuperdecomposable_iff_exists_nontrivial_compl :
    IsSuperdecomposable R M ↔
      Nontrivial M ∧
        ∀ N : Submodule R M, (∃ P : Submodule R M, IsCompl N P) → N ≠ ⊥ →
          ∃ A B : Submodule R N, IsCompl A B ∧ A ≠ ⊥ ∧ B ≠ ⊥ := by
  rw [isSuperdecomposable_iff]
  refine and_congr_right fun _ ↦ ⟨fun h N hN hNne ↦ ?_, fun h N hN hNind ↦ ?_⟩
  · have hnot := h N hN
    rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl] at hnot
    have hnt : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hNne
    push Not at hnot
    exact hnot hnt
  · have hNne : N ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hNind.nontrivial
    obtain ⟨A, B, hAB, hAne, hBne⟩ := h N hN hNne
    rcases hNind.eq_bot_or_eq_bot hAB with rfl | rfl
    · exact hAne rfl
    · exact hBne rfl

private theorem nontrivial_end_iff_nontrivial :
    Nontrivial (Module.End R M) ↔ Nontrivial M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton (Module.End R M) := ⟨fun f g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
    exact not_subsingleton (Module.End R M) this
  · refine nontrivial_of_ne (1 : Module.End R M) 0 fun h10 ↦ ?_
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have hx' : (1 : Module.End R M) x = (0 : Module.End R M) x := DFunLike.congr_fun h10 x
    simp only [one_apply_eq_self, LinearMap.zero_apply] at hx'
    exact hx hx'

/-- An idempotent endomorphism `e` of `M` splits off an indecomposable direct summand `range e`
if and only if `e ≠ 0` and no nonzero idempotent strictly below `e` exists in `Module.End R M`. -/
private theorem isIndecomposableModule_range_iff_idempotent {e : Module.End R M}
    (he : IsIdempotentElem e) :
    TauCeti.IsIndecomposableModule R (LinearMap.range e) ↔
      e ≠ 0 ∧ ∀ e' : Module.End R M, IsIdempotentElem e' →
        e' * e = e' → e * e' = e' → e' = 0 ∨ e' = e := by
  have he_self : ∀ x ∈ LinearMap.range e, e x = x := by
    rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun he y
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    Submodule.nontrivial_iff_ne_bot, ne_eq, LinearMap.range_eq_bot]
  refine and_congr_right fun _ ↦ ⟨fun h e' he' hright hleft ↦ ?_, fun h f hf ↦ ?_⟩
  · let f : Module.End R (LinearMap.range e) :=
      { toFun := fun z ↦ ⟨e' z.1, by
          have : e (e' z.1) = e' z.1 := DFunLike.congr_fun hleft z.1
          exact ⟨e' z.1, this⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e' x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e' r x.1) }
    have hf : IsIdempotentElem f := LinearMap.ext fun z ↦
      Subtype.ext (DFunLike.congr_fun he' z.1)
    rcases h f hf with hf0 | hf1
    · left
      refine LinearMap.ext fun m ↦ ?_
      have h1 : e' (e m) = e' m := DFunLike.congr_fun hright m
      have h2 : f ⟨e m, ⟨m, rfl⟩⟩ = 0 := DFunLike.congr_fun hf0 ⟨e m, ⟨m, rfl⟩⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
    · right
      refine LinearMap.ext fun m ↦ ?_
      have h1 : e' (e m) = e' m := DFunLike.congr_fun hright m
      have h2 : f ⟨e m, ⟨m, rfl⟩⟩ = ⟨e m, ⟨m, rfl⟩⟩ := DFunLike.congr_fun hf1 ⟨e m, ⟨m, rfl⟩⟩
      exact h1.symm.trans (congrArg Subtype.val h2)
  · let e' : Module.End R M := (LinearMap.range e).subtype ∘ₗ f ∘ₗ e.rangeRestrict
    have he'_on : ∀ z : LinearMap.range e, e' z.1 = (f z).1 := by
      intro z
      have hrz : e.rangeRestrict z.1 = z := Subtype.ext (he_self z.1 z.2)
      simp [e', hrz]
    have he'_idem : IsIdempotentElem e' := LinearMap.ext fun m ↦ by
      change e' (e' m) = e' m
      have h1 : e' m = (f (e.rangeRestrict m)).1 := rfl
      rw [h1, he'_on]
      exact congrArg Subtype.val (DFunLike.congr_fun hf (e.rangeRestrict m))
    have hright : e' * e = e' := LinearMap.ext fun m ↦ by
      change e' (e m) = e' m
      have hr : e.rangeRestrict (e m) = e.rangeRestrict m :=
        Subtype.ext (DFunLike.congr_fun he m)
      simp [e', hr]
    have hleft : e * e' = e' := LinearMap.ext fun m ↦ he_self _ (f (e.rangeRestrict m)).2
    rcases h e' he'_idem hright hleft with h0 | h1
    · left
      refine LinearMap.ext fun z ↦ Subtype.ext ?_
      rw [← he'_on z, h0, LinearMap.zero_apply, LinearMap.zero_apply, Submodule.coe_zero]
    · right
      refine LinearMap.ext fun z ↦ Subtype.ext ?_
      rw [← he'_on z, h1, he_self z.1 z.2, one_apply_eq_self]

/-- **Idempotent characterization of superdecomposability**: a module `M` is superdecomposable if
and only if `Module.End R M` is nontrivial and every nonzero idempotent `e ∈ Module.End R M`
dominates an idempotent `e'` strictly between `0` and `e` (`e' * e = e' = e * e'`). -/
theorem isSuperdecomposable_iff_forall_idempotent :
    IsSuperdecomposable R M ↔
      Nontrivial (Module.End R M) ∧
        ∀ e : Module.End R M, IsIdempotentElem e → e ≠ 0 →
          ∃ e' : Module.End R M, IsIdempotentElem e' ∧
            e' * e = e' ∧ e * e' = e' ∧ e' ≠ 0 ∧ e' ≠ e := by
  rw [isSuperdecomposable_iff, nontrivial_end_iff_nontrivial]
  refine and_congr_right fun _ ↦ ⟨fun h e he hene ↦ ?_, fun h N ⟨P, hNP⟩ hNind ↦ ?_⟩
  · have hnot : ¬ TauCeti.IsIndecomposableModule R (LinearMap.range e) :=
      h (LinearMap.range e) ⟨LinearMap.ker e, LinearMap.IsIdempotentElem.isCompl he⟩
    rw [isIndecomposableModule_range_iff_idempotent he] at hnot
    push Not at hnot
    obtain ⟨e', he', hr, hl, h0, h1⟩ := hnot hene
    exact ⟨e', he', hr, hl, h0, h1⟩
  · let e : Module.End R M := N.projection P hNP
    have he : IsIdempotentElem e := Submodule.isIdempotentElem_projection hNP
    have hrange : LinearMap.range e = N := Submodule.range_projection hNP
    have hind_range : TauCeti.IsIndecomposableModule R (LinearMap.range e) :=
      hNind.of_linearEquiv (LinearEquiv.ofEq N (LinearMap.range e) hrange.symm)
    rw [isIndecomposableModule_range_iff_idempotent he] at hind_range
    obtain ⟨e', he', hr, hl, h0, h1⟩ := h e he hind_range.1
    rcases hind_range.2 e' he' hr hl with rfl | rfl
    · exact h0 rfl
    · exact h1 rfl

/-- **Endomorphism-ring invariance of superdecomposability**: two modules with isomorphic
endomorphism rings are simultaneously superdecomposable or not. -/
theorem isSuperdecomposable_iff_of_endRingEquiv {S : Type*} [Ring S] {N : Type*}
    [AddCommGroup N] [Module S N] (e : Module.End R M ≃+* Module.End S N) :
    IsSuperdecomposable R M ↔ IsSuperdecomposable S N := by
  rw [isSuperdecomposable_iff_forall_idempotent, isSuperdecomposable_iff_forall_idempotent]
  refine and_congr e.toEquiv.nontrivial_congr ⟨fun h f hf hf0 ↦ ?_, fun h f hf hf0 ↦ ?_⟩
  · have hinv : IsIdempotentElem (e.symm f) := by
      change e.symm f * e.symm f = e.symm f
      rw [← map_mul, hf]
    have hinv0 : e.symm f ≠ 0 := fun hz ↦ hf0 (by simpa using congrArg e hz)
    obtain ⟨g, hg, hgr, hgl, hg0, hgf⟩ := h (e.symm f) hinv hinv0
    refine ⟨e g, by change e g * e g = e g; rw [← map_mul, hg], ?_, ?_, ?_, ?_⟩
    · calc e g * f = e g * e (e.symm f) := by rw [e.apply_symm_apply]
        _ = e (g * e.symm f) := (map_mul e _ _).symm
        _ = e g := congrArg e hgr
    · calc f * e g = e (e.symm f) * e g := by rw [e.apply_symm_apply]
        _ = e (e.symm f * g) := (map_mul e _ _).symm
        _ = e g := congrArg e hgl
    · exact fun hz ↦ hg0 (e.injective (hz.trans (map_zero e).symm))
    · exact fun hz ↦ hgf (e.injective (hz.trans (e.apply_symm_apply f).symm))
  · have hfwd : IsIdempotentElem (e f) := by
      change e f * e f = e f
      rw [← map_mul, hf]
    have hfwd0 : e f ≠ 0 := fun hz ↦ hf0 (e.injective (hz.trans (map_zero e).symm))
    obtain ⟨g, hg, hgr, hgl, hg0, hgf⟩ := h (e f) hfwd hfwd0
    refine ⟨e.symm g, by change e.symm g * e.symm g = e.symm g; rw [← map_mul, hg], ?_, ?_, ?_, ?_⟩
    · calc e.symm g * f = e.symm g * e.symm (e f) := by rw [e.symm_apply_apply]
        _ = e.symm (g * e f) := (map_mul e.symm _ _).symm
        _ = e.symm g := congrArg e.symm hgr
    · calc f * e.symm g = e.symm (e f) * e.symm g := by rw [e.symm_apply_apply]
        _ = e.symm (e f * g) := (map_mul e.symm _ _).symm
        _ = e.symm g := congrArg e.symm hgl
    · exact fun hz ↦ hg0 (e.symm.injective (hz.trans (map_zero e.symm).symm))
    · exact fun hz ↦ hgf (e.symm.injective (hz.trans (e.symm_apply_apply f).symm))

/-- Superdecomposability transfers along a linear equivalence. -/
theorem IsSuperdecomposable.of_linearEquiv {N : Type w} [AddCommGroup N] [Module R N]
    (h : IsSuperdecomposable R M) (e : M ≃ₗ[R] N) : IsSuperdecomposable R N :=
  (isSuperdecomposable_iff_of_endRingEquiv e.conjRingEquiv).mp h

/-- Superdecomposability is invariant under linear equivalence. -/
theorem isSuperdecomposable_iff_of_linearEquiv {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsSuperdecomposable R M ↔ IsSuperdecomposable R N :=
  isSuperdecomposable_iff_of_endRingEquiv e.conjRingEquiv

/-- No module isomorphic to a direct sum of indecomposable modules is superdecomposable. -/
theorem not_isSuperdecomposable_of_directSum_isIndecomposable {ι : Type*}
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hN : ∀ i, TauCeti.IsIndecomposableModule R (N i))
    (e : M ≃ₗ[R] ⨁ i, N i) : ¬ IsSuperdecomposable R M := by
  classical
  intro hM
  have hsum : IsSuperdecomposable R (⨁ i, N i) := hM.of_linearEquiv e
  have hnt : Nontrivial (⨁ i, N i) := hsum.nontrivial
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have : Subsingleton (⨁ i, N i) := inferInstance
    exact not_subsingleton (⨁ i, N i) this
  obtain ⟨i₀⟩ := hne
  let p : Module.End R (⨁ i, N i) :=
    (DirectSum.lof R ι N i₀).comp (DirectSum.component R ι N i₀)
  have hp : IsIdempotentElem p := LinearMap.ext fun x ↦ by
    change DirectSum.lof R ι N i₀ (DirectSum.component R ι N i₀
      (DirectSum.lof R ι N i₀ (DirectSum.component R ι N i₀ x))) =
      DirectSum.lof R ι N i₀ (DirectSum.component R ι N i₀ x)
    rw [DirectSum.component.lof_self]
  have hrange : LinearMap.range p = LinearMap.range (DirectSum.lof R ι N i₀) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨DirectSum.component R ι N i₀ x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨DirectSum.lof R ι N i₀ y, ?_⟩
      change DirectSum.lof R ι N i₀ (DirectSum.component R ι N i₀ (DirectSum.lof R ι N i₀ y)) = _
      rw [DirectSum.component.lof_self]
  have hind : TauCeti.IsIndecomposableModule R (LinearMap.range p) := by
    have heq := LinearEquiv.ofInjective (DirectSum.lof R ι N i₀) DFinsupp.single_injective
    exact (hN i₀).of_linearEquiv (heq.trans (LinearEquiv.ofEq _ _ hrange.symm))
  exact hsum.not_isIndecomposableModule_of_isCompl (LinearMap.IsIdempotentElem.isCompl hp) hind

/-- No Artinian module is superdecomposable (by existence of an indecomposable direct-sum
decomposition). -/
theorem IsSuperdecomposable.not_isArtinian (h : IsSuperdecomposable R M) : ¬ IsArtinian R M := by
  intro hArt
  obtain ⟨s, hs, ⟨e⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := R) (M := M)
  exact not_isSuperdecomposable_of_directSum_isIndecomposable (fun i ↦ hs i.1 i.2) e h

/-- No finite-dimensional module over an algebra over a field is superdecomposable. -/
theorem IsSuperdecomposable.not_finiteDimensional {k : Type*} [Field k] [Algebra k R]
    [Module k M] [IsScalarTower k R M] (h : IsSuperdecomposable R M) :
    ¬ FiniteDimensional k M := by
  intro hfd
  have hArtk : IsArtinian k M := inferInstance
  exact h.not_isArtinian (isArtinian_of_tower k hArtk)

end Superdecomposable

/-- Negative `[Nontrivial]` witness: a local ring (in particular, any field) is not
superdecomposable as a module over itself. -/
theorem not_isSuperdecomposable_self (R : Type u) [Ring R] [IsLocalRing R] :
    ¬ IsSuperdecomposable R R :=
  fun h ↦ h.not_isIndecomposableModule (TauCeti.isIndecomposableModule_self R)

/-! ### Generic Modules -/

section Generic

variable (k : Type u) (A : Type v) (M : Type w) [Field k] [Ring A]
  [AddCommGroup M] [Module A M] [Module k M]

/-- A left `A`-module `M` over a `k`-algebra `A` is **generic** if it is indecomposable,
infinite-dimensional over `k`, and of finite length (both Noetherian and Artinian) as a module
over its endomorphism ring `Module.End A M`. -/
def IsGeneric : Prop :=
  TauCeti.IsIndecomposableModule A M ∧
    ¬ FiniteDimensional k M ∧
    IsNoetherian (Module.End A M) M ∧
    IsArtinian (Module.End A M) M

variable {k A M}

theorem isGeneric_def :
    IsGeneric k A M ↔
      TauCeti.IsIndecomposableModule A M ∧
        ¬ FiniteDimensional k M ∧
        IsNoetherian (Module.End A M) M ∧
        IsArtinian (Module.End A M) M :=
  Iff.rfl

@[simp, grind =]
theorem isGeneric_iff :
    IsGeneric k A M ↔
      TauCeti.IsIndecomposableModule A M ∧
        ¬ FiniteDimensional k M ∧
        IsNoetherian (Module.End A M) M ∧
        IsArtinian (Module.End A M) M :=
  Iff.rfl

theorem IsGeneric.isIndecomposableModule (h : IsGeneric k A M) :
    TauCeti.IsIndecomposableModule A M :=
  h.1

theorem IsGeneric.not_finiteDimensional (h : IsGeneric k A M) : ¬ FiniteDimensional k M :=
  h.2.1

theorem IsGeneric.isNoetherian_end (h : IsGeneric k A M) : IsNoetherian (Module.End A M) M :=
  h.2.2.1

theorem IsGeneric.isArtinian_end (h : IsGeneric k A M) : IsArtinian (Module.End A M) M :=
  h.2.2.2

/-- Transporting `Module.End`-submodules along an `A`-linear equivalence `e : M ≃ₗ[A] N` yields
an order isomorphism of submodule lattices. -/
private def endSubmoduleOrderIso {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    Submodule (Module.End A M) M ≃o Submodule (Module.End A N) N where
  toFun U :=
    { carrier := e '' U
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, U.add_mem hx hy, map_add e x y⟩
      zero_mem' := ⟨0, U.zero_mem, map_zero e⟩
      smul_mem' := by
        rintro f _ ⟨x, hx, rfl⟩
        refine ⟨(e.conjRingEquiv.symm f) x, U.smul_mem (e.conjRingEquiv.symm f) hx, ?_⟩
        change e ((e.symm.toLinearMap.comp (f.comp e.toLinearMap)) x) = f (e x)
        simp }
  invFun V :=
    { carrier := e.symm '' V
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, V.add_mem hx hy, map_add e.symm x y⟩
      zero_mem' := ⟨0, V.zero_mem, map_zero e.symm⟩
      smul_mem' := by
        rintro f _ ⟨x, hx, rfl⟩
        refine ⟨(e.conjRingEquiv f) x, V.smul_mem (e.conjRingEquiv f) hx, ?_⟩
        change e.symm ((e.toLinearMap.comp (f.comp e.symm.toLinearMap)) x) = f (e.symm x)
        simp }
  left_inv U := SetLike.ext fun x ↦ by
    change x ∈ e.symm '' (e '' (U : Set M)) ↔ x ∈ U
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [e.symm_apply_apply] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  right_inv V := SetLike.ext fun y ↦ by
    change y ∈ e '' (e.symm '' (V : Set N)) ↔ y ∈ V
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      rw [e.apply_symm_apply] at hxy
      exact hxy ▸ hx
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  map_rel_iff' := by
    intro U₁ U₂
    constructor
    · intro h x hx
      obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
      exact (e.injective hyx) ▸ hy
    · rintro h _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

/-- Genericness transfers along an `A`-linear equivalence. -/
theorem IsGeneric.of_linearEquiv [Algebra k A] [IsScalarTower k A M]
    {N : Type*} [AddCommGroup N] [Module A N]
    [Module k N] [IsScalarTower k A N] (h : IsGeneric k A M) (e : M ≃ₗ[A] N) :
    IsGeneric k A N := by
  let iso : Submodule (Module.End A M) M ≃o Submodule (Module.End A N) N :=
    endSubmoduleOrderIso e
  refine ⟨h.1.of_linearEquiv e, fun hfd ↦ h.2.1 (Module.Finite.equiv (e.restrictScalars k).symm),
    ?_, ?_⟩
  · have hwf : WellFounded ((· > ·) :
        Submodule (Module.End A M) M → Submodule (Module.End A M) M → Prop) :=
      isNoetherian_iff.mp h.2.2.1
    exact isNoetherian_iff.mpr
      (RelHomClass.wellFounded iso.symm.dual.toOrderEmbedding.ltEmbedding hwf)
  · exact RelHomClass.wellFounded iso.symm.toOrderEmbedding.ltEmbedding h.2.2.2

/-- Genericness is invariant under `A`-linear equivalence. -/
theorem isGeneric_iff_of_linearEquiv [Algebra k A] [IsScalarTower k A M]
    {N : Type*} [AddCommGroup N] [Module A N]
    [Module k N] [IsScalarTower k A N] (e : M ≃ₗ[A] N) :
    IsGeneric k A M ↔ IsGeneric k A N :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

end Generic

/-- Negative `[Nontrivial]` witness: a field `k` is finite-dimensional over itself, hence not a
generic `k`-module. -/
theorem not_isGeneric_self (k : Type u) [Field k] : ¬ IsGeneric k k k :=
  fun h ↦ h.2.1 inferInstance

/-- Any `k`-linear endomorphism of `RatFunc k` commuting with multiplication by `RatFunc.X` is
left multiplication by `f 1`. -/
theorem ratFunc_linearMap_eq_mulLeft {k : Type u} [Field k] (f : RatFunc k →ₗ[k] RatFunc k)
    (hX : ∀ x : RatFunc k, f (RatFunc.X * x) = RatFunc.X * f x) (x : RatFunc k) :
    f x = f 1 * x := by
  have hpoly : ∀ (p : k[X]) (y : RatFunc k),
      f (algebraMap k[X] (RatFunc k) p * y) = algebraMap k[X] (RatFunc k) p * f y := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      intro y
      have hCa : algebraMap k[X] (RatFunc k) (Polynomial.C a) * y = a • y := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
          Polynomial.algebraMap_eq]
      have hCf : algebraMap k[X] (RatFunc k) (Polynomial.C a) * f y = a • f y := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
          Polynomial.algebraMap_eq]
      rw [hCa, hCf, map_smul]
    | add p q hp hq =>
      intro y
      rw [map_add, add_mul, map_add, hp, hq, add_mul]
    | monomial n a hn =>
      intro y
      have hmul : algebraMap k[X] (RatFunc k) (Polynomial.C a * Polynomial.X ^ (n + 1)) =
          algebraMap k[X] (RatFunc k) (Polynomial.C a * Polynomial.X ^ n) * RatFunc.X := by
        rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      rw [hmul, mul_assoc, hn (RatFunc.X * y), hX y, ← mul_assoc]
  have hdenom : algebraMap k[X] (RatFunc k) x.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero x ((IsFractionRing.injective k[X] (RatFunc k)) (by simpa using h0))
  have hqx : algebraMap k[X] (RatFunc k) x.denom * x = algebraMap k[X] (RatFunc k) x.num := by
    calc
      algebraMap k[X] (RatFunc k) x.denom * x
          = algebraMap k[X] (RatFunc k) x.denom *
              (algebraMap k[X] (RatFunc k) x.num / algebraMap k[X] (RatFunc k) x.denom) := by
            rw [RatFunc.num_div_denom]
      _ = algebraMap k[X] (RatFunc k) x.num := mul_div_cancel₀ _ hdenom
  have hstep : algebraMap k[X] (RatFunc k) x.denom * f x =
      algebraMap k[X] (RatFunc k) x.denom * (f 1 * x) := by
    calc
      algebraMap k[X] (RatFunc k) x.denom * f x
          = f (algebraMap k[X] (RatFunc k) x.denom * x) := (hpoly x.denom x).symm
      _ = f (algebraMap k[X] (RatFunc k) x.num * 1) := by rw [hqx, mul_one]
      _ = algebraMap k[X] (RatFunc k) x.num * f 1 := hpoly x.num 1
      _ = algebraMap k[X] (RatFunc k) x.denom * x * f 1 := by rw [hqx]
      _ = algebraMap k[X] (RatFunc k) x.denom * (f 1 * x) := by ring
  exact mul_left_cancel₀ hdenom hstep

/-- `RatFunc k` is infinite-dimensional over `k`. -/
theorem not_finiteDimensional_ratFunc (k : Type u) [Field k] :
    ¬ FiniteDimensional k (RatFunc k) := by
  intro hfd
  have hpoly_fd : FiniteDimensional k k[X] :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap
      (IsFractionRing.injective k[X] (RatFunc k))
  have hfin : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials k)
  exact not_finite ℕ

/-- Positive `[Nontrivial]` witness for `Module.IsGeneric`: the rational function field `RatFunc k`
is a generic `k[X]`-module (indecomposable with endomorphism field `RatFunc k`,
infinite-dimensional over `k`, and of endolength `1`). -/
theorem isGeneric_ratFunc_polynomial (k : Type u) [Field k] :
    IsGeneric k k[X] (RatFunc k) := by
  let mulEnd : RatFunc k →+* Module.End k[X] (RatFunc k) :=
    { toFun := fun c ↦
        { toFun := fun x ↦ c * x
          map_add' := mul_add c
          map_smul' := fun p x ↦ by
            simp only [RingHom.id_apply, Algebra.smul_def]
            ring }
      map_one' := LinearMap.ext one_mul
      map_mul' := fun c d ↦ LinearMap.ext fun x ↦ mul_assoc c d x
      map_zero' := LinearMap.ext zero_mul
      map_add' := fun c d ↦ LinearMap.ext fun x ↦ add_mul c d x }
  have hbi : Function.Bijective mulEnd := by
    refine ⟨fun c d hcd ↦ ?_, fun f ↦ ⟨f 1, LinearMap.ext fun x ↦ ?_⟩⟩
    · have h1 := DFunLike.congr_fun hcd 1
      simpa [mulEnd] using h1
    · have hX : ∀ y : RatFunc k, f (RatFunc.X * y) = RatFunc.X * f y := fun y ↦ by
        have := f.map_smul (Polynomial.X : k[X]) y
        simpa [Algebra.smul_def, RatFunc.algebraMap_X] using this
      exact (ratFunc_linearMap_eq_mulLeft (f.restrictScalars k) hX x).symm
  let eEnd : RatFunc k ≃+* Module.End k[X] (RatFunc k) := RingEquiv.ofBijective mulEnd hbi
  have hloc : IsLocalRing (Module.End k[X] (RatFunc k)) := eEnd.isLocalRing
  have hind : TauCeti.IsIndecomposableModule k[X] (RatFunc k) := by
    rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
    exact ⟨inferInstance, fun f hf ↦ IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf⟩
  let emb : Submodule (Module.End k[X] (RatFunc k)) (RatFunc k) ↪o
      Submodule (RatFunc k) (RatFunc k) :=
    { toFun := fun U ↦
        { carrier := U
          add_mem' := U.add_mem
          zero_mem' := U.zero_mem
          smul_mem' := fun c _ hx ↦ U.smul_mem (mulEnd c) hx }
      inj' := fun U V hUV ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp hUV x
      map_rel_iff' := Iff.rfl }
  have hNoethK : WellFounded ((· > ·) :
      Submodule (RatFunc k) (RatFunc k) → Submodule (RatFunc k) (RatFunc k) → Prop) :=
    isNoetherian_iff.mp inferInstance
  have hArtK : WellFounded ((· < ·) :
      Submodule (RatFunc k) (RatFunc k) → Submodule (RatFunc k) (RatFunc k) → Prop) :=
    (inferInstance : IsArtinian (RatFunc k) (RatFunc k))
  refine ⟨hind, not_finiteDimensional_ratFunc k, ?_, ?_⟩
  · exact isNoetherian_iff.mpr (RelHomClass.wellFounded emb.dual.ltEmbedding hNoethK)
  · exact RelHomClass.wellFounded emb.ltEmbedding hArtK

end Module

/-! ### Representation-Finiteness Conditions `(RF1)`–`(RF4)` -/

namespace Algebra

section RingRF

variable (A : Type u) [Ring A]

/-- Condition `(RF1)` (**left pure-semisimplicity**): every left `A`-module is isomorphic to a
direct sum of indecomposable `A`-modules. -/
def IsPureSemisimple : Prop :=
  ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (N : ι → ModuleCat.{u} A),
    (∀ i, TauCeti.IsIndecomposableModule A (N i)) ∧
      Nonempty (M ≃ₗ[A] ⨁ i, (N i : Type u))

/-- Condition `(RF4)`: there are only finitely many isomorphism classes of indecomposable left
`A`-modules (of arbitrary dimension). -/
def HasFinitelyManyIndecomposables : Prop :=
  Finite (Skeleton (ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{u} A ↦ Indecomposable M)))

variable {A}

theorem isPureSemisimple_def :
    IsPureSemisimple A ↔
      ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (N : ι → ModuleCat.{u} A),
        (∀ i, TauCeti.IsIndecomposableModule A (N i)) ∧
          Nonempty (M ≃ₗ[A] ⨁ i, (N i : Type u)) :=
  Iff.rfl

@[simp, grind =]
theorem isPureSemisimple_iff :
    IsPureSemisimple A ↔
      ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (N : ι → ModuleCat.{u} A),
        (∀ i, TauCeti.IsIndecomposableModule A (N i)) ∧
          Nonempty (M ≃ₗ[A] ⨁ i, (N i : Type u)) :=
  Iff.rfl

theorem hasFinitelyManyIndecomposables_def :
    HasFinitelyManyIndecomposables A ↔
      Finite (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A ↦ Indecomposable M))) :=
  Iff.rfl

@[simp, grind =]
theorem hasFinitelyManyIndecomposables_iff :
    HasFinitelyManyIndecomposables A ↔
      Finite (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A ↦ Indecomposable M))) :=
  Iff.rfl

/-- A left pure-semisimple ring admits no superdecomposable left module. -/
theorem IsPureSemisimple.not_isSuperdecomposable (h : IsPureSemisimple A)
    (M : ModuleCat.{u} A) : ¬ Module.IsSuperdecomposable A M := by
  obtain ⟨ι, N, hN, ⟨e⟩⟩ := h M
  exact Module.not_isSuperdecomposable_of_directSum_isIndecomposable hN e

/-- An infinite family of pairwise non-isomorphic indecomposable `A`-modules refutes `(RF4)`. -/
theorem not_hasFinitelyManyIndecomposables_of_infinite {α : Type*} [Infinite α]
    {M : α → ModuleCat.{u} A} (hind : ∀ a, Indecomposable (M a))
    (hne : ∀ a b, a ≠ b → ¬ Nonempty (M a ≅ M b)) :
    ¬ HasFinitelyManyIndecomposables A := by
  intro hfin
  let P : ObjectProperty (ModuleCat.{u} A) := fun X ↦ Indecomposable X
  let f : α → Skeleton P.FullSubcategory := fun a ↦ toSkeleton ⟨M a, hind a⟩
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne'
    exact hne a b hne'
      ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P (hind a) (hind b)).mp hab)
  exact (@Finite.of_injective _ _ hfin f hf).false

end RingRF

section AlgebraRF

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

/-- Condition `(RF2)`: every indecomposable left `A`-module is finite-dimensional over `k`. -/
def EveryIndecomposableFiniteDimensional : Prop :=
  ∀ M : ModuleCat.{u} A, TauCeti.IsIndecomposableModule A M → FiniteDimensional k M

/-- Condition `(RF3)` (**representation-finiteness**): there are only finitely many isomorphism
classes of finite-dimensional indecomposable left `A`-modules. -/
def IsRepresentationFinite : Prop :=
  Finite (Skeleton (ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{u} A ↦ FiniteDimensional k M ∧ Indecomposable M)))

/-- Strong finite indecomposable decomposition property: there exist finitely many
finite-dimensional indecomposable `A`-modules `P 0, ..., P (n - 1)` such that every `A`-module is
a direct sum of copies of them. -/
def HasFiniteIndecomposableDirectSum : Prop :=
  ∃ (n : ℕ) (P : Fin n → ModuleCat.{u} A),
    (∀ j, FiniteDimensional k (P j) ∧ TauCeti.IsIndecomposableModule A (P j)) ∧
      ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (idx : ι → Fin n),
        Nonempty (M ≃ₗ[A] ⨁ i, (P (idx i) : Type u))

variable {k A}

theorem everyIndecomposableFiniteDimensional_def :
    EveryIndecomposableFiniteDimensional k A ↔
      ∀ M : ModuleCat.{u} A, TauCeti.IsIndecomposableModule A M → FiniteDimensional k M :=
  Iff.rfl

@[simp, grind =]
theorem everyIndecomposableFiniteDimensional_iff :
    EveryIndecomposableFiniteDimensional k A ↔
      ∀ M : ModuleCat.{u} A, TauCeti.IsIndecomposableModule A M → FiniteDimensional k M :=
  Iff.rfl

theorem isRepresentationFinite_def :
    IsRepresentationFinite k A ↔
      Finite (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A ↦ FiniteDimensional k M ∧ Indecomposable M))) :=
  Iff.rfl

@[simp, grind =]
theorem isRepresentationFinite_iff :
    IsRepresentationFinite k A ↔
      Finite (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A ↦ FiniteDimensional k M ∧ Indecomposable M))) :=
  Iff.rfl

theorem hasFiniteIndecomposableDirectSum_def :
    HasFiniteIndecomposableDirectSum k A ↔
      ∃ (n : ℕ) (P : Fin n → ModuleCat.{u} A),
        (∀ j, FiniteDimensional k (P j) ∧ TauCeti.IsIndecomposableModule A (P j)) ∧
          ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (idx : ι → Fin n),
            Nonempty (M ≃ₗ[A] ⨁ i, (P (idx i) : Type u)) :=
  Iff.rfl

@[simp, grind =]
theorem hasFiniteIndecomposableDirectSum_iff :
    HasFiniteIndecomposableDirectSum k A ↔
      ∃ (n : ℕ) (P : Fin n → ModuleCat.{u} A),
        (∀ j, FiniteDimensional k (P j) ∧ TauCeti.IsIndecomposableModule A (P j)) ∧
          ∀ M : ModuleCat.{u} A, ∃ (ι : Type u) (idx : ι → Fin n),
            Nonempty (M ≃ₗ[A] ⨁ i, (P (idx i) : Type u)) :=
  Iff.rfl

/-- `(RF4) → (RF3)`: having finitely many isomorphism classes of all indecomposable modules implies
having finitely many finite-dimensional ones. -/
theorem HasFinitelyManyIndecomposables.isRepresentationFinite
    (h : HasFinitelyManyIndecomposables A) : IsRepresentationFinite k A := by
  let P3 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  let P4 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ Indecomposable M
  let lift : Skeleton P3.FullSubcategory → Skeleton P4.FullSubcategory :=
    P3.skeletonLift (fun X ↦ toSkeleton ⟨X.obj, X.property.2⟩) fun X Y hiso ↦
      (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P4 X.property.2 Y.property.2).mpr
        hiso
  have hinj : Function.Injective lift := by
    intro a b hab
    rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab ⊢
    simp only [lift, ObjectProperty.skeletonLift_toSkeleton] at hab
    have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P4 _ _).mp hab
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3 _ _).mpr hiso
  exact @Finite.of_injective _ _ h lift hinj

/-- `(RF2) ∧ (RF3) → (RF4)`: if every indecomposable module is finite-dimensional and there are
finitely many finite-dimensional indecomposables, then there are finitely many indecomposables
altogether. -/
theorem hasFinitelyManyIndecomposables_of_everyIndecFinDim_of_isRepresentationFinite
    (h2 : EveryIndecomposableFiniteDimensional k A) (h3 : IsRepresentationFinite k A) :
    HasFinitelyManyIndecomposables A := by
  let P3 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  let P4 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ Indecomposable M
  let lift : Skeleton P4.FullSubcategory → Skeleton P3.FullSubcategory :=
    P4.skeletonLift
      (fun X ↦ toSkeleton ⟨X.obj,
        h2 X.obj ((TauCeti.indecomposable_iff_isIndecomposableModule X.obj).mp X.property),
        X.property⟩)
      fun X Y hiso ↦
        (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3 _ _).mpr hiso
  have hinj : Function.Injective lift := by
    intro a b hab
    rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab ⊢
    simp only [lift, ObjectProperty.skeletonLift_toSkeleton] at hab
    have hiso := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3 _ _).mp hab
    exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P4 _ _).mpr hiso
  exact @Finite.of_injective _ _ h3 lift hinj

/-- An infinite family of pairwise non-isomorphic finite-dimensional indecomposable `A`-modules
refutes `(RF3)`. -/
theorem not_isRepresentationFinite_of_infinite {α : Type*} [Infinite α]
    {M : α → ModuleCat.{u} A} (hfin : ∀ a, FiniteDimensional k (M a))
    (hind : ∀ a, Indecomposable (M a)) (hne : ∀ a b, a ≠ b → ¬ Nonempty (M a ≅ M b)) :
    ¬ IsRepresentationFinite k A := by
  intro hrf
  let P3 : ObjectProperty (ModuleCat.{u} A) := fun X ↦ FiniteDimensional k X ∧ Indecomposable X
  let f : α → Skeleton P3.FullSubcategory := fun a ↦ toSkeleton ⟨M a, hfin a, hind a⟩
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne'
    exact hne a b hne'
      ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3 ⟨hfin a, hind a⟩
        ⟨hfin b, hind b⟩).mp hab)
  exact (@Finite.of_injective _ _ hrf f hf).false

/-- `HasFiniteIndecomposableDirectSum` implies `(RF1)` (left pure-semisimplicity). -/
theorem HasFiniteIndecomposableDirectSum.isPureSemisimple
    (h : HasFiniteIndecomposableDirectSum k A) : IsPureSemisimple A := by
  obtain ⟨_, P, hP, hdecomp⟩ := h
  intro M
  obtain ⟨ι, idx, ⟨e⟩⟩ := hdecomp M
  exact ⟨ι, fun i ↦ P (idx i), fun i ↦ (hP (idx i)).2, ⟨e⟩⟩

/-- `HasFiniteIndecomposableDirectSum` implies `(RF2)` (every indecomposable is
finite-dimensional). -/
theorem HasFiniteIndecomposableDirectSum.everyIndecomposableFiniteDimensional
    (h : HasFiniteIndecomposableDirectSum k A) : EveryIndecomposableFiniteDimensional k A := by
  obtain ⟨_, P, hP, hdecomp⟩ := h
  intro M hM
  obtain ⟨ι, idx, ⟨e⟩⟩ := hdecomp M
  obtain ⟨i, ⟨ei⟩⟩ := hM.exists_nonempty_linearEquiv_of_directSum e
  have := (hP (idx i)).1
  exact Module.Finite.equiv (ei.restrictScalars k).symm

/-- `HasFiniteIndecomposableDirectSum` implies `(RF4)` (finitely many isomorphism classes of
indecomposables). -/
theorem HasFiniteIndecomposableDirectSum.hasFinitelyManyIndecomposables
    (h : HasFiniteIndecomposableDirectSum k A) : HasFinitelyManyIndecomposables A := by
  obtain ⟨n, P, hP, hdecomp⟩ := h
  let P4 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ Indecomposable M
  let f : Fin n → Skeleton P4.FullSubcategory := fun j ↦
    toSkeleton ⟨P j, (TauCeti.indecomposable_iff_isIndecomposableModule (P j)).mpr (hP j).2⟩
  have hsurj : Function.Surjective f := by
    intro x
    rw [← toSkeleton_fromSkeleton_obj x]
    let X := (fromSkeleton P4.FullSubcategory).obj x
    have hXind : TauCeti.IsIndecomposableModule A X.obj :=
      (TauCeti.indecomposable_iff_isIndecomposableModule X.obj).mp X.property
    obtain ⟨ι, idx, ⟨e⟩⟩ := hdecomp X.obj
    obtain ⟨i, ⟨ei⟩⟩ := hXind.exists_nonempty_linearEquiv_of_directSum e
    refine ⟨idx i, (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P4 _ X.property).mpr
      ⟨ei.symm.toModuleIso⟩⟩
  exact Finite.of_surjective f hsurj

/-- `HasFiniteIndecomposableDirectSum` implies `(RF3)` (representation-finiteness). -/
theorem HasFiniteIndecomposableDirectSum.isRepresentationFinite
    (h : HasFiniteIndecomposableDirectSum k A) : IsRepresentationFinite k A :=
  h.hasFinitelyManyIndecomposables.isRepresentationFinite

/-- Under `HasFiniteIndecomposableDirectSum`, all four conditions `(RF1)`–`(RF4)` hold and are
equivalent. -/
theorem HasFiniteIndecomposableDirectSum.rf_tfae
    (h : HasFiniteIndecomposableDirectSum k A) :
    List.TFAE
      [IsPureSemisimple A,
       EveryIndecomposableFiniteDimensional k A,
       IsRepresentationFinite k A,
       HasFinitelyManyIndecomposables A] := by
  tfae_have 1 → 2 := fun _ ↦ h.everyIndecomposableFiniteDimensional
  tfae_have 2 → 3 := fun _ ↦ h.isRepresentationFinite
  tfae_have 3 → 4 := fun _ ↦ h.hasFinitelyManyIndecomposables
  tfae_have 4 → 1 := fun _ ↦ h.isPureSemisimple
  tfae_finish

end AlgebraRF

/-- Unconditional field base case: over any field `k`, every `k`-vector space is a direct sum of
copies of the `1`-dimensional indecomposable module `k`. -/
theorem hasFiniteIndecomposableDirectSum_self (k : Type u) [Field k] :
    HasFiniteIndecomposableDirectSum k k := by
  refine ⟨1, fun _ ↦ ModuleCat.of k k,
    fun _ ↦ ⟨inferInstance, TauCeti.isIndecomposableModule_self k⟩, fun M ↦ ?_⟩
  classical
  let b := Module.Basis.ofVectorSpace k M
  refine ⟨Module.Basis.ofVectorSpaceIndex k M, fun _ ↦ 0,
    ⟨b.repr.trans (finsuppLEquivDirectSum k k (Module.Basis.ofVectorSpaceIndex k M))⟩⟩

/-- Every field is left pure-semisimple (`RF1`). -/
theorem isPureSemisimple_self (k : Type u) [Field k] : IsPureSemisimple k :=
  (hasFiniteIndecomposableDirectSum_self k).isPureSemisimple

/-- Over a field `k`, every indecomposable `k`-module is finite-dimensional (`RF2`). -/
theorem everyIndecomposableFiniteDimensional_self (k : Type u) [Field k] :
    EveryIndecomposableFiniteDimensional k k :=
  (hasFiniteIndecomposableDirectSum_self k).everyIndecomposableFiniteDimensional

/-- Every field is representation-finite (`RF3`). -/
theorem isRepresentationFinite_self (k : Type u) [Field k] : IsRepresentationFinite k k :=
  (hasFiniteIndecomposableDirectSum_self k).isRepresentationFinite

/-- Every field has finitely many isomorphism classes of indecomposable modules (`RF4`). -/
theorem hasFinitelyManyIndecomposables_self (k : Type u) [Field k] :
    HasFinitelyManyIndecomposables k :=
  (hasFiniteIndecomposableDirectSum_self k).hasFinitelyManyIndecomposables

/-- All four representation-finiteness conditions `(RF1)`–`(RF4)` are equivalent over any field. -/
theorem rf_tfae_self (k : Type u) [Field k] :
    List.TFAE
      [IsPureSemisimple k,
       EveryIndecomposableFiniteDimensional k k,
       IsRepresentationFinite k k,
       HasFinitelyManyIndecomposables k] :=
  (hasFiniteIndecomposableDirectSum_self k).rf_tfae

/-- Negative `[Nontrivial]` witness for `(RF2)`: the polynomial algebra `k[X]` has the
infinite-dimensional indecomposable module `RatFunc k`. -/
theorem not_everyIndecomposableFiniteDimensional_polynomial (k : Type u) [Field k] :
    ¬ EveryIndecomposableFiniteDimensional k k[X] := by
  intro h2
  have hg := Module.isGeneric_ratFunc_polynomial k
  have haux : ∀ (M : ModuleCat.{u} k[X]), ((M : Type u) ≃ₗ[k[X]] RatFunc k) →
      FiniteDimensional k M → False := fun M e hfd ↦
    hg.not_finiteDimensional (Module.Finite.equiv (e.restrictScalars k))
  exact haux (ModuleCat.of k[X] (RatFunc k)) (LinearEquiv.refl k[X] (RatFunc k))
    (h2 (ModuleCat.of k[X] (RatFunc k)) hg.isIndecomposableModule)

end Algebra

/-! ### The Two-Loop Quiver and Superdecomposable Injective Envelope of `FreeAlgebra k (Fin 2)` -/

namespace TauCeti

namespace Quiver

/-- The quiver with one vertex and two loops, whose path algebra is the free associative algebra
in two generators. -/
inductive TwoLoop : Type
  | /-- The unique vertex of the two-loop quiver. -/ vertex
  deriving DecidableEq

namespace TwoLoop

instance : Unique TwoLoop where
  default := vertex
  uniq x := by cases x; rfl

instance : _root_.Quiver.{0} TwoLoop where
  Hom _ _ := Fin 2

instance (a b : TwoLoop) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (Fin 2))

/-- The loop at `vertex` indexed by `i : Fin 2`. -/
def loop (i : Fin 2) : (vertex : TwoLoop) ⟶ vertex := i

theorem loop_def (i : Fin 2) : loop i = (i : (vertex : TwoLoop) ⟶ vertex) := (rfl)

end TwoLoop

end Quiver

end TauCeti

namespace FreeAlgebra

section TwoLoop

variable (k : Type u) [CommSemiring k]

/-- Evaluate a path in `TauCeti.Quiver.TwoLoop` inside `FreeAlgebra k (Fin 2)` in the
later-factor-first order matching `TauCeti.pathAlgebra`. -/
private def pathToFreeAlg :
    ∀ {a b : TauCeti.Quiver.TwoLoop}, Quiver.Path a b → FreeAlgebra k (Fin 2)
  | _, _, .nil => 1
  | _, _, .cons p e => FreeAlgebra.ι k e * pathToFreeAlg p

private theorem pathToFreeAlg_comp {a b c : TauCeti.Quiver.TwoLoop}
    (p : Quiver.Path a b) (q : Quiver.Path c a) :
    pathToFreeAlg k (q.comp p) = pathToFreeAlg k p * pathToFreeAlg k q := by
  induction p with
  | nil => simp [pathToFreeAlg]
  | cons p' e ih =>
    simp only [Quiver.Path.comp_cons, pathToFreeAlg, ih, mul_assoc]

/-- The `k`-algebra isomorphism `FreeAlgebra k (Fin 2) ≃ₐ[k] TauCeti.pathAlgebra k TwoLoop`
identifying the free associative algebra on two generators with the path algebra of the two-loop
quiver. -/
noncomputable def twoLoopPathAlgebraAlgEquiv :
    FreeAlgebra k (Fin 2) ≃ₐ[k] TauCeti.pathAlgebra k TauCeti.Quiver.TwoLoop := by
  let fwd : FreeAlgebra k (Fin 2) →ₐ[k] TauCeti.pathAlgebra k TauCeti.Quiver.TwoLoop :=
    FreeAlgebra.lift k (fun i : Fin 2 ↦
      TauCeti.PathAlgebra.ofArrow (TauCeti.Quiver.TwoLoop.loop i))
  have hone : ∀ [Fintype TauCeti.Quiver.TwoLoop],
      ∑ v : TauCeti.Quiver.TwoLoop,
        pathToFreeAlg k (⟨v, v, Quiver.Path.nil⟩ :
          TauCeti.Quiver.TotalPath TauCeti.Quiver.TwoLoop).2.2 = 1 := by
    intro _
    rw [Finset.sum_eq_single_of_mem TauCeti.Quiver.TwoLoop.vertex (Finset.mem_univ _)
      fun v _ hv ↦ (hv (Subsingleton.elim _ _)).elim]
    rfl
  let inv : TauCeti.pathAlgebra k TauCeti.Quiver.TwoLoop →ₐ[k] FreeAlgebra k (Fin 2) :=
    TauCeti.PathAlgebra.liftAlgHom k (fun x ↦ pathToFreeAlg k x.2.2)
      (fun p q ↦ (pathToFreeAlg_comp k p q).symm)
      (fun {x y} h ↦ (h (Subsingleton.elim _ _)).elim)
      (@hone (Fintype.ofFinite TauCeti.Quiver.TwoLoop))
  have hleft : ∀ a, inv (fwd a) = a := by
    have hcomp : inv.comp fwd = AlgHom.id k (FreeAlgebra k (Fin 2)) := by
      refine FreeAlgebra.hom_ext (funext fun i ↦ ?_)
      change inv (fwd (FreeAlgebra.ι k i)) = FreeAlgebra.ι k i
      simp only [fwd, FreeAlgebra.lift_ι_apply, inv]
      rw [TauCeti.PathAlgebra.ofArrow_eq_ofPath, TauCeti.PathAlgebra.liftAlgHom_ofPath]
      simp [TauCeti.Quiver.TwoLoop.loop_def, Quiver.Hom.toPath, pathToFreeAlg]
    intro a
    exact AlgHom.congr_fun hcomp a
  have hright : ∀ b, fwd (inv b) = b := by
    intro b
    induction b using TauCeti.PathAlgebra.induction_linear with
    | zero => simp
    | add f g ihf ihg => simp [map_add, ihf, ihg]
    | single x c =>
      have hsc : TauCeti.PathAlgebra.single x c = c • TauCeti.PathAlgebra.ofPath x := by
        rw [TauCeti.PathAlgebra.ofPath_eq_single, TauCeti.PathAlgebra.smul_single, mul_one]
      rw [hsc, map_smul, map_smul]
      clear hsc
      congr 1
      obtain ⟨a, b, p⟩ := x
      rw [TauCeti.PathAlgebra.liftAlgHom_ofPath]
      induction p with
      | nil =>
        cases a
        rw [pathToFreeAlg, map_one, TauCeti.PathAlgebra.one_def,
          Finset.sum_eq_single_of_mem TauCeti.Quiver.TwoLoop.vertex (Finset.mem_univ _)
            (fun v _ hv ↦ (hv (Subsingleton.elim _ _)).elim),
          TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
      | @cons b c p' e ih =>
        cases a; cases b; cases c
        rw [pathToFreeAlg, map_mul, ih]
        simp only [fwd, FreeAlgebra.lift_ι_apply, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
          TauCeti.PathAlgebra.ofPath_mul_ofPath_of_comp]
        rfl
  exact AlgEquiv.ofAlgHom fwd inv (AlgHom.ext hright) (AlgHom.ext hleft)

@[simp]
theorem twoLoopPathAlgebraAlgEquiv_ι (i : Fin 2) :
    twoLoopPathAlgebraAlgEquiv k (FreeAlgebra.ι k i) =
      TauCeti.PathAlgebra.ofArrow (TauCeti.Quiver.TwoLoop.loop i) := by
  change (FreeAlgebra.lift k (fun j : Fin 2 ↦
    TauCeti.PathAlgebra.ofArrow (TauCeti.Quiver.TwoLoop.loop j))) (FreeAlgebra.ι k i) = _
  exact FreeAlgebra.lift_ι_apply _ i

theorem twoLoopPathAlgebraAlgEquiv_symm_ofArrow (i : Fin 2) :
    (twoLoopPathAlgebraAlgEquiv k).symm
      (TauCeti.PathAlgebra.ofArrow (TauCeti.Quiver.TwoLoop.loop i)) = FreeAlgebra.ι k i := by
  rw [← twoLoopPathAlgebraAlgEquiv_ι, AlgEquiv.symm_apply_apply]

@[simp]
theorem twoLoopPathAlgebraAlgEquiv_symm_vertexIdempotent :
    (twoLoopPathAlgebraAlgEquiv k).symm
      (TauCeti.PathAlgebra.vertexIdempotent k TauCeti.Quiver.TwoLoop.vertex) = 1 := by
  apply (twoLoopPathAlgebraAlgEquiv k).injective
  rw [AlgEquiv.apply_symm_apply, map_one, TauCeti.PathAlgebra.one_def,
    Finset.sum_eq_single_of_mem TauCeti.Quiver.TwoLoop.vertex (Finset.mem_univ _)
      (fun v _ hv ↦ (hv (Subsingleton.elim _ _)).elim)]

end TwoLoop

section SuperdecomposableHull

private theorem coeff_mul_single_right {k : Type u} [CommRing k]
    (f : MonoidAlgebra k (FreeMonoid (Fin 2))) (i : Fin 2) (w : FreeMonoid (Fin 2)) :
    (f * MonoidAlgebra.single (FreeMonoid.of i) (1 : k)).coeff (w * FreeMonoid.of i) =
      f.coeff w := by
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := w) (by
    intro x _
    constructor
    · intro h
      have hl : FreeMonoid.toList x ++ [i] = FreeMonoid.toList w ++ [i] := by
        simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using congrArg FreeMonoid.toList h
      have hlist : FreeMonoid.toList x = FreeMonoid.toList w := List.append_inj_left' hl rfl
      simpa using congrArg FreeMonoid.ofList hlist
    · intro h
      rw [h])]
  simp

private theorem coeff_mul_single_right_ne {k : Type u} [CommRing k]
    (f : MonoidAlgebra k (FreeMonoid (Fin 2))) {i j : Fin 2} (hij : i ≠ j)
    (w : FreeMonoid (Fin 2)) :
    (f * MonoidAlgebra.single (FreeMonoid.of i) (1 : k)).coeff (w * FreeMonoid.of j) = 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hne : x * FreeMonoid.of i ≠ w * FreeMonoid.of j := by
    intro heq
    have hl : FreeMonoid.toList x ++ [i] = FreeMonoid.toList w ++ [j] := by
      simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using congrArg FreeMonoid.toList heq
    have hlast : (FreeMonoid.toList x ++ [i]).getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
      (FreeMonoid.toList w ++ [j]).getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
      simp [hl]
    simp only [List.getLast_append_singleton] at hlast
    exact hij hlast
  simp [hne]

private theorem equivMonoidAlgebraFreeMonoid_ι_apply {k : Type u} [CommRing k] (i : Fin 2) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (FreeAlgebra.ι k i) =
      MonoidAlgebra.single (FreeMonoid.of i) (1 : k) := by
  change (FreeAlgebra.lift k fun x : Fin 2 ↦
    MonoidAlgebra.of k (FreeMonoid (Fin 2)) (FreeMonoid.of x)) (FreeAlgebra.ι k i) = _
  rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]

/-- **Disjointness of generated left ideals in the free algebra**: over a domain `k`, for every
nonzero `a ∈ FreeAlgebra k (Fin 2)`, the principal left ideals `A·(ι 0 * a)` and `A·(ι 1 * a)`
meet trivially. -/
theorem disjoint_leftIdeal_X_Y {k : Type u} [CommRing k] [NoZeroDivisors k]
    {a : FreeAlgebra k (Fin 2)} (ha : a ≠ 0) :
    Disjoint
      (Submodule.span (FreeAlgebra k (Fin 2)) {FreeAlgebra.ι k (0 : Fin 2) * a})
      (Submodule.span (FreeAlgebra k (Fin 2)) {FreeAlgebra.ι k (1 : Fin 2) * a}) := by
  rw [Submodule.disjoint_def]
  intro x hx0 hx1
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx0
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx1
  simp only [smul_eq_mul] at hs ⊢
  have hdiff : (r * FreeAlgebra.ι k (0 : Fin 2) - s * FreeAlgebra.ι k (1 : Fin 2)) * a = 0 := by
    rw [sub_mul, mul_assoc, mul_assoc, hs, sub_self]
  have heq : r * FreeAlgebra.ι k (0 : Fin 2) = s * FreeAlgebra.ι k (1 : Fin 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ha)
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := Fin 2)
  have heq' : e r * MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2)) (1 : k) =
      e s * MonoidAlgebra.single (FreeMonoid.of (1 : Fin 2)) (1 : k) := by
    have hmap := congrArg e heq
    simpa only [e, map_mul, equivMonoidAlgebraFreeMonoid_ι_apply] using hmap
  have her : e r = 0 := by
    apply MonoidAlgebra.ext
    refine Finsupp.ext fun w ↦ ?_
    have hcoeff := congrArg (fun g : MonoidAlgebra k (FreeMonoid (Fin 2)) ↦
      g.coeff (w * FreeMonoid.of (0 : Fin 2))) heq'
    rw [coeff_mul_single_right,
      coeff_mul_single_right_ne (k := k) (e s) (i := 1) (j := 0) (by decide) w] at hcoeff
    simpa using hcoeff
  have hr : r = 0 := e.injective (her.trans (map_zero e).symm)
  rw [hr, zero_mul]

end SuperdecomposableHull

end FreeAlgebra

namespace TauCeti

/-- **Vitória's superdecomposable injective hull**: for any domain `k` (in particular any field),
every injective envelope of `FreeAlgebra k (Fin 2)` as a left module over itself is
superdecomposable. -/
theorem IsInjectiveEnvelope.isSuperdecomposable_freeAlgebra {k : Type u} [CommRing k]
    [IsDomain k] {I : Type v} [AddCommGroup I] [Module (FreeAlgebra k (Fin 2)) I]
    {i : FreeAlgebra k (Fin 2) →ₗ[FreeAlgebra k (Fin 2)] I}
    (hi : IsInjectiveEnvelope i) :
    Module.IsSuperdecomposable (FreeAlgebra k (Fin 2)) I := by
  let A := FreeAlgebra k (Fin 2)
  have hInt : Nontrivial I := Function.Injective.nontrivial hi.injective
  refine ⟨hInt, fun N ⟨P, hNP⟩ hNind ↦ ?_⟩
  -- Every direct summand `N` of the injective module `I` is injective.
  have hNinj : Module.Injective A N :=
    Module.Injective.of_leftInverse hi.moduleInjective N.subtype
      (N.projectionOnto P hNP) (fun x ↦ Submodule.projectionOnto_apply_left hNP x)
  -- Since `range i` is essential in `I` and `N ≠ ⊥`, their intersection contains a nonzero `i a`.
  have hNne : N ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hNind.nontrivial
  have hmeet : LinearMap.range i ⊓ N ≠ ⊥ := fun hbot ↦
    hNne (isEssential_iff.mp hi.isEssential_range N hbot)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
  obtain ⟨⟨a, rfl⟩, hiaN⟩ := hy
  have ha0 : a ≠ 0 := fun ha ↦ hy0 (by rw [ha, map_zero])
  -- Construct `x₀ = i (X * a)` and `x₁ = i (Y * a)` inside `N`.
  have hx0mem : i (FreeAlgebra.ι k (0 : Fin 2) * a) ∈ N := by
    have hsmul : i (FreeAlgebra.ι k (0 : Fin 2) * a) = FreeAlgebra.ι k (0 : Fin 2) • i a := by
      simpa [smul_eq_mul] using i.map_smul (FreeAlgebra.ι k (0 : Fin 2)) a
    rw [hsmul]
    exact N.smul_mem _ hiaN
  have hx1mem : i (FreeAlgebra.ι k (1 : Fin 2) * a) ∈ N := by
    have hsmul : i (FreeAlgebra.ι k (1 : Fin 2) * a) = FreeAlgebra.ι k (1 : Fin 2) • i a := by
      simpa [smul_eq_mul] using i.map_smul (FreeAlgebra.ι k (1 : Fin 2)) a
    rw [hsmul]
    exact N.smul_mem _ hiaN
  let x₀ : N := ⟨i (FreeAlgebra.ι k (0 : Fin 2) * a), hx0mem⟩
  let x₁ : N := ⟨i (FreeAlgebra.ι k (1 : Fin 2) * a), hx1mem⟩
  have hx0ne : x₀ ≠ 0 := fun h0 ↦ by
    have := hi.injective ((congrArg Subtype.val h0).trans (map_zero i).symm)
    exact (mul_ne_zero (FreeAlgebra.ι_ne_zero (R := k) (0 : Fin 2)) ha0) this
  have hx1ne : x₁ ≠ 0 := fun h0 ↦ by
    have := hi.injective ((congrArg Subtype.val h0).trans (map_zero i).symm)
    exact (mul_ne_zero (FreeAlgebra.ι_ne_zero (R := k) (1 : Fin 2)) ha0) this
  -- The cyclic submodules `L₀ = A·x₀` and `L₁ = A·x₁` of `N` are disjoint.
  let L₀ : Submodule A N := Submodule.span A {x₀}
  let L₁ : Submodule A N := Submodule.span A {x₁}
  have hdisj : Disjoint L₀ L₁ := by
    rw [Submodule.disjoint_def]
    intro z hz0 hz1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz0
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hz1
    have hval : i (r * (FreeAlgebra.ι k (0 : Fin 2) * a)) =
        i (s * (FreeAlgebra.ι k (1 : Fin 2) * a)) := by
      have h1 : (r • x₀).1 = i (r * (FreeAlgebra.ι k (0 : Fin 2) * a)) := by
        simpa [x₀, smul_eq_mul] using (i.map_smul r (FreeAlgebra.ι k (0 : Fin 2) * a)).symm
      have h2 : (s • x₁).1 = i (s * (FreeAlgebra.ι k (1 : Fin 2) * a)) := by
        simpa [x₁, smul_eq_mul] using (i.map_smul s (FreeAlgebra.ι k (1 : Fin 2) * a)).symm
      rw [← h1, ← h2, hs]
    have heqA : r * (FreeAlgebra.ι k (0 : Fin 2) * a) =
        s * (FreeAlgebra.ι k (1 : Fin 2) * a) := hi.injective hval
    have hzeroA : r * (FreeAlgebra.ι k (0 : Fin 2) * a) = 0 := by
      have hmem0 : r * (FreeAlgebra.ι k (0 : Fin 2) * a) ∈
          Submodule.span A {FreeAlgebra.ι k (0 : Fin 2) * a} :=
        Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
      have hmem1 : r * (FreeAlgebra.ι k (0 : Fin 2) * a) ∈
          Submodule.span A {FreeAlgebra.ι k (1 : Fin 2) * a} := by
        rw [heqA]
        exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩
      exact (Submodule.disjoint_def.mp (FreeAlgebra.disjoint_leftIdeal_X_Y ha0)) _ hmem0 hmem1
    apply Subtype.ext
    change r • i (FreeAlgebra.ι k (0 : Fin 2) * a) = 0
    rw [← i.map_smul, smul_eq_mul, hzeroA, map_zero]
  -- Take an injective envelope `J ≤ N` of `L₀` inside the injective module `N`.
  obtain ⟨J, hL₀J, hJenv⟩ :=
    LinearMap.exists_isInjectiveEnvelope_submodule L₀.subtype L₀.injective_subtype
  have hJinj : Module.Injective A J := hJenv.moduleInjective
  -- Since `J` is injective, `J.subtype` splits, making `J` a direct summand of `N`.
  obtain ⟨ρ, hρ⟩ := hJinj.out J.subtype J.injective_subtype LinearMap.id
  have hJcompl : IsCompl J (LinearMap.ker ρ) := LinearMap.isCompl_of_proj (f := ρ) fun z ↦ hρ z
  -- `J ≠ ⊥` because `x₀ ∈ L₀ ≤ J` and `x₀ ≠ 0`.
  have hJne : J ≠ ⊥ := by
    intro hbot
    have hx0J : x₀ ∈ J := hL₀J ⟨⟨x₀, Submodule.subset_span (Set.mem_singleton x₀)⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx0J
    exact hx0ne hx0J
  -- `J ≠ ⊤` because `x₁ ∉ J` (essentiality of `L₀` in `J` conflicts with `L₀ ⊓ L₁ = ⊥`).
  have hx1notJ : x₁ ∉ J := by
    intro hx1J
    have hL1J : L₁.comap J.subtype ≠ ⊥ := by
      intro hbot
      have hmem : (⟨x₁, hx1J⟩ : J) ∈ L₁.comap J.subtype :=
        Submodule.subset_span (Set.mem_singleton x₁)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx1ne (congrArg Subtype.val hmem)
    have hinf : LinearMap.range (L₀.subtype.codRestrict J fun z ↦ hL₀J ⟨z, rfl⟩) ⊓
        L₁.comap J.subtype = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨z, hzJ⟩ ⟨⟨⟨w, hwL0⟩, hwz⟩, hzL1⟩
      have hw : w = z := congrArg Subtype.val hwz
      subst hw
      have hz0 : w = 0 := Submodule.disjoint_def.mp hdisj w hwL0 hzL1
      exact Subtype.ext hz0
    exact hL1J (isEssential_iff.mp hJenv.isEssential_range _ hinf)
  rcases hNind.eq_bot_or_eq_bot hJcompl with hJbot | hkerbot
  · exact hJne hJbot
  · have hJtop : J = ⊤ := by simpa [hkerbot] using hJcompl.sup_eq_top
    exact hx1notJ (hJtop.symm ▸ Submodule.mem_top)

end TauCeti

namespace FreeAlgebra

/-- **Existence of a superdecomposable module over `FreeAlgebra k (Fin 2)`**: for any domain `k`
(in particular any field), there exists a superdecomposable left `FreeAlgebra k (Fin 2)`-module
(namely, an injective envelope of the regular module). -/
theorem exists_isSuperdecomposable (k : Type u) [CommRing k] [IsDomain k] :
    ∃ M : ModuleCat.{u} (FreeAlgebra k (Fin 2)),
      Module.IsSuperdecomposable (FreeAlgebra k (Fin 2)) M := by
  obtain ⟨Q, _, _, i, hi⟩ :=
    TauCeti.exists_isInjectiveEnvelope (FreeAlgebra k (Fin 2)) (FreeAlgebra k (Fin 2))
  exact ⟨ModuleCat.of (FreeAlgebra k (Fin 2)) Q, hi.isSuperdecomposable_freeAlgebra⟩

/-- Negative `[Nontrivial]` witness for `(RF1)`: `FreeAlgebra k (Fin 2)` is not left
pure-semisimple over any domain `k`. -/
theorem not_isPureSemisimple (k : Type u) [CommRing k] [IsDomain k] :
    ¬ Algebra.IsPureSemisimple (FreeAlgebra k (Fin 2)) := by
  intro hps
  obtain ⟨M, hM⟩ := exists_isSuperdecomposable k
  exact hps.not_isSuperdecomposable M hM

end FreeAlgebra
