/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.Basic
public import PaperLib.RingTheory.Flat.PureInjective
public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.CategoryTheory.AlmostSplit.Basic

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.Zorn
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.BrauerThrall
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Sequence
import TauCeti.Algebra.Category.ModuleCat.HaradaSai
import TauCeti.Algebra.Category.ModuleCat.Injective.LeftAlmostSplit
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.CategoryTheory.AlmostSplit.Finiteness
import TauCeti.CategoryTheory.IrreducibleMorphism

/-!
# Pure Submodules and the Ringel–Tachikawa Theorem

This module proves the **Ringel–Tachikawa theorem** for finite-dimensional algebras over a field:
every representation-finite finite-dimensional `k`-algebra `A` satisfies the strong finite
indecomposable direct-sum property `Algebra.HasFiniteIndecomposableDirectSum k A` — that is, every
left `A`-module (of arbitrary dimension) decomposes as a direct sum of copies of finitely many
finite-dimensional indecomposable `A`-modules.

The proof proceeds in three stages:

1. **General purity API for submodules** over an arbitrary associative unital ring `R`:
   - `Submodule.isPureMono_subtype_iff_liftQ`: a submodule `S ≤ M` is pure (`S.subtype.IsPureMono`)
     if and only if every homomorphism `Q →ₗ[R] M ⧸ S` from a finitely presented `R`-module `Q`
     lifts along `S.mkQ : M →ₗ[R] M ⧸ S`.
   - `Submodule.isPureMono_subtype_bot`: the zero submodule `⊥` is pure.
   - `Submodule.isPureMono_subtype_sSup_of_isChain`: the union (`sSup`) of any chain of pure
     submodules is pure.
   - `Submodule.isPureMono_subtype_of_map_mkQ`: transitivity of purity through a quotient (if
     `S ≤ T`, `S` is pure in `M`, and `T ⧸ S` is pure in `M ⧸ S`, then `T` is pure in `M`).
2. **Bridge to `TauCeti` and left almost split maps** for a finite-dimensional `k`-algebra `A`:
   - `Algebra.isRepresentationFinite_iff_tauCeti`: equivalence between
     `Algebra.IsRepresentationFinite k A` and `TauCeti.IsRepresentationFinite.{u} A`.
   - `Algebra.exists_leftAlmostSplit_biproduct`: every finitely generated indecomposable left
     `A`-module admits a left almost split morphism into a finite biproduct of finitely generated
     indecomposables (from Auslander–Reiten sequences for non-injectives and the simple-socle
     quotient for injectives).
3. **The Ringel–Tachikawa theorem**:
   - `Algebra.IsRepresentationFinite.exists_splitMono_of_nontrivial`: under `(RF3)`, the lengths of
     finite-dimensional indecomposables are bounded by `b` (Brauer–Thrall I), and repeatedly
     factoring a nonzero morphism from an indecomposable projective summand of `A` through left
     almost split maps terminates within `2 ^ b - 1` steps by the Harada–Sai lemma, yielding a
     finite-dimensional indecomposable direct summand of every nonzero `A`-module `M`.
   - `Algebra.IsRepresentationFinite.hasFiniteIndecomposableDirectSum`: Zorn's lemma applied to
     independent families of finite-dimensional indecomposable submodules of `M` whose sum is pure
     exhausts `M` (any nonzero quotient `M ⧸ S` splits off a finite-dimensional indecomposable
     summand which lifts to `M` by purity), producing an internal direct-sum decomposition of `M`
     into copies of the finitely many isomorphism classes of finite-dimensional indecomposables.

## Main declarations

- `Submodule.isPureMono_subtype_iff_liftQ`, `Submodule.isPureMono_subtype_bot`,
  `Submodule.isPureMono_subtype_sSup_of_isChain`, `Submodule.isPureMono_subtype_of_map_mkQ`
- `Algebra.isRepresentationFinite_iff_tauCeti`, `Algebra.exists_leftAlmostSplit_biproduct`
- `Algebra.IsRepresentationFinite.exists_splitMono_of_nontrivial`,
  `Algebra.IsRepresentationFinite.hasFiniteIndecomposableDirectSum`,
  `Algebra.IsRepresentationFinite.isPureSemisimple`,
  `Algebra.IsRepresentationFinite.everyIndecomposableFiniteDimensional`,
  `Algebra.IsRepresentationFinite.hasFinitelyManyIndecomposables`
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum
open scoped ModuleCat

universe u

/-! ### 1. Pure Submodules -/

namespace Submodule

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

/-- **Quotient-lifting characterization of pure submodules**: a submodule `S ≤ M` is pure
(`S.subtype.IsPureMono`) if and only if every `R`-linear map `f : Q →ₗ[R] M ⧸ S` from a finitely
presented `R`-module `Q` lifts along `S.mkQ` to a map `g : Q →ₗ[R] M` with `S.mkQ.comp g = f`. -/
theorem isPureMono_subtype_iff_liftQ (S : Submodule R M) :
    S.subtype.IsPureMono ↔
      ∀ ⦃Q : Type u⦄ [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q]
        (f : Q →ₗ[R] M ⧸ S), ∃ g : Q →ₗ[R] M, S.mkQ.comp g = f := by
  constructor
  · intro hpure Q _ _ _ f
    obtain ⟨n, m, β, α, hβ, hαβ⟩ := Module.FinitePresentation.exists_fin' R Q
    -- Lift `f ∘ β` along the surjection `S.mkQ` using freeness of `Fin n → R`.
    obtain ⟨h, hh⟩ := Module.projective_lifting_property S.mkQ (f.comp β) S.mkQ_surjective
    -- `h ∘ α` lands in `S`, because `S.mkQ ∘ h ∘ α = f ∘ β ∘ α = 0`.
    have hα_mem : ∀ p : Fin m → R, h (α p) ∈ S := fun p ↦ by
      rw [← S.ker_mkQ, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun hh (α p)
      simp only [LinearMap.comp_apply] at h1
      rw [h1, hαβ.apply_apply_eq_zero p, map_zero]
    let g₀ : (Fin m → R) →ₗ[R] S := (h.comp α).codRestrict S hα_mem
    have hcomm : h.comp α = S.subtype.comp g₀ := by
      ext p
      rfl
    obtain ⟨h₀, hh₀⟩ := hpure.2 α g₀ ⟨h, hcomm⟩
    let h' : (Fin n → R) →ₗ[R] M := h - S.subtype.comp h₀
    have hker : LinearMap.ker β ≤ LinearMap.ker h' := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      obtain ⟨p, rfl⟩ := hαβ x |>.mp hx
      have h1 : h₀ (α p) = g₀ p := LinearMap.congr_fun hh₀ p
      simp only [h', LinearMap.sub_apply, LinearMap.comp_apply, h1]
      exact sub_self (h (α p))
    let eβ : ((Fin n → R) ⧸ LinearMap.ker β) ≃ₗ[R] Q := β.quotKerEquivOfSurjective hβ
    let g : Q →ₗ[R] M := ((LinearMap.ker β).liftQ h' hker).comp eβ.symm.toLinearMap
    refine ⟨g, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hβ q
    have hx : eβ.symm (β x) = Submodule.Quotient.mk x :=
      eβ.symm_apply_apply (Submodule.Quotient.mk x)
    have hgx : g (β x) = h' x := by
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, hx, Submodule.liftQ_apply]
    have hhx : S.mkQ (h x) = f (β x) := LinearMap.congr_fun hh x
    have h0zero : S.mkQ (S.subtype (h₀ x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (h₀ x).2
    simp only [LinearMap.comp_apply, hgx, h', LinearMap.sub_apply, map_sub, h0zero, sub_zero, hhx]
  · intro hlift
    refine ⟨S.injective_subtype, fun {P Q} _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
    let L : Submodule R Q := LinearMap.range f
    have hL_fg : L.FG := by
      have h1 : (⊤ : Submodule R P).map f = L := Submodule.map_top f
      rw [← h1]
      exact Module.Finite.fg_top.map f
    have : Module.FinitePresentation R (Q ⧸ L) :=
      Module.finitePresentation_of_surjective L.mkQ L.mkQ_surjective (by simp [L, L.ker_mkQ, hL_fg])
    have hL_le : L ≤ LinearMap.ker (S.mkQ.comp h) := by
      rintro _ ⟨p, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have hfp : h (f p) = (g p : M) := LinearMap.congr_fun hfg p
      rw [hfp]
      exact (Submodule.Quotient.mk_eq_zero S).mpr (g p).2
    obtain ⟨k, hk⟩ := hlift (L.liftQ (S.mkQ.comp h) hL_le)
    let h₁ : Q →ₗ[R] M := h - k.comp L.mkQ
    have hh₁ : ∀ q : Q, h₁ q ∈ S := fun q ↦ by
      rw [← S.ker_mkQ, LinearMap.mem_ker]
      have hkq : S.mkQ (k (L.mkQ q)) = S.mkQ (h q) := by
        have h1 := LinearMap.congr_fun hk (L.mkQ q)
        simp only [LinearMap.comp_apply] at h1
        exact h1
      simp only [h₁, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hkq, sub_self]
    refine ⟨h₁.codRestrict S hh₁, LinearMap.ext fun p ↦ Subtype.ext ?_⟩
    have hfp : L.mkQ (f p) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr ⟨p, rfl⟩
    have hfgp : h (f p) = (g p : M) := LinearMap.congr_fun hfg p
    simp [h₁, hfp, hfgp]

/-- The zero submodule `⊥ ≤ M` is pure. -/
theorem isPureMono_subtype_bot : (⊥ : Submodule R M).subtype.IsPureMono :=
  LinearMap.isPureMono_of_retraction (r := 0) (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- The union (`sSup`) of any chain of pure submodules of `M` is pure. -/
theorem isPureMono_subtype_sSup_of_isChain {c : Set (Submodule R M)}
    (hchain : IsChain (· ≤ ·) c) (hpure : ∀ S ∈ c, S.subtype.IsPureMono) :
    (sSup c).subtype.IsPureMono := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · rw [sSup_empty]
    exact isPureMono_subtype_bot (R := R) (M := M)
  refine ⟨(sSup c).injective_subtype, fun {P Q} _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := P)
  have hmem : ∀ p ∈ s, ∃ S ∈ c, (g p : M) ∈ S := fun p _ ↦
    (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp (g p).2
  -- Find a single `S ∈ c` containing `g p` for all generators `p ∈ s`.
  have hfin : ∀ t : Finset P, (∀ p ∈ t, ∃ S ∈ c, (g p : M) ∈ S) →
      ∃ S ∈ c, ∀ p ∈ t, (g p : M) ∈ S := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      intro _
      obtain ⟨S₀, hS₀⟩ := hne
      exact ⟨S₀, hS₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | cons a t ha ih =>
      intro ht
      obtain ⟨S₁, hS₁c, hS₁a⟩ := ht a (Finset.mem_cons_self a t)
      obtain ⟨S₂, hS₂c, hS₂t⟩ := ih fun p hp ↦ ht p (Finset.mem_cons_of_mem hp)
      obtain ⟨S, hSc, h1, h2⟩ := hchain.directedOn S₁ hS₁c S₂ hS₂c
      refine ⟨S, hSc, fun p hp ↦ ?_⟩
      rcases Finset.mem_cons.mp hp with rfl | hpt
      · exact h1 hS₁a
      · exact h2 (hS₂t p hpt)
  obtain ⟨S, hSc, hSgen⟩ := hfin s hmem
  have hSall : ∀ p : P, (g p : M) ∈ S := fun p ↦ by
    have hp : p ∈ Submodule.span R (s : Set P) := by rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ hSgen x hx) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, Submodule.coe_add]; exact S.add_mem hx hy)
      (fun r x _ hx ↦ by rw [map_smul, SetLike.val_smul]; exact S.smul_mem r hx) hp
  let g' : P →ₗ[R] S := ((sSup c).subtype.comp g).codRestrict S hSall
  have hcomm : h.comp f = S.subtype.comp g' := by
    ext p
    exact LinearMap.congr_fun hfg p
  obtain ⟨h₀, hh₀⟩ := (hpure S hSc).2 f g' ⟨h, hcomm⟩
  refine ⟨(Submodule.inclusion (le_sSup hSc)).comp h₀, LinearMap.ext fun p ↦ Subtype.ext ?_⟩
  have hp := congrArg Subtype.val (LinearMap.congr_fun hh₀ p)
  exact hp

/-- **Transitivity of purity through a quotient**: if `S ≤ T ≤ M`, `S` is pure in `M`, and
`T.map S.mkQ` is pure in `M ⧸ S`, then `T` is pure in `M`. -/
theorem isPureMono_subtype_of_map_mkQ {S T : Submodule R M} (hST : S ≤ T)
    (hS : S.subtype.IsPureMono) (hTS : (T.map S.mkQ).subtype.IsPureMono) :
    T.subtype.IsPureMono := by
  rw [isPureMono_subtype_iff_liftQ] at hS hTS ⊢
  intro Q _ _ _ f
  let e : ((M ⧸ S) ⧸ T.map S.mkQ) ≃ₗ[R] (M ⧸ T) := Submodule.quotientQuotientEquivQuotient S T hST
  obtain ⟨f₁, hf₁⟩ := hTS (e.symm.toLinearMap.comp f)
  obtain ⟨g, hg⟩ := hS f₁
  refine ⟨g, LinearMap.ext fun q ↦ ?_⟩
  have h1 : (T.map S.mkQ).mkQ (S.mkQ (g q)) = e.symm (f q) := by
    have hgq : S.mkQ (g q) = f₁ q := LinearMap.congr_fun hg q
    rw [hgq]
    exact LinearMap.congr_fun hf₁ q
  have h2 : e ((T.map S.mkQ).mkQ (S.mkQ (g q))) = T.mkQ (g q) := rfl
  rw [LinearMap.comp_apply, ← h2, h1, e.apply_symm_apply]

end Submodule

/-! ### 2. Bridge to `TauCeti` and Left Almost Split Maps -/

namespace Algebra

section FiniteDimensionalBridge

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Over a finite-dimensional `k`-algebra `A`, a left `A`-module is finitely generated over `A` if
and only if it is finite-dimensional over `k`. -/
theorem module_finite_iff_finiteDimensional (M : Type u) [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] :
    Module.Finite A M ↔ FiniteDimensional k M :=
  ⟨fun _ ↦ Module.Finite.trans A M, fun _ ↦ Module.Finite.of_restrictScalars_finite k A M⟩

/-- Over a finite-dimensional `k`-algebra `A`, `Algebra.IsRepresentationFinite k A` is equivalent
to `TauCeti.IsRepresentationFinite.{u} A`. -/
theorem isRepresentationFinite_iff_tauCeti :
    IsRepresentationFinite k A ↔ TauCeti.IsRepresentationFinite.{u} A := by
  let P_alg : ObjectProperty (ModuleCat.{u} A) := fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  let P_tc : ObjectProperty (ModuleCat.{u} A) := fun M ↦ Module.Finite A M ∧ Indecomposable M
  have heq : P_alg = P_tc := by
    ext M
    exact and_congr_left fun _ ↦ (module_finite_iff_finiteDimensional (k := k) (A := A) M).symm
  rw [isRepresentationFinite_iff, TauCeti.isRepresentationFinite_iff]
  change Finite (Skeleton P_alg.FullSubcategory) ↔ Finite (Skeleton P_tc.FullSubcategory)
  rw [heq]

include k in
/-- Over a finite-dimensional `k`-algebra `A`, every finitely generated `A`-module is isomorphic to
a finite biproduct of finitely generated indecomposable `A`-modules. -/
theorem exists_fin_indecomposable_iso_biproduct (E : ModuleCat.{u} A) [Module.Finite A E] :
    ∃ (n : ℕ) (F : Fin n → ModuleCat.{u} A),
      Nonempty (E ≅ ⨁ F) ∧ ∀ j, Module.Finite A (F j) ∧ Indecomposable (F j) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, F, hF, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct E
  refine ⟨n, F, ⟨e⟩, fun j ↦ ⟨?_, hF j⟩⟩
  exact Module.Finite.of_surjective (e.hom ≫ biproduct.π F j).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

include k in
/-- Over a finite-dimensional `k`-algebra `A`, every finitely generated indecomposable `A`-module
admits a left almost split morphism into a finite biproduct of finitely generated indecomposable
`A`-modules. -/
theorem exists_leftAlmostSplit_biproduct (X : ModuleCat.{u} A) [Module.Finite A X]
    (hX : Indecomposable X) :
    ∃ (n : ℕ) (F : Fin n → ModuleCat.{u} A) (i : X ⟶ ⨁ F),
      (∀ j, Module.Finite A (F j) ∧ Indecomposable (F j)) ∧ TauCeti.IsLeftAlmostSplit i := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsLocalRing (End X) :=
    (TauCeti.indecomposable_iff_isLocalRing_end X
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)).mp hX
  have hE : ∃ (E : ModuleCat.{u} A) (i : X ⟶ E),
      Module.Finite A E ∧ TauCeti.IsLeftAlmostSplit i := by
    by_cases hinj : Injective X
    · obtain ⟨S, -, hS⟩ := TauCeti.exists_isAtom_isLeftAlmostSplit_ofHom_mkQ (N := X)
      exact ⟨_, _, inferInstanceAs (Module.Finite A (X ⧸ S)), hS⟩
    · obtain ⟨E, _, i, _, _, hE, _, hS⟩ :=
        ModuleCat.exists_isAlmostSplit_of_not_injective.{u, u, u} k X hX hinj
      exact ⟨E, i, hE, hS.isLeftAlmostSplit_f⟩
  obtain ⟨E, i, hE, hi⟩ := hE
  obtain ⟨n, F, ⟨e⟩, hF⟩ := exists_fin_indecomposable_iso_biproduct (k := k) E
  exact ⟨n, F, i ≫ e.hom, hF, hi.comp_iso e.hom⟩

end FiniteDimensionalBridge

/-! ### 3. The Ringel–Tachikawa Theorem -/

/-- State of the Harada–Sai factoring sequence used to extract a finite-dimensional indecomposable
direct summand from a nonzero module over a representation-finite algebra. -/
private structure SummandState (A : Type u) [Ring A] (W M : ModuleCat.{u} A) where
  obj : ModuleCat.{u} A
  fin : Module.Finite A obj
  indec : Indecomposable obj
  fromBase : W ⟶ obj
  toTarget : obj ⟶ M

section RingelTachikawa

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Summand extraction under `(RF3)`**: over a representation-finite finite-dimensional
`k`-algebra `A`, every nonzero left `A`-module `M` admits a split monomorphism from a finitely
generated indecomposable left `A`-module. -/
theorem IsRepresentationFinite.exists_splitMono_of_nontrivial
    (h3 : IsRepresentationFinite k A) (M : ModuleCat.{u} A) [Nontrivial M] :
    ∃ (X : ModuleCat.{u} A) (u : X ⟶ M),
      Module.Finite A X ∧ Indecomposable X ∧ IsSplitMono u := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have htc : TauCeti.IsRepresentationFinite.{u} A :=
    (isRepresentationFinite_iff_tauCeti (k := k) (A := A)).mp h3
  obtain ⟨b, hb⟩ := (TauCeti.isRepresentationFinite_iff_exists_length_le.{u, u, u} k).mp htc
  -- Decompose the regular module `A` into finitely many indecomposable projectives.
  obtain ⟨m, P, ⟨eA⟩, hP⟩ :=
    exists_fin_indecomposable_iso_biproduct (k := k) (ModuleCat.of A A)
  -- Pick a nonzero morphism `P j₀ ⟶ M`.
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let t : ModuleCat.of A A ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton A M x)
  have ht : eA.inv ≫ t ≠ 0 := fun h ↦ hx <| by
    have h0 : t = 0 := by simpa using congrArg (eA.hom ≫ ·) h
    simpa [t] using ConcreteCategory.congr_hom h0 (1 : A)
  obtain ⟨j₀, hj₀⟩ : ∃ j, biproduct.ι P j ≫ eA.inv ≫ t ≠ 0 := by
    by_contra! hzero
    exact ht (biproduct.hom_ext' _ _ fun j ↦ by rw [hzero j, comp_zero])
  -- Suppose for contradiction that no f.g. indecomposable splits into `M`.
  by_contra! hno
  let W := P j₀
  have hstep (s : SummandState A W M) :
      ∃ (s' : SummandState A W M) (ι : s.obj ⟶ s'.obj),
        ¬ IsIso ι ∧ s'.fromBase = s.fromBase ≫ ι ∧
        (s.fromBase ≫ s.toTarget ≠ 0 → s'.fromBase ≫ s'.toTarget ≠ 0) := by
    have := s.fin
    by_cases hnz : s.fromBase ≫ s.toTarget ≠ 0
    · obtain ⟨n, F, i, hF, hi⟩ := exists_leftAlmostSplit_biproduct (k := k) s.obj s.indec
      have hnotSplit : ¬ IsSplitMono s.toTarget := hno s.obj s.toTarget s.fin s.indec
      obtain ⟨l, h, hl⟩ := hi.exists_comp_π_comp_ne_zero hnotSplit hnz
      refine ⟨⟨F l, (hF l).1, (hF l).2, s.fromBase ≫ (i ≫ biproduct.π F l), h⟩,
        i ≫ biproduct.π F l, fun _ ↦ hi.not_isSplitMono
          (TauCeti.isSplitMono_of_isSplitMono_comp i (biproduct.π F l)),
        rfl, fun _ ↦ by simpa only [Category.assoc] using hl⟩
    · have : IsLocalRing (End s.obj) :=
        (TauCeti.indecomposable_iff_isLocalRing_end s.obj
          (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)).mp
          s.indec
      refine ⟨⟨s.obj, s.fin, s.indec, 0, 0⟩, 0, fun h0 ↦ ?_, by simp, fun h ↦ (hnz h).elim⟩
      exact one_ne_zero (α := End s.obj) (End.ext (isIsoZeroSelfEquiv s.obj h0))
  choose next ι hι hbase hnext using hstep
  let s : ℕ → SummandState A W M :=
    fun r ↦ Nat.rec ⟨W, (hP j₀).1, (hP j₀).2, 𝟙 W, biproduct.ι P j₀ ≫ eA.inv ≫ t⟩
      (fun _ st ↦ next st) r
  let link : ∀ r, (s r).obj ⟶ (s (r + 1)).obj := fun r ↦ ι (s r)
  have hcomp_ne (r : ℕ) : (s r).fromBase ≫ (s r).toTarget ≠ 0 := by
    induction r with
    | zero => simpa [s] using hj₀
    | succ r ih => exact hnext (s r) ih
  have hnat := (NatTrans.ofSequence (F := (Functor.const ℕ).obj W)
    (G := Functor.ofSequence (X := fun r ↦ (s r).obj) link) (fun r ↦ (s r).fromBase)
    (fun r ↦ (Category.id_comp _).trans ((hbase (s r)).trans
      (congrArg _ (Functor.ofSequence_map_homOfLE_succ link r).symm)))).naturality
    (homOfLE (Nat.zero_le (2 ^ b - 1)))
  have hvanish :
      (Functor.ofSequence link).map (homOfLE (Nat.zero_le (2 ^ b - 1))) = 0 :=
    TauCeti.ofSequence_map_eq_zero_of_length_le link (fun r ↦ (s r).indec)
      (fun r ↦ hb (s r).obj (s r).fin (s r).indec) (fun r ↦ hι (s r)) le_rfl
  have hzero : (s (2 ^ b - 1)).fromBase = 0 :=
    (Category.id_comp _).symm.trans
      (hnat.trans ((congrArg ((s 0).fromBase ≫ ·) hvanish).trans comp_zero))
  exact hcomp_ne (2 ^ b - 1) (by rw [hzero, zero_comp])

/-- **Internal decomposition under `(RF3)`**: over a representation-finite finite-dimensional
`k`-algebra `A`, every left `A`-module `M` is an internal direct sum of a family of
finite-dimensional indecomposable submodules. -/
private theorem exists_internal_directSum_finDim_indec
    (h3 : IsRepresentationFinite k A) (M : Type u) [AddCommGroup M] [Module A M] :
    ∃ ℱ : Set (Submodule A M),
      (∀ N ∈ ℱ, Module.Finite A N ∧ TauCeti.IsIndecomposableModule A N) ∧
      iSupIndep (fun N : ℱ ↦ (N : Submodule A M)) ∧
      (⨆ N : ℱ, (N : Submodule A M)) = ⊤ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  -- Poset of independent families of f.g. indecomposable submodules whose sum is pure in `M`.
  let Pset : Set (Set (Submodule A M)) :=
    { ℱ | (∀ N ∈ ℱ, Module.Finite A N ∧ TauCeti.IsIndecomposableModule A N) ∧
          iSupIndep (fun N : ℱ ↦ (N : Submodule A M)) ∧
          (sSup ℱ).subtype.IsPureMono }
  have hchain_ub : ∀ C ⊆ Pset, IsChain (· ⊆ ·) C → ∃ ub ∈ Pset, ∀ ℱ ∈ C, ℱ ⊆ ub := by
    intro C hCP hC
    refine ⟨⋃₀ C, ⟨?_, ?_, ?_⟩, fun ℱ hℱ ↦ Set.subset_sUnion_of_mem hℱ⟩
    · rintro N ⟨ℱ, hℱC, hNℱ⟩
      exact (hCP hℱC).1 N hNℱ
    · -- Independence of a chain union reduces to finiteness of sums.
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro t f hmem hsum i hi
      -- Every finite subset of `⋃₀ C` lies inside a single `ℱ ∈ C`.
      have hfin_mem : ∀ s : Finset (⋃₀ C), s.Nonempty →
          ∃ ℱ ∈ C, ∀ x ∈ s, (x : Submodule A M) ∈ ℱ := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | cons a s ha ih =>
          intro _
          obtain ⟨ℱ₁, hℱ₁C, haℱ₁⟩ := a.2
          rcases s.eq_empty_or_nonempty with rfl | hsne
          · refine ⟨ℱ₁, hℱ₁C, fun x hx ↦ ?_⟩
            rw [Finset.mem_singleton.mp hx]
            exact haℱ₁
          · obtain ⟨ℱ₂, hℱ₂C, hsℱ₂⟩ := ih hsne
            obtain ⟨ℱ, hℱC, h1, h2⟩ := hC.directedOn ℱ₁ hℱ₁C ℱ₂ hℱ₂C
            refine ⟨ℱ, hℱC, fun x hx ↦ ?_⟩
            rcases Finset.mem_cons.mp hx with rfl | hxs
            · exact h1 haℱ₁
            · exact h2 (hsℱ₂ x hxs)
      obtain ⟨ℱ, hℱC, htℱ⟩ := hfin_mem t ⟨i, hi⟩
      let emb : { y : ↥(⋃₀ C) // y ∈ t } ↪ ℱ :=
        ⟨fun x ↦ ⟨x.1.1, htℱ x.1 x.2⟩, fun x y hxy ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : ℱ ↦ z.1) hxy))⟩
      let t' : Finset ℱ := t.attach.map emb
      let f' : ℱ → M := fun N ↦ f ⟨N.1, Set.subset_sUnion_of_mem hℱC N.2⟩
      have hf'mem : ∀ N ∈ t', f' N ∈ (N : Submodule A M) := by
        intro N hN
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_map.mp hN
        exact hmem x hx
      have hf'sum : ∑ N ∈ t', f' N = 0 := by
        rw [Finset.sum_map]
        have heq : (∑ x ∈ t.attach, f' (emb x)) = ∑ x ∈ t, f x := by
          conv_rhs => rw [← Finset.sum_attach t f]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [heq, hsum]
      have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hCP hℱC).2.1
      have hi' : emb ⟨i, hi⟩ ∈ t' :=
        Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
      exact hind t' f' hf'mem hf'sum (emb ⟨i, hi⟩) hi'
    · -- Purity of `sSup (⋃₀ C) = sSup ((sSup ·) '' C)`.
      have hsup : sSup (⋃₀ C) = sSup (sSup '' C) := by
        apply le_antisymm
        · refine sSup_le fun N hN ↦ ?_
          obtain ⟨ℱ, hℱC, hNℱ⟩ := hN
          exact (le_sSup hNℱ).trans (le_sSup ⟨ℱ, hℱC, rfl⟩)
        · refine sSup_le ?_
          rintro _ ⟨ℱ, hℱC, rfl⟩
          exact sSup_le_sSup (Set.subset_sUnion_of_mem hℱC)
      rw [hsup]
      refine Submodule.isPureMono_subtype_sSup_of_isChain ?_ ?_
      · rintro _ ⟨ℱ₁, hℱ₁, rfl⟩ _ ⟨ℱ₂, hℱ₂, rfl⟩ _
        rcases hC.total hℱ₁ hℱ₂ with h | h
        · exact Or.inl (sSup_le_sSup h)
        · exact Or.inr (sSup_le_sSup h)
      · rintro _ ⟨ℱ, hℱC, rfl⟩
        exact (hCP hℱC).2.2
  obtain ⟨ℱ, hℱP, hmax⟩ := zorn_subset Pset hchain_ub
  refine ⟨ℱ, hℱP.1, hℱP.2.1, ?_⟩
  have hiSup_eq : (⨆ N : ℱ, (N : Submodule A M)) = sSup ℱ := by
    rw [sSup_eq_iSup]
    simp [iSup_subtype]
  rw [hiSup_eq]
  set S : Submodule A M := sSup ℱ
  by_contra hne
  have : Nontrivial (M ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hne
  -- Extract a finite-dimensional indecomposable direct summand of `M ⧸ S`.
  obtain ⟨X, u, hXfin, hXind, hsplit⟩ :=
    h3.exists_splitMono_of_nontrivial (ModuleCat.of A (M ⧸ S))
  have : Module.Finite A X := hXfin
  have : Module.FinitePresentation A X := Module.finitePresentation_of_finite A X
  -- Lift `u` to `v : X →ₗ[A] M` using purity of `S`.
  obtain ⟨v, hv⟩ := (Submodule.isPureMono_subtype_iff_liftQ S).mp hℱP.2.2 u.hom
  have hu_inj : Function.Injective u.hom := (ModuleCat.mono_iff_injective u).mp inferInstance
  have hv_inj : Function.Injective v :=
    Function.Injective.of_comp (f := S.mkQ) (by rwa [← LinearMap.coe_comp, hv])
  let N : Submodule A M := LinearMap.range v
  let eXN : (X : Type u) ≃ₗ[A] N := LinearEquiv.ofInjective v hv_inj
  have hNfin : Module.Finite A N := Module.Finite.equiv eXN
  have hNind : TauCeti.IsIndecomposableModule A N :=
    ((TauCeti.indecomposable_iff_isIndecomposableModule X).mp hXind).of_linearEquiv eXN
  have hdisj : Disjoint N S := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hxS
    have hux : u.hom x = 0 := by
      rw [← LinearMap.congr_fun hv x, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hxS
    have hx0 : x = 0 := hu_inj (hux.trans (map_zero u.hom).symm)
    rw [hx0, map_zero]
  have hNnotmem : N ∉ ℱ := fun hNℱ ↦ by
    have hle : N ≤ S := le_sSup hNℱ
    have hbot : N = ⊥ := disjoint_self.mp (hdisj.mono_right hle)
    exact Submodule.nontrivial_iff_ne_bot.mp hNind.nontrivial hbot
  -- Show `insert N ℱ ∈ Pset`, contradicting maximality of `ℱ`.
  have hinsP : insert N ℱ ∈ Pset := by
    refine ⟨?_, ?_, ?_⟩
    · rintro L (rfl | hL)
      · exact ⟨hNfin, hNind⟩
      · exact hℱP.1 L hL
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      classical
      intro t f hmem hsum
      let aN : ↥(insert N ℱ) := ⟨N, Set.mem_insert N ℱ⟩
      let t₀ : Finset ↥(insert N ℱ) := t.erase aN
      have ht₀_mem : ∀ x ∈ t₀, x.1 ∈ ℱ := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hne', _⟩
        rcases x.2 with hN' | hℱ'
        · exact (hne' (Subtype.ext hN')).elim
        · exact hℱ'
      have hsum_t₀_mem : (∑ x ∈ t₀, f x) ∈ S :=
        Submodule.sum_mem S fun x hx ↦
          (le_sSup (ht₀_mem x hx)) (hmem x (Finset.mem_of_mem_erase hx))
      have hfN0 : aN ∈ t → f aN = 0 := fun haNt ↦ by
        have hsplit_sum : f aN + ∑ x ∈ t₀, f x = 0 := by
          simpa [t₀] using (Finset.add_sum_erase t f haNt).trans hsum
        have hfNS : f aN ∈ S := by
          have : f aN = -(∑ x ∈ t₀, f x) := eq_neg_of_add_eq_zero_left hsplit_sum
          rw [this]
          exact S.neg_mem hsum_t₀_mem
        exact (Submodule.disjoint_def.mp hdisj) (f aN) (hmem aN haNt) hfNS
      have hsum_t₀ : ∑ x ∈ t₀, f x = 0 := by
        by_cases haNt : aN ∈ t
        · have h1 := (Finset.add_sum_erase t f haNt).trans hsum
          rw [hfN0 haNt, zero_add] at h1
          exact h1
        · simp only [t₀, Finset.erase_eq_of_notMem haNt, hsum]
      -- Transfer `∑ x ∈ t₀, f x = 0` to `ℱ`.
      let emb : { y : ↥(insert N ℱ) // y ∈ t₀ } ↪ ℱ :=
        ⟨fun x ↦ ⟨x.1.1, ht₀_mem x.1 x.2⟩, fun x y hxy ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : ℱ ↦ z.1) hxy))⟩
      let t' : Finset ℱ := t₀.attach.map emb
      let f' : ℱ → M := fun L ↦ f ⟨L.1, Set.mem_insert_of_mem N L.2⟩
      have hf'mem : ∀ L ∈ t', f' L ∈ (L : Submodule A M) := by
        intro L hL
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_map.mp hL
        exact hmem x (Finset.mem_of_mem_erase hx)
      have hf'sum : ∑ L ∈ t', f' L = 0 := by
        rw [Finset.sum_map]
        have heq : (∑ x ∈ t₀.attach, f' (emb x)) = ∑ x ∈ t₀, f x := by
          conv_rhs => rw [← Finset.sum_attach t₀ f]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        rw [heq, hsum_t₀]
      have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hℱP.2.1
      intro i hi
      by_cases hiN : i = aN
      · subst hiN; exact hfN0 hi
      · have hit₀ : i ∈ t₀ := Finset.mem_erase.mpr ⟨hiN, hi⟩
        have hi' : emb ⟨i, hit₀⟩ ∈ t' :=
          Finset.mem_map.mpr ⟨⟨i, hit₀⟩, Finset.mem_attach _ _, rfl⟩
        exact hind t' f' hf'mem hf'sum (emb ⟨i, hit₀⟩) hi'
    · -- Show `(sSup (insert N ℱ)).subtype.IsPureMono` via quotient transitivity.
      have hsup_eq : sSup (insert N ℱ) = N ⊔ S := sSup_insert
      rw [hsup_eq]
      refine Submodule.isPureMono_subtype_of_map_mkQ le_sup_right hℱP.2.2 ?_
      have hmap : (N ⊔ S).map S.mkQ = LinearMap.range u.hom := by
        have hSmap : S.map S.mkQ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro _ ⟨x, hxS, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero S).mpr hxS
        rw [Submodule.map_sup, hSmap, sup_bot_eq]
        ext y
        simp only [Submodule.mem_map, N, LinearMap.mem_range, exists_exists_eq_and]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x, (LinearMap.congr_fun hv x).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x, LinearMap.congr_fun hv x⟩
      rw [hmap]
      -- `LinearMap.range u.hom` is a direct summand of `M ⧸ S` since `u` is a split mono.
      let r : ModuleCat.of A (M ⧸ S) ⟶ X := retraction u
      have hru : r.hom.comp u.hom = LinearMap.id := by
        have hcomp : u ≫ r = 𝟙 X := IsSplitMono.id u
        exact congrArg ModuleCat.Hom.hom hcomp
      let ρ : (M ⧸ S) →ₗ[A] LinearMap.range u.hom := u.hom.rangeRestrict.comp r.hom
      refine LinearMap.isPureMono_of_retraction (r := ρ) (LinearMap.ext fun y ↦ Subtype.ext ?_)
      obtain ⟨x, hx⟩ := y.2
      have hr : r.hom y.1 = x := by
        rw [← hx]
        exact LinearMap.congr_fun hru x
      change u.hom (r.hom y.1) = y.1
      rw [hr, hx]
  have hsub : insert N ℱ ⊆ ℱ := hmax hinsP (Set.subset_insert N ℱ)
  exact hNnotmem (hsub (Set.mem_insert N ℱ))

/-- **The Ringel–Tachikawa theorem**: over a representation-finite finite-dimensional `k`-algebra
`A`, every left `A`-module is isomorphic to a direct sum of copies of finitely many
finite-dimensional indecomposable `A`-modules. -/
theorem IsRepresentationFinite.hasFiniteIndecomposableDirectSum
    (h3 : IsRepresentationFinite k A) : HasFiniteIndecomposableDirectSum k A := by
  let P3 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  have hfinSk : Finite (Skeleton P3.FullSubcategory) := isRepresentationFinite_iff.mp h3
  obtain ⟨n, ⟨eSk⟩⟩ := Finite.exists_equiv_fin (Skeleton P3.FullSubcategory)
  let P : Fin n → ModuleCat.{u} A :=
    fun j ↦ ((fromSkeleton P3.FullSubcategory).obj (eSk.symm j)).obj
  have hP : ∀ j, FiniteDimensional k (P j) ∧ TauCeti.IsIndecomposableModule A (P j) := fun j ↦
    let prop := ((fromSkeleton P3.FullSubcategory).obj (eSk.symm j)).property
    ⟨prop.1, (TauCeti.indecomposable_iff_isIndecomposableModule _).mp prop.2⟩
  refine hasFiniteIndecomposableDirectSum_iff.mpr ⟨n, P, hP, fun M ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hind, htop⟩ := exists_internal_directSum_finDim_indec (k := k) h3 M
  classical
  have hisInt : DirectSum.IsInternal (fun N : ℱ ↦ (N : Submodule A M)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let eInt : M ≃ₗ[A] ⨁ N : ℱ, (N : Submodule A M) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun N : ℱ ↦ (N : Submodule A M))) hisInt).symm
  -- Match each summand `N ∈ ℱ` to its isomorphism class representative `P (idx N)`.
  have hmatch (N : ℱ) : ∃ j : Fin n, Nonempty ((N : Submodule A M) ≃ₗ[A] P j) := by
    have hNfin : Module.Finite A (N : Submodule A M) := (hℱ N.1 N.2).1
    have hNfd : FiniteDimensional k (ModuleCat.of A (N : Submodule A M)) :=
      (module_finite_iff_finiteDimensional (k := k) (A := A) (N : Submodule A M)).mp hNfin
    have hNind : Indecomposable (ModuleCat.of A (N : Submodule A M)) :=
      (TauCeti.indecomposable_iff_isIndecomposableModule _).mpr (hℱ N.1 N.2).2
    let x : Skeleton P3.FullSubcategory :=
      toSkeleton ⟨ModuleCat.of A (N : Submodule A M), hNfd, hNind⟩
    let j : Fin n := eSk x
    have hxeq :
        toSkeleton ⟨P j, ((fromSkeleton P3.FullSubcategory).obj (eSk.symm j)).property⟩ = x := by
      have h1 : toSkeleton ((fromSkeleton P3.FullSubcategory).obj (eSk.symm j)) = eSk.symm j :=
        toSkeleton_fromSkeleton_obj (eSk.symm j)
      simpa [P, j] using h1
    obtain ⟨iso⟩ :=
      (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3 _ ⟨hNfd, hNind⟩).mp hxeq
    exact ⟨j, ⟨iso.symm.toLinearEquiv⟩⟩
  choose idx hEq using hmatch
  let eqFam : ∀ N : ℱ, (N : Submodule A M) ≃ₗ[A] (P (idx N) : Type u) :=
    fun N ↦ Classical.choice (hEq N)
  refine ⟨↥ℱ, idx, ⟨eInt.trans (DFinsupp.mapRange.linearEquiv eqFam)⟩⟩

/-- `(RF3) → (RF1)` for finite-dimensional `k`-algebras: every representation-finite
finite-dimensional `k`-algebra is left pure-semisimple. -/
theorem IsRepresentationFinite.isPureSemisimple (h3 : IsRepresentationFinite k A) :
    IsPureSemisimple A :=
  h3.hasFiniteIndecomposableDirectSum.isPureSemisimple

/-- `(RF3) → (RF2)` for finite-dimensional `k`-algebras: over a representation-finite
finite-dimensional `k`-algebra, every indecomposable module is finite-dimensional. -/
theorem IsRepresentationFinite.everyIndecomposableFiniteDimensional
    (h3 : IsRepresentationFinite k A) : EveryIndecomposableFiniteDimensional k A :=
  h3.hasFiniteIndecomposableDirectSum.everyIndecomposableFiniteDimensional

/-- `(RF3) → (RF4)` for finite-dimensional `k`-algebras: a representation-finite finite-dimensional
`k`-algebra has only finitely many isomorphism classes of indecomposable modules. -/
theorem IsRepresentationFinite.hasFinitelyManyIndecomposables
    (h3 : IsRepresentationFinite k A) : HasFinitelyManyIndecomposables A :=
  h3.hasFiniteIndecomposableDirectSum.hasFinitelyManyIndecomposables

end RingelTachikawa

end Algebra
