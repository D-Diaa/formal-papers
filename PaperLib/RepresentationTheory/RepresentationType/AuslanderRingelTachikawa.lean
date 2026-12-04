/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.RingelTachikawa
public import Mathlib.CategoryTheory.Functor.OfSequence

import Mathlib.Algebra.Colimit.Module
import Mathlib.Order.Zorn
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.HaradaSai
import TauCeti.CategoryTheory.AlmostSplit.Finiteness
import TauCeti.CategoryTheory.IrreducibleMorphism

/-!
# The Auslander–Ringel–Tachikawa Theorem

This module completes the unconditional proof under standard Lean axioms of the
**Auslander–Ringel–Tachikawa
theorem** for any finite-dimensional algebra `A` over a field `k`:

- `Algebra.rf_tfae`: the four representation-finiteness conditions
  1. `(RF1)` `Algebra.IsPureSemisimple A` (every left `A`-module is a direct sum of
     indecomposables),
  2. `(RF2)` `Algebra.EveryIndecomposableFiniteDimensional k A` (every indecomposable left
     `A`-module is finite-dimensional over `k`),
  3. `(RF3)` `Algebra.IsRepresentationFinite k A` (finitely many isomorphism classes of
     finite-dimensional indecomposable left `A`-modules),
  4. `(RF4)` `Algebra.HasFinitelyManyIndecomposables A` (finitely many isomorphism classes of all
     indecomposable left `A`-modules)
  are pairwise equivalent.
- `Algebra.isRepresentationFinite_iff_hasFiniteIndecomposableDirectSum`: `(RF3)` holds if and only
  if every left `A`-module is a direct sum of copies of finitely many finite-dimensional
  indecomposables.

Building on `RingelTachikawa.lean` (`(RF3) → HasFiniteIndecomposableDirectSum k A`), the proof
proceeds in three parts:

1. **Infinite non-isomorphism chains under `¬ (RF3)`**
   (`Algebra.exists_nonIso_chain_of_not_isRepresentationFinite`): if `A` has infinitely many
   isomorphism classes of finite-dimensional indecomposables, pigeonhole on the finitely many
   indecomposable summands of `A` and on the finite biproduct targets of left almost split maps
   produces a sequence `f n : X n ⟶ X (n + 1)` of non-isomorphisms between finite-dimensional
   indecomposables whose composites `X 0 ⟶ X n` are all nonzero; by Noetherianity of `X 0`, a
   single element `a : X 0` avoids all kernels `ker(X 0 ⟶ X n)`.
2. **Auslander's theorem `(RF2) → (RF3)`**
   (`Algebra.EveryIndecomposableFiniteDimensional.isRepresentationFinite`): forming the sequential
   filtered colimit `M = Module.DirectLimit` of `(X, f)`, compactness of finitely presented modules
   prevents any finite-dimensional direct summand of `M` from projecting `x₀ = of 0 a` nonzeroly.
   A maximal pure submodule `U ≤ M` avoiding `x₀` (via Zorn's lemma) yields an
   infinite-dimensional indecomposable quotient `M ⧸ U`, contradicting `(RF2)`.
3. **Auslander–Zimmermann-Huisgen theorem `(RF1) → (RF3)`**
   (`Algebra.IsPureSemisimple.isRepresentationFinite`): attaching to the chain `(X, f, a)` the
   descending chain of pp-subgroups `H n M = { ψ(f_{0,n}(a)) | ψ : X n →ₗ[A] M }`, locality of
   `Module.End A (X n)` forces `f_{0,n}(a) ∈ H n (X n) \ H (n + 1) (X n)` for every `n`. Applying
   `(RF1)` to the direct product `∏ n, X n ≃ₗ[A] ⨁ j, N j` and invoking a Chase-type diagonal
   argument shows that outside a finite set `F` of summands `N j`, all coordinates of `H m (X n)`
   (`n ≥ m`) land in `⋂ k, H k (N j)`. Locality of `Module.End A (X n)` then forces every `X n`
   (`n ≥ m`) to be isomorphic to some `N j` with `j ∈ F`, bounding the lengths of `X n` (`n ≥ m`)
   and contradicting the Harada–Sai lemma.

## Main declarations

- `Algebra.exists_nonIso_chain_of_not_isRepresentationFinite`
- `Algebra.EveryIndecomposableFiniteDimensional.isRepresentationFinite`
- `Algebra.IsPureSemisimple.isRepresentationFinite`
- `Algebra.rf_tfae`
- `Algebra.isRepresentationFinite_iff_hasFiniteIndecomposableDirectSum`
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum
open scoped ModuleCat

universe u

namespace Algebra

/-- State for inductively building an infinite chain of non-isomorphisms with infinitely many
reachable isomorphism classes. -/
private structure FertileState (A : Type u) [Ring A] (W : ModuleCat.{u} A)
    {Sk : Type*} (rep : Sk → ModuleCat.{u} A) where
  obj : ModuleCat.{u} A
  fin : Module.Finite A obj
  indec : Indecomposable obj
  fromBase : W ⟶ obj
  fertile : Set.Infinite { s : Sk | ∃ h : obj ⟶ rep s, fromBase ≫ h ≠ 0 }

section AuslanderRingelTachikawa

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-! ### 0. Sequence Transition Maps -/

/-- The underlying `A`-linear map of the composite `X i ⟶ X j` along `Functor.ofSequence f`. -/
private def seqMap {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1)) {i j : ℕ} (h : i ≤ j) :
    (X i : Type u) →ₗ[A] (X j : Type u) :=
  ((Functor.ofSequence f).map (homOfLE h)).hom

private theorem seqMap_refl {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1)) (i : ℕ) :
    seqMap f (le_refl i) = LinearMap.id := by
  change ((Functor.ofSequence f).map (𝟙 i)).hom = LinearMap.id
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem seqMap_comp {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    (seqMap f hjl).comp (seqMap f hij) = seqMap f (hij.trans hjl) := by
  change (((Functor.ofSequence f).map (homOfLE hij)) ≫
    ((Functor.ofSequence f).map (homOfLE hjl))).hom =
    ((Functor.ofSequence f).map (homOfLE (hij.trans hjl))).hom
  rw [← CategoryTheory.Functor.map_comp]
  rfl

private theorem seqMap_succ {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1)) (i : ℕ) :
    seqMap f (Nat.le_add_right i 1) = (f i).hom :=
  congrArg ModuleCat.Hom.hom (Functor.ofSequence_map_homOfLE_succ f i)

/-! ### 1. Infinite Chains of Non-Isomorphisms under `¬ (RF3)` -/

/-- A split monomorphism between indecomposable modules is an isomorphism. -/
private theorem isIso_of_isSplitMono_of_indecomposable {X Y : ModuleCat.{u} A}
    (hX : Indecomposable X) (hY : Indecomposable Y) (f : X ⟶ Y) [IsSplitMono f] : IsIso f := by
  have hXmod := (TauCeti.indecomposable_iff_isIndecomposableModule X).mp hX
  have hYmod := (TauCeti.indecomposable_iff_isIndecomposableModule Y).mp hY
  have : Nontrivial X := hXmod.nontrivial
  have hcomp : (retraction f).hom.comp f.hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom (IsSplitMono.id f)
  have hbij : Function.Bijective f.hom :=
    hYmod.bijective_of_bijective_comp (g := (retraction f).hom)
      (by rw [hcomp]; exact Function.bijective_id)
  exact (ConcreteCategory.isIso_iff_bijective f).mpr hbij

/-- **Infinite chain of non-isomorphisms under `¬ (RF3)`**: if a finite-dimensional `k`-algebra
`A` is not representation-finite, there exist a sequence `X : ℕ → ModuleCat.{u} A` of finitely
generated indecomposable left `A`-modules, a sequence of non-isomorphisms
`f n : X n ⟶ X (n + 1)`, and an element `a : X 0` whose image under every composite
`X 0 ⟶ X n` is nonzero. -/
theorem exists_nonIso_chain_of_not_isRepresentationFinite
    (hnrf : ¬ IsRepresentationFinite k A) :
    ∃ (X : ℕ → ModuleCat.{u} A) (f : ∀ n, X n ⟶ X (n + 1)) (a : X 0),
      (∀ n, Module.Finite A (X n) ∧ Indecomposable (X n)) ∧
      (∀ n, ¬ IsIso (f n)) ∧
      ∀ n, ((Functor.ofSequence f).map (homOfLE (Nat.zero_le n))).hom a ≠ 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let P3 : ObjectProperty (ModuleCat.{u} A) := fun M ↦ FiniteDimensional k M ∧ Indecomposable M
  let Sk := Skeleton P3.FullSubcategory
  have hInfSk : Infinite Sk :=
    not_finite_iff_infinite.mp (fun h ↦ hnrf (isRepresentationFinite_iff.mpr h))
  let rep : Sk → ModuleCat.{u} A := fun s ↦ ((fromSkeleton P3.FullSubcategory).obj s).obj
  have hrep_ind (s : Sk) : Indecomposable (rep s) :=
    ((fromSkeleton P3.FullSubcategory).obj s).property.2
  -- Decompose `A` into finitely many indecomposable projectives; one must be fertile.
  obtain ⟨m, P, ⟨eA⟩, hP⟩ :=
    exists_fin_indecomposable_iso_biproduct (k := k) (ModuleCat.of A A)
  have hcover : (Set.univ : Set Sk) ⊆ ⋃ j : Fin m, { s : Sk | ∃ h : P j ⟶ rep s, h ≠ 0 } := by
    intro s _
    have hnt : Nontrivial (rep s) :=
      ((TauCeti.indecomposable_iff_isIndecomposableModule (rep s)).mp (hrep_ind s)).nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : rep s)
    let t : ModuleCat.of A A ⟶ rep s := ModuleCat.ofHom (LinearMap.toSpanSingleton A (rep s) x)
    have ht : eA.inv ≫ t ≠ 0 := fun h ↦ hx <| by
      have h0 : t = 0 := by simpa using congrArg (eA.hom ≫ ·) h
      simpa [t] using ConcreteCategory.congr_hom h0 (1 : A)
    obtain ⟨j, hj⟩ : ∃ j, biproduct.ι P j ≫ eA.inv ≫ t ≠ 0 := by
      by_contra! hzero
      exact ht (biproduct.hom_ext' _ _ fun j ↦ by rw [hzero j, comp_zero])
    exact Set.mem_iUnion.mpr ⟨j, biproduct.ι P j ≫ eA.inv ≫ t, hj⟩
  have hInfUnion : (⋃ j : Fin m, { s : Sk | ∃ h : P j ⟶ rep s, h ≠ 0 }).Infinite :=
    Set.infinite_univ.mono hcover
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, { s : Sk | ∃ h : P j ⟶ rep s, h ≠ 0 }.Infinite := by
    by_contra! hfin
    exact hInfUnion (Set.finite_iUnion hfin)
  let W := P j₀
  have hWfertile : Set.Infinite { s : Sk | ∃ h : W ⟶ rep s, 𝟙 W ≫ h ≠ 0 } := by
    simpa only [Category.id_comp] using hj₀
  -- Inductive step: factor through a left almost split map and apply pigeonhole.
  have hstep (st : FertileState A W rep) :
      ∃ (st' : FertileState A W rep) (ι : st.obj ⟶ st'.obj),
        ¬ IsIso ι ∧ st'.fromBase = st.fromBase ≫ ι := by
    have := st.fin
    have hfd : FiniteDimensional k st.obj :=
      (module_finite_iff_finiteDimensional (k := k) (A := A) st.obj).mp st.fin
    obtain ⟨n, F, i, hF, hi⟩ := exists_leftAlmostSplit_biproduct (k := k) st.obj st.indec
    let sObj : Sk := toSkeleton ⟨st.obj, hfd, st.indec⟩
    have hDiffInf :
        ({ s : Sk | ∃ h : st.obj ⟶ rep s, st.fromBase ≫ h ≠ 0 } \ {sObj}).Infinite :=
      st.fertile.sdiff (Set.finite_singleton sObj)
    have hsub :
        ({ s : Sk | ∃ h : st.obj ⟶ rep s, st.fromBase ≫ h ≠ 0 } \ {sObj}) ⊆
          ⋃ l : Fin n, { s : Sk |
            ∃ t : F l ⟶ rep s, (st.fromBase ≫ (i ≫ biproduct.π F l)) ≫ t ≠ 0 } := by
      intro s ⟨⟨h, hh⟩, hsne⟩
      have hnotSplit : ¬ IsSplitMono h := fun hsp ↦ by
        have hiso : IsIso h := isIso_of_isSplitMono_of_indecomposable st.indec (hrep_ind s) h
        have hsk : sObj = s := by
          rw [← toSkeleton_fromSkeleton_obj s]
          exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P3
            ⟨hfd, st.indec⟩ ((fromSkeleton P3.FullSubcategory).obj s).property).mpr ⟨asIso h⟩
        exact hsne hsk.symm
      obtain ⟨l, t, ht⟩ := hi.exists_comp_π_comp_ne_zero hnotSplit hh
      exact Set.mem_iUnion.mpr ⟨l, t, by simpa only [Category.assoc] using ht⟩
    obtain ⟨l, hl⟩ : ∃ l : Fin n,
        { s : Sk | ∃ t : F l ⟶ rep s,
          (st.fromBase ≫ (i ≫ biproduct.π F l)) ≫ t ≠ 0 }.Infinite := by
      by_contra! hfin
      exact (hDiffInf.mono hsub) (Set.finite_iUnion hfin)
    refine ⟨⟨F l, (hF l).1, (hF l).2, st.fromBase ≫ (i ≫ biproduct.π F l), hl⟩,
      i ≫ biproduct.π F l, fun _ ↦ hi.not_isSplitMono
        (TauCeti.isSplitMono_of_isSplitMono_comp i (biproduct.π F l)), rfl⟩
  choose next ι hι hbase using hstep
  let st : ℕ → FertileState A W rep :=
    fun r ↦ Nat.rec ⟨W, (hP j₀).1, (hP j₀).2, 𝟙 W, hWfertile⟩ (fun _ cur ↦ next cur) r
  let X : ℕ → ModuleCat.{u} A := fun r ↦ (st r).obj
  let f : ∀ r, X r ⟶ X (r + 1) := fun r ↦ ι (st r)
  have hcomp_eq (r : ℕ) :
      (Functor.ofSequence f).map (homOfLE (Nat.zero_le r)) = (st r).fromBase := by
    induction r with
    | zero =>
      simp only [homOfLE_refl]
      rfl
    | succ r ih =>
      have hfac : homOfLE (Nat.zero_le (r + 1)) =
          homOfLE (Nat.zero_le r) ≫ homOfLE (Nat.le_add_right r 1) := rfl
      rw [hfac, Functor.map_comp, ih, Functor.ofSequence_map_homOfLE_succ]
      exact (hbase (st r)).symm
  have hne_zero (r : ℕ) : seqMap f (Nat.zero_le r) ≠ 0 := fun h0 ↦ by
    have hcat : (st r).fromBase = 0 := by
      rw [← hcomp_eq r]
      exact ModuleCat.hom_ext h0
    obtain ⟨s, h, hh⟩ := (st r).fertile.nonempty
    exact hh (by rw [hcat, zero_comp])
  -- By Noetherianity of `X 0`, the ascending chain of kernels `ker(seqMap f (0 ≤ r))` stabilizes.
  have : Module.Finite A (X 0) := (st 0).fin
  have : IsNoetherian A (X 0) := inferInstance
  let K : ℕ →o Submodule A (X 0) :=
    { toFun := fun r ↦ LinearMap.ker (seqMap f (Nat.zero_le r))
      monotone' := fun r₁ r₂ hle x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← seqMap_comp f (Nat.zero_le r₁) hle, LinearMap.comp_apply, hx, map_zero] }
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) K
  have hKtop : K N ≠ ⊤ := fun htop ↦ hne_zero N <| LinearMap.ext fun x ↦ by
    have hx : x ∈ K N := htop.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hx
  obtain ⟨a, ha⟩ : ∃ a : X 0, a ∉ K N := by
    by_contra! hall
    exact hKtop (Submodule.eq_top_iff'.mpr hall)
  refine ⟨X, f, a, fun r ↦ ⟨(st r).fin, (st r).indec⟩, fun r ↦ hι (st r), fun r h0 ↦ ?_⟩
  have hmem : a ∈ K r := LinearMap.mem_ker.mpr h0
  rcases le_total r N with hle | hle
  · exact ha (K.monotone hle hmem)
  · exact ha ((hN r hle).symm ▸ hmem)

/-! ### 2. Auslander's Theorem `(RF2) → (RF3)` -/

/-- Compactness of finitely presented modules into a sequential `Module.DirectLimit`:
every linear map `g : Q →ₗ[A] DirectLimit G φ` from a finitely presented module `Q` factors
through `DirectLimit.of A ℕ G φ m` for some `m : ℕ`. -/
private theorem exists_factor_directLimit_of_finitePresentation
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module A (G n)]
    {φ : ∀ i j, i ≤ j → G i →ₗ[A] G j} [DirectedSystem G (fun i j h ↦ φ i j h)]
    {Q : Type u} [AddCommGroup Q] [Module A Q] [Module.FinitePresentation A Q]
    (g : Q →ₗ[A] Module.DirectLimit G φ) :
    ∃ (m : ℕ) (g' : Q →ₗ[A] G m), (Module.DirectLimit.of A ℕ G φ m).comp g' = g := by
  obtain ⟨n, r, β, α, hβ, hαβ⟩ := Module.FinitePresentation.exists_fin' A Q
  -- Lift each basis vector `Pi.single j 1` of `Fin n → A`.
  have hlift_gen (j : Fin n) :
      ∃ m x, Module.DirectLimit.of A ℕ G φ m x = g (β (Pi.single j 1)) :=
    Module.DirectLimit.exists_of (g (β (Pi.single j 1)))
  choose mj xj hxj using hlift_gen
  let m₀ : ℕ := Finset.univ.sup mj
  let h₀ : (Fin n → A) →ₗ[A] G m₀ :=
    { toFun := fun v ↦
        ∑ j : Fin n, v j • φ (mj j) m₀ (Finset.le_sup (Finset.mem_univ j)) (xj j)
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hh₀ : (Module.DirectLimit.of A ℕ G φ m₀).comp h₀ = g.comp β := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : A) := by
      ext j'
      simp [Finset.sum_apply, Pi.single_apply]
    change (Module.DirectLimit.of A ℕ G φ m₀)
        (∑ j : Fin n, v j • φ (mj j) m₀ (Finset.le_sup (Finset.mem_univ j)) (xj j)) = g (β v)
    conv_rhs => rw [hv]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, Module.DirectLimit.of_f, hxj]
  -- Kill the finitely many relations `α (Pi.single i 1)` at a sufficiently large stage `m ≥ m₀`.
  have hkill (i : Fin r) : ∃ mi, ∃ hmi : m₀ ≤ mi, φ m₀ mi hmi (h₀ (α (Pi.single i 1))) = 0 := by
    have hz : Module.DirectLimit.of A ℕ G φ m₀ (h₀ (α (Pi.single i 1))) = 0 := by
      have h1 := LinearMap.congr_fun hh₀ (α (Pi.single i 1))
      simp only [LinearMap.comp_apply] at h1
      rw [h1, hαβ.apply_apply_eq_zero, map_zero]
    exact Module.DirectLimit.of.zero_exact hz
  choose mi hmi hmi0 using hkill
  let m : ℕ := max m₀ (Finset.univ.sup mi)
  have hm₀ : m₀ ≤ m := le_max_left _ _
  let h : (Fin n → A) →ₗ[A] G m := (φ m₀ m hm₀).comp h₀
  have hker : LinearMap.ker β ≤ LinearMap.ker h := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    obtain ⟨z, rfl⟩ := (hαβ y).mp hy
    have hz : z = ∑ i : Fin r, z i • Pi.single i (1 : A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, map_smul]
    have hi_le : mi i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
    have hcomp : h (α (Pi.single i 1)) = 0 := by
      change φ m₀ m hm₀ (h₀ (α (Pi.single i 1))) = 0
      rw [← DirectedSystem.map_map (f := fun a b h ↦ φ a b h) (hmi i) hi_le, hmi0 i, map_zero]
    rw [hcomp, smul_zero]
  let eβ : ((Fin n → A) ⧸ LinearMap.ker β) ≃ₗ[A] Q := β.quotKerEquivOfSurjective hβ
  let g' : Q →ₗ[A] G m := ((LinearMap.ker β).liftQ h hker).comp eβ.symm.toLinearMap
  refine ⟨m, g', LinearMap.ext fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hβ q
  have hy : eβ.symm (β y) = Submodule.Quotient.mk y :=
    eβ.symm_apply_apply (Submodule.Quotient.mk y)
  have hg'y : g' (β y) = φ m₀ m hm₀ (h₀ y) := by
    simp only [g', LinearMap.comp_apply, LinearEquiv.coe_coe, hy]
    rfl
  rw [LinearMap.comp_apply, hg'y, Module.DirectLimit.of_f]
  exact LinearMap.congr_fun hh₀ y

/-- **Auslander's theorem `(RF2) → (RF3)`**: over a finite-dimensional `k`-algebra `A`, if every
indecomposable left `A`-module is finite-dimensional over `k`, then `A` is representation-finite. -/
theorem EveryIndecomposableFiniteDimensional.isRepresentationFinite
    (h2 : EveryIndecomposableFiniteDimensional k A) : IsRepresentationFinite k A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  by_contra hnrf
  obtain ⟨X, f, a, hX, hf, ha⟩ := exists_nonIso_chain_of_not_isRepresentationFinite (k := k) hnrf
  let G : ℕ → Type u := fun n ↦ (X n : Type u)
  let φ : ∀ i j, i ≤ j → G i →ₗ[A] G j := fun _ _ h ↦ seqMap f h
  have : DirectedSystem G (fun i j h ↦ φ i j h) :=
    { map_self := fun i x ↦ by
        change seqMap f (le_refl i) x = x
        rw [seqMap_refl]; rfl
      map_map := fun {i j l} hij hjl x ↦ by
        change seqMap f hjl (seqMap f hij x) = seqMap f (hij.trans hjl) x
        rw [← LinearMap.comp_apply, seqMap_comp] }
  let M : Type u := Module.DirectLimit G φ
  let ι : ∀ n, G n →ₗ[A] M := fun n ↦ Module.DirectLimit.of A ℕ G φ n
  let x₀ : M := ι 0 a
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨n, _, hn⟩ := Module.DirectLimit.of.zero_exact h0
    exact ha n hn
  -- No finitely generated direct summand of `M` projects `x₀` nonzeroly.
  have hno_fg_summand : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q],
      Module.Finite A Q →
      ∀ (u : Q →ₗ[A] M) (r : M →ₗ[A] Q), r.comp u = LinearMap.id → r x₀ = 0 := by
    intro Q _ _ hQfin u r hru
    by_contra hr0
    have : Module.FinitePresentation A Q := Module.finitePresentation_of_finite A Q
    obtain ⟨m, u', hu'⟩ := exists_factor_directLimit_of_finitePresentation u
    have hcomp : (r.comp (ι m)).comp u' = LinearMap.id := by
      rw [LinearMap.comp_assoc, hu', hru]
    have hQnt : Nontrivial Q := nontrivial_of_ne (r x₀) 0 hr0
    have hXm_ind : TauCeti.IsIndecomposableModule A (G m) :=
      (TauCeti.indecomposable_iff_isIndecomposableModule (X m)).mp (hX m).2
    have hu'_bij : Function.Bijective u' :=
      hXm_ind.bijective_of_bijective_comp (g := r.comp (ι m))
        (by rw [hcomp]; exact Function.bijective_id)
    -- Therefore `f m : X m ⟶ X (m + 1)` splits, contradicting `¬ IsIso (f m)`.
    let eQm : Q ≃ₗ[A] G m := LinearEquiv.ofBijective u' hu'_bij
    let ρ : G (m + 1) →ₗ[A] G m := eQm.toLinearMap.comp (r.comp (ι (m + 1)))
    have hsplit : ρ.comp (f m).hom = LinearMap.id := LinearMap.ext fun y ↦ by
      have hfm : (f m).hom y = φ m (m + 1) (Nat.le_add_right m 1) y := by
        change (f m).hom y = seqMap f (Nat.le_add_right m 1) y
        rw [seqMap_succ]
      simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe, hfm]
      have hι : ι (m + 1) (φ m (m + 1) (Nat.le_add_right m 1) y) = ι m y :=
        Module.DirectLimit.of_f
      rw [hι]
      have hy : y = u' (eQm.symm y) := (eQm.apply_symm_apply y).symm
      conv_lhs => rw [hy]
      have hr_u' : r (ι m (u' (eQm.symm y))) = eQm.symm y := LinearMap.congr_fun hcomp (eQm.symm y)
      rw [hr_u']
      exact eQm.apply_symm_apply y
    have : IsSplitMono (f m) := IsSplitMono.mk' ⟨ModuleCat.ofHom ρ, ModuleCat.hom_ext hsplit⟩
    exact hf m (isIso_of_isSplitMono_of_indecomposable (hX m).2 (hX (m + 1)).2 (f m))
  -- Zorn's lemma on pure submodules of `M` avoiding `x₀`.
  let Sset : Set (Submodule A M) := { U | U.subtype.IsPureMono ∧ x₀ ∉ U }
  have hbot : (⊥ : Submodule A M) ∈ Sset := ⟨Submodule.isPureMono_subtype_bot, fun h ↦ hx₀ h⟩
  have hchain : ∀ c ⊆ Sset, IsChain (· ≤ ·) c → ∃ ub ∈ Sset, ∀ U ∈ c, U ≤ ub := by
    intro c hcS hc
    refine ⟨sSup c, ⟨Submodule.isPureMono_subtype_sSup_of_isChain hc fun U hU ↦ (hcS hU).1, ?_⟩,
      fun U hU ↦ le_sSup hU⟩
    intro hx
    rcases c.eq_empty_or_nonempty with rfl | hne
    · rw [sSup_empty] at hx; exact hx₀ hx
    · obtain ⟨U, hUc, hxU⟩ := (Submodule.mem_sSup_of_directed hne hc.directedOn).mp hx
      exact (hcS hUc).2 hxU
  obtain ⟨U, _, hUmax⟩ := zorn_le_nonempty₀ Sset (fun c hcS hc _ _ ↦ hchain c hcS hc) ⊥ hbot
  have hUS : U ∈ Sset := hUmax.prop
  -- `M ⧸ U` is indecomposable.
  have hQU_ind : TauCeti.IsIndecomposableModule A (M ⧸ U) := by
    rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
    refine ⟨Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ hUS.2 (htop.symm ▸ Submodule.mem_top),
      fun B₁ B₂ hB ↦ ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hB₁, hB₂⟩ := hboth
    let U₁ : Submodule A M := B₁.comap U.mkQ
    let U₂ : Submodule A M := B₂.comap U.mkQ
    have hUU₁ : U ≤ U₁ := fun z hz ↦ by
      change U.mkQ z ∈ B₁
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hz]
      exact B₁.zero_mem
    have hUU₂ : U ≤ U₂ := fun z hz ↦ by
      change U.mkQ z ∈ B₂
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hz]
      exact B₂.zero_mem
    have hmap₁ : U₁.map U.mkQ = B₁ := Submodule.map_comap_eq_of_surjective U.mkQ_surjective B₁
    have hmap₂ : U₂.map U.mkQ = B₂ := Submodule.map_comap_eq_of_surjective U.mkQ_surjective B₂
    have hpure₁ : U₁.subtype.IsPureMono :=
      Submodule.isPureMono_subtype_of_map_mkQ hUU₁ hUS.1
        (hmap₁.symm ▸ LinearMap.isPureMono_of_retraction
          (r := B₁.projectionOnto B₂ hB)
          (LinearMap.ext fun y ↦ Submodule.projectionOnto_apply_left hB y))
    have hpure₂ : U₂.subtype.IsPureMono :=
      Submodule.isPureMono_subtype_of_map_mkQ hUU₂ hUS.1
        (hmap₂.symm ▸ LinearMap.isPureMono_of_retraction
          (r := B₂.projectionOnto B₁ hB.symm)
          (LinearMap.ext fun y ↦ Submodule.projectionOnto_apply_left hB.symm y))
    have hlt₁ : ¬ U₁ ≤ U := fun hle ↦ hB₁ <| by
      rw [← hmap₁, Submodule.eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero U).mpr (hle hz)
    have hlt₂ : ¬ U₂ ≤ U := fun hle ↦ hB₂ <| by
      rw [← hmap₂, Submodule.eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero U).mpr (hle hz)
    have hx₁ : x₀ ∈ U₁ := by
      by_contra hnot
      exact hlt₁ (hUmax.le_of_ge ⟨hpure₁, hnot⟩ hUU₁)
    have hx₂ : x₀ ∈ U₂ := by
      by_contra hnot
      exact hlt₂ (hUmax.le_of_ge ⟨hpure₂, hnot⟩ hUU₂)
    have hx_inf : U.mkQ x₀ ∈ B₁ ⊓ B₂ := ⟨hx₁, hx₂⟩
    rw [hB.inf_eq_bot, Submodule.mem_bot] at hx_inf
    exact hUS.2 ((Submodule.Quotient.mk_eq_zero U).mp hx_inf)
  -- By `(RF2)`, `M ⧸ U` is finite-dimensional hence f.g., so `U.mkQ` splits, contradicting
  -- `hno_fg_summand`.
  have hQfin : Module.Finite A (M ⧸ U) := by
    have haux : ∀ (Q : ModuleCat.{u} A), TauCeti.IsIndecomposableModule A Q → Module.Finite A Q :=
      fun Q hQ ↦ (module_finite_iff_finiteDimensional (k := k) (A := A) Q).mpr
        ((everyIndecomposableFiniteDimensional_iff.mp h2) Q hQ)
    exact haux (ModuleCat.of A (M ⧸ U)) hQU_ind
  have : Module.FinitePresentation A (M ⧸ U) := Module.finitePresentation_of_finite A (M ⧸ U)
  obtain ⟨s, hs⟩ := (Submodule.isPureMono_subtype_iff_liftQ U).mp hUS.1 LinearMap.id
  have hzero : U.mkQ x₀ = 0 := hno_fg_summand (M ⧸ U) hQfin s U.mkQ hs
  exact hUS.2 ((Submodule.Quotient.mk_eq_zero U).mp hzero)

/-! ### 3. Auslander–Zimmermann-Huisgen Theorem `(RF1) → (RF3)` -/

/-- The `n`-th pp-subgroup attached to a chain `F = Functor.ofSequence f` and base element
`a : X 0`: all images `ψ (f_{0,n}(a))` as `ψ` ranges over `X n →ₗ[A] M`. -/
private def chainSubgroup {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1)) (a : X 0)
    (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] : AddSubgroup M where
  carrier := { y : M | ∃ ψ : X n →ₗ[A] M, ψ (seqMap f (Nat.zero_le n) a) = y }
  add_mem' := by
    rintro _ _ ⟨ψ₁, rfl⟩ ⟨ψ₂, rfl⟩
    exact ⟨ψ₁ + ψ₂, rfl⟩
  zero_mem' := ⟨0, rfl⟩
  neg_mem' := by
    rintro _ ⟨ψ, rfl⟩
    exact ⟨-ψ, rfl⟩

private theorem chainSubgroup_antitone {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    (a : X 0) {M : Type u} [AddCommGroup M] [Module A M] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    chainSubgroup f a n₂ M ≤ chainSubgroup f a n₁ M := by
  rintro y ⟨ψ, rfl⟩
  refine ⟨ψ.comp (seqMap f h), ?_⟩
  rw [LinearMap.comp_apply]
  congr 1
  rw [← LinearMap.comp_apply, seqMap_comp]

private theorem chainSubgroup_map {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    (a : X 0) {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (n : ℕ) (g : M →ₗ[A] N) {y : M} (hy : y ∈ chainSubgroup f a n M) :
    g y ∈ chainSubgroup f a n N := by
  obtain ⟨ψ, rfl⟩ := hy
  exact ⟨g.comp ψ, rfl⟩

private theorem mem_chainSubgroup_pi {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    (a : X 0) {ι : Type} {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (n : ℕ) {z : ∀ i, M i} (hz : ∀ i, z i ∈ chainSubgroup f a n (M i)) :
    z ∈ chainSubgroup f a n (∀ i, M i) := by
  choose ψ hψ using hz
  exact ⟨LinearMap.pi ψ, funext hψ⟩

private theorem chain_elem_mem_chainSubgroup {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    (a : X 0) {m n : ℕ} (h : m ≤ n) :
    seqMap f (Nat.zero_le n) a ∈ chainSubgroup f a m (X n) := by
  refine ⟨seqMap f h, ?_⟩
  rw [← LinearMap.comp_apply, seqMap_comp]

include k in
private theorem chain_elem_notMem_chainSubgroup_succ {X : ℕ → ModuleCat.{u} A}
    (f : ∀ n, X n ⟶ X (n + 1)) (a : X 0)
    (hX : ∀ n, Module.Finite A (X n) ∧ Indecomposable (X n))
    (hf : ∀ n, ¬ IsIso (f n))
    (ha : ∀ n, seqMap f (Nat.zero_le n) a ≠ 0) (n : ℕ) :
    seqMap f (Nat.zero_le n) a ∉ chainSubgroup f a (n + 1) (X n) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Module.Finite A (X n) := (hX n).1
  have hlocCat : IsLocalRing (End (X n)) :=
    (TauCeti.indecomposable_iff_isLocalRing_end (X n)
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)).mp (hX n).2
  have hloc : IsLocalRing (Module.End A (X n)) := (X n).endRingEquiv.isLocalRing
  rintro ⟨ψ, hψ⟩
  let φ : Module.End A (X n) := ψ.comp (f n).hom
  have hφ_fix : φ (seqMap f (Nat.zero_le n) a) = seqMap f (Nat.zero_le n) a := by
    have hstep : (f n).hom (seqMap f (Nat.zero_le n) a) = seqMap f (Nat.zero_le (n + 1)) a := by
      rw [← seqMap_succ, ← LinearMap.comp_apply, seqMap_comp]
    simpa only [φ, LinearMap.comp_apply, hstep] using hψ
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self φ with hu | hu
  · have hbij : Function.Bijective φ := (Module.End.isUnit_iff φ).mp hu
    have hXnt : Nontrivial (X n) :=
      ((TauCeti.indecomposable_iff_isIndecomposableModule (X n)).mp (hX n).2).nontrivial
    have hXsucc_ind :=
      (TauCeti.indecomposable_iff_isIndecomposableModule (X (n + 1))).mp (hX (n + 1)).2
    have hf_bij : Function.Bijective (f n).hom :=
      hXsucc_ind.bijective_of_bijective_comp (g := ψ) hbij
    exact hf n ((ConcreteCategory.isIso_iff_bijective (f n)).mpr hf_bij)
  · have hinj : Function.Injective (⇑(1 - φ)) := ((Module.End.isUnit_iff (1 - φ)).mp hu).1
    have h0 : (1 - φ) (seqMap f (Nat.zero_le n) a) = 0 := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, hφ_fix, sub_self]
    exact ha n (hinj (h0.trans (map_zero (1 - φ)).symm))

/-- State of the Chase-type diagonal construction. -/
private structure ChaseState (J : Type u) where
  boundN : ℕ
  depth : ℕ
  forbid : Finset J

/-- **Chase-type diagonal lemma for `chainSubgroup`**: for any `A`-linear map
`e : (∀ n, X n) →ₗ[A] ⨁ j, N j`, there exist `m : ℕ` and a finite subset `F_fin : Finset J` such
that for every `n ≥ m`, `x ∈ H m (X n)`, and `j ∉ F_fin`, the `j`-th coordinate of `e (single n x)`
lies in `H r (N j)` for all `r : ℕ`. -/
private theorem chase_lemma_chainSubgroup {X : ℕ → ModuleCat.{u} A} (f : ∀ n, X n ⟶ X (n + 1))
    (a : X 0) {J : Type u} {N : J → ModuleCat.{u} A}
    (e : (∀ n : ℕ, (X n : Type u)) →ₗ[A] ⨁ j : J, (N j : Type u)) :
    ∃ (m : ℕ) (F_fin : Finset J),
      ∀ n ≥ m, ∀ x ∈ chainSubgroup f a m (X n),
        ∀ j ∉ F_fin, ∀ r : ℕ,
          DirectSum.component A J (fun i ↦ (N i : Type u)) j
            (e (LinearMap.single A (fun i : ℕ ↦ (X i : Type u)) n x)) ∈
          chainSubgroup f a r (N j) := by
  classical
  by_contra! hfail
  -- Build a strictly increasing sequence `n_t`, depths `k_t`, forbidden sets `F_t`, and distinct
  -- `j_t`.
  have hstep (s : ChaseState J) :
      ∃ (n : ℕ) (x : X n) (j : J) (r : ℕ),
        max s.boundN s.depth ≤ n ∧
        x ∈ chainSubgroup f a (max s.boundN s.depth) (X n) ∧
        j ∉ s.forbid ∧
        DirectSum.component A J (fun i ↦ (N i : Type u)) j
          (e (LinearMap.single A (fun i : ℕ ↦ (X i : Type u)) n x)) ∉
        chainSubgroup f a r (N j) := by
    obtain ⟨n, hn, x, hx, j, hj, r, hr⟩ := hfail (max s.boundN s.depth) s.forbid
    exact ⟨n, x, j, r, hn, hx, hj, hr⟩
  choose stepN stepX stepJ stepR hstepN hstepX hstepJ hstepNot using hstep
  let nextState (s : ChaseState J) : ChaseState J :=
    { boundN := stepN s + 1
      depth := max (s.depth + 1) (stepR s)
      forbid := insert (stepJ s)
        (s.forbid ∪
          (e (LinearMap.single A (fun i : ℕ ↦ (X i : Type u)) (stepN s) (stepX s))).support) }
  let S : ℕ → ChaseState J := fun t ↦ Nat.rec ⟨0, 0, ∅⟩ (fun _ cur ↦ nextState cur) t
  let nt : ℕ → ℕ := fun t ↦ stepN (S t)
  let jt : ℕ → J := fun t ↦ stepJ (S t)
  let rt : ℕ → ℕ := fun t ↦ stepR (S t)
  have hnt_strict : StrictMono nt := strictMono_nat_of_lt_succ fun t ↦ by
    have h1 : (S (t + 1)).boundN ≤ nt (t + 1) := (le_max_left _ _).trans (hstepN (S (t + 1)))
    have h2 : (S (t + 1)).boundN = nt t + 1 := rfl
    omega
  have hdepth_mono : Monotone (fun t ↦ (S t).depth) := monotone_nat_of_le_succ fun t ↦ by
    have h1 : (S t).depth + 1 ≤ (S (t + 1)).depth := le_max_left _ _
    omega
  have hforbid_mono : Monotone (fun t ↦ (S t).forbid) := monotone_nat_of_le_succ fun t ↦
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hrt_le (t : ℕ) : rt t ≤ (S (t + 1)).depth := le_max_right _ _
  have hsupp_le (t : ℕ) :
      (e (LinearMap.single A (fun i : ℕ ↦ (X i : Type u)) (nt t) (stepX (S t)))).support ⊆
        (S (t + 1)).forbid :=
    Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hjt_mem_succ (t : ℕ) : jt t ∈ (S (t + 1)).forbid := Finset.mem_insert_self _ _
  have hjt_notMem (t : ℕ) : jt t ∉ (S t).forbid := hstepJ (S t)
  have hjt_inj : Function.Injective jt := fun t₁ t₂ hEq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hjt_notMem t₂ (hEq ▸ hforbid_mono (Nat.succ_le_of_lt hlt) (hjt_mem_succ t₁))
    · exact hjt_notMem t₁ (hEq.symm ▸ hforbid_mono (Nat.succ_le_of_lt hlt) (hjt_mem_succ t₂))
  -- Assemble the diagonal element `z : ∀ n, X n` with `z (nt t) = stepX (S t)`.
  let z : ∀ n : ℕ, (X n : Type u) := fun n ↦
    if h : ∃ t, nt t = n then
      (h.choose_spec ▸ stepX (S h.choose) : X n)
    else 0
  have hz_at (t : ℕ) : z (nt t) = stepX (S t) := by
    have hex : ∃ t', nt t' = nt t := ⟨t, rfl⟩
    simp only [z, hex, ↓reduceDIte]
    have haux : ∀ (t' : ℕ) (h' : nt t' = nt t), (h' ▸ stepX (S t') : X (nt t)) = stepX (S t) := by
      intro t' h'
      obtain rfl : t' = t := hnt_strict.injective h'
      rfl
    exact haux hex.choose hex.choose_spec
  -- Show `jt t ∈ (e z).support` for every `t : ℕ`, contradicting finiteness of `(e z).support`.
  have hjt_in_supp (t : ℕ) : jt t ∈ (e z).support := by
    rw [DFinsupp.mem_support_toFun]
    let z_lo : ∀ n : ℕ, (X n : Type u) :=
      ∑ i ∈ Finset.range t, LinearMap.single A (fun r : ℕ ↦ (X r : Type u)) (nt i) (stepX (S i))
    let z_mid : ∀ n : ℕ, (X n : Type u) :=
      LinearMap.single A (fun r : ℕ ↦ (X r : Type u)) (nt t) (stepX (S t))
    let z_hi : ∀ n : ℕ, (X n : Type u) := fun n ↦ if nt t < n then z n else 0
    have hz_split : z = z_lo + z_mid + z_hi := by
      funext n
      change z n = z_lo n + z_mid n + z_hi n
      have hlo_eval : z_lo n = ∑ i ∈ Finset.range t,
          (LinearMap.single A (fun r : ℕ ↦ (X r : Type u)) (nt i) (stepX (S i))) n := by
        simp only [z_lo, Finset.sum_apply]
      by_cases hgt : nt t < n
      · have hlo0 : z_lo n = 0 := by
          rw [hlo_eval]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hlt : nt i < n := (hnt_strict (Finset.mem_range.mp hi)).trans hgt
          simp [LinearMap.single_apply, Pi.single_eq_of_ne hlt.ne']
        have hmid0 : z_mid n = 0 := by
          simp [z_mid, LinearMap.single_apply, Pi.single_eq_of_ne hgt.ne']
        simp [hlo0, hmid0, z_hi, hgt]
      · by_cases heq : n = nt t
        · subst heq
          have hlo0 : z_lo (nt t) = 0 := by
            rw [hlo_eval]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hlt : nt i < nt t := hnt_strict (Finset.mem_range.mp hi)
            simp [LinearMap.single_apply, Pi.single_eq_of_ne hlt.ne']
          have hmid1 : z_mid (nt t) = stepX (S t) := by simp [z_mid]
          simp [hz_at t, hlo0, hmid1, z_hi]
        · have hlt_n : n < nt t := lt_of_le_of_ne (not_lt.mp hgt) heq
          have hmid0 : z_mid n = 0 := by
            simp [z_mid, LinearMap.single_apply, Pi.single_eq_of_ne heq]
          have hhi0 : z_hi n = 0 := by simp [z_hi, hgt]
          rw [hmid0, hhi0, add_zero, add_zero, hlo_eval]
          by_cases hex : ∃ i, nt i = n
          · obtain ⟨i, rfl⟩ := hex
            have hit : i ∈ Finset.range t := Finset.mem_range.mpr (hnt_strict.lt_iff_lt.mp hlt_n)
            rw [hz_at i, Finset.sum_eq_single i]
            · simp
            · intro i' _ hne'
              simp [LinearMap.single_apply, Pi.single_eq_of_ne (hnt_strict.injective.ne hne').symm]
            · intro hi'; exact (hi' hit).elim
          · have hz0 : z n = 0 := by simp [z, hex]
            rw [hz0]
            symm
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne' : n ≠ nt i := fun h ↦ hex ⟨i, h.symm⟩
            simp [LinearMap.single_apply, Pi.single_eq_of_ne hne']
    -- `comp (jt t) (e z_lo) = 0`.
    have hcomp_lo : DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z_lo) = 0 := by
      simp only [z_lo, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < t := Finset.mem_range.mp hi
      have hnotSupp : jt t ∉
          (e (LinearMap.single A (fun r : ℕ ↦ (X r : Type u)) (nt i) (stepX (S i)))).support :=
        fun hm ↦ hjt_notMem t (hforbid_mono (Nat.succ_le_of_lt hi_lt) (hsupp_le i hm))
      exact DFinsupp.notMem_support_iff.mp hnotSupp
    -- `z_hi ∈ chainSubgroup f a (rt t) (∀ n, X n)`.
    have hz_hi_mem : z_hi ∈ chainSubgroup f a (rt t) (∀ n : ℕ, (X n : Type u)) := by
      refine mem_chainSubgroup_pi f a (rt t) fun n ↦ ?_
      by_cases hgt : nt t < n
      · simp only [z_hi, hgt, ↓reduceIte]
        by_cases hex : ∃ i, nt i = n
        · obtain ⟨i, rfl⟩ := hex
          rw [hz_at i]
          have hit : t + 1 ≤ i := Nat.succ_le_of_lt (hnt_strict.lt_iff_lt.mp hgt)
          have hdep : rt t ≤ max (S i).boundN (S i).depth :=
            (hrt_le t).trans ((hdepth_mono hit).trans (le_max_right _ _))
          exact chainSubgroup_antitone f a hdep (hstepX (S i))
        · simp only [z, hex, ↓reduceDIte]
          exact AddSubgroup.zero_mem _
      · simp only [z_hi, hgt, ↓reduceIte]
        exact AddSubgroup.zero_mem _
    have hcomp_hi :
        DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z_hi) ∈
          chainSubgroup f a (rt t) (N (jt t)) :=
      chainSubgroup_map f a (rt t)
        ((DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t)).comp e) hz_hi_mem
    -- If `(e z) (jt t) = 0`, then `comp (jt t) (e z_mid) = - comp (jt t) (e z_hi) ∈ H (rt t)`.
    intro hez0
    have hsum0 :
        DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z_mid) +
          DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z_hi) = 0 := by
      have h1 : DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z) = 0 := hez0
      rw [hz_split, map_add, map_add, map_add, map_add, hcomp_lo, zero_add] at h1
      exact h1
    have hmid_mem :
        DirectSum.component A J (fun i ↦ (N i : Type u)) (jt t) (e z_mid) ∈
          chainSubgroup f a (rt t) (N (jt t)) := by
      rw [eq_neg_of_add_eq_zero_left hsum0]
      exact AddSubgroup.neg_mem _ hcomp_hi
    exact hstepNot (S t) hmid_mem
  have hrange_sub : Set.range jt ⊆ ((e z).support : Set J) := by
    rintro _ ⟨t, rfl⟩
    exact Finset.mem_coe.mpr (hjt_in_supp t)
  exact ((Set.infinite_range_of_injective hjt_inj).mono hrange_sub) (Finset.finite_toSet _)

/-- **Auslander–Zimmermann-Huisgen theorem `(RF1) → (RF3)`**: over a finite-dimensional `k`-algebra
`A`, if every left `A`-module is isomorphic to a direct sum of indecomposable modules, then `A` is
representation-finite. -/
theorem IsPureSemisimple.isRepresentationFinite (h1 : IsPureSemisimple A) :
    IsRepresentationFinite k A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  by_contra hnrf
  obtain ⟨X, f, a, hX, hf, ha⟩ := exists_nonIso_chain_of_not_isRepresentationFinite (k := k) hnrf
  -- Apply `(RF1)` to the direct product `∏ n, X n`.
  let P : ModuleCat.{u} A := ModuleCat.of A (∀ n : ℕ, (X n : Type u))
  obtain ⟨J, N, hN, ⟨e⟩⟩ := (isPureSemisimple_iff.mp h1) P
  classical
  -- Apply Chase's lemma to `e : (∀ n, X n) ≃ₗ[A] ⨁ j, N j`.
  obtain ⟨m, F_fin, hChase⟩ := chase_lemma_chainSubgroup f a e.toLinearMap
  -- For every `n ≥ m`, locality of `Module.End A (X n)` forces `X n ≃ₗ[A] N j` for some
  -- `j ∈ F_fin`.
  have hmatch (n : ℕ) (hn : m ≤ n) :
      ∃ j ∈ F_fin, Nonempty ((X n : Type u) ≃ₗ[A] (N j : Type u)) := by
    let inc : (X n : Type u) →ₗ[A] (∀ r : ℕ, (X r : Type u)) :=
      LinearMap.single A (fun r : ℕ ↦ (X r : Type u)) n
    let proj : (∀ r : ℕ, (X r : Type u)) →ₗ[A] (X n : Type u) := LinearMap.proj n
    let p : J → Module.End A (X n) := fun j ↦
      proj.comp (e.symm.toLinearMap.comp
        ((DirectSum.lof A J (fun i ↦ (N i : Type u)) j).comp
          ((DirectSum.component A J (fun i ↦ (N i : Type u)) j).comp (e.toLinearMap.comp inc))))
    let p_rest : Module.End A (X n) := 1 - ∑ j ∈ F_fin, p j
    -- `p_rest (f_{0,n}(a)) ∈ H (n + 1) (X n)`.
    let xn : X n := seqMap f (Nat.zero_le n) a
    let y : ⨁ i : J, (N i : Type u) := e (inc xn)
    have hy_decomp :
        y - ∑ j ∈ F_fin, DirectSum.lof A J (fun i ↦ (N i : Type u)) j (y j) =
          ∑ j ∈ y.support \ F_fin, DirectSum.lof A J (fun i ↦ (N i : Type u)) j (y j) := by
      refine DFinsupp.ext fun i ↦ ?_
      have hsum_eval : ∀ s : Finset J,
          (∑ j ∈ s, DirectSum.lof A J (fun r ↦ (N r : Type u)) j (y j)) i =
            if i ∈ s then y i else 0 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.sum_cons, DFinsupp.add_apply, ih]
          by_cases hia : i = a
          · subst hia
            simp [DirectSum.lof_eq_of, has]
          · simp [DirectSum.lof_eq_of,
              DirectSum.of_eq_of_ne (β := fun r ↦ (N r : Type u)) a i (y a) hia, hia]
      rw [DFinsupp.sub_apply, hsum_eval F_fin, hsum_eval (y.support \ F_fin)]
      by_cases hiF : i ∈ F_fin
      · simp [hiF]
      · by_cases hiS : i ∈ y.support
        · simp [hiF, hiS]
        · have hyi : y i = 0 := DFinsupp.notMem_support_iff.mp hiS
          simp [hiF, hiS, hyi]
    have hp_rest_eval : p_rest xn =
        ∑ j ∈ y.support \ F_fin,
          proj (e.symm (DirectSum.lof A J (fun i ↦ (N i : Type u)) j (y j))) := by
      have h1 : p_rest xn = proj (e.symm (y - ∑ j ∈ F_fin,
          DirectSum.lof A J (fun i ↦ (N i : Type u)) j (y j))) := by
        simp only [p_rest, p, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, map_sum, y]
        congr 1
        rw [e.symm_apply_apply]
        simp [proj, inc]
      rw [h1, hy_decomp, map_sum, map_sum]
    have hp_rest_mem : p_rest xn ∈ chainSubgroup f a (n + 1) (X n) := by
      rw [hp_rest_eval]
      refine AddSubgroup.sum_mem _ fun j hj ↦ ?_
      have hjF : j ∉ F_fin := (Finset.mem_sdiff.mp hj).2
      have hxn_mem : xn ∈ chainSubgroup f a m (X n) := chain_elem_mem_chainSubgroup f a hn
      have hyj : DirectSum.component A J (fun i ↦ (N i : Type u)) j (e (inc xn)) ∈
          chainSubgroup f a (n + 1) (N j) := hChase n hn xn hxn_mem j hjF (n + 1)
      exact chainSubgroup_map f a (n + 1)
        (proj.comp (e.symm.toLinearMap.comp (DirectSum.lof A J (fun i ↦ (N i : Type u)) j))) hyj
    have hnotUnit_rest : ¬ IsUnit p_rest := by
      rintro ⟨u, hu⟩
      have hxn_eq : xn = (↑u⁻¹ : Module.End A (X n)) (p_rest xn) := by
        have hmul : (↑u⁻¹ : Module.End A (X n)) * p_rest = 1 := by rw [← hu]; exact u.inv_mul
        simpa using (LinearMap.congr_fun hmul xn).symm
      have hmem : xn ∈ chainSubgroup f a (n + 1) (X n) := by
        rw [hxn_eq]
        exact chainSubgroup_map f a (n + 1) (↑u⁻¹ : Module.End A (X n)) hp_rest_mem
      exact chain_elem_notMem_chainSubgroup_succ (k := k) f a hX hf ha n hmem
    -- By locality of `Module.End A (X n)`, some `p j` (`j ∈ F_fin`) is a unit.
    have : Module.Finite A (X n) := (hX n).1
    have hlocCat : IsLocalRing (End (X n)) :=
      (TauCeti.indecomposable_iff_isLocalRing_end (X n)
        (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)).mp (hX n).2
    have hloc : IsLocalRing (Module.End A (X n)) := (X n).endRingEquiv.isLocalRing
    have hsumUnit : IsUnit (∑ j ∈ F_fin, p j) := by
      have h1sub : 1 - p_rest = ∑ j ∈ F_fin, p j := sub_sub_cancel 1 _
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self p_rest with h | h
      · exact (hnotUnit_rest h).elim
      · rwa [h1sub] at h
    obtain ⟨j, hjF, hunit⟩ := IsLocalRing.exists_of_isUnit_sum hsumUnit
    have hbij : Function.Bijective (p j) := (Module.End.isUnit_iff (p j)).mp hunit
    have hXnt : Nontrivial (X n) :=
      ((TauCeti.indecomposable_iff_isIndecomposableModule (X n)).mp (hX n).2).nontrivial
    let fwd : (X n : Type u) →ₗ[A] (N j : Type u) :=
      (DirectSum.component A J (fun i ↦ (N i : Type u)) j).comp (e.toLinearMap.comp inc)
    let bwd : (N j : Type u) →ₗ[A] (X n : Type u) :=
      proj.comp (e.symm.toLinearMap.comp (DirectSum.lof A J (fun i ↦ (N i : Type u)) j))
    have hfwd_bij : Function.Bijective fwd :=
      (hN j).bijective_of_bijective_comp (g := bwd) hbij
    exact ⟨j, hjF, ⟨LinearEquiv.ofBijective fwd hfwd_bij⟩⟩
  -- Bound the lengths of `X (m + r)` uniformly by `b := F_fin.sup (fun j ↦ (length A (N j)).toNat)`
  -- and apply the Harada–Sai lemma.
  let b : ℕ := F_fin.sup fun j ↦ (Module.length A (N j)).toNat
  have hlen (r : ℕ) : Module.length A (X (m + r)) ≤ b := by
    obtain ⟨j, hjF, ⟨eXN⟩⟩ := hmatch (m + r) (Nat.le_add_right m r)
    have : Module.Finite A (X (m + r)) := (hX (m + r)).1
    have hneTop : Module.length A (X (m + r)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr
        (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    have heq : Module.length A (X (m + r)) = Module.length A (N j) := eXN.length_eq
    have hNj_neTop : Module.length A (N j) ≠ ⊤ := heq ▸ hneTop
    rw [heq, ← ENat.natCast_toNat hNj_neTop]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun i ↦ (Module.length A (N i)).toNat) hjF)
  -- Apply the Harada–Sai lemma to the tail `r ↦ X (m + r)` to contradict `ha`.
  let X' : ℕ → ModuleCat.{u} A := fun r ↦ X (m + r)
  let f' : ∀ r, X' r ⟶ X' (r + 1) := fun r ↦ f (m + r)
  have hvanish : seqMap f' (Nat.zero_le (2 ^ b - 1)) = 0 := by
    have hv := TauCeti.ofSequence_map_eq_zero_of_length_le f' (fun r ↦ (hX (m + r)).2) hlen
      (fun r ↦ hf (m + r)) le_rfl
    exact congrArg ModuleCat.Hom.hom hv
  have hshift (r : ℕ) : seqMap f (Nat.le_add_right m r) = seqMap f' (Nat.zero_le r) := by
    induction r with
    | zero =>
      exact (seqMap_refl f m).trans (seqMap_refl f' 0).symm
    | succ r ih =>
      rw [← seqMap_comp f (Nat.le_add_right m r) (Nat.le_add_right (m + r) 1),
        ← seqMap_comp f' (Nat.zero_le r) (Nat.le_add_right r 1),
        ih, seqMap_succ, seqMap_succ]
  have hzero : seqMap f (Nat.zero_le (m + (2 ^ b - 1))) = 0 := by
    rw [← seqMap_comp f (Nat.zero_le m) (Nat.le_add_right m (2 ^ b - 1)),
      hshift (2 ^ b - 1), hvanish, LinearMap.zero_comp]
  exact ha (m + (2 ^ b - 1)) (by
    change seqMap f (Nat.zero_le (m + (2 ^ b - 1))) a = 0
    rw [hzero, LinearMap.zero_apply])

end AuslanderRingelTachikawa

/-! ### 4. The Auslander–Ringel–Tachikawa Theorem -/

/-- **The Auslander–Ringel–Tachikawa theorem**: for any finite-dimensional algebra `A` over a
field `k`, the four representation-finiteness conditions
- `(RF1)` `Algebra.IsPureSemisimple A` (every left `A`-module is a direct sum of indecomposables),
- `(RF2)` `Algebra.EveryIndecomposableFiniteDimensional k A` (every indecomposable left
  `A`-module is finite-dimensional over `k`),
- `(RF3)` `Algebra.IsRepresentationFinite k A` (finitely many isomorphism classes of
  finite-dimensional indecomposable left `A`-modules),
- `(RF4)` `Algebra.HasFinitelyManyIndecomposables A` (finitely many isomorphism classes of all
  indecomposable left `A`-modules)
are pairwise equivalent. -/
theorem rf_tfae (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    List.TFAE
      [IsPureSemisimple A,
       EveryIndecomposableFiniteDimensional k A,
       IsRepresentationFinite k A,
       HasFinitelyManyIndecomposables A] := by
  tfae_have 1 → 3 := IsPureSemisimple.isRepresentationFinite
  tfae_have 2 → 3 := EveryIndecomposableFiniteDimensional.isRepresentationFinite
  tfae_have 3 → 1 := IsRepresentationFinite.isPureSemisimple
  tfae_have 3 → 2 := IsRepresentationFinite.everyIndecomposableFiniteDimensional
  tfae_have 3 → 4 := IsRepresentationFinite.hasFinitelyManyIndecomposables
  tfae_have 4 → 3 := HasFinitelyManyIndecomposables.isRepresentationFinite
  tfae_finish

/-- For any finite-dimensional `k`-algebra `A`, representation-finiteness `(RF3)` is equivalent to
the strong finite indecomposable direct-sum property `HasFiniteIndecomposableDirectSum k A`. -/
theorem isRepresentationFinite_iff_hasFiniteIndecomposableDirectSum
    (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] :
    IsRepresentationFinite k A ↔ HasFiniteIndecomposableDirectSum k A :=
  ⟨IsRepresentationFinite.hasFiniteIndecomposableDirectSum,
   HasFiniteIndecomposableDirectSum.isRepresentationFinite⟩

end Algebra
