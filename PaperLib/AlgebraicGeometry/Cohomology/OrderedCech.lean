module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.RingTheory.Flat.Extensions

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Universal Flat Base Change via Ordered Čech Complexes

This module provides universal base change for bounded complexes of flat modules with flat
cohomology and applies it to scheme cohomology via ordered Čech complexes.

## Main declarations

All declarations live in `AlgebraicGeometry.Cohomology.OrderedCech`:

* `nonempty_linearEquiv_homology_extendScalars_of_flat`: if `C : CochainComplex (ModuleCat R) ℕ`
  vanishes in degrees `≥ N`, has flat terms `C.X n`, and has flat cohomology `C.homology n` for
  every `n`, then for **any** `R`-algebra `S` (with no flatness assumption on `R → S`),
  `H^n(S ⊗_R C) ≃ₗ[S] S ⊗_R H^n(C)`.
* `nonempty_linearEquiv_tensor_cohomology_pullback_of_flat`: for a quasi-coherent sheaf `M` on
  `X / Spec R` with flat sections on affine intersections of a finite affine cover and flat
  cohomology `H^n(X, M)` for all `n`, any base change `R → R'` satisfies
  `R' ⊗_R H^n(X, M) ≃ₗ[R'] H^n(X_{R'}, g^* M)`.
* `subsingleton_of_subsingleton_tensorProduct_of_free`: if `M` is a free `R`-module and
  `S ⊗_R M` is subsingleton for a nontrivial `R`-algebra `S`, then `M` is subsingleton.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite TensorProduct
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Cohomology.OrderedCech

section FlatComplexBaseChange

variable {R : Type u} [CommRing R]

/-- The `n`-th cocycle submodule `ker(d^n)` of a cochain complex of `R`-modules. -/
private abbrev cocyclesSubmodule (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Submodule R (C.X n) :=
  LinearMap.ker (C.d n (n + 1)).hom

/-- The `n`-th coboundary submodule of a cochain complex of `R`-modules (`⊥` for `n = 0`,
`range(d^{n-1})` for `n > 0`). -/
private abbrev coboundariesSubmodule (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ∀ n : ℕ, Submodule R (C.X n)
  | 0 => ⊥
  | m + 1 => LinearMap.range (C.d m (m + 1)).hom

private lemma coboundariesSubmodule_le_cocyclesSubmodule
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    coboundariesSubmodule C n ≤ cocyclesSubmodule C n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨x, rfl⟩
    change (C.d (m + 1) (m + 2)).hom ((C.d m (m + 1)).hom x) = 0
    have h := congrArg (fun f ↦ f.hom x) (C.d_comp_d m (m + 1) (m + 2))
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h

/-- Concrete `n`-th cohomology module `Z^n / B^n` of a cochain complex of `R`-modules. -/
private abbrev CochainHomology (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) : Type u :=
  cocyclesSubmodule C n ⧸
    (coboundariesSubmodule C n).comap (cocyclesSubmodule C n).subtype

private lemma sc_next_eq (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' (rfl : n + 1 = n + 1)

private lemma sc_prev_succ_eq (m : ℕ) : (ComplexShape.up ℕ).prev (m + 1) = m :=
  (ComplexShape.up ℕ).prev_eq' (rfl : m + 1 = m + 1)

private lemma d_comp_XIsoOfEq_hom (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ}
    (hk : k = j) : C.d i k ≫ (C.XIsoOfEq hk).hom = C.d i j := by
  subst hk
  simp

private lemma XIsoOfEq_hom_comp_d (C : CochainComplex (ModuleCat.{u} R) ℕ) {i k j : ℕ}
    (hk : i = k) : (C.XIsoOfEq hk).hom ≫ C.d k j = C.d i j := by
  subst hk
  simp

/-- Concrete identification of `C.homology n` with `Z^n / B^n`. -/
private def cochainHomologyEquiv (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    C.homology n ≃ₗ[R] CochainHomology C n := by
  let he3 : (C.sc n).X₃ ≅ C.X (n + 1) := C.XIsoOfEq (sc_next_eq n)
  have hg : (C.sc n).g ≫ he3.hom = C.d n (n + 1) := d_comp_XIsoOfEq_hom C (sc_next_eq n)
  have hker : LinearMap.ker (C.sc n).g.hom = cocyclesSubmodule C n := by
    ext x
    change (C.sc n).g.hom x = 0 ↔ (C.d n (n + 1)).hom x = 0
    have hinj : Function.Injective he3.hom.hom := (ModuleCat.mono_iff_injective he3.hom).mp
      inferInstance
    have h1 : he3.hom.hom ((C.sc n).g.hom x) = (C.d n (n + 1)).hom x := by
      have h := congrArg (fun f ↦ f.hom x) hg
      rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h
    constructor
    · intro hx
      rw [← h1, hx, map_zero]
    · intro hx
      apply hinj
      rw [map_zero, h1, hx]
  have hrange : LinearMap.range (C.sc n).f.hom = coboundariesSubmodule C n := by
    cases n with
    | zero =>
      have hf0 : (C.sc 0).f = 0 := C.shape _ 0 (by simp [ComplexShape.up])
      change LinearMap.range (C.sc 0).f.hom = ⊥
      rw [hf0, ModuleCat.hom_zero, LinearMap.range_zero]
    | succ m =>
      let he1 : C.X m ≅ (C.sc (m + 1)).X₁ := C.XIsoOfEq (sc_prev_succ_eq m).symm
      have hf : he1.hom ≫ (C.sc (m + 1)).f = C.d m (m + 1) :=
        XIsoOfEq_hom_comp_d C (sc_prev_succ_eq m).symm
      have hsurj : Function.Surjective he1.hom.hom := (ModuleCat.epi_iff_surjective he1.hom).mp
        inferInstance
      ext x
      change (∃ y, (C.sc (m + 1)).f.hom y = x) ↔ ∃ z, (C.d m (m + 1)).hom z = x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨z, rfl⟩ := hsurj y
        refine ⟨z, ?_⟩
        have h1 := congrArg (fun f ↦ f.hom z) hf
        rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
        exact h1.symm
      · rintro ⟨z, rfl⟩
        refine ⟨he1.hom.hom z, ?_⟩
        have h1 := congrArg (fun f ↦ f.hom z) hf
        rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
        exact h1
  let eKer : LinearMap.ker (C.sc n).g.hom ≃ₗ[R] cocyclesSubmodule C n :=
    LinearEquiv.ofEq _ _ hker
  have hsub : Submodule.map eKer.toLinearMap (LinearMap.range (C.sc n).moduleCatToCycles) =
      (coboundariesSubmodule C n).comap (cocyclesSubmodule C n).subtype := by
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨a, ha⟩, hxy⟩
      have hyeq : y = x := congrArg Subtype.val hxy
      rw [← hyeq, ← hrange]
      refine ⟨a, ?_⟩
      exact congrArg Subtype.val ha
    · intro hxB
      rw [← hrange] at hxB
      obtain ⟨a, ha⟩ := hxB
      refine ⟨⟨x, hker.symm ▸ hx⟩, ⟨a, Subtype.ext ha⟩, Subtype.ext rfl⟩
  exact (C.sc n).moduleCatHomologyIso.toLinearEquiv ≪≫ₗ Submodule.Quotient.equiv _ _ eKer hsub

/-- Termwise base change `S ⊗[R] C` of a cochain complex of `R`-modules. -/
private abbrev baseChangeComplex (S : Type u) [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) : CochainComplex (ModuleCat.{u} S) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of S (S ⊗[R] C.X n))
    (fun n ↦ ModuleCat.ofHom ((C.d n (n + 1)).hom.baseChange S))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        ← LinearMap.baseChange_comp]
      have h : (C.d (n + 1) (n + 1 + 1)).hom.comp (C.d n (n + 1)).hom = 0 := by
        rw [← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero]
      rw [h, LinearMap.baseChange_zero])

private lemma baseChangeComplex_d_hom (S : Type u) [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ((baseChangeComplex S C).d n (n + 1)).hom = (C.d n (n + 1)).hom.baseChange S := by
  dsimp only [baseChangeComplex]
  rw [CochainComplex.of_d]
  rfl

/-- `ModuleCat.extendScalars (algebraMap R S)` applied to `C` is isomorphic to
`baseChangeComplex S C`. -/
private def extendScalarsComplexIso (S : Type u) [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapHomologicalComplex _).obj C ≅
      baseChangeComplex S C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ModuleCat.extendScalarsAlgebraMapIso (S := S) (C.X n))
    (by
      intro i j hij
      obtain rfl : i + 1 = j := hij
      change (ModuleCat.extendScalarsAlgebraMapIso (S := S) (C.X i)).hom ≫
          (baseChangeComplex S C).d i (i + 1) =
        (ModuleCat.extendScalars (algebraMap R S)).map (C.d i (i + 1)) ≫
          (ModuleCat.extendScalarsAlgebraMapIso (S := S) (C.X (i + 1))).hom
      rw [← Iso.eq_inv_comp]
      apply ModuleCat.hom_ext
      rw [baseChangeComplex_d_hom]
      apply LinearMap.restrictScalars_injective R
      refine TensorProduct.ext' fun s x ↦ ?_
      change ((C.d i (i + 1)).hom.baseChange S) (s ⊗ₜ[R] x) =
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) (C.X (i + 1))).hom
          (((ModuleCat.extendScalars (algebraMap R S)).map (C.d i (i + 1))).hom
            ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (C.X i)).inv (s ⊗ₜ[R] x)))
      rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul]
      exact (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (C.X (i + 1)) s
        ((C.d i (i + 1)).hom x)).symm)

/-- If `C` is bounded above by `N` with flat terms and flat cohomology, then all cocycle and
coboundary submodules of `C` are flat. -/
private lemma flat_coboundaries_and_cocycles (C : CochainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    (hbound : ∀ n ≥ N, IsZero (C.X n))
    [hflatC : ∀ n, Module.Flat R (C.X n)]
    [hflatH : ∀ n, Module.Flat R (C.homology n)] :
    ∀ n, Module.Flat R (coboundariesSubmodule C n) ∧ Module.Flat R (cocyclesSubmodule C n) := by
  have hflatH' : ∀ n, Module.Flat R (CochainHomology C n) := fun n ↦
    Module.Flat.of_linearEquiv (cochainHomologyEquiv C n).symm
  have hstep : ∀ n, Module.Flat R (coboundariesSubmodule C (n + 1)) →
      Module.Flat R (coboundariesSubmodule C n) ∧ Module.Flat R (cocyclesSubmodule C n) := by
    intro n hBn1
    have hZn : Module.Flat R (cocyclesSubmodule C n) := by
      let f : cocyclesSubmodule C n →ₗ[R] C.X n := (cocyclesSubmodule C n).subtype
      let g : C.X n →ₗ[R] coboundariesSubmodule C (n + 1) := (C.d n (n + 1)).hom.rangeRestrict
      have hex : Function.Exact f g := by
        intro x
        simp only [f, g, Submodule.coe_subtype]
        constructor
        · intro hx
          have hx0 : (C.d n (n + 1)).hom x = 0 := congrArg Subtype.val hx
          exact ⟨⟨x, hx0⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact Subtype.ext hy
      exact Function.Exact.flat_left_of_injective_of_surjective hex
        (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict _)
    have hBn : Module.Flat R (coboundariesSubmodule C n) := by
      let i : coboundariesSubmodule C n →ₗ[R] cocyclesSubmodule C n :=
        Submodule.inclusion (coboundariesSubmodule_le_cocyclesSubmodule C n)
      let q : cocyclesSubmodule C n →ₗ[R] CochainHomology C n := Submodule.mkQ _
      have hex : Function.Exact i q := by
        intro x
        simp only [i, q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · intro hx
          exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact hy
      have _ : Module.Flat R (CochainHomology C n) := hflatH' n
      exact Function.Exact.flat_left_of_injective_of_surjective hex
        (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
    exact ⟨hBn, hZn⟩
  have hge : ∀ n ≥ N, Module.Flat R (coboundariesSubmodule C n) ∧
      Module.Flat R (cocyclesSubmodule C n) := by
    intro n hn
    have hsubX : Subsingleton (C.X n) := ModuleCat.subsingleton_of_isZero (hbound n hn)
    have hsubB : Subsingleton (coboundariesSubmodule C n) := inferInstance
    have hsubZ : Subsingleton (cocyclesSubmodule C n) := inferInstance
    exact ⟨inferInstance, inferInstance⟩
  have hdown : ∀ t, Module.Flat R (coboundariesSubmodule C (N - t)) ∧
      Module.Flat R (cocyclesSubmodule C (N - t)) := by
    intro t
    induction t with
    | zero => exact hge N le_rfl
    | succ t ih =>
      by_cases ht : t < N
      · have hsucc : N - (t + 1) + 1 = N - t := by omega
        have hBn1 : Module.Flat R (coboundariesSubmodule C (N - (t + 1) + 1)) := by
          rw [hsucc]; exact ih.1
        exact hstep (N - (t + 1)) hBn1
      · have h0 : N - (t + 1) = 0 := by omega
        have h0' : N - t = 0 := by omega
        rw [h0]; rw [h0'] at ih; exact ih
  intro n
  by_cases hn : n ≤ N
  · have heq : N - (N - n) = n := by omega
    rw [← heq]
    exact hdown (N - n)
  · exact hge n (by omega)

/-- **Universal base change for bounded complexes of flat modules with flat cohomology.**
For any `R`-algebra `S` (not assumed flat), extending scalars commutes with cohomology. -/
theorem nonempty_linearEquiv_homology_extendScalars_of_flat
    {S : Type u} [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    (hbound : ∀ n ≥ N, IsZero (C.X n))
    [hflatC : ∀ n, Module.Flat R (C.X n)]
    [hflatH : ∀ n, Module.Flat R (C.homology n)] (n : ℕ) :
    Nonempty
      ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapHomologicalComplex _).obj
        C).homology n ≃ₗ[S] S ⊗[R] C.homology n) := by
  have hBZflat := flat_coboundaries_and_cocycles C N hbound
  have hflatH' : ∀ m, Module.Flat R (CochainHomology C m) := fun m ↦
    Module.Flat.of_linearEquiv (cochainHomologyEquiv C m).symm
  have hZ_inj : ∀ m, Function.Injective ((cocyclesSubmodule C m).subtype.baseChange S) := by
    intro m
    let f := (cocyclesSubmodule C m).subtype
    let g := (C.d m (m + 1)).hom.rangeRestrict
    have hex : Function.Exact f g := by
      intro x
      simp only [f, g, Submodule.coe_subtype]
      constructor
      · intro hx
        exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact Subtype.ext hy
    have _ : Module.Flat R (coboundariesSubmodule C (m + 1)) := (hBZflat (m + 1)).1
    exact LinearMap.lTensor_injective_of_exact_of_flat g (LinearMap.surjective_rangeRestrict _)
      f (Submodule.injective_subtype _) hex S
  have hB_in_Z_inj : ∀ m, Function.Injective
      ((Submodule.inclusion (coboundariesSubmodule_le_cocyclesSubmodule C m)).baseChange S) := by
    intro m
    let i := Submodule.inclusion (coboundariesSubmodule_le_cocyclesSubmodule C m)
    let q : cocyclesSubmodule C m →ₗ[R] CochainHomology C m := Submodule.mkQ _
    have hex : Function.Exact i q := by
      intro x
      simp only [i, q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
    have _ : Module.Flat R (CochainHomology C m) := hflatH' m
    exact LinearMap.lTensor_injective_of_exact_of_flat q (Submodule.mkQ_surjective _)
      i (Submodule.inclusion_injective _) hex S
  have hB_inj : ∀ m, Function.Injective ((coboundariesSubmodule C m).subtype.baseChange S) := by
    intro m
    have hcomp : (coboundariesSubmodule C m).subtype =
        (cocyclesSubmodule C m).subtype.comp
          (Submodule.inclusion (coboundariesSubmodule_le_cocyclesSubmodule C m)) := rfl
    rw [hcomp, LinearMap.baseChange_comp]
    exact (hZ_inj m).comp (hB_in_Z_inj m)
  have hZ_range : LinearMap.range ((cocyclesSubmodule C n).subtype.baseChange S) =
      cocyclesSubmodule (baseChangeComplex S C) n := by
    let f := (cocyclesSubmodule C n).subtype
    let g := (C.d n (n + 1)).hom.rangeRestrict
    have hex : Function.Exact f g := by
      intro x
      simp only [f, g, Submodule.coe_subtype]
      constructor
      · intro hx; exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩; exact Subtype.ext hy
    have hexS : Function.Exact (f.lTensor S) (g.lTensor S) :=
      lTensor_exact S hex (LinearMap.surjective_rangeRestrict _)
    ext t
    change (∃ z, (f.baseChange S) z = t) ↔ ((baseChangeComplex S C).d n (n + 1)).hom t = 0
    have hfac : ((baseChangeComplex S C).d n (n + 1)).hom t =
        ((coboundariesSubmodule C (n + 1)).subtype.baseChange S) ((g.baseChange S) t) := by
      rw [baseChangeComplex_d_hom, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      rfl
    rw [hfac]
    constructor
    · rintro ⟨z, rfl⟩
      have hz0 : (g.baseChange S) ((f.baseChange S) z) = 0 := (hexS _).mpr ⟨z, rfl⟩
      rw [hz0, map_zero]
    · intro ht
      have hgt : (g.baseChange S) t = 0 := (hB_inj (n + 1)) (by rw [ht, map_zero])
      exact (hexS t).mp hgt
  let eZ : S ⊗[R] cocyclesSubmodule C n ≃ₗ[S] cocyclesSubmodule (baseChangeComplex S C) n :=
    LinearEquiv.ofInjective _ (hZ_inj n) ≪≫ₗ LinearEquiv.ofEq _ _ hZ_range
  let iB := Submodule.inclusion (coboundariesSubmodule_le_cocyclesSubmodule C n)
  have hB_map : Submodule.map eZ.toLinearMap (LinearMap.range (iB.baseChange S)) =
      (coboundariesSubmodule (baseChangeComplex S C) n).comap
        (cocyclesSubmodule (baseChangeComplex S C) n).subtype := by
    cases n with
    | zero =>
      have hsub0 : Subsingleton (S ⊗[R] (⊥ : Submodule R (C.X 0))) := by
        have : Subsingleton (⊥ : Submodule R (C.X 0)) :=
          Submodule.subsingleton_iff_eq_bot.mpr rfl
        infer_instance
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, coboundariesSubmodule, Submodule.mem_bot]
      constructor
      · rintro ⟨z, ⟨b, rfl⟩, hzx⟩
        have hb : b = 0 := Subsingleton.elim b 0
        rw [hb, map_zero, map_zero] at hzx
        exact (congrArg Subtype.val hzx).symm
      · intro hx0
        refine ⟨0, ⟨(0 : S ⊗[R] (⊥ : Submodule R (C.X 0))), map_zero _⟩, Subtype.ext ?_⟩
        simp [hx0]
    | succ m =>
      let g := (C.d m (m + 1)).hom.rangeRestrict
      have hgsurj : Function.Surjective (g.baseChange S) :=
        LinearMap.lTensor_surjective S (LinearMap.surjective_rangeRestrict _)
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, coboundariesSubmodule]
      constructor
      · rintro ⟨z, ⟨b, rfl⟩, hzx⟩
        obtain ⟨y, rfl⟩ := hgsurj b
        refine ⟨y, ?_⟩
        have hval := congrArg Subtype.val hzx
        change ((cocyclesSubmodule C (m + 1)).subtype.baseChange S)
          ((iB.baseChange S) ((g.baseChange S) y)) = x at hval
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          ← LinearMap.baseChange_comp] at hval
        rw [baseChangeComplex_d_hom]
        exact hval
      · rintro ⟨y, rfl⟩
        let y' : S ⊗[R] C.X m := y
        refine ⟨(iB.baseChange S) ((g.baseChange S) y'), ⟨(g.baseChange S) y', rfl⟩,
          Subtype.ext ?_⟩
        change ((cocyclesSubmodule C (m + 1)).subtype.baseChange S)
          ((iB.baseChange S) ((g.baseChange S) y')) = ((baseChangeComplex S C).d m (m + 1)).hom y'
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          ← LinearMap.baseChange_comp, baseChangeComplex_d_hom]
        rfl
  let q : cocyclesSubmodule C n →ₗ[R] CochainHomology C n := Submodule.mkQ _
  have hexq : Function.Exact iB q := by
    intro x
    simp only [iB, q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
  have hkerq : LinearMap.ker (q.baseChange S) = LinearMap.range (iB.baseChange S) := by
    ext x
    exact lTensor_exact S hexq (Submodule.mkQ_surjective _) x
  have hsurjq : Function.Surjective (q.baseChange S) :=
    LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _)
  let eQuot : ((S ⊗[R] cocyclesSubmodule C n) ⧸ LinearMap.range (iB.baseChange S)) ≃ₗ[S]
      S ⊗[R] CochainHomology C n :=
    Submodule.quotEquivOfEq _ _ hkerq.symm ≪≫ₗ
      (q.baseChange S).quotKerEquivOfSurjective hsurjq
  let eBaseH : CochainHomology (baseChangeComplex S C) n ≃ₗ[S] S ⊗[R] CochainHomology C n :=
    (Submodule.Quotient.equiv _ _ eZ hB_map).symm ≪≫ₗ eQuot
  exact ⟨(HomologicalComplex.homologyMapIso (extendScalarsComplexIso S C) n).toLinearEquiv ≪≫ₗ
    cochainHomologyEquiv (baseChangeComplex S C) n ≪≫ₗ eBaseH ≪≫ₗ
    LinearEquiv.baseChange R S _ _ (cochainHomologyEquiv C n).symm⟩

/-- **Universal base change for scheme cohomology when cohomology modules are flat.**
Let `X` be over `Spec R`, `R → R'` any ring map, `Y = X ×_R R'` with projection `g : Y ⟶ X`.
Suppose `X` is covered by a finite family `U` of opens with affine nonempty finite intersections,
`M` is a quasi-coherent sheaf with flat sections over those intersections, and `Cohomology M n`
is a flat `R`-module for every `n`. Then
`R' ⊗_R H^n(X, M) ≃ₗ[R'] H^n(Y, g^* M)` for every `n`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback_of_flat
    {R' : Type u} [CommRing R'] [Algebra R R']
    {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent]
    (hflatM : ∀ s : Finset ι, s.Nonempty →
      Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (s.inf U))))
    (hflatH : ∀ n : ℕ, Module.Flat R (Scheme.Modules.Cohomology M n)) (n : ℕ) :
    Nonempty (R' ⊗[R] Scheme.Modules.Cohomology M n ≃ₗ[R']
      Scheme.Modules.Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  classical
  let m := Nat.card ι
  obtain ⟨k, ⟨eFin⟩⟩ := Finite.exists_equiv_fin ι
  have hmk : m = k := by
    dsimp [m]
    rw [Nat.card_congr eFin, Nat.card_fin]
  let e : ULift.{u} (Fin m) ≃ ι := Equiv.ulift.trans ((finCongr hmk).trans eFin.symm)
  let _ : LinearOrder (ULift.{u} (Fin m)) := LinearOrder.lift' ULift.down ULift.down_injective
  let V : ULift.{u} (Fin m) → X.Opens := U ∘ e
  have hV : ∀ s : Finset (ULift.{u} (Fin m)), s.Nonempty → IsAffineOpen (s.inf V) := by
    intro s hs
    have hinf : s.inf V = (s.image e).inf U := by simp [V, Finset.inf_image]
    rw [hinf]
    exact hU (s.image e) (hs.image e)
  have hcoverV : ⨆ j, V j = ⊤ := by
    rw [← hcover]
    exact e.surjective.iSup_comp U
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj M
  let Č := (cechComplexFunctor V).obj P
  let Čₒ := (strictMonoCechComplexFunctor V).obj P
  let hEq : HomotopyEquiv Č Čₒ := strictMonoCechComplexHomotopyEquiv V P
  have hbound : ∀ k ≥ m, IsZero (Čₒ.X k) := fun k hk ↦
    isZero_strictMonoCechComplexFunctor_obj_X V (by
      have hcard : Nat.card (ULift.{u} (Fin m)) = m := by simp
      omega) P
  have hflatČₒ : ∀ k, Module.Flat R (Čₒ.X k) := by
    intro k
    have hflatFac : ∀ a : {a : Fin (k + 1) → ULift.{u} (Fin m) // StrictMono a},
        Module.Flat R (P.obj (op (∏ᶜ fun j ↦ V (a.1 j)))) := by
      intro a
      let s : Finset ι := Finset.univ.image (fun j ↦ e (a.1 j))
      have hs : s.Nonempty := ⟨e (a.1 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have heq : (∏ᶜ fun j ↦ V (a.1 j)) = s.inf U := by
        apply le_antisymm
        · refine Finset.le_inf fun i hi ↦ ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
          exact (Pi.π (fun j ↦ V (a.1 j)) j).le
        · exact (Pi.lift fun j ↦ homOfLE (Finset.inf_le (Finset.mem_image_of_mem _
            (Finset.mem_univ j)))).le
      let eIso : P.obj (op (∏ᶜ fun j ↦ V (a.1 j))) ≅ P.obj (op (s.inf U)) :=
        P.mapIso (eqToIso heq.symm).op
      have _ : Module.Flat R (P.obj (op (s.inf U))) := hflatM s hs
      exact Module.Flat.of_linearEquiv eIso.toLinearEquiv
    have hprod : Čₒ.X k ≅ ModuleCat.of R
        (∀ a : {a : Fin (k + 1) → ULift.{u} (Fin m) // StrictMono a},
          P.obj (op (∏ᶜ fun j ↦ V (a.1 j)))) :=
      ((isLimitStrictMonoCechComplexFan V P k).conePointUniqueUpToIso (limit.isLimit _)) ≪≫
        ModuleCat.piIsoPi _
    exact Module.Flat.of_linearEquiv hprod.toLinearEquiv
  have hflatHČₒ : ∀ k, Module.Flat R (Čₒ.homology k) := by
    intro k
    have _ : Module.Flat R (Scheme.Modules.Cohomology M k) := hflatH k
    exact Module.Flat.of_linearEquiv
      ((hEq.toHomologyIso k).symm.toLinearEquiv ≪≫ₗ
        Scheme.Modules.homologyCechComplexLinearEquiv (S := R) V hV hcoverV M k)
  let E := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  have hEeq : HomotopyEquiv ((E.mapHomologicalComplex _).obj Č)
      ((E.mapHomologicalComplex _).obj Čₒ) :=
    E.mapHomotopyEquiv hEq
  obtain ⟨eBC⟩ := nonempty_linearEquiv_homology_extendScalars_of_flat (S := R') Čₒ m hbound n
  obtain ⟨eY⟩ :=
    nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
      H M V hV hcoverV n
  refine ⟨LinearEquiv.baseChange R R' _ _
      ((Scheme.Modules.homologyCechComplexLinearEquiv (S := R) V hV hcoverV M n).symm ≪≫ₗ
        (hEq.toHomologyIso n).toLinearEquiv) ≪≫ₗ
    eBC.symm ≪≫ₗ (hEeq.toHomologyIso n).symm.toLinearEquiv ≪≫ₗ eY⟩

/-- If `M` is a free `R`-module and `S ⊗[R] M` is subsingleton for a nontrivial `R`-algebra `S`,
then `M` is subsingleton. -/
theorem subsingleton_of_subsingleton_tensorProduct_of_free
    {S M : Type u} [CommRing S] [Algebra R S] [Nontrivial S]
    [AddCommGroup M] [Module R M] [Module.Free R M]
    (h : Subsingleton (S ⊗[R] M)) : Subsingleton M := by
  let b := Module.Free.chooseBasis R M
  let bS := b.baseChange S
  refine ⟨fun x y ↦ ?_⟩
  apply b.ext_elem
  intro i
  exfalso
  have h0 : bS i = 0 := Subsingleton.elim _ _
  have h1 : bS.repr (bS i) i = 1 := by simp
  rw [h0, map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

end FlatComplexBaseChange

end AlgebraicGeometry.Cohomology.OrderedCech

end
