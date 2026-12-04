/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.PreTannakian.HopfGelfand
public import PaperLib.CategoryTheory.PreTannakian.SuperVec
public import PaperLib.Meta.Megatheorem

/-!
# Deligne's Exterior-Power Tannakian Reconstruction Theorem

This module provides Deligne's exterior-power Tannakian reconstruction theorem for pre-Tannakian
categories over an algebraically closed field of characteristic zero, together with unconditional
base cases, sharpness counterexamples, and corollaries for categorical dimensions and
symmetric-group tensor functors.

1. **Unconditional finite-group and vector-space realization (standard Lean axioms)**:
   `PaperLib.CategoryTheory.FGModuleCat.exists_comodule_realization` and
   `PaperLib.CategoryTheory.FDRep.exists_comodule_realization` verify the conclusion of Deligne's
   reconstruction theorem unconditionally in `FGModuleCat k` (using `H = k`) and `FDRep k G` for
   any finite group `G` (using `H = TauCeti.ConstantGroup.coordinateRing k G`).
2. **Sharpness via the odd super-line (standard Lean axioms)**:
   `PaperLib.CategoryTheory.SuperVecCat.not_exists_comodule_realization_oddLine_exact` shows that
   dropping the exterior-power vanishing hypothesis falsifies the theorem on `SuperVecCat k`
   (`oddLine k`), where `IsPreTannakian k (SuperVecCat k)` holds but
   `¬ IsZero (exteriorPowerObj k (oddLine k) N)` for every `N : ℕ`.
3. **Deligne's Exterior-Power Tannakian Reconstruction Theorem (`megatheorem`) and corollaries**:
   `PaperLib.CategoryTheory.deligne_exteriorPower_tannakian_reconstruction` states Deligne (2002),
   Theorem 7.1 & Proposition 7.4 together with Deligne (1990), Theorem 2.11: in any pre-Tannakian
   category `C` over an algebraically closed field `k` of characteristic zero, any object `X : C`
   with `IsZero (exteriorPowerObj k X N)` for some `N : ℕ` lies in the essential image of a full,
   faithful, exact, `k`-linear braided strong monoidal functor
   `Φ : TauCeti.FGComoduleCat k H ⥤ C` for a finitely generated commutative Hopf `k`-algebra `H`.
   Combining this with `TauCeti.FGComoduleCat.isZero_exteriorPowerObj_iff` and
   `CategoryTheory.exists_orthogonalHopfGroupPartition_of_commFrobeniusAlg` yields the non-negative
   integer dimension corollary and the symmetric-group tensor functor corollary for commutative
   special Frobenius algebras.

## Main declarations

* `PaperLib.CategoryTheory.FGModuleCat.exists_comodule_realization`: realization in
  `FGModuleCat k` under standard Lean axioms.
* `PaperLib.CategoryTheory.FDRep.exists_comodule_realization`: realization in `FDRep k G` for any
  finite group `G` under standard Lean axioms.
* `PaperLib.CategoryTheory.SuperVecCat.not_exists_comodule_realization_oddLine_exact`: sharpness
  under standard Lean axioms refuting comodule realization for `oddLine k` in `SuperVecCat k`.
* `PaperLib.CategoryTheory.deligne_exteriorPower_tannakian_reconstruction`: Deligne's
  exterior-power Tannakian reconstruction theorem (`megatheorem`).
* `PaperLib.CategoryTheory.IsPreTannakian.exists_nat_scalarDim_eq_of_isZero_exteriorPowerObj`:
  `@[megatheorem_corollary]` proving `scalarDim k C X = d` for a unique `d < N`.
* `PaperLib.CategoryTheory.CommFrobeniusAlg.exists_fdRep_permFunctor_of_isZero_exteriorPowerObj`:
  `@[megatheorem_corollary]` lifting any commutative special Frobenius algebra with vanishing
  exterior power to a `k`-linear braided strong monoidal functor `FDRep k (Equiv.Perm (Fin n)) ⥤ C`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory SymmetricCategory TauCeti
open scoped PaperLib.CategoryTheory

universe u v w

namespace PaperLib.CategoryTheory

/-! ### 1. Unconditional Base Cases and Super-Vector-Space Sharpness -/

section BaseCasesAndSharpness

/-- **Base Case (`FDRep k G`, standard Lean axioms)**: for any field `k` and any finite group
`G : Type u`, every finite-dimensional representation `X : FDRep k G` is realized by the finitely
generated commutative Hopf `k`-algebra `H = TauCeti.ConstantGroup.coordinateRing k G` and the
exact `k`-linear braided strong monoidal equivalence
`CategoryTheory.ConstantGroup.fdRepEquivFGComoduleCat k G`. -/
theorem FDRep.exists_comodule_realization {k : Type u} [Field k]
    {G : Type u} [Group G] [Finite G] (X : FDRep.{u} k G) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : Algebra.FiniteType k H)
      (M : FGComoduleCat.{u, u, u} k H)
      (Φ : FGComoduleCat.{u, u, u} k H ⥤ FDRep.{u} k G)
      (_ : Φ.Full) (_ : Φ.Faithful) (_ : Φ.Additive) (_ : Φ.Linear k) (_ : Φ.Braided)
      (_ : PreservesFiniteLimits Φ) (_ : PreservesFiniteColimits Φ),
      Nonempty (Φ.obj M ≅ X) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let e := CategoryTheory.ConstantGroup.fdRepEquivFGComoduleCat k G
  exact ⟨TauCeti.ConstantGroup.coordinateRing k G, inferInstance, inferInstance,
    CategoryTheory.ConstantGroup.finiteType_coordinateRing k G, e.functor.obj X, e.inverse,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨e.unitIso.symm.app X⟩⟩

/-- **Base Case (`FGModuleCat k`, standard Lean axioms)**: for any field `k`, every
finite-dimensional vector space `X : FGModuleCat k` is realized by the finitely generated
commutative Hopf `k`-algebra `H = TauCeti.ConstantGroup.coordinateRing k PUnit` via the exact
`k`-linear braided strong monoidal equivalence `FGComoduleCat k H ⥤ FGModuleCat k`. -/
theorem FGModuleCat.exists_comodule_realization {k : Type u} [Field k] (X : FGModuleCat.{u} k) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : Algebra.FiniteType k H)
      (M : FGComoduleCat.{u, u, u} k H)
      (Φ : FGComoduleCat.{u, u, u} k H ⥤ FGModuleCat.{u} k)
      (_ : Φ.Full) (_ : Φ.Faithful) (_ : Φ.Additive) (_ : Φ.Linear k) (_ : Φ.Braided)
      (_ : PreservesFiniteLimits Φ) (_ : PreservesFiniteColimits Φ),
      Nonempty (Φ.obj M ≅ X) := by
  let eG := CategoryTheory.ConstantGroup.fdRepEquivFGComoduleCat k PUnit.{u + 1}
  let U : FDRep.{u} k PUnit.{u + 1} ⥤ FGModuleCat.{u} k :=
    Action.forget (FGModuleCat.{u} k) PUnit.{u + 1}
  let trivObj : FGModuleCat.{u} k → FDRep.{u} k PUnit.{u + 1} := fun V ↦
    FDRep.of (Representation.trivial k PUnit.{u + 1} V)
  have hU_full : U.Full :=
    { map_surjective := fun {V W} f ↦
        ⟨⟨f, fun g ↦ by
          have hg : g = 1 := Subsingleton.elim g 1
          rw [hg, map_one, map_one]
          simp⟩, rfl⟩ }
  have hU_ess : U.EssSurj :=
    { mem_essImage := fun V ↦ ⟨trivObj V, ⟨Iso.refl V⟩⟩ }
  have _ : U.IsEquivalence := {}
  let Φ : FGComoduleCat.{u, u, u} k (TauCeti.ConstantGroup.coordinateRing k PUnit.{u + 1}) ⥤
      FGModuleCat.{u} k := eG.inverse ⋙ U
  have hΦ_lin : Φ.Linear k :=
    { map_smul := fun f c ↦ by simp [Φ, Functor.map_smul] }
  let Xrep : FDRep.{u} k PUnit.{u + 1} := trivObj X
  exact ⟨TauCeti.ConstantGroup.coordinateRing k PUnit.{u + 1}, inferInstance, inferInstance,
    CategoryTheory.ConstantGroup.finiteType_coordinateRing k PUnit.{u + 1},
    eG.functor.obj Xrep, Φ, inferInstance, inferInstance, inferInstance, hΦ_lin,
    inferInstance, inferInstance, inferInstance,
    ⟨U.mapIso (eG.unitIso.symm.app Xrep)⟩⟩

/-- **Sharpness (`SuperVecCat k`, standard Lean axioms)**: dropping the exterior-power vanishing
hypothesis falsifies Deligne's reconstruction theorem on the pre-Tannakian category
`SuperVecCat k` over any characteristic-zero field `k`, witnessed by the odd super-line
`SuperVecCat.oddLine k`. -/
theorem SuperVecCat.not_exists_comodule_realization_oddLine_exact
    (k : Type u) [Field k] [CharZero k] :
    ¬ ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : Algebra.FiniteType k H)
      (M : FGComoduleCat.{u, u, u} k H)
      (Φ : FGComoduleCat.{u, u, u} k H ⥤ SuperVecCat k)
      (_ : Φ.Full) (_ : Φ.Faithful) (_ : Φ.Additive) (_ : Φ.Linear k) (_ : Φ.Braided)
      (_ : PreservesFiniteLimits Φ) (_ : PreservesFiniteColimits Φ),
      Nonempty (Φ.obj M ≅ SuperVecCat.oddLine k) := by
  rintro ⟨H, hR, hH, _, M, Φ, _, _, _, hL, hB, _, _, h⟩
  exact SuperVecCat.not_exists_comodule_realization_oddLine k ⟨H, hR, hH, M, Φ, hL, hB, h⟩

end BaseCasesAndSharpness

/-! ### 2. Deligne's Exterior-Power Tannakian Reconstruction Megatheorem -/

section DeligneReconstruction

/-- **Deligne's Exterior-Power Tannakian Reconstruction Theorem**
(P. Deligne, *Catégories tensorielles*, Mosc. Math. J. 2 (2002), no. 2, Theorem 7.1 &
Proposition 7.4, pp. 227–248; P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift,
Vol. II, Progr. Math. 87, Birkhäuser (1990), Theorem 2.11, pp. 111–195):

Let `k` be an algebraically closed field of characteristic zero, let `C` be a pre-Tannakian
category over `k`, and let `X : C` be an object satisfying `IsZero (exteriorPowerObj k X N)` for
some `N : ℕ`. Then there exist a finitely generated commutative Hopf `k`-algebra `H : Type u`, a
finite-dimensional right `H`-comodule `M : FGComoduleCat k H`, a full, faithful, exact, `k`-linear
braided strong monoidal functor `Φ : FGComoduleCat k H ⥤ C`, and an isomorphism `Φ.obj M ≅ X` in
`C`. -/
megatheorem deligne_exteriorPower_tannakian_reconstruction
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] [IsPreTannakian k C]
    (X : C) {N : ℕ} (hN : IsZero (exteriorPowerObj k X N)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : Algebra.FiniteType k H)
      (M : FGComoduleCat.{u, u, u} k H)
      (Φ : FGComoduleCat.{u, u, u} k H ⥤ C)
      (_ : Φ.Full) (_ : Φ.Faithful) (_ : Φ.Additive) (_ : Φ.Linear k) (_ : Φ.Braided)
      (_ : PreservesFiniteLimits Φ) (_ : PreservesFiniteColimits Φ),
      Nonempty (Φ.obj M ≅ X)

end DeligneReconstruction

/-! ### 3. Corollaries: Integer Dimension and Symmetric-Group Tensor Functors -/

section Corollaries

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C] [IsPreTannakian k C]

/-- **Non-negative integer categorical dimension under exterior-power vanishing**:
in any pre-Tannakian category `C` over an algebraically closed field `k` of characteristic zero,
if `IsZero (exteriorPowerObj k X N)`, then `scalarDim k C X` is the image of a unique natural
number `d < N`. -/
@[megatheorem_corollary]
theorem IsPreTannakian.exists_nat_scalarDim_eq_of_isZero_exteriorPowerObj
    (X : C) {N : ℕ} (hN : IsZero (exteriorPowerObj k X N)) :
    ∃! d : ℕ, d < N ∧ IsPreTannakian.scalarDim k C X = (d : k) := by
  obtain ⟨H, _, _, _, M, Φ, _, _, _, _, _, _, _, ⟨e⟩⟩ :=
    deligne_exteriorPower_tannakian_reconstruction (k := k) (C := C) X hN
  have hM_ext : IsZero (exteriorPowerObj k M N) := by
    rw [← isZero_exteriorPowerObj_map_iff k Φ M N]
    exact (isZero_exteriorPowerObj_iff_of_iso k e N).mpr hN
  have hlt : Module.finrank k M < N :=
    (FGComoduleCat.isZero_exteriorPowerObj_iff M N).mp hM_ext
  have hdim : IsPreTannakian.scalarDim k C X = (Module.finrank k M : k) := by
    calc
      IsPreTannakian.scalarDim k C X
        = IsPreTannakian.scalarDim k C (Φ.obj M) :=
            IsPreTannakian.scalarDim_eq_of_iso k C e.symm
      _ = IsPreTannakian.scalarDim k (FGComoduleCat.{u, u, u} k H) M :=
            IsPreTannakian.map_scalarDim k (FGComoduleCat.{u, u, u} k H) Φ M
      _ = (Module.finrank k M : k) := FGComoduleCat.scalarDim_eq_finrank M
  refine ⟨Module.finrank k M, ⟨hlt, hdim⟩, ?_⟩
  rintro d ⟨_, hd⟩
  exact Nat.cast_injective (hd.symm.trans hdim)

/-- **Symmetric-group tensor functor from a commutative special Frobenius algebra with vanishing
exterior power**: in any pre-Tannakian category `C` over an algebraically closed field `k` of
characteristic zero, any commutative special Frobenius algebra `(A, FA)` with
`IsZero (exteriorPowerObj k A N)` has `scalarDim k C A = n` for some `n < N` and is the image of
`FDRep.permFrobeniusAlg k (ULift (Fin n))` under a `k`-linear braided strong monoidal functor
`F : FDRep k (Equiv.Perm (ULift (Fin n))) ⥤ C`. -/
@[megatheorem_corollary]
theorem CommFrobeniusAlg.exists_fdRep_permFunctor_of_isZero_exteriorPowerObj
    {A : C} (FA : CommFrobeniusAlg A) (hspec : FA.IsSpecial)
    {N : ℕ} (hN : IsZero (exteriorPowerObj k A N)) :
    ∃ (n : ℕ) (_ : n < N) (_ : IsPreTannakian.scalarDim k C A = (n : k))
      (F : FDRep.{u} k (Equiv.Perm (ULift.{u} (Fin n))) ⥤ C)
      (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided)
      (e : F.obj (FDRep.permRep k (ULift.{u} (Fin n))) ≅ A),
      ((FDRep.permFrobeniusAlg k (ULift.{u} (Fin n))).map F).IsIso FA e := by
  obtain ⟨H, _, _, _, M, Φ, _, _, _, _, _, _, _, ⟨eΦ⟩⟩ :=
    deligne_exteriorPower_tannakian_reconstruction (k := k) (C := C) A hN
  have hM_ext : IsZero (exteriorPowerObj k M N) := by
    rw [← isZero_exteriorPowerObj_map_iff k Φ M N]
    exact (isZero_exteriorPowerObj_iff_of_iso k eΦ N).mpr hN
  have hlt : Module.finrank k M < N :=
    (FGComoduleCat.isZero_exteriorPowerObj_iff M N).mp hM_ext
  have hdim : IsPreTannakian.scalarDim k C A = (Module.finrank k M : k) := by
    calc
      IsPreTannakian.scalarDim k C A
        = IsPreTannakian.scalarDim k C (Φ.obj M) :=
            IsPreTannakian.scalarDim_eq_of_iso k C eΦ.symm
      _ = IsPreTannakian.scalarDim k (FGComoduleCat.{u, u, u} k H) M :=
            IsPreTannakian.map_scalarDim k (FGComoduleCat.{u, u, u} k H) Φ M
      _ = (Module.finrank k M : k) := FGComoduleCat.scalarDim_eq_finrank M
  let FM : CommFrobeniusAlg M := FA.pullbackOfFullFaithful Φ eΦ
  have hFM_spec : FM.IsSpecial := FA.isSpecial_pullbackOfFullFaithful Φ eΦ hspec
  have hFM_iso : (FM.map Φ).IsIso FA eΦ := FA.isIso_pullbackOfFullFaithful Φ eΦ
  obtain ⟨P, eP, heP⟩ :=
    CategoryTheory.exists_orthogonalHopfGroupPartition_of_commFrobeniusAlg FM hFM_spec
  let e : (P.toFGComoduleCat ⋙ Φ).obj
      (FDRep.permRep k (ULift.{u} (Fin (Module.finrank k M)))) ≅ A :=
    Φ.mapIso eP ≪≫ eΦ
  have he1 : (((FDRep.permFrobeniusAlg k (ULift.{u} (Fin (Module.finrank k M)))).map
      P.toFGComoduleCat).map Φ).IsIso FA e :=
    (heP.map Φ).comp hFM_iso
  have he : ((FDRep.permFrobeniusAlg k (ULift.{u} (Fin (Module.finrank k M)))).map
      (P.toFGComoduleCat ⋙ Φ)).IsIso FA e :=
    CommFrobeniusAlg.IsIso.comp_map P.toFGComoduleCat Φ he1
  exact ⟨Module.finrank k M, hlt, hdim, P.toFGComoduleCat ⋙ Φ, inferInstance,
    { map_smul := fun f c ↦ by simp [Functor.map_smul] }, inferInstance, e, he⟩

end Corollaries

end PaperLib.CategoryTheory
