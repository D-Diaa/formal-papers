/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Coalgebra.TensorCofree
public import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar.Augmentation

import Mathlib.Algebra.TrivSqZeroExt.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Extension
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Grading

/-!
# Coaugmented DG Coalgebras, Conilpotency, and the Cobar Construction

This module develops internally `ℤ`-graded coalgebras, coaugmented and conilpotent differential
graded coalgebras, the reduced non-counital DG coalgebra structure on `ker ε`, the cobar DG
algebra `Ω C` with its canonical augmentation, and morphisms of coaugmented DG coalgebras over
any commutative ring `R`, under standard Lean axioms.

## Main definitions

* `PaperLib.BarCobar.IsGradedCoalgebra`: an internally `ℤ`-graded coalgebra whose comultiplication
  and counit are homogeneous of degree zero.
* `PaperLib.BarCobar.IsCoaugDGCoalgebra`: a coaugmented differential graded coalgebra.
* `PaperLib.BarCobar.IsConilpotentCoaugDGCoalgebra`: a conilpotent coaugmented DG coalgebra.
* `PaperLib.BarCobar.reducedCoalgebraGrading`, `PaperLib.BarCobar.reducedCoalgebraDiff`,
  `PaperLib.BarCobar.cobarDGA`, `PaperLib.BarCobar.cobarAug`: the reduced non-counital DG
  coalgebra on `ker ε` and its cobar differential graded algebra `Ω C` with canonical augmentation.
* `PaperLib.BarCobar.CoaugDGCoalgHom`: morphisms of coaugmented DG coalgebras.

## Main results

* `PaperLib.BarCobar.isNonCounitalDGCoalgebra_kerCounit`: `ker ε` with `Coalgebra.kerCounitComul`
  is a non-counital DG coalgebra.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer (2012), Chapter 2 (Section 2.2), ISBN 978-3-642-30361-6.

## Tags

differential graded coalgebra, cobar construction, conilpotent coalgebra
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.BarCobar

universe uR uC uD uE uA uB

/-! ### 1. Coaugmented DG coalgebras, conilpotency, and the cobar construction -/

section CoaugDGCoalgebra

variable {R : Type uR} {C : Type uC} [CommRing R] [AddCommGroup C] [Module R C]

variable [Coalgebra R C]

/-- An internally `ℤ`-graded coalgebra over `R` has degree-zero comultiplication and degree-zero
counit (vanishing outside degree zero). -/
class IsGradedCoalgebra (G : TauCeti.InternalGrading R C ℤ) : Prop where
  /-- The comultiplication has degree zero for the total grading on `C ⊗ C`. -/
  isHomogeneous_comul :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C))
      G.piece (G.tensorProduct G).piece 0
  /-- The counit has degree zero, i.e., vanishes on homogeneous elements of nonzero degree. -/
  isHomogeneous_counit :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := C))
      G.piece (TauCeti.trivialGrading R R) 0

namespace IsGradedCoalgebra

variable {G : TauCeti.InternalGrading R C ℤ}

/-- In a graded coalgebra, the counit vanishes on homogeneous elements of nonzero degree. -/
theorem counit_eq_zero_of_mem (hG : IsGradedCoalgebra G) {p : ℤ} {c : C}
    (hc : c ∈ G.piece p) (hp : p ≠ 0) : Coalgebra.counit (R := R) c = 0 := by
  have hm := hG.isHomogeneous_counit.map_mem hc
  rw [add_zero] at hm
  exact (TauCeti.mem_trivialGrading_iff R R).mp hm |>.resolve_left hp

/-- In a graded coalgebra, the counit is invariant under any Koszul twist. -/
theorem counit_koszulTwist (hG : IsGradedCoalgebra G) (q : ℤ) (c : C) :
    Coalgebra.counit (R := R) (G.koszulTwist q c) = Coalgebra.counit (R := R) c :=
  G.map_koszulTwist_of_map_eq_zero (Coalgebra.counit (R := R) (A := C)).toAddMonoidHom
    (fun _ _ hc hp ↦ hG.counit_eq_zero_of_mem hc hp) q c

/-- In a graded coalgebra, comultiplication commutes with any Koszul twist. -/
theorem comul_koszulTwist (hG : IsGradedCoalgebra G) (q : ℤ) (c : C) :
    Coalgebra.comul (R := R) (G.koszulTwist q c) =
      TensorProduct.map (G.koszulTwist q) (G.koszulTwist q) (Coalgebra.comul (R := R) c) := by
  rw [← TauCeti.InternalGrading.koszulTwist_tensorProduct,
    hG.isHomogeneous_comul.koszulTwist_apply q c, mul_zero, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul]

end IsGradedCoalgebra

variable [Coalgebra.Coaugmented R C]

/-- A **coaugmented differential graded coalgebra** over `R`: an internally `ℤ`-graded
coaugmented `R`-coalgebra whose comultiplication, counit, and coaugmentation unit are in degree
zero, equipped with a square-zero degree-one coderivation `dC` annihilating `coaugUnit R C`. -/
structure IsCoaugDGCoalgebra (G : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C) : Prop where
  /-- The comultiplication has degree zero for the total grading on `C ⊗ C`. -/
  isHomogeneous_comul :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C))
      G.piece (G.tensorProduct G).piece 0
  /-- The counit has degree zero, i.e., vanishes outside degree zero. -/
  isHomogeneous_counit :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := C))
      G.piece (TauCeti.trivialGrading R R) 0
  /-- The coaugmentation unit lies in degree zero. -/
  coaugUnit_mem_zero : Coalgebra.coaugUnit R C ∈ G.piece 0
  /-- The differential raises homogeneous degree by one. -/
  map_mem : ∀ {p : ℤ} {c : C}, c ∈ G.piece p → dC c ∈ G.piece (p + 1)
  /-- The differential squares to zero. -/
  sq_zero (c : C) : dC (dC c) = 0
  /-- The differential annihilates the coaugmentation unit. -/
  map_coaugUnit : dC (Coalgebra.coaugUnit R C) = 0
  /-- The differential satisfies the Koszul-signed co-Leibniz rule. -/
  comul_differential :
    Coalgebra.comul (R := R) (A := C) ∘ₗ dC =
      (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC) ∘ₗ
        Coalgebra.comul (R := R) (A := C)

/-- Equivalence characterizing `IsCoaugDGCoalgebra G dC`. -/
theorem isCoaugDGCoalgebra_iff (G : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C) :
    IsCoaugDGCoalgebra G dC ↔
      TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C))
        G.piece (G.tensorProduct G).piece 0 ∧
      TauCeti.LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := C))
        G.piece (TauCeti.trivialGrading R R) 0 ∧
      Coalgebra.coaugUnit R C ∈ G.piece 0 ∧
      (∀ {p : ℤ} {c : C}, c ∈ G.piece p → dC c ∈ G.piece (p + 1)) ∧
      (∀ c : C, dC (dC c) = 0) ∧
      dC (Coalgebra.coaugUnit R C) = 0 ∧
      Coalgebra.comul (R := R) (A := C) ∘ₗ dC =
        (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC) ∘ₗ
          Coalgebra.comul (R := R) (A := C) :=
  ⟨fun h ↦ ⟨h.isHomogeneous_comul, h.isHomogeneous_counit, h.coaugUnit_mem_zero, h.map_mem,
      h.sq_zero, h.map_coaugUnit, h.comul_differential⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A **conilpotent coaugmented differential graded coalgebra**: a coaugmented DG coalgebra whose
underlying coaugmented coalgebra is conilpotent. -/
structure IsConilpotentCoaugDGCoalgebra (G : TauCeti.InternalGrading R C ℤ)
    (dC : C →ₗ[R] C) : Prop extends IsCoaugDGCoalgebra G dC where
  /-- Conilpotence of the underlying coaugmented coalgebra. -/
  isConilpotent : Coalgebra.IsConilpotentCoaugmented R C

/-- Equivalence characterizing `IsConilpotentCoaugDGCoalgebra G dC`. -/
theorem isConilpotentCoaugDGCoalgebra_iff (G : TauCeti.InternalGrading R C ℤ)
    (dC : C →ₗ[R] C) :
    IsConilpotentCoaugDGCoalgebra G dC ↔
      IsCoaugDGCoalgebra G dC ∧ Coalgebra.IsConilpotentCoaugmented R C :=
  ⟨fun h ↦ ⟨h.toIsCoaugDGCoalgebra, h.isConilpotent⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsCoaugDGCoalgebra

variable {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}

/-- Every coaugmented DG coalgebra has an underlying graded coalgebra structure. -/
theorem toIsGradedCoalgebra (hC : IsCoaugDGCoalgebra G dC) : IsGradedCoalgebra G where
  isHomogeneous_comul := hC.isHomogeneous_comul
  isHomogeneous_counit := hC.isHomogeneous_counit

/-- The differential of a coaugmented DG coalgebra is homogeneous of degree one. -/
theorem isHomogeneous_diff (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.LinearMap.IsHomogeneous dC G.piece G.piece 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hc ↦ hC.map_mem hc

/-- The counit vanishes on every homogeneous element of nonzero degree. -/
theorem counit_eq_zero_of_mem (hC : IsCoaugDGCoalgebra G dC) {p : ℤ} {c : C}
    (hc : c ∈ G.piece p) (hp : p ≠ 0) : Coalgebra.counit (R := R) c = 0 :=
  hC.toIsGradedCoalgebra.counit_eq_zero_of_mem hc hp

/-- The counit is invariant under any Koszul twist. -/
theorem counit_koszulTwist (hC : IsCoaugDGCoalgebra G dC) (q : ℤ) (c : C) :
    Coalgebra.counit (R := R) (G.koszulTwist q c) = Coalgebra.counit (R := R) c :=
  hC.toIsGradedCoalgebra.counit_koszulTwist q c

/-- The differential anticommutes with the degree-one Koszul twist. -/
theorem koszulTwist_diff (hC : IsCoaugDGCoalgebra G dC) (c : C) :
    G.koszulTwist 1 (dC c) = -dC (G.koszulTwist 1 c) := by
  rw [hC.isHomogeneous_diff.koszulTwist_apply 1 c, mul_one, Int.negOnePow_one, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- The comultiplication commutes with the Koszul twist. -/
theorem comul_koszulTwist (hC : IsCoaugDGCoalgebra G dC) (q : ℤ) (c : C) :
    Coalgebra.comul (R := R) (G.koszulTwist q c) =
      TensorProduct.map (G.koszulTwist q) (G.koszulTwist q) (Coalgebra.comul (R := R) c) :=
  hC.toIsGradedCoalgebra.comul_koszulTwist q c

/-- The co-Leibniz rule applied to an element. -/
theorem comul_diff_apply (hC : IsCoaugDGCoalgebra G dC) (c : C) :
    Coalgebra.comul (R := R) (dC c) =
      dC.rTensor C (Coalgebra.comul (R := R) c) +
        TensorProduct.map (G.koszulTwist 1) dC (Coalgebra.comul (R := R) c) :=
  LinearMap.congr_fun hC.comul_differential c

/-- The counit annihilates every value of `dC`. -/
theorem counit_diff_apply (hC : IsCoaugDGCoalgebra G dC) (c : C) :
    Coalgebra.counit (R := R) (dC c) = 0 := by
  let e : C →ₗ[R] R := Coalgebra.counit (R := R) (A := C)
  let E := TensorProduct.map e e
  let repr := Coalgebra.Repr.arbitrary R c
  have he (z : C) : E (Coalgebra.comul (R := R) z) = e z ⊗ₜ[R] (1 : R) := by
    have h := Coalgebra.sum_map_tmul_counit_eq e z (repr := Coalgebra.Repr.arbitrary R z)
    rw [← (Coalgebra.Repr.arbitrary R z).eq]
    simpa only [E, e, map_sum, TensorProduct.map_tmul] using h
  have hl : E (dC.rTensor C (Coalgebra.comul (R := R) c)) = e (dC c) ⊗ₜ[R] (1 : R) := by
    have h := Coalgebra.sum_map_tmul_counit_eq (e ∘ₗ dC) c (repr := repr)
    rw [← repr.eq]
    simpa only [E, e, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.comp_apply] using h
  have hr : E (TensorProduct.map (G.koszulTwist 1) dC (Coalgebra.comul (R := R) c)) =
      (1 : R) ⊗ₜ[R] e (dC c) := by
    have h := Coalgebra.sum_counit_tmul_map_eq (e ∘ₗ dC) c (repr := repr)
    rw [← repr.eq]
    simpa only [E, e, map_sum, TensorProduct.map_tmul, hC.counit_koszulTwist,
      LinearMap.comp_apply] using h
  have h := congrArg (fun z ↦ TensorProduct.lid R R (E z)) (hC.comul_diff_apply c)
  simp only [map_add, he, hl, hr, TensorProduct.lid_tmul, smul_eq_mul, mul_one, one_mul] at h
  exact add_eq_left.mp h.symm

/-- The counit composed with `dC` vanishes as a linear map. -/
theorem counit_comp_diff (hC : IsCoaugDGCoalgebra G dC) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ dC = 0 :=
  LinearMap.ext hC.counit_diff_apply

/-- Every value of `dC` lies in the augmentation coideal `ker ε`. -/
theorem diff_mem_ker_counit (hC : IsCoaugDGCoalgebra G dC) (c : C) :
    dC c ∈ LinearMap.ker (Coalgebra.counit (R := R) (A := C)) :=
  LinearMap.mem_ker.mpr (hC.counit_diff_apply c)

/-- The canonical projection `Coalgebra.coaugProj R C` is homogeneous of degree zero. -/
theorem isHomogeneous_coaugProj (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.coaugProj R C) G.piece G.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p c hc
  rw [add_zero, Coalgebra.coaugProj_apply]
  by_cases hp : p = 0
  · subst hp
    exact sub_mem hc (Submodule.smul_mem _ _ hC.coaugUnit_mem_zero)
  · simp [hC.counit_eq_zero_of_mem hc hp, hc]

end IsCoaugDGCoalgebra

/-! #### Reduced non-counital DG coalgebra on `ker ε` and cobar construction -/

variable {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}

private theorem isHomogeneous_ker_counit (hC : IsCoaugDGCoalgebra G dC) :
    DirectSum.SetLike.IsHomogeneous G.piece
      (LinearMap.ker (Coalgebra.counit (R := R) (A := C))) := by
  have hc : TauCeti.LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := C))
      G.piece (TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R R)).piece 0 := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece]
    exact hC.isHomogeneous_counit
  exact hc.isHomogeneous_ker

/-- The internal `ℤ`-grading on the augmentation coideal `ker ε` inherited from `G`. -/
noncomputable def reducedCoalgebraGrading (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.InternalGrading R (LinearMap.ker (Coalgebra.counit (R := R) (A := C))) ℤ :=
  G.submodule (LinearMap.ker (Coalgebra.counit (R := R) (A := C)))
    (isHomogeneous_ker_counit hC)

@[simp] theorem reducedCoalgebraGrading_piece (hC : IsCoaugDGCoalgebra G dC) (p : ℤ) :
    (reducedCoalgebraGrading hC).piece p =
      (G.piece p).comap (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype := by
  rw [reducedCoalgebraGrading, G.submodule_piece]
  rfl

/-- Membership in the degree-`p` piece of `ker ε` holds iff the underlying element lies in
degree `p`. -/
theorem mem_reducedCoalgebraGrading_piece (hC : IsCoaugDGCoalgebra G dC) {p : ℤ}
    {x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))} :
    x ∈ (reducedCoalgebraGrading hC).piece p ↔ (x : C) ∈ G.piece p := by
  rw [reducedCoalgebraGrading_piece]
  rfl

/-- Coercing the Koszul twist on `ker ε` back to `C` agrees with the Koszul twist on `C`. -/
@[simp] theorem coe_koszulTwist_reducedCoalgebraGrading (hC : IsCoaugDGCoalgebra G dC)
    (q : ℤ) (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (((reducedCoalgebraGrading hC).koszulTwist q x :
      LinearMap.ker (Coalgebra.counit (R := R) (A := C))) : C) =
      G.koszulTwist q (x : C) := by
  have hsub : TauCeti.LinearMap.IsHomogeneous
      (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype
      (reducedCoalgebraGrading hC).piece G.piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero, Submodule.coe_subtype] using
        (mem_reducedCoalgebraGrading_piece hC).mp hx
  simpa using (hsub.koszulTwist_apply q x).symm

/-- The canonical projection `Coalgebra.coaugProjKer R C : C →ₗ[R] ker ε` is homogeneous of degree
zero for `G` and `reducedCoalgebraGrading hC`. -/
theorem isHomogeneous_coaugProjKer (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.coaugProjKer R C)
      G.piece (reducedCoalgebraGrading hC).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p c hc
  rw [add_zero, mem_reducedCoalgebraGrading_piece, Coalgebra.coe_coaugProjKer_apply]
  simpa using hC.isHomogeneous_coaugProj.map_mem hc

/-- The restricted differential `reducedCoalgebraDiff hC : ker ε →ₗ[R] ker ε`. -/
def reducedCoalgebraDiff (hC : IsCoaugDGCoalgebra G dC) :
    LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R]
      LinearMap.ker (Coalgebra.counit (R := R) (A := C)) :=
  (dC.comp (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype).codRestrict _
    fun x ↦ hC.diff_mem_ker_counit x.1

@[simp] theorem coe_reducedCoalgebraDiff_apply (hC : IsCoaugDGCoalgebra G dC)
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (reducedCoalgebraDiff hC x : C) = dC (x : C) := by
  rw [reducedCoalgebraDiff]
  rfl

/-- The augmentation coideal `ker ε` with `Coalgebra.kerCounitComul R C` and
`reducedCoalgebraDiff hC` is a non-counital differential graded coalgebra. -/
theorem isNonCounitalDGCoalgebra_kerCounit (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.IsNonCounitalDGCoalgebra (reducedCoalgebraGrading hC)
      (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC) where
  coassoc := Coalgebra.isCoassociativeComul_kerCounitComul R C
  isHomogeneous_comul := by
    let I := LinearMap.ker (Coalgebra.counit (R := R) (A := C))
    have hred : TauCeti.LinearMap.IsHomogeneous (Coalgebra.reducedComul R C)
        G.piece (G.tensorProduct G).piece 0 := by
      rw [Coalgebra.reducedComul_def]
      refine (hC.isHomogeneous_comul.sub ?_).sub ?_
      · rw [TauCeti.LinearMap.isHomogeneous_def]
        intro p c hc
        rw [add_zero, TensorProduct.mk_apply]
        simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct G G hC.coaugUnit_mem_zero hc
      · rw [TauCeti.LinearMap.isHomogeneous_def]
        intro p c hc
        rw [add_zero, LinearMap.flip_apply, TensorProduct.mk_apply]
        simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct G G hc hC.coaugUnit_mem_zero
    have hsub : TauCeti.LinearMap.IsHomogeneous I.subtype
        (reducedCoalgebraGrading hC).piece G.piece 0 :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
        simpa only [add_zero, Submodule.coe_subtype] using
          (mem_reducedCoalgebraGrading_piece hC).mp hx
    have hproj := isHomogeneous_coaugProjKer hC
    rw [Coalgebra.kerCounitComul_def]
    simpa only [add_zero] using (hproj.tensorProduct hproj).comp (hred.comp hsub)
  map_mem hx := by
    rw [mem_reducedCoalgebraGrading_piece, coe_reducedCoalgebraDiff_apply]
    exact hC.map_mem ((mem_reducedCoalgebraGrading_piece hC).mp hx)
  sq_zero x := Subtype.ext (by
    rw [coe_reducedCoalgebraDiff_apply, coe_reducedCoalgebraDiff_apply, hC.sq_zero]; rfl)
  comul_differential := by
    let I := LinearMap.ker (Coalgebra.counit (R := R) (A := C))
    let ι := I.subtype
    let π := Coalgebra.coaugProjKer R C
    have hinj : Function.Injective (TensorProduct.map ι ι) :=
      Function.LeftInverse.injective (g := TensorProduct.map π π) fun t ↦ by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp,
          Coalgebra.coaugProjKer_comp_subtype, TensorProduct.map_id, LinearMap.id_apply]
    refine LinearMap.ext fun x ↦ hinj ?_
    have hmap := LinearMap.congr_fun (Coalgebra.map_subtype_comp_kerCounitComul R C)
    have hL : TensorProduct.map ι ι
        (Coalgebra.kerCounitComul R C (reducedCoalgebraDiff hC x)) =
        Coalgebra.reducedComul R C (dC x.1) := by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, coe_reducedCoalgebraDiff_apply]
        using hmap (reducedCoalgebraDiff hC x)
    have hsub_diff : ι ∘ₗ reducedCoalgebraDiff hC = dC ∘ₗ ι :=
      LinearMap.ext fun y ↦ coe_reducedCoalgebraDiff_apply hC y
    have hsub_twist : ι ∘ₗ (reducedCoalgebraGrading hC).koszulTwist 1 = G.koszulTwist 1 ∘ₗ ι :=
      LinearMap.ext fun y ↦ coe_koszulTwist_reducedCoalgebraGrading hC 1 y
    have hR : TensorProduct.map ι ι (((reducedCoalgebraDiff hC).rTensor I +
          TensorProduct.map ((reducedCoalgebraGrading hC).koszulTwist 1)
            (reducedCoalgebraDiff hC)) (Coalgebra.kerCounitComul R C x)) =
        (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC)
          (Coalgebra.reducedComul R C x.1) := by
      have h1 : TensorProduct.map ι ι ∘ₗ (reducedCoalgebraDiff hC).rTensor I =
          dC.rTensor C ∘ₗ TensorProduct.map ι ι := by
        change TensorProduct.map ι ι ∘ₗ TensorProduct.map (reducedCoalgebraDiff hC) LinearMap.id =
          TensorProduct.map dC LinearMap.id ∘ₗ TensorProduct.map ι ι
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hsub_diff,
          LinearMap.comp_id, LinearMap.id_comp]
      have h2 : TensorProduct.map ι ι ∘ₗ
          TensorProduct.map ((reducedCoalgebraGrading hC).koszulTwist 1)
            (reducedCoalgebraDiff hC) =
          TensorProduct.map (G.koszulTwist 1) dC ∘ₗ TensorProduct.map ι ι := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hsub_twist, hsub_diff]
      calc TensorProduct.map ι ι (((reducedCoalgebraDiff hC).rTensor I +
              TensorProduct.map ((reducedCoalgebraGrading hC).koszulTwist 1)
                (reducedCoalgebraDiff hC)) (Coalgebra.kerCounitComul R C x))
          = (TensorProduct.map ι ι ∘ₗ (reducedCoalgebraDiff hC).rTensor I)
              (Coalgebra.kerCounitComul R C x) +
            (TensorProduct.map ι ι ∘ₗ
              TensorProduct.map ((reducedCoalgebraGrading hC).koszulTwist 1)
                (reducedCoalgebraDiff hC)) (Coalgebra.kerCounitComul R C x) := by
            simp only [LinearMap.add_apply, map_add, LinearMap.comp_apply]
        _ = (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC)
              (TensorProduct.map ι ι (Coalgebra.kerCounitComul R C x)) := by
            rw [h1, h2]
            simp only [LinearMap.add_apply, LinearMap.comp_apply]
        _ = (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC)
              (Coalgebra.reducedComul R C x.1) := by
            simpa only [LinearMap.comp_apply, Submodule.coe_subtype] using
              congrArg (dC.rTensor C + TensorProduct.map (G.koszulTwist 1) dC) (hmap x)
    rw [LinearMap.comp_apply, hL, LinearMap.comp_apply, hR]
    simp only [Coalgebra.reducedComul_apply, map_sub, LinearMap.add_apply,
      LinearMap.rTensor_tmul, TensorProduct.map_tmul, hC.comul_diff_apply, hC.map_coaugUnit,
      G.koszulTwist_apply_of_mem_zero hC.coaugUnit_mem_zero 1, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero]
    abel

/-- The cobar differential graded algebra `Ω C = T(s⁻¹ ker ε)` of a coaugmented DG coalgebra. -/
theorem cobarDGA (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.IsDGAlgebra
      (TauCeti.tensorAlgebraPiece ((reducedCoalgebraGrading hC).shift (-1)))
      (TauCeti.cobarDifferential (reducedCoalgebraGrading hC)
        (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC)) :=
  (isNonCounitalDGCoalgebra_kerCounit hC).isDGAlgebra_cobarDifferential

/-- The canonical augmentation `Ω C ⟶ R` of the cobar construction of a coaugmented DG coalgebra.
-/
noncomputable def cobarAug (hC : IsCoaugDGCoalgebra G dC) :
    TauCeti.DGAlgAugmentation (cobarDGA hC) :=
  (isNonCounitalDGCoalgebra_kerCounit hC).cobarAugmentation

@[simp] theorem cobarAug_ι (hC : IsCoaugDGCoalgebra G dC)
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    cobarAug hC (TensorAlgebra.ι R x) = 0 :=
  (isNonCounitalDGCoalgebra_kerCounit hC).cobarAugmentation_ι x

end CoaugDGCoalgebra

/-! #### Morphisms of coaugmented DG coalgebras -/

section CoaugDGCoalgHom

variable {R : Type uR} {C : Type uC} {D : Type uD} {E : Type uE}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D] [Coalgebra.Coaugmented R D]
  [AddCommGroup E] [Module R E] [Coalgebra R E] [Coalgebra.Coaugmented R E]

/-- A **morphism of coaugmented differential graded coalgebras**: a coalgebra homomorphism
preserving the coaugmentation, preserving the `ℤ`-grading (degree zero), and commuting with
differentials. -/
structure CoaugDGCoalgHom
    {GC : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}
    {GD : TauCeti.InternalGrading R D ℤ} {dD : D →ₗ[R] D}
    extends C →ₗc[R] D where
  /-- A morphism preserves the coaugmentation. -/
  preservesCoaug' : CoalgHom.PreservesCoaug toCoalgHom
  /-- A morphism is homogeneous of degree zero. -/
  map_mem' : ∀ {p : ℤ} {c : C}, c ∈ GC.piece p → toCoalgHom c ∈ GD.piece p
  /-- A morphism commutes with the differentials. -/
  map_d' : ∀ c : C, dD (toCoalgHom c) = toCoalgHom (dC c)

namespace CoaugDGCoalgHom

variable {GC : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}
  {GD : TauCeti.InternalGrading R D ℤ} {dD : D →ₗ[R] D}
  {GE : TauCeti.InternalGrading R E ℤ} {dE : E →ₗ[R] E}

/-- `CoaugDGCoalgHom` is determined by its underlying `CoalgHom`. -/
theorem toCoalgHom_injective :
    Function.Injective (toCoalgHom :
      CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD) → C →ₗc[R] D) := by
  rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ h
  cases h
  rfl

instance : FunLike (CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) C D where
  coe f := f.toCoalgHom
  coe_injective _ _ h := toCoalgHom_injective (CoalgHom.coe_injective h)

instance : CoalgHomClass
    (CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) R C D where
  map_add f := map_add f.toCoalgHom
  map_smulₛₗ f := map_smul f.toCoalgHom
  counit_comp f := f.toCoalgHom.counit_comp
  map_comp_comul f := f.toCoalgHom.map_comp_comul

instance : CoeOut (CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) (C →ₗc[R] D) :=
  ⟨toCoalgHom⟩

@[simp] theorem coe_toCoalgHom (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    ⇑f.toCoalgHom = f := rfl

@[simp] theorem coe_mk (f : C →ₗc[R] D) (hp hm hd) :
    ⇑(CoaugDGCoalgHom.mk f hp hm hd :
      CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) = f := rfl

/-- Two coaugmented DG coalgebra morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)}
    (h : ∀ c, f c = g c) : f = g :=
  DFunLike.ext f g h

/-- A coaugmented DG coalgebra morphism preserves coaugmentation. -/
theorem preservesCoaug (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    CoalgHom.PreservesCoaug f.toCoalgHom :=
  f.preservesCoaug'

/-- A coaugmented DG coalgebra morphism maps the coaugmentation unit to the target unit. -/
@[simp] theorem map_coaugUnit
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    f (Coalgebra.coaugUnit R C) = Coalgebra.coaugUnit R D :=
  f.preservesCoaug.map_coaugUnit

/-- A coaugmented DG coalgebra morphism preserves homogeneous degrees. -/
theorem map_mem (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD))
    {p : ℤ} {c : C} (hc : c ∈ GC.piece p) : f c ∈ GD.piece p := by
  simpa only [coe_toCoalgHom] using f.map_mem' hc

/-- The underlying linear map of a coaugmented DG coalgebra morphism is homogeneous of degree zero.
-/
theorem isHomogeneous (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    TauCeti.LinearMap.IsHomogeneous (f : C →ₗ[R] D) GC.piece GD.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hc ↦ by
    simpa only [add_zero, LinearMap.coe_ofClass] using f.map_mem hc

/-- A coaugmented DG coalgebra morphism commutes with the Koszul twist. -/
theorem map_koszulTwist (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD))
    (q : ℤ) (c : C) : GD.koszulTwist q (f c) = f (GC.koszulTwist q c) := by
  simpa using f.isHomogeneous.koszulTwist_apply q c

/-- A coaugmented DG coalgebra morphism commutes with the differentials. -/
@[simp] theorem map_d (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD))
    (c : C) : dD (f c) = f (dC c) :=
  f.map_d' c

/-- The identity morphism of a coaugmented DG coalgebra. -/
protected def id (GC : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C) :
    CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GC) (dD := dC) where
  toCoalgHom := CoalgHom.id R C
  preservesCoaug' := CoalgHom.preservesCoaug_id
  map_mem' hc := hc
  map_d' _ := rfl

@[simp] theorem id_toCoalgHom (GC : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C) :
    (CoaugDGCoalgHom.id GC dC).toCoalgHom = CoalgHom.id R C := by
  rw [CoaugDGCoalgHom.id]

@[simp] theorem id_apply (GC : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C) (c : C) :
    CoaugDGCoalgHom.id GC dC c = c := by
  change (CoaugDGCoalgHom.id GC dC).toCoalgHom c = c
  rw [id_toCoalgHom, CoalgHom.id_apply]

/-- Composition of morphisms of coaugmented DG coalgebras. -/
def comp
    (g : CoaugDGCoalgHom (GC := GD) (dC := dD) (GD := GE) (dD := dE))
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GE) (dD := dE) where
  toCoalgHom := g.toCoalgHom.comp f.toCoalgHom
  preservesCoaug' := g.preservesCoaug.comp f.preservesCoaug
  map_mem' hc := g.map_mem (f.map_mem hc)
  map_d' c := by
    change dE (g (f c)) = g (f (dC c))
    rw [g.map_d, f.map_d]

@[simp] theorem comp_toCoalgHom
    (g : CoaugDGCoalgHom (GC := GD) (dC := dD) (GD := GE) (dD := dE))
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    (g.comp f).toCoalgHom = g.toCoalgHom.comp f.toCoalgHom := by
  rw [CoaugDGCoalgHom.comp]

@[simp] theorem comp_apply
    (g : CoaugDGCoalgHom (GC := GD) (dC := dD) (GD := GE) (dD := dE))
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) (c : C) :
    g.comp f c = g (f c) := by
  change (g.comp f).toCoalgHom c = g (f c)
  rw [comp_toCoalgHom, CoalgHom.comp_apply, coe_toCoalgHom, coe_toCoalgHom]

@[simp] theorem comp_id (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    f.comp (CoaugDGCoalgHom.id GC dC) = f := by ext c; simp

@[simp] theorem id_comp (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    (CoaugDGCoalgHom.id GD dD).comp f = f := by ext c; simp

@[simp] theorem comp_assoc {F : Type*} [AddCommGroup F] [Module R F] [Coalgebra R F]
    [Coalgebra.Coaugmented R F] {GF : TauCeti.InternalGrading R F ℤ} {dF : F →ₗ[R] F}
    (h : CoaugDGCoalgHom (GC := GE) (dC := dE) (GD := GF) (dD := dF))
    (g : CoaugDGCoalgHom (GC := GD) (dC := dD) (GD := GE) (dD := dE))
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext c; simp

/-- Restrict a coaugmented DG coalgebra morphism to the augmentation coideals `ker ε`. -/
def toKerLinearMap (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R]
      LinearMap.ker (Coalgebra.counit (R := R) (A := D)) :=
  ((f : C →ₗ[R] D).comp
      (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype).codRestrict _
    fun x ↦ LinearMap.mem_ker.mpr <| by
      rw [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_ofClass,
        CoalgHomClass.counit_comp_apply]
      exact LinearMap.mem_ker.mp x.2

@[simp] theorem coe_toKerLinearMap
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD))
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (f.toKerLinearMap x : D) = f x.1 := by
  rw [toKerLinearMap]
  rfl

/-- `f.toKerLinearMap` is homogeneous of degree zero for the reduced coalgebra gradings. -/
theorem isHomogeneous_toKerLinearMap (hC : IsCoaugDGCoalgebra GC dC)
    (hD : IsCoaugDGCoalgebra GD dD)
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    TauCeti.LinearMap.IsHomogeneous f.toKerLinearMap
      (reducedCoalgebraGrading hC).piece (reducedCoalgebraGrading hD).piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero, mem_reducedCoalgebraGrading_piece, coe_toKerLinearMap]
  exact f.map_mem ((mem_reducedCoalgebraGrading_piece hC).mp hx)

/-- `f.toKerLinearMap` commutes with `Coalgebra.kerCounitComul`. -/
theorem kerCounitComul_comp_toKerLinearMap
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    Coalgebra.kerCounitComul R D ∘ₗ f.toKerLinearMap =
      TensorProduct.map f.toKerLinearMap f.toKerLinearMap ∘ₗ Coalgebra.kerCounitComul R C := by
  refine LinearMap.ext fun x ↦ ?_
  have hproj : Coalgebra.coaugProjKer R D ∘ₗ (f : C →ₗ[R] D) =
      f.toKerLinearMap ∘ₗ Coalgebra.coaugProjKer R C := LinearMap.ext fun c ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, Coalgebra.coe_coaugProjKer_apply, coe_toKerLinearMap,
      Coalgebra.coaugProj_apply, map_sub, map_smul, LinearMap.coe_ofClass,
      CoalgHomClass.counit_comp_apply, f.map_coaugUnit]
  have hred : Coalgebra.reducedComul R D (f x.1) =
      TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) (Coalgebra.reducedComul R C x.1) := by
    simp only [Coalgebra.reducedComul_apply, map_sub, TensorProduct.map_tmul,
      LinearMap.coe_ofClass, f.map_coaugUnit, ← CoalgHomClass.map_comp_comul_apply]
  simp only [LinearMap.comp_apply, Coalgebra.kerCounitComul_apply, coe_toKerLinearMap, hred,
    TensorProduct.map_map, hproj]

/-- `f.toKerLinearMap` commutes with the reduced differentials. -/
theorem reducedCoalgebraDiff_comp_toKerLinearMap (hC : IsCoaugDGCoalgebra GC dC)
    (hD : IsCoaugDGCoalgebra GD dD)
    (f : CoaugDGCoalgHom (GC := GC) (dC := dC) (GD := GD) (dD := dD)) :
    reducedCoalgebraDiff hD ∘ₗ f.toKerLinearMap = f.toKerLinearMap ∘ₗ reducedCoalgebraDiff hC :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_reducedCoalgebraDiff_apply, coe_toKerLinearMap, f.map_d]

end CoaugDGCoalgHom

end CoaugDGCoalgHom

end PaperLib.BarCobar

end
