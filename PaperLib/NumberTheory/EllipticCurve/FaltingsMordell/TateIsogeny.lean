module

public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple

import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

/-!
# Tate–Zarhin–Faltings–Mori–de Jong Semisimplicity and Isogeny Theorems for Abelian Varieties

Constructs the left Galois action of `L ≃ₐ[K] L` on `A(L)`, `T_ℓ(A, L)`, and
`V_ℓ(A, L) = ℚ_[ℓ] ⊗_{ℤ_[ℓ]} T_ℓ(A, L)` of an abelian variety `A` over `K`, proves under standard
Lean axioms functoriality, isogeny invariance of `V_ℓ`, and the elliptic-curve Tate module
comparison, declares the unified semisimplicity and Tate isogeny theorem over arbitrary finitely
generated fields (`tate_finitelyGeneratedField`, Tate 1966 / Zarhin 1975 / Faltings 1983 /
Faltings–Wüstholz 1984 / de Jong 1998) as a canonical `megatheorem` pillar, deduces Faltings's
number-field theorem `faltings_tate` (Satz 3–4, 1983), Satz 3, Satz 4, and the elliptic-curve
isogeny equivalence as `@[megatheorem_corollary]` consequences, and gives base-case witnesses and
hypothesis-sharpness counterexamples under standard Lean axioms.

## Main definitions

All public declarations live in `namespace PaperLib.AlgebraicGeometry.AbelianVariety`.

* `PaperLib.AlgebraicGeometry.AbelianVariety.specOver`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.galoisPointAction`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.galoisTateRepresentation`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.rationalTateModule`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.rationalGaloisTateRepresentation`:
  the left Galois action on `L`-points and the integral and rational `ℓ`-adic Galois
  representations.
* `PaperLib.AlgebraicGeometry.AbelianVariety.tateIntertwiningMap`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.tateHomMap`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.rationalTateIntertwiningMap`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.rationalGaloisTateEquiv`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltingsTateHomLinearEquiv`:
  equivariant maps on Tate modules, the `ℤ_[ℓ]`-linear Tate homomorphism comparison map, and
  isogeny invariance of `V_ℓ`.

## Main results

* `PaperLib.AlgebraicGeometry.AbelianVariety.nonempty_linearEquiv_tateModule_toAbelianVariety`,
  `nonempty_linearEquiv_rationalTateModule_toAbelianVariety`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_of_ne_one_toAbelianVariety`:
  rank-`2` Tate module comparison and the non-trivial homomorphism isogeny dichotomy for elliptic
  curves.
* `PaperLib.AlgebraicGeometry.AbelianVariety.tate_finitelyGeneratedField` (`megatheorem`,
  Tate 1966 / Zarhin 1975 / Faltings 1983 / Faltings–Wüstholz 1984 Ch. VI / de Jong 1998
  Thm. 2.6), with `@[megatheorem_corollary]` consequences
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate` (Faltings 1983 Satz 3–4),
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate_semisimple`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate_hom_bijective`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate_hom_injective`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate_hom_surjective`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltingsTateHomLinearEquiv_apply`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltings_tate_semisimple_elliptic`,
  `exists_isIsogeny_of_nonempty_rationalGaloisTateEquiv_elliptic`, and
  `exists_isIsogeny_iff_nonempty_rationalGaloisTateEquiv_elliptic`.
* Base cases (under standard Lean axioms):
  `PaperLib.AlgebraicGeometry.AbelianVariety.tateHomMap_bijective_of_dim_zero_left`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.tateHomMap_bijective_of_dim_zero_right`,
  `isSemisimpleRepresentation_rationalGaloisTate_of_dim_zero`,
  `isSemisimpleRepresentation_rationalGaloisTate_of_isAlgClosed`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_rat_elliptic_isogeny_rationalGaloisTateEquiv`.
* Sharpness counterexamples (under standard Lean axioms):
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_surjective_tateHomMap_of_isAlgClosed_charZero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_bijective_tateHomMap_of_isAlgClosed_charZero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_surjective_tateHomMap_complex`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_bijective_tateHomMap_complex`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_exists_finset_subfieldClosure_eq_top_complex`,
  and `PaperLib.AlgebraicGeometry.AbelianVariety.not_isSemisimpleRepresentation_integral_tate_rat`.

## References

* J. Tate, *Endomorphisms of abelian varieties over finite fields*,
  Invent. Math. 2 (1966), 134–144, doi:10.1007/bf01404549.
* Yu. G. Zarhin, *A remark on endomorphisms of abelian varieties over function fields of finite
  characteristic*, Math. USSR-Izv. 8 (1974), 477–480, doi:10.1070/IM1974v008n03ABEH002116.
* Yu. G. Zarhin, *Endomorphisms of abelian varieties over fields of finite characteristic*,
  Izv. Akad. Nauk SSSR Ser. Mat. 39 (1975), 272–277, doi:10.1070/IM1975v009n02ABEH001476.
* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
  Invent. Math. 73 (1983), 349–366, doi:10.1007/BF01388432.
* G. Faltings and G. Wüstholz, *Rational Points*, Vieweg+Teubner, 1984, Ch. VI,
  doi:10.1007/978-3-322-83918-3.
* G. Faltings, *Finiteness Theorems for Abelian Varieties over Number Fields*, in
  *Arithmetic Geometry*, Springer, 1986, doi:10.1007/978-1-4613-8655-1_2.
* A. J. de Jong, *Homomorphisms of Barsotti–Tate groups and crystals in positive characteristic*,
  Invent. Math. 134 (1998), 301–333, Thm. 2.6, doi:10.1007/s002220050266.
* M. Hindry and J. H. Silverman, *Diophantine Geometry*, Springer, 2000,
  doi:10.1007/978-1-4612-1210-2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Springer, 2009,
  doi:10.1007/978-0-387-09494-6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TensorProduct Representation
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace PaperLib.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Section 1 (under standard Lean axioms): Galois action on `L`-points and `ℓ`-adic Tate
modules -/

section SpecOver

/-- The spectrum `Spec L` regarded as a scheme over `Spec K` via `algebraMap K L`. -/
abbrev specOver (K L : Type u) [Field K] [Field L] [Algebra K L] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Unfolded formula for `specOver K L`. -/
theorem specOver_def (K L : Type u) [Field K] [Field L] [Algebra K L] :
    specOver K L = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by rfl

private def galoisSpecEnd (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : specOver K L ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) <| by
    dsimp only [specOver, Over.mk_hom]
    rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x

private lemma galoisSpecEnd_one (K L : Type u) [Field K] [Field L] [Algebra K L] :
    galoisSpecEnd K L 1 = 𝟙 (specOver K L) := by
  ext1; exact Spec.map_id (CommRingCat.of L)

private lemma galoisSpecEnd_mul (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ τ : L ≃ₐ[K] L) :
    galoisSpecEnd K L (σ * τ) = galoisSpecEnd K L σ ≫ galoisSpecEnd K L τ := by
  ext1; change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]; congr 1

private def specOverMapUnitIso (K L : Type u) [Field K] [Field L] [Algebra K L] :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
      (𝟙_ (Over (Spec (.of L)))) ≅ specOver K L :=
  Over.isoMk (Iso.refl (Spec (.of L))) (by simp)

end SpecOver

section GaloisTate

variable {K : Type u} [Field K]

/-- Left Galois action of `σ : L ≃ₐ[K] L` on `PointGroup A (specOver K L)`, given by
precomposition with `Spec σ : Spec L ⟶ Spec L` over `Spec K`. -/
def galoisPointAction (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) :
    PointGroup A (specOver K L) →+ PointGroup A (specOver K L) where
  toFun x := PointGroup.ofPoint (galoisSpecEnd K L σ ≫ PointGroup.toPoint x)
  map_zero' := PointGroup.ext <| by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_zero, MonObj.comp_one]
  map_add' x y := PointGroup.ext <| by
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_add, PointGroup.toPoint_add,
      PointGroup.toPoint_ofPoint, PointGroup.toPoint_ofPoint, MonObj.comp_mul]

/-- Unfolded formula for `galoisPointAction` on `PointGroup A (specOver K L)`. -/
theorem galoisPointAction_def (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : PointGroup A (specOver K L)) :
    galoisPointAction A L σ x =
      PointGroup.ofPoint (Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
        rw [show (specOver K L).hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) from rfl,
          ← Spec.map_comp]; congr 1; ext a; exact σ.commutes a) ≫ PointGroup.toPoint x) := by rfl

/-- Evaluating `PointGroup.toPoint` on `galoisPointAction A L σ x` precomposes `x` with
`Spec σ`. -/
@[simp, grind =]
theorem toPoint_galoisPointAction (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : PointGroup A (specOver K L)) :
    PointGroup.toPoint (galoisPointAction A L σ x) =
      Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
        rw [show (specOver K L).hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) from rfl,
          ← Spec.map_comp]; congr 1; ext a; exact σ.commutes a) ≫ PointGroup.toPoint x := by
  rw [galoisPointAction_def, PointGroup.toPoint_ofPoint]

private lemma toPoint_galoisPointAction_eq (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (x : PointGroup A (specOver K L)) :
    PointGroup.toPoint (galoisPointAction A L σ x) =
      galoisSpecEnd K L σ ≫ PointGroup.toPoint x :=
  toPoint_galoisPointAction A L σ x

/-- The identity automorphism `1 : L ≃ₐ[K] L` acts as the identity on `PointGroup A (specOver K L)`.
-/
@[simp]
theorem galoisPointAction_one (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    galoisPointAction A L 1 = AddMonoidHom.id (PointGroup A (specOver K L)) :=
  DFunLike.ext _ _ fun x ↦ PointGroup.ext <| by
    rw [toPoint_galoisPointAction_eq, galoisSpecEnd_one, Category.id_comp, AddMonoidHom.id_apply]

/-- The Galois action on `PointGroup A (specOver K L)` is multiplicative: `σ * τ` acts as the
composition of `σ` and `τ`. -/
@[simp]
theorem galoisPointAction_mul (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ τ : L ≃ₐ[K] L) :
    galoisPointAction A L (σ * τ) =
      (galoisPointAction A L σ).comp (galoisPointAction A L τ) :=
  DFunLike.ext _ _ fun x ↦ PointGroup.ext <| by
    rw [AddMonoidHom.comp_apply, toPoint_galoisPointAction_eq, toPoint_galoisPointAction_eq,
      toPoint_galoisPointAction_eq, galoisSpecEnd_mul, Category.assoc]

/-- Every homomorphism `f : A ⟶ B` commutes with the Galois action on `L`-valued points. -/
theorem galoisPointAction_comp_map {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    (PointGroup.map f (specOver K L)).comp (galoisPointAction A L σ) =
      (galoisPointAction B L σ).comp (PointGroup.map f (specOver K L)) :=
  DFunLike.ext _ _ fun x ↦ PointGroup.ext <| by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, PointGroup.toPoint_map,
      toPoint_galoisPointAction_eq, toPoint_galoisPointAction_eq, PointGroup.toPoint_map,
      Category.assoc]

section TateRepresentations

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The **integral `ℓ`-adic Galois representation** of `L ≃ₐ[K] L` on `T_ℓ(A, L)`. -/
def galoisTateRepresentation (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Representation ℤ_[ℓ] (L ≃ₐ[K] L) (pointTateModule ℓ A (specOver K L)) where
  toFun σ := TauCeti.TateModule.mapLinearMap (galoisPointAction A L σ)
  map_one' := LinearMap.ext fun x ↦ by
    rw [Module.End.one_eq_id, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
      galoisPointAction_one, TauCeti.TateModule.map_id, AddMonoidHom.id_apply]
  map_mul' σ τ := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, TauCeti.TateModule.mapLinearMap_apply,
      TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.mapLinearMap_apply,
      galoisPointAction_mul, TauCeti.TateModule.map_comp, AddMonoidHom.comp_apply]

/-- Unfolded formula for `galoisTateRepresentation`. -/
theorem galoisTateRepresentation_def (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) :
    galoisTateRepresentation ℓ A L σ =
      TauCeti.TateModule.mapLinearMap (galoisPointAction A L σ) := by rfl

/-- Evaluating `galoisTateRepresentation ℓ A L σ` on `x` applies `TauCeti.TateModule.map` of
`galoisPointAction A L σ`. -/
@[simp, grind =]
theorem galoisTateRepresentation_apply (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : pointTateModule ℓ A (specOver K L)) :
    galoisTateRepresentation ℓ A L σ x =
      TauCeti.TateModule.map (p := ℓ) (galoisPointAction A L σ) x :=
  TauCeti.TateModule.mapLinearMap_apply (galoisPointAction A L σ) x

/-- Projection to level `n` of `galoisTateRepresentation ℓ A L σ x` applies the level-`n` Galois
action on `ℓⁿ`-torsion points. -/
@[grind =]
theorem proj_galoisTateRepresentation (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : pointTateModule ℓ A (specOver K L)) (n : ℕ) :
    TauCeti.TateModule.proj n (galoisTateRepresentation ℓ A L σ x) =
      TauCeti.TateModule.levelMap (p := ℓ) (galoisPointAction A L σ) n
        (TauCeti.TateModule.proj n x) := by
  rw [galoisTateRepresentation_apply, TauCeti.TateModule.proj_map]

/-- The **rational `ℓ`-adic Tate module** `V_ℓ(A, L) = ℚ_[ℓ] ⊗_{ℤ_[ℓ]} T_ℓ(A, L)`. -/
abbrev rationalTateModule (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] : Type u :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] pointTateModule ℓ A (specOver K L)

/-- The **rational `ℓ`-adic Galois representation** of `L ≃ₐ[K] L` on `V_ℓ(A, L)`. -/
def rationalGaloisTateRepresentation (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Representation ℚ_[ℓ] (L ≃ₐ[K] L) (rationalTateModule ℓ A L) where
  toFun σ := LinearMap.baseChange ℚ_[ℓ] (galoisTateRepresentation ℓ A L σ)
  map_one' := by
    rw [map_one, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]
  map_mul' σ τ := by
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp, Module.End.mul_eq_comp]

/-- Unfolded formula for `rationalGaloisTateRepresentation`. -/
theorem rationalGaloisTateRepresentation_def (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) :
    rationalGaloisTateRepresentation ℓ A L σ =
      LinearMap.baseChange ℚ_[ℓ] (galoisTateRepresentation ℓ A L σ) := by rfl

/-- On pure tensors `c ⊗ₜ x`, `rationalGaloisTateRepresentation ℓ A L σ` acts on the Tate module
factor `x`. -/
@[simp, grind =]
theorem rationalGaloisTateRepresentation_apply_tmul (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (c : ℚ_[ℓ]) (x : pointTateModule ℓ A (specOver K L)) :
    rationalGaloisTateRepresentation ℓ A L σ (c ⊗ₜ[ℤ_[ℓ]] x) =
      c ⊗ₜ[ℤ_[ℓ]] galoisTateRepresentation ℓ A L σ x := by rfl

/-! ### Equivariant Tate maps and (under standard Lean axioms) isogeny invariance -/

/-- The `Gal(L/K)`-equivariant `ℤ_[ℓ]`-linear map `T_ℓ(A, L) → T_ℓ(B, L)` induced by `f : A ⟶ B`. -/
def tateIntertwiningMap {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L] (f : A ⟶ B) :
    (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L) where
  toLinearMap := pointTateModuleMap ℓ f (specOver K L)
  isIntertwining' σ := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pointTateModuleMap_apply,
      pointTateModuleMap_apply, galoisTateRepresentation_apply, galoisTateRepresentation_apply,
      pointTateModuleMapAddHom_def, ← AddMonoidHom.comp_apply, ← TauCeti.TateModule.map_comp,
      galoisPointAction_comp_map, TauCeti.TateModule.map_comp, AddMonoidHom.comp_apply]

/-- Unfolded formula for the underlying linear map of `tateIntertwiningMap`. -/
theorem tateIntertwiningMap_def {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) :
    (tateIntertwiningMap ℓ L f).toLinearMap = pointTateModuleMap ℓ f (specOver K L) := by rfl

/-- Evaluating `tateIntertwiningMap ℓ L f` on `x` equals `pointTateModuleMap ℓ f (specOver K L) x`.
-/
@[simp, grind =]
theorem tateIntertwiningMap_apply {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) (x : pointTateModule ℓ A (specOver K L)) :
    tateIntertwiningMap ℓ L f x = pointTateModuleMap ℓ f (specOver K L) x := by rfl

/-- The identity morphism `𝟙 A` induces the identity intertwining map on `T_ℓ(A, L)`. -/
@[simp]
theorem tateIntertwiningMap_id (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    tateIntertwiningMap ℓ L (𝟙 A) = IntertwiningMap.id (galoisTateRepresentation ℓ A L) :=
  IntertwiningMap.ext (pointTateModuleMap_id ℓ A (specOver K L))

/-- `tateIntertwiningMap` preserves composition of abelian-variety homomorphisms. -/
@[simp]
theorem tateIntertwiningMap_comp {A B C : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) (g : B ⟶ C) :
    tateIntertwiningMap ℓ L (f ≫ g) =
      (tateIntertwiningMap ℓ L g).comp (tateIntertwiningMap ℓ L f) :=
  IntertwiningMap.ext (pointTateModuleMap_comp ℓ f g (specOver K L))

/-- The trivial homomorphism `1 : A ⟶ B` induces the zero intertwining map on `T_ℓ`. -/
@[simp]
theorem tateIntertwiningMap_one (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    tateIntertwiningMap ℓ L (1 : A ⟶ B) = 0 :=
  IntertwiningMap.ext (pointTateModuleMap_one ℓ A B (specOver K L))

/-- `tateIntertwiningMap` converts pointwise multiplication of homomorphisms into addition of
intertwining maps. -/
@[simp]
theorem tateIntertwiningMap_mul {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f g : A ⟶ B) :
    tateIntertwiningMap ℓ L (f * g) = tateIntertwiningMap ℓ L f + tateIntertwiningMap ℓ L g :=
  IntertwiningMap.ext (pointTateModuleMap_mul ℓ f g (specOver K L))

/-- Multiplication by `n : ℤ` on `A` induces scalar multiplication by `(n : ℤ_[ℓ])` on `T_ℓ(A, L)`.
-/
@[simp]
theorem tateIntertwiningMap_mulBy (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (n : ℤ) :
    tateIntertwiningMap ℓ L (mulBy A n) =
      (n : ℤ_[ℓ]) • IntertwiningMap.id (galoisTateRepresentation ℓ A L) :=
  IntertwiningMap.ext (pointTateModuleMap_mulBy ℓ A n (specOver K L))

private def tateIntertwiningAddHom (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    Additive (A ⟶ B) →+
      (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L) where
  toFun f := tateIntertwiningMap ℓ L (Additive.toMul f)
  map_zero' := tateIntertwiningMap_one ℓ A B L
  map_add' f g := tateIntertwiningMap_mul ℓ L (Additive.toMul f) (Additive.toMul g)

/-- The canonical `ℤ_[ℓ]`-linear comparison map
`ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B) →ₗ[ℤ_[ℓ]] Hom_{Gal(L/K)}(T_ℓ(A, L), T_ℓ(B, L))`. -/
def tateHomMap (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) →ₗ[ℤ_[ℓ]]
      (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦ c • (tateIntertwiningAddHom ℓ A B L).toIntLinearMap
      map_add' := fun c₁ c₂ ↦ by ext f; simp [add_smul]
      map_smul' := fun c₁ c₂ ↦ by ext f; simp [mul_smul] }

/-- Evaluating `tateHomMap ℓ A B L` on a pure tensor `c ⊗ₜ ofMul f` yields
`c • tateIntertwiningMap ℓ L f`. -/
@[simp, grind =]
theorem tateHomMap_tmul {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (c : ℤ_[ℓ]) (f : A ⟶ B) :
    tateHomMap ℓ A B L (c ⊗ₜ[ℤ] Additive.ofMul f) = c • tateIntertwiningMap ℓ L f := by
  simp [tateHomMap, tateIntertwiningAddHom]

/-- Evaluating `tateHomMap ℓ A B L` on `1 ⊗ₜ ofMul f` recovers `tateIntertwiningMap ℓ L f`. -/
@[grind =]
theorem tateHomMap_one_tmul {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) :
    tateHomMap ℓ A B L ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] Additive.ofMul f) = tateIntertwiningMap ℓ L f := by
  rw [tateHomMap_tmul, one_smul]

/-- The `Gal(L/K)`-equivariant `ℚ_[ℓ]`-linear map `V_ℓ(A, L) → V_ℓ(B, L)` induced by `f : A ⟶ B`. -/
def rationalTateIntertwiningMap {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
    (f : A ⟶ B) :
    (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
      (rationalGaloisTateRepresentation ℓ B L) where
  toLinearMap := LinearMap.baseChange ℚ_[ℓ] (pointTateModuleMap ℓ f (specOver K L))
  isIntertwining' σ := by
    rw [rationalGaloisTateRepresentation_def, rationalGaloisTateRepresentation_def,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← tateIntertwiningMap_def ℓ L f, (tateIntertwiningMap ℓ L f).isIntertwining' σ]

/-- Unfolded formula for the underlying linear map of `rationalTateIntertwiningMap`. -/
theorem rationalTateIntertwiningMap_def {A B : AbelianVariety K} (L : Type u) [Field L]
    [Algebra K L] (f : A ⟶ B) :
    (rationalTateIntertwiningMap ℓ L f).toLinearMap =
      LinearMap.baseChange ℚ_[ℓ] (pointTateModuleMap ℓ f (specOver K L)) := by rfl

/-- On pure tensors `c ⊗ₜ x`, `rationalTateIntertwiningMap ℓ L f` applies `pointTateModuleMap` to
`x`. -/
@[simp, grind =]
theorem rationalTateIntertwiningMap_apply_tmul {A B : AbelianVariety K} (L : Type u) [Field L]
    [Algebra K L] (f : A ⟶ B) (c : ℚ_[ℓ]) (x : pointTateModule ℓ A (specOver K L)) :
    rationalTateIntertwiningMap ℓ L f (c ⊗ₜ[ℤ_[ℓ]] x) =
      c ⊗ₜ[ℤ_[ℓ]] pointTateModuleMap ℓ f (specOver K L) x := by rfl

/-- The identity morphism `𝟙 A` induces the identity intertwining map on `V_ℓ(A, L)`. -/
@[simp]
theorem rationalTateIntertwiningMap_id (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    rationalTateIntertwiningMap ℓ L (𝟙 A) =
      IntertwiningMap.id (rationalGaloisTateRepresentation ℓ A L) :=
  IntertwiningMap.ext <| by
    rw [rationalTateIntertwiningMap_def, pointTateModuleMap_id, LinearMap.baseChange_id,
      IntertwiningMap.toLinearMap_id]

/-- `rationalTateIntertwiningMap` preserves composition of abelian-variety homomorphisms. -/
@[simp]
theorem rationalTateIntertwiningMap_comp {A B C : AbelianVariety K} (L : Type u) [Field L]
    [Algebra K L] (f : A ⟶ B) (g : B ⟶ C) :
    rationalTateIntertwiningMap ℓ L (f ≫ g) =
      (rationalTateIntertwiningMap ℓ L g).comp (rationalTateIntertwiningMap ℓ L f) :=
  IntertwiningMap.ext <| by
    rw [rationalTateIntertwiningMap_def, pointTateModuleMap_comp, LinearMap.baseChange_comp,
      IntertwiningMap.comp_toLinearMap, rationalTateIntertwiningMap_def,
      rationalTateIntertwiningMap_def]

/-- Multiplication by `n : ℤ` on `A` induces scalar multiplication by `(n : ℚ_[ℓ])` on `V_ℓ(A, L)`.
-/
@[simp]
theorem rationalTateIntertwiningMap_mulBy (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] (n : ℤ) :
    rationalTateIntertwiningMap ℓ L (mulBy A n) =
      (n : ℚ_[ℓ]) • IntertwiningMap.id (rationalGaloisTateRepresentation ℓ A L) :=
  IntertwiningMap.ext <| LinearMap.ext fun v ↦ TensorProduct.inductionOn v
    (fun c x ↦ by
      rw [IntertwiningMap.toLinearMap_apply, rationalTateIntertwiningMap_apply_tmul,
        pointTateModuleMap_mulBy, LinearMap.smul_apply, LinearMap.id_apply,
        IntertwiningMap.toLinearMap_smul, IntertwiningMap.toLinearMap_id,
        LinearMap.smul_apply, LinearMap.id_apply, ← TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', Algebra.smul_def, map_intCast, smul_eq_mul])
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])

end TateRepresentations

/-- **Isogeny invariance of `V_ℓ` (under standard Lean axioms).** Every isogeny `f : A ⟶ B` of
abelian varieties over `K` induces a `Gal(L/K)`-equivariant `ℚ_[ℓ]`-linear isomorphism
`V_ℓ(A, L) ≃ V_ℓ(B, L)`, with explicit inverse `(degree f : ℚ_[ℓ])⁻¹ • V_ℓ(IsIsogeny.dual hf)`. -/
def IsIsogeny.rationalGaloisTateEquiv {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L] :
    (rationalGaloisTateRepresentation ℓ A L).Equiv (rationalGaloisTateRepresentation ℓ B L) :=
  let fwd := rationalTateIntertwiningMap ℓ L f
  let bwd := ((degree f : ℚ_[ℓ])⁻¹) • rationalTateIntertwiningMap ℓ L (IsIsogeny.dual hf)
  have hdeg : (degree f : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
  have hleft : bwd.comp fwd = IntertwiningMap.id (rationalGaloisTateRepresentation ℓ A L) := by
    simp only [fwd, bwd, IntertwiningMap.smul_comp, ← rationalTateIntertwiningMap_comp,
      IsIsogeny.comp_dual hf, rationalTateIntertwiningMap_mulBy, Int.cast_natCast, smul_smul,
      inv_mul_cancel₀ hdeg, one_smul]
  have hright : fwd.comp bwd = IntertwiningMap.id (rationalGaloisTateRepresentation ℓ B L) := by
    simp only [fwd, bwd, IntertwiningMap.comp_smul, ← rationalTateIntertwiningMap_comp,
      IsIsogeny.dual_comp hf, rationalTateIntertwiningMap_mulBy, Int.cast_natCast, smul_smul,
      inv_mul_cancel₀ hdeg, one_smul]
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd.toLinearMap bwd.toLinearMap
      (congrArg IntertwiningMap.toLinearMap hright) (congrArg IntertwiningMap.toLinearMap hleft))
    fwd.isIntertwining'

/-- Forward evaluation of `IsIsogeny.rationalGaloisTateEquiv hf ℓ L` coincides with
`rationalTateIntertwiningMap ℓ L f`. -/
@[simp, grind =]
theorem IsIsogeny.rationalGaloisTateEquiv_apply {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (v : rationalTateModule ℓ A L) :
    IsIsogeny.rationalGaloisTateEquiv hf ℓ L v = rationalTateIntertwiningMap ℓ L f v := by
  simp [IsIsogeny.rationalGaloisTateEquiv]

/-- Inverse evaluation of `IsIsogeny.rationalGaloisTateEquiv hf ℓ L` scales
`rationalTateIntertwiningMap` of the dual isogeny by `(degree f : ℚ_[ℓ])⁻¹`. -/
@[simp, grind =]
theorem IsIsogeny.rationalGaloisTateEquiv_symm_apply {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (w : rationalTateModule ℓ B L) :
    (IsIsogeny.rationalGaloisTateEquiv hf ℓ L).symm w =
      (degree f : ℚ_[ℓ])⁻¹ • rationalTateIntertwiningMap ℓ L (IsIsogeny.dual hf) w := by
  simp [IsIsogeny.rationalGaloisTateEquiv]

/-! ### Elliptic-curve comparison and non-trivial homomorphism dichotomy
(under standard Lean axioms) -/

private def pointGroupToAbelianVarietyAddEquiv (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type u) [Field L] [Algebra K L] [DecidableEq L] :
    PointGroup W.toAbelianVariety (specOver K L) ≃+ (W.map (algebraMap K L)).toAffine.Point := by
  let e1 : (specOver K L ⟶ W.toAbelianVariety.toOver) ≃*
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj
        (𝟙_ (Over (Spec (.of L)))) ⟶ W.toAbelianVariety.toOver) :=
    ⟨⟨((specOverMapUnitIso K L).hom ≫ ·), ((specOverMapUnitIso K L).inv ≫ ·),
      fun x ↦ by simp, fun x ↦ by simp⟩, fun _ _ ↦ MonObj.comp_mul _ _ _⟩
  let e2 := (baseChangePointMulEquiv W.toAbelianVariety L (𝟙_ (Over (Spec (.of L))))).symm
  let eBC := AbelianVariety.isoToOver (W.toAbelianVarietyBaseChangeIso L)
  have : IsMonHom eBC.symm.hom := by rw [Iso.symm_hom, isoToOver_inv]; infer_instance
  let e3 := CategoryTheory.Hom.mulEquivCongrRight eBC.symm (𝟙_ (Over (Spec (.of L))))
  let eToOver := eqToIso (W.map (algebraMap K L)).toAbelianVariety_toOver
  have : IsMonHom eToOver.hom := (W.map (algebraMap K L)).isMonHom_eqToHom_toAbelianVariety_toOver
  let e4 := CategoryTheory.Hom.mulEquivCongrRight eToOver (𝟙_ (Over (Spec (.of L))))
  let eAll :=
    e1.trans (e2.trans (e3.trans (e4.trans (W.map (algebraMap K L)).projModelPointsMulEquiv)))
  exact ⟨⟨fun x ↦ Multiplicative.toAdd (eAll (PointGroup.toPoint x)),
    fun P ↦ PointGroup.ofPoint (eAll.symm (Multiplicative.ofAdd P)),
    fun _ ↦ PointGroup.ext (by simp), fun _ ↦ by simp⟩,
    fun _ _ ↦ by simp [PointGroup.toPoint_add]⟩

private def tateModuleLinearEquivOfAddEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) :
    TauCeti.TateModule ℓ M ≃ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ N :=
  have hcomp : ∀ {P Q : Type u} [AddCommGroup P] [AddCommGroup Q] (f : P →+ Q) (g : Q →+ P),
      (∀ x, g (f x) = x) →
      (TauCeti.TateModule.mapLinearMap (p := ℓ) g).comp
        (TauCeti.TateModule.mapLinearMap (p := ℓ) f) = LinearMap.id := fun f g hfg ↦
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.mapLinearMap_apply, ← AddMonoidHom.comp_apply,
        ← TauCeti.TateModule.map_comp,
        show g.comp f = AddMonoidHom.id _ from AddMonoidHom.ext hfg,
        TauCeti.TateModule.map_id, AddMonoidHom.id_apply]
  LinearEquiv.ofLinearMap (TauCeti.TateModule.mapLinearMap e.toAddMonoidHom)
    (TauCeti.TateModule.mapLinearMap e.symm.toAddMonoidHom)
    (hcomp e.symm.toAddMonoidHom e.toAddMonoidHom e.apply_symm_apply)
    (hcomp e.toAddMonoidHom e.symm.toAddMonoidHom e.symm_apply_apply)

private def ratTensorFinTwoEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) ≃ₗ[ℚ_[ℓ]] (Fin 2 → ℚ_[ℓ]) :=
  let fwd : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) →ₗ[ℚ_[ℓ]] (Fin 2 → ℚ_[ℓ]) :=
    TensorProduct.AlgebraTensorModule.lift
      ⟨⟨fun c ↦ ⟨⟨fun v i ↦ c * algebraMap ℤ_[ℓ] ℚ_[ℓ] (v i),
          fun _ _ ↦ funext fun _ ↦ mul_add ..⟩, fun r v ↦ funext fun i ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
            rw [Algebra.smul_def, mul_left_comm]⟩,
        fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul ..⟩,
        fun c₁ c₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ mul_assoc c₁ c₂ _⟩
  let bwd : (Fin 2 → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) :=
    ⟨⟨fun v ↦ ∑ i : Fin 2, v i ⊗ₜ[ℤ_[ℓ]] Pi.single i (1 : ℤ_[ℓ]),
      fun _ _ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by simp [TensorProduct.smul_tmul']⟩
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, TensorProduct.AlgebraTensorModule.lift_tmul, Finset.sum_apply,
        Pi.single_apply]; fin_cases j <;> simp)
    (LinearMap.ext fun z ↦ TensorProduct.inductionOn z
      (fun c w ↦ by
        have hw : w = ∑ i : Fin 2, w i • Pi.single i (1 : ℤ_[ℓ]) := funext fun j ↦ by
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          fin_cases j <;> simp
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd,
          TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
        conv_rhs => rw [hw, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]))

private lemma ratTensorFinTwoEquiv_tmul (ℓ : ℕ) [Fact ℓ.Prime] (c : ℚ_[ℓ])
    (v : Fin 2 → ℤ_[ℓ]) (j : Fin 2) :
    ratTensorFinTwoEquiv ℓ (c ⊗ₜ[ℤ_[ℓ]] v) j = c * algebraMap ℤ_[ℓ] ℚ_[ℓ] (v j) := by
  simp [ratTensorFinTwoEquiv]

/-- For an elliptic curve `W` over `K` and a separably closed extension `L / K` in which `ℓ` is
invertible, `T_ℓ(W.toAbelianVariety, L)` is free of rank `2` over `ℤ_[ℓ]`. -/
theorem nonempty_linearEquiv_tateModule_toAbelianVariety
    (ℓ : ℕ) [Fact ℓ.Prime] (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type u) [Field L] [Algebra K L] [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) :
    Nonempty (pointTateModule ℓ W.toAbelianVariety (specOver K L) ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ])) := by
  classical
  obtain ⟨eW⟩ := (W.map (algebraMap K L)).nonempty_linearEquiv_tateModule (ℓ := ℓ) hℓ
  exact ⟨(tateModuleLinearEquivOfAddEquiv ℓ (pointGroupToAbelianVarietyAddEquiv W L)).trans eW⟩

/-- For an elliptic curve `W` over `K` and a separably closed extension `L / K` in which `ℓ` is
invertible, `V_ℓ(W.toAbelianVariety, L)` is isomorphic as a `ℚ_[ℓ]`-space to `Fin 2 → ℚ_[ℓ]`. -/
theorem nonempty_linearEquiv_rationalTateModule_toAbelianVariety
    (ℓ : ℕ) [Fact ℓ.Prime] (W : WeierstrassCurve K) [W.IsElliptic]
    (L : Type u) [Field L] [Algebra K L] [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) :
    Nonempty (rationalTateModule ℓ W.toAbelianVariety L ≃ₗ[ℚ_[ℓ]] (Fin 2 → ℚ_[ℓ])) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W L hℓ
  exact ⟨(LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e).trans (ratTensorFinTwoEquiv ℓ)⟩

/-- **Elliptic-curve isogeny dichotomy (under standard Lean axioms).** Every non-trivial
homomorphism `f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety` between elliptic curves over `K`
is an isogeny. -/
theorem isIsogeny_of_ne_one_toAbelianVariety {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic]
    {f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety} (hf : f ≠ 1) :
    IsIsogeny f := by
  rw [isIsogeny_iff_locallyQuasiFinite_ker_and_dim_eq]
  refine ⟨?_, by rw [W₁.dim_toAbelianVariety, W₂.dim_toAbelianVariety]⟩
  have hnotSurj : ¬ Surjective (kerι f).left := fun hsurj ↦ by
    have : IsIso (kerι f).left := isIso_of_isClosedImmersion_of_surjective (kerι f).left
    apply hf; apply Hom.toOverHom_injective; ext1
    change Hom.toSchemeHom f = Hom.toSchemeHom (1 : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)
    rw [Hom.toSchemeHom_one, ← cancel_epi (kerι f).left, kerι_left_comp_toSchemeHom,
      ← Category.assoc, Over.w (kerι f)]
  have huniv : topologicalKrullDim (Set.univ : Set W₁.toAbelianVariety.toScheme) = 1 := by
    rw [(Homeomorph.Set.univ W₁.toAbelianVariety.toScheme).isHomeomorph.topologicalKrullDim_eq,
      ← AbelianVariety.dim_def, W₁.dim_toAbelianVariety]
  have hlt : topologicalKrullDim (ker f).X.left < (1 : WithBot ℕ∞) := by
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion (kerι f).left,
      ← huniv]
    exact (IrreducibleSpace.isIrreducible_univ W₁.toAbelianVariety.toScheme).topologicalKrullDim_lt
      (kerι f).left.isClosedEmbedding.isClosed_range
      (ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun h ↦ hnotSurj ⟨Set.range_eq_univ.mp h⟩⟩)
      (by rw [huniv]; decide)
  have hdim_ker : topologicalKrullDim (ker f).X.left ≤ 0 := by
    cases h : topologicalKrullDim (ker f).X.left with
    | bot => exact bot_le
    | coe a =>
      rw [h] at hlt; have ha : a < 1 := WithBot.coe_lt_coe.mp hlt
      cases a with
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe n => obtain rfl : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast ha); rfl
  have : IsLocallyNoetherian (ker f).X.left := LocallyOfFiniteType.isLocallyNoetherian (ker f).X.hom
  have : CompactSpace (ker f).X.left := QuasiCompact.compactSpace_of_compactSpace (ker f).X.hom
  have : IsLocallyArtinian (ker f).X.left :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim_ker
  have : IsArtinianScheme (ker f).X.left := {}
  have : Finite (ker f).X.left := IsArtinianScheme.finite
  exact LocallyQuasiFinite.of_finite_preimage_singleton (ker f).X.hom fun _ ↦ Set.toFinite _

end GaloisTate

/-! ### Section 2 (`megatheorem` + `@[megatheorem_corollary]`): Finitely Generated Fields &
Faltings's Satz 3–4 -/

/-- **Tate–Zarhin–Faltings–Mori–de Jong semisimplicity and isogeny theorem over finitely
generated fields** (J. Tate 1966, *Endomorphisms of abelian varieties over finite fields*,
Invent. Math. **2**, 134–144, Thm. 1–2, `doi:10.1007/bf01404549`; Yu. G. Zarhin 1975,
*Endomorphisms of abelian varieties over fields of finite characteristic*, Izv. Akad. Nauk SSSR
Ser. Mat. **39**, 272–277, Thm. 1, `doi:10.1070/IM1975v009n02ABEH001476`; G. Faltings 1983,
*Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73**, 349–366,
Satz 3–4, `doi:10.1007/BF01388432`; G. Faltings and G. Wüstholz 1984, *Rational Points*, Ch. VI,
Thm. 1, `doi:10.1007/978-3-322-83918-3`; A. J. de Jong 1998, *Homomorphisms of Barsotti–Tate
groups and crystals in positive characteristic*, Invent. Math. **134**, 301–333, Thm. 2.6,
`doi:10.1007/s002220050266`): for every field `K` finitely generated over its prime subfield
(`∃ S : Finset K, Subfield.closure (S : Set K) = ⊤`) and every prime `ℓ` invertible in `K`
(`(ℓ : K) ≠ 0`):
1. for every abelian variety `A` over `K`, the rational `ℓ`-adic Galois representation of
   `Aut_K(K̄)` on `V_ℓ(A, K̄) = ℚ_[ℓ] ⊗_{ℤ_[ℓ]} T_ℓ(A, K̄)` is semisimple;
2. for all abelian varieties `A, B` over `K`, the canonical `ℤ_[ℓ]`-linear comparison map
   `ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B) → Hom_{Aut_K(K̄)}(T_ℓ(A, K̄), T_ℓ(B, K̄))` is bijective. -/
public megatheorem tate_finitelyGeneratedField (K : Type u) [Field K]
    (hK : ∃ S : Finset K, Subfield.closure (S : Set K) = ⊤)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) :
    (∀ A : AbelianVariety K,
      (rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).IsSemisimpleRepresentation) ∧
    (∀ A B : AbelianVariety K,
      Function.Bijective (tateHomMap ℓ A B (AlgebraicClosure K)))

/-- **Faltings's semisimplicity and Tate isogeny theorems** (Faltings 1983, Satz 3–4,
Invent. Math. 73, 349–366): for every algebraic number field `K` and every prime `ℓ`:
1. (Satz 3) for every abelian variety `A` over `K`, the rational `ℓ`-adic Galois representation of
   `Gal(K̄/K)` on `V_ℓ(A, K̄) = ℚ_[ℓ] ⊗_{ℤ_[ℓ]} T_ℓ(A, K̄)` is semisimple;
2. (Satz 4) for all abelian varieties `A, B` over `K`, the canonical `ℤ_[ℓ]`-linear comparison map
   `ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B) → Hom_{Gal(K̄/K)}(T_ℓ(A, K̄), T_ℓ(B, K̄))` is bijective.

Deduced from `tate_finitelyGeneratedField` using a finite `ℚ`-basis of `K`. -/
@[megatheorem_corollary]
theorem faltings_tate (K : Type u) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ A : AbelianVariety K,
      (rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).IsSemisimpleRepresentation) ∧
    (∀ A B : AbelianVariety K,
      Function.Bijective (tateHomMap ℓ A B (AlgebraicClosure K))) := by
  classical
  let b := Module.finBasis ℚ K
  refine tate_finitelyGeneratedField K ⟨Finset.univ.image b, eq_top_iff.mpr fun x _ ↦ ?_⟩ ℓ
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  rw [← b.sum_repr x]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, eq_ratCast, Rat.cast_def]
  exact mul_mem (div_mem (intCast_mem _ _) (natCast_mem _ _))
    (Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ i))))

/-- **Faltings's semisimplicity theorem** (Faltings 1983, Satz 3, Invent. Math. 73, 349–366):
for every abelian variety `A` over an algebraic number field `K` and every prime `ℓ`, the
rational `ℓ`-adic Galois representation of `Gal(K̄/K)` on `V_ℓ(A) = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓ(A, K̄)` is
semisimple. -/
@[megatheorem_corollary]
theorem faltings_tate_semisimple (K : Type u) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) :
    (rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).IsSemisimpleRepresentation :=
  (faltings_tate K ℓ).1 A

/-- **Faltings's Tate isogeny theorem** (Faltings 1983, Satz 4, Invent. Math. 73, 349–366): for
abelian varieties `A, B` over an algebraic number field `K` and every prime `ℓ`, the canonical
`ℤ_ℓ`-linear map `ℤ_ℓ ⊗_ℤ Hom_K(A, B) → Hom_{Gal(K̄/K)}(T_ℓ(A, K̄), T_ℓ(B, K̄))` is bijective. -/
@[megatheorem_corollary]
theorem faltings_tate_hom_bijective (K : Type u) [Field K] [NumberField K]
    (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K) :
    Function.Bijective (tateHomMap ℓ A B (AlgebraicClosure K)) :=
  (faltings_tate K ℓ).2 A B

private lemma exists_nonzero_intertwiningMap_of_rationalEquiv
    {K : Type u} [Field K] (ℓ : ℕ) [Fact ℓ.Prime] {A B : AbelianVariety K}
    (L : Type u) [Field L] [Algebra K L]
    (eA : pointTateModule ℓ A (specOver K L) ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]))
    (eB : pointTateModule ℓ B (specOver K L) ≃ₗ[ℤ_[ℓ]] (Fin 2 → ℤ_[ℓ]))
    (e : (rationalGaloisTateRepresentation ℓ A L).Equiv (rationalGaloisTateRepresentation ℓ B L)) :
    ∃ φ : (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L),
      φ ≠ 0 := by
  classical
  let ιA := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ A (specOver K L)) 1
  let ιB := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ B (specOver K L)) 1
  let eA_rat := (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ eA).trans (ratTensorFinTwoEquiv ℓ)
  let eB_rat := (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ eB).trans (ratTensorFinTwoEquiv ℓ)
  have heB_ιB : ∀ y j, eB_rat (ιB y) j = algebraMap ℤ_[ℓ] ℚ_[ℓ] (eB y j) := fun y j ↦ by
    simp [eB_rat, ιB, ratTensorFinTwoEquiv_tmul]
  have hιB_inj : Function.Injective ιB := fun y₁ y₂ hy ↦ eB.injective <| funext fun j ↦
    IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] <| by
      have hj := congrArg (fun v ↦ eB_rat v j) hy; rwa [heB_ιB, heB_ιB] at hj
  let b : Fin 2 → pointTateModule ℓ A (specOver K L) := fun i ↦ eA.symm (Pi.single i 1)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ_[ℓ])
    (Finset.univ.image fun p : Fin 2 × Fin 2 ↦ eB_rat (e (ιA (b p.1))) p.2)
  let dQ : ℚ_[ℓ] := algebraMap ℤ_[ℓ] ℚ_[ℓ] d.1
  have hd_mem : ∀ i j : Fin 2, ∃ a : ℤ_[ℓ],
      algebraMap ℤ_[ℓ] ℚ_[ℓ] a = dQ * eB_rat (e (ιA (b i))) j := fun i j ↦ by
    obtain ⟨a, ha⟩ := hd _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  choose a ha using hd_mem
  let φ_lin : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]]
      pointTateModule ℓ B (specOver K L) :=
    { toFun := fun x ↦ eB.symm fun j ↦ ∑ i : Fin 2, eA x i * a i j
      map_add' := fun _ _ ↦ by
        rw [← map_add]; congr 1; funext j; simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; funext j; simp [map_smul]; ring }
  have hφ_compat : ∀ x, ιB (φ_lin x) = dQ • e (ιA x) := fun x ↦ by
    apply eB_rat.injective; funext j; rw [heB_ιB]
    have hx : x = ∑ i : Fin 2, eA x i • b i := eA.injective <| funext fun k ↦ by
      simp only [b, map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul]; fin_cases k <;> simp
    have hιx : ιA x = ∑ i : Fin 2, (algebraMap ℤ_[ℓ] ℚ_[ℓ] (eA x i)) • ιA (b i) := by
      conv_lhs => rw [hx]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, algebraMap_smul]
    rw [map_smul, hιx, map_sum, map_sum, Pi.smul_apply, Finset.sum_apply]
    simp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      map_sum, map_mul, ha, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hφ_int : ∀ σ : L ≃ₐ[K] L,
      φ_lin ∘ₗ galoisTateRepresentation ℓ A L σ = galoisTateRepresentation ℓ B L σ ∘ₗ φ_lin :=
    fun σ ↦ LinearMap.ext fun x ↦ hιB_inj <| by
      change ιB (φ_lin (galoisTateRepresentation ℓ A L σ x)) =
        rationalGaloisTateRepresentation ℓ B L σ (ιB (φ_lin x))
      rw [hφ_compat, hφ_compat, map_smul]
      have hint := congrArg (fun f ↦ f (ιA x)) (e.toIntertwiningMap.isIntertwining' σ)
      exact congrArg (dQ • ·) (by simpa [ιA] using hint)
  refine ⟨⟨φ_lin, hφ_int⟩, fun hzero ↦ ?_⟩
  have h0 : φ_lin (b 0) = 0 := congrArg (fun f : (galoisTateRepresentation ℓ A L).IntertwiningMap
    (galoisTateRepresentation ℓ B L) ↦ f (b 0)) hzero
  have h1 : dQ • e (ιA (b 0)) = 0 := by rw [← hφ_compat, h0, map_zero]
  have hd_ne : dQ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]) d.2
  have hι_zero : ιA (b 0) = 0 := e.injective <| by
    rw [map_zero]; exact (smul_eq_zero.mp h1).resolve_left hd_ne
  simpa [eA_rat, ιA, b, ratTensorFinTwoEquiv_tmul] using congrArg (fun v ↦ eA_rat v 0) hι_zero

section FaltingsCorollaries

variable (K : Type u) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Injectivity half of Faltings's Tate isogeny theorem over a number field `K`. -/
@[megatheorem_corollary]
theorem faltings_tate_hom_injective (A B : AbelianVariety K) :
    Function.Injective (tateHomMap ℓ A B (AlgebraicClosure K)) :=
  (faltings_tate_hom_bijective K ℓ A B).1

/-- Surjectivity half of Faltings's Tate isogeny theorem over a number field `K`. -/
@[megatheorem_corollary]
theorem faltings_tate_hom_surjective (A B : AbelianVariety K) :
    Function.Surjective (tateHomMap ℓ A B (AlgebraicClosure K)) :=
  (faltings_tate_hom_bijective K ℓ A B).2

/-- The canonical `ℤ_[ℓ]`-linear isomorphism
`ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B) ≃ₗ[ℤ_[ℓ]] Hom_{Gal(K̄/K)}(T_ℓ(A, K̄), T_ℓ(B, K̄))`. -/
@[megatheorem_corollary]
def faltingsTateHomLinearEquiv (A B : AbelianVariety K) :
    (ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) ≃ₗ[ℤ_[ℓ]]
      (galoisTateRepresentation ℓ A (AlgebraicClosure K)).IntertwiningMap
        (galoisTateRepresentation ℓ B (AlgebraicClosure K)) :=
  LinearEquiv.ofBijective (tateHomMap ℓ A B (AlgebraicClosure K))
    (faltings_tate_hom_bijective K ℓ A B)

/-- Evaluating `faltingsTateHomLinearEquiv K ℓ A B` on `z` equals
`tateHomMap ℓ A B (AlgebraicClosure K) z`. -/
@[megatheorem_corollary]
theorem faltingsTateHomLinearEquiv_apply (A B : AbelianVariety K)
    (z : ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) :
    faltingsTateHomLinearEquiv K ℓ A B z = tateHomMap ℓ A B (AlgebraicClosure K) z := by rfl

/-- Specialization of Faltings's semisimplicity theorem to an elliptic curve over `K`. -/
@[megatheorem_corollary]
theorem faltings_tate_semisimple_elliptic (W : WeierstrassCurve K) [W.IsElliptic] :
    (rationalGaloisTateRepresentation ℓ W.toAbelianVariety
      (AlgebraicClosure K)).IsSemisimpleRepresentation :=
  faltings_tate_semisimple K ℓ W.toAbelianVariety

/-- **Tate isogeny theorem for elliptic curves (reverse direction).** If two elliptic curves over
a number field `K` have isomorphic rational `ℓ`-adic Galois representations `V_ℓ(E₁) ≃ V_ℓ(E₂)`,
then there exists a `K`-isogeny `E₁ ⟶ E₂`. -/
@[megatheorem_corollary]
theorem exists_isIsogeny_of_nonempty_rationalGaloisTateEquiv_elliptic
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (h : Nonempty ((rationalGaloisTateRepresentation ℓ W₁.toAbelianVariety
        (AlgebraicClosure K)).Equiv
      (rationalGaloisTateRepresentation ℓ W₂.toAbelianVariety (AlgebraicClosure K)))) :
    ∃ f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety, IsIsogeny f := by
  obtain ⟨e⟩ := h
  have hℓ : (ℓ : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨e₁⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W₁ (AlgebraicClosure K) hℓ
  obtain ⟨e₂⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W₂ (AlgebraicClosure K) hℓ
  obtain ⟨φ, hφ⟩ := exists_nonzero_intertwiningMap_of_rationalEquiv ℓ (AlgebraicClosure K) e₁ e₂ e
  obtain ⟨z, hz⟩ := faltings_tate_hom_surjective K ℓ W₁.toAbelianVariety W₂.toAbelianVariety φ
  have hz_ne : z ≠ 0 := fun h0 ↦ hφ (by rw [← hz, h0, map_zero])
  have : Nontrivial (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety) := by
    rw [← not_subsingleton_iff_nontrivial]; intro hsub
    have : Subsingleton (Additive (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)) :=
      Additive.toMul.injective.subsingleton
    exact hz_ne (TensorProduct.inductionOn z
      (fun _ f ↦ by rw [Subsingleton.elim f 0, TensorProduct.tmul_zero])
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero]))
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (W₁.toAbelianVariety ⟶ W₂.toAbelianVariety)
  by_cases hf : f = 1
  · exact ⟨g, isIsogeny_of_ne_one_toAbelianVariety (fun hg ↦ hfg (hf.trans hg.symm))⟩
  · exact ⟨f, isIsogeny_of_ne_one_toAbelianVariety hf⟩

/-- **Tate isogeny equivalence for elliptic curves over number fields.** Two elliptic curves
`W₁, W₂` over a number field `K` are `K`-isogenous if and only if their rational `ℓ`-adic Galois
representations `V_ℓ(W₁, K̄)` and `V_ℓ(W₂, K̄)` are isomorphic. -/
@[megatheorem_corollary]
theorem exists_isIsogeny_iff_nonempty_rationalGaloisTateEquiv_elliptic
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    (∃ f : W₁.toAbelianVariety ⟶ W₂.toAbelianVariety, IsIsogeny f) ↔
      Nonempty ((rationalGaloisTateRepresentation ℓ W₁.toAbelianVariety
          (AlgebraicClosure K)).Equiv
        (rationalGaloisTateRepresentation ℓ W₂.toAbelianVariety (AlgebraicClosure K))) :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨IsIsogeny.rationalGaloisTateEquiv hf ℓ (AlgebraicClosure K)⟩,
    exists_isIsogeny_of_nonempty_rationalGaloisTateEquiv_elliptic K ℓ W₁ W₂⟩

end FaltingsCorollaries

/-! ### Section 3 (under standard Lean axioms): Base cases and sharpness counterexamples -/

section BaseCasesAndSharpness

private def congruentNumberCurve (K : Type u) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩

private instance isElliptic_congruentNumberCurve (K : Type u) [Field K] [CharZero K] :
    (congruentNumberCurve K).IsElliptic := by
  refine ⟨Ne.isUnit ?_⟩
  have hΔ : (congruentNumberCurve K).Δ = (64 : K) := by
    simp only [congruentNumberCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  rw [hΔ]; norm_num

private lemma subsingleton_pointTateModule_of_dim_eq_zero {K : Type u} [Field K]
    (ℓ : ℕ) {A : AbelianVariety K} (hA : A.dim = 0) (Z : Over (Spec (.of K))) :
    Subsingleton (pointTateModule ℓ A Z) := by
  have : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr hA
  have : Subsingleton (PointGroup A Z) := ⟨fun x y ↦ PointGroup.ext <| by
    ext1; rw [← cancel_mono A.toOver.hom, Over.w (PointGroup.toPoint x),
      Over.w (PointGroup.toPoint y)]⟩
  exact ⟨fun _ _ ↦ TauCeti.TateModule.ext fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩

private lemma subsingleton_tensor_of_subsingleton_right {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Subsingleton N] :
    Subsingleton (M ⊗[R] N) :=
  ⟨fun x y ↦ by
    have hz : ∀ t : M ⊗[R] N, t = 0 := fun t ↦ TensorProduct.inductionOn t
      (fun _ n ↦ by rw [Subsingleton.elim n 0, TensorProduct.tmul_zero])
      (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
    rw [hz x, hz y]⟩

private lemma bijective_of_subsingleton_linearMap {R M N : Type*}
    [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Subsingleton M] [Subsingleton N] (f : M →ₗ[R] N) : Function.Bijective f :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Base case (under standard Lean axioms) for `faltings_tate_hom_bijective`: when `A.dim = 0`,
`tateHomMap` is bijective over any field `K` and any extension `L / K`. -/
theorem tateHomMap_bijective_of_dim_zero_left {K : Type u} [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    {A : AbelianVariety K} (hA : A.dim = 0) (B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Bijective (tateHomMap ℓ A B L) := by
  have : Subsingleton (A ⟶ B) := ⟨((isZero_iff_dim_eq_zero A).mpr hA).eq_of_src⟩
  have : Subsingleton (Additive (A ⟶ B)) := Additive.toMul.injective.subsingleton
  have : Subsingleton (ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) := subsingleton_tensor_of_subsingleton_right
  have : Subsingleton (pointTateModule ℓ A (specOver K L)) :=
    subsingleton_pointTateModule_of_dim_eq_zero ℓ hA (specOver K L)
  have : Subsingleton ((galoisTateRepresentation ℓ A L).IntertwiningMap
      (galoisTateRepresentation ℓ B L)) :=
    ⟨fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])⟩
  exact bijective_of_subsingleton_linearMap _

/-- Base case (under standard Lean axioms) for `faltings_tate_hom_bijective`: when `B.dim = 0`,
`tateHomMap` is bijective over any field `K` and any extension `L / K`. -/
theorem tateHomMap_bijective_of_dim_zero_right {K : Type u} [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    (A : AbelianVariety K) {B : AbelianVariety K} (hB : B.dim = 0)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Bijective (tateHomMap ℓ A B L) := by
  have : Subsingleton (A ⟶ B) := ⟨((isZero_iff_dim_eq_zero B).mpr hB).eq_of_tgt⟩
  have : Subsingleton (Additive (A ⟶ B)) := Additive.toMul.injective.subsingleton
  have : Subsingleton (ℤ_[ℓ] ⊗[ℤ] Additive (A ⟶ B)) := subsingleton_tensor_of_subsingleton_right
  have : Subsingleton (pointTateModule ℓ B (specOver K L)) :=
    subsingleton_pointTateModule_of_dim_eq_zero ℓ hB (specOver K L)
  have : Subsingleton ((galoisTateRepresentation ℓ A L).IntertwiningMap
      (galoisTateRepresentation ℓ B L)) :=
    ⟨fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  exact bijective_of_subsingleton_linearMap _

/-- Base case (under standard Lean axioms) for `faltings_tate_semisimple`: when `A.dim = 0`,
`V_ℓ(A, L)` is semisimple over any field `K` and any extension `L / K`. -/
theorem isSemisimpleRepresentation_rationalGaloisTate_of_dim_zero {K : Type u} [Field K]
    (ℓ : ℕ) [Fact ℓ.Prime] {A : AbelianVariety K} (hA : A.dim = 0)
    (L : Type u) [Field L] [Algebra K L] :
    (rationalGaloisTateRepresentation ℓ A L).IsSemisimpleRepresentation := by
  have : Subsingleton (pointTateModule ℓ A (specOver K L)) :=
    subsingleton_pointTateModule_of_dim_eq_zero ℓ hA (specOver K L)
  have : Subsingleton (rationalTateModule ℓ A L) := subsingleton_tensor_of_subsingleton_right
  have : Subsingleton (Subrepresentation (rationalGaloisTateRepresentation ℓ A L)) :=
    ⟨fun S T ↦ Subrepresentation.ext (Submodule.ext fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact ⟨fun _ ↦ T.toSubmodule.zero_mem, fun _ ↦ S.toSubmodule.zero_mem⟩)⟩
  exact ⟨fun S ↦ ⟨S, disjoint_iff.mpr (Subsingleton.elim _ _),
    codisjoint_iff.mpr (Subsingleton.elim _ _)⟩⟩

private lemma subsingleton_algEquiv_algebraicClosure_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] :
    Subsingleton (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    obtain ⟨k, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := AlgebraicClosure K)).2 x
    rw [σ.commutes, τ.commutes]⟩

/-- Base case (under standard Lean axioms) for `faltings_tate_semisimple`: over any algebraically
closed field `K`, `Gal(K̄/K)` is trivial and
`rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)` is semisimple for every abelian
variety `A` over `K` (including positive-dimensional ones). -/
theorem isSemisimpleRepresentation_rationalGaloisTate_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K) :
    (rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).IsSemisimpleRepresentation := by
  have : Subsingleton (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    subsingleton_algEquiv_algebraicClosure_of_isAlgClosed K
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S.toSubmodule
  let Trep : Subrepresentation (rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)) :=
    ⟨T, fun σ v hv ↦ by rw [Subsingleton.elim σ 1, map_one, one_apply_eq_self]; exact hv⟩
  exact ⟨Trep, disjoint_iff.mpr (Subrepresentation.ext hT.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.ext hT.sup_eq_top)⟩

/-- `[Nontrivial]` witness over `ℚ` (under standard Lean axioms): on `E : y² = x³ - x` over `ℚ`,
for every prime `ℓ`, `V_ℓ(E, ℚ̄)` has dimension `2` over `ℚ_[ℓ]`, `[2]_E` is an isogeny inducing
a `Gal(ℚ̄/ℚ)`-equivariant automorphism of `V_ℓ(E, ℚ̄)`, and `mulBy E n` acts faithfully on
`T_ℓ(E, ℚ̄)`. -/
theorem exists_rat_elliptic_isogeny_rationalGaloisTateEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      Module.finrank ℚ_[ℓ] (rationalTateModule ℓ E (AlgebraicClosure ℚ)) = 2 ∧
      IsIsogeny (mulBy E 2) ∧
      Nonempty ((rationalGaloisTateRepresentation ℓ E (AlgebraicClosure ℚ)).Equiv
        (rationalGaloisTateRepresentation ℓ E (AlgebraicClosure ℚ))) ∧
      (∀ n : ℤ, tateIntertwiningMap ℓ (AlgebraicClosure ℚ) (mulBy E n) = 0 ↔ n = 0) := by
  let W := congruentNumberCurve ℚ; let E := W.toAbelianVariety; let Qbar := AlgebraicClosure ℚ
  have hℓ : (ℓ : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨eT⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W Qbar hℓ
  obtain ⟨eV⟩ := nonempty_linearEquiv_rationalTateModule_toAbelianVariety ℓ W Qbar hℓ
  have hfin : Module.finrank ℚ_[ℓ] (rationalTateModule ℓ E Qbar) = 2 := by
    rw [eV.finrank_eq, Module.finrank_pi_fintype]; simp [Module.finrank_self]
  have hiso2 : IsIsogeny (mulBy E 2) := isIsogeny_mulBy_toAbelianVariety W (by decide)
  refine ⟨E, W.dim_toAbelianVariety, hfin, hiso2,
    ⟨IsIsogeny.rationalGaloisTateEquiv hiso2 ℓ Qbar⟩,
    fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ by rw [hn, mulBy_zero, tateIntertwiningMap_one]⟩⟩
  rw [tateIntertwiningMap_mulBy] at hn
  have hv := congrArg (fun f ↦ eT (f (eT.symm (Pi.single 0 1))) 0) hn
  simp only [IntertwiningMap.smul_apply, IntertwiningMap.id_apply, map_smul,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    IntertwiningMap.coe_zero, Pi.zero_apply, map_zero] at hv
  rw [_root_.mul_one] at hv; exact Int.cast_eq_zero.mp hv

private lemma end_comm_toAbelianVariety_of_charZero {K : Type u} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic] (f g : W.toAbelianVariety ⟶ W.toAbelianVariety) :
    f ≫ g = g ≫ f := by
  let E := W.toAbelianVariety
  have hfin : Module.finrank K E.TangentSpace = 1 := finrank_tangentSpace_toAbelianVariety W
  have : Nontrivial E.TangentSpace := Module.finrank_pos_iff.mp (by rw [hfin]; exact Nat.one_pos)
  have hinj : Function.Injective (End.tangentRingHom E) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      by_contra hx0
      have hne : x.toHom ≠ 1 := fun h1 ↦ hx0 (End.toHom_injective (h1.trans End.toHom_zero.symm))
      have : Etale (Hom.toSchemeHom x.toHom) :=
        IsIsogeny.etale_toSchemeHom_of_charZero (isIsogeny_of_ne_one_toAbelianVariety hne)
      have htinj := (unramified_toSchemeHom_iff_tangentMap_injective x.toHom).mp inferInstance
      obtain ⟨v, hv⟩ := exists_ne (0 : E.TangentSpace)
      exact hv (htinj (by rw [← End.tangentRingHom_apply, hx, LinearMap.zero_apply, map_zero]))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E.TangentSpace)
  have hspan : ∀ v : E.TangentSpace, ∃ c : K, v = c • v₀ := fun v ↦ by
    have htop : Submodule.span K {v₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀, hfin])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := v))
    exact ⟨c, hc.symm⟩
  have hcomm_end : End.tangentRingHom E (End.ofHom f * End.ofHom g) =
      End.tangentRingHom E (End.ofHom g * End.ofHom f) := by
    rw [map_mul, map_mul]; ext v
    obtain ⟨c, rfl⟩ := hspan v
    obtain ⟨a, ha⟩ := hspan (End.tangentRingHom E (End.ofHom f) v₀)
    obtain ⟨b, hb⟩ := hspan (End.tangentRingHom E (End.ofHom g) v₀)
    simp only [mul_apply_eq_comp, map_smul, ha, hb, smul_smul]; rw [mul_comm b a]
  simpa [End.toHom_mul] using (congrArg End.toHom (hinj hcomm_end)).symm

/-- **Hypothesis-sharpness counterexample for `faltings_tate_hom_bijective` (`[NumberField K]` is
essential).** Over any algebraically closed field `K` of characteristic zero and any elliptic curve
`W` over `K`, `End W.toAbelianVariety` is commutative while `Gal(K̄/K)` is trivial so
`Hom_{Gal(K̄/K)}(T_ℓ, T_ℓ) ≃ End_{ℤ_[ℓ]}(ℤ_[ℓ]²)` is noncommutative; hence `tateHomMap` is not
surjective. -/
theorem not_surjective_tateHomMap_of_isAlgClosed_charZero
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ℓ : ℕ) [Fact ℓ.Prime] (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ Function.Surjective (tateHomMap ℓ W.toAbelianVariety W.toAbelianVariety
      (AlgebraicClosure K)) := by
  intro hsurj
  let E := W.toAbelianVariety; let Kbar := AlgebraicClosure K
  have hcomm_img : ∀ z₁ z₂ : ℤ_[ℓ] ⊗[ℤ] Additive (E ⟶ E),
      tateHomMap ℓ E E Kbar z₁ * tateHomMap ℓ E E Kbar z₂ =
        tateHomMap ℓ E E Kbar z₂ * tateHomMap ℓ E E Kbar z₁ := fun z₁ z₂ ↦ by
    refine TensorProduct.inductionOn z₁ (fun c₁ f₁ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [map_add, add_mul, mul_add, hx, hy])
    refine TensorProduct.inductionOn z₂ (fun c₂ f₂ ↦ ?_)
      (fun _ _ hx hy ↦ by simp only [map_add, add_mul, mul_add, hx, hy])
    rw [← ofMul_toMul f₁, ← ofMul_toMul f₂, tateHomMap_tmul, tateHomMap_tmul]
    change (c₁ • tateIntertwiningMap ℓ Kbar _).comp (c₂ • tateIntertwiningMap ℓ Kbar _) =
      (c₂ • tateIntertwiningMap ℓ Kbar _).comp (c₁ • tateIntertwiningMap ℓ Kbar _)
    rw [IntertwiningMap.smul_comp, IntertwiningMap.comp_smul, IntertwiningMap.smul_comp,
      IntertwiningMap.comp_smul, smul_smul, smul_smul, mul_comm c₁ c₂,
      ← tateIntertwiningMap_comp, ← tateIntertwiningMap_comp,
      end_comm_toAbelianVariety_of_charZero W (Additive.toMul f₂) (Additive.toMul f₁)]
  have hcomm_int : ∀ φ ψ : (galoisTateRepresentation ℓ E Kbar).IntertwiningMap
      (galoisTateRepresentation ℓ E Kbar), φ * ψ = ψ * φ := fun φ ψ ↦ by
    obtain ⟨z₁, rfl⟩ := hsurj φ; obtain ⟨z₂, rfl⟩ := hsurj ψ; exact hcomm_img z₁ z₂
  have : Subsingleton (Kbar ≃ₐ[K] Kbar) := subsingleton_algEquiv_algebraicClosure_of_isAlgClosed K
  obtain ⟨eT⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W Kbar
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let mkInt : Module.End ℤ_[ℓ] (Fin 2 → ℤ_[ℓ]) →
      (galoisTateRepresentation ℓ E Kbar).IntertwiningMap
        (galoisTateRepresentation ℓ E Kbar) := fun M ↦
    ⟨eT.symm.toLinearMap ∘ₗ M ∘ₗ eT.toLinearMap, fun σ ↦ by
      rw [Subsingleton.elim σ 1, map_one, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp]⟩
  let A : Module.End ℤ_[ℓ] (Fin 2 → ℤ_[ℓ]) :=
    ⟨⟨fun v ↦ ![v 1, 0], fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
  let B : Module.End ℤ_[ℓ] (Fin 2 → ℤ_[ℓ]) :=
    ⟨⟨fun v ↦ ![0, v 0], fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
  have hAB := congrArg (fun φ ↦ eT (φ (eT.symm ![1, 0])) 0) (hcomm_int (mkInt A) (mkInt B))
  simp [mkInt, A, B] at hAB

/-- Non-bijectivity corollary of `not_surjective_tateHomMap_of_isAlgClosed_charZero`. -/
theorem not_bijective_tateHomMap_of_isAlgClosed_charZero
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ℓ : ℕ) [Fact ℓ.Prime] (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ Function.Bijective (tateHomMap ℓ W.toAbelianVariety W.toAbelianVariety
      (AlgebraicClosure K)) :=
  fun h ↦ not_surjective_tateHomMap_of_isAlgClosed_charZero K ℓ W h.2

/-- Concrete specialization of `not_surjective_tateHomMap_of_isAlgClosed_charZero` to the elliptic
curve `y² = x³ - x` over `ℂ`. -/
theorem not_surjective_tateHomMap_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : AbelianVariety ℂ), E.dim = 1 ∧
      ¬ Function.Surjective (tateHomMap ℓ E E (AlgebraicClosure ℂ)) :=
  ⟨(congruentNumberCurve ℂ).toAbelianVariety, (congruentNumberCurve ℂ).dim_toAbelianVariety,
    not_surjective_tateHomMap_of_isAlgClosed_charZero ℂ ℓ (congruentNumberCurve ℂ)⟩

/-- Concrete non-bijectivity specialization to the elliptic curve `y² = x³ - x` over `ℂ`. -/
theorem not_bijective_tateHomMap_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : AbelianVariety ℂ), E.dim = 1 ∧
      ¬ Function.Bijective (tateHomMap ℓ E E (AlgebraicClosure ℂ)) :=
  let ⟨E, hdim, hns⟩ := not_surjective_tateHomMap_complex ℓ
  ⟨E, hdim, fun h ↦ hns h.2⟩

/-- **Hypothesis-sharpness witness for `tate_finitelyGeneratedField`:** the complex field `ℂ` is
uncountable and hence not generated as a subfield by any finite set `S : Finset ℂ` (pairing with
`not_bijective_tateHomMap_complex` to show finite generation over the prime subfield is
indispensable). -/
theorem not_exists_finset_subfieldClosure_eq_top_complex :
    ¬ ∃ S : Finset ℂ, Subfield.closure (S : Set ℂ) = ⊤ := by
  rintro ⟨S, hS⟩
  let step : Set ℂ → Set ℂ := fun T ↦
    T ∪ Set.image2 (· + ·) T T ∪ (Neg.neg '' T) ∪ Set.image2 (· * ·) T T ∪ (Inv.inv '' T)
  let seq : ℕ → Set ℂ := Nat.rec ((S : Set ℂ) ∪ {0, 1}) (fun _ T ↦ step T)
  have hcount : ∀ n, (seq n).Countable := by
    intro n
    induction n with
    | zero => exact S.countable_toSet.union (Set.to_countable _)
    | succ n ih =>
      exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union
        (ih.image2 ih _)).union (ih.image _)
  have hmono : ∀ n, seq n ⊆ seq (n + 1) := fun n _ hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {m n}, m ≤ n → seq m ⊆ seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let U : Subfield ℂ :=
    { carrier := ⋃ n, seq n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        rintro a b ⟨_, ⟨m, rfl⟩, ha⟩ ⟨_, ⟨n, rfl⟩, hb⟩
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨a, hmono_le (le_max_left m n) ha, b, hmono_le (le_max_right m n) hb, rfl⟩
      neg_mem' := by
        rintro a ⟨_, ⟨n, rfl⟩, ha⟩
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))⟩
      mul_mem' := by
        rintro a b ⟨_, ⟨m, rfl⟩, ha⟩ ⟨_, ⟨n, rfl⟩, hb⟩
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
        exact ⟨a, hmono_le (le_max_left m n) ha, b, hmono_le (le_max_right m n) hb, rfl⟩
      inv_mem' := by
        rintro a ⟨_, ⟨n, rfl⟩, ha⟩
        exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, ha, rfl⟩⟩ }
  have hsub : Subfield.closure (S : Set ℂ) ≤ U :=
    Subfield.closure_le.mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  have huniv : (Set.univ : Set ℂ) ⊆ ⋃ n, seq n := fun x _ ↦ hsub (hS.symm ▸ trivial)
  have hC : Countable ℂ :=
    Set.countable_univ_iff.mp ((Set.countable_iUnion hcount).mono huniv)
  have hR : Countable ℝ := Function.Injective.countable Complex.ofReal_injective
  exact Cardinal.not_countable_real (Set.to_countable _)

/-- **Hypothesis-sharpness counterexample for `faltings_tate_semisimple` (`ℚ_[ℓ]` vs `ℤ_[ℓ]`).**
On the elliptic curve `E : y² = x³ - x` over `ℚ`, for every prime `ℓ`, the integral `ℓ`-adic
Galois representation on `T_ℓ(E, ℚ̄)` over `ℤ_[ℓ]` is NOT semisimple: the `Gal(ℚ̄/ℚ)`-stable
subrepresentation `ℓ · T_ℓ(E, ℚ̄)` admits no `Gal(ℚ̄/ℚ)`-invariant complement (so
`Subrepresentation (galoisTateRepresentation ℓ E ℚ̄)` is not a complemented lattice). -/
theorem not_isSemisimpleRepresentation_integral_tate_rat (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      ¬ ComplementedLattice (Subrepresentation (galoisTateRepresentation ℓ E
        (AlgebraicClosure ℚ))) := by
  let W := congruentNumberCurve ℚ; let E := W.toAbelianVariety; let Qbar := AlgebraicClosure ℚ
  obtain ⟨eT⟩ := nonempty_linearEquiv_tateModule_toAbelianVariety ℓ W Qbar
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  refine ⟨E, W.dim_toAbelianVariety, fun hcomp ↦ ?_⟩
  let mulℓ : Module.End ℤ_[ℓ] (pointTateModule ℓ E (specOver ℚ Qbar)) := (ℓ : ℤ_[ℓ]) • LinearMap.id
  let S : Subrepresentation (galoisTateRepresentation ℓ E Qbar) :=
    ⟨LinearMap.range mulℓ, fun σ _ hv ↦ by
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
      exact LinearMap.mem_range.mpr ⟨galoisTateRepresentation ℓ E Qbar σ w, by
        simp [mulℓ, map_smul]⟩⟩
  obtain ⟨T, hT⟩ := hcomp.exists_isCompl S
  have hℓ_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hT_bot : T = ⊥ := le_antisymm (fun v hv ↦ by
    have hzero : (ℓ : ℤ_[ℓ]) • v = 0 := by
      have hinf : (ℓ : ℤ_[ℓ]) • v ∈ S ⊓ T :=
        ⟨LinearMap.mem_range.mpr ⟨v, rfl⟩, T.toSubmodule.smul_mem (ℓ : ℤ_[ℓ]) hv⟩
      rwa [hT.inf_eq_bot] at hinf
    have hev : (ℓ : ℤ_[ℓ]) • eT v = 0 := by rw [← map_smul, hzero, map_zero]
    exact eT.injective <| (funext fun j ↦ (mul_eq_zero.mp <| by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hev j).resolve_left hℓ_ne).trans
      (map_zero eT).symm) bot_le
  have hS_top : S = ⊤ := by rw [← hT.sup_eq_top, hT_bot, sup_bot_eq]
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hS_top.symm ▸ Submodule.mem_top :
    eT.symm (Pi.single 0 1) ∈ S)
  have hw0 : (ℓ : ℤ_[ℓ]) * eT w 0 = 1 := by
    simpa [mulℓ, map_smul, Pi.smul_apply, smul_eq_mul] using congrArg (fun x ↦ eT x 0) hw
  have hnorm1 : ‖(ℓ : ℤ_[ℓ])‖ = 1 :=
    PadicInt.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨eT w 0, hw0⟩)
  rw [PadicInt.norm_p] at hnorm1
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt : (1 : ℝ) < ℓ)).ne
    hnorm1

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.AbelianVariety
