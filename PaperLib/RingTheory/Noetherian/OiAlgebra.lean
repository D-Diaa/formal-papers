module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.ModularLattice

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Noetherian.Defs

/-!
# $\mathrm{OI}$-Algebras, $\mathrm{OI}$-Modules, Free Modules, and Noetherianity

Foundational theory of $\mathrm{OI}$-algebras and $\mathrm{OI}$-modules over a commutative ring $R$,
where $\mathrm{OI}$ is the category of finite totally ordered sets $\mathrm{Fin}\,n$ and
order-preserving injections (`Fin m ↪o Fin n`):

1. **$\mathrm{OI}$-algebras (`PaperLib.OIAlgebra`)**: covariant functors from $\mathrm{OI}$ to
   commutative $R$-algebras, morphisms (`PaperLib.OIAlgebra.Hom`), isomorphisms
   (`PaperLib.OIAlgebra.Iso`), constant $\mathrm{OI}$-algebras (`PaperLib.OIAlgebra.const`), and
   canonical polynomial $\mathrm{OI}$-algebras (`PaperLib.OIAlgebra.mvPoly`,
   `PaperLib.OIAlgebra.stdPoly`, `PaperLib.OIAlgebra.mvPolyOneIsoStdPoly`).
2. **$\mathrm{OI}$-modules (`PaperLib.OIAlgebra.Mod`)**: $A_n$-modules $M_n$ with semilinear
   transition maps along `Fin m ↪o Fin n`, morphisms (`PaperLib.OIAlgebra.Mod.Hom`), isomorphisms
   (`PaperLib.OIAlgebra.Mod.Iso`), regular modules (`PaperLib.OIAlgebra.Mod.ofSelf`), scalar
   restriction (`PaperLib.OIAlgebra.Mod.ofHom`), products (`PaperLib.OIAlgebra.Mod.prod`,
   `PaperLib.OIAlgebra.Mod.pi`), and direct sums (`PaperLib.OIAlgebra.Mod.directSum`).
3. **$\mathrm{OI}$-submodules and Noetherianity (`PaperLib.OIAlgebra.Mod.Submodule`,
   `PaperLib.OIAlgebra.Mod.IsNoetherian`)**: complete modular lattice of $\mathrm{OI}$-submodules,
   span, quotients, finite generation (`PaperLib.OIAlgebra.Mod.IsFinitelyGenerated`), equivalence
   between finite generation of all submodules and `WellFoundedGT` / ACC
   (`PaperLib.OIAlgebra.Mod.isNoetherian_iff_wellFoundedGT`,
   `PaperLib.OIAlgebra.Mod.isNoetherian_iff_monotone_stabilizes`,
   `PaperLib.OIAlgebra.Mod.isNoetherian_iff_not_exists_strictMono`), and closure under submodules,
   quotients, exact sequences, finite products, finite direct sums, and surjective morphisms.
4. **Free $\mathrm{OI}$-modules (`PaperLib.OIAlgebra.Mod.free`)**: $\mathrm{free}_A(d)_n =
   (\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n) \to_0 A_n$, universal property
   (`PaperLib.OIAlgebra.Mod.freeHomEquiv`), finite-generation characterizations via surjective maps
   from finite direct sums of free modules
   (`PaperLib.OIAlgebra.Mod.isFinitelyGenerated_iff_exists_surjective_directSum_free`), and the
   reduction criterion showing that Noetherianity of all `PaperLib.OIAlgebra.Mod.free A d` implies
   Noetherianity of all finitely generated $\mathrm{OI}$-modules over $A$
   (`PaperLib.OIAlgebra.Mod.isNoetherian_of_isFinitelyGenerated_of_forall_free`).

## Main declarations

* `PaperLib.OIAlgebra`, `PaperLib.OIAlgebra.Hom`, `PaperLib.OIAlgebra.Iso`,
  `PaperLib.OIAlgebra.const`, `PaperLib.OIAlgebra.mvPoly`, `PaperLib.OIAlgebra.stdPoly`,
  `PaperLib.OIAlgebra.mvPolyOneIsoStdPoly`: $\mathrm{OI}$-algebras and polynomial constructions.
* `PaperLib.OIAlgebra.Mod`, `PaperLib.OIAlgebra.Mod.Hom`, `PaperLib.OIAlgebra.Mod.Iso`,
  `PaperLib.OIAlgebra.Mod.Submodule`, `PaperLib.OIAlgebra.Mod.Submodule.span`,
  `PaperLib.OIAlgebra.Mod.Submodule.toMod`, `PaperLib.OIAlgebra.Mod.Submodule.quotient`,
  `PaperLib.OIAlgebra.Mod.IsFinitelyGenerated`, `PaperLib.OIAlgebra.Mod.IsNoetherian`,
  `PaperLib.OIAlgebra.IsNoetherian`: $\mathrm{OI}$-modules, submodules, finite generation, and
  Noetherianity.
* `PaperLib.OIAlgebra.Mod.isNoetherian_iff_wellFoundedGT`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_iff_monotone_stabilizes`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_iff_not_exists_strictMono`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_of_surjective`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_of_injective`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_iff_submodule_quotient`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_directSum`,
  `PaperLib.OIAlgebra.Mod.isNoetherian_of_isFinitelyGenerated_of_forall_free`: Noetherian
  equivalences, closure properties, and reduction to free $\mathrm{OI}$-modules.
* `PaperLib.OIAlgebra.Mod.free`, `PaperLib.OIAlgebra.Mod.freeHomEquiv`,
  `PaperLib.OIAlgebra.Mod.freeZeroIsoOfSelf`,
  `PaperLib.OIAlgebra.Mod.isFinitelyGenerated_iff_exists_surjective_directSum_free`,
  `PaperLib.OIAlgebra.Mod.isFinitelyGenerated_iff_exists_jointly_surjective_free`: free
  $\mathrm{OI}$-modules and finite-generation characterizations.

## References

* Uwe Nagel and Tim Römer, *Equivariant Hilbert series in non-noetherian polynomial rings*,
  Journal of Algebra 486 (2017), 204–245, `doi:10.1016/j.jalgebra.2017.05.011`.
* Uwe Nagel and Tim Römer, *FI- and OI-modules with varying coefficients*,
  Journal of Algebra 535 (2019), 286–322, `doi:10.1016/j.jalgebra.2019.06.029`.
* David Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts
  in Mathematics 150, Springer, 1995, `doi:10.1007/978-1-4612-5350-1`.
-/

public section

open scoped DirectSum

universe u v w w₁ w₂ z

namespace PaperLib

/-- An $\mathrm{OI}$-algebra over a commutative ring $R$: a covariant functor from the category
$\mathrm{OI}$ (objects $\mathrm{Fin}\,n$, morphisms `Fin m ↪o Fin n`) to commutative
$R$-algebras. -/
structure OIAlgebra (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The commutative $R$-algebra at degree $n$. -/
  obj : ℕ → Type v
  /-- Commutative ring structure on `obj n`. -/
  instCommRing : ∀ n, CommRing (obj n)
  /-- $R$-algebra structure on `obj n`. -/
  instAlgebra : ∀ n, Algebra R (obj n)
  /-- Functorial action of an order-preserving injection `Fin m ↪o Fin n`. -/
  map : ∀ {m n : ℕ}, (Fin m ↪o Fin n) → (obj m →ₐ[R] obj n)
  /-- Identity order embeddings act as the identity $R$-algebra homomorphism. -/
  map_id : ∀ n, map (OrderEmbedding.id (Fin n)) = AlgHom.id R (obj n)
  /-- Composition law for transition homomorphisms. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪o Fin n) (f : Fin k ↪o Fin m),
    map (f.trans g) = (map g).comp (map f)

attribute [instance] OIAlgebra.instCommRing OIAlgebra.instAlgebra
attribute [simp, grind =] OIAlgebra.map_id OIAlgebra.map_comp

namespace OIAlgebra

section Basic
variable {R : Type u} [CommRing R] (A : OIAlgebra.{u, v} R)
lemma map_id_apply (n : ℕ) (x : A.obj n) :
    A.map (OrderEmbedding.id (Fin n)) x = x := by simp
lemma map_comp_apply {k m n : ℕ} (g : Fin m ↪o Fin n) (f : Fin k ↪o Fin m)
    (x : A.obj k) : A.map (f.trans g) x = A.map g (A.map f x) := by simp
/-- One-step order-preserving transition homomorphism $A_n \to A_{n+1}$. -/
@[expose] def stepMap (n : ℕ) : A.obj n →ₐ[R] A.obj (n + 1) := A.map Fin.castSuccOrderEmb
/-- Order-preserving transition homomorphism $A_m \to A_n$ for $m \le n$. -/
@[expose] def castLEMap {m n : ℕ} (h : m ≤ n) : A.obj m →ₐ[R] A.obj n :=
  A.map (Fin.castLEOrderEmb h)
@[simp, grind =] lemma castLEMap_refl (n : ℕ) :
    A.castLEMap (le_refl n) = AlgHom.id R (A.obj n) := by
  rw [castLEMap, show Fin.castLEOrderEmb (le_refl n) = OrderEmbedding.id (Fin n) from
    RelEmbedding.ext fun _ ↦ rfl, A.map_id]
@[simp, grind =] lemma castLEMap_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (A.castLEMap h₂).comp (A.castLEMap h₁) = A.castLEMap (h₁.trans h₂) := by
  rw [castLEMap, castLEMap, castLEMap, ← A.map_comp]; congr 1
@[simp, grind =] lemma castLEMap_succ (n : ℕ) : A.castLEMap (Nat.le_succ n) = A.stepMap n :=
  congrArg A.map (RelEmbedding.ext fun _ ↦ rfl)
end Basic

section ConstAndPoly
variable (R : Type u) [CommRing R]
/-- The constant $\mathrm{OI}$-algebra at a commutative $R$-algebra $S$. -/
@[expose] def const (S : Type v) [CommRing S] [Algebra R S] : OIAlgebra.{u, v} R where
  obj _ := S
  instCommRing _ := inferInstance
  instAlgebra _ := inferInstance
  map _ := AlgHom.id R S
  map_id _ := rfl
  map_comp _ _ := rfl
@[simp, grind =] lemma const_obj (S : Type v) [CommRing S] [Algebra R S] (n : ℕ) :
    (const R S).obj n = S := rfl
@[simp, grind =] lemma const_map (S : Type v) [CommRing S] [Algebra R S] {m n : ℕ}
    (f : Fin m ↪o Fin n) : (const R S).map f = AlgHom.id R S := rfl

/-- The $c$-column polynomial $\mathrm{OI}$-algebra $n \mapsto R[\mathrm{Fin}\,c \times
\mathrm{Fin}\,n]$. -/
@[expose] noncomputable def mvPoly (c : ℕ) : OIAlgebra.{u, u} R where
  obj n := MvPolynomial (Fin c × Fin n) R
  instCommRing _ := inferInstance
  instAlgebra _ := inferInstance
  map f := MvPolynomial.rename (Prod.map id f)
  map_id n := by
    rw [show Prod.map (id : Fin c → Fin c) (OrderEmbedding.id (Fin n)) = id from
      funext fun ⟨_, _⟩ ↦ rfl, MvPolynomial.rename_id]
  map_comp _ _ := by ext ⟨_, _⟩; simp [MvPolynomial.rename_X]
@[simp, grind =] lemma mvPoly_obj (c n : ℕ) :
    (mvPoly R c).obj n = MvPolynomial (Fin c × Fin n) R := rfl
@[simp, grind =] lemma mvPoly_map (c : ℕ) {m n : ℕ} (f : Fin m ↪o Fin n) :
    (mvPoly R c).map f = MvPolynomial.rename (Prod.map id f) := rfl

/-- The standard polynomial $\mathrm{OI}$-algebra $n \mapsto R[\mathrm{Fin}\,n]$. -/
@[expose] noncomputable def stdPoly : OIAlgebra.{u, u} R where
  obj n := MvPolynomial (Fin n) R
  instCommRing _ := inferInstance
  instAlgebra _ := inferInstance
  map f := MvPolynomial.rename f
  map_id n := by rw [show ⇑(OrderEmbedding.id (Fin n)) = id from rfl, MvPolynomial.rename_id]
  map_comp _ _ := by ext _; simp [MvPolynomial.rename_X]
@[simp, grind =] lemma stdPoly_obj (n : ℕ) : (stdPoly R).obj n = MvPolynomial (Fin n) R := rfl
@[simp, grind =] lemma stdPoly_map {m n : ℕ} (f : Fin m ↪o Fin n) :
    (stdPoly R).map f = MvPolynomial.rename f := rfl
end ConstAndPoly

section Morphisms
variable {R : Type u} [CommRing R]

/-- A morphism of $\mathrm{OI}$-algebras over $R$. -/
@[ext] structure Hom (A : OIAlgebra.{u, v} R) (B : OIAlgebra.{u, w} R) :
    Type (max u v w) where
  /-- Degree-$n$ $R$-algebra homomorphism $A_n \to B_n$. -/
  toFun : ∀ n, A.obj n →ₐ[R] B.obj n
  /-- Naturality with respect to order embeddings `Fin m ↪o Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (x : A.obj m),
    toFun n (A.map f x) = B.map f (toFun m x)

namespace Hom
variable {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
/-- Identity morphism on an $\mathrm{OI}$-algebra. -/
@[expose] def id (A : OIAlgebra.{u, v} R) : Hom A A :=
  ⟨fun n ↦ AlgHom.id R (A.obj n), fun _ _ ↦ rfl⟩
/-- Composition of $\mathrm{OI}$-algebra morphisms. -/
@[expose] def comp {D : OIAlgebra R} (ψ : Hom B D) (φ : Hom A B) : Hom A D :=
  ⟨fun n ↦ (ψ.toFun n).comp (φ.toFun n), fun f x ↦
    (congrArg (ψ.toFun _) (φ.naturality f x)).trans (ψ.naturality f (φ.toFun _ x))⟩
@[simp, grind =] lemma id_toFun (n : ℕ) : (Hom.id A).toFun n = AlgHom.id R (A.obj n) := rfl
@[simp, grind =] lemma comp_toFun {D : OIAlgebra R} (ψ : Hom B D) (φ : Hom A B) (n : ℕ) :
    (ψ.comp φ).toFun n = (ψ.toFun n).comp (φ.toFun n) := rfl
@[simp] lemma id_comp (φ : Hom A B) : (Hom.id B).comp φ = φ := by ext n x; rfl
@[simp] lemma comp_id (φ : Hom A B) : φ.comp (Hom.id A) = φ := by ext n x; rfl
lemma comp_assoc {D E : OIAlgebra R} (χ : Hom D E) (ψ : Hom B D) (φ : Hom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext n x; rfl
end Hom

/-- An isomorphism of $\mathrm{OI}$-algebras over $R$. -/
@[ext] structure Iso (A : OIAlgebra.{u, v} R) (B : OIAlgebra.{u, w} R) :
    Type (max u v w) where
  /-- Degreewise $R$-algebra equivalence $A_n \simeq_R B_n$. -/
  objEquiv : ∀ n, A.obj n ≃ₐ[R] B.obj n
  /-- Naturality with respect to order embeddings `Fin m ↪o Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (x : A.obj m),
    objEquiv n (A.map f x) = B.map f (objEquiv m x)

namespace Iso
variable {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
/-- Identity isomorphism on an $\mathrm{OI}$-algebra. -/
@[expose] def refl (A : OIAlgebra.{u, v} R) : Iso A A := ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ rfl⟩
/-- Inverse isomorphism $B \cong A$. -/
@[expose] def symm (e : Iso A B) : Iso B A :=
  ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ (e.objEquiv _).injective (by simp [e.naturality])⟩
/-- Composition of $\mathrm{OI}$-algebra isomorphisms. -/
@[expose] def trans {C : OIAlgebra R} (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n), fun f x ↦
    (congrArg (e₂.objEquiv _) (e₁.naturality f x)).trans (e₂.naturality f (e₁.objEquiv _ x))⟩
/-- Underlying morphism of an $\mathrm{OI}$-algebra isomorphism. -/
@[expose] def toHom (e : Iso A B) : Hom A B :=
  ⟨fun n ↦ (e.objEquiv n).toAlgHom, fun f x ↦ e.naturality f x⟩
@[simp, grind =] lemma toHom_toFun (e : Iso A B) (n : ℕ) (x : A.obj n) :
    e.toHom.toFun n x = e.objEquiv n x := rfl
@[simp, grind =] lemma symm_objEquiv (e : Iso A B) (n : ℕ) :
    e.symm.objEquiv n = (e.objEquiv n).symm := rfl
end Iso

end Morphisms

section PolyIso

/-- Canonical isomorphism of $\mathrm{OI}$-algebras `mvPoly R 1 ≅ stdPoly R`. -/
@[expose] noncomputable def mvPolyOneIsoStdPoly (R : Type u) [CommRing R] :
    Iso (mvPoly R 1) (stdPoly R) where
  objEquiv n := MvPolynomial.renameEquiv R (Equiv.uniqueProd (Fin n) (Fin 1))
  naturality f p :=
    (MvPolynomial.rename_rename (Prod.map id f) (Equiv.uniqueProd _ _)
      (p : MvPolynomial (Fin 1 × Fin _) R)).trans
      (MvPolynomial.rename_rename (Equiv.uniqueProd _ _) f
        (p : MvPolynomial (Fin 1 × Fin _) R)).symm
@[simp, grind =] lemma mvPolyOneIsoStdPoly_objEquiv (R : Type u) [CommRing R] (n : ℕ) :
    (mvPolyOneIsoStdPoly R).objEquiv n =
      MvPolynomial.renameEquiv R (Equiv.uniqueProd (Fin n) (Fin 1)) := rfl

end PolyIso

/-! ### $\mathrm{OI}$-Modules over an $\mathrm{OI}$-Algebra -/

/-- An $\mathrm{OI}$-module over an $\mathrm{OI}$-algebra $A$: a family of $A_n$-modules $M_n$
equipped with $A_f$-semilinear transition maps along order embeddings `Fin m ↪o Fin n`. -/
structure Mod {R : Type u} [CommRing R] (A : OIAlgebra.{u, v} R) :
    Type (max u v (w + 1)) where
  /-- The underlying $A_n$-module at degree $n$. -/
  obj : ℕ → Type w
  /-- Additive commutative group structure on `obj n`. -/
  instAddCommGroup : ∀ n, AddCommGroup (obj n)
  /-- $A_n$-module structure on `obj n`. -/
  instModule : ∀ n, Module (A.obj n) (obj n)
  /-- Functorial transition map $M_m \to^+ M_n$. -/
  map : ∀ {m n : ℕ}, (Fin m ↪o Fin n) → (obj m →+ obj n)
  /-- Semilinearity: $M_f(a \cdot x) = A_f(a) \cdot M_f(x)$. -/
  map_smul : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (a : A.obj m) (x : obj m),
    map f (a • x) = (A.map f a) • (map f x)
  /-- Identity order embeddings act as the identity additive map. -/
  map_id : ∀ n, map (OrderEmbedding.id (Fin n)) = AddMonoidHom.id (obj n)
  /-- Composition law for transition maps. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪o Fin n) (f : Fin k ↪o Fin m),
    map (f.trans g) = (map g).comp (map f)

attribute [instance] Mod.instAddCommGroup Mod.instModule
attribute [simp, grind =] Mod.map_id Mod.map_comp Mod.map_smul

namespace Mod

section Basic
variable {R : Type u} [CommRing R] {A : OIAlgebra.{u, v} R}

lemma map_id_apply (M : Mod.{u, v, w} A) (n : ℕ) (x : M.obj n) :
    M.map (OrderEmbedding.id (Fin n)) x = x := by simp
lemma map_comp_apply (M : Mod.{u, v, w} A) {k m n : ℕ} (g : Fin m ↪o Fin n)
    (f : Fin k ↪o Fin m) (x : M.obj k) : M.map (f.trans g) x = M.map g (M.map f x) := by simp
/-- Semilinear transition map $M_m \to_{A_f} M_n$ bundled as a `LinearMap`. -/
@[expose] def mapLinear (M : Mod.{u, v, w} A) {m n : ℕ} (f : Fin m ↪o Fin n) :
    M.obj m →ₛₗ[(A.map f).toRingHom] M.obj n where
  toFun x := M.map f x
  map_add' := map_add (M.map f)
  map_smul' a x := M.map_smul f a x
@[simp, grind =] lemma mapLinear_apply (M : Mod.{u, v, w} A) {m n : ℕ} (f : Fin m ↪o Fin n)
    (x : M.obj m) : M.mapLinear f x = M.map f x := rfl

/-- A morphism of $\mathrm{OI}$-modules over $A$. -/
@[ext] structure Hom (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) :
    Type (max u v w₁ w₂) where
  /-- Degree-$n$ $A_n$-linear map $M_n \to N_n$. -/
  toFun : ∀ n, M.obj n →ₗ[A.obj n] N.obj n
  /-- Naturality with respect to order embeddings `Fin m ↪o Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (x : M.obj m),
    toFun n (M.map f x) = N.map f (toFun m x)

namespace Hom
variable {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
/-- Identity morphism on an $\mathrm{OI}$-module. -/
@[expose] def id (M : Mod.{u, v, w} A) : Hom M M := ⟨fun _ ↦ LinearMap.id, fun _ _ ↦ rfl⟩
/-- Composition of $\mathrm{OI}$-module morphisms. -/
@[expose] def comp {P : Mod.{u, v, z} A} (ψ : Hom N P) (φ : Hom M N) : Hom M P :=
  ⟨fun n ↦ (ψ.toFun n).comp (φ.toFun n), fun f x ↦
    (congrArg (ψ.toFun _) (φ.naturality f x)).trans (ψ.naturality f (φ.toFun _ x))⟩
@[simp, grind =] lemma id_toFun (M : Mod.{u, v, w} A) (n : ℕ) (x : M.obj n) :
    (Hom.id M).toFun n x = x := rfl
@[simp, grind =] lemma comp_toFun {P : Mod.{u, v, z} A} (ψ : Hom N P) (φ : Hom M N) (n : ℕ)
    (x : M.obj n) : (ψ.comp φ).toFun n x = ψ.toFun n (φ.toFun n x) := rfl
@[simp] lemma id_comp (φ : Hom M N) : (Hom.id N).comp φ = φ := by ext n x; rfl
@[simp] lemma comp_id (φ : Hom M N) : φ.comp (Hom.id M) = φ := by ext n x; rfl
lemma comp_assoc {P : Mod A} {Q : Mod A} (χ : Hom P Q) (ψ : Hom N P) (φ : Hom M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext n x; rfl
/-- Pointwise `AddCommGroup` structure on `Mod.Hom M N`. -/
instance instAddCommGroup : AddCommGroup (Hom M N) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩
  add φ ψ := ⟨fun n ↦ φ.toFun n + ψ.toFun n,
    fun f x ↦ by simp only [LinearMap.add_apply, map_add, φ.naturality, ψ.naturality]⟩
  neg φ := ⟨fun n ↦ -φ.toFun n, fun f x ↦ by simp only [LinearMap.neg_apply, map_neg, φ.naturality]⟩
  sub φ ψ := ⟨fun n ↦ φ.toFun n - ψ.toFun n,
    fun f x ↦ by simp only [LinearMap.sub_apply, map_sub, φ.naturality, ψ.naturality]⟩
  nsmul k φ := ⟨fun n ↦ k • φ.toFun n,
    fun f x ↦ by simp only [LinearMap.smul_apply, map_nsmul, φ.naturality]⟩
  zsmul k φ := ⟨fun n ↦ k • φ.toFun n,
    fun f x ↦ by simp only [LinearMap.smul_apply, map_zsmul, φ.naturality]⟩
  add_assoc _ _ _ := Hom.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := Hom.ext (funext fun _ ↦ zero_add _)
  add_zero _ := Hom.ext (funext fun _ ↦ add_zero _)
  nsmul_zero _ := Hom.ext (funext fun _ ↦ zero_nsmul _)
  nsmul_succ _ _ := Hom.ext (funext fun _ ↦ succ_nsmul _ _)
  zsmul_zero' _ := Hom.ext (funext fun _ ↦ zero_zsmul _)
  zsmul_succ' _ _ := Hom.ext (funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Hom.ext (funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Hom.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := Hom.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := Hom.ext (funext fun _ ↦ sub_eq_add_neg _ _)
@[simp, grind =] lemma zero_toFun (n : ℕ) (x : M.obj n) : (0 : Hom M N).toFun n x = 0 := rfl
@[simp, grind =] lemma add_toFun (φ ψ : Hom M N) (n : ℕ) (x : M.obj n) :
    (φ + ψ).toFun n x = φ.toFun n x + ψ.toFun n x := rfl
@[simp, grind =] lemma neg_toFun (φ : Hom M N) (n : ℕ) (x : M.obj n) :
    (-φ).toFun n x = -(φ.toFun n x) := rfl
@[simp, grind =] lemma sub_toFun (φ ψ : Hom M N) (n : ℕ) (x : M.obj n) :
    (φ - ψ).toFun n x = φ.toFun n x - ψ.toFun n x := rfl
end Hom

/-- An isomorphism of $\mathrm{OI}$-modules over $A$. -/
@[ext] structure Iso (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) :
    Type (max u v w₁ w₂) where
  /-- Degree-$n$ $A_n$-linear equivalence $M_n \simeq_{A_n} N_n$. -/
  objEquiv : ∀ n, M.obj n ≃ₗ[A.obj n] N.obj n
  /-- Naturality with respect to order embeddings `Fin m ↪o Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) (x : M.obj m),
    objEquiv n (M.map f x) = N.map f (objEquiv m x)

namespace Iso
variable {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
/-- Identity isomorphism on an $\mathrm{OI}$-module. -/
@[expose] def refl (M : Mod.{u, v, w} A) : Iso M M :=
  ⟨fun n ↦ LinearEquiv.refl (A.obj n) (M.obj n), fun _ _ ↦ rfl⟩
/-- Inverse isomorphism $N \cong M$. -/
@[expose] def symm (e : Iso M N) : Iso N M :=
  ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ (e.objEquiv _).injective (by simp [e.naturality])⟩
/-- Composition of $\mathrm{OI}$-module isomorphisms. -/
@[expose] def trans {P : Mod A} (e₁ : Iso M N) (e₂ : Iso N P) : Iso M P :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n), fun f x ↦
    (congrArg (e₂.objEquiv _) (e₁.naturality f x)).trans (e₂.naturality f (e₁.objEquiv _ x))⟩
/-- Underlying morphism of an $\mathrm{OI}$-module isomorphism. -/
@[expose] def toHom (e : Iso M N) : Hom M N :=
  ⟨fun n ↦ (e.objEquiv n).toLinearMap, fun f x ↦ e.naturality f x⟩
@[simp, grind =] lemma toHom_toFun (e : Iso M N) (n : ℕ) (x : M.obj n) :
    e.toHom.toFun n x = e.objEquiv n x := rfl
@[simp, grind =] lemma symm_objEquiv (e : Iso M N) (n : ℕ) :
    e.symm.objEquiv n = (e.objEquiv n).symm := rfl
end Iso
end Basic

/-! ### $\mathrm{OI}$-Submodules, Complete Modular Lattice, Span, and Quotients -/

section Submodule
variable {R : Type u} [CommRing R] {A : OIAlgebra.{u, v} R}

/-- An $\mathrm{OI}$-submodule of $M$: a degreewise family of $A_n$-submodules closed under
transition maps `M.map f`. -/
@[ext] structure Submodule (M : Mod.{u, v, w} A) : Type w where
  /-- Degree-$n$ $A_n$-submodule of $M_n$. -/
  carrier : ∀ n, _root_.Submodule (A.obj n) (M.obj n)
  /-- Closure under order embeddings `Fin m ↪o Fin n`. -/
  map_mem : ∀ {m n : ℕ} (f : Fin m ↪o Fin n) {x : M.obj m},
    x ∈ carrier m → M.map f x ∈ carrier n

namespace Submodule
variable {M : Mod.{u, v, w} A} {N : Mod.{u, v, w₁} A}

/-- Complete lattice structure on $\mathrm{OI}$-submodules of $M$, ordered degreewise. -/
instance instCompleteLattice : CompleteLattice (Submodule M) where
  le K L := ∀ n, K.carrier n ≤ L.carrier n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := Submodule.ext (funext fun n ↦ le_antisymm (h₁ n) (h₂ n))
  bot := ⟨fun _ ↦ ⊥, fun {_ _} _ {_} hx ↦ by
    rw [_root_.Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ ↦ ⊤, fun {_ _} _ {_} _ ↦ _root_.Submodule.mem_top⟩
  le_top _ _ := le_top
  inf K L := ⟨fun n ↦ K.carrier n ⊓ L.carrier n,
    fun {_ _} f {_} hx ↦ ⟨K.map_mem f hx.1, L.map_mem f hx.2⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ n := le_inf (h₁ n) (h₂ n)
  sup K L := ⟨fun n ↦ K.carrier n ⊔ L.carrier n, fun {_ _} f {_} hx ↦ by
    rw [_root_.Submodule.mem_sup] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨M.map f y, K.map_mem f hy, M.map f z, L.map_mem f hz, (map_add (M.map f) y z).symm⟩⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ n := sup_le (h₁ n) (h₂ n)
  sSup 𝒮 := ⟨fun n ↦ ⨆ K ∈ 𝒮, K.carrier n, fun {_ _} f {_} hx ↦ by
    have hmap : ⨆ K ∈ 𝒮, K.carrier _ ≤
        _root_.Submodule.comap (M.mapLinear f) (⨆ K ∈ 𝒮, K.carrier _) :=
      iSup₂_le fun K hK x hxK ↦ _root_.Submodule.mem_iSup_of_mem K
        (_root_.Submodule.mem_iSup_of_mem hK (K.map_mem f hxK))
    exact hmap hx⟩
  isLUB_sSup 𝒮 := ⟨fun K hK n ↦ le_biSup (fun L : Submodule M ↦ L.carrier n) hK,
    fun _ hL n ↦ iSup₂_le fun _ hK ↦ hL hK n⟩
  sInf 𝒮 := ⟨fun n ↦ ⨅ K ∈ 𝒮, K.carrier n, fun {_ _} f {_} hx ↦ by
    simp only [_root_.Submodule.mem_iInf] at hx ⊢
    exact fun K hK ↦ K.map_mem f (hx K hK)⟩
  isGLB_sInf 𝒮 := ⟨fun K hK n ↦ biInf_le (fun L : Submodule M ↦ L.carrier n) hK,
    fun _ hL n ↦ le_iInf₂ fun _ hK ↦ hL hK n⟩

/-- Modularity of the lattice of $\mathrm{OI}$-submodules of $M$. -/
@[expose] instance instIsModularLattice : IsModularLattice (Submodule M) where
  sup_inf_le_assoc_of_le := fun {_ y _} hxz n ↦ sup_inf_le_assoc_of_le (y.carrier n) (hxz n)

lemma le_iff_carrier_le {K L : Submodule M} : K ≤ L ↔ ∀ n, K.carrier n ≤ L.carrier n := Iff.rfl
@[simp, grind =] lemma bot_carrier (n : ℕ) : (⊥ : Submodule M).carrier n = ⊥ := rfl
@[simp, grind =] lemma top_carrier (n : ℕ) : (⊤ : Submodule M).carrier n = ⊤ := rfl
@[simp, grind =] lemma inf_carrier (K L : Submodule M) (n : ℕ) :
    (K ⊓ L).carrier n = K.carrier n ⊓ L.carrier n := rfl
@[simp, grind =] lemma sup_carrier (K L : Submodule M) (n : ℕ) :
    (K ⊔ L).carrier n = K.carrier n ⊔ L.carrier n := rfl
@[simp, grind =] lemma sSup_carrier (𝒮 : Set (Submodule M)) (n : ℕ) :
    (sSup 𝒮).carrier n = ⨆ K ∈ 𝒮, K.carrier n := rfl
@[simp, grind =] lemma sInf_carrier (𝒮 : Set (Submodule M)) (n : ℕ) :
    (sInf 𝒮).carrier n = ⨅ K ∈ 𝒮, K.carrier n := rfl
@[simp, grind =] lemma iSup_carrier {ι : Sort*} (f : ι → Submodule M) (n : ℕ) :
    (⨆ i, f i).carrier n = ⨆ i, (f i).carrier n := by
  rw [iSup, sSup_carrier]
  exact le_antisymm (iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ (f j).carrier n) i)
    (iSup_le fun i ↦ le_biSup (fun K : Submodule M ↦ K.carrier n) ⟨i, rfl⟩)
@[simp, grind =] lemma iInf_carrier {ι : Sort*} (f : ι → Submodule M) (n : ℕ) :
    (⨅ i, f i).carrier n = ⨅ i, (f i).carrier n := by
  rw [iInf, sInf_carrier]
  exact le_antisymm (le_iInf fun i ↦ biInf_le (fun K : Submodule M ↦ K.carrier n) ⟨i, rfl⟩)
    (le_iInf₂ fun _ ⟨i, hi⟩ ↦ hi ▸ iInf_le (fun j ↦ (f j).carrier n) i)

/-- The $\mathrm{OI}$-submodule of $M$ generated by a subset $S \subseteq \bigsqcup_n M_n$. -/
@[expose] def span (M : Mod.{u, v, w} A) (S : Set (Σ n, M.obj n)) : Submodule M where
  carrier n := _root_.Submodule.span (A.obj n)
    {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪o Fin n, M.map f p.2 = y}
  map_mem {_ _} g {_} hy := by
    refine _root_.Submodule.span_induction (p := fun y _ ↦ M.map g y ∈ _root_.Submodule.span _ _)
      ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact _root_.Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by rw [M.map_smul]; exact _root_.Submodule.smul_mem _ (A.map g r) ha) hy
    rintro _ ⟨p, hpS, f, rfl⟩
    exact _root_.Submodule.subset_span ⟨p, hpS, f.trans g, M.map_comp_apply g f p.2⟩

@[simp, grind =] lemma span_carrier (M : Mod.{u, v, w} A) (S : Set (Σ n, M.obj n)) (n : ℕ) :
    (span M S).carrier n = _root_.Submodule.span (A.obj n)
      {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪o Fin n, M.map f p.2 = y} := rfl
lemma subset_span (S : Set (Σ n, M.obj n)) :
    ∀ p ∈ S, p.2 ∈ (span M S).carrier p.1 := fun p hp ↦
  _root_.Submodule.subset_span ⟨p, hp, OrderEmbedding.id (Fin p.1), M.map_id_apply p.1 p.2⟩
lemma mem_span_singleton (n : ℕ) (x : M.obj n) :
    x ∈ (span M ({(⟨n, x⟩ : Σ k, M.obj k)} : Set (Σ k, M.obj k))).carrier n := by
  rw [span_carrier]
  exact _root_.Submodule.subset_span
    ⟨(⟨n, x⟩ : Σ k, M.obj k), Set.mem_singleton _, OrderEmbedding.id (Fin n), M.map_id_apply n x⟩
lemma span_le {S : Set (Σ n, M.obj n)} {K : Submodule M} :
    span M S ≤ K ↔ ∀ p ∈ S, p.2 ∈ K.carrier p.1 := by
  refine ⟨fun h p hp ↦ h p.1 (subset_span S p hp), fun h n ↦ _root_.Submodule.span_le.mpr ?_⟩
  rintro _ ⟨p, hp, f, rfl⟩; exact K.map_mem f (h p hp)
lemma span_mono {S T : Set (Σ n, M.obj n)} (h : S ⊆ T) : span M S ≤ span M T :=
  span_le.mpr fun p hp ↦ subset_span T p (h hp)
@[simp] lemma span_empty (M : Mod.{u, v, w} A) : span M ∅ = ⊥ :=
  le_antisymm (span_le.mpr fun _ h ↦ h.elim) bot_le
@[simp] lemma span_union (M : Mod.{u, v, w} A) (S T : Set (Σ n, M.obj n)) :
    span M (S ∪ T) = span M S ⊔ span M T :=
  le_antisymm (span_le.mpr fun p hp ↦ hp.elim
      (fun hS ↦ (le_sup_left : span M S ≤ _) p.1 (subset_span S p hS))
      (fun hT ↦ (le_sup_right : span M T ≤ _) p.1 (subset_span T p hT)))
    (sup_le (span_mono Set.subset_union_left) (span_mono Set.subset_union_right))

/-- An $\mathrm{OI}$-submodule viewed as a standalone $\mathrm{OI}$-module over $A$. -/
@[expose] def toMod (K : Submodule M) : Mod.{u, v, w} A where
  obj n := K.carrier n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f :=
    { toFun x := ⟨M.map f x.1, K.map_mem f x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
  map_smul f a x := Subtype.ext (M.map_smul f a x.1)
  map_id n := AddMonoidHom.ext fun x ↦ Subtype.ext (M.map_id_apply n x.1)
  map_comp g f := AddMonoidHom.ext fun x ↦ Subtype.ext (M.map_comp_apply g f x.1)

@[simp, grind =] lemma toMod_obj (K : Submodule M) (n : ℕ) : K.toMod.obj n = K.carrier n := rfl
/-- Canonical injective inclusion morphism `K.toMod → M`. -/
@[expose] def subtype (K : Submodule M) : Hom K.toMod M where
  toFun n := (K.carrier n).subtype
  naturality _ _ := rfl
@[simp, grind =] lemma subtype_toFun (K : Submodule M) (n : ℕ) :
    K.subtype.toFun n = (K.carrier n).subtype := rfl
lemma subtype_injective (K : Submodule M) (n : ℕ) : Function.Injective (K.subtype.toFun n) :=
  _root_.Submodule.injective_subtype _

/-- The quotient $\mathrm{OI}$-module $M / K$. -/
@[expose] def quotient (K : Submodule M) : Mod.{u, v, w} A where
  obj n := M.obj n ⧸ K.carrier n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f := QuotientAddGroup.lift (K.carrier _).toAddSubgroup
    ((K.carrier _).mkQ.toAddMonoidHom.comp (M.map f))
    fun _ hx ↦ (_root_.Submodule.Quotient.mk_eq_zero _).mpr (K.map_mem f hx)
  map_smul f a := Quotient.ind fun x ↦ by
    change _root_.Submodule.Quotient.mk (M.map f (a • x)) =
      A.map f a • _root_.Submodule.Quotient.mk (M.map f x)
    rw [M.map_smul, _root_.Submodule.Quotient.mk_smul]
  map_id n := AddMonoidHom.ext (Quotient.ind fun x ↦ by
    change _root_.Submodule.Quotient.mk (M.map (OrderEmbedding.id (Fin n)) x) =
      _root_.Submodule.Quotient.mk x
    rw [M.map_id_apply])
  map_comp g f := AddMonoidHom.ext (Quotient.ind fun x ↦ by
    change _root_.Submodule.Quotient.mk (M.map (f.trans g) x) =
      _root_.Submodule.Quotient.mk (M.map g (M.map f x)); rw [M.map_comp_apply])

@[grind =] lemma quotient_obj (K : Submodule M) (n : ℕ) :
    K.quotient.obj n = (M.obj n ⧸ K.carrier n) := rfl
@[simp, grind =] lemma quotient_map_mk (K : Submodule M) {m n : ℕ} (f : Fin m ↪o Fin n)
    (x : M.obj m) : K.quotient.map f (_root_.Submodule.Quotient.mk x) =
      _root_.Submodule.Quotient.mk (M.map f x) := rfl
/-- Canonical degreewise-surjective quotient morphism $M \twoheadrightarrow M / K$. -/
@[expose] def mkQ (K : Submodule M) : Hom M K.quotient :=
  ⟨fun n ↦ (K.carrier n).mkQ, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma mkQ_toFun (K : Submodule M) (n : ℕ) :
    K.mkQ.toFun n = (K.carrier n).mkQ := rfl
lemma mkQ_surjective (K : Submodule M) (n : ℕ) : Function.Surjective (K.mkQ.toFun n) :=
  _root_.Submodule.mkQ_surjective _

/-- Image of an $\mathrm{OI}$-submodule under a morphism. -/
@[expose] def map (φ : Hom M N) (K : Submodule M) : Submodule N where
  carrier n := (K.carrier n).map (φ.toFun n)
  map_mem {_ _} f {_} hy := by
    obtain ⟨x, hx, rfl⟩ := _root_.Submodule.mem_map.mp hy
    exact _root_.Submodule.mem_map.mpr ⟨M.map f x, K.map_mem f hx, φ.naturality f x⟩
@[simp, grind =] lemma map_carrier (φ : Hom M N) (K : Submodule M) (n : ℕ) :
    (K.map φ).carrier n = (K.carrier n).map (φ.toFun n) := rfl
/-- Preimage (comap) of an $\mathrm{OI}$-submodule along a morphism. -/
@[expose] def comap (φ : Hom M N) (L : Submodule N) : Submodule M where
  carrier n := (L.carrier n).comap (φ.toFun n)
  map_mem {_ _} f {_} hx := by
    rw [_root_.Submodule.mem_comap] at hx ⊢; rw [φ.naturality]; exact L.map_mem f hx
@[simp, grind =] lemma comap_carrier (φ : Hom M N) (L : Submodule N) (n : ℕ) :
    (L.comap φ).carrier n = (L.carrier n).comap (φ.toFun n) := rfl
lemma gc_map_comap (φ : Hom M N) : GaloisConnection (map φ) (comap φ) := fun _ _ ↦
  forall_congr' fun _ ↦ _root_.Submodule.map_le_iff_le_comap
lemma map_span (φ : Hom M N) (S : Set (Σ n, M.obj n)) :
    (span M S).map φ = span N ((fun p ↦ ⟨p.1, φ.toFun p.1 p.2⟩) '' S) := by
  refine le_antisymm ((gc_map_comap φ _ _).mpr (span_le.mpr fun p hp ↦
      subset_span _ ⟨p.1, φ.toFun p.1 p.2⟩ ⟨p, hp, rfl⟩))
    (span_le.mpr ?_)
  rintro _ ⟨p, hp, rfl⟩; exact _root_.Submodule.mem_map_of_mem (subset_span S p hp)

end Submodule

namespace Hom
variable {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}

/-- Kernel $\mathrm{OI}$-submodule of a morphism. -/
@[expose] def ker (φ : Hom M N) : Submodule M := (⊥ : Submodule N).comap φ
@[simp, grind =] lemma ker_carrier (φ : Hom M N) (n : ℕ) :
    φ.ker.carrier n = LinearMap.ker (φ.toFun n) := rfl
/-- Range $\mathrm{OI}$-submodule of a morphism. -/
@[expose] def range (φ : Hom M N) : Submodule N := (⊤ : Submodule M).map φ
@[simp, grind =] lemma range_carrier (φ : Hom M N) (n : ℕ) :
    φ.range.carrier n = LinearMap.range (φ.toFun n) := _root_.Submodule.map_top (φ.toFun n)

end Hom

namespace Submodule
variable {M : Mod.{u, v, w} A} {N : Mod.{u, v, w₁} A}

/-- Finite generation predicate for an $\mathrm{OI}$-submodule $K \le M$. -/
def FG (K : Submodule M) : Prop :=
  ∃ S : Finset (Σ n, M.obj n), span M (S : Set (Σ n, M.obj n)) = K
lemma fg_def (K : Submodule M) :
    K.FG ↔ ∃ S : Finset (Σ n, M.obj n), span M (S : Set (Σ n, M.obj n)) = K := Iff.rfl
lemma fg_bot : (⊥ : Submodule M).FG := ⟨∅, by simp⟩
lemma fg_singleton (p : Σ n, M.obj n) : (span M {p}).FG := ⟨{p}, by rw [Finset.coe_singleton]⟩
lemma FG.sup {K L : Submodule M} (hK : K.FG) (hL : L.FG) : (K ⊔ L).FG := by
  classical
  obtain ⟨S, rfl⟩ := hK; obtain ⟨T, rfl⟩ := hL
  exact ⟨S ∪ T, by rw [Finset.coe_union, span_union]⟩
lemma FG.map (φ : Hom M N) {K : Submodule M} (hK : K.FG) : (K.map φ).FG := by
  classical
  obtain ⟨S, rfl⟩ := hK
  exact ⟨S.image fun p ↦ ⟨p.1, φ.toFun p.1 p.2⟩, by rw [Finset.coe_image, map_span]⟩
end Submodule
end Submodule

/-! ### Finite Generation, Noetherianity, and ACC Equivalences -/

section Noetherian
variable {R : Type u} [CommRing R] {A : OIAlgebra.{u, v} R}

/-- An $\mathrm{OI}$-module $M$ over $A$ is finitely generated if it is spanned over $A$ by
finitely many elements across all degrees. -/
def IsFinitelyGenerated (M : Mod.{u, v, w} A) : Prop :=
  ∃ S : Finset (Σ n, M.obj n), Submodule.span M (S : Set (Σ n, M.obj n)) = ⊤
lemma isFinitelyGenerated_def (M : Mod.{u, v, w} A) :
    M.IsFinitelyGenerated ↔
      ∃ S : Finset (Σ n, M.obj n), Submodule.span M (S : Set (Σ n, M.obj n)) = ⊤ := Iff.rfl
lemma Submodule.fg_top_iff (M : Mod.{u, v, w} A) :
    (⊤ : Submodule M).FG ↔ M.IsFinitelyGenerated := Iff.rfl

/-- An $\mathrm{OI}$-submodule $K \le M$ is finitely generated in $M$ iff `K.toMod` is finitely
generated as an $\mathrm{OI}$-module. -/
theorem Submodule.fg_iff_toMod_isFinitelyGenerated {M : Mod.{u, v, w} A} (K : Submodule M) :
    K.FG ↔ K.toMod.IsFinitelyGenerated := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · have hmem : ∀ p : S, p.1.2 ∈ K.carrier p.1.1 := fun p ↦ by
      rw [← hS]; exact Submodule.subset_span (S : Set _) p.1 p.2
    let T : Finset (Σ n, K.toMod.obj n) :=
      Finset.univ.image fun p : S ↦ ⟨p.1.1, (⟨p.1.2, hmem p⟩ : K.toMod.obj p.1.1)⟩
    have hmap : (Submodule.span K.toMod (T : Set (Σ n, K.toMod.obj n))).map K.subtype = K := by
      rw [Submodule.map_span]
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨q, hqT, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hqT
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := hqT
        exact hmem ⟨p, hp⟩
      · calc
          K = Submodule.span M (S : Set (Σ n, M.obj n)) := hS.symm
          _ ≤ Submodule.span M ((fun p ↦ ⟨p.1, K.subtype.toFun p.1 p.2⟩) ''
              (T : Set (Σ n, K.toMod.obj n))) := by
            rw [Submodule.span_le]
            intro p hp
            refine Submodule.subset_span _ p
              ⟨⟨p.1, (⟨p.2, hmem ⟨p, hp⟩⟩ : K.toMod.obj p.1)⟩, ?_, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨T, le_antisymm le_top fun n x _ ↦ ?_⟩
    have hx : x.1 ∈ ((Submodule.span K.toMod (T : Set _)).map K.subtype).carrier n := by
      rw [hmap]; exact x.2
    obtain ⟨y, hy, hyx⟩ := _root_.Submodule.mem_map.mp hx
    rwa [← K.subtype_injective n hyx]
  · refine ⟨S.image fun p ↦ ⟨p.1, (p.2 : K.carrier p.1).1⟩, ?_⟩
    have hmap := congrArg (Submodule.map K.subtype) hS
    rw [Submodule.map_span, ← Finset.coe_image] at hmap
    refine hmap.trans (Submodule.ext (funext fun n ↦ _root_.Submodule.ext fun x ↦ ?_))
    rw [Submodule.map_carrier, Submodule.top_carrier, _root_.Submodule.mem_map]
    exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, _root_.Submodule.mem_top, rfl⟩⟩

/-- Finite-sum characterization of finite generation of an $\mathrm{OI}$-module. -/
theorem isFinitelyGenerated_iff_exists_fin_sum (M : Mod.{u, v, w} A) :
    M.IsFinitelyGenerated ↔
      ∃ S : Finset (Σ n, M.obj n), ∀ n (x : M.obj n),
        ∃ (k : ℕ) (a : Fin k → A.obj n) (p : Fin k → Σ m, M.obj m)
          (f : ∀ i : Fin k, Fin (p i).1 ↪o Fin n),
          (∀ i, p i ∈ S) ∧ x = ∑ i : Fin k, a i • M.map (f i) (p i).2 := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, fun n x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, le_antisymm le_top fun n x _ ↦ ?_⟩⟩
  · have hx : x ∈ (Submodule.span M (S : Set (Σ n, M.obj n))).carrier n := by rw [hS]; trivial
    rw [Submodule.span_carrier] at hx
    obtain ⟨c, hc, rfl⟩ := _root_.Submodule.mem_span_set.mp hx
    let e := c.support.equivFin
    choose p hp f hf using fun i : Fin c.support.card ↦ hc (e.symm i).2
    refine ⟨c.support.card, fun i ↦ c (e.symm i).1, p, f, hp, ?_⟩
    change ∑ y ∈ c.support, c y • y = _
    rw [← Finset.sum_attach c.support (fun y ↦ c y • y)]
    exact Finset.sum_bij (fun y _ ↦ e y) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i _ ↦ ⟨e.symm i, Finset.mem_attach _ _, e.apply_symm_apply i⟩)
      (fun y _ ↦ by simp [e.symm_apply_apply, hf (e y)])
  · obtain ⟨_, a, p, f, hp, rfl⟩ := hS n x
    exact _root_.Submodule.sum_mem _ fun i _ ↦
      _root_.Submodule.smul_mem _ (a i) (_root_.Submodule.subset_span ⟨p i, hp i, f i, rfl⟩)

/-- Surjective morphisms of $\mathrm{OI}$-modules preserve finite generation. -/
theorem isFinitelyGenerated_of_surjective {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
    (φ : Hom M N) (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hM : M.IsFinitelyGenerated) : N.IsFinitelyGenerated := by
  classical
  obtain ⟨S, hS⟩ := hM
  refine ⟨S.image fun p ↦ ⟨p.1, φ.toFun p.1 p.2⟩, le_antisymm le_top fun n y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ n y
  have hx : x ∈ (Submodule.span M (S : Set (Σ n, M.obj n))).carrier n := by rw [hS]; trivial
  have himg : φ.toFun n x ∈ ((Submodule.span M (S : Set (Σ n, M.obj n))).map φ).carrier n :=
    _root_.Submodule.mem_map_of_mem hx
  rwa [Submodule.map_span, ← Finset.coe_image] at himg

/-- An $\mathrm{OI}$-module $M$ over $A$ is Noetherian if every $\mathrm{OI}$-submodule of $M$
is finitely generated. -/
def IsNoetherian (M : Mod.{u, v, w} A) : Prop := ∀ K : Submodule M, K.FG
lemma isNoetherian_def (M : Mod.{u, v, w} A) : M.IsNoetherian ↔ ∀ K : Submodule M, K.FG := Iff.rfl
theorem isNoetherian_iff_forall_toMod_isFinitelyGenerated (M : Mod.{u, v, w} A) :
    M.IsNoetherian ↔ ∀ K : Submodule M, K.toMod.IsFinitelyGenerated :=
  forall_congr' fun K ↦ K.fg_iff_toMod_isFinitelyGenerated

/-- Equivalence between Noetherianity and well-foundedness of strict reverse inclusion on
$\mathrm{OI}$-submodules. -/
theorem isNoetherian_iff_wellFoundedGT (M : Mod.{u, v, w} A) :
    M.IsNoetherian ↔ WellFoundedGT (Submodule M) := by
  classical
  refine ⟨fun h ↦ wellFoundedGT_iff_monotone_chain_condition.mpr fun f ↦ ?_, fun h K ↦ ?_⟩
  · obtain ⟨S, hS⟩ := h (⨆ n, f n)
    have hex : ∀ p ∈ S, ∃ n, p.2 ∈ (f n).carrier p.1 := fun p hp ↦ by
      have hpSup : p.2 ∈ (⨆ n, f n).carrier p.1 := by
        rw [← hS]; exact Submodule.subset_span (S : Set _) p hp
      rw [Submodule.iSup_carrier] at hpSup
      exact (_root_.Submodule.mem_iSup_of_directed (fun n ↦ (f n).carrier p.1)
        (Monotone.directed_le fun _ _ hle ↦ f.monotone hle p.1)).mp hpSup
    choose n hn using hex
    let N : ℕ := S.attach.sup fun p ↦ n p.1 p.2
    refine ⟨N, fun k hk ↦ le_antisymm (f.monotone hk) ?_⟩
    refine (le_iSup f k).trans ?_
    rw [← hS, Submodule.span_le]
    intro p hp
    exact f.monotone (Finset.le_sup (f := fun q : S ↦ n q.1 q.2)
      (Finset.mem_attach S ⟨p, hp⟩)) p.1 (hn p hp)
  · let 𝒮 : Set (Submodule M) := {L : Submodule M | L.FG ∧ L ≤ K}
    have h𝒮 : 𝒮.Nonempty := ⟨⊥, Submodule.fg_bot, bot_le⟩
    obtain ⟨L₀, ⟨hL₀fg, hL₀K⟩, hmax⟩ := h.has_min 𝒮 h𝒮
    by_contra hnot
    have hlt : L₀ < K := lt_of_le_of_ne hL₀K fun heq ↦ hnot (heq ▸ hL₀fg)
    have hnotle := hlt.not_ge
    rw [Submodule.le_iff_carrier_le] at hnotle
    push Not at hnotle
    obtain ⟨n, hn⟩ := hnotle
    obtain ⟨x, hxK, hxL₀⟩ := IsConcreteLE.not_le_iff_exists.mp hn
    let L₁ : Submodule M := L₀ ⊔ Submodule.span M {⟨n, x⟩}
    have hL₁_fg : L₁.FG := hL₀fg.sup (Submodule.fg_singleton ⟨n, x⟩)
    have hL₁_K : L₁ ≤ K := sup_le hL₀K (Submodule.span_le.mpr fun p hp ↦ by
      rw [Set.mem_singleton_iff.mp hp]; exact hxK)
    have hne : L₀ ≠ L₁ := fun heq ↦ by
      have hxL₁ : x ∈ L₁.carrier n :=
        (le_sup_right : Submodule.span M {⟨n, x⟩} ≤ L₁) n (Submodule.mem_span_singleton n x)
      rw [← heq] at hxL₁
      exact hxL₀ hxL₁
    exact hmax L₁ ⟨hL₁_fg, hL₁_K⟩ (lt_of_le_of_ne le_sup_left hne)

/-- Ascending chain condition (ACC) characterization of Noetherianity of an
$\mathrm{OI}$-module. -/
theorem isNoetherian_iff_monotone_stabilizes (M : Mod.{u, v, w} A) :
    M.IsNoetherian ↔ ∀ f : ℕ →o Submodule M, ∃ N, ∀ n, N ≤ n → f n = f N := by
  rw [isNoetherian_iff_wellFoundedGT, wellFoundedGT_iff_monotone_chain_condition]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ eq_comm

/-- Noetherianity holds iff there is no strictly ascending sequence of
$\mathrm{OI}$-submodules. -/
theorem isNoetherian_iff_not_exists_strictMono (M : Mod.{u, v, w} A) :
    M.IsNoetherian ↔ ¬ ∃ f : ℕ → Submodule M, StrictMono f := by
  rw [isNoetherian_iff_wellFoundedGT, WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun ⟨hempty⟩ ⟨f, hf⟩ ↦ ?_, fun hno ↦ ⟨fun f ↦ hno ?_⟩⟩
  · exact hempty ⟨⟨fun n ↦ OrderDual.toDual (f n), OrderDual.toDual.injective.comp hf.injective⟩,
      fun {a b} ↦ by change f b < f a ↔ b < a; exact hf.lt_iff_lt⟩
  · exact ⟨fun n ↦ OrderDual.ofDual (f n), fun a b hab ↦ f.map_rel_iff.mpr hab⟩

section Closure
variable {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}

/-- Surjective morphisms of $\mathrm{OI}$-modules preserve Noetherianity. -/
theorem isNoetherian_of_surjective (φ : Hom M N) (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hM : M.IsNoetherian) : N.IsNoetherian := fun L ↦ by
  have hmap : (L.comap φ).map φ = L := Submodule.ext (funext fun n ↦
    _root_.Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr (hφ n)]; exact le_top))
  exact hmap ▸ (hM (L.comap φ)).map φ

/-- An $\mathrm{OI}$-module is Noetherian iff both `K.toMod` and `K.quotient` are Noetherian. -/
theorem isNoetherian_iff_submodule_quotient {M : Mod.{u, v, w} A} (K : Submodule M) :
    M.IsNoetherian ↔ K.toMod.IsNoetherian ∧ K.quotient.IsNoetherian := by
  let gci : GaloisCoinsertion (Submodule.map K.subtype) (Submodule.comap K.subtype) :=
    { choice := fun L _ ↦ L.comap K.subtype
      gc := Submodule.gc_map_comap K.subtype
      u_l_le := fun L n ↦ (_root_.Submodule.gciMapComap (K.subtype_injective n)).u_l_le
        (L.carrier n)
      choice_eq := fun _ _ ↦ rfl }
  refine ⟨fun hM ↦ ⟨?_, isNoetherian_of_surjective K.mkQ K.mkQ_surjective hM⟩, fun ⟨hK, hQ⟩ ↦ ?_⟩
  · rw [isNoetherian_iff_wellFoundedGT] at hM ⊢
    let emb := OrderEmbedding.ofMapLEIff (Submodule.map K.subtype) fun _ _ ↦ gci.l_le_l_iff
    exact emb.dual.wellFoundedLT
  · rw [isNoetherian_iff_wellFoundedGT] at hK hQ ⊢
    refine wellFounded_gt_exact_sequence K (Submodule.map K.subtype) (Submodule.comap K.subtype)
      (Submodule.comap K.mkQ) (Submodule.map K.mkQ) gci
      { choice := fun L _ ↦ L.map K.mkQ
        gc := Submodule.gc_map_comap K.mkQ
        le_l_u := fun L n ↦ (_root_.Submodule.giMapComap (K.mkQ_surjective n)).le_l_u
          (L.carrier n)
        choice_eq := fun _ _ ↦ rfl }
      (fun L ↦ Submodule.ext (funext fun n ↦
        (_root_.Submodule.map_comap_subtype (K.carrier n) (L.carrier n)).trans
          (inf_comm (K.carrier n) (L.carrier n))))
      (fun L ↦ Submodule.ext (funext fun n ↦
        (_root_.Submodule.comap_map_mkQ (K.carrier n) (L.carrier n)).trans
          (sup_comm (K.carrier n) (L.carrier n))))

lemma isNoetherian_submodule {M : Mod.{u, v, w} A} (K : Submodule M) (hM : M.IsNoetherian) :
    K.toMod.IsNoetherian := ((isNoetherian_iff_submodule_quotient K).mp hM).1
lemma isNoetherian_quotient {M : Mod.{u, v, w} A} (K : Submodule M) (hM : M.IsNoetherian) :
    K.quotient.IsNoetherian := ((isNoetherian_iff_submodule_quotient K).mp hM).2
/-- Isomorphisms of $\mathrm{OI}$-modules preserve and reflect Noetherianity. -/
theorem isNoetherian_of_iso (e : Iso M N) (hM : M.IsNoetherian) : N.IsNoetherian :=
  isNoetherian_of_surjective e.toHom (fun n ↦ (e.objEquiv n).surjective) hM
lemma Iso.isNoetherian_iff (e : Iso M N) : M.IsNoetherian ↔ N.IsNoetherian :=
  ⟨isNoetherian_of_iso e, isNoetherian_of_iso e.symm⟩

/-- Injective morphisms reflect Noetherianity of $\mathrm{OI}$-modules. -/
theorem isNoetherian_of_injective (φ : Hom M N) (hφ : ∀ n, Function.Injective (φ.toFun n))
    (hN : N.IsNoetherian) : M.IsNoetherian := by
  let e : Iso M φ.range.toMod :=
    { objEquiv n := (LinearEquiv.ofInjective (φ.toFun n) (hφ n)).trans
        (LinearEquiv.ofEq _ _ (φ.range_carrier n).symm)
      naturality f x := Subtype.ext (φ.naturality f x) }
  exact e.isNoetherian_iff.mpr (isNoetherian_submodule φ.range hN)

/-- Exactness preservation: if `φ.range = ψ.ker` and outer modules are Noetherian, the middle
module is Noetherian. -/
theorem isNoetherian_of_range_eq_ker {P : Mod.{u, v, z} A} (φ : Hom M N) (ψ : Hom N P)
    (h : φ.range = ψ.ker) (hM : M.IsNoetherian) (hP : P.IsNoetherian) : N.IsNoetherian := by
  refine (isNoetherian_iff_submodule_quotient φ.range).mpr ⟨?_, ?_⟩
  · refine isNoetherian_of_surjective
      ⟨fun n ↦ (φ.toFun n).codRestrict (φ.range.carrier n) fun x ↦
          (φ.range_carrier n).symm ▸ ⟨x, rfl⟩,
        fun f x ↦ Subtype.ext (φ.naturality f x)⟩
      (fun n y ↦ by
        obtain ⟨x, _, hx⟩ := _root_.Submodule.mem_map.mp y.2
        exact ⟨x, Subtype.ext hx⟩) hM
  · let qψ : Hom φ.range.quotient P :=
      { toFun n := (φ.range.carrier n).liftQ (ψ.toFun n) (by
          change φ.range.carrier n ≤ ψ.ker.carrier n; rw [h])
        naturality f := Quotient.ind fun x ↦ ψ.naturality f x }
    refine isNoetherian_of_injective qψ (fun n ↦ ?_) hP
    rw [← LinearMap.ker_eq_bot]
    exact _root_.Submodule.ker_liftQ_eq_bot _ _ _ (by
      change ψ.ker.carrier n ≤ φ.range.carrier n; rw [h])
end Closure
end Noetherian

/-! ### Regular, Restricted, Product, Direct Sum, and Free $\mathrm{OI}$-Modules -/

section Constructions
variable {R : Type u} [CommRing R]

section OfSelfAndHom
variable (A : OIAlgebra.{u, v} R)

/-- An $\mathrm{OI}$-algebra $A$ viewed as a regular $\mathrm{OI}$-module over itself. -/
@[expose] def ofSelf : Mod.{u, v, v} A where
  obj := A.obj
  instAddCommGroup n := (A.instCommRing n).toAddCommGroup
  instModule _ := Semiring.toModule
  map f := (A.map f).toAddMonoidHom
  map_smul f a x := map_mul (A.map f) a x
  map_id n := by ext x; exact A.map_id_apply n x
  map_comp g f := by ext x; exact A.map_comp_apply g f x
@[grind =] lemma ofSelf_obj (n : ℕ) : (ofSelf A).obj n = A.obj n := rfl
@[simp, grind =] lemma ofSelf_map {m n : ℕ} (f : Fin m ↪o Fin n) (x : A.obj m) :
    (ofSelf A).map f x = A.map f x := rfl

/-- Scalar restriction along an $\mathrm{OI}$-algebra morphism $\varphi : A \to B$. -/
@[expose] def ofHom {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R} (φ : OIAlgebra.Hom A B)
    (M : Mod.{u, w, z} B) : Mod.{u, v, z} A where
  obj := M.obj
  instAddCommGroup := M.instAddCommGroup
  instModule n := Module.compHom (M.obj n) (φ.toFun n).toRingHom
  map f := M.map f
  map_smul f a x := by
    change M.map f (φ.toFun _ a • x) = φ.toFun _ (A.map f a) • M.map f x
    rw [M.map_smul, φ.naturality]
  map_id := M.map_id
  map_comp := M.map_comp
@[grind =] lemma ofHom_obj {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
    (φ : OIAlgebra.Hom A B) (M : Mod.{u, w, z} B) (n : ℕ) : (ofHom φ M).obj n = M.obj n := rfl
@[simp, grind =] lemma ofHom_map {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
    (φ : OIAlgebra.Hom A B) (M : Mod.{u, w, z} B) {m n : ℕ} (f : Fin m ↪o Fin n) (x : M.obj m) :
    (ofHom φ M).map f x = M.map f x := rfl

private def ofHomOrderIso {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
    (e : OIAlgebra.Iso A B) (M : Mod.{u, w, z} B) :
    Submodule (ofHom e.toHom M) ≃o Submodule M where
  toFun K :=
    { carrier n :=
        { toAddSubmonoid := (K.carrier n).toAddSubmonoid
          smul_mem' b x hx := by
            obtain ⟨a, rfl⟩ := (e.objEquiv n).surjective b
            change e.toHom.toFun n a • x ∈ K.carrier n
            exact (K.carrier n).smul_mem a (show x ∈ K.carrier n from hx) }
      map_mem := fun {_ _} g {x} hx ↦ K.map_mem g (show x ∈ K.carrier _ from hx) }
  invFun L :=
    { carrier n :=
        { toAddSubmonoid := (L.carrier n).toAddSubmonoid
          smul_mem' a (x : M.obj n) hx := (L.carrier n).smul_mem (e.objEquiv n a)
            (show x ∈ L.carrier n from hx) }
      map_mem := fun {_ _} g {x} hx ↦ L.map_mem g (show x ∈ L.carrier _ from hx) }
  left_inv K := Submodule.ext (funext fun _ ↦ by ext; rfl)
  right_inv L := Submodule.ext (funext fun _ ↦ by ext; rfl)
  map_rel_iff' := Iff.rfl

/-- Along an $\mathrm{OI}$-algebra isomorphism `e : Iso A B`, a $B$-module is finitely generated iff
its restriction to $A$ is finitely generated. -/
theorem isFinitelyGenerated_ofHom_iff_of_iso {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
    (e : OIAlgebra.Iso A B) (M : Mod.{u, w, z} B) :
    (ofHom e.toHom M).IsFinitelyGenerated ↔ M.IsFinitelyGenerated := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    let S' : Finset (Σ n, M.obj n) := S.image fun p ↦ ⟨p.1, p.2⟩
    refine ⟨S', le_antisymm le_top ?_⟩
    have hle : ofHomOrderIso e M (Submodule.span (ofHom e.toHom M) (S : Set _)) ≤
        Submodule.span M (S' : Set _) := by
      have h1 : Submodule.span (ofHom e.toHom M) (S : Set _) ≤
          (ofHomOrderIso e M).symm (Submodule.span M (S' : Set _)) := by
        rw [Submodule.span_le]
        intro p hp
        exact Submodule.subset_span (S' : Set (Σ n, M.obj n)) ⟨p.1, p.2⟩ (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)))
      calc
        ofHomOrderIso e M (Submodule.span (ofHom e.toHom M) (S : Set _))
            ≤ ofHomOrderIso e M ((ofHomOrderIso e M).symm (Submodule.span M (S' : Set _))) :=
          (ofHomOrderIso e M).monotone h1
        _ = Submodule.span M (S' : Set _) := (ofHomOrderIso e M).apply_symm_apply _
    rw [hS] at hle
    exact le_trans (Submodule.ext (funext fun _ ↦ _root_.Submodule.ext fun _ ↦
      by simp [ofHomOrderIso])).le hle
  · rintro ⟨T, hT⟩
    let T' : Finset (Σ n, (ofHom e.toHom M).obj n) := T.image fun p ↦ ⟨p.1, p.2⟩
    refine ⟨T', le_antisymm le_top ?_⟩
    have hle : (ofHomOrderIso e M).symm (Submodule.span M (T : Set _)) ≤
        Submodule.span (ofHom e.toHom M) (T' : Set _) := by
      have h1 : Submodule.span M (T : Set _) ≤
          ofHomOrderIso e M (Submodule.span (ofHom e.toHom M) (T' : Set _)) := by
        rw [Submodule.span_le]
        intro p hp
        exact Submodule.subset_span (T' : Set (Σ n, (ofHom e.toHom M).obj n)) ⟨p.1, p.2⟩
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)))
      calc
        (ofHomOrderIso e M).symm (Submodule.span M (T : Set _))
            ≤ (ofHomOrderIso e M).symm
              (ofHomOrderIso e M (Submodule.span (ofHom e.toHom M) (T' : Set _))) :=
          (ofHomOrderIso e M).symm.monotone h1
        _ = Submodule.span (ofHom e.toHom M) (T' : Set _) :=
          (ofHomOrderIso e M).symm_apply_apply _
    rw [hT] at hle
    exact le_trans (Submodule.ext (funext fun _ ↦ _root_.Submodule.ext fun _ ↦
      by simp [ofHomOrderIso])).le hle

/-- Along an $\mathrm{OI}$-algebra isomorphism `e : Iso A B`, a $B$-module is Noetherian iff its
restriction to $A$ is Noetherian. -/
theorem isNoetherian_ofHom_iff_of_iso {A : OIAlgebra.{u, v} R} {B : OIAlgebra.{u, w} R}
    (e : OIAlgebra.Iso A B) (M : Mod.{u, w, z} B) :
    (ofHom e.toHom M).IsNoetherian ↔ M.IsNoetherian := by
  rw [isNoetherian_iff_wellFoundedGT, isNoetherian_iff_wellFoundedGT]
  exact ⟨fun _ ↦ (ofHomOrderIso e M).symm.dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (ofHomOrderIso e M).dual.toOrderEmbedding.wellFoundedLT⟩
end OfSelfAndHom

section ProdPiDirectSum
variable {A : OIAlgebra.{u, v} R}

/-- Binary product (direct sum) $M \times N$ of two $\mathrm{OI}$-modules over $A$. -/
@[expose] def prod (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) : Mod.{u, v, max w₁ w₂} A where
  obj n := M.obj n × N.obj n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f := AddMonoidHom.prodMap (M.map f) (N.map f)
  map_smul f a p := Prod.ext (M.map_smul f a p.1) (N.map_smul f a p.2)
  map_id n := AddMonoidHom.ext fun p ↦ Prod.ext (M.map_id_apply n p.1) (N.map_id_apply n p.2)
  map_comp g f := AddMonoidHom.ext fun p ↦
    Prod.ext (M.map_comp_apply g f p.1) (N.map_comp_apply g f p.2)
@[grind =] lemma prod_obj (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) (n : ℕ) :
    (M.prod N).obj n = (M.obj n × N.obj n) := rfl
@[simp, grind =] lemma prod_map (M : Mod.{u, v, w₁} A) (N : Mod.{u, v, w₂} A) {m n : ℕ}
    (f : Fin m ↪o Fin n) (p : M.obj m × N.obj m) :
    (M.prod N).map f p = (M.map f p.1, N.map f p.2) := rfl

/-- Binary products preserve Noetherianity of $\mathrm{OI}$-modules. -/
theorem isNoetherian_prod {M : Mod.{u, v, w₁} A} {N : Mod.{u, v, w₂} A}
    (hM : M.IsNoetherian) (hN : N.IsNoetherian) : (M.prod N).IsNoetherian := by
  let inlHom : Hom M (M.prod N) := ⟨fun n ↦ LinearMap.inl (A.obj n) (M.obj n) (N.obj n),
    fun f x ↦ Prod.ext rfl (map_zero (N.map f)).symm⟩
  let sndHom : Hom (M.prod N) N := ⟨fun n ↦ LinearMap.snd (A.obj n) (M.obj n) (N.obj n),
    fun _ _ ↦ rfl⟩
  refine isNoetherian_of_range_eq_ker inlHom sndHom ?_ hM hN
  ext n p
  rw [Hom.range_carrier, Hom.ker_carrier]
  exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, LinearMap.mem_ker]; rfl,
    fun hp ↦ ⟨p.1, Prod.ext rfl (LinearMap.mem_ker.mp hp).symm⟩⟩

/-- Indexed product $\prod_{i \in \iota} F_i$ of a family of $\mathrm{OI}$-modules over $A$. -/
@[expose] def pi {ι : Type z} (F : ι → Mod.{u, v, w} A) : Mod.{u, v, max z w} A where
  obj n := ∀ i, (F i).obj n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f :=
    { toFun x i := (F i).map f (x i)
      map_zero' := funext fun i ↦ map_zero ((F i).map f)
      map_add' x y := funext fun i ↦ map_add ((F i).map f) (x i) (y i) }
  map_smul f a x := funext fun i ↦ (F i).map_smul f a (x i)
  map_id n := AddMonoidHom.ext fun x ↦ funext fun i ↦ (F i).map_id_apply n (x i)
  map_comp g f := AddMonoidHom.ext fun x ↦ funext fun i ↦ (F i).map_comp_apply g f (x i)
@[grind =] lemma pi_obj {ι : Type z} (F : ι → Mod.{u, v, w} A) (n : ℕ) :
    (pi F).obj n = ∀ i, (F i).obj n := rfl
@[simp, grind =] lemma pi_map_apply {ι : Type z} (F : ι → Mod.{u, v, w} A) {m n : ℕ}
    (f : Fin m ↪o Fin n) (x : (pi F).obj m) (i : ι) :
    (pi F).map f x i = (F i).map f (x i) := rfl

private lemma isNoetherian_pi_fin (n : ℕ) (F : Fin n → Mod.{u, v, w} A)
    (hF : ∀ i, (F i).IsNoetherian) : (pi F).IsNoetherian := by
  induction n with
  | zero =>
    intro K
    refine ⟨∅, Submodule.ext (funext fun k ↦ _root_.Submodule.ext fun x ↦ ?_)⟩
    have hx : (x : ∀ i : Fin 0, (F i).obj k) = 0 := funext fun i ↦ Fin.elim0 i
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.bot_carrier, hx,
      _root_.Submodule.mem_bot]
    exact ⟨fun _ ↦ K.carrier k |>.zero_mem, fun _ ↦ rfl⟩
  | succ m ih =>
    let iso : Iso (pi F) (prod (F 0) (pi (F ∘ Fin.succ))) :=
      { objEquiv k :=
          { toFun x := (x 0, fun i ↦ x i.succ)
            invFun p := Fin.cases p.1 p.2
            left_inv x := funext (Fin.cases rfl fun _ ↦ rfl)
            right_inv _ := Prod.ext rfl rfl
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        naturality _ _ := rfl }
    exact iso.isNoetherian_iff.mpr (isNoetherian_prod (hF 0) (ih (F ∘ Fin.succ) fun _ ↦ hF _))

/-- Finite products of Noetherian $\mathrm{OI}$-modules are Noetherian. -/
theorem isNoetherian_pi {ι : Type z} [Finite ι] {F : ι → Mod.{u, v, w} A}
    (hF : ∀ i, (F i).IsNoetherian) : (pi F).IsNoetherian := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := hfin.equivFin
  let iso : Iso (pi F) (pi (F ∘ e.symm)) :=
    { objEquiv n := (LinearEquiv.piCongrLeft (A.obj n) (fun i ↦ (F i).obj n) e.symm).symm
      naturality _ _ := funext fun _ ↦ rfl }
  exact iso.isNoetherian_iff.mpr (isNoetherian_pi_fin _ _ fun _ ↦ hF _)

/-- Indexed direct sum $\bigoplus_{i \in \iota} F_i$ of a family of $\mathrm{OI}$-modules
over $A$. -/
@[expose] def directSum {ι : Type z} (F : ι → Mod.{u, v, w} A) : Mod.{u, v, max z w} A where
  obj n := ⨁ i, (F i).obj n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f := DFinsupp.mapRange.addMonoidHom fun i ↦ (F i).map f
  map_smul f a x := DFinsupp.ext fun i ↦ (F i).map_smul f a (x i)
  map_id n := AddMonoidHom.ext fun x ↦ DFinsupp.ext fun i ↦ (F i).map_id_apply n (x i)
  map_comp g f := AddMonoidHom.ext fun x ↦ DFinsupp.ext fun i ↦ (F i).map_comp_apply g f (x i)
@[simp, grind =] lemma directSum_obj {ι : Type z} (F : ι → Mod.{u, v, w} A) (n : ℕ) :
    (directSum F).obj n = ⨁ i, (F i).obj n := rfl
lemma directSum_map_def {ι : Type z} (F : ι → Mod.{u, v, w} A) {m n : ℕ} (f : Fin m ↪o Fin n) :
    (directSum F).map f = DFinsupp.mapRange.addMonoidHom fun i ↦ (F i).map f := rfl

/-- Canonical isomorphism between finite direct sums and products of $\mathrm{OI}$-modules. -/
noncomputable def directSumIsoPi {ι : Type z} [Finite ι] (F : ι → Mod.{u, v, w} A) :
    Iso (directSum F) (pi F) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact
    { objEquiv n :=
        { toFun (x : ⨁ i, (F i).obj n) (i : ι) := x i
          invFun (x : ∀ i, (F i).obj n) := DFinsupp.equivFunOnFintype.symm x
          left_inv (x : ⨁ i, (F i).obj n) := DFinsupp.equivFunOnFintype.symm_apply_apply x
          right_inv (x : ∀ i, (F i).obj n) := funext fun i ↦
            congrFun (DFinsupp.equivFunOnFintype.apply_symm_apply x) i
          map_add' (x y : ⨁ i, (F i).obj n) := funext fun i ↦ by
            change (x + y) i = x i + y i; simp
          map_smul' a (x : ⨁ i, (F i).obj n) := funext fun i ↦ by
            change (a • x) i = a • x i; exact DFinsupp.smul_apply a x i }
      naturality _ (x : ⨁ i, (F i).obj _) := funext fun _ ↦ rfl }

/-- Finite direct sums of Noetherian $\mathrm{OI}$-modules are Noetherian. -/
theorem isNoetherian_directSum {ι : Type z} [Finite ι] {F : ι → Mod.{u, v, w} A}
    (hF : ∀ i, (F i).IsNoetherian) : (directSum F).IsNoetherian :=
  (directSumIsoPi F).isNoetherian_iff.mpr (isNoetherian_pi hF)

private lemma directSum_map_apply_eq {ι : Type z} (F : ι → Mod.{u, v, w} A) {m n : ℕ}
    (f : Fin m ↪o Fin n) (x : ⨁ i, (F i).obj m) :
    (directSum F).map f x = DFinsupp.mapRange (fun i ↦ (F i).map f) (fun _ ↦ map_zero _) x :=
  rfl

private def directSumInl {ι : Type z} [DecidableEq ι] (F : ι → Mod.{u, v, w} A) (i : ι) :
    Hom (F i) (directSum F) where
  toFun n := DirectSum.lof (A.obj n) ι (fun j ↦ (F j).obj n) i
  naturality f x := by
    change DFinsupp.single i ((F i).map f x) =
      DFinsupp.mapRange (fun j ↦ (F j).map f) (fun _ ↦ map_zero _) (DFinsupp.single i x)
    exact (DFinsupp.mapRange_single (f := fun j ↦ (F j).map f)
      (hf := fun _ ↦ map_zero _) (i := i) (b := x)).symm

private def directSumToHom {ι : Type z} [DecidableEq ι] (F : ι → Mod.{u, v, w₁} A)
    (M : Mod.{u, v, w₂} A) (φ : ∀ i, Hom (F i) M) : Hom (directSum F) M where
  toFun n := DirectSum.toModule (A.obj n) ι (M.obj n) fun i ↦ (φ i).toFun n
  naturality {m n} f z := by
    let z' : ⨁ i, (F i).obj m := z
    change (DirectSum.toModule (A.obj n) ι (M.obj n) fun i ↦ (φ i).toFun n)
        ((directSum F).map f z') =
      M.map f ((DirectSum.toModule (A.obj m) ι (M.obj m) fun i ↦ (φ i).toFun m) z')
    rw [directSum_map_apply_eq]
    induction z' using DirectSum.induction_on with
    | zero => rw [DFinsupp.mapRange_zero, map_zero, map_zero, map_zero]
    | of i x =>
      change (DirectSum.toModule (A.obj n) ι (M.obj n) fun j ↦ (φ j).toFun n)
          (DFinsupp.mapRange (fun j ↦ (F j).map f) (fun j ↦ map_zero _) (DFinsupp.single i x)) =
        M.map f ((DirectSum.toModule (A.obj m) ι (M.obj m) fun j ↦ (φ j).toFun m)
          (DirectSum.lof (A.obj m) ι (fun j ↦ (F j).obj m) i x))
      rw [DFinsupp.mapRange_single]
      change (DirectSum.toModule (A.obj n) ι (M.obj n) fun j ↦ (φ j).toFun n)
          (DirectSum.lof (A.obj n) ι (fun j ↦ (F j).obj n) i ((F i).map f x)) = _
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof, (φ i).naturality]
    | add x y hx hy =>
      rw [DFinsupp.mapRange_add (hf' := fun j ↦ map_add ((F j).map f)), map_add, map_add,
        map_add, hx, hy]

/-- Finite direct sums of finitely generated $\mathrm{OI}$-modules are finitely generated. -/
theorem isFinitelyGenerated_directSum {ι : Type z} [Finite ι] {F : ι → Mod.{u, v, w} A}
    (hF : ∀ i, (F i).IsFinitelyGenerated) : (directSum F).IsFinitelyGenerated := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose S hS using hF
  let T : Finset (Σ n, (directSum F).obj n) :=
    Finset.univ.biUnion fun i : ι ↦ (S i).image fun p ↦ ⟨p.1, (directSumInl F i).toFun p.1 p.2⟩
  refine ⟨T, le_antisymm le_top fun n z _ ↦ ?_⟩
  have hle : ∀ i : ι, (⊤ : Submodule (F i)).map (directSumInl F i) ≤
      Submodule.span (directSum F) (T : Set _) := fun i ↦ by
    rw [← hS i, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)⟩)
  let K : _root_.Submodule (A.obj n) ((directSum F).obj n) :=
    (Submodule.span (directSum F) (T : Set _)).carrier n
  change z ∈ K
  let z' : ⨁ i, (F i).obj n := z
  change (z' : (directSum F).obj n) ∈ K
  induction z' using DirectSum.induction_on with
  | zero => exact K.zero_mem
  | of i x =>
    have hmem : (directSumInl F i).toFun n x ∈ K := hle i n ⟨x, _root_.Submodule.mem_top, rfl⟩
    exact hmem
  | add x y hx hy => exact K.add_mem hx hy
end ProdPiDirectSum

section Free
variable (A : OIAlgebra.{u, v} R)

/-- The free $\mathrm{OI}$-module over $A$ generated in degree $d$:
$\mathrm{free}_A(d)_n = (\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n) \to_0 A_n$. -/
@[expose] noncomputable def free (d : ℕ) : Mod.{u, v, v} A where
  obj n := (Fin d ↪o Fin n) →₀ A.obj n
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  map f := (Finsupp.mapDomain.addMonoidHom (fun g : Fin d ↪o Fin _ ↦ g.trans f)).comp
    (Finsupp.mapRange.addMonoidHom (A.map f).toAddMonoidHom)
  map_smul f a x := by
    classical
    refine Finsupp.induction x (by simp) fun g b y _ _ hy ↦ ?_
    simp only [smul_add, map_add, hy]
    congr 1
    simp only [AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.smul_single, smul_eq_mul,
      Finsupp.mapRange_single, Finsupp.mapDomain_single]
    exact congrArg (Finsupp.single (g.trans f)) (map_mul (A.map f) a b)
  map_id n := AddMonoidHom.ext fun x ↦ by
    classical
    refine Finsupp.induction x (by simp) fun g b y _ _ hy ↦ ?_
    simp only [map_add, hy]
    congr 1
    change Finsupp.mapDomain (fun h : Fin d ↪o Fin n ↦ h.trans (OrderEmbedding.id (Fin n)))
      (Finsupp.mapRange (A.map (OrderEmbedding.id (Fin n))) (map_zero _) (Finsupp.single g b)) = _
    simp [Finsupp.mapRange_single, Finsupp.mapDomain_single]
  map_comp g f := AddMonoidHom.ext fun x ↦ by
    classical
    refine Finsupp.induction x (by simp) fun h b y _ _ hy ↦ ?_
    simp only [map_add, hy]
    congr 1
    change Finsupp.mapDomain (fun e ↦ e.trans (f.trans g))
        (Finsupp.mapRange (A.map (f.trans g)) (map_zero _) (Finsupp.single h b)) =
      Finsupp.mapDomain (fun e ↦ e.trans g) (Finsupp.mapRange (A.map g) (map_zero _)
        (Finsupp.mapDomain (fun e ↦ e.trans f)
          (Finsupp.mapRange (A.map f) (map_zero _) (Finsupp.single h b))))
    simp [Finsupp.mapRange_single, Finsupp.mapDomain_single, RelEmbedding.trans_assoc]

@[grind =] lemma free_obj (d n : ℕ) : (free A d).obj n = ((Fin d ↪o Fin n) →₀ A.obj n) := rfl
@[simp, grind =] lemma free_map_single (d : ℕ) {m n : ℕ} (f : Fin m ↪o Fin n)
    (g : Fin d ↪o Fin m) (a : A.obj m) :
    (free A d).map f (Finsupp.single g a) = Finsupp.single (g.trans f) (A.map f a) := by
  classical
  change Finsupp.mapDomain (fun h : Fin d ↪o Fin m ↦ h.trans f)
    (Finsupp.mapRange (A.map f) (map_zero _) (Finsupp.single g a)) = _
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

private lemma free_map_apply_eq (d : ℕ) {m n : ℕ} (f : Fin m ↪o Fin n)
    (x : (Fin d ↪o Fin m) →₀ A.obj m) :
    (free A d).map f x = Finsupp.mapDomain (fun g : Fin d ↪o Fin m ↦ g.trans f)
      (Finsupp.mapRange (A.map f) (map_zero _) x) := rfl

/-- The canonical universal generator $e_d = \delta_{\mathrm{id}}$ of `free A d` in degree $d$. -/
@[expose] noncomputable def freeBasis (d : ℕ) : (free A d).obj d :=
  Finsupp.single (OrderEmbedding.id (Fin d)) (1 : A.obj d)
lemma freeBasis_def (d : ℕ) :
    freeBasis A d = Finsupp.single (OrderEmbedding.id (Fin d)) (1 : A.obj d) := rfl

/-- Universal property of `Mod.free A d`: $\mathrm{Hom}_A(\mathrm{free}_A(d), M) \simeq M_d$. -/
noncomputable def freeHomEquiv (d : ℕ) (M : Mod.{u, v, w} A) :
    Hom (free A d) M ≃ M.obj d where
  toFun φ := φ.toFun d (freeBasis A d)
  invFun x :=
    { toFun n := Finsupp.linearCombination (A.obj n) (fun g : Fin d ↪o Fin n ↦ M.map g x)
      naturality {m n} f z := by
        classical
        let z' : (Fin d ↪o Fin m) →₀ A.obj m := z
        change (Finsupp.linearCombination (A.obj n) (fun g : Fin d ↪o Fin n ↦ M.map g x))
            ((free A d).map f z') =
          M.map f ((Finsupp.linearCombination (A.obj m) (fun g : Fin d ↪o Fin m ↦ M.map g x)) z')
        rw [free_map_apply_eq]
        refine Finsupp.induction z' (by
          rw [Finsupp.mapRange_zero, Finsupp.mapDomain_zero, map_zero, map_zero, map_zero])
          fun g a y _ _ hy ↦ ?_
        rw [Finsupp.mapRange_add (hf' := map_add (A.map f)), Finsupp.mapDomain_add,
          map_add, map_add, map_add, hy]
        congr 1
        rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, M.map_smul, M.map_comp_apply] }
  left_inv φ := by
    classical
    ext n z
    let φn : ((Fin d ↪o Fin n) →₀ A.obj n) →ₗ[A.obj n] M.obj n := φ.toFun n
    let z' : (Fin d ↪o Fin n) →₀ A.obj n := z
    change (Finsupp.linearCombination (A.obj n)
        (fun g : Fin d ↪o Fin n ↦ M.map g (φ.toFun d (freeBasis A d)))) z' = φn z'
    refine Finsupp.induction z' (by rw [map_zero, map_zero]) fun g a y _ _ hy ↦ ?_
    rw [map_add, map_add, hy]
    congr 1
    rw [Finsupp.linearCombination_single]
    have hsingle : (Finsupp.single g a : (free A d).obj n) =
        a • ((free A d).map g (freeBasis A d)) := by
      rw [freeBasis_def, free_map_single, RelEmbedding.refl_trans, map_one]
      change Finsupp.single g a = a • Finsupp.single g (1 : A.obj n)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change _ = φ.toFun n (Finsupp.single g a)
    rw [hsingle, LinearMap.map_smul, φ.naturality]
  right_inv x := by
    change (Finsupp.linearCombination (A.obj d) (fun g : Fin d ↪o Fin d ↦ M.map g x))
      (Finsupp.single (OrderEmbedding.id (Fin d)) (1 : A.obj d)) = x
    rw [Finsupp.linearCombination_single, one_smul, M.map_id_apply]

@[simp, grind =] lemma freeHomEquiv_apply (d : ℕ) (M : Mod.{u, v, w} A) (φ : Hom (free A d) M) :
    freeHomEquiv A d M φ = φ.toFun d (freeBasis A d) := by rfl
@[simp, grind =] lemma freeHomEquiv_symm_single (d : ℕ) (M : Mod.{u, v, w} A) (x : M.obj d)
    (n : ℕ) (g : Fin d ↪o Fin n) (a : A.obj n) :
    ((freeHomEquiv A d M).symm x).toFun n (Finsupp.single g a) = a • M.map g x := by
  change (Finsupp.linearCombination (A.obj n) (fun h : Fin d ↪o Fin n ↦ M.map h x))
    (Finsupp.single g a) = _
  rw [Finsupp.linearCombination_single]

/-- `Mod.free A d` is cyclic (finitely generated by `freeBasis A d`). -/
theorem isFinitelyGenerated_free (d : ℕ) : (free A d).IsFinitelyGenerated := by
  classical
  refine ⟨{⟨d, freeBasis A d⟩}, le_antisymm le_top fun n z _ ↦ ?_⟩
  refine Finsupp.induction (z : (Fin d ↪o Fin n) →₀ A.obj n) (_root_.Submodule.zero_mem _)
    fun g a y _ _ hy ↦ _root_.Submodule.add_mem _ ?_ hy
  have hsingle : (Finsupp.single g a : (free A d).obj n) =
      a • ((free A d).map g (freeBasis A d)) := by
    rw [freeBasis_def, free_map_single, RelEmbedding.refl_trans, map_one]
    change Finsupp.single g a = a • Finsupp.single g (1 : A.obj n)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle]
  exact _root_.Submodule.smul_mem _ a
    (_root_.Submodule.subset_span ⟨⟨d, freeBasis A d⟩, Finset.mem_singleton_self _, g, rfl⟩)

/-- Canonical isomorphism `free A 0 ≅ ofSelf A`. -/
@[expose] noncomputable def freeZeroIsoOfSelf : Iso (free A 0) (ofSelf A) where
  objEquiv n :=
    { toFun (z : (Fin 0 ↪o Fin n) →₀ A.obj n) := z OrderEmbedding.ofIsEmpty
      invFun a := Finsupp.single (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin n) a
      left_inv (z : (Fin 0 ↪o Fin n) →₀ A.obj n) := Finsupp.ext fun g ↦ by
        have hsub : Subsingleton (Fin 0 ↪o Fin n) :=
          ⟨fun h₁ h₂ ↦ RelEmbedding.ext fun i ↦ Fin.elim0 i⟩
        rw [Subsingleton.elim g OrderEmbedding.ofIsEmpty, Finsupp.single_eq_same]
      right_inv a := Finsupp.single_eq_same
      map_add' (x y : (Fin 0 ↪o Fin n) →₀ A.obj n) := rfl
      map_smul' a (x : (Fin 0 ↪o Fin n) →₀ A.obj n) := rfl }
  naturality {m n} f z := by
    classical
    let z' : (Fin 0 ↪o Fin m) →₀ A.obj m := z
    change (Finsupp.mapDomain (fun g : Fin 0 ↪o Fin m ↦ g.trans f)
        (Finsupp.mapRange (A.map f) (map_zero _) z'))
        (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin n) =
      A.map f (z' OrderEmbedding.ofIsEmpty)
    refine Finsupp.induction z' (by
      rw [Finsupp.mapRange_zero, Finsupp.mapDomain_zero, Finsupp.zero_apply, Finsupp.zero_apply]
      change (0 : A.obj n) = A.map f (0 : A.obj m)
      rw [map_zero]) fun g a y _ _ hy ↦ ?_
    rw [Finsupp.mapRange_add (hf' := map_add (A.map f)), Finsupp.mapDomain_add,
      Finsupp.add_apply, Finsupp.add_apply, map_add, hy]
    congr 1
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
    have hsub1 : Subsingleton (Fin 0 ↪o Fin m) :=
      ⟨fun h₁ h₂ ↦ RelEmbedding.ext fun i ↦ Fin.elim0 i⟩
    have hsub2 : Subsingleton (Fin 0 ↪o Fin n) :=
      ⟨fun h₁ h₂ ↦ RelEmbedding.ext fun i ↦ Fin.elim0 i⟩
    rw [Subsingleton.elim (g.trans f) OrderEmbedding.ofIsEmpty,
      Subsingleton.elim g OrderEmbedding.ofIsEmpty, Finsupp.single_eq_same,
      Finsupp.single_eq_same]

/-- Finite generation of `M` is equivalent to admitting a degreewise-surjective morphism from a
finite direct sum of free $\mathrm{OI}$-modules `free A (d i)`. -/
theorem isFinitelyGenerated_iff_exists_surjective_directSum_free (M : Mod.{u, v, w} A) :
    M.IsFinitelyGenerated ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (φ : Hom (directSum fun i ↦ free A (d i)) M),
        ∀ n, Function.Surjective (φ.toFun n) := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨k, d, φ, hφ⟩ ↦
    isFinitelyGenerated_of_surjective φ hφ
      (isFinitelyGenerated_directSum fun i ↦ isFinitelyGenerated_free A (d i))⟩
  let e := S.equivFin
  let d : Fin S.card → ℕ := fun i ↦ (e.symm i).1.1
  let ψ : ∀ i : Fin S.card, Hom (free A (d i)) M := fun i ↦
    (freeHomEquiv A (d i) M).symm (e.symm i).1.2
  let φ : Hom (directSum fun i ↦ free A (d i)) M := directSumToHom _ M ψ
  refine ⟨S.card, d, φ, fun n y ↦ ?_⟩
  have hy : y ∈ (Submodule.span M (S : Set (Σ m, M.obj m))).carrier n := by rw [hS]; trivial
  rw [Submodule.span_carrier] at hy
  change y ∈ LinearMap.range (φ.toFun n)
  refine _root_.Submodule.span_induction ?_ (_root_.Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ _root_.Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ _root_.Submodule.smul_mem _ r ha) hy
  rintro _ ⟨p, hp, f, rfl⟩
  let i := e ⟨p, hp⟩
  have hi : (e.symm i).1 = p := congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)
  let f' : Fin (d i) ↪o Fin n :=
    (Fin.castOrderIso (congrArg Sigma.fst hi)).toOrderEmbedding.trans f
  let v : (free A (d i)).obj n := Finsupp.single f' (1 : A.obj n)
  refine ⟨DirectSum.lof (A.obj n) (Fin S.card) (fun j ↦ (free A (d j)).obj n) i v, ?_⟩
  have hmap_eq : ∀ (q₁ q₂ : Σ m, M.obj m) (hq : q₁ = q₂) (g : Fin q₂.1 ↪o Fin n),
      M.map ((Fin.castOrderIso (congrArg Sigma.fst hq)).toOrderEmbedding.trans g) q₁.2 =
        M.map g q₂.2 := by rintro q _ rfl g; rfl
  change (DirectSum.toModule (A.obj n) (Fin S.card) (M.obj n) fun j ↦ (ψ j).toFun n)
    (DirectSum.lof (A.obj n) (Fin S.card) (fun j ↦ (free A (d j)).obj n) i v) = M.map f p.2
  rw [DirectSum.toModule_lof]
  change ((freeHomEquiv A (d i) M).symm (e.symm i).1.2).toFun n
    (Finsupp.single f' (1 : A.obj n)) = M.map f p.2
  rw [freeHomEquiv_symm_single, one_smul]
  exact hmap_eq (e.symm i).1 p hi f

/-- Jointly-surjective tuple characterization of finite generation of an $\mathrm{OI}$-module. -/
theorem isFinitelyGenerated_iff_exists_jointly_surjective_free (M : Mod.{u, v, w} A) :
    M.IsFinitelyGenerated ↔
      ∃ (k : ℕ) (d : Fin k → ℕ) (φ : ∀ i : Fin k, Hom (free A (d i)) M),
        ⨆ i : Fin k, (φ i).range = ⊤ := by
  rw [isFinitelyGenerated_iff_exists_surjective_directSum_free]
  constructor
  · rintro ⟨k, d, φ, hφ⟩
    refine ⟨k, d, fun i ↦ φ.comp (directSumInl (fun j ↦ free A (d j)) i),
      le_antisymm le_top fun n y _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hφ n y
    rw [Submodule.iSup_carrier]
    refine DirectSum.induction_on
      (motive := fun w : ⨁ i, (free A (d i)).obj n ↦
        φ.toFun n (w : (directSum fun i ↦ free A (d i)).obj n) ∈
          ⨆ i : Fin k, (φ.comp (directSumInl (fun j ↦ free A (d j)) i)).range.carrier n)
      z (by
        change φ.toFun n (0 : (directSum fun i ↦ free A (d i)).obj n) ∈ _
        rw [map_zero]; exact _root_.Submodule.zero_mem _)
      (fun i x ↦ _root_.Submodule.mem_iSup_of_mem i ⟨x, _root_.Submodule.mem_top, rfl⟩)
      (fun x y hx hy ↦ by
        let x' : (directSum fun i ↦ free A (d i)).obj n := x
        let y' : (directSum fun i ↦ free A (d i)).obj n := y
        change φ.toFun n (x' + y') ∈ _
        rw [map_add]; exact _root_.Submodule.add_mem _ hx hy)
  · rintro ⟨k, d, φ, hsup⟩
    let ψ : Hom (directSum fun i ↦ free A (d i)) M := directSumToHom _ M φ
    refine ⟨k, d, ψ, fun n y ↦ ?_⟩
    have hy : y ∈ (⨆ i : Fin k, (φ i).range).carrier n := by rw [hsup]; trivial
    rw [Submodule.iSup_carrier] at hy
    change y ∈ LinearMap.range (ψ.toFun n)
    refine _root_.Submodule.iSup_induction (fun i ↦ (φ i).range.carrier n) hy
      (motive := fun w ↦ w ∈ LinearMap.range (ψ.toFun n))
      (fun i w hw ↦ by
        rw [Hom.range_carrier] at hw
        obtain ⟨x, hx⟩ := hw
        exact ⟨DirectSum.lof (A.obj n) (Fin k) (fun j ↦ (free A (d j)).obj n) i x, by
          change (DirectSum.toModule (A.obj n) (Fin k) (M.obj n) fun j ↦ (φ j).toFun n)
            (DirectSum.lof (A.obj n) (Fin k) (fun j ↦ (free A (d j)).obj n) i x) = _
          rw [DirectSum.toModule_lof, hx]⟩)
      (_root_.Submodule.zero_mem _) (fun _ _ ha hb ↦ _root_.Submodule.add_mem _ ha hb)

/-- **Reduction to free modules**: if every `Mod.free A d` is Noetherian, then every finitely
generated $\mathrm{OI}$-module over $A$ is Noetherian. -/
theorem isNoetherian_of_isFinitelyGenerated_of_forall_free
    (hfree : ∀ d : ℕ, (free A d).IsNoetherian) {M : Mod.{u, v, w} A}
    (hM : M.IsFinitelyGenerated) : M.IsNoetherian := by
  obtain ⟨k, d, φ, hφ⟩ := (isFinitelyGenerated_iff_exists_surjective_directSum_free A M).mp hM
  exact isNoetherian_of_surjective φ hφ (isNoetherian_directSum fun i ↦ hfree (d i))
end Free
end Constructions
end Mod

section AlgebraNoetherian
variable {R : Type u} [CommRing R]

/-- An $\mathrm{OI}$-algebra $A$ is Noetherian if it is Noetherian as a regular
$\mathrm{OI}$-module `Mod.ofSelf A` (i.e., every $\mathrm{OI}$-ideal of $A$ is finitely
generated). -/
def IsNoetherian (A : OIAlgebra.{u, v} R) : Prop := (Mod.ofSelf A).IsNoetherian
lemma isNoetherian_def (A : OIAlgebra.{u, v} R) :
    A.IsNoetherian ↔ (Mod.ofSelf A).IsNoetherian := Iff.rfl
/-- If `Mod.free A 0` is Noetherian, then `A` is Noetherian as an $\mathrm{OI}$-algebra. -/
theorem isNoetherian_of_free_zero {A : OIAlgebra.{u, v} R}
    (h0 : (Mod.free A 0).IsNoetherian) : A.IsNoetherian :=
  (Mod.freeZeroIsoOfSelf A).isNoetherian_iff.mp h0
end AlgebraNoetherian

end OIAlgebra

end PaperLib
