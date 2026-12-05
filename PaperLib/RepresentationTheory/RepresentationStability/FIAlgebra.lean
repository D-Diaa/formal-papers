module

public import PaperLib.RepresentationTheory.RepresentationStability.FISet
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MvPolynomial.Variables

/-!
# $\mathrm{FI}$-Algebras, $\mathrm{FI}$-Ideals, $\mathrm{FI}$-Modules, and Polynomial Constructions

Covariant functors from $\mathrm{FI}$ (`Fin m ↪ Fin n`) to commutative $R$-algebras, equivariant
ideals (`FIIdeal`), semilinear modules (`FIAlgebra.Mod`), quotients, shift functors, and polynomial
$\mathrm{FI}$-algebras (`mvPolynomial`, `stdPoly`, `piTensorPower`, `constPoly`,
`linearVertexPoly`).

## Main declarations

* `FIAlgebra`, `Hom`, `Iso`, `TailIsoFrom`, `const`, `shift`, `permEquiv`, `toFISet`:
  $\mathrm{FI}$-algebras, morphisms, isomorphisms, tail isomorphisms, constants, and shifts.
* `FIIdeal`, `instCompleteLattice`, `generate`, `generateFinset`, `IsFinitelyGenerated`,
  `isFinitelyGenerated_iff_exists_finite_generate`, `Hom.ker`, `Hom.comap`, `FIIdeal.shift`,
  `FIIdeal.degZero`, `quotient`, `quotientMk`, `quotientLift`, `Hom.quotientKerIso`,
  `Hom.quotientKerTailIso`: equivariant ideals, finite generation, and quotients.
* `FIAlgebra.Mod`, `Mod.permEquiv`, `Mod.Hom`, `Mod.annihilator`, `Mod.elemAnnihilator`,
  `Mod.elemAnnihilator_map_le`, `Mod.elemAnnihilatorShiftFIIdeal`,
  `Mod.annihilator_eq_iInf_elemAnnihilator`, `Mod.IsFinitelyGenerated`,
  `Mod.isFinitelyGenerated_iff_exists_fin_sum`, `Mod.IsGeneratedInPositiveDegree`,
  `Mod.subsingleton_obj_zero_of_isGeneratedInPositiveDegree`, `Mod.ofSelf`, `Mod.ofHom`,
  `Mod.ofQuotient`, `Mod.isFinitelyGenerated_ofQuotient`, `Mod.shift`,
  `Mod.isFinitelyGenerated_shift`: $\mathrm{FI}$-modules, annihilator functoriality, finite
  generation, scalar restriction, and shift preservation.
* `mvPolynomial`, `stdPoly`, `piTensorPower`, `piTensorPowerIsoProd`, `piTensorPowerOneIso`,
  `piTensorPowerZeroEquiv`, `piTensorPowerShiftObjEquiv`, `constPoly`, `linearVertexPoly`,
  `linearCollapseHom`, `surjective_linearCollapseHom_iff`, `ker_linearCollapseHom`,
  `linearCollapseQuotKerTailIso`, `isFinitelyGenerated_ofHom_linearCollapseHom_iff`,
  `isFinitelyGenerated_shift_ofHom_linearCollapseHom`: polynomial $\mathrm{FI}$-algebras and the
  variable-collapsing morphism with exact kernel and degree-$0$ degeneracy analysis.
* `degZeroTorsionMod`, `not_isGeneratedInPositiveDegree_stdPoly`, `infVarsFIIdeal`,
  `not_isFinitelyGenerated_infVarsFIIdeal`, `infRankConstMod`,
  `not_isFinitelyGenerated_infRankConstMod`: separation and non-vacuity witnesses.
-/

@[expose] public section

universe u v w

/-- An $\mathrm{FI}$-algebra over a commutative ring $R$. -/
structure FIAlgebra (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The commutative $R$-algebra at degree $n$. -/
  obj : ℕ → Type v
  /-- Commutative ring structure on `obj n`. -/
  instCommRing : ∀ n, CommRing (obj n)
  /-- $R$-algebra structure on `obj n`. -/
  instAlgebra : ∀ n, Algebra R (obj n)
  /-- Functorial action of `Fin m ↪ Fin n`. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → (obj m →ₐ[R] obj n)
  /-- Identity injections act as the identity. -/
  map_id : ∀ n, map (Function.Embedding.refl (Fin n)) = AlgHom.id R (obj n)
  /-- Composition law for transition maps. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m),
    map (f.trans g) = (map g).comp (map f)

attribute [instance] FIAlgebra.instCommRing FIAlgebra.instAlgebra
attribute [simp, grind =] FIAlgebra.map_id FIAlgebra.map_comp

namespace FIAlgebra

section Basic
variable {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R)
lemma map_id_apply (n : ℕ) (x : A.obj n) : A.map (Function.Embedding.refl (Fin n)) x = x := by simp

lemma map_comp_apply {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : A.obj k) :
    A.map (f.trans g) x = A.map g (A.map f x) := by simp

/-- One-step transition homomorphism $A_n \to A_{n + 1}$. -/
def stepMap (n : ℕ) : A.obj n →ₐ[R] A.obj (n + 1) := A.map (FISet.stepEmb n)

/-- Order-preserving transition homomorphism $A_m \to A_n$ for $m \le n$. -/
def castLEMap {m n : ℕ} (h : m ≤ n) : A.obj m →ₐ[R] A.obj n := A.map (Fin.castLEEmb h)

@[simp, grind =] lemma castLEMap_refl (n : ℕ) :
    A.castLEMap (le_refl n) = AlgHom.id R (A.obj n) := by
  rw [castLEMap, show Fin.castLEEmb (le_refl n) = Function.Embedding.refl _ by ext; rfl, A.map_id]

@[simp, grind =] lemma castLEMap_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (A.castLEMap h₂).comp (A.castLEMap h₁) = A.castLEMap (h₁.trans h₂) := by
  rw [castLEMap, castLEMap, castLEMap, ← A.map_comp]; congr 1

@[simp, grind =] lemma castLEMap_succ (n : ℕ) : A.castLEMap (Nat.le_succ n) = A.stepMap n :=
  congrArg A.map (Function.Embedding.ext fun _ ↦ rfl)

private lemma perm_trans_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl (Fin n) := by ext i; simp

private lemma inv_trans_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl (Fin n) := by ext i; simp

/-- The $R$-algebra automorphism $A_n \simeq_R A_n$ induced by $\sigma \in \mathfrak{S}_n$. -/
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : A.obj n ≃ₐ[R] A.obj n :=
  AlgEquiv.ofAlgHom (A.map σ.toEmbedding) (A.map σ⁻¹.toEmbedding)
    (by rw [← A.map_comp, inv_trans_perm, A.map_id])
    (by rw [← A.map_comp, perm_trans_inv, A.map_id])

@[simp, grind =] lemma permEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : A.obj n) :
    A.permEquiv σ x = A.map σ.toEmbedding x := rfl

@[simp, grind =] lemma permEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : A.obj n) :
    (A.permEquiv σ).symm x = A.map σ⁻¹.toEmbedding x := rfl

@[simp, grind =] lemma permEquiv_one (n : ℕ) :
    A.permEquiv (1 : Equiv.Perm (Fin n)) = AlgEquiv.refl := by
  ext x; change A.map (1 : Equiv.Perm (Fin n)).toEmbedding x = x
  rw [show (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ by ext; rfl,
    A.map_id_apply]

lemma permEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    A.permEquiv (σ * τ) = (A.permEquiv τ).trans (A.permEquiv σ) := by
  ext x; change A.map (σ * τ).toEmbedding x = A.map σ.toEmbedding (A.map τ.toEmbedding x)
  rw [show (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding by ext; rfl, A.map_comp_apply]

/-- Inverse pair witness for permutation ring endomorphisms of `A.obj n`. -/
instance instRingHomInvPairPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    RingHomInvPair (A.map σ.toEmbedding).toRingHom (A.map σ⁻¹.toEmbedding).toRingHom where
  comp_eq := by ext x; exact (A.map_comp_apply _ _ x).symm.trans (by rw [perm_trans_inv]; simp)
  comp_eq₂ := by ext x; exact (A.map_comp_apply _ _ x).symm.trans (by rw [inv_trans_perm]; simp)

/-- Underlying $\mathrm{FI}$-set obtained by forgetting the $R$-algebra structure. -/
def toFISet : FISet.{v} :=
  ⟨A.obj, fun f ↦ A.map f, fun n x ↦ A.map_id_apply n x, fun g f x ↦ A.map_comp_apply g f x⟩
end Basic

section Const
variable (R : Type u) [CommRing R]
/-- The constant $\mathrm{FI}$-algebra at a commutative $R$-algebra $S$. -/
def const (S : Type v) [CommRing S] [Algebra R S] : FIAlgebra.{u, v} R :=
  ⟨fun _ ↦ S, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ AlgHom.id R S,
   fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma const_obj (S : Type v) [CommRing S] [Algebra R S] (n : ℕ) :
    (const R S).obj n = S := rfl

@[simp, grind =] lemma const_map (S : Type v) [CommRing S] [Algebra R S] {m n : ℕ}
    (f : Fin m ↪ Fin n) : (const R S).map f = AlgHom.id R S := rfl
end Const

section Morphisms
variable {R : Type u} [CommRing R]
/-- The $k$-fold shift functor $\Sigma^k A$: $(\Sigma^k A)_n = A_{n + k}$. -/
def shift (k : ℕ) (A : FIAlgebra.{u, v} R) : FIAlgebra.{u, v} R :=
  ⟨fun n ↦ A.obj (n + k), fun n ↦ A.instCommRing (n + k), fun n ↦ A.instAlgebra (n + k),
   fun f ↦ A.map (FISet.shiftEmb k f), fun n ↦ by rw [FISet.shiftEmb_refl, A.map_id],
   fun g f ↦ by rw [FISet.shiftEmb_trans, A.map_comp]⟩

@[simp, grind =] lemma shift_obj (k : ℕ) (A : FIAlgebra.{u, v} R) (n : ℕ) :
    (A.shift k).obj n = A.obj (n + k) := rfl

@[simp, grind =] lemma shift_map (k : ℕ) (A : FIAlgebra.{u, v} R) {m n : ℕ}
    (f : Fin m ↪ Fin n) : (A.shift k).map f = A.map (FISet.shiftEmb k f) := rfl

/-- A morphism of $\mathrm{FI}$-algebras over $R$. -/
@[ext] structure Hom (A : FIAlgebra.{u, v} R) (B : FIAlgebra.{u, w} R) : Type (max u v w) where
  /-- Degree-$n$ $R$-algebra homomorphism $A_n \to B_n$. -/
  toFun : ∀ n, A.obj n →ₐ[R] B.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : A.obj m),
    toFun n (A.map f x) = B.map f (toFun m x)
namespace Hom
variable {A : FIAlgebra.{u, v} R} {B : FIAlgebra.{u, w} R}
/-- Identity morphism on an $\mathrm{FI}$-algebra. -/
def id (A : FIAlgebra.{u, v} R) : Hom A A := ⟨fun n ↦ AlgHom.id R (A.obj n), fun _ _ ↦ rfl⟩

/-- Composition of $\mathrm{FI}$-algebra morphisms. -/
def comp {D : FIAlgebra R} (ψ : Hom B D) (φ : Hom A B) : Hom A D :=
  ⟨fun n ↦ (ψ.toFun n).comp (φ.toFun n), fun f x ↦
    (congrArg (ψ.toFun _) (φ.naturality f x)).trans (ψ.naturality f (φ.toFun _ x))⟩

/-- The $k$-fold shift of an $\mathrm{FI}$-algebra morphism. -/
def shift (k : ℕ) (φ : Hom A B) : Hom (A.shift k) (B.shift k) :=
  ⟨fun n ↦ φ.toFun (n + k), fun f x ↦ φ.naturality (FISet.shiftEmb k f) x⟩

@[simp, grind =] lemma id_toFun (n : ℕ) : (Hom.id A).toFun n = AlgHom.id R (A.obj n) := rfl

@[simp, grind =] lemma comp_toFun {D : FIAlgebra R} (ψ : Hom B D) (φ : Hom A B) (n : ℕ) :
    (ψ.comp φ).toFun n = (ψ.toFun n).comp (φ.toFun n) := rfl

@[simp, grind =] lemma shift_toFun (k : ℕ) (φ : Hom A B) (n : ℕ) :
    (φ.shift k).toFun n = φ.toFun (n + k) := rfl

@[simp] lemma id_comp (φ : Hom A B) : (Hom.id B).comp φ = φ := by ext n x; rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (Hom.id A) = φ := by ext n x; rfl

lemma comp_assoc {D E : FIAlgebra R} (χ : Hom D E) (ψ : Hom B D) (φ : Hom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext n x; rfl

/-- Underlying morphism of $\mathrm{FI}$-sets. -/
def toFISetHom (φ : Hom A B) : FISet.Hom A.toFISet B.toFISet :=
  ⟨fun n ↦ φ.toFun n, fun f x ↦ φ.naturality f x⟩
end Hom
/-- An isomorphism of $\mathrm{FI}$-algebras over $R$. -/
@[ext] structure Iso (A : FIAlgebra.{u, v} R) (B : FIAlgebra.{u, w} R) : Type (max u v w) where
  /-- Degreewise $R$-algebra equivalence $A_n \simeq_R B_n$. -/
  objEquiv : ∀ n, A.obj n ≃ₐ[R] B.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : A.obj m),
    objEquiv n (A.map f x) = B.map f (objEquiv m x)
namespace Iso
variable {A : FIAlgebra.{u, v} R} {B : FIAlgebra.{u, w} R}
/-- Identity isomorphism. -/
def refl (A : FIAlgebra.{u, v} R) : Iso A A := ⟨fun _ ↦ AlgEquiv.refl, fun _ _ ↦ rfl⟩

/-- Inverse isomorphism $B \cong A$. -/
def symm (e : Iso A B) : Iso B A :=
  ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ (e.objEquiv _).injective (by simp [e.naturality])⟩

/-- Composition of isomorphisms. -/
def trans {C : FIAlgebra R} (e₁ : Iso A B) (e₂ : Iso B C) : Iso A C :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n), fun f x ↦
    (congrArg (e₂.objEquiv _) (e₁.naturality f x)).trans (e₂.naturality f (e₁.objEquiv _ x))⟩

/-- Underlying morphism of an isomorphism. -/
def toHom (e : Iso A B) : Hom A B := ⟨fun n ↦ (e.objEquiv n).toAlgHom, fun f x ↦ e.naturality f x⟩
end Iso
/-- A tail isomorphism of $\mathrm{FI}$-algebras starting at degree $N$. -/
@[ext] structure TailIsoFrom (N : ℕ) (A : FIAlgebra.{u, v} R) (B : FIAlgebra.{u, w} R) :
    Type (max u v w) where
  /-- Degreewise $R$-algebra equivalence $A_n \simeq_R B_n$ for $n \ge N$. -/
  objEquiv : ∀ {n : ℕ}, N ≤ n → (A.obj n ≃ₐ[R] B.obj n)
  /-- Naturality on degrees $\ge N$. -/
  naturality : ∀ {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n) (x : A.obj m),
    objEquiv (hm.trans (Fin.le_of_embedding f)) (A.map f x) = B.map f (objEquiv hm x)
end Morphisms
end FIAlgebra

/-! ### $\mathrm{FI}$-Ideals and Quotient $\mathrm{FI}$-Algebras -/

/-- An $\mathrm{FI}$-ideal of $A$: a degreewise family of ideals closed under `A.map f`. -/
@[ext] structure FIIdeal {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R) : Type v where
  /-- Degree-$n$ ideal of $A_n$. -/
  carrier : ∀ n, Ideal (A.obj n)
  /-- Closure under all injections `Fin m ↪ Fin n`. -/
  map_mem : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) {x : A.obj m}, x ∈ carrier m → A.map f x ∈ carrier n

namespace FIIdeal
variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R}
lemma ideal_map_le (I : FIIdeal A) {m n : ℕ} (f : Fin m ↪ Fin n) :
    Ideal.map (A.map f).toRingHom (I.carrier m) ≤ I.carrier n :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ I.map_mem f hx

lemma le_comap (I : FIIdeal A) {m n : ℕ} (f : Fin m ↪ Fin n) :
    I.carrier m ≤ (I.carrier n).comap (A.map f).toRingHom := fun _ hx ↦ I.map_mem f hx

/-- Complete lattice structure on $\mathrm{FI}$-ideals of $A$, ordered degreewise. -/
instance instCompleteLattice : CompleteLattice (FIIdeal A) where
  le I J := ∀ n, I.carrier n ≤ J.carrier n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := FIIdeal.ext (funext fun n ↦ le_antisymm (h₁ n) (h₂ n))
  bot := ⟨fun _ ↦ ⊥, fun {_ _} _ {_} hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ ↦ ⊤, fun {_ _} _ {_} _ ↦ Submodule.mem_top⟩
  le_top _ _ := le_top
  inf I J := ⟨fun n ↦ I.carrier n ⊓ J.carrier n, fun {_ _} f {_} hx ↦
    ⟨I.map_mem f hx.1, J.map_mem f hx.2⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ n := le_inf (h₁ n) (h₂ n)
  sup I J := ⟨fun n ↦ I.carrier n ⊔ J.carrier n, fun {_ _} f {_} hx ↦
    (sup_le ((I.le_comap f).trans (Ideal.comap_mono le_sup_left))
      ((J.le_comap f).trans (Ideal.comap_mono le_sup_right))) hx⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ n := sup_le (h₁ n) (h₂ n)
  sSup ℐ := ⟨fun n ↦ ⨆ I ∈ ℐ, I.carrier n, fun {_ _} f {_} hx ↦
    (iSup₂_le fun (I : FIIdeal A) (hI : I ∈ ℐ) ↦ (I.le_comap f).trans
      (Ideal.comap_mono (le_biSup (fun J : FIIdeal A ↦ J.carrier _) hI))) hx⟩
  isLUB_sSup ℐ := ⟨fun _ hI n ↦ le_biSup (fun J : FIIdeal A ↦ J.carrier n) hI,
    fun _ hJ n ↦ iSup₂_le fun _ hI ↦ hJ hI n⟩
  sInf ℐ := ⟨fun n ↦ ⨅ I ∈ ℐ, I.carrier n, fun {_ _} f {_} hx ↦ Ideal.mem_iInf.mpr fun I ↦
    Ideal.mem_iInf.mpr fun hI ↦ I.map_mem f (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx I) hI)⟩
  isGLB_sInf ℐ := ⟨fun _ hI n ↦ biInf_le (fun J : FIIdeal A ↦ J.carrier n) hI,
    fun _ hJ n ↦ le_iInf₂ fun _ hI ↦ hJ hI n⟩

lemma le_def {I J : FIIdeal A} : I ≤ J ↔ ∀ n, I.carrier n ≤ J.carrier n := Iff.rfl

@[simp, grind =] lemma bot_carrier (n : ℕ) : (⊥ : FIIdeal A).carrier n = ⊥ := rfl

@[simp, grind =] lemma top_carrier (n : ℕ) : (⊤ : FIIdeal A).carrier n = ⊤ := rfl

@[simp, grind =] lemma inf_carrier (I J : FIIdeal A) (n : ℕ) :
    (I ⊓ J).carrier n = I.carrier n ⊓ J.carrier n := rfl

@[simp, grind =] lemma sup_carrier (I J : FIIdeal A) (n : ℕ) :
    (I ⊔ J).carrier n = I.carrier n ⊔ J.carrier n := rfl

@[simp, grind =] lemma sSup_carrier (ℐ : Set (FIIdeal A)) (n : ℕ) :
    (sSup ℐ).carrier n = ⨆ I ∈ ℐ, I.carrier n := rfl

@[simp, grind =] lemma sInf_carrier (ℐ : Set (FIIdeal A)) (n : ℕ) :
    (sInf ℐ).carrier n = ⨅ I ∈ ℐ, I.carrier n := rfl

/-- The smallest $\mathrm{FI}$-ideal of $A$ containing a degree-indexed family $S$. -/
def generate (A : FIAlgebra.{u, v} R) (S : ∀ n, Set (A.obj n)) : FIIdeal A where
  carrier n := Ideal.span {y : A.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ S m, A.map f x = y}
  map_mem {_ _} g {_} hy := (Ideal.span_le.mpr (by
    rintro _ ⟨k, f, x, hxS, rfl⟩
    exact Ideal.subset_span ⟨k, f.trans g, x, hxS, A.map_comp_apply g f x⟩) :
    _ ≤ (Ideal.span _).comap (A.map g).toRingHom) hy

@[simp, grind =] lemma generate_carrier (S : ∀ n, Set (A.obj n)) (n : ℕ) :
    (generate A S).carrier n =
      Ideal.span {y : A.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ S m, A.map f x = y} := rfl

lemma subset_generate (S : ∀ n, Set (A.obj n)) (n : ℕ) :
    S n ⊆ ((generate A S).carrier n : Set (A.obj n)) :=
  fun x hx ↦ Ideal.subset_span ⟨n, Function.Embedding.refl (Fin n), x, hx, A.map_id_apply n x⟩

lemma generate_le_iff {S : ∀ n, Set (A.obj n)} {I : FIIdeal A} :
    generate A S ≤ I ↔ ∀ n, S n ⊆ (I.carrier n : Set (A.obj n)) :=
  ⟨fun h n _ hx ↦ h n (subset_generate S n hx),
   fun h _ ↦ Ideal.span_le.mpr fun _ ⟨_, f, _, hxS, hEq⟩ ↦ hEq ▸ I.map_mem f (h _ hxS)⟩

/-- The $\mathrm{FI}$-ideal generated by a finite set of homogeneous elements. -/
def generateFinset (A : FIAlgebra.{u, v} R) (S : Finset (Σ n, A.obj n)) : FIIdeal A :=
  generate A (fun n ↦ {x : A.obj n | ⟨n, x⟩ ∈ S})

lemma generateFinset_def (S : Finset (Σ n, A.obj n)) :
    generateFinset A S = generate A (fun n ↦ {x : A.obj n | ⟨n, x⟩ ∈ S}) := rfl

lemma generateFinset_le_iff {S : Finset (Σ n, A.obj n)} {I : FIIdeal A} :
    generateFinset A S ≤ I ↔ ∀ p ∈ S, p.2 ∈ I.carrier p.1 := by
  rw [generateFinset, generate_le_iff]
  exact ⟨fun h ⟨m, x⟩ hp ↦ h m hp, fun h m x hx ↦ h ⟨m, x⟩ hx⟩

/-- An $\mathrm{FI}$-ideal is finitely generated if it equals `generateFinset A S`. -/
def IsFinitelyGenerated (I : FIIdeal A) : Prop :=
  ∃ S : Finset (Σ n, A.obj n), I = generateFinset A S

lemma isFinitelyGenerated_def (I : FIIdeal A) :
    I.IsFinitelyGenerated ↔ ∃ S : Finset (Σ n, A.obj n), I = generateFinset A S := Iff.rfl

/-- Equivalence with degree-bounded finite generating families `Finite (Σ m, S m)`. -/
theorem isFinitelyGenerated_iff_exists_finite_generate (I : FIIdeal A) :
    I.IsFinitelyGenerated ↔ ∃ (d : ℕ) (S : ∀ m, Set (A.obj m)),
      Finite (Σ m, S m) ∧ (∀ m, d < m → S m = ∅) ∧ I = generate A S := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨_, S, _, _, hI⟩ ↦ ?_⟩
  · let T : ∀ m, Set (A.obj m) := fun m ↦ {x : A.obj m | ⟨m, x⟩ ∈ S}
    refine ⟨(S.image Sigma.fst).sup id, T,
      Finite.of_injective (fun p : (Σ m, T m) ↦ (⟨⟨p.1, p.2.1⟩, p.2.2⟩ : {q // q ∈ S}))
        fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
          have h' := congrArg Subtype.val h
          cases congrArg Sigma.fst h'; cases eq_of_heq (Sigma.ext_iff.mp h').2; rfl,
      fun m hm ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        not_le_of_gt hm (Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst hx)), hS⟩
  · have := Fintype.ofFinite (Σ m, S m)
    refine ⟨Finset.univ.image fun p : (Σ m, S m) ↦ ⟨p.1, p.2.1⟩, ?_⟩
    rw [hI, generateFinset_def]; congr 1; ext m x
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨⟨m, x, hx⟩, rfl⟩, fun ⟨⟨_, _, hy⟩, hEq⟩ ↦ by
      cases congrArg Sigma.fst hEq; cases eq_of_heq (Sigma.ext_iff.mp hEq).2; exact hy⟩

lemma isFinitelyGenerated_bot : (⊥ : FIIdeal A).IsFinitelyGenerated :=
  ⟨∅, le_antisymm bot_le (generateFinset_le_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim)⟩

lemma isFinitelyGenerated_top : (⊤ : FIIdeal A).IsFinitelyGenerated :=
  ⟨{⟨0, 1⟩}, le_antisymm (fun n x _ ↦ mul_one x ▸ Ideal.mul_mem_left _ x
    (Ideal.subset_span ⟨0, Fin.castLEEmb (Nat.zero_le n), 1, Finset.mem_singleton_self _,
      map_one _⟩)) le_top⟩

lemma isFinitelyGenerated_sup {I J : FIIdeal A}
    (hI : I.IsFinitelyGenerated) (hJ : J.IsFinitelyGenerated) : (I ⊔ J).IsFinitelyGenerated := by
  classical
  obtain ⟨S, rfl⟩ := hI; obtain ⟨T, rfl⟩ := hJ
  exact ⟨S ∪ T, le_antisymm
    (sup_le (generateFinset_le_iff.mpr fun p h ↦ subset_generate _ p.1 (Finset.mem_union_left T h))
      (generateFinset_le_iff.mpr fun p h ↦ subset_generate _ p.1 (Finset.mem_union_right S h)))
    (generateFinset_le_iff.mpr fun p h ↦ (Finset.mem_union.mp h).elim
      (fun hS ↦ (le_sup_left : generateFinset A S ≤ _) p.1 (subset_generate _ p.1 hS))
      (fun hT ↦ (le_sup_right : generateFinset A T ≤ _) p.1 (subset_generate _ p.1 hT)))⟩

/-- The $k$-fold shift of an $\mathrm{FI}$-ideal `I` to `A.shift k`. -/
def shift (k : ℕ) (I : FIIdeal A) : FIIdeal (A.shift k) :=
  ⟨fun n ↦ I.carrier (n + k), fun {_ _} f {_} hx ↦ I.map_mem (FISet.shiftEmb k f) hx⟩

@[simp, grind =] lemma shift_carrier (k : ℕ) (I : FIIdeal A) (n : ℕ) :
    (I.shift k).carrier n = I.carrier (n + k) := rfl

/-- The $\mathrm{FI}$-ideal vanishing in degree $0$ and equal to $\top$ in positive degrees. -/
def degZero (A : FIAlgebra.{u, v} R) : FIIdeal A where
  carrier | 0 => ⊥ | _ + 1 => ⊤
  map_mem {_ n} f {_} hx := by
    cases n with
    | zero => cases Nat.eq_zero_of_le_zero (Fin.le_of_embedding f)
              rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    | succ _ => exact Submodule.mem_top

@[simp, grind =] lemma degZero_carrier_zero (A : FIAlgebra.{u, v} R) :
    (degZero A).carrier 0 = ⊥ := rfl

@[simp, grind =] lemma degZero_carrier_succ (A : FIAlgebra.{u, v} R) (n : ℕ) :
    (degZero A).carrier (n + 1) = ⊤ := rfl

lemma isFinitelyGenerated_degZero (A : FIAlgebra.{u, v} R) : (degZero A).IsFinitelyGenerated := by
  refine ⟨{⟨1, 1⟩}, le_antisymm (fun n x hx ↦ ?_) (generateFinset_le_iff.mpr fun p hp ↦ by
    obtain rfl : p = ⟨1, 1⟩ := Finset.mem_singleton.mp hp; exact Submodule.mem_top)⟩
  cases n with
  | zero => rw [degZero_carrier_zero, Submodule.mem_bot] at hx; rw [hx]; exact Submodule.zero_mem _
  | succ k => exact mul_one x ▸ Ideal.mul_mem_left _ x (Ideal.subset_span
      ⟨1, Fin.castLEEmb (Nat.succ_le_succ (Nat.zero_le k)), 1, Finset.mem_singleton_self _,
        map_one _⟩)
end FIIdeal

namespace FIAlgebra
section Quotient
variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R} {B : FIAlgebra.{u, w} R}
/-- The kernel $\mathrm{FI}$-ideal of an $\mathrm{FI}$-algebra morphism $\varphi : A \to B$. -/
def Hom.ker (φ : Hom A B) : FIIdeal A where
  carrier n := RingHom.ker (φ.toFun n)
  map_mem {_ _} f {_} hx := by
    rw [RingHom.mem_ker] at hx ⊢; change φ.toFun _ (A.map f _) = 0
    rw [φ.naturality, hx, map_zero]

@[simp, grind =] lemma Hom.ker_carrier (φ : Hom A B) (n : ℕ) :
    φ.ker.carrier n = RingHom.ker (φ.toFun n) := rfl

lemma Hom.mem_ker_iff (φ : Hom A B) {n : ℕ} (x : A.obj n) :
    x ∈ φ.ker.carrier n ↔ φ.toFun n x = 0 := Iff.rfl

/-- Pullback (comap) of an $\mathrm{FI}$-ideal along a morphism. -/
def Hom.comap (φ : Hom A B) (J : FIIdeal B) : FIIdeal A where
  carrier n := (J.carrier n).comap (φ.toFun n).toRingHom
  map_mem {_ _} f {_} hx := by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx ⊢
    rw [φ.naturality]; exact J.map_mem f hx

@[simp, grind =] lemma Hom.comap_carrier (φ : Hom A B) (J : FIIdeal B) (n : ℕ) :
    (φ.comap J).carrier n = (J.carrier n).comap (φ.toFun n).toRingHom := rfl

@[simp, grind =] lemma Hom.comap_bot (φ : Hom A B) : φ.comap ⊥ = φ.ker := by
  ext n x; exact Submodule.mem_bot (B.obj n)

/-- The quotient $\mathrm{FI}$-algebra $A / I$, with degree-$n$ algebra $A_n / I_n$. -/
def quotient (A : FIAlgebra.{u, v} R) (I : FIIdeal A) : FIAlgebra.{u, v} R where
  obj n := A.obj n ⧸ I.carrier n
  instCommRing _ := inferInstance
  instAlgebra _ := inferInstance
  map f := Ideal.Quotient.liftₐ (I.carrier _) ((Ideal.Quotient.mkₐ R (I.carrier _)).comp (A.map f))
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (I.map_mem f ha)
  map_id n := by ext ⟨x⟩; exact congrArg (Ideal.Quotient.mk (I.carrier n)) (A.map_id_apply n x)
  map_comp g f := by
    ext ⟨x⟩; exact congrArg (Ideal.Quotient.mk (I.carrier _)) (A.map_comp_apply g f x)

lemma quotient_obj (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    (A.quotient I).obj n = (A.obj n ⧸ I.carrier n) := rfl

@[simp, grind =] lemma quotient_map_mk (A : FIAlgebra.{u, v} R) (I : FIIdeal A) {m n : ℕ}
    (f : Fin m ↪ Fin n) (x : A.obj m) :
    (A.quotient I).map f (Ideal.Quotient.mk (I.carrier m) x) =
      Ideal.Quotient.mk (I.carrier n) (A.map f x) := rfl

/-- The canonical degreewise-surjective quotient morphism $A \twoheadrightarrow A / I$. -/
def quotientMk (A : FIAlgebra.{u, v} R) (I : FIIdeal A) : Hom A (A.quotient I) :=
  ⟨fun n ↦ Ideal.Quotient.mkₐ R (I.carrier n), fun _ _ ↦ rfl⟩

@[simp, grind =] lemma quotientMk_toFun (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    (A.quotientMk I).toFun n = Ideal.Quotient.mkₐ R (I.carrier n) := rfl

lemma quotientMk_surjective (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    Function.Surjective ((A.quotientMk I).toFun n) := Ideal.Quotient.mk_surjective

@[simp, grind =] lemma ker_quotientMk (A : FIAlgebra.{u, v} R) (I : FIIdeal A) :
    (A.quotientMk I).ker = I := by ext n x; exact Ideal.Quotient.eq_zero_iff_mem

/-- Universal property of `FIAlgebra.quotient`. -/
def quotientLift (I : FIIdeal A) (φ : Hom A B) (hI : I ≤ φ.ker) : Hom (A.quotient I) B :=
  ⟨fun n ↦ Ideal.Quotient.liftₐ (I.carrier n) (φ.toFun n) fun _ ha ↦ hI n ha,
   fun f ↦ Quotient.ind fun x ↦ φ.naturality f x⟩

@[simp, grind =] lemma quotientLift_comp_quotientMk (I : FIIdeal A) (φ : Hom A B)
    (hI : I ≤ φ.ker) : (quotientLift I φ hI).comp (A.quotientMk I) = φ := by ext n x; rfl

/-- First isomorphism theorem: a surjective morphism induces $A / \ker \varphi \cong B$. -/
noncomputable def Hom.quotientKerIso (φ : Hom A B)
    (hφ : ∀ n, Function.Surjective (φ.toFun n)) : Iso (A.quotient φ.ker) B :=
  ⟨fun n ↦ Ideal.quotientKerAlgEquivOfSurjective (hφ n),
   fun f ↦ Quotient.ind fun x ↦ φ.naturality f x⟩

/-- Tail first isomorphism theorem: surjectivity for $n \ge N$ induces a tail isomorphism. -/
noncomputable def Hom.quotientKerTailIso {N : ℕ} (φ : Hom A B)
    (hφ : ∀ {n}, N ≤ n → Function.Surjective (φ.toFun n)) :
    TailIsoFrom N (A.quotient φ.ker) B :=
  ⟨fun hn ↦ Ideal.quotientKerAlgEquivOfSurjective (hφ hn),
   fun _ f ↦ Quotient.ind fun x ↦ φ.naturality f x⟩
end Quotient

/-! ### $\mathrm{FI}$-Modules over an $\mathrm{FI}$-Algebra -/

/-- An $\mathrm{FI}$-module over $A$: $A_n$-modules $M_n$ with semilinear transition maps. -/
structure Mod {R : Type u} [CommRing R] (A : FIAlgebra.{u, v} R) : Type (max u v (w + 1)) where
  /-- The underlying $A_n$-module at degree $n$. -/
  obj : ℕ → Type w
  /-- Additive commutative group structure on `obj n`. -/
  instAddCommGroup : ∀ n, AddCommGroup (obj n)
  /-- $A_n$-module structure on `obj n`. -/
  instModule : ∀ n, Module (A.obj n) (obj n)
  /-- Functorial transition map $M_m \to^+ M_n$. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → (obj m →+ obj n)
  /-- Semilinearity: $M_f(a \cdot x) = A_f(a) \cdot M_f(x)$. -/
  map_smul : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (a : A.obj m) (x : obj m),
    map f (a • x) = (A.map f a) • (map f x)
  /-- Identity injections act as the identity. -/
  map_id : ∀ n, map (Function.Embedding.refl (Fin n)) = AddMonoidHom.id (obj n)
  /-- Composition law for transition maps. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m),
    map (f.trans g) = (map g).comp (map f)

attribute [instance] Mod.instAddCommGroup Mod.instModule
attribute [simp, grind =] Mod.map_id Mod.map_comp Mod.map_smul

namespace Mod
section Basic
variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R} (M : Mod.{u, v, w} A)
lemma map_id_apply (n : ℕ) (x : M.obj n) : M.map (Function.Embedding.refl (Fin n)) x = x := by simp

lemma map_comp_apply {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : M.obj k) :
    M.map (f.trans g) x = M.map g (M.map f x) := by simp

/-- Underlying $\mathrm{FI}$-set of an $A$-module. -/
def toFISet : FISet.{w} :=
  ⟨M.obj, fun f ↦ M.map f, fun n x ↦ M.map_id_apply n x, fun g f x ↦ M.map_comp_apply g f x⟩

/-- Semilinear automorphism of $M_n$ induced by $\sigma \in \mathfrak{S}_n$. -/
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    M.obj n ≃ₛₗ[(A.map σ.toEmbedding).toRingHom] M.obj n where
  toFun := M.map σ.toEmbedding
  invFun := M.map σ⁻¹.toEmbedding
  map_add' := map_add _
  map_smul' a x := M.map_smul σ.toEmbedding a x
  left_inv x := by rw [← M.map_comp_apply, perm_trans_inv, M.map_id_apply]
  right_inv x := by rw [← M.map_comp_apply, inv_trans_perm, M.map_id_apply]

@[simp, grind =] lemma permEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : M.obj n) :
    M.permEquiv σ x = M.map σ.toEmbedding x := rfl

/-- A morphism of $\mathrm{FI}$-modules over $A$. -/
@[ext] structure Hom (M N : Mod A) where
  /-- Degree-$n$ $A_n$-linear map $M_n \to N_n$. -/
  toFun : ∀ n, M.obj n →ₗ[A.obj n] N.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : M.obj m),
    toFun n (M.map f x) = N.map f (toFun m x)

/-- Degree-$n$ annihilator ideal $\mathrm{Ann}_{A_n}(M_n) \subseteq A_n$. -/
def annihilator (n : ℕ) : Ideal (A.obj n) := Module.annihilator (A.obj n) (M.obj n)

lemma annihilator_def (n : ℕ) : M.annihilator n = Module.annihilator (A.obj n) (M.obj n) := rfl

@[simp, grind =] lemma mem_annihilator_iff {n : ℕ} (a : A.obj n) :
    a ∈ M.annihilator n ↔ ∀ x : M.obj n, a • x = 0 := Module.mem_annihilator

lemma annihilator_eq_top_iff {n : ℕ} : M.annihilator n = ⊤ ↔ Subsingleton (M.obj n) :=
  Module.annihilator_eq_top_iff

/-- The degree-$n$ annihilator is invariant under $\mathfrak{S}_n$. -/
theorem annihilator_perm_comap {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (M.annihilator n).comap (A.map σ.toEmbedding).toRingHom = M.annihilator n := by
  ext a; rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_annihilator_iff,
    mem_annihilator_iff]
  refine ⟨fun h x ↦ (M.permEquiv σ).injective (by
      change M.map σ.toEmbedding (a • x) = M.map σ.toEmbedding 0
      rw [M.map_smul, map_zero]; exact h _),
    fun h y ↦ by
      obtain ⟨x, rfl⟩ := (M.permEquiv σ).surjective y
      change A.map σ.toEmbedding a • M.map σ.toEmbedding x = 0; rw [← M.map_smul, h x, map_zero]⟩

/-- Pushforward invariance of `M.annihilator n` under permutations. -/
theorem annihilator_perm_map {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Ideal.map (A.map σ.toEmbedding).toRingHom (M.annihilator n) = M.annihilator n := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (M.annihilator_perm_comap σ).ge) fun a ha ↦ ?_
  have hmem : A.map σ⁻¹.toEmbedding a ∈ M.annihilator n :=
    (Ideal.ext_iff.mp (M.annihilator_perm_comap σ⁻¹) a).mpr ha
  have heq : A.map σ.toEmbedding (A.map σ⁻¹.toEmbedding a) = a := by
    rw [← A.map_comp_apply, inv_trans_perm, A.map_id_apply]
  exact heq ▸ Ideal.mem_map_of_mem (A.map σ.toEmbedding).toRingHom hmem

/-- Element annihilator $\mathrm{Ann}_{A_n}(x) = \mathrm{Ann}_{A_n}(A_n \cdot x) \subseteq A_n$. -/
def elemAnnihilator {n : ℕ} (x : M.obj n) : Ideal (A.obj n) :=
  (Submodule.span (A.obj n) {x}).annihilator

lemma elemAnnihilator_def {n : ℕ} (x : M.obj n) :
    M.elemAnnihilator x = (Submodule.span (A.obj n) {x}).annihilator := rfl

@[simp, grind =] lemma mem_elemAnnihilator_iff {n : ℕ} {x : M.obj n} (a : A.obj n) :
    a ∈ M.elemAnnihilator x ↔ a • x = 0 := by
  rw [elemAnnihilator_def, Submodule.mem_annihilator]
  exact ⟨fun h ↦ h x (Submodule.subset_span rfl), fun h _ hy ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy; rw [smul_comm, h, smul_zero]⟩

lemma elemAnnihilator_eq_module_annihilator {n : ℕ} (x : M.obj n) :
    M.elemAnnihilator x = Module.annihilator (A.obj n) (Submodule.span (A.obj n) {x}) := by
  ext a; rw [mem_elemAnnihilator_iff, Module.mem_annihilator]
  exact ⟨fun h ⟨_, hy⟩ ↦ Subtype.ext (by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change a • (r • x) = 0; rw [smul_comm, h, smul_zero]),
    fun h ↦ congrArg Subtype.val (h ⟨x, Submodule.subset_span rfl⟩)⟩

lemma elemAnnihilator_map_mem {m n : ℕ} (g : Fin m ↪ Fin n) {x : M.obj m} {a : A.obj m}
    (ha : a ∈ M.elemAnnihilator x) : A.map g a ∈ M.elemAnnihilator (M.map g x) := by
  rw [mem_elemAnnihilator_iff] at ha ⊢; rw [← M.map_smul, ha, map_zero]

/-- Functoriality of element annihilators:
$A_g(\mathrm{Ann}_{A_m}(x)) \le \mathrm{Ann}_{A_n}(M_g(x))$. -/
theorem elemAnnihilator_map_le {m n : ℕ} (g : Fin m ↪ Fin n) (x : M.obj m) :
    Ideal.map (A.map g).toRingHom (M.elemAnnihilator x) ≤ M.elemAnnihilator (M.map g x) :=
  Ideal.map_le_iff_le_comap.mpr fun _ ha ↦ M.elemAnnihilator_map_mem g ha

/-- For $x \in M_m$, $n \mapsto \mathrm{Ann}_{A_{n + m}}(M_{\mathrm{natAddEmb}\,n}(x))$ is an
$\mathrm{FI}$-ideal of `A.shift m`. -/
def elemAnnihilatorShiftFIIdeal {m : ℕ} (x : M.obj m) : FIIdeal (A.shift m) where
  carrier n := M.elemAnnihilator (M.map (Fin.natAddEmb n) x)
  map_mem {n₁ n₂} g {_} ha := by
    have h := M.elemAnnihilator_map_mem (FISet.shiftEmb m g) ha
    rwa [← M.map_comp_apply, show (Fin.natAddEmb n₁).trans (FISet.shiftEmb m g) =
      Fin.natAddEmb n₂ from Function.Embedding.ext fun j ↦ FISet.shiftEmb_natAdd m g j] at h

@[simp, grind =] lemma elemAnnihilatorShiftFIIdeal_carrier {m : ℕ} (x : M.obj m) (n : ℕ) :
    (M.elemAnnihilatorShiftFIIdeal x).carrier n =
      M.elemAnnihilator (M.map (Fin.natAddEmb n) x) := rfl

/-- The $\mathrm{FI}$-module $M$ is generated by a degree-indexed family of subsets $S$. -/
def IsGeneratedBy (S : ∀ n, Set (M.obj n)) : Prop :=
  ∀ n, Submodule.span (A.obj n)
    {y : M.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ S m, M.map f x = y} = ⊤

lemma isGeneratedBy_def (S : ∀ n, Set (M.obj n)) :
    M.IsGeneratedBy S ↔ ∀ n, Submodule.span (A.obj n)
      {y : M.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ S m, M.map f x = y} = ⊤ := Iff.rfl

/-- Annihilator decomposition over a generating set. -/
theorem annihilator_eq_iInf_elemAnnihilator {S : Finset (Σ m, M.obj m)}
    (hS : ∀ n, Submodule.span (A.obj n)
      {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤) (n : ℕ) :
    M.annihilator n = ⨅ p ∈ S, ⨅ f : Fin p.1 ↪ Fin n, M.elemAnnihilator (M.map f p.2) := by
  ext a; simp only [mem_annihilator_iff, Ideal.mem_iInf, mem_elemAnnihilator_iff]
  refine ⟨fun h p _ f ↦ h (M.map f p.2), fun h y ↦ ?_⟩
  have hy : y ∈ Submodule.span (A.obj n)
      {z : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = z} := by
    rw [hS n]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ (smul_zero a)
    (fun _ _ _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_comm, hu, smul_zero]) hy
  rintro _ ⟨p, hp, f, rfl⟩; exact h p hp f

/-- An $\mathrm{FI}$-module $M$ over $A$ is finitely generated if a finite set
$S \subset \bigsqcup_{n \ge 0} M_n$ spans every $M_n$ over $A_n$ via transition maps. -/
def IsFinitelyGenerated : Prop :=
  ∃ S : Finset (Σ n, M.obj n), ∀ n, Submodule.span (A.obj n)
    {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤

lemma isFinitelyGenerated_def :
    M.IsFinitelyGenerated ↔ ∃ S : Finset (Σ n, M.obj n), ∀ n, Submodule.span (A.obj n)
      {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤ := Iff.rfl

/-- Finite-sum characterization of finite generation. -/
theorem isFinitelyGenerated_iff_exists_fin_sum :
    M.IsFinitelyGenerated ↔
      ∃ S : Finset (Σ n, M.obj n), ∀ n (x : M.obj n),
        ∃ (k : ℕ) (a : Fin k → A.obj n) (p : Fin k → Σ m, M.obj m)
          (f : ∀ i : Fin k, Fin (p i).1 ↪ Fin n),
          (∀ i, p i ∈ S) ∧ x = ∑ i : Fin k, a i • M.map (f i) (p i).2 := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, fun n x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, fun n ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  · have hx : x ∈ Submodule.span (A.obj n)
        {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} := by
      rw [hS n]; exact Submodule.mem_top
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_set.mp hx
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
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨p i, hp i, f i, rfl⟩)

/-- An $\mathrm{FI}$-module $M$ is generated in positive degrees if some generating family
satisfies $S_0 = \emptyset$. -/
def IsGeneratedInPositiveDegree : Prop :=
  ∃ S : ∀ n, Set (M.obj n), S 0 = ∅ ∧ M.IsGeneratedBy S

lemma isGeneratedInPositiveDegree_def :
    M.IsGeneratedInPositiveDegree ↔
      ∃ S : ∀ n, Set (M.obj n), S 0 = ∅ ∧ M.IsGeneratedBy S := Iff.rfl

/-- Positive-degree generating sets force degree $0$ to be subsingleton. -/
theorem subsingleton_obj_zero_of_isGeneratedInPositiveDegree
    (h : M.IsGeneratedInPositiveDegree) : Subsingleton (M.obj 0) := by
  obtain ⟨S, hS0, hgen⟩ := h
  have hempty : {y : M.obj 0 | ∃ m, ∃ (f : Fin m ↪ Fin 0), ∃ x ∈ S m, M.map f x = y} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨m, f, _, hx, _⟩ ↦ by
      have hm : m = 0 := Nat.eq_zero_of_le_zero (Fin.le_of_embedding f); subst hm
      rw [hS0] at hx; exact hx
  have htop : (⊥ : Submodule (A.obj 0) (M.obj 0)) = ⊤ := by
    have := hgen 0; rwa [hempty, Submodule.span_empty] at this
  exact subsingleton_iff.mpr fun x y ↦ by
    have hz : ∀ z : M.obj 0, z = 0 := fun _ ↦
      (Submodule.mem_bot (R := A.obj 0)).mp (htop.symm ▸ Submodule.mem_top)
    rw [hz x, hz y]

/-- Contrapositive: nontrivial degree-$0$ fiber prevents positive-degree generation. -/
theorem not_isGeneratedInPositiveDegree_of_nontrivial_zero [Nontrivial (M.obj 0)] :
    ¬ M.IsGeneratedInPositiveDegree :=
  fun h ↦ not_subsingleton (M.obj 0) (M.subsingleton_obj_zero_of_isGeneratedInPositiveDegree h)

/-- Surjective morphisms of $\mathrm{FI}$-modules preserve finite generation. -/
theorem isFinitelyGenerated_of_surjective {N : Mod A} (φ : Hom M N)
    (hφ : ∀ n, Function.Surjective (φ.toFun n)) (hM : M.IsFinitelyGenerated) :
    N.IsFinitelyGenerated := by
  classical
  obtain ⟨S, hS⟩ := hM
  refine ⟨S.image fun p ↦ ⟨p.1, φ.toFun p.1 p.2⟩, fun n ↦ eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ n y
  have hx : x ∈ Submodule.span (A.obj n)
      {z : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = z} := by
    rw [hS n]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ by rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hu) hx
  rintro _ ⟨p, hp, f, rfl⟩
  rw [φ.naturality]
  exact Submodule.subset_span ⟨⟨p.1, φ.toFun p.1 p.2⟩, Finset.mem_image_of_mem _ hp, f, rfl⟩

/-- The $k$-fold shift functor $\Sigma^k M$ on $\mathrm{FI}$-modules over `A.shift k`. -/
def shift (k : ℕ) : Mod (A.shift k) :=
  ⟨fun n ↦ M.obj (n + k), fun n ↦ M.instAddCommGroup (n + k), fun n ↦ M.instModule (n + k),
   fun f ↦ M.map (FISet.shiftEmb k f), fun f a x ↦ M.map_smul (FISet.shiftEmb k f) a x,
   fun n ↦ by rw [FISet.shiftEmb_refl, M.map_id],
   fun g f ↦ by rw [FISet.shiftEmb_trans, M.map_comp]⟩

@[simp, grind =] lemma shift_obj (k n : ℕ) : (M.shift k).obj n = M.obj (n + k) := rfl

@[simp, grind =] lemma shift_map (k : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (M.shift k).map f = M.map (FISet.shiftEmb k f) := rfl

private lemma exists_shift_factor (k : ℕ) {m n : ℕ} (f : Fin m ↪ Fin (n + k)) :
    ∃ r ≤ m, ∃ (h : Fin m ↪ Fin (r + k)) (g : Fin r ↪ Fin n),
      h.trans (FISet.shiftEmb k g) = f := by
  classical
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ (f i).val < n
  let S : Finset (Fin n) := T.attach.image fun i ↦
    ⟨(f i.1).val, (Finset.mem_filter.mp (show i.1 ∈ T from i.2)).2⟩
  let g : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let hfun : Fin m → Fin (S.card + k) := fun i ↦
    if hi : (f i).val < n then Fin.castAdd k (S.equivFin ⟨⟨(f i).val, hi⟩, Finset.mem_image.mpr
      ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)
    else Fin.natAdd S.card ⟨(f i).val - n, by omega⟩
  have hfactor : ∀ i : Fin m, FISet.shiftEmb k g (hfun i) = f i := fun i ↦ by
    dsimp only [hfun]; split_ifs with hi
    · rw [FISet.shiftEmb_castAdd]; apply Fin.ext
      change ((S.equivFin.symm (S.equivFin ⟨⟨(f i).val, hi⟩, _⟩)).1).val = (f i).val; simp
    · rw [FISet.shiftEmb_natAdd]; apply Fin.ext; change n + ((f i).val - n) = (f i).val; omega
  exact ⟨S.card, Finset.card_image_le.trans (by
      rw [Finset.card_attach]; simpa using Finset.card_le_univ T),
    ⟨hfun, fun i j hij ↦ f.injective (by rw [← hfactor i, ← hfactor j, hij])⟩,
    g, Function.Embedding.ext hfactor⟩

/-- Shifting unconditionally preserves finite generation of $\mathrm{FI}$-modules. -/
theorem isFinitelyGenerated_shift (k : ℕ) (hM : M.IsFinitelyGenerated) :
    (M.shift k).IsFinitelyGenerated := by
  classical
  obtain ⟨S, hS⟩ := hM
  refine ⟨S.biUnion fun p ↦ (Finset.range (p.1 + 1)).biUnion fun r ↦
    (Finset.univ : Finset (Fin p.1 ↪ Fin (r + k))).image fun h ↦ ⟨r, M.map h p.2⟩,
    fun n ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hsub : Submodule.span ((A.shift k).obj n)
      {y : (M.shift k).obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin (n + k), M.map f p.2 = y} = ⊤ :=
    hS (n + k)
  refine Submodule.span_mono ?_ (by rw [hsub]; exact Submodule.mem_top)
  rintro _ ⟨p, hp, f, rfl⟩
  obtain ⟨r, hrm, h, g, hhg⟩ := exists_shift_factor k f
  refine ⟨⟨r, M.map h p.2⟩, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
    ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrm),
      Finset.mem_image_of_mem _ (Finset.mem_univ h)⟩⟩, g, ?_⟩
  change M.map (FISet.shiftEmb k g) (M.map h p.2) = M.map f p.2; rw [← M.map_comp_apply, hhg]
end Basic

section Restriction
variable {R : Type u} [CommRing R] {A : FIAlgebra.{u, v} R} {B : FIAlgebra.{u, w} R}
/-- An $\mathrm{FI}$-algebra $A$ viewed as a regular $\mathrm{FI}$-module over itself. -/
def ofSelf (A : FIAlgebra.{u, v} R) : Mod.{u, v, v} A :=
  ⟨A.obj, fun n ↦ (A.instCommRing n).toAddCommGroup, fun _ ↦ Semiring.toModule,
   fun f ↦ (A.map f).toAddMonoidHom, fun f a x ↦ map_mul (A.map f) a x,
   fun n ↦ by ext x; exact A.map_id_apply n x, fun g f ↦ by ext x; exact A.map_comp_apply g f x⟩

lemma ofSelf_obj (A : FIAlgebra.{u, v} R) (n : ℕ) : (ofSelf A).obj n = A.obj n := rfl

@[simp, grind =] lemma ofSelf_map (A : FIAlgebra.{u, v} R) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : A.obj m) : (ofSelf A).map f x = A.map f x := rfl

lemma annihilator_ofSelf (A : FIAlgebra.{u, v} R) (n : ℕ) : (ofSelf A).annihilator n = ⊥ := by
  ext a; rw [mem_annihilator_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ mul_one a ▸ (show a * (1 : A.obj n) = 0 from h (1 : A.obj n)),
    fun ha x ↦ by let x' : A.obj n := x; change a * x' = 0; rw [ha, zero_mul]⟩

/-- Every $\mathrm{FI}$-algebra $A$ is cyclic (generated by `⟨0, 1⟩`) over itself. -/
theorem isFinitelyGenerated_ofSelf (A : FIAlgebra.{u, v} R) : (ofSelf A).IsFinitelyGenerated := by
  let one₀ : (ofSelf A).obj 0 := (1 : A.obj 0)
  refine ⟨{⟨0, one₀⟩}, fun n ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  let oneₙ : (ofSelf A).obj n := (1 : A.obj n); let r : A.obj n := x
  exact (show r • oneₙ = x from mul_one r) ▸ Submodule.smul_mem _ r (Submodule.subset_span
    ⟨⟨0, one₀⟩, Finset.mem_singleton_self _, Fin.castLEEmb (Nat.zero_le n), map_one (A.map _)⟩)

/-- Scalar restriction along $\varphi : A \to B$, viewing $B$ as an $A$-module. -/
def ofHom (φ : FIAlgebra.Hom A B) : Mod.{u, v, w} A :=
  ⟨B.obj, fun n ↦ (B.instCommRing n).toAddCommGroup,
   fun n ↦ Module.compHom (B.obj n) (φ.toFun n).toRingHom, fun f ↦ (B.map f).toAddMonoidHom,
   fun f a x ↦ by
     change B.map f (φ.toFun _ a * x) = φ.toFun _ (A.map f a) * B.map f x
     rw [map_mul, φ.naturality],
   fun n ↦ by ext x; exact B.map_id_apply n x, fun g f ↦ by ext x; exact B.map_comp_apply g f x⟩

lemma ofHom_obj (φ : FIAlgebra.Hom A B) (n : ℕ) : (ofHom φ).obj n = B.obj n := rfl

@[simp, grind =] lemma ofHom_map (φ : FIAlgebra.Hom A B) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : B.obj m) : (ofHom φ).map f x = B.map f x := rfl

lemma shift_ofHom (k : ℕ) (φ : FIAlgebra.Hom A B) : (ofHom φ).shift k = ofHom (φ.shift k) := rfl

@[simp, grind =] lemma annihilator_ofHom (φ : FIAlgebra.Hom A B) (n : ℕ) :
    (ofHom φ).annihilator n = φ.ker.carrier n := by
  ext a; rw [mem_annihilator_iff, Hom.mem_ker_iff]
  exact ⟨fun h ↦ mul_one (φ.toFun n a) ▸ (show φ.toFun n a * 1 = 0 from h (1 : B.obj n)),
    fun ha x ↦ by let x' : B.obj n := x; change φ.toFun n a * x' = 0; rw [ha, zero_mul]⟩

/-- Restriction along a degreewise surjective morphism yields a cyclic $A$-module. -/
theorem isFinitelyGenerated_ofHom_of_surjective (φ : FIAlgebra.Hom A B)
    (hφ : ∀ n, Function.Surjective (φ.toFun n)) : (ofHom φ).IsFinitelyGenerated := by
  let one₀ : (ofHom φ).obj 0 := (1 : B.obj 0)
  refine ⟨{⟨0, one₀⟩}, fun n ↦ eq_top_iff.mpr fun b _ ↦ ?_⟩
  let b' : B.obj n := b; let oneₙ : (ofHom φ).obj n := (1 : B.obj n)
  obtain ⟨a, ha⟩ := hφ n b'
  exact (show a • oneₙ = b from show φ.toFun n a * 1 = b' by rw [mul_one, ha]) ▸
    Submodule.smul_mem _ a (Submodule.subset_span
      ⟨⟨0, one₀⟩, Finset.mem_singleton_self _, Fin.castLEEmb (Nat.zero_le n), map_one (B.map _)⟩)

/-- The quotient $\mathrm{FI}$-algebra $A / I$ viewed as an $\mathrm{FI}$-module over $A$. -/
def ofQuotient (A : FIAlgebra.{u, v} R) (I : FIIdeal A) : Mod.{u, v, v} A :=
  ofHom (A.quotientMk I)

lemma ofQuotient_def (A : FIAlgebra.{u, v} R) (I : FIIdeal A) :
    ofQuotient A I = ofHom (A.quotientMk I) := rfl

lemma ofQuotient_obj (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    (ofQuotient A I).obj n = (A.obj n ⧸ I.carrier n) := rfl

@[simp, grind =] lemma annihilator_ofQuotient (A : FIAlgebra.{u, v} R) (I : FIIdeal A) (n : ℕ) :
    (ofQuotient A I).annihilator n = I.carrier n := by
  rw [ofQuotient_def, annihilator_ofHom, ker_quotientMk]

/-- Every quotient $\mathrm{FI}$-module $A / I$ is cyclic (generated by `⟨0, 1⟩`). -/
theorem isFinitelyGenerated_ofQuotient (A : FIAlgebra.{u, v} R) (I : FIIdeal A) :
    (ofQuotient A I).IsFinitelyGenerated :=
  isFinitelyGenerated_ofHom_of_surjective (A.quotientMk I) (A.quotientMk_surjective I)
end Restriction
end Mod

/-! ### Canonical Polynomial $\mathrm{FI}$-Algebras and the Linear Collapse Morphism -/

section Polynomial
variable (R : Type u) [CommRing R]
/-- The polynomial $\mathrm{FI}$-algebra $n \mapsto R[X_n]$ for an $\mathrm{FI}$-set $X$. -/
noncomputable def mvPolynomial (X : FISet.{v}) : FIAlgebra.{u, max u v} R :=
  ⟨fun n ↦ MvPolynomial (X.obj n) R, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
   fun f ↦ MvPolynomial.rename (X.map f),
   fun n ↦ by rw [show X.map (Function.Embedding.refl (Fin n)) = id from funext (X.map_id n),
     MvPolynomial.rename_id],
   fun g f ↦ by rw [show X.map (f.trans g) = X.map g ∘ X.map f from funext (X.map_comp g f)]
                ext v; simp [MvPolynomial.rename_X]⟩

@[simp, grind =] lemma mvPolynomial_obj (X : FISet.{v}) (n : ℕ) :
    (mvPolynomial R X).obj n = MvPolynomial (X.obj n) R := rfl

@[simp, grind =] lemma mvPolynomial_map (X : FISet.{v}) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (mvPolynomial R X).map f = MvPolynomial.rename (X.map f) := rfl

/-- The standard polynomial $\mathrm{FI}$-algebra $B_\bullet$: $B_n = R[x_0, \dots, x_{n-1}]$. -/
noncomputable def stdPoly : FIAlgebra.{u, u} R := mvPolynomial R FISet.fin

lemma stdPoly_def : stdPoly R = mvPolynomial R FISet.fin := rfl

@[simp, grind =] lemma stdPoly_obj (n : ℕ) : (stdPoly R).obj n = MvPolynomial (Fin n) R := rfl

@[simp, grind =] lemma stdPoly_map {m n : ℕ} (f : Fin m ↪ Fin n) :
    (stdPoly R).map f = MvPolynomial.rename f := rfl

/-- The $d$-fold polynomial tensor power $(B^{\otimes d})_\bullet$:
$R[\mathrm{Fin}\,d \times \mathrm{Fin}\,n]$. -/
noncomputable def piTensorPower (d : ℕ) : FIAlgebra.{u, u} R :=
  ⟨fun n ↦ MvPolynomial (Fin d × Fin n) R, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
   fun f ↦ MvPolynomial.rename (Prod.map id f),
   fun n ↦ by rw [show Prod.map (id : Fin d → Fin d) (Function.Embedding.refl (Fin n)) = id
     by funext ⟨_, _⟩; rfl, MvPolynomial.rename_id],
   fun _ _ ↦ by ext ⟨_, _⟩; simp [MvPolynomial.rename_X]⟩

@[simp, grind =] lemma piTensorPower_obj (d n : ℕ) :
    (piTensorPower R d).obj n = MvPolynomial (Fin d × Fin n) R := rfl

@[simp, grind =] lemma piTensorPower_map (d : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (piTensorPower R d).map f = MvPolynomial.rename (Prod.map id f) := rfl

/-- Canonical isomorphism `piTensorPower R d ≅ mvPolynomial R (const (Fin d) × fin)`. -/
noncomputable def piTensorPowerIsoProd (d : ℕ) :
    Iso (piTensorPower R d) (mvPolynomial R ((FISet.const (Fin d)).prod FISet.fin)) :=
  ⟨fun _ ↦ AlgEquiv.refl, fun f p ↦
    congrArg (fun g ↦ MvPolynomial.rename g (p : MvPolynomial (Fin d × Fin _) R))
      (by funext ⟨_, _⟩; rfl)⟩

/-- Canonical isomorphism `piTensorPower R 1 ≅ stdPoly R`. -/
noncomputable def piTensorPowerOneIso : Iso (piTensorPower R 1) (stdPoly R) :=
  ⟨fun n ↦ MvPolynomial.renameEquiv R (Equiv.uniqueProd (Fin n) (Fin 1)), fun f p ↦
    (MvPolynomial.rename_rename (Prod.map id f) (Equiv.uniqueProd _ _)
      (p : MvPolynomial (Fin 1 × Fin _) R)).trans
      (MvPolynomial.rename_rename (Equiv.uniqueProd _ _) f
        (p : MvPolynomial (Fin 1 × Fin _) R)).symm⟩

/-- At degree $0$, `(piTensorPower R d).obj 0` is canonically isomorphic to $R$. -/
noncomputable def piTensorPowerZeroEquiv (d : ℕ) : (piTensorPower R d).obj 0 ≃ₐ[R] R :=
  MvPolynomial.isEmptyAlgEquiv R (Fin d × Fin 0)

/-- Degreewise equivalence identifying the $k$-shift of `piTensorPower R d` with polynomials
over $R[\mathrm{Fin}\,d \times \mathrm{Fin}\,k]$. -/
noncomputable def piTensorPowerShiftObjEquiv (d k n : ℕ) :
    ((piTensorPower R d).shift k).obj n ≃ₐ[R]
      MvPolynomial (Fin d × Fin n) (MvPolynomial (Fin d × Fin k) R) :=
  (MvPolynomial.renameEquiv R
    ((Equiv.prodCongrRight fun _ : Fin d ↦ finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib (Fin d) (Fin n) (Fin k)))).trans
    (MvPolynomial.sumAlgEquiv R (Fin d × Fin n) (Fin d × Fin k))

/-- Constant polynomial $\mathrm{FI}$-algebra $n \mapsto R[y_0, \dots, y_{c-1}]$. -/
noncomputable def constPoly (c : ℕ) : FIAlgebra.{u, u} R := mvPolynomial R (FISet.const (Fin c))

@[simp, grind =] lemma constPoly_obj (c n : ℕ) :
    (constPoly R c).obj n = MvPolynomial (Fin c) R := rfl

@[simp, grind =] lemma constPoly_map (c : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (constPoly R c).map f = AlgHom.id R (MvPolynomial (Fin c) R) := MvPolynomial.rename_id

/-- Vertex-linear polynomial $\mathrm{FI}$-algebra
$n \mapsto R[(\mathrm{Fin}\,a \times \mathrm{Fin}\,n) \oplus \mathrm{Fin}\,c]$. -/
noncomputable def linearVertexPoly (a c : ℕ) : FIAlgebra.{u, u} R :=
  ⟨fun n ↦ MvPolynomial ((Fin a × Fin n) ⊕ Fin c) R, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
   fun f ↦ MvPolynomial.rename (Sum.map (Prod.map id f) id),
   fun n ↦ by rw [show Sum.map (Prod.map (id : Fin a → Fin a) (Function.Embedding.refl (Fin n)))
     (id : Fin c → Fin c) = id by funext x; rcases x with ⟨_, _⟩ | _ <;> rfl,
     MvPolynomial.rename_id],
   fun _ _ ↦ by ext x; rcases x with ⟨_, _⟩ | _ <;> simp [MvPolynomial.rename_X]⟩

@[simp, grind =] lemma linearVertexPoly_obj (a c n : ℕ) :
    (linearVertexPoly R a c).obj n = MvPolynomial ((Fin a × Fin n) ⊕ Fin c) R := rfl

@[simp, grind =] lemma linearVertexPoly_map (a c : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (linearVertexPoly R a c).map f = MvPolynomial.rename (Sum.map (Prod.map id f) id) := rfl

/-- Variable-collapsing index map `(Fin (a + c) × Fin n) → (Fin a × Fin n) ⊕ Fin c`. -/
def linearCollapseIdx (a c n : ℕ) (p : Fin (a + c) × Fin n) : (Fin a × Fin n) ⊕ Fin c :=
  match finSumFinEquiv.symm p.1 with
  | Sum.inl j => Sum.inl (j, p.2)
  | Sum.inr k => Sum.inr k

@[simp, grind =] lemma linearCollapseIdx_castAdd (a c n : ℕ) (j : Fin a) (i : Fin n) :
    linearCollapseIdx a c n (Fin.castAdd c j, i) = Sum.inl (j, i) := by simp [linearCollapseIdx]

@[simp, grind =] lemma linearCollapseIdx_natAdd (a c n : ℕ) (k : Fin c) (i : Fin n) :
    linearCollapseIdx a c n (Fin.natAdd a k, i) = Sum.inr k := by simp [linearCollapseIdx]

/-- Canonical variable-collapsing morphism
$(B^{\otimes(a + c)})_\bullet \to R[(\mathrm{Fin}\,a \times \mathrm{Fin}\,\bullet) \oplus
\mathrm{Fin}\,c]$. -/
noncomputable def linearCollapseHom (a c : ℕ) :
    Hom (piTensorPower R (a + c)) (linearVertexPoly R a c) :=
  ⟨fun n ↦ MvPolynomial.rename (linearCollapseIdx a c n), fun f p ↦
    (MvPolynomial.rename_rename _ _ (p : MvPolynomial _ R)).trans
      ((congrArg (fun g ↦ MvPolynomial.rename g (p : MvPolynomial _ R)) (by
          funext ⟨r, i⟩; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r <;> simp)).trans
        (MvPolynomial.rename_rename _ _ (p : MvPolynomial _ R)).symm)⟩

@[simp, grind =] lemma linearCollapseHom_toFun (a c n : ℕ) :
    (linearCollapseHom R a c).toFun n = MvPolynomial.rename (linearCollapseIdx a c n) := rfl

/-- `linearCollapseHom R a c` is surjective in every positive degree $n \ge 1$. -/
theorem surjective_linearCollapseHom_of_pos (a c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective ((linearCollapseHom R a c).toFun n) :=
  MvPolynomial.rename_surjective _ fun v ↦ match v with
    | Sum.inl (j, i) => ⟨(Fin.castAdd c j, i), linearCollapseIdx_castAdd a c n j i⟩
    | Sum.inr k => ⟨(Fin.natAdd a k, ⟨0, hn⟩), linearCollapseIdx_natAdd a c n k ⟨0, hn⟩⟩

/-- When $c = 0$, `linearCollapseHom R a 0` is surjective in every degree. -/
theorem surjective_linearCollapseHom_of_zero_right (a n : ℕ) :
    Function.Surjective ((linearCollapseHom R a 0).toFun n) :=
  MvPolynomial.rename_surjective _ fun v ↦ match v with
    | Sum.inl (j, i) => ⟨(Fin.castAdd 0 j, i), linearCollapseIdx_castAdd a 0 n j i⟩
    | Sum.inr k => Fin.elim0 k

/-- Degree-$0$ obstruction: if $R$ is nontrivial and $c \ge 1$, `linearCollapseHom` is not
surjective at $n = 0$. -/
theorem not_surjective_linearCollapseHom_zero [Nontrivial R] (a : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    ¬ Function.Surjective ((linearCollapseHom R a c).toFun 0) := by
  intro hsurj; let k₀ : Fin c := ⟨0, hc⟩
  obtain ⟨p, hp⟩ := hsurj (MvPolynomial.X (Sum.inr k₀))
  let q : MvPolynomial (Fin (a + c) × Fin 0) R := p
  have hp' : MvPolynomial.rename (linearCollapseIdx a c 0) q = MvPolynomial.X (Sum.inr k₀) := hp
  rw [MvPolynomial.eq_C_of_isEmpty q, MvPolynomial.rename_C] at hp'
  have hcoeff := congrArg (fun r : MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R ↦
    r.coeff (Finsupp.single (Sum.inr k₀) 1)) hp'
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X] at hcoeff
  have hne : (0 : ((Fin a × Fin 0) ⊕ Fin c) →₀ ℕ) ≠ Finsupp.single (Sum.inr k₀) 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp only [ite_eq_right hne, ↓reduceIte] at hcoeff; exact zero_ne_one hcoeff

/-- Sharp characterization of surjectivity of `linearCollapseHom R a c` in degree $n$. -/
theorem surjective_linearCollapseHom_iff [Nontrivial R] (a c n : ℕ) :
    Function.Surjective ((linearCollapseHom R a c).toFun n) ↔ 1 ≤ n ∨ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (surjective_linearCollapseHom_of_pos R a c)
    (fun hc ↦ hc ▸ surjective_linearCollapseHom_of_zero_right R a n)⟩
  by_contra hnc; push Not at hnc; cases Nat.lt_one_iff.mp hnc.1
  exact not_surjective_linearCollapseHom_zero R a (Nat.pos_of_ne_zero hnc.2) h

/-- Exact kernel of `linearCollapseHom R a c` at every degree $n$. -/
theorem ker_linearCollapseHom (a c n : ℕ) :
    (linearCollapseHom R a c).ker.carrier n =
      Ideal.span {p : MvPolynomial (Fin (a + c) × Fin n) R |
        ∃ (k : Fin c) (i j : Fin n),
          p = MvPolynomial.X (Fin.natAdd a k, i) - MvPolynomial.X (Fin.natAdd a k, j)} := by
  change RingHom.ker (MvPolynomial.rename (linearCollapseIdx a c n)) = _
  set J : Ideal (MvPolynomial (Fin (a + c) × Fin n) R) :=
    Ideal.span {p | ∃ (k : Fin c) (i j : Fin n),
      p = MvPolynomial.X (Fin.natAdd a k, i) - MvPolynomial.X (Fin.natAdd a k, j)}
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨k, i, j, hEq⟩ ↦ hEq ▸ by
    change MvPolynomial.rename (linearCollapseIdx a c n) _ = 0
    simp [map_sub, MvPolynomial.rename_X])
  cases n with
  | zero =>
    intro p hp; have hp' : MvPolynomial.rename (linearCollapseIdx a c 0) p = 0 := hp
    have hpC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.eq_C_of_isEmpty p
    rw [hpC, MvPolynomial.rename_C] at hp'
    have hc0 : p.coeff 0 = 0 :=
      MvPolynomial.C_injective ((Fin a × Fin 0) ⊕ Fin c) R (by simpa using hp')
    rw [hpC, hc0, map_zero]; exact Submodule.zero_mem _
  | succ m =>
    let sec : (Fin a × Fin (m + 1)) ⊕ Fin c → Fin (a + c) × Fin (m + 1)
      | Sum.inl (j, i) => (Fin.castAdd c j, i)
      | Sum.inr k => (Fin.natAdd a k, 0)
    have hmk : (Ideal.Quotient.mkₐ R J).comp
        (MvPolynomial.rename (sec ∘ linearCollapseIdx a c (m + 1))) = Ideal.Quotient.mkₐ R J := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Function.comp_apply]
      exact Fin.addCases (fun _ ↦ by simp [sec])
        (fun k ↦ by simp only [linearCollapseIdx_natAdd, sec]
                    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨k, 0, i, rfl⟩)) r
    intro p hp; have hp' : MvPolynomial.rename (linearCollapseIdx a c (m + 1)) p = 0 := hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ R J p = 0
    rw [← hmk, AlgHom.comp_apply, ← MvPolynomial.rename_rename, hp', map_zero, map_zero]

/-- Tail first isomorphism theorem for `linearCollapseHom` from degree $1$. -/
noncomputable def linearCollapseQuotKerTailIso (a c : ℕ) :
    TailIsoFrom 1 ((piTensorPower R (a + c)).quotient (linearCollapseHom R a c).ker)
      (linearVertexPoly R a c) :=
  (linearCollapseHom R a c).quotientKerTailIso fun hn ↦
    surjective_linearCollapseHom_of_pos R a c hn

/-- When $R$ is nontrivial and $c \ge 1$, `Mod.ofHom (linearCollapseHom R a c)` is not finitely
generated over $\mathbb{N}$. -/
theorem not_isFinitelyGenerated_ofHom_linearCollapseHom [Nontrivial R] (a : ℕ) {c : ℕ}
    (hc : 1 ≤ c) : ¬ (Mod.ofHom (linearCollapseHom R a c)).IsFinitelyGenerated := by
  classical
  rintro ⟨S, hS⟩; let k₀ : Fin c := ⟨0, hc⟩
  let maxDeg (p : MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R) : ℕ :=
    p.support.sup fun d ↦ d (Sum.inr k₀)
  let T : Finset (MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R) :=
    S.biUnion fun p ↦ (Finset.univ : Finset (Fin p.1 ↪ Fin 0)).image fun f ↦
      (Mod.ofHom (linearCollapseHom R a c)).map f p.2
  let N : ℕ := T.sup maxDeg + 1
  let mono : ((Fin a × Fin 0) ⊕ Fin c) →₀ ℕ := Finsupp.single (Sum.inr k₀) N
  let coeffHom : (Mod.ofHom (linearCollapseHom R a c)).obj 0 →+ R :=
    MvPolynomial.coeffAddMonoidHom mono
  have hzero : ∀ q ∈ Submodule.span ((piTensorPower R (a + c)).obj 0)
      {y : (Mod.ofHom (linearCollapseHom R a c)).obj 0 | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin 0,
        (Mod.ofHom (linearCollapseHom R a c)).map f p.2 = y}, coeffHom q = 0 := fun q hq ↦
    Submodule.span_induction (fun _ ⟨p, hp, f, hEq⟩ ↦ hEq ▸ by
        by_contra hne
        let y : MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R :=
          (Mod.ofHom (linearCollapseHom R a c)).map f p.2
        have h1 : mono (Sum.inr k₀) ≤ maxDeg y :=
          Finset.le_sup (f := fun d : _ →₀ ℕ ↦ d (Sum.inr k₀)) (Finsupp.mem_support_iff.mpr hne)
        have h2 : maxDeg y ≤ T.sup maxDeg := Finset.le_sup (f := maxDeg)
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ f)⟩)
        have hval : mono (Sum.inr k₀) = N := Finsupp.single_eq_same; omega)
      (map_zero coeffHom) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by
        let r' : MvPolynomial (Fin (a + c) × Fin 0) R := r
        let u' : MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R := u
        change (MvPolynomial.rename (linearCollapseIdx a c 0) r' * u').coeff mono = 0
        rw [MvPolynomial.eq_C_of_isEmpty r', MvPolynomial.rename_C, MvPolynomial.coeff_C_mul]
        exact mul_eq_zero_of_right _ hu) hq
  let tgt : (Mod.ofHom (linearCollapseHom R a c)).obj 0 := MvPolynomial.X (Sum.inr k₀) ^ N
  have h0 : (MvPolynomial.X (Sum.inr k₀) ^ N :
      MvPolynomial ((Fin a × Fin 0) ⊕ Fin c) R).coeff mono = 0 :=
    hzero tgt (hS 0 ▸ Submodule.mem_top)
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h0
  exact one_ne_zero h0

/-- Sharp equivalence: `Mod.ofHom (linearCollapseHom R a c)` is finitely generated iff $c = 0$. -/
theorem isFinitelyGenerated_ofHom_linearCollapseHom_iff [Nontrivial R] (a c : ℕ) :
    (Mod.ofHom (linearCollapseHom R a c)).IsFinitelyGenerated ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Mod.isFinitelyGenerated_ofHom_of_surjective
    (linearCollapseHom R a 0) (surjective_linearCollapseHom_of_zero_right R a)⟩
  by_contra hc
  exact not_isFinitelyGenerated_ofHom_linearCollapseHom R a (Nat.pos_of_ne_zero hc) h

/-- Unconditional finite generation after a $1$-shift: for all $a, c \in \mathbb{N}$,
`(Mod.ofHom (linearCollapseHom R a c)).shift 1` is cyclic (generated by `⟨0, 1⟩`). -/
theorem isFinitelyGenerated_shift_ofHom_linearCollapseHom (a c : ℕ) :
    ((Mod.ofHom (linearCollapseHom R a c)).shift 1).IsFinitelyGenerated :=
  Mod.isFinitelyGenerated_ofHom_of_surjective ((linearCollapseHom R a c).shift 1)
    fun n ↦ surjective_linearCollapseHom_of_pos R a c (Nat.succ_pos n)
end Polynomial

/-! ### Concrete Separation and Non-Vacuity Witnesses -/

section DegZeroWitness
variable {R : Type u} [CommRing R]
/-- The degree-$0$ torsion $\mathrm{FI}$-module $A / I_{\ge 1}$: cyclic, nontrivial at $0$, and
zero in every degree $n \ge 1$. -/
def degZeroTorsionMod (A : FIAlgebra.{u, v} R) : Mod.{u, v, v} A :=
  Mod.ofQuotient A (FIIdeal.degZero A)

lemma degZeroTorsionMod_def (A : FIAlgebra.{u, v} R) :
    degZeroTorsionMod A = Mod.ofQuotient A (FIIdeal.degZero A) := rfl

lemma isFinitelyGenerated_degZeroTorsionMod (A : FIAlgebra.{u, v} R) :
    (degZeroTorsionMod A).IsFinitelyGenerated :=
  Mod.isFinitelyGenerated_ofQuotient A (FIIdeal.degZero A)

@[simp, grind =] lemma annihilator_degZeroTorsionMod_zero (A : FIAlgebra.{u, v} R) :
    (degZeroTorsionMod A).annihilator 0 = ⊥ :=
  Mod.annihilator_ofQuotient A (FIIdeal.degZero A) 0

@[simp, grind =] lemma annihilator_degZeroTorsionMod_succ (A : FIAlgebra.{u, v} R) (n : ℕ) :
    (degZeroTorsionMod A).annihilator (n + 1) = ⊤ :=
  Mod.annihilator_ofQuotient A (FIIdeal.degZero A) (n + 1)

lemma nontrivial_degZeroTorsionMod_zero (A : FIAlgebra.{u, v} R) [Nontrivial (A.obj 0)] :
    Nontrivial ((degZeroTorsionMod A).obj 0) :=
  Ideal.Quotient.nontrivial_iff.mpr (bot_ne_top (α := Ideal (A.obj 0)))

lemma subsingleton_degZeroTorsionMod_of_pos (A : FIAlgebra.{u, v} R) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton ((degZeroTorsionMod A).obj n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (Mod.annihilator_eq_top_iff (M := degZeroTorsionMod A)).mp
    (annihilator_degZeroTorsionMod_succ A k)
end DegZeroWitness

section SeparationWitnesses
variable (R : Type u) [CommRing R]
/-- `stdPoly R` over itself cannot be generated in positive degrees when $R$ is nontrivial. -/
theorem not_isGeneratedInPositiveDegree_stdPoly [Nontrivial R] :
    ¬ (Mod.ofSelf (stdPoly R)).IsGeneratedInPositiveDegree := by
  have : Nontrivial ((Mod.ofSelf (stdPoly R)).obj 0) :=
    (inferInstance : Nontrivial (MvPolynomial (Fin 0) R))
  exact (Mod.ofSelf (stdPoly R)).not_isGeneratedInPositiveDegree_of_nontrivial_zero

/-- The constant $\mathrm{FI}$-ideal $(X_0, X_1, \dots)$ in `const R (MvPolynomial ℕ R)`. -/
noncomputable def infVarsFIIdeal : FIIdeal (const R (MvPolynomial ℕ R)) :=
  ⟨fun _ ↦ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ R)),
   fun {_ _} _ {_} hx ↦ hx⟩

@[simp, grind =] lemma infVarsFIIdeal_carrier (n : ℕ) :
    (infVarsFIIdeal R).carrier n =
      Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ R)) := rfl

/-- Over any nontrivial commutative ring $R$, `infVarsFIIdeal R` is not finitely generated. -/
theorem not_isFinitelyGenerated_infVarsFIIdeal [Nontrivial R] :
    ¬ (infVarsFIIdeal R).IsFinitelyGenerated := by
  classical
  rintro ⟨S, hS⟩
  let K : ℕ := S.sup (fun p ↦ (p.2 : MvPolynomial ℕ R).vars.sup id) + 1
  let evalK : MvPolynomial ℕ R →ₐ[R] R :=
    MvPolynomial.aeval (fun i : ℕ ↦ if i = K then (1 : R) else 0)
  have heval_mem : ∀ p ∈ S, evalK (p.2 : MvPolynomial ℕ R) = 0 := fun p hp ↦ by
    let q : MvPolynomial ℕ R := p.2
    have hmem : q ∈ Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ R)) := by
      change p.2 ∈ (infVarsFIIdeal R).carrier p.1; rw [hS]; exact FIIdeal.subset_generate _ p.1 hp
    have hconst : MvPolynomial.constantCoeff q = 0 := Submodule.span_induction
      (fun _ ⟨_, hEq⟩ ↦ hEq ▸ by simp) (map_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hmem
    have hK_not : K ∉ q.vars := fun hK ↦ by
      have h1 : K ≤ q.vars.sup id := Finset.le_sup (f := id) hK
      have h2 : q.vars.sup id ≤ S.sup (fun r ↦ (r.2 : MvPolynomial ℕ R).vars.sup id) :=
        Finset.le_sup (f := fun r : Σ _ : ℕ, (const R (MvPolynomial ℕ R)).obj _ ↦
          (r.2 : MvPolynomial ℕ R).vars.sup id) hp
      omega
    simpa [evalK, hconst] using MvPolynomial.aeval_eq_constantCoeff_of_vars (R := R) (S := R)
      (g := fun i : ℕ ↦ if i = K then (1 : R) else 0) (p := q)
      (fun i hi ↦ ite_eq_right (fun hEq : i = K ↦ hK_not (hEq ▸ hi)))
  have hXK : MvPolynomial.X K ∈ Ideal.span
      {y : MvPolynomial ℕ R | ∃ m, ∃ _ : Fin m ↪ Fin 0, ∃ x : MvPolynomial ℕ R,
        ⟨m, x⟩ ∈ S ∧ x = y} :=
    show (MvPolynomial.X K : (const R (MvPolynomial ℕ R)).obj 0) ∈
      (FIIdeal.generateFinset (const R (MvPolynomial ℕ R)) S).carrier 0 from
        hS ▸ Ideal.subset_span ⟨K, rfl⟩
  have hzero : evalK (MvPolynomial.X K) = 0 := Submodule.span_induction
    (fun _ ⟨m, _, x, hx, hEq⟩ ↦ hEq ▸ heval_mem ⟨m, x⟩ hx) (map_zero _)
    (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hXK
  simp [evalK] at hzero

/-- The constant $\mathrm{FI}$-module $n \mapsto (\mathbb{N} \to_0 R)$ over `const R R`. -/
noncomputable def infRankConstMod : Mod (const R R) :=
  ⟨fun _ ↦ ℕ →₀ R, fun _ ↦ inferInstance, fun _ ↦ (inferInstance : Module R (ℕ →₀ R)),
   fun _ ↦ AddMonoidHom.id (ℕ →₀ R), fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma infRankConstMod_obj (n : ℕ) : (infRankConstMod R).obj n = (ℕ →₀ R) := rfl

/-- Over any nontrivial commutative ring $R$, `infRankConstMod R` is not finitely generated. -/
theorem not_isFinitelyGenerated_infRankConstMod [Nontrivial R] :
    ¬ (infRankConstMod R).IsFinitelyGenerated := by
  classical
  rintro ⟨S, hS⟩
  let K : ℕ := S.sup (fun p ↦ (p.2 : ℕ →₀ R).support.sup id) + 1
  let evalK : (infRankConstMod R).obj 0 →+ R := Finsupp.applyAddHom K
  have hzero : ∀ x ∈ Submodule.span ((const R R).obj 0)
      {y : (infRankConstMod R).obj 0 | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin 0,
        (infRankConstMod R).map f p.2 = y}, evalK x = 0 := fun x hx ↦
    Submodule.span_induction (fun _ ⟨p, hp, _, hEq⟩ ↦ hEq ▸ by
        let v : ℕ →₀ R := p.2; change v K = 0; by_contra hne
        have h1 : K ≤ v.support.sup id :=
          Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        have h2 : v.support.sup id ≤ S.sup (fun q ↦ (q.2 : ℕ →₀ R).support.sup id) :=
          Finset.le_sup (f := fun q : Σ _ : ℕ, (infRankConstMod R).obj _ ↦
            (q.2 : ℕ →₀ R).support.sup id) hp
        omega)
      (map_zero evalK) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by
        let r' : R := r; let u' : ℕ →₀ R := u
        have hu' : u' K = 0 := hu; change (r' • u') K = 0; simp [hu']) hx
  let tgt : (infRankConstMod R).obj 0 := Finsupp.single K (1 : R)
  have h0 : (Finsupp.single K (1 : R) : ℕ →₀ R) K = 0 := hzero tgt (hS 0 ▸ Submodule.mem_top)
  simp at h0
end SeparationWitnesses

end FIAlgebra
