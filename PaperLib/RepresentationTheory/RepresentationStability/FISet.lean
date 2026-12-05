module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.Pigeonhole
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Fintype

/-!
# $\mathrm{FI}$-Sets, Morphisms, Finite Generation, and Canonical Constructions

Covariant functors from the skeletal category $\mathrm{FI}$ (objects $\mathrm{Fin}\,n$,
morphisms `Fin m ↪ Fin n`) to `Type u`.

## Main declarations

* `FISet`, `stepEmb`, `stepMap`, `castLEMap`, `instMulActionPerm`, `permEquiv`,
  `map_perm_bijective`, `exists_perm_trans_castLEEmb`, `exists_perm_smul_castLEMap`,
  `exists_perm_smul_stepMap`: core structure, transition maps, and $\mathfrak{S}_n$-action.
* `FISet.Hom`, `FISet.Iso`, `FISet.TailIsoFrom`: morphisms, isomorphisms, and tail isomorphisms.
* `FISubset`, `instCompleteLattice`, `toFISet`, `inclusionHom`, `generate`, `FISet.Hom.range`:
  complete lattice of $\mathrm{FI}$-subsets.
* `IsFiniteDegree`, `IsGeneratedInDegreeLE`, `IsFinitelyGenerated`, `IsInjective`,
  `IsEventuallyInjective`, `isGeneratedInDegreeLE_iff_step_surjective`,
  `isFinitelyGenerated_iff_exists_finite_generate`: finiteness, generation, and injectivity.
* `empty`, `const`, `fin`, `orderedTuple`, `powersetCard`, `quotientTuple`, `sum`, `sigma`,
  `prod`, `shift`, `natCard_orderedTuple`, `natCard_powersetCard`,
  `natCard_quotientTuple_mul_card`, `natCard_quotientTuple`: canonical constructions.
* `powerset`, `collapseAt`: non-finitely-generated and non-injective separation witnesses.
-/

@[expose] public section

universe u v w

/-- An $\mathrm{FI}$-set: a covariant functor from the skeletal category $\mathrm{FI}$
(objects $\mathrm{Fin}\,n$, morphisms `Fin m ↪ Fin n`) to `Type u`. -/
structure FISet : Type (u + 1) where
  /-- The underlying type at degree $n$. -/
  obj : ℕ → Type u
  /-- Functorial action of an injection $f : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n$. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → obj m → obj n
  /-- Identity injections act as the identity map. -/
  map_id : ∀ (n : ℕ) (x : obj n), map (Function.Embedding.refl (Fin n)) x = x
  /-- Composition of injections acts by composition of transition maps. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : obj k),
    map (f.trans g) x = map g (map f x)

attribute [simp, grind =] FISet.map_id FISet.map_comp

namespace FISet

section Basic
variable (X : FISet.{u})

lemma map_comp_apply {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : X.obj k) :
    (X.map g ∘ X.map f) x = X.map (f.trans g) x := (X.map_comp g f x).symm

/-- Canonical one-step embedding $\mathrm{Fin}\,n \hookrightarrow \mathrm{Fin}\,(n + 1)$. -/
def stepEmb (n : ℕ) : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb

lemma stepEmb_def (n : ℕ) : stepEmb n = Fin.castSuccEmb := rfl

@[simp, grind =] lemma stepEmb_apply {n : ℕ} (i : Fin n) : stepEmb n i = i.castSucc := rfl

/-- Canonical one-step transition map $X_n \to X_{n + 1}$. -/
def stepMap (n : ℕ) : X.obj n → X.obj (n + 1) := X.map (stepEmb n)

lemma stepMap_def (n : ℕ) : X.stepMap n = X.map (stepEmb n) := rfl

/-- Order-preserving transition map $X_m \to X_n$ for $m \le n$. -/
def castLEMap {m n : ℕ} (h : m ≤ n) : X.obj m → X.obj n := X.map (Fin.castLEEmb h)

lemma castLEMap_def {m n : ℕ} (h : m ≤ n) : X.castLEMap h = X.map (Fin.castLEEmb h) := rfl

@[simp, grind =] lemma castLEMap_refl (n : ℕ) (x : X.obj n) : X.castLEMap (le_refl n) x = x := by
  rw [castLEMap, show Fin.castLEEmb (le_refl n) = Function.Embedding.refl _ by ext; rfl, X.map_id]

@[simp, grind =] lemma castLEMap_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) (x : X.obj k) :
    X.castLEMap h₂ (X.castLEMap h₁ x) = X.castLEMap (h₁.trans h₂) x := by
  rw [castLEMap, castLEMap, ← X.map_comp]; congr 1

@[simp, grind =] lemma castLEMap_succ (n : ℕ) (x : X.obj n) :
    X.castLEMap (Nat.le_succ n) x = X.stepMap n x :=
  congrArg (fun e ↦ X.map e x) (Function.Embedding.ext fun _ ↦ rfl)

/-- The symmetric group $\mathfrak{S}_n$ acts on $X_n$ via functorial transport. -/
instance instMulActionPerm (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (X.obj n) where
  smul σ x := X.map σ.toEmbedding x
  one_smul x := by
    change X.map (1 : Equiv.Perm (Fin n)).toEmbedding x = x
    rw [show (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ by ext; rfl, X.map_id]
  mul_smul σ τ x := by
    change X.map (σ * τ).toEmbedding x = X.map σ.toEmbedding (X.map τ.toEmbedding x)
    rw [show (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding by ext; rfl, X.map_comp]

lemma smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) : σ • x = X.map σ.toEmbedding x := rfl

@[simp, grind =] lemma map_toEmbedding {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) :
    X.map σ.toEmbedding x = σ • x := rfl

lemma map_perm_left {m n : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m ↪ Fin n) (x : X.obj m) :
    X.map (σ.toEmbedding.trans f) x = X.map f (σ • x) := X.map_comp f σ.toEmbedding x

lemma map_perm_right {m n : ℕ} (f : Fin m ↪ Fin n) (τ : Equiv.Perm (Fin n)) (x : X.obj m) :
    X.map (f.trans τ.toEmbedding) x = τ • X.map f x := X.map_comp τ.toEmbedding f x

/-- The bijection $X_n \simeq X_n$ induced by a permutation $\sigma \in \mathfrak{S}_n$. -/
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : X.obj n ≃ X.obj n :=
  ⟨X.map σ.toEmbedding, X.map σ⁻¹.toEmbedding,
   fun x ↦ by change σ⁻¹ • (σ • x) = x; rw [← mul_smul, inv_mul_cancel, one_smul],
   fun x ↦ by change σ • (σ⁻¹ • x) = x; rw [← mul_smul, mul_inv_cancel, one_smul]⟩

@[simp, grind =] lemma permEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) :
    X.permEquiv σ x = σ • x := rfl

@[simp, grind =] lemma permEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) :
    (X.permEquiv σ).symm x = σ⁻¹ • x := rfl

/-- Permutations induce bijections on each degree $X_n$. -/
theorem map_perm_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (X.map σ.toEmbedding) := (X.permEquiv σ).bijective

/-- Every injection `Fin m ↪ Fin n` factors as `Fin.castLEEmb` followed by a permutation
$\sigma \in \mathfrak{S}_n$. -/
theorem exists_perm_trans_castLEEmb {m n : ℕ} (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), (Fin.castLEEmb (Fin.le_of_embedding f)).trans σ.toEmbedding = f := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb (Fin.le_of_embedding f)) f
    (Fin.castLEEmb (Fin.le_of_embedding f)).injective f.injective
  exact ⟨σ, Function.Embedding.ext hσ⟩

/-- Every transition map `X.map f` equals a permutation translate of `X.castLEMap`. -/
theorem exists_perm_smul_castLEMap {m n : ℕ} (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x : X.obj m,
      X.map f x = σ • X.castLEMap (Fin.le_of_embedding f) x :=
  let ⟨σ, hσ⟩ := exists_perm_trans_castLEEmb f
  ⟨σ, fun x ↦ by rw [← hσ, map_perm_right, castLEMap_def]⟩

/-- Every one-step embedding map `X.map f` equals a permutation translate of `X.stepMap n`. -/
theorem exists_perm_smul_stepMap {n : ℕ} (f : Fin n ↪ Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ x : X.obj n, X.map f x = σ • X.stepMap n x :=
  let ⟨σ, hσ⟩ := X.exists_perm_smul_castLEMap f
  ⟨σ, fun x ↦ by simpa only [castLEMap_succ] using hσ x⟩

end Basic

/-! ### Morphisms, Isomorphisms, and Tail Isomorphisms -/

/-- A morphism of $\mathrm{FI}$-sets (natural transformation $X \to Y$). -/
@[ext] structure Hom (X : FISet.{u}) (Y : FISet.{v}) : Type (max u v) where
  /-- Component map at degree $n$. -/
  toFun : ∀ n, X.obj n → Y.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : X.obj m),
    toFun n (X.map f x) = Y.map f (toFun m x)

namespace Hom
variable {X : FISet.{u}} {Y : FISet.{v}} {Z : FISet.{w}}
/-- The identity morphism on an $\mathrm{FI}$-set. -/
def id (X : FISet.{u}) : Hom X X := ⟨fun _ ↦ _root_.id, fun _ _ ↦ rfl⟩

/-- Composition of $\mathrm{FI}$-set morphisms. -/
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨fun n x ↦ g.toFun n (f.toFun n x), fun h x ↦ by rw [f.naturality, g.naturality]⟩

@[simp, grind =] lemma id_toFun (n : ℕ) (x : X.obj n) : (Hom.id X).toFun n x = x := rfl

@[simp, grind =] lemma comp_toFun (g : Hom Y Z) (f : Hom X Y) (n : ℕ) (x : X.obj n) :
    (g.comp f).toFun n x = g.toFun n (f.toFun n x) := rfl

@[simp] lemma id_comp (f : Hom X Y) : (Hom.id Y).comp f = f := by ext n x; rfl

@[simp] lemma comp_id (f : Hom X Y) : f.comp (Hom.id X) = f := by ext n x; rfl

lemma comp_assoc {W : FISet} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext n x; rfl

@[simp, grind =] lemma map_smul (φ : Hom X Y) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : X.obj n) :
    φ.toFun n (σ • x) = σ • φ.toFun n x := φ.naturality σ.toEmbedding x
end Hom

/-- An isomorphism of $\mathrm{FI}$-sets (natural isomorphism $X \cong Y$). -/
@[ext] structure Iso (X : FISet.{u}) (Y : FISet.{v}) : Type (max u v) where
  /-- Degreewise bijection $X_n \simeq Y_n$. -/
  objEquiv : ∀ n, X.obj n ≃ Y.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : X.obj m),
    objEquiv n (X.map f x) = Y.map f (objEquiv m x)

namespace Iso
variable {X : FISet.{u}} {Y : FISet.{v}} {Z : FISet.{w}}
/-- The identity isomorphism on an $\mathrm{FI}$-set. -/
def refl (X : FISet.{u}) : Iso X X := ⟨fun n ↦ Equiv.refl (X.obj n), fun _ _ ↦ rfl⟩

lemma naturality_symm (e : Iso X Y) {m n : ℕ} (f : Fin m ↪ Fin n) (y : Y.obj m) :
    (e.objEquiv n).symm (Y.map f y) = X.map f ((e.objEquiv m).symm y) :=
  (e.objEquiv n).injective (by rw [Equiv.apply_symm_apply, e.naturality, Equiv.apply_symm_apply])

/-- The inverse isomorphism $Y \cong X$. -/
def symm (e : Iso X Y) : Iso Y X := ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ e.naturality_symm f y⟩

/-- Composition of $\mathrm{FI}$-set isomorphisms. -/
def trans (e₁ : Iso X Y) (e₂ : Iso Y Z) : Iso X Z :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n),
   fun f x ↦ by dsimp; rw [e₁.naturality, e₂.naturality]⟩

/-- The underlying morphism $X \to Y$ of an isomorphism. -/
def toHom (e : Iso X Y) : Hom X Y := ⟨fun n ↦ e.objEquiv n, fun f x ↦ e.naturality f x⟩

@[simp, grind =] lemma refl_objEquiv (n : ℕ) : (refl X).objEquiv n = Equiv.refl (X.obj n) := rfl

@[simp, grind =] lemma symm_objEquiv (e : Iso X Y) (n : ℕ) :
    e.symm.objEquiv n = (e.objEquiv n).symm := rfl

@[simp, grind =] lemma trans_objEquiv (e₁ : Iso X Y) (e₂ : Iso Y Z) (n : ℕ) :
    (e₁.trans e₂).objEquiv n = (e₁.objEquiv n).trans (e₂.objEquiv n) := rfl

@[simp, grind =] lemma toHom_toFun (e : Iso X Y) (n : ℕ) (x : X.obj n) :
    e.toHom.toFun n x = e.objEquiv n x := rfl

lemma natCard_eq (e : Iso X Y) (n : ℕ) : Nat.card (X.obj n) = Nat.card (Y.obj n) :=
  Nat.card_congr (e.objEquiv n)
end Iso

/-- A tail isomorphism between $\mathrm{FI}$-sets $X$ and $Y$ starting at degree $N$. -/
@[ext] structure TailIsoFrom (N : ℕ) (X : FISet.{u}) (Y : FISet.{v}) : Type (max u v) where
  /-- Degreewise bijection $X_n \simeq Y_n$ for $n \ge N$. -/
  objEquiv : ∀ {n : ℕ}, N ≤ n → X.obj n ≃ Y.obj n
  /-- Naturality on degrees $\ge N$. -/
  naturality : ∀ {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n) (x : X.obj m),
    objEquiv (hm.trans (Fin.le_of_embedding f)) (X.map f x) = Y.map f (objEquiv hm x)

namespace TailIsoFrom
variable {N : ℕ} {X : FISet.{u}} {Y : FISet.{v}} {Z : FISet.{w}}
/-- The identity tail isomorphism from degree $N$. -/
def refl (N : ℕ) (X : FISet.{u}) : TailIsoFrom N X X := ⟨fun _ ↦ Equiv.refl _, fun _ _ _ ↦ rfl⟩

lemma naturality_symm (e : TailIsoFrom N X Y) {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n)
    (y : Y.obj m) :
    (e.objEquiv (hm.trans (Fin.le_of_embedding f))).symm (Y.map f y) =
      X.map f ((e.objEquiv hm).symm y) :=
  (e.objEquiv (hm.trans (Fin.le_of_embedding f))).injective
    (by rw [Equiv.apply_symm_apply, e.naturality hm f, Equiv.apply_symm_apply])

/-- The inverse tail isomorphism. -/
def symm (e : TailIsoFrom N X Y) : TailIsoFrom N Y X :=
  ⟨fun hn ↦ (e.objEquiv hn).symm, fun hm f y ↦ e.naturality_symm hm f y⟩

/-- Composition of tail isomorphisms from the same threshold $N$. -/
def trans (e₁ : TailIsoFrom N X Y) (e₂ : TailIsoFrom N Y Z) : TailIsoFrom N X Z :=
  ⟨fun hn ↦ (e₁.objEquiv hn).trans (e₂.objEquiv hn),
   fun hm f x ↦ by dsimp; rw [e₁.naturality hm f x, e₂.naturality hm f]⟩

/-- Restricting a tail isomorphism from threshold $N$ to $N' \ge N$. -/
def mono {N' : ℕ} (e : TailIsoFrom N X Y) (h : N ≤ N') : TailIsoFrom N' X Y :=
  ⟨fun hn ↦ e.objEquiv (h.trans hn), fun hm f x ↦ e.naturality (h.trans hm) f x⟩

/-- Promoting a global isomorphism to a tail isomorphism from any degree $N$. -/
def ofIso (N : ℕ) (e : Iso X Y) : TailIsoFrom N X Y :=
  ⟨fun {n} _ ↦ e.objEquiv n, fun _ f x ↦ e.naturality f x⟩

@[simp, grind =] lemma refl_objEquiv {n : ℕ} (hn : N ≤ n) :
    (refl N X).objEquiv hn = Equiv.refl (X.obj n) := rfl

@[simp, grind =] lemma symm_objEquiv (e : TailIsoFrom N X Y) {n : ℕ} (hn : N ≤ n) :
    e.symm.objEquiv hn = (e.objEquiv hn).symm := rfl

@[simp, grind =] lemma trans_objEquiv (e₁ : TailIsoFrom N X Y) (e₂ : TailIsoFrom N Y Z)
    {n : ℕ} (hn : N ≤ n) :
    (e₁.trans e₂).objEquiv hn = (e₁.objEquiv hn).trans (e₂.objEquiv hn) := rfl

@[simp, grind =] lemma mono_objEquiv {N' : ℕ} (e : TailIsoFrom N X Y) (h : N ≤ N') {n : ℕ}
    (hn : N' ≤ n) : (e.mono h).objEquiv hn = e.objEquiv (h.trans hn) := rfl

@[simp, grind =] lemma ofIso_objEquiv (N : ℕ) (e : Iso X Y) {n : ℕ} (hn : N ≤ n) :
    (ofIso N e).objEquiv hn = e.objEquiv n := rfl

lemma natCard_eq (e : TailIsoFrom N X Y) {n : ℕ} (hn : N ≤ n) :
    Nat.card (X.obj n) = Nat.card (Y.obj n) := Nat.card_congr (e.objEquiv hn)
end TailIsoFrom
end FISet

/-! ### $\mathrm{FI}$-Subsets and the Complete Lattice Structure -/

/-- An $\mathrm{FI}$-subset of $X$: a degreewise family of subsets closed under all
$\mathrm{FI}$-transition maps. -/
@[ext] structure FISubset (X : FISet.{u}) : Type u where
  /-- Degree-$n$ carrier subset of $X_n$. -/
  carrier : ∀ n, Set (X.obj n)
  /-- Closure under all injections `Fin m ↪ Fin n`. -/
  map_mem : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) {x : X.obj m},
    x ∈ carrier m → X.map f x ∈ carrier n

namespace FISubset
variable {X : FISet.{u}}

lemma smul_mem (S : FISubset X) {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : X.obj n}
    (hx : x ∈ S.carrier n) : σ • x ∈ S.carrier n := S.map_mem σ.toEmbedding hx

/-- Complete lattice structure on $\mathrm{FI}$-subsets of $X$, ordered degreewise by inclusion. -/
instance instCompleteLattice : CompleteLattice (FISubset X) where
  le S T := ∀ n, S.carrier n ⊆ T.carrier n
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := FISubset.ext (funext fun n ↦ Set.Subset.antisymm (h₁ n) (h₂ n))
  bot := ⟨fun _ ↦ ∅, fun {_ _} _ {_} hx ↦ hx.elim⟩
  bot_le _ _ := Set.empty_subset _
  top := ⟨fun _ ↦ Set.univ, fun {_ _} _ {_} _ ↦ trivial⟩
  le_top _ _ := Set.subset_univ _
  inf S T := ⟨fun n ↦ S.carrier n ∩ T.carrier n,
    fun {_ _} f {_} hx ↦ ⟨S.map_mem f hx.1, T.map_mem f hx.2⟩⟩
  inf_le_left _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ n := Set.subset_inter (h₁ n) (h₂ n)
  sup S T := ⟨fun n ↦ S.carrier n ∪ T.carrier n, fun {_ _} f {_} hx ↦
    hx.elim (fun h ↦ Or.inl (S.map_mem f h)) (fun h ↦ Or.inr (T.map_mem f h))⟩
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ n := Set.union_subset (h₁ n) (h₂ n)
  sSup 𝒮 := ⟨fun n ↦ ⋃ S ∈ 𝒮, S.carrier n, fun {_ _} f {_} hx ↦
    let ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp hx; Set.mem_biUnion hS (S.map_mem f hxS)⟩
  isLUB_sSup 𝒮 :=
    ⟨fun S hS n ↦ Set.subset_biUnion_of_mem (u := fun T : FISubset X ↦ T.carrier n) hS,
     fun _ hT n ↦ Set.iUnion₂_subset fun S hS ↦ hT hS n⟩
  sInf 𝒮 := ⟨fun n ↦ ⋂ S ∈ 𝒮, S.carrier n, fun {_ _} f {_} hx ↦
    Set.mem_iInter₂.mpr fun S hS ↦ S.map_mem f (Set.mem_iInter₂.mp hx S hS)⟩
  isGLB_sInf 𝒮 := ⟨fun S hS n ↦ Set.biInter_subset_of_mem hS,
    fun _ hT n ↦ Set.subset_iInter₂ fun S hS ↦ hT hS n⟩

lemma le_def {S T : FISubset X} : S ≤ T ↔ ∀ n, S.carrier n ⊆ T.carrier n := Iff.rfl

@[simp, grind =] lemma bot_carrier (n : ℕ) : (⊥ : FISubset X).carrier n = ∅ := rfl

@[simp, grind =] lemma top_carrier (n : ℕ) : (⊤ : FISubset X).carrier n = Set.univ := rfl

@[simp, grind =] lemma inf_carrier (S T : FISubset X) (n : ℕ) :
    (S ⊓ T).carrier n = S.carrier n ∩ T.carrier n := rfl

@[simp, grind =] lemma sup_carrier (S T : FISubset X) (n : ℕ) :
    (S ⊔ T).carrier n = S.carrier n ∪ T.carrier n := rfl

@[simp, grind =] lemma sSup_carrier (𝒮 : Set (FISubset X)) (n : ℕ) :
    (sSup 𝒮).carrier n = ⋃ S ∈ 𝒮, S.carrier n := rfl

@[simp, grind =] lemma sInf_carrier (𝒮 : Set (FISubset X)) (n : ℕ) :
    (sInf 𝒮).carrier n = ⋂ S ∈ 𝒮, S.carrier n := rfl

/-- The $\mathrm{FI}$-set obtained by restricting $X$ to the elements of $S$. -/
def toFISet (S : FISubset X) : FISet.{u} :=
  ⟨fun n ↦ S.carrier n, fun f x ↦ ⟨X.map f x.1, S.map_mem f x.2⟩,
   fun n x ↦ Subtype.ext (X.map_id n x.1), fun g f x ↦ Subtype.ext (X.map_comp g f x.1)⟩

@[simp, grind =] lemma toFISet_obj (S : FISubset X) (n : ℕ) : S.toFISet.obj n = S.carrier n := rfl

@[simp, grind =] lemma toFISet_map_val (S : FISubset X) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : S.toFISet.obj m) : (S.toFISet.map f x).1 = X.map f x.1 := rfl

/-- The canonical inclusion morphism $S \hookrightarrow X$. -/
def inclusionHom (S : FISubset X) : FISet.Hom S.toFISet X := ⟨fun _ x ↦ x.1, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma inclusionHom_toFun (S : FISubset X) (n : ℕ) (x : S.toFISet.obj n) :
    S.inclusionHom.toFun n x = x.1 := rfl

lemma inclusionHom_injective (S : FISubset X) (n : ℕ) :
    Function.Injective (S.inclusionHom.toFun n) := Subtype.val_injective

/-- The smallest $\mathrm{FI}$-subset of $X$ containing a degree-indexed family $T$. -/
def generate (X : FISet.{u}) (T : ∀ n, Set (X.obj n)) : FISubset X :=
  ⟨fun n ↦ {y : X.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, X.map f x = y},
   fun {_ _} g {_} ⟨m, f, x, hxT, hy⟩ ↦ ⟨m, f.trans g, x, hxT, hy ▸ X.map_comp g f x⟩⟩

@[simp, grind =] lemma mem_generate_iff (T : ∀ n, Set (X.obj n)) {n : ℕ} (y : X.obj n) :
    y ∈ (generate X T).carrier n ↔ ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, X.map f x = y := Iff.rfl

lemma subset_generate (T : ∀ n, Set (X.obj n)) (n : ℕ) : T n ⊆ (generate X T).carrier n :=
  fun x hx ↦ ⟨n, Function.Embedding.refl (Fin n), x, hx, X.map_id n x⟩

lemma generate_le_iff {T : ∀ n, Set (X.obj n)} {S : FISubset X} :
    generate X T ≤ S ↔ ∀ n, T n ⊆ S.carrier n :=
  ⟨fun h n _ hx ↦ h n (subset_generate T n hx),
   fun h _ _ ⟨_, f, _, hxT, heq⟩ ↦ heq ▸ S.map_mem f (h _ hxT)⟩

lemma generate_eq_top_iff {T : ∀ n, Set (X.obj n)} :
    generate X T = ⊤ ↔ ∀ n (y : X.obj n),
      ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, X.map f x = y :=
  ⟨fun h n y ↦ (mem_generate_iff T y).mp (by rw [h]; trivial),
   fun h ↦ eq_top_iff.mpr fun n y _ ↦ (mem_generate_iff T y).mpr (h n y)⟩

end FISubset

/-- The image of a morphism of $\mathrm{FI}$-sets as an $\mathrm{FI}$-subset of the target. -/
def FISet.Hom.range {X : FISet.{u}} {Y : FISet.{v}} (φ : FISet.Hom X Y) : FISubset Y :=
  ⟨fun n ↦ Set.range (φ.toFun n), fun {_ _} f {_} ⟨x, hx⟩ ↦ ⟨X.map f x, hx ▸ φ.naturality f x⟩⟩

@[simp, grind =] lemma FISet.Hom.mem_range_iff {X : FISet.{u}} {Y : FISet.{v}}
    (φ : FISet.Hom X Y) {n : ℕ} (y : Y.obj n) :
    y ∈ φ.range.carrier n ↔ ∃ x : X.obj n, φ.toFun n x = y := Iff.rfl

lemma FISet.Hom.range_eq_top_iff {X : FISet.{u}} {Y : FISet.{v}} (φ : FISet.Hom X Y) :
    φ.range = ⊤ ↔ ∀ n, Function.Surjective (φ.toFun n) :=
  ⟨fun h n y ↦ (mem_range_iff φ y).mp (by rw [h]; trivial),
   fun h ↦ eq_top_iff.mpr fun n y _ ↦ h n y⟩

/-! ### Finiteness, Generation Degree, and Injectivity -/

namespace FISet

/-- An $\mathrm{FI}$-set has finite degrees if $X_n$ is finite for every $n \in \mathbb{N}$. -/
def IsFiniteDegree (X : FISet.{u}) : Prop := ∀ n, Finite (X.obj n)

lemma isFiniteDegree_def (X : FISet.{u}) : X.IsFiniteDegree ↔ ∀ n, Finite (X.obj n) := Iff.rfl

/-- An $\mathrm{FI}$-set is generated in degree $\le d$ if every element of $X_n$ lies in the
image of some transition map `X.map f` from a degree $m \le d$. -/
def IsGeneratedInDegreeLE (X : FISet.{u}) (d : ℕ) : Prop :=
  ∀ n (y : X.obj n), ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (x : X.obj m), X.map f x = y

lemma isGeneratedInDegreeLE_def (X : FISet.{u}) (d : ℕ) :
    X.IsGeneratedInDegreeLE d ↔
      ∀ n (y : X.obj n), ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (x : X.obj m), X.map f x = y := Iff.rfl

lemma IsGeneratedInDegreeLE.mono {X : FISet.{u}} {d d' : ℕ}
    (h : X.IsGeneratedInDegreeLE d) (hdd' : d ≤ d') : X.IsGeneratedInDegreeLE d' := fun n y ↦
  let ⟨m, hmd, f, x, hxy⟩ := h n y; ⟨m, hmd.trans hdd', f, x, hxy⟩

/-- Generation in degree $\le d$ is equivalent to joint surjectivity of all one-step embeddings
`Fin n ↪ Fin (n + 1)` for every $n \ge d$. -/
theorem isGeneratedInDegreeLE_iff_step_surjective (X : FISet.{u}) (d : ℕ) :
    X.IsGeneratedInDegreeLE d ↔
      ∀ n ≥ d, ∀ y : X.obj (n + 1), ∃ (f : Fin n ↪ Fin (n + 1)) (x : X.obj n), X.map f x = y := by
  refine ⟨fun h n hn y ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨m, hmd, f, x, rfl⟩ := h (n + 1) y
    obtain ⟨σ, hσ⟩ := exists_perm_trans_castLEEmb f
    refine ⟨(stepEmb n).trans σ.toEmbedding, X.castLEMap (hmd.trans hn) x, ?_⟩
    rw [castLEMap_def, ← X.map_comp, ← hσ]; exact congrArg (fun e ↦ X.map e x) (by ext i; rfl)
  · induction n with
    | zero => exact fun y ↦ ⟨0, Nat.zero_le d, Function.Embedding.refl (Fin 0), y, X.map_id 0 y⟩
    | succ k ih =>
      intro y; by_cases hk : k + 1 ≤ d
      · exact ⟨k + 1, hk, Function.Embedding.refl (Fin (k + 1)), y, X.map_id (k + 1) y⟩
      · obtain ⟨g, z, rfl⟩ := h k (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hk)) y
        obtain ⟨m, hmd, f, x, rfl⟩ := ih z; exact ⟨m, hmd, f.trans g, x, X.map_comp g f x⟩

/-- Generation in degree $\le d$ is equivalent to every element of $X_{n + 1}$ ($n \ge d$) being an
$\mathfrak{S}_{n + 1}$-translate of `X.stepMap n`. -/
theorem isGeneratedInDegreeLE_iff_perm_stepMap_surjective (X : FISet.{u}) (d : ℕ) :
    X.IsGeneratedInDegreeLE d ↔
      ∀ n ≥ d, ∀ y : X.obj (n + 1),
        ∃ (σ : Equiv.Perm (Fin (n + 1))) (x : X.obj n), σ • X.stepMap n x = y := by
  rw [isGeneratedInDegreeLE_iff_step_surjective]
  refine ⟨fun h n hn y ↦ ?_, fun h n hn y ↦ ?_⟩
  · obtain ⟨f, x, rfl⟩ := h n hn y; obtain ⟨σ, hσ⟩ := X.exists_perm_smul_stepMap f
    exact ⟨σ, x, (hσ x).symm⟩
  · obtain ⟨σ, x, rfl⟩ := h n hn y
    exact ⟨(stepEmb n).trans σ.toEmbedding, x, X.map_perm_right (stepEmb n) σ x⟩

/-- An $\mathrm{FI}$-set is finitely generated if it has finite degrees and is generated in degree
$\le d$ for some $d \in \mathbb{N}$. -/
def IsFinitelyGenerated (X : FISet.{u}) : Prop := X.IsFiniteDegree ∧ ∃ d, X.IsGeneratedInDegreeLE d

lemma isFinitelyGenerated_def (X : FISet.{u}) :
    X.IsFinitelyGenerated ↔ X.IsFiniteDegree ∧ ∃ d, X.IsGeneratedInDegreeLE d := Iff.rfl

/-- An $\mathrm{FI}$-set is finitely generated iff it is generated as an $\mathrm{FI}$-subset by a
finite total generating set across all degrees. -/
theorem isFinitelyGenerated_iff_exists_finite_generate (X : FISet.{u}) :
    X.IsFinitelyGenerated ↔
      ∃ S : ∀ n, Set (X.obj n), Finite (Σ n, S n) ∧ FISubset.generate X S = ⊤ := by
  classical
  refine ⟨fun ⟨hfin, d, hd⟩ ↦ ?_, fun ⟨S, hfinS, hgen⟩ ↦ ?_⟩
  · let S : ∀ n, Set (X.obj n) := fun n ↦ if n ≤ d then Set.univ else ∅
    have : ∀ k : Fin (d + 1), Finite (X.obj k.1) := fun k ↦ hfin k.1
    let φ : (Σ n, S n) → Σ k : Fin (d + 1), X.obj k.1 := fun ⟨n, x, hx⟩ ↦
      ⟨⟨n, Nat.lt_succ_of_le (by by_contra h; simp [S, h] at hx)⟩, x⟩
    refine ⟨S, Finite.of_injective φ fun ⟨n₁, x₁, _⟩ ⟨n₂, x₂, _⟩ heq ↦ by
        have hn : n₁ = n₂ := by simpa [φ] using congrArg (fun p ↦ p.1.1) heq
        subst hn; have hx : x₁ = x₂ := by simpa [φ] using (Sigma.ext_iff.mp heq).2
        subst hx; rfl,
      FISubset.generate_eq_top_iff.mpr fun n y ↦
        let ⟨m, hmd, f, x, hxy⟩ := hd n y; ⟨m, f, x, by simp [S, hmd], hxy⟩⟩
  · have hgen' := FISubset.generate_eq_top_iff.mp hgen
    obtain ⟨d, hd⟩ := (Set.finite_range (fun p : (Σ k, S k) ↦ p.1)).bddAbove
    exact ⟨fun n ↦ Finite.of_surjective (fun p : Σ q : (Σ k, S k), (Fin q.1 ↪ Fin n) ↦
        X.map p.2 p.1.2.1) fun y ↦ let ⟨m, f, x, hxS, hxy⟩ := hgen' n y; ⟨⟨⟨m, x, hxS⟩, f⟩, hxy⟩,
      d, fun n y ↦ let ⟨m, f, x, hxS, hxy⟩ := hgen' n y
        ⟨m, hd ⟨⟨m, x, hxS⟩, rfl⟩, f, x, hxy⟩⟩

/-- An $\mathrm{FI}$-set is injective if every transition map `X.map f` is injective. -/
def IsInjective (X : FISet.{u}) : Prop :=
  ∀ {m n : ℕ} (f : Fin m ↪ Fin n), Function.Injective (X.map f)

lemma isInjective_def (X : FISet.{u}) :
    X.IsInjective ↔ ∀ {m n : ℕ} (f : Fin m ↪ Fin n), Function.Injective (X.map f) := Iff.rfl

/-- An $\mathrm{FI}$-set is eventually injective if all transition maps from degrees $m \ge N$
are injective, for some $N \in \mathbb{N}$. -/
def IsEventuallyInjective (X : FISet.{u}) : Prop :=
  ∃ N, ∀ {m n : ℕ}, N ≤ m → ∀ (f : Fin m ↪ Fin n), Function.Injective (X.map f)

lemma isEventuallyInjective_def (X : FISet.{u}) :
    X.IsEventuallyInjective ↔
      ∃ N, ∀ {m n : ℕ}, N ≤ m → ∀ (f : Fin m ↪ Fin n), Function.Injective (X.map f) := Iff.rfl

lemma IsInjective.isEventuallyInjective {X : FISet.{u}} (h : X.IsInjective) :
    X.IsEventuallyInjective := ⟨0, fun _ f ↦ h f⟩

private lemma map_injective_of_stepMap {X : FISet.{u}} {N m n : ℕ} (hm : N ≤ m)
    (f : Fin m ↪ Fin n) (hstep : ∀ k ≥ N, Function.Injective (X.stepMap k)) :
    Function.Injective (X.map f) := fun x y hxy ↦ by
  obtain ⟨σ, hσ⟩ := X.exists_perm_smul_castLEMap f; rw [hσ x, hσ y] at hxy
  have hcast : ∀ {r : ℕ} (hmr : m ≤ r), Function.Injective (X.castLEMap hmr) := fun hmr ↦ by
    induction hmr with
    | refl => exact fun _ _ h ↦ by simpa only [castLEMap_refl] using h
    | @step k hmk ih =>
      intro a b h; rw [← X.castLEMap_trans hmk (Nat.le_succ k),
        ← X.castLEMap_trans hmk (Nat.le_succ k), castLEMap_succ, castLEMap_succ] at h
      exact ih (hstep k (hm.trans hmk) h)
  exact hcast (Fin.le_of_embedding f) ((X.permEquiv σ).injective hxy)

lemma isInjective_iff_stepMap (X : FISet.{u}) :
    X.IsInjective ↔ ∀ n, Function.Injective (X.stepMap n) :=
  ⟨fun h n ↦ h (stepEmb n),
   fun h {_ _} f ↦ map_injective_of_stepMap (Nat.zero_le _) f fun k _ ↦ h k⟩

lemma isEventuallyInjective_iff_stepMap (X : FISet.{u}) :
    X.IsEventuallyInjective ↔ ∃ N, ∀ n ≥ N, Function.Injective (X.stepMap n) :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN hn (stepEmb n)⟩,
   fun ⟨N, hN⟩ ↦ ⟨N, fun hm f ↦ map_injective_of_stepMap hm f hN⟩⟩

/-! ### Preservation Across Morphisms, Isomorphisms, and Tail Isomorphisms -/

section Preservation
variable {X : FISet.{u}} {Y : FISet.{v}}

section HomPres
variable (φ : Hom X Y)
lemma isFiniteDegree_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hX : X.IsFiniteDegree) : Y.IsFiniteDegree :=
  fun n ↦ let _ := hX n; Finite.of_surjective (φ.toFun n) (hφ n)

lemma isGeneratedInDegreeLE_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n)) {d : ℕ}
    (hX : X.IsGeneratedInDegreeLE d) : Y.IsGeneratedInDegreeLE d := fun n y ↦
  let ⟨x, hx⟩ := hφ n y; let ⟨m, hmd, f, x₀, hx₀⟩ := hX n x
  ⟨m, hmd, f, φ.toFun m x₀, (φ.naturality f x₀).symm.trans (by rw [hx₀, hx])⟩

lemma isFinitelyGenerated_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hX : X.IsFinitelyGenerated) : Y.IsFinitelyGenerated :=
  ⟨isFiniteDegree_of_surjective φ hφ hX.1,
   let ⟨d, hd⟩ := hX.2; ⟨d, isGeneratedInDegreeLE_of_surjective φ hφ hd⟩⟩

lemma isInjective_of_injective (hφ : ∀ n, Function.Injective (φ.toFun n))
    (hY : Y.IsInjective) : X.IsInjective := fun f _ _ h ↦
  hφ _ (hY f (by rw [← φ.naturality, ← φ.naturality, h]))

lemma isEventuallyInjective_of_injective (hφ : ∀ n, Function.Injective (φ.toFun n))
    (hY : Y.IsEventuallyInjective) : X.IsEventuallyInjective :=
  let ⟨N, hN⟩ := hY
  ⟨N, fun hm f _ _ h ↦ hφ _ (hN hm f (by rw [← φ.naturality, ← φ.naturality, h]))⟩
end HomPres

lemma Iso.isFiniteDegree_iff (e : Iso X Y) : X.IsFiniteDegree ↔ Y.IsFiniteDegree :=
  ⟨isFiniteDegree_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isFiniteDegree_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

lemma Iso.isGeneratedInDegreeLE_iff (e : Iso X Y) (d : ℕ) :
    X.IsGeneratedInDegreeLE d ↔ Y.IsGeneratedInDegreeLE d :=
  ⟨isGeneratedInDegreeLE_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isGeneratedInDegreeLE_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

lemma Iso.isFinitelyGenerated_iff (e : Iso X Y) : X.IsFinitelyGenerated ↔ Y.IsFinitelyGenerated :=
  ⟨isFinitelyGenerated_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isFinitelyGenerated_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

lemma Iso.isInjective_iff (e : Iso X Y) : X.IsInjective ↔ Y.IsInjective :=
  ⟨isInjective_of_injective e.symm.toHom fun n ↦ (e.objEquiv n).symm.injective,
   isInjective_of_injective e.toHom fun n ↦ (e.objEquiv n).injective⟩

lemma Iso.isEventuallyInjective_iff (e : Iso X Y) :
    X.IsEventuallyInjective ↔ Y.IsEventuallyInjective :=
  ⟨isEventuallyInjective_of_injective e.symm.toHom fun n ↦ (e.objEquiv n).symm.injective,
   isEventuallyInjective_of_injective e.toHom fun n ↦ (e.objEquiv n).injective⟩

private lemma tailIsoFrom_gen_fwd {N d : ℕ} {A : FISet.{u}} {B : FISet.{v}}
    (e : TailIsoFrom N A B) (hd : N ≤ d) (h : A.IsGeneratedInDegreeLE d) :
    B.IsGeneratedInDegreeLE d := by
  rw [isGeneratedInDegreeLE_iff_step_surjective] at h ⊢
  intro n hn y; have hNn : N ≤ n := hd.trans hn
  obtain ⟨f, x, hx⟩ := h n hn ((e.objEquiv (hNn.trans (Nat.le_succ n))).symm y)
  exact ⟨f, e.objEquiv hNn x, by rw [← e.naturality hNn f x, hx, Equiv.apply_symm_apply]⟩

private lemma tailIsoFrom_evInj_fwd {N : ℕ} {A : FISet.{u}} {B : FISet.{v}}
    (e : TailIsoFrom N A B) (h : A.IsEventuallyInjective) : B.IsEventuallyInjective := by
  obtain ⟨M, hM⟩ := h; refine ⟨max M N, fun {m n} hm f y₁ y₂ hy ↦ ?_⟩
  have hNm : N ≤ m := (le_max_right M N).trans hm
  have hsym := congrArg (e.objEquiv (hNm.trans (Fin.le_of_embedding f))).symm hy
  rw [e.naturality_symm hNm f y₁, e.naturality_symm hNm f y₂] at hsym
  exact (e.objEquiv hNm).symm.injective (hM ((le_max_left M N).trans hm) f hsym)

lemma TailIsoFrom.finite_iff {N : ℕ} (e : TailIsoFrom N X Y) {n : ℕ} (hn : N ≤ n) :
    Finite (X.obj n) ↔ Finite (Y.obj n) :=
  ⟨fun _ ↦ Finite.of_equiv _ (e.objEquiv hn), fun _ ↦ Finite.of_equiv _ (e.objEquiv hn).symm⟩

lemma TailIsoFrom.isGeneratedInDegreeLE_iff {N : ℕ} (e : TailIsoFrom N X Y) {d : ℕ} (hd : N ≤ d) :
    X.IsGeneratedInDegreeLE d ↔ Y.IsGeneratedInDegreeLE d :=
  ⟨tailIsoFrom_gen_fwd e hd, tailIsoFrom_gen_fwd e.symm hd⟩

lemma TailIsoFrom.exists_isGeneratedInDegreeLE_iff {N : ℕ} (e : TailIsoFrom N X Y) :
    (∃ d, X.IsGeneratedInDegreeLE d) ↔ (∃ d, Y.IsGeneratedInDegreeLE d) :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨max d N, (e.isGeneratedInDegreeLE_iff (le_max_right d N)).mp
     (hd.mono (le_max_left d N))⟩,
   fun ⟨d, hd⟩ ↦ ⟨max d N, (e.isGeneratedInDegreeLE_iff (le_max_right d N)).mpr
     (hd.mono (le_max_left d N))⟩⟩

lemma TailIsoFrom.isFinitelyGenerated_of_lt {N : ℕ} (e : TailIsoFrom N X Y)
    (hX : X.IsFinitelyGenerated) (hfin : ∀ n < N, Finite (Y.obj n)) : Y.IsFinitelyGenerated :=
  ⟨fun n ↦ if hn : n < N then hfin n hn else (e.finite_iff (Nat.le_of_not_lt hn)).mp (hX.1 n),
   e.exists_isGeneratedInDegreeLE_iff.mp hX.2⟩

lemma TailIsoFrom.isEventuallyInjective_iff {N : ℕ} (e : TailIsoFrom N X Y) :
    X.IsEventuallyInjective ↔ Y.IsEventuallyInjective :=
  ⟨tailIsoFrom_evInj_fwd e, tailIsoFrom_evInj_fwd e.symm⟩

end Preservation

/-! ### Canonical $\mathrm{FI}$-Set Constructions -/

/-- The empty $\mathrm{FI}$-set (`obj n = PEmpty`). -/
def empty : FISet.{u} := ⟨fun _ ↦ PEmpty, fun _ x ↦ x.elim, fun _ x ↦ x.elim, fun _ _ x ↦ x.elim⟩

@[simp, grind =] lemma empty_obj (n : ℕ) : empty.{u}.obj n = PEmpty := rfl

lemma natCard_empty (n : ℕ) : Nat.card (empty.{u}.obj n) = 0 := by simp

lemma isFiniteDegree_empty : empty.{u}.IsFiniteDegree :=
  fun _ ↦ (inferInstance : Finite PEmpty.{u + 1})

lemma isGeneratedInDegreeLE_empty : empty.{u}.IsGeneratedInDegreeLE 0 := fun _ y ↦ y.elim

lemma isFinitelyGenerated_empty : empty.{u}.IsFinitelyGenerated :=
  ⟨isFiniteDegree_empty, 0, isGeneratedInDegreeLE_empty⟩

lemma isInjective_empty : empty.{u}.IsInjective := fun _ x ↦ x.elim

/-- The constant $\mathrm{FI}$-set at a type $\alpha$ (`obj n = α`, transition maps `id`). -/
def const (α : Type u) : FISet.{u} := ⟨fun _ ↦ α, fun _ x ↦ x, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] lemma const_obj (α : Type u) (n : ℕ) : (const α).obj n = α := rfl

@[simp, grind =] lemma const_map (α : Type u) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : (const α).obj m) : (const α).map f x = x := rfl

lemma natCard_const (α : Type u) (n : ℕ) : Nat.card ((const α).obj n) = Nat.card α := rfl

lemma isFiniteDegree_const_iff (α : Type u) : (const α).IsFiniteDegree ↔ Finite α :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

lemma isGeneratedInDegreeLE_const (α : Type u) : (const α).IsGeneratedInDegreeLE 0 :=
  fun n y ↦ ⟨0, le_refl 0, Fin.castLEEmb (Nat.zero_le n), y, rfl⟩

lemma isFinitelyGenerated_const_iff (α : Type u) : (const α).IsFinitelyGenerated ↔ Finite α :=
  ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun _ ↦ h, 0, isGeneratedInDegreeLE_const α⟩⟩

lemma isInjective_const (α : Type u) : (const α).IsInjective := fun _ _ _ h ↦ h

/-- The tautological $\mathrm{FI}$-set $n \mapsto \mathrm{Fin}\,n$. -/
def fin : FISet.{0} := ⟨fun n ↦ Fin n, fun f i ↦ f i, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] lemma fin_obj (n : ℕ) : fin.obj n = Fin n := rfl

@[simp, grind =] lemma fin_map {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) : fin.map f i = f i := rfl

lemma natCard_fin (n : ℕ) : Nat.card (fin.obj n) = n := by simp

lemma isFiniteDegree_fin : fin.IsFiniteDegree := fun n ↦ (inferInstance : Finite (Fin n))

lemma isGeneratedInDegreeLE_fin : fin.IsGeneratedInDegreeLE 1 := fun _ i ↦
  ⟨1, le_refl 1, ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩, (0 : Fin 1), rfl⟩

/-- `fin` is not generated in degree $0$. -/
theorem not_isGeneratedInDegreeLE_fin_zero : ¬ fin.IsGeneratedInDegreeLE 0 := fun h ↦ by
  obtain ⟨m, hm, _, x, _⟩ := h 1 (0 : Fin 1)
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0; exact Fin.elim0 x

lemma isFinitelyGenerated_fin : fin.IsFinitelyGenerated :=
  ⟨isFiniteDegree_fin, 1, isGeneratedInDegreeLE_fin⟩

lemma isInjective_fin : fin.IsInjective := fun f _ _ h ↦ f.injective h

/-- The representable $\mathrm{FI}$-set $M(d)$ of ordered injective $d$-tuples
($M(d)_n = (\mathrm{Fin}\,d \hookrightarrow \mathrm{Fin}\,n)$). -/
def orderedTuple (d : ℕ) : FISet.{0} :=
  ⟨fun n ↦ Fin d ↪ Fin n, fun f e ↦ e.trans f, fun _ _ ↦ by ext i; rfl, fun _ _ _ ↦ by ext i; rfl⟩

@[simp, grind =] lemma orderedTuple_obj (d n : ℕ) : (orderedTuple d).obj n = (Fin d ↪ Fin n) := rfl

@[simp, grind =] lemma orderedTuple_map (d : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n)
    (e : Fin d ↪ Fin m) : (orderedTuple d).map f e = e.trans f := rfl

/-- Cardinality of `(orderedTuple d).obj n` is the falling factorial $n^{\underline{d}}$. -/
theorem natCard_orderedTuple (d n : ℕ) :
    Nat.card ((orderedTuple d).obj n) = n.descFactorial d := by
  classical
  simp [Fintype.card_embedding_eq]

lemma isFiniteDegree_orderedTuple (d : ℕ) : (orderedTuple d).IsFiniteDegree :=
  fun n ↦ (inferInstance : Finite (Fin d ↪ Fin n))

lemma isGeneratedInDegreeLE_orderedTuple (d : ℕ) : (orderedTuple d).IsGeneratedInDegreeLE d :=
  fun _ e ↦ ⟨d, le_refl d, e, Function.Embedding.refl (Fin d), Function.Embedding.ext fun _ ↦ rfl⟩

lemma isFinitelyGenerated_orderedTuple (d : ℕ) : (orderedTuple d).IsFinitelyGenerated :=
  ⟨isFiniteDegree_orderedTuple d, d, isGeneratedInDegreeLE_orderedTuple d⟩

lemma isInjective_orderedTuple (d : ℕ) : (orderedTuple d).IsInjective :=
  fun f (e₁ e₂ : Fin d ↪ Fin _) h ↦
    Function.Embedding.ext fun i ↦
      f.injective (DFunLike.congr_fun (show e₁.trans f = e₂.trans f from h) i)

/-- The $\mathrm{FI}$-set of $d$-element subsets of $\mathrm{Fin}\,n$. -/
def powersetCard (d : ℕ) : FISet.{0} :=
  ⟨fun n ↦ {s : Finset (Fin n) // s.card = d}, fun f s ↦ ⟨s.1.map f, by simp [s.2]⟩,
   fun _ _ ↦ Subtype.ext (by ext a; simp), fun _ _ _ ↦ Subtype.ext (by ext a; simp)⟩

@[simp, grind =] lemma powersetCard_obj (d n : ℕ) :
    (powersetCard d).obj n = {s : Finset (Fin n) // s.card = d} := rfl

@[simp, grind =] lemma powersetCard_map_val (d : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n)
    (s : (powersetCard d).obj m) : ((powersetCard d).map f s).1 = s.1.map f := rfl

/-- Cardinality of `(powersetCard d).obj n` is $\binom{n}{d}$. -/
theorem natCard_powersetCard (d n : ℕ) : Nat.card ((powersetCard d).obj n) = n.choose d := by
  classical
  simp [Fintype.card_finset_len]

lemma isFiniteDegree_powersetCard (d : ℕ) : (powersetCard d).IsFiniteDegree :=
  fun n ↦ (inferInstance : Finite {s : Finset (Fin n) // s.card = d})

lemma isGeneratedInDegreeLE_powersetCard (d : ℕ) : (powersetCard d).IsGeneratedInDegreeLE d := by
  intro n s
  let e : Fin d ≃ s.1 := (Fin.castOrderIso s.2.symm).toEquiv.trans s.1.equivFin.symm
  refine ⟨d, le_refl d, e.toEmbedding.trans (Function.Embedding.subtype _),
    ⟨Finset.univ, by simp⟩, Subtype.ext ?_⟩
  ext a; change a ∈ (Finset.univ : Finset (Fin d)).map _ ↔ a ∈ s.1; simp only [Finset.mem_map,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
    fun ha ↦ ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩⟩

lemma isFinitelyGenerated_powersetCard (d : ℕ) : (powersetCard d).IsFinitelyGenerated :=
  ⟨isFiniteDegree_powersetCard d, d, isGeneratedInDegreeLE_powersetCard d⟩

lemma isInjective_powersetCard (d : ℕ) : (powersetCard d).IsInjective := fun f _ _ h ↦
  Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

section QuotientTuple
variable (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))

/-- Setoid on `Fin d ↪ Fin n` identifying embeddings differing by precomposition with
$H \le \mathfrak{S}_d$. -/
def quotientTupleSetoid (n : ℕ) : Setoid (Fin d ↪ Fin n) :=
  ⟨fun e₁ e₂ ↦ ∃ h ∈ H, h.toEmbedding.trans e₁ = e₂,
   ⟨fun _ ↦ ⟨1, H.one_mem, by ext i; rfl⟩,
    fun ⟨h, hh, he⟩ ↦ ⟨h⁻¹, H.inv_mem hh, by rw [← he]; ext i; simp⟩,
    fun ⟨h₁, hh₁, he₁⟩ ⟨h₂, hh₂, he₂⟩ ↦ ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by
      rw [← he₂, ← he₁]; ext i; rfl⟩⟩⟩

/-- The quotient $\mathrm{FI}$-set $M(d) / H$ of $H$-orbits of ordered injective $d$-tuples. -/
def quotientTuple : FISet.{0} where
  obj n := Quotient (quotientTupleSetoid d H n)
  map f := Quotient.lift (fun e ↦ Quotient.mk (quotientTupleSetoid d H _) (e.trans f))
    (fun _ _ ⟨h, hh, he⟩ ↦ Quotient.sound ⟨h, hh, by rw [← he]; ext i; rfl⟩)
  map_id _ := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (by ext i; rfl)
  map_comp _ _ := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (by ext i; rfl)

@[simp, grind =] lemma quotientTuple_obj (n : ℕ) :
    (quotientTuple d H).obj n = Quotient (quotientTupleSetoid d H n) := rfl

@[simp, grind =] lemma quotientTuple_map_mk {m n : ℕ} (f : Fin m ↪ Fin n) (e : Fin d ↪ Fin m) :
    (quotientTuple d H).map f (Quotient.mk (quotientTupleSetoid d H m) e) =
      Quotient.mk (quotientTupleSetoid d H n) (e.trans f) := rfl

/-- The canonical surjective quotient morphism `orderedTuple d → quotientTuple d H`. -/
def quotientTupleMkHom : Hom (orderedTuple d) (quotientTuple d H) :=
  ⟨fun n ↦ Quotient.mk (quotientTupleSetoid d H n), fun _ _ ↦ rfl⟩

/-- Freeness of the precomposition action of $H \le \mathfrak{S}_d$ on `Fin d ↪ Fin n`. -/
noncomputable def quotientTupleProdEquiv (n : ℕ) :
    Quotient (quotientTupleSetoid d H n) × H ≃ (Fin d ↪ Fin n) :=
  Equiv.ofBijective (fun p ↦ p.2.1.toEmbedding.trans (Quotient.out p.1))
    ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq ↦ by
      dsimp only at heq
      have hmk (c : Quotient (quotientTupleSetoid d H n)) (h : H) :
          Quotient.mk (quotientTupleSetoid d H n) (h.1.toEmbedding.trans (Quotient.out c)) = c :=
        (Quotient.sound (s := quotientTupleSetoid d H n) ⟨h.1, h.2, rfl⟩).symm.trans
          (Quotient.out_eq c)
      have hc : c₁ = c₂ := by rw [← hmk c₁ h₁, heq, hmk c₂ h₂]
      subst hc; exact Prod.ext rfl (Subtype.ext (Equiv.ext fun i ↦
        (Quotient.out c₁).injective (DFunLike.congr_fun heq i))),
     fun e ↦ let c := Quotient.mk (quotientTupleSetoid d H n) e
       let ⟨h, hh, he⟩ := Quotient.exact (Quotient.out_eq c); ⟨⟨c, ⟨h, hh⟩⟩, he⟩⟩

/-- Product cardinality identity: $|M(d)_n / H| \cdot |H| = n^{\underline{d}}$. -/
theorem natCard_quotientTuple_mul_card (n : ℕ) :
    Nat.card ((quotientTuple d H).obj n) * Nat.card H = n.descFactorial d := by
  rw [quotientTuple_obj, ← Nat.card_prod, Nat.card_congr (quotientTupleProdEquiv d H n)]
  exact natCard_orderedTuple d n

/-- Exact divisibility $|H| \mid n^{\underline{d}}$ for any subgroup $H \le \mathfrak{S}_d$. -/
theorem card_subgroup_dvd_descFactorial (n : ℕ) : Nat.card H ∣ n.descFactorial d :=
  ⟨Nat.card ((quotientTuple d H).obj n), by rw [mul_comm, natCard_quotientTuple_mul_card]⟩

/-- Cardinality formula for `quotientTuple d H`: $|M(d)_n / H| = n^{\underline{d}} / |H|$. -/
theorem natCard_quotientTuple (n : ℕ) :
    Nat.card ((quotientTuple d H).obj n) = n.descFactorial d / Nat.card H :=
  Nat.eq_div_of_mul_eq_left (Nat.card_pos (α := H)).ne' (natCard_quotientTuple_mul_card d H n)

lemma isFiniteDegree_quotientTuple : (quotientTuple d H).IsFiniteDegree :=
  isFiniteDegree_of_surjective (quotientTupleMkHom d H) (fun _ ↦ Quotient.mk_surjective)
    (isFiniteDegree_orderedTuple d)

lemma isGeneratedInDegreeLE_quotientTuple : (quotientTuple d H).IsGeneratedInDegreeLE d :=
  isGeneratedInDegreeLE_of_surjective (quotientTupleMkHom d H) (fun _ ↦ Quotient.mk_surjective)
    (isGeneratedInDegreeLE_orderedTuple d)

lemma isFinitelyGenerated_quotientTuple : (quotientTuple d H).IsFinitelyGenerated :=
  ⟨isFiniteDegree_quotientTuple d H, d, isGeneratedInDegreeLE_quotientTuple d H⟩

lemma isInjective_quotientTuple : (quotientTuple d H).IsInjective := fun f ↦
  Quotient.ind₂ fun _ _ h ↦ let ⟨k, hk, he⟩ := Quotient.exact h
    Quotient.sound ⟨k, hk, Function.Embedding.ext fun i ↦ f.injective (DFunLike.congr_fun he i)⟩
end QuotientTuple

section Combinators
section SumProd
variable (X : FISet.{u}) (Y : FISet.{v})

/-- Disjoint union (coproduct) of two $\mathrm{FI}$-sets. -/
def sum : FISet.{max u v} :=
  ⟨fun n ↦ X.obj n ⊕ Y.obj n, fun f ↦ Sum.map (X.map f) (Y.map f),
   fun _ x ↦ by cases x <;> simp, fun _ _ x ↦ by cases x <;> simp⟩

@[simp, grind =] lemma sum_obj (n : ℕ) : (X.sum Y).obj n = (X.obj n ⊕ Y.obj n) := rfl

@[simp, grind =] lemma sum_map_inl {m n : ℕ} (f : Fin m ↪ Fin n) (x : X.obj m) :
    (X.sum Y).map f (Sum.inl x) = Sum.inl (X.map f x) := rfl

@[simp, grind =] lemma sum_map_inr {m n : ℕ} (f : Fin m ↪ Fin n) (y : Y.obj m) :
    (X.sum Y).map f (Sum.inr y) = Sum.inr (Y.map f y) := rfl

lemma natCard_sum (n : ℕ) [Finite (X.obj n)] [Finite (Y.obj n)] :
    Nat.card ((X.sum Y).obj n) = Nat.card (X.obj n) + Nat.card (Y.obj n) := by
  classical
  have := Fintype.ofFinite (X.obj n); have := Fintype.ofFinite (Y.obj n)
  simp only [sum_obj, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- Degreewise Cartesian product of two $\mathrm{FI}$-sets. -/
def prod : FISet.{max u v} :=
  ⟨fun n ↦ X.obj n × Y.obj n, fun f p ↦ (X.map f p.1, Y.map f p.2),
   fun n p ↦ Prod.ext (X.map_id n p.1) (Y.map_id n p.2),
   fun g f p ↦ Prod.ext (X.map_comp g f p.1) (Y.map_comp g f p.2)⟩

@[simp, grind =] lemma prod_obj (n : ℕ) : (X.prod Y).obj n = (X.obj n × Y.obj n) := rfl

@[simp, grind =] lemma prod_map {m n : ℕ} (f : Fin m ↪ Fin n) (p : X.obj m × Y.obj m) :
    (X.prod Y).map f p = (X.map f p.1, Y.map f p.2) := rfl

lemma natCard_prod (n : ℕ) :
    Nat.card ((X.prod Y).obj n) = Nat.card (X.obj n) * Nat.card (Y.obj n) := Nat.card_prod _ _
end SumProd

variable {X : FISet.{u}} {Y : FISet.{v}}

lemma isFiniteDegree_sum (hX : X.IsFiniteDegree) (hY : Y.IsFiniteDegree) :
    (X.sum Y).IsFiniteDegree := fun n ↦ by
  have := hX n; have := hY n; exact (inferInstance : Finite (X.obj n ⊕ Y.obj n))

lemma isGeneratedInDegreeLE_sum {d₁ d₂ : ℕ} (hX : X.IsGeneratedInDegreeLE d₁)
    (hY : Y.IsGeneratedInDegreeLE d₂) : (X.sum Y).IsGeneratedInDegreeLE (max d₁ d₂) := fun n z ↦
  match z with
  | Sum.inl x => let ⟨m, hm, f, x₀, hx⟩ := hX n x
      ⟨m, hm.trans (le_max_left d₁ d₂), f, Sum.inl x₀, congrArg Sum.inl hx⟩
  | Sum.inr y => let ⟨m, hm, f, y₀, hy⟩ := hY n y
      ⟨m, hm.trans (le_max_right d₁ d₂), f, Sum.inr y₀, congrArg Sum.inr hy⟩

lemma isFinitelyGenerated_sum (hX : X.IsFinitelyGenerated) (hY : Y.IsFinitelyGenerated) :
    (X.sum Y).IsFinitelyGenerated :=
  ⟨isFiniteDegree_sum hX.1 hY.1,
   let ⟨d₁, h₁⟩ := hX.2; let ⟨d₂, h₂⟩ := hY.2; ⟨max d₁ d₂, isGeneratedInDegreeLE_sum h₁ h₂⟩⟩

lemma isInjective_sum (hX : X.IsInjective) (hY : Y.IsInjective) : (X.sum Y).IsInjective :=
  fun f ↦ Sum.map_injective.mpr ⟨hX f, hY f⟩

lemma isEventuallyInjective_sum (hX : X.IsEventuallyInjective) (hY : Y.IsEventuallyInjective) :
    (X.sum Y).IsEventuallyInjective :=
  let ⟨N₁, h₁⟩ := hX; let ⟨N₂, h₂⟩ := hY
  ⟨max N₁ N₂, fun hm f ↦ Sum.map_injective.mpr
    ⟨h₁ ((le_max_left N₁ N₂).trans hm) f, h₂ ((le_max_right N₁ N₂).trans hm) f⟩⟩

/-- Indexed disjoint union (sigma coproduct) of a family of $\mathrm{FI}$-sets. -/
def sigma {ι : Type u} (F : ι → FISet.{v}) : FISet.{max u v} :=
  ⟨fun n ↦ Σ i, (F i).obj n, fun f p ↦ ⟨p.1, (F p.1).map f p.2⟩,
   fun n p ↦ Sigma.ext rfl (heq_of_eq ((F p.1).map_id n p.2)),
   fun g f p ↦ Sigma.ext rfl (heq_of_eq ((F p.1).map_comp g f p.2))⟩
section Sigma
variable {ι : Type u} {F : ι → FISet.{v}}
@[simp, grind =] lemma sigma_obj (F : ι → FISet.{v}) (n : ℕ) :
    (sigma F).obj n = (Σ i, (F i).obj n) := rfl

@[simp, grind =] lemma sigma_map (F : ι → FISet.{v}) {m n : ℕ} (f : Fin m ↪ Fin n)
    (i : ι) (x : (F i).obj m) : (sigma F).map f ⟨i, x⟩ = ⟨i, (F i).map f x⟩ := rfl

lemma isFiniteDegree_sigma [Finite ι] (hF : ∀ i, (F i).IsFiniteDegree) :
    (sigma F).IsFiniteDegree := fun n ↦ by
  have : ∀ i, Finite ((F i).obj n) := fun i ↦ hF i n
  exact (inferInstance : Finite (Σ i, (F i).obj n))

lemma isGeneratedInDegreeLE_sigma {d : ℕ} (hF : ∀ i, (F i).IsGeneratedInDegreeLE d) :
    (sigma F).IsGeneratedInDegreeLE d :=
  fun n ⟨i, x⟩ ↦ let ⟨m, hm, f, x₀, hx⟩ := hF i n x; ⟨m, hm, f, ⟨i, x₀⟩, by simp [hx]⟩

lemma isFinitelyGenerated_sigma [Finite ι] (hF : ∀ i, (F i).IsFinitelyGenerated) :
    (sigma F).IsFinitelyGenerated := by
  classical
  choose d hd using fun i ↦ (hF i).2; obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  exact ⟨isFiniteDegree_sigma fun i ↦ (hF i).1, D,
    isGeneratedInDegreeLE_sigma fun i ↦ (hd i).mono (hD ⟨i, rfl⟩)⟩

lemma isInjective_sigma (hF : ∀ i, (F i).IsInjective) : (sigma F).IsInjective :=
  fun f ⟨i₁, _⟩ ⟨i₂, _⟩ h ↦ by
    have hi : i₁ = i₂ := congrArg Sigma.fst h; subst hi
    exact Sigma.ext rfl (heq_of_eq (hF i₁ f (eq_of_heq (Sigma.ext_iff.mp h).2)))

lemma isEventuallyInjective_sigma [Finite ι] (hF : ∀ i, (F i).IsEventuallyInjective) :
    (sigma F).IsEventuallyInjective := by
  classical
  choose N hN using hF; obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun hm f ⟨i₁, _⟩ ⟨i₂, _⟩ h ↦ ?_⟩
  have hi : i₁ = i₂ := congrArg Sigma.fst h; subst hi
  exact Sigma.ext rfl
    (heq_of_eq (hN i₁ ((hM ⟨i₁, rfl⟩).trans hm) f (eq_of_heq (Sigma.ext_iff.mp h).2)))
end Sigma

lemma isFiniteDegree_prod (hX : X.IsFiniteDegree) (hY : Y.IsFiniteDegree) :
    (X.prod Y).IsFiniteDegree := fun n ↦ by
  have := hX n; have := hY n; exact (inferInstance : Finite (X.obj n × Y.obj n))

private lemma factor_finset {m n : ℕ} (f : Fin m ↪ Fin n) (S : Finset (Fin n))
    (hS : ∀ i, f i ∈ S) :
    ∃ g : Fin m ↪ Fin S.card,
      g.trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)) = f :=
  ⟨⟨fun i ↦ S.equivFin ⟨f i, hS i⟩,
    fun _ _ hij ↦ f.injective (congrArg Subtype.val (S.equivFin.injective hij))⟩,
   Function.Embedding.ext fun i ↦ by
     change (S.equivFin.symm (S.equivFin ⟨f i, hS i⟩)).1 = f i; simp⟩

/-- If $X$ is generated in degree $\le d_1$ and $Y$ in degree $\le d_2$, then $X \times Y$ is
generated in degree $\le d_1 + d_2$. -/
theorem isGeneratedInDegreeLE_prod {d₁ d₂ : ℕ} (hX : X.IsGeneratedInDegreeLE d₁)
    (hY : Y.IsGeneratedInDegreeLE d₂) : (X.prod Y).IsGeneratedInDegreeLE (d₁ + d₂) := by
  classical
  intro n ⟨x, y⟩
  obtain ⟨m₁, hm₁, f₁, x₀, rfl⟩ := hX n x; obtain ⟨m₂, hm₂, f₂, y₀, rfl⟩ := hY n y
  let S : Finset (Fin n) := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  have hScard : S.card ≤ d₁ + d₂ := (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans <| by
      simpa using Nat.add_le_add hm₁ hm₂
  obtain ⟨g₁, hg₁⟩ := factor_finset f₁ S fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨g₂, hg₂⟩ := factor_finset f₂ S fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨S.card, hScard, S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    (X.map g₁ x₀, Y.map g₂ y₀), ?_⟩
  simp only [prod_map, ← X.map_comp, ← Y.map_comp, hg₁, hg₂]; rfl

lemma isFinitelyGenerated_prod (hX : X.IsFinitelyGenerated) (hY : Y.IsFinitelyGenerated) :
    (X.prod Y).IsFinitelyGenerated :=
  ⟨isFiniteDegree_prod hX.1 hY.1,
   let ⟨d₁, h₁⟩ := hX.2; let ⟨d₂, h₂⟩ := hY.2; ⟨d₁ + d₂, isGeneratedInDegreeLE_prod h₁ h₂⟩⟩

lemma isInjective_prod (hX : X.IsInjective) (hY : Y.IsInjective) : (X.prod Y).IsInjective :=
  fun f _ _ h ↦ Prod.ext (hX f (congrArg Prod.fst h)) (hY f (congrArg Prod.snd h))

lemma isEventuallyInjective_prod (hX : X.IsEventuallyInjective) (hY : Y.IsEventuallyInjective) :
    (X.prod Y).IsEventuallyInjective :=
  let ⟨N₁, h₁⟩ := hX; let ⟨N₂, h₂⟩ := hY
  ⟨max N₁ N₂, fun hm f _ _ h ↦ Prod.ext
    (h₁ ((le_max_left N₁ N₂).trans hm) f (congrArg Prod.fst h))
    (h₂ ((le_max_right N₁ N₂).trans hm) f (congrArg Prod.snd h))⟩
end Combinators

section Shift
variable (k : ℕ)

/-- Shifting an injection `Fin m ↪ Fin n` by fixing $k$ appended coordinates on the right. -/
def shiftEmb {m n : ℕ} (f : Fin m ↪ Fin n) : Fin (m + k) ↪ Fin (n + k) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sumMap f (Function.Embedding.refl (Fin k)))).trans
    finSumFinEquiv.toEmbedding

@[simp, grind =] lemma shiftEmb_castAdd {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin m) :
    shiftEmb k f (Fin.castAdd k i) = Fin.castAdd k (f i) := by simp [shiftEmb]

@[simp, grind =] lemma shiftEmb_natAdd {m n : ℕ} (f : Fin m ↪ Fin n) (j : Fin k) :
    shiftEmb k f (Fin.natAdd m j) = Fin.natAdd n j := by simp [shiftEmb]

@[simp, grind =] lemma shiftEmb_refl (n : ℕ) :
    shiftEmb k (Function.Embedding.refl (Fin n)) = Function.Embedding.refl (Fin (n + k)) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

@[simp, grind =] lemma shiftEmb_trans {j m n : ℕ} (f : Fin j ↪ Fin m) (g : Fin m ↪ Fin n) :
    shiftEmb k (f.trans g) = (shiftEmb k f).trans (shiftEmb k g) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

/-- The $k$-fold shift functor $\Sigma^k X$ on $\mathrm{FI}$-sets: $(\Sigma^k X)_n = X_{n + k}$. -/
def shift (X : FISet.{u}) : FISet.{u} :=
  ⟨fun n ↦ X.obj (n + k), fun f ↦ X.map (shiftEmb k f),
   fun _ _ ↦ by rw [shiftEmb_refl, X.map_id], fun _ _ _ ↦ by rw [shiftEmb_trans, X.map_comp]⟩

@[simp, grind =] lemma shift_obj (X : FISet.{u}) (n : ℕ) : (X.shift k).obj n = X.obj (n + k) := rfl

@[simp, grind =] lemma shift_map (X : FISet.{u}) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : X.obj (m + k)) : (X.shift k).map f x = X.map (shiftEmb k f) x := rfl

lemma natCard_shift (X : FISet.{u}) (n : ℕ) :
    Nat.card ((X.shift k).obj n) = Nat.card (X.obj (n + k)) := rfl

lemma isFiniteDegree_shift {X : FISet.{u}} (hX : X.IsFiniteDegree) : (X.shift k).IsFiniteDegree :=
  fun n ↦ hX (n + k)

lemma isInjective_shift {X : FISet.{u}} (hX : X.IsInjective) : (X.shift k).IsInjective :=
  fun f ↦ hX (shiftEmb k f)

lemma isEventuallyInjective_shift {X : FISet.{u}} (hX : X.IsEventuallyInjective) :
    (X.shift k).IsEventuallyInjective :=
  let ⟨N, hN⟩ := hX; ⟨N, fun hm f ↦ hN (hm.trans (Nat.le_add_right _ k)) (shiftEmb k f)⟩

/-- Shifting preserves generation degree: if $X$ is generated in degree $\le d$, then so is
`X.shift k`. -/
theorem isGeneratedInDegreeLE_shift {X : FISet.{u}} {d : ℕ} (hX : X.IsGeneratedInDegreeLE d) :
    (X.shift k).IsGeneratedInDegreeLE d := by
  classical
  intro n y; obtain ⟨m, hmd, f, x₀, rfl⟩ := hX (n + k) y
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ (f i).val < n
  let S : Finset (Fin n) := T.attach.image fun i ↦
    ⟨(f i.1).val, (Finset.mem_filter.mp (show i.1 ∈ Finset.univ.filter (fun j ↦ (f j).val < n)
      from i.2)).2⟩
  have hScard : S.card ≤ d :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; simpa using Finset.card_le_univ T) :
      S.card ≤ m).trans hmd
  let g : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let hfun : Fin m → Fin (S.card + k) := fun i ↦
    if hi : (f i).val < n then Fin.castAdd k (S.equivFin ⟨⟨(f i).val, hi⟩, Finset.mem_image.mpr
      ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, Finset.mem_attach _ _, rfl⟩⟩)
    else Fin.natAdd S.card ⟨(f i).val - n, by omega⟩
  have hfactor : ∀ i : Fin m, shiftEmb k g (hfun i) = f i := fun i ↦ by
    dsimp only [hfun]; split_ifs with hi
    · rw [shiftEmb_castAdd]; apply Fin.ext
      change ((S.equivFin.symm (S.equivFin ⟨⟨(f i).val, hi⟩, _⟩)).1).val = (f i).val; simp
    · rw [shiftEmb_natAdd]; apply Fin.ext; change n + ((f i).val - n) = (f i).val; omega
  let hEmb : Fin m ↪ Fin (S.card + k) :=
    ⟨hfun, fun i j hij ↦ f.injective (by rw [← hfactor i, ← hfactor j, hij])⟩
  have heq : hEmb.trans (shiftEmb k g) = f := Function.Embedding.ext hfactor
  refine ⟨S.card, hScard, g, X.map hEmb x₀, ?_⟩
  change X.map (shiftEmb k g) (X.map hEmb x₀) = X.map f x₀; rw [← X.map_comp, heq]

lemma isFinitelyGenerated_shift {X : FISet.{u}} (hX : X.IsFinitelyGenerated) :
    (X.shift k).IsFinitelyGenerated :=
  ⟨isFiniteDegree_shift k hX.1, let ⟨d, hd⟩ := hX.2; ⟨d, isGeneratedInDegreeLE_shift k hd⟩⟩
end Shift

/-! ### Concrete Separation and Non-Vacuity Witnesses -/

/-- The powerset $\mathrm{FI}$-set $n \mapsto \mathrm{Finset}\,(\mathrm{Fin}\,n)$, witnessing an
injective, finite-degree $\mathrm{FI}$-set that is not finitely generated. -/
def powerset : FISet.{0} :=
  ⟨fun n ↦ Finset (Fin n), fun f s ↦ s.map f, fun _ _ ↦ by ext a; simp, fun _ _ _ ↦ by ext a; simp⟩

@[simp, grind =] lemma powerset_obj (n : ℕ) : powerset.obj n = Finset (Fin n) := rfl

@[simp, grind =] lemma powerset_map {m n : ℕ} (f : Fin m ↪ Fin n) (s : Finset (Fin m)) :
    powerset.map f s = s.map f := rfl

/-- Cardinality of `powerset.obj n` is $2^n$. -/
theorem natCard_powerset (n : ℕ) : Nat.card (powerset.obj n) = 2 ^ n := by simp

lemma isFiniteDegree_powerset : powerset.IsFiniteDegree :=
  fun n ↦ (inferInstance : Finite (Finset (Fin n)))

lemma isInjective_powerset : powerset.IsInjective := fun f ↦ Finset.map_injective f

/-- `powerset` is not generated in any bounded degree $d$. -/
theorem not_isGeneratedInDegreeLE_powerset (d : ℕ) : ¬ powerset.IsGeneratedInDegreeLE d := by
  intro h
  obtain ⟨m, hmd, f, (s : Finset (Fin m)), hs⟩ := h (d + 1) (Finset.univ : Finset (Fin (d + 1)))
  have hcard : (s.map f).card = d + 1 := by
    change s.map f = Finset.univ at hs; rw [hs, Finset.card_fin]
  have hle : s.card ≤ m := by simpa using Finset.card_le_univ s
  rw [Finset.card_map] at hcard; omega

/-- `powerset` is not finitely generated. -/
theorem not_isFinitelyGenerated_powerset : ¬ powerset.IsFinitelyGenerated :=
  fun ⟨_, d, hd⟩ ↦ not_isGeneratedInDegreeLE_powerset d hd

/-- The finitely generated $\mathrm{FI}$-set with two points in degrees $n \le k$ collapsing to a
single point in degrees $n > k$, witnessing a finitely generated, eventually injective
$\mathrm{FI}$-set that is not injective. -/
def collapseAt (k : ℕ) : FISet.{0} where
  obj n := {b : Bool // k < n → b = false}
  map {_ n} _ x := if h : k < n then ⟨false, fun _ ↦ rfl⟩ else ⟨x.1, fun h' ↦ (h h').elim⟩
  map_id n x := Subtype.ext <| if h : k < n then by simp [h, x.2 h] else by simp [h]
  map_comp {_ m n} g _ _ := by
    by_cases h : k < n
    · simp [h]
    · have hm : ¬ k < m := fun hkm ↦ h (hkm.trans_le (Fin.le_of_embedding g)); simp [h, hm]

@[simp, grind =] lemma collapseAt_obj (k n : ℕ) :
    (collapseAt k).obj n = {b : Bool // k < n → b = false} := rfl

@[simp, grind =] lemma collapseAt_map_val (k : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : (collapseAt k).obj m) :
    ((collapseAt k).map f x).1 = if k < n then false else x.1 := by
  change (if h : k < n then (⟨false, fun _ ↦ rfl⟩ : {b : Bool // k < n → b = false})
    else ⟨x.1, _⟩).1 = _; split_ifs <;> rfl

lemma isFiniteDegree_collapseAt (k : ℕ) : (collapseAt k).IsFiniteDegree :=
  fun n ↦ (inferInstance : Finite {b : Bool // k < n → b = false})

lemma isGeneratedInDegreeLE_collapseAt (k : ℕ) : (collapseAt k).IsGeneratedInDegreeLE 0 := by
  intro n x
  let x₀ : (collapseAt k).obj 0 := ⟨x.1, fun h ↦ absurd h (Nat.not_lt_zero k)⟩
  refine ⟨0, le_refl 0, Fin.castLEEmb (Nat.zero_le n), x₀, Subtype.ext ?_⟩
  rw [collapseAt_map_val]; split_ifs with h
  · exact (x.2 h).symm
  · rfl

lemma isFinitelyGenerated_collapseAt (k : ℕ) : (collapseAt k).IsFinitelyGenerated :=
  ⟨isFiniteDegree_collapseAt k, 0, isGeneratedInDegreeLE_collapseAt k⟩

/-- `collapseAt k` fails injectivity at the step $k \to k + 1$. -/
theorem not_isInjective_collapseAt (k : ℕ) : ¬ (collapseAt k).IsInjective := fun h ↦ by
  let x₀ : (collapseAt k).obj k := ⟨false, fun h' ↦ (Nat.lt_irrefl k h').elim⟩
  let x₁ : (collapseAt k).obj k := ⟨true, fun h' ↦ (Nat.lt_irrefl k h').elim⟩
  exact Bool.false_ne_true (congrArg Subtype.val
    (h (stepEmb k) (Subtype.ext (by simp [collapseAt_map_val])) : x₀ = x₁))

lemma isEventuallyInjective_collapseAt (k : ℕ) : (collapseAt k).IsEventuallyInjective :=
  ⟨k + 1, fun hm _ x₁ x₂ _ ↦ Subtype.ext
    (by rw [x₁.2 (Nat.lt_of_succ_le hm), x₂.2 (Nat.lt_of_succ_le hm)])⟩

end FISet
