module

public import PaperLib.RepresentationTheory.RepresentationStability.FISet
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Prod

/-!
# $\mathrm{FI}$-Modules, Morphisms, Finite Generation, and Linearization

Covariant functors from $\mathrm{FI}$ (objects $\mathrm{Fin}\,n$, morphisms `Fin m ↪ Fin n`) to
$R$-modules over a commutative ring $R$ (Church–Ellenberg–Farb).

## Main declarations

* `FIModule`, `toFISet`, `stepMap`, `castLEMap`, `instDistribMulActionPerm`,
  `instSMulCommClassPerm`, `permLinearEquiv`, `map_perm_bijective`, `exists_perm_smul_castLEMap`,
  `exists_perm_smul_stepMap`: core structure, transition maps, and $\mathfrak{S}_n$-action.
* `FIModule.Hom`, `FIModule.Iso`, `FIModule.TailIsoFrom`: morphisms (`AddCommGroup`, `Module R`),
  isomorphisms, and tail isomorphisms.
* `FISubmodule`, `instCompleteLattice`, `toFIModule`, `inclusionHom`, `quotient`, `quotientMkHom`,
  `generate`, `FIModule.Hom.ker`, `FIModule.Hom.range`, `FIModule.Hom.quotKerEquivRange`: complete
  lattice of $\mathrm{FI}$-submodules, quotients, kernels, ranges, and first isomorphism theorem.
* `IsFiniteDegree`, `IsGeneratedInDegreeLE`, `IsFinitelyGenerated`,
  `isGeneratedInDegreeLE_iff_step_span`,
  `isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE`, `prod`, `directSum`,
  `shift`: finiteness, generation degree, combinators, and shift preservation.
* `FISet.linearize`, `FISet.linearizeHom`, `FISet.linearizeIso`, `FISet.linearizeTailIsoFrom`,
  `FISet.finrank_linearize`, `FISet.isFiniteDegree_linearize_iff`,
  `FISet.isGeneratedInDegreeLE_linearize_iff`, `FISet.isFinitelyGenerated_linearize_iff`:
  linearization functor via `Finsupp`.
* `freeMod`, `freeModHomEquiv`, `finrank_freeMod`, `zero`, `const`, `constMod`, `stdMod`,
  `degZeroTorsion`, `degZeroTorsionTailIsoZero`, `finrank_constMod_rat`, `finrank_stdMod_rat`,
  `finrank_freeMod_two_rat`, `finrank_powersetCard_two_rat`, `finrank_linearize_powerset`,
  `not_isGeneratedInDegreeLE_linearize_powerset`, `not_isFinitelyGenerated_linearize_powerset`,
  `finrank_linearize_powerset_rat`, `not_isFinitelyGenerated_linearize_powerset_rat`:
  projective module $M(d)$, torsion, polynomial-dimension, and non-FG witnesses.
-/

@[expose] public section

open scoped DirectSum

universe u v w z

/-- An $\mathrm{FI}$-module over a commutative ring $R$: a covariant functor from $\mathrm{FI}$
(objects $\mathrm{Fin}\,n$, morphisms `Fin m ↪ Fin n`) to $R$-modules. -/
structure FIModule (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The underlying $R$-module carrier at degree $n$. -/
  obj : ℕ → Type v
  /-- Additive commutative group structure at each degree $n$. -/
  [instAddCommGroup : ∀ n, AddCommGroup (obj n)]
  /-- $R$-module structure at each degree $n$. -/
  [instModule : ∀ n, Module R (obj n)]
  /-- Functorial $R$-linear transition map induced by `f : Fin m ↪ Fin n`. -/
  map : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → (obj m →ₗ[R] obj n)
  /-- Identity injections act as the identity map. -/
  map_id : ∀ (n : ℕ) (x : obj n), map (Function.Embedding.refl (Fin n)) x = x
  /-- Composition of injections acts by composition of transition maps. -/
  map_comp : ∀ {k m n : ℕ} (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : obj k),
    map (f.trans g) x = map g (map f x)

attribute [instance] FIModule.instAddCommGroup FIModule.instModule
attribute [simp, grind =] FIModule.map_id FIModule.map_comp

private lemma span_map_le_span {R : Type u} [CommRing R] {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L : A →ₗ[R] B) {s : Set A} {t : Set B} (hs : Submodule.span R s = ⊤)
    (h : ∀ a ∈ s, L a ∈ t) (x : A) : L x ∈ Submodule.span R t :=
  Submodule.span_induction (p := fun y _ ↦ L y ∈ Submodule.span R t)
    (fun _ ha ↦ Submodule.subset_span (h _ ha)) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) (by rw [hs]; trivial)

namespace FIModule

section Basic
variable {R : Type u} [CommRing R] (M : FIModule.{u, v} R)
/-- The underlying $\mathrm{FI}$-set obtained by forgetting the $R$-module structure. -/
def toFISet : FISet.{v} := ⟨M.obj, fun f x ↦ M.map f x, M.map_id, M.map_comp⟩

@[simp, grind =] lemma toFISet_obj (n : ℕ) : M.toFISet.obj n = M.obj n := rfl

@[simp, grind =] lemma toFISet_map {m n : ℕ} (f : Fin m ↪ Fin n) (x : M.obj m) :
    M.toFISet.map f x = M.map f x := rfl

/-- Canonical one-step $R$-linear transition map $M_n \to M_{n + 1}$. -/
def stepMap (n : ℕ) : M.obj n →ₗ[R] M.obj (n + 1) := M.map (FISet.stepEmb n)

lemma stepMap_def (n : ℕ) : M.stepMap n = M.map (FISet.stepEmb n) := rfl

/-- Order-preserving $R$-linear transition map $M_m \to M_n$ for $m \le n$. -/
def castLEMap {m n : ℕ} (h : m ≤ n) : M.obj m →ₗ[R] M.obj n := M.map (Fin.castLEEmb h)

lemma castLEMap_def {m n : ℕ} (h : m ≤ n) : M.castLEMap h = M.map (Fin.castLEEmb h) := rfl

@[simp, grind =] lemma castLEMap_refl (n : ℕ) (x : M.obj n) : M.castLEMap (le_refl n) x = x := by
  rw [castLEMap, show Fin.castLEEmb (le_refl n) = Function.Embedding.refl _ by ext; rfl, M.map_id]

@[simp, grind =] lemma castLEMap_trans {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) (x : M.obj k) :
    M.castLEMap h₂ (M.castLEMap h₁ x) = M.castLEMap (h₁.trans h₂) x := by
  rw [castLEMap, castLEMap, ← M.map_comp]; congr 1

@[simp, grind =] lemma castLEMap_succ (n : ℕ) (x : M.obj n) :
    M.castLEMap (Nat.le_succ n) x = M.stepMap n x :=
  congrArg (fun e ↦ M.map e x) (Function.Embedding.ext fun _ ↦ rfl)

/-- The symmetric group $\mathfrak{S}_n$ acts additively on $M_n$ via functorial transport. -/
instance instDistribMulActionPerm (n : ℕ) : DistribMulAction (Equiv.Perm (Fin n)) (M.obj n) where
  smul σ x := M.map σ.toEmbedding x
  one_smul x := by
    change M.map (1 : Equiv.Perm (Fin n)).toEmbedding x = x
    rw [show (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ by ext; rfl, M.map_id]
  mul_smul σ τ x := by
    change M.map (σ * τ).toEmbedding x = M.map σ.toEmbedding (M.map τ.toEmbedding x)
    rw [show (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding by ext; rfl, M.map_comp]
  smul_zero σ := map_zero (M.map σ.toEmbedding)
  smul_add σ x y := map_add (M.map σ.toEmbedding) x y

/-- The $\mathfrak{S}_n$-action on $M_n$ commutes with scalar multiplication by $R$. -/
instance instSMulCommClassPerm (n : ℕ) : SMulCommClass (Equiv.Perm (Fin n)) R (M.obj n) :=
  ⟨fun σ r x ↦ map_smul (M.map σ.toEmbedding) r x⟩

lemma smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : M.obj n) : σ • x = M.map σ.toEmbedding x := rfl

@[simp, grind =] lemma map_toEmbedding {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : M.obj n) :
    M.map σ.toEmbedding x = σ • x := rfl

lemma map_perm_left {m n : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m ↪ Fin n) (x : M.obj m) :
    M.map (σ.toEmbedding.trans f) x = M.map f (σ • x) := M.map_comp f σ.toEmbedding x

lemma map_perm_right {m n : ℕ} (f : Fin m ↪ Fin n) (τ : Equiv.Perm (Fin n)) (x : M.obj m) :
    M.map (f.trans τ.toEmbedding) x = τ • M.map f x := M.map_comp τ.toEmbedding f x

/-- The $R$-linear automorphism $M_n \simeq_R M_n$ induced by $\sigma \in \mathfrak{S}_n$. -/
def permLinearEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : M.obj n ≃ₗ[R] M.obj n :=
  LinearEquiv.ofLinearMap (M.map σ.toEmbedding) (M.map σ⁻¹.toEmbedding)
    (LinearMap.ext fun x ↦ by change σ • (σ⁻¹ • x) = x; rw [← mul_smul, mul_inv_cancel, one_smul])
    (LinearMap.ext fun x ↦ by change σ⁻¹ • (σ • x) = x; rw [← mul_smul, inv_mul_cancel, one_smul])

@[simp, grind =] lemma permLinearEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : M.obj n) :
    M.permLinearEquiv σ x = σ • x := rfl

@[simp, grind =] lemma permLinearEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : M.obj n) :
    (M.permLinearEquiv σ).symm x = σ⁻¹ • x := rfl

/-- Permutations induce bijections on each degree $M_n$. -/
theorem map_perm_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (M.map σ.toEmbedding) := (M.permLinearEquiv σ).bijective

/-- Every transition map `M.map f` equals a permutation translate of `M.castLEMap`. -/
theorem exists_perm_smul_castLEMap {m n : ℕ} (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x : M.obj m,
      M.map f x = σ • M.castLEMap (Fin.le_of_embedding f) x :=
  let ⟨σ, hσ⟩ := FISet.exists_perm_trans_castLEEmb f
  ⟨σ, fun x ↦ by rw [← hσ, map_perm_right, castLEMap_def]⟩

/-- Every one-step embedding map `M.map f` equals a permutation translate of `M.stepMap n`. -/
theorem exists_perm_smul_stepMap {n : ℕ} (f : Fin n ↪ Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ x : M.obj n, M.map f x = σ • M.stepMap n x :=
  let ⟨σ, hσ⟩ := M.exists_perm_smul_castLEMap f
  ⟨σ, fun x ↦ by simpa only [castLEMap_succ] using hσ x⟩
end Basic

/-! ### Morphisms, Isomorphisms, and Tail Isomorphisms -/

section Morphisms
variable {R : Type u} [CommRing R]

/-- A morphism of $\mathrm{FI}$-modules over $R$ (natural transformation $M \to N$). -/
@[ext] structure Hom (M : FIModule.{u, v} R) (N : FIModule.{u, w} R) : Type (max u v w) where
  /-- Component $R$-linear map at degree $n$. -/
  toFun : ∀ n, M.obj n →ₗ[R] N.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : M.obj m),
    toFun n (M.map f x) = N.map f (toFun m x)

namespace Hom
variable {M : FIModule.{u, v} R} {N : FIModule.{u, w} R} {P : FIModule.{u, z} R}
/-- The identity morphism on an $\mathrm{FI}$-module. -/
def id (M : FIModule.{u, v} R) : Hom M M := ⟨fun _ ↦ LinearMap.id, fun _ _ ↦ rfl⟩

/-- Composition of $\mathrm{FI}$-module morphisms. -/
def comp (g : Hom N P) (f : Hom M N) : Hom M P :=
  ⟨fun n ↦ (g.toFun n).comp (f.toFun n), fun h x ↦ by
    change g.toFun _ (f.toFun _ (M.map h x)) = P.map h (g.toFun _ (f.toFun _ x))
    rw [f.naturality, g.naturality]⟩

@[simp, grind =] lemma id_toFun (n : ℕ) (x : M.obj n) : (Hom.id M).toFun n x = x := rfl

@[simp, grind =] lemma comp_toFun (g : Hom N P) (f : Hom M N) (n : ℕ) (x : M.obj n) :
    (g.comp f).toFun n x = g.toFun n (f.toFun n x) := rfl

@[simp] lemma id_comp (f : Hom M N) : (Hom.id N).comp f = f := by ext n x; rfl

@[simp] lemma comp_id (f : Hom M N) : f.comp (Hom.id M) = f := by ext n x; rfl

lemma comp_assoc {Q : FIModule R} (h : Hom P Q) (g : Hom N P) (f : Hom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext n x; rfl

@[simp, grind =] lemma map_smul_perm (φ : Hom M N) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : M.obj n) : φ.toFun n (σ • x) = σ • φ.toFun n x := φ.naturality σ.toEmbedding x

/-- Pointwise `AddCommGroup` structure on morphisms `Hom M N`. -/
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

/-- Pointwise $R$-module structure on morphisms `Hom M N`. -/
instance instModule : Module R (Hom M N) where
  smul r φ := ⟨fun n ↦ r • φ.toFun n,
    fun f x ↦ by simp only [LinearMap.smul_apply, map_smul, φ.naturality]⟩
  one_smul _ := Hom.ext (funext fun _ ↦ one_smul R _)
  mul_smul _ _ _ := Hom.ext (funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := Hom.ext (funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := Hom.ext (funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := Hom.ext (funext fun _ ↦ zero_smul R _)

@[simp, grind =] lemma smul_toFun (r : R) (φ : Hom M N) (n : ℕ) (x : M.obj n) :
    (r • φ).toFun n x = r • φ.toFun n x := rfl
end Hom

/-- An isomorphism of $\mathrm{FI}$-modules over $R$ (natural isomorphism $M \cong N$). -/
@[ext] structure Iso (M : FIModule.{u, v} R) (N : FIModule.{u, w} R) : Type (max u v w) where
  /-- Degreewise $R$-linear equivalence $M_n \simeq_R N_n$. -/
  objEquiv : ∀ n, M.obj n ≃ₗ[R] N.obj n
  /-- Naturality with respect to injections `Fin m ↪ Fin n`. -/
  naturality : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) (x : M.obj m),
    objEquiv n (M.map f x) = N.map f (objEquiv m x)

namespace Iso
variable {M : FIModule.{u, v} R} {N : FIModule.{u, w} R} {P : FIModule.{u, z} R}
/-- The identity isomorphism on an $\mathrm{FI}$-module. -/
def refl (M : FIModule.{u, v} R) : Iso M M := ⟨fun n ↦ LinearEquiv.refl R (M.obj n), fun _ _ ↦ rfl⟩

lemma naturality_symm (e : Iso M N) {m n : ℕ} (f : Fin m ↪ Fin n) (y : N.obj m) :
    (e.objEquiv n).symm (N.map f y) = M.map f ((e.objEquiv m).symm y) :=
  (e.objEquiv n).injective
    (by rw [LinearEquiv.apply_symm_apply, e.naturality, LinearEquiv.apply_symm_apply])

/-- The inverse isomorphism $N \cong M$. -/
def symm (e : Iso M N) : Iso N M := ⟨fun n ↦ (e.objEquiv n).symm, fun f y ↦ e.naturality_symm f y⟩

/-- Composition of $\mathrm{FI}$-module isomorphisms. -/
def trans (e₁ : Iso M N) (e₂ : Iso N P) : Iso M P :=
  ⟨fun n ↦ (e₁.objEquiv n).trans (e₂.objEquiv n),
   fun f x ↦ by dsimp; rw [e₁.naturality, e₂.naturality]⟩

/-- The underlying morphism $M \to N$ of an isomorphism. -/
def toHom (e : Iso M N) : Hom M N :=
  ⟨fun n ↦ (e.objEquiv n).toLinearMap, fun f x ↦ e.naturality f x⟩

@[simp, grind =] lemma refl_objEquiv (n : ℕ) : (refl M).objEquiv n = LinearEquiv.refl R _ := rfl

@[simp, grind =] lemma symm_objEquiv (e : Iso M N) (n : ℕ) :
    e.symm.objEquiv n = (e.objEquiv n).symm := rfl

@[simp, grind =] lemma trans_objEquiv (e₁ : Iso M N) (e₂ : Iso N P) (n : ℕ) :
    (e₁.trans e₂).objEquiv n = (e₁.objEquiv n).trans (e₂.objEquiv n) := rfl

@[simp, grind =] lemma toHom_toFun (e : Iso M N) (n : ℕ) (x : M.obj n) :
    e.toHom.toFun n x = e.objEquiv n x := rfl

lemma finrank_eq (e : Iso M N) (n : ℕ) :
    Module.finrank R (M.obj n) = Module.finrank R (N.obj n) := (e.objEquiv n).finrank_eq
end Iso

/-- A tail isomorphism between $\mathrm{FI}$-modules $M$ and $M'$ starting at degree $N$. -/
@[ext] structure TailIsoFrom (N : ℕ) (M : FIModule.{u, v} R) (M' : FIModule.{u, w} R) :
    Type (max u v w) where
  /-- Degreewise $R$-linear equivalence $M_n \simeq_R M'_n$ for $n \ge N$. -/
  objEquiv : ∀ {n : ℕ}, N ≤ n → M.obj n ≃ₗ[R] M'.obj n
  /-- Naturality on degrees $\ge N$. -/
  naturality : ∀ {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n) (x : M.obj m),
    objEquiv (hm.trans (Fin.le_of_embedding f)) (M.map f x) = M'.map f (objEquiv hm x)

namespace TailIsoFrom
variable {N : ℕ} {M : FIModule.{u, v} R} {M' : FIModule.{u, w} R} {P : FIModule.{u, z} R}
/-- The identity tail isomorphism from degree $N$. -/
def refl (N : ℕ) (M : FIModule.{u, v} R) : TailIsoFrom N M M :=
  ⟨fun _ ↦ LinearEquiv.refl R _, fun _ _ _ ↦ rfl⟩

lemma naturality_symm (e : TailIsoFrom N M M') {m n : ℕ} (hm : N ≤ m) (f : Fin m ↪ Fin n)
    (y : M'.obj m) :
    (e.objEquiv (hm.trans (Fin.le_of_embedding f))).symm (M'.map f y) =
      M.map f ((e.objEquiv hm).symm y) :=
  (e.objEquiv (hm.trans (Fin.le_of_embedding f))).injective
    (by rw [LinearEquiv.apply_symm_apply, e.naturality hm f, LinearEquiv.apply_symm_apply])

/-- The inverse tail isomorphism. -/
def symm (e : TailIsoFrom N M M') : TailIsoFrom N M' M :=
  ⟨fun hn ↦ (e.objEquiv hn).symm, fun hm f y ↦ e.naturality_symm hm f y⟩

/-- Composition of tail isomorphisms from the same threshold $N$. -/
def trans (e₁ : TailIsoFrom N M M') (e₂ : TailIsoFrom N M' P) : TailIsoFrom N M P :=
  ⟨fun hn ↦ (e₁.objEquiv hn).trans (e₂.objEquiv hn),
   fun hm f x ↦ by dsimp; rw [e₁.naturality hm f x, e₂.naturality hm f]⟩

/-- Restricting a tail isomorphism from threshold $N$ to $N' \ge N$. -/
def mono {N' : ℕ} (e : TailIsoFrom N M M') (h : N ≤ N') : TailIsoFrom N' M M' :=
  ⟨fun hn ↦ e.objEquiv (h.trans hn), fun hm f x ↦ e.naturality (h.trans hm) f x⟩

/-- Promoting a global isomorphism to a tail isomorphism from any degree $N$. -/
def ofIso (N : ℕ) (e : Iso M M') : TailIsoFrom N M M' :=
  ⟨fun {n} _ ↦ e.objEquiv n, fun _ f x ↦ e.naturality f x⟩

@[simp, grind =] lemma refl_objEquiv {n : ℕ} (hn : N ≤ n) :
    (refl N M).objEquiv hn = LinearEquiv.refl R (M.obj n) := rfl

@[simp, grind =] lemma symm_objEquiv (e : TailIsoFrom N M M') {n : ℕ} (hn : N ≤ n) :
    e.symm.objEquiv hn = (e.objEquiv hn).symm := rfl

@[simp, grind =] lemma trans_objEquiv (e₁ : TailIsoFrom N M M') (e₂ : TailIsoFrom N M' P)
    {n : ℕ} (hn : N ≤ n) :
    (e₁.trans e₂).objEquiv hn = (e₁.objEquiv hn).trans (e₂.objEquiv hn) := rfl

@[simp, grind =] lemma mono_objEquiv {N' : ℕ} (e : TailIsoFrom N M M') (h : N ≤ N') {n : ℕ}
    (hn : N' ≤ n) : (e.mono h).objEquiv hn = e.objEquiv (h.trans hn) := rfl

@[simp, grind =] lemma ofIso_objEquiv (N : ℕ) (e : Iso M M') {n : ℕ} (hn : N ≤ n) :
    (ofIso N e).objEquiv hn = e.objEquiv n := rfl

lemma finrank_eq (e : TailIsoFrom N M M') {n : ℕ} (hn : N ≤ n) :
    Module.finrank R (M.obj n) = Module.finrank R (M'.obj n) := (e.objEquiv hn).finrank_eq
end TailIsoFrom
end Morphisms
end FIModule

/-! ### $\mathrm{FI}$-Submodules, Quotients, Kernels, and Ranges -/

/-- An $\mathrm{FI}$-submodule of $M$: a degreewise family of $R$-submodules closed under all
$\mathrm{FI}$-transition maps. -/
@[ext] structure FISubmodule {R : Type u} [CommRing R] (M : FIModule.{u, v} R) : Type v where
  /-- Degree-$n$ carrier submodule of $M_n$. -/
  carrier : ∀ n, Submodule R (M.obj n)
  /-- Closure under all injections `Fin m ↪ Fin n`. -/
  map_mem : ∀ {m n : ℕ} (f : Fin m ↪ Fin n) {x : M.obj m}, x ∈ carrier m → M.map f x ∈ carrier n

namespace FISubmodule
variable {R : Type u} [CommRing R] {M : FIModule.{u, v} R}
lemma smul_mem (S : FISubmodule M) {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : M.obj n}
    (hx : x ∈ S.carrier n) : σ • x ∈ S.carrier n := S.map_mem σ.toEmbedding hx

/-- Complete lattice structure on $\mathrm{FI}$-submodules of $M$, ordered degreewise. -/
instance instCompleteLattice : CompleteLattice (FISubmodule M) where
  le S T := ∀ n, S.carrier n ≤ T.carrier n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := (h₁ n).trans (h₂ n)
  le_antisymm _ _ h₁ h₂ := FISubmodule.ext (funext fun n ↦ le_antisymm (h₁ n) (h₂ n))
  bot := ⟨fun _ ↦ ⊥, fun {_ _} f {_} hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩
  bot_le _ _ := bot_le
  top := ⟨fun _ ↦ ⊤, fun {_ _} _ {_} _ ↦ trivial⟩
  le_top _ _ := le_top
  inf S T := ⟨fun n ↦ S.carrier n ⊓ T.carrier n,
    fun {_ _} f {_} hx ↦ ⟨S.map_mem f hx.1, T.map_mem f hx.2⟩⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ n := le_inf (h₁ n) (h₂ n)
  sup S T := ⟨fun n ↦ S.carrier n ⊔ T.carrier n, fun {_ _} f {_} hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]; exact Submodule.add_mem_sup (S.map_mem f ha) (T.map_mem f hb)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ n := sup_le (h₁ n) (h₂ n)
  sSup 𝒮 := ⟨fun n ↦ ⨆ S ∈ 𝒮, S.carrier n, fun {_ _} f {x} hx ↦ by
    have hle : (⨆ S ∈ 𝒮, S.carrier _).map (M.map f) ≤ ⨆ S ∈ 𝒮, S.carrier _ := by
      simp only [Submodule.map_iSup]
      exact iSup₂_le fun S hS ↦ le_iSup₂_of_le S hS fun _ ⟨_, hz, hy⟩ ↦ hy ▸ S.map_mem f hz
    exact hle ⟨x, hx, rfl⟩⟩
  isLUB_sSup 𝒮 := ⟨fun S hS n ↦ le_iSup₂ (f := fun T (_ : T ∈ 𝒮) ↦ T.carrier n) S hS,
    fun _ hT n ↦ iSup₂_le fun S hS ↦ hT hS n⟩
  sInf 𝒮 := ⟨fun n ↦ ⨅ S ∈ 𝒮, S.carrier n, fun {_ _} f {_} hx ↦
    (Submodule.mem_iInf _).mpr fun S ↦ (Submodule.mem_iInf _).mpr fun hS ↦
      S.map_mem f ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx S) hS)⟩
  isGLB_sInf 𝒮 := ⟨fun S hS n ↦ iInf₂_le S hS, fun _ hT n ↦ le_iInf₂ fun S hS ↦ hT hS n⟩

lemma le_def {S T : FISubmodule M} : S ≤ T ↔ ∀ n, S.carrier n ≤ T.carrier n := Iff.rfl

@[simp, grind =] lemma bot_carrier (n : ℕ) : (⊥ : FISubmodule M).carrier n = ⊥ := rfl

@[simp, grind =] lemma top_carrier (n : ℕ) : (⊤ : FISubmodule M).carrier n = ⊤ := rfl

@[simp, grind =] lemma inf_carrier (S T : FISubmodule M) (n : ℕ) :
    (S ⊓ T).carrier n = S.carrier n ⊓ T.carrier n := rfl

@[simp, grind =] lemma sup_carrier (S T : FISubmodule M) (n : ℕ) :
    (S ⊔ T).carrier n = S.carrier n ⊔ T.carrier n := rfl

@[simp, grind =] lemma sSup_carrier (𝒮 : Set (FISubmodule M)) (n : ℕ) :
    (sSup 𝒮).carrier n = ⨆ S ∈ 𝒮, S.carrier n := rfl

@[simp, grind =] lemma sInf_carrier (𝒮 : Set (FISubmodule M)) (n : ℕ) :
    (sInf 𝒮).carrier n = ⨅ S ∈ 𝒮, S.carrier n := rfl

/-- The $\mathrm{FI}$-module obtained by restricting $M$ to an $\mathrm{FI}$-submodule $S$. -/
def toFIModule (S : FISubmodule M) : FIModule.{u, v} R :=
  ⟨fun n ↦ S.carrier n, fun f ↦ (M.map f).restrict fun _ hx ↦ S.map_mem f hx,
   fun n x ↦ Subtype.ext (M.map_id n x.1), fun g f x ↦ Subtype.ext (M.map_comp g f x.1)⟩

lemma toFIModule_obj (S : FISubmodule M) (n : ℕ) : S.toFIModule.obj n = S.carrier n := rfl

@[simp, grind =] lemma toFIModule_map_val (S : FISubmodule M) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : S.toFIModule.obj m) : (S.toFIModule.map f x).1 = M.map f x.1 := rfl

/-- The canonical inclusion morphism $S \hookrightarrow M$. -/
def inclusionHom (S : FISubmodule M) : FIModule.Hom S.toFIModule M :=
  ⟨fun n ↦ (S.carrier n).subtype, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma inclusionHom_toFun (S : FISubmodule M) (n : ℕ) (x : S.toFIModule.obj n) :
    S.inclusionHom.toFun n x = x.1 := rfl

lemma inclusionHom_injective (S : FISubmodule M) (n : ℕ) :
    Function.Injective (S.inclusionHom.toFun n) := Subtype.val_injective

/-- The quotient $\mathrm{FI}$-module $M / S$ with degree-$n$ component $M_n / S_n$. -/
def quotient (S : FISubmodule M) : FIModule.{u, v} R :=
  ⟨fun n ↦ M.obj n ⧸ S.carrier n,
   fun f ↦ Submodule.mapQ (S.carrier _) (S.carrier _) (M.map f) (fun _ hx ↦ S.map_mem f hx),
   fun n x ↦ let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ x
     hy ▸ congrArg Submodule.Quotient.mk (M.map_id n y),
   fun g f x ↦ let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ x
     hy ▸ congrArg Submodule.Quotient.mk (M.map_comp g f y)⟩

lemma quotient_obj (S : FISubmodule M) (n : ℕ) : S.quotient.obj n = (M.obj n ⧸ S.carrier n) := rfl

@[simp, grind =] lemma quotient_map_mk (S : FISubmodule M) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : M.obj m) :
    S.quotient.map f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (M.map f x) := rfl

/-- The canonical surjective quotient morphism $M \to M / S$. -/
def quotientMkHom (S : FISubmodule M) : FIModule.Hom M S.quotient :=
  ⟨fun n ↦ (S.carrier n).mkQ, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma quotientMkHom_toFun (S : FISubmodule M) (n : ℕ) (x : M.obj n) :
    S.quotientMkHom.toFun n x = Submodule.Quotient.mk x := rfl

lemma quotientMkHom_surjective (S : FISubmodule M) (n : ℕ) :
    Function.Surjective (S.quotientMkHom.toFun n) := Submodule.Quotient.mk_surjective _

/-- The smallest $\mathrm{FI}$-submodule of $M$ containing a degree-indexed family of sets $T$. -/
def generate (M : FIModule.{u, v} R) (T : ∀ n, Set (M.obj n)) : FISubmodule M :=
  ⟨fun n ↦ Submodule.span R {y : M.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, M.map f x = y},
   fun {_ _} g {_} hz ↦ Submodule.span_induction
     (fun _ ⟨m, f, x, hxT, hy⟩ ↦
       Submodule.subset_span ⟨m, f.trans g, x, hxT, hy ▸ M.map_comp g f x⟩)
     (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
     (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz⟩

@[simp, grind =] lemma generate_carrier (T : ∀ n, Set (M.obj n)) (n : ℕ) :
    (generate M T).carrier n = Submodule.span R
      {y : M.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, M.map f x = y} := rfl

lemma subset_generate (T : ∀ n, Set (M.obj n)) (n : ℕ) :
    T n ⊆ ((generate M T).carrier n : Set (M.obj n)) :=
  fun x hx ↦ Submodule.subset_span ⟨n, Function.Embedding.refl (Fin n), x, hx, M.map_id n x⟩

lemma generate_le_iff {T : ∀ n, Set (M.obj n)} {S : FISubmodule M} :
    generate M T ≤ S ↔ ∀ n, T n ⊆ (S.carrier n : Set (M.obj n)) :=
  ⟨fun h n _ hx ↦ h n (subset_generate T n hx),
   fun h _ ↦ Submodule.span_le.mpr fun _ ⟨_, f, _, hxT, heq⟩ ↦ heq ▸ S.map_mem f (h _ hxT)⟩

lemma generate_eq_top_iff {T : ∀ n, Set (M.obj n)} :
    generate M T = ⊤ ↔ ∀ n, Submodule.span R
      {y : M.obj n | ∃ m, ∃ (f : Fin m ↪ Fin n), ∃ x ∈ T m, M.map f x = y} = ⊤ :=
  ⟨fun h n ↦ congrArg (fun S ↦ S.carrier n) h, fun h ↦ FISubmodule.ext (funext h)⟩
end FISubmodule

namespace FIModule
namespace Hom
variable {R : Type u} [CommRing R] {M : FIModule.{u, v} R} {N : FIModule.{u, w} R}
/-- The kernel of an $\mathrm{FI}$-module morphism as an $\mathrm{FI}$-submodule of the domain. -/
def ker (φ : Hom M N) : FISubmodule M :=
  ⟨fun n ↦ LinearMap.ker (φ.toFun n), fun {_ _} f {_} hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [φ.naturality, hx, map_zero]⟩

@[simp, grind =] lemma ker_carrier (φ : Hom M N) (n : ℕ) :
    φ.ker.carrier n = LinearMap.ker (φ.toFun n) := rfl

lemma mem_ker_iff (φ : Hom M N) {n : ℕ} (x : M.obj n) :
    x ∈ φ.ker.carrier n ↔ φ.toFun n x = 0 := LinearMap.mem_ker

lemma ker_eq_bot_iff (φ : Hom M N) : φ.ker = ⊥ ↔ ∀ n, Function.Injective (φ.toFun n) :=
  ⟨fun h n ↦ LinearMap.ker_eq_bot.mp (congrArg (fun S ↦ S.carrier n) h),
   fun h ↦ FISubmodule.ext (funext fun n ↦ LinearMap.ker_eq_bot.mpr (h n))⟩

/-- The range of an $\mathrm{FI}$-module morphism as an $\mathrm{FI}$-submodule of the target. -/
def range (φ : Hom M N) : FISubmodule N :=
  ⟨fun n ↦ LinearMap.range (φ.toFun n),
   fun {_ _} f {_} ⟨x, hx⟩ ↦ ⟨M.map f x, hx ▸ φ.naturality f x⟩⟩

@[simp, grind =] lemma range_carrier (φ : Hom M N) (n : ℕ) :
    φ.range.carrier n = LinearMap.range (φ.toFun n) := rfl

lemma mem_range_iff (φ : Hom M N) {n : ℕ} (y : N.obj n) :
    y ∈ φ.range.carrier n ↔ ∃ x : M.obj n, φ.toFun n x = y := Iff.rfl

lemma range_eq_top_iff (φ : Hom M N) : φ.range = ⊤ ↔ ∀ n, Function.Surjective (φ.toFun n) :=
  ⟨fun h n ↦ LinearMap.range_eq_top.mp (congrArg (fun S ↦ S.carrier n) h),
   fun h ↦ FISubmodule.ext (funext fun n ↦ LinearMap.range_eq_top.mpr (h n))⟩

/-- First isomorphism theorem: $M / \ker \varphi \cong \mathrm{im}\,\varphi$. -/
noncomputable def quotKerEquivRange (φ : Hom M N) : Iso φ.ker.quotient φ.range.toFIModule :=
  ⟨fun n ↦ (φ.toFun n).quotKerEquivRange, fun f x ↦
    let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (φ.ker.carrier _) x
    hy ▸ Subtype.ext (φ.naturality f y)⟩
end Hom

/-! ### Finite Generation, Generation Degree, Preservation, and Combinators -/

section Finiteness
variable {R : Type u} [CommRing R]

/-- An $\mathrm{FI}$-module has finite degrees if each $M_n$ is finitely generated over $R$. -/
def IsFiniteDegree (M : FIModule.{u, v} R) : Prop := ∀ n, Module.Finite R (M.obj n)

lemma isFiniteDegree_def (M : FIModule.{u, v} R) :
    M.IsFiniteDegree ↔ ∀ n, Module.Finite R (M.obj n) := Iff.rfl

/-- An $\mathrm{FI}$-module is generated in degree $\le d$ if every $M_n$ is spanned over $R$ by
images of elements from degrees $m \le d$. -/
def IsGeneratedInDegreeLE (M : FIModule.{u, v} R) (d : ℕ) : Prop :=
  ∀ n, Submodule.span R
    {y : M.obj n | ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (x : M.obj m), M.map f x = y} = ⊤

lemma isGeneratedInDegreeLE_def (M : FIModule.{u, v} R) (d : ℕ) :
    M.IsGeneratedInDegreeLE d ↔ ∀ n, Submodule.span R
      {y : M.obj n | ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (x : M.obj m), M.map f x = y} = ⊤ := Iff.rfl

lemma IsGeneratedInDegreeLE.mono {M : FIModule.{u, v} R} {d d' : ℕ}
    (h : M.IsGeneratedInDegreeLE d) (hdd' : d ≤ d') : M.IsGeneratedInDegreeLE d' := fun n ↦
  top_unique <| (h n).symm.le.trans <| Submodule.span_mono fun _ ⟨m, hmd, f, x, hxy⟩ ↦
    ⟨m, hmd.trans hdd', f, x, hxy⟩

/-- Generation in degree $\le d$ is equivalent to $M_{n + 1}$ being spanned over $R$ by all
one-step transition images from $M_n$ for every $n \ge d$. -/
theorem isGeneratedInDegreeLE_iff_step_span (M : FIModule.{u, v} R) (d : ℕ) :
    M.IsGeneratedInDegreeLE d ↔
      ∀ n ≥ d, Submodule.span R
        {y : M.obj (n + 1) | ∃ (f : Fin n ↪ Fin (n + 1)) (x : M.obj n), M.map f x = y} = ⊤ := by
  refine ⟨fun h n hn ↦ top_unique ((h (n + 1)).symm.le.trans (Submodule.span_mono ?_)),
    fun h n ↦ ?_⟩
  · rintro _ ⟨m, hmd, f, x, rfl⟩
    obtain ⟨σ, hσ⟩ := FISet.exists_perm_trans_castLEEmb f
    refine ⟨(FISet.stepEmb n).trans σ.toEmbedding, M.castLEMap (hmd.trans hn) x, ?_⟩
    rw [castLEMap_def, ← M.map_comp, ← hσ]; exact congrArg (fun e ↦ M.map e x) (by ext; rfl)
  · induction n with
    | zero =>
      rw [eq_top_iff]; intro y _
      exact Submodule.subset_span
        ⟨0, Nat.zero_le d, Function.Embedding.refl (Fin 0), y, M.map_id 0 y⟩
    | succ k ih =>
      by_cases hk : k + 1 ≤ d
      · rw [eq_top_iff]; intro y _
        exact Submodule.subset_span
          ⟨k + 1, hk, Function.Embedding.refl (Fin (k + 1)), y, M.map_id (k + 1) y⟩
      · refine top_unique ((h k (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hk))).symm.le.trans ?_)
        rw [Submodule.span_le]; rintro _ ⟨g, z, rfl⟩
        refine span_map_le_span (M.map g) ih ?_ z
        rintro _ ⟨m, hmd, f, x, rfl⟩; exact ⟨m, hmd, f.trans g, x, M.map_comp g f x⟩

/-- An $\mathrm{FI}$-module is finitely generated if there exists a finite set of homogeneous
generators across all degrees whose $\mathrm{FI}$-translates span every $M_n$ over $R$. -/
def IsFinitelyGenerated (M : FIModule.{u, v} R) : Prop :=
  ∃ S : Finset (Σ n, M.obj n), ∀ n, Submodule.span R
    {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤

lemma isFinitelyGenerated_def (M : FIModule.{u, v} R) :
    M.IsFinitelyGenerated ↔ ∃ S : Finset (Σ n, M.obj n), ∀ n, Submodule.span R
      {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y} = ⊤ := Iff.rfl

/-- Over any commutative ring $R$, an $\mathrm{FI}$-module is finitely generated iff it has finite
degrees and is generated in some bounded degree $d$. -/
theorem isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE
    (M : FIModule.{u, v} R) :
    M.IsFinitelyGenerated ↔ M.IsFiniteDegree ∧ ∃ d, M.IsGeneratedInDegreeLE d := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨hfin, d, hd⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ ?_, S.sup Sigma.fst, fun n ↦ top_unique ((hS n).symm.le.trans
      (Submodule.span_mono fun _ ⟨p, hp, f, h⟩ ↦
        ⟨p.1, Finset.le_sup (f := Sigma.fst) hp, f, p.2, h⟩))⟩
    let φ : (p : S) × (Fin p.1.1 ↪ Fin n) → M.obj n := fun q ↦ M.map q.2 q.1.1.2
    have hTfin : {y : M.obj n | ∃ p ∈ S, ∃ f : Fin p.1 ↪ Fin n, M.map f p.2 = y}.Finite :=
      (Set.finite_range φ).subset fun _ ⟨p, hp, f, h⟩ ↦ ⟨⟨⟨p, hp⟩, f⟩, h⟩
    exact ⟨⟨hTfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hS n⟩⟩
  · choose G hG using fun m : ℕ ↦ (hfin m).fg_top
    let S : Finset (Σ n, M.obj n) :=
      (Finset.range (d + 1)).biUnion fun m ↦ (G m).image fun x ↦ ⟨m, x⟩
    refine ⟨S, fun n ↦ top_unique ((hd n).symm.le.trans (Submodule.span_le.mpr ?_))⟩
    rintro _ ⟨m, hmd, f, x, rfl⟩
    refine span_map_le_span (M.map f) (hG m) ?_ x
    exact fun g hg ↦ ⟨⟨m, g⟩, Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmd), Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩, f, rfl⟩

section Preservation
variable {M : FIModule.{u, v} R} {N : FIModule.{u, w} R}
section HomPres
variable (φ : Hom M N)
lemma isFiniteDegree_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hM : M.IsFiniteDegree) : N.IsFiniteDegree := fun n ↦
  let _ := hM n; Module.Finite.of_surjective (φ.toFun n) (hφ n)

lemma isGeneratedInDegreeLE_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n)) {d : ℕ}
    (hM : M.IsGeneratedInDegreeLE d) : N.IsGeneratedInDegreeLE d := fun n ↦ by
  rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := hφ n y
  refine span_map_le_span (φ.toFun n) (hM n) ?_ x
  rintro _ ⟨m, hmd, f, x₀, rfl⟩; exact ⟨m, hmd, f, φ.toFun m x₀, (φ.naturality f x₀).symm⟩

lemma isFinitelyGenerated_of_surjective (hφ : ∀ n, Function.Surjective (φ.toFun n))
    (hM : M.IsFinitelyGenerated) : N.IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE] at hM ⊢
  exact ⟨isFiniteDegree_of_surjective φ hφ hM.1,
    let ⟨d, hd⟩ := hM.2; ⟨d, isGeneratedInDegreeLE_of_surjective φ hφ hd⟩⟩
end HomPres
lemma isFiniteDegree_quotient (S : FISubmodule M) (hM : M.IsFiniteDegree) :
    S.quotient.IsFiniteDegree :=
  isFiniteDegree_of_surjective S.quotientMkHom S.quotientMkHom_surjective hM

lemma isGeneratedInDegreeLE_quotient (S : FISubmodule M) {d : ℕ} (hM : M.IsGeneratedInDegreeLE d) :
    S.quotient.IsGeneratedInDegreeLE d :=
  isGeneratedInDegreeLE_of_surjective S.quotientMkHom S.quotientMkHom_surjective hM

lemma isFinitelyGenerated_quotient (S : FISubmodule M) (hM : M.IsFinitelyGenerated) :
    S.quotient.IsFinitelyGenerated :=
  isFinitelyGenerated_of_surjective S.quotientMkHom S.quotientMkHom_surjective hM

lemma Iso.isFiniteDegree_iff (e : Iso M N) : M.IsFiniteDegree ↔ N.IsFiniteDegree :=
  ⟨isFiniteDegree_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isFiniteDegree_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

lemma Iso.isGeneratedInDegreeLE_iff (e : Iso M N) (d : ℕ) :
    M.IsGeneratedInDegreeLE d ↔ N.IsGeneratedInDegreeLE d :=
  ⟨isGeneratedInDegreeLE_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isGeneratedInDegreeLE_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

lemma Iso.isFinitelyGenerated_iff (e : Iso M N) : M.IsFinitelyGenerated ↔ N.IsFinitelyGenerated :=
  ⟨isFinitelyGenerated_of_surjective e.toHom fun n ↦ (e.objEquiv n).surjective,
   isFinitelyGenerated_of_surjective e.symm.toHom fun n ↦ (e.objEquiv n).symm.surjective⟩

private lemma tailIsoFrom_gen_fwd {K d : ℕ} {A : FIModule.{u, v} R} {B : FIModule.{u, w} R}
    (e : TailIsoFrom K A B) (hd : K ≤ d) (h : A.IsGeneratedInDegreeLE d) :
    B.IsGeneratedInDegreeLE d := by
  rw [isGeneratedInDegreeLE_iff_step_span] at h ⊢
  intro n hn; have hKn : K ≤ n := hd.trans hn; have hKn1 : K ≤ n + 1 := hKn.trans (Nat.le_succ n)
  rw [eq_top_iff]; intro y _
  have hm : (e.objEquiv hKn1).toLinearMap ((e.objEquiv hKn1).symm y) ∈ Submodule.span R
      {w : B.obj (n + 1) | ∃ (f : Fin n ↪ Fin (n + 1)) (x : B.obj n), B.map f x = w} := by
    refine span_map_le_span (e.objEquiv hKn1).toLinearMap (h n hn) ?_ ((e.objEquiv hKn1).symm y)
    rintro _ ⟨f, x, rfl⟩; exact ⟨f, e.objEquiv hKn x, (e.naturality hKn f x).symm⟩
  simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hm

lemma TailIsoFrom.finite_iff {K : ℕ} (e : TailIsoFrom K M N) {n : ℕ} (hn : K ≤ n) :
    Module.Finite R (M.obj n) ↔ Module.Finite R (N.obj n) :=
  ⟨fun _ ↦ Module.Finite.of_surjective (e.objEquiv hn).toLinearMap (e.objEquiv hn).surjective,
   fun _ ↦ Module.Finite.of_surjective (e.objEquiv hn).symm.toLinearMap
     (e.objEquiv hn).symm.surjective⟩

lemma TailIsoFrom.isGeneratedInDegreeLE_iff {K : ℕ} (e : TailIsoFrom K M N) {d : ℕ} (hd : K ≤ d) :
    M.IsGeneratedInDegreeLE d ↔ N.IsGeneratedInDegreeLE d :=
  ⟨tailIsoFrom_gen_fwd e hd, tailIsoFrom_gen_fwd e.symm hd⟩

lemma TailIsoFrom.exists_isGeneratedInDegreeLE_iff {K : ℕ} (e : TailIsoFrom K M N) :
    (∃ d, M.IsGeneratedInDegreeLE d) ↔ (∃ d, N.IsGeneratedInDegreeLE d) :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨max d K, (e.isGeneratedInDegreeLE_iff (le_max_right d K)).mp
     (hd.mono (le_max_left d K))⟩,
   fun ⟨d, hd⟩ ↦ ⟨max d K, (e.isGeneratedInDegreeLE_iff (le_max_right d K)).mpr
     (hd.mono (le_max_left d K))⟩⟩

lemma TailIsoFrom.isFinitelyGenerated_of_lt {K : ℕ} (e : TailIsoFrom K M N)
    (hM : M.IsFinitelyGenerated) (hfin : ∀ n < K, Module.Finite R (N.obj n)) :
    N.IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE] at hM ⊢
  exact ⟨fun n ↦ if hn : n < K then hfin n hn else (e.finite_iff (Nat.le_of_not_lt hn)).mp (hM.1 n),
    e.exists_isGeneratedInDegreeLE_iff.mp hM.2⟩
end Preservation

section Combinators
/-- Binary direct sum (biproduct) $M \oplus N$ of two $\mathrm{FI}$-modules over $R$. -/
def prod (M : FIModule.{u, v} R) (N : FIModule.{u, w} R) : FIModule.{u, max v w} R :=
  ⟨fun n ↦ M.obj n × N.obj n, fun f ↦ LinearMap.prodMap (M.map f) (N.map f),
   fun n p ↦ Prod.ext (M.map_id n p.1) (N.map_id n p.2),
   fun g f p ↦ Prod.ext (M.map_comp g f p.1) (N.map_comp g f p.2)⟩

lemma prod_obj (M : FIModule.{u, v} R) (N : FIModule.{u, w} R) (n : ℕ) :
    (M.prod N).obj n = (M.obj n × N.obj n) := rfl

@[simp, grind =] lemma prod_map (M : FIModule.{u, v} R) (N : FIModule.{u, w} R)
    {m n : ℕ} (f : Fin m ↪ Fin n) (p : M.obj m × N.obj m) :
    (M.prod N).map f p = (M.map f p.1, N.map f p.2) := rfl

lemma isFiniteDegree_prod {M : FIModule.{u, v} R} {N : FIModule.{u, w} R}
    (hM : M.IsFiniteDegree) (hN : N.IsFiniteDegree) : (M.prod N).IsFiniteDegree := fun n ↦ by
  have := hM n; have := hN n; exact (inferInstance : Module.Finite R (M.obj n × N.obj n))

lemma isGeneratedInDegreeLE_prod {M : FIModule.{u, v} R} {N : FIModule.{u, w} R} {d₁ d₂ : ℕ}
    (hM : M.IsGeneratedInDegreeLE d₁) (hN : N.IsGeneratedInDegreeLE d₂) :
    (M.prod N).IsGeneratedInDegreeLE (max d₁ d₂) := fun n ↦ by
  rw [eq_top_iff]; rintro ⟨x, y⟩ _
  let s : Set (M.obj n × N.obj n) :=
    {p | ∃ m ≤ max d₁ d₂, ∃ (f : Fin m ↪ Fin n) (q : (M.prod N).obj m), (M.prod N).map f q = p}
  have h1 : (x, (0 : N.obj n)) ∈ Submodule.span R s := by
    refine span_map_le_span (LinearMap.inl R (M.obj n) (N.obj n)) (hM n) ?_ x
    rintro _ ⟨m, hmd, f, x₀, rfl⟩
    exact ⟨m, hmd.trans (le_max_left d₁ d₂), f, (x₀, 0), Prod.ext rfl (map_zero (N.map f))⟩
  have h2 : ((0 : M.obj n), y) ∈ Submodule.span R s := by
    refine span_map_le_span (LinearMap.inr R (M.obj n) (N.obj n)) (hN n) ?_ y
    rintro _ ⟨m, hmd, f, y₀, rfl⟩
    exact ⟨m, hmd.trans (le_max_right d₁ d₂), f, (0, y₀), Prod.ext (map_zero (M.map f)) rfl⟩
  change (x, y) ∈ Submodule.span R s
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ h1 h2

lemma isFinitelyGenerated_prod {M : FIModule.{u, v} R} {N : FIModule.{u, w} R}
    (hM : M.IsFinitelyGenerated) (hN : N.IsFinitelyGenerated) : (M.prod N).IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE] at hM hN ⊢
  exact ⟨isFiniteDegree_prod hM.1 hN.1,
    let ⟨d₁, h₁⟩ := hM.2; let ⟨d₂, h₂⟩ := hN.2; ⟨max d₁ d₂, isGeneratedInDegreeLE_prod h₁ h₂⟩⟩

/-- Indexed direct sum $\bigoplus_{i \in \iota} F_i$ of a family of $\mathrm{FI}$-modules. -/
def directSum {ι : Type w} (F : ι → FIModule.{u, v} R) : FIModule.{u, max v w} R :=
  ⟨fun n ↦ ⨁ i, (F i).obj n, fun f ↦ DirectSum.lmap fun i ↦ (F i).map f,
   fun n x ↦ by ext i; exact (F i).map_id n (x i),
   fun g f x ↦ by ext i; exact (F i).map_comp g f (x i)⟩

lemma directSum_obj {ι : Type w} (F : ι → FIModule.{u, v} R) (n : ℕ) :
    (directSum F).obj n = ⨁ i, (F i).obj n := rfl

lemma directSum_map_def {ι : Type w} (F : ι → FIModule.{u, v} R) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (directSum F).map f = DirectSum.lmap fun i ↦ (F i).map f := rfl

lemma isFiniteDegree_directSum {ι : Type w} [Finite ι] {F : ι → FIModule.{u, v} R}
    (hF : ∀ i, (F i).IsFiniteDegree) : (directSum F).IsFiniteDegree := fun n ↦ by
  have : ∀ i, Module.Finite R ((F i).obj n) := fun i ↦ hF i n
  exact (inferInstance : Module.Finite R (⨁ i, (F i).obj n))

lemma isGeneratedInDegreeLE_directSum {ι : Type w} {F : ι → FIModule.{u, v} R} {d : ℕ}
    (hF : ∀ i, (F i).IsGeneratedInDegreeLE d) : (directSum F).IsGeneratedInDegreeLE d := by
  classical
  intro n; rw [eq_top_iff]; intro x _
  let s : Set (⨁ i, (F i).obj n) :=
    {p | ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (q : (directSum F).obj m), (directSum F).map f q = p}
  change (x : ⨁ i, (F i).obj n) ∈ Submodule.span R s
  refine DirectSum.induction_on (x : ⨁ i, (F i).obj n) (Submodule.zero_mem _) (fun i y ↦ ?_)
    (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
  refine span_map_le_span (DirectSum.lof R ι (fun j ↦ (F j).obj n) i) (hF i n) ?_ y
  rintro _ ⟨m, hmd, f, y₀, rfl⟩
  exact ⟨m, hmd, f, DirectSum.lof R ι (fun j ↦ (F j).obj m) i y₀,
    DirectSum.lmap_lof (fun j ↦ (F j).map f) i y₀⟩

lemma isFinitelyGenerated_directSum {ι : Type w} [Finite ι] {F : ι → FIModule.{u, v} R}
    (hF : ∀ i, (F i).IsFinitelyGenerated) : (directSum F).IsFinitelyGenerated := by
  classical
  have hfg := fun i ↦
    (isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE (F i)).mp (hF i)
  choose d hd using fun i ↦ (hfg i).2; obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE]
  exact ⟨isFiniteDegree_directSum fun i ↦ (hfg i).1, D,
    isGeneratedInDegreeLE_directSum fun i ↦ (hd i).mono (hD ⟨i, rfl⟩)⟩

private lemma exists_factor_shiftEmb (k : ℕ) {m n : ℕ} (f : Fin m ↪ Fin (n + k)) :
    ∃ (s : ℕ), s ≤ m ∧ ∃ (g : Fin s ↪ Fin n) (h : Fin m ↪ Fin (s + k)),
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
  have hfac : ∀ i : Fin m, FISet.shiftEmb k g (hfun i) = f i := fun i ↦ by
    dsimp only [hfun]; split_ifs with hi
    · rw [FISet.shiftEmb_castAdd]; apply Fin.ext
      change ((S.equivFin.symm (S.equivFin ⟨⟨(f i).val, hi⟩, _⟩)).1).val = (f i).val; simp
    · rw [FISet.shiftEmb_natAdd]; apply Fin.ext; change n + ((f i).val - n) = (f i).val; omega
  exact ⟨S.card, Finset.card_image_le.trans (by
    rw [Finset.card_attach]; exact (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)), g,
    ⟨hfun, fun i j hij ↦ f.injective (by rw [← hfac i, ← hfac j, hij])⟩,
    Function.Embedding.ext hfac⟩

/-- The $k$-fold shift functor $\Sigma^k M$ on $\mathrm{FI}$-modules: $(\Sigma^k M)_n = M_{n+k}$. -/
def shift (k : ℕ) (M : FIModule.{u, v} R) : FIModule.{u, v} R :=
  ⟨fun n ↦ M.obj (n + k), fun f ↦ M.map (FISet.shiftEmb k f),
   fun _ _ ↦ by rw [FISet.shiftEmb_refl, M.map_id],
   fun _ _ _ ↦ by rw [FISet.shiftEmb_trans, M.map_comp]⟩

lemma shift_obj (k : ℕ) (M : FIModule.{u, v} R) (n : ℕ) : (M.shift k).obj n = M.obj (n + k) := rfl

@[simp, grind =] lemma shift_map (k : ℕ) (M : FIModule.{u, v} R) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : M.obj (m + k)) : (M.shift k).map f x = M.map (FISet.shiftEmb k f) x := rfl

lemma finrank_shift (k : ℕ) (M : FIModule.{u, v} R) (n : ℕ) :
    Module.finrank R ((M.shift k).obj n) = Module.finrank R (M.obj (n + k)) := rfl

lemma isFiniteDegree_shift (k : ℕ) {M : FIModule.{u, v} R} (hM : M.IsFiniteDegree) :
    (M.shift k).IsFiniteDegree := fun n ↦ hM (n + k)

/-- Shifting preserves generation degree: if $M$ is generated in degree $\le d$, then so is
`M.shift k`. -/
theorem isGeneratedInDegreeLE_shift (k : ℕ) {M : FIModule.{u, v} R} {d : ℕ}
    (hM : M.IsGeneratedInDegreeLE d) : (M.shift k).IsGeneratedInDegreeLE d := fun n ↦
  top_unique ((hM (n + k)).symm.le.trans (Submodule.span_mono fun _ ⟨m, hmd, f, x₀, hy⟩ ↦ by
    obtain ⟨s, hsm, g, h, htrans⟩ := exists_factor_shiftEmb k f
    exact ⟨s, hsm.trans hmd, g, M.map h x₀, by rw [shift_map, ← M.map_comp, htrans, hy]⟩))

lemma isFinitelyGenerated_shift (k : ℕ) {M : FIModule.{u, v} R} (hM : M.IsFinitelyGenerated) :
    (M.shift k).IsFinitelyGenerated := by
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE] at hM ⊢
  exact ⟨isFiniteDegree_shift k hM.1, let ⟨d, hd⟩ := hM.2; ⟨d, isGeneratedInDegreeLE_shift k hd⟩⟩
end Combinators
end Finiteness
end FIModule

/-! ### Linearization Functor from $\mathrm{FI}$-Sets to $\mathrm{FI}$-Modules -/

namespace FISet
section Linearize
variable (R : Type u) [CommRing R]

/-- The free $\mathrm{FI}$-module functor $R[X]$ linearizing $X$ via `Finsupp`:
$(R[X])_n = (X_n \to_0 R)$. -/
noncomputable def linearize (X : FISet.{v}) : FIModule.{u, max u v} R where
  obj n := X.obj n →₀ R
  map f := Finsupp.lmapDomain R R (X.map f)
  map_id n x := by
    change Finsupp.mapDomain (X.map (Function.Embedding.refl (Fin n))) x = x
    rw [show X.map (Function.Embedding.refl (Fin n)) = _root_.id from funext (X.map_id n)]
    exact Finsupp.mapDomain_id
  map_comp g f x := by
    change Finsupp.mapDomain (X.map (f.trans g)) x =
      Finsupp.mapDomain (X.map g) (Finsupp.mapDomain (X.map f) x)
    rw [show X.map (f.trans g) = X.map g ∘ X.map f from funext (X.map_comp g f)]
    exact Finsupp.mapDomain_comp

lemma linearize_obj (X : FISet.{v}) (n : ℕ) : (X.linearize R).obj n = (X.obj n →₀ R) := rfl

lemma linearize_map_def (X : FISet.{v}) {m n : ℕ} (f : Fin m ↪ Fin n) :
    (X.linearize R).map f = Finsupp.lmapDomain R R (X.map f) := rfl

@[simp, grind =] lemma linearize_map_single (X : FISet.{v}) {m n : ℕ} (f : Fin m ↪ Fin n)
    (x : X.obj m) (r : R) :
    (X.linearize R).map f (Finsupp.single x r) = Finsupp.single (X.map f x) r := by
  classical
  exact Finsupp.mapDomain_single

/-- Action of the linearization functor on morphisms of $\mathrm{FI}$-sets. -/
noncomputable def linearizeHom {X : FISet.{v}} {Y : FISet.{w}} (φ : FISet.Hom X Y) :
    FIModule.Hom (X.linearize R) (Y.linearize R) where
  toFun n := Finsupp.lmapDomain R R (φ.toFun n)
  naturality f x := by
    let x' : X.obj _ →₀ R := x
    change Finsupp.mapDomain (φ.toFun _) (Finsupp.mapDomain (X.map f) x') =
      Finsupp.mapDomain (Y.map f) (Finsupp.mapDomain (φ.toFun _) x')
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · x') (funext (φ.naturality f))

@[simp, grind =] lemma linearizeHom_single {X : FISet.{v}} {Y : FISet.{w}} (φ : FISet.Hom X Y)
    (n : ℕ) (x : X.obj n) (r : R) :
    (linearizeHom R φ).toFun n (Finsupp.single x r) = Finsupp.single (φ.toFun n x) r := by
  classical
  exact Finsupp.mapDomain_single

@[simp] lemma linearizeHom_id (X : FISet.{v}) :
    linearizeHom R (FISet.Hom.id X) = FIModule.Hom.id (X.linearize R) := by
  ext n x; let x' : X.obj n →₀ R := x
  change Finsupp.mapDomain _root_.id x' = x'; exact Finsupp.mapDomain_id

@[simp] lemma linearizeHom_comp {X : FISet.{v}} {Y : FISet.{w}} {Z : FISet.{z}}
    (ψ : FISet.Hom Y Z) (φ : FISet.Hom X Y) :
    linearizeHom R (ψ.comp φ) = (linearizeHom R ψ).comp (linearizeHom R φ) := by
  ext n x; let x' : X.obj n →₀ R := x
  change Finsupp.mapDomain (ψ.toFun n ∘ φ.toFun n) x' =
    Finsupp.mapDomain (ψ.toFun n) (Finsupp.mapDomain (φ.toFun n) x')
  exact Finsupp.mapDomain_comp

/-- Action of the linearization functor on isomorphisms of $\mathrm{FI}$-sets. -/
noncomputable def linearizeIso {X : FISet.{v}} {Y : FISet.{w}} (e : FISet.Iso X Y) :
    FIModule.Iso (X.linearize R) (Y.linearize R) where
  objEquiv n := Finsupp.mapDomain.linearEquiv R R (e.objEquiv n)
  naturality f x := (linearizeHom R e.toHom).naturality f x

@[simp, grind =] lemma linearizeIso_single {X : FISet.{v}} {Y : FISet.{w}} (e : FISet.Iso X Y)
    (n : ℕ) (x : X.obj n) (r : R) :
    (linearizeIso R e).objEquiv n (Finsupp.single x r) = Finsupp.single (e.objEquiv n x) r := by
  classical
  exact Finsupp.mapDomain_single

/-- Action of the linearization functor on tail isomorphisms of $\mathrm{FI}$-sets. -/
noncomputable def linearizeTailIsoFrom {N : ℕ} {X : FISet.{v}} {Y : FISet.{w}}
    (e : FISet.TailIsoFrom N X Y) :
    FIModule.TailIsoFrom N (X.linearize R) (Y.linearize R) where
  objEquiv hn := Finsupp.mapDomain.linearEquiv R R (e.objEquiv hn)
  naturality hm f x := by
    let x' : X.obj _ →₀ R := x
    change Finsupp.mapDomain (e.objEquiv (hm.trans (Fin.le_of_embedding f)))
        (Finsupp.mapDomain (X.map f) x') =
      Finsupp.mapDomain (Y.map f) (Finsupp.mapDomain (e.objEquiv hm) x')
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · x') (funext (e.naturality hm f))

/-- Over any nontrivial commutative ring $R$, the `finrank` of $(R[X])_n$ for finite $X_n$ equals
the cardinality $|X_n|$. -/
theorem finrank_linearize [Nontrivial R] (X : FISet.{v}) (n : ℕ) [Finite (X.obj n)] :
    Module.finrank R ((X.linearize R).obj n) = Nat.card (X.obj n) := by
  classical
  have := Fintype.ofFinite (X.obj n)
  change Module.finrank R (X.obj n →₀ R) = Nat.card (X.obj n)
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

lemma isFiniteDegree_linearize {X : FISet.{v}} (hX : X.IsFiniteDegree) :
    (X.linearize R).IsFiniteDegree := fun n ↦ by
  have := hX n; exact (inferInstance : Module.Finite R (X.obj n →₀ R))

/-- Over any nontrivial commutative ring $R$, $R[X]$ has finite degrees iff $X$ does. -/
theorem isFiniteDegree_linearize_iff [Nontrivial R] (X : FISet.{v}) :
    (X.linearize R).IsFiniteDegree ↔ X.IsFiniteDegree := by
  classical
  refine ⟨fun h n ↦ ?_, isFiniteDegree_linearize R⟩
  obtain ⟨G, hG⟩ := (show Module.Finite R (X.obj n →₀ R) from h n).fg_top
  let supp : Finset (X.obj n) := G.biUnion Finsupp.support
  refine Finite.of_injective (β := supp) (fun x ↦ ⟨x, ?_⟩) (fun _ _ h ↦ congrArg Subtype.val h)
  have hmem : ∀ v ∈ Submodule.span R (G : Set (X.obj n →₀ R)), v.support ⊆ supp := fun v hv ↦
    Submodule.span_induction (fun _ hg ↦ Finset.subset_biUnion_of_mem _ hg) (by simp)
      (fun _ _ _ _ ha hb ↦ Finsupp.support_add.trans (Finset.union_subset ha hb))
      (fun _ _ _ ha ↦ Finsupp.support_smul.trans ha) hv
  exact hmem (Finsupp.single x (1 : R)) (by rw [hG]; trivial)
    (Finsupp.mem_support_iff.mpr (by simp))

/-- Linearization preserves generation in degree $\le d$. -/
theorem isGeneratedInDegreeLE_linearize {X : FISet.{v}} {d : ℕ}
    (hX : X.IsGeneratedInDegreeLE d) : (X.linearize R).IsGeneratedInDegreeLE d := by
  classical
  intro n; rw [eq_top_iff]; intro v _
  refine Finsupp.induction_linear (v : X.obj n →₀ R) (Submodule.zero_mem _)
    (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb) fun y r ↦ ?_
  obtain ⟨m, hmd, f, x, rfl⟩ := hX n y
  exact Submodule.subset_span ⟨m, hmd, f, Finsupp.single x r, linearize_map_single R X f x r⟩

/-- Over any nontrivial commutative ring $R$, $R[X]$ is generated in degree $\le d$ iff $X$ is. -/
theorem isGeneratedInDegreeLE_linearize_iff [Nontrivial R] (X : FISet.{v}) (d : ℕ) :
    (X.linearize R).IsGeneratedInDegreeLE d ↔ X.IsGeneratedInDegreeLE d := by
  classical
  refine ⟨fun h n y ↦ ?_, isGeneratedInDegreeLE_linearize R⟩
  have hspan : Submodule.span R {w : X.obj n →₀ R | ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n)
      (z : X.obj m →₀ R), Finsupp.lmapDomain R R (X.map f) z = w} = ⊤ := h n
  have hsupp : ∀ v ∈ Submodule.span R {w : X.obj n →₀ R | ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n)
      (z : X.obj m →₀ R), Finsupp.lmapDomain R R (X.map f) z = w},
      ∀ a ∈ v.support, ∃ m ≤ d, ∃ (f : Fin m ↪ Fin n) (x : X.obj m), X.map f x = a := fun v hv ↦
    Submodule.span_induction (fun _ ⟨m, hmd, f, z, hzw⟩ a ha ↦ by
        subst hzw; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
        exact ⟨m, hmd, f, x, rfl⟩)
      (by simp)
      (fun _ _ _ _ hu hv a ha ↦ (Finset.mem_union.mp (Finsupp.support_add ha)).elim (hu a) (hv a))
      (fun _ _ _ hu a ha ↦ hu a (Finsupp.support_smul ha)) hv
  exact hsupp (Finsupp.single y (1 : R)) (by rw [hspan]; trivial) y
    (Finsupp.mem_support_iff.mpr (by simp))

/-- Linearization preserves finite generation. -/
theorem isFinitelyGenerated_linearize {X : FISet.{v}} (hX : X.IsFinitelyGenerated) :
    (X.linearize R).IsFinitelyGenerated := by
  rw [FIModule.isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE]
  exact ⟨isFiniteDegree_linearize R hX.1,
    let ⟨d, hd⟩ := hX.2; ⟨d, isGeneratedInDegreeLE_linearize R hd⟩⟩

/-- Over any nontrivial commutative ring $R$, $R[X]$ is finitely generated iff $X$ is. -/
theorem isFinitelyGenerated_linearize_iff [Nontrivial R] (X : FISet.{v}) :
    (X.linearize R).IsFinitelyGenerated ↔ X.IsFinitelyGenerated := by
  rw [FIModule.isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE,
    FISet.isFinitelyGenerated_def, isFiniteDegree_linearize_iff]
  exact and_congr_right fun _ ↦ exists_congr fun d ↦ isGeneratedInDegreeLE_linearize_iff R X d
end Linearize
end FISet

/-! ### Fundamental Free Modules $M(d)$, Canonical Constructions, and Witnesses -/

namespace FIModule
section Examples
variable (R : Type u) [CommRing R]

/-- The fundamental projective $\mathrm{FI}$-module $M(d) = R[\mathrm{Hom}_{\mathrm{FI}}(d, -)]$,
linearizing `FISet.orderedTuple d`. -/
noncomputable def freeMod (d : ℕ) : FIModule.{u, u} R := (FISet.orderedTuple d).linearize R

lemma freeMod_obj (d n : ℕ) : (freeMod R d).obj n = ((Fin d ↪ Fin n) →₀ R) := rfl

@[simp, grind =] lemma freeMod_map_single (d : ℕ) {m n : ℕ} (f : Fin m ↪ Fin n)
    (e : Fin d ↪ Fin m) (r : R) :
    (freeMod R d).map f (Finsupp.single e r) = Finsupp.single (e.trans f) r :=
  FISet.linearize_map_single R (FISet.orderedTuple d) f e r

/-- Universal property of $M(d)$: $\mathrm{Hom}_{\mathrm{FI}}(M(d), M) \simeq_R M_d$. -/
noncomputable def freeModHomEquiv (d : ℕ) (M : FIModule.{u, v} R) :
    Hom (freeMod R d) M ≃ₗ[R] M.obj d where
  toFun φ := φ.toFun d (Finsupp.single (Function.Embedding.refl (Fin d)) (1 : R))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun n := Finsupp.linearCombination R fun e : Fin d ↪ Fin n ↦ M.map e v
      naturality {m n} f z := by
        let z' : (Fin d ↪ Fin m) →₀ R := z
        change (Finsupp.linearCombination R fun e : Fin d ↪ Fin n ↦ M.map e v)
            (Finsupp.lmapDomain R R (fun e : Fin d ↪ Fin m ↦ e.trans f) z') =
          M.map f (Finsupp.linearCombination R (fun e : Fin d ↪ Fin m ↦ M.map e v) z')
        refine Finsupp.induction_linear z' (by simp)
          (fun _ _ ha hb ↦ by simp only [map_add, ha, hb]) fun e r ↦ ?_
        classical
        change (Finsupp.linearCombination R fun e : Fin d ↪ Fin n ↦ M.map e v)
            (Finsupp.mapDomain (fun e : Fin d ↪ Fin m ↦ e.trans f) (Finsupp.single e r)) = _
        rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, map_smul, M.map_comp] }
  left_inv φ := by
    ext n z; let z' : (Fin d ↪ Fin n) →₀ R := z
    let φn : ((Fin d ↪ Fin n) →₀ R) →ₗ[R] M.obj n := φ.toFun n
    let φd : ((Fin d ↪ Fin d) →₀ R) →ₗ[R] M.obj d := φ.toFun d
    let e₀ : Fin d ↪ Fin d := Function.Embedding.refl (Fin d)
    change (Finsupp.linearCombination R fun e : Fin d ↪ Fin n ↦
        M.map e (φd (Finsupp.single e₀ (1 : R)))) z' = φn z'
    refine Finsupp.induction_linear z' (by simp [map_zero])
      (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb]) fun e r ↦ ?_
    rw [Finsupp.linearCombination_single]
    have hnat : φn (Finsupp.single e r) = M.map e (φd (Finsupp.single e₀ r)) := by
      have h := φ.naturality e (Finsupp.single e₀ r)
      rwa [freeMod_map_single, Function.Embedding.refl_trans] at h
    have hsmul : Finsupp.single e₀ r = r • Finsupp.single e₀ (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hnat, hsmul, map_smul, map_smul]
  right_inv v := by
    change (Finsupp.linearCombination R fun e : Fin d ↪ Fin d ↦ M.map e v)
      (Finsupp.single (Function.Embedding.refl (Fin d)) (1 : R)) = v
    rw [Finsupp.linearCombination_single, one_smul, M.map_id]

@[simp, grind =] lemma freeModHomEquiv_apply (d : ℕ) (M : FIModule.{u, v} R)
    (φ : Hom (freeMod R d) M) :
    freeModHomEquiv R d M φ =
      φ.toFun d (Finsupp.single (Function.Embedding.refl (Fin d)) (1 : R)) := rfl

@[simp, grind =] lemma freeModHomEquiv_symm_single (d : ℕ) (M : FIModule.{u, v} R) (v : M.obj d)
    (n : ℕ) (e : Fin d ↪ Fin n) (r : R) :
    ((freeModHomEquiv R d M).symm v).toFun n (Finsupp.single e r) = r • M.map e v := by
  change (Finsupp.linearCombination R fun e : Fin d ↪ Fin n ↦ M.map e v) (Finsupp.single e r) = _
  rw [Finsupp.linearCombination_single]

/-- Over any nontrivial commutative ring $R$, the rank of $M(d)_n$ is $n^{\underline{d}}$. -/
theorem finrank_freeMod [Nontrivial R] (d n : ℕ) :
    Module.finrank R ((freeMod R d).obj n) = n.descFactorial d := by
  have := FISet.isFiniteDegree_orderedTuple d n
  rw [freeMod, FISet.finrank_linearize, FISet.natCard_orderedTuple]

lemma isGeneratedInDegreeLE_freeMod (d : ℕ) : (freeMod R d).IsGeneratedInDegreeLE d :=
  FISet.isGeneratedInDegreeLE_linearize R (FISet.isGeneratedInDegreeLE_orderedTuple d)

lemma isFinitelyGenerated_freeMod (d : ℕ) : (freeMod R d).IsFinitelyGenerated :=
  FISet.isFinitelyGenerated_linearize R (FISet.isFinitelyGenerated_orderedTuple d)

/-- The constant $\mathrm{FI}$-module at an $R$-module $V$ (`obj n = V`, transition maps `id`). -/
def const (V : Type v) [AddCommGroup V] [Module R V] : FIModule.{u, v} R :=
  ⟨fun _ ↦ V, fun _ ↦ LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma const_obj (V : Type v) [AddCommGroup V] [Module R V] (n : ℕ) : (const R V).obj n = V := rfl

@[simp, grind =] lemma const_map (V : Type v) [AddCommGroup V] [Module R V]
    {m n : ℕ} (f : Fin m ↪ Fin n) (x : V) : (const R V).map f x = x := rfl

lemma isGeneratedInDegreeLE_const (V : Type v) [AddCommGroup V] [Module R V] :
    (const R V).IsGeneratedInDegreeLE 0 := fun n ↦ eq_top_iff.mpr fun x _ ↦
  Submodule.subset_span ⟨0, le_refl 0, Fin.castLEEmb (Nat.zero_le n), x, rfl⟩

lemma isFiniteDegree_const_iff (V : Type v) [AddCommGroup V] [Module R V] :
    (const R V).IsFiniteDegree ↔ Module.Finite R V := ⟨fun h ↦ h 0, fun h _ ↦ h⟩

lemma isFinitelyGenerated_const_iff (V : Type v) [AddCommGroup V] [Module R V] :
    (const R V).IsFinitelyGenerated ↔ Module.Finite R V := by
  rw [isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE,
    isFiniteDegree_const_iff]
  exact ⟨And.left, fun h ↦ ⟨h, 0, isGeneratedInDegreeLE_const R V⟩⟩

/-- The zero $\mathrm{FI}$-module over $R$. -/
def zero : FIModule.{u, u} R := const R PUnit.{u + 1}

lemma zero_obj (n : ℕ) : (zero R).obj n = PUnit.{u + 1} := rfl

lemma isFinitelyGenerated_zero : (zero R).IsFinitelyGenerated :=
  (isFinitelyGenerated_const_iff R PUnit.{u + 1}).mpr inferInstance

/-- The trivial rank-$1$ constant $\mathrm{FI}$-module $n \mapsto R$. -/
def constMod : FIModule.{u, u} R := const R R

lemma constMod_obj (n : ℕ) : (constMod R).obj n = R := rfl

/-- Over any nontrivial commutative ring $R$, the constant rank-$1$ module has rank $1$. -/
theorem finrank_constMod [Nontrivial R] (n : ℕ) : Module.finrank R ((constMod R).obj n) = 1 :=
  Module.finrank_self R

lemma isGeneratedInDegreeLE_constMod : (constMod R).IsGeneratedInDegreeLE 0 :=
  isGeneratedInDegreeLE_const R R

lemma isFinitelyGenerated_constMod : (constMod R).IsFinitelyGenerated :=
  (isFinitelyGenerated_const_iff R R).mpr inferInstance

/-- The standard permutation $\mathrm{FI}$-module $n \mapsto R[\mathrm{Fin}\,n]$. -/
noncomputable def stdMod : FIModule.{u, u} R := FISet.fin.linearize R

lemma stdMod_obj (n : ℕ) : (stdMod R).obj n = (Fin n →₀ R) := rfl

/-- Over any nontrivial commutative ring $R$, the standard permutation module has rank $n$. -/
theorem finrank_stdMod [Nontrivial R] (n : ℕ) : Module.finrank R ((stdMod R).obj n) = n := by
  have := FISet.isFiniteDegree_fin n; rw [stdMod, FISet.finrank_linearize, FISet.natCard_fin]

lemma isGeneratedInDegreeLE_stdMod : (stdMod R).IsGeneratedInDegreeLE 1 :=
  FISet.isGeneratedInDegreeLE_linearize R FISet.isGeneratedInDegreeLE_fin

/-- Over any nontrivial commutative ring $R$, `stdMod R` is not generated in degree $0$. -/
theorem not_isGeneratedInDegreeLE_stdMod_zero [Nontrivial R] :
    ¬ (stdMod R).IsGeneratedInDegreeLE 0 := by
  rw [stdMod, FISet.isGeneratedInDegreeLE_linearize_iff]
  exact FISet.not_isGeneratedInDegreeLE_fin_zero

lemma isFinitelyGenerated_stdMod : (stdMod R).IsFinitelyGenerated :=
  FISet.isFinitelyGenerated_linearize R FISet.isFinitelyGenerated_fin

/-- The degree-$0$ torsion $\mathrm{FI}$-module supported solely at $n = 0$ (`obj 0 = R`,
`obj (n + 1) = PUnit`). -/
def degZeroTorsion : FIModule.{u, u} R where
  obj | 0 => R | _ + 1 => PUnit.{u + 1}
  instAddCommGroup | 0 => inferInstanceAs (AddCommGroup R) | _ + 1 => inferInstanceAs _
  instModule | 0 => inferInstanceAs (Module R R) | _ + 1 => inferInstanceAs _
  map {m n} f := match m, n with
    | 0, 0 => LinearMap.id | 0, _ + 1 => 0 | _ + 1, 0 => Fin.elim0 (f 0) | _ + 1, _ + 1 => 0
  map_id n x := by cases n <;> rfl
  map_comp {k m n} g f x := by
    cases n with
    | zero => cases k with
      | zero => cases m with | zero => rfl | succ _ => exact Fin.elim0 (g 0)
      | succ _ => exact Fin.elim0 ((f.trans g) 0)
    | succ _ => cases k with
      | zero => cases m <;> rfl
      | succ _ => cases m with | zero => exact Fin.elim0 (f 0) | succ _ => rfl

lemma degZeroTorsion_obj_zero : (degZeroTorsion R).obj 0 = R := rfl

lemma degZeroTorsion_obj_succ (n : ℕ) : (degZeroTorsion R).obj (n + 1) = PUnit.{u + 1} := rfl

/-- Over any nontrivial commutative ring $R$, `degZeroTorsion R` has rank $1$ at degree $0$. -/
theorem finrank_degZeroTorsion_zero [Nontrivial R] :
    Module.finrank R ((degZeroTorsion R).obj 0) = 1 := Module.finrank_self R

/-- Over any nontrivial commutative ring $R$, `degZeroTorsion R` has rank $0$ in positive
degrees. -/
theorem finrank_degZeroTorsion_succ [Nontrivial R] (n : ℕ) :
    Module.finrank R ((degZeroTorsion R).obj (n + 1)) = 0 := by
  change Module.finrank R PUnit.{u + 1} = 0
  exact Module.finrank_eq_zero_of_subsingleton R PUnit.{u + 1}

lemma stepMap_degZeroTorsion_zero : (degZeroTorsion R).stepMap 0 = 0 := rfl

lemma isGeneratedInDegreeLE_degZeroTorsion : (degZeroTorsion R).IsGeneratedInDegreeLE 0 := by
  rintro (_ | _)
  · exact eq_top_iff.mpr fun x _ ↦
      Submodule.subset_span ⟨0, le_refl 0, Function.Embedding.refl (Fin 0), x, rfl⟩
  · exact eq_top_iff.mpr fun x _ ↦ by
      rw [Subsingleton.elim (α := PUnit.{u + 1}) x 0]; exact Submodule.zero_mem _

lemma isFiniteDegree_degZeroTorsion : (degZeroTorsion R).IsFiniteDegree := fun n ↦ by
  cases n with | zero => exact (inferInstance : Module.Finite R R)
               | succ _ => exact (inferInstance : Module.Finite R PUnit.{u + 1})

lemma isFinitelyGenerated_degZeroTorsion : (degZeroTorsion R).IsFinitelyGenerated :=
  (isFinitelyGenerated_iff_isFiniteDegree_and_exists_isGeneratedInDegreeLE _).mpr
    ⟨isFiniteDegree_degZeroTorsion R, 0, isGeneratedInDegreeLE_degZeroTorsion R⟩

/-- `degZeroTorsion R` is tail-isomorphic to `zero R` from degree $1$. -/
def degZeroTorsionTailIsoZero : TailIsoFrom 1 (degZeroTorsion R) (zero R) where
  objEquiv {n} hn := match n, hn with | _ + 1, _ => LinearEquiv.refl R PUnit.{u + 1}
  naturality {m n} hm f _ := by
    cases m with | zero => exact (Nat.not_succ_le_zero 0 hm).elim
                 | succ _ => cases n with | zero => exact Fin.elim0 (f 0) | succ _ => rfl

/-- Over any nontrivial commutative ring $R$, the rank of $R[\mathcal{P}(\mathrm{Fin}\,n)]$ is
$2^n$. -/
theorem finrank_linearize_powerset [Nontrivial R] (n : ℕ) :
    Module.finrank R ((FISet.powerset.linearize R).obj n) = 2 ^ n := by
  have := FISet.isFiniteDegree_powerset n; rw [FISet.finrank_linearize, FISet.natCard_powerset]

/-- Over any nontrivial commutative ring $R$, $R[\mathcal{P}]$ is not generated in any degree. -/
theorem not_isGeneratedInDegreeLE_linearize_powerset [Nontrivial R] (d : ℕ) :
    ¬ (FISet.powerset.linearize R).IsGeneratedInDegreeLE d := by
  rw [FISet.isGeneratedInDegreeLE_linearize_iff]; exact FISet.not_isGeneratedInDegreeLE_powerset d

/-- Over any nontrivial commutative ring $R$, $R[\mathcal{P}]$ is not finitely generated. -/
theorem not_isFinitelyGenerated_linearize_powerset [Nontrivial R] :
    ¬ (FISet.powerset.linearize R).IsFinitelyGenerated := by
  rw [FISet.isFinitelyGenerated_linearize_iff]; exact FISet.not_isFinitelyGenerated_powerset
end Examples

section RationalWitnesses
/-- Dimension witness over $\mathbb{Q}$: $\dim_{\mathbb{Q}}(\mathrm{constMod}_n) = 1$. -/
theorem finrank_constMod_rat (n : ℕ) : Module.finrank ℚ ((constMod ℚ).obj n) = 1 :=
  finrank_constMod ℚ n

/-- Dimension witness over $\mathbb{Q}$: $\dim_{\mathbb{Q}}(\mathrm{stdMod}_n) = n$. -/
theorem finrank_stdMod_rat (n : ℕ) : Module.finrank ℚ ((stdMod ℚ).obj n) = n := finrank_stdMod ℚ n

/-- Dimension witness over $\mathbb{Q}$: $\dim_{\mathbb{Q}}(M(2)_n) = n(n - 1)$. -/
theorem finrank_freeMod_two_rat (n : ℕ) :
    Module.finrank ℚ ((freeMod ℚ 2).obj n) = n * (n - 1) := by
  rw [finrank_freeMod, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]

/-- Dimension witness over $\mathbb{Q}$:
$\dim_{\mathbb{Q}}(\mathbb{Q}[\binom{\mathrm{Fin}\,n}{2}]) = n(n-1)/2$. -/
theorem finrank_powersetCard_two_rat (n : ℕ) :
    Module.finrank ℚ (((FISet.powersetCard 2).linearize ℚ).obj n) = n * (n - 1) / 2 := by
  have := FISet.isFiniteDegree_powersetCard 2 n
  rw [FISet.finrank_linearize, FISet.natCard_powersetCard, Nat.choose_two_right]

/-- Exponential dimension witness over $\mathbb{Q}$:
$\dim_{\mathbb{Q}}(\mathbb{Q}[\mathcal{P}_n]) = 2^n$. -/
theorem finrank_linearize_powerset_rat (n : ℕ) :
    Module.finrank ℚ ((FISet.powerset.linearize ℚ).obj n) = 2 ^ n :=
  finrank_linearize_powerset ℚ n

/-- Non-finitely-generated $\mathrm{FI}$-module witness over $\mathbb{Q}$. -/
theorem not_isFinitelyGenerated_linearize_powerset_rat :
    ¬ (FISet.powerset.linearize ℚ).IsFinitelyGenerated :=
  not_isFinitelyGenerated_linearize_powerset ℚ
end RationalWitnesses
end FIModule
