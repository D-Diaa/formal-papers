module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Module.PUnit
public import TauCeti.CategoryTheory.Linear.Endomorphism

import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Foundations of $N$-Complexes

Kapranov and Dubois-Violette $N$-complexes `PaperLib.CategoryTheory.NComplex C N` over a category
`C` with zero morphisms, in abelian categories, and in `ModuleCat R`.

## Main definitions

- `PaperLib.CategoryTheory.NComplex`, `PaperLib.CategoryTheory.NComplex.iterMap`,
  `PaperLib.CategoryTheory.NComplex.iterMapTo`, `PaperLib.CategoryTheory.NComplex.iterDiff`,
  `PaperLib.CategoryTheory.NComplex.iterDiffTo`, `PaperLib.CategoryTheory.NComplex.Hom`,
  `PaperLib.CategoryTheory.NComplex.equivChainComplex`,
  `PaperLib.CategoryTheory.NComplex.extendNat`, `PaperLib.CategoryTheory.NComplex.extendNatModule`.
- `PaperLib.CategoryTheory.NComplex.shortComplex`,
  `PaperLib.CategoryTheory.NComplex.generalizedHomology`,
  `PaperLib.CategoryTheory.NComplex.totalHomology`,
  `PaperLib.CategoryTheory.NComplex.totalHomologyIsoTwo`.
- `PaperLib.CategoryTheory.NComplex.moduleCatGeneralizedHomologyIso`,
  `PaperLib.CategoryTheory.NComplex.moduleCatTotalHomologyIso`,
  `PaperLib.CategoryTheory.NComplex.generalizedHomologyEndHom`,
  `PaperLib.CategoryTheory.NComplex.totalHomologyEndHom`,
  `PaperLib.CategoryTheory.NComplex.generalizedHomologyUEALift`,
  `PaperLib.CategoryTheory.NComplex.totalHomologyUEALift`,
  `PaperLib.CategoryTheory.NComplex.jordanThreeComplex`.

## Main results

- `PaperLib.CategoryTheory.NComplex.iterMap_add`, `PaperLib.CategoryTheory.NComplex.iterDiffTo_add`,
  `PaperLib.CategoryTheory.NComplex.isIso_of_components`: additive composition of iterated
  differentials and componentwise isomorphism criterion.
- `PaperLib.CategoryTheory.NComplex.extendNatModule_iterDiffTo_ofNat`,
  `PaperLib.CategoryTheory.NComplex.totalHomologyMap_commutator`,
  `PaperLib.CategoryTheory.NComplex.isZero_totalHomology_of_le_one`,
  `PaperLib.CategoryTheory.NComplex.moduleCatGeneralizedHomologyClass_eq_zero_iff`:
  nonnegatively graded extensions, functoriality of generalized and total homology, and concrete
  `ModuleCat R` characterizations.
- `PaperLib.CategoryTheory.NComplex.generalizedHomologyUEALift_ι`,
  `PaperLib.CategoryTheory.NComplex.totalHomologyUEALift_ι`,
  `PaperLib.CategoryTheory.NComplex.nontrivial_jordanThreeComplex_totalHomology`:
  universal enveloping algebra lifts and Jordan $3$-complex homology computations.

## References

- M. M. Kapranov, *On the $q$-analog of homological algebra*, `doi:10.48550/ARXIV.Q-ALG/9611005`.
- M. Dubois-Violette, *$d^N = 0$: Generalized Homology*, K-Theory **14** (1998), no. 4, 371–404,
  `doi:10.1023/a:1007786403736`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  ISBN `0-521-43500-5`, `doi:10.1017/cbo9781139644136`.

## Tags

homological algebra, N-complex, generalized homology, Kapranov, Dubois-Violette
-/

public section

open CategoryTheory

universe w v u

namespace PaperLib.CategoryTheory
open Limits ZeroObject

namespace NComplex
section IterMap
variable {C : Type u} [Category.{v} C] (X : ℤ → C) (d : ∀ n : ℤ, X n ⟶ X (n - 1))

/-- Iterated composition $d_n \gg \cdots \gg d_{n-k+1} : X_n \to X_{n-k}$ of $k$ steps. -/
@[expose] def iterMap : ∀ (k : ℕ) (n : ℤ), X n ⟶ X (n - k)
  | 0, n => eqToHom (congrArg X (by simp))
  | k + 1, n => d n ≫ iterMap k (n - 1) ≫ eqToHom (congrArg X (by push_cast; omega))

@[simp] theorem iterMap_zero (n : ℤ) : iterMap X d 0 n = eqToHom (congrArg X (by simp)) := rfl

@[simp] theorem iterMap_one (n : ℤ) :
    iterMap X d 1 n = d n ≫ eqToHom (congrArg X (by simp)) := by simp [iterMap]

/-- Recursive step equation for `PaperLib.CategoryTheory.NComplex.iterMap`. -/
theorem iterMap_succ (k : ℕ) (n : ℤ) : iterMap X d (k + 1) n =
    d n ≫ iterMap X d k (n - 1) ≫ eqToHom (congrArg X (by push_cast; omega)) := rfl

private lemma iterMap_congr_idx {X : ℤ → C} {d : ∀ n : ℤ, X n ⟶ X (n - 1)} (k : ℕ)
    {a b : ℤ} (h : a = b) : iterMap X d k a = eqToHom (congrArg X h) ≫ iterMap X d k b ≫
      eqToHom (congrArg X (congrArg (· - (k : ℤ)) h.symm)) := by subst h; simp

private lemma iterMap_congr_step {X : ℤ → C} {d : ∀ n : ℤ, X n ⟶ X (n - 1)}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (n : ℤ) :
    iterMap X d k₁ n = iterMap X d k₂ n ≫ eqToHom (congrArg X (by subst hk; rfl)) := by
  subst hk; simp

/-- Composition law for `PaperLib.CategoryTheory.NComplex.iterMap` under addition of step counts. -/
theorem iterMap_add (j k : ℕ) (n : ℤ) : iterMap X d (j + k) n =
    iterMap X d j n ≫ iterMap X d k (n - j) ≫ eqToHom (congrArg X (by push_cast; omega)) := by
  induction j generalizing n with
  | zero =>
    rw [iterMap_congr_step (Nat.zero_add k),
      iterMap_congr_idx (a := n) (b := n - (0 : ℕ)) k (by simp), iterMap_zero]
    simp only [Category.assoc, eqToHom_trans]
  | succ j ih =>
    rw [iterMap_congr_step (Nat.succ_add j k), iterMap_succ, ih (n - 1),
      iterMap_congr_idx (a := (n - 1) - (j : ℤ)) (b := n - (j + 1 : ℕ)) k (by push_cast; omega),
      iterMap_succ]
    simp only [Category.assoc]; congr 2; simp

/-- Transported iterated composition $X_i \to X_j$ along any index identity $i - k = j$. -/
@[expose] def iterMapTo (k : ℕ) {i j : ℤ} (h : i - k = j) : X i ⟶ X j :=
  iterMap X d k i ≫ eqToHom (congrArg X h)

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.iterMapTo`. -/
theorem iterMapTo_def (k : ℕ) {i j : ℤ} (h : i - k = j) :
    iterMapTo X d k h = iterMap X d k i ≫ eqToHom (congrArg X h) := rfl

@[simp] theorem iterMapTo_zero_refl (i : ℤ) :
    iterMapTo X d 0 (by simp : i - (0 : ℕ) = i) = 𝟙 (X i) := by simp [iterMapTo]

@[simp] theorem iterMapTo_one (i : ℤ) :
    iterMapTo X d 1 (by simp : i - (1 : ℕ) = i - 1) = d i := by simp [iterMapTo]

/-- Recursive left-peeling formula for `PaperLib.CategoryTheory.NComplex.iterMapTo`. -/
theorem iterMapTo_succ (k : ℕ) {i j : ℤ} (h : i - (k + 1 : ℕ) = j) :
    iterMapTo X d (k + 1) h = d i ≫ iterMapTo X d k (by push_cast at h ⊢; omega) := by
  rw [iterMapTo, iterMap_succ, iterMapTo, Category.assoc, Category.assoc]; congr 1; simp

/-- Composition of `PaperLib.CategoryTheory.NComplex.iterMapTo` maps adds step counts. -/
@[reassoc] theorem iterMapTo_add (j k : ℕ) {i m l : ℤ} (h₁ : i - j = m) (h₂ : m - k = l) :
    iterMapTo X d j h₁ ≫ iterMapTo X d k h₂ =
      iterMapTo X d (j + k) (by push_cast; omega) := by
  subst h₁ h₂; rw [iterMapTo, iterMapTo, iterMapTo, iterMap_add]; simp [Category.assoc]
end IterMap
end NComplex

/-- A Kapranov / Dubois-Violette $N$-complex in a category `C` with zero morphisms is a
$\mathbb{Z}$-graded family `X : ℤ → C` with differentials `d n : X n ⟶ X (n - 1)` whose
$N$-fold composite vanishes in every degree. -/
structure NComplex (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (N : ℕ) where
  /-- The underlying $\mathbb{Z}$-graded family of objects. -/
  X : ℤ → C
  /-- The differential in degree $n$, mapping $X_n \to X_{n-1}$. -/
  d : ∀ n : ℤ, X n ⟶ X (n - 1)
  /-- The $N$-fold iterated differential vanishes in every degree. -/
  d_iter_eq_zero : ∀ n : ℤ, NComplex.iterMap X d N n = 0 := by cat_disch

namespace NComplex

section HasZeroMorphisms
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {N : ℕ}

/-- Extensionality for $N$-complexes with equal object families and compatible differentials. -/
theorem ext {K₁ K₂ : NComplex C N} (hX : K₁.X = K₂.X) (hd : ∀ n : ℤ,
    K₁.d n ≫ eqToHom congr($hX (n - 1)) = eqToHom congr($hX n) ≫ K₂.d n) : K₁ = K₂ := by
  obtain ⟨X₁, d₁, _⟩ := K₁; obtain ⟨X₂, d₂, _⟩ := K₂
  dsimp at hX; subst hX; simp only [mk.injEq, heq_eq_eq, true_and]; funext n; simpa using hd n

/-- The $k$-fold iterated differential $K_n \to K_{n-k}$ of an $N$-complex `K`. -/
@[expose] def iterDiff (K : NComplex C N) (k : ℕ) (n : ℤ) : K.X n ⟶ K.X (n - k) :=
  iterMap K.X K.d k n

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.iterDiff`. -/
theorem iterDiff_def (K : NComplex C N) (k : ℕ) (n : ℤ) :
    K.iterDiff k n = iterMap K.X K.d k n := rfl

@[simp] theorem iterDiff_zero (K : NComplex C N) (n : ℤ) :
    K.iterDiff 0 n = eqToHom (congrArg K.X (by simp)) := rfl

@[simp] theorem iterDiff_one (K : NComplex C N) (n : ℤ) :
    K.iterDiff 1 n = K.d n ≫ eqToHom (congrArg K.X (by simp)) := iterMap_one K.X K.d n

/-- Recursive step formula for `PaperLib.CategoryTheory.NComplex.iterDiff`. -/
theorem iterDiff_succ (K : NComplex C N) (k : ℕ) (n : ℤ) : K.iterDiff (k + 1) n =
    K.d n ≫ K.iterDiff k (n - 1) ≫ eqToHom (congrArg K.X (by push_cast; omega)) := rfl

/-- Composition of `PaperLib.CategoryTheory.NComplex.iterDiff` across step addition. -/
theorem iterDiff_add (K : NComplex C N) (j k : ℕ) (n : ℤ) : K.iterDiff (j + k) n =
    K.iterDiff j n ≫ K.iterDiff k (n - j) ≫ eqToHom (congrArg K.X (by push_cast; omega)) :=
  iterMap_add K.X K.d j k n

@[simp] theorem iterDiff_N (K : NComplex C N) (n : ℤ) : K.iterDiff N n = 0 := K.d_iter_eq_zero n

/-- Transported $k$-fold differential $K_i \to K_j$ along any equality $i - k = j$. -/
@[expose] def iterDiffTo (K : NComplex C N) (k : ℕ) {i j : ℤ} (h : i - k = j) : K.X i ⟶ K.X j :=
  iterMapTo K.X K.d k h

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.iterDiffTo`. -/
theorem iterDiffTo_def (K : NComplex C N) (k : ℕ) {i j : ℤ} (h : i - k = j) :
    K.iterDiffTo k h = K.iterDiff k i ≫ eqToHom (congrArg K.X h) := rfl

@[simp] theorem iterDiffTo_zero_refl (K : NComplex C N) (i : ℤ) :
    K.iterDiffTo 0 (by simp : i - (0 : ℕ) = i) = 𝟙 (K.X i) := iterMapTo_zero_refl K.X K.d i

@[simp] theorem iterDiffTo_one (K : NComplex C N) (i : ℤ) :
    K.iterDiffTo 1 (by simp : i - (1 : ℕ) = i - 1) = K.d i := iterMapTo_one K.X K.d i

/-- Recursive left-peeling formula for `PaperLib.CategoryTheory.NComplex.iterDiffTo`. -/
theorem iterDiffTo_succ (K : NComplex C N) (k : ℕ) {i j : ℤ} (h : i - (k + 1 : ℕ) = j) :
    K.iterDiffTo (k + 1) h = K.d i ≫ K.iterDiffTo k (by push_cast at h ⊢; omega) :=
  iterMapTo_succ K.X K.d k h

@[reassoc (attr := simp)] theorem iterDiffTo_add (K : NComplex C N) (j k : ℕ) {i m l : ℤ}
    (h₁ : i - j = m) (h₂ : m - k = l) :
    K.iterDiffTo j h₁ ≫ K.iterDiffTo k h₂ = K.iterDiffTo (j + k) (by push_cast; omega) :=
  iterMapTo_add K.X K.d j k h₁ h₂

@[simp] theorem iterDiffTo_N (K : NComplex C N) {i j : ℤ} (h : i - (N : ℤ) = j) :
    K.iterDiffTo N h = 0 := by simp [iterDiffTo_def]

/-- Any $k$-fold transported differential of order $k \ge N$ vanishes. -/
theorem iterDiffTo_eq_zero_of_ge (K : NComplex C N) {k : ℕ} (hk : N ≤ k)
    {i j : ℤ} (h : i - k = j) : K.iterDiffTo k h = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← K.iterDiffTo_add N m rfl (by push_cast at h ⊢; omega), K.iterDiffTo_N rfl, zero_comp]

/-- Any $k$-fold differential of order $k \ge N$ vanishes. -/
theorem iterDiff_eq_zero_of_ge (K : NComplex C N) {k : ℕ} (hk : N ≤ k) (n : ℤ) :
    K.iterDiff k n = 0 := by
  simpa [iterDiffTo_def] using K.iterDiffTo_eq_zero_of_ge hk (rfl : n - k = n - k)

/-- A morphism of $N$-complexes consists of degreewise morphisms commuting with `d`. -/
@[ext] structure Hom (A B : NComplex C N) where
  /-- The component morphism in degree $n$. -/
  f : ∀ n : ℤ, A.X n ⟶ B.X n
  /-- Degreewise commutativity with the differentials. -/
  comm' : ∀ n : ℤ, A.d n ≫ f (n - 1) = f n ≫ B.d n := by cat_disch

@[reassoc (attr := simp)] theorem Hom.comm {A B : NComplex C N} (φ : Hom A B) (n : ℤ) :
    A.d n ≫ φ.f (n - 1) = φ.f n ≫ B.d n := φ.comm' n

instance : Category (NComplex C N) where
  Hom := Hom; id _ := { f := fun _ ↦ 𝟙 _ }; comp φ ψ := { f := fun n ↦ φ.f n ≫ ψ.f n }

@[ext] theorem hom_ext {A B : NComplex C N} {φ ψ : A ⟶ B} (h : ∀ n : ℤ, φ.f n = ψ.f n) :
    φ = ψ := Hom.ext (funext h)

/-- Component evaluation `Hom.f` is injective. -/
theorem hom_f_injective {A B : NComplex C N} : Function.Injective (fun φ : A ⟶ B ↦ φ.f) :=
  fun _ _ h ↦ Hom.ext h

@[simp] theorem id_f (A : NComplex C N) (n : ℤ) : (𝟙 A : A ⟶ A).f n = 𝟙 (A.X n) := rfl

@[simp] theorem comp_f {A B D : NComplex C N} (φ : A ⟶ B) (ψ : B ⟶ D)
    (n : ℤ) : (φ ≫ ψ).f n = φ.f n ≫ ψ.f n := rfl

@[simp] theorem eqToHom_f {A B : NComplex C N} (h : A = B) (n : ℤ) :
    (eqToHom h).f n = eqToHom congr(NComplex.X $h n) := by subst h; rfl

@[reassoc (attr := simp)] theorem comm_iterDiff {A B : NComplex C N} (φ : A ⟶ B) (k : ℕ)
    (n : ℤ) : A.iterDiff k n ≫ φ.f (n - k) = φ.f n ≫ B.iterDiff k n := by
  induction k generalizing n with
  | zero => simp [iterDiff_zero]
  | succ k ih =>
    have h : ∀ m (hm : (n - 1) - (k : ℤ) = m),
        eqToHom (congrArg A.X hm) ≫ φ.f m = φ.f (n - 1 - k) ≫ eqToHom (congrArg B.X hm) := by
      rintro _ rfl; simp
    simp only [iterDiff_succ, Category.assoc]
    rw [h _ (by push_cast; omega), ← Category.assoc (A.iterDiff k _), ih (n - 1)]
    simp only [Category.assoc]
    rw [← Category.assoc (A.d n), φ.comm n]; simp only [Category.assoc]

@[reassoc (attr := simp)] theorem comm_iterDiffTo {A B : NComplex C N} (φ : A ⟶ B) (k : ℕ)
    {i j : ℤ} (h : i - k = j) : A.iterDiffTo k h ≫ φ.f j = φ.f i ≫ B.iterDiffTo k h := by
  subst h; simp [iterDiffTo_def]

/-- Construct an isomorphism of $N$-complexes from degreewise isomorphisms commuting with `d`. -/
@[expose] def Hom.isoOfComponents {A B : NComplex C N} (e : ∀ n : ℤ, A.X n ≅ B.X n)
    (he : ∀ n : ℤ, A.d n ≫ (e (n - 1)).hom = (e n).hom ≫ B.d n := by cat_disch) :
    A ≅ B where
  hom := { f := fun n ↦ (e n).hom, comm' := he }
  inv :=
    { f := fun n ↦ (e n).inv
      comm' := fun n ↦ by
        rw [← cancel_epi (e n).hom, ← Category.assoc, ← he n, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Iso.hom_inv_id_assoc] }
  hom_inv_id := by ext n; exact (e n).hom_inv_id
  inv_hom_id := by ext n; exact (e n).inv_hom_id

@[simp] theorem Hom.isoOfComponents_hom_f {A B : NComplex C N} (e : ∀ n : ℤ, A.X n ≅ B.X n)
    (he : ∀ n : ℤ, A.d n ≫ (e (n - 1)).hom = (e n).hom ≫ B.d n) (n : ℤ) :
    (Hom.isoOfComponents e he).hom.f n = (e n).hom := rfl

@[simp] theorem Hom.isoOfComponents_inv_f {A B : NComplex C N} (e : ∀ n : ℤ, A.X n ≅ B.X n)
    (he : ∀ n : ℤ, A.d n ≫ (e (n - 1)).hom = (e n).hom ≫ B.d n) (n : ℤ) :
    (Hom.isoOfComponents e he).inv.f n = (e n).inv := rfl

/-- A morphism of $N$-complexes whose degreewise components are isomorphisms is an isomorphism. -/
theorem isIso_of_components {A B : NComplex C N} (φ : A ⟶ B) [∀ n : ℤ, IsIso (φ.f n)] :
    IsIso φ :=
  ⟨⟨{ f := fun n ↦ inv (φ.f n)
      comm' := fun n ↦ by rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, φ.comm] },
    by ext; simp, by ext; simp⟩⟩

instance {A B : NComplex C N} (φ : A ⟶ B) [IsIso φ] (n : ℤ) : IsIso (φ.f n) where
  out := ⟨(inv φ).f n, by simp [← comp_f], by simp [← comp_f]⟩

@[simp] theorem inv_f {A B : NComplex C N} (φ : A ⟶ B) [IsIso φ] (n : ℤ) :
    (inv φ).f n = inv (φ.f n) := by apply IsIso.eq_inv_of_inv_hom_id; simp [← comp_f]

instance (A B : NComplex C N) : Zero (A ⟶ B) := ⟨{ f := fun _ ↦ 0 }⟩

@[simp] theorem zero_f (A B : NComplex C N) (n : ℤ) : (0 : A ⟶ B).f n = 0 := rfl

instance : HasZeroMorphisms (NComplex C N) where

/-- The zero $N$-complex in a category with a zero object. -/
@[expose] noncomputable def zero [HasZeroObject C] : NComplex C N where
  X _ := 0; d _ := 0; d_iter_eq_zero _ := (Limits.isZero_zero C).eq_of_src _ 0

/-- The zero $N$-complex is a zero object. -/
theorem isZero_zero [HasZeroObject C] : IsZero (zero : NComplex C N) :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext; exact (Limits.isZero_zero C).eq_of_src _ _⟩⟩,
   fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext; exact (Limits.isZero_zero C).eq_of_tgt _ _⟩⟩⟩

noncomputable instance [HasZeroObject C] : HasZeroObject (NComplex C N) :=
  ⟨⟨zero, isZero_zero⟩⟩
end HasZeroMorphisms

/-- The evaluation functor `NComplex C N ⥤ C` projecting to degree `n : ℤ`. -/
@[expose, simps] def eval (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (N : ℕ) (n : ℤ) :
    NComplex C N ⥤ C where obj K := K.X n; map φ := φ.f n

instance {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {N : ℕ} (n : ℤ) :
    (eval C N n).PreservesZeroMorphisms where

section Preadditive
variable {C : Type u} [Category.{v} C] [Preadditive C] {N : ℕ}
instance (A B : NComplex C N) : Add (A ⟶ B) :=
  ⟨fun φ ψ ↦ { f := fun n ↦ φ.f n + ψ.f n, comm' := fun n ↦ by simp }⟩

instance (A B : NComplex C N) : Sub (A ⟶ B) :=
  ⟨fun φ ψ ↦ { f := fun n ↦ φ.f n - ψ.f n, comm' := fun n ↦ by simp }⟩

instance (A B : NComplex C N) : Neg (A ⟶ B) :=
  ⟨fun φ ↦ { f := fun n ↦ -φ.f n, comm' := fun n ↦ by simp }⟩

instance (A B : NComplex C N) : SMul ℕ (A ⟶ B) :=
  ⟨fun k φ ↦ { f := fun n ↦ k • φ.f n, comm' := fun n ↦ by simp }⟩

instance (A B : NComplex C N) : SMul ℤ (A ⟶ B) :=
  ⟨fun k φ ↦ { f := fun n ↦ k • φ.f n, comm' := fun n ↦ by simp }⟩

@[simp] theorem add_f {A B : NComplex C N} (φ ψ : A ⟶ B) (n : ℤ) :
    (φ + ψ).f n = φ.f n + ψ.f n := rfl

@[simp] theorem sub_f {A B : NComplex C N} (φ ψ : A ⟶ B) (n : ℤ) :
    (φ - ψ).f n = φ.f n - ψ.f n := rfl

@[simp] theorem neg_f {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ) : (-φ).f n = -φ.f n := rfl

@[simp] theorem nsmul_f {A B : NComplex C N} (k : ℕ) (φ : A ⟶ B) (n : ℤ) :
    (k • φ).f n = k • φ.f n := rfl

@[simp] theorem zsmul_f {A B : NComplex C N} (k : ℤ) (φ : A ⟶ B) (n : ℤ) :
    (k • φ).f n = k • φ.f n := rfl

instance (A B : NComplex C N) : AddCommGroup (A ⟶ B) :=
  Function.Injective.addCommGroup Hom.f hom_f_injective
    (by cat_disch) (by cat_disch) (by cat_disch) (by cat_disch) (by cat_disch) (by cat_disch)

instance : Preadditive (NComplex C N) where

instance (n : ℤ) : (eval C N n).Additive where
end Preadditive

section Linear
variable {C : Type u} [Category.{v} C] [Preadditive C] {N : ℕ}
variable {R : Type w} [Semiring R] [Linear R C]
instance (A B : NComplex C N) : SMul R (A ⟶ B) :=
  ⟨fun r φ ↦ { f := fun n ↦ r • φ.f n, comm' := fun n ↦ by simp }⟩

@[simp] theorem smul_f {A B : NComplex C N} (r : R) (φ : A ⟶ B) (n : ℤ) :
    (r • φ).f n = r • φ.f n := rfl

instance (A B : NComplex C N) : Module R (A ⟶ B) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

instance : Linear R (NComplex C N) where

instance (n : ℤ) : (eval C N n).Linear R where
end Linear

section ChainComplexBridge
section ZeroMorphisms
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- View a $\mathbb{Z}$-indexed chain complex as a $2$-complex. -/
@[expose] def ofChainComplex (K : ChainComplex C ℤ) : NComplex C 2 where
  X := K.X; d n := K.d n (n - 1)
  d_iter_eq_zero n := by rw [iterMap_succ, iterMap_one, Category.assoc, K.d_comp_d_assoc, zero_comp]

@[simp] theorem ofChainComplex_X (K : ChainComplex C ℤ) (n : ℤ) :
    (ofChainComplex K).X n = K.X n := rfl

@[simp] theorem ofChainComplex_d (K : ChainComplex C ℤ) (n : ℤ) :
    (ofChainComplex K).d n = K.d n (n - 1) := rfl

/-- View a $2$-complex as a $\mathbb{Z}$-indexed chain complex. -/
@[expose] def toChainComplex (K : NComplex C 2) : ChainComplex C ℤ where
  X := K.X
  d i j := if h : i - 1 = j then K.d i ≫ eqToHom (congrArg K.X h) else 0
  shape _ _ hij := dite_eq_right fun h ↦ hij (by simp only [ComplexShape.down_Rel]; omega)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    have h1 : i - 1 = j := by omega
    have h2 : j - 1 = k := by omega
    rw [dite_eq_left h1, dite_eq_left h2, Category.assoc]
    have hd : eqToHom (congrArg K.X h1) ≫ K.d j ≫ eqToHom (congrArg K.X h2) =
        K.d (i - 1) ≫ eqToHom (congrArg K.X (by omega : (i - 1) - 1 = k)) := by subst h1 h2; simp
    rw [hd]
    have h2' : K.iterDiffTo 2 (by push_cast; omega : i - (2 : ℕ) = k) = 0 := K.iterDiffTo_N _
    rw [iterDiffTo_succ, iterDiffTo_def] at h2'; simpa [Category.assoc] using h2'

@[simp] theorem toChainComplex_X (K : NComplex C 2) (n : ℤ) :
    (toChainComplex K).X n = K.X n := rfl

/-- Evaluation of the differential of `toChainComplex K` when $i - 1 = j$. -/
theorem toChainComplex_d_of_eq (K : NComplex C 2) {i j : ℤ} (h : i - 1 = j) :
    (toChainComplex K).d i j = K.d i ≫ eqToHom (congrArg K.X h) := dite_eq_left h

@[simp] theorem toChainComplex_d_sub_one (K : NComplex C 2) (n : ℤ) :
    (toChainComplex K).d n (n - 1) = K.d n := by simp [toChainComplex_d_of_eq K rfl]

/-- Off-diagonal differentials of `toChainComplex K` vanish. -/
theorem toChainComplex_d_ne (K : NComplex C 2) {i j : ℤ} (h : i - 1 ≠ j) :
    (toChainComplex K).d i j = 0 := dite_eq_right h
end ZeroMorphisms

section BridgeFunctors
variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- The functor viewing $\mathbb{Z}$-indexed chain complexes as $2$-complexes. -/
@[expose, simps] def ofChainComplexFunctor : ChainComplex C ℤ ⥤ NComplex C 2 where
  obj K := ofChainComplex K
  map φ := { f := φ.f, comm' := fun n ↦ (φ.comm n (n - 1)).symm }

/-- The functor viewing $2$-complexes as $\mathbb{Z}$-indexed chain complexes. -/
@[expose, simps] def toChainComplexFunctor : NComplex C 2 ⥤ ChainComplex C ℤ where
  obj K := toChainComplex K
  map φ :=
    { f := φ.f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.down_Rel] at hij
        have h : i - 1 = j := by omega
        subst h; simp }

/-- Equivalence of categories between $2$-complexes and $\mathbb{Z}$-indexed chain complexes. -/
@[expose] def equivChainComplex : NComplex C 2 ≌ ChainComplex C ℤ where
  functor := toChainComplexFunctor C; inverse := ofChainComplexFunctor C
  unitIso := NatIso.ofComponents
    (fun K ↦ Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      (fun n ↦ by simp [ofChainComplexFunctor, toChainComplexFunctor]))
    (fun φ ↦ by ext n; change φ.f n ≫ 𝟙 _ = 𝟙 _ ≫ φ.f n; simp)
  counitIso := NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun i j hij ↦ by
      simp only [ComplexShape.down_Rel] at hij; have h : i - 1 = j := by omega
      subst h; simp [ofChainComplexFunctor, toChainComplexFunctor]))
    (fun φ ↦ by ext i; change φ.f i ≫ 𝟙 _ = 𝟙 _ ≫ φ.f i; simp)
  functor_unitIso_comp K := by ext i; change 𝟙 (K.X i) ≫ 𝟙 (K.X i) = 𝟙 (K.X i); simp
end BridgeFunctors

section PreadditiveBridge
variable {C : Type u} [Category.{v} C] [Preadditive C]
instance : (ofChainComplexFunctor C).Additive where

instance : (toChainComplexFunctor C).Additive where

instance {R : Type w} [Semiring R] [Linear R C] : (ofChainComplexFunctor C).Linear R where

instance {R : Type w} [Semiring R] [Linear R C] : (toChainComplexFunctor C).Linear R where
end PreadditiveBridge
end ChainComplexBridge

section ExtendNat
section IterNatMap
variable {C : Type u} [Category.{v} C] (X : ℕ → C) (d : ∀ n : ℕ, X (n + 1) ⟶ X n)
/-- Iterated composition $X_{n+k} \to X_n$ of an $\mathbb{N}$-indexed sequence `d`. -/
@[expose] def iterNatMap : ∀ (k n : ℕ), X (n + k) ⟶ X n
  | 0, _ => 𝟙 _
  | k + 1, n => d (n + k) ≫ iterNatMap k n

@[simp] theorem iterNatMap_zero (n : ℕ) : iterNatMap X d 0 n = 𝟙 (X n) := rfl

/-- Recursive step equation for `PaperLib.CategoryTheory.NComplex.iterNatMap`. -/
theorem iterNatMap_succ (k n : ℕ) : iterNatMap X d (k + 1) n = d (n + k) ≫ iterNatMap X d k n :=
  rfl

@[simp] theorem iterNatMap_one (n : ℕ) : iterNatMap X d 1 n = d n := by simp [iterNatMap]
end IterNatMap

private lemma iterMapTo_nat_lt {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (X' : ℤ → C) (d' : ∀ n : ℤ, X' n ⟶ X' (n - 1)) (hd0 : d' 0 = 0) :
    ∀ (k m : ℕ) {j : ℤ}, m < k → (h : (m : ℤ) - k = j) → iterMapTo X' d' k h = 0
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, 0, _, _, _ => by
    have hz : d' ((0 : ℕ) : ℤ) = 0 := hd0; rw [iterMapTo_succ, hz, zero_comp]
  | k + 1, m + 1, j, hm, h => by
    rw [iterMapTo_succ]
    have hcomp : ∀ {a b c : ℤ} (hab : a = b) (ha : a - k = c) (hb : b - k = c),
        iterMapTo X' d' k ha = eqToHom (congrArg X' hab) ≫ iterMapTo X' d' k hb := by
      rintro a b c rfl _ _; simp
    rw [hcomp (by push_cast; omega : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ)) _
      (by push_cast at h ⊢; omega : (m : ℤ) - k = j),
      iterMapTo_nat_lt X' d' hd0 k m (by omega) _, comp_zero, comp_zero]

private lemma iterMapTo_nat_ge {C : Type u} [Category.{v} C]
    (X : ℕ → C) (d : ∀ n : ℕ, X (n + 1) ⟶ X n)
    (X' : ℤ → C) (d' : ∀ n : ℤ, X' n ⟶ X' (n - 1)) (hX : ∀ m : ℕ, X' m = X m)
    (hd : ∀ m : ℕ, d' ((m + 1 : ℕ) : ℤ) = eqToHom (hX (m + 1)) ≫ d m ≫
      eqToHom ((hX m).symm.trans (congrArg X' (by push_cast; omega)))) :
    ∀ (k r : ℕ),
      iterMapTo X' d' k (by push_cast; omega : ((r + k : ℕ) : ℤ) - k = (r : ℤ)) =
        eqToHom (hX (r + k)) ≫ iterNatMap X d k r ≫ eqToHom (hX r).symm
  | 0, r => by simp [iterMapTo_zero_refl, iterNatMap_zero]
  | k + 1, r => by
    have hcomp : ∀ {a b c : ℤ} (hab : a = b) (hb : b - k = c) (ha : a - k = c),
        eqToHom (congrArg X' hab) ≫ iterMapTo X' d' k hb = iterMapTo X' d' k ha := by
      rintro a b c rfl _ _; simp
    rw [iterMapTo_succ]; change d' (((r + k) + 1 : ℕ) : ℤ) ≫ _ = _; rw [hd (r + k)]
    have h2 := hcomp
      (by push_cast; omega : ((r + k : ℕ) : ℤ) = ((r + (k + 1) : ℕ) : ℤ) - 1)
      (by push_cast; omega : (((r + (k + 1) : ℕ) : ℤ) - 1) - k = (r : ℤ))
      (by push_cast; omega : ((r + k : ℕ) : ℤ) - k = (r : ℤ))
    simp only [Category.assoc]
    rw [← eqToHom_trans (hX (r + k)).symm
      (congrArg X' (by push_cast; omega : ((r + k : ℕ) : ℤ) = ((r + (k + 1) : ℕ) : ℤ) - 1)),
      Category.assoc, h2, iterMapTo_nat_ge X d X' d' hX hd k r]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, iterNatMap_succ]

private lemma iterMap_extend_ofNat {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {N : ℕ}
    (X : ℕ → C) (d : ∀ n : ℕ, X (n + 1) ⟶ X n) (h : ∀ n : ℕ, iterNatMap X d N n = 0)
    (X' : ℤ → C) (d' : ∀ n : ℤ, X' n ⟶ X' (n - 1)) (hX : ∀ m : ℕ, X' m = X m)
    (hd0 : d' 0 = 0) (hd : ∀ m : ℕ, d' ((m + 1 : ℕ) : ℤ) = eqToHom (hX (m + 1)) ≫ d m ≫
      eqToHom ((hX m).symm.trans (congrArg X' (by push_cast; omega)))) (m : ℕ) :
    iterMap X' d' N (m : ℤ) = 0 := by
  by_cases hm : m < N
  · rw [show iterMap X' d' N (m : ℤ) = iterMapTo X' d' N rfl by simp [iterMapTo_def]]
    exact iterMapTo_nat_lt X' d' hd0 N m hm rfl
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hm)
    have hge := iterMapTo_nat_ge X d X' d' hX hd N r
    rw [h r, zero_comp, comp_zero] at hge
    have hcon := congrArg (· ≫ eqToHom (congrArg X'
      (by push_cast; omega : (r : ℤ) = ((r + N : ℕ) : ℤ) - N))) hge
    simpa [iterMapTo_def] using hcon

/-- Extend an $\mathbb{N}$-indexed sequence with $d^N = 0$ to an $N$-complex via zero objects
in negative degrees. -/
@[expose] noncomputable def extendNat {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C]
    {N : ℕ} (X : ℕ → C) (d : ∀ n : ℕ, X (n + 1) ⟶ X n)
    (h : ∀ n : ℕ, iterNatMap X d N n = 0) : NComplex C N :=
  let X' : ℤ → C := fun | Int.ofNat m => X m | Int.negSucc _ => 0
  let d' : ∀ n : ℤ, X' n ⟶ X' (n - 1) := fun
    | Int.ofNat 0 => 0
    | Int.ofNat (m + 1) =>
      d m ≫ eqToHom (congrArg X' (show (m : ℤ) = Int.ofNat (m + 1) - 1 by
        change (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1; push_cast; omega))
    | Int.negSucc _ => 0
  { X := X'
    d := d'
    d_iter_eq_zero := fun n ↦ by
      cases n with
      | ofNat m =>
        exact iterMap_extend_ofNat X d h X' d' (fun _ ↦ rfl) rfl
          (fun _ ↦ by dsimp only [d']; simp only [eqToHom_refl, Category.id_comp]) m
      | negSucc _ => exact (Limits.isZero_zero C).eq_of_src _ 0 }

section ExtendNatSimp
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] {N : ℕ}
variable (X : ℕ → C) (d : ∀ n : ℕ, X (n + 1) ⟶ X n)
variable (h : ∀ n : ℕ, iterNatMap X d N n = 0)
@[simp] theorem extendNat_X_ofNat (m : ℕ) : (extendNat X d h).X m = X m := rfl

@[simp] theorem extendNat_X_negSucc (m : ℕ) : (extendNat X d h).X (Int.negSucc m) = 0 := rfl

/-- Evaluation of `(extendNat X d h).d` at positive integer degree `m + 1`. -/
theorem extendNat_d_ofNat_succ (m : ℕ) :
    (extendNat X d h).d ((m + 1 : ℕ) : ℤ) = d m ≫ eqToHom (congrArg (extendNat X d h).X
      (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1)) := rfl

@[simp] theorem extendNat_d_zero : (extendNat X d h).d 0 = 0 := rfl

@[simp] theorem extendNat_d_negSucc (m : ℕ) : (extendNat X d h).d (Int.negSucc m) = 0 := rfl
end ExtendNatSimp

section ExtendNatModule
variable {R : Type u} [Ring R]

section IterNatLinearMap
variable {M : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
variable (d : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
/-- Iterated composition of $\mathbb{N}$-indexed $R$-linear maps $d_n : M_{n+1} \to_R M_n$. -/
@[expose] def iterNatLinearMap : ∀ (k n : ℕ), M (n + k) →ₗ[R] M n
  | 0, _ => LinearMap.id
  | k + 1, n => (iterNatLinearMap k n).comp (d (n + k))

@[simp] theorem iterNatLinearMap_zero (n : ℕ) : iterNatLinearMap d 0 n = LinearMap.id := rfl

/-- Recursive step equation for `PaperLib.CategoryTheory.NComplex.iterNatLinearMap`. -/
theorem iterNatLinearMap_succ (k n : ℕ) :
    iterNatLinearMap d (k + 1) n = (iterNatLinearMap d k n).comp (d (n + k)) := rfl

@[simp] theorem iterNatLinearMap_one (n : ℕ) : iterNatLinearMap d 1 n = d n := by
  simp [iterNatLinearMap]

private lemma iterNatMap_ofHom : ∀ (k n : ℕ),
    iterNatMap (fun i ↦ ModuleCat.of R (M i)) (fun i ↦ ModuleCat.ofHom (d i)) k n =
      ModuleCat.ofHom (iterNatLinearMap d k n)
  | 0, _ => rfl
  | k + 1, n => by rw [iterNatMap_succ, iterNatMap_ofHom k n]; rfl
end IterNatLinearMap

/-- Computable extension of an $\mathbb{N}$-indexed family of $R$-modules with $d^N = 0$ to an
$N$-complex in `ModuleCat.{v} R`, using `ModuleCat.of R PUnit.{v + 1}` in negative degrees. -/
@[expose] def extendNatModule {N : ℕ} (M : ℕ → Type v) [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (d : ∀ n : ℕ, M (n + 1) →ₗ[R] M n)
    (h : ∀ n : ℕ, iterNatLinearMap d N n = 0) : NComplex (ModuleCat.{v} R) N :=
  let X' : ℤ → ModuleCat.{v} R := fun
    | Int.ofNat m => ModuleCat.of R (M m) | Int.negSucc _ => ModuleCat.of R PUnit.{v + 1}
  let d' : ∀ n : ℤ, X' n ⟶ X' (n - 1) := fun
    | Int.ofNat 0 => 0
    | Int.ofNat (m + 1) =>
      ModuleCat.ofHom (d m) ≫ eqToHom (congrArg X' (show (m : ℤ) = Int.ofNat (m + 1) - 1 by
        change (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1; push_cast; omega))
    | Int.negSucc _ => 0
  { X := X'
    d := d'
    d_iter_eq_zero := fun n ↦ by
      cases n with
      | ofNat m =>
        exact iterMap_extend_ofNat (fun i ↦ ModuleCat.of R (M i))
          (fun i ↦ ModuleCat.ofHom (d i))
          (fun i ↦ by rw [iterNatMap_ofHom, h i, ModuleCat.ofHom_zero])
          X' d' (fun _ ↦ rfl) rfl
          (fun _ ↦ by dsimp only [d']; simp only [eqToHom_refl, Category.id_comp]) m
      | negSucc _ =>
        exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          obtain rfl : x = 0 := Subsingleton.elim (α := PUnit.{v + 1}) _ _; simp) }

section ExtendNatModuleSimp
variable {N : ℕ} (M : ℕ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
variable (d : ∀ n : ℕ, M (n + 1) →ₗ[R] M n) (h : ∀ n : ℕ, iterNatLinearMap d N n = 0)
@[simp] theorem extendNatModule_X_ofNat (m : ℕ) :
    (extendNatModule M d h).X m = ModuleCat.of R (M m) := rfl

@[simp] theorem extendNatModule_X_negSucc (m : ℕ) :
    (extendNatModule M d h).X (Int.negSucc m) = ModuleCat.of R PUnit.{v + 1} := rfl

/-- Evaluation of `(extendNatModule M d h).d` at positive integer degree `m + 1`. -/
theorem extendNatModule_d_ofNat_succ (m : ℕ) :
    (extendNatModule M d h).d ((m + 1 : ℕ) : ℤ) = ModuleCat.ofHom (d m) ≫
      eqToHom (congrArg (extendNatModule M d h).X
        (by push_cast; omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1)) := rfl

@[simp] theorem extendNatModule_d_zero : (extendNatModule M d h).d 0 = 0 := rfl

@[simp] theorem extendNatModule_d_negSucc (m : ℕ) :
    (extendNatModule M d h).d (Int.negSucc m) = 0 := rfl

/-- Evaluate a nonnegative iterated differential of `extendNatModule M d h` explicitly. -/
theorem extendNatModule_iterDiffTo_ofNat (k r : ℕ) :
    (extendNatModule M d h).iterDiffTo k
        (by push_cast; omega : ((r + k : ℕ) : ℤ) - k = (r : ℤ)) =
      ModuleCat.ofHom (iterNatLinearMap d k r) :=
  (iterMapTo_nat_ge (fun i ↦ ModuleCat.of R (M i)) (fun i ↦ ModuleCat.ofHom (d i))
    (extendNatModule M d h).X (extendNatModule M d h).d (fun _ ↦ rfl)
    (fun m ↦ (extendNatModule_d_ofNat_succ M d h m).trans (Category.id_comp _).symm) k r).trans
    ((Category.id_comp _).trans ((Category.comp_id _).trans (iterNatMap_ofHom d k r)))
end ExtendNatModuleSimp
end ExtendNatModule
end ExtendNat

section ShortComplex
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {N : ℕ}

/-- The short complex $K_{n + N - i} \xrightarrow{d^{N-i}} K_n \xrightarrow{d^i} K_{n - i}$. -/
@[expose, simps] def shortComplex (K : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    ShortComplex C where
  X₁ := K.X (n + (N - i : ℕ)); X₂ := K.X n; X₃ := K.X (n - i)
  f := K.iterDiffTo (N - i) (by omega); g := K.iterDiff i n
  zero := by
    simpa [iterDiffTo_def] using
      (K.iterDiffTo_add (N - i) i (i := n + (N - i : ℕ)) (m := n) (l := n - i)
        (by omega) rfl).trans (K.iterDiffTo_eq_zero_of_ge (by omega) _)

/-- The morphism of short complexes induced by a morphism `φ : A ⟶ B` of $N$-complexes. -/
@[expose, simps] def shortComplexMap {A B : NComplex C N} (φ : A ⟶ B) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : A.shortComplex i hi n ⟶ B.shortComplex i hi n where
  τ₁ := φ.f (n + (N - i : ℕ)); τ₂ := φ.f n; τ₃ := φ.f (n - i)
  comm₁₂ := (comm_iterDiffTo φ (N - i) (by omega)).symm
  comm₂₃ := (comm_iterDiff φ i n).symm

@[simp] theorem shortComplexMap_id (A : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    shortComplexMap (𝟙 A) i hi n = 𝟙 (A.shortComplex i hi n) := by ext <;> rfl

@[simp] theorem shortComplexMap_comp {A B D : NComplex C N} (φ : A ⟶ B)
    (ψ : B ⟶ D) (i : ℕ) (hi : i ≤ N) (n : ℤ) : shortComplexMap (φ ≫ ψ) i hi n =
      shortComplexMap φ i hi n ≫ shortComplexMap ψ i hi n := by ext <;> rfl

@[simp] theorem shortComplexMap_zero (A B : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    shortComplexMap (0 : A ⟶ B) i hi n = 0 := by ext <;> rfl
end ShortComplex

/-- Functor extracting the short complex `K.shortComplex i hi n`. -/
@[expose, simps] def shortComplexFunctor (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    (N i : ℕ) (hi : i ≤ N) (n : ℤ) : NComplex C N ⥤ ShortComplex C where
  obj K := K.shortComplex i hi n; map φ := shortComplexMap φ i hi n

section ShortComplexPreadditive
variable {C : Type u} [Category.{v} C] [Preadditive C] {N : ℕ}
@[simp] theorem shortComplexMap_add {A B : NComplex C N} (φ ψ : A ⟶ B) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : shortComplexMap (φ + ψ) i hi n =
      shortComplexMap φ i hi n + shortComplexMap ψ i hi n := by ext <;> rfl

@[simp] theorem shortComplexMap_sub {A B : NComplex C N} (φ ψ : A ⟶ B) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : shortComplexMap (φ - ψ) i hi n =
      shortComplexMap φ i hi n - shortComplexMap ψ i hi n := by ext <;> rfl

@[simp] theorem shortComplexMap_neg {A B : NComplex C N} (φ : A ⟶ B) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : shortComplexMap (-φ) i hi n = -shortComplexMap φ i hi n := by ext <;> rfl

@[simp] theorem shortComplexMap_smul {R : Type w} [Semiring R] [Linear R C]
    {A B : NComplex C N} (r : R) (φ : A ⟶ B) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    shortComplexMap (r • φ) i hi n = r • shortComplexMap φ i hi n := by ext <;> rfl

instance (i : ℕ) (hi : i ≤ N) (n : ℤ) : (shortComplexFunctor C N i hi n).Additive where

instance {R : Type w} [Semiring R] [Linear R C] (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    (shortComplexFunctor C N i hi n).Linear R where
end ShortComplexPreadditive

section Homology
variable {C : Type u} [Category.{v} C] [Abelian C] {N : ℕ}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The generalized homology $H_{\{i, n\}}(K) = \ker(d^i_n) / \mathrm{im}(d^{N-i}_{n+N-i})$. -/
@[expose] noncomputable def generalizedHomology (K : NComplex C N) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : C :=
  (K.shortComplex i hi n).homology

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.generalizedHomology`. -/
theorem generalizedHomology_def (K : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    K.generalizedHomology i hi n = (K.shortComplex i hi n).homology := rfl

/-- The map induced on generalized homology $H_{\{i, n\}}$ by a morphism of $N$-complexes. -/
@[expose] noncomputable def generalizedHomologyMap {A B : NComplex C N} (φ : A ⟶ B) (i : ℕ)
    (hi : i ≤ N) (n : ℤ) : A.generalizedHomology i hi n ⟶ B.generalizedHomology i hi n :=
  ShortComplex.homologyMap (shortComplexMap φ i hi n)

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.generalizedHomologyMap`. -/
theorem generalizedHomologyMap_def {A B : NComplex C N} (φ : A ⟶ B) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) :
    generalizedHomologyMap φ i hi n = ShortComplex.homologyMap (shortComplexMap φ i hi n) := rfl

@[simp] theorem generalizedHomologyMap_id (A : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    generalizedHomologyMap (𝟙 A) i hi n = 𝟙 (A.generalizedHomology i hi n) := by
  simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_comp {A B D : NComplex C N} (φ : A ⟶ B)
    (ψ : B ⟶ D) (i : ℕ) (hi : i ≤ N) (n : ℤ) : generalizedHomologyMap (φ ≫ ψ) i hi n =
      generalizedHomologyMap φ i hi n ≫ generalizedHomologyMap ψ i hi n := by
  simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_zero (A B : NComplex C N) (i : ℕ) (hi : i ≤ N)
    (n : ℤ) : generalizedHomologyMap (0 : A ⟶ B) i hi n = 0 := by
  simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_add {A B : NComplex C N} (φ ψ : A ⟶ B) (i : ℕ)
    (hi : i ≤ N) (n : ℤ) : generalizedHomologyMap (φ + ψ) i hi n =
      generalizedHomologyMap φ i hi n + generalizedHomologyMap ψ i hi n := by
  simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_sub {A B : NComplex C N} (φ ψ : A ⟶ B) (i : ℕ)
    (hi : i ≤ N) (n : ℤ) : generalizedHomologyMap (φ - ψ) i hi n =
      generalizedHomologyMap φ i hi n - generalizedHomologyMap ψ i hi n := by
  simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_neg {A B : NComplex C N} (φ : A ⟶ B) (i : ℕ)
    (hi : i ≤ N) (n : ℤ) : generalizedHomologyMap (-φ) i hi n =
      -generalizedHomologyMap φ i hi n := by simp [generalizedHomologyMap_def]; rfl

@[simp] theorem generalizedHomologyMap_smul {R : Type w} [Semiring R] [Linear R C]
    {A B : NComplex C N} (r : R) (φ : A ⟶ B) (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    generalizedHomologyMap (r • φ) i hi n = r • generalizedHomologyMap φ i hi n := by
  simp [generalizedHomologyMap_def]; rfl

/-- The total homology $H_{\{n\}}(K) = \bigoplus_{i=1}^{N-1} H_{\{i, n\}}(K)$. -/
@[expose] noncomputable def totalHomology (K : NComplex C N) (n : ℤ) : C :=
  Limits.biproduct fun k : Fin (N - 1) ↦ K.generalizedHomology (k.1 + 1) (by omega) n

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.totalHomology`. -/
theorem totalHomology_def (K : NComplex C N) (n : ℤ) :
    K.totalHomology n =
      Limits.biproduct fun k : Fin (N - 1) ↦ K.generalizedHomology (k.1 + 1) (by omega) n := rfl

/-- Projection from total homology $H_{\{n\}}(K)$ to the $k$-th summand $H_{\{k+1, n\}}(K)$. -/
@[expose] noncomputable def totalHomologyπ (K : NComplex C N) (n : ℤ) (k : Fin (N - 1)) :
    K.totalHomology n ⟶ K.generalizedHomology (k.1 + 1) (by omega) n :=
  Limits.biproduct.π (fun j : Fin (N - 1) ↦ K.generalizedHomology (j.1 + 1) (by omega) n) k

/-- Inclusion of the $k$-th summand $H_{\{k+1, n\}}(K)$ into total homology $H_{\{n\}}(K)$. -/
@[expose] noncomputable def totalHomologyι (K : NComplex C N) (n : ℤ) (k : Fin (N - 1)) :
    K.generalizedHomology (k.1 + 1) (by omega) n ⟶ K.totalHomology n :=
  Limits.biproduct.ι (fun j : Fin (N - 1) ↦ K.generalizedHomology (j.1 + 1) (by omega) n) k

/-- Extensionality for morphisms into `K.totalHomology n` via the projections `totalHomologyπ`. -/
theorem totalHomology_hom_ext {K : NComplex C N} {n : ℤ} {Z : C} {f g : Z ⟶ K.totalHomology n}
    (h : ∀ k, f ≫ K.totalHomologyπ n k = g ≫ K.totalHomologyπ n k) : f = g :=
  Limits.biproduct.hom_ext _ _ h

@[reassoc (attr := simp)] theorem totalHomologyι_π_self (K : NComplex C N) (n : ℤ)
    (k : Fin (N - 1)) : K.totalHomologyι n k ≫ K.totalHomologyπ n k = 𝟙 _ :=
  Limits.biproduct.ι_π_self _ k

/-- The map induced on total homology $H_{\{n\}}$ by a morphism of $N$-complexes. -/
@[expose] noncomputable def totalHomologyMap {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ) :
    A.totalHomology n ⟶ B.totalHomology n :=
  Limits.biproduct.map fun k : Fin (N - 1) ↦ generalizedHomologyMap φ (k.1 + 1) (by omega) n

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.totalHomologyMap`. -/
theorem totalHomologyMap_def {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ) :
    totalHomologyMap φ n = Limits.biproduct.map
      (fun k : Fin (N - 1) ↦ generalizedHomologyMap φ (k.1 + 1) (by omega) n) := rfl

@[reassoc (attr := simp)] theorem totalHomologyMap_π {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ)
    (k : Fin (N - 1)) : totalHomologyMap φ n ≫ B.totalHomologyπ n k =
      A.totalHomologyπ n k ≫ generalizedHomologyMap φ (k.1 + 1) (by omega) n := by
  dsimp [totalHomologyMap, totalHomologyπ]; exact Limits.biproduct.map_π _ k

@[reassoc (attr := simp)] theorem ι_totalHomologyMap {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ)
    (k : Fin (N - 1)) : A.totalHomologyι n k ≫ totalHomologyMap φ n =
      generalizedHomologyMap φ (k.1 + 1) (by omega) n ≫ B.totalHomologyι n k := by
  dsimp [totalHomologyMap, totalHomologyι]; exact Limits.biproduct.ι_map _ k

@[simp] theorem totalHomologyMap_id (A : NComplex C N) (n : ℤ) :
    totalHomologyMap (𝟙 A) n = 𝟙 (A.totalHomology n) :=
  totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_comp {A B D : NComplex C N} (φ : A ⟶ B)
    (ψ : B ⟶ D) (n : ℤ) : totalHomologyMap (φ ≫ ψ) n =
      totalHomologyMap φ n ≫ totalHomologyMap ψ n := totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_zero (A B : NComplex C N) (n : ℤ) :
    totalHomologyMap (0 : A ⟶ B) n = 0 := totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_add {A B : NComplex C N} (φ ψ : A ⟶ B) (n : ℤ) :
    totalHomologyMap (φ + ψ) n = totalHomologyMap φ n + totalHomologyMap ψ n :=
  totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_sub {A B : NComplex C N} (φ ψ : A ⟶ B) (n : ℤ) :
    totalHomologyMap (φ - ψ) n = totalHomologyMap φ n - totalHomologyMap ψ n :=
  totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_neg {A B : NComplex C N} (φ : A ⟶ B) (n : ℤ) :
    totalHomologyMap (-φ) n = -totalHomologyMap φ n := totalHomology_hom_ext fun _ ↦ by simp

@[simp] theorem totalHomologyMap_smul {R : Type w} [Semiring R] [Linear R C]
    {A B : NComplex C N} (r : R) (φ : A ⟶ B) (n : ℤ) :
    totalHomologyMap (r • φ) n = r • totalHomologyMap φ n :=
  totalHomology_hom_ext fun _ ↦ by simp

/-- Total homology maps respect commutators of endomorphisms of an $N$-complex. -/
theorem totalHomologyMap_commutator {A : NComplex C N} (φ ψ : A ⟶ A) (n : ℤ) :
    totalHomologyMap (φ ≫ ψ - ψ ≫ φ) n = totalHomologyMap φ n ≫ totalHomologyMap ψ n -
      totalHomologyMap ψ n ≫ totalHomologyMap φ n := by simp

/-- For $N \le 1$, the total homology of any $N$-complex is a zero object. -/
theorem isZero_totalHomology_of_le_one (K : NComplex C N) (hN : N ≤ 1) (n : ℤ) :
    IsZero (K.totalHomology n) := by
  rw [IsZero.iff_id_eq_zero]
  exact totalHomology_hom_ext fun k ↦ Fin.elim0 (Fin.cast (by omega) k)

/-- For $N = 2$, total homology identifies canonically with $H_{\{1, n\}}(K)$. -/
@[expose] noncomputable def totalHomologyIsoTwo (K : NComplex C 2) (n : ℤ) :
    K.totalHomology n ≅ K.generalizedHomology 1 (by omega) n where
  hom := K.totalHomologyπ n 0; inv := K.totalHomologyι n 0
  hom_inv_id := by
    simpa [totalHomology, totalHomologyπ, totalHomologyι] using
      Limits.biproduct.total (f := fun k : Fin (2 - 1) ↦
        K.generalizedHomology (k.1 + 1) (by omega) n)
  inv_hom_id := K.totalHomologyι_π_self n 0

@[reassoc (attr := simp)] theorem totalHomologyMap_comp_totalHomologyIsoTwo_hom
    {A B : NComplex C 2} (φ : A ⟶ B) (n : ℤ) :
    totalHomologyMap φ n ≫ (B.totalHomologyIsoTwo n).hom =
      (A.totalHomologyIsoTwo n).hom ≫ generalizedHomologyMap φ 1 (by omega) n :=
  totalHomologyMap_π φ n 0

private lemma chainComplex_d_congr {K : ChainComplex C ℤ} {i i' j j' : ℤ}
    (hi : i = i') (hj : j = j') :
    eqToHom (congrArg K.X hi) ≫ K.d i' j' = K.d i j ≫ eqToHom (congrArg K.X hj) := by
  subst hi hj; simp

/-- Isomorphism identifying the degree-`1` short complex of `ofChainComplex K` with `K.sc n`. -/
@[expose] noncomputable def shortComplexOfChainComplexIso (K : ChainComplex C ℤ) (n : ℤ) :
    (ofChainComplex K).shortComplex 1 (by omega) n ≅ K.sc n :=
  ShortComplex.isoMk
    (eqToIso (congrArg K.X (by simp [ChainComplex.prev]))) (Iso.refl _)
    (eqToIso (congrArg K.X (by simp [ChainComplex.next])))
    (by
      dsimp [shortComplex, HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor]
      rw [iterDiffTo_def, iterDiff_one, Category.assoc, eqToHom_trans,
        chainComplex_d_congr (by simp [ChainComplex.prev]) (by omega : n + 1 - 1 = n)]
      simp [ofChainComplex])
    (by
      dsimp [shortComplex, HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor]
      rw [iterDiff_one]
      change 𝟙 (K.X n) ≫ K.d n ((ComplexShape.down ℤ).next n) =
        (K.d n (n - 1) ≫ eqToHom (congrArg K.X (by simp))) ≫
          eqToHom (congrArg K.X (by simp [ChainComplex.next]))
      rw [Category.id_comp, Category.assoc, eqToHom_trans,
        ← chainComplex_d_congr rfl (by simp [ChainComplex.next]), eqToHom_refl, Category.id_comp])

/-- Generalized homology $H_{\{1, n\}}$ of `ofChainComplex K` identifies with `K.homology n`. -/
@[expose] noncomputable def generalizedHomologyOneOfChainComplexIso (K : ChainComplex C ℤ) (n : ℤ) :
    (ofChainComplex K).generalizedHomology 1 (by omega) n ≅ K.homology n :=
  ShortComplex.homologyMapIso (shortComplexOfChainComplexIso K n)

/-- Total homology $H_{\{n\}}$ of `ofChainComplex K` identifies with `K.homology n`. -/
@[expose] noncomputable def totalHomologyOfChainComplexIso (K : ChainComplex C ℤ) (n : ℤ) :
    (ofChainComplex K).totalHomology n ≅ K.homology n :=
  (ofChainComplex K).totalHomologyIsoTwo n ≪≫ generalizedHomologyOneOfChainComplexIso K n
end Homology

section HomologyFunctors
variable (C : Type u) [Category.{v} C] [Abelian C]
/-- The generalized homology functor $H_{\{i, n\}} : \mathrm{NComplex}(C, N) \to C$. -/
@[expose, simps] noncomputable def generalizedHomologyFunctor (N i : ℕ) (hi : i ≤ N) (n : ℤ) :
    NComplex C N ⥤ C where
  obj K := K.generalizedHomology i hi n; map φ := generalizedHomologyMap φ i hi n

/-- The total homology functor $H_{\{n\}} : \mathrm{NComplex}(C, N) \to C$. -/
@[expose, simps] noncomputable def totalHomologyFunctor (N : ℕ) (n : ℤ) : NComplex C N ⥤ C where
  obj K := K.totalHomology n; map φ := totalHomologyMap φ n

instance (N i : ℕ) (hi : i ≤ N) (n : ℤ) :
    (generalizedHomologyFunctor C N i hi n).Additive where

instance {R : Type w} [Semiring R] [Linear R C] (N i : ℕ) (hi : i ≤ N) (n : ℤ) :
    (generalizedHomologyFunctor C N i hi n).Linear R where

instance (N : ℕ) (n : ℤ) : (totalHomologyFunctor C N n).Additive where

instance {R : Type w} [Semiring R] [Linear R C] (N : ℕ) (n : ℤ) :
    (totalHomologyFunctor C N n).Linear R where
end HomologyFunctors

section HomologyToChainComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
/-- Generalized homology $H_{\{1, n\}}(K)$ identifies with `(toChainComplex K).homology n`. -/
@[expose] noncomputable def generalizedHomologyOneIsoToChainComplex (K : NComplex C 2) (n : ℤ) :
    K.generalizedHomology 1 (by omega) n ≅ (toChainComplex K).homology n :=
  (generalizedHomologyFunctor C 2 1 (by omega) n).mapIso
    ((equivChainComplex C).unitIso.app K) ≪≫
    generalizedHomologyOneOfChainComplexIso (toChainComplex K) n

/-- Total homology $H_{\{n\}}(K)$ identifies with `(toChainComplex K).homology n`. -/
@[expose] noncomputable def totalHomologyIsoToChainComplex (K : NComplex C 2) (n : ℤ) :
    K.totalHomology n ≅ (toChainComplex K).homology n :=
  K.totalHomologyIsoTwo n ≪≫ generalizedHomologyOneIsoToChainComplex K n
end HomologyToChainComplex

section ModuleCatHomology
variable {R : Type u} [Ring R] {N : ℕ}

/-- Concrete `ModuleCat R` identification of $H_{\{i, n\}}(K)$ as
$\ker(d^i_n) / \mathrm{im}(d^{N-i}_{n+N-i})$. -/
@[expose] noncomputable def moduleCatGeneralizedHomologyIso (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) : K.generalizedHomology i hi n ≅
      ModuleCat.of R (LinearMap.ker (K.iterDiff i n).hom ⧸
        LinearMap.range ((K.shortComplex i hi n).moduleCatToCycles)) :=
  (K.shortComplex i hi n).moduleCatHomologyIso

/-- Quotient class map $\ker(d^i_n) \to_R H_{\{i, n\}}(K)$ in `ModuleCat R`. -/
@[expose] noncomputable def moduleCatGeneralizedHomologyClass (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    LinearMap.ker (K.iterDiff i n).hom →ₗ[R] K.generalizedHomology i hi n :=
  ((K.shortComplex i hi n).moduleCatLeftHomologyData.π ≫
    (K.shortComplex i hi n).moduleCatHomologyIso.inv).hom

/-- The quotient class map into $H_{\{i, n\}}(K)$ is surjective. -/
theorem moduleCatGeneralizedHomologyClass_surjective (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    Function.Surjective (K.moduleCatGeneralizedHomologyClass i hi n) :=
  (ModuleCat.epi_iff_surjective _).1 (epi_comp _ _)

private lemma shortComplex_moduleCat_class_eq_zero_iff (S : ShortComplex (ModuleCat.{v} R))
    (z : LinearMap.ker S.g.hom) :
    (S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv).hom z = 0 ↔
      (z : S.X₂) ∈ LinearMap.range S.f.hom := by
  have h1 : (S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv).hom z = 0 ↔
      S.moduleCatLeftHomologyData.π.hom z = 0 := by
    change S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z) = 0 ↔ _
    exact ⟨fun hz ↦ by simpa using congrArg S.moduleCatHomologyIso.hom hz,
      fun hz ↦ by rw [hz, map_zero]⟩
  rw [h1]
  change (LinearMap.range S.moduleCatToCycles).mkQ z = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- A generalized cycle $z \in \ker(d^i_n)$ has zero class in $H_{\{i, n\}}(K)$ iff it lies in
$\mathrm{im}(d^{N-i}_{n+N-i})$. -/
theorem moduleCatGeneralizedHomologyClass_eq_zero_iff (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) (z : LinearMap.ker (K.iterDiff i n).hom) :
    K.moduleCatGeneralizedHomologyClass i hi n z = 0 ↔ (z : K.X n) ∈
      LinearMap.range (K.iterDiffTo (N - i) (i := n + (N - i : ℕ)) (j := n) (by omega)).hom :=
  shortComplex_moduleCat_class_eq_zero_iff (K.shortComplex i hi n) z

/-- Concrete `ModuleCat R` identification of $H_{\{n\}}(K)$ as the dependent product over
$k \in \mathrm{Fin}(N - 1)$ of $H_{\{k + 1, n\}}(K)$. -/
noncomputable def moduleCatTotalHomologyIso (K : NComplex (ModuleCat.{v} R) N) (n : ℤ) :
    K.totalHomology n ≅
      ModuleCat.of R (∀ k : Fin (N - 1), K.generalizedHomology (k.1 + 1) (by omega) n) :=
  ModuleCat.biproductIsoPi _

@[reassoc (attr := simp)] theorem moduleCatTotalHomologyIso_inv_comp_π
    (K : NComplex (ModuleCat.{v} R) N) (n : ℤ) (k : Fin (N - 1)) :
    (K.moduleCatTotalHomologyIso n).inv ≫ K.totalHomologyπ n k =
      ModuleCat.ofHom (LinearMap.proj k) :=
  ModuleCat.biproductIsoPi_inv_comp_π _ k
end ModuleCatHomology

section EndAndUEA
variable {R : Type w} [CommRing R]
attribute [local instance 100] LieRing.ofAssociativeRing

section GeneralLinear
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {N : ℕ}
variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Lift a Lie action `ρ : L →ₗ⁅R⁆ End K` to `UniversalEnvelopingAlgebra R L →ₐ[R]
End (K.generalizedHomology i hi n)`. -/
noncomputable def generalizedHomologyLieLift (K : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] End (K.generalizedHomology i hi n) :=
  UniversalEnvelopingAlgebra.lift R
    ((((generalizedHomologyFunctor C N i hi n).mapEndAlgHom R K).toLieHom).comp ρ)

/-- Evaluation of `generalizedHomologyLieLift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem generalizedHomologyLieLift_ι (K : NComplex C N) (i : ℕ) (hi : i ≤ N) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    (K.generalizedHomologyLieLift i hi n ρ (UniversalEnvelopingAlgebra.ι R x)).asHom =
      generalizedHomologyMap (ρ x).asHom i hi n := by
  change (UniversalEnvelopingAlgebra.lift R
    ((((generalizedHomologyFunctor C N i hi n).mapEndAlgHom R K).toLieHom).comp ρ)
    (UniversalEnvelopingAlgebra.ι R x)).asHom = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, AlgHom.toLieHom_apply,
    Functor.mapEndAlgHom_asHom]; rfl

/-- Lift a Lie action `ρ : L →ₗ⁅R⁆ End K` to `UniversalEnvelopingAlgebra R L →ₐ[R]
End (K.totalHomology n)`. -/
@[expose] noncomputable def totalHomologyLieLift (K : NComplex C N) (n : ℤ) (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] End (K.totalHomology n) :=
  UniversalEnvelopingAlgebra.lift R
    ((((totalHomologyFunctor C N n).mapEndAlgHom R K).toLieHom).comp ρ)

/-- Evaluation of `totalHomologyLieLift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem totalHomologyLieLift_ι (K : NComplex C N) (n : ℤ) (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    (K.totalHomologyLieLift n ρ (UniversalEnvelopingAlgebra.ι R x)).asHom =
      totalHomologyMap (ρ x).asHom n := by
  change (UniversalEnvelopingAlgebra.lift R
    ((((totalHomologyFunctor C N n).mapEndAlgHom R K).toLieHom).comp ρ)
    (UniversalEnvelopingAlgebra.ι R x)).asHom = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, AlgHom.toLieHom_apply,
    Functor.mapEndAlgHom_asHom]; rfl
end GeneralLinear

section ModuleCatEnd
variable {N : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Associative $R$-algebra isomorphism `End M ≃ₐ[R] Module.End R M` in `ModuleCat R`. -/
@[expose] def moduleCatEndAlgEquiv (M : ModuleCat.{v} R) : End M ≃ₐ[R] Module.End R M :=
  { ModuleCat.endRingEquiv M with
    commutes' := fun r ↦ by
      ext x
      have h : (algebraMap R (End M) r).asHom = r • 𝟙 M := End.algebraMap_asHom r
      change (algebraMap R (End M) r).asHom.hom x = (algebraMap R (Module.End R M) r) x
      rw [h]; simp [Algebra.algebraMap_eq_smul_one] }

@[simp] theorem moduleCatEndAlgEquiv_apply (M : ModuleCat.{v} R) (f : End M) :
    moduleCatEndAlgEquiv M f = f.asHom.hom := rfl

/-- Induced $R$-algebra map `End K →ₐ[R] Module.End R (K.generalizedHomology i hi n)`. -/
@[expose] noncomputable def generalizedHomologyEndHom (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) :
    End K →ₐ[R] Module.End R (K.generalizedHomology i hi n) :=
  (moduleCatEndAlgEquiv (R := R) _).toAlgHom.comp
    ((generalizedHomologyFunctor (ModuleCat.{v} R) N i hi n).mapEndAlgHom R K)

@[simp] theorem generalizedHomologyEndHom_apply (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) (φ : End K) :
    K.generalizedHomologyEndHom i hi n φ = (generalizedHomologyMap φ.asHom i hi n).hom := by
  change moduleCatEndAlgEquiv _
    ((generalizedHomologyFunctor (ModuleCat.{v} R) N i hi n).mapEndAlgHom R K φ) = _
  rw [moduleCatEndAlgEquiv_apply, Functor.mapEndAlgHom_asHom]; rfl

/-- Induced $R$-algebra map `End K →ₐ[R] Module.End R (K.totalHomology n)`. -/
@[expose] noncomputable def totalHomologyEndHom (K : NComplex (ModuleCat.{v} R) N) (n : ℤ) :
    End K →ₐ[R] Module.End R (K.totalHomology n) :=
  (moduleCatEndAlgEquiv (R := R) _).toAlgHom.comp
    ((totalHomologyFunctor (ModuleCat.{v} R) N n).mapEndAlgHom R K)

@[simp] theorem totalHomologyEndHom_apply (K : NComplex (ModuleCat.{v} R) N) (n : ℤ)
    (φ : End K) : K.totalHomologyEndHom n φ = (totalHomologyMap φ.asHom n).hom := by
  change moduleCatEndAlgEquiv _
    ((totalHomologyFunctor (ModuleCat.{v} R) N n).mapEndAlgHom R K φ) = _
  rw [moduleCatEndAlgEquiv_apply, Functor.mapEndAlgHom_asHom]; rfl

/-- Universal enveloping algebra representation on $H_{\{i, n\}}(K)$ induced by a Lie action. -/
@[expose] noncomputable def generalizedHomologyUEALift (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (K.generalizedHomology i hi n) :=
  (moduleCatEndAlgEquiv (R := R) _).toAlgHom.comp (K.generalizedHomologyLieLift i hi n ρ)

/-- Evaluation of `generalizedHomologyUEALift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem generalizedHomologyUEALift_ι (K : NComplex (ModuleCat.{v} R) N)
    (i : ℕ) (hi : i ≤ N) (n : ℤ) (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    K.generalizedHomologyUEALift i hi n ρ (UniversalEnvelopingAlgebra.ι R x) =
      (generalizedHomologyMap (ρ x).asHom i hi n).hom := by
  change moduleCatEndAlgEquiv _
    (K.generalizedHomologyLieLift i hi n ρ (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [moduleCatEndAlgEquiv_apply, generalizedHomologyLieLift_ι]

/-- Universal enveloping algebra representation on total homology $H_{\{n\}}(K)$. -/
@[expose] noncomputable def totalHomologyUEALift (K : NComplex (ModuleCat.{v} R) N) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (K.totalHomology n) :=
  (moduleCatEndAlgEquiv (R := R) _).toAlgHom.comp (K.totalHomologyLieLift n ρ)

/-- Evaluation of `totalHomologyUEALift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem totalHomologyUEALift_ι (K : NComplex (ModuleCat.{v} R) N) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    K.totalHomologyUEALift n ρ (UniversalEnvelopingAlgebra.ι R x) =
      (totalHomologyMap (ρ x).asHom n).hom := by
  change moduleCatEndAlgEquiv _
    (K.totalHomologyLieLift n ρ (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [moduleCatEndAlgEquiv_apply, totalHomologyLieLift_ι]
end ModuleCatEnd
end EndAndUEA

section Witnesses

/-- Jordan shift endomorphism $(a, b, c) \mapsto (b, c, 0)$ on $R^3$ with $J^2 \ne 0$, $J^3 = 0$.
-/
@[expose] def jordanShiftLinear (R : Type u) [Ring R] : (R × R × R) →ₗ[R] (R × R × R) where
  toFun x := (x.2.1, x.2.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem jordanShiftLinear_apply (R : Type u) [Ring R] (a b c : R) :
    jordanShiftLinear R (a, b, c) = (b, c, 0) := rfl

/-- Nontrivial $3$-complex over `R` concentrated in degrees $\ge 0$ with Jordan shift `d`. -/
@[expose] def jordanThreeComplex (R : Type u) [Ring R] : NComplex (ModuleCat.{u} R) 3 :=
  extendNatModule (fun _ ↦ R × R × R) (fun _ ↦ jordanShiftLinear R) fun _ ↦
    LinearMap.ext fun ⟨_, _, _⟩ ↦ by simp [iterNatLinearMap]

private lemma jordanThreeComplex_iterDiffTo_apply (R : Type u) [Ring R] (k r : ℕ)
    (x : R × R × R) :
    ((jordanThreeComplex R).iterDiffTo k
        (by push_cast; omega : ((r + k : ℕ) : ℤ) - k = (r : ℤ))).hom x =
      iterNatLinearMap (M := fun _ ↦ R × R × R) (fun _ ↦ jordanShiftLinear R) k r x :=
  congrArg (fun f : (jordanThreeComplex R).X (r + k : ℕ) ⟶
      (jordanThreeComplex R).X (r : ℕ) ↦ f.hom x)
    (extendNatModule_iterDiffTo_ofNat (fun _ ↦ R × R × R)
      (fun _ ↦ jordanShiftLinear R) _ k r)

section NontrivialWitnesses
variable (R : Type u) [Ring R] [Nontrivial R]

/-- The degree-$1$ differential of `jordanThreeComplex R` is nonzero. -/
theorem jordanThreeComplex_d_one_ne_zero : (jordanThreeComplex R).d 1 ≠ 0 := by
  intro h
  have hz := jordanThreeComplex_iterDiffTo_apply R 1 0 (0, 1, 0)
  change ((jordanThreeComplex R).iterDiffTo 1 (by simp : (1 : ℤ) - (1 : ℕ) = 0)).hom (0, 1, 0) =
    (1, 0, 0) at hz
  rw [iterDiffTo_one, h] at hz
  exact zero_ne_one (congrArg (fun p : R × R × R ↦ p.1) (show ((0, 0, 0) : R × R × R) = (1, 0, 0)
    from hz))

/-- The degree-$2$ differential of `jordanThreeComplex R` is nonzero. -/
theorem jordanThreeComplex_d_two_ne_zero : (jordanThreeComplex R).d 2 ≠ 0 := by
  intro h
  have hz := jordanThreeComplex_iterDiffTo_apply R 1 1 (0, 1, 0)
  change ((jordanThreeComplex R).iterDiffTo 1 (by simp : (2 : ℤ) - (1 : ℕ) = 1)).hom (0, 1, 0) =
    (1, 0, 0) at hz
  rw [iterDiffTo_one, h] at hz
  exact zero_ne_one (congrArg (fun p : R × R × R ↦ p.1) (show ((0, 0, 0) : R × R × R) = (1, 0, 0)
    from hz))

/-- The $2$-fold differential at degree $2$ of `jordanThreeComplex R` is nonzero. -/
theorem jordanThreeComplex_iterDiff_two_ne_zero : (jordanThreeComplex R).iterDiff 2 2 ≠ 0 := by
  intro h
  have hz := jordanThreeComplex_iterDiffTo_apply R 2 0 (0, 0, 1)
  change ((jordanThreeComplex R).iterDiffTo 2 (by simp : (2 : ℤ) - (2 : ℕ) = 0)).hom (0, 0, 1) =
    (1, 0, 0) at hz
  rw [iterDiffTo_def, h, zero_comp] at hz
  exact zero_ne_one (congrArg (fun p : R × R × R ↦ p.1) (show ((0, 0, 0) : R × R × R) = (1, 0, 0)
    from hz))

/-- In degree $0$, $H_{\{1, 0\}}$ of `jordanThreeComplex R` is nontrivial. -/
theorem nontrivial_jordanThreeComplex_generalizedHomology_one :
    Nontrivial ((jordanThreeComplex R).generalizedHomology 1 (by omega) 0) := by
  have hker : (jordanThreeComplex R).iterDiff 1 0 = 0 := by
    rw [iterDiff_one, jordanThreeComplex, extendNatModule_d_zero, zero_comp]
  let z : LinearMap.ker ((jordanThreeComplex R).iterDiff 1 0).hom :=
    ⟨((0, 1, 0) : R × R × R), by
      change ((jordanThreeComplex R).iterDiff 1 0).hom (0, 1, 0) = 0; rw [hker]; rfl⟩
  refine ⟨⟨(jordanThreeComplex R).moduleCatGeneralizedHomologyClass 1 (by omega) 0 z, 0,
    fun heq ↦ ?_⟩⟩
  rw [moduleCatGeneralizedHomologyClass_eq_zero_iff] at heq
  rcases heq with ⟨⟨a, b, c⟩, hbc⟩
  have h2 := jordanThreeComplex_iterDiffTo_apply R 2 0 (a, b, c)
  rw [hbc] at h2; change ((0, 1, 0) : R × R × R) = (c, 0, 0) at h2
  exact one_ne_zero (congrArg (fun p : R × R × R ↦ p.2.1) h2)

/-- In degree $0$, $H_{\{2, 0\}}$ of `jordanThreeComplex R` is nontrivial. -/
theorem nontrivial_jordanThreeComplex_generalizedHomology_two :
    Nontrivial ((jordanThreeComplex R).generalizedHomology 2 (by omega) 0) := by
  have hker : (jordanThreeComplex R).iterDiff 2 0 = 0 := by
    rw [iterDiff_succ, jordanThreeComplex, extendNatModule_d_zero, zero_comp]
  let z : LinearMap.ker ((jordanThreeComplex R).iterDiff 2 0).hom :=
    ⟨((0, 0, 1) : R × R × R), by
      change ((jordanThreeComplex R).iterDiff 2 0).hom (0, 0, 1) = 0; rw [hker]; rfl⟩
  refine ⟨⟨(jordanThreeComplex R).moduleCatGeneralizedHomologyClass 2 (by omega) 0 z, 0,
    fun heq ↦ ?_⟩⟩
  rw [moduleCatGeneralizedHomologyClass_eq_zero_iff] at heq
  rcases heq with ⟨⟨a, b, c⟩, hbc⟩
  have h2 := jordanThreeComplex_iterDiffTo_apply R 1 0 (a, b, c)
  rw [hbc] at h2; change ((0, 0, 1) : R × R × R) = (b, c, 0) at h2
  exact one_ne_zero (congrArg (fun p : R × R × R ↦ p.2.2) h2)

/-- In degree $0$, total homology $H_{\{0\}}$ of `jordanThreeComplex R` is nontrivial. -/
theorem nontrivial_jordanThreeComplex_totalHomology :
    Nontrivial ((jordanThreeComplex R).totalHomology 0) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_jordanThreeComplex_generalizedHomology_one R
  refine ⟨⟨((jordanThreeComplex R).totalHomologyι 0 0).hom x,
    ((jordanThreeComplex R).totalHomologyι 0 0).hom y, fun h ↦ hxy ?_⟩⟩
  have hp := congrArg ((jordanThreeComplex R).totalHomologyπ 0 0).hom h
  simpa [← LinearMap.comp_apply, ← ModuleCat.hom_comp] using hp

end NontrivialWitnesses

/-- In degree $2$, `jordanThreeComplex R` is exact at $i = 1$: $H_{\{1, 2\}} = 0$. -/
theorem isZero_jordanThreeComplex_generalizedHomology_one_two (R : Type u) [Ring R] :
    IsZero ((jordanThreeComplex R).generalizedHomology 1 (by omega) 2) := by
  rw [generalizedHomology_def, ← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.moduleCat_exact_iff]
  rintro ⟨a, b, c⟩ hx
  have hx1 : ((jordanThreeComplex R).iterDiffTo 1 (i := 2) (j := 1) (by omega)).hom
      ((a, b, c) : R × R × R) = 0 := by
    have hzero : ((jordanThreeComplex R).iterDiff 1 2).hom ((a, b, c) : R × R × R) = 0 := hx
    rw [iterDiffTo_def]
    exact (congrArg (eqToHom (congrArg (jordanThreeComplex R).X
      (by omega : (2 : ℤ) - (1 : ℕ) = 1))).hom hzero).trans (map_zero _)
  have hbc := jordanThreeComplex_iterDiffTo_apply R 1 1 (a, b, c)
  rw [hx1] at hbc; change ((0, 0, 0) : R × R × R) = (b, c, 0) at hbc
  obtain rfl : b = 0 := (congrArg (fun p : R × R × R ↦ p.1) hbc).symm
  obtain rfl : c = 0 := (congrArg (fun p : R × R × R ↦ p.2.1) hbc).symm
  refine ⟨((0, 0, a) : R × R × R), ?_⟩
  exact jordanThreeComplex_iterDiffTo_apply R 2 2 (0, 0, a)
end Witnesses

end NComplex
end PaperLib.CategoryTheory
