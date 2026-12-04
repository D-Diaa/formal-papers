module

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Basic.NNReal.Basic

/-!
# Finitary Distribution Monad, Convex Algebras, Vertices, and Prime Filters

This module develops finitary $R$-valued distributions (`FinDist R X`) over a semiring `R`, the
distribution monad $D_R$ on `Type u`, Eilenberg–Moore algebras (`ConvexAlgebra R A`, i.e. $R$-convex
sets), convex morphisms and equivalences (`ConvexHom`, `ConvexEquiv`), subconvex subsets
(`SubconvexSet`), vertices (`ConvexAlgebra.IsVertex`), and prime filters
(`ConvexAlgebra.IsPrimeFilter`), building over the canonical zero-sum-free additive monoids
(`IsZeroSumFree`) and Boolean semifield (`BoolSemifield`) in
`PaperLib.Algebra.Semimodule.Boolean`.

## Main declarations

All declarations live in `namespace PaperLib`:

* `PaperLib.Finsupp.sum_eq_zero_iff_of_isZeroSumFree`,
  `PaperLib.BoolSemifield.natCast_eq_one_of_ne_zero`,
  `PaperLib.BoolSemifield.isUnit_natCast_of_ne_zero`, `PaperLib.NNReal.toBoolSemifield`.
* `PaperLib.FinDist`, `PaperLib.FinDist.pure`, `PaperLib.FinDist.map`, `PaperLib.FinDist.join`,
  `PaperLib.FinDist.changeScalar`, `PaperLib.FinDist.prod`, `PaperLib.FinDist.conv`,
  `PaperLib.FinDist.instMonoid`, `PaperLib.FinDist.mapMonoidHom`,
  `PaperLib.FinDist.functor`, `PaperLib.FinDist.monad`.
* `PaperLib.ConvexAlgebra`, `PaperLib.FinDist.instConvexAlgebra`, `PaperLib.Pi.instConvexAlgebra`,
  `PaperLib.ConvexHom`, `PaperLib.ConvexEquiv`, `PaperLib.FinDist.lift`,
  `PaperLib.FinDist.liftEquiv`, `PaperLib.ConvexAlgebra.toMonadAlgebra`.
* `PaperLib.SubconvexSet`, `PaperLib.ConvexAlgebra.IsVertex`, `PaperLib.FinDist.isVertex_iff`,
  `PaperLib.FinDist.not_isVertex_rat`, `PaperLib.FinDist.not_isVertex_pure_rat_bool`,
  `PaperLib.FinDist.exists_not_isPrimeFilter_zmodTwo`, `PaperLib.ConvexAlgebra.IsPrimeFilter`.
* `PaperLib.SubconvexSet.comap`, `PaperLib.ConvexHom.fiber`,
  `PaperLib.ConvexHom.isPrimeFilter_preimage_singleton`,
  `PaperLib.ConvexHom.isVertex_of_mem_fiber`.
-/

public section

open scoped NNReal

universe v u w

namespace PaperLib

/-! ### Zero-Sum-Free Sums, Boolean Semifield Casts, and `NNReal.toBoolSemifield` -/

/-- A `Finsupp` sum into a zero-sum-free commutative additive monoid vanishes if and only if
every term over its support vanishes. -/
theorem Finsupp.sum_eq_zero_iff_of_isZeroSumFree {ι M N : Type*} [Zero M]
    [AddCommMonoid N] [IsZeroSumFree N] (f : ι →₀ M) (g : ι → M → N) :
    f.sum g = 0 ↔ ∀ i ∈ f.support, g i (f i) = 0 :=
  Finset.sum_eq_zero_iff_of_isZeroSumFree f.support (fun i ↦ g i (f i))

namespace BoolSemifield

/-- Every nonzero natural number casts to `1` in `BoolSemifield`. -/
theorem natCast_eq_one_of_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : _root_.BoolSemifield) = 1 := by
  rcases n with _ | k
  · exact (hn rfl).elim
  · induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ih (Nat.succ_ne_zero k), _root_.BoolSemifield.one_add_one]

/-- Every nonzero natural number casts to a unit in `BoolSemifield`. -/
theorem isUnit_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) : IsUnit (n : _root_.BoolSemifield) :=
  _root_.BoolSemifield.isUnit_iff_eq_one.mpr (natCast_eq_one_of_ne_zero hn)

@[simp]
theorem natCast_eq_zero_iff {n : ℕ} : (n : _root_.BoolSemifield) = 0 ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ k => simp [natCast_eq_one_of_ne_zero (Nat.succ_ne_zero k)]

end BoolSemifield

namespace NNReal

/-- Positivity semiring homomorphism `ℝ≥0 →+* BoolSemifield` sending `0 ↦ 0` and `x > 0 ↦ 1`. -/
noncomputable def toBoolSemifield : ℝ≥0 →+* _root_.BoolSemifield :=
  _root_.BoolSemifield.ofZeroSumFreeDomain

/-- Definitional characterization of `NNReal.toBoolSemifield`. -/
theorem toBoolSemifield_def :
    toBoolSemifield =
      (_root_.BoolSemifield.ofZeroSumFreeDomain : ℝ≥0 →+* _root_.BoolSemifield) := by
  rfl

theorem toBoolSemifield_apply (x : ℝ≥0) :
    toBoolSemifield x = _root_.BoolSemifield.ofZeroSumFreeDomain x := by rfl

theorem toBoolSemifield_eq_zero_iff {x : ℝ≥0} : toBoolSemifield x = 0 ↔ x = 0 :=
  _root_.BoolSemifield.ofZeroSumFreeDomain_eq_zero_iff

@[simp]
theorem toBoolSemifield_eq_one_iff {x : ℝ≥0} : toBoolSemifield x = 1 ↔ 0 < x :=
  _root_.BoolSemifield.ofZeroSumFreeDomain_eq_one_iff.trans pos_iff_ne_zero.symm

/-- `NNReal.toBoolSemifield x` is nonzero if and only if `x ≠ 0`. -/
theorem toBoolSemifield_ne_zero_iff {x : ℝ≥0} : toBoolSemifield x ≠ 0 ↔ x ≠ 0 :=
  not_congr toBoolSemifield_eq_zero_iff

end NNReal

/-! ### Finitary `R`-Distributions `FinDist R X` -/

/-- A finitely supported `R`-valued distribution on `X` whose weights sum to `1`. -/
structure FinDist (R : Type v) [Semiring R] (X : Type u) : Type (max u v) where
  /-- Underlying finitely supported weight function. -/
  toFinsupp : X →₀ R
  /-- Normalization: the total weight equals `1`. -/
  sum_eq_one' : toFinsupp.sum (fun _ r ↦ r) = 1

namespace FinDist

section Basic

variable {R : Type v} [Semiring R] {X : Type u}

/-- Functional coercion for `FinDist R X`. -/
instance : DFunLike (FinDist R X) X (fun _ ↦ R) where
  coe p := p.toFinsupp
  coe_injective p q h := by cases p; cases q; congr; exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_mk (f : X →₀ R) (hf : f.sum (fun _ r ↦ r) = 1) :
    ⇑(⟨f, hf⟩ : FinDist R X) = f := rfl

@[simp]
theorem toFinsupp_apply (p : FinDist R X) (x : X) : p.toFinsupp x = p x := rfl

@[simp]
theorem toFinsupp_inj {p q : FinDist R X} : p.toFinsupp = q.toFinsupp ↔ p = q := by
  cases p; cases q; simp

@[ext, grind ext]
theorem ext {p q : FinDist R X} (h : ∀ x, p x = q x) : p = q := DFunLike.ext p q h

@[simp]
theorem sum_toFinsupp (p : FinDist R X) : p.toFinsupp.sum (fun _ r ↦ r) = 1 := p.sum_eq_one'

/-- The finite support of an `R`-distribution `p`. -/
def support (p : FinDist R X) : Finset X := p.toFinsupp.support

/-- Definitional characterization of `FinDist.support`. -/
theorem support_def (p : FinDist R X) : p.support = p.toFinsupp.support := by rfl

@[simp, grind =]
theorem mem_support_iff {p : FinDist R X} {x : X} : x ∈ p.support ↔ p x ≠ 0 :=
  Finsupp.mem_support_iff

theorem notMem_support_iff {p : FinDist R X} {x : X} : x ∉ p.support ↔ p x = 0 :=
  Finsupp.notMem_support_iff

@[simp]
theorem sum_support (p : FinDist R X) : ∑ x ∈ p.support, p x = 1 := p.sum_eq_one'

/-- Over a finite type `X`, the weights of `p : FinDist R X` sum to `1`. -/
theorem sum_fintype [Fintype X] (p : FinDist R X) : ∑ x : X, p x = 1 := by
  rw [← p.sum_toFinsupp, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl

/-- Over a nontrivial semiring, there are no distributions on an empty type. -/
instance instIsEmpty [Nontrivial R] [IsEmpty X] : IsEmpty (FinDist R X) where
  false p := by
    have h := p.sum_support
    rw [Finset.eq_empty_of_isEmpty p.support, Finset.sum_empty] at h
    exact zero_ne_one h

@[simp]
theorem support_nonempty [Nontrivial R] (p : FinDist R X) : p.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro h
  have hs := p.sum_support; rw [h, Finset.sum_empty] at hs; exact zero_ne_one hs

/-- Over a nontrivial semiring, every distribution attains a nonzero weight. -/
theorem exists_ne_zero [Nontrivial R] (p : FinDist R X) : ∃ x, p x ≠ 0 :=
  let ⟨x, hx⟩ := p.support_nonempty; ⟨x, mem_support_iff.mp hx⟩

end Basic

section Pure

variable {R : Type v} [Semiring R] {X : Type u}

/-- The Dirac (deterministic) distribution concentrated at `x : X`. -/
noncomputable def pure (x : X) : FinDist R X where
  toFinsupp := Finsupp.single x 1
  sum_eq_one' := by simp

/-- Definitional characterization of `FinDist.pure`. -/
theorem pure_def (x : X) : (pure x : FinDist R X) = ⟨Finsupp.single x 1, by simp⟩ := by rfl

theorem toFinsupp_pure (x : X) : (pure x : FinDist R X).toFinsupp = Finsupp.single x 1 := by rfl

@[simp]
theorem pure_apply_self (x : X) : (pure x : FinDist R X) x = 1 := Finsupp.single_eq_same

@[simp]
theorem pure_apply_of_ne {x y : X} (h : y ≠ x) : (pure x : FinDist R X) y = 0 :=
  Finsupp.single_eq_of_ne h

theorem pure_apply [DecidableEq X] (x y : X) :
    (pure x : FinDist R X) y = if y = x then 1 else 0 := by
  rw [← toFinsupp_apply, toFinsupp_pure, Finsupp.single_apply]; simp [eq_comm]

/-- Over a nontrivial semiring, `FinDist.pure` is injective. -/
theorem pure_injective [Nontrivial R] : Function.Injective (pure : X → FinDist R X) := by
  intro x y h; by_contra hne
  have hx : (pure x : FinDist R X) x = (pure y : FinDist R X) x := congrArg (fun p ↦ p x) h
  rw [pure_apply_self, pure_apply_of_ne hne] at hx; exact one_ne_zero hx

@[simp]
theorem support_pure [Nontrivial R] (x : X) : (pure x : FinDist R X).support = {x} :=
  Finsupp.support_single x one_ne_zero

/-- Default inhabited instance via `FinDist.pure default`. -/
noncomputable instance instInhabited [Inhabited X] : Inhabited (FinDist R X) := ⟨pure default⟩

/-- Nonempty instance on nonempty domains. -/
noncomputable instance instNonempty [Nonempty X] : Nonempty (FinDist R X) :=
  ⟨pure (Classical.arbitrary X)⟩

/-- Unique distribution instance on a `Unique` domain for any semiring `R`. -/
noncomputable instance instUnique [Unique X] : Unique (FinDist R X) where
  default := pure default
  uniq p := by
    ext x; rw [Unique.eq_default x]
    have hp : p (default : X) = 1 := by
      have h := p.sum_toFinsupp; rwa [Finsupp.sum_unique (fun _ ↦ rfl)] at h
    rw [hp, pure_apply_self]

end Pure

section Map

variable {R : Type v} [Semiring R] {X : Type u} {Y : Type w}

/-- Pushforward of a finitary `R`-distribution along `f : X → Y`. -/
noncomputable def map (f : X → Y) (p : FinDist R X) : FinDist R Y where
  toFinsupp := p.toFinsupp.mapDomain f
  sum_eq_one' := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact p.sum_eq_one'

/-- Definitional characterization of `FinDist.map`. -/
theorem map_def (f : X → Y) (p : FinDist R X) :
    (map f p).toFinsupp = p.toFinsupp.mapDomain f := by rfl

@[simp]
theorem map_id (p : FinDist R X) : map id p = p := toFinsupp_inj.mp Finsupp.mapDomain_id

/-- Functoriality of `FinDist.map` under function composition. -/
theorem map_comp {Z : Type*} (g : Y → Z) (f : X → Y) (p : FinDist R X) :
    map (g ∘ f) p = map g (map f p) := toFinsupp_inj.mp Finsupp.mapDomain_comp

theorem map_map {Z : Type*} (g : Y → Z) (f : X → Y) (p : FinDist R X) :
    map g (map f p) = map (g ∘ f) p := (map_comp g f p).symm

@[simp]
theorem map_pure (f : X → Y) (x : X) : map f (pure x : FinDist R X) = pure (f x) :=
  toFinsupp_inj.mp Finsupp.mapDomain_single

@[simp]
theorem map_const (p : FinDist R X) (y : Y) : map (fun _ ↦ y) p = pure y := by
  classical
  apply toFinsupp_inj.mp; ext y'
  rw [map_def, Finsupp.mapDomain, toFinsupp_pure, Finsupp.sum_apply, Finsupp.sum,
    Finsupp.single_apply]
  split_ifs with h
  · subst h; simp only [Finsupp.single_eq_same]; exact p.sum_support
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

theorem map_apply [DecidableEq Y] (f : X → Y) (p : FinDist R X) (y : Y) :
    map f p y = ∑ x ∈ p.support with f x = y, p x := by
  rw [← toFinsupp_apply, map_def, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, Finset.sum_filter, toFinsupp_apply]; rfl

theorem map_apply_fintype [Fintype X] [DecidableEq Y] (f : X → Y) (p : FinDist R X) (y : Y) :
    map f p y = ∑ x : X with f x = y, p x := by
  rw [map_apply]
  exact Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun x _ hx ↦
    notMem_support_iff.mp (fun hmem ↦ hx (Finset.mem_filter.mpr ⟨hmem, by simp_all⟩))

/-- Pushforward along an injective map preserves weights on the image. -/
theorem map_apply_of_injective {f : X → Y} (hf : Function.Injective f) (p : FinDist R X) (x : X) :
    map f p (f x) = p x := Finsupp.mapDomain_apply_of_injective hf _ _

/-- A pushforward distribution vanishes outside the range of `f`. -/
theorem map_apply_of_notMem_range {f : X → Y} (p : FinDist R X) {y : Y} (hy : y ∉ Set.range f) :
    map f p y = 0 := Finsupp.mapDomain_of_notMem_range _ _ hy

theorem map_apply_eq_zero_iff [IsZeroSumFree R] {f : X → Y} {p : FinDist R X} {y : Y} :
    map f p y = 0 ↔ ∀ x, f x = y → p x = 0 := by
  classical
  rw [map_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree]
  simp only [Finset.mem_filter, mem_support_iff, ne_eq, and_imp]
  exact ⟨fun h x hfx ↦ by_contra fun hpx ↦ hpx (h x hpx hfx), fun h x _ hfx ↦ h x hfx⟩

theorem map_apply_ne_zero_iff [IsZeroSumFree R] {f : X → Y} {p : FinDist R X} {y : Y} :
    map f p y ≠ 0 ↔ ∃ x, f x = y ∧ p x ≠ 0 := by
  rw [ne_eq, map_apply_eq_zero_iff]; push Not; rfl

end Map

section Join

variable {R : Type v} [CommSemiring R] {X : Type u}

/-- Monadic multiplication (flattening) $\mu_X : D_R(D_R(X)) \to D_R(X)$. -/
noncomputable def join (P : FinDist R (FinDist R X)) : FinDist R X where
  toFinsupp := P.toFinsupp.sum (fun p r ↦ r • p.toFinsupp)
  sum_eq_one' := by
    rw [Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hterm : ∀ p : FinDist R X, ∀ r : R, (r • p.toFinsupp).sum (fun _ s ↦ s) = r := by
      intro p r; rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
      simp only [smul_eq_mul, ← Finsupp.mul_sum, p.sum_toFinsupp, mul_one]
    simp_rw [hterm]; exact P.sum_toFinsupp

/-- Definitional characterization of `FinDist.join`. -/
theorem join_def (P : FinDist R (FinDist R X)) :
    (join P).toFinsupp = P.toFinsupp.sum (fun p r ↦ r • p.toFinsupp) := by rfl

theorem join_apply (P : FinDist R (FinDist R X)) (x : X) :
    join P x = ∑ p ∈ P.support, P p * p x := by
  rw [← toFinsupp_apply, join_def, Finsupp.sum_apply, Finsupp.sum]; rfl

@[simp]
theorem join_pure (p : FinDist R X) : join (pure p) = p := by
  apply toFinsupp_inj.mp
  rw [join_def, toFinsupp_pure, Finsupp.sum_single_index (by simp), one_smul]

@[simp]
theorem join_map_pure (p : FinDist R X) : join (map pure p) = p := by
  apply toFinsupp_inj.mp
  rw [join_def, map_def, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [toFinsupp_pure, Finsupp.sum_single]

/-- Associativity law for `FinDist.join`. -/
theorem join_map_join (P : FinDist R (FinDist R (FinDist R X))) :
    join (map join P) = join (join P) := by
  apply toFinsupp_inj.mp
  rw [join_def, map_def, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  rw [join_def, join_def, Finsupp.sum_sum_index (by simp) (by simp [add_smul])]
  refine Finsupp.sum_congr fun Q _ ↦ ?_
  rw [join_def, Finsupp.smul_sum, Finsupp.sum_smul_index' (by simp)]
  exact Finsupp.sum_congr fun p _ ↦ by rw [smul_smul, smul_eq_mul]

/-- Naturality of `FinDist.join`. -/
theorem map_join {Y : Type w} (f : X → Y) (P : FinDist R (FinDist R X)) :
    map f (join P) = join (map (map f) P) := by
  apply toFinsupp_inj.mp
  rw [map_def, join_def, show Finsupp.mapDomain f (P.toFinsupp.sum fun p r ↦ r • p.toFinsupp) =
    (Finsupp.mapDomain.addMonoidHom f) (P.toFinsupp.sum fun p r ↦ r • p.toFinsupp) from rfl,
    map_finsuppSum, join_def, map_def,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  change Finsupp.mapDomain f (P.toFinsupp p • p.toFinsupp) = P.toFinsupp p • (map f p).toFinsupp
  rw [Finsupp.mapDomain_smul, map_def]

theorem join_apply_ne_zero_iff [IsZeroSumFree R] [NoZeroDivisors R]
    {P : FinDist R (FinDist R X)} {x : X} :
    join P x ≠ 0 ↔ ∃ p, P p ≠ 0 ∧ p x ≠ 0 := by
  rw [join_apply, ne_eq, Finset.sum_eq_zero_iff_of_isZeroSumFree]; push Not; simp [mul_eq_zero]

end Join

section ChangeScalar

variable {R : Type v} {S : Type w} [Semiring R] [Semiring S]

/-- Base change of finitary distributions along a semiring homomorphism `φ : R →+* S`. -/
noncomputable def changeScalar (φ : R →+* S) {X : Type u} (p : FinDist R X) : FinDist S X where
  toFinsupp := p.toFinsupp.mapRange φ φ.map_zero
  sum_eq_one' := by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl)]
    calc p.toFinsupp.sum (fun _ r ↦ φ r) = φ (p.toFinsupp.sum fun _ r ↦ r) := (map_sum φ _ _).symm
      _ = 1 := by rw [p.sum_toFinsupp, φ.map_one]

/-- Definitional characterization of `FinDist.changeScalar`. -/
theorem changeScalar_def (φ : R →+* S) {X : Type u} (p : FinDist R X) :
    (changeScalar φ p).toFinsupp = p.toFinsupp.mapRange φ φ.map_zero := by rfl

@[simp, grind =]
theorem changeScalar_apply (φ : R →+* S) {X : Type u} (p : FinDist R X) (x : X) :
    changeScalar φ p x = φ (p x) := by rfl

@[simp]
theorem changeScalar_id {X : Type u} (p : FinDist R X) :
    changeScalar (RingHom.id R) p = p := by ext x; simp

/-- Functoriality of `FinDist.changeScalar` under composition of semiring homomorphisms. -/
theorem changeScalar_comp {T : Type*} [Semiring T] (ψ : S →+* T) (φ : R →+* S)
    {X : Type u} (p : FinDist R X) :
    changeScalar (ψ.comp φ) p = changeScalar ψ (changeScalar φ p) := by ext x; simp

@[simp]
theorem changeScalar_pure (φ : R →+* S) {X : Type u} (x : X) :
    changeScalar φ (pure x : FinDist R X) = pure x := by
  classical
  ext y; rw [changeScalar_apply, pure_apply, pure_apply]; split_ifs <;> simp

/-- Naturality of `FinDist.changeScalar` with respect to `FinDist.map`. -/
theorem changeScalar_map {X Y : Type*} (φ : R →+* S) (f : X → Y) (p : FinDist R X) :
    changeScalar φ (map f p) = map f (changeScalar φ p) := by
  apply toFinsupp_inj.mp
  rw [changeScalar_def, map_def, map_def, changeScalar_def, Finsupp.mapDomain, Finsupp.mapDomain]
  change (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom)
    (p.toFinsupp.sum fun a ↦ Finsupp.single (f a)) = _
  rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  ext y; classical
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.single_apply]
  split_ifs <;> simp

end ChangeScalar

section ProdAndConv

variable {R : Type v} [CommSemiring R]

/-- Product distribution on `X × Y` with weights `(x, y) ↦ p x * q y`. -/
noncomputable def prod {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y) :
    FinDist R (X × Y) where
  toFinsupp := Finsupp.onFinset (p.support ×ˢ q.support) (fun xy ↦ p xy.1 * q xy.2) fun xy hxy ↦
    Finset.mem_product.mpr
      ⟨mem_support_iff.mpr fun h ↦ hxy (by rw [h, zero_mul]),
       mem_support_iff.mpr fun h ↦ hxy (by rw [h, mul_zero])⟩
  sum_eq_one' := by
    rw [Finsupp.sum_onFinset _ _ _ _ (fun _ _ ↦ rfl), Finset.sum_product,
      ← Finset.sum_mul_sum, p.sum_support, q.sum_support, mul_one]

/-- Definitional characterization of `FinDist.prod`. -/
theorem prod_def {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y) :
    (prod p q : X × Y → R) = fun xy ↦ p xy.1 * q xy.2 := by rfl

@[simp, grind =]
theorem prod_apply {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y) (xy : X × Y) :
    prod p q xy = p xy.1 * q xy.2 := by rfl

private theorem sum_prod_ite_eq {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y)
    (P : X × Y → Prop) [DecidablePred P] :
    ∑ xy ∈ (prod p q).support, (if P xy then prod p q xy else 0) =
      ∑ xy ∈ p.support ×ˢ q.support, (if P xy then p xy.1 * q xy.2 else 0) := by
  refine Finset.sum_subset ?_ fun xy _ hxy ↦ ?_
  · intro xy hxy
    have hne : p xy.1 * q xy.2 ≠ 0 := mem_support_iff.mp hxy
    exact Finset.mem_product.mpr
      ⟨mem_support_iff.mpr fun h ↦ hne (by rw [h, zero_mul]),
       mem_support_iff.mpr fun h ↦ hne (by rw [h, mul_zero])⟩
  · have h0 : prod p q xy = 0 := notMem_support_iff.mp hxy
    simp only [prod_apply] at h0; simp [h0]

@[simp]
theorem map_fst_prod {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y) :
    map Prod.fst (prod p q) = p := by
  classical
  ext x
  rw [map_apply, Finset.sum_filter, sum_prod_ite_eq, Finset.sum_product]
  by_cases hx : x ∈ p.support
  · rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (fun h ↦ (h hx).elim)]
    simp [← Finset.mul_sum, q.sum_support]
  · rw [Finset.sum_eq_zero (fun x' hx' ↦ by simp [ne_of_mem_of_not_mem hx' hx])]
    exact (notMem_support_iff.mp hx).symm

@[simp]
theorem map_snd_prod {X : Type u} {Y : Type w} (p : FinDist R X) (q : FinDist R Y) :
    map Prod.snd (prod p q) = q := by
  classical
  ext y
  rw [map_apply, Finset.sum_filter, sum_prod_ite_eq, Finset.sum_product_right]
  by_cases hy : y ∈ q.support
  · rw [Finset.sum_eq_single y (fun _ _ h ↦ by simp [h]) (fun h ↦ (h hy).elim)]
    simp [← Finset.sum_mul, p.sum_support]
  · rw [Finset.sum_eq_zero (fun y' hy' ↦ by simp [ne_of_mem_of_not_mem hy' hy])]
    exact (notMem_support_iff.mp hy).symm

@[simp]
theorem prod_pure_pure {X : Type u} {Y : Type w} (x : X) (y : Y) :
    prod (pure x : FinDist R X) (pure y) = pure (x, y) := by
  classical
  ext ⟨x', y'⟩; rw [prod_apply, pure_apply, pure_apply, pure_apply]
  by_cases hx : x' = x <;> by_cases hy : y' = y <;> simp [hx, hy]

/-- Convolution of distributions on a magma `(M, *)`. -/
noncomputable def conv {M : Type u} [Mul M] (p q : FinDist R M) : FinDist R M :=
  map (fun ab : M × M ↦ ab.1 * ab.2) (prod p q)

/-- Definitional characterization of `FinDist.conv`. -/
theorem conv_def {M : Type u} [Mul M] (p q : FinDist R M) :
    conv p q = map (fun ab : M × M ↦ ab.1 * ab.2) (prod p q) := by rfl

/-- `Finsupp`-sum presentation of `FinDist.conv`. -/
theorem toFinsupp_conv {M : Type u} [Mul M] (p q : FinDist R M) :
    (conv p q).toFinsupp =
      p.toFinsupp.sum fun a r ↦ q.toFinsupp.sum fun b s ↦ Finsupp.single (a * b) (r * s) := by
  classical
  ext m
  rw [toFinsupp_apply, conv_def, map_apply, Finset.sum_filter, sum_prod_ite_eq, Finset.sum_product,
    Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [toFinsupp_apply, Finsupp.single_apply]

/-- Convolution monoid structure on `FinDist R M` for a monoid `M`. -/
noncomputable instance instMonoid {M : Type u} [Monoid M] : Monoid (FinDist R M) where
  one := pure 1
  mul := conv
  mul_assoc p q r := by
    apply toFinsupp_inj.mp
    have hL : (conv (conv p q) r).toFinsupp = p.toFinsupp.sum fun a x ↦
        q.toFinsupp.sum fun b y ↦ r.toFinsupp.sum fun c z ↦
          Finsupp.single (a * b * c) (x * y * z) := by
      rw [toFinsupp_conv, toFinsupp_conv]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp [add_mul, Finsupp.single_add, Finsupp.sum_add])]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp [add_mul, Finsupp.single_add])]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
    have hR : (conv p (conv q r)).toFinsupp = p.toFinsupp.sum fun a x ↦
        q.toFinsupp.sum fun b y ↦ r.toFinsupp.sum fun c z ↦
          Finsupp.single (a * b * c) (x * y * z) := by
      rw [toFinsupp_conv]
      refine Finsupp.sum_congr fun a _ ↦ ?_
      rw [toFinsupp_conv, Finsupp.sum_sum_index (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add, Finsupp.single_add])]
      refine Finsupp.sum_congr fun c _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp), mul_assoc, mul_assoc]
    exact hL.trans hR.symm
  one_mul q := by
    apply toFinsupp_inj.mp; change (conv (pure 1) q).toFinsupp = q.toFinsupp
    rw [toFinsupp_conv, toFinsupp_pure, Finsupp.sum_single_index (by simp)]
    simp [Finsupp.sum_single]
  mul_one p := by
    apply toFinsupp_inj.mp; change (conv p (pure 1)).toFinsupp = p.toFinsupp
    rw [toFinsupp_conv, toFinsupp_pure]; simp [Finsupp.sum_single_index, Finsupp.sum_single]

/-- Definitional characterization of `1 : FinDist R M`. -/
theorem one_def {M : Type u} [Monoid M] : (1 : FinDist R M) = pure 1 := rfl

/-- Definitional characterization of `p * q` in `FinDist R M`. -/
theorem mul_def {M : Type u} [Monoid M] (p q : FinDist R M) : p * q = conv p q := rfl

@[simp]
theorem pure_mul_pure {M : Type u} [Monoid M] (a b : M) :
    (pure a : FinDist R M) * pure b = pure (a * b) := by
  rw [mul_def, conv_def, prod_pure_pure, map_pure]

/-- Convolution formula over a finite monoid `M`. -/
theorem mul_apply_fintype {M : Type u} [Monoid M] [Fintype M] [DecidableEq M]
    (p q : FinDist R M) (m : M) :
    (p * q) m = ∑ ab : M × M with ab.1 * ab.2 = m, p ab.1 * q ab.2 := by
  rw [mul_def, conv_def, map_apply_fintype]; rfl

@[simp]
theorem mul_pure_apply {G : Type u} [Group G] (p : FinDist R G) (g x : G) :
    (p * (pure g : FinDist R G)) x = p (x * g⁻¹) := by
  classical
  have hm := congrArg (fun f : G →₀ R ↦ f x) (toFinsupp_conv p (pure g))
  change (p * (pure g : FinDist R G)) x = _ at hm; rw [hm, toFinsupp_pure]
  have heq : (p.toFinsupp.sum fun a r ↦ (Finsupp.single g (1 : R)).sum fun b s ↦
      Finsupp.single (a * b) (r * s)) =
      p.toFinsupp.sum fun a r ↦ Finsupp.single (a * g) r :=
    Finsupp.sum_congr fun a _ ↦ by rw [Finsupp.sum_single_index (by simp), mul_one]
  rw [heq, Finsupp.sum_apply]
  have heq2 : (p.toFinsupp.sum fun a r ↦ Finsupp.single (a * g) r x) =
      p.toFinsupp.sum fun a r ↦ if a = x * g⁻¹ then r else 0 :=
    Finsupp.sum_congr fun a _ ↦ by simp only [Finsupp.single_apply, ← eq_mul_inv_iff_mul_eq]
  rw [heq2]
  exact Finsupp.sum_ite_self_eq' p.toFinsupp (x * g⁻¹)

@[simp]
theorem pure_mul_apply {G : Type u} [Group G] (g : G) (p : FinDist R G) (x : G) :
    ((pure g : FinDist R G) * p) x = p (g⁻¹ * x) := by
  classical
  have hm := congrArg (fun f : G →₀ R ↦ f x) (toFinsupp_conv (pure g) p)
  change ((pure g : FinDist R G) * p) x = _ at hm
  rw [hm, toFinsupp_pure, Finsupp.sum_single_index (by simp), Finsupp.sum_apply]
  have heq : (p.toFinsupp.sum fun b s ↦ Finsupp.single (g * b) (1 * s) x) =
      p.toFinsupp.sum fun b s ↦ if b = g⁻¹ * x then s else 0 :=
    Finsupp.sum_congr fun b _ ↦ by
      simp only [one_mul, Finsupp.single_apply, ← eq_inv_mul_iff_mul_eq]
  rw [heq]
  exact Finsupp.sum_ite_self_eq' p.toFinsupp (g⁻¹ * x)

/-- Monoid homomorphism on `FinDist R -` induced by `φ : M →* N`. -/
noncomputable def mapMonoidHom {M : Type u} {N : Type w} [Monoid M] [Monoid N] (φ : M →* N) :
    FinDist R M →* FinDist R N where
  toFun := map φ
  map_one' := by rw [one_def, one_def, map_pure, φ.map_one]
  map_mul' p q := by
    apply toFinsupp_inj.mp; rw [mul_def, map_def, toFinsupp_conv]
    change (Finsupp.mapDomain.addMonoidHom φ)
      (p.toFinsupp.sum fun a r ↦ q.toFinsupp.sum fun b s ↦ Finsupp.single (a * b) (r * s)) = _
    rw [map_finsuppSum, mul_def, toFinsupp_conv, map_def, Finsupp.sum_mapDomain_index
      (by simp) (by simp [add_mul, Finsupp.single_add])]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    change (Finsupp.mapDomain.addMonoidHom φ)
      (q.toFinsupp.sum fun b s ↦ Finsupp.single (a * b) (p.toFinsupp a * s)) = _
    rw [map_finsuppSum, map_def, Finsupp.sum_mapDomain_index (by simp)
      (by simp [mul_add, Finsupp.single_add])]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    change Finsupp.mapDomain φ (Finsupp.single (a * b) (p.toFinsupp a * q.toFinsupp b)) = _
    rw [Finsupp.mapDomain_single, φ.map_mul]

/-- Definitional characterization of `FinDist.mapMonoidHom`. -/
theorem mapMonoidHom_def {M : Type u} {N : Type w} [Monoid M] [Monoid N] (φ : M →* N) :
    (mapMonoidHom (R := R) φ : FinDist R M → FinDist R N) = map φ := by rfl

@[simp]
theorem mapMonoidHom_apply {M : Type u} {N : Type w} [Monoid M] [Monoid N]
    (φ : M →* N) (p : FinDist R M) :
    mapMonoidHom (R := R) φ p = map φ p := by rfl

end ProdAndConv

section CategoricalMonad

open CategoryTheory

/-- The finitary `R`-distribution endofunctor $D_R : \mathrm{Type}_u \to \mathrm{Type}_u$. -/
@[expose]
noncomputable def functor (R : Type u) [Semiring R] : Type u ⥤ Type u where
  obj X := FinDist R X
  map f := ↾(map f)
  map_id _ := by ext1; ext1; funext p; exact map_id p
  map_comp f g := by
    ext1; ext1; funext p
    change map (ConcreteCategory.hom (f ≫ g)) p = map g (map f p)
    rw [types_comp]; exact map_comp g f p

@[simp]
theorem functor_obj (R : Type u) [Semiring R] (X : Type u) :
    (functor R).obj X = FinDist R X := rfl

theorem functor_map_apply (R : Type u) [Semiring R] {X Y : Type u}
    (f : X ⟶ Y) (p : FinDist R X) :
    (functor R).map f p = map f p := rfl

/-- The finitary `R`-distribution monad $D_R$ on `Type u`. -/
@[expose]
noncomputable def monad (R : Type u) [CommSemiring R] : CategoryTheory.Monad (Type u) where
  toFunctor := functor R
  η :=
    { app X := ↾(pure : X → FinDist R X)
      naturality _ _ f := by ext1; ext1; funext x; exact (map_pure f x).symm }
  μ :=
    { app X := ↾(join : FinDist R (FinDist R X) → FinDist R X)
      naturality _ _ f := by ext1; ext1; funext P; exact (map_join f P).symm }
  assoc _ := by ext1; ext1; funext P; dsimp [functor]; exact join_map_join P
  left_unit _ := by ext1; ext1; funext p; dsimp [functor]; exact join_pure p
  right_unit _ := by ext1; ext1; funext p; dsimp [functor]; exact join_map_pure p

@[simp]
theorem monad_obj (R : Type u) [CommSemiring R] (X : Type u) :
    (monad R).obj X = FinDist R X := rfl

theorem monad_map_apply (R : Type u) [CommSemiring R] {X Y : Type u}
    (f : X ⟶ Y) (p : FinDist R X) : (monad R).map f p = map f p := rfl

theorem monad_η_app_apply (R : Type u) [CommSemiring R] (X : Type u) (x : X) :
    (monad R).η.app X x = pure x := rfl

theorem monad_μ_app_apply (R : Type u) [CommSemiring R] (X : Type u)
    (P : FinDist R (FinDist R X)) : (monad R).μ.app X P = join P := rfl

end CategoricalMonad

end FinDist

/-! ### `R`-Convex Algebras, Morphisms, Subconvex Sets, Vertices, and Prime Filters -/

/-- An Eilenberg–Moore algebra over the distribution monad $D_R$ (an $R$-convex set). -/
class ConvexAlgebra (R : Type v) [CommSemiring R] (A : Type u) where
  /-- Evaluate a formal $R$-convex combination of elements of `A`. -/
  comb : FinDist R A → A
  /-- Unit axiom: evaluating a Dirac distribution returns the underlying point. -/
  comb_pure : ∀ a : A, comb (FinDist.pure a) = a
  /-- Associativity axiom: flattening a nested distribution commutes with `comb`. -/
  comb_join : ∀ P : FinDist R (FinDist R A), comb (FinDist.join P) = comb (FinDist.map comb P)

attribute [simp] ConvexAlgebra.comb_pure

namespace FinDist

/-- Free $R$-convex algebra structure on `FinDist R X` with structure map `FinDist.join`. -/
noncomputable instance instConvexAlgebra (R : Type v) [CommSemiring R] (X : Type u) :
    ConvexAlgebra R (FinDist R X) where
  comb := join
  comb_pure := join_pure
  comb_join P := (join_map_join P).symm

@[simp]
theorem comb_eq_join {R : Type v} [CommSemiring R] {X : Type u} (P : FinDist R (FinDist R X)) :
    ConvexAlgebra.comb P = join P := rfl

end FinDist

namespace Pi

/-- Pointwise product $R$-convex algebra on dependent functions `∀ i, A i`. -/
noncomputable instance instConvexAlgebra {R : Type v} [CommSemiring R] {ι : Type*}
    {A : ι → Type*} [∀ i, ConvexAlgebra R (A i)] : ConvexAlgebra R (∀ i, A i) where
  comb p i := ConvexAlgebra.comb (FinDist.map (fun f : ∀ j, A j ↦ f i) p)
  comb_pure a := by funext i; simp [FinDist.map_pure]
  comb_join P := by
    funext i; simp only [FinDist.map_join, ConvexAlgebra.comb_join, FinDist.map_map]; rfl

@[simp]
theorem comb_apply {R : Type v} [CommSemiring R] {ι : Type*} {A : ι → Type*}
    [∀ i, ConvexAlgebra R (A i)] (p : FinDist R (∀ i, A i)) (i : ι) :
    ConvexAlgebra.comb p i = ConvexAlgebra.comb (FinDist.map (fun f : ∀ j, A j ↦ f i) p) := rfl

end Pi

/-- A morphism of $R$-convex algebras preserving formal $R$-convex combinations. -/
structure ConvexHom (R : Type v) [CommSemiring R] (A : Type u) (B : Type w)
    [ConvexAlgebra R A] [ConvexAlgebra R B] where
  /-- Underlying function between carriers. -/
  toFun : A → B
  /-- Compatibility with `ConvexAlgebra.comb`. -/
  map_comb' : ∀ p : FinDist R A,
    toFun (ConvexAlgebra.comb p) = ConvexAlgebra.comb (FinDist.map toFun p)

namespace ConvexHom

variable {R : Type v} [CommSemiring R] {A : Type u} {B : Type w} {C : Type*}
  [ConvexAlgebra R A] [ConvexAlgebra R B] [ConvexAlgebra R C]

/-- Functional coercion for `ConvexHom R A B`. -/
instance : DFunLike (ConvexHom R A B) A (fun _ ↦ B) where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : ConvexHom R A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : A → B)
    (hf : ∀ p : FinDist R A, f (ConvexAlgebra.comb p) = ConvexAlgebra.comb (FinDist.map f p)) :
    ⇑(⟨f, hf⟩ : ConvexHom R A B) = f := rfl

@[simp]
theorem map_comb (f : ConvexHom R A B) (p : FinDist R A) :
    f (ConvexAlgebra.comb p) = ConvexAlgebra.comb (FinDist.map f p) := f.map_comb' p

omit [ConvexAlgebra R A] [ConvexAlgebra R B] in
/-- The identity morphism of an $R$-convex algebra. -/
def id (A : Type u) [ConvexAlgebra R A] : ConvexHom R A A where
  toFun := _root_.id
  map_comb' p := by simp

@[simp]
theorem id_apply (a : A) : id (R := R) A a = a := by rfl

/-- Composition of $R$-convex algebra morphisms. -/
def comp (g : ConvexHom R B C) (f : ConvexHom R A B) : ConvexHom R A C where
  toFun := g ∘ f
  map_comb' p := by rw [Function.comp_apply, f.map_comb, g.map_comb, FinDist.map_comp]

@[simp]
theorem comp_apply (g : ConvexHom R B C) (f : ConvexHom R A B) (a : A) :
    g.comp f a = g (f a) := by rfl

/-- Associativity of composition of `ConvexHom`. -/
theorem comp_assoc {D : Type*} [ConvexAlgebra R D] (h : ConvexHom R C D)
    (g : ConvexHom R B C) (f : ConvexHom R A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl

@[simp]
theorem id_comp (f : ConvexHom R A B) : (id B).comp f = f := by rfl

@[simp]
theorem comp_id (f : ConvexHom R A B) : f.comp (id A) = f := by rfl

end ConvexHom

/-- An isomorphism of $R$-convex algebras: a bijection preserving `ConvexAlgebra.comb`. -/
structure ConvexEquiv (R : Type v) [CommSemiring R] (A : Type u) (B : Type w)
    [ConvexAlgebra R A] [ConvexAlgebra R B] extends A ≃ B, ConvexHom R A B

/-- Underlying morphism of $R$-convex algebras of a `ConvexEquiv`. -/
add_decl_doc ConvexEquiv.toConvexHom

namespace ConvexEquiv

variable {R : Type v} [CommSemiring R] {A : Type u} {B : Type w} {C : Type*}
  [ConvexAlgebra R A] [ConvexAlgebra R B] [ConvexAlgebra R C]

/-- Equivalence coercion for `ConvexEquiv R A B`. -/
instance : EquivLike (ConvexEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {e₁ e₂ : ConvexEquiv R A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp]
theorem toEquiv_apply (e : ConvexEquiv R A B) (a : A) : e.toEquiv a = e a := rfl

@[simp]
theorem toConvexHom_apply (e : ConvexEquiv R A B) (a : A) : e.toConvexHom a = e a := rfl

@[simp]
theorem map_comb (e : ConvexEquiv R A B) (p : FinDist R A) :
    e (ConvexAlgebra.comb p) = ConvexAlgebra.comb (FinDist.map e p) := e.map_comb' p

omit [ConvexAlgebra R A] [ConvexAlgebra R B] in
/-- The identity isomorphism of an $R$-convex algebra. -/
def refl (A : Type u) [ConvexAlgebra R A] : ConvexEquiv R A A where
  toEquiv := Equiv.refl A
  map_comb' p := by simp

@[simp]
theorem refl_apply (a : A) : refl (R := R) A a = a := by rfl

/-- The inverse isomorphism of a `ConvexEquiv`. -/
def symm (e : ConvexEquiv R A B) : ConvexEquiv R B A where
  toEquiv := e.toEquiv.symm
  map_comb' q := by
    apply e.toEquiv.injective
    have hid : (fun b : B ↦ e (e.toEquiv.symm b)) = _root_.id :=
      funext e.toEquiv.apply_symm_apply
    rw [Equiv.toFun_as_coe, Equiv.apply_symm_apply]
    change _ = e (ConvexAlgebra.comb (FinDist.map e.toEquiv.symm q))
    rw [e.map_comb, FinDist.map_map]
    change ConvexAlgebra.comb q = ConvexAlgebra.comb (FinDist.map (fun b ↦ e (e.toEquiv.symm b)) q)
    rw [hid, FinDist.map_id]

@[simp]
theorem apply_symm_apply (e : ConvexEquiv R A B) (b : B) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

@[simp]
theorem symm_apply_apply (e : ConvexEquiv R A B) (a : A) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

/-- Composition of `ConvexEquiv`s. -/
def trans (e₁ : ConvexEquiv R A B) (e₂ : ConvexEquiv R B C) : ConvexEquiv R A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_comb' p := by
    change e₂ (e₁ (ConvexAlgebra.comb p)) = ConvexAlgebra.comb (FinDist.map (e₂ ∘ e₁) p)
    rw [e₁.map_comb, e₂.map_comb, FinDist.map_comp]

@[simp]
theorem trans_apply (e₁ : ConvexEquiv R A B) (e₂ : ConvexEquiv R B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := by rfl

end ConvexEquiv

namespace FinDist

section Lift

variable {R : Type v} [CommSemiring R] {X : Type u} {A : Type w} [ConvexAlgebra R A]

/-- Free-algebra extension `FinDist.lift f : ConvexHom R (FinDist R X) A`. -/
noncomputable def lift (f : X → A) : ConvexHom R (FinDist R X) A where
  toFun p := ConvexAlgebra.comb (map f p)
  map_comb' P := by
    change ConvexAlgebra.comb (map f (join P)) = _
    rw [map_join, ConvexAlgebra.comb_join, map_map]; rfl

/-- Definitional characterization of `FinDist.lift`. -/
theorem lift_def (f : X → A) :
    (lift (R := R) f : FinDist R X → A) = fun p ↦ ConvexAlgebra.comb (map f p) := by rfl

/-- Evaluation formula for `FinDist.lift`. -/
theorem lift_apply (f : X → A) (p : FinDist R X) :
    lift (R := R) f p = ConvexAlgebra.comb (map f p) := by rfl

@[simp]
theorem lift_pure (f : X → A) (x : X) : lift (R := R) f (pure x) = f x := by
  simp [lift_apply, map_pure]

/-- Action of `FinDist.lift f` on pushed-forward distributions. -/
theorem lift_map {Y : Type*} (f : Y → A) (g : X → Y) (p : FinDist R X) :
    lift (R := R) f (map g p) = lift (R := R) (f ∘ g) p := by simp [lift_apply, map_comp]

/-- Free–forgetful adjunction equivalence `(X → A) ≃ ConvexHom R (FinDist R X) A`. -/
noncomputable def liftEquiv : (X → A) ≃ ConvexHom R (FinDist R X) A where
  toFun := lift
  invFun F x := F (pure x)
  left_inv f := funext fun x ↦ lift_pure f x
  right_inv F := by
    ext p; change ConvexAlgebra.comb (map (fun x ↦ F (pure x)) p) = F p
    rw [show (fun x ↦ F (pure x)) = F ∘ pure from rfl, map_comp, ← F.map_comb]; simp

@[simp]
theorem liftEquiv_apply (f : X → A) : liftEquiv (R := R) (X := X) (A := A) f = lift f := by rfl

@[simp]
theorem liftEquiv_symm_apply (F : ConvexHom R (FinDist R X) A) (x : X) :
    (liftEquiv (R := R) (X := X) (A := A)).symm F x = F (pure x) := by rfl

end Lift

end FinDist

/-! ### Categorical Eilenberg–Moore Bridge (`CategoryTheory.Monad.Algebra`) -/

section MonadBridge

open CategoryTheory

variable {R : Type u} [CommSemiring R]

/-- Package a `ConvexAlgebra R A` (`A : Type u`) as a `(FinDist.monad R)`-algebra. -/
@[expose]
noncomputable def ConvexAlgebra.toMonadAlgebra (A : Type u) [ConvexAlgebra R A] :
    (FinDist.monad R).Algebra where
  A := A
  a := ↾(ConvexAlgebra.comb (R := R))
  unit := by
    ext1; ext1; funext a
    dsimp [FinDist.monad, FinDist.functor, Functor.id] at a ⊢
    exact ConvexAlgebra.comb_pure a
  assoc := by ext1; ext1; funext P; dsimp; exact ConvexAlgebra.comb_join P

/-- Extract a `ConvexAlgebra R M.A` from an Eilenberg–Moore algebra `M` over `FinDist.monad R`. -/
@[instance_reducible]
noncomputable def ConvexAlgebra.ofMonadAlgebra (M : (FinDist.monad R).Algebra) :
    ConvexAlgebra R M.A where
  comb := M.a
  comb_pure a := ConcreteCategory.congr_hom M.unit a
  comb_join P := ConcreteCategory.congr_hom M.assoc P

/-- Promote `f : ConvexHom R A B` (`A B : Type u`) to a morphism in `(FinDist.monad R).Algebra`. -/
noncomputable def ConvexHom.toMonadAlgebraHom {A B : Type u} [ConvexAlgebra R A] [ConvexAlgebra R B]
    (f : ConvexHom R A B) :
    ConvexAlgebra.toMonadAlgebra (R := R) A ⟶ ConvexAlgebra.toMonadAlgebra (R := R) B where
  f := ↾f
  h := by ext1; ext1; funext p; exact (f.map_comb p).symm

/-- Bijection between `ConvexHom R A B` and Eilenberg–Moore algebra morphisms. -/
noncomputable def ConvexAlgebra.homEquivMonadAlgebraHom (A B : Type u)
    [ConvexAlgebra R A] [ConvexAlgebra R B] :
    ConvexHom R A B ≃
      (ConvexAlgebra.toMonadAlgebra (R := R) A ⟶ ConvexAlgebra.toMonadAlgebra (R := R) B) where
  toFun := ConvexHom.toMonadAlgebraHom
  invFun φ :=
    { toFun := φ.f
      map_comb' p := (ConcreteCategory.congr_hom φ.h p).symm }
  left_inv _ := rfl
  right_inv φ := by ext x; rfl

/-- The free `(FinDist.monad R)`-algebra on `X` is canonically isomorphic to
`ConvexAlgebra.toMonadAlgebra (FinDist R X)`. -/
noncomputable def FinDist.freeMonadAlgebraIso (X : Type u) :
    (FinDist.monad R).free.obj X ≅ ConvexAlgebra.toMonadAlgebra (R := R) (FinDist R X) where
  hom :=
    { f := ↾_root_.id
      h := by
        ext1; ext1; funext P
        dsimp [ConvexAlgebra.toMonadAlgebra, FinDist.monad, FinDist.functor] at P ⊢
        change ConvexAlgebra.comb (FinDist.map _root_.id P) = FinDist.join P
        rw [FinDist.map_id, FinDist.comb_eq_join] }
  inv :=
    { f := ↾_root_.id
      h := by
        ext1; ext1; funext P
        dsimp [ConvexAlgebra.toMonadAlgebra, FinDist.monad, FinDist.functor] at P ⊢
        change FinDist.join (FinDist.map _root_.id P) = ConvexAlgebra.comb P
        rw [FinDist.map_id, FinDist.comb_eq_join] }
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- On `Type u`, the categorical adjunction `(FinDist.monad R).adj` agrees with `FinDist.lift`. -/
theorem FinDist.monadAdjHomEquiv (X A : Type u) [ConvexAlgebra R A] (f : X → A)
    (p : FinDist R X) :
    (((Monad.adj (FinDist.monad R)).homEquiv X
      (ConvexAlgebra.toMonadAlgebra (R := R) A)).symm (↾f)).f p = FinDist.lift f p := by
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end MonadBridge

/-! ### Subconvex Sets, Vertices, Prime Filters, and Preimage Properties -/

/-- A subconvex subset of an $R$-convex algebra `A`: closed under `ConvexAlgebra.comb`. -/
structure SubconvexSet (R : Type v) [CommSemiring R] (A : Type u) [ConvexAlgebra R A] where
  /-- Underlying carrier set. -/
  carrier : Set A
  /-- Closure under formal $R$-convex combinations supported in `carrier`. -/
  comb_mem' : ∀ p : FinDist R A, (∀ a ∈ p.support, a ∈ carrier) → ConvexAlgebra.comb p ∈ carrier

namespace FinDist

/-- Pullback of `p : FinDist R A` supported on `U : Set A` to `FinDist R U`. -/
noncomputable def comapSubtype {R : Type v} [Semiring R] {A : Type u} (U : Set A)
    (p : FinDist R A) (hp : ∀ a ∈ p.support, a ∈ U) : FinDist R U where
  toFinsupp := Finsupp.comapDomain Subtype.val p.toFinsupp Subtype.coe_injective.injOn
  sum_eq_one' := by
    have hmap : Finsupp.mapDomain Subtype.val
        (Finsupp.comapDomain Subtype.val p.toFinsupp Subtype.coe_injective.injOn) =
        p.toFinsupp :=
      Finsupp.mapDomain_comapDomain Subtype.val Subtype.coe_injective p.toFinsupp fun a ha ↦
        ⟨⟨a, hp a ha⟩, rfl⟩
    have hsum := p.sum_toFinsupp
    conv_lhs at hsum => rw [← hmap, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact hsum

@[simp]
theorem map_subtype_comapSubtype {R : Type v} [Semiring R] {A : Type u} (U : Set A)
    (p : FinDist R A) (hp : ∀ a ∈ p.support, a ∈ U) :
    map Subtype.val (comapSubtype U p hp) = p := by
  apply toFinsupp_inj.mp
  exact Finsupp.mapDomain_comapDomain Subtype.val Subtype.coe_injective p.toFinsupp fun a ha ↦
    ⟨⟨a, hp a ha⟩, rfl⟩

end FinDist

namespace SubconvexSet

variable {R : Type v} [CommSemiring R] {A : Type u} [ConvexAlgebra R A]

/-- Set-like membership coercion for `SubconvexSet R A`. -/
instance : SetLike (SubconvexSet R A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

@[ext]
theorem ext {S T : SubconvexSet R A} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

@[simp]
theorem mem_carrier {S : SubconvexSet R A} {a : A} : a ∈ S.carrier ↔ a ∈ S := Iff.rfl

/-- Closure of a `SubconvexSet` under formal $R$-convex combinations. -/
theorem comb_mem (S : SubconvexSet R A) (p : FinDist R A) (hp : ∀ a ∈ p.support, a ∈ S) :
    ConvexAlgebra.comb p ∈ S := S.comb_mem' p hp

/-- Induced $R$-convex algebra structure on a subconvex subset `S`. -/
noncomputable instance instConvexAlgebra (S : SubconvexSet R A) : ConvexAlgebra R S where
  comb p := ⟨ConvexAlgebra.comb (FinDist.map Subtype.val p), by
    refine S.comb_mem _ fun a ha ↦ ?_
    obtain ⟨x, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (FinDist.mem_support_iff.mp ha)
    exact x.2⟩
  comb_pure x := Subtype.ext <| by simp [FinDist.map_pure]
  comb_join P := Subtype.ext <| by
    dsimp
    rw [FinDist.map_join, ConvexAlgebra.comb_join, FinDist.map_map, FinDist.map_map]
    rfl

@[simp]
theorem coe_comb (S : SubconvexSet R A) (p : FinDist R S) :
    (ConvexAlgebra.comb (A := S) p : A) = ConvexAlgebra.comb (FinDist.map Subtype.val p) := rfl

/-- Canonical inclusion morphism `S.subtype : ConvexHom R S A`. -/
def subtype (S : SubconvexSet R A) : ConvexHom R S A where
  toFun := Subtype.val
  map_comb' _ := rfl

@[simp]
theorem subtype_apply (S : SubconvexSet R A) (x : S) : S.subtype x = (x : A) := by rfl

/-- `SubconvexSet.subtype` is injective. -/
theorem subtype_injective (S : SubconvexSet R A) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- Every singleton `{y}` in an $R$-convex algebra is a subconvex subset. -/
def singleton (y : A) : SubconvexSet R A where
  carrier := {y}
  comb_mem' p hp := by
    have hsingle : p = FinDist.pure y := by
      apply FinDist.toFinsupp_inj.mp; ext a
      by_cases hay : a = y
      · subst hay; rw [FinDist.toFinsupp_pure, Finsupp.single_eq_same]
        have hs := p.sum_toFinsupp
        rwa [Finsupp.sum_eq_single a (fun b hb hba ↦
          (hba (hp b (FinDist.mem_support_iff.mpr hb))).elim) (fun _ ↦ rfl)] at hs
      · have ha : a ∉ p.support := fun hmem ↦ hay (hp a hmem)
        rw [FinDist.toFinsupp_pure, Finsupp.single_eq_of_ne hay]
        exact FinDist.notMem_support_iff.mp ha
    rw [hsingle, ConvexAlgebra.comb_pure]; rfl

@[simp]
theorem mem_singleton {y a : A} : a ∈ singleton (R := R) y ↔ a = y := Iff.rfl

/-- Preimage of a subconvex subset `Z : SubconvexSet R B` along `f : ConvexHom R A B`. -/
def comap {B : Type w} [ConvexAlgebra R B] (f : ConvexHom R A B) (Z : SubconvexSet R B) :
    SubconvexSet R A where
  carrier := f ⁻¹' Z
  comb_mem' p hp := by
    change f (ConvexAlgebra.comb p) ∈ Z; rw [f.map_comb]
    refine Z.comb_mem _ fun b hb ↦ ?_; classical
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (f := f) hb)
    exact hp a ha

/-- Definitional characterization of `SubconvexSet.comap`. -/
theorem comap_def {B : Type w} [ConvexAlgebra R B] (f : ConvexHom R A B) (Z : SubconvexSet R B) :
    (Z.comap f : Set A) = f ⁻¹' (Z : Set B) := by rfl

@[simp]
theorem mem_comap {B : Type w} [ConvexAlgebra R B] (f : ConvexHom R A B)
    (Z : SubconvexSet R B) (a : A) : a ∈ Z.comap f ↔ f a ∈ Z := Iff.rfl

/-- Carrier-set equality for `SubconvexSet.comap`. -/
theorem coe_comap {B : Type w} [ConvexAlgebra R B] (f : ConvexHom R A B) (Z : SubconvexSet R B) :
    ((Z.comap f : SubconvexSet R A) : Set A) = f ⁻¹' (Z : Set B) := by rfl

end SubconvexSet

namespace ConvexAlgebra

variable (R : Type v) [CommSemiring R] {A : Type u} [ConvexAlgebra R A]

/-- An element `a : A` is a *vertex* (or *extreme point*) if `FinDist.pure a` is its unique
preimage under `ConvexAlgebra.comb`. -/
def IsVertex (a : A) : Prop :=
  ∀ p : FinDist R A, comb p = a → p = FinDist.pure a

/-- Definitional characterization of `ConvexAlgebra.IsVertex`. -/
theorem isVertex_def (a : A) :
    IsVertex R a = ∀ p : FinDist R A, comb p = a → p = FinDist.pure a := by rfl

/-- Vertex characterization by existence and uniqueness of a convex combination preimage. -/
theorem isVertex_iff_existsUnique (a : A) :
    IsVertex R a ↔ ∃! p : FinDist R A, comb p = a :=
  ⟨fun h ↦ ⟨FinDist.pure a, comb_pure a, h⟩,
   fun ⟨_, _, huniq⟩ p hp ↦ (huniq p hp).trans (huniq (FinDist.pure a) (comb_pure a)).symm⟩

/-- A subset `U : Set A` is a *prime filter* if it is closed under `comb` and any distribution
whose combination lies in `U` is supported in `U`. -/
def IsPrimeFilter (U : Set A) : Prop :=
  (∀ p : FinDist R A, (∀ a ∈ p.support, a ∈ U) → comb p ∈ U) ∧
    (∀ p : FinDist R A, comb p ∈ U → ∀ a ∈ p.support, a ∈ U)

/-- Definitional characterization of `ConvexAlgebra.IsPrimeFilter`. -/
theorem isPrimeFilter_def (U : Set A) :
    IsPrimeFilter R U =
      ((∀ p : FinDist R A, (∀ a ∈ p.support, a ∈ U) → comb p ∈ U) ∧
        (∀ p : FinDist R A, comb p ∈ U → ∀ a ∈ p.support, a ∈ U)) := by rfl

/-- Characterization of `ConvexAlgebra.IsPrimeFilter` as closure and support reflection under
`ConvexAlgebra.comb`. -/
theorem isPrimeFilter_iff (U : Set A) :
    IsPrimeFilter R U ↔
      (∀ p : FinDist R A, (∀ a ∈ p.support, a ∈ U) → comb p ∈ U) ∧
        (∀ p : FinDist R A, comb p ∈ U → ∀ a ∈ p.support, a ∈ U) := Iff.rfl

variable {R}

/-- A prime filter is closed under formal $R$-convex combinations. -/
theorem IsPrimeFilter.comb_mem {U : Set A} (hU : IsPrimeFilter R U) (p : FinDist R A)
    (hp : ∀ a ∈ p.support, a ∈ U) : comb p ∈ U := hU.1 p hp

/-- If a convex combination lies in a prime filter, every element in its support lies in it. -/
theorem IsPrimeFilter.mem_of_comb_mem {U : Set A} (hU : IsPrimeFilter R U) {p : FinDist R A}
    (hp : comb p ∈ U) {a : A} (ha : a ∈ p.support) : a ∈ U := hU.2 p hp a ha

/-- A prime filter carries a canonical `SubconvexSet`. -/
def IsPrimeFilter.toSubconvexSet {U : Set A} (hU : IsPrimeFilter R U) : SubconvexSet R A where
  carrier := U
  comb_mem' := hU.1

end ConvexAlgebra

namespace ConvexEquiv

variable {R : Type v} [CommSemiring R] {A : Type u} {B : Type w}
  [ConvexAlgebra R A] [ConvexAlgebra R B]

/-- Isomorphisms of $R$-convex algebras preserve and reflect vertices. -/
theorem isVertex_iff (e : ConvexEquiv R A B) (a : A) :
    ConvexAlgebra.IsVertex R (e a) ↔ ConvexAlgebra.IsVertex R a := by
  constructor
  · intro hea p hp
    have hq := hea (FinDist.map e p) (by rw [← e.map_comb, hp])
    have hp' := congrArg (FinDist.map e.symm) hq
    rw [← FinDist.map_comp, FinDist.map_pure, e.symm_apply_apply] at hp'
    rwa [show (e.symm ∘ e) = _root_.id from funext e.symm_apply_apply, FinDist.map_id] at hp'
  · intro ha q hq
    have hp := ha (FinDist.map e.symm q) (by rw [← e.symm.map_comb, hq, e.symm_apply_apply])
    have hq' := congrArg (FinDist.map e) hp
    rw [← FinDist.map_comp, FinDist.map_pure] at hq'
    rwa [show (e ∘ e.symm) = _root_.id from funext e.apply_symm_apply, FinDist.map_id] at hq'

end ConvexEquiv

namespace FinDist

/-- Over an integral zero-sum-free semiring, every Dirac distribution `FinDist.pure x` is a
vertex of `FinDist R X`. -/
theorem isVertex_pure {R : Type v} [CommSemiring R] [IsZeroSumFree R] [NoZeroDivisors R]
    {X : Type u} (x : X) :
    ConvexAlgebra.IsVertex R (pure x : FinDist R X) := by
  intro P hP
  have hmem : ∀ q ∈ P.support, q = pure x := by
    intro q hq; have hqne : P q ≠ 0 := mem_support_iff.mp hq
    have hvan : ∀ y, y ≠ x → q y = 0 := by
      intro y hyx
      have hjoin0 : join P y = 0 := by
        change ConvexAlgebra.comb P y = 0; rw [hP, pure_apply_of_ne hyx]
      rw [join_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree] at hjoin0
      exact (mul_eq_zero.mp (hjoin0 q hq)).resolve_left hqne
    apply toFinsupp_inj.mp; ext y
    by_cases hyx : y = x
    · subst hyx; rw [toFinsupp_pure, Finsupp.single_eq_same]
      have hs := q.sum_toFinsupp
      rwa [Finsupp.sum_eq_single y (fun z _ hzy ↦ hvan z hzy) (fun _ ↦ rfl)] at hs
    · rw [toFinsupp_pure, Finsupp.single_eq_of_ne hyx]; exact hvan y hyx
  apply toFinsupp_inj.mp; ext q
  by_cases hqx : q = pure x
  · subst hqx; rw [toFinsupp_pure, Finsupp.single_eq_same]
    have hs := P.sum_toFinsupp
    rwa [Finsupp.sum_eq_single (pure x) (fun q' hq' hne ↦
      (hne (hmem q' (mem_support_iff.mpr hq'))).elim) (fun _ ↦ rfl)] at hs
  · rw [toFinsupp_pure, Finsupp.single_eq_of_ne hqx]
    exact notMem_support_iff.mp fun hqmem ↦ hqx (hmem q hqmem)

/-- Over a nontrivial integral zero-sum-free commutative semiring, the vertices of `FinDist R X`
are precisely the Dirac distributions `FinDist.pure x`. -/
theorem isVertex_iff {R : Type v} [CommSemiring R] [IsZeroSumFree R] [NoZeroDivisors R]
    [Nontrivial R] {X : Type u} {p : FinDist R X} :
    ConvexAlgebra.IsVertex R p ↔ ∃ x, p = pure x := by
  constructor
  · intro hp
    have hP : map pure p = pure p := hp (map pure p) (join_map_pure p)
    have hmem : p ∈ (map (pure : X → FinDist R X) p).support := by
      rw [hP, support_pure]; exact Finset.mem_singleton_self p
    obtain ⟨x, hxp, _⟩ := map_apply_ne_zero_iff.mp (mem_support_iff.mp hmem)
    exact ⟨x, hxp.symm⟩
  · rintro ⟨x, rfl⟩; exact isVertex_pure x

/-- Sharpness counterexample for zero-sum-freeness: over `ℚ`, whenever `X` has at least two
distinct elements `x ≠ y`, `(FinDist ℚ X, join)` has no vertices at all. -/
theorem not_isVertex_rat {X : Type u} {x y : X} (hxy : x ≠ y) (p : FinDist ℚ X) :
    ¬ ConvexAlgebra.IsVertex ℚ p := by
  classical
  intro hvert
  let q₁ : FinDist ℚ X :=
    { toFinsupp := p.toFinsupp + Finsupp.single x (1 : ℚ) + Finsupp.single y (-1 : ℚ)
      sum_eq_one' := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          p.sum_toFinsupp, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> norm_num }
  let q₂ : FinDist ℚ X :=
    { toFinsupp := p.toFinsupp + Finsupp.single x (-1 : ℚ) + Finsupp.single y (1 : ℚ)
      sum_eq_one' := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          p.sum_toFinsupp, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> norm_num }
  have hq₁_x : q₁ x = p x + 1 := by
    change (p.toFinsupp + Finsupp.single x (1 : ℚ) + Finsupp.single y (-1 : ℚ)) x = p x + 1
    simp [hxy]
  have hq₂_x : q₂ x = p x - 1 := by
    change (p.toFinsupp + Finsupp.single x (-1 : ℚ) + Finsupp.single y (1 : ℚ)) x = p x - 1
    simp [hxy, sub_eq_add_neg]
  have hq₁_ne_p : q₁ ≠ p := fun h ↦ by
    have hx := congrArg (fun r : FinDist ℚ X ↦ r x) h
    rw [hq₁_x] at hx; linarith
  have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦ by
    have hx := congrArg (fun r : FinDist ℚ X ↦ r x) h
    rw [hq₁_x, hq₂_x] at hx; linarith
  let P : FinDist ℚ (FinDist ℚ X) :=
    { toFinsupp := Finsupp.single q₁ (1 / 2 : ℚ) + Finsupp.single q₂ (1 / 2 : ℚ)
      sum_eq_one' := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp only [Finsupp.sum_single_index]; norm_num }
  have hcomb : ConvexAlgebra.comb P = p := by
    rw [comb_eq_join]; ext z
    change (P.toFinsupp.sum fun q r ↦ r • q.toFinsupp) z = p z
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [q₁, q₂, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (1 / 2 : ℚ) *
        (p.toFinsupp z + Finsupp.single x (1 : ℚ) z + Finsupp.single y (-1 : ℚ) z) +
      (1 / 2 : ℚ) *
        (p.toFinsupp z + Finsupp.single x (-1 : ℚ) z + Finsupp.single y (1 : ℚ) z) =
      p.toFinsupp z
    simp only [Finsupp.single_neg, Finsupp.coe_neg, Pi.neg_apply]
    ring
  have hPq₁ : P q₁ = (pure p : FinDist ℚ (FinDist ℚ X)) q₁ :=
    congrArg (fun R ↦ R q₁) (hvert P hcomb)
  have hLHS : P q₁ = 1 / 2 := by
    change (Finsupp.single q₁ (1 / 2 : ℚ) + Finsupp.single q₂ (1 / 2 : ℚ)) q₁ = 1 / 2
    simp [hq₁_ne_q₂]
  rw [hLHS, pure_apply_of_ne hq₁_ne_p] at hPq₁; norm_num at hPq₁

/-- Specializing `not_isVertex_rat` to `Bool` and `pure true`. -/
theorem not_isVertex_pure_rat_bool :
    ¬ ConvexAlgebra.IsVertex ℚ (pure true : FinDist ℚ Bool) :=
  not_isVertex_rat (by decide : true ≠ false) _

/-- Sharpness counterexample for zero-sum-freeness in prime-filter preimages: over `ZMod 2`,
taking the `ZMod 2`-convex algebra structure `ν(q) = q 1` on `ZMod 2` and the convex map
`f(p) = p 1 + p 2` on `FinDist (ZMod 2) (Fin 3)`, `0 : ZMod 2` is a vertex of `ZMod 2`, yet
`f ⁻¹' {0}` is not a prime filter in `FinDist (ZMod 2) (Fin 3)`. -/
theorem exists_not_isPrimeFilter_zmodTwo :
    ∃ (inst : ConvexAlgebra (ZMod 2) (ZMod 2))
      (f : @ConvexHom (ZMod 2) _ (FinDist (ZMod 2) (Fin 3)) (ZMod 2) _ inst),
      (∀ q : FinDist (ZMod 2) (ZMod 2), @ConvexAlgebra.comb (ZMod 2) _ (ZMod 2) inst q = q 1) ∧
      (∀ p : FinDist (ZMod 2) (Fin 3), f p = p 1 + p 2) ∧
      @ConvexAlgebra.IsVertex (ZMod 2) _ (ZMod 2) inst 0 ∧
      ¬ ConvexAlgebra.IsPrimeFilter (ZMod 2) (f ⁻¹' {0}) := by
  have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 :=
    fun a ↦ by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  classical
  have hmap_eval : ∀ {X : Type} (g : X → ZMod 2) (Q : FinDist (ZMod 2) X),
      map g Q 1 = ∑ p ∈ Q.support, Q p * g p := by
    intro X g Q
    rw [map_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases hZ2 (g p) with hp | hp
    · simp [hp]
    · simp [hp]
  let inst : ConvexAlgebra (ZMod 2) (ZMod 2) :=
    { comb := fun q ↦ q 1
      comb_pure := fun a ↦ by rcases hZ2 a with rfl | rfl <;> simp
      comb_join := fun Q ↦ by
        rw [join_apply, hmap_eval (fun q : FinDist (ZMod 2) (ZMod 2) ↦ q 1) Q] }
  let f : @ConvexHom (ZMod 2) _ (FinDist (ZMod 2) (Fin 3)) (ZMod 2) _ inst :=
    { toFun := fun p ↦ p 1 + p 2
      map_comb' := fun P ↦ by
        change (join P) 1 + (join P) 2 = map (fun p : FinDist (ZMod 2) (Fin 3) ↦ p 1 + p 2) P 1
        rw [join_apply, join_apply, ← Finset.sum_add_distrib, hmap_eval]
        refine Finset.sum_congr rfl fun p _ ↦ by ring }
  refine ⟨inst, f, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro q hq
    have hmem : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hsum : q 0 + q 1 = 1 := by
      have h := sum_fintype q
      rwa [hmem, Finset.sum_pair (by decide)] at h
    have hq1 : q 1 = 0 := hq
    have hq0 : q 0 = 1 := by rw [hq1, add_zero] at hsum; exact hsum
    apply toFinsupp_inj.mp; ext a
    rcases hZ2 a with rfl | rfl
    · simp [hq0]
    · simp [hq1]
  · intro hpf
    let p0 : FinDist (ZMod 2) (Fin 3) := pure 0
    let p1 : FinDist (ZMod 2) (Fin 3) := pure 1
    let p2 : FinDist (ZMod 2) (Fin 3) := pure 2
    have h01 : p0 ≠ p1 := fun h ↦ by
      have := pure_injective h; exact absurd this (by decide)
    have h02 : p0 ≠ p2 := fun h ↦ by
      have := pure_injective h; exact absurd this (by decide)
    have h12 : p1 ≠ p2 := fun h ↦ by
      have := pure_injective h; exact absurd this (by decide)
    let Q_fun : FinDist (ZMod 2) (Fin 3) →₀ ZMod 2 :=
      Finsupp.single p0 1 + Finsupp.single p1 1 + Finsupp.single p2 1
    let Q : FinDist (ZMod 2) (FinDist (ZMod 2) (Fin 3)) :=
      { toFinsupp := Q_fun
        sum_eq_one' := by
          change Q_fun.sum (fun _ r ↦ r) = 1
          dsimp [Q_fun]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index]
          · decide
          · rfl
          · rfl
          · rfl }
    have hQp1 : Q p1 = 1 := by
      change Q_fun p1 = 1
      simp [Q_fun, h01.symm, h12]
    have hp1_supp : p1 ∈ Q.support := mem_support_iff.mpr (by rw [hQp1]; decide)
    have hcomb_mem : ConvexAlgebra.comb Q ∈ f ⁻¹' {0} := by
      change f (join Q) = 0
      have hje : ∀ i : Fin 3, join Q i = p0 i + p1 i + p2 i := by
        intro i
        change (Q_fun.sum fun p r ↦ r • p.toFinsupp) i = _
        dsimp [Q_fun]
        rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
          Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        simp [p0, p1, p2]
      change join Q 1 + join Q 2 = 0
      rw [hje 1, hje 2]
      dsimp [p0, p1, p2]
      simp only [pure_apply_self, pure_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        pure_apply_of_ne (by decide : (1 : Fin 3) ≠ 2),
        pure_apply_of_ne (by decide : (2 : Fin 3) ≠ 0),
        pure_apply_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      decide
    have hp1_mem : p1 ∈ f ⁻¹' {0} := hpf.mem_of_comb_mem hcomb_mem hp1_supp
    have hf1 : f p1 = 0 := hp1_mem
    change p1 1 + p1 2 = 0 at hf1
    simp [p1] at hf1

end FinDist

/-! ### Fibers over Vertices and Prime Filters -/

namespace ConvexHom

variable {R : Type v} [CommSemiring R] {A : Type u} {B : Type w}
  [ConvexAlgebra R A] [ConvexAlgebra R B]

/-- The fiber `f ⁻¹' {y}` of `f : ConvexHom R A B` over `y : B` as a `SubconvexSet R A`. -/
def fiber (f : ConvexHom R A B) (y : B) : SubconvexSet R A :=
  (SubconvexSet.singleton y).comap f

/-- Definitional characterization of `ConvexHom.fiber`. -/
theorem fiber_def (f : ConvexHom R A B) (y : B) :
    f.fiber y = (SubconvexSet.singleton y).comap f := by rfl

@[simp, grind =]
theorem mem_fiber (f : ConvexHom R A B) (y : B) (a : A) :
    a ∈ f.fiber y ↔ f a = y := Iff.rfl

/-- Carrier-set equality for `ConvexHom.fiber`. -/
theorem coe_fiber (f : ConvexHom R A B) (y : B) :
    ((f.fiber y : SubconvexSet R A) : Set A) = f ⁻¹' {y} := by rfl

/-- If `R` is zero-sum-free and `y : B` is a vertex, then `f ⁻¹' {y}` is a prime filter of `A`. -/
theorem isPrimeFilter_preimage_singleton [IsZeroSumFree R] (f : ConvexHom R A B) {y : B}
    (hy : ConvexAlgebra.IsVertex R y) : ConvexAlgebra.IsPrimeFilter R (f ⁻¹' {y}) := by
  refine ⟨fun p hp ↦ (f.fiber y).comb_mem p hp, fun p hp a ha ↦ ?_⟩
  have hcomb : ConvexAlgebra.comb (FinDist.map f p) = y := by rw [← f.map_comb]; exact hp
  have hmap : FinDist.map f p = FinDist.pure y := hy (FinDist.map f p) hcomb
  by_contra hne
  have hzero : FinDist.map f p (f a) = 0 := by rw [hmap, FinDist.pure_apply_of_ne hne]
  exact (FinDist.map_apply_ne_zero_iff.mpr ⟨a, rfl, FinDist.mem_support_iff.mp ha⟩) hzero

/-- If `R` is zero-sum-free and `y : B` is a vertex, every vertex of `f.fiber y` is a vertex
of `A`. -/
theorem isVertex_of_mem_fiber [IsZeroSumFree R] (f : ConvexHom R A B) {y : B}
    (hy : ConvexAlgebra.IsVertex R y) {x : f.fiber y} (hx : ConvexAlgebra.IsVertex R x) :
    ConvexAlgebra.IsVertex R (x : A) := by
  intro p hp
  have hpf := f.isPrimeFilter_preimage_singleton hy
  have hcomb_mem : ConvexAlgebra.comb p ∈ f ⁻¹' {y} := by rw [hp]; exact x.2
  have hsupp : ∀ a ∈ p.support, a ∈ f.fiber y := fun a ha ↦ hpf.mem_of_comb_mem hcomb_mem ha
  let q : FinDist R (f.fiber y) := FinDist.comapSubtype (f.fiber y) p hsupp
  have hmap_q : FinDist.map Subtype.val q = p := FinDist.map_subtype_comapSubtype _ p hsupp
  have hcomb_q : ConvexAlgebra.comb q = x := by
    apply Subtype.coe_injective; simpa [SubconvexSet.coe_comb, hmap_q] using hp
  calc p = FinDist.map Subtype.val q := hmap_q.symm
    _ = FinDist.map Subtype.val (FinDist.pure x) := by rw [hx q hcomb_q]
    _ = FinDist.pure (x : A) := FinDist.map_pure Subtype.val x

end ConvexHom

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive witness over `BoolSemifield`: `FinDist.pure true` is a vertex and its fiber under
`FinDist.lift` is a prime filter. -/
theorem boolSemifield_pure_vertex_and_fiber_primeFilter :
    ConvexAlgebra.IsVertex _root_.BoolSemifield
      (FinDist.pure true : FinDist _root_.BoolSemifield Bool) ∧
      ConvexAlgebra.IsPrimeFilter _root_.BoolSemifield
        ((FinDist.lift (R := _root_.BoolSemifield)
          (fun b : Bool ↦ FinDist.pure (R := _root_.BoolSemifield) b)) ⁻¹'
            {FinDist.pure true}) := by
  have hv : ConvexAlgebra.IsVertex _root_.BoolSemifield
      (FinDist.pure true : FinDist _root_.BoolSemifield Bool) := FinDist.isVertex_pure true
  exact ⟨hv, (FinDist.lift (R := _root_.BoolSemifield)
    (fun b : Bool ↦ FinDist.pure (R := _root_.BoolSemifield) b)).isPrimeFilter_preimage_singleton
    hv⟩

/-- Positive witness over `ℝ≥0`: `changeScalar NNReal.toBoolSemifield` sends `pure 0` to a
vertex of `FinDist BoolSemifield (Fin 2)`. -/
theorem nnreal_changeScalar_toBoolSemifield_pure_isVertex :
    ConvexAlgebra.IsVertex _root_.BoolSemifield
      (FinDist.changeScalar NNReal.toBoolSemifield (FinDist.pure (0 : Fin 2))) := by
  rw [FinDist.changeScalar_pure]; exact FinDist.isVertex_pure (0 : Fin 2)

end NonVacuity

end PaperLib

