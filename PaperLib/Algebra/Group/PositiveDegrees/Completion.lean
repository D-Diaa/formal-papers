/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.Algebra.Group.PositiveDegrees.Filtration
public import TauCeti.Algebra.PositiveDegrees.Ray.Basic

import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
# Inverse-Limit Graded Completions, Ray Series, and Completed Convolution Algebras

This module constructs the inverse-limit completion of a nonnegatively graded module over
`TauCeti.PositiveDegrees`, establishes its linear isomorphism with unrestricted formal homogeneous
series over `d.monoid`, proves intertwining of inverse-limit transport with finite-fiber series
pushforward and ray-grouped series decomposition over free integer modules, and develops completed
commutative graded algebras with finite antidiagonal convolution and order-zero unit lifting. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.PositiveDegrees.truncationLimitSubmodule`,
  `PaperLib.PositiveDegrees.toTruncationLimit`,
  `PaperLib.PositiveDegrees.truncationLimitLinearEquiv`: the inverse-limit completion of a graded
  module, the canonical completion map, and the linear equivalence with formal series
  `∀ n : d.monoid, ℒ n`.
- `PaperLib.PositiveDegreeMap.mapTruncationLimit`,
  `PaperLib.PositiveDegreeMap.pushforwardSeries`: functorial completion maps along morphisms of
  positive degree structures and finite-fiber series pushforward.
- `PaperLib.PositiveDegrees.raySeriesLinearEquiv`: grouping of positively graded formal series along
  supported primitive rays over free `ℤ`-modules.
- `PaperLib.PositiveDegrees.gradedIdeal`,
  `PaperLib.PositiveDegrees.truncationLimitSubalgebra`,
  `PaperLib.PositiveDegrees.toTruncationLimitAlg`,
  `PaperLib.PositiveDegrees.truncationLimitSubalgebraLinearEquiv`,
  `PaperLib.PositiveDegrees.completedAlgebraLinearEquiv`: homogeneous degree ideals, the completed
  graded algebra, the canonical algebra completion map, and linear equivalence with formal series.

## Main results

- `PaperLib.PositiveDegrees.toTruncationLimit_injective`,
  `PaperLib.PositiveDegrees.truncationLimitLinearEquiv_apply`,
  `PaperLib.PositiveDegrees.coe_truncationLimitLinearEquiv_symm_apply`,
  `PaperLib.PositiveDegrees.truncationLimitLinearEquiv_toTruncationLimit`: injectivity of the
  canonical completion map, cutoff evaluation, and decomposition on embedded elements.
- `PaperLib.PositiveDegreeMap.mapTruncationLimit_toTruncationLimit`,
  `PaperLib.PositiveDegreeMap.mapTruncationLimit_id`,
  `PaperLib.PositiveDegreeMap.mapTruncationLimit_comp`,
  `PaperLib.PositiveDegreeMap.finite_fiber`,
  `PaperLib.PositiveDegreeMap.truncationLimitLinearEquiv_mapTruncationLimit`: functoriality of
  inverse-limit maps, finiteness of fibers, and intertwining with finite-fiber series pushforward.
- `PaperLib.PositiveDegrees.raySeriesLinearEquiv_apply`,
  `PaperLib.PositiveDegrees.raySeriesLinearEquiv_symm_apply_zero`,
  `PaperLib.PositiveDegrees.raySeriesLinearEquiv_symm_apply_of_mem_rayDegrees`,
  `PaperLib.PositiveDegrees.raySeriesLinearEquiv_symm_apply_rayDegrees`: evaluation and inversion
  laws for ray-grouped formal series.
- `PaperLib.PositiveDegrees.mul_mem_degreeSubmodule`,
  `PaperLib.PositiveDegrees.mul_mem_degreeSubmodule_left`,
  `PaperLib.PositiveDegrees.iInf_gradedIdeal_eq_bot`,
  `PaperLib.PositiveDegrees.gradedIdeal_mul_le`,
  `PaperLib.PositiveDegrees.pow_gradedIdeal_zero_le`,
  `PaperLib.PositiveDegrees.toTruncationLimitAlg_injective`,
  `PaperLib.PositiveDegrees.completedAlgebraLinearEquiv_mul`,
  `PaperLib.PositiveDegrees.isUnit_truncationLimitSubalgebra_iff`: ideal filtration properties,
  injectivity of the canonical algebra completion map, finite antidiagonal convolution of formal
  series, and the order-zero invertibility criterion.

## References

* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*][nastasescu_vanoystaeyen_2004]
  (2004), Lecture Notes in Mathematics 1836, Springer-Verlag, Berlin, doi:10.1007/b94904.
* [N. Bourbaki, *Algebra I. Chapters 1--3*][bourbaki1989] (1998), Elements of Mathematics,
  Springer-Verlag, Berlin, ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer-Verlag, New York, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, MA, zbMATH 0175.03601.

## Tags

positive degrees, graded completion, inverse limit, formal series, ray decomposition, convolution
-/

public section

namespace PaperLib

open TauCeti (IsPositiveGrading PositiveDegreeMap PositiveDegrees SupportedRay)

/-! ### Truncation inverse limit, formal series, fiber pushforward, and rays -/

namespace PositiveDegrees

section TruncationLimit

variable {N R M : Type*} [AddCommMonoid N] [Ring R] [AddCommGroup M] [Module R M]
  (d : PositiveDegrees N) (ℒ : N → Submodule R M)

/-- The inverse limit of the finite-cutoff quotients `M ⧸ d.degreeSubmodule ℒ k`, realized as the
`R`-submodule of coherent threads under `Submodule.factor`. -/
def truncationLimitSubmodule : Submodule R (∀ k : ℕ, M ⧸ d.degreeSubmodule ℒ k) where
  carrier := {s | ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
    Submodule.factor (d.degreeSubmodule_antitone ℒ h) (s l) = s k}
  zero_mem' _ _ h := map_zero (Submodule.factor (d.degreeSubmodule_antitone ℒ h))
  add_mem' hs ht _ _ h := by rw [Pi.add_apply, Pi.add_apply, map_add, hs h, ht h]
  smul_mem' r _ hs _ _ h := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hs h]

/-- Carrier equation for `truncationLimitSubmodule`. -/
theorem truncationLimitSubmodule_def :
    (truncationLimitSubmodule d ℒ : Set (∀ k : ℕ, M ⧸ d.degreeSubmodule ℒ k)) =
      {s | ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
        Submodule.factor (d.degreeSubmodule_antitone ℒ h) (s l) = s k} := by
  rfl

/-- Membership criterion for `truncationLimitSubmodule` as coherence under `Submodule.factor`. -/
@[grind =]
theorem mem_truncationLimitSubmodule_iff {s : ∀ k : ℕ, M ⧸ d.degreeSubmodule ℒ k} :
    s ∈ truncationLimitSubmodule d ℒ ↔
      ∀ ⦃k l : ℕ⦄ (h : k ≤ l), Submodule.factor (d.degreeSubmodule_antitone ℒ h) (s l) = s k := by
  rfl

/-- The canonical `R`-linear completion map sending `x : M` to the thread of its quotient classes
modulo `d.degreeSubmodule ℒ k`. -/
def toTruncationLimit : M →ₗ[R] truncationLimitSubmodule d ℒ :=
  (LinearMap.pi fun k : ℕ ↦ (d.degreeSubmodule ℒ k).mkQ).codRestrict
    (truncationLimitSubmodule d ℒ)
    fun _ ↦ (mem_truncationLimitSubmodule_iff d ℒ).mpr fun _ _ _ ↦ rfl

/-- Unfolding equation for `toTruncationLimit`. -/
theorem toTruncationLimit_def :
    toTruncationLimit d ℒ =
      (LinearMap.pi fun k : ℕ ↦ (d.degreeSubmodule ℒ k).mkQ).codRestrict
        (truncationLimitSubmodule d ℒ)
        fun _ ↦ (mem_truncationLimitSubmodule_iff d ℒ).mpr fun _ _ _ ↦ rfl := by
  rfl

/-- At each cutoff order `k`, `toTruncationLimit d ℒ x` evaluates to `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem coe_toTruncationLimit_apply (x : M) (k : ℕ) :
    (toTruncationLimit d ℒ x : ∀ k : ℕ, M ⧸ d.degreeSubmodule ℒ k) k =
      Submodule.Quotient.mk x := by
  rfl

/-- On any internally `N`-graded module, the canonical map to the truncation inverse limit is
injective. -/
theorem toTruncationLimit_injective [DecidableEq N] [DirectSum.Decomposition ℒ] :
    Function.Injective (toTruncationLimit d ℒ) := fun _ _ hxy ↦
  eq_of_forall_sub_mem_degreeSubmodule d ℒ fun k ↦
    (Submodule.Quotient.eq (d.degreeSubmodule ℒ k)).mp (congrFun (congrArg Subtype.val hxy) k)

end TruncationLimit

section TruncationLimitEquiv

variable {N R M : Type*} [AddCommMonoid N] [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R M)
  [DirectSum.Decomposition ℒ] [IsNonnegGrading d ℒ]

/-- The canonical `R`-linear equivalence between the truncation inverse limit
`truncationLimitSubmodule d ℒ` and the product `∀ n : d.monoid, ℒ n` of formal homogeneous
series supported on `d.monoid`. -/
noncomputable def truncationLimitLinearEquiv :
    truncationLimitSubmodule d ℒ ≃ₗ[R] ∀ n : d.monoid, ℒ n where
  toFun s n :=
    truncatedModuleEquivPi d ℒ (d.degree n.1).toNat (s.1 (d.degree n.1).toNat)
      ⟨n.1, d.mem_cutoff.mpr ⟨n.2, Int.self_le_toNat _⟩⟩
  map_add' _ _ := funext fun n ↦ congrFun
    (LinearMap.map_add (truncatedModuleEquivPi d ℒ (d.degree n.1).toNat).toLinearMap _ _) _
  map_smul' r _ := funext fun n ↦ congrFun
    (LinearMap.map_smul (truncatedModuleEquivPi d ℒ (d.degree n.1).toNat).toLinearMap r _) _
  invFun y :=
    ⟨fun k ↦ (truncatedModuleEquivPi d ℒ k).symm
      (fun n : d.cutoff k ↦ y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩),
     fun k _ h ↦ (truncatedModuleEquivPi d ℒ k).injective <| funext fun _ ↦ by
      rw [truncatedModuleEquivPi_factor d ℒ h, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]⟩
  left_inv s := Subtype.ext <| funext fun k ↦ (truncatedModuleEquivPi d ℒ k).injective <|
    funext fun m ↦ by
      rw [LinearEquiv.apply_symm_apply]
      have hm : (d.degree m.1).toNat ≤ k := Int.toNat_le.mpr (d.mem_cutoff.mp m.2).2
      have hfac := truncatedModuleEquivPi_factor d ℒ hm (s.1 k)
        ⟨m.1, d.mem_cutoff.mpr ⟨(d.mem_cutoff.mp m.2).1, Int.self_le_toNat _⟩⟩
      rwa [s.2 hm] at hfac
  right_inv y := funext fun n ↦ congrFun
    (LinearEquiv.apply_symm_apply (truncatedModuleEquivPi d ℒ (d.degree n.1).toNat)
      (fun m ↦ y ⟨m.1, (d.mem_cutoff.mp m.2).1⟩))
    ⟨n.1, d.mem_cutoff.mpr ⟨n.2, Int.self_le_toNat _⟩⟩

/-- Evaluating `truncationLimitLinearEquiv` at `n : d.monoid` agrees with homogeneous cutoff
projection at any cutoff order `k` bounding `d.degree n`. -/
theorem truncationLimitLinearEquiv_apply (s : truncationLimitSubmodule d ℒ) (n : d.monoid)
    (k : ℕ) (hk : d.degree n.1 ≤ k) :
    truncationLimitLinearEquiv d ℒ s n =
      truncatedModuleEquivPi d ℒ k (s.1 k) ⟨n.1, d.mem_cutoff.mpr ⟨n.2, hk⟩⟩ := by
  have hm : (d.degree n.1).toNat ≤ k := Int.toNat_le.mpr hk
  have hfac := truncatedModuleEquivPi_factor d ℒ hm (s.1 k)
    ⟨n.1, d.mem_cutoff.mpr ⟨n.2, Int.self_le_toNat _⟩⟩
  rwa [s.2 hm] at hfac

/-- Evaluating `truncationLimitLinearEquiv.symm` at cutoff order `k` sums the quotient classes of
the series terms in `d.cutoff k`. -/
@[simp, grind =]
theorem coe_truncationLimitLinearEquiv_symm_apply (y : ∀ n : d.monoid, ℒ n) (k : ℕ) :
    ((truncationLimitLinearEquiv d ℒ).symm y : ∀ k : ℕ, M ⧸ d.degreeSubmodule ℒ k) k =
      ∑ n : d.cutoff k, Submodule.Quotient.mk (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : M) :=
  truncatedModuleEquivPi_symm_apply d ℒ k _

/-- Under `truncationLimitLinearEquiv`, the image of an element `x : M` in the completion is the
family of its homogeneous components on `d.monoid`. -/
@[simp, grind =]
theorem truncationLimitLinearEquiv_toTruncationLimit (x : M) :
    truncationLimitLinearEquiv d ℒ (toTruncationLimit d ℒ x) =
      fun (n : d.monoid) ↦ DirectSum.decompose ℒ x n.1 :=
  funext fun n ↦ by
    rw [truncationLimitLinearEquiv_apply d ℒ _ n (d.degree n.1).toNat (Int.self_le_toNat _),
      coe_toTruncationLimit_apply, truncatedModuleEquivPi_mkQ]

end TruncationLimitEquiv

end PositiveDegrees

namespace PositiveDegreeMap

section MapTruncationLimit

variable {N N' N'' R M M' M'' : Type*}
  [AddCommMonoid N] [AddCommMonoid N'] [AddCommMonoid N'']
  [Ring R] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R M'] [Module R M'']
  {d : PositiveDegrees N} {e : PositiveDegrees N'} {g : PositiveDegrees N''}

/-- The induced `R`-linear map on truncation inverse limits along a positive degree map `T` and a
homogeneous linear map `f`. -/
def mapTruncationLimit (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) :
    PositiveDegrees.truncationLimitSubmodule d ℒ →ₗ[R]
      PositiveDegrees.truncationLimitSubmodule e ℳ where
  toFun s :=
    ⟨fun k ↦ mapTruncation T f hf k (s.1 (T.modulus k)),
     fun _ _ h ↦ by rw [factor_mapTruncation T f hf h, s.2 (T.monotone_modulus h)]⟩
  map_add' s t := Subtype.ext <| funext fun k ↦
    LinearMap.map_add (mapTruncation T f hf k) (s.1 (T.modulus k)) (t.1 (T.modulus k))
  map_smul' r s := Subtype.ext <| funext fun k ↦
    LinearMap.map_smul (mapTruncation T f hf k) r (s.1 (T.modulus k))

/-- Unfolding equation for `mapTruncationLimit`. -/
theorem mapTruncationLimit_def (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (s : PositiveDegrees.truncationLimitSubmodule d ℒ) :
    (mapTruncationLimit T f hf s : ∀ k : ℕ, M' ⧸ e.degreeSubmodule ℳ k) =
      fun k ↦ mapTruncation T f hf k (s.1 (T.modulus k)) := by
  rfl

/-- At cutoff order `k`, `mapTruncationLimit T f hf s` evaluates via `mapTruncation T f hf k` on
the `T.modulus k` component of `s`. -/
@[simp, grind =]
theorem coe_mapTruncationLimit_apply (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (s : PositiveDegrees.truncationLimitSubmodule d ℒ) (k : ℕ) :
    (mapTruncationLimit T f hf s : ∀ k : ℕ, M' ⧸ e.degreeSubmodule ℳ k) k =
      mapTruncation T f hf k (s.1 (T.modulus k)) := by
  rfl

/-- `mapTruncationLimit` intertwines the canonical completion maps `toTruncationLimit`. -/
@[simp]
theorem mapTruncationLimit_toTruncationLimit (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) (x : M) :
    mapTruncationLimit T f hf (PositiveDegrees.toTruncationLimit d ℒ x) =
      PositiveDegrees.toTruncationLimit e ℳ (f x) :=
  Subtype.ext <| funext fun _ ↦ by simp

/-- Identity functoriality of `mapTruncationLimit`. -/
@[simp]
theorem mapTruncationLimit_id (d : PositiveDegrees N) (ℒ : N → Submodule R M)
    [IsNonnegGrading d ℒ] :
    mapTruncationLimit (TauCeti.PositiveDegreeMap.id d) (ℳ := ℒ) (LinearMap.id : M →ₗ[R] M)
      (fun _ _ hx ↦ by rwa [TauCeti.PositiveDegreeMap.id_apply]) =
      (LinearMap.id :
        PositiveDegrees.truncationLimitSubmodule d ℒ →ₗ[R]
          PositiveDegrees.truncationLimitSubmodule d ℒ) :=
  LinearMap.ext fun s ↦ Subtype.ext <| funext fun k ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (s.1 k)
    change (mapTruncation (TauCeti.PositiveDegreeMap.id d) (ℳ := ℒ)
      (LinearMap.id : M →ₗ[R] M) _ k) (s.1 ((TauCeti.PositiveDegreeMap.id d).modulus k)) = s.1 k
    have hsk : s.1 ((TauCeti.PositiveDegreeMap.id d).modulus k) = Submodule.Quotient.mk x := by
      rw [TauCeti.PositiveDegreeMap.id_modulus, hx]
    rw [hsk, mapTruncation_mkQ, LinearMap.id_apply, hx]

/-- Composition functoriality of `mapTruncationLimit`. -/
theorem mapTruncationLimit_comp (U : PositiveDegreeMap e g) (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} {𝒩 : N'' → Submodule R M''}
    [IsNonnegGrading d ℒ] [IsNonnegGrading e ℳ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (f' : M' →ₗ[R] M'') (hf' : ∀ m y, y ∈ ℳ m → f' y ∈ 𝒩 (U m)) :
    mapTruncationLimit (U.comp T) (ℳ := 𝒩) (f'.comp f)
      (fun n x hx ↦ by
        rw [TauCeti.PositiveDegreeMap.comp_apply]
        exact hf' (T n) (f x) (hf n x hx)) =
      (mapTruncationLimit U f' hf').comp (mapTruncationLimit T f hf) :=
  LinearMap.ext fun s ↦ Subtype.ext <| funext fun k ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (s.1 (T.modulus (U.modulus k)))
    change (mapTruncation (U.comp T) (ℳ := 𝒩) (f'.comp f) _ k) (s.1 ((U.comp T).modulus k)) =
      (mapTruncation U f' hf' k) ((mapTruncation T f hf (U.modulus k))
        (s.1 (T.modulus (U.modulus k))))
    have hsk : s.1 ((U.comp T).modulus k) = Submodule.Quotient.mk x := by
      rw [TauCeti.PositiveDegreeMap.comp_modulus, hx]
    rw [hsk, ← hx, mapTruncation_mkQ, mapTruncation_mkQ, mapTruncation_mkQ, LinearMap.comp_apply]

end MapTruncationLimit

section PushforwardSeries

variable {N N' R M M' : Type*} [AddCommMonoid N] [AddCommMonoid N']
  {d : PositiveDegrees N} {e : PositiveDegrees N'}

/-- Every fiber of a positive degree map `T` over an ambient target element `m` inside `d.monoid`
is finite. -/
theorem finite_fiber (T : PositiveDegreeMap d e) (m : N') :
    Set.Finite {n : d.monoid | T n.1 = m} := by
  refine (d.finite_cutoff (T.modulus (e.degree m).toNat)).of_injOn
    (f := fun n : d.monoid ↦ n.1) (fun n hn ↦ ?_) (fun _ _ _ _ hab ↦ Subtype.ext hab)
  exact d.mem_cutoff.mpr ⟨n.2, T.degree_le (e.degree m).toNat n.2 (hn ▸ Int.self_le_toNat _)⟩

variable [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-- Finite-fiber pushforward of formal homogeneous series `(∀ n : d.monoid, ℒ n) →ₗ[R]
(∀ m : e.monoid, ℳ m)` along a positive degree map `T` and homogeneous linear map `f`. -/
noncomputable def pushforwardSeries (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'}
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) :
    (∀ n : d.monoid, ℒ n) →ₗ[R] (∀ m : e.monoid, ℳ m) where
  toFun y m :=
    ⟨∑ n ∈ (finite_fiber T m.1).toFinset, f (y n : M),
     Submodule.sum_mem (ℳ m.1) fun n hn ↦
      ((Set.Finite.mem_toFinset _).mp hn) ▸ hf n.1 (y n : M) (y n).2⟩
  map_add' _ _ := by ext m : 2; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext m : 2; simp [Finset.smul_sum]

/-- The `m`-component of `pushforwardSeries T f hf y` sums `f (y n)` over the finite fiber of `T`
above `m.1` in `d.monoid`. -/
@[simp, grind =]
theorem coe_pushforwardSeries_apply (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'}
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (y : ∀ n : d.monoid, ℒ n) (m : e.monoid) :
    (pushforwardSeries T f hf y m : M') =
      ∑ n ∈ (finite_fiber T m.1).toFinset, f (y n : M) := by
  rfl

end PushforwardSeries

section Intertwining

variable {N N' R M M' : Type*} [AddCommMonoid N] [AddCommMonoid N']
  [Ring R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
  [DecidableEq N] [DecidableEq N']
  {d : PositiveDegrees N} {e : PositiveDegrees N'}

/-- Under `truncationLimitLinearEquiv`, the inverse-limit map `mapTruncationLimit` corresponds
exactly to finite-fiber summation `pushforwardSeries`. -/
theorem truncationLimitLinearEquiv_mapTruncationLimit (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℳ]
    [IsNonnegGrading d ℒ] [IsNonnegGrading e ℳ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (s : PositiveDegrees.truncationLimitSubmodule d ℒ) :
    PositiveDegrees.truncationLimitLinearEquiv e ℳ (mapTruncationLimit T f hf s) =
      pushforwardSeries T f hf (PositiveDegrees.truncationLimitLinearEquiv d ℒ s) := by
  funext m
  apply Subtype.ext
  let k : ℕ := (e.degree m.1).toNat
  have hmk : e.degree m.1 ≤ k := Int.self_le_toNat _
  rw [PositiveDegrees.truncationLimitLinearEquiv_apply e ℳ _ m k hmk, coe_pushforwardSeries_apply]
  let y := PositiveDegrees.truncationLimitLinearEquiv d ℒ s
  have hs_mod : s.1 (T.modulus k) =
      Submodule.Quotient.mk (∑ n : d.cutoff (T.modulus k),
        (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : M)) := by
    conv_lhs => rw [← (PositiveDegrees.truncationLimitLinearEquiv d ℒ).symm_apply_apply s]
    rw [PositiveDegrees.coe_truncationLimitLinearEquiv_symm_apply d ℒ y (T.modulus k)]
    simpa only [Submodule.mkQ_apply] using
      (map_sum (d.degreeSubmodule ℒ (T.modulus k)).mkQ
        (fun n : d.cutoff (T.modulus k) ↦ (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : M))
        Finset.univ).symm
  rw [coe_mapTruncationLimit_apply, hs_mod, mapTruncation_mkQ,
    PositiveDegrees.truncatedModuleEquivPi_mkQ e ℳ k,
    map_sum f, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  have hterm : ∀ n : d.cutoff (T.modulus k),
      (DirectSum.decompose ℳ (f (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : M)) m.1 : M') =
        if T n.1 = m.1 then f (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : M) else 0 := fun n ↦ by
    have hmem := hf n.1 _ (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩).2
    split_ifs with hT
    · exact DirectSum.decompose_of_mem_same ℳ (hT ▸ hmem)
    · exact DirectSum.decompose_of_mem_ne ℳ hmem hT
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (n : d.cutoff (T.modulus k)) _ ↦ ⟨n.1, (d.mem_cutoff.mp n.2).1⟩)
    (fun n hn ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hn).2)
    (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun q : d.monoid ↦ q.1) hab)) ?_ (fun _ _ ↦ rfl)
  intro u hu
  have hTu : T u.1 = m.1 := (Set.Finite.mem_toFinset _).mp hu
  exact ⟨⟨u.1, d.mem_cutoff.mpr ⟨u.2, T.degree_le k u.2 (hTu ▸ hmk)⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTu⟩, Subtype.ext rfl⟩

end Intertwining

end PositiveDegreeMap

namespace PositiveDegrees

section RaySeries

variable {N R M : Type*} [AddCommGroup N] [Module.Free ℤ N]
  [Semiring R] [AddCommMonoid M] [Module R M]
  (d : PositiveDegrees N) (ℒ : N → Submodule R M) [IsPositiveGrading d ℒ]

/-- For a positively graded family over a free `ℤ`-module `N`, formal series indexed by `d.monoid`
decompose canonically into series grouped along supported primitive rays `w : SupportedRay d` and
their actual ray degrees `w.rayDegrees`. -/
noncomputable def raySeriesLinearEquiv :
    (∀ n : d.monoid, ℒ n) ≃ₗ[R] ∀ w : SupportedRay d, ∀ n : w.rayDegrees, ℒ n.1 where
  toFun y w n := y ⟨n.1, (SupportedRay.mem_rayDegrees.mp n.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z n := by
    classical
    exact if hn : n.1 = 0 then 0
      else z (d.exists_supportedRay n.2 hn).choose
        ⟨n.1, (d.exists_supportedRay n.2 hn).choose_spec⟩
  left_inv y := by
    classical
    funext n
    dsimp only
    split_ifs with hn
    · have hbot : ℒ n.1 = ⊥ := hn ▸ IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) 0 (Or.inr rfl)
      exact Subtype.ext ((Submodule.mem_bot R).mp (hbot ▸ (y n).2)).symm
    · rfl
  right_inv z := by
    classical
    let _ : HasUniqueDiv N := .of_isTorsionFree ℤ N
    funext w n
    have hn0 : n.1 ≠ 0 := SupportedRay.ne_zero_of_mem_rayDegrees n.2
    have hex := d.exists_supportedRay (SupportedRay.mem_rayDegrees.mp n.2).1 hn0
    have happ : ∀ (v : SupportedRay d) (hv : n.1 ∈ v.rayDegrees),
        v = w → z v ⟨n.1, hv⟩ = z w n := by rintro v hv rfl; rfl
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hn0)]
    exact happ hex.choose hex.choose_spec (SupportedRay.eq_of_mem_rayDegrees hex.choose_spec n.2)

/-- Evaluating `raySeriesLinearEquiv` at a supported ray `w` and ray degree `n` restricts the
series to `n`. -/
@[simp, grind =]
theorem raySeriesLinearEquiv_apply (y : ∀ n : d.monoid, ℒ n) (w : SupportedRay d)
    (n : w.rayDegrees) :
    raySeriesLinearEquiv d ℒ y w n = y ⟨n.1, (SupportedRay.mem_rayDegrees.mp n.2).1⟩ := by
  rfl

/-- Evaluating `raySeriesLinearEquiv.symm` at degree `0` yields `0` in a positively graded
module. -/
@[simp, grind =]
theorem raySeriesLinearEquiv_symm_apply_zero
    (z : ∀ w : SupportedRay d, ∀ n : w.rayDegrees, ℒ n.1) :
    (raySeriesLinearEquiv d ℒ).symm z ⟨0, d.monoid.zero_mem⟩ = 0 := by
  have hbot : ℒ 0 = ⊥ := IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) 0 (Or.inr rfl)
  exact Subtype.ext <| (Submodule.mem_bot R).mp
    (hbot ▸ ((raySeriesLinearEquiv d ℒ).symm z ⟨0, d.monoid.zero_mem⟩).2)

/-- Evaluating `raySeriesLinearEquiv.symm` at an allowed degree lying on a supported primitive ray
`w` recovers the `w`-component at that ray degree. -/
theorem raySeriesLinearEquiv_symm_apply_of_mem_rayDegrees
    (z : ∀ w : SupportedRay d, ∀ n : w.rayDegrees, ℒ n.1)
    (w : SupportedRay d) {n : N} (hn : n ∈ w.rayDegrees) :
    (raySeriesLinearEquiv d ℒ).symm z ⟨n, (SupportedRay.mem_rayDegrees.mp hn).1⟩ =
      z w ⟨n, hn⟩ := by
  rw [← raySeriesLinearEquiv_apply d ℒ ((raySeriesLinearEquiv d ℒ).symm z) w ⟨n, hn⟩,
    LinearEquiv.apply_symm_apply]

/-- Evaluating `raySeriesLinearEquiv.symm` on an element `n : w.rayDegrees` recovers `z w n`. -/
@[simp, grind =]
theorem raySeriesLinearEquiv_symm_apply_rayDegrees
    (z : ∀ w : SupportedRay d, ∀ n : w.rayDegrees, ℒ n.1)
    (w : SupportedRay d) (n : w.rayDegrees) :
    (raySeriesLinearEquiv d ℒ).symm z ⟨n.1, (SupportedRay.mem_rayDegrees.mp n.2).1⟩ =
      z w n :=
  raySeriesLinearEquiv_symm_apply_of_mem_rayDegrees d ℒ z w n.2

end RaySeries

/-! ### Completed commutative graded algebras, convolution, and unit lifting -/

section GradedMulFiltration

variable {N R A : Type*} [AddCommMonoid N] [CommSemiring R] [Semiring A] [Algebra R A]
  (d : PositiveDegrees N) (𝒜 : N → Submodule R A)

/-- Multiplying elements in `d.degreeSubmodule 𝒜 k` and `d.degreeSubmodule 𝒜 l` lands in
`d.degreeSubmodule 𝒜 (k + l + 1)`. -/
theorem mul_mem_degreeSubmodule [SetLike.GradedMul 𝒜] {k l : ℕ} {x y : A}
    (hx : x ∈ d.degreeSubmodule 𝒜 k) (hy : y ∈ d.degreeSubmodule 𝒜 l) :
    x * y ∈ d.degreeSubmodule 𝒜 (k + l + 1) := by
  rw [TauCeti.PositiveDegrees.degreeSubmodule_def] at hx hy
  refine Submodule.iSup_induction _
    (motive := fun x ↦ x * y ∈ d.degreeSubmodule 𝒜 (k + l + 1)) hx
    (fun n x hx ↦ ?_) (by simp) (fun _ _ hx hz ↦ by simpa [add_mul] using add_mem hx hz)
  refine Submodule.iSup_induction _
    (motive := fun y ↦ x * y ∈ d.degreeSubmodule 𝒜 (k + l + 1)) hy
    (fun m y hy ↦ ?_) (by simp) (fun _ _ hy hz ↦ by simpa [mul_add] using add_mem hy hz)
  refine d.le_degreeSubmodule 𝒜 (n := n.1 + m.1) ?_ (SetLike.mul_mem_graded hx hy)
  have := n.2; have := m.2; rw [map_add]; omega

/-- Left multiplication by any element of a nonnegatively graded algebra preserves every degree
submodule. -/
theorem mul_mem_degreeSubmodule_left [DecidableEq N] [GradedAlgebra 𝒜] [IsNonnegGrading d 𝒜]
    {k : ℕ} (a : A) {x : A} (hx : x ∈ d.degreeSubmodule 𝒜 k) :
    a * x ∈ d.degreeSubmodule 𝒜 k := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ hu hv => simpa [add_mul] using add_mem hu hv
  | @homogeneous m a_m =>
    by_cases hm : m ∈ d.monoid
    · have hm0 : 0 ≤ d.degree m := d.degree_nonneg hm
      rw [TauCeti.PositiveDegrees.degreeSubmodule_def] at hx
      refine Submodule.iSup_induction _
        (motive := fun x ↦ (a_m : A) * x ∈ d.degreeSubmodule 𝒜 k) hx
        (fun n y hy ↦ ?_) (by simp) (fun _ _ hy hz ↦ by simpa [mul_add] using add_mem hy hz)
      refine d.le_degreeSubmodule 𝒜 (n := m + n.1) ?_ (SetLike.mul_mem_graded a_m.2 hy)
      have := n.2; rw [map_add]; omega
    · have ha0 : (a_m : A) = 0 :=
        (Submodule.mem_bot R).mp
          (IsNonnegGrading.eq_bot_of_notMem (d := d) (ℒ := 𝒜) m hm ▸ a_m.2)
      simp [ha0]

end GradedMulFiltration

section CompletedAlgebra

variable {N R A : Type*} [AddCommMonoid N] [CommRing R] [CommRing A] [Algebra R A]
  [DecidableEq N] (d : PositiveDegrees N) (𝒜 : N → Submodule R A)
  [GradedAlgebra 𝒜] [IsNonnegGrading d 𝒜]

/-- The homogeneous ideal `I_{> k} A` of elements of degree strictly greater than `k` in a
nonnegatively graded commutative `R`-algebra `A`. -/
@[expose] def gradedIdeal (k : ℕ) : Ideal A where
  carrier := d.degreeSubmodule 𝒜 k
  zero_mem' := (d.degreeSubmodule 𝒜 k).zero_mem
  add_mem' ha hb := (d.degreeSubmodule 𝒜 k).add_mem ha hb
  smul_mem' a _ hx := mul_mem_degreeSubmodule_left d 𝒜 a hx

/-- Membership in `gradedIdeal d 𝒜 k` coincides with membership in `d.degreeSubmodule 𝒜 k`. -/
@[simp, grind =]
theorem mem_gradedIdeal_iff {k : ℕ} {x : A} :
    x ∈ gradedIdeal d 𝒜 k ↔ x ∈ d.degreeSubmodule 𝒜 k := by
  rfl

/-- Restricting scalars of `gradedIdeal d 𝒜 k` to `R` recovers `d.degreeSubmodule 𝒜 k`. -/
@[simp]
theorem gradedIdeal_restrictScalars (k : ℕ) :
    (gradedIdeal d 𝒜 k).restrictScalars R = d.degreeSubmodule 𝒜 k := by
  rfl

/-- Degree ideals form a descending filtration as the cutoff increases. -/
theorem gradedIdeal_antitone : Antitone (gradedIdeal d 𝒜) :=
  fun _ _ h ↦ d.degreeSubmodule_antitone 𝒜 h

/-- The degree-ideal filtration is separated: `⨅ k, gradedIdeal d 𝒜 k = ⊥`. -/
theorem iInf_gradedIdeal_eq_bot : (⨅ k : ℕ, gradedIdeal d 𝒜 k) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ (Submodule.mem_bot A).mpr <| (Submodule.mem_bot R).mp <|
    iInf_degreeSubmodule_eq_bot d 𝒜 ▸ (Submodule.mem_iInf _).mpr fun k ↦
      (mem_gradedIdeal_iff d 𝒜).mp ((Submodule.mem_iInf _).mp hx k)

/-- Product of homogeneous degree ideals shifts cutoffs to `k + l + 1`. -/
theorem gradedIdeal_mul_le (k l : ℕ) :
    gradedIdeal d 𝒜 k * gradedIdeal d 𝒜 l ≤ gradedIdeal d 𝒜 (k + l + 1) :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ mul_mem_degreeSubmodule d 𝒜 hx hy

/-- The `(k + 1)`-st power of the positive-degree augmentation ideal `gradedIdeal d 𝒜 0` lies in
`gradedIdeal d 𝒜 k`. -/
theorem pow_gradedIdeal_zero_le (k : ℕ) :
    (gradedIdeal d 𝒜 0) ^ (k + 1) ≤ gradedIdeal d 𝒜 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono_left ih).trans (gradedIdeal_mul_le d 𝒜 k 0)

/-- The completed graded `R`-algebra, realized as the `R`-subalgebra of coherent threads in
`∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k` along `Ideal.Quotient.factor`. -/
def truncationLimitSubalgebra : Subalgebra R (∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k) where
  carrier := {s | ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
    Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h) (s l) = s k}
  mul_mem' hs ht _ _ h := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hs h, ht h]
  one_mem' _ _ h := map_one (Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h))
  add_mem' hs ht _ _ h := by rw [Pi.add_apply, Pi.add_apply, map_add, hs h, ht h]
  zero_mem' _ _ h := map_zero (Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h))
  algebraMap_mem' _ _ _ _ := rfl

/-- Carrier equation for `truncationLimitSubalgebra`. -/
theorem truncationLimitSubalgebra_def :
    (truncationLimitSubalgebra d 𝒜 : Set (∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k)) =
      {s | ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
        Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h) (s l) = s k} := by
  rfl

/-- Membership criterion for `truncationLimitSubalgebra` as coherence under
`Ideal.Quotient.factor`. -/
@[grind =]
theorem mem_truncationLimitSubalgebra_iff {s : ∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k} :
    s ∈ truncationLimitSubalgebra d 𝒜 ↔
      ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
        Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h) (s l) = s k := by
  rfl

/-- Canonical `R`-algebra completion homomorphism `A →ₐ[R] truncationLimitSubalgebra d 𝒜`. -/
def toTruncationLimitAlg : A →ₐ[R] truncationLimitSubalgebra d 𝒜 :=
  (AlgHom.pi fun k : ℕ ↦ Ideal.Quotient.mkₐ R (gradedIdeal d 𝒜 k)).codRestrict
    (truncationLimitSubalgebra d 𝒜)
    fun _ ↦ (mem_truncationLimitSubalgebra_iff d 𝒜).mpr fun _ _ _ ↦ rfl

/-- At each cutoff order `k`, `toTruncationLimitAlg d 𝒜 a` evaluates to the quotient class of `a`
modulo `gradedIdeal d 𝒜 k`. -/
@[simp, grind =]
theorem coe_toTruncationLimitAlg_apply (a : A) (k : ℕ) :
    (toTruncationLimitAlg d 𝒜 a : ∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k) k =
      Ideal.Quotient.mk (gradedIdeal d 𝒜 k) a := by
  rfl

/-- The canonical algebra map from `A` to `truncationLimitSubalgebra d 𝒜` is injective. -/
theorem toTruncationLimitAlg_injective : Function.Injective (toTruncationLimitAlg d 𝒜) :=
  fun _ _ hab ↦ eq_of_forall_sub_mem_degreeSubmodule d 𝒜 fun k ↦
    (mem_gradedIdeal_iff d 𝒜).mp (Ideal.Quotient.eq.mp (congrFun (congrArg Subtype.val hab) k))

/-- Module-level bridge identifying `truncationLimitSubalgebra d 𝒜` with
`truncationLimitSubmodule d 𝒜` via `Submodule.Quotient.restrictScalarsEquiv`. -/
def truncationLimitSubalgebraLinearEquiv :
    truncationLimitSubalgebra d 𝒜 ≃ₗ[R] truncationLimitSubmodule d 𝒜 where
  toFun s :=
    ⟨fun k ↦ (Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k)).symm (s.1 k),
     fun k l h ↦ by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s.1 l)
      have hsk : s.1 k = Ideal.Quotient.mk (gradedIdeal d 𝒜 k) a := by
        rw [← s.2 h, ← ha, Ideal.Quotient.factor_mk]
      dsimp only; rw [← ha, hsk]; rfl⟩
  map_add' s t := Subtype.ext <| funext fun k ↦ map_add _ (s.1 k) (t.1 k)
  map_smul' r s := Subtype.ext <| funext fun k ↦ map_smul _ r (s.1 k)
  invFun t :=
    ⟨fun k ↦ Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k) (t.1 k),
     fun k l h ↦ by
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (t.1 l)
      have htk : t.1 k = Submodule.Quotient.mk a := by rw [← t.2 h, ← ha]; rfl
      dsimp only; rw [← ha, htk]; rfl⟩
  left_inv s := Subtype.ext <| funext fun k ↦ LinearEquiv.apply_symm_apply _ (s.1 k)
  right_inv t := Subtype.ext <| funext fun k ↦ LinearEquiv.symm_apply_apply _ (t.1 k)

/-- `truncationLimitSubalgebraLinearEquiv` sends `toTruncationLimitAlg d 𝒜 a` to
`toTruncationLimit d 𝒜 a`. -/
@[simp]
theorem truncationLimitSubalgebraLinearEquiv_toTruncationLimitAlg (a : A) :
    truncationLimitSubalgebraLinearEquiv d 𝒜 (toTruncationLimitAlg d 𝒜 a) =
      toTruncationLimit d 𝒜 a := by
  rfl

/-- Linear equivalence identifying the completed graded `R`-algebra `truncationLimitSubalgebra d 𝒜`
with the formal series module `∀ n : d.monoid, 𝒜 n`. -/
noncomputable def completedAlgebraLinearEquiv :
    truncationLimitSubalgebra d 𝒜 ≃ₗ[R] ∀ n : d.monoid, 𝒜 n :=
  (truncationLimitSubalgebraLinearEquiv d 𝒜).trans (truncationLimitLinearEquiv d 𝒜)

/-- Unfolding equation for `completedAlgebraLinearEquiv`. -/
theorem completedAlgebraLinearEquiv_def :
    completedAlgebraLinearEquiv d 𝒜 =
      (truncationLimitSubalgebraLinearEquiv d 𝒜).trans (truncationLimitLinearEquiv d 𝒜) := by
  rfl

/-- Evaluating `completedAlgebraLinearEquiv` at `n : d.monoid` extracts the degree-`n` component
from any cutoff level `k` with `d.degree n ≤ k`. -/
theorem completedAlgebraLinearEquiv_apply (s : truncationLimitSubalgebra d 𝒜) (n : d.monoid)
    (k : ℕ) (hk : d.degree n.1 ≤ k) :
    completedAlgebraLinearEquiv d 𝒜 s n =
      truncatedModuleEquivPi d 𝒜 k
        ((Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k)).symm (s.1 k))
        ⟨n.1, d.mem_cutoff.mpr ⟨n.2, hk⟩⟩ := by
  rw [completedAlgebraLinearEquiv_def, LinearEquiv.trans_apply,
    truncationLimitLinearEquiv_apply d 𝒜 _ n k hk]
  rfl

/-- Evaluating `completedAlgebraLinearEquiv.symm` at cutoff order `k` sums the quotient classes of
the homogeneous components in `d.cutoff k` modulo `gradedIdeal d 𝒜 k`. -/
@[simp, grind =]
theorem coe_completedAlgebraLinearEquiv_symm_apply (y : ∀ n : d.monoid, 𝒜 n) (k : ℕ) :
    ((completedAlgebraLinearEquiv d 𝒜).symm y : ∀ k : ℕ, A ⧸ gradedIdeal d 𝒜 k) k =
      ∑ n : d.cutoff k, Ideal.Quotient.mk (gradedIdeal d 𝒜 k)
        (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : A) := by
  rw [completedAlgebraLinearEquiv_def, LinearEquiv.symm_trans_apply]
  change Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k)
    (((truncationLimitLinearEquiv d 𝒜).symm y : ∀ l : ℕ, A ⧸ d.degreeSubmodule 𝒜 l) k) = _
  rw [coe_truncationLimitLinearEquiv_symm_apply]
  have hmk : ∑ n : d.cutoff k,
      (Submodule.Quotient.mk (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : A) :
        A ⧸ d.degreeSubmodule 𝒜 k) =
      Submodule.Quotient.mk (∑ n : d.cutoff k, (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : A)) := by
    simpa only [Submodule.mkQ_apply] using
      (map_sum (d.degreeSubmodule 𝒜 k).mkQ
        (fun n : d.cutoff k ↦ (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : A)) Finset.univ).symm
  rw [hmk]
  exact (map_sum (Ideal.Quotient.mk (gradedIdeal d 𝒜 k))
    (fun n : d.cutoff k ↦ (y ⟨n.1, (d.mem_cutoff.mp n.2).1⟩ : A)) Finset.univ)

/-- Under `completedAlgebraLinearEquiv`, the image of `a : A` in the completed algebra is the
family of its homogeneous components on `d.monoid`. -/
@[simp]
theorem completedAlgebraLinearEquiv_toTruncationLimitAlg (a : A) :
    completedAlgebraLinearEquiv d 𝒜 (toTruncationLimitAlg d 𝒜 a) =
      fun (n : d.monoid) ↦ DirectSum.decompose 𝒜 a n.1 := by
  rw [completedAlgebraLinearEquiv_def, LinearEquiv.trans_apply,
    truncationLimitSubalgebraLinearEquiv_toTruncationLimitAlg,
    truncationLimitLinearEquiv_toTruncationLimit]

/-- **Antidiagonal convolution formula**: under `completedAlgebraLinearEquiv`, multiplication in
`truncationLimitSubalgebra d 𝒜` is given degreewise on `d.monoid` by the finite antidiagonal
convolution sum. -/
theorem completedAlgebraLinearEquiv_mul (s t : truncationLimitSubalgebra d 𝒜) (n : d.monoid) :
    ((completedAlgebraLinearEquiv d 𝒜 (s * t)) n : A) =
      ∑ p ∈ @Finset.antidiagonal d.monoid _ d.hasAntidiagonal n,
        ((completedAlgebraLinearEquiv d 𝒜 s p.1 : A) *
          (completedAlgebraLinearEquiv d 𝒜 t p.2 : A)) := by
  let k : ℕ := (d.degree n.1).toNat
  have hnk : d.degree n.1 ≤ k := Int.self_le_toNat _
  let ι : d.cutoff k → d.monoid := fun u ↦ ⟨u.1, (d.mem_cutoff.mp u.2).1⟩
  let y := completedAlgebraLinearEquiv d 𝒜 s
  let z := completedAlgebraLinearEquiv d 𝒜 t
  have hrep : ∀ w : truncationLimitSubalgebra d 𝒜,
      w.1 k = Ideal.Quotient.mk (gradedIdeal d 𝒜 k)
        (∑ u : d.cutoff k, (completedAlgebraLinearEquiv d 𝒜 w (ι u) : A)) := fun w ↦ by
    have hw : truncationLimitSubalgebraLinearEquiv d 𝒜 w =
        (truncationLimitLinearEquiv d 𝒜).symm (completedAlgebraLinearEquiv d 𝒜 w) :=
      (LinearEquiv.symm_apply_apply (truncationLimitLinearEquiv d 𝒜) _).symm
    have hwk : ((truncationLimitSubalgebraLinearEquiv d 𝒜 w) :
        ∀ l : ℕ, A ⧸ d.degreeSubmodule 𝒜 l) k =
        Submodule.Quotient.mk
          (∑ u : d.cutoff k, (completedAlgebraLinearEquiv d 𝒜 w (ι u) : A)) := by
      rw [hw, coe_truncationLimitLinearEquiv_symm_apply]
      simpa only [Submodule.mkQ_apply] using
        (map_sum (d.degreeSubmodule 𝒜 k).mkQ
          (fun u : d.cutoff k ↦ (completedAlgebraLinearEquiv d 𝒜 w (ι u) : A)) Finset.univ).symm
    have hwk' := congrArg (Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k)) hwk
    have hlhs : Submodule.Quotient.restrictScalarsEquiv R (gradedIdeal d 𝒜 k)
        (((truncationLimitSubalgebraLinearEquiv d 𝒜 w) :
          ∀ l : ℕ, A ⧸ d.degreeSubmodule 𝒜 l) k) = w.1 k :=
      LinearEquiv.apply_symm_apply _ (w.1 k)
    rwa [hlhs] at hwk'
  have hst : (s * t).1 k = Ideal.Quotient.mk (gradedIdeal d 𝒜 k)
      ((∑ u : d.cutoff k, (y (ι u) : A)) * (∑ v : d.cutoff k, (z (ι v) : A))) := by
    change s.1 k * t.1 k = _; rw [hrep s, hrep t, ← map_mul]
  rw [completedAlgebraLinearEquiv_apply d 𝒜 (s * t) n k hnk, hst]
  change (truncatedModuleEquivPi d 𝒜 k
    (Submodule.Quotient.mk ((∑ u : d.cutoff k, (y (ι u) : A)) *
      (∑ v : d.cutoff k, (z (ι v) : A)))) ⟨n.1, d.mem_cutoff.mpr ⟨n.2, hnk⟩⟩ : A) = _
  rw [truncatedModuleEquivPi_mkQ d 𝒜 k, Finset.sum_mul_sum, ← Finset.sum_product',
    DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  have hterm : ∀ uv : d.cutoff k × d.cutoff k,
      (DirectSum.decompose 𝒜 ((y (ι uv.1) : A) * (z (ι uv.2) : A)) n.1 : A) =
        if uv.1.1 + uv.2.1 = n.1 then (y (ι uv.1) : A) * (z (ι uv.2) : A) else 0 := fun uv ↦ by
    have hmul : (y (ι uv.1) : A) * (z (ι uv.2) : A) ∈ 𝒜 (uv.1.1 + uv.2.1) :=
      SetLike.mul_mem_graded (y (ι uv.1)).2 (z (ι uv.2)).2
    split_ifs with huv
    · exact DirectSum.decompose_of_mem_same 𝒜 (huv ▸ hmul)
    · exact DirectSum.decompose_of_mem_ne 𝒜 hmul huv
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  let _ := d.hasAntidiagonal
  refine Finset.sum_bij (fun (uv : d.cutoff k × d.cutoff k) _ ↦ (ι uv.1, ι uv.2))
    (fun _ huv ↦ Finset.mem_antidiagonal.mpr (Subtype.ext (Finset.mem_filter.mp huv).2))
    (fun _ _ _ _ hab ↦ Prod.ext
      (Subtype.ext (congrArg (fun q : d.monoid × d.monoid ↦ q.1.1) hab))
      (Subtype.ext (congrArg (fun q : d.monoid × d.monoid ↦ q.2.1) hab)))
    ?_ (fun _ _ ↦ rfl)
  intro p hp
  have hdecomp : (p.1.1, p.2.1) ∈ (d.finite_decompositions n.1).toFinset :=
    (Set.Finite.mem_toFinset _).mpr
      ⟨p.1.2, p.2.2, congrArg Subtype.val (Finset.mem_antidiagonal.mp hp)⟩
  rw [← d.filter_cutoff_product_eq_decompositions n.1 k hnk, Finset.mem_filter,
    Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hdecomp
  exact ⟨(⟨p.1.1, hdecomp.1.1⟩, ⟨p.2.1, hdecomp.1.2⟩),
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdecomp.2⟩,
    Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

private theorem isUnit_apply_of_isUnit_zero (s : truncationLimitSubalgebra d 𝒜)
    (hs0 : IsUnit (s.1 0)) (k : ℕ) : IsUnit (s.1 k) := by
  obtain ⟨u₀, hu₀⟩ := hs0
  let π : A ⧸ gradedIdeal d 𝒜 k →+* A ⧸ gradedIdeal d 𝒜 0 :=
    Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 (Nat.zero_le k))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (↑u₀⁻¹ : A ⧸ gradedIdeal d 𝒜 0)
  let bk : A ⧸ gradedIdeal d 𝒜 k := Ideal.Quotient.mk (gradedIdeal d 𝒜 k) a
  have hπb : π bk = ↑u₀⁻¹ := by rw [← ha]; rfl
  let zk : A ⧸ gradedIdeal d 𝒜 k := s.1 k * bk - 1
  have hzk_ker : zk ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, s.2 (Nat.zero_le k), hπb, ← hu₀,
      Units.mul_inv, sub_self]
  rw [Ideal.Quotient.factor_ker] at hzk_ker
  obtain ⟨r, hr0, hr_eq⟩ := Ideal.mem_image_of_mem_map_of_surjective
    (Ideal.Quotient.mk (gradedIdeal d 𝒜 k)) Ideal.Quotient.mk_surjective hzk_ker
  have hzk_nil : IsNilpotent zk := ⟨k + 1, by
    rw [← hr_eq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_gradedIdeal_zero_le d 𝒜 k (Ideal.pow_mem_pow hr0 (k + 1))⟩
  have heq : 1 + zk = s.1 k * bk := by ring
  exact isUnit_of_mul_isUnit_left (heq ▸ hzk_nil.isUnit_one_add)

/-- **Order-zero unit lifting theorem**: an element `s` of the completed graded algebra
`truncationLimitSubalgebra d 𝒜` is a unit if and only if its order-zero truncation `s.1 0` is a
unit in `A ⧸ gradedIdeal d 𝒜 0`. -/
theorem isUnit_truncationLimitSubalgebra_iff (s : truncationLimitSubalgebra d 𝒜) :
    IsUnit s ↔ IsUnit (s.1 0) := by
  constructor
  · exact fun hs ↦ hs.map ((Pi.evalRingHom (fun k : ℕ ↦ A ⧸ gradedIdeal d 𝒜 k) 0).comp
      (truncationLimitSubalgebra d 𝒜).val)
  · intro hs0
    let u : ∀ k : ℕ, (A ⧸ gradedIdeal d 𝒜 k)ˣ :=
      fun k ↦ (isUnit_apply_of_isUnit_zero d 𝒜 s hs0 k).unit
    have hu_spec : ∀ k : ℕ, (u k : A ⧸ gradedIdeal d 𝒜 k) = s.1 k := fun _ ↦ IsUnit.unit_spec _
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨fun k ↦ ↑(u k)⁻¹, fun k l h ↦ by
        let φ := Ideal.Quotient.factor (gradedIdeal_antitone d 𝒜 h)
        have hmul : s.1 k * φ ↑(u l)⁻¹ = 1 := by
          rw [← s.2 h, ← map_mul, ← hu_spec l, Units.mul_inv, map_one]
        calc
          φ ↑(u l)⁻¹ = (↑(u k)⁻¹ * (u k : A ⧸ gradedIdeal d 𝒜 k)) * φ ↑(u l)⁻¹ := by
            rw [Units.inv_mul, one_mul]
          _ = ↑(u k)⁻¹ * (s.1 k * φ ↑(u l)⁻¹) := by rw [hu_spec k, mul_assoc]
          _ = ↑(u k)⁻¹ := by rw [hmul, mul_one]⟩,
       Subtype.ext <| funext fun k ↦ by
        change s.1 k * ↑(u k)⁻¹ = 1
        rw [← hu_spec k, Units.mul_inv]⟩

end CompletedAlgebra

end PositiveDegrees

end PaperLib
