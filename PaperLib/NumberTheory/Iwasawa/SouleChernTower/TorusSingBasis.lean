/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.AlgebraicTopology.Cohomology.EvenRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.Cohomology.Kunneth
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence

/-!
# Singular Künneth Basis and Graded-Commutative Multiplication on Torus Classifying Spaces

Establishes the singular-cohomology counterpart of the diagonal-torus Künneth ring for finite
cyclic groups `C` with faithful character `χ : C ↪ Circle` and primes `ℓ ∣ |C|`:

1. **Ring-Homomorphism Reduction & Cyclic Singular Cohomology Basis**:
   - `singularCohomologyIntToRing_one`, `singularCohomologyRingIntToRing`,
     `evenSingularCohomologyRingIntToRing`: ring-homomorphism lifts of integral-to-ring reduction.
   - `finrank_singularCohomology_cyclic`, `finite_singularHomology_cyclic`,
     `subsingleton_singularCohomology_cyclic_odd_int`.
   - `cyclicSingGen`, `cyclicSingGen_ne_zero`, `exists_smul_cyclicSingGen`,
     `exists_cyclicSingOne_sq`: canonical degree-`n` generators `1, u, t, u ⌣ t, t^2, …` of
     `H^n(BC; ZMod ℓ)`.
2. **Iterated Torus Singular Künneth Basis & `oddCount` Filtration**:
   - `torusSingRingMonomial`, `torusSingMonomial`, `torusSingBasis`: explicit `Module.Basis` of
     `H^d(B(Fin N → C); ZMod ℓ)` indexed by `DegTuple N d`, proved via `classifyingSpaceProdMap`
     and `TopCat.singularCohomologyKunnethIso`.
   - Exact multiplication laws `torusSingRingMonomial_mul_T`, `torusSingRingMonomial_mul_U_of_even`,
     and `torusSingRingMonomial_mul_U_of_odd`, showing that `u_i ⌣ u_i` drops `oddCount` by `2`
     uniformly over all primes `ℓ`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory
open CartesianMonoidalCategory Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
open scoped BigOperators DirectSum

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Ring-Homomorphism Reduction and Cyclic Singular Cohomology Basis -/

section CyclicSingularBasis

private lemma singularCup_rightUnitor_unit_eq_leftUnitor (X : TopCat.{0}) (R : Type) [CommRing R]
    (p q n : ℕ) (h : p + q = n) :
    X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h =
      X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h :=
  TopCat.singularCup_rightUnitor_eq_leftUnitor X R p q n h

private lemma singularCohomologyOne_ne_zero (X : TopCat.{0}) [Nonempty X] (K : Type) [CommRing K]
    [Nontrivial K] : X.singularCohomologyOne K ≠ 0 := by
  have _ := TopCat.nontrivial_singularCohomologyRing_of_nonempty K X
  intro h0
  have h10 : (1 : X.SingularCohomologyRing K) = 0 := by
    rw [TopCat.singularCohomologyRing_one]
    exact (congrArg (DirectSum.of (fun n : ℕ ↦
      (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n : Type)) 0) h0).trans
      (map_zero _)
  exact one_ne_zero h10

/-- `singularCohomologyIntToRing` preserves the degree-`0` unit class `singularCohomologyOne`
(`\label{lem:sct-tsb-int-ring}`). -/
theorem singularCohomologyIntToRing_one (X : TopCat.{0}) (R : Type) [CommRing R] :
    singularCohomologyIntToRing X R 0 (X.singularCohomologyOne ℤ) =
      X.singularCohomologyOne R := by
  let e := singularCohomologyRingVsIntEquiv X R 0
  apply e.injective
  have hcup := singularCohomologyRingVsIntEquiv_cup_intToRing X R (p := 0) (q := 0) (n := 0) rfl
    (X.singularCohomologyOne R) (X.singularCohomologyOne ℤ)
  rw [singularCup_rightUnitor_unit_eq_leftUnitor X R 0 0 0 rfl,
    X.singularCup_singularCohomologyOne_left R rfl] at hcup
  refine hcup.trans ?_
  rw [TopCat.singularCohomologyOne_def X ℤ]
  exact X.singularCup_constSingularCocycle_right ℤ (u := (λ_ mZ).inv) (e := 𝟙 mZ) (η := 𝟙 mZ)
    (by simp [unitors_inv_equal]) (by rw [whiskerLeft_id, Category.id_comp]) rfl
    (e (X.singularCohomologyOne R))

/-- Ring homomorphism `H^*(X; ℤ) →+* H^*(X; R)` lifting `singularCohomologyIntToRing`
(`\label{def:sct-tsb-int-ring}`). -/
def singularCohomologyRingIntToRing (X : TopCat.{0}) (R : Type) [CommRing R] :
    X.SingularCohomologyRing ℤ →+* X.SingularCohomologyRing R :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.lof ℤ ℕ
      (fun m ↦ (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type))
      n).toAddMonoidHom.comp (singularCohomologyIntToRing X R n).toAddMonoidHom)
    (by
      change DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 0
          (singularCohomologyIntToRing X R 0 (X.singularCohomologyOne ℤ)) =
        DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 0
          (X.singularCohomologyOne R)
      rw [singularCohomologyIntToRing_one])
    (fun {p q} a b ↦ by
      change DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (p + q)
          (singularCohomologyIntToRing X R (p + q)
            (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom p q (p + q) rfl a b)) =
        DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) p
          (singularCohomologyIntToRing X R p a) *
        DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) q
          (singularCohomologyIntToRing X R q b)
      rw [TopCat.singularCohomologyRing_of_mul_of,
        ← singularCup_rightUnitor_unit_eq_leftUnitor X ℤ p q (p + q) rfl,
        singularCohomologyIntToRing_cup X R rfl a b,
        singularCup_rightUnitor_unit_eq_leftUnitor X R p q (p + q) rfl])

@[simp] theorem singularCohomologyRingIntToRing_of (X : TopCat.{0}) (R : Type) [CommRing R]
    (n : ℕ) (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) :
    singularCohomologyRingIntToRing X R
        (DirectSum.of (fun m ↦
          (X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m : Type)) n a) =
      DirectSum.of (fun m ↦
        (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) n
        (singularCohomologyIntToRing X R n a) := by
  unfold singularCohomologyRingIntToRing
  exact DirectSum.toSemiring_of
    (fun m ↦ (DirectSum.lof ℤ ℕ
      (fun l ↦ (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) l : Type))
      m).toAddMonoidHom.comp (singularCohomologyIntToRing X R m).toAddMonoidHom) _ _ n a

theorem singularCohomologyRingIntToRing_apply (X : TopCat.{0}) (R : Type) [CommRing R]
    (x : X.SingularCohomologyRing ℤ) (n : ℕ) :
    singularCohomologyRingIntToRing X R x n = singularCohomologyIntToRing X R n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [singularCohomologyRingIntToRing_of]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [DirectSum.of_eq_of_ne m n _ (Ne.symm hmn), DirectSum.of_eq_of_ne m n _ (Ne.symm hmn),
        map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- Even-degree ring homomorphism `H^{2*}(X; ℤ) →+* H^{2*}(X; R)` lifting
`singularCohomologyIntToRing` (`\label{def:sct-tsb-int-ring}`). -/
def evenSingularCohomologyRingIntToRing (X : TopCat.{0}) (R : Type) [CommRing R] :
    X.EvenSingularCohomologyRing ℤ →+* X.EvenSingularCohomologyRing R :=
  DirectSum.toSemiring
    (fun k ↦ (DirectSum.lof ℤ ℕ (X.EvenSingularCohomologyGrade R) k).toAddMonoidHom.comp
      (singularCohomologyIntToRing X R (2 * k)).toAddMonoidHom)
    (by
      change DirectSum.of (X.EvenSingularCohomologyGrade R) 0
          (singularCohomologyIntToRing X R 0 (X.singularCohomologyOne ℤ)) =
        DirectSum.of (X.EvenSingularCohomologyGrade R) 0 (X.singularCohomologyOne R)
      rw [singularCohomologyIntToRing_one])
    (fun {p q} a b ↦ by
      change DirectSum.of (X.EvenSingularCohomologyGrade R) (p + q)
          (singularCohomologyIntToRing X R (2 * (p + q))
            (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * p) (2 * q) (2 * (p + q))
              (Nat.mul_add 2 p q).symm a b)) =
        DirectSum.of (X.EvenSingularCohomologyGrade R) p
            (singularCohomologyIntToRing X R (2 * p) a) *
          DirectSum.of (X.EvenSingularCohomologyGrade R) q
            (singularCohomologyIntToRing X R (2 * q) b)
      rw [TopCat.evenSingularCohomologyRing_of_mul_of,
        ← singularCup_rightUnitor_unit_eq_leftUnitor X ℤ (2 * p) (2 * q) (2 * (p + q))
          (Nat.mul_add 2 p q).symm,
        singularCohomologyIntToRing_cup X R (Nat.mul_add 2 p q).symm a b,
        singularCup_rightUnitor_unit_eq_leftUnitor X R (2 * p) (2 * q) (2 * (p + q))
          (Nat.mul_add 2 p q).symm])

@[simp] theorem evenSingularCohomologyRingIntToRing_of (X : TopCat.{0}) (R : Type) [CommRing R]
    (k : ℕ) (a : X.EvenSingularCohomologyGrade ℤ k) :
    evenSingularCohomologyRingIntToRing X R
        (DirectSum.of (X.EvenSingularCohomologyGrade ℤ) k a) =
      DirectSum.of (X.EvenSingularCohomologyGrade R) k
        (singularCohomologyIntToRing X R (2 * k) a) := by
  unfold evenSingularCohomologyRingIntToRing
  exact DirectSum.toSemiring_of
    (fun m ↦ (DirectSum.lof ℤ ℕ (X.EvenSingularCohomologyGrade R) m).toAddMonoidHom.comp
      (singularCohomologyIntToRing X R (2 * m)).toAddMonoidHom) _ _ k a

theorem evenSingularCohomologyRingIntToRing_apply (X : TopCat.{0}) (R : Type) [CommRing R]
    (x : X.EvenSingularCohomologyRing ℤ) (k : ℕ) :
    evenSingularCohomologyRingIntToRing X R x k =
      singularCohomologyIntToRing X R (2 * k) (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [evenSingularCohomologyRingIntToRing_of]
    by_cases hmk : m = k
    · subst hmk; simp
    · rw [DirectSum.of_eq_of_ne m k _ (Ne.symm hmk), DirectSum.of_eq_of_ne m k _ (Ne.symm hmk),
        map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- Explicit unfolding of `cyclicLineChernMod` as `singularCohomologyIntToRing` of `cyclicLineChern`
(`\label{lem:sct-tsb-c1-mod}`). -/
theorem cyclicLineChernMod_eq_intToRing {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] :
    cyclicLineChernMod χ R =
      singularCohomologyIntToRing (TopCat.of (classifyingSpace C)) R 2 (cyclicLineChern χ) :=
  cyclicLineChernMod_eq χ R

/-- For every finite cyclic group `C` and prime `ℓ ∣ |C|`, `H^n(BC; ZMod ℓ)` is `1`-dimensional
over `ZMod ℓ` in every degree `n` (`\label{thm:sct-tsb-cyclic-finrank}`). -/
theorem finrank_singularCohomology_cyclic {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (n : ℕ) :
    Module.finrank (ZMod ℓ)
      ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n) = 1 := by
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) C (ZMod ℓ) n).toLinearEquiv
  rw [e1.finrank_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m, (cyclicCohomologyEvenEquiv (ZMod ℓ) g hg hcard m).finrank_eq, Module.finrank_self]
  · rw [(cyclicCohomologyOddEquiv (ZMod ℓ) g hg hcard m).finrank_eq, Module.finrank_self]

/-- For every finite cyclic group `C` and prime `ℓ ∣ |C|`, `H^n(BC; ZMod ℓ)` is finite-dimensional
over `ZMod ℓ` (`\label{thm:sct-tsb-cyclic-finrank}`). -/
theorem finite_singularCohomology_cyclic {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (n : ℕ) :
    Module.Finite (ZMod ℓ)
      ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n) := by
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) C (ZMod ℓ) n).toLinearEquiv
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m] at e1 ⊢
    exact Module.Finite.equiv (e1.trans (cyclicCohomologyEvenEquiv (ZMod ℓ) g hg hcard m)).symm
  · exact Module.Finite.equiv (e1.trans (cyclicCohomologyOddEquiv (ZMod ℓ) g hg hcard m)).symm

/-- For every finite cyclic group `C` and prime `ℓ ∣ |C|`, singular homology `H_n(BC; ZMod ℓ)` is
finite-dimensional over `ZMod ℓ` (`\label{thm:sct-tsb-cyclic-finrank}`). -/
theorem finite_singularHomology_cyclic {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (n : ℕ) :
    Module.Finite (ZMod ℓ)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) n).obj
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ))).obj (TopCat.of (classifyingSpace C))) :=
  (TopCat.finite_singularCohomology_iff (k := ZMod ℓ) (TopCat.of (classifyingSpace C)) n).mp
    (finite_singularCohomology_cyclic hℓ n)

/-- Odd-degree integral singular cohomology of `BC` vanishes for every finite cyclic group `C`
(`\label{thm:sct-tsb-cyclic-odd-int}`). -/
theorem subsingleton_singularCohomology_cyclic_odd_int {C : Type} [CommGroup C] [Finite C]
    [IsCyclic C] (k : ℕ) :
    Subsingleton ((TopCat.of (classifyingSpace C)).singularCohomology mZ ℤ mZ (2 * k + 1)) := by
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ C ℤ (2 * k + 1)
    ).toLinearEquiv
  let e2 := Rep.FiniteCyclicGroup.groupCohomologyTrivialLinearEquivOdd ℤ ℤ g hg (2 * k + 1)
    ⟨k, rfl⟩
  have hne : (Nat.card C : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have _ : Subsingleton (Submodule.torsionBy ℤ ℤ (Nat.card C)) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : (Nat.card C : ℤ) * a.1 = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, smul_eq_mul] using a.2
    have hb : (Nat.card C : ℤ) * b.1 = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, smul_eq_mul] using b.2
    rw [(mul_eq_zero.mp ha).resolve_left hne, (mul_eq_zero.mp hb).resolve_left hne]⟩
  exact (e1.trans e2).injective.subsingleton

/-- Existence of a nonzero degree-`1` singular class on `BC` over `ZMod ℓ` (`ℓ ∣ |C|`)
(`\label{lem:sct-tsb-cyclic-gen}`). -/
theorem exists_cyclicSingOne_ne_zero {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) :
    ∃ u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1, u ≠ 0 := by
  have hfr := finrank_singularCohomology_cyclic (C := C) hℓ 1
  have _ : Nontrivial ((TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1) :=
    Module.nontrivial_of_finrank_pos (by rw [hfr]; exact Nat.zero_lt_one)
  exact exists_ne 0

/-- Canonical recursive degree-`n` singular cohomology generator of `BC` built from `1`, `u ∈ H¹`,
and `t = cyclicLineChernMod χ R ∈ H²` (`\label{def:sct-tsb-cyclic-gen}`). -/
def cyclicSingGen {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) :
    (n : ℕ) → (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) n
  | 0 => (TopCat.of (classifyingSpace C)).singularCohomologyOne R
  | 1 => u
  | n + 2 =>
    (TopCat.of (classifyingSpace C)).singularCup R
      (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom n 2 (n + 2) rfl
      (cyclicSingGen χ R u n) (cyclicLineChernMod χ R)

@[simp] theorem cyclicSingGen_zero {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) :
    cyclicSingGen χ R u 0 = (TopCat.of (classifyingSpace C)).singularCohomologyOne R := by
  unfold cyclicSingGen; rfl

@[simp] theorem cyclicSingGen_one {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) :
    cyclicSingGen χ R u 1 = u := by
  unfold cyclicSingGen; rfl

@[simp] theorem cyclicSingGen_two {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) :
    cyclicSingGen χ R u 2 = cyclicLineChernMod χ R :=
  (TopCat.of (classifyingSpace C)).singularCup_singularCohomologyOne_left R rfl _

theorem of_cyclicSingGen_two_mul {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) (k : ℕ) :
    DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (2 * k)
        (cyclicSingGen χ R u (2 * k)) =
      (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 2 (cyclicLineChernMod χ R)) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ← ih, TopCat.singularCohomologyRing_of_mul_of]; rfl

theorem of_cyclicSingGen_two_mul_add_one {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1) (k : ℕ) :
    DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (2 * k + 1)
        (cyclicSingGen χ R u (2 * k + 1)) =
      DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 u *
      (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 2 (cyclicLineChernMod χ R)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ← ih, TopCat.singularCohomologyRing_of_mul_of]; rfl

/-- Every `cyclicSingGen χ (ZMod ℓ) u n` is nonzero when `χ` is faithful, `ℓ ∣ |C|`, and `u ≠ 0`
(`\label{thm:sct-tsb-cyclic-gen}`). -/
theorem cyclicSingGen_ne_zero {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) :
    ∀ n : ℕ, cyclicSingGen χ (ZMod ℓ) u n ≠ 0
  | 0 => by
    have _ : Nonempty (TopCat.of (classifyingSpace C)) := ⟨classifyingSpaceBasepoint C⟩
    rw [cyclicSingGen_zero]
    exact singularCohomologyOne_ne_zero (TopCat.of (classifyingSpace C)) (ZMod ℓ)
  | 1 => hu
  | 2 => by
    rw [cyclicSingGen_two]
    intro ht0
    have hsurj := surjective_cup_cyclicLineChernMod_zero χ hχ (ZMod ℓ)
    have hfr := finrank_singularCohomology_cyclic (C := C) hℓ 2
    have _ : Nontrivial ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 2) :=
      Module.nontrivial_of_finrank_pos (by rw [hfr]; exact Nat.zero_lt_one)
    obtain ⟨y, hy⟩ := exists_ne (0 : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 2)
    obtain ⟨a, ha⟩ := hsurj y
    dsimp only at ha
    rw [ht0, map_zero] at ha
    exact hy ha.symm
  | n + 3 => by
    have ih := cyclicSingGen_ne_zero χ hχ hℓ hu (n + 1)
    have hinj := (bijective_cup_cyclicLineChernMod χ hχ (ZMod ℓ) (j := n + 1) (by omega)).1
    intro h0
    apply ih; apply hinj; dsimp only
    rw [singularCup_rightUnitor_unit_eq_leftUnitor, LinearMap.map_zero₂]
    exact h0

/-- Every class in `H^n(BC; ZMod ℓ)` is a scalar multiple of `cyclicSingGen χ (ZMod ℓ) u n`
(`\label{thm:sct-tsb-cyclic-gen}`). -/
theorem exists_smul_cyclicSingGen {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) (n : ℕ)
    (x : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n) :
    ∃ c : ZMod ℓ, c • cyclicSingGen χ (ZMod ℓ) u n = x := by
  have _ := finite_singularCohomology_cyclic (C := C) hℓ n
  have hfr := finrank_singularCohomology_cyclic (C := C) hℓ n
  have hne := cyclicSingGen_ne_zero χ hχ hℓ hu n
  have htop : Submodule.span (ZMod ℓ) {cyclicSingGen χ (ZMod ℓ) u n} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hne, hfr])
  exact Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top)

/-- Existence of the mod-`ℓ` cup-square scalar `λ` satisfying `u ⌣ u = λ • t` on `BC`
(`\label{lem:sct-tsb-cyclic-sq}`). -/
theorem exists_cyclicSingOne_sq {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) :
    ∃ c : ZMod ℓ,
      DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) m : Type))
          1 u *
        DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) m : Type))
          1 u =
        c • DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) m : Type))
          2 (cyclicLineChernMod χ (ZMod ℓ)) := by
  obtain ⟨c, hc⟩ := exists_smul_cyclicSingGen χ hχ hℓ hu 2
    ((TopCat.of (classifyingSpace C)).singularCup (ZMod ℓ)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod ℓ)))).hom
      1 1 2 rfl u u)
  rw [cyclicSingGen_two] at hc
  refine ⟨c, ?_⟩
  rw [TopCat.singularCohomologyRing_of_mul_of, ← hc]
  exact (DirectSum.lof (ZMod ℓ) ℕ (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
    (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) m : Type))
    2).map_smul c (cyclicLineChernMod χ (ZMod ℓ))

end CyclicSingularBasis

/-! ### 2. Iterated Torus Singular Künneth Basis and `oddCount` Filtration -/

section TorusSingularKunneth

/-- Degree-`2` coordinate generator `pr_i^*(c₁(χ)_R) ∈ H²(B(Fin N → C); R)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] (N : ℕ)
    (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 2 :=
  TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2 (cyclicLineChernMod χ R)

/-- Explicit pullback formula for `torusSingT`. -/
theorem torusSingT_eq_pullback {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N) :
    torusSingT χ R N i =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2
        (cyclicLineChernMod χ R) := by
  unfold torusSingT; rfl

/-- Integral degree-`2` coordinate generator `pr_i^*(c₁(χ)) ∈ H²(B(Fin N → C); ℤ)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingTInt {C : Type} [Group C] (χ : C →* Circle) (N : ℕ) (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology mZ ℤ mZ 2 :=
  TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2 (cyclicLineChern χ)

theorem torusSingTInt_eq_pullback {C : Type} [Group C] (χ : C →* Circle) (N : ℕ) (i : Fin N) :
    torusSingTInt χ N i =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2
        (cyclicLineChern χ) := by
  unfold torusSingTInt; rfl

theorem singularCohomologyIntToRing_torusSingTInt {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] (N : ℕ) (i : Fin N) :
    singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R 2
        (torusSingTInt χ N i) =
      torusSingT χ R N i := by
  unfold torusSingTInt torusSingT
  rw [cyclicLineChernMod_eq_intToRing]
  exact singularCohomologyIntToRing_naturality _ R 2 (cyclicLineChern χ)

/-- Degree-`1` coordinate generator `pr_i^*(u) ∈ H¹(B(Fin N → C); R)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingU {C : Type} [Group C] (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1 :=
  TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 1 u

/-- Ring-level degree-`2` coordinate generator `t_i ∈ H^*(B(Fin N → C); R)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingRingT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] (N : ℕ)
    (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).SingularCohomologyRing R :=
  DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
    (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 2 (torusSingT χ R N i)

/-- Even-ring degree-`2` coordinate generator `t_i ∈ H^{2*}(B(Fin N → C); R)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingEvenT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] (N : ℕ)
    (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyRing R :=
  DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R) 1
    (torusSingT χ R N i)

theorem torusSingEvenT_eq_of {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N) :
    torusSingEvenT χ R N i =
      DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R) 1
        (torusSingT χ R N i) := by
  unfold torusSingEvenT; rfl

/-- Ring-level degree-`1` coordinate generator `u_i ∈ H^*(B(Fin N → C); R)`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingRingU {C : Type} [Group C] (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).SingularCohomologyRing R :=
  DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
    (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 (torusSingU R u N i)

/-- Ordered singular Künneth monomial `∏_{i=0}^{N-1} pr_i^*(γ_{e_i})` in
`H^*(B(Fin N → C); R)` (`\label{def:sct-tsb-torus-mon}`). -/
def torusSingRingMonomial {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) :
    (TopCat.of (classifyingSpace (Fin N → C))).SingularCohomologyRing R :=
  ((List.finRange N).map fun i ↦
    TopCat.singularCohomologyRingMap R
      (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap)
      (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (e i)
        (cyclicSingGen χ R u (e i)))).prod

/-- Degree-`d` singular Künneth monomial attached to `α : DegTuple N d`
(`\label{def:sct-tsb-torus-mon}`). -/
def torusSingMonomial {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    {N d : ℕ} (α : DegTuple N d) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) d :=
  torusSingRingMonomial χ R u N α.1 d

theorem torusSingMonomial_eq_apply {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    {N d : ℕ} (α : DegTuple N d) :
    torusSingMonomial χ R u α = torusSingRingMonomial χ R u N α.1 d := by
  unfold torusSingMonomial; rfl

theorem torusSingRingMonomial_two {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (e : Fin 2 → ℕ) :
    torusSingRingMonomial χ R u 2 e =
      TopCat.singularCohomologyRingMap R
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2)).classifyingSpaceMap)
        (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (e 0)
          (cyclicSingGen χ R u (e 0))) *
      TopCat.singularCohomologyRingMap R
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2)).classifyingSpaceMap)
        (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (e 1)
          (cyclicSingGen χ R u (e 1))) := by
  simp [torusSingRingMonomial, List.finRange_succ]

private lemma directSum_of_eq_cast {X : TopCat.{0}} {R : Type} [CommRing R]
    {m n : ℕ} (h : m = n)
    (a : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m) :
    DirectSum.of (fun k ↦ (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k : Type))
        m a =
      DirectSum.of (fun k ↦ (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k : Type))
        n ((DirectSum.of (fun k ↦
          (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k : Type)) m a) n) := by
  subst h; rw [DirectSum.of_eq_same]

theorem torusSingRingMonomial_homogeneous {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) :
    torusSingRingMonomial χ R u N e =
      DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (∑ i : Fin N, e i)
        (torusSingRingMonomial χ R u N e (∑ i : Fin N, e i)) := by
  let F (i : Fin N) := TopCat.singularCohomologyRingMap R
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap)
    (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (e i) (cyclicSingGen χ R u (e i)))
  have hList : ∀ (L : List (Fin N)),
      ∃ a : (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) (L.map e).sum,
        (L.map F).prod = DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))
          ).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (L.map e).sum a :=
    fun L ↦ by
      induction L with
      | nil => exact ⟨(TopCat.of (classifyingSpace (Fin N → C))).singularCohomologyOne R, rfl⟩
      | cons i L ih =>
        obtain ⟨a, ha⟩ := ih
        have hprod : ((i :: L).map F).prod =
            DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
              (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) (e i + (L.map e).sum)
              ((TopCat.of (classifyingSpace (Fin N → C))).singularCup R
                (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom (e i) (L.map e).sum
                (e i + (L.map e).sum) rfl
                (TopCat.singularCohomologyMap
                  (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) (e i)
                  (cyclicSingGen χ R u (e i))) a) := by
          rw [List.map_cons, List.prod_cons, ha]
          dsimp only [F]
          rw [TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRing_of_mul_of]
          rfl
        exact ⟨_, hprod⟩
  obtain ⟨a, ha⟩ := hList (List.finRange N)
  have hsum : ((List.finRange N).map e).sum = ∑ i : Fin N, e i := by rw [← Fin.sum_univ_def]
  have h1 := directSum_of_eq_cast hsum a
  have hha : torusSingRingMonomial χ R u N e = DirectSum.of (fun m ↦
      ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) ((List.finRange N).map e).sum a := ha
  rw [← hha] at h1
  exact h1

theorem of_torusSingMonomial {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    {N d : ℕ} (α : DegTuple N d) :
    DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) d (torusSingMonomial χ R u α) =
      torusSingRingMonomial χ R u N α.1 := by
  have h := torusSingRingMonomial_homogeneous χ R u N α.1
  rw [α.2] at h; exact h.symm

/-- Every `torusSingRingT χ R N i` is central in `H^*(B(Fin N → C); R)`
(`\label{lem:sct-tsb-graded-comm}`). -/
theorem commute_torusSingRingT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N)
    (x : (TopCat.of (classifyingSpace (Fin N → C))).SingularCohomologyRing R) :
    Commute (torusSingRingT χ R N i) x := by
  induction x using DirectSum.induction_on with
  | zero => simp [Commute, SemiconjBy]
  | of m a =>
    change torusSingRingT χ R N i * DirectSum.of _ m a =
      DirectSum.of _ m a * torusSingRingT χ R N i
    rw [torusSingRingT, TopCat.singularCohomologyRing_of_mul_of_gradedComm]
    have h1 : ((-1 : ℤ) ^ (m * 2)) = 1 := by rw [mul_comm m 2, pow_mul]; norm_num
    rw [h1, one_zsmul]
  | add x y hx hy => exact hx.add_right hy

/-- Degree-`1` coordinate generators anticommute: `u_j * u_i = -(u_i * u_j)`
(`\label{lem:sct-tsb-graded-comm}`). -/
theorem torusSingRingU_mul_comm {C : Type} [Group C] (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i j : Fin N) :
    torusSingRingU R u N j * torusSingRingU R u N i =
      -(torusSingRingU R u N i * torusSingRingU R u N j) := by
  rw [torusSingRingU, torusSingRingU, TopCat.singularCohomologyRing_of_mul_of_gradedComm]; simp

/-- Pullback of the degree-`1` cup-square relation to each coordinate of the torus
(`\label{lem:sct-tsb-graded-comm}`). -/
theorem torusSingRingU_mul_self {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1} {c : R}
    (hsq : DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 u *
      DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 u =
      c • DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 2 (cyclicLineChernMod χ R))
    (N : ℕ) (i : Fin N) :
    torusSingRingU R u N i * torusSingRingU R u N i = c • torusSingRingT χ R N i := by
  let f := TopCat.singularCohomologyRingMap R
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap)
  have h := congrArg f hsq
  rw [map_mul, map_smul] at h
  simpa only [f, TopCat.singularCohomologyRingMap_of, torusSingRingU, torusSingRingT,
    torusSingU, torusSingT] using h

private lemma finrank_singularCohomology_torus {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (N d : ℕ) :
    Module.finrank (ZMod ℓ)
      ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) d) =
      Fintype.card (DegTuple N d) := by
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) (Fin N → C) (ZMod ℓ) d).toLinearEquiv
  let e2 := (torusKunnethEquiv (ZMod ℓ) g hg hcard N d).symm
  rw [(e1.trans e2).finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma finite_singularCohomology_torus {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (N d : ℕ) :
    Module.Finite (ZMod ℓ)
      ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) d) := by
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) (Fin N → C) (ZMod ℓ) d).toLinearEquiv
  let e2 := (torusKunnethEquiv (ZMod ℓ) g hg hcard N d).symm
  exact Module.Finite.equiv (e1.trans e2).symm

/-- Linear combination map `(DegTuple N d → R) →ₗ[R] H^d(B(Fin N → C); R)` sending basis vectors
to `torusSingMonomial` (`\label{def:sct-tsb-kunneth}`). -/
def torusSingKunnethMap {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N d : ℕ) :
    (DegTuple N d → R) →ₗ[R]
      (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) d where
  toFun f := ∑ α : DegTuple N d, f α • torusSingMonomial χ R u α
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum, smul_smul]

@[simp] theorem torusSingKunnethMap_single {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    {N d : ℕ} (α : DegTuple N d) :
    torusSingKunnethMap χ R u N d (Pi.single α 1) = torusSingMonomial χ R u α := by
  classical
  simp only [torusSingKunnethMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; simp [Pi.single_eq_of_ne hβα]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma tail_torusSingRingMonomial {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (p : ℕ) (e : Fin N → ℕ) :
    let tail : (Fin (N + 1) → C) →* (Fin N → C) :=
      (MonoidHom.snd C (Fin N → C)).comp (torusSplitEquiv C N).toMonoidHom
    TopCat.singularCohomologyRingMap R
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin (N + 1))).classifyingSpaceMap)
        (DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) p (cyclicSingGen χ R u p)) *
      TopCat.singularCohomologyRingMap R (TopCat.ofHom tail.classifyingSpaceMap)
        (torusSingRingMonomial χ R u N e) =
      torusSingRingMonomial χ R u (N + 1) (Fin.cons p e) := by
  intro tail
  unfold torusSingRingMonomial
  rw [List.finRange_succ, List.map_cons, List.prod_cons, Fin.cons_zero, map_list_prod]
  congr 1; rw [List.map_map, List.map_map]; congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← AlgHom.comp_apply, ← TopCat.singularCohomologyRingMap_comp]
  have hcomp : TopCat.ofHom tail.classifyingSpaceMap ≫
      TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap =
      TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i.succ).classifyingSpaceMap := by
    apply TopCat.ext; intro x
    change (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap (tail.classifyingSpaceMap x) = _
    rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; congr 1
  rw [hcomp, Fin.cons_succ]

private lemma surjective_torusSingKunnethMap {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) :
    ∀ (N d : ℕ), Function.Surjective (torusSingKunnethMap χ (ZMod ℓ) u N d)
  | 0, 0 => by
    have _ := finite_singularCohomology_torus (C := C) hℓ 0 0
    have hfr := finrank_singularCohomology_torus (C := C) hℓ 0 0
    have hcard : Fintype.card (DegTuple 0 0) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, rfl⟩, fun a ↦
        Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    rw [hcard] at hfr
    have _ : Nonempty (TopCat.of (classifyingSpace (Fin 0 → C))) :=
      ⟨classifyingSpaceBasepoint _⟩
    have hone := singularCohomologyOne_ne_zero (TopCat.of (classifyingSpace (Fin 0 → C))) (ZMod ℓ)
    have hfr' : Module.finrank (ZMod ℓ)
        ((TopCat.of (classifyingSpace (Fin 0 → C))).singularCohomology
          (𝟙_ (ModuleCat.{0} (ZMod ℓ))) (ZMod ℓ) (𝟙_ (ModuleCat.{0} (ZMod ℓ))) 0) = 1 := hfr
    have htop : Submodule.span (ZMod ℓ)
        {(TopCat.of (classifyingSpace (Fin 0 → C))).singularCohomologyOne (ZMod ℓ)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hone, hfr'])
    intro y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top (x := y))
    refine ⟨fun _ ↦ c, ?_⟩
    have hmon : torusSingMonomial χ (ZMod ℓ) u (⟨Fin.elim0, rfl⟩ : DegTuple 0 0) =
        (TopCat.of (classifyingSpace (Fin 0 → C))).singularCohomologyOne (ZMod ℓ) := by
      unfold torusSingMonomial torusSingRingMonomial
      simp [TopCat.singularCohomologyRing_one]
    change ∑ α : DegTuple 0 0, c • torusSingMonomial χ (ZMod ℓ) u α = y
    rw [Finset.sum_eq_single (⟨Fin.elim0, rfl⟩ : DegTuple 0 0)]
    · rw [hmon, hc]
    · intro β _ hne; exact absurd (Subtype.ext (funext fun i ↦ Fin.elim0 i)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | 0, d + 1 => by
    have _ := finite_singularCohomology_torus (C := C) hℓ 0 (d + 1)
    have hfr := finrank_singularCohomology_torus (C := C) hℓ 0 (d + 1)
    have _ : IsEmpty (DegTuple 0 (d + 1)) := ⟨fun e ↦ by simpa using e.2⟩
    rw [Fintype.card_eq_zero] at hfr
    have hsub : Subsingleton ((TopCat.of (classifyingSpace (Fin 0 → C))).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (d + 1)) :=
      Module.finrank_zero_iff.mp hfr
    intro y; exact ⟨0, hsub.elim _ _⟩
  | N + 1, d => by
    let K := ZMod ℓ
    let X : TopCat.{0} := TopCat.of (classifyingSpace C)
    let Y : TopCat.{0} := TopCat.of (classifyingSpace (Fin N → C))
    let Z : TopCat.{0} := TopCat.of (classifyingSpace (Fin (N + 1) → C))
    let S := LinearMap.range (torusSingKunnethMap χ K u (N + 1) d)
    suffices hS : S = ⊤ by
      intro y; exact LinearMap.mem_range.mp (show y ∈ S by rw [hS]; trivial)
    let eSplit := torusSplitEquiv C N
    let prodHom : TopCat.of (classifyingSpace (C × (Fin N → C))) ⟶ X ⊗ Y :=
      TopCat.ofHom (TauCeti.classifyingSpaceProdMap C (Fin N → C))
    let equivHom : Z ⟶ TopCat.of (classifyingSpace (C × (Fin N → C))) :=
      TopCat.ofHom eSplit.toMonoidHom.classifyingSpaceMap
    let fSplitHom : Z ⟶ X ⊗ Y := equivHom ≫ prodHom
    have hIsoEquiv : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
        (M := 𝟙_ (ModuleCat.{0} K)) equivHom d) := by
      let isoTop : Z ≅ TopCat.of (classifyingSpace (C × (Fin N → C))) :=
        { hom := equivHom
          inv := TopCat.ofHom eSplit.symm.toMonoidHom.classifyingSpaceMap
          hom_inv_id := TopCat.ext fun x ↦ by
            change eSplit.symm.toMonoidHom.classifyingSpaceMap
              (eSplit.toMonoidHom.classifyingSpaceMap x) = x
            rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
              show eSplit.symm.toMonoidHom.comp eSplit.toMonoidHom = MonoidHom.id _ from
                MonoidHom.ext fun g ↦ eSplit.symm_apply_apply g,
              MonoidHom.classifyingSpaceMap_id]; rfl
          inv_hom_id := TopCat.ext fun x ↦ by
            change eSplit.toMonoidHom.classifyingSpaceMap
              (eSplit.symm.toMonoidHom.classifyingSpaceMap x) = x
            rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp,
              show eSplit.toMonoidHom.comp eSplit.symm.toMonoidHom = MonoidHom.id _ from
                MonoidHom.ext fun g ↦ eSplit.apply_symm_apply g,
              MonoidHom.classifyingSpaceMap_id]; rfl }
      refine ⟨⟨TopCat.singularCohomologyMap isoTop.inv d, ?_, ?_⟩⟩
      · rw [← TopCat.singularCohomologyMap_comp, isoTop.inv_hom_id, TopCat.singularCohomologyMap_id]
      · rw [← TopCat.singularCohomologyMap_comp, isoTop.hom_inv_id, TopCat.singularCohomologyMap_id]
    have hIsoProd : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
        (M := 𝟙_ (ModuleCat.{0} K)) prodHom d) :=
      (TauCeti.isWeakHomotopyEquivalence_classifyingSpaceProdMap C
        (Fin N → C)).isIso_singularCohomologyMap (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) d
    have hIsoSplit : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
        (M := 𝟙_ (ModuleCat.{0} K)) fSplitHom d) := by
      dsimp only [fSplitHom]
      rw [TopCat.singularCohomologyMap_comp]
      exact IsIso.comp_isIso
    let chgIso :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (ComplexShape.up ℕ) d).mapIso
        ((TauCeti.ChainComplex.linearYonedaFunctor K (𝟙_ (ModuleCat.{0} K))).mapIso
          ((((SSet.chainComplexFunctor (ModuleCat.{0} K)).mapIso
            (λ_ (𝟙_ (ModuleCat.{0} K))).symm).app (TopCat.toSSet.obj (X ⊗ Y))).op))
    let chgMap :
        (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} K) ⊗ 𝟙_ (ModuleCat.{0} K)) K
            (𝟙_ (ModuleCat.{0} K)) d ⟶
          (X ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) d :=
      chgIso.hom
    have hIsoChg : IsIso chgMap := chgIso.isIso_hom
    have hXfin : ∀ p ≤ d, Module.Finite K
        (((singularHomologyFunctor (ModuleCat.{0} K) p).obj (𝟙_ (ModuleCat.{0} K))).obj X) :=
      fun p _ ↦ finite_singularHomology_cyclic (C := C) hℓ p
    let kMap := TopCat.singularCohomologyKunneth X Y (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K))
      K (λ_ (𝟙_ (ModuleCat.{0} K))).hom d
    have hIsoK : IsIso kMap := TopCat.isIso_singularCohomologyKunneth X Y d hXfin
    let compMap :
        GradedObject.Monoidal.tensorObj
            (fun p ↦ X.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) p)
            (fun q ↦ Y.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) q) d ⟶
          Z.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) d :=
      kMap ≫ chgMap ≫
        TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
          (M := 𝟙_ (ModuleCat.{0} K)) fSplitHom d
    have hIsoComp : IsIso compMap := IsIso.comp_isIso
    have hZeroQ : compMap ≫ ModuleCat.ofHom S.mkQ = 0 := by
      refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦
        ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
      change S.mkQ (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K)) (k := K)
        (M := 𝟙_ (ModuleCat.{0} K)) fSplitHom d
        (chgMap (kMap (GradedObject.Monoidal.ιTensorObj
          (fun p ↦ X.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) p)
          (fun q ↦ Y.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) q)
          p q d hpq (a ⊗ₜ b))))) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        TopCat.singularCohomologyKunneth_ιTensorObj_tmul X Y _ p q d hpq a b]
      have h2 : chgMap
            (TauCeti.singularCross K X Y (λ_ (𝟙_ (ModuleCat.{0} K))).hom p q d hpq a b) =
          (X ⊗ Y).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
            p q d hpq (TopCat.singularCohomologyMap (fst X Y) p a)
            (TopCat.singularCohomologyMap (snd X Y) q b) :=
        (TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross K X Y
          (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom p q d hpq a b).symm
      rw [h2, ← TopCat.singularCup_naturality fSplitHom,
        ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
      have hfst : fSplitHom ≫ fst X Y =
          TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin (N + 1))).classifyingSpaceMap := by
        apply TopCat.ext; intro x
        change (TauCeti.classifyingSpaceProdMap C (Fin N → C)
          (eSplit.toMonoidHom.classifyingSpaceMap x)).1 = _
        rw [TauCeti.classifyingSpaceProdMap_apply, ← ContinuousMap.comp_apply,
          ← MonoidHom.classifyingSpaceMap_comp]; rfl
      let tail : (Fin (N + 1) → C) →* (Fin N → C) :=
        (MonoidHom.snd C (Fin N → C)).comp eSplit.toMonoidHom
      have hsnd : fSplitHom ≫ snd X Y =
          TopCat.ofHom tail.classifyingSpaceMap := by
        apply TopCat.ext; intro x
        change (TauCeti.classifyingSpaceProdMap C (Fin N → C)
          (eSplit.toMonoidHom.classifyingSpaceMap x)).2 = _
        rw [TauCeti.classifyingSpaceProdMap_apply]
        dsimp only
        rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl
      rw [hfst, hsnd]
      obtain ⟨c, rfl⟩ := exists_smul_cyclicSingGen χ hχ hℓ hu p a
      obtain ⟨f, rfl⟩ := surjective_torusSingKunnethMap χ hχ hℓ hu N q b
      change Z.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
        p q d hpq
        (TopCat.singularCohomologyMap _ p (c • cyclicSingGen χ K u p))
        (TopCat.singularCohomologyMap _ q (∑ β : DegTuple N q, f β • torusSingMonomial χ K u β))
        ∈ S
      simp only [map_smul, map_sum, LinearMap.smul_apply]
      refine Submodule.sum_mem S fun β _ ↦
        Submodule.smul_mem S (f β) (Submodule.smul_mem S c ?_)
      let γ : DegTuple (N + 1) d :=
        ⟨Fin.cons p β.1, by
          rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, β.2]; exact hpq⟩
      have hEq : Z.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (λ_ (𝟙_ (ModuleCat.{0} K))).hom
          p q d hpq
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin (N + 1))).classifyingSpaceMap)
            p (cyclicSingGen χ K u p))
          (TopCat.singularCohomologyMap (TopCat.ofHom tail.classifyingSpaceMap) q
            (torusSingMonomial χ K u β)) =
          torusSingMonomial χ K u γ := by
        have hring := tail_torusSingRingMonomial χ K u N p β.1
        dsimp only at hring
        rw [← of_torusSingMonomial χ K u β, TopCat.singularCohomologyRingMap_of,
          TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRing_of_mul_of] at hring
        have hcomp := congrArg (fun w : Z.SingularCohomologyRing K ↦ w d) hring
        dsimp only [torusSingMonomial, γ] at hcomp ⊢
        rw [← hcomp]; subst hpq; rw [DirectSum.of_eq_same]; rfl
      rw [hEq]
      exact ⟨Pi.single γ 1, torusSingKunnethMap_single χ K u γ⟩
    have hmkQ : ModuleCat.ofHom S.mkQ = 0 :=
      (cancel_epi compMap).mp (hZeroQ.trans Limits.comp_zero.symm)
    rw [Submodule.eq_top_iff']
    intro y
    exact (Submodule.Quotient.mk_eq_zero S).mp (ConcreteCategory.congr_hom hmkQ y)

/-- **Iterated Torus Singular Künneth Isomorphism**:
`(DegTuple N d → ZMod ℓ) ≃ₗ[ZMod ℓ] H^d(B(Fin N → C); ZMod ℓ)` sending `Pi.single α 1` to
`torusSingMonomial χ (ZMod ℓ) u α` (`\label{thm:sct-tsb-kunneth}`). -/
def torusSingKunnethEquiv {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) (N d : ℕ) :
    (DegTuple N d → ZMod ℓ) ≃ₗ[ZMod ℓ]
      (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) d := by
  have _ := finite_singularCohomology_torus (C := C) hℓ N d
  have hfr : Module.finrank (ZMod ℓ) (DegTuple N d → ZMod ℓ) =
      Module.finrank (ZMod ℓ)
        ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
          (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) d) := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_singularCohomology_torus hℓ N d]
  have hsurj := surjective_torusSingKunnethMap χ hχ hℓ hu N d
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj
  exact LinearEquiv.ofBijective (torusSingKunnethMap χ (ZMod ℓ) u N d) ⟨hinj, hsurj⟩

/-- **Singular Torus Künneth Basis** of `H^d(B(Fin N → C); ZMod ℓ)` indexed by `DegTuple N d`
(`\label{thm:sct-tsb-kunneth}`). -/
def torusSingBasis {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) (N d : ℕ) :
    Module.Basis (DegTuple N d) (ZMod ℓ)
      ((TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) d) :=
  (Pi.basisFun (ZMod ℓ) (DegTuple N d)).map (torusSingKunnethEquiv χ hχ hℓ hu N d)

@[simp] theorem torusSingBasis_apply {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) (N d : ℕ) (α : DegTuple N d) :
    torusSingBasis χ hχ hℓ hu N d α = torusSingMonomial χ (ZMod ℓ) u α := by
  simp only [torusSingBasis, torusSingKunnethEquiv, Module.Basis.map_apply, Pi.basisFun_apply]
  exact torusSingKunnethMap_single χ (ZMod ℓ) u α

theorem torusSingMonomial_ne_zero {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    (χ : C →* Circle) (hχ : Function.Injective χ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C)
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) 1}
    (hu : u ≠ 0) {N d : ℕ} (α : DegTuple N d) :
    torusSingMonomial χ (ZMod ℓ) u α ≠ 0 := by
  rw [← torusSingBasis_apply χ hχ hℓ hu N d α]
  exact (torusSingBasis χ hχ hℓ hu N d).ne_zero α

private lemma torusSingRingFactor_eq {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i : Fin N) (m : ℕ) :
    TopCat.singularCohomologyRingMap R
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap)
        (DirectSum.of (fun k ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) k : Type)) m (cyclicSingGen χ R u m)) =
      (if Odd m then torusSingRingU R u N i else 1) * (torusSingRingT χ R N i) ^ (m / 2) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := (two_mul k).symm
    rw [h2k, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul k)), one_mul,
      Nat.mul_div_right k (by omega), of_cyclicSingGen_two_mul, map_pow,
      TopCat.singularCohomologyRingMap_of]; rfl
  · rw [ite_eq_left ⟨k, rfl⟩, show (2 * k + 1) / 2 = k by omega, of_cyclicSingGen_two_mul_add_one,
      map_mul, map_pow, TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of]
    rfl

private lemma list_prod_split_central {A : Type*} [Ring A] {ι : Type*} (L : List ι)
    (f g : ι → A) (hcomm : ∀ i j, Commute (g i) (f j)) :
    (L.map fun i ↦ f i * g i).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hga : Commute (g a) (L.map f).prod := by
      clear ih
      induction L with
      | nil => simp [Commute, SemiconjBy]
      | cons b L ihL => simp only [List.map_cons, List.prod_cons]; exact (hcomm a b).mul_right ihL
    calc f a * g a * ((L.map f).prod * (L.map g).prod)
        = f a * (g a * (L.map f).prod) * (L.map g).prod := by simp [mul_assoc]
      _ = f a * ((L.map f).prod * g a) * (L.map g).prod := by rw [hga.eq]
      _ = f a * (L.map f).prod * (g a * (L.map g).prod) := by simp [mul_assoc]

/-- Factorization of `torusSingRingMonomial` into ordered odd `u_i` factors times commuting even
`t_i` powers (`\label{thm:sct-tsb-mon-factor}`). -/
theorem torusSingRingMonomial_eq_oddProd_mul_evenProd {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) :
    torusSingRingMonomial χ R u N e =
      (((List.finRange N).filter fun i ↦ decide (Odd (e i))).map
        fun i ↦ torusSingRingU R u N i).prod *
      ((List.finRange N).map fun i ↦ (torusSingRingT χ R N i) ^ (e i / 2)).prod := by
  unfold torusSingRingMonomial
  have hmap := List.map_congr_left (l := List.finRange N) fun i _ ↦
    torusSingRingFactor_eq χ R u N i (e i)
  rw [hmap, list_prod_split_central _ _ _ (fun i _ ↦ (commute_torusSingRingT χ R N i _).pow_left _)]
  congr 1
  have hfilt : ∀ (L : List (Fin N)),
      (L.map fun i ↦ if Odd (e i) then torusSingRingU R u N i else 1).prod =
        ((L.filter fun i ↦ decide (Odd (e i))).map fun i ↦ torusSingRingU R u N i).prod := by
    intro L; induction L with
    | nil => simp
    | cons i L ih => by_cases hi : Odd (e i) <;> simp [hi, ih]
  exact hfilt (List.finRange N)

private def coordTerm {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i : Fin N) (m : ℕ) :
    (TopCat.of (classifyingSpace (Fin N → C))).SingularCohomologyRing R :=
  TopCat.singularCohomologyRingMap R
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap)
    (DirectSum.of (fun k ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) k : Type)) m (cyclicSingGen χ R u m))

/-- Multiplying a singular torus monomial by `torusSingRingT j` increments coordinate `j` by `2`
(`\label{thm:sct-tsb-mon-mul}`). -/
theorem torusSingRingMonomial_mul_T {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) (j : Fin N) :
    torusSingRingMonomial χ R u N e * torusSingRingT χ R N j =
      torusSingRingMonomial χ R u N (Function.update e j (e j + 2)) := by
  classical
  have hL : ∀ (L : List (Fin N)), L.Nodup → j ∈ L →
      (L.map fun i ↦ coordTerm χ R u N i (e i)).prod * torusSingRingT χ R N j =
        (L.map fun i ↦ coordTerm χ R u N i (Function.update e j (e j + 2) i)).prod := by
    intro L hnd hj
    induction L with
    | nil => cases hj
    | cons a L ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hj with hja | hjL
      · subst hja
        have hupdL : L.map (fun i ↦ coordTerm χ R u N i (Function.update e j (e j + 2) i)) =
            L.map (fun i ↦ coordTerm χ R u N i (e i)) :=
          List.map_congr_left fun i hi ↦ by
            have hne : i ≠ j := fun h ↦ hnd.1 (h ▸ hi); simp [Function.update_of_ne hne]
        rw [hupdL, mul_assoc, ← (commute_torusSingRingT χ R N j _).eq, ← mul_assoc,
          Function.update_self]
        congr 1
        rw [coordTerm, coordTerm, torusSingRingT, torusSingT, ← TopCat.singularCohomologyRingMap_of,
          ← map_mul, TopCat.singularCohomologyRing_of_mul_of]; rfl
      · have hne : a ≠ j := fun h ↦ hnd.1 (h ▸ hjL)
        rw [Function.update_of_ne hne, mul_assoc, ih hnd.2 hjL]
  exact hL (List.finRange N) (List.nodup_finRange N) (List.mem_finRange j)

private lemma coordTerm_mul_U {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (i j : Fin N) (m : ℕ) :
    coordTerm χ R u N i m * torusSingRingU R u N j =
      ((-1 : ℤ) ^ m) • (torusSingRingU R u N j * coordTerm χ R u N i m) := by
  rw [coordTerm, TopCat.singularCohomologyRingMap_of, torusSingRingU,
    TopCat.singularCohomologyRing_of_mul_of_gradedComm]
  simp only [one_mul]

private lemma list_prod_coordTerm_mul_U {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) (j : Fin N) :
    ∀ (M : List (Fin N)), (∀ i ∈ M, j < i) →
      (M.map fun i ↦ coordTerm χ R u N i (e i)).prod * torusSingRingU R u N j =
        ((-1 : ℤ) ^ ((M.filter fun i ↦ decide (j < i ∧ Odd (e i))).length)) •
          (torusSingRingU R u N j * (M.map fun i ↦ coordTerm χ R u N i (e i)).prod) := by
  classical
  intro M hM
  induction M with
  | nil => simp
  | cons b M ihM =>
    have hjb : j < b := hM b (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, mul_assoc,
      ihM (fun i hi ↦ hM i (List.mem_cons_of_mem b hi)), mul_smul_comm, ← mul_assoc,
      coordTerm_mul_U χ R u N b j (e b), smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    rcases Nat.even_or_odd (e b) with heb | hob
    · have hnot : ¬ Odd (e b) := Nat.not_odd_iff_even.mpr heb
      simp [hnot, heb.neg_one_pow]
    · simp [hjb, hob, hob.neg_one_pow, pow_succ, mul_comm]

private lemma torusSingRingMonomial_mul_U_general {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) (j : Fin N) (r : R)
    (hstep : coordTerm χ R u N j (e j) * torusSingRingU R u N j =
      r • coordTerm χ R u N j (e j + 1)) :
    torusSingRingMonomial χ R u N e * torusSingRingU R u N j =
      (((-1 : ℤ) ^ ((Finset.univ.filter fun i : Fin N ↦ j < i ∧ Odd (e i)).card)) • r) •
        torusSingRingMonomial χ R u N (Function.update e j (e j + 1)) := by
  classical
  have hL : ∀ (L : List (Fin N)), L.Nodup → L.Pairwise (· < ·) → j ∈ L →
      (L.map fun i ↦ coordTerm χ R u N i (e i)).prod * torusSingRingU R u N j =
        (((-1 : ℤ) ^ ((L.filter fun i ↦ decide (j < i ∧ Odd (e i))).length)) • r) •
          (L.map fun i ↦ coordTerm χ R u N i (Function.update e j (e j + 1) i)).prod := by
    intro L hnd hpw hj
    induction L with
    | nil => cases hj
    | cons a L ih =>
      rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hj with hja | hjL
      · subst hja
        have hupdL : L.map (fun i ↦ coordTerm χ R u N i (Function.update e j (e j + 1) i)) =
            L.map (fun i ↦ coordTerm χ R u N i (e i)) :=
          List.map_congr_left fun i hi ↦ by
            have hne : i ≠ j := fun h ↦ hnd.1 (h ▸ hi); simp [Function.update_of_ne hne]
        have hfilt_j : ((j :: L).filter fun i ↦ decide (j < i ∧ Odd (e i))) =
            L.filter fun i ↦ decide (j < i ∧ Odd (e i)) := by simp
        rw [hupdL, hfilt_j, mul_assoc, list_prod_coordTerm_mul_U χ R u N e j L hpw.1,
          mul_smul_comm, ← mul_assoc, Function.update_self, hstep, smul_mul_assoc, smul_assoc]
      · have haj : a < j := hpw.1 j hjL
        have hfilt_a : ((a :: L).filter fun i ↦ decide (j < i ∧ Odd (e i))) =
            L.filter fun i ↦ decide (j < i ∧ Odd (e i)) := by simp [not_lt_of_gt haj]
        rw [Function.update_of_ne (ne_of_lt haj), hfilt_a, mul_assoc, ih hnd.2 hpw.2 hjL,
          mul_smul_comm]
  have hmain := hL (List.finRange N) (List.nodup_finRange N)
    (List.pairwise_lt_finRange N) (List.mem_finRange j)
  have hcard : ((List.finRange N).filter fun i ↦ decide (j < i ∧ Odd (e i))).length =
      (Finset.univ.filter fun i : Fin N ↦ j < i ∧ Odd (e i)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext i; simp
  simpa only [torusSingRingMonomial, coordTerm, hcard] using hmain

/-- Multiplying a singular torus monomial by `torusSingRingU j` when `Even (e j)` inserts `u_j`
with Koszul sign `(-1)^#{i > j | Odd (e i)}` (`\label{thm:sct-tsb-mon-mul}`). -/
theorem torusSingRingMonomial_mul_U_of_even {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    (u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1)
    (N : ℕ) (e : Fin N → ℕ) (j : Fin N) (hej : Even (e j)) :
    torusSingRingMonomial χ R u N e * torusSingRingU R u N j =
      ((-1 : ℤ) ^ ((Finset.univ.filter fun i : Fin N ↦ j < i ∧ Odd (e i)).card)) •
        torusSingRingMonomial χ R u N (Function.update e j (e j + 1)) := by
  have hstep : coordTerm χ R u N j (e j) * torusSingRingU R u N j =
      (1 : R) • coordTerm χ R u N j (e j + 1) := by
    rw [one_smul]
    obtain ⟨k, hk⟩ := hej
    have hej' : e j = 2 * k := by omega
    rw [coordTerm, coordTerm, hej', of_cyclicSingGen_two_mul, of_cyclicSingGen_two_mul_add_one,
      map_mul, map_pow, TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of]
    exact ((commute_torusSingRingT χ R N j _).pow_left k).eq
  simpa only [smul_assoc, one_smul] using torusSingRingMonomial_mul_U_general χ R u N e j 1 hstep

/-- Multiplying a singular torus monomial by `torusSingRingU j` when `Odd (e j)` converts
`u_j * u_j = c • t_j`, replacing `e j` by `e j + 1` (EVEN!) and dropping `oddCount` by `1`
(`\label{thm:sct-tsb-mon-mul}`). -/
theorem torusSingRingMonomial_mul_U_of_odd {C : Type} [Group C] (χ : C →* Circle) (R : Type)
    [CommRing R]
    {u : (TopCat.of (classifyingSpace C)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 1} {c : R}
    (hsq : DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 u *
      DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 1 u =
      c • DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) m : Type)) 2 (cyclicLineChernMod χ R))
    (N : ℕ) (e : Fin N → ℕ) (j : Fin N) (hoj : Odd (e j)) :
    torusSingRingMonomial χ R u N e * torusSingRingU R u N j =
      (((-1 : ℤ) ^ ((Finset.univ.filter fun i : Fin N ↦ j < i ∧ Odd (e i)).card)) • c) •
        torusSingRingMonomial χ R u N (Function.update e j (e j + 1)) := by
  refine torusSingRingMonomial_mul_U_general χ R u N e j c ?_
  obtain ⟨k, hk⟩ := hoj
  have hej1 : e j + 1 = 2 * (k + 1) := by omega
  rw [coordTerm, coordTerm, hej1, of_cyclicSingGen_two_mul, hk, of_cyclicSingGen_two_mul_add_one,
    map_mul, map_pow, map_pow, TopCat.singularCohomologyRingMap_of,
    TopCat.singularCohomologyRingMap_of]
  change (torusSingRingU R u N j * (torusSingRingT χ R N j) ^ k) * torusSingRingU R u N j =
    c • (torusSingRingT χ R N j) ^ (k + 1)
  rw [mul_assoc, ((commute_torusSingRingT χ R N j _).pow_left k).eq, ← mul_assoc,
    torusSingRingU_mul_self χ R hsq N j, smul_mul_assoc, ← pow_succ']

end TorusSingularKunneth

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusSingBasis` on `ℤˣ` (`\label{prop:sct-tsb-ground}`). -/
theorem ground_and_sharpness_torusSingBasis :
    Module.finrank (ZMod 2)
        ((TopCat.of (classifyingSpace ℤˣ)).singularCohomology
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) = 1 ∧
      Subsingleton ((TopCat.of (classifyingSpace ℤˣ)).singularCohomology mZ ℤ mZ 3) := by
  have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨finrank_singularCohomology_cyclic (C := ℤˣ) (ℓ := 2) (by rw [hcard]) 2,
    subsingleton_singularCohomology_cyclic_odd_int (C := ℤˣ) 1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis
