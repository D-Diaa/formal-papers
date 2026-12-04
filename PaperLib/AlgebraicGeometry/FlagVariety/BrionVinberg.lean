/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.Basic
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic.GenericTransitivity
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.Sl2Witness
import PaperLib.Meta.Megatheorem

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Brion–Vinberg Orbit-Finiteness Theorem for Multiple Flag Varieties

This module declares the Brion–Vinberg–Knop finite Borel-orbit theorem for multiple flag
varieties of split semisimple Chevalley groups (`TauCeti.DynkinType.ChevalleyDatum`) as a
canonical `megatheorem`, together with its `@[megatheorem_corollary]` consequences for
double-flag sphericity and diagonal flag-tuple orbit finiteness, and unmarked base-case and
hypothesis-sharpness theorems proved under standard Lean axioms.

## Main results

All declarations below live in `PaperLib.AlgebraicGeometry.FlagVariety`:
- Canonical `megatheorem`:
  - `brion_vinberg_multipleFlag_finite_borel_orbits`: over an algebraically closed field $K$
    of arbitrary characteristic, if $B(K)$ has a dense Zariski-open diagonal orbit on a multiple
    flag variety $\prod_{a \in \mathrm{Fin}\, m} G_D(K) / P_{J(a)}(K)$, then $B(K)$ has only
    finitely many diagonal orbits.
- `@[megatheorem_corollary]` consequences:
  - `isSphericalDoubleFlag_of_hasOpenBorelDoubleFlagOrbit`,
  - `finite_tripleFlagOrbit_of_hasOpenBorelDoubleFlagOrbit`,
  - `finite_multipleFlagOrbit_of_hasOpenBorelMultipleFlagOrbit`,
  - `finite_flagTupleOrbit_succ_of_hasOpenBorelMultipleFlagOrbit`.
- Unmarked base-case and sharpness theorems (proved under standard Lean axioms):
  - `finite_multipleFlagOrbit_zero`: empty product ($m = 0$) base case over any field.
  - `finite_multipleFlagOrbit_of_finite`: finite-field base case for arbitrary $m$ and $J$.
  - `sl2_doubleCompleteFlag_hasOpenBorelOrbit_and_finite`: non-degenerate $\mathrm{SL}_2$ double
    complete flag base case over any algebraically closed field.
  - `sl2_tripleCompleteFlag_not_hasOpenBorelOrbit_and_infinite`: sharpness counterexample
    showing that dropping the dense open-orbit hypothesis yields infinitely many $B(K)$-orbits on
    the $\mathrm{SL}_2$ triple complete flag space over every infinite (in particular algebraically
    closed) field.

## References

- M. Brion, *Quelques propriétés des espaces homogènes sphériques*, Manuscripta Math. 55 (1986),
  191–198, Corollaire 1, DOI: 10.1007/BF01168684.
- È. B. Vinberg, *Complexity of actions of reductive groups*, Funct. Anal. Appl. 20 (1986), 1–11,
  Theorem 2, DOI: 10.1007/BF01077308.
- F. Knop, *On the set of orbits for a Borel subgroup*, Comment. Math. Helv. 70 (1995), 285–309,
  Theorem 2.6, DOI: 10.1007/BF02566009.
- D. A. Timashev, *Homogeneous Spaces and Equivariant Embeddings*, Encyclopaedia Math. Sci. 138,
  Springer, Berlin, 2011, DOI: 10.1007/978-3-642-18399-7.
-/

public section

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace PaperLib.AlgebraicGeometry.FlagVariety

/-! ### Brion–Vinberg Orbit-Finiteness Theorem for Multiple Flag Varieties -/

section MultipleFlagBrionVinberg

/-- **Brion–Vinberg–Knop orbit-finiteness theorem for multiple flag varieties**
(M. Brion, *Quelques propriétés des espaces homogènes sphériques*, Manuscripta Math. 55 (1986),
191–198, Corollaire 1; È. B. Vinberg, *Complexity of actions of reductive groups*, Funct. Anal.
Appl. 20 (1986), 1–11, Theorem 2; F. Knop, *On the set of orbits for a Borel subgroup*, Comment.
Math. Helv. 70 (1995), 285–309, Theorem 2.6): over an algebraically closed field $K$ of arbitrary
characteristic, if the Borel subgroup $B(K)$ of a split semisimple Chevalley group $G_D(K)$ has a
dense open diagonal orbit on the multiple flag space
$\prod_{a \in \mathrm{Fin}\, m} G_D(K) / P_{J(a)}(K)$ in the Zariski quotient topology, then $B(K)$
has finitely many diagonal orbits on that multiple flag space. -/
megatheorem brion_vinberg_multipleFlag_finite_borel_orbits
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K]
    {m : ℕ} {J : Fin m → Set (Fin t.rank)}
    (h : HasOpenBorelMultipleFlagOrbit D K J) :
    Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
      (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)))

/-- Over an algebraically closed field $K$, if the Borel subgroup $B(K)$ has a dense open diagonal
orbit on the double flag space $(G_D(K) / P_I(K)) \times (G_D(K) / P_J(K))$, then the double flag
space is spherical (has finitely many $B(K)$-orbits). -/
@[megatheorem_corollary]
theorem isSphericalDoubleFlag_of_hasOpenBorelDoubleFlagOrbit
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K] {I J : Set (Fin t.rank)}
    (h : HasOpenBorelDoubleFlagOrbit D K I J) :
    IsSphericalDoubleFlag D K I J := by
  have hfin : Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
      (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a))) :=
    brion_vinberg_multipleFlag_finite_borel_orbits D
      ((hasOpenBorelDoubleFlagOrbit_iff_multipleFlag D K I J).mp h)
  let φ : (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) →
      (D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J) :=
    fun f ↦ (f 0, f 1)
  let q : MulAction.orbitRel.Quotient (D.borelSubgroup K)
        (∀ a : Fin 2, D.points K ⧸ D.standardParabolic K (![I, J] a)) →
      MulAction.orbitRel.Quotient (D.borelSubgroup K)
        ((D.points K ⧸ D.standardParabolic K I) × (D.points K ⧸ D.standardParabolic K J)) :=
    Quotient.lift (fun f ↦ Quotient.mk'' (φ f)) fun _ g ⟨b, hb⟩ ↦
      Quotient.sound' ⟨b, congrArg φ hb⟩
  refine ⟨inferInstance, Finite.of_surjective q fun c ↦ ?_⟩
  induction c using Quotient.inductionOn' with
  | h p =>
    refine ⟨Quotient.mk'' (fun a ↦ match a with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2), rfl⟩

/-- Over an algebraically closed field $K$, if the Borel subgroup $B(K)$ has a dense open diagonal
orbit on $(G_D(K) / P_J(K)) \times (G_D(K) / P_J(K))$, then $G_D(K)$ has finitely many diagonal
orbits on the triple flag space $(G_D(K) / P_J(K))^3$. -/
@[megatheorem_corollary]
theorem finite_tripleFlagOrbit_of_hasOpenBorelDoubleFlagOrbit
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K] {J : Set (Fin t.rank)}
    (h : HasOpenBorelDoubleFlagOrbit D K J J) :
    Finite (MulAction.orbitRel.Quotient (D.points K)
      (Fin 3 → D.points K ⧸ D.standardParabolic K J)) :=
  finite_tripleFlagOrbit_of_isSphericalDoubleFlag D
    (isSphericalDoubleFlag_of_hasOpenBorelDoubleFlagOrbit D h)

/-- Over an algebraically closed field $K$, if the Borel subgroup $B(K)$ has a dense open diagonal
orbit on $\prod_{a \in \mathrm{Fin}\, m} G_D(K) / P_{J(a)}(K)$, then for every standard parabolic
index set $I$, the group $G_D(K)$ has finitely many diagonal orbits on
$(G_D(K) / P_I(K)) \times \prod_{a \in \mathrm{Fin}\, m} G_D(K) / P_{J(a)}(K)$. -/
@[megatheorem_corollary]
theorem finite_multipleFlagOrbit_of_hasOpenBorelMultipleFlagOrbit
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K]
    (I : Set (Fin t.rank)) {m : ℕ} {J : Fin m → Set (Fin t.rank)}
    (h : HasOpenBorelMultipleFlagOrbit D K J) :
    Finite (MulAction.orbitRel.Quotient (D.points K)
      ((D.points K ⧸ D.standardParabolic K I) ×
        (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a)))) :=
  finite_flagProdOrbit_of_finite_borelOrbit D I
    (brion_vinberg_multipleFlag_finite_borel_orbits D h)

/-- Over an algebraically closed field $K$, if the Borel subgroup $B(K)$ has a dense open diagonal
orbit on $(G_D(K) / P_J(K))^m$, then $G_D(K)$ has finitely many diagonal orbits on
$(G_D(K) / P_J(K))^{m + 1}$. -/
@[megatheorem_corollary]
theorem finite_flagTupleOrbit_succ_of_hasOpenBorelMultipleFlagOrbit
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [IsAlgClosed K]
    {m : ℕ} {J : Set (Fin t.rank)}
    (h : HasOpenBorelMultipleFlagOrbit D K (fun _ : Fin m ↦ J)) :
    Finite (MulAction.orbitRel.Quotient (D.points K)
      (Fin (m + 1) → D.points K ⧸ D.standardParabolic K J)) := by
  have hprod := finite_multipleFlagOrbit_of_hasOpenBorelMultipleFlagOrbit D J h
  let φ : (D.points K ⧸ D.standardParabolic K J) ×
        (Fin m → D.points K ⧸ D.standardParabolic K J) →
      (Fin (m + 1) → D.points K ⧸ D.standardParabolic K J) :=
    fun p ↦ Fin.cons p.1 p.2
  have hφ : ∀ (g : D.points K) p, g • φ p = φ (g • p) := fun g p ↦ by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  let q : MulAction.orbitRel.Quotient (D.points K)
        ((D.points K ⧸ D.standardParabolic K J) ×
          (Fin m → D.points K ⧸ D.standardParabolic K J)) →
      MulAction.orbitRel.Quotient (D.points K)
        (Fin (m + 1) → D.points K ⧸ D.standardParabolic K J) :=
    Quotient.lift (fun p ↦ Quotient.mk'' (φ p)) fun _ p ⟨g, hg⟩ ↦
      Quotient.sound' ⟨g, (hφ g p).trans (congrArg φ hg)⟩
  refine Finite.of_surjective q fun c ↦ ?_
  induction c using Quotient.inductionOn' with
  | h x =>
    refine ⟨Quotient.mk'' (x 0, fun i ↦ x i.succ), ?_⟩
    change Quotient.mk'' (φ (x 0, fun i ↦ x i.succ)) = Quotient.mk'' x
    congr 1
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

end MultipleFlagBrionVinberg

/-! ### Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Empty-product base case ($m = 0$) of Brion–Vinberg orbit finiteness under standard Lean
axioms: for every Chevalley datum `D` and every field `K`, the Borel subgroup `B(K)` has finitely
many orbits (a unique orbit) on the empty multiple flag product. -/
theorem finite_multipleFlagOrbit_zero
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] (J : Fin 0 → Set (Fin t.rank)) :
    Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
      (∀ a : Fin 0, D.points K ⧸ D.standardParabolic K (J a))) :=
  Quotient.finite _

/-- Finite-field base case of Brion–Vinberg orbit finiteness under standard Lean axioms: over any
finite field `K`, the Borel subgroup `B(K)` has finitely many diagonal orbits on every multiple
flag space $\prod_{a \in \mathrm{Fin}\, m} G_D(K) / P_{J(a)}(K)$. -/
theorem finite_multipleFlagOrbit_of_finite
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    {K : Type u} [Field K] [Finite K]
    {m : ℕ} (J : Fin m → Set (Fin t.rank)) :
    Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
      (∀ a : Fin m, D.points K ⧸ D.standardParabolic K (J a))) := by
  have : Finite (D.points K) := Subtype.finite
  exact Quotient.finite _

/-- Non-degenerate base case under standard Lean axioms: over any algebraically closed field $K$,
the canonical $\mathrm{SL}_2$ Chevalley datum has a dense open diagonal Borel orbit and finitely
many diagonal Borel orbits (in fact $5$) on the double complete flag space
$(\mathrm{SL}_2(K) / B(K))^2$. -/
theorem sl2_doubleCompleteFlag_hasOpenBorelOrbit_and_finite
    {K : Type u} [Field K] [IsAlgClosed K] :
    HasOpenBorelMultipleFlagOrbit sl2ChevalleyDatum K
        (fun _ : Fin 2 ↦ (∅ : Set (Fin (DynkinType.A 1).rank))) ∧
      Finite (MulAction.orbitRel.Quotient
        (sl2ChevalleyDatum.borelSubgroup K)
        (Fin 2 → sl2ChevalleyDatum.points K ⧸
          sl2ChevalleyDatum.standardParabolic K ∅)) := by
  let D := sl2ChevalleyDatum
  have hJ : (fun _ : Fin 2 ↦ (∅ : Set (Fin (DynkinType.A 1).rank))) = ![∅, ∅] := by
    ext a; fin_cases a <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hJ]
    exact (hasOpenBorelDoubleFlagOrbit_iff_multipleFlag D K ∅ ∅).mp
      (sl2ChevalleyDatum_hasOpenBorelDoubleFlagOrbit K)
  · have hsph : IsSphericalDoubleFlag D K ∅ ∅ :=
      sl2ChevalleyDatum_isSphericalDoubleFlag K
    let φ : (D.points K ⧸ D.standardParabolic K ∅) × (D.points K ⧸ D.standardParabolic K ∅) →
        (Fin 2 → D.points K ⧸ D.standardParabolic K ∅) :=
      fun p a ↦ match a with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    have hφ : ∀ (b : D.borelSubgroup K) p, b • φ p = φ (b • p) := fun b p ↦ by
      ext a; fin_cases a <;> rfl
    let q : MulAction.orbitRel.Quotient (D.borelSubgroup K)
          ((D.points K ⧸ D.standardParabolic K ∅) × (D.points K ⧸ D.standardParabolic K ∅)) →
        MulAction.orbitRel.Quotient (D.borelSubgroup K)
          (Fin 2 → D.points K ⧸ D.standardParabolic K ∅) :=
      Quotient.lift (fun p ↦ Quotient.mk'' (φ p)) fun _ p ⟨b, hb⟩ ↦
        Quotient.sound' ⟨b, (hφ b p).trans (congrArg φ hb)⟩
    have : Finite (MulAction.orbitRel.Quotient (D.borelSubgroup K)
        ((D.points K ⧸ D.standardParabolic K ∅) × (D.points K ⧸ D.standardParabolic K ∅))) :=
      hsph.2
    refine Finite.of_surjective q fun c ↦ ?_
    induction c using Quotient.inductionOn' with
    | h f =>
      refine ⟨Quotient.mk'' (f 0, f 1), ?_⟩
      change Quotient.mk'' (φ (f 0, f 1)) = Quotient.mk'' f
      congr 1; ext a; fin_cases a <;> rfl

/-- Sharpness of the open-orbit hypothesis under standard Lean axioms: over any infinite field $K$
(in particular every algebraically closed field $K$), the Borel subgroup of $\mathrm{SL}_2(K)$
does not have a dense open diagonal orbit on the triple complete flag space
$(\mathrm{SL}_2(K) / B(K))^3$, and indeed has infinitely many diagonal orbits on it. -/
theorem sl2_tripleCompleteFlag_not_hasOpenBorelOrbit_and_infinite
    {K : Type u} [Field K] [Infinite K] :
    ¬ HasOpenBorelMultipleFlagOrbit sl2ChevalleyDatum K
        (fun _ : Fin 3 ↦ (∅ : Set (Fin (DynkinType.A 1).rank))) ∧
      Infinite (MulAction.orbitRel.Quotient
        (sl2ChevalleyDatum.borelSubgroup K)
        (Fin 3 → sl2ChevalleyDatum.points K ⧸
          sl2ChevalleyDatum.standardParabolic K ∅)) := by
  classical
  refine ⟨sl2ChevalleyDatum_not_hasOpenBorelTripleFlagOrbit K, ?_⟩
  let e := sl2FlagEquivOnePoint K
  let pt : K → (Fin 3 → sl2ChevalleyDatum.points K ⧸
      sl2ChevalleyDatum.standardParabolic K ∅) :=
    fun c a ↦ match a with
      | ⟨0, _⟩ => e.symm ((0 : K) : OnePoint K)
      | ⟨1, _⟩ => e.symm ((1 : K) : OnePoint K)
      | ⟨2, _⟩ => e.symm (c : OnePoint K)
  refine Infinite.of_injective
    (fun c : K ↦ (Quotient.mk'' (pt c) :
      MulAction.orbitRel.Quotient (sl2ChevalleyDatum.borelSubgroup K)
        (Fin 3 → sl2ChevalleyDatum.points K ⧸
          sl2ChevalleyDatum.standardParabolic K ∅))) ?_
  intro c₁ c₂ hq
  obtain ⟨b, hb⟩ := Quotient.exact' hq
  set gSL := sl2PointsMulEquivSL2 K b.1
  set M : Matrix (Fin 2) (Fin 2) K := (gSL : Matrix (Fin 2) (Fin 2) K)
  have hM10 : M 1 0 = 0 :=
    (sl2ChevalleyDatum_mem_borelSubgroup_iff K b.1).mp b.2
  have hdet : M 0 0 * M 1 1 = 1 := by
    have hd : M.det = 1 := gSL.prop
    rw [Matrix.det_fin_two, hM10, mul_zero, sub_zero] at hd
    exact hd
  have hM11 : M 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hact : ∀ z : K,
      Matrix.SpecialLinearGroup.toGL gSL • (z : OnePoint K) =
        (((M 0 0 * z + M 0 1) / M 1 1 : K) : OnePoint K) := by
    intro z
    rw [OnePoint.smul_some_eq_ite]
    change (if M 1 0 * z + M 1 1 = 0 then _ else
      (((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) : K) : OnePoint K)) = _
    simp [hM10, hM11]
  have hcoord : ∀ (i : Fin 3),
      sl2FlagEquivOnePoint K (b.1 • pt c₂ i) =
        sl2FlagEquivOnePoint K (pt c₁ i) :=
    fun i ↦ congrArg (sl2FlagEquivOnePoint K) (congrFun hb i)
  have h0 : (M 0 0 * 0 + M 0 1) / M 1 1 = 0 := by
    have h := hcoord 0
    rw [sl2FlagEquivOnePoint_smul] at h
    dsimp only [pt, e] at h
    simp only [Equiv.apply_symm_apply] at h
    rw [show sl2PointsMulEquivSL2 K b.1 = gSL from rfl, hact] at h
    exact OnePoint.coe_eq_coe.mp h
  have hM01 : M 0 1 = 0 := by
    simpa [div_eq_zero_iff, hM11] using h0
  have h1 : (M 0 0 * 1 + M 0 1) / M 1 1 = 1 := by
    have h := hcoord 1
    rw [sl2FlagEquivOnePoint_smul] at h
    dsimp only [pt, e] at h
    simp only [Equiv.apply_symm_apply] at h
    rw [show sl2PointsMulEquivSL2 K b.1 = gSL from rfl, hact] at h
    exact OnePoint.coe_eq_coe.mp h
  have hM00 : M 0 0 = M 1 1 := by
    rw [mul_one, hM01, add_zero, div_eq_one_iff_eq hM11] at h1
    exact h1
  have h2 : (M 0 0 * c₂ + M 0 1) / M 1 1 = c₁ := by
    have h := hcoord 2
    rw [sl2FlagEquivOnePoint_smul] at h
    dsimp only [pt, e] at h
    simp only [Equiv.apply_symm_apply] at h
    rw [show sl2PointsMulEquivSL2 K b.1 = gSL from rfl, hact] at h
    exact OnePoint.coe_eq_coe.mp h
  rw [hM00, hM01, add_zero, mul_div_cancel_left₀ c₂ hM11] at h2
  exact h2.symm

-- Non-vacuity check on a concrete algebraically closed field (`AlgebraicClosure ℚ`):
example :
    HasOpenBorelMultipleFlagOrbit sl2ChevalleyDatum (AlgebraicClosure ℚ)
      (fun _ : Fin 2 ↦ (∅ : Set (Fin (DynkinType.A 1).rank))) :=
  (sl2_doubleCompleteFlag_hasOpenBorelOrbit_and_finite (K := AlgebraicClosure ℚ)).1

end BaseCasesAndSharpness

end PaperLib.AlgebraicGeometry.FlagVariety
