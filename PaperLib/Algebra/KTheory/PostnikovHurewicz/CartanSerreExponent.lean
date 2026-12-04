/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.PostnikovHurewicz.SerreFibrationBounds
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion
public import TauCeti.AlgebraicTopology.SerreClass.Torsion
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Circle.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Exponent
import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.ClassifyingSpace.Torsion
import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Cartan–Serre Bounded-Exponent Homology of Eilenberg–MacLane Spaces

Following J.-P. Serre (*Ann. of Math.* (2) **58** (1953), 258–294, Ch. II–III) and H. Cartan
(*Séminaire Henri Cartan* **7** (1954/55)), this module develops under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) quantitative torsion, exponent, finiteness, and
exactness results for the singular homology of Eilenberg–MacLane spaces `K(A, n)` directly on
`TauCeti`:

1. **Closed-Form Cartan–Serre Exponent**:
   If an abelian group `A` satisfies `e • a = 0` for all `a : A`, then for every `n ≥ 1`, every
   `K(A, n)` space `X`, and every degree `r ≥ 1`, the integral singular homology `H_r(X; ℤ)` is
   annihilated by `emExponent e n r = e ^ Nat.choose (r - 1) (n - 1)` (with `H_r(X; ℤ) = 0` for
   `1 ≤ r < n`), proved by induction on `n` via the path-loop fibration
   `K(A, n - 1) → PK(A, n) → K(A, n)` and `SerreFibrationBounds`.
2. **Serre Class Closure and Coefficient Acyclicity**:
   `isKilledBySomePower_emSpace_singularHomology`, `isTorsion_emSpace_singularHomology`,
   `subsingleton_emSpace_singularHomology_of_forall_isUnit_addOrderOf`, and
   `subsingleton_emSpace_rat_singularHomology_of_isTorsion`.
3. **Finiteness of `H_r(K(A, 1); ℤ)` for Finite Abelian `A`**:
   `finite_emSpace_one_singularHomology_of_finite` proves by structure decomposition into cyclic
   factors and the integral Künneth sequence that every positive-degree integral homology group of
   `K(A, 1)` is finite whenever `A` is finite.
4. **Exact Homology of `K(ℤ, 1)` and `K(ℤ, 2)` and Sharpness Counterexamples**:
   `emSpace_int_one_singularHomology_zero_of_ge_two` proves `H_r(K(ℤ, 1); ℤ) = 0` for `r ≥ 2`;
   `nonempty_emSpace_int_two_singularHomology_even_iso` and
   `isZero_emSpace_int_two_singularHomology_odd` establish `H_{2i}(K(ℤ, 2); R) ≅ R` and
   `H_{2i+1}(K(ℤ, 2); R) = 0` via `killHomotopyGroups (2 * N + 1) (ComplexProjectiveSpace N)`;
   `not_exists_nsmul_emSpace_int_two_h4_eq_zero` shows `H_4(K(ℤ, 2); ℤ) ≅ ℤ` is killed by no
   positive integer, and `not_universal_exponent_emSpace_double_degree` shows via
   `K(ℤ/p × ℤ/p, n)` and the Künneth monomorphism that no exponent independent of `exp(A)` can
   annihilate `H_{2n}(K(A, n); ℤ)`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Set Metric
open PaperLib.Algebra.KTheory.PostnikovHurewicz.SerreFibrationBounds
open scoped BigOperators Topology.Homotopy MonoidalCategory

namespace PaperLib.Algebra.KTheory.PostnikovHurewicz.CartanSerreExponent

/-! ### 1. Cartan–Serre Binomial Exponents and Low-Degree Identification -/

/-- Closed-form Cartan–Serre binomial exponent power `C(r - 1, n - 1)` for `1 ≤ n ≤ r`, and `0`
otherwise (`\label{def:ph-cse-exp}`). -/
@[expose] def emTorsionPower (n r : ℕ) : ℕ :=
  if 1 ≤ n ∧ n ≤ r then Nat.choose (r - 1) (n - 1) else 0

/-- Universal Eilenberg–MacLane integral homology annihilating exponent `e ^ emTorsionPower n r`
(`\label{def:ph-cse-exp}`). -/
@[expose] def emExponent (e n r : ℕ) : ℕ :=
  e ^ emTorsionPower n r

/-- Explicit binomial evaluation `emTorsionPower n r = Nat.choose (r - 1) (n - 1)` for
`1 ≤ n ≤ r` (`\label{prop:ph-cse-exp}`). -/
theorem emTorsionPower_of_le {n r : ℕ} (hn : 1 ≤ n) (hr : n ≤ r) :
    emTorsionPower n r = Nat.choose (r - 1) (n - 1) := by
  simp [emTorsionPower, hn, hr]

/-- Unfolding identity `emExponent e n r = e ^ emTorsionPower n r` (`\label{prop:ph-cse-exp}`). -/
theorem emExponent_eq (e n r : ℕ) : emExponent e n r = e ^ emTorsionPower n r :=
  rfl

/-- Degree-one normalization `emTorsionPower 1 r = 1` for `1 ≤ r` (`\label{prop:ph-cse-exp}`). -/
@[simp]
theorem emTorsionPower_one {r : ℕ} (hr : 1 ≤ r) : emTorsionPower 1 r = 1 := by
  simp [emTorsionPower, hr]

/-- Diagonal normalization `emTorsionPower n n = 1` for `1 ≤ n` (`\label{prop:ph-cse-exp}`). -/
@[simp]
theorem emTorsionPower_self {n : ℕ} (hn : 1 ≤ n) : emTorsionPower n n = 1 := by
  simp [emTorsionPower, hn]

/-- Below-degree vanishing `emTorsionPower n r = 0` for `r < n` (`\label{prop:ph-cse-exp}`). -/
theorem emTorsionPower_of_lt {n r : ℕ} (h : r < n) : emTorsionPower n r = 0 := by
  simp [emTorsionPower, not_le.mpr h]

/-- Positivity `1 ≤ emExponent e n r` whenever `1 ≤ e` (`\label{prop:ph-cse-exp}`). -/
theorem one_le_emExponent {e : ℕ} (he : 1 ≤ e) (n r : ℕ) : 1 ≤ emExponent e n r :=
  Nat.one_le_pow _ e he

/-- Hockey-stick sum identity: `∑ q ∈ Icc 1 (r - 1), emTorsionPower n q = emTorsionPower (n + 1) r`
for `1 ≤ n` and `n + 1 ≤ r` (`\label{prop:ph-cse-exp}`). -/
theorem sum_emTorsionPower_eq {n r : ℕ} (hn : 1 ≤ n) (hr : n + 1 ≤ r) :
    ∑ q ∈ Finset.Icc 1 (r - 1), emTorsionPower n q = emTorsionPower (n + 1) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d, rfl⟩ : ∃ d, r = d + (m + 2) := ⟨r - (m + 2), by omega⟩
  have hgoal : emTorsionPower (m + 2) (d + (m + 2)) = Nat.choose (d + m + 1) (m + 1) := by
    have h1 : 1 ≤ m + 2 ∧ m + 2 ≤ d + (m + 2) := ⟨by omega, by omega⟩
    simp only [emTorsionPower, h1, and_self, ↓reduceIte]
    have hs1 : d + (m + 2) - 1 = d + m + 1 := by omega
    have hs2 : m + 2 - 1 = m + 1 := by omega
    rw [hs1, hs2]
  rw [hgoal]
  have hrec : ∀ t : ℕ,
      ∑ q ∈ Finset.Icc 1 (t + m + 1), emTorsionPower (m + 1) q =
        Nat.choose (t + m + 1) (m + 1) := by
    intro t
    induction t with
    | zero =>
      have hsplit : Finset.Icc 1 (0 + m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot]
      have hzero : ∑ q ∈ Finset.Icc 1 m, emTorsionPower (m + 1) q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ emTorsionPower_of_lt (by
          have := (Finset.mem_Icc.mp hq).2
          omega)
      rw [hzero, add_zero, emTorsionPower_self (by omega), zero_add, Nat.choose_self]
    | succ t iht =>
      have hsplit : Finset.Icc 1 (t + 1 + m + 1) =
          insert (t + 1 + m + 1) (Finset.Icc 1 (t + m + 1)) := by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : t + 1 + m + 1 ∉ Finset.Icc 1 (t + m + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot, iht]
      have htop : emTorsionPower (m + 1) (t + 1 + m + 1) = Nat.choose (t + m + 1) m := by
        have h1 : 1 ≤ m + 1 ∧ m + 1 ≤ t + 1 + m + 1 := ⟨by omega, by omega⟩
        simp only [emTorsionPower, h1, and_self, ↓reduceIte]
        have hs1 : t + 1 + m + 1 - 1 = t + m + 1 := by omega
        have hs2 : m + 1 - 1 = m := by omega
        rw [hs1, hs2]
      rw [htop, show t + 1 + m + 1 = (t + m + 1) + 1 by omega]
      exact (Nat.choose_succ_succ (t + m + 1) m).symm
  rw [show d + (m + 2) - 1 = d + m + 1 by omega]
  exact hrec d

/-- Below-degree integral homology vanishing of any `K(G, n)` space: `H_r(X; ℤ) = 0` for
`1 ≤ r < n` (`\label{prop:ph-cse-low}`). -/
theorem isZero_emSpace_singularHomology_of_lt {G : Type} [Group G] {n : ℕ} [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace G n X x) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :=
  TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of X)
    (n := n) (x := x) (fun k hk ↦ hX.subsingleton_homotopyGroup hk.ne) ℤ (by omega) hrn

/-- Hurewicz identification `H_n(K(A, n); ℤ) ≃+ A` for `n ≥ 2` (`\label{prop:ph-cse-low}`). -/
@[expose] def emSpaceSingularHomologySelfAddEquiv {A : Type} [AddCommGroup A] {n : ℕ}
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (n + 2) X x) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ A :=
  (HomotopyGroup.hurewiczAddEquiv (X := X) (x := x) (n := n) fun _ hk ↦
    hX.subsingleton_homotopyGroup hk.ne).symm.trans
    (Classical.choice hX.nonempty_homotopyGroupMulEquiv).toAdditive

/-! ### 2. Cartan–Serre Bounded-Exponent, Serre-Class, and Acyclicity Theorems -/

private theorem subsingleton_of_isZero_modCat_ring {R : Type} [CommRing R]
    {M : ModuleCat.{0} R} (hM : IsZero M) : Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have h0 : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  have hx : x = 0 := by
    have h1 := congrArg (fun φ : M ⟶ M ↦ φ.hom x) h0
    simpa using h1
  have hy : y = 0 := by
    have h1 := congrArg (fun φ : M ⟶ M ↦ φ.hom y) h0
    simpa using h1
  exact hx.trans hy.symm

private theorem isZero_of_subsingleton_modCat_ring {R : Type} [CommRing R]
    {M : ModuleCat.{0} R} (hM : Subsingleton M) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  ext x
  exact @Subsingleton.elim _ hM _ _

private theorem mappingPath_emSpace_step {A : Type} [AddCommGroup A] {m : ℕ}
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 2) X x) :
    let p : TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id X) x) ⟶ TopCat.of X :=
      TopCat.ofHom (TauCeti.MappingPathFiber.proj _ x)
    TauCeti.TopCat.serreFibrations p ∧
    (∀ b : X, PathConnectedSpace (p.fiber b)) ∧
    (∀ b : X, ∃ y, TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) (p.fiber b) y) := by
  have _ : PathConnectedSpace X := hX.pathConnectedSpace
  let p : TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id X) x) ⟶ TopCat.of X :=
    TopCat.ofHom (TauCeti.MappingPathFiber.proj _ x)
  have hp : TauCeti.TopCat.serreFibrations p :=
    (TauCeti.MappingPathFiber.isHurewiczFibration_proj.{0} _ _).mem_serreFibrations
  have hfibEM : ∀ b : X, ∃ y,
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) (p.fiber b) y :=
    fun b ↦ hX.exists_fiber_mappingPathFiberProj (ContinuousMap.id X) x b
  exact ⟨hp, fun b ↦ (hfibEM b).choose_spec.pathConnectedSpace, hfibEM⟩

private theorem nsmul_emSpace_one_singularHomology_eq_zero {A : Type} [AddCommGroup A] {e : ℕ}
    (he : ∀ a : A, e • a = 0) {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) 1 X x) {r : ℕ} (hr : 1 ≤ r)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    e • c = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative A) X x :=
    TauCeti.isEilenbergMacLaneSpace_one_iff.mp hX
  obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
  have _ := hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (r' + 1)
  let eqv := (asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (r' + 1)).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))).toLinearEquiv
  obtain ⟨u, rfl⟩ := eqv.surjective c
  rw [← map_nsmul]
  have hdvd : Monoid.exponent (Multiplicative A) ∣ e :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun a ↦
      congrArg Multiplicative.ofAdd (he a.toAdd)
  obtain ⟨q, hq⟩ := hdvd
  have hBG : Monoid.exponent (Multiplicative A) • u = 0 :=
    TauCeti.exponent_nsmul_classifyingSpace_singularHomology_eq_zero ℤ (Multiplicative A) u
  have heu : e • u = 0 := by
    rw [hq, mul_nsmul, hBG, smul_zero]
  rw [heu, map_zero]

private theorem nsmul_emSpace_succ_singularHomology_eq_zero {A : Type} [AddCommGroup A] {e : ℕ}
    (he : ∀ a : A, e • a = 0) :
    ∀ (m : ℕ) {X : Type} [TopologicalSpace X] {x : X},
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) X x →
      ∀ {r : ℕ}, 1 ≤ r →
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X),
        emExponent e (m + 1) r • c = 0 := by
  intro m
  induction m with
  | zero =>
    intro X _ x hX r hr c
    rw [emExponent, emTorsionPower_one hr, pow_one]
    exact nsmul_emSpace_one_singularHomology_eq_zero he hX hr c
  | succ m ih =>
    intro X _ x hX r hr c
    rcases lt_or_ge r (m + 2) with hlt | hge
    · have hsub :=
        subsingleton_of_isZero_modCat_ring (isZero_emSpace_singularHomology_of_lt hX hr hlt)
      exact @Subsingleton.elim _ hsub _ 0
    · obtain ⟨hp, hconn, hfibEM⟩ := mappingPath_emSpace_step hX
      have hfib : ∀ (b : X) (q : ℕ), 1 ≤ q → q ≤ r - 1 →
          ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
            ((TopCat.ofHom (TauCeti.MappingPathFiber.proj (ContinuousMap.id X) x)).fiber b),
            emExponent e (m + 1) q • z = 0 :=
        fun b q hq1 _ z ↦ ih (hfibEM b).choose_spec hq1 z
      have hbase := nsmul_singularHomology_base_eq_zero_of_contractibleSpace hp hconn
        (fun q ↦ emExponent e (m + 1) q) hr hfib c
      have hprod : (∏ q ∈ Finset.Icc 1 (r - 1), emExponent e (m + 1) q) =
          emExponent e (m + 2) r := by
        simp only [emExponent]
        rw [Finset.prod_pow_eq_pow_sum, sum_emTorsionPower_eq (by omega) hge]
      rwa [hprod] at hbase

/-- **Cartan–Serre Bounded-Exponent Theorem for Eilenberg–MacLane Spaces**:
if an abelian group `A` is annihilated by `e : ℕ`, then for every `n ≥ 1`, every Eilenberg–MacLane
space `K(A, n)`, and every degree `r ≥ 1`, the integral singular homology `H_r(K(A, n); ℤ)` is
annihilated by `emExponent e n r = e ^ C(r - 1, n - 1)` (`\label{thm:ph-cse-main}`). -/
theorem nsmul_emSpace_singularHomology_eq_zero {A : Type} [AddCommGroup A] {e : ℕ}
    (he : ∀ a : A, e • a = 0) (n : ℕ) [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) {r : ℕ} (hr : 1 ≤ r)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) :
    emExponent e n r • c = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact nsmul_emSpace_succ_singularHomology_eq_zero he m hX hr c

/-- **Serre's `K(A, n)` Axiom for `AddCommGrpCat.isKilledBySomePower d`**: if `A` is annihilated by
some power of `d`, then for every `n ≥ 1` and `r ≥ 1`, `H_r(K(A, n); ℤ)` lies in
`AddCommGrpCat.isKilledBySomePower d` (`\label{thm:ph-cse-serre-axioms}`). -/
theorem isKilledBySomePower_emSpace_singularHomology {d : ℕ} {A : AddCommGrpCat.{0}}
    (hA : AddCommGrpCat.isKilledBySomePower d A) (n : ℕ) [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) {r : ℕ} (hr : 1 ≤ r) :
    AddCommGrpCat.isKilledBySomePower d (AddCommGrpCat.of
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X))) := by
  obtain ⟨m, hm⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff d A).mp hA
  have he : ∀ a : A, (d ^ m) • a = 0 := fun a ↦ by
    have ha := hm a
    rwa [← Nat.cast_pow, natCast_zsmul] at ha
  refine (AddCommGrpCat.prop_isKilledBySomePower_iff d _).mpr
    ⟨m * emTorsionPower n r, fun c ↦ ?_⟩
  have hc := nsmul_emSpace_singularHomology_eq_zero he n hX hr c
  rw [emExponent, ← pow_mul] at hc
  rwa [← Nat.cast_pow, natCast_zsmul]

private theorem isClosedUnderDiscreteColimits_isTorsion :
    let P : ObjectProperty (ModuleCat.{0} ℤ) :=
      AddCommGrpCat.isTorsion.inverseImage (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)
    ∀ J : Type, P.IsClosedUnderColimitsOfShape (Discrete J) := by
  intro P J
  refine ⟨fun M hM ↦ ?_⟩
  obtain ⟨h⟩ := hM
  refine (AddCommGrpCat.prop_isTorsion_iff _).mpr fun x ↦ ?_
  let S : AddSubgroup M :=
    { carrier := {z : M | IsOfFinAddOrder z}
      zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
      add_mem' := fun ha hb ↦ ha.add hb
      neg_mem' := fun ha ↦ ha.neg }
  have hmem : ∀ j : J, ∀ y : (h.diag.obj ⟨j⟩), (h.ι.app ⟨j⟩).hom y ∈ S := fun j y ↦ by
    have hy : IsOfFinAddOrder y := (AddCommGrpCat.prop_isTorsion_iff _).mp (h.prop_diag_obj ⟨j⟩) y
    obtain ⟨k, hk, hky⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, ?_⟩
    rw [← map_nsmul, hky, map_zero]
  let Q := ModuleCat.of ℤ (M ⧸ S)
  let π : M ⟶ Q := ModuleCat.ofHom
    { toFun := QuotientAddGroup.mk' S
      map_add' := (QuotientAddGroup.mk' S).map_add
      map_smul' := fun r z ↦ by
        have hM : M.isModule = AddCommGroup.toIntModule M := Subsingleton.elim _ _
        change QuotientAddGroup.mk' S
            (@HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) r z) =
          r • QuotientAddGroup.mk' S z
        rw [hM]
        exact map_zsmul (QuotientAddGroup.mk' S) r z }
  have hπ0 : π = 0 := by
    refine h.isColimit.hom_ext fun ⟨j⟩ ↦ ?_
    rw [comp_zero]
    apply ModuleCat.hom_ext
    ext y
    change QuotientAddGroup.mk' S ((h.ι.app ⟨j⟩).hom y) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hmem j y)
  have hqx : QuotientAddGroup.mk' S x = 0 := by
    have h1 := congrArg (fun φ : M ⟶ Q ↦ φ.hom x) hπ0
    exact h1
  exact (QuotientAddGroup.eq_zero_iff x).mp hqx

private theorem isTorsion_emSpace_succ_singularHomology {A : AddCommGrpCat.{0}}
    (hA : AddCommGrpCat.isTorsion A) :
    ∀ (m : ℕ) {X : Type} [TopologicalSpace X] {x : X},
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) X x →
      ∀ {r : ℕ}, 1 ≤ r →
      AddCommGrpCat.isTorsion (AddCommGrpCat.of
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X))) := by
  let P : ObjectProperty (ModuleCat.{0} ℤ) :=
    AddCommGrpCat.isTorsion.inverseImage (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)
  intro m
  induction m with
  | zero =>
    intro X _ x hX r hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative A) X x :=
      TauCeti.isEilenbergMacLaneSpace_one_iff.mp hX
    obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
    have _ := hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (r' + 1)
    let e := (asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (r' + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))).toLinearEquiv
    have hBG := TauCeti.isTorsion_classifyingSpace_singularHomology ℤ hA r'
    exact (AddCommGrpCat.prop_isTorsion_iff _).mpr
      (IsAddTorsion.of_surjective (f := e.toLinearMap.toAddMonoidHom) e.surjective
        ((AddCommGrpCat.prop_isTorsion_iff _).mp hBG))
  | succ m ih =>
    intro X _ x hX r hr
    obtain ⟨hp, hconn, hfibEM⟩ := mappingPath_emSpace_step hX
    have _ : ∀ J : Type, P.IsClosedUnderColimitsOfShape (Discrete J) :=
      isClosedUnderDiscreteColimits_isTorsion
    exact TauCeti.TopCat.prop_singularHomology_of_contractibleSpace (R := ℤ) P P le_rfl
      hp (by omega : r ≠ 0) hconn (fun b q hq0 _ ↦ ih (hfibEM b).choose_spec (by omega))

/-- **Serre's `K(A, n)` Axiom for Torsion Groups**: if `A` is a torsion abelian group, then for
every `n ≥ 1` and `r ≥ 1`, `H_r(K(A, n); ℤ)` is torsion (`\label{thm:ph-cse-serre-axioms}`). -/
theorem isTorsion_emSpace_singularHomology {A : AddCommGrpCat.{0}}
    (hA : AddCommGrpCat.isTorsion A) (n : ℕ) [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) {r : ℕ} (hr : 1 ≤ r) :
    AddCommGrpCat.isTorsion (AddCommGrpCat.of
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact isTorsion_emSpace_succ_singularHomology hA m hX hr

private theorem subsingleton_emSpace_succ_singularHomology_of_forall_isUnit_addOrderOf
    (k : Type) [CommRing k] {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, IsUnit (addOrderOf a : k)) :
    ∀ (m : ℕ) {X : Type} [TopologicalSpace X] {x : X},
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (m + 1) X x →
      ∀ {r : ℕ}, 1 ≤ r →
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) r).obj
        (ModuleCat.of k k)).obj (TopCat.of X)) := by
  intro m
  induction m with
  | zero =>
    intro X _ x hX r hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative A) X x :=
      TauCeti.isEilenbergMacLaneSpace_one_iff.mp hX
    obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
    have _ := hf.isIso_singularHomologyMap (ModuleCat.of k k) (r' + 1)
    let e := (asIso (((singularHomologyFunctor (ModuleCat.{0} k) (r' + 1)).obj
      (ModuleCat.of k k)).map (TopCat.ofHom f))).toLinearEquiv
    have hsub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) (r' + 1)).obj
        (ModuleCat.of k k)).obj (TopCat.of (TauCeti.classifyingSpace (Multiplicative A)))) := by
      rw [TauCeti.singularHomologyFunctor_obj_obj]
      exact TauCeti.subsingleton_classifyingSpace_singularHomology_of_forall_isUnit_addOrderOf
        k hA r'
    exact @Equiv.subsingleton _ _ e.toEquiv.symm hsub
  | succ m ih =>
    intro X _ x hX r hr
    obtain ⟨hp, hconn, hfibEM⟩ := mappingPath_emSpace_step hX
    have _ := TauCeti.TopCat.isIso_singularHomologyMap_of_isZero_fiber hp k r hconn
      (fun b q hq0 _ ↦ isZero_of_subsingleton_modCat_ring
        (ih (hfibEM b).choose_spec (Nat.pos_of_ne_zero hq0)))
    have hr0 : r ≠ 0 := by omega
    have hE0 := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k)
      (TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id X) x)) hr0
    exact subsingleton_of_isZero_modCat_ring (hE0.of_iso (asIso
      (((singularHomologyFunctor (ModuleCat.{0} k) r).obj (ModuleCat.of k k)).map
        (TopCat.ofHom (TauCeti.MappingPathFiber.proj (ContinuousMap.id X) x)))).symm)

/-- **Coefficient Acyclicity of `K(A, n)`**: if the additive order of every element of `A` is
invertible in a commutative ring `k`, then `H_r(K(A, n); k) = 0` for all `n ≥ 1` and `r ≥ 1`
(`\label{thm:ph-cse-acyclic}`). -/
theorem subsingleton_emSpace_singularHomology_of_forall_isUnit_addOrderOf
    (k : Type) [CommRing k] {A : Type} [AddCommGroup A]
    (hA : ∀ a : A, IsUnit (addOrderOf a : k)) (n : ℕ) [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) {r : ℕ} (hr : 1 ≤ r) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} k) r).obj
      (ModuleCat.of k k)).obj (TopCat.of X)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact subsingleton_emSpace_succ_singularHomology_of_forall_isUnit_addOrderOf k hA m hX hr

/-- **Rational Acyclicity of Torsion `K(A, n)`**: for any torsion abelian group `A`, every
`K(A, n)` (`n ≥ 1`) satisfies `H_r(K(A, n); ℚ) = 0` for all `r ≥ 1`
(`\label{thm:ph-cse-acyclic}`). -/
theorem subsingleton_emSpace_rat_singularHomology_of_isTorsion
    {A : Type} [AddCommGroup A] (hA : IsAddTorsion A) (n : ℕ) [NeZero n]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) n X x) {r : ℕ} (hr : 1 ≤ r) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  subsingleton_emSpace_singularHomology_of_forall_isUnit_addOrderOf ℚ
    (fun a ↦ isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (addOrderOf_pos_iff.mpr (hA a)).ne'))
    n hX hr

/-! ### 3. Finiteness of `H_r(K(A, 1); ℤ)` for Finite Abelian Groups -/

private theorem finite_of_fg_and_nsmul_eq_zero {M : Type} [AddCommGroup M]
    (hFG : AddGroup.FG M) {e : ℕ} (he : 1 ≤ e) (hAnn : ∀ x : M, e • x = 0) :
    Finite M := by
  classical
  obtain ⟨S, hS⟩ := hFG
  let φ : (S → Fin e) → M := fun f ↦ ∑ s : S, (f s : ℕ) • (s : M)
  have hmod : ∀ (k : ℕ) (x : M), (k % e) • x = k • x := fun k x ↦ by
    have hdiv := Nat.div_add_mod k e
    conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hAnn x, smul_zero, zero_add]
  have hSurj : Function.Surjective φ := fun z ↦ by
    have hz : z ∈ AddSubsemigroup.closure (S : Set M) := by
      rw [hS]
      exact AddSubsemigroup.mem_top z
    induction hz using AddSubsemigroup.closure_induction with
    | mem x hx =>
      refine ⟨fun s ↦ if s.1 = x then ⟨1 % e, Nat.mod_lt 1 he⟩ else ⟨0, he⟩, ?_⟩
      dsimp only [φ]
      rw [Finset.sum_eq_single (⟨x, hx⟩ : S)]
      · simp only [ite_true]
        rw [hmod 1 x, one_smul]
      · intro s _ hs
        have hne : s.1 ≠ x := fun h ↦ hs (Subtype.ext h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ (⟨x, hx⟩ : S)) h
    | add x y _ _ hx hy =>
      obtain ⟨fx, rfl⟩ := hx
      obtain ⟨fy, rfl⟩ := hy
      refine ⟨fun s ↦ ⟨((fx s : ℕ) + (fy s : ℕ)) % e, Nat.mod_lt _ he⟩, ?_⟩
      dsimp only [φ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hmod, add_nsmul]
  exact Finite.of_surjective φ hSurj

private theorem finite_tensorProduct_modCat_of_finite_left {M N : ModuleCat.{0} ℤ}
    [Finite M] (hFG : AddGroup.FG N) :
    Finite (M ⊗ N : ModuleCat.{0} ℤ) := by
  classical
  suffices hTP : Finite (TensorProduct ℤ M N) by
    exact hTP
  have _ : Fintype M := Fintype.ofFinite M
  obtain ⟨SN, hSN⟩ := hFG
  let S : Finset (TensorProduct ℤ M N) :=
    (Finset.univ ×ˢ SN).image fun p ↦ TensorProduct.tmul ℤ p.1 p.2
  have hFGTP : AddGroup.FG (TensorProduct ℤ M N) := by
    refine ⟨S, eq_top_iff.mpr fun z _ ↦ ?_⟩
    refine TensorProduct.inductionOn z (fun m n ↦ ?_)
      (fun a b ha hb ↦ AddSubsemigroup.add_mem _ ha hb)
    have hn : n ∈ AddSubsemigroup.closure (SN : Set N) := by
      rw [hSN]
      exact AddSubsemigroup.mem_top n
    induction hn using AddSubsemigroup.closure_induction with
    | mem y hy =>
      exact AddSubsemigroup.subset_closure
        (Finset.mem_image.mpr ⟨(m, y), Finset.mem_product.mpr ⟨Finset.mem_univ m, hy⟩, rfl⟩)
    | add y₁ y₂ _ _ h₁ h₂ =>
      rw [TensorProduct.tmul_add]
      exact AddSubsemigroup.add_mem _ h₁ h₂
  refine finite_of_fg_and_nsmul_eq_zero hFGTP (Nat.card_pos (α := M)) fun z ↦ ?_
  refine TensorProduct.inductionOn z (fun m n ↦ ?_) (fun a b ha hb ↦ ?_)
  · have hm : (Nat.card M) • m = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard m)
    have hnsmul : ∀ k : ℕ, k • TensorProduct.tmul ℤ m n = TensorProduct.tmul ℤ (k • m) n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, TensorProduct.add_tmul]
    rw [hnsmul, hm, TensorProduct.zero_tmul]
  · rw [smul_add, ha, hb, add_zero]

private theorem exists_mono_leftDerived_one_of_shortExact {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughProjectives C] (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] :
    ∃ ι : (F.leftDerived 1).obj S.X₃ ⟶ F.obj S.X₁, Mono ι :=
  ⟨(hS.leftDerivedOneIsoKernel F).hom ≫ Limits.kernel.ι (F.map S.f), mono_comp _ _⟩

private theorem finite_tor_of_finite_left {M N : ModuleCat.{0} ℤ}
    [Finite M] [Finite N] :
    Finite (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) := by
  have _ : Module.Finite ℤ N := Module.Finite.of_finite
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' ℤ N
  obtain ⟨s, bK⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := LinearMap.ker g)
  let K := ModuleCat.of ℤ (Fin s → ℤ)
  let F := ModuleCat.of ℤ (Fin r → ℤ)
  let f : K ⟶ F := ModuleCat.ofHom ((LinearMap.ker g).subtype.comp bK.equivFun.symm.toLinearMap)
  let gHom : F ⟶ N := ModuleCat.ofHom g
  have hfg : f ≫ gHom = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (bK.equivFun.symm v).2
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk f gHom hfg
  have hMono : Mono S.f :=
    (ModuleCat.mono_iff_injective S.f).mpr (Subtype.val_injective.comp bK.equivFun.symm.injective)
  have hEpi : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hg
  have hEx : S.Exact := (ShortComplex.moduleCat_exact_iff S).mpr fun x hx ↦
    ⟨bK.equivFun ⟨x, hx⟩, congrArg Subtype.val (bK.equivFun.symm_apply_apply ⟨x, hx⟩)⟩
  have hS : S.ShortExact := ShortComplex.ShortExact.mk hEx
  have _ : Projective S.X₁ := inferInstanceAs (Projective (ModuleCat.of ℤ (Fin s → ℤ)))
  have _ : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of ℤ (Fin r → ℤ)))
  obtain ⟨emb, hEmbMono⟩ := exists_mono_leftDerived_one_of_shortExact
    ((MonoidalCategory.tensoringLeft (ModuleCat.{0} ℤ)).obj M) hS
  have hinj : Function.Injective emb.hom := (ModuleCat.mono_iff_injective emb).mp hEmbMono
  have hFGK : AddGroup.FG K :=
    Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ (Fin s → ℤ))
  have hFinX1 : Finite (M ⊗ S.X₁ : ModuleCat.{0} ℤ) :=
    finite_tensorProduct_modCat_of_finite_left hFGK
  exact @Finite.of_injective _ _ hFinX1 emb.hom hinj

private def intModuleHomCse {A B : ModuleCat.{0} ℤ} (f : (A : Type) →+ (B : Type)) : A ⟶ B :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x ↦ by
        have hA : A.isModule = AddCommGroup.toIntModule A := Subsingleton.elim _ _
        have hB : B.isModule = AddCommGroup.toIntModule B := Subsingleton.elim _ _
        change f (@HSMul.hSMul ℤ A A (@instHSMul ℤ A A.isModule.toSMul) r x) =
          @HSMul.hSMul ℤ B B (@instHSMul ℤ B B.isModule.toSMul) r (f x)
        rw [hA, hB]
        exact map_zsmul f r x }

private theorem finite_sigma_of_finite {J : Type} [Finite J] (M : J → ModuleCat.{0} ℤ)
    (hFin : ∀ j : J, Finite (M j)) :
    Finite (∐ M : ModuleCat.{0} ℤ) := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  have _ : ∀ j : J, Finite (M j) := hFin
  let legAdd (j : J) : (M j : Type) →+ (∀ i : J, M i) :=
    { toFun := fun x ↦ Pi.single (M := fun k ↦ (M k : Type)) j x
      map_zero' := Pi.single_zero (M := fun k ↦ (M k : Type)) j
      map_add' := fun x y ↦ Pi.single_add (f := fun k ↦ (M k : Type)) j x y }
  let fwd : (∐ M : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (∀ j : J, M j) :=
    Limits.Sigma.desc fun j ↦
      intModuleHomCse (A := M j) (B := ModuleCat.of ℤ (∀ i : J, M i)) (legAdd j)
  let bwdAdd : (∀ j : J, M j) →+ (∐ M : ModuleCat.{0} ℤ) :=
    { toFun := fun v ↦ ∑ j : J, (Limits.Sigma.ι M j).hom (v j)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  let bwd : ModuleCat.of ℤ (∀ j : J, M j) ⟶ (∐ M : ModuleCat.{0} ℤ) :=
    intModuleHomCse (A := ModuleCat.of ℤ (∀ j : J, M j)) (B := (∐ M : ModuleCat.{0} ℤ)) bwdAdd
  have hret : fwd ≫ bwd = 𝟙 (∐ M) := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [Category.comp_id, ← Category.assoc, Limits.Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    ext x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ∑ i : J, (Limits.Sigma.ι M i).hom (Pi.single (M := fun k ↦ (M k : Type)) j x i) =
      (Limits.Sigma.ι M j).hom x
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, map_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsurj : Function.Surjective bwd.hom := fun x ↦ ⟨fwd.hom x, by
    have hx := congrArg (fun φ : (∐ M : ModuleCat.{0} ℤ) ⟶ ∐ M ↦ φ.hom x) hret
    simpa [ModuleCat.hom_comp] using hx⟩
  have _ : Finite (∀ j : J, M j) := Pi.finite
  exact Finite.of_surjective bwd.hom hsurj

private theorem finite_classifyingSpace_prod_singularHomology
    {G H : Type} [Group G] [Group H]
    (hG : ∀ r ≥ 1, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.classifyingSpace G))))
    (hH : ∀ r ≥ 1, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.classifyingSpace H))))
    {r : ℕ} (hr : 1 ≤ r) :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.classifyingSpace (G × H)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let BG := TopCat.of (TauCeti.classifyingSpace G)
  let BH := TopCat.of (TauCeti.classifyingSpace H)
  let eProd := (@asIso _ _ _ _ _
    (TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap G H ℤ (m + 1))).toLinearEquiv
  suffices hProd : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (BG ⊗ BH)) by
    exact @Finite.of_equiv _ _ hProd eProd.toEquiv.symm
  have hSE := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ BG BH m
  let S := TopCat.singularHomologyKunnethUnitShortComplex ℤ BG BH m
  have hH0G : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj BG) := by
    let e0 := (asIso (BG.singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv.toAddEquiv
    have _ : AddGroup.FG (ModuleCat.of ℤ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddGroup.fg_of_surjective (f := e0.symm.toAddMonoidHom) e0.symm.surjective
  have hH0H : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj BH) := by
    let e0 := (asIso (BH.singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv.toAddEquiv
    have _ : AddGroup.FG (ModuleCat.of ℤ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddGroup.fg_of_surjective (f := e0.symm.toAddMonoidHom) e0.symm.surjective
  have hFinTerm1 : ∀ x : {pq : ℕ × ℕ // pq.1 + pq.2 = m + 1},
      Finite ((((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.1).obj (ModuleCat.of ℤ ℤ)).obj BG) ⊗
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.2).obj (ModuleCat.of ℤ ℤ)).obj BH) :
        ModuleCat.{0} ℤ) := by
    rintro ⟨⟨p, q⟩, hpq⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · have _ : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ ℤ)).obj BH) := hH q (by omega)
      have _ := finite_tensorProduct_modCat_of_finite_left
        (M := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj BH)
        (N := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj BG) hH0G
      let bIso := β_
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj BG)
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj BH)
      exact Finite.of_equiv _ bIso.toLinearEquiv.toEquiv.symm
    · have _ : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
          (ModuleCat.of ℤ ℤ)).obj BG) := hG p (by omega)
      have hFGq : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ ℤ)).obj BH) := by
        rcases eq_or_ne q 0 with rfl | hq0
        · exact hH0H
        · classical
          have hFinBH : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
              (ModuleCat.of ℤ ℤ)).obj BH) := hH q (by omega)
          have _ : Fintype (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
              (ModuleCat.of ℤ ℤ)).obj BH) := @Fintype.ofFinite _ hFinBH
          exact ⟨Finset.univ, eq_top_iff.mpr fun z _ ↦
            AddSubsemigroup.subset_closure (Finset.mem_univ z)⟩
      exact finite_tensorProduct_modCat_of_finite_left hFGq
  have hFinTerm3 : ∀ x : {pq : ℕ × ℕ // pq.1 + pq.2 = m},
      Finite (((Tor (ModuleCat.{0} ℤ) 1).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.1).obj (ModuleCat.of ℤ ℤ)).obj BG)).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.2).obj (ModuleCat.of ℤ ℤ)).obj BH)) := by
    rintro ⟨⟨p, q⟩, hpq⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · let H0 := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj BG
      have hProj0 : Projective H0 :=
        Projective.of_iso (BG.singularHomology₀Iso (ModuleCat.of ℤ ℤ)).symm inferInstance
      have _ : Module.Projective ℤ H0 := (IsProjective.iff_projective H0).2 hProj0
      have _ : ((MonoidalCategory.tensoringLeft (ModuleCat.{0} ℤ)).obj H0).PreservesHomology :=
        Functor.preservesHomology_of_map_exact _ fun T hT ↦
          Module.Flat.lTensor_shortComplex_exact H0 T hT
      have hz := Functor.isZero_leftDerived_succ
        ((MonoidalCategory.tensoringLeft (ModuleCat.{0} ℤ)).obj H0)
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj BH) 0
      exact @Finite.of_subsingleton _ (subsingleton_of_isZero_modCat_ring hz)
    · rcases eq_or_ne q 0 with rfl | hq0
      · have _ : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
            (ModuleCat.of ℤ ℤ)).obj BH) :=
          Projective.of_iso (BH.singularHomology₀Iso (ModuleCat.of ℤ ℤ)).symm inferInstance
        have hz := Functor.isZero_leftDerived_obj_projective_succ
          ((MonoidalCategory.tensoringLeft (ModuleCat.{0} ℤ)).obj
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (ModuleCat.of ℤ ℤ)).obj BG))
          0 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj BH)
        exact @Finite.of_subsingleton _ (subsingleton_of_isZero_modCat_ring hz)
      · have _ := hG p (by omega)
        have _ := hH q (by omega)
        exact finite_tor_of_finite_left
  have _ : Finite {pq : ℕ × ℕ // pq.1 + pq.2 = m + 1} :=
    Finite.of_injective (fun x : {pq : ℕ × ℕ // pq.1 + pq.2 = m + 1} ↦
      (⟨x.1.1, by omega⟩ : Fin (m + 2))) fun a b hab ↦
        Subtype.ext (Prod.ext (congrArg Fin.val hab) (by
          have h1 : a.1.1 = b.1.1 := congrArg Fin.val hab
          exact Nat.add_left_cancel ((h1 ▸ a.2).trans b.2.symm)))
  have _ : Finite {pq : ℕ × ℕ // pq.1 + pq.2 = m} :=
    Finite.of_injective (fun x : {pq : ℕ × ℕ // pq.1 + pq.2 = m} ↦
      (⟨x.1.1, by omega⟩ : Fin (m + 1))) fun a b hab ↦
        Subtype.ext (Prod.ext (congrArg Fin.val hab) (by
          have h1 : a.1.1 = b.1.1 := congrArg Fin.val hab
          exact Nat.add_left_cancel ((h1 ▸ a.2).trans b.2.symm)))
  have _ : Finite S.X₁ := finite_sigma_of_finite _ hFinTerm1
  have _ : Finite S.X₃ := finite_sigma_of_finite _ hFinTerm3
  let gHom : S.X₂ →+ S.X₃ := S.g.hom.toAddMonoidHom
  have hgSurj : Function.Surjective gHom := (ModuleCat.epi_iff_surjective S.g).mp hSE.epi_g
  have hkerFin : Finite gHom.ker := by
    let fToKer : S.X₁ →+ gHom.ker :=
      { toFun := fun x ↦ ⟨S.f.hom x, by
          change S.g.hom (S.f.hom x) = 0
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.zero]
          rfl⟩
        map_zero' := Subtype.ext (map_zero S.f.hom)
        map_add' := fun a b ↦ Subtype.ext (map_add S.f.hom a b) }
    have hfSurj : Function.Surjective fToKer := fun ⟨x, hx⟩ ↦ by
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).mp hSE.exact x hx
      exact ⟨y, Subtype.ext hy⟩
    exact Finite.of_surjective fToKer hfSurj
  have _ : Finite gHom.ker := hkerFin
  let eQuot : (S.X₂ ⧸ gHom.ker) ≃+ S.X₃ := QuotientAddGroup.quotientKerEquivOfSurjective gHom hgSurj
  have _ : Finite (S.X₂ ⧸ gHom.ker) := Finite.of_equiv _ eQuot.toEquiv.symm
  let eAll : S.X₂ ≃ (S.X₂ ⧸ gHom.ker) × gHom.ker :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  exact Finite.of_equiv _ eAll.symm

private def classifyingSpaceIsoOfMulEquiv {G H : Type} [Group G] [Group H] (φ : G ≃* H) :
    TopCat.of (TauCeti.classifyingSpace G) ≅ TopCat.of (TauCeti.classifyingSpace H) where
  hom := TopCat.ofHom φ.toMonoidHom.classifyingSpaceMap
  inv := TopCat.ofHom φ.symm.toMonoidHom.classifyingSpaceMap
  hom_inv_id := by
    rw [← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp]
    have h : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id G := by
      ext x
      exact φ.symm_apply_apply x
    rw [h, MonoidHom.classifyingSpaceMap_id]
    rfl
  inv_hom_id := by
    rw [← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp]
    have h : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id H := by
      ext x
      exact φ.apply_symm_apply x
    rw [h, MonoidHom.classifyingSpaceMap_id]
    rfl

/-- **Finiteness of `H_r(K(A, 1); ℤ)` for Every Finite Abelian Group `A`**: if `A` is finite, then
every positive-degree integral singular homology group `H_r(K(A, 1); ℤ)` is finite
(`\label{thm:ph-cse-finite-k1}`). -/
theorem finite_emSpace_one_singularHomology_of_finite {A : Type} [AddCommGroup A] [Finite A]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) 1 X x) {r : ℕ} (hr : 1 ≤ r) :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) := by
  have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative A) X x :=
    TauCeti.isEilenbergMacLaneSpace_one_iff.mp hX
  obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
  have _ := hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) r
  let eqv := (asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))).toLinearEquiv
  suffices hBG : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.classifyingSpace (Multiplicative A)))) by
    exact Finite.of_equiv _ eqv.toEquiv
  classical
  obtain ⟨ι, _, m, hm, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative A)
  let hIsoPhi := ((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj
    (ModuleCat.of ℤ ℤ)).mapIso (classifyingSpaceIsoOfMulEquiv φ)
  suffices hPi : ∀ (α : Type) [Fintype α] (d : α → ℕ), (∀ i, 1 ≤ d i) →
      ∀ q ≥ 1, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (TauCeti.classifyingSpace (∀ i : α, Multiplicative (ZMod (d i)))))) by
    have _ := hPi ι m (fun i ↦ by
      have hi := hm i
      omega) r hr
    exact Finite.of_equiv _ hIsoPhi.toLinearEquiv.toEquiv.symm
  intro α _
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ (d : α → ℕ), (∀ i, 1 ≤ d i) →
      ∀ q ≥ 1, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (TauCeti.classifyingSpace (∀ i : α, Multiplicative (ZMod (d i)))))))
      ?_ ?_ ?_ α
  · intro α β _ eqv ih d hd q hq
    let ψ : (∀ j : β, Multiplicative (ZMod (d j))) ≃*
        (∀ i : α, Multiplicative (ZMod (d (eqv i)))) :=
      { toEquiv := (Equiv.piCongrLeft (fun j ↦ Multiplicative (ZMod (d j))) eqv).symm
        map_mul' := fun _ _ ↦ rfl }
    let hI := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).mapIso (classifyingSpaceIsoOfMulEquiv ψ)
    have _ := ih (fun i ↦ d (eqv i)) (fun i ↦ hd (eqv i)) q hq
    exact Finite.of_equiv _ hI.toLinearEquiv.toEquiv.symm
  · intro d _ q hq
    rw [TauCeti.singularHomologyFunctor_obj_obj]
    have hsub : Subsingleton (((TauCeti.singularChains ℤ).obj
        (TopCat.of (TauCeti.classifyingSpace
          (∀ i : PEmpty, Multiplicative (ZMod (d i)))))).homology q) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have ha := TauCeti.natCard_nsmul_classifyingSpace_singularHomology_eq_zero ℤ a
      have hb := TauCeti.natCard_nsmul_classifyingSpace_singularHomology_eq_zero ℤ b
      rw [Nat.card_unique, one_smul] at ha hb
      exact ha.trans hb.symm
    exact Finite.of_subsingleton
  · intro α _ ih d hd q hq
    let ψ : (∀ i : Option α, Multiplicative (ZMod (d i))) ≃*
        Multiplicative (ZMod (d none)) × ∀ i : α, Multiplicative (ZMod (d (some i))) :=
      { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }
    let hI := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).mapIso (classifyingSpaceIsoOfMulEquiv ψ)
    have hFinNone : ∀ s ≥ 1, Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) s).obj
        (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (TauCeti.classifyingSpace (Multiplicative (ZMod (d none)))))) := by
      intro s hs
      rw [TauCeti.singularHomologyFunctor_obj_obj]
      have _ : NeZero (d none) := ⟨by
        have hdn := hd none
        omega⟩
      have _ : NeZero s := ⟨by omega⟩
      have hgen : ∀ x : Multiplicative (ZMod (d none)),
          x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod (d none))) := fun x ↦
        ⟨(x.toAdd.val : ℤ), by
          apply Multiplicative.toAdd.injective
          simp⟩
      rcases Nat.even_or_odd s with hev | hodd
      · have _ : IsCyclic (Multiplicative (ZMod (d none))) := ⟨⟨Multiplicative.ofAdd 1, hgen⟩⟩
        have _ := TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even
          (G := Multiplicative (ZMod (d none))) s hev
        exact Finite.of_subsingleton
      · let eqvOdd := TauCeti.classifyingSpaceSingularHomologyIntLinearEquivOdd
          (G := Multiplicative (ZMod (d none))) (Multiplicative.ofAdd 1) hgen s hodd
        exact Finite.of_equiv _ eqvOdd.toEquiv.symm
    have _ := finite_classifyingSpace_prod_singularHomology hFinNone
      (ih (fun i ↦ d (some i)) (fun i ↦ hd (some i))) hq
    exact Finite.of_equiv _ hI.toLinearEquiv.toEquiv.symm

/-! ### 4. Exact Homology of `K(ℤ, 1)`, `K(ℤ, 2)` and Sharpness Counterexamples -/

/-- Exact vanishing of higher homology of `K(ℤ, 1)`: for any `K(ℤ, 1)` space `X` and `r ≥ 2`,
`H_r(X; ℤ) = 0` (`\label{prop:ph-cse-kz1}`). -/
theorem emSpace_int_one_singularHomology_zero_of_ge_two
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 1 X x) {r : ℕ} (hr : 2 ≤ r) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) r).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) X x :=
    TauCeti.isEilenbergMacLaneSpace_one_iff.mp hX
  obtain ⟨f, hf⟩ := h1.exists_isWeakHomotopyEquivalence_classifyingSpace
  have _ := hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) (j + 2)
  have hSph : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Circle)) :=
    (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ) (n := 1)
      (q := j + 1) (by omega)).of_iso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).mapIso
        TauCeti.sphereOneIsoCircleUnlifted).symm
  let isoS1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Circle) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (TauCeti.classifyingSpace (Multiplicative ℤ))) :=
    TauCeti.circleHomotopyEquivClassifyingSpace.singularHomologyIso (ModuleCat.of ℤ ℤ) (j + 2)
  let isoBG : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (TauCeti.classifyingSpace (Multiplicative ℤ))) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X) :=
    asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + 2)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f))
  exact hSph.of_iso (isoS1 ≪≫ isoBG).symm

/-- For every `N ≥ 1`, killing homotopy groups above dimension `2 * N` of `ComplexProjectiveSpace N`
produces an Eilenberg–MacLane space of type `K(ℤ, 2)` (`\label{thm:ph-cse-kz2}`). -/
theorem isEilenbergMacLaneSpace_killHomotopyGroups_complexProjectiveSpace (N : ℕ) (hN : 1 ≤ N)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1) :
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2
      (TauCeti.killHomotopyGroups (2 * N + 1) (TopCat.of (TauCeti.ComplexProjectiveSpace N))
        (TauCeti.ComplexProjectiveSpace.mk N v))
      (TauCeti.killHomotopyGroupsIncl (2 * N + 1) (TopCat.of (TauCeti.ComplexProjectiveSpace N))
        (TauCeti.ComplexProjectiveSpace.mk N v) (TauCeti.ComplexProjectiveSpace.mk N v)) := by
  let CP := TopCat.of (TauCeti.ComplexProjectiveSpace N)
  let x₀ : CP := TauCeti.ComplexProjectiveSpace.mk N v
  have hpi1 : Subsingleton (π_ 1 CP x₀) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  have hpi_low : ∀ k, k ≠ 0 → k < 2 → Subsingleton (π_ k CP x₀) := fun k hk0 hk2 ↦ by
    obtain rfl : k = 1 := by omega
    exact hpi1
  have hpi_mid : ∀ k, 3 ≤ k → k < 2 * N + 1 → Subsingleton (π_ k CP x₀) := by
    intro k hk3 hkN
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    let eS := TauCeti.ComplexProjectiveSpace.hopfHomotopyGroupMulEquiv (N := Fin (m + 2)) v
    have hcard : Nat.card (Option (Fin (m + 2))) < 2 * N + 1 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
      omega
    have hsubS := TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_sphere
      (n := N) (N := Option (Fin (m + 2))) hcard v
    have hsubOpt : Subsingleton (HomotopyGroup (Option (Fin (m + 2))) CP x₀) :=
      eS.toEquiv.subsingleton_congr.mp hsubS
    exact (HomotopyGroup.congrEquiv (finSuccEquiv (m + 2))).symm.subsingleton_congr.mp hsubOpt
  refine TauCeti.IsEilenbergMacLaneSpace.mk inferInstance (fun k hk0 hk2 ↦ ?_) ?_
  · rcases lt_or_ge k (2 * N + 1) with hlt | hge
    · have hbij := TauCeti.bijective_homotopyGroupMap_killHomotopyGroupsIncl (2 * N + 1) CP x₀
        (N := Fin k) (by simpa using hlt)
      have hsubCP : Subsingleton (π_ k CP x₀) := by
        rcases lt_or_gt_of_ne hk2 with hlt2 | hgt2
        · exact hpi_low k hk0 hlt2
        · exact hpi_mid k (by omega) hlt
      exact (Equiv.ofBijective _ hbij).subsingleton_congr.mp hsubCP
    · exact TauCeti.subsingleton_homotopyGroup_killHomotopyGroups (2 * N + 1) CP x₀ hge
  · have hbij2 := TauCeti.bijective_homotopyGroupMap_killHomotopyGroupsIncl (2 * N + 1) CP x₀
      (N := Fin 2) (by
        rw [Nat.card_fin]
        omega)
    let eIncl : π_ 2 CP x₀ ≃* π_ 2 (TauCeti.killHomotopyGroups (2 * N + 1) CP x₀)
        (TauCeti.killHomotopyGroupsIncl (2 * N + 1) CP x₀ x₀) :=
      MulEquiv.ofBijective (HomotopyGroup.mapHom _ rfl) hbij2
    let eBdry : HomotopyGroup (Option (Fin 1)) CP x₀ ≃*
        HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1 :=
      TauCeti.ComplexProjectiveSpace.hopfBoundaryMulEquiv (N := Fin 1) v (by
        rw [Nat.card_fin]
        omega)
    have h1eq : Circle.homeomorphSphere.symm (1 : sphere (0 : ℂ) 1) = (1 : Circle) :=
      Subtype.ext (Circle.coe_homeomorphSphere_symm_apply 1)
    let eEq : HomotopyGroup (Fin 1) Circle (Circle.homeomorphSphere.symm 1) ≃*
        HomotopyGroup (Fin 1) Circle 1 :=
      Eq.rec
        (motive := fun y _ ↦
          HomotopyGroup (Fin 1) Circle (Circle.homeomorphSphere.symm 1) ≃*
            HomotopyGroup (Fin 1) Circle y)
        (MulEquiv.refl _) h1eq
    let eSph1 : HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1 ≃* HomotopyGroup (Fin 1) Circle 1 :=
      (HomotopyGroup.homeomorphMulEquiv Circle.homeomorphSphere.symm 1).trans eEq
    let e2 : π_ 2 CP x₀ ≃* Multiplicative ℤ :=
      (HomotopyGroup.congrMulEquiv (finSuccEquiv 1)).trans
        (eBdry.trans (eSph1.trans
          (HomotopyGroup.pi1MulEquivFundamentalGroup.trans
            (Circle.fundamentalGroupMulEquiv 1))))
    exact ⟨eIncl.symm.trans e2⟩

private def emSpaceIntTwoHomologyIsoCP (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2 X x) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj (TopCat.of X) ≅
      ((singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (TauCeti.ComplexProjectiveSpace (q + 1))) := by
  let N := q + 1
  let v : sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let CP := TopCat.of (TauCeti.ComplexProjectiveSpace N)
  let x₀ : CP := TauCeti.ComplexProjectiveSpace.mk N v
  let K := TauCeti.killHomotopyGroups (2 * N + 1) CP x₀
  have hK : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) (0 + 2) K
      (TauCeti.killHomotopyGroupsIncl (2 * N + 1) CP x₀ x₀) :=
    isEilenbergMacLaneSpace_killHomotopyGroups_complexProjectiveSpace N (by omega) v
  have hX' : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) (0 + 2) (TopCat.of X) x := hX
  have hψ := (TauCeti.EilenbergMacLane.exists_surjective_singularHomology_wedge ℤ 0).choose_spec
  let ex1 := hX'.exists_isWeakHomotopyEquivalence_killHomotopyGroups
    (Classical.choice hX'.nonempty_homotopyGroupMulEquiv) hψ
  let ex2 := hK.exists_isWeakHomotopyEquivalence_killHomotopyGroups
    (Classical.choice hK.nonempty_homotopyGroupMulEquiv) hψ
  let F₁ := ex1.choose
  let F₂ := ex2.choose
  let H := (singularHomologyFunctor (ModuleCat.{0} R) q).obj (ModuleCat.of R R)
  have _ : IsIso (H.map F₁) := ex1.choose_spec.2.2.isIso_singularHomologyMap (ModuleCat.of R R) q
  have _ : IsIso (H.map F₂) := ex2.choose_spec.2.2.isIso_singularHomologyMap (ModuleCat.of R R) q
  have hConn : (TauCeti.killHomotopyGroupsIncl (2 * N + 1) CP x₀).hom.IsNConnected (2 * N + 1) :=
    TauCeti.isNConnected_killHomotopyGroupsIncl (2 * N + 1) CP x₀
  have _ : IsIso (H.map (TauCeti.killHomotopyGroupsIncl (2 * N + 1) CP x₀)) :=
    hConn.isIso_singularHomologyMap (ModuleCat.of R R) (m := q) (by omega)
  exact (asIso (H.map F₁)).symm ≪≫ asIso (H.map F₂) ≪≫
    (asIso (H.map (TauCeti.killHomotopyGroupsIncl (2 * N + 1) CP x₀))).symm

/-- **Exact Even-Degree Homology of `K(ℤ, 2)`**: for every `K(ℤ, 2)` space `X`, every commutative
ring `R`, and every `i : ℕ`, `H_{2i}(X; R) ≅ R` (`\label{thm:ph-cse-kz2}`). -/
theorem nonempty_emSpace_int_two_singularHomology_even_iso (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2 X x) (i : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} R) (2 * i)).obj
      (ModuleCat.of R R)).obj (TopCat.of X) ≅ ModuleCat.of R R) :=
  ⟨emSpaceIntTwoHomologyIsoCP R hX (2 * i) ≪≫
    TauCeti.ComplexProjectiveSpace.singularHomologyIso (n := 2 * i + 1) (ModuleCat.of R R)
      (i := i) (by omega)⟩

/-- **Exact Odd-Degree Homology of `K(ℤ, 2)`**: for every `K(ℤ, 2)` space `X`, every commutative
ring `R`, and every odd `k`, `H_k(X; R) = 0` (`\label{thm:ph-cse-kz2}`). -/
theorem isZero_emSpace_int_two_singularHomology_odd (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2 X x) {k : ℕ} (hk : Odd k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  have hzCP : IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1)))) :=
    TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd (n := k + 1)
      (ModuleCat.of R R) hk
  exact hzCP.of_iso (emSpaceIntTwoHomologyIsoCP R hX k)

/-- **Sharpness Counterexample (`K(ℤ, 2) = ℂP^∞`)**: for every `K(ℤ, 2)` space `X`, `H_4(X; ℤ)` is
isomorphic to `ℤ`, so NO positive integer `m ≥ 1` annihilates `H_4(X; ℤ)` (and `H_4(X; ℤ)` is not
torsion) (`\label{thm:ph-cse-sharpness}`). -/
theorem not_exists_nsmul_emSpace_int_two_h4_eq_zero
    {X : Type} [TopologicalSpace X] {x : X}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 2 X x) :
    ¬ ∃ m : ℕ, 1 ≤ m ∧
      ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X), m • c = 0 := by
  rintro ⟨m, hm1, hm⟩
  obtain ⟨iso⟩ := nonempty_emSpace_int_two_singularHomology_even_iso ℤ hX 2
  have h1 : m • (1 : ℤ) = 0 := by
    have h := congrArg iso.toLinearEquiv (hm (iso.toLinearEquiv.symm 1))
    rw [map_nsmul, iso.toLinearEquiv.apply_symm_apply, map_zero] at h
    exact h
  have hne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hne (by simpa [nsmul_eq_mul] using h1)

/-- **Double-Degree Prime-Exponent Sharpness**: for every `m : ℕ` (degree `n = m + 2 ≥ 2`) and
every `M ≥ 1`, there exists a prime `p > M` and a `K(ℤ/p × ℤ/p, m + 2)` space `X` such that `M`
does NOT annihilate `H_{2(m + 2)}(X; ℤ)`, showing that the dependence on `exp(A)` in
`emExponent e n r` is unavoidable at degree `2n` (`\label{thm:ph-cse-sharpness}`). -/
theorem not_universal_exponent_emSpace_double_degree (m : ℕ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (p : ℕ) (_ : NeZero p) (X : Type) (_ : TopologicalSpace X) (x : X),
      p.Prime ∧ M < p ∧
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative (ZMod p × ZMod p)) (m + 2) X x ∧
      ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 2))).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X), M • c ≠ 0 := by
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 1)
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨X₁, _, x₁, _, hX₁⟩ := TauCeti.exists_isEilenbergMacLaneSpace (ZMod p) m
  have hProd : TauCeti.IsEilenbergMacLaneSpace
      (Multiplicative (ZMod p) × Multiplicative (ZMod p)) (m + 2) (X₁ × X₁) (x₁, x₁) :=
    hX₁.prod hX₁
  let mulEq : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃*
      Multiplicative (ZMod p × ZMod p) :=
    { toFun := fun q ↦ Multiplicative.ofAdd (q.1.toAdd, q.2.toAdd)
      invFun := fun q ↦ (Multiplicative.ofAdd q.toAdd.1, Multiplicative.ofAdd q.toAdd.2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨p, inferInstance, X₁ × X₁, inferInstance, (x₁, x₁), hp, by omega,
    hProd.of_mulEquiv mulEq, ?_⟩
  let e1 := emSpaceSingularHomologySelfAddEquiv hX₁
  let Hn := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X₁)
  have _ := TopCat.mono_singularHomologyKunneth (TopCat.of X₁) (TopCat.of X₁)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (2 * (m + 2))
  let κ := TopCat.singularHomologyKunneth (TopCat.of X₁) (TopCat.of X₁)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (2 * (m + 2)) ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 2))).map
      (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom).app (TopCat.of X₁ ⊗ TopCat.of X₁)
  have hκMono : Mono κ := mono_comp _ _
  have hκInj : Function.Injective κ.hom := (ModuleCat.mono_iff_injective κ).mp hκMono
  let idx : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * (m + 2)} := ⟨(m + 2, m + 2), by omega⟩
  let Fterm : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * (m + 2)} → ModuleCat.{0} ℤ := fun x ↦
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X₁)) ⊗
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) x.1.2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X₁))
  let ι_idx : Fterm idx ⟶ (∐ Fterm : ModuleCat.{0} ℤ) := Limits.Sigma.ι Fterm idx
  let gen : (Fterm idx : ModuleCat.{0} ℤ) := TensorProduct.tmul ℤ (e1.symm 1) (e1.symm 1)
  let c := κ.hom (ι_idx.hom gen)
  refine ⟨c, ?_⟩
  intro hMc
  have h1 : ι_idx.hom (M • gen) = 0 := by
    apply hκInj
    calc κ.hom (ι_idx.hom (M • gen))
        = κ.hom (M • ι_idx.hom gen) := by rw [map_nsmul]
      _ = M • κ.hom (ι_idx.hom gen) := map_nsmul κ.hom M _
      _ = 0 := hMc
      _ = κ.hom 0 := (map_zero κ.hom).symm
  classical
  let proj : (∐ Fterm : ModuleCat.{0} ℤ) ⟶ Fterm idx := Limits.Sigma.desc
    (fun x ↦ if h : x = idx then eqToHom (congrArg Fterm h) else (0 : Fterm x ⟶ Fterm idx))
  have hMgen : M • gen = 0 := by
    have hp1 := congrArg proj.hom h1
    rw [map_zero] at hp1
    have hcomp : ι_idx ≫ proj = 𝟙 (Fterm idx) := by
      simp [proj, ι_idx]
    have h2 := congrArg (fun φ : Fterm idx ⟶ Fterm idx ↦ φ.hom (M • gen)) hcomp
    simpa [ModuleCat.hom_comp] using h2.symm.trans hp1
  let e1Lin : Hn →ₗ[ℤ] ZMod p :=
    (intModuleHomCse (A := Hn) (B := ModuleCat.of ℤ (ZMod p)) e1.toAddMonoidHom).hom
  let bil : Hn →ₗ[ℤ] Hn →ₗ[ℤ] ZMod p :=
    { toFun := fun a ↦
        { toFun := fun b ↦ e1Lin a * e1Lin b
          map_add' := fun b₁ b₂ ↦ by simp [mul_add]
          map_smul' := fun r b ↦ by
            simp only [RingHom.id_apply, e1Lin.map_smul, zsmul_eq_mul]
            ring }
      map_add' := fun a₁ a₂ ↦ by
        ext b
        simp [add_mul]
      map_smul' := fun r a ↦ by
        ext b
        simp only [LinearMap.coe_mk, AddHom.coe_mk, e1Lin.map_smul, zsmul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        ring }
  have hev : TensorProduct.lift bil (M • gen) = 0 := by
    rw [hMgen, map_zero]
  rw [map_nsmul] at hev
  dsimp only [gen] at hev
  rw [TensorProduct.lift.tmul] at hev
  have hev' : (M : ZMod p) = 0 := by
    simpa [bil, e1Lin, intModuleHomCse, e1.apply_symm_apply] using hev
  have hle : p ≤ M := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff M p).mp hev')
  omega

end PaperLib.Algebra.KTheory.PostnikovHurewicz.CartanSerreExponent
