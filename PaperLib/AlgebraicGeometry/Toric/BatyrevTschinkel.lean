module

public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine

import PaperLib.AlgebraicGeometry.Toric.HeightZeta.MeromorphicContinuation
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.UniversalTorsor
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Anticanonical Toric Heights and Batyrev–Tschinkel's Manin Conjecture for Split Toric Varieties

For a regular complete finite fan `Φ` in an integral lattice `i : N →+ V` equipped with an
integral basis `b : Module.Basis (Fin m) ℤ N` (corresponding to split torus coordinates
`T(ℚ) ≃ (ℚˣ)^m`), the anticanonical height `toricAnticanonicalHeight` of a rational torus point
`x : Fin m → ℚˣ` is defined adelically from the canonical support function
`ψ_{-K} = Φ.canonicalSupportFunction hreg` by
`H_{-K}(x) = exp(ψ_{-K}(-log |x_1|, ..., -log |x_m|)) * ∏_p p^{ψ_{-K}(v_p(x_1), ..., v_p(x_m))}`.

## Main declarations

- `AlgebraicGeometry.Toric.toricAnticanonicalHeight`,
  `AlgebraicGeometry.Toric.toricAnticanonicalHeight_def`,
  `AlgebraicGeometry.Toric.one_le_toricAnticanonicalHeight`,
  `AlgebraicGeometry.Toric.toricAnticanonicalHeight_pos`: adelic anticanonical toric height and
  positivity / lower bound `1 ≤ H_{-K}(x)`.
- `AlgebraicGeometry.Toric.toricRationalPointCount`,
  `AlgebraicGeometry.Toric.toricRationalPointCount_def`,
  `AlgebraicGeometry.Toric.finite_toricAnticanonicalHeight_le`: Northcott finiteness for points of
  bounded anticanonical height on every regular complete fan.
- `AlgebraicGeometry.Toric.one_le_picardRank_of_isComplete`: positive rational Picard rank for
  every regular complete fan in positive dimension `1 ≤ m`.
- `AlgebraicGeometry.Toric.projectiveLine_toricAnticanonicalHeight_eq`,
  `AlgebraicGeometry.Toric.projectiveLine_toricRationalPointCount_eq`,
  `AlgebraicGeometry.Toric.projectiveLine_toricRationalPointCount_tendsto`,
  `AlgebraicGeometry.Toric.projectiveLine_picardRank_eq_one`: exact `ℙ¹` height identification
  `max(|num|, den)^2`, totient partial-sum counting formula, Picard rank `1`, and asymptotic
  `N(ℙ¹(ℚ), B) / B → 12 / π²` under standard Lean axioms.
- `AlgebraicGeometry.Toric.batyrev_tschinkel_sharpness_dim_zero`,
  `AlgebraicGeometry.Toric.affineRayFan_not_complete_witness`,
  `AlgebraicGeometry.Toric.incomplete_singleRay_finTwo_extendedHeight_infinite`: sharpness
  witnesses under standard Lean axioms for `1 ≤ m` and completeness.
- `AlgebraicGeometry.Toric.batyrev_tschinkel_manin_split_toric`: Batyrev–Tschinkel's Manin
  asymptotic theorem for smooth projective split toric varieties, proved under standard Lean
  axioms via universal torsors, meromorphic continuation, Ikehara–Delange, and an elementary
  dyadic-box lower bound, together with `batyrev_tschinkel_manin_split_toric_asymptotic`,
  `eventually_toricRationalPointCount_bounds`, and `tendsto_toricRationalPointCount_atTop`.
-/

public section

namespace AlgebraicGeometry.Toric

open TauCeti.Toric PaperLib.AlgebraicGeometry.Toric
open scoped TensorProduct

universe u v

section ToricHeight

private lemma mem_support_of_isComplete {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hcomp : Φ.IsComplete)
    (y : V) : y ∈ Φ.support := by
  obtain ⟨σ, hσ, hyσ⟩ := Φ.isComplete_iff.1 hcomp y
  exact Φ.subset_support hσ hyσ

private lemma canonicalSupportFunction_on_cone_sum {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hreg : Φ.IsRegular) {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) {y : V} (hy : y ∈ σ) :
    ∃ c : Φ.Ray →₀ ℝ, (∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩) ∧ (∀ ρ, 0 ≤ c ρ) ∧
      (∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = y) ∧
      Φ.canonicalSupportFunction hreg ⟨y, Φ.subset_support hσ hy⟩ = ∑ ρ ∈ c.support, c ρ := by
  obtain ⟨m', hm'⟩ := (Φ.canonicalSupportFunction hreg).exists_character σ hσ
  have hm'_coe : ∀ (z : V) (hz : z ∈ σ),
      Φ.canonicalSupportFunction hreg ⟨z, Φ.subset_support hσ hz⟩ =
        Φ.lattice.realCharacter m' z := fun z hz ↦ by
    simpa only [Fan.SupportFunction.toFun_eq_coe] using hm' z hz
  have hy' : y ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  obtain ⟨c, hc_supp, hc0, hcy⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hy'
  rw [Finsupp.mem_supported'] at hc_supp
  have hsupp : ∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩ := fun ρ hρ ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.1 hρ (hc_supp ρ hnot)
  have hsum : ∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = y := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcy
  refine ⟨c, hsupp, hc0, hsum, ?_⟩
  rw [hm'_coe y hy, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hval := hm'_coe (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le (hsupp ρ hρ))
  rw [Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ] at hval
  rw [map_smul, smul_eq_mul, ← hval, mul_one]

private lemma canonicalSupportFunction_nonneg {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hreg : Φ.IsRegular) (y : Φ.support) :
    0 ≤ Φ.canonicalSupportFunction hreg y := by
  obtain ⟨σ, hσ, hyσ⟩ := Φ.mem_support.1 y.2
  obtain ⟨c, _, hc0, _, hψ⟩ := canonicalSupportFunction_on_cone_sum hreg hσ hyσ
  change 0 ≤ Φ.canonicalSupportFunction hreg ⟨y.1, Φ.subset_support hσ hyσ⟩
  rw [hψ]
  exact Finset.sum_nonneg fun ρ _ ↦ hc0 ρ

private lemma mulSupport_finite_padicFactor {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    (Function.mulSupport fun p : Nat.Primes ↦
      ((p : ℕ) : ℝ) ^ (Φ.canonicalSupportFunction hreg ⟨∑ j : Fin m,
        ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
        mem_support_of_isComplete hcomp _⟩)).Finite := by
  classical
  let P : Finset ℕ := Finset.univ.biUnion fun j : Fin m ↦
    (x j : ℚ).num.natAbs.primeFactors ∪ (x j : ℚ).den.primeFactors
  have hsub : (Function.mulSupport fun p : Nat.Primes ↦
      ((p : ℕ) : ℝ) ^ (Φ.canonicalSupportFunction hreg ⟨∑ j : Fin m,
        ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
        mem_support_of_isComplete hcomp _⟩)) ⊆ Subtype.val ⁻¹' (P : Set ℕ) := by
    intro p hp
    by_contra hp_not
    have hpP : (p : ℕ) ∉ P := hp_not
    have hval0 : ∀ j : Fin m, padicValRat (p : ℕ) (x j : ℚ) = 0 := fun j ↦ by
      have hpnum : (p : ℕ) ∉ (x j : ℚ).num.natAbs.primeFactors := fun hmem ↦
        hpP (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hmem⟩)
      have hpden : (p : ℕ) ∉ (x j : ℚ).den.primeFactors := fun hmem ↦
        hpP (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hmem⟩)
      have hnum0 : padicValInt (p : ℕ) (x j : ℚ).num = 0 := by
        rw [padicValInt]
        exact multiplicity_eq_zero_of_not_dvd fun hdvd ↦
          hpnum (Nat.mem_primeFactors.2 ⟨p.2, hdvd, Int.natAbs_ne_zero.2
            (Rat.num_ne_zero.2 (x j).ne_zero)⟩)
      have hden0 : multiplicity (p : ℕ) (x j : ℚ).den = 0 :=
        multiplicity_eq_zero_of_not_dvd fun hdvd ↦
          hpden (Nat.mem_primeFactors.2 ⟨p.2, hdvd, (x j : ℚ).den_nz⟩)
      rw [padicValRat_def, hnum0, hden0, sub_self]
    have hsum0 : (∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j)) = 0 := by
      simp [hval0]
    have hexp0 : Φ.canonicalSupportFunction hreg ⟨∑ j : Fin m,
        ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
        mem_support_of_isComplete hcomp _⟩ = 0 := by
      have hpt : (⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
          mem_support_of_isComplete hcomp _⟩ : Φ.support) =
          ⟨0, mem_support_of_isComplete hcomp 0⟩ := by
        ext1; exact hsum0
      rw [hpt, (Φ.canonicalSupportFunction hreg).map_zero]
    apply hp
    change ((p : ℕ) : ℝ) ^ (Φ.canonicalSupportFunction hreg ⟨_, _⟩) = 1
    rw [hexp0, Real.rpow_zero]
  exact (P.finite_toSet.preimage Subtype.val_injective.injOn).subset hsub

/-- The adelic anticanonical toric height `H_{-K}(x)` of a rational torus point `x : Fin m → ℚˣ`
on a regular complete fan `Φ` with respect to an integral basis `b : Module.Basis (Fin m) ℤ N`.
-/
noncomputable def toricAnticanonicalHeight {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) : ℝ :=
  Real.exp ((Φ.canonicalSupportFunction hreg)
      ⟨∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j),
        (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) *
    ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
      ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
        (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩)

/-- Definitional unfolding of `toricAnticanonicalHeight`. -/
theorem toricAnticanonicalHeight_def {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    toricAnticanonicalHeight Φ hreg hcomp b x =
      Real.exp ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j),
            (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) *
        ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
            (Φ.isComplete_iff.1 hcomp _).elim fun _ h ↦ Φ.subset_support h.1 h.2⟩) := (rfl)

/-- Every rational torus point has anticanonical toric height at least `1`. -/
theorem one_le_toricAnticanonicalHeight {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    1 ≤ toricAnticanonicalHeight Φ hreg hcomp b x := by
  rw [toricAnticanonicalHeight_def]
  have harch : 1 ≤ Real.exp ((Φ.canonicalSupportFunction hreg)
      ⟨∑ j : Fin m, (-Real.log |(x j : ℚ)|) • i (b j), mem_support_of_isComplete hcomp _⟩) :=
    Real.one_le_exp (canonicalSupportFunction_nonneg hreg _)
  have hfin_supp := mulSupport_finite_padicFactor Φ hreg hcomp b x
  have hnonneg_prod : 1 ≤ ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
      ⟨∑ j : Fin m, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i (b j),
        mem_support_of_isComplete hcomp _⟩) := by
    rw [finprod_eq_prod _ hfin_supp]
    refine Finset.one_le_prod₀ fun p _ ↦ ?_
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
    exact Real.one_le_rpow hp1 (canonicalSupportFunction_nonneg hreg _)
  exact one_le_mul_of_one_le_of_one_le harch hnonneg_prod

/-- Every rational torus point has strictly positive anticanonical toric height. -/
theorem toricAnticanonicalHeight_pos {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) :
    0 < toricAnticanonicalHeight Φ hreg hcomp b x :=
  lt_of_lt_of_le zero_lt_one (one_le_toricAnticanonicalHeight Φ hreg hcomp b x)

/-- Number of rational torus points `x : Fin m → ℚˣ` of anticanonical height at most `B`. -/
noncomputable def toricRationalPointCount {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (B : ℝ) : ℕ :=
  Nat.card {x : Fin m → ℚˣ | toricAnticanonicalHeight Φ hreg hcomp b x ≤ B}

/-- Definitional unfolding of `toricRationalPointCount`. -/
theorem toricRationalPointCount_def {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (B : ℝ) :
    toricRationalPointCount Φ hreg hcomp b B =
      Nat.card {x : Fin m → ℚˣ | toricAnticanonicalHeight Φ hreg hcomp b x ≤ B} := (rfl)

end ToricHeight

section Northcott

private lemma abs_repr_le_canonicalSupportFunction {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (j : Fin m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : V,
      |(Φ.lattice.isBaseChange.basis b).repr y j| ≤
        M * Φ.canonicalSupportFunction hreg ⟨y, mem_support_of_isComplete hcomp y⟩ := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  let B := Φ.lattice.isBaseChange.basis b
  let M : ℝ := ∑ ρ : Φ.Ray, |B.repr (i (Φ.rayGenerator ρ)) j|
  refine ⟨M, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun y ↦ ?_⟩
  obtain ⟨σ, hσ, hyσ⟩ := Φ.isComplete_iff.1 hcomp y
  obtain ⟨c, _, hc0, hsum, hψ⟩ := canonicalSupportFunction_on_cone_sum hreg hσ hyσ
  have hval : Φ.canonicalSupportFunction hreg ⟨y, mem_support_of_isComplete hcomp y⟩ =
      ∑ ρ ∈ c.support, c ρ := hψ
  rw [hval, ← hsum, map_sum]
  simp_rw [map_smul]
  have heq : (∑ ρ ∈ c.support, c ρ • B.repr (i (Φ.rayGenerator ρ))) j =
      ∑ ρ ∈ c.support, (c ρ • B.repr (i (Φ.rayGenerator ρ))) j :=
    map_sum (Finsupp.applyAddHom j) _ _
  rw [heq]
  calc |∑ ρ ∈ c.support, (c ρ • B.repr (i (Φ.rayGenerator ρ))) j|
      ≤ ∑ ρ ∈ c.support, |(c ρ • B.repr (i (Φ.rayGenerator ρ))) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ρ ∈ c.support, c ρ * |B.repr (i (Φ.rayGenerator ρ)) j| := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hc0 ρ)]
    _ ≤ ∑ ρ ∈ c.support, c ρ * M := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun ν : Φ.Ray ↦ |B.repr (i (Φ.rayGenerator ν)) j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ρ)) (hc0 ρ)
    _ = M * ∑ ρ ∈ c.support, c ρ := by rw [← Finset.sum_mul, mul_comm]

private lemma repr_sum_basis {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (c : Fin m → ℝ) (j : Fin m) :
    (Φ.lattice.isBaseChange.basis b).repr (∑ k : Fin m, c k • i (b k)) j = c j := by
  let B := Φ.lattice.isBaseChange.basis b
  have hB : ∀ k : Fin m, i (b k) = B k := fun k ↦ (Φ.lattice.isBaseChange.basis_apply b k).symm
  change (B.repr (∑ k : Fin m, c k • i (b k))) j = c j
  simp_rw [hB, map_sum, map_smul]
  have heq : (∑ k : Fin m, c k • B.repr (B k)) j = ∑ k : Fin m, (c k • B.repr (B k)) j :=
    map_sum (Finsupp.applyAddHom j) _ _
  rw [heq]
  simp [Finsupp.single_apply]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_prod_of_subset_of_one_le {ι : Type*}
    {f : ι → ℝ} {s t : Finset ι} (h : s ⊆ t) (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff h]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0
  have hdiff1 : 1 ≤ ∏ i ∈ t \ s, f i := Finset.one_le_prod₀ fun i hi ↦ by
    rw [Finset.mem_sdiff] at hi
    exact hf1 i hi.1 hi.2
  exact le_mul_of_one_le_left hs0 hdiff1

private lemma padic_prod_bound_coord {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (x : Fin m → ℚˣ) (j : Fin m) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ y : V, |(Φ.lattice.isBaseChange.basis b).repr y j| ≤
      M * Φ.canonicalSupportFunction hreg ⟨y, mem_support_of_isComplete hcomp y⟩) :
    ((x j : ℚ).num.natAbs : ℝ) ≤
      (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩)) ^ M ∧
    ((x j : ℚ).den : ℝ) ≤
      (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩)) ^ M ∧
    ((x j : ℚ).num.natAbs : ℝ) * ((x j : ℚ).den : ℝ) ≤
      ((∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩)) ^ M) ^ 2 := by
  classical
  have hfin_supp := mulSupport_finite_padicFactor Φ hreg hcomp b x
  let F : Nat.Primes → ℝ := fun p ↦ ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
    ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
      mem_support_of_isComplete hcomp _⟩)
  let S : Finset Nat.Primes := hfin_supp.toFinset ∪
    (Finset.univ.biUnion fun k : Fin m ↦
      (x k : ℚ).num.natAbs.primeFactors ∪ (x k : ℚ).den.primeFactors).subtype Nat.Prime
  have hprod_eq : ∏ᶠ p : Nat.Primes, F p = ∏ p ∈ S, F p :=
    finprod_eq_prod_of_mulSupport_toFinset_subset F hfin_supp Finset.subset_union_left
  have hF0 : ∀ p : Nat.Primes, 0 ≤ F p := fun p ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hF1 : ∀ p : Nat.Primes, 1 ≤ F p := fun p ↦
    Real.one_le_rpow (by exact_mod_cast p.2.one_le) (canonicalSupportFunction_nonneg hreg _)
  have hFM1 : ∀ p : Nat.Primes, 1 ≤ (F p) ^ M := fun p ↦
    Real.one_le_rpow (hF1 p) hM0
  have hFM0 : ∀ p : Nat.Primes, 0 ≤ (F p) ^ M := fun p ↦
    Real.rpow_nonneg (hF0 p) _
  have hpow_eq : (∏ᶠ p : Nat.Primes, F p) ^ M = ∏ p ∈ S, (F p) ^ M := by
    rw [hprod_eq, finset_prod_rpow S F (fun p _ ↦ hF0 p)]
  have hterm : ∀ p : Nat.Primes,
      ((p : ℕ) : ℝ) ^ (|(padicValRat (p : ℕ) (x j : ℚ) : ℝ)|) ≤ (F p) ^ M := fun p ↦ by
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
    have hcoord := hM (∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k))
    rw [repr_sum_basis Φ] at hcoord
    calc ((p : ℕ) : ℝ) ^ (|(padicValRat (p : ℕ) (x j : ℚ) : ℝ)|)
        ≤ ((p : ℕ) : ℝ) ^ (M * Φ.canonicalSupportFunction hreg ⟨_, _⟩) := by
          refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
          exact hcoord
      _ = (F p) ^ M := by
          rw [mul_comm, Real.rpow_mul (by positivity)]
  have hnum_ne : (x j : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (x j).ne_zero)
  have hden_ne : (x j : ℚ).den ≠ 0 := (x j : ℚ).den_nz
  have hnum_prod : ((x j : ℚ).num.natAbs : ℝ) ≤ (∏ᶠ p : Nat.Primes, F p) ^ M := by
    rw [hpow_eq]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hnum_ne]
    push_cast
    let Snum : Finset Nat.Primes := (x j : ℚ).num.natAbs.primeFactors.subtype Nat.Prime
    have hSnum : Snum ⊆ S := fun p hp ↦ Finset.mem_union_right _ (Finset.mem_subtype.2
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
        Finset.mem_union_left _ (Finset.mem_subtype.1 hp)⟩))
    have hnum_eq : (∏ p ∈ (x j : ℚ).num.natAbs.primeFactors,
        ((p : ℝ) ^ ((x j : ℚ).num.natAbs.factorization p))) =
        ∏ p ∈ Snum, ((p : ℕ) : ℝ) ^ ((x j : ℚ).num.natAbs.factorization p) := by
      refine Finset.prod_bij (fun p hp ↦ ⟨p, Nat.prime_of_mem_primeFactors hp⟩)
        (fun p hp ↦ Finset.mem_subtype.2 hp) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun p hp ↦ ⟨p.1, Finset.mem_subtype.1 hp, rfl⟩) (fun _ _ ↦ rfl)
    rw [hnum_eq]
    calc ∏ p ∈ Snum, ((p : ℕ) : ℝ) ^ ((x j : ℚ).num.natAbs.factorization p)
        ≤ ∏ p ∈ Snum, (F p) ^ M := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
          have hp_mem : (p : ℕ) ∈ (x j : ℚ).num.natAbs.primeFactors := Finset.mem_subtype.1 hp
          have hfac_pos : 1 ≤ (x j : ℚ).num.natAbs.factorization (p : ℕ) :=
            (p.2.dvd_iff_one_le_factorization hnum_ne).1 (Nat.mem_primeFactors.1 hp_mem).2.1
          have hden0 : multiplicity (p : ℕ) (x j : ℚ).den = 0 := by
            rcases Rat.num_or_den_zero_padicVal (x j : ℚ) p.2 with h0 | h0
            · exfalso
              have hfac0 : (x j : ℚ).num.natAbs.factorization (p : ℕ) = 0 := by
                rw [← Nat.multiplicity_eq_factorization p.2]
                simpa [padicValInt.eq_1] using h0
              omega
            · exact h0
          have hval_eq : |(padicValRat (p : ℕ) (x j : ℚ) : ℝ)| =
              ((x j : ℚ).num.natAbs.factorization (p : ℕ) : ℝ) := by
            rw [padicValRat_def, hden0, Nat.cast_zero, sub_zero, padicValInt.eq_1,
              Nat.multiplicity_eq_factorization p.2, Int.cast_natCast,
              abs_of_nonneg (Nat.cast_nonneg _)]
          rw [← Real.rpow_natCast, ← hval_eq]
          exact hterm p
      _ ≤ ∏ p ∈ S, (F p) ^ M :=
          finset_prod_le_prod_of_subset_of_one_le hSnum (fun p _ ↦ hFM0 p) (fun p _ _ ↦ hFM1 p)
  have hden_prod : ((x j : ℚ).den : ℝ) ≤ (∏ᶠ p : Nat.Primes, F p) ^ M := by
    rw [hpow_eq]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hden_ne]
    push_cast
    let Sden : Finset Nat.Primes := (x j : ℚ).den.primeFactors.subtype Nat.Prime
    have hSden : Sden ⊆ S := fun p hp ↦ Finset.mem_union_right _ (Finset.mem_subtype.2
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
        Finset.mem_union_right _ (Finset.mem_subtype.1 hp)⟩))
    have hden_eq : (∏ p ∈ (x j : ℚ).den.primeFactors,
        ((p : ℝ) ^ ((x j : ℚ).den.factorization p))) =
        ∏ p ∈ Sden, ((p : ℕ) : ℝ) ^ ((x j : ℚ).den.factorization p) := by
      refine Finset.prod_bij (fun p hp ↦ ⟨p, Nat.prime_of_mem_primeFactors hp⟩)
        (fun p hp ↦ Finset.mem_subtype.2 hp) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun p hp ↦ ⟨p.1, Finset.mem_subtype.1 hp, rfl⟩) (fun _ _ ↦ rfl)
    rw [hden_eq]
    calc ∏ p ∈ Sden, ((p : ℕ) : ℝ) ^ ((x j : ℚ).den.factorization p)
        ≤ ∏ p ∈ Sden, (F p) ^ M := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
          have hp_mem : (p : ℕ) ∈ (x j : ℚ).den.primeFactors := Finset.mem_subtype.1 hp
          have hfac_pos : 1 ≤ (x j : ℚ).den.factorization (p : ℕ) :=
            (p.2.dvd_iff_one_le_factorization hden_ne).1 (Nat.mem_primeFactors.1 hp_mem).2.1
          have hnum0 : padicValInt (p : ℕ) (x j : ℚ).num = 0 := by
            rcases Rat.num_or_den_zero_padicVal (x j : ℚ) p.2 with h0 | h0
            · exact h0
            · exfalso
              have hfac0 : (x j : ℚ).den.factorization (p : ℕ) = 0 := by
                rw [← Nat.multiplicity_eq_factorization p.2]; exact h0
              omega
          have hval_eq : |(padicValRat (p : ℕ) (x j : ℚ) : ℝ)| =
              ((x j : ℚ).den.factorization (p : ℕ) : ℝ) := by
            rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub,
              Nat.multiplicity_eq_factorization p.2, Int.cast_neg, abs_neg, Int.cast_natCast,
              abs_of_nonneg (Nat.cast_nonneg _)]
          rw [← Real.rpow_natCast, ← hval_eq]
          exact hterm p
      _ ≤ ∏ p ∈ S, (F p) ^ M :=
          finset_prod_le_prod_of_subset_of_one_le hSden (fun p _ ↦ hFM0 p) (fun p _ _ ↦ hFM1 p)
  refine ⟨hnum_prod, hden_prod, ?_⟩
  rw [sq]
  exact mul_le_mul hnum_prod hden_prod (Nat.cast_nonneg _) (Real.rpow_nonneg
    (finprod_nonneg fun p ↦ hF0 p) M)

/-- **Northcott finiteness** for the adelic anticanonical toric height: for every regular
complete finite fan `Φ`, integral basis `b : Module.Basis (Fin m) ℤ N`, and height bound `B : ℝ`,
only finitely many rational torus points `x : Fin m → ℚˣ` satisfy
`toricAnticanonicalHeight Φ hreg hcomp b x ≤ B`. -/
theorem finite_toricAnticanonicalHeight_le {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (B : ℝ) :
    {x : Fin m → ℚˣ | toricAnticanonicalHeight Φ hreg hcomp b x ≤ B}.Finite := by
  classical
  by_cases hB1 : B < 1
  · have hempty : {x : Fin m → ℚˣ | toricAnticanonicalHeight Φ hreg hcomp b x ≤ B} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hB1 (one_le_toricAnticanonicalHeight Φ hreg hcomp b x)
    rw [hempty]
    exact Set.finite_empty
  have h1B : 1 ≤ B := le_of_not_gt hB1
  have hB0 : 0 ≤ B := le_trans zero_le_one h1B
  choose M hM0 hM using fun j : Fin m ↦ abs_repr_le_canonicalSupportFunction Φ hreg hcomp b j
  let K : Fin m → ℕ := fun j ↦ Nat.floor (B ^ M j)
  let enc : (Fin m → ℚˣ) → (Fin m → ℤ × ℕ) := fun x j ↦ ((x j : ℚ).num, (x j : ℚ).den)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    ext1 j
    apply Units.ext
    have hnum : (x j : ℚ).num = (y j : ℚ).num := congrArg Prod.fst (congrFun hxy j)
    have hden : (x j : ℚ).den = (y j : ℚ).den := congrArg Prod.snd (congrFun hxy j)
    rw [← (x j : ℚ).num_div_den, ← (y j : ℚ).num_div_den, hnum, hden]
  let S := {x : Fin m → ℚˣ | toricAnticanonicalHeight Φ hreg hcomp b x ≤ B}
  let box : Set (Fin m → ℤ × ℕ) := (Set.univ : Set (Fin m)).pi fun j ↦
    ((Finset.Icc (-(K j : ℤ)) (K j : ℤ) : Finset ℤ) : Set ℤ) ×ˢ
      ((Finset.Icc 0 (K j) : Finset ℕ) : Set ℕ)
  have hbox_fin : box.Finite := Set.Finite.pi fun j ↦
    (Finset.finite_toSet _).prod (Finset.finite_toSet _)
  have hsub : enc '' S ⊆ box := by
    rintro _ ⟨x, hx, rfl⟩ j _
    have hfin_le : ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩) ≤ B := by
      have harch1 : 1 ≤ Real.exp ((Φ.canonicalSupportFunction hreg)
          ⟨∑ k : Fin m, (-Real.log |(x k : ℚ)|) • i (b k),
            mem_support_of_isComplete hcomp _⟩) :=
        Real.one_le_exp (canonicalSupportFunction_nonneg hreg _)
      have hfin0 : 0 ≤ ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
          ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
            mem_support_of_isComplete hcomp _⟩) :=
        finprod_nonneg fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hx' := hx
      simp only [S, Set.mem_ofPred_eq, toricAnticanonicalHeight_def] at hx'
      exact (le_mul_of_one_le_left hfin0 harch1).trans hx'
    have hfin0 : 0 ≤ ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩) :=
      finprod_nonneg fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbounds := padic_prod_bound_coord Φ hreg hcomp b x j (hM0 j) (hM j)
    have hpow_le : (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ.canonicalSupportFunction hreg)
        ⟨∑ k : Fin m, ((padicValRat (p : ℕ) (x k : ℚ) : ℤ) : ℝ) • i (b k),
          mem_support_of_isComplete hcomp _⟩)) ^ M j ≤ B ^ M j :=
      Real.rpow_le_rpow hfin0 hfin_le (hM0 j)
    have hnumK : (x j : ℚ).num.natAbs ≤ K j :=
      Nat.le_floor (hbounds.1.trans hpow_le)
    have hdenK : (x j : ℚ).den ≤ K j :=
      Nat.le_floor (hbounds.2.1.trans hpow_le)
    have hnum_abs : |(x j : ℚ).num| ≤ (K j : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.2 hnumK
    exact ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 hnum_abs)),
      Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.zero_le _, hdenK⟩)⟩
  exact Set.Finite.of_finite_image (hbox_fin.subset hsub) henc_inj.injOn

end Northcott

section PicardRank

/-- Every regular complete finite fan `Φ` in positive dimension `1 ≤ m` has rational Picard rank
`1 ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)`. -/
theorem one_le_picardRank_of_isComplete {N : Type u} {V : Type v} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    1 ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) := by
  classical
  let eQ : (ℚ ⊗[ℤ] Φ.ToricPicardGroup) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
    LinearEquiv.baseChange ℤ ℚ _ _ (Φ.toricPicardEquivClassGroup hreg).toIntLinearEquiv
  have heq_rank : Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) =
      Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) := eQ.finrank_eq
  have hrank := Φ.finrank_rat_toricClassGroup_add_finrank_eq hcomp.hasSpanningRays
  have hmN : Module.finrank ℤ N = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [← heq_rank, hmN] at hrank
  by_contra hlt
  have hcard_le : Nat.card Φ.Ray ≤ m := by omega
  have _ := Φ.lattice.finiteDimensional
  let B : Module.Basis (Fin m) ℝ V := Φ.lattice.isBaseChange.basis b
  have hfinV : Module.finrank ℝ V = m := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hcardV : Fintype.card Φ.Ray ≤ Module.finrank ℝ V := by
    rw [← Nat.card_eq_fintype_card, hfinV]
    exact hcard_le
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun ρ : Φ.Ray ↦ i (Φ.rayGenerator ρ)) := by
    exact le_of_eq ((Φ.hasSpanningRays_def).1 hcomp.hasSpanningRays).symm
  have hli : LinearIndependent ℝ (fun ρ : Φ.Ray ↦ i (Φ.rayGenerator ρ)) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan hcardV
  let BRay : Module.Basis Φ.Ray ℝ V := Module.Basis.mk hli hspan
  have hnonempty : Nonempty Φ.Ray := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hspan_bot : Submodule.span ℝ (Set.range fun ρ : Φ.Ray ↦ i (Φ.rayGenerator ρ)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hspan_bot, top_le_iff] at hspan
    have hsub : Subsingleton V := subsingleton_of_forall_eq 0 fun v ↦ by
      have hv : v ∈ (⊥ : Submodule ℝ V) := by rw [hspan]; exact Submodule.mem_top
      exact (Submodule.mem_bot ℝ).1 hv
    exact B.ne_zero ⟨0, hm⟩ (Subsingleton.elim _ _)
  obtain ⟨ρ₀⟩ := hnonempty
  let φ : V →ₗ[ℝ] ℝ := BRay.constr ℝ (fun _ : Φ.Ray ↦ (1 : ℝ))
  have hφ_ray : ∀ ρ : Φ.Ray, φ (i (Φ.rayGenerator ρ)) = 1 := fun ρ ↦ by
    have hBRay : BRay ρ = i (Φ.rayGenerator ρ) := by simp [BRay]
    rw [← hBRay, Module.Basis.constr_basis]
  obtain ⟨σ, hσ, hneg_mem⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
  have hneg_hull : -i (Φ.rayGenerator ρ₀) ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  obtain ⟨c, _, hc0, hcsum⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hneg_hull
  have hsum_eq : ∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = -i (Φ.rayGenerator ρ₀) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcsum
  have hpos_sum : 0 ≤ φ (-i (Φ.rayGenerator ρ₀)) := by
    rw [← hsum_eq, map_sum]
    refine Finset.sum_nonneg fun ρ _ ↦ ?_
    rw [map_smul, smul_eq_mul, hφ_ray ρ, mul_one]
    exact hc0 ρ
  rw [map_neg, hφ_ray ρ₀] at hpos_sum
  linarith

end PicardRank

section ProjectiveLine

private lemma canonicalSupportFunction_projectiveLineFan_apply
    (y : projectiveLineFan.support) :
    projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan y = |y.1 0| := by
  rcases le_total 0 (y.1 0) with hy | hy
  · have hvec : y.1 = (y.1 0) •
        ((Int.castAddHom ℝ).compLeft (Fin 1))
          (projectiveLineFan.rayGenerator projectiveLinePosRay) := by
      rw [rayGenerator_projectiveLinePosRay, intCast_finOne_one]
      ext j
      simp [Subsingleton.elim j 0]
    have hpt : y = ⟨(y.1 0) • ((Int.castAddHom ℝ).compLeft (Fin 1))
        (projectiveLineFan.rayGenerator projectiveLinePosRay),
        projectiveLineFan.smul_mem_support hy
          (projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay)⟩ :=
      Subtype.ext hvec
    conv_lhs => rw [hpt]
    rw [(projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan).map_nonneg_smul
        hy ⟨_, projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay⟩,
      projectiveLineFan.canonicalSupportFunction_apply_rayGenerator isRegular_projectiveLineFan
        projectiveLinePosRay,
      mul_one, abs_of_nonneg hy]
  · have hvec : y.1 = (-y.1 0) •
        ((Int.castAddHom ℝ).compLeft (Fin 1))
          (projectiveLineFan.rayGenerator projectiveLineNegRay) := by
      rw [rayGenerator_projectiveLineNegRay, map_neg, intCast_finOne_one]
      ext j
      simp [Subsingleton.elim j 0]
    have hpt : y = ⟨(-y.1 0) • ((Int.castAddHom ℝ).compLeft (Fin 1))
        (projectiveLineFan.rayGenerator projectiveLineNegRay),
        projectiveLineFan.smul_mem_support (neg_nonneg.2 hy)
          (projectiveLineFan.rayGenerator_mem_support projectiveLineNegRay)⟩ :=
      Subtype.ext hvec
    conv_lhs => rw [hpt]
    rw [(projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan).map_nonneg_smul
        (neg_nonneg.2 hy) ⟨_, projectiveLineFan.rayGenerator_mem_support projectiveLineNegRay⟩,
      projectiveLineFan.canonicalSupportFunction_apply_rayGenerator isRegular_projectiveLineFan
        projectiveLineNegRay,
      mul_one, abs_of_nonpos hy]

/-- On `ℙ¹`, the adelic anticanonical toric height of `x : Fin 1 → ℚˣ` equals
`max(|(x 0).num|, (x 0).den)^2`. -/
theorem projectiveLine_toricAnticanonicalHeight_eq (x : Fin 1 → ℚˣ) :
    toricAnticanonicalHeight projectiveLineFan isRegular_projectiveLineFan
        isComplete_projectiveLineFan (Pi.basisFun ℤ (Fin 1)) x =
      ((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ) ^ 2 := by
  classical
  rw [toricAnticanonicalHeight_def]
  set q : ℚ := (x 0 : ℚ)
  set a : ℕ := q.num.natAbs
  set d : ℕ := q.den
  have ha_ne : a ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (x 0).ne_zero)
  have hd_ne : d ≠ 0 := q.den_nz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hq_abs : |(q : ℝ)| = (a : ℝ) / (d : ℝ) := by
    have hdiv : (q : ℝ) = ((q.num : ℤ) : ℝ) / (d : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) q.num_div_den
      simpa [d] using this.symm
    rw [hdiv, abs_div, abs_of_pos hd_pos, ← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  have harch_arg : (∑ j : Fin 1, (-Real.log |(x j : ℚ)|) •
      ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j)) 0 =
      -Real.log |(q : ℝ)| := by
    simp [q]
  have harch_eq :
      Real.exp ((projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan)
        ⟨∑ j : Fin 1, (-Real.log |(x j : ℚ)|) •
          ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j),
          mem_support_of_isComplete isComplete_projectiveLineFan _⟩) =
      (((max a d : ℕ) : ℝ) ^ 2) / ((a : ℝ) * (d : ℝ)) := by
    rw [canonicalSupportFunction_projectiveLineFan_apply]
    dsimp only
    rw [harch_arg, abs_neg]
    rcases le_total a d with had | hda
    · have hq1 : |(q : ℝ)| ≤ 1 := by
        rw [hq_abs, div_le_one hd_pos]
        exact_mod_cast had
      have hlog_le : Real.log |(q : ℝ)| ≤ 0 :=
        Real.log_nonpos (abs_nonneg _) hq1
      rw [abs_of_nonpos hlog_le, Real.exp_neg, Real.exp_log (abs_pos.2 (Rat.cast_ne_zero.2
        (x 0).ne_zero)), hq_abs, inv_div, max_eq_right had]
      field_simp [ha_pos.ne', hd_pos.ne']
    · have hq1 : 1 ≤ |(q : ℝ)| := by
        rw [hq_abs, one_le_div hd_pos]
        exact_mod_cast hda
      have hlog_ge : 0 ≤ Real.log |(q : ℝ)| := Real.log_nonneg hq1
      rw [abs_of_nonneg hlog_ge, Real.exp_log (abs_pos.2 (Rat.cast_ne_zero.2 (x 0).ne_zero)),
        hq_abs, max_eq_left hda]
      field_simp [ha_pos.ne', hd_pos.ne']
  have hfin_eq : (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^
      ((projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan)
        ⟨∑ j : Fin 1, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) •
          ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j),
          mem_support_of_isComplete isComplete_projectiveLineFan _⟩)) =
      (a : ℝ) * (d : ℝ) := by
    let F : Nat.Primes → ℝ := fun p ↦
      ((p : ℕ) : ℝ) ^ |(padicValRat (p : ℕ) q : ℝ)|
    have hF_congr : (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^
        ((projectiveLineFan.canonicalSupportFunction isRegular_projectiveLineFan)
          ⟨∑ j : Fin 1, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) •
            ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j),
            mem_support_of_isComplete isComplete_projectiveLineFan _⟩)) = F := by
      funext p
      rw [canonicalSupportFunction_projectiveLineFan_apply]
      congr 1
      simp [q]
    rw [hF_congr]
    have hterm_eq : ∀ p : Nat.Primes,
        F p = ((p : ℕ) : ℝ) ^ (a.factorization p) * ((p : ℕ) : ℝ) ^ (d.factorization p) := by
      intro p
      dsimp [F]
      rcases Rat.num_or_den_zero_padicVal q p.2 with hnum0 | hden0
      · have ha0 : a.factorization (p : ℕ) = 0 := by
          rw [← Nat.multiplicity_eq_factorization p.2]
          simpa [a, padicValInt.eq_1] using hnum0
        have hval : |(padicValRat (p : ℕ) q : ℝ)| = (d.factorization (p : ℕ) : ℝ) := by
          rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub,
            Nat.multiplicity_eq_factorization p.2, Int.cast_neg, abs_neg, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hval, ha0, pow_zero, one_mul, Real.rpow_natCast]
      · have hd0 : d.factorization (p : ℕ) = 0 := by
          rw [← Nat.multiplicity_eq_factorization p.2]; exact hden0
        have hval : |(padicValRat (p : ℕ) q : ℝ)| = (a.factorization (p : ℕ) : ℝ) := by
          rw [padicValRat_def, hden0, Nat.cast_zero, sub_zero, padicValInt.eq_1,
            Nat.multiplicity_eq_factorization p.2, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hval, hd0, pow_zero, mul_one, Real.rpow_natCast]
    let S : Finset Nat.Primes := (a.primeFactors ∪ d.primeFactors).subtype Nat.Prime
    have hsupp : Function.mulSupport F ⊆ (S : Set Nat.Primes) := by
      intro p hp
      by_contra hpS
      have hp_not : (p : ℕ) ∉ a.primeFactors ∪ d.primeFactors := fun hmem ↦
        hpS (Finset.mem_coe.2 (Finset.mem_subtype.2 hmem))
      have ha0 : a.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hp_not (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨p.2, hdvd, ha_ne⟩))
      have hd0 : d.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hp_not (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hd_ne⟩))
      apply hp
      rw [hterm_eq p, ha0, hd0, pow_zero, mul_one]
    rw [finprod_eq_prod_of_mulSupport_subset F hsupp]
    simp_rw [hterm_eq]
    rw [Finset.prod_mul_distrib]
    let Sa : Finset Nat.Primes := a.primeFactors.subtype Nat.Prime
    let Sd : Finset Nat.Primes := d.primeFactors.subtype Nat.Prime
    have hSa_sub : Sa ⊆ S := fun p hp ↦
      Finset.mem_subtype.2 (Finset.mem_union_left _ (Finset.mem_subtype.1 hp))
    have hSd_sub : Sd ⊆ S := fun p hp ↦
      Finset.mem_subtype.2 (Finset.mem_union_right _ (Finset.mem_subtype.1 hp))
    have hprod_a : ∏ p ∈ S, ((p : ℕ) : ℝ) ^ (a.factorization p) = (a : ℝ) := by
      rw [← Finset.prod_subset hSa_sub (fun p _ hpnot ↦ by
        have hp_not : (p : ℕ) ∉ a.primeFactors := fun hmem ↦
          hpnot (Finset.mem_subtype.2 hmem)
        have ha0 : a.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            hp_not (Nat.mem_primeFactors.2 ⟨p.2, hdvd, ha_ne⟩)
        rw [ha0, pow_zero])]
      have hbij : ∏ p ∈ Sa, ((p : ℕ) : ℝ) ^ (a.factorization p) =
          ∏ p ∈ a.primeFactors, ((p : ℝ) ^ (a.factorization p)) := by
        refine (Finset.prod_bij (fun p hp ↦ ⟨p, Nat.prime_of_mem_primeFactors hp⟩)
          (fun p hp ↦ Finset.mem_subtype.2 hp) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p hp ↦ ⟨p.1, Finset.mem_subtype.1 hp, rfl⟩) (fun _ _ ↦ rfl)).symm
      rw [hbij]
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha_ne).symm
    have hprod_d : ∏ p ∈ S, ((p : ℕ) : ℝ) ^ (d.factorization p) = (d : ℝ) := by
      rw [← Finset.prod_subset hSd_sub (fun p _ hpnot ↦ by
        have hp_not : (p : ℕ) ∉ d.primeFactors := fun hmem ↦
          hpnot (Finset.mem_subtype.2 hmem)
        have hd0 : d.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            hp_not (Nat.mem_primeFactors.2 ⟨p.2, hdvd, hd_ne⟩)
        rw [hd0, pow_zero])]
      have hbij : ∏ p ∈ Sd, ((p : ℕ) : ℝ) ^ (d.factorization p) =
          ∏ p ∈ d.primeFactors, ((p : ℝ) ^ (d.factorization p)) := by
        refine (Finset.prod_bij (fun p hp ↦ ⟨p, Nat.prime_of_mem_primeFactors hp⟩)
          (fun p hp ↦ Finset.mem_subtype.2 hp) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun p hp ↦ ⟨p.1, Finset.mem_subtype.1 hp, rfl⟩) (fun _ _ ↦ rfl)).symm
      rw [hbij]
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hd_ne).symm
    rw [hprod_a, hprod_d]
  rw [harch_eq, hfin_eq]
  field_simp [ha_pos.ne', hd_pos.ne']

private lemma card_coprime_pairs_Icc {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ ↦ p.1.Coprime p.2)).card =
      2 * Nat.totientPartialSum N - 1 := by
  classical
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ ↦ p.1.Coprime p.2)
  let Seq := S.filter (fun p : ℕ × ℕ ↦ p.1 = p.2)
  let Slt := S.filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let Sgt := S.filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  have hS_split : S = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, d⟩
    simp only [Finset.mem_union, Finset.mem_filter, S, Seq, Slt, Sgt]
    constructor
    · intro h
      rcases lt_trichotomy a d with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, d⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_union, Seq, Slt, Sgt] at h1 h2
    rcases h2 with h2 | h2 <;> omega
  have hdisj2 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    rintro ⟨a, d⟩ h1 h2
    simp only [Finset.mem_filter, Slt, Sgt] at h1 h2
    omega
  have hSeq_card : Seq.card = 1 := by
    have hSeq_eq : Seq = {(1, 1)} := by
      ext ⟨a, d⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq, Seq, S]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, _⟩, hcop⟩, rfl⟩
        exact ⟨(Nat.coprime_self _).1 hcop, (Nat.coprime_self _).1 hcop⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨le_rfl, hN⟩, ⟨le_rfl, hN⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
    rw [hSeq_eq, Finset.card_singleton]
  have hSlt_eq_Sgt : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, d⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Slt, Sgt, S] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · rintro ⟨a, d⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Sgt, S] at hp
      refine ⟨(d, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Slt, S]
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  have hSlt_card : Slt.card = Nat.totientPartialSum N - 1 := by
    have hbij : Slt.card =
        ((Finset.Icc 2 N).sigma fun d ↦ (Finset.Ico 1 d).filter (d.Coprime ·)).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · rintro ⟨a, d⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma,
          Finset.mem_Ico, Slt, S] at hp ⊢
        exact ⟨⟨by omega, hp.1.1.2.2⟩, ⟨hp.1.1.1.1, hp.2⟩, hp.1.2.symm⟩
      · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ h
        have hd : d₁ = d₂ := congrArg Sigma.fst h
        have ha : a₁ = a₂ := by simpa [hd] using (Sigma.ext_iff.1 h).2
        exact Prod.ext ha hd
      · rintro ⟨d, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico] at hp
        refine ⟨(a, d), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Slt, S]
        exact ⟨⟨⟨⟨hp.2.1.1, by omega⟩, ⟨by omega, hp.1.2⟩⟩, hp.2.2.symm⟩, hp.2.1.2⟩
    rw [hbij, Finset.card_sigma]
    have hsum : (∑ d ∈ Finset.Icc 2 N, ((Finset.Ico 1 d).filter (d.Coprime ·)).card) =
        ∑ d ∈ Finset.Icc 2 N, d.totient := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd2 : 2 ≤ d := (Finset.mem_Icc.1 hd).1
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, had⟩, hcop⟩
        exact ⟨had, hcop⟩
      · rintro ⟨had, hcop⟩
        refine ⟨⟨?_, had⟩, hcop⟩
        by_contra ha0
        have ha_eq : a = 0 := by omega
        subst ha_eq
        simp only [Nat.coprime_zero_right] at hcop
        omega
    rw [hsum]
    have hsplit : Nat.totientPartialSum N = 1 + ∑ d ∈ Finset.Icc 2 N, d.totient := by
      rw [Nat.totientPartialSum_def]
      have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp), Nat.totient_one]
    omega
  have hS_card : S.card = Seq.card + (Slt.card + Sgt.card) := by
    rw [hS_split, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  have hT_pos : 1 ≤ Nat.totientPartialSum N := Nat.totientPartialSum_pos_iff.2 hN
  change S.card = 2 * Nat.totientPartialSum N - 1
  rw [hS_card, hSeq_card, ← hSlt_eq_Sgt, hSlt_card]
  omega

/-- Exact lattice-point count on `ℙ¹`: for every `1 ≤ B`, the number of rational torus points
`x : Fin 1 → ℚˣ` of anticanonical height at most `B` is `4 * Nat.totientPartialSum ⌊√B⌋₊ - 2`. -/
theorem projectiveLine_toricRationalPointCount_eq {B : ℝ} (hB : 1 ≤ B) :
    toricRationalPointCount projectiveLineFan isRegular_projectiveLineFan
        isComplete_projectiveLineFan (Pi.basisFun ℤ (Fin 1)) B =
      4 * Nat.totientPartialSum (Nat.floor (Real.sqrt B)) - 2 := by
  classical
  rw [toricRationalPointCount_def]
  set N : ℕ := Nat.floor (Real.sqrt B)
  have hsqrt1 : 1 ≤ Real.sqrt B := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hB
  have hN1 : 1 ≤ N := Nat.floor_pos.2 hsqrt1
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  let P : Finset (Bool × (ℕ × ℕ)) := Finset.univ ×ˢ
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ ↦ p.1.Coprime p.2))
  have hmem_iff : ∀ x : Fin 1 → ℚˣ,
      toricAnticanonicalHeight projectiveLineFan isRegular_projectiveLineFan
        isComplete_projectiveLineFan (Pi.basisFun ℤ (Fin 1)) x ≤ B ↔
        (x 0 : ℚ).num.natAbs ≤ N ∧ (x 0 : ℚ).den ≤ N := fun x ↦ by
    rw [projectiveLine_toricAnticanonicalHeight_eq]
    have hsq : ((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ) ^ 2 ≤ B ↔
        ((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ) ≤ Real.sqrt B := by
      constructor
      · intro h
        calc ((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ)
            = Real.sqrt (((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt B := Real.sqrt_le_sqrt h
      · intro h
        calc ((max (x 0 : ℚ).num.natAbs (x 0 : ℚ).den : ℕ) : ℝ) ^ 2
            ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
          _ = B := Real.sq_sqrt hB0
    rw [hsq, ← Nat.le_floor_iff (Real.sqrt_nonneg B), max_le_iff]
  let fwd : {x : Fin 1 → ℚˣ | toricAnticanonicalHeight projectiveLineFan
      isRegular_projectiveLineFan isComplete_projectiveLineFan
      (Pi.basisFun ℤ (Fin 1)) x ≤ B} → P := fun x ↦
    ⟨(decide (0 < (x.1 0 : ℚ).num), ((x.1 0 : ℚ).num.natAbs, (x.1 0 : ℚ).den)), by
      have hx := (hmem_iff x.1).1 x.2
      have ha1 : 1 ≤ (x.1 0 : ℚ).num.natAbs :=
        Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (x.1 0).ne_zero))
      have hd1 : 1 ≤ (x.1 0 : ℚ).den := (x.1 0 : ℚ).pos
      simp only [P, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, Finset.mem_Icc,
        true_and]
      exact ⟨⟨⟨ha1, hx.1⟩, ⟨hd1, hx.2⟩⟩, (x.1 0 : ℚ).reduced⟩⟩
  let bwd : P → {x : Fin 1 → ℚˣ | toricAnticanonicalHeight projectiveLineFan
      isRegular_projectiveLineFan isComplete_projectiveLineFan
      (Pi.basisFun ℤ (Fin 1)) x ≤ B} := fun y ↦
    let s := y.1.1
    let a := y.1.2.1
    let d := y.1.2.2
    have hy : ((1 ≤ a ∧ a ≤ N) ∧ 1 ≤ d ∧ d ≤ N) ∧ a.Coprime d := by
      simpa [P, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, a, d] using y.2
    let q : ℚ :=
      { num := if s then (a : ℤ) else -(a : ℤ)
        den := d
        den_nz := Nat.ne_of_gt hy.1.2.1
        reduced := by cases s <;> simpa using hy.2 }
    have hq_ne : q ≠ 0 := by
      rw [← Rat.num_ne_zero]
      cases s <;> simp [q] <;> omega
    let x : Fin 1 → ℚˣ := fun _ ↦ Units.mk0 q hq_ne
    ⟨x, (hmem_iff x).2 (by
      have hnum : (x 0 : ℚ).num = q.num := rfl
      have hden : (x 0 : ℚ).den = d := rfl
      rw [hnum, hden]
      refine ⟨?_, hy.1.2.2⟩
      dsimp [q]
      cases s <;> simpa using hy.1.1.2)⟩
  have e : {x : Fin 1 → ℚˣ | toricAnticanonicalHeight projectiveLineFan
      isRegular_projectiveLineFan isComplete_projectiveLineFan
      (Pi.basisFun ℤ (Fin 1)) x ≤ B} ≃ P :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        ext1 j
        rw [Subsingleton.elim j 0]
        apply Units.ext
        apply Rat.ext
        · change (if decide (0 < (x 0 : ℚ).num) then ((x 0 : ℚ).num.natAbs : ℤ)
              else -((x 0 : ℚ).num.natAbs : ℤ)) = (x 0 : ℚ).num
          have hne : (x 0 : ℚ).num ≠ 0 := Rat.num_ne_zero.2 (x 0).ne_zero
          by_cases hpos : 0 < (x 0 : ℚ).num
          · simp [hpos, Int.natAbs_of_nonneg hpos.le]
          · have hneg : (x 0 : ℚ).num < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
            simp [hpos, Int.ofNat_natAbs_of_nonpos hneg.le]
        · rfl
      right_inv := fun ⟨⟨s, a, d⟩, hy⟩ ↦ by
        have hy' : ((1 ≤ a ∧ a ≤ N) ∧ 1 ≤ d ∧ d ≤ N) ∧ a.Coprime d := by
          simpa [P, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] using hy
        apply Subtype.ext
        ext
        · change decide (0 < if s then (a : ℤ) else -(a : ℤ)) = s
          cases s
          · simp
          · simp; omega
        · change (if s then (a : ℤ) else -(a : ℤ)).natAbs = a
          cases s <;> simp
        · rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [P, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  rw [card_coprime_pairs_Icc hN1]
  have hT_pos : 1 ≤ Nat.totientPartialSum N := Nat.totientPartialSum_pos_iff.2 hN1
  omega

/-- **Base-case asymptotic on `ℙ¹`**: under standard Lean axioms, the anticanonical rational torus
point count on `ℙ¹` satisfies `N(ℙ¹(ℚ), B) / B → 12 / π²` as `B → ∞`. -/
theorem projectiveLine_toricRationalPointCount_tendsto :
    Filter.Tendsto (fun B : ℝ ↦
      (toricRationalPointCount projectiveLineFan isRegular_projectiveLineFan
        isComplete_projectiveLineFan (Pi.basisFun ℤ (Fin 1)) B : ℝ) / B)
      Filter.atTop (nhds (12 / Real.pi ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hlog_div : Filter.Tendsto (fun B : ℝ ↦ Real.log (Real.sqrt B) / Real.sqrt B)
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_sqrt_atTop
  have hinv_sqrt : Filter.Tendsto (fun B : ℝ ↦ (Real.sqrt B)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hinv_B : Filter.Tendsto (fun B : ℝ ↦ B⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hterm1 : Filter.Tendsto (fun B : ℝ ↦
      4 * ((Nat.totientPartialSum (Nat.floor (Real.sqrt B)) : ℝ) -
        3 / Real.pi ^ 2 * ((Nat.floor (Real.sqrt B) : ℕ) : ℝ) ^ 2) / B)
      Filter.atTop (nhds 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun B ↦ abs_nonneg _) ?_
      (by simpa using hlog_div.const_mul (4 * C))
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with B hB4
    have hB1 : 1 ≤ B := by linarith
    have hBpos : 0 < B := by linarith
    have hsqrt2 : 2 ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    set N : ℕ := Nat.floor (Real.sqrt B)
    have hN2 : 2 ≤ N := Nat.le_floor hsqrt2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt B := Nat.floor_le (Real.sqrt_nonneg B)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (Real.sqrt B) :=
      Real.log_le_log (by positivity) hN_le_sqrt
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hsqrt_sq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hBpos.le
    dsimp only [Function.comp_def]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hBpos]
    calc 4 * |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| / B
        ≤ 4 * (C * (N : ℝ) * Real.log (N : ℝ)) / B := by
          gcongr
          exact hbound N hN2
      _ ≤ 4 * (C * Real.sqrt B * Real.log (Real.sqrt B)) / (Real.sqrt B * Real.sqrt B) := by
          rw [hsqrt_sq]
          gcongr
      _ = 4 * C * (Real.log (Real.sqrt B) / Real.sqrt B) := by
          have hsqne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
          field_simp [hsqne]
  have hterm2 : Filter.Tendsto (fun B : ℝ ↦
      (12 / Real.pi ^ 2) * (((Nat.floor (Real.sqrt B) : ℕ) : ℝ) ^ 2 / B - 1))
      Filter.atTop (nhds 0) := by
    have hsq_tend : Filter.Tendsto (fun B : ℝ ↦
        ((Nat.floor (Real.sqrt B) : ℕ) : ℝ) ^ 2 / B - 1) Filter.atTop (nhds 0) := by
      refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
      refine squeeze_zero' (Filter.Eventually.of_forall fun B ↦ abs_nonneg _) ?_
        (by simpa using hinv_sqrt.const_mul 2)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with B hB1
      have hBpos : 0 < B := by linarith
      set N : ℕ := Nat.floor (Real.sqrt B)
      have hN_le : (N : ℝ) ≤ Real.sqrt B := Nat.floor_le (Real.sqrt_nonneg B)
      have hlt_N1 : Real.sqrt B < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt B)
      have hdiff_nonpos : (N : ℝ) ^ 2 / B - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hBpos]
        calc (N : ℝ) ^ 2 ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
          _ = B := Real.sq_sqrt hBpos.le
      have hN_diff : 0 ≤ Real.sqrt B - (N : ℝ) := sub_nonneg.2 hN_le
      have hN_diff1 : Real.sqrt B - (N : ℝ) < 1 := by linarith
      have hsq_eq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hBpos.le
      dsimp only [Function.comp_def]
      rw [abs_of_nonpos hdiff_nonpos, neg_sub]
      calc 1 - (N : ℝ) ^ 2 / B = (B - (N : ℝ) ^ 2) / B := by
            field_simp [hBpos.ne']
        _ = ((Real.sqrt B - (N : ℝ)) * (Real.sqrt B + (N : ℝ))) /
              (Real.sqrt B * Real.sqrt B) := by
            rw [hsq_eq]
            have hsub_sq : B - (N : ℝ) ^ 2 =
                (Real.sqrt B - (N : ℝ)) * (Real.sqrt B + (N : ℝ)) := by
              calc B - (N : ℝ) ^ 2 = (Real.sqrt B) ^ 2 - (N : ℝ) ^ 2 := by
                    rw [Real.sq_sqrt hBpos.le]
                _ = (Real.sqrt B - (N : ℝ)) * (Real.sqrt B + (N : ℝ)) := by ring
            rw [hsub_sq]
        _ ≤ (1 * (2 * Real.sqrt B)) / (Real.sqrt B * Real.sqrt B) := by
            gcongr
            linarith
        _ = 2 * (Real.sqrt B)⁻¹ := by
            have hsqne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
            field_simp [hsqne]
    simpa using hsq_tend.const_mul (12 / Real.pi ^ 2)
  have hterm3 : Filter.Tendsto (fun B : ℝ ↦ (-2 : ℝ) * B⁻¹) Filter.atTop (nhds 0) := by
    simpa using hinv_B.const_mul (-2 : ℝ)
  have hsum_tend : Filter.Tendsto (fun B : ℝ ↦
      (4 * ((Nat.totientPartialSum (Nat.floor (Real.sqrt B)) : ℝ) -
        3 / Real.pi ^ 2 * ((Nat.floor (Real.sqrt B) : ℕ) : ℝ) ^ 2) / B +
      (12 / Real.pi ^ 2) * (((Nat.floor (Real.sqrt B) : ℕ) : ℝ) ^ 2 / B - 1) +
      (-2 : ℝ) * B⁻¹) + 12 / Real.pi ^ 2)
      Filter.atTop (nhds (0 + 0 + 0 + 12 / Real.pi ^ 2)) :=
    ((hterm1.add hterm2).add hterm3).add tendsto_const_nhds
  rw [zero_add, zero_add, zero_add] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with B hB1
  have hBpos : 0 < B := by linarith
  have hN1 : 1 ≤ Nat.floor (Real.sqrt B) := by
    refine Nat.floor_pos.2 ?_
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hB1
  have hT_pos : 1 ≤ Nat.totientPartialSum (Nat.floor (Real.sqrt B)) :=
    Nat.totientPartialSum_pos_iff.2 hN1
  have hcount : (toricRationalPointCount projectiveLineFan isRegular_projectiveLineFan
      isComplete_projectiveLineFan (Pi.basisFun ℤ (Fin 1)) B : ℝ) =
      4 * (Nat.totientPartialSum (Nat.floor (Real.sqrt B)) : ℝ) - 2 := by
    rw [projectiveLine_toricRationalPointCount_eq hB1]
    have h4 : 2 ≤ 4 * Nat.totientPartialSum (Nat.floor (Real.sqrt B)) := by omega
    rw [Nat.cast_sub h4]
    push_cast
    rfl
  rw [hcount]
  field_simp [hBpos.ne']
  ring

/-- The rational Picard rank of `ℙ¹` equals `1`. -/
theorem projectiveLine_picardRank_eq_one :
    Module.finrank ℚ (ℚ ⊗[ℤ] projectiveLineFan.ToricPicardGroup) = 1 := by
  let e : projectiveLineFan.ToricPicardGroup ≃+ ℤ :=
    (projectiveLineFan.toricPicardEquivClassGroup isRegular_projectiveLineFan).trans
      projectiveLineToricClassGroupEquivInt
  let eQ : (ℚ ⊗[ℤ] projectiveLineFan.ToricPicardGroup) ≃ₗ[ℚ] (ℚ ⊗[ℤ] ℤ) :=
    LinearEquiv.baseChange ℤ ℚ _ _ e.toIntLinearEquiv
  rw [eQ.finrank_eq, Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := ℤ),
    Module.finrank_self]

end ProjectiveLine

section SharpnessAndManin

/-- **Sharpness witness for `1 ≤ m`**: in dimension `m = 0`, the unique regular complete fan `Φ₀`
on `Fin 0 → ℝ` admits a strictly upper convex support function (`0`), yet has Picard rank `0`,
rational torus point count `1` for every `B ≥ 1`, and fails the Batyrev–Tschinkel asymptotic for
every `Θ > 0`. -/
theorem batyrev_tschinkel_sharpness_dim_zero :
    ∃ (Φ₀ : Fan ((Int.castAddHom ℝ).compLeft (Fin 0))) (hreg : Φ₀.IsRegular)
      (hcomp : Φ₀.IsComplete),
      (∃ ψ : Φ₀.SupportFunction, ψ.IsStrictlyUpperConvex) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] Φ₀.ToricPicardGroup) = 0 ∧
      (∀ B : ℝ, 1 ≤ B →
        toricRationalPointCount Φ₀ hreg hcomp (Pi.basisFun ℤ (Fin 0)) B = 1) ∧
      (∀ Θ : ℝ, 0 < Θ → ¬ Filter.Tendsto (fun B : ℝ ↦
        (toricRationalPointCount Φ₀ hreg hcomp (Pi.basisFun ℤ (Fin 0)) B : ℝ) /
          (B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ₀.ToricPicardGroup) - 1)))
        Filter.atTop (nhds (Θ /
          (((Module.finrank ℚ (ℚ ⊗[ℤ] Φ₀.ToricPicardGroup) - 1).factorial : ℕ) : ℝ)))) := by
  let i₀ := (Int.castAddHom ℝ).compLeft (Fin 0)
  let hi₀ : IsIntegralLattice i₀ := isIntegralLattice_intCast 0
  let Φ₀ : Fan i₀ := Fan.ofCone hi₀ (isRegularCone_bot hi₀).toIsToricCone
  have hreg : Φ₀.IsRegular := Fan.isRegular_ofCone hi₀ (isRegularCone_bot hi₀)
  have hcomp : Φ₀.IsComplete := by
    rw [Fan.isComplete_iff]
    intro x
    refine ⟨⊥, (Fan.mem_ofCone_cones hi₀ (isRegularCone_bot hi₀).toIsToricCone).2
      (PointedCone.IsFaceOf.refl ⊥), ?_⟩
    exact Subsingleton.elim x 0 ▸ zero_mem _
  have hproj : ∃ ψ : Φ₀.SupportFunction, ψ.IsStrictlyUpperConvex := by
    refine ⟨0, Fan.SupportFunction.isStrictlyUpperConvex_iff.2 fun σ _ ↦
      ⟨0, fun _ _ ↦ by simp, fun y hy ↦ ?_⟩⟩
    exfalso
    apply hy
    have hy0 : y.1 = 0 := Subsingleton.elim y.1 0
    rw [hy0]
    exact zero_mem σ
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] Φ₀.ToricPicardGroup) = 0 := by
    have _ : Subsingleton Φ₀.ToricPicardGroup :=
      Fan.subsingleton_toricPicardGroup_ofCone hi₀ (isRegularCone_bot hi₀).toIsToricCone
    exact Module.finrank_zero_of_subsingleton
  have hcount : ∀ B : ℝ, 1 ≤ B →
      toricRationalPointCount Φ₀ hreg hcomp (Pi.basisFun ℤ (Fin 0)) B = 1 := fun B hB ↦ by
    rw [toricRationalPointCount_def]
    have huniv : {x : Fin 0 → ℚˣ |
        toricAnticanonicalHeight Φ₀ hreg hcomp (Pi.basisFun ℤ (Fin 0)) x ≤ B} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [toricAnticanonicalHeight_def]
      have harch : Real.exp ((Φ₀.canonicalSupportFunction hreg)
          ⟨∑ j : Fin 0, (-Real.log |(x j : ℚ)|) • i₀ (Pi.basisFun ℤ (Fin 0) j),
            mem_support_of_isComplete hcomp _⟩) = 1 := by
        have h0 : (⟨∑ j : Fin 0, (-Real.log |(x j : ℚ)|) • i₀ (Pi.basisFun ℤ (Fin 0) j),
            mem_support_of_isComplete hcomp _⟩ : Φ₀.support) =
            ⟨0, mem_support_of_isComplete hcomp 0⟩ := by
          ext1; simp
        rw [h0, (Φ₀.canonicalSupportFunction hreg).map_zero, Real.exp_zero]
      have hfin : (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ₀.canonicalSupportFunction hreg)
          ⟨∑ j : Fin 0, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) • i₀ (Pi.basisFun ℤ (Fin 0) j),
            mem_support_of_isComplete hcomp _⟩)) = 1 := by
        have h1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((Φ₀.canonicalSupportFunction hreg)
            ⟨∑ j : Fin 0, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) •
              i₀ (Pi.basisFun ℤ (Fin 0) j),
              mem_support_of_isComplete hcomp _⟩) = 1 := fun p ↦ by
          have h0 : (⟨∑ j : Fin 0, ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) •
              i₀ (Pi.basisFun ℤ (Fin 0) j),
              mem_support_of_isComplete hcomp _⟩ : Φ₀.support) =
              ⟨0, mem_support_of_isComplete hcomp 0⟩ := by
            ext1; simp
          rw [h0, (Φ₀.canonicalSupportFunction hreg).map_zero, Real.rpow_zero]
        rw [finprod_congr h1, finprod_one]
      rw [harch, hfin, mul_one]
      exact hB
    rw [huniv]
    exact Nat.card_unique
  refine ⟨Φ₀, hreg, hcomp, hproj, hrank, hcount, fun Θ hΘ htend ↦ ?_⟩
  rw [hrank] at htend
  simp only [Nat.zero_sub, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at htend
  have hzero : Filter.Tendsto (fun B : ℝ ↦
      (toricRationalPointCount Φ₀ hreg hcomp (Pi.basisFun ℤ (Fin 0)) B : ℝ) / B)
      Filter.atTop (nhds 0) := by
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with B hB
    rw [hcount B hB, Nat.cast_one, one_div]
  have hΘ0 : Θ = 0 := tendsto_nhds_unique htend hzero
  linarith

/-- **Sharpness witness for completeness (`Φ.IsComplete`)**: the standard affine-ray fan
`affineRayFan` in `Fin 1 → ℝ` is regular and has `m = 1`, yet fails completeness (`(-1)` lies
outside its support), has Picard rank `0`, and exhibits an infinite family of rational torus
points whose archimedean exponent vectors lie outside `affineRayFan.support`. -/
theorem affineRayFan_not_complete_witness :
    affineRayFan.IsRegular ∧
    ¬ affineRayFan.IsComplete ∧
    (-1 : Fin 1 → ℝ) ∉ affineRayFan.support ∧
    Module.finrank ℚ (ℚ ⊗[ℤ] affineRayFan.ToricPicardGroup) = 0 ∧
    Set.Infinite {x : Fin 1 → ℚˣ |
      (∑ j : Fin 1, (-Real.log |(x j : ℚ)|) •
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j)) ∉
          affineRayFan.support} := by
  have hnot_mem : (-1 : Fin 1 → ℝ) ∉ affineRayFan.support := by
    rw [support_affineRayFan, SetLike.mem_coe, mem_affineRayCone_iff]
    norm_num
  have hnot_comp : ¬ affineRayFan.IsComplete := fun hcomp ↦
    hnot_mem (mem_support_of_isComplete hcomp _)
  have hrank : Module.finrank ℚ (ℚ ⊗[ℤ] affineRayFan.ToricPicardGroup) = 0 := by
    have _ : Subsingleton affineRayFan.ToricPicardGroup :=
      Fan.subsingleton_toricPicardGroup_ofCone (isIntegralLattice_intCast 1)
        isRegularCone_affineRayCone.toIsToricCone
    exact Module.finrank_zero_of_subsingleton
  have hinf : Set.Infinite {x : Fin 1 → ℚˣ |
      (∑ j : Fin 1, (-Real.log |(x j : ℚ)|) •
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (Pi.basisFun ℤ (Fin 1) j)) ∉
          affineRayFan.support} := by
    let f : ℕ → (Fin 1 → ℚˣ) := fun n _ ↦ Units.mk0 ((n + 2 : ℕ) : ℚ) (by positivity)
    have hfinj : Function.Injective f := fun a b hab ↦ by
      have h0 : ((f a 0 : ℚˣ) : ℚ) = ((f b 0 : ℚˣ) : ℚ) := congrArg Units.val (congrFun hab 0)
      have hnat : a + 2 = b + 2 := by
        simpa [f] using h0
      omega
    refine Set.infinite_of_injective_forall_mem hfinj fun n ↦ ?_
    rw [Set.mem_ofPred_eq, support_affineRayFan, SetLike.mem_coe, mem_affineRayCone_iff]
    simp only [f, Fintype.sum_unique, basisFun_finOne_eq_one,
      intCast_finOne_one, Units.val_mk0, Rat.cast_natCast, smul_eq_mul, Pi.smul_apply,
      Pi.one_apply, mul_one, not_le]
    have hgt1 : (1 : ℝ) < |((n + 2 : ℕ) : ℝ)| := by
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      rw [abs_of_nonneg (by positivity)]
      linarith
    exact neg_lt_zero.2 (Real.log_pos hgt1)
  exact ⟨isRegular_affineRayFan, hnot_comp, hnot_mem, hrank, hinf⟩

/-- **Extended-height sharpness witness for completeness**: on the regular incomplete single-ray
fan `Φ₁` in `Fin 2 → ℝ`, extending `canonicalSupportFunction` by `0` outside `Φ₁.support` yields
infinitely many rational torus points `(1, n + 2)` (`n : ℕ`) of extended height `1`, refuting
Northcott finiteness without completeness. -/
theorem incomplete_singleRay_finTwo_extendedHeight_infinite :
    ∃ (Φ₁ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hreg : Φ₁.IsRegular)
      (ψext : (Fin 2 → ℝ) → ℝ),
      ¬ Φ₁.IsComplete ∧
      (∀ y (hy : y ∈ Φ₁.support), ψext y = Φ₁.canonicalSupportFunction hreg ⟨y, hy⟩) ∧
      (∀ y, y ∉ Φ₁.support → ψext y = 0) ∧
      Set.Infinite {x : Fin 2 → ℚˣ |
        Real.exp (ψext (∑ j : Fin 2, (-Real.log |(x j : ℚ)|) •
          ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) j))) *
        ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (ψext (∑ j : Fin 2,
          ((padicValRat (p : ℕ) (x j : ℚ) : ℤ) : ℝ) •
            ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.basisFun ℤ (Fin 2) j))) ≤ 1} := by
  classical
  let i₂ := (Int.castAddHom ℝ).compLeft (Fin 2)
  let hi₂ : IsIntegralLattice i₂ := isIntegralLattice_intCast 2
  let b₂ := Pi.basisFun ℤ (Fin 2)
  let σ₀ : PointedCone ℝ (Fin 2 → ℝ) := PointedCone.hull ℝ {i₂ (b₂ 0)}
  have hreg_cone : IsRegularCone i₂ σ₀ := isRegularCone_hull_singleton hi₂ (b₂.isPrimitive 0)
  let Φ₁ : Fan i₂ := Fan.ofCone hi₂ hreg_cone.toIsToricCone
  have hreg : Φ₁.IsRegular := Fan.isRegular_ofCone hi₂ hreg_cone
  let ψext : (Fin 2 → ℝ) → ℝ := fun y ↦
    if hy : y ∈ Φ₁.support then Φ₁.canonicalSupportFunction hreg ⟨y, hy⟩ else 0
  have hsupp_coord1 : ∀ y : Fin 2 → ℝ, y ∈ Φ₁.support → y 1 = 0 := fun y hy ↦ by
    rw [Fan.support_ofCone] at hy
    obtain ⟨r, _, hr⟩ := PointedCone.mem_hull_singleton.1 hy
    have h1 := congrFun hr 1
    simpa [i₂, b₂, Pi.basisFun_apply] using h1.symm
  have hnot_comp : ¬ Φ₁.IsComplete := fun hcomp ↦ by
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Φ₁.support := mem_support_of_isComplete hcomp _
    have h0 := hsupp_coord1 _ hmem
    norm_num at h0
  refine ⟨Φ₁, hreg, ψext, hnot_comp, fun y hy ↦ dite_eq_left hy, fun y hy ↦ dite_eq_right hy, ?_⟩
  let pts : ℕ → (Fin 2 → ℚˣ) := fun n j ↦
    if j = 0 then 1 else Units.mk0 ((n + 2 : ℕ) : ℚ) (by positivity)
  have hpts_inj : Function.Injective pts := fun a b hab ↦ by
    have h1 : ((pts a 1 : ℚˣ) : ℚ) = ((pts b 1 : ℚˣ) : ℚ) := congrArg Units.val (congrFun hab 1)
    have hnat : a + 2 = b + 2 := by
      simpa [pts] using h1
    omega
  refine Set.infinite_of_injective_forall_mem hpts_inj fun n ↦ ?_
  have harch_not : (∑ j : Fin 2, (-Real.log |(pts n j : ℚ)|) • i₂ (b₂ j)) ∉ Φ₁.support := by
    intro hmem
    have h1 := hsupp_coord1 _ hmem
    have hcalc : (∑ j : Fin 2, (-Real.log |(pts n j : ℚ)|) • i₂ (b₂ j)) 1 =
        -Real.log ((n + 2 : ℕ) : ℝ) := by
      simp [Fin.sum_univ_two, pts, i₂, b₂, Pi.basisFun_apply]
    rw [hcalc] at h1
    have hgt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos hgt1
    linarith
  have harch_zero : ψext (∑ j : Fin 2, (-Real.log |(pts n j : ℚ)|) • i₂ (b₂ j)) = 0 :=
    dite_eq_right harch_not
  have harch1 : Real.exp (ψext (∑ j : Fin 2, (-Real.log |(pts n j : ℚ)|) • i₂ (b₂ j))) = 1 := by
    rw [harch_zero, Real.exp_zero]
  have hpadic_zero : ∀ p : Nat.Primes,
      ψext (∑ j : Fin 2, ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)) = 0 := by
    intro p
    have hsum1 : (∑ j : Fin 2, ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)) =
        fun j ↦ if j = 1 then (padicValRat (p : ℕ) ((n + 2 : ℕ) : ℚ) : ℝ) else 0 := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_two, pts, i₂, b₂, Pi.basisFun_apply]
    by_cases hval : padicValRat (p : ℕ) ((n + 2 : ℕ) : ℚ) = 0
    · have h0 : (∑ j : Fin 2, ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)) = 0 := by
        rw [hsum1, hval]
        ext j; fin_cases j <;> simp
      have h0mem : (0 : Fin 2 → ℝ) ∈ Φ₁.support :=
        Φ₁.zero_mem_support ((Fan.mem_ofCone_cones hi₂ hreg_cone.toIsToricCone).2
          (PointedCone.IsFaceOf.refl σ₀))
      rw [h0]
      dsimp only [ψext]
      rw [dite_eq_left h0mem, (Φ₁.canonicalSupportFunction hreg).map_zero]
    · have hnot : (∑ j : Fin 2, ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)) ∉
          Φ₁.support := fun hmem ↦ by
        have h1 := hsupp_coord1 _ hmem
        rw [hsum1] at h1
        simp only [ite_true, Int.cast_eq_zero] at h1
        exact hval h1
      exact dite_eq_right hnot
  have hfin1 : (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (ψext (∑ j : Fin 2,
      ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)))) = 1 := by
    have h1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (ψext (∑ j : Fin 2,
        ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j))) = 1 := fun p ↦ by
      rw [hpadic_zero p, Real.rpow_zero]
    rw [finprod_congr h1, finprod_one]
  rw [Set.mem_ofPred_eq]
  change Real.exp (ψext (∑ j : Fin 2, (-Real.log |(pts n j : ℚ)|) • i₂ (b₂ j))) *
    (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (ψext (∑ j : Fin 2,
      ((padicValRat (p : ℕ) (pts n j : ℚ) : ℤ) : ℝ) • i₂ (b₂ j)))) ≤ 1
  rw [harch1, hfin1, mul_one]

/-- **Batyrev–Tschinkel theorem on Manin's conjecture for smooth projective split toric
varieties** (V. V. Batyrev and Yu. Tschinkel, *J. Algebraic Geom.* 7 (1998), 15–53): for every
smooth complete projective split toric fan `F` of dimension `1 ≤ m` with integral basis `b`,
there exists a positive leading constant `Theta > 0` such that
`N(T(ℚ), H_{-K}, B) / (B * (log B)^{r - 1}) → Theta / (r - 1)!`, where
`r = Module.finrank ℚ (ℚ ⊗[ℤ] F.ToricPicardGroup)`. -/
theorem batyrev_tschinkel_manin_split_toric {N : Type u} {V : Type v}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (F : Fan i)
    (hreg : F.IsRegular) (hcomp : F.IsComplete)
    (_hproj : ∃ psi : F.SupportFunction, psi.IsStrictlyUpperConvex)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ Theta : ℝ, 0 < Theta ∧
      Filter.Tendsto (fun B : ℝ ↦
        (toricRationalPointCount F hreg hcomp b B : ℝ) /
          (B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] F.ToricPicardGroup) - 1)))
        Filter.atTop
        (nhds (Theta /
          (((Module.finrank ℚ (ℚ ⊗[ℤ] F.ToricPicardGroup) - 1).factorial : ℕ) : ℝ))) := by
  have hcount : ∀ B : ℝ,
      toricRationalPointCount F hreg hcomp b B = 2 ^ m * toricTorsorCount F hreg hcomp B := by
    intro B
    let e := toricTorsorEquiv F hreg hcomp b
    have hH : ∀ x : Fin m → ℚˣ,
        toricAnticanonicalHeight F hreg hcomp b x = toricTorsorHeight F hreg hcomp (e x).2.1 :=
      fun x ↦ by
        rw [toricAnticanonicalHeight_def]
        exact adelicToricHeight_eq_toricTorsorHeight F hreg hcomp b x
    let eB : {x : Fin m → ℚˣ | toricAnticanonicalHeight F hreg hcomp b x ≤ B} ≃
        (Fin m → Bool) × {u : ToricTorsorTuple F | toricTorsorHeight F hreg hcomp u.1 ≤ B} :=
      { toFun := fun x ↦ ⟨(e x.1).1, ⟨(e x.1).2, by
          change toricTorsorHeight F hreg hcomp (e x.1).2.1 ≤ B; rw [← hH x.1]; exact x.2⟩⟩
        invFun := fun p ↦ ⟨e.symm (p.1, p.2.1), by
          change toricAnticanonicalHeight F hreg hcomp b (e.symm (p.1, p.2.1)) ≤ B
          rw [hH, Equiv.apply_symm_apply]; exact p.2.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun ⟨s, ⟨u, _⟩⟩ ↦ by simp [Equiv.apply_symm_apply] }
    rw [toricRationalPointCount_def, toricTorsorCount_def, Nat.card_congr eB, Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨Θ₀, hΘ₀, htend⟩ := exists_tendsto_toricTorsorCount F hreg hcomp hm b
  refine ⟨(2 : ℝ) ^ m * Θ₀, by positivity, ?_⟩
  simpa only [hcount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using
    htend.const_mul ((2 : ℝ) ^ m)

/-- Ratio form of the Batyrev–Tschinkel Manin asymptotic for smooth projective split toric
varieties: `N(T(ℚ), H_{-K}, B) / ((Θ / (r - 1)!) * B * (log B)^{r - 1}) → 1` as `B → ∞`. -/
theorem batyrev_tschinkel_manin_split_toric_asymptotic {N : Type u} {V : Type v}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (hproj : ∃ ψ : Φ.SupportFunction, ψ.IsStrictlyUpperConvex)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ Θ : ℝ, 0 < Θ ∧
      Filter.Tendsto (fun B : ℝ ↦
        (toricRationalPointCount Φ hreg hcomp b B : ℝ) /
          ((Θ /
              (((Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1).factorial : ℕ) : ℝ)) *
            B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1)))
        Filter.atTop (nhds 1) := by
  obtain ⟨Θ, hΘ, htend⟩ := batyrev_tschinkel_manin_split_toric Φ hreg hcomp hproj hm b
  set k : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  set c : ℝ := Θ / (((k - 1).factorial : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos hΘ (Nat.cast_pos.2 (Nat.factorial_pos _))
  refine ⟨Θ, hΘ, ?_⟩
  have hdiv : Filter.Tendsto (fun B : ℝ ↦
      ((toricRationalPointCount Φ hreg hcomp b B : ℝ) /
        (B * (Real.log B) ^ (k - 1))) / c)
      Filter.atTop (nhds (c / c)) :=
    htend.div tendsto_const_nhds hc_pos.ne'
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr fun B ↦ ?_
  rw [div_div]
  congr 1
  ring

/-- Eventually-effective two-sided order-of-magnitude bounds
`c₁ * B * (log B)^{r - 1} ≤ N(T(ℚ), H_{-K}, B) ≤ c₂ * B * (log B)^{r - 1}` for smooth projective
split toric varieties. -/
theorem eventually_toricRationalPointCount_bounds {N : Type u} {V : Type v}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (hproj : ∃ ψ : Φ.SupportFunction, ψ.IsStrictlyUpperConvex)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ B : ℝ in Filter.atTop,
      c₁ * B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1) ≤
        (toricRationalPointCount Φ hreg hcomp b B : ℝ) ∧
      (toricRationalPointCount Φ hreg hcomp b B : ℝ) ≤
        c₂ * B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1) := by
  obtain ⟨Θ, hΘ, htend⟩ := batyrev_tschinkel_manin_split_toric_asymptotic Φ hreg hcomp hproj hm b
  set k : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  set c : ℝ := Θ / (((k - 1).factorial : ℕ) : ℝ)
  have hc_pos : 0 < c := div_pos hΘ (Nat.cast_pos.2 (Nat.factorial_pos _))
  refine ⟨c / 2, by positivity, 3 * c / 2, by positivity, ?_⟩
  have hmem : Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) ∈ nhds (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [htend.eventually hmem, Filter.eventually_ge_atTop (Real.exp 1)] with B hB hBe
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hBe
  have hlog1 : 1 ≤ Real.log B := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hBe
  have hdenom : 0 < c * B * (Real.log B) ^ (k - 1) := by positivity
  have hlow := (le_div_iff₀ hdenom).1 hB.1.le
  have hhigh := (div_le_iff₀ hdenom).1 hB.2.le
  refine ⟨?_, ?_⟩
  · calc (c / 2) * B * (Real.log B) ^ (k - 1) = (1 / 2) * (c * B * (Real.log B) ^ (k - 1)) := by
          ring
      _ ≤ (toricRationalPointCount Φ hreg hcomp b B : ℝ) := by linarith
  · calc (toricRationalPointCount Φ hreg hcomp b B : ℝ)
        ≤ (3 / 2) * (c * B * (Real.log B) ^ (k - 1)) := by linarith
      _ = (3 * c / 2) * B * (Real.log B) ^ (k - 1) := by ring

/-- The anticanonical rational torus point count on every smooth projective split toric variety
diverges to `∞` as `B → ∞`. -/
theorem tendsto_toricRationalPointCount_atTop {N : Type u} {V : Type v}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    (hproj : ∃ ψ : Φ.SupportFunction, ψ.IsStrictlyUpperConvex)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    Filter.Tendsto (fun B : ℝ ↦ (toricRationalPointCount Φ hreg hcomp b B : ℝ))
      Filter.atTop Filter.atTop := by
  obtain ⟨c₁, hc₁, _, _, hev⟩ := eventually_toricRationalPointCount_bounds Φ hreg hcomp hproj hm b
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_id.const_mul_atTop hc₁)
  filter_upwards [hev, Filter.eventually_ge_atTop (Real.exp 1)] with B hB hBe
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hBe
  have hlog1 : 1 ≤ Real.log B := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hBe
  have hpow1 : 1 ≤ (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1) :=
    one_le_pow₀ hlog1
  calc c₁ * B = c₁ * B * 1 := (mul_one _).symm
    _ ≤ c₁ * B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1) :=
        mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hc₁.le hBpos.le)
    _ ≤ (toricRationalPointCount Φ hreg hcomp b B : ℝ) := hB.1

end SharpnessAndManin

end AlgebraicGeometry.Toric
