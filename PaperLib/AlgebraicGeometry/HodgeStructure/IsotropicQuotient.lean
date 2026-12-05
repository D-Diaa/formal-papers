module

public import PaperLib.AlgebraicGeometry.HodgeStructure.NeronSeveri.Basic
public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.Geometry.Hodge.InducedPolarization
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.Submodule.Primitive

import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Isotropic Subquotients, Bilinear Divisibility, and Essential Weight-Two Hodge Structures

Domain-agnostic theory of isotropic subquotients `η^⊥ / R η` for symmetric bilinear forms,
integral divisibility of lattice vectors, hyperbolic and divisibility-`k` reduction isometries,
stabilizer descent to the isotropic subquotient, and the essential weight-`2` pure Hodge structure
and arithmetic Markman–Markushevich period-domain quotient associated to an isotropic `(1, 1)`
Hodge class.

## Main declarations

- **Bilinear isotropic subquotients & divisibility (`LinearMap.BilinForm`)**:
  `isotropicOrthogonal`, `isotropicLineSubmodule`, `isotropicQuotient`, `isotropicQuotientMk`,
  `isotropicQuotientForm`, `isSymm_isotropicQuotientForm`, `hyperbolicOrthogonalIsometryEquiv`,
  `IsBilinDivisibility`, `bilinDivisibility`, `bilinDivisibility_dvd`,
  `exists_apply_eq_bilinDivisibility`, `bilinDivisibility_eq_iff`,
  `bilinDivisibility_eq_one_iff_surjective`, `bilinDivisibility_zero`, `stabilizerSubgroup`,
  `stabilizerToIsotropicQuotient`.
- **Hyperbolic & divisibility-`k` reductions (`TauCeti.IntegralLattice`)**:
  `hyperbolicSumIsotropicVector`, `bilinDivisibility_hyperbolicSumIsotropicVector`,
  `hyperbolicSumIsotropicQuotientIsometry`, `divisibilityLattice`, `divisibilityIsotropicVector`,
  `bilinDivisibility_divisibilityIsotropicVector`, `divisibilityIsotropicQuotientIsometry`,
  `divisibilityTwoIsotropicQuotientIsometry`.
- **Essential weight-`2` Hodge structure & Markman–Markushevich space (`TauCeti.Hodge`)**:
  `isotropicOrthogonalSubstructure`, `isotropicLineSubstructure`, `essentialIntegralCarrier`,
  `essentialRationalCarrier`, `essentialComplexCarrier`, `essentialHodgeStructure`,
  `essentialHodgeStructure_hodgeNumber_of_ne_one`, `essentialHodgeStructure_hodgeNumber_two`,
  `essentialHodgeStructure_hodgeNumber_zero`, `essentialHodgeStructure_hodgeNumber_one_add_two`,
  `finrank_essentialHodgeStructure_add_two`, `free_isotropicQuotient`,
  `isBaseChange_isotropicQuotientComplexMap`, `isotropicPeriodPoint`, `markmanMarkushevichAction`,
  `markmanMarkushevichSpace`, `markmanMarkushevichMk`, `markmanMarkushevichMk_eq_iff`.
-/

public section

open IsBaseChange Module
open LinearMap (BilinForm)
open scoped TensorProduct

/-! ### 1. Symmetric Bilinear Isotropic Reduction, Divisibility, and Stabilizer Descent -/

namespace LinearMap.BilinForm

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The orthogonal complement `η^⊥ = (R ∙ η)^⊥` of `η : V` with respect to `Q`. -/
def isotropicOrthogonal (Q : BilinForm R V) (η : V) : Submodule R V :=
  Q.orthogonal (Submodule.span R {η})

theorem isotropicOrthogonal_def (Q : BilinForm R V) (η : V) :
    Q.isotropicOrthogonal η = Q.orthogonal (Submodule.span R {η}) := by rfl

@[simp, grind =]
theorem mem_isotropicOrthogonal_iff {Q : BilinForm R V} {η x : V} :
    x ∈ Q.isotropicOrthogonal η ↔ Q η x = 0 := by
  rw [isotropicOrthogonal_def, mem_orthogonal_iff]
  refine ⟨fun h ↦ h η (Submodule.subset_span rfl), fun h y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul, LinearMap.smul_apply, h, smul_zero]

theorem isotropicOrthogonal_eq_ker (Q : BilinForm R V) (η : V) :
    Q.isotropicOrthogonal η = LinearMap.ker (Q η) := by ext x; exact mem_isotropicOrthogonal_iff

theorem self_mem_isotropicOrthogonal {Q : BilinForm R V} {η : V} (hη : Q η η = 0) :
    η ∈ Q.isotropicOrthogonal η := mem_isotropicOrthogonal_iff.mpr hη

theorem span_singleton_le_isotropicOrthogonal {Q : BilinForm R V} {η : V} (hη : Q η η = 0) :
    Submodule.span R {η} ≤ Q.isotropicOrthogonal η :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (self_mem_isotropicOrthogonal hη)

/-- The isotropic line `R ∙ ⟨η, ...⟩` inside `Q.isotropicOrthogonal η` for `hη : Q η η = 0`. -/
def isotropicLineSubmodule (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Submodule R (Q.isotropicOrthogonal η) := Submodule.span R {⟨η, self_mem_isotropicOrthogonal hη⟩}

theorem isotropicLineSubmodule_def (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Q.isotropicLineSubmodule hη = Submodule.span R {⟨η, self_mem_isotropicOrthogonal hη⟩} := by rfl

@[simp, grind =]
theorem mem_isotropicLineSubmodule_iff {Q : BilinForm R V} {η : V} (hη : Q η η = 0)
    {x : Q.isotropicOrthogonal η} :
    x ∈ Q.isotropicLineSubmodule hη ↔ ∃ c : R, c • η = (x : V) := by
  rw [isotropicLineSubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩

theorem isotropicLineSubmodule_eq_comap (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Q.isotropicLineSubmodule hη = (Submodule.span R {η}).comap (Q.isotropicOrthogonal η).subtype :=
  by ext x; simp [Submodule.mem_span_singleton]

/-- The isotropic subquotient `η^⊥ / R η` of `(V, Q)` at an isotropic vector `η`. -/
abbrev isotropicQuotient (Q : BilinForm R V) {η : V} (hη : Q η η = 0) : Type _ :=
  Q.isotropicOrthogonal η ⧸ Q.isotropicLineSubmodule hη

/-- The canonical `R`-linear quotient projection `η^⊥ →ₗ[R] η^⊥ / R η`. -/
def isotropicQuotientMk (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Q.isotropicOrthogonal η →ₗ[R] Q.isotropicQuotient hη := (Q.isotropicLineSubmodule hη).mkQ

theorem isotropicQuotientMk_def (Q : BilinForm R V) {η : V} (hη : Q η η = 0)
    (x : Q.isotropicOrthogonal η) : Q.isotropicQuotientMk hη x = Submodule.Quotient.mk x := by rfl

theorem isotropicQuotientMk_surjective (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Function.Surjective (Q.isotropicQuotientMk hη) := Submodule.mkQ_surjective _

@[simp, grind =]
theorem isotropicQuotientMk_eq_zero_iff {Q : BilinForm R V} {η : V} (hη : Q η η = 0)
    {x : Q.isotropicOrthogonal η} :
    Q.isotropicQuotientMk hη x = 0 ↔ ∃ c : R, c • η = (x : V) :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_isotropicLineSubmodule_iff hη)

theorem isotropicQuotientMk_eq_iff {Q : BilinForm R V} {η : V} (hη : Q η η = 0)
    {x y : Q.isotropicOrthogonal η} :
    Q.isotropicQuotientMk hη x = Q.isotropicQuotientMk hη y ↔ ∃ c : R, c • η = (x : V) - y := by
  rw [← sub_eq_zero, ← map_sub, isotropicQuotientMk_eq_zero_iff, Submodule.coe_sub]

@[simp, grind =]
theorem isotropicQuotientMk_self (Q : BilinForm R V) {η : V} (hη : Q η η = 0) :
    Q.isotropicQuotientMk hη ⟨η, self_mem_isotropicOrthogonal hη⟩ = 0 :=
  (isotropicQuotientMk_eq_zero_iff hη).mpr ⟨1, one_smul R η⟩

/-- The symmetric bilinear form induced by `Q` on the isotropic subquotient `η^⊥ / R η`. -/
def isotropicQuotientForm (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V} (hη : Q η η = 0) :
    BilinForm R (Q.isotropicQuotient hη) := by
  have hsymm : LinearMap.IsSymm (Q.restrict (Q.isotropicOrthogonal η)) := ⟨fun x y ↦ hQ.eq x.1 y.1⟩
  refine hsymm.isRefl.liftQ₂ (Q.restrict (Q.isotropicOrthogonal η))
    (Q.isotropicLineSubmodule hη) fun x hx ↦ LinearMap.ext fun y ↦ ?_
  obtain ⟨c, hc⟩ := (mem_isotropicLineSubmodule_iff hη).mp hx; change Q x.1 y.1 = 0
  rw [← hc, map_smul, LinearMap.smul_apply, mem_isotropicOrthogonal_iff.mp y.2, smul_zero]

@[simp, grind =]
theorem isotropicQuotientForm_mk (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V} (hη : Q η η = 0)
    (x y : Q.isotropicOrthogonal η) :
    Q.isotropicQuotientForm hQ hη (Q.isotropicQuotientMk hη x) (Q.isotropicQuotientMk hη y) =
      Q x y := by rfl

@[simp]
theorem isotropicQuotientForm_quotientMk (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V}
    (hη : Q η η = 0) (x y : Q.isotropicOrthogonal η) :
    Q.isotropicQuotientForm hQ hη (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Q x y := by
  rfl

/-- The induced form `Q.isotropicQuotientForm hQ hη` is symmetric. -/
theorem isSymm_isotropicQuotientForm (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V}
    (hη : Q η η = 0) : (Q.isotropicQuotientForm hQ hη).IsSymm := ⟨fun q₁ q₂ ↦ by
  obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₁
  obtain ⟨y, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₂
  exact hQ.eq x.1 y.1⟩

/-- Characteristic-free divisibility-`1` splitting: when `Q` is symmetric, `Q η η = 0`, and
`Q η ξ = 1`, `(R η + R ξ)^⊥` maps isometrically onto `η^⊥ / R η`. -/
def hyperbolicOrthogonalIsometryEquiv (Q : BilinForm R V) (hQ : Q.IsSymm) {η ξ : V}
    (hη : Q η η = 0) (hξ : Q η ξ = 1) :
    (Q.restrict (Q.orthogonal (Submodule.span R {η, ξ}))).IsometryEquiv
      (Q.isotropicQuotientForm hQ hη) := by
  let H := Submodule.span R ({η, ξ} : Set V)
  have hle : Q.orthogonal H ≤ Q.isotropicOrthogonal η :=
    Q.orthogonal_le (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert η {ξ})))
  have hmem : ∀ z : Q.isotropicOrthogonal η, z.1 - Q ξ z.1 • η ∈ Q.orthogonal H := fun z ↦ by
    rw [mem_orthogonal_iff]; intro u hu; change u ∈ Submodule.span R {η, ξ} at hu
    rw [Set.pair_comm, Submodule.mem_span_insert] at hu
    obtain ⟨a, v, hv, rfl⟩ := hu; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      mem_isotropicOrthogonal_iff.mp z.2, hη, (hQ.eq ξ η).trans hξ, smul_eq_mul, mul_zero,
      mul_one, add_zero]; ring
  let liftFn : Q.isotropicOrthogonal η →ₗ[R] Q.orthogonal H :=
    { toFun := fun z ↦ ⟨z.1 - Q ξ z.1 • η, hmem z⟩
      map_add' := fun _ _ ↦ by ext; simp only [Submodule.coe_add, map_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by ext; simp [smul_sub, mul_smul] }
  have hker : Q.isotropicLineSubmodule hη ≤ LinearMap.ker liftFn := fun z hz ↦ by
    obtain ⟨c, hc⟩ := (mem_isotropicLineSubmodule_iff hη).mp hz
    ext; simp [liftFn, ← hc, (hQ.eq ξ η).trans hξ]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap ((Q.isotropicQuotientMk hη).comp
          (Submodule.inclusion hle)) ((Q.isotropicLineSubmodule hη).liftQ liftFn hker)
        (LinearMap.ext fun q ↦ by
          obtain ⟨z, rfl⟩ := Q.isotropicQuotientMk_surjective hη q
          change Q.isotropicQuotientMk hη ⟨z.1 - Q ξ z.1 • η, hle (hmem z)⟩ =
            Q.isotropicQuotientMk hη z
          exact (isotropicQuotientMk_eq_iff hη).mpr ⟨-Q ξ z.1, by simp [neg_smul]⟩)
        (LinearMap.ext fun w ↦ Subtype.ext <| by
          have hwξ := (mem_orthogonal_iff.mp w.2) ξ
            (Submodule.subset_span (Set.mem_insert_of_mem η rfl))
          change w.1 - Q ξ w.1 • η = w.1; rw [hwξ, zero_smul, sub_zero])
      map_app' := fun x y ↦ Q.isotropicQuotientForm_mk hQ hη ⟨x.1, hle x.2⟩ ⟨y.1, hle y.2⟩ }

@[simp]
theorem hyperbolicOrthogonalIsometryEquiv_apply (Q : BilinForm R V) (hQ : Q.IsSymm) {η ξ : V}
    (hη : Q η η = 0) (hξ : Q η ξ = 1) (x : Q.orthogonal (Submodule.span R {η, ξ})) :
    Q.hyperbolicOrthogonalIsometryEquiv hQ hη hξ x =
      Q.isotropicQuotientMk hη ⟨x.1, mem_isotropicOrthogonal_iff.mpr
        ((mem_orthogonal_iff.mp x.2) η (Submodule.subset_span (Set.mem_insert η {ξ})))⟩ := by rfl

@[simp]
theorem coe_hyperbolicOrthogonalIsometryEquiv_symm_mk (Q : BilinForm R V) (hQ : Q.IsSymm)
    {η ξ : V} (hη : Q η η = 0) (hξ : Q η ξ = 1) (z : Q.isotropicOrthogonal η) :
    ((Q.hyperbolicOrthogonalIsometryEquiv hQ hη hξ).symm (Q.isotropicQuotientMk hη z) : V) =
      z.1 - Q ξ z.1 • η := by rfl

/-- The subgroup `{g ∈ Aut(V, Q) | g η = η}` of `Q`-isometries fixing `η`. -/
def stabilizerSubgroup (Q : BilinForm R V) (η : V) : Subgroup Q.isometryGroup where
  carrier := {g : Q.isometryGroup | (g : V ≃ₗ[R] V) η = η}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change (a : V ≃ₗ[R] V) ((b : V ≃ₗ[R] V) η) = η; rw [hb, ha]
  inv_mem' {a} ha := (a : V ≃ₗ[R] V).symm_apply_eq.mpr ha.symm

theorem stabilizerSubgroup_def (Q : BilinForm R V) (η : V) :
    (Q.stabilizerSubgroup η : Set Q.isometryGroup) =
      {g : Q.isometryGroup | (g : V ≃ₗ[R] V) η = η} := by rfl

@[simp, grind =]
theorem mem_stabilizerSubgroup_iff {Q : BilinForm R V} {η : V} {g : Q.isometryGroup} :
    g ∈ Q.stabilizerSubgroup η ↔ (g : V ≃ₗ[R] V) η = η := Iff.rfl

theorem mem_isotropicOrthogonal_of_mem_stabilizerSubgroup {Q : BilinForm R V} {η : V}
    {g : Q.isometryGroup} (hg : g ∈ Q.stabilizerSubgroup η) {x : V}
    (hx : x ∈ Q.isotropicOrthogonal η) : (g : V ≃ₗ[R] V) x ∈ Q.isotropicOrthogonal η := by
  rw [mem_isotropicOrthogonal_iff] at hx ⊢
  have hiso := (mem_isometryGroup_iff.mp g.2) η x
  rw [mem_stabilizerSubgroup_iff.mp hg] at hiso; exact hiso.trans hx

/-- Group homomorphism from `Q.stabilizerSubgroup η` to the isometry group of `η^⊥ / R η`. -/
def stabilizerToIsotropicQuotient (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V} (hη : Q η η = 0) :
    Q.stabilizerSubgroup η →* (Q.isotropicQuotientForm hQ hη).isometryGroup where
  toFun g := by
    let rMap : Q.stabilizerSubgroup η → Q.isotropicOrthogonal η →ₗ[R] Q.isotropicOrthogonal η :=
      fun h ↦ ((h.1 : V ≃ₗ[R] V).toLinearMap).restrict
        (fun _ hx ↦ mem_isotropicOrthogonal_of_mem_stabilizerSubgroup h.2 hx)
    have hline : ∀ h : Q.stabilizerSubgroup η, ∀ x ∈ Q.isotropicLineSubmodule hη,
        rMap h x ∈ Q.isotropicLineSubmodule hη := fun h x hx ↦ by
      obtain ⟨c, hc⟩ := (mem_isotropicLineSubmodule_iff hη).mp hx
      refine (mem_isotropicLineSubmodule_iff hη).mpr ⟨c, ?_⟩
      change c • η = (h.1 : V ≃ₗ[R] V) x.1; rw [← hc, map_smul, mem_stabilizerSubgroup_iff.mp h.2]
    let dMap : Q.stabilizerSubgroup η → Q.isotropicQuotient hη →ₗ[R] Q.isotropicQuotient hη :=
      fun h ↦ (Q.isotropicLineSubmodule hη).mapQ (Q.isotropicLineSubmodule hη) (rMap h) (hline h)
    refine ⟨LinearEquiv.ofLinearMap (dMap g) (dMap g⁻¹)
      (LinearMap.ext fun q ↦ let ⟨x, hx⟩ := Q.isotropicQuotientMk_surjective hη q
        hx ▸ congrArg (Q.isotropicQuotientMk hη)
          (Subtype.ext ((g.1 : V ≃ₗ[R] V).apply_symm_apply x.1)))
      (LinearMap.ext fun q ↦ let ⟨x, hx⟩ := Q.isotropicQuotientMk_surjective hη q
        hx ▸ congrArg (Q.isotropicQuotientMk hη)
          (Subtype.ext ((g.1 : V ≃ₗ[R] V).symm_apply_apply x.1))),
      mem_isometryGroup_iff.mpr fun q₁ q₂ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₁
    obtain ⟨y, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₂
    exact (mem_isometryGroup_iff.mp g.1.2) x.1 y.1
  map_one' := by ext q; obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q; rfl
  map_mul' _ _ := by ext q; obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q; rfl

@[simp, grind =]
theorem stabilizerToIsotropicQuotient_apply_mk (Q : BilinForm R V) (hQ : Q.IsSymm) {η : V}
    (hη : Q η η = 0) (g : Q.stabilizerSubgroup η) (x : Q.isotropicOrthogonal η) :
    (Q.stabilizerToIsotropicQuotient hQ hη g :
        Q.isotropicQuotient hη ≃ₗ[R] Q.isotropicQuotient hη) (Q.isotropicQuotientMk hη x) =
      Q.isotropicQuotientMk hη ⟨(g.1 : V ≃ₗ[R] V) x.1,
        mem_isotropicOrthogonal_of_mem_stabilizerSubgroup g.2 x.2⟩ := by rfl

end CommRing

section Divisibility

variable {V : Type*} [AddCommGroup V]

/-- Predicate that `d : ℕ` is the divisibility of `η` with respect to `Q : BilinForm ℤ V`. -/
def IsBilinDivisibility (Q : BilinForm ℤ V) (η : V) (d : ℕ) : Prop :=
  (∀ x : V, (d : ℤ) ∣ Q η x) ∧ ∃ x : V, Q η x = d

theorem isBilinDivisibility_iff {Q : BilinForm ℤ V} {η : V} {d : ℕ} :
    Q.IsBilinDivisibility η d ↔ (∀ x : V, (d : ℤ) ∣ Q η x) ∧ ∃ x : V, Q η x = d := Iff.rfl

/-- The divisibility `div(η) ∈ ℕ` of `η : V` under `Q : BilinForm ℤ V`. -/
noncomputable def bilinDivisibility (Q : BilinForm ℤ V) (η : V) : ℕ :=
  (Submodule.IsPrincipal.generator (LinearMap.range (Q η))).natAbs

theorem bilinDivisibility_def (Q : BilinForm ℤ V) (η : V) :
    Q.bilinDivisibility η =
      (Submodule.IsPrincipal.generator (LinearMap.range (Q η))).natAbs := by rfl

/-- The divisibility `Q.bilinDivisibility η` divides every pairing value `Q η x`. -/
theorem bilinDivisibility_dvd (Q : BilinForm ℤ V) (η x : V) :
    (Q.bilinDivisibility η : ℤ) ∣ Q η x := by
  rw [bilinDivisibility_def, Int.natAbs_dvd]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp ⟨x, rfl⟩

/-- There exists `x : V` with `Q η x = Q.bilinDivisibility η`. -/
theorem exists_apply_eq_bilinDivisibility (Q : BilinForm ℤ V) (η : V) :
    ∃ x : V, Q η x = Q.bilinDivisibility η := by
  let g := Submodule.IsPrincipal.generator (LinearMap.range (Q η))
  obtain ⟨y, hy⟩ : g ∈ LinearMap.range (Q η) := Submodule.IsPrincipal.generator_mem _
  rcases Int.natAbs_eq g with hg | hg
  · exact ⟨y, by rw [bilinDivisibility_def, ← hg, hy]⟩
  · exact ⟨-y, by rw [map_neg, hy, bilinDivisibility_def, ← neg_eq_iff_eq_neg.mpr hg]⟩

theorem isBilinDivisibility_bilinDivisibility (Q : BilinForm ℤ V) (η : V) :
    Q.IsBilinDivisibility η (Q.bilinDivisibility η) :=
  ⟨Q.bilinDivisibility_dvd η, Q.exists_apply_eq_bilinDivisibility η⟩

/-- Uniqueness characterization: `Q.bilinDivisibility η = d` iff `Q.IsBilinDivisibility η d`. -/
theorem bilinDivisibility_eq_iff {Q : BilinForm ℤ V} {η : V} {d : ℕ} :
    Q.bilinDivisibility η = d ↔ Q.IsBilinDivisibility η d := by
  refine ⟨fun h ↦ h ▸ Q.isBilinDivisibility_bilinDivisibility η, fun ⟨hdvd, x, hx⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Q.exists_apply_eq_bilinDivisibility η
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp (hx ▸ Q.bilinDivisibility_dvd η x))
    (Int.ofNat_dvd.mp (hy ▸ hdvd y))

/-- A vector has divisibility `1` iff `Q η : V →ₗ[ℤ] ℤ` is surjective. -/
theorem bilinDivisibility_eq_one_iff_surjective {Q : BilinForm ℤ V} {η : V} :
    Q.bilinDivisibility η = 1 ↔ Function.Surjective (Q η) := by
  rw [bilinDivisibility_eq_iff, isBilinDivisibility_iff]
  exact ⟨fun ⟨_, x, hx⟩ z ↦ ⟨z • x, by simp [hx]⟩, fun hsurj ↦ ⟨fun _ ↦ one_dvd _, hsurj 1⟩⟩

/-- Any vector of divisibility `1` is primitive in `V`. -/
theorem isPrimitive_of_bilinDivisibility_eq_one {Q : BilinForm ℤ V} {η : V}
    (hdiv : Q.bilinDivisibility η = 1) : TauCeti.IsPrimitive η :=
  let ⟨ξ, hξ⟩ := (bilinDivisibility_eq_one_iff_surjective.mp hdiv) 1
  TauCeti.isPrimitive_def.mpr ⟨Q.flip ξ, hξ⟩

/-- The zero vector has divisibility `0`. -/
@[simp, grind =]
theorem bilinDivisibility_zero (Q : BilinForm ℤ V) : Q.bilinDivisibility 0 = 0 := by
  rw [bilinDivisibility_eq_iff, isBilinDivisibility_iff]; exact ⟨fun _ ↦ by simp, 0, by simp⟩

@[simp]
theorem bilinDivisibility_eq_zero_iff {Q : BilinForm ℤ V} {η : V} :
    Q.bilinDivisibility η = 0 ↔ Q η = 0 := by
  rw [bilinDivisibility_eq_iff, isBilinDivisibility_iff, Nat.cast_zero]
  exact ⟨fun ⟨hdvd, _⟩ ↦ LinearMap.ext fun x ↦ zero_dvd_iff.mp (hdvd x),
    fun h0 ↦ ⟨fun _ ↦ by simp [h0], 0, by simp [h0]⟩⟩

end Divisibility

end LinearMap.BilinForm

/-! ### 2. Hyperbolic and Divisibility-`k` Integral Lattice Reductions -/

namespace TauCeti.IntegralLattice

private lemma integralForm_hyperbolicPlaneBasis (i j : Fin 2) :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis i) (hyperbolicPlaneBasis j) =
      if i = j then 0 else 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, hyperbolicPlane_form_apply, coe_hyperbolicPlaneBasis,
    coe_hyperbolicPlaneBasis]
  fin_cases i <;> fin_cases j <;> simp

section HyperbolicSum

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma integralForm_sum_inl_inl (L : IntegralLattice V) (a b : hyperbolicPlane) :
    (hyperbolicPlane.orthogonalSum L).integralForm
      (orthogonalSumInl hyperbolicPlane L a) (orthogonalSumInl hyperbolicPlane L b) =
      hyperbolicPlane.integralForm a b := by
  simp [integralForm_orthogonalSum]

private lemma integralForm_sum_inl_inr (L : IntegralLattice V) (a : hyperbolicPlane) (y : L) :
    (hyperbolicPlane.orthogonalSum L).integralForm
      (orthogonalSumInl hyperbolicPlane L a) (orthogonalSumInr hyperbolicPlane L y) = 0 := by
  simp [integralForm_orthogonalSum]

private lemma integralForm_sum_inr_inr (L : IntegralLattice V) (y₁ y₂ : L) :
    (hyperbolicPlane.orthogonalSum L).integralForm
      (orthogonalSumInr hyperbolicPlane L y₁) (orthogonalSumInr hyperbolicPlane L y₂) =
      L.integralForm y₁ y₂ := by
  simp [integralForm_orthogonalSum]

/-- The standard isotropic basis vector `e = ((1, 0), 0)` in `hyperbolicPlane.orthogonalSum L`. -/
noncomputable def hyperbolicSumIsotropicVector (L : IntegralLattice V) :
    hyperbolicPlane.orthogonalSum L := orthogonalSumInl hyperbolicPlane L (hyperbolicPlaneBasis 0)

theorem hyperbolicSumIsotropicVector_def (L : IntegralLattice V) :
    hyperbolicSumIsotropicVector L =
      orthogonalSumInl hyperbolicPlane L (hyperbolicPlaneBasis 0) := by rfl

@[grind =]
theorem integralForm_hyperbolicSumIsotropicVector_self (L : IntegralLattice V) :
    (hyperbolicPlane.orthogonalSum L).integralForm
      (hyperbolicSumIsotropicVector L) (hyperbolicSumIsotropicVector L) = 0 := by
  rw [hyperbolicSumIsotropicVector_def, integralForm_sum_inl_inl,
    integralForm_hyperbolicPlaneBasis]; simp

theorem integralForm_hyperbolicSumIsotropicVector_dual (L : IntegralLattice V) :
    (hyperbolicPlane.orthogonalSum L).integralForm (hyperbolicSumIsotropicVector L)
      (orthogonalSumInl hyperbolicPlane L (hyperbolicPlaneBasis 1)) = 1 := by
  rw [hyperbolicSumIsotropicVector_def, integralForm_sum_inl_inl,
    integralForm_hyperbolicPlaneBasis]; simp

/-- `hyperbolicSumIsotropicVector L` has divisibility `1` in `hyperbolicPlane.orthogonalSum L`. -/
@[simp, grind =]
theorem bilinDivisibility_hyperbolicSumIsotropicVector (L : IntegralLattice V) :
    (hyperbolicPlane.orthogonalSum L).integralForm.bilinDivisibility
      (hyperbolicSumIsotropicVector L) = 1 :=
  LinearMap.BilinForm.bilinDivisibility_eq_iff.mpr
    ⟨fun _ ↦ one_dvd _, _, integralForm_hyperbolicSumIsotropicVector_dual L⟩

/-- Isometric equivalence from `L.integralForm` onto the isotropic subquotient of
`hyperbolicPlane.orthogonalSum L` at `hyperbolicSumIsotropicVector L`. -/
noncomputable def hyperbolicSumIsotropicQuotientIsometry (L : IntegralLattice V) :
    L.integralForm.IsometryEquiv
      ((hyperbolicPlane.orthogonalSum L).integralForm.isotropicQuotientForm
        (hyperbolicPlane.orthogonalSum L).isSymm_integralForm
        (integralForm_hyperbolicSumIsotropicVector_self L)) := by
  let U_L := hyperbolicPlane.orthogonalSum L; let Q := U_L.integralForm
  let η := hyperbolicSumIsotropicVector L
  let ξ := orthogonalSumInl hyperbolicPlane L (hyperbolicPlaneBasis 1)
  let H := Submodule.span ℤ ({η, ξ} : Set U_L)
  have hmem : ∀ y : L, orthogonalSumInr hyperbolicPlane L y ∈ Q.orthogonal H := fun y ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro u hu
    change u ∈ Submodule.span ℤ {η, ξ} at hu; rw [Set.pair_comm, Submodule.mem_span_insert] at hu
    obtain ⟨a, v, hv, rfl⟩ := hu; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [Q, U_L, η, ξ, hyperbolicSumIsotropicVector_def]
  have hfst_zero : ∀ w : Q.orthogonal H, orthogonalSumFst hyperbolicPlane L w.1 = 0 := fun w ↦ by
    let u := orthogonalSumFst hyperbolicPlane L w.1
    have hu : u = hyperbolicPlaneBasis.repr u 0 • hyperbolicPlaneBasis 0 +
        hyperbolicPlaneBasis.repr u 1 • hyperbolicPlaneBasis 1 := by
      conv_lhs => rw [← hyperbolicPlaneBasis.sum_repr u, Fin.sum_univ_two]
    have h0 : hyperbolicPlaneBasis.repr u 1 = 0 := by
      have hp := (LinearMap.BilinForm.mem_orthogonal_iff.mp w.2) η (Submodule.subset_span (by simp))
      have hp' : hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0) u = 0 := by
        simpa [Q, U_L, η, hyperbolicSumIsotropicVector_def, integralForm_orthogonalSum, u] using hp
      rw [hu] at hp'; simpa [integralForm_hyperbolicPlaneBasis] using hp'
    have h1 : hyperbolicPlaneBasis.repr u 0 = 0 := by
      have hp := (LinearMap.BilinForm.mem_orthogonal_iff.mp w.2) ξ (Submodule.subset_span (by simp))
      have hp' : hyperbolicPlane.integralForm (hyperbolicPlaneBasis 1) u = 0 := by
        simpa [Q, U_L, ξ, integralForm_orthogonalSum, u] using hp
      rw [hu] at hp'; simpa [integralForm_hyperbolicPlaneBasis] using hp'
    change u = 0; rw [hu, h1, h0, zero_smul, zero_smul, add_zero]
  exact (BilinForm.IsometryEquiv.mk
      (LinearEquiv.ofLinearMap ((orthogonalSumInr hyperbolicPlane L).codRestrict _ hmem)
        ((orthogonalSumSnd hyperbolicPlane L).comp (Q.orthogonal H).subtype)
        (LinearMap.ext fun w ↦ Subtype.ext <| by
          change orthogonalSumInr hyperbolicPlane L (orthogonalSumSnd hyperbolicPlane L w.1) = w.1
          conv_rhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq hyperbolicPlane L w.1]
          rw [hfst_zero w, map_zero, zero_add])
        (LinearMap.ext fun y ↦ orthogonalSumSnd_inr hyperbolicPlane L y))
      fun y₁ y₂ ↦ integralForm_sum_inr_inr L y₁ y₂).trans
    (Q.hyperbolicOrthogonalIsometryEquiv U_L.isSymm_integralForm
      (integralForm_hyperbolicSumIsotropicVector_self L)
      (integralForm_hyperbolicSumIsotropicVector_dual L))

@[simp]
theorem hyperbolicSumIsotropicQuotientIsometry_apply (L : IntegralLattice V) (y : L) :
    hyperbolicSumIsotropicQuotientIsometry L y =
      (hyperbolicPlane.orthogonalSum L).integralForm.isotropicQuotientMk
        (integralForm_hyperbolicSumIsotropicVector_self L)
        ⟨orthogonalSumInr hyperbolicPlane L y, LinearMap.BilinForm.mem_isotropicOrthogonal_iff.mpr
          (by rw [hyperbolicSumIsotropicVector_def, integralForm_sum_inl_inr])⟩ := by rfl

end HyperbolicSum

section DivisibilityReduction

/-- The rank-`1` basis generator `1 ∈ ℚ` inside `rankOne a`. -/
def rankOneGenerator (a : ℤ) : rankOne a :=
  ⟨1, (mem_rankOne_carrier_iff a 1).mpr ⟨1, Int.cast_one⟩⟩

@[simp]
theorem coe_rankOneGenerator (a : ℤ) : ((rankOneGenerator a : rankOne a) : ℚ) = 1 := by rfl

@[simp]
theorem integralForm_rankOneGenerator (a : ℤ) :
    (rankOne a).integralForm (rankOneGenerator a) (rankOneGenerator a) = a := by
  simpa using integralForm_rankOne_eq (rankOneGenerator a) (rankOneGenerator a)
    (coe_rankOneGenerator a) (coe_rankOneGenerator a)

/-- Linear isomorphism `ℤ ≃ₗ[ℤ] rankOne a` sending `1 ↦ rankOneGenerator a`. -/
noncomputable def intEquivRankOne (a : ℤ) : ℤ ≃ₗ[ℤ] rankOne a := by
  let inv : rankOne a → ℤ := fun x ↦ Classical.choose ((mem_rankOne_carrier_iff a x.1).mp x.2)
  have hinv : ∀ x : rankOne a, (inv x : ℚ) = x.1 := fun x ↦
    Classical.choose_spec ((mem_rankOne_carrier_iff a x.1).mp x.2)
  exact LinearEquiv.ofLinearMap
    { toFun := fun m ↦ m • rankOneGenerator a, map_add' := add_zsmul _,
      map_smul' := fun _ _ ↦ by simp [mul_zsmul] }
    { toFun := inv,
      map_add' := fun x y ↦ Int.cast_injective (α := ℚ) (by simp [hinv]),
      map_smul' := fun c x ↦ Int.cast_injective (α := ℚ) (by simp [hinv]) }
    (LinearMap.ext fun x ↦ Subtype.ext (by simpa [zsmul_eq_mul] using hinv x))
    (LinearMap.ext fun m ↦ Int.cast_injective (α := ℚ)
      (by simpa [zsmul_eq_mul] using hinv (m • rankOneGenerator a)))

@[simp]
theorem intEquivRankOne_apply (a m : ℤ) : intEquivRankOne a m = m • rankOneGenerator a := by rfl

@[simp]
theorem intEquivRankOne_symm_generator (a : ℤ) :
    (intEquivRankOne a).symm (rankOneGenerator a) = 1 :=
  (intEquivRankOne a).symm_apply_eq.mpr (by rw [intEquivRankOne_apply, one_zsmul])

/-- The rank-`3` integral lattice `U ⊕ ⟨-2 k^2⟩`. -/
noncomputable abbrev divisibilityLattice (k : ℤ) : IntegralLattice ((Fin 2 → ℚ) × ℚ) :=
  hyperbolicPlane.orthogonalSum (rankOne (-2 * k ^ 2))

private noncomputable def divInl (k : ℤ) : hyperbolicPlane →ₗ[ℤ] divisibilityLattice k :=
  orthogonalSumInl hyperbolicPlane (rankOne (-2 * k ^ 2))

private noncomputable def divInr (k : ℤ) : rankOne (-2 * k ^ 2) →ₗ[ℤ] divisibilityLattice k :=
  orthogonalSumInr hyperbolicPlane (rankOne (-2 * k ^ 2))

private noncomputable def divCoord0 (k : ℤ) : divisibilityLattice k →ₗ[ℤ] ℤ :=
  (hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane (rankOne (-2 * k ^ 2)))

private noncomputable def divCoord1 (k : ℤ) : divisibilityLattice k →ₗ[ℤ] ℤ :=
  (hyperbolicPlaneBasis.coord 1).comp (orthogonalSumFst hyperbolicPlane (rankOne (-2 * k ^ 2)))

private noncomputable def divCoord2 (k : ℤ) : divisibilityLattice k →ₗ[ℤ] ℤ :=
  (intEquivRankOne (-2 * k ^ 2)).symm.toLinearMap.comp
    (orthogonalSumSnd hyperbolicPlane (rankOne (-2 * k ^ 2)))

private lemma divCoord_inl (k : ℤ) (i : Fin 2) :
    divCoord0 k (divInl k (hyperbolicPlaneBasis i)) = (if i = 0 then 1 else 0) ∧
    divCoord1 k (divInl k (hyperbolicPlaneBasis i)) = (if i = 1 then 1 else 0) ∧
    divCoord2 k (divInl k (hyperbolicPlaneBasis i)) = 0 := by
  simp [divCoord0, divCoord1, divCoord2, divInl, Basis.coord_apply, Finsupp.single_apply]

private lemma divCoord_inr (k : ℤ) :
    divCoord0 k (divInr k (rankOneGenerator (-2 * k ^ 2))) = 0 ∧
    divCoord1 k (divInr k (rankOneGenerator (-2 * k ^ 2))) = 0 ∧
    divCoord2 k (divInr k (rankOneGenerator (-2 * k ^ 2))) = 1 := by
  simp [divCoord0, divCoord1, divCoord2, divInr]

private lemma divisibilityLattice_decomp (k : ℤ) (x : divisibilityLattice k) :
    x = divCoord0 k x • divInl k (hyperbolicPlaneBasis 0) +
        divCoord1 k x • divInl k (hyperbolicPlaneBasis 1) +
        divCoord2 k x • divInr k (rankOneGenerator (-2 * k ^ 2)) := by
  let u := orthogonalSumFst hyperbolicPlane (rankOne (-2 * k ^ 2)) x
  let w := orthogonalSumSnd hyperbolicPlane (rankOne (-2 * k ^ 2)) x
  have hu : u = divCoord0 k x • hyperbolicPlaneBasis 0 +
      divCoord1 k x • hyperbolicPlaneBasis 1 := by
    conv_lhs => rw [← hyperbolicPlaneBasis.sum_repr u, Fin.sum_univ_two]
    rfl
  have hw : w = divCoord2 k x • rankOneGenerator (-2 * k ^ 2) :=
    ((intEquivRankOne (-2 * k ^ 2)).apply_symm_apply w).symm
  conv_lhs => rw [← orthogonalSumInl_fst_add_inr_snd_eq hyperbolicPlane (rankOne (-2 * k ^ 2)) x]
  change divInl k u + divInr k w = _
  rw [hu, hw, map_add, map_zsmul, map_zsmul, map_zsmul]

/-- The isotropic vector `η_k = (k e_0 + k e_1, 1)` in `divisibilityLattice k = U ⊕ ⟨-2 k^2⟩`. -/
noncomputable def divisibilityIsotropicVector (k : ℤ) : divisibilityLattice k :=
  k • divInl k (hyperbolicPlaneBasis 0) + k • divInl k (hyperbolicPlaneBasis 1) +
    divInr k (rankOneGenerator (-2 * k ^ 2))

theorem divisibilityIsotropicVector_def (k : ℤ) :
    divisibilityIsotropicVector k =
      orthogonalSumInl hyperbolicPlane (rankOne (-2 * k ^ 2))
          (k • hyperbolicPlaneBasis 0 + k • hyperbolicPlaneBasis 1) +
        orthogonalSumInr hyperbolicPlane (rankOne (-2 * k ^ 2))
          (rankOneGenerator (-2 * k ^ 2)) := by
  simp [divisibilityIsotropicVector, divInl, divInr]

private lemma divCoord_isotropic (k : ℤ) :
    divCoord0 k (divisibilityIsotropicVector k) = k ∧
    divCoord1 k (divisibilityIsotropicVector k) = k ∧
    divCoord2 k (divisibilityIsotropicVector k) = 1 := by
  have h0 := divCoord_inl k 0; have h1 := divCoord_inl k 1; have h2 := divCoord_inr k
  simp [divisibilityIsotropicVector, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2,
    h2.1, h2.2.1, h2.2.2]

private lemma divisibilityLattice_coord_apply (k : ℤ) (x : divisibilityLattice k) :
    (divisibilityLattice k).integralForm (divisibilityIsotropicVector k) x =
      k * (divCoord0 k x + divCoord1 k x - 2 * k * divCoord2 k x) := by
  conv_lhs => rw [divisibilityLattice_decomp k x]
  have hii := integralForm_sum_inl_inl (rankOne (-2 * k ^ 2))
  have hij := integralForm_sum_inl_inr (rankOne (-2 * k ^ 2))
  have hji : ∀ w a, (divisibilityLattice k).integralForm (orthogonalSumInr _ _ w)
      (orthogonalSumInl _ _ a) = 0 := fun w a ↦
    ((divisibilityLattice k).isSymm_integralForm.eq _ _).trans (hij a w)
  have hjj := integralForm_sum_inr_inr (rankOne (-2 * k ^ 2))
  simp only [divisibilityIsotropicVector, divInl, divInr, map_add, map_zsmul, LinearMap.add_apply,
    LinearMap.smul_apply, hii, hij, hji, hjj, integralForm_hyperbolicPlaneBasis,
    integralForm_rankOneGenerator, zsmul_eq_mul]; norm_num; ring

@[grind =]
theorem integralForm_divisibilityIsotropicVector_self (k : ℤ) :
    (divisibilityLattice k).integralForm
      (divisibilityIsotropicVector k) (divisibilityIsotropicVector k) = 0 := by
  rw [divisibilityLattice_coord_apply, (divCoord_isotropic k).1, (divCoord_isotropic k).2.1,
    (divCoord_isotropic k).2.2]; ring

/-- `divisibilityIsotropicVector k` is primitive in `U ⊕ ⟨-2 k^2⟩` for every `k : ℤ`. -/
theorem isPrimitive_divisibilityIsotropicVector (k : ℤ) :
    TauCeti.IsPrimitive (divisibilityIsotropicVector k) :=
  TauCeti.isPrimitive_def.mpr ⟨divCoord2 k, (divCoord_isotropic k).2.2⟩

/-- For every `k : ℤ`, `divisibilityIsotropicVector k` has bilinear divisibility `k.natAbs`. -/
@[simp, grind =]
theorem bilinDivisibility_divisibilityIsotropicVector (k : ℤ) :
    (divisibilityLattice k).integralForm.bilinDivisibility (divisibilityIsotropicVector k) =
      k.natAbs := by
  rw [LinearMap.BilinForm.bilinDivisibility_eq_iff, LinearMap.BilinForm.isBilinDivisibility_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [divisibilityLattice_coord_apply, Int.natAbs_dvd]; exact dvd_mul_right k _
  · let e₀ := divInl k (hyperbolicPlaneBasis 0)
    have he₀ : (divisibilityLattice k).integralForm (divisibilityIsotropicVector k) e₀ = k := by
      have hc := divCoord_inl k 0
      rw [divisibilityLattice_coord_apply, hc.1, hc.2.1, hc.2.2]; norm_num
    rcases Int.natAbs_eq k with hk | hk
    · exact ⟨e₀, by rw [← hk, he₀]⟩
    · exact ⟨-e₀, by rw [map_neg, he₀, ← neg_eq_iff_eq_neg.mpr hk]⟩

private noncomputable def divOrthVector (k : ℤ) : divisibilityLattice k :=
  divInl k (hyperbolicPlaneBasis 0) - divInl k (hyperbolicPlaneBasis 1)

private lemma divOrthVector_mem {k : ℤ} :
    divOrthVector k ∈
      (divisibilityLattice k).integralForm.isotropicOrthogonal (divisibilityIsotropicVector k) := by
  have h0 := divCoord_inl k 0; have h1 := divCoord_inl k 1
  rw [LinearMap.BilinForm.mem_isotropicOrthogonal_iff, divisibilityLattice_coord_apply]
  simp [divOrthVector, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2]

private lemma integralForm_divOrthVector_self (k : ℤ) :
    (divisibilityLattice k).integralForm (divOrthVector k) (divOrthVector k) = -2 := by
  simp only [divOrthVector, divInl, map_sub, LinearMap.sub_apply, integralForm_sum_inl_inl,
    integralForm_hyperbolicPlaneBasis]; norm_num

private noncomputable def divOrthCoord (k : ℤ) : divisibilityLattice k →ₗ[ℤ] ℤ :=
  divCoord0 k - k • divCoord2 k

private lemma divOrthCoord_isotropic (k : ℤ) :
    divOrthCoord k (divisibilityIsotropicVector k) = 0 := by
  simp [divOrthCoord, (divCoord_isotropic k).1, (divCoord_isotropic k).2.2]

private lemma divOrthCoord_orthVector (k : ℤ) : divOrthCoord k (divOrthVector k) = 1 := by
  have h0 := divCoord_inl k 0; have h1 := divCoord_inl k 1
  simp [divOrthCoord, divOrthVector, h0.1, h0.2.2, h1.1, h1.2.2]

private lemma divisibilityOrthogonal_decomp {k : ℤ} (hk : k ≠ 0) {x : divisibilityLattice k}
    (hx : x ∈ (divisibilityLattice k).integralForm.isotropicOrthogonal
      (divisibilityIsotropicVector k)) :
    x = divCoord2 k x • divisibilityIsotropicVector k + divOrthCoord k x • divOrthVector k := by
  have hx0 := LinearMap.BilinForm.mem_isotropicOrthogonal_iff.mp hx
  rw [divisibilityLattice_coord_apply] at hx0
  let a := divCoord0 k x; let b := divCoord1 k x; let c := divCoord2 k x
  let e₀ := divInl k (hyperbolicPlaneBasis 0); let e₁ := divInl k (hyperbolicPlaneBasis 1)
  let w₀ := divInr k (rankOneGenerator (-2 * k ^ 2))
  have hb : b = 2 * k * c - a := by linarith [(mul_eq_zero.mp hx0).resolve_left hk]
  have hlhs : x = a • e₀ + (2 * k * c - a) • e₁ + c • w₀ := by
    simpa only [a, b, c, hb, e₀, e₁, w₀] using divisibilityLattice_decomp k x
  have hc0 : c • (k • e₀) + (a - k * c) • e₀ = a • e₀ := by
    rw [← mul_zsmul, ← add_zsmul]; congr 1; ring
  have hc1 : c • (k • e₁) - (a - k * c) • e₁ = (2 * k * c - a) • e₁ := by
    rw [← mul_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]; congr 1; ring
  calc x = (c • (k • e₀) + (a - k * c) • e₀) + (c • (k • e₁) - (a - k * c) • e₁) + c • w₀ := by
            rw [hc0, hc1, ← hlhs]
       _ = c • (k • e₀ + k • e₁ + w₀) + (a - k * c) • (e₀ - e₁) := by
            simp only [smul_add, smul_sub]; abel

/-- For any nonzero `k : ℤ`, the isotropic subquotient `η_k^⊥ / ℤ η_k` of `U ⊕ ⟨-2 k^2⟩` at
`η_k = (k, k, 1)` is isometric to `⟨-2⟩` (`(rankOne (-2)).integralForm`). -/
noncomputable def divisibilityIsotropicQuotientIsometry {k : ℤ} (hk : k ≠ 0) :
    ((divisibilityLattice k).integralForm.isotropicQuotientForm
        (divisibilityLattice k).isSymm_integralForm
        (integralForm_divisibilityIsotropicVector_self k)).IsometryEquiv
      (rankOne (-2)).integralForm := by
  let Q := (divisibilityLattice k).integralForm; let η := divisibilityIsotropicVector k
  have hη := integralForm_divisibilityIsotropicVector_self k
  let liftFn : Q.isotropicOrthogonal η →ₗ[ℤ] rankOne (-2) :=
    (intEquivRankOne (-2)).toLinearMap.comp
      ((divOrthCoord k).comp (Q.isotropicOrthogonal η).subtype)
  have hker : Q.isotropicLineSubmodule hη ≤ LinearMap.ker liftFn := fun z hz ↦ by
    obtain ⟨c, hc⟩ := (LinearMap.BilinForm.mem_isotropicLineSubmodule_iff hη).mp hz
    rw [LinearMap.mem_ker]; change intEquivRankOne (-2) (divOrthCoord k z.1) = 0
    rw [← hc, map_zsmul, divOrthCoord_isotropic, smul_zero, map_zero]
  let bwd : rankOne (-2) →ₗ[ℤ] Q.isotropicQuotient hη :=
    { toFun := fun r ↦ Q.isotropicQuotientMk hη
        ⟨(intEquivRankOne (-2)).symm r • divOrthVector k, Submodule.smul_mem _ _ divOrthVector_mem⟩
      map_add' := fun _ _ ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext (by simp [add_zsmul]))
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, ← map_zsmul]
        exact congrArg _ (Subtype.ext (by simp [mul_zsmul])) }
  let eqv : Q.isotropicQuotient hη ≃ₗ[ℤ] rankOne (-2) :=
    LinearEquiv.ofLinearMap ((Q.isotropicLineSubmodule hη).liftQ liftFn hker) bwd
      (LinearMap.ext fun r ↦ by
        change intEquivRankOne (-2) (divOrthCoord k ((intEquivRankOne (-2)).symm r •
          divOrthVector k)) = r
        rw [map_zsmul, divOrthCoord_orthVector, smul_eq_mul, mul_one,
          (intEquivRankOne (-2)).apply_symm_apply])
      (LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q
        have hbwd : bwd ((Q.isotropicLineSubmodule hη).liftQ liftFn hker
            (Q.isotropicQuotientMk hη x)) =
            Q.isotropicQuotientMk hη ⟨divOrthCoord k x.1 • divOrthVector k,
              Submodule.smul_mem _ _ divOrthVector_mem⟩ :=
          congrArg (Q.isotropicQuotientMk hη) (Subtype.ext (congrArg (· • divOrthVector k)
            ((intEquivRankOne (-2)).symm_apply_apply (divOrthCoord k x.1))))
        change bwd ((Q.isotropicLineSubmodule hη).liftQ liftFn hker
          (Q.isotropicQuotientMk hη x)) = Q.isotropicQuotientMk hη x
        rw [hbwd, LinearMap.BilinForm.isotropicQuotientMk_eq_iff]
        refine ⟨-divCoord2 k x.1, ?_⟩
        have hd := divisibilityOrthogonal_decomp hk x.2
        have hsub : divOrthCoord k x.1 • divOrthVector k - x.1 = -(divCoord2 k x.1 • η) :=
          eq_of_sub_eq_zero (by
            calc divOrthCoord k x.1 • divOrthVector k - x.1 - -(divCoord2 k x.1 • η)
              _ = (divCoord2 k x.1 • η + divOrthCoord k x.1 • divOrthVector k) - x.1 := by abel
              _ = x.1 - x.1 := by rw [← hd]
              _ = 0 := sub_self x.1)
        change (-divCoord2 k x.1) • η = divOrthCoord k x.1 • divOrthVector k - x.1
        rw [hsub, neg_smul])
  refine { toLinearEquiv := eqv, map_app' := fun q₁ q₂ ↦ ?_ }
  obtain ⟨x, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₁
  obtain ⟨y, rfl⟩ := Q.isotropicQuotientMk_surjective hη q₂
  have hcoe : ∀ z : Q.isotropicOrthogonal η,
      ((eqv (Q.isotropicQuotientMk hη z) : rankOne (-2)) : ℚ) = divOrthCoord k z.1 := fun z ↦ by
    change ((intEquivRankOne (-2) (divOrthCoord k z.1) : rankOne (-2)) : ℚ) = divOrthCoord k z.1
    simp [intEquivRankOne_apply, zsmul_eq_mul]
  change (rankOne (-2)).integralForm (eqv (Q.isotropicQuotientMk hη x))
      (eqv (Q.isotropicQuotientMk hη y)) = _
  rw [integralForm_rankOne_eq _ _ (hcoe x) (hcoe y),
    Q.isotropicQuotientForm_mk (divisibilityLattice k).isSymm_integralForm hη]
  have hηv₀ : (divisibilityLattice k).integralForm (divisibilityIsotropicVector k)
      (divOrthVector k) = 0 :=
    LinearMap.BilinForm.mem_isotropicOrthogonal_iff.mp divOrthVector_mem
  have hv₀η := ((divisibilityLattice k).isSymm_integralForm.eq (divOrthVector k)
    (divisibilityIsotropicVector k)).trans hηv₀
  conv_rhs => rw [divisibilityOrthogonal_decomp hk x.2, divisibilityOrthogonal_decomp hk y.2]
  dsimp only [Q, η]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, hη, hηv₀, hv₀η,
    integralForm_divOrthVector_self, smul_eq_mul]; ring

/-- Divisibility-`2` specialization (`k = 2`): on `U ⊕ ⟨-8⟩ = divisibilityLattice 2`, `η_2` has
divisibility `2` and isotropic subquotient isometric to `⟨-2⟩`. -/
noncomputable def divisibilityTwoIsotropicQuotientIsometry :
    ((divisibilityLattice 2).integralForm.isotropicQuotientForm
        (divisibilityLattice 2).isSymm_integralForm
        (integralForm_divisibilityIsotropicVector_self 2)).IsometryEquiv
      (rankOne (-2)).integralForm := divisibilityIsotropicQuotientIsometry (by norm_num)

end DivisibilityReduction

end TauCeti.IntegralLattice

/-! ### 3. Essential Weight-Two Hodge Structure and Markman–Markushevich Period Quotient -/

namespace TauCeti.Hodge

section EssentialHodgeStructure

universe u v w

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

private theorem rationalMapToComplex_bilinForm_apply (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ) (η : Vℤ) :
    rationalMapToComplex hℚ hℂ (isBaseChange_restrictScalars_id ℤ ℚ ℚ)
        (isBaseChange_ratTensorMap ℂ ℚ) (bilinForm hℚ Qint (ιℚ η)) =
      (Algebra.TensorProduct.rid ℚ ℂ ℂ).symm.toLinearMap ∘ₗ bilinForm hℂ Qint (ιℂ η) := by
  refine hℂ.algHom_ext _ _ fun y ↦ ?_
  rw [← rationalToComplexMap_apply_ι hℚ ιℂ y, rationalMapToComplex_rationalToComplexMap,
    rationalToComplexMap_apply_ι, LinearMap.comp_apply, bilinForm_apply, bilinForm_apply]
  have hid : algebraMap ℤ ℚ (Qint η y) =
      ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).restrictScalars ℤ) (algebraMap ℤ ℚ (Qint η y)) := rfl
  rw [hid, rationalToComplexMap_apply_ι (isBaseChange_restrictScalars_id ℤ ℚ ℚ)
    (ratTensorMap ℂ ℚ), ratTensorMap_apply]
  apply (Algebra.TensorProduct.rid ℚ ℂ ℂ).injective
  have hrhs : (Algebra.TensorProduct.rid ℚ ℂ ℂ)
      ((Algebra.TensorProduct.rid ℚ ℂ ℂ).symm.toLinearMap (algebraMap ℤ ℂ (Qint η y))) =
      algebraMap ℤ ℂ (Qint η y) := (Algebra.TensorProduct.rid ℚ ℂ ℂ).apply_symm_apply _
  rw [hrhs, Algebra.TensorProduct.rid_tmul]
  change (Qint η y : ℚ) • (1 : ℂ) = algebraMap ℤ ℂ (Qint η y); simp

/-- Unconditional base change of the orthogonal complement of an integral vector: the
complexification of `(bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)` equals
`(bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η)`. -/
theorem rationalToComplexSubmodule_isotropicOrthogonal (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ) (η : Vℤ) :
    rationalToComplexSubmodule hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)) =
      (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) := by
  let fℚ : Vℚ →ₗ[ℚ] ℚ := bilinForm hℚ Qint (ιℚ η)
  rw [BilinForm.isotropicOrthogonal_eq_ker, BilinForm.isotropicOrthogonal_eq_ker]
  refine le_antisymm ?_ ?_
  · rw [rationalToComplexSubmodule_eq_span]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩; simp only [SetLike.mem_coe, LinearMap.mem_ker] at hu ⊢
    rw [← rationalToComplexMap_apply_ι hℚ ιℂ η, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
      bilinForm_rationalToComplexLinearEquiv_one_tmul hℚ hℂ Qint (ιℚ η) u, hu, Rat.cast_zero]
  · obtain ⟨g, hg⟩ := LinearMap.exists_comp_comp_eq_self fℚ
    have hrange : LinearMap.range (LinearMap.id - g ∘ₗ fℚ) ≤ LinearMap.ker fℚ := by
      rintro _ ⟨u, rfl⟩
      have hgu : fℚ (g (fℚ u)) = fℚ u := by
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hg u
      simp [hgu]
    intro z hz; rw [LinearMap.mem_ker] at hz
    have hkill : rationalMapToComplex hℚ hℂ hℚ hℂ (g ∘ₗ fℚ) z = 0 := by
      rw [rationalMapToComplex_comp hℚ hℂ (isBaseChange_restrictScalars_id ℤ ℚ ℚ)
        (isBaseChange_ratTensorMap ℂ ℚ) hℚ hℂ fℚ g, LinearMap.comp_apply,
        rationalMapToComplex_bilinForm_apply hℚ hℂ Qint η, LinearMap.comp_apply, hz, map_zero,
        map_zero]
    have hfix : rationalMapToComplex hℚ hℂ hℚ hℂ (LinearMap.id - g ∘ₗ fℚ) z = z := by
      rw [rationalMapToComplex_sub, rationalMapToComplex_id, LinearMap.sub_apply,
        LinearMap.id_apply, hkill, sub_zero]
    exact rationalToComplexSubmodule_mono hℚ hℂ hrange
      ((range_rationalMapToComplex hℚ hℂ hℚ hℂ _) ▸ ⟨z, hfix⟩)

/-- Rational isotropy `Q_ℚ(ιℚ η, ιℚ η) = 0` deduced from `Qint η η = 0`. -/
theorem bilinForm_isotropic_rat (hℚ : IsBaseChange ℚ ιℚ) {Qint : BilinForm ℤ Vℤ} {η : Vℤ}
    (hη : Qint η η = 0) : bilinForm hℚ Qint (ιℚ η) (ιℚ η) = 0 := by
  rw [bilinForm_apply, hη, map_zero]

/-- The integral carrier `(η^⊥_ℚ ∩ Vℤ) / (ℚ η ∩ η^⊥_ℚ ∩ Vℤ)` of the essential subquotient model. -/
abbrev essentialIntegralCarrier (hℚ : IsBaseChange ℚ ιℚ) {Qint : BilinForm ℤ Vℤ} {η : Vℤ}
    (hη : Qint η η = 0) : Type u :=
  integralSubmodule ιℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)) ⧸
    integralSubmodule
      (integralSubmoduleToRational ιℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
      ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))

/-- The rational carrier `η^⊥_ℚ / ℚ η` of the essential subquotient model. -/
abbrev essentialRationalCarrier (hℚ : IsBaseChange ℚ ιℚ) {Qint : BilinForm ℤ Vℤ} {η : Vℤ}
    (hη : Qint η η = 0) : Type v :=
  (bilinForm hℚ Qint).isotropicQuotient (bilinForm_isotropic_rat hℚ hη)

/-- The complex carrier `η^⊥_ℂ / ℂ η` of the essential subquotient model. -/
abbrev essentialComplexCarrier (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {Qint : BilinForm ℤ Vℤ} {η : Vℤ} (hη : Qint η η = 0) : Type w :=
  rationalToComplexSubmodule hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)) ⧸
    rationalToComplexSubmodule
      (isBaseChange_integralSubmoduleToRational hℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
      ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))

/-- Rational base-change witness `ℚ ⊗[ℤ] essentialIntegralCarrier ≃ essentialRationalCarrier`. -/
theorem isBaseChange_essentialToRational (hℚ : IsBaseChange ℚ ιℚ) {Qint : BilinForm ℤ Vℤ} {η : Vℤ}
    (hη : Qint η η = 0) :
    IsBaseChange ℚ
      (integralQuotientToRational
        (integralSubmoduleToRational ιℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
        ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))) :=
  isBaseChange_integralQuotientToRational
    (isBaseChange_integralSubmoduleToRational hℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))) _

/-- Complex base-change witness `ℂ ⊗[ℤ] essentialIntegralCarrier ≃ essentialComplexCarrier`. -/
theorem isBaseChange_essentialToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {Qint : BilinForm ℤ Vℤ} {η : Vℤ} (hη : Qint η η = 0) :
    IsBaseChange ℂ
      (integralQuotientToComplex
        (isBaseChange_integralSubmoduleToRational hℚ
          ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ
          ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
        ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))) :=
  isBaseChange_integralQuotientToComplex
    (isBaseChange_integralSubmoduleToRational hℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
    _

private lemma essentialLineComplex_eq_comap (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {Qint : BilinForm ℤ Vℤ} {η : Vℤ} (hη : Qint η η = 0) :
    rationalToComplexSubmodule
      (isBaseChange_integralSubmoduleToRational hℚ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
      ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη)) =
    (ℂ ∙ ιℂ η).comap
      (rationalToComplexSubmodule hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype :=
  by rw [BilinForm.isotropicLineSubmodule_eq_comap, rationalToComplexSubmodule_comap_subtype,
       PaperLib.AlgebraicGeometry.HodgeStructure.rationalToComplexSubmodule_span_singleton,
       rationalToComplexMap_apply_ι]

/-- When `Vℚ` is finite-dimensional and `Qint η` does not vanish identically on `Vℤ`, the ambient
complex dimension drops by `2`: `finrank ℂ (essentialComplexCarrier hℚ hℂ hη) + 2 = finrank ℂ Vℂ`.
-/
theorem finrank_essentialHodgeStructure_add_two [FiniteDimensional ℚ Vℚ]
    (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ)
    {η : Vℤ} (hη : Qint η η = 0) (hξ : ∃ ξ : Vℤ, Qint η ξ ≠ 0) :
    finrank ℂ (essentialComplexCarrier hℚ hℂ hη) + 2 = finrank ℂ Vℂ := by
  have : FiniteDimensional ℂ Vℂ := Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  obtain ⟨ξ, hξ_ne⟩ := hξ
  let c₀ : ℂ := bilinForm hℂ Qint (ιℂ η) (ιℂ ξ)
  have hpair_ne : c₀ ≠ 0 := by
    change bilinForm hℂ Qint (ιℂ η) (ιℂ ξ) ≠ 0
    rw [bilinForm_apply]; exact fun h0 ↦ hξ_ne (Int.cast_injective (α := ℂ) (by simpa using h0))
  have hηℂ_ne : ιℂ η ≠ 0 := fun h0 ↦ hpair_ne (by dsimp only [c₀]; rw [h0, map_zero]; rfl)
  let U := (bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)
  let UC := rationalToComplexSubmodule hℚ hℂ U
  let LC := rationalToComplexSubmodule (isBaseChange_integralSubmoduleToRational hℚ U)
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ U)
    ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))
  have hUC_eq : UC = LinearMap.ker (bilinForm hℂ Qint (ιℂ η)) := by
    rw [show UC = (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) from
      rationalToComplexSubmodule_isotropicOrthogonal hℚ hℂ Qint η,
      BilinForm.isotropicOrthogonal_eq_ker]
  have hrange_top : LinearMap.range (bilinForm hℂ Qint (ιℂ η)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro c; refine ⟨(c * c₀⁻¹) • ιℂ ξ, ?_⟩
    rw [map_smul, smul_eq_mul]; change (c * c₀⁻¹) * c₀ = c
    rw [mul_assoc, inv_mul_cancel₀ hpair_ne, mul_one]
  have hker_rank : finrank ℂ UC + 1 = finrank ℂ Vℂ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (bilinForm hℂ Qint (ιℂ η))
    rw [hrange_top, finrank_top, Module.finrank_self ℂ, ← hUC_eq, add_comm] at hrn; exact hrn
  have hη_in_UC : ιℂ η ∈ UC := by rw [hUC_eq, LinearMap.mem_ker, bilinForm_apply, hη, map_zero]
  have hLC_span : LC = Submodule.span ℂ {⟨ιℂ η, hη_in_UC⟩} := by
    rw [show LC = (ℂ ∙ ιℂ η).comap UC.subtype from essentialLineComplex_eq_comap hℚ hℂ hη]; ext x
    rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩⟩
  have hLC_rank : finrank ℂ LC = 1 := by
    rw [hLC_span]; exact finrank_span_singleton (fun h0 ↦ hηℂ_ne (congrArg Subtype.val h0))
  have hquot : finrank ℂ (essentialComplexCarrier hℚ hℂ hη) + finrank ℂ LC = finrank ℂ UC :=
    Submodule.finrank_quotient_add_finrank LC
  omega

section CompatibleHodge

variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (hs : HodgeStructure hℂ 2)
variable (Qint : BilinForm ℤ Vℤ)
variable (hcomp : ∀ p q, p + q ≠ 2 → ∀ x ∈ hs.piece p, ∀ y ∈ hs.piece q, bilinForm hℂ Qint x y = 0)
variable {η : Vℤ} (hη_piece : ιℂ η ∈ hs.piece 1)

/-- When `Qint` is compatible with the weight-`2` Hodge decomposition and `ιℂ η ∈ hs.piece 1`,
`(bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)` is a rational Hodge substructure of `hs`. -/
noncomputable def isotropicOrthogonalSubstructure : RationalHodgeSubstructure hℚ hs :=
  RationalHodgeSubstructure.ofIsSubstructure ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)) <| by
    rw [rationalToComplexSubmodule_isotropicOrthogonal hℚ hℂ Qint η]
    refine hs.isSubstructure_of_proj_mem (fun x hx ↦ ?_) (fun p x hx ↦ ?_)
    · rw [BilinForm.mem_isotropicOrthogonal_iff] at hx ⊢
      rw [latticeConjugation_toEquiv_apply, bilinForm_apply_latticeConj, hx, map_zero]
    · rw [BilinForm.mem_isotropicOrthogonal_iff] at hx ⊢
      rcases eq_or_ne p 1 with rfl | hp
      · have hproj_eq : (bilinForm hℂ Qint (ιℂ η)) ∘ₗ hs.proj 1 = bilinForm hℂ Qint (ιℂ η) :=
          hs.addHom_ext_of_piece fun q y hy ↦ by
            rcases eq_or_ne q 1 with rfl | hq
            · simp [hs.proj_apply_of_mem hy]
            · rw [LinearMap.comp_apply, hs.proj_apply_eq_zero_of_mem_of_ne hy hq, map_zero]
              exact (hcomp 1 q (by omega) (ιℂ η) hη_piece y hy).symm
        simpa only [LinearMap.comp_apply] using
          (congrArg (fun f : Vℂ →ₗ[ℂ] ℂ ↦ f x) hproj_eq).trans hx
      · exact hcomp 1 p (by omega) (ιℂ η) hη_piece (hs.proj p x) (hs.proj_mem p x)

@[simp]
theorem isotropicOrthogonalSubstructure_WQ :
    (isotropicOrthogonalSubstructure hℚ hℂ hs Qint hcomp hη_piece).WQ =
      (bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η) :=
  RationalHodgeSubstructure.ofIsSubstructure_WQ _ _

@[simp]
theorem isotropicOrthogonalSubstructure_WC :
    (isotropicOrthogonalSubstructure hℚ hℂ hs Qint hcomp hη_piece).WC =
      (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) := by
  rw [RationalHodgeSubstructure.WC_def, isotropicOrthogonalSubstructure_WQ]
  exact rationalToComplexSubmodule_isotropicOrthogonal hℚ hℂ Qint η

/-- The rational `(1, 1)`-line `ℚ ∙ ιℚ η` packaged as a `RationalHodgeSubstructure` of `hs`. -/
noncomputable def isotropicLineSubstructure : RationalHodgeSubstructure hℚ hs :=
  RationalHodgeSubstructure.ofIsSubstructure (ℚ ∙ ιℚ η) <| by
    rw [PaperLib.AlgebraicGeometry.HodgeStructure.rationalToComplexSubmodule_span_singleton
        hℚ hℂ (ιℚ η), rationalToComplexMap_apply_ι]
    refine hs.isSubstructure_of_proj_mem (fun x hx ↦ ?_) (fun p x hx ↦ ?_)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [latticeConjugation_toEquiv_apply, map_smulₛₗ, latticeConj_ι]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [map_smul]
      rcases eq_or_ne p 1 with rfl | hp
      · rw [hs.proj_apply_of_mem hη_piece]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [hs.proj_apply_eq_zero_of_mem_of_ne hη_piece hp.symm, smul_zero]; exact zero_mem _

@[simp]
theorem isotropicLineSubstructure_WQ :
    (isotropicLineSubstructure hℚ hℂ hs hη_piece).WQ = ℚ ∙ ιℚ η :=
  RationalHodgeSubstructure.ofIsSubstructure_WQ _ _

@[simp]
theorem isotropicLineSubstructure_WC :
    (isotropicLineSubstructure hℚ hℂ hs hη_piece).WC = ℂ ∙ ιℂ η := by
  rw [RationalHodgeSubstructure.WC_def, isotropicLineSubstructure_WQ,
    PaperLib.AlgebraicGeometry.HodgeStructure.rationalToComplexSubmodule_span_singleton,
    rationalToComplexMap_apply_ι]

theorem isotropicLineSubstructure_le_orthogonal (hη : Qint η η = 0) :
    isotropicLineSubstructure hℚ hℂ hs hη_piece ≤
      isotropicOrthogonalSubstructure hℚ hℂ hs Qint hcomp hη_piece := by
  rw [RationalHodgeSubstructure.le_def, isotropicLineSubstructure_WQ,
    isotropicOrthogonalSubstructure_WQ]
  exact BilinForm.span_singleton_le_isotropicOrthogonal (bilinForm_isotropic_rat hℚ hη)

private noncomputable def orthogonalInducedHodgeStructure :
    HodgeStructure
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))) 2 := by
  let W := isotropicOrthogonalSubstructure hℚ hℂ hs Qint hcomp hη_piece
  have hsub : hs.IsSubstructure
      (rationalToComplexSubmodule hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))) := by
    rw [← isotropicOrthogonalSubstructure_WQ hℚ hℂ hs Qint hcomp hη_piece, ← W.WC_def]
    exact W.isSubstructure
  refine
    { F := fun p ↦ (hs.F p).comap
        (rationalToComplexSubmodule hℚ hℂ ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype
      F_antitone := fun _ _ hpq ↦ Submodule.comap_mono (hs.F_antitone hpq)
      F_top := let ⟨p, hp⟩ := hs.F_top; ⟨p, by rw [hp, Submodule.comap_top]⟩
      opposed := fun p ↦ ?_ }
  rw [latticeConjugation_integralSubmoduleToComplex, Conjugation.map_restrict_comap_subtype,
    ← hs.conjF_def]
  exact Submodule.isCompl_comap_subtype_iff.2
    ⟨(hs.isCompl_F_conjF p).disjoint.mono inf_le_right inf_le_right,
      hsub.le_inf_F_sup_inf_conjF p⟩

private lemma orthogonalInducedHodgeStructure_piece (p : ℤ) :
    (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).piece p =
      (hs.piece p).comap (rationalToComplexSubmodule hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype := by
  have hF : ∀ q, (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).F q =
      (hs.F q).comap (rationalToComplexSubmodule hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype := fun _ ↦ rfl
  have hconjF : (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).conjF (2 - p) =
      (hs.conjF (2 - p)).comap (rationalToComplexSubmodule hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype := by
    rw [HodgeStructureOn.conjF_def, hF (2 - p), latticeConjugation_integralSubmoduleToComplex,
      Conjugation.map_restrict_comap_subtype, ← HodgeStructureOn.conjF_def]
  rw [HodgeStructureOn.piece_def, hF p, hconjF, hs.piece_def, Submodule.comap_inf]

private theorem isSubstructure_essentialLine (hη : Qint η η = 0) :
    (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).IsSubstructure
      (rationalToComplexSubmodule
        (isBaseChange_integralSubmoduleToRational hℚ
          ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ
          ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
        ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))) := by
  let U := (bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)
  let hUℚ := isBaseChange_integralSubmoduleToRational hℚ U
  let hUℂ := isBaseChange_integralSubmoduleToComplex hℚ hℂ U
  let L_sub := (bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη)
  have hle : rationalToComplexSubmodule hUℚ hUℂ L_sub ≤
      (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).piece 1 := by
    rw [show rationalToComplexSubmodule hUℚ hUℂ L_sub =
        (ℂ ∙ ιℂ η).comap (rationalToComplexSubmodule hℚ hℂ U).subtype from
      essentialLineComplex_eq_comap hℚ hℂ hη, orthogonalInducedHodgeStructure_piece]
    intro x hx; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    change (rationalToComplexSubmodule hℚ hℂ U).subtype x ∈ hs.piece 1
    rw [← hc]; exact Submodule.smul_mem _ _ hη_piece
  refine ⟨latticeConjugation_mem_rationalToComplexSubmodule hUℚ hUℂ L_sub, ?_⟩
  exact (inf_eq_left.mpr hle).symm.le.trans (le_iSup
    (fun p ↦ rationalToComplexSubmodule hUℚ hUℂ L_sub ⊓
      (orthogonalInducedHodgeStructure hℚ hℂ hs Qint hcomp hη_piece).piece p) 1)

/-- The **essential weight-two pure Hodge structure** on `(η^⊥_ℤ / ℤ η, η^⊥_ℚ / ℚ η, η^⊥_ℂ / ℂ η)`
associated to an isotropic `(1, 1)`-class `η : Vℤ` (`Qint η η = 0`, `ιℂ η ∈ hs.piece 1`). -/
noncomputable def essentialHodgeStructure (hη : Qint η η = 0) :
    HodgeStructure (isBaseChange_essentialToComplex hℚ hℂ hη) 2 := by
  have hL_sub := isSubstructure_essentialLine hℚ hℂ hs Qint hcomp hη_piece hη
  refine
    { F := hL_sub.quotient.F, F_antitone := hL_sub.quotient.F_antitone,
      F_top := hL_sub.quotient.F_top, opposed := fun p ↦ ?_ }
  rw [latticeConjugation_integralQuotientToComplex]; exact hL_sub.quotient.opposed p

@[simp]
theorem essentialHodgeStructure_F (hη : Qint η η = 0) (p : ℤ) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).F p =
      ((hs.F p).comap (rationalToComplexSubmodule hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype).map
        (rationalToComplexSubmodule
          (isBaseChange_integralSubmoduleToRational hℚ
            ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
          (isBaseChange_integralSubmoduleToComplex hℚ hℂ
            ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
          ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))).mkQ := by
  change (isSubstructure_essentialLine hℚ hℂ hs Qint hcomp hη_piece hη).quotient.F p = _
  rw [HodgeStructureOn.IsSubstructure.quotient_F]; rfl

@[simp]
theorem essentialHodgeStructure_piece (hη : Qint η η = 0) (p : ℤ) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).piece p =
      ((hs.piece p).comap (rationalToComplexSubmodule hℚ hℂ
        ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η))).subtype).map
        (rationalToComplexSubmodule
          (isBaseChange_integralSubmoduleToRational hℚ
            ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
          (isBaseChange_integralSubmoduleToComplex hℚ hℂ
            ((bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)))
          ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))).mkQ := by
  let hL := isSubstructure_essentialLine hℚ hℂ hs Qint hcomp hη_piece hη
  have hF : ∀ q, (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).F q =
      hL.quotient.F q := fun _ ↦ rfl
  have hconjF : (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).conjF (2 - p) =
      hL.quotient.conjF (2 - p) := by
    rw [HodgeStructureOn.conjF_def, HodgeStructureOn.conjF_def, hF (2 - p),
      latticeConjugation_integralQuotientToComplex]
  rw [HodgeStructureOn.piece_def, hF p, hconjF, ← HodgeStructureOn.piece_def, hL.quotient_piece,
    orthogonalInducedHodgeStructure_piece]

/-- Unconditionally, for every `p ≠ 1` the ambient component `hs.piece p` maps `ℂ`-linearly
isomorphically onto `(essentialHodgeStructure ...).piece p`, preserving `hodgeNumber p`. -/
theorem essentialHodgeStructure_hodgeNumber_of_ne_one (hη : Qint η η = 0) {p : ℤ} (hp : p ≠ 1) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).hodgeNumber p =
      hs.hodgeNumber p := by
  let U := (bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)
  let UC := rationalToComplexSubmodule hℚ hℂ U
  let LC := rationalToComplexSubmodule (isBaseChange_integralSubmoduleToRational hℚ U)
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ U)
    ((bilinForm hℚ Qint).isotropicLineSubmodule (bilinForm_isotropic_rat hℚ hη))
  have hp_le_UC : hs.piece p ≤ UC := fun x hx ↦ by
    rw [show UC = (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) from
      rationalToComplexSubmodule_isotropicOrthogonal hℚ hℂ Qint η,
      BilinForm.mem_isotropicOrthogonal_iff]
    exact hcomp 1 p (by omega) (ιℂ η) hη_piece x hx
  let inc : hs.piece p →ₗ[ℂ] (hs.piece p).comap UC.subtype :=
    { toFun := fun x ↦ ⟨⟨x.1, hp_le_UC x.2⟩, x.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let compMap : hs.piece p →ₗ[ℂ] ((hs.piece p).comap UC.subtype).map LC.mkQ :=
    (LC.mkQ.comp ((hs.piece p).comap UC.subtype).subtype).codRestrict
      (((hs.piece p).comap UC.subtype).map LC.mkQ) (fun u ↦ Submodule.mem_map_of_mem u.2) ∘ₗ inc
  have hinj : Function.Injective compMap := by
    refine LinearMap.ker_eq_bot.mp ((eq_bot_iff).mpr fun x hx ↦ ?_)
    rw [Submodule.mem_bot]
    have hmem : (⟨x.1, hp_le_UC x.2⟩ : UC) ∈ LC := by
      rw [← LC.ker_mkQ, LinearMap.mem_ker]; exact congrArg Subtype.val hx
    rw [show LC = (ℂ ∙ ιℂ η).comap UC.subtype from essentialLineComplex_eq_comap hℚ hℂ hη,
      Submodule.mem_comap] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hx1 : x.1 ∈ hs.piece 1 := by
      change UC.subtype ⟨x.1, hp_le_UC x.2⟩ ∈ hs.piece 1
      rw [← hc]; exact Submodule.smul_mem _ _ hη_piece
    exact Subtype.ext (Submodule.disjoint_def.mp
      ((hs.piece_iSupIndep p).mono_right (le_iSup₂_of_le 1 hp.symm le_rfl)) x.1 x.2 hx1)
  rw [HodgeStructureOn.hodgeNumber_def, HodgeStructureOn.hodgeNumber_def,
    essentialHodgeStructure_piece]
  exact (LinearEquiv.ofBijective compMap ⟨hinj, fun ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ⟨⟨u.1, hu⟩, rfl⟩⟩).symm
    |>.finrank_eq

/-- `h^{2, 0}(essentialHodgeStructure) = h^{2, 0}(hs)`. -/
@[simp]
theorem essentialHodgeStructure_hodgeNumber_two (hη : Qint η η = 0) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).hodgeNumber 2 = hs.hodgeNumber 2 :=
  essentialHodgeStructure_hodgeNumber_of_ne_one hℚ hℂ hs Qint hcomp hη_piece hη (by omega)

/-- `h^{0, 2}(essentialHodgeStructure) = h^{0, 2}(hs)`. -/
@[simp]
theorem essentialHodgeStructure_hodgeNumber_zero (hη : Qint η η = 0) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).hodgeNumber 0 = hs.hodgeNumber 0 :=
  essentialHodgeStructure_hodgeNumber_of_ne_one hℚ hℂ hs Qint hcomp hη_piece hη (by omega)

/-- When `Vℚ` is finite-dimensional and `Qint η` does not vanish identically on `Vℤ`, the `(1, 1)`
Hodge number drops by `2`: `h^{1, 1}(essentialHodgeStructure) + 2 = h^{1, 1}(hs)`. -/
theorem essentialHodgeStructure_hodgeNumber_one_add_two [FiniteDimensional ℚ Vℚ]
    (hη : Qint η η = 0) (hξ : ∃ ξ : Vℤ, Qint η ξ ≠ 0) :
    (essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη).hodgeNumber 1 + 2 =
      hs.hodgeNumber 1 := by
  have : FiniteDimensional ℂ Vℂ := Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  let hs_ess := essentialHodgeStructure hℚ hℂ hs Qint hcomp hη_piece hη
  have : FiniteDimensional ℂ (essentialComplexCarrier hℚ hℂ hη) := by
    dsimp only [essentialComplexCarrier]; infer_instance
  have hsum_ess : ∑ᶠ p, hs_ess.hodgeNumber p = finrank ℂ (essentialComplexCarrier hℚ hℂ hη) :=
    hs_ess.finsum_hodgeNumber_eq_finrank
  have hsum_hs := hs.finsum_hodgeNumber_eq_finrank
  let S : Finset ℤ :=
    (hs_ess.finite_setOf_hodgeNumber_ne_zero.union hs.finite_setOf_hodgeNumber_ne_zero).toFinset ∪
      {1}
  have hmem1 : (1 : ℤ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  have hsupp_ess : Function.support hs_ess.hodgeNumber ⊆ ↑S := fun p hp ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _
      ((Set.Finite.mem_toFinset _).mpr (Set.mem_union_left _ hp)))
  have hsupp_hs : Function.support hs.hodgeNumber ⊆ ↑S := fun p hp ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _
      ((Set.Finite.mem_toFinset _).mpr (Set.mem_union_right _ hp)))
  rw [finsum_eq_sum_of_support_subset _ hsupp_ess, ← Finset.add_sum_erase _ _ hmem1] at hsum_ess
  rw [finsum_eq_sum_of_support_subset _ hsupp_hs, ← Finset.add_sum_erase _ _ hmem1] at hsum_hs
  have herase_eq : ∑ p ∈ S.erase 1, hs_ess.hodgeNumber p = ∑ p ∈ S.erase 1, hs.hodgeNumber p :=
    Finset.sum_congr rfl fun p hp ↦
      essentialHodgeStructure_hodgeNumber_of_ne_one hℚ hℂ hs Qint hcomp hη_piece hη
        (Finset.ne_of_mem_erase hp)
  have hfin := finrank_essentialHodgeStructure_add_two hℚ hℂ Qint hη hξ
  change hs_ess.hodgeNumber 1 + 2 = hs.hodgeNumber 1; omega

end CompatibleHodge

end EssentialHodgeStructure

section MarkmanMarkushevichSpace

universe u v w

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

theorem isTorsionFree_isotropicQuotient [Module.IsTorsionFree ℤ Vℤ] {Qint : BilinForm ℤ Vℤ}
    {η : Vℤ} (hη : Qint η η = 0) (hprim : TauCeti.IsPrimitive η) :
    Module.IsTorsionFree ℤ (Qint.isotropicQuotient hη) := by
  refine Submodule.isTorsionFree_quotient_of_smul_mem _ fun c z hc hcz ↦ ?_
  obtain ⟨φ, hφη⟩ := TauCeti.isPrimitive_def.mp hprim
  obtain ⟨m, hm⟩ := (BilinForm.mem_isotropicLineSubmodule_iff hη).mp hcz
  have hφ : m = c * φ z.1 := by
    have h1 := congrArg φ hm
    rw [Submodule.coe_smul, map_zsmul, map_zsmul, hφη, zsmul_eq_mul, zsmul_eq_mul, mul_one] at h1
    exact h1
  refine (BilinForm.mem_isotropicLineSubmodule_iff hη).mpr ⟨φ z.1, ?_⟩
  apply smul_right_injective Vℤ hc; dsimp only; rw [← mul_zsmul, ← hφ, hm]; rfl

/-- When `Vℤ` is a finitely generated free `ℤ`-module and `η : Vℤ` is a primitive isotropic vector,
`Qint.isotropicQuotient hη` is a free `ℤ`-module. -/
theorem free_isotropicQuotient [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ] {Qint : BilinForm ℤ Vℤ}
    {η : Vℤ} (hη : Qint η η = 0) (hprim : TauCeti.IsPrimitive η) :
    Module.Free ℤ (Qint.isotropicQuotient hη) := by
  have : Module.IsTorsionFree ℤ (Qint.isotropicQuotient hη) :=
    isTorsionFree_isotropicQuotient hη hprim
  exact Module.free_of_finite_type_torsion_free'

theorem bilinForm_isotropic_complex (hℂ : IsBaseChange ℂ ιℂ) {Qint : BilinForm ℤ Vℤ}
    {η : Vℤ} (hη : Qint η η = 0) : bilinForm hℂ Qint (ιℂ η) (ιℂ η) = 0 := by
  rw [bilinForm_apply, hη, map_zero]

/-- Canonical `ℤ`-linear map from `Qint.isotropicQuotient hη` to
`(bilinForm hℂ Qint).isotropicQuotient`. -/
noncomputable def isotropicQuotientComplexMap (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ)
    {η : Vℤ} (hη : Qint η η = 0) :
    Qint.isotropicQuotient hη →ₗ[ℤ]
      (bilinForm hℂ Qint).isotropicQuotient (bilinForm_isotropic_complex hℂ hη) := by
  let hηℂ := bilinForm_isotropic_complex hℂ hη
  let orthMap : Qint.isotropicOrthogonal η →ₗ[ℤ]
      (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) :=
    { toFun := fun x ↦ ⟨ιℂ x.1, BilinForm.mem_isotropicOrthogonal_iff.mpr <| by
        rw [bilinForm_apply, BilinForm.mem_isotropicOrthogonal_iff.mp x.2, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ιℂ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_zsmul ιℂ c x.1) }
  refine (Qint.isotropicLineSubmodule hη).mapQ
    (((bilinForm hℂ Qint).isotropicLineSubmodule hηℂ).restrictScalars ℤ) orthMap fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (BilinForm.mem_isotropicLineSubmodule_iff hη).mp hx
  refine (BilinForm.mem_isotropicLineSubmodule_iff hηℂ).mpr ⟨(c : ℂ), ?_⟩
  change (c : ℂ) • ιℂ η = ιℂ x.1; rw [← hc, map_zsmul, Int.cast_smul_eq_zsmul]

@[simp]
theorem isotropicQuotientComplexMap_mk (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ)
    {η : Vℤ} (hη : Qint η η = 0) (x : Qint.isotropicOrthogonal η) :
    isotropicQuotientComplexMap hℂ Qint hη (Qint.isotropicQuotientMk hη x) =
      (bilinForm hℂ Qint).isotropicQuotientMk (bilinForm_isotropic_complex hℂ hη)
        ⟨ιℂ x.1, BilinForm.mem_isotropicOrthogonal_iff.mpr <| by
          rw [bilinForm_apply, BilinForm.mem_isotropicOrthogonal_iff.mp x.2, map_zero]⟩ := by rfl

/-- Complex base-change theorem for the isotropic subquotient: when `η` is a primitive isotropic
vector, `isotropicQuotientComplexMap` exhibits `(bilinForm hℂ Qint).isotropicQuotient` as the
complexification of `Qint.isotropicQuotient hη`. -/
theorem isBaseChange_isotropicQuotientComplexMap (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (Qint : BilinForm ℤ Vℤ) {η : Vℤ} (hη : Qint η η = 0)
    (hprim : TauCeti.IsPrimitive η) :
    IsBaseChange ℂ (isotropicQuotientComplexMap hℂ Qint hη) := by
  let Uℚ := (bilinForm hℚ Qint).isotropicOrthogonal (ιℚ η)
  let hηℂ := bilinForm_isotropic_complex hℂ hη
  have hint_eq : Qint.isotropicOrthogonal η = integralSubmodule ιℚ Uℚ := by
    ext x; rw [BilinForm.mem_isotropicOrthogonal_iff, mem_integralSubmodule,
      BilinForm.mem_isotropicOrthogonal_iff, bilinForm_apply]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ Int.cast_injective (α := ℚ) h⟩
  let orthMap : Qint.isotropicOrthogonal η →ₗ[ℤ]
      (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) :=
    { toFun := fun x ↦ ⟨ιℂ x.1, BilinForm.mem_isotropicOrthogonal_iff.mpr <| by
        rw [bilinForm_apply, BilinForm.mem_isotropicOrthogonal_iff.mp x.2, map_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ιℂ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_zsmul ιℂ c x.1) }
  have horth_bc : IsBaseChange ℂ orthMap :=
    IsBaseChange.of_equiv
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
          ((LinearEquiv.ofEq _ _ hint_eq).restrictScalars ℤ)) ≪≫ₗ
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ Uℚ).equiv ≪≫ₗ
        LinearEquiv.ofEq _ _ (rationalToComplexSubmodule_isotropicOrthogonal hℚ hℂ Qint η))
      fun _ ↦ by ext; simp [orthMap]
  let lineMap : Qint.isotropicLineSubmodule hη →ₗ[ℤ]
      (bilinForm hℂ Qint).isotropicLineSubmodule hηℂ :=
    { toFun := fun x ↦ ⟨orthMap x.1, by
        obtain ⟨c, hc⟩ := (BilinForm.mem_isotropicLineSubmodule_iff hη).mp x.2
        refine (BilinForm.mem_isotropicLineSubmodule_iff hηℂ).mpr ⟨(c : ℂ), ?_⟩
        change (c : ℂ) • ιℂ η = ιℂ x.1.1; rw [← hc, map_zsmul, Int.cast_smul_eq_zsmul]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add orthMap x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_zsmul orthMap c x.1) }
  obtain ⟨φ, hφη⟩ := TauCeti.isPrimitive_def.mp hprim
  let φℚ : Vℚ →ₗ[ℚ] ℚ := hℚ.lift ((Algebra.ofId ℤ ℚ).toLinearMap ∘ₗ φ)
  have hφℚ_η : φℚ (ιℚ η) = 1 := by
    change hℚ.lift ((Algebra.ofId ℤ ℚ).toLinearMap ∘ₗ φ) (ιℚ η) = 1
    rw [hℚ.lift_eq, LinearMap.comp_apply, hφη]; simp
  have hηℂ_ne : ιℂ η ≠ 0 := fun h0 ↦ by
    have h1 : rationalMapToComplex hℚ hℂ (isBaseChange_restrictScalars_id ℤ ℚ ℚ)
        (isBaseChange_ratTensorMap ℂ ℚ) φℚ (ιℂ η) = (1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ) := by
      have hid1 : (1 : ℚ) = ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).restrictScalars ℤ) 1 := rfl
      rw [← rationalToComplexLinearEquiv_one_tmul_ι hℚ hℂ η,
        rationalMapToComplex_rationalToComplexLinearEquiv_tmul, hφℚ_η,
        rationalToComplexLinearEquiv_one_tmul (isBaseChange_restrictScalars_id ℤ ℚ ℚ)
          (isBaseChange_ratTensorMap ℂ ℚ) (1 : ℚ)]
      conv_lhs => rw [hid1]
      rw [rationalToComplexMap_apply_ι (isBaseChange_restrictScalars_id ℤ ℚ ℚ) (ratTensorMap ℂ ℚ),
        ratTensorMap_apply]
    rw [h0, map_zero] at h1
    have h2 := congrArg (Algebra.TensorProduct.rid ℚ ℂ ℂ) h1
    simp only [map_zero, Algebra.TensorProduct.rid_tmul, one_smul] at h2; exact zero_ne_one h2
  let ηZ : Qint.isotropicOrthogonal η := ⟨η, BilinForm.self_mem_isotropicOrthogonal hη⟩
  let ηC : (bilinForm hℂ Qint).isotropicOrthogonal (ιℂ η) :=
    ⟨ιℂ η, BilinForm.self_mem_isotropicOrthogonal hηℂ⟩
  let fZ : ℤ →ₗ[ℤ] Qint.isotropicLineSubmodule hη :=
    { toFun := fun m ↦ ⟨m • ηZ, Submodule.smul_mem _ m (Submodule.subset_span rfl)⟩
      map_add' := fun a b ↦ Subtype.ext (add_zsmul ηZ a b)
      map_smul' := fun a b ↦ Subtype.ext (Subtype.ext (by
        change (a * b) • η = a • (b • η); rw [mul_zsmul])) }
  let eqZ : ℤ ≃ₗ[ℤ] Qint.isotropicLineSubmodule hη := LinearEquiv.ofBijective fZ
    ⟨fun a b hab ↦ hprim.zsmul_left_injective (congrArg (fun u ↦ u.1.1) hab),
     fun x ↦ by
       obtain ⟨c, hc⟩ := (BilinForm.mem_isotropicLineSubmodule_iff hη).mp x.2
       exact ⟨c, Subtype.ext (Subtype.ext hc)⟩⟩
  let fC : ℂ →ₗ[ℂ] (bilinForm hℂ Qint).isotropicLineSubmodule hηℂ :=
    { toFun := fun z ↦ ⟨z • ηC, Submodule.smul_mem _ z (Submodule.subset_span rfl)⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b ηC)
      map_smul' := fun a b ↦ Subtype.ext (Subtype.ext (by
        change (a * b) • ιℂ η = a • (b • ιℂ η); rw [mul_smul])) }
  let eqC : ℂ ≃ₗ[ℂ] (bilinForm hℂ Qint).isotropicLineSubmodule hηℂ := LinearEquiv.ofBijective fC
    ⟨fun a b hab ↦ by
       have hsub : (a - b) • ιℂ η = 0 := by
         rw [sub_smul, sub_eq_zero]; exact congrArg (fun u ↦ u.1.1) hab
       exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hηℂ_ne),
     fun x ↦ by
       obtain ⟨c, hc⟩ := (BilinForm.mem_isotropicLineSubmodule_iff hηℂ).mp x.2
       exact ⟨c, Subtype.ext (Subtype.ext hc)⟩⟩
  have hline_bc : IsBaseChange ℂ lineMap := by
    let e_line := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) eqZ.symm) ≪≫ₗ
      (Algebra.TensorProduct.rid ℤ ℂ ℂ).toLinearEquiv ≪≫ₗ eqC
    refine IsBaseChange.of_equiv e_line fun x ↦ ?_
    obtain ⟨m, rfl⟩ := eqZ.surjective x
    have happ : e_line ((1 : ℂ) ⊗ₜ[ℤ] eqZ m) = eqC (m • (1 : ℂ)) := by
      simp only [e_line, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply, eqZ.symm_apply_apply]; rfl
    rw [happ]; apply Subtype.ext; apply Subtype.ext
    change (m • (1 : ℂ)) • ιℂ η = ιℂ (m • η); rw [map_zsmul, zsmul_one, Int.cast_smul_eq_zsmul]
  exact IsBaseChange.of_right_exact ℂ lineMap orthMap (isotropicQuotientComplexMap hℂ Qint hη)
    (f := (Qint.isotropicLineSubmodule hη).subtype) (g := Qint.isotropicQuotientMk hη)
    (f' := ((bilinForm hℂ Qint).isotropicLineSubmodule hηℂ).subtype)
    (g' := (bilinForm hℂ Qint).isotropicQuotientMk hηℂ)
    (by ext x; rfl) (by ext x; rfl) hline_bc horth_bc
    (LinearMap.exact_subtype_mkQ _) (Qint.isotropicQuotientMk_surjective hη)
    (LinearMap.exact_subtype_mkQ _) ((bilinForm hℂ Qint).isotropicQuotientMk_surjective hηℂ)

section Quotient

variable [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]
variable (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
variable {Qint : BilinForm ℤ Vℤ} (hQ : Qint.IsSymm)
variable {η : Vℤ} (hη : Qint η η = 0) (hprim : TauCeti.IsPrimitive η) (htype : HodgeType)

/-- The period domain `D(η^⊥ / ℤ η)` of weight-`2` polarized Hodge structures on the isotropic
subquotient `Qint.isotropicQuotient hη` of a finitely generated free lattice `Vℤ`. Following
`TauCeti.Hodge.IsPolarization`, at weight `2` a K3-type Beauville–Bogomolov–Fujiki form `Q_BBF`
carries the geometric sign `(-1)^(2·1/2) = -1` (pass `Qint = -Q_BBF`, positive on `H^{1,1}_ℝ` and
negative on `(H^{2,0} ⊕ H^{0,2})_ℝ`). -/
abbrev isotropicPeriodPoint : Type w :=
  @PeriodDomain.Point (Qint.isotropicQuotient hη)
    ((bilinForm hℂ Qint).isotropicQuotient (bilinForm_isotropic_complex hℂ hη))
    inferInstance inferInstance inferInstance
    (isotropicQuotientComplexMap hℂ Qint hη) (free_isotropicQuotient hη hprim) inferInstance
    (isBaseChange_isotropicQuotientComplexMap hℚ hℂ Qint hη hprim) 2
    (Qint.isotropicQuotientForm hQ hη) htype

variable {Γ : Subgroup Qint.isometryGroup} (hΓ : Γ ≤ Qint.stabilizerSubgroup η)

/-- Left `Γ`-action on `isotropicPeriodPoint` for any subgroup `Γ ≤ Qint.stabilizerSubgroup η`. -/
@[instance_reducible]
noncomputable def markmanMarkushevichAction :
    MulAction Γ (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) := by
  have : Module.Free ℤ (Qint.isotropicQuotient hη) := free_isotropicQuotient hη hprim
  exact MulAction.compHom (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype)
    ((Qint.stabilizerToIsotropicQuotient hQ hη).comp (Subgroup.inclusion hΓ))

/-- **The Markman–Markushevich arithmetic period-domain quotient** `Γ \ D(η^⊥ / ℤ η)` for an
arithmetic subgroup `Γ ≤ Aut(Vℤ, Qint)` fixing a primitive isotropic vector `η`. -/
def markmanMarkushevichSpace : Type w :=
  @Quotient (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype)
    (@MulAction.orbitRel Γ (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) _
      (markmanMarkushevichAction hℚ hℂ hQ hη hprim htype hΓ))

theorem markmanMarkushevichSpace_def :
    markmanMarkushevichSpace hℚ hℂ hQ hη hprim htype hΓ =
      @Quotient (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype)
        (@MulAction.orbitRel Γ (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) _
          (markmanMarkushevichAction hℚ hℂ hQ hη hprim htype hΓ)) := by rfl

/-- Canonical orbit projection onto `markmanMarkushevichSpace`. -/
noncomputable def markmanMarkushevichMk
    (D : isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) :
    markmanMarkushevichSpace hℚ hℂ hQ hη hprim htype hΓ :=
  @Quotient.mk' (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype)
    (@MulAction.orbitRel Γ (isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) _
      (markmanMarkushevichAction hℚ hℂ hQ hη hprim htype hΓ)) D

/-- Two period points define the same class in `markmanMarkushevichSpace` iff they lie in the same
`Γ`-orbit under `stabilizerToIsotropicQuotient`. -/
@[simp]
theorem markmanMarkushevichMk_eq_iff
    (D₁ D₂ : isotropicPeriodPoint hℚ hℂ hQ hη hprim htype) :
    markmanMarkushevichMk hℚ hℂ hQ hη hprim htype hΓ D₁ =
        markmanMarkushevichMk hℚ hℂ hQ hη hprim htype hΓ D₂ ↔
      ∃ γ : Γ,
        (@SMul.smul _ _ (markmanMarkushevichAction hℚ hℂ hQ hη hprim htype hΓ).toSMul γ D₁) =
          D₂ := by
  let act := markmanMarkushevichAction hℚ hℂ hQ hη hprim htype hΓ
  change (@Quotient.mk' _ (@MulAction.orbitRel Γ _ _ act) D₁ =
    @Quotient.mk' _ (@MulAction.orbitRel Γ _ _ act) D₂) ↔ _
  rw [Quotient.eq']
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩⟩
  · change @SMul.smul _ _ act.toSMul γ⁻¹ D₁ = D₂
    change @SMul.smul _ _ act.toSMul γ D₂ = D₁ at hγ
    rw [← hγ]; exact @inv_smul_smul _ _ _ act γ D₂
  · change @SMul.smul _ _ act.toSMul γ⁻¹ D₂ = D₁
    change @SMul.smul _ _ act.toSMul γ D₁ = D₂ at hγ
    rw [← hγ]; exact @inv_smul_smul _ _ _ act γ D₁

end Quotient

end MarkmanMarkushevichSpace

end TauCeti.Hodge

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

namespace TauCeti.IntegralLattice

/-- Positive witness: `hyperbolicPlaneBasis 0` in `hyperbolicPlane` is isotropic and has
`bilinDivisibility = 1`. -/
theorem bilinDivisibility_hyperbolicPlaneBasis_zero :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0) (hyperbolicPlaneBasis 0) = 0 ∧
      hyperbolicPlane.integralForm.bilinDivisibility (hyperbolicPlaneBasis 0) = 1 :=
  ⟨by rw [integralForm_hyperbolicPlaneBasis]; simp,
   LinearMap.BilinForm.bilinDivisibility_eq_iff.mpr
     ⟨fun _ ↦ one_dvd _, hyperbolicPlaneBasis 1,
       by rw [integralForm_hyperbolicPlaneBasis]; simp⟩⟩

/-- Positive witness: in `divisibilityLattice 2 = U ⊕ ⟨-8⟩`, `divisibilityIsotropicVector 2` is a
primitive isotropic vector of `bilinDivisibility = 2` whose isotropic subquotient is `[Nontrivial]`.
-/
instance instNontrivialIsotropicQuotientDivisibilityTwo :
    Nontrivial ((divisibilityLattice 2).integralForm.isotropicQuotient
      (integralForm_divisibilityIsotropicVector_self 2)) := by
  refine ⟨⟨divisibilityTwoIsotropicQuotientIsometry.symm 0,
    divisibilityTwoIsotropicQuotientIsometry.symm (rankOneGenerator (-2)), fun h ↦ ?_⟩⟩
  have h1 := congrArg divisibilityTwoIsotropicQuotientIsometry h
  rw [BilinForm.IsometryEquiv.apply_symm_apply, BilinForm.IsometryEquiv.apply_symm_apply] at h1
  exact zero_ne_one (congrArg (fun u : rankOne (-2) ↦ (u : ℚ)) h1)

/-- Negative witness: `hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1` in `hyperbolicPlane` is
not isotropic (`Q(v, v) = 2 ≠ 0`). -/
theorem integralForm_hyperbolicPlaneBasis_sum_ne_zero :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1)
      (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1) ≠ 0 := by
  simp [map_add, LinearMap.add_apply, integralForm_hyperbolicPlaneBasis]

end TauCeti.IntegralLattice
