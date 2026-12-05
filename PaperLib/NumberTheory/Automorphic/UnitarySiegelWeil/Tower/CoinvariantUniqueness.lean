/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.PadicUnramifiedInstances
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.ShimuraAnalyticFactor
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicity-One Uniqueness of Unramified Unitary Theta Coinvariants

Multiplicity-one uniqueness for invariant bilinear and theta-coinvariant forms on unramified
principal series of unitary dual pairs $(U(V), U(W))$, local unramified doubling zeta-factor
proportionality, and closed telescoping identities with explicit non-vanishing and quantitative
norm bounds for local unramified Siegel--Weil / Rallis step constants across split ($\eta = +1$)
and inert ($\eta = -1$) local quadratic \'etale algebras.

## References

* S. S. Kudla and S. Rallis, *Ann. of Math.* (2) **140** (1994), 1--80 (doi:10.2307/2118540).
* W. T. Gan and A. Ichino, *Invent. Math.* **195** (2014), 509--672 (doi:10.1007/s00222-013-0460-5).
* W. T. Gan, Y. Qiu, and S. Takeda, *Invent. Math.* **198** (2014), 739--831
  (doi:10.1007/s00222-014-0509-0).
* S. Yamana, *Invent. Math.* **196** (2014), 651--732 (doi:10.1007/s00222-013-0476-x).
-/

noncomputable section
public section
open scoped BigOperators ComplexConjugate TensorProduct
namespace PaperLib.UnitaryWeil
/-! ## Section 1: Iwasawa Unramified Principal Series and Spherical Averaging -/
section IwasawaPrincipalSeries
variable {G : Type*} [Group G]
/-- Subgroups `(P, K)` of `G` satisfy the Iwasawa decomposition if `G = P * K`. -/
@[expose] def IsIwasawaDecomposition (P K : Subgroup G) : Prop :=
  ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k

/-- An inducing character `χ : P →* ℂˣ` is unramified relative to `K` if trivial on `P ∩ K`. -/
@[expose] def IsUnramifiedInducingChar (P K : Subgroup G) (χ : P →* ℂˣ) : Prop :=
  ∀ x : P, (x : G) ∈ K → χ x = 1

/-- A subgroup `K ≤ G` forms a Hecke pair with `G` if `{k g K : k ∈ K}` is finite in `G ⧸ K`. -/
@[expose] def IsHeckePair (K : Subgroup G) : Prop :=
  ∀ g : G, (Set.range fun k : K ↦ ((k : G) * g : G ⧸ K)).Finite

/-- Every finite subgroup `K ≤ G` forms a Hecke pair with `G`. -/
theorem isHeckePair_of_finite (K : Subgroup G) [Finite K] : IsHeckePair K :=
  fun _ ↦ Set.finite_range _

/-- Every compact open subgroup `K ≤ G` of a topological group forms a Hecke pair with `G`. -/
theorem isHeckePair_of_isCompact_isOpen [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK_comp : IsCompact (K : Set G)) (hK_open : IsOpen (K : Set G)) :
    IsHeckePair K := fun g ↦ by
  have hq : ∀ q : G ⧸ K, IsOpen ({q} : Set (G ⧸ K)) := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rw [isOpen_coinduced]
    convert hK_open.preimage (continuous_const.mul continuous_id : Continuous fun y : G ↦ x⁻¹ * y)
      using 1
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    change (y : G ⧸ K) = (x : G ⧸ K) ↔ x⁻¹ * y ∈ K
    rw [QuotientGroup.eq, ← K.inv_mem_iff]; simp
  obtain ⟨t, ht⟩ := (hK_comp.image ((QuotientGroup.continuous_mk (N := K)).comp
      (continuous_id.mul continuous_const : Continuous fun x : G ↦ x * g))).elim_finite_subcover
    (fun q : G ⧸ K ↦ ({q} : Set (G ⧸ K))) hq (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, rfl⟩)
  convert t.finite_toSet.subset (fun q hq' ↦ by
    obtain ⟨r, hr, hqr⟩ := Set.mem_iUnion₂.mp (ht hq')
    simpa [Set.mem_singleton_iff.mp hqr] using hr) using 1
  ext q; simp [Set.mem_range, Set.mem_image]

/-- Principal series submodule `I_P^G(χ) ≤ (G → ℂ)` of functions left-equivariant under `χ`. -/
@[expose] def principalSeriesSubmodule (P : Subgroup G) (χ : P →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | ∀ (p : P) (g : G), f ((p : G) * g) = (χ p : ℂ) * f g}
  zero_mem' _ _ := by simp
  add_mem' hf₁ hf₂ p g := by simp only [Pi.add_apply, hf₁ p g, hf₂ p g, mul_add]
  smul_mem' c f hf p g := by simp only [Pi.smul_apply, smul_eq_mul, hf p g]; ring

/-- Right-translation representation of `G` on `principalSeriesSubmodule P χ`. -/
@[expose] def principalSeriesRep (P : Subgroup G) (χ : P →* ℂˣ) :
    Representation ℂ G (principalSeriesSubmodule P χ) where
  toFun g₀ :=
    { toFun := fun f ↦ ⟨fun g ↦ f.val (g * g₀), fun p g ↦ by
        change f.val ((p : G) * g * g₀) = _; rw [mul_assoc]; exact f.property p (g * g₀)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
    change f.val (g * 1) = f.val g; rw [mul_one])
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
    rw [mul_apply_eq_comp]; change f.val (g * (g₁ * g₂)) = f.val (g * g₁ * g₂); rw [mul_assoc])

private lemma principalSeriesRep_apply (P : Subgroup G) (χ : P →* ℂˣ) (g₀ : G)
    (f : principalSeriesSubmodule P χ) (g : G) :
    (principalSeriesRep P χ g₀ f).val g = f.val (g * g₀) := rfl

/-- The `K`-smooth principal series submodule `I_P^G(χ)^{sm, K}` of functions whose `G`-translates
all have finite `K`-orbits under right translation. -/
@[expose] def smoothPrincipalSeriesSubmodule (P K : Subgroup G) (χ : P →* ℂˣ) :
    Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | f ∈ principalSeriesSubmodule P χ ∧
    ∀ g : G, (Set.range fun k : K ↦ fun x : G ↦ f (x * (k : G) * g)).Finite}
  zero_mem' := ⟨(principalSeriesSubmodule P χ).zero_mem, fun _ ↦
    (Set.finite_singleton (0 : G → ℂ)).subset (by rintro _ ⟨_, rfl⟩; rfl)⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := ⟨(principalSeriesSubmodule P χ).add_mem hf₁.1 hf₂.1, fun g ↦
    (((hf₁.2 g).prod (hf₂.2 g)).image (fun p : (G → ℂ) × (G → ℂ) ↦ p.1 + p.2)).subset
      (by rintro _ ⟨k, rfl⟩; exact ⟨⟨_, _⟩, ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩, rfl⟩)⟩
  smul_mem' c {f} hf := ⟨(principalSeriesSubmodule P χ).smul_mem c hf.1, fun g ↦
    ((hf.2 g).image (fun h : G → ℂ ↦ c • h)).subset
      (by rintro _ ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, rfl⟩)⟩

/-- Right-translation representation of `G` on `smoothPrincipalSeriesSubmodule P K χ`. -/
@[expose] def smoothPrincipalSeriesRep (P K : Subgroup G) (χ : P →* ℂˣ) :
    Representation ℂ G (smoothPrincipalSeriesSubmodule P K χ) where
  toFun g₀ :=
    { toFun := fun f ↦ ⟨fun g ↦ f.val (g * g₀), ⟨fun p g ↦ by
          change f.val ((p : G) * g * g₀) = _; rw [mul_assoc]; exact f.property.1 p (g * g₀),
        fun g ↦ by simpa only [mul_assoc] using f.property.2 (g * g₀)⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
    change f.val (g * 1) = f.val g; rw [mul_one])
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
    rw [mul_apply_eq_comp]; change f.val (g * (g₁ * g₂)) = f.val (g * g₁ * g₂); rw [mul_assoc])

private lemma smoothPrincipalSeriesRep_orbit_finite (P K : Subgroup G) (χ : P →* ℂˣ)
    (f : smoothPrincipalSeriesSubmodule P K χ) :
    (Set.range fun k : K ↦ smoothPrincipalSeriesRep P K χ (k : G) f).Finite := by
  refine Set.Finite.of_finite_image ((f.property.2 1).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨k, funext fun x ↦ by change f.val (x * (k : G) * 1) = f.val (x * (k : G)); rw [mul_one]⟩

/-- The `K`-spherical submodule `I_P^G(χ)^K` of `K`-invariant vectors. -/
@[expose] def sphericalSubmodule (P K : Subgroup G) (χ : P →* ℂˣ) :
    Submodule ℂ (principalSeriesSubmodule P χ) where
  carrier := {f | ∀ k : K, principalSeriesRep P χ (k : G) f = f}
  zero_mem' _ := map_zero _; add_mem' h₁ h₂ k := by rw [map_add, h₁ k, h₂ k]
  smul_mem' _ _ h k := by rw [map_smul, h k]
section SphericalLine
variable {P K : Subgroup G} {χ : P →* ℂˣ}
private lemma unramified_eq_of_mul_eq (hUnram : IsUnramifiedInducingChar P K χ)
    {p₁ p₂ : P} {k₁ k₂ : K} (h : (p₁ : G) * (k₁ : G) = (p₂ : G) * (k₂ : G)) : χ p₁ = χ p₂ := by
  have hmem : ((p₂⁻¹ * p₁ : P) : G) ∈ K := by
    have hmul : (p₂ : G)⁻¹ * (p₁ : G) = (k₂ : G) * (k₁ : G)⁻¹ := by
      calc (p₂ : G)⁻¹ * (p₁ : G) = (p₂ : G)⁻¹ * ((p₁ : G) * (k₁ : G)) * (k₁ : G)⁻¹ := by group
        _ = (p₂ : G)⁻¹ * ((p₂ : G) * (k₂ : G)) * (k₁ : G)⁻¹ := by rw [h]
        _ = (k₂ : G) * (k₁ : G)⁻¹ := by group
    simpa [Subgroup.coe_mul, Subgroup.coe_inv, hmul] using K.mul_mem k₂.2 (K.inv_mem k₁.2)
  have h1 := hUnram (p₂⁻¹ * p₁) hmem; rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1.symm

/-- Canonical `K`-spherical vector `f⁰ ∈ I_P^G(χ)` characterized by `f⁰(p k) = χ(p)`. -/
def sphericalVector (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) : principalSeriesSubmodule P χ :=
  ⟨fun g ↦ (χ ⟨(hIwa g).choose, (hIwa g).choose_spec.1⟩ : ℂ), fun p g ↦ by
    let p_g : P := ⟨(hIwa g).choose, (hIwa g).choose_spec.1⟩
    let k_g : K := ⟨(hIwa g).choose_spec.2.choose, (hIwa g).choose_spec.2.choose_spec.1⟩
    let p_pg : P := ⟨(hIwa ((p : G) * g)).choose, (hIwa ((p : G) * g)).choose_spec.1⟩
    let k_pg : K := ⟨(hIwa ((p : G) * g)).choose_spec.2.choose,
      (hIwa ((p : G) * g)).choose_spec.2.choose_spec.1⟩
    have h_eq : ((p * p_g : P) : G) * (k_g : G) = (p_pg : G) * (k_pg : G) := by
      rw [Subgroup.coe_mul, mul_assoc, ← (hIwa g).choose_spec.2.choose_spec.2,
        (hIwa ((p : G) * g)).choose_spec.2.choose_spec.2]
    change (χ p_pg : ℂ) = (χ p : ℂ) * (χ p_g : ℂ)
    rw [← unramified_eq_of_mul_eq hUnram h_eq, map_mul, Units.val_mul]⟩

/-- Evaluation law `f⁰(p k) = χ(p)` for the canonical spherical vector. -/
@[simp] theorem sphericalVector_mul_eq (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (p : P) (k : K) :
    (sphericalVector hIwa hUnram).val ((p : G) * (k : G)) = (χ p : ℂ) := by
  let p' : P := ⟨(hIwa ((p : G) * (k : G))).choose, (hIwa ((p : G) * (k : G))).choose_spec.1⟩
  let k' : K := ⟨(hIwa ((p : G) * (k : G))).choose_spec.2.choose,
    (hIwa ((p : G) * (k : G))).choose_spec.2.choose_spec.1⟩
  exact congrArg Units.val (unramified_eq_of_mul_eq hUnram (p₁ := p') (k₁ := k')
    (hIwa ((p : G) * (k : G))).choose_spec.2.choose_spec.2.symm)

private lemma sphericalVector_one (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) : (sphericalVector hIwa hUnram).val 1 = 1 := by
  simpa using sphericalVector_mul_eq hIwa hUnram (1 : P) (1 : K)

private lemma sphericalVector_fixed (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (k : K) :
    principalSeriesRep P χ (k : G) (sphericalVector hIwa hUnram) =
      sphericalVector hIwa hUnram := by
  apply Subtype.ext; funext g; obtain ⟨p, hp, k', hk', rfl⟩ := hIwa g
  rw [principalSeriesRep_apply, mul_assoc]
  have h1 := sphericalVector_mul_eq hIwa hUnram ⟨p, hp⟩ ⟨k' * (k : G), K.mul_mem hk' k.2⟩
  have h2 := sphericalVector_mul_eq hIwa hUnram ⟨p, hp⟩ ⟨k', hk'⟩; simp [h1, h2]

/-- Under `IsHeckePair K`, `sphericalVector` lies in `smoothPrincipalSeriesSubmodule P K χ`. -/
theorem sphericalVector_mem_smooth (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (hHecke : IsHeckePair K) :
    (sphericalVector hIwa hUnram).val ∈ smoothPrincipalSeriesSubmodule P K χ := by
  refine ⟨(sphericalVector hIwa hUnram).property, fun g ↦ ?_⟩
  let Φ : G ⧸ K → (G → ℂ) := fun q x ↦
    Quotient.liftOn' q (fun y ↦ (sphericalVector hIwa hUnram).val (x * y)) (fun y₁ y₂ hrel ↦ by
      have hfix := congrArg (fun f : principalSeriesSubmodule P χ ↦ f.val (x * y₁))
        (sphericalVector_fixed hIwa hUnram ⟨y₁⁻¹ * y₂, QuotientGroup.leftRel_apply.mp hrel⟩)
      rw [principalSeriesRep_apply, show x * y₁ * (y₁⁻¹ * y₂) = x * y₂ by group] at hfix
      exact hfix.symm)
  exact ((hHecke g).image Φ).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨((k : G) * g : G ⧸ K), ⟨k, rfl⟩, funext fun x ↦ by simp [Φ, mul_assoc]⟩)

/-- The canonical spherical vector inside `smoothPrincipalSeriesSubmodule P K χ`. -/
@[expose] def smoothSphericalVector (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (hHecke : IsHeckePair K) :
    smoothPrincipalSeriesSubmodule P K χ :=
  ⟨(sphericalVector hIwa hUnram).val, sphericalVector_mem_smooth hIwa hUnram hHecke⟩

/-- Underlying function of `smoothSphericalVector` equals that of `sphericalVector`. -/
@[simp] theorem smoothSphericalVector_val (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (hHecke : IsHeckePair K) :
    (smoothSphericalVector hIwa hUnram hHecke).val = (sphericalVector hIwa hUnram).val := rfl

/-- Evaluation law `f^{0,sm}(p k) = χ(p)` for the smooth canonical spherical vector. -/
theorem smoothSphericalVector_mul_eq (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (hHecke : IsHeckePair K) (p : P) (k : K) :
    (smoothSphericalVector hIwa hUnram hHecke).val ((p : G) * (k : G)) = (χ p : ℂ) :=
  sphericalVector_mul_eq hIwa hUnram p k

/-- The smooth canonical spherical vector is fixed by every `k ∈ K`. -/
@[simp] theorem smoothSphericalVector_fixed (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) (hHecke : IsHeckePair K) (k : K) :
    smoothPrincipalSeriesRep P K χ (k : G) (smoothSphericalVector hIwa hUnram hHecke) =
      smoothSphericalVector hIwa hUnram hHecke :=
  Subtype.ext (congrArg (fun u : principalSeriesSubmodule P χ ↦ u.val)
    (sphericalVector_fixed hIwa hUnram k))

/-- Every `K`-fixed vector `f ∈ I_P^G(χ)^K` is `f(1) • f⁰`. -/
theorem eq_eval_one_smul_sphericalVector (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ)
    {f : principalSeriesSubmodule P χ} (hf : f ∈ sphericalSubmodule P K χ) :
    f = f.val 1 • sphericalVector hIwa hUnram := by
  apply Subtype.ext; funext g; obtain ⟨p, hp, k, hk, rfl⟩ := hIwa g
  have hfk : f.val k = f.val 1 := by
    simpa [principalSeriesRep_apply] using
      congrArg (fun u : principalSeriesSubmodule P χ ↦ u.val 1) (hf ⟨k, hk⟩)
  change f.val (p * k) = f.val 1 * (sphericalVector hIwa hUnram).val (p * k)
  rw [f.property ⟨p, hp⟩ k, hfk, sphericalVector_mul_eq hIwa hUnram ⟨p, hp⟩ ⟨k, hk⟩, mul_comm]

/-- **Unramified Spherical Line Theorem**: `Module.finrank ℂ (sphericalSubmodule P K χ) = 1`. -/
theorem finrank_sphericalSubmodule_eq_one (hIwa : IsIwasawaDecomposition P K)
    (hUnram : IsUnramifiedInducingChar P K χ) :
    Module.finrank ℂ (sphericalSubmodule P K χ) = 1 := by
  let f₀ : sphericalSubmodule P K χ :=
    ⟨sphericalVector hIwa hUnram, sphericalVector_fixed hIwa hUnram⟩
  let e : ℂ ≃ₗ[ℂ] sphericalSubmodule P K χ :=
    { toFun := fun c ↦ c • f₀, map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ f₀
      map_smul' := fun c₁ c₂ ↦ smul_assoc c₁ c₂ f₀, invFun := fun f ↦ f.val.val 1
      left_inv := fun c ↦ by
        change c * (sphericalVector hIwa hUnram).val 1 = c; rw [sphericalVector_one, mul_one]
      right_inv := fun f ↦ Subtype.ext (eq_eval_one_smul_sphericalVector hIwa hUnram f.2).symm }
  rw [← e.finrank_eq, Module.finrank_self]

/-- **Ramified Vanishing Theorem**: if `χ` is ramified on `P ∩ K`, then
`sphericalSubmodule P K χ = ⊥`. -/
theorem sphericalSubmodule_eq_bot_of_ramified (hIwa : IsIwasawaDecomposition P K)
    (hRam : ¬ IsUnramifiedInducingChar P K χ) : sphericalSubmodule P K χ = ⊥ := by
  unfold IsUnramifiedInducingChar at hRam; push Not at hRam; obtain ⟨x, hxK, hxne⟩ := hRam
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  have hf1 : f.val 1 = 0 := by
    have hfix : f.val (x : G) = f.val 1 := by
      simpa [principalSeriesRep_apply] using
        congrArg (fun u : principalSeriesSubmodule P χ ↦ u.val 1) (hf ⟨x, hxK⟩)
    have hchi : f.val (x : G) = (χ x : ℂ) * f.val 1 := by simpa using f.property x 1
    exact (mul_eq_zero.mp (show ((χ x : ℂ) - 1) * f.val 1 = 0 by
      linear_combination hchi.symm.trans hfix)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hxne (Units.ext h))
  apply Subtype.ext; funext g; obtain ⟨p, hp, k, hk, rfl⟩ := hIwa g
  have hfk : f.val k = f.val 1 := by
    simpa [principalSeriesRep_apply] using
      congrArg (fun u : principalSeriesSubmodule P χ ↦ u.val 1) (hf ⟨k, hk⟩)
  change f.val (p * k) = 0; rw [f.property ⟨p, hp⟩ k, hfk, hf1, mul_zero]
end SphericalLine
section OrbitAveraging
variable {V : Type*} [AddCommMonoid V] [Module ℂ V]
/-- Algebraic finite-orbit `K`-averaging projector for any vector `v` with finite `K`-orbit. -/
@[expose] def orbitAvgProjector (ρ : Representation ℂ G V) (K : Subgroup G) (v : V)
    (hv : (Set.range fun k : K ↦ ρ (k : G) v).Finite) : V :=
  ((hv.toFinset.card : ℂ)⁻¹) • ∑ u ∈ hv.toFinset, u

private lemma rep_mul_apply (ρ : Representation ℂ G V) (g₁ g₂ : G) (v : V) :
    ρ g₁ (ρ g₂ v) = ρ (g₁ * g₂) v := by rw [map_mul, mul_apply_eq_comp]

/-- The finite-orbit average `orbitAvgProjector ρ K v hv` is fixed by every `k ∈ K`. -/
@[simp] theorem orbitAvgProjector_fixed (ρ : Representation ℂ G V) (K : Subgroup G) (v : V)
    (hv : (Set.range fun k : K ↦ ρ (k : G) v).Finite) (k : K) :
    ρ (k : G) (orbitAvgProjector ρ K v hv) = orbitAvgProjector ρ K v hv := by
  unfold orbitAvgProjector; rw [map_smul, map_sum]; congr 1
  refine Finset.sum_bij (fun u _ ↦ ρ (k : G) u)
    (fun u hu ↦ by
      rw [Set.Finite.mem_toFinset] at hu ⊢
      rcases hu with ⟨k', rfl⟩; exact ⟨k * k', by rw [rep_mul_apply]; rfl⟩)
    (fun _ _ _ _ h ↦ by simpa [rep_mul_apply] using congrArg (ρ (k : G)⁻¹) h)
    (fun u hu ↦ ⟨ρ (k : G)⁻¹ u, by
        rw [Set.Finite.mem_toFinset] at hu ⊢
        rcases hu with ⟨k', rfl⟩; exact ⟨k⁻¹ * k', by rw [rep_mul_apply]; rfl⟩,
      by rw [rep_mul_apply, mul_inv_cancel, map_one]; rfl⟩) (fun _ _ ↦ rfl)

/-- Every `K`-invariant linear functional `ℓ : V →ₗ[ℂ] ℂ` preserves `orbitAvgProjector`. -/
theorem map_orbitAvgProjector_eq (ρ : Representation ℂ G V) (K : Subgroup G) (v : V)
    (hv : (Set.range fun k : K ↦ ρ (k : G) v).Finite)
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ∀ (k : K) (u : V), ℓ (ρ (k : G) u) = ℓ u) :
    ℓ (orbitAvgProjector ρ K v hv) = ℓ v := by
  unfold orbitAvgProjector; rw [map_smul, map_sum]
  have hconst : ∀ u ∈ hv.toFinset, ℓ u = ℓ v := fun u hu ↦ by
    rcases (Set.Finite.mem_toFinset hv).mp hu with ⟨k, rfl⟩; exact hℓ k v
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  have hpos : 0 < hv.toFinset.card :=
    Finset.card_pos.mpr ⟨v, (Set.Finite.mem_toFinset hv).mpr ⟨1, by simp⟩⟩
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]
end OrbitAveraging
end IwasawaPrincipalSeries
/-! ## Section 2: Multiplicity-One Uniqueness of Unramified Unitary Theta Coinvariants -/
section CoinvariantUniqueness
/-- A representation `ρ` of `G` on `V` is spherically generated by `v₀` if its orbit spans `V`. -/
@[expose] def IsSphericallyGenerated {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v₀ : V) : Prop :=
  Submodule.span ℂ (Set.range fun g : G ↦ ρ g v₀) = ⊤

/-- Every nonzero vector in an irreducible representation spherically generates the module. -/
theorem isSphericallyGenerated_of_irreducible {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v₀ : V} (hv₀ : v₀ ≠ 0) : IsSphericallyGenerated ρ v₀ := by
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G ↦ ρ g v₀)
  refine (hirr W fun g w hw ↦ Submodule.span_induction
    (fun _ ⟨g', hg'⟩ ↦ hg' ▸ Submodule.subset_span ⟨g * g', (rep_mul_apply ρ g g' v₀).symm⟩)
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact W.add_mem h₁ h₂)
    (fun c _ _ hu ↦ by rw [map_smul]; exact W.smul_mem c hu) hw).resolve_left fun hbot ↦ hv₀ ?_
  have hv : v₀ ∈ W := Submodule.subset_span ⟨1, by simp⟩; rwa [hbot, Submodule.mem_bot] at hv

/-- A bilinear form `B` is `G`-invariant if `B (ρ₁ g v₁) (ρ₂ g v₂) = B v₁ v₂`. -/
@[expose] def IsGroupInvariantBilinear {G V₁ V₂ : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ (g : G) (v₁ : V₁) (v₂ : V₂), B (ρ₁ g v₁) (ρ₂ g v₂) = B v₁ v₂

/-- Submodule of `G`-invariant bilinear forms `Bil_G(ρ₁, ρ₂)`. -/
@[expose] def invariantBilinearSubmodule {G V₁ V₂ : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    Submodule ℂ (V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) where
  carrier := {B | IsGroupInvariantBilinear ρ₁ ρ₂ B}
  zero_mem' _ _ _ := rfl; add_mem' h₁ h₂ g v₁ v₂ := by simp [h₁ g v₁ v₂, h₂ g v₁ v₂]
  smul_mem' _ _ h g v₁ v₂ := by simp [h g v₁ v₂]

/-- A trilinear form `T` is a `(G₁ × G₂)`-theta coinvariant form if
`T (ω (g₁, g₂) φ) (π₁ g₁ v₁) (π₂ g₂ v₂) = T φ v₁ v₂`. -/
@[expose] def IsThetaCoinvariantForm {G₁ G₂ S V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommMonoid S] [Module ℂ S] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid V₂] [Module ℂ V₂]
    (ω : Representation ℂ (G₁ × G₂) S) (π₁ : Representation ℂ G₁ V₁)
    (π₂ : Representation ℂ G₂ V₂) (T : S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ (g₁ : G₁) (g₂ : G₂) (φ : S) (v₁ : V₁) (v₂ : V₂),
    T (ω (g₁, g₂) φ) (π₁ g₁ v₁) (π₂ g₂ v₂) = T φ v₁ v₂

/-- Submodule of `(G₁ × G₂)`-invariant theta coinvariant forms. -/
@[expose] def thetaCoinvariantSubmodule {G₁ G₂ S V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommMonoid S] [Module ℂ S] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid V₂] [Module ℂ V₂]
    (ω : Representation ℂ (G₁ × G₂) S) (π₁ : Representation ℂ G₁ V₁)
    (π₂ : Representation ℂ G₂ V₂) : Submodule ℂ (S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) where
  carrier := {T | IsThetaCoinvariantForm ω π₁ π₂ T}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' h₁ h₂ g₁ g₂ φ v₁ v₂ := by simp [h₁ g₁ g₂ φ v₁ v₂, h₂ g₁ g₂ φ v₁ v₂]
  smul_mem' _ _ h g₁ g₂ φ v₁ v₂ := by simp [h g₁ g₂ φ v₁ v₂]

/-- Canonical equivalence `(S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (S →ₗ[ℂ] (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] ℂ)`. -/
@[expose] def thetaCoinvariantToBilinear (S V₁ V₂ : Type*)
    [AddCommMonoid S] [Module ℂ S] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid V₂] [Module ℂ V₂] :
    (S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (S →ₗ[ℂ] (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] ℂ) where
  toFun T := (TensorProduct.lift.equiv (RingHom.id ℂ) V₁ V₂ ℂ).toLinearMap.comp T
  map_add' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
  invFun B := (TensorProduct.lift.equiv (RingHom.id ℂ) V₁ V₂ ℂ).symm.toLinearMap.comp B
  left_inv _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl

/-- Evaluation of `thetaCoinvariantToBilinear` on a pure tensor `v₁ ⊗ₜ[ℂ] v₂`. -/
@[simp] theorem thetaCoinvariantToBilinear_apply_tmul {S V₁ V₂ : Type*}
    [AddCommMonoid S] [Module ℂ S] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid V₂] [Module ℂ V₂] (T : S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) (φ : S)
    (v₁ : V₁) (v₂ : V₂) :
    thetaCoinvariantToBilinear S V₁ V₂ T φ (v₁ ⊗ₜ[ℂ] v₂) = T φ v₁ v₂ := rfl

/-- Exact equivalence between `(G₁ × G₂)`-theta coinvariant forms and `(G₁ × G₂)`-invariant
bilinear forms on `S × (V₁ ⊗[ℂ] V₂)`. -/
@[simp] theorem isGroupInvariantBilinear_thetaCoinvariantToBilinear_iff {G₁ G₂ S V₁ V₂ : Type*}
    [Group G₁] [Group G₂] [AddCommMonoid S] [Module ℂ S]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ω : Representation ℂ (G₁ × G₂) S) (π₁ : Representation ℂ G₁ V₁)
    (π₂ : Representation ℂ G₂ V₂) (T : S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) :
    IsGroupInvariantBilinear ω
      (Representation.tprod (π₁.comp (MonoidHom.fst G₁ G₂)) (π₂.comp (MonoidHom.snd G₁ G₂)))
      (thetaCoinvariantToBilinear S V₁ V₂ T) ↔ IsThetaCoinvariantForm ω π₁ π₂ T :=
  ⟨fun hB g₁ g₂ φ v₁ v₂ ↦ hB (g₁, g₂) φ (v₁ ⊗ₜ[ℂ] v₂), fun hT ⟨g₁, g₂⟩ φ t ↦
    TensorProduct.inductionOn (motive := fun x ↦
        thetaCoinvariantToBilinear S V₁ V₂ T (ω (g₁, g₂) φ)
          (Representation.tprod (π₁.comp (MonoidHom.fst G₁ G₂))
            (π₂.comp (MonoidHom.snd G₁ G₂)) (g₁, g₂) x) =
          thetaCoinvariantToBilinear S V₁ V₂ T φ x) t
      (fun v₁ v₂ ↦ hT g₁ g₂ φ v₁ v₂) (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy])⟩

private lemma smoothPrincipalSeries_spherical_proj {G : Type*} [Group G]
    {P K : Subgroup G} {χ : P →* ℂˣ}
    (hIwa : IsIwasawaDecomposition P K) (hUnram : IsUnramifiedInducingChar P K χ)
    (hHecke : IsHeckePair K) (ℓ : smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ] ℂ)
    (hℓ : ∀ (k : K) (u : smoothPrincipalSeriesSubmodule P K χ),
      ℓ (smoothPrincipalSeriesRep P K χ (k : G) u) = ℓ u)
    (u : smoothPrincipalSeriesSubmodule P K χ) :
    ∃ c : ℂ, ℓ u = c * ℓ (smoothSphericalVector hIwa hUnram hHecke) := by
  have horb := smoothPrincipalSeriesRep_orbit_finite P K χ u
  let w := orbitAvgProjector (smoothPrincipalSeriesRep P K χ) K u horb
  have hw : w = w.val 1 • smoothSphericalVector hIwa hUnram hHecke :=
    Subtype.ext (congrArg (fun x : principalSeriesSubmodule P χ ↦ x.val)
      (eq_eval_one_smul_sphericalVector hIwa hUnram (f := ⟨w.val, w.property.1⟩)
        (fun k ↦ Subtype.ext (congrArg (fun x : smoothPrincipalSeriesSubmodule P K χ ↦ x.val)
          (orbitAvgProjector_fixed (smoothPrincipalSeriesRep P K χ) K u horb k)))))
  have havg : ℓ w = ℓ u := map_orbitAvgProjector_eq (smoothPrincipalSeriesRep P K χ) K u horb ℓ hℓ
  exact ⟨w.val 1, havg.symm.trans ((congrArg ℓ hw).trans (by rw [map_smul, smul_eq_mul]))⟩

private lemma smoothAverage_spherical_proj {G V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : ρ.IsSmooth) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {v₀ : V}
    (hsph : ∀ u ∈ Representation.invariants (ρ.comp K.toSubgroup.subtype), ∃ c : ℂ, u = c • v₀)
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ∀ (k : K) (u : V), ℓ (ρ (k : G) u) = ℓ u) (u : V) :
    ∃ c : ℂ, ℓ u = c * ℓ v₀ := by
  have hle : Representation.Coinvariants.ker (ρ.comp K.toSubgroup.subtype) ≤ LinearMap.ker ℓ := by
    rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨k, x⟩, rfl⟩; change ℓ (ρ (k : G) x - x) = 0; rw [map_sub, hℓ k x, sub_self]
  have h1 : ℓ (ρ.smoothAverage hρ K hK u) = ℓ u := sub_eq_zero.mp (by
    rw [← map_sub]
    exact hle (Representation.smoothAverage_sub_self_mem_coinvariantsKer ρ hρ K hK u))
  obtain ⟨c, hc⟩ := hsph _ (Representation.smoothAverage_mem_invariants ρ hρ K hK u)
  exact ⟨c, by rw [← h1, hc, map_smul, smul_eq_mul]⟩

/-- A `G`-invariant bilinear form vanishes identically if it vanishes on `(v₁₀, v₂₀)` under
spherical generation of `π₁` and spherical functional projection for `π₂`. -/
theorem bilinear_eq_zero_of_spherical_proj {G V₁ V₂ : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    {K : Subgroup G} {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂}
    {v₁₀ : V₁} {v₂₀ : V₂} (hv₁₀ : ∀ k : K, π₁ (k : G) v₁₀ = v₁₀)
    (hgen : IsSphericallyGenerated π₁ v₁₀)
    (hproj₂ : ∀ (ℓ : V₂ →ₗ[ℂ] ℂ), (∀ (k : K) (u : V₂), ℓ (π₂ (k : G) u) = ℓ u) →
      ∀ u : V₂, ∃ c : ℂ, ℓ u = c * ℓ v₂₀)
    {B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ} (hB : IsGroupInvariantBilinear π₁ π₂ B) (h0 : B v₁₀ v₂₀ = 0) :
    B = 0 := by
  ext v₁ v₂; change B v₁ v₂ = 0
  refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ hg ▸ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hu ↦ by simp [hu])
    (show v₁ ∈ Submodule.span ℂ (Set.range fun g : G ↦ π₁ g v₁₀) by rw [hgen]; trivial)
  have hinv : B (π₁ g v₁₀) v₂ = B v₁₀ (π₂ g⁻¹ v₂) := by
    have h := hB g⁻¹ (π₁ g v₁₀) v₂; rw [rep_mul_apply, inv_mul_cancel, map_one] at h; exact h.symm
  obtain ⟨c, hc⟩ := hproj₂ (B v₁₀) (fun k u ↦ by have h := hB (k : G) v₁₀ u; rwa [hv₁₀ k] at h)
    (π₂ g⁻¹ v₂)
  rw [hinv, hc, h0, mul_zero]

/-- A `(G₁ × G₂)`-theta coinvariant form vanishes identically if it vanishes on `(φ₀, v₁₀, v₂₀)`
under spherical generation of `ω` and spherical functional projections for `π₁` and `π₂`. -/
theorem thetaCoinvariant_eq_zero_of_spherical_proj {G₁ G₂ S V₁ V₂ : Type*}
    [Group G₁] [Group G₂] [AddCommMonoid S] [Module ℂ S]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    {K₁ : Subgroup G₁} {K₂ : Subgroup G₂}
    {ω : Representation ℂ (G₁ × G₂) S} {π₁ : Representation ℂ G₁ V₁} {π₂ : Representation ℂ G₂ V₂}
    {φ₀ : S} {v₁₀ : V₁} {v₂₀ : V₂}
    (hφ₀ : ∀ (k₁ : K₁) (k₂ : K₂), ω ((k₁ : G₁), (k₂ : G₂)) φ₀ = φ₀)
    (hgen : IsSphericallyGenerated ω φ₀)
    (hproj₁ : ∀ (ℓ : V₁ →ₗ[ℂ] ℂ), (∀ (k₁ : K₁) (u : V₁), ℓ (π₁ (k₁ : G₁) u) = ℓ u) →
      ∀ u : V₁, ∃ c : ℂ, ℓ u = c * ℓ v₁₀)
    (hproj₂ : ∀ (ℓ : V₂ →ₗ[ℂ] ℂ), (∀ (k₂ : K₂) (u : V₂), ℓ (π₂ (k₂ : G₂) u) = ℓ u) →
      ∀ u : V₂, ∃ c : ℂ, ℓ u = c * ℓ v₂₀)
    {T : S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ} (hT : IsThetaCoinvariantForm ω π₁ π₂ T)
    (h0 : T φ₀ v₁₀ v₂₀ = 0) : T = 0 := by
  ext φ v₁ v₂; change T φ v₁ v₂ = 0
  refine Submodule.span_induction (fun _ ⟨⟨g₁, g₂⟩, hg⟩ ↦ hg ▸ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hu ↦ by simp [hu])
    (show φ ∈ Submodule.span ℂ (Set.range fun g : G₁ × G₂ ↦ ω g φ₀) by rw [hgen]; trivial)
  have hinv : T (ω (g₁, g₂) φ₀) v₁ v₂ = T φ₀ (π₁ g₁⁻¹ v₁) (π₂ g₂⁻¹ v₂) := by
    have h := hT g₁⁻¹ g₂⁻¹ (ω (g₁, g₂) φ₀) v₁ v₂
    have hω : ω (g₁⁻¹, g₂⁻¹) (ω (g₁, g₂) φ₀) = φ₀ := by
      rw [rep_mul_apply]; change ω (g₁⁻¹ * g₁, g₂⁻¹ * g₂) φ₀ = φ₀
      rw [inv_mul_cancel, inv_mul_cancel]; change ω 1 φ₀ = φ₀; simp
    rw [hω] at h; exact h.symm
  let ℓ₁ : V₁ →ₗ[ℂ] ℂ :=
    { toFun := fun u₁ ↦ T φ₀ u₁ (π₂ g₂⁻¹ v₂), map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  obtain ⟨c₁, hc₁⟩ := hproj₁ ℓ₁ (fun k₁ u₁ ↦ by
    have h := hT (k₁ : G₁) 1 φ₀ u₁ (π₂ g₂⁻¹ v₂)
    simpa [ℓ₁, show ω ((k₁ : G₁), (1 : G₂)) φ₀ = φ₀ from hφ₀ k₁ 1] using h) (π₁ g₁⁻¹ v₁)
  obtain ⟨c₂, hc₂⟩ := hproj₂ (T φ₀ v₁₀) (fun k₂ u₂ ↦ by
    have h := hT 1 (k₂ : G₂) φ₀ v₁₀ u₂
    simpa [show ω ((1 : G₁), (k₂ : G₂)) φ₀ = φ₀ from hφ₀ 1 k₂] using h) (π₂ g₂⁻¹ v₂)
  rw [hinv]; change ℓ₁ (π₁ g₁⁻¹ v₁) = 0; rw [hc₁]; change c₁ * T φ₀ v₁₀ (π₂ g₂⁻¹ v₂) = 0
  rw [hc₂, h0, mul_zero, mul_zero]
section SingleGroupUniqueness
variable {G : Type*} [Group G] {P K : Subgroup G} {χ₁ χ₂ : P →* ℂˣ}
  (hIwa : IsIwasawaDecomposition P K) (hHecke : IsHeckePair K)
  (hUnram₁ : IsUnramifiedInducingChar P K χ₁) (hUnram₂ : IsUnramifiedInducingChar P K χ₂)
  (hgen : IsSphericallyGenerated (smoothPrincipalSeriesRep P K χ₁)
    (smoothSphericalVector hIwa hUnram₁ hHecke))
include hIwa hHecke hUnram₁ hUnram₂ hgen
/-- **Multiplicity-One Uniqueness for Unramified Bilinear Forms**: any two `G`-invariant bilinear
forms on smooth unramified principal series satisfy `B₁ f₁⁰ f₂⁰ • B₂ = B₂ f₁⁰ f₂⁰ • B₁`. -/
theorem unramified_bilinear_unique
    {B₁ B₂ : smoothPrincipalSeriesSubmodule P K χ₁ →ₗ[ℂ]
      smoothPrincipalSeriesSubmodule P K χ₂ →ₗ[ℂ] ℂ}
    (hB₁ : IsGroupInvariantBilinear (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂) B₁)
    (hB₂ : IsGroupInvariantBilinear (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂) B₂) :
    B₁ (smoothSphericalVector hIwa hUnram₁ hHecke)
        (smoothSphericalVector hIwa hUnram₂ hHecke) • B₂ =
      B₂ (smoothSphericalVector hIwa hUnram₁ hHecke)
        (smoothSphericalVector hIwa hUnram₂ hHecke) • B₁ :=
  sub_eq_zero.mp (bilinear_eq_zero_of_spherical_proj
    (smoothSphericalVector_fixed hIwa hUnram₁ hHecke) hgen
    (smoothPrincipalSeries_spherical_proj hIwa hUnram₂ hHecke)
    (fun g v₁ v₂ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB₁ g v₁ v₂, hB₂ g v₁ v₂])
    (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring))

/-- The space of `G`-invariant bilinear forms on smooth unramified principal series is
finite-dimensional of complex dimension at most `1`. -/
theorem finrank_invariantBilinearSubmodule_le_one :
    Module.Finite ℂ (invariantBilinearSubmodule (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂)) ∧
    Module.finrank ℂ (invariantBilinearSubmodule (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂)) ≤ 1 := by
  let ev : invariantBilinearSubmodule (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂) →ₗ[ℂ] ℂ :=
    { toFun := fun B ↦ B.val (smoothSphericalVector hIwa hUnram₁ hHecke)
        (smoothSphericalVector hIwa hUnram₂ hHecke)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun B₁ B₂ h ↦
    Subtype.ext (sub_eq_zero.mp (bilinear_eq_zero_of_spherical_proj
      (smoothSphericalVector_fixed hIwa hUnram₁ hHecke) hgen
      (smoothPrincipalSeries_spherical_proj hIwa hUnram₂ hHecke)
      (fun g v₁ v₂ ↦ by simp only [LinearMap.sub_apply, B₁.property g v₁ v₂, B₂.property g v₁ v₂])
      (sub_eq_zero.mpr h)))
  exact ⟨Module.Finite.of_injective ev hev,
    by simpa using LinearMap.finrank_le_finrank_of_injective hev⟩
end SingleGroupUniqueness
section DualPairUniqueness
variable {G₁ G₂ S : Type*} [Group G₁] [Group G₂] [AddCommMonoid S] [Module ℂ S]
  {P₁ K₁ : Subgroup G₁} {P₂ K₂ : Subgroup G₂} {χ₁ : P₁ →* ℂˣ} {χ₂ : P₂ →* ℂˣ}
  (hIwa₁ : IsIwasawaDecomposition P₁ K₁) (hHecke₁ : IsHeckePair K₁)
  (hUnram₁ : IsUnramifiedInducingChar P₁ K₁ χ₁)
  (hIwa₂ : IsIwasawaDecomposition P₂ K₂) (hHecke₂ : IsHeckePair K₂)
  (hUnram₂ : IsUnramifiedInducingChar P₂ K₂ χ₂)
  {ω : Representation ℂ (G₁ × G₂) S} {φ₀ : S}
  (hφ₀ : ∀ (k₁ : K₁) (k₂ : K₂), ω ((k₁ : G₁), (k₂ : G₂)) φ₀ = φ₀)
  (hgen : IsSphericallyGenerated ω φ₀)
include hIwa₁ hHecke₁ hUnram₁ hIwa₂ hHecke₂ hUnram₂ hφ₀ hgen
/-- **Multiplicity-One Uniqueness of Unramified Unitary Theta Coinvariants**:
any two `(G₁ × G₂)`-invariant theta coinvariant forms on a spherically generated module `(ω, S)`
paired with smooth unramified principal series satisfy `T₁ φ₀ f₁⁰ f₂⁰ • T₂ = T₂ φ₀ f₁⁰ f₂⁰ • T₁`. -/
theorem unramified_theta_coinvariant_unique
    {T₁ T₂ : S →ₗ[ℂ] smoothPrincipalSeriesSubmodule P₁ K₁ χ₁ →ₗ[ℂ]
      smoothPrincipalSeriesSubmodule P₂ K₂ χ₂ →ₗ[ℂ] ℂ}
    (hT₁ : IsThetaCoinvariantForm ω (smoothPrincipalSeriesRep P₁ K₁ χ₁)
      (smoothPrincipalSeriesRep P₂ K₂ χ₂) T₁)
    (hT₂ : IsThetaCoinvariantForm ω (smoothPrincipalSeriesRep P₁ K₁ χ₁)
      (smoothPrincipalSeriesRep P₂ K₂ χ₂) T₂) :
    T₁ φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁)
        (smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) • T₂ =
      T₂ φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁)
        (smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) • T₁ :=
  sub_eq_zero.mp (thetaCoinvariant_eq_zero_of_spherical_proj hφ₀ hgen
    (smoothPrincipalSeries_spherical_proj hIwa₁ hUnram₁ hHecke₁)
    (smoothPrincipalSeries_spherical_proj hIwa₂ hUnram₂ hHecke₂)
    (fun g₁ g₂ φ v₁ v₂ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hT₁ g₁ g₂ φ v₁ v₂, hT₂ g₁ g₂ φ v₁ v₂])
    (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring))

/-- The submodule of `(G₁ × G₂)`-invariant theta coinvariant forms is finite-dimensional of
complex dimension at most `1`. -/
theorem finrank_thetaCoinvariantSubmodule_le_one :
    Module.Finite ℂ (thetaCoinvariantSubmodule ω (smoothPrincipalSeriesRep P₁ K₁ χ₁)
      (smoothPrincipalSeriesRep P₂ K₂ χ₂)) ∧
    Module.finrank ℂ (thetaCoinvariantSubmodule ω (smoothPrincipalSeriesRep P₁ K₁ χ₁)
      (smoothPrincipalSeriesRep P₂ K₂ χ₂)) ≤ 1 := by
  let ev : thetaCoinvariantSubmodule ω (smoothPrincipalSeriesRep P₁ K₁ χ₁)
      (smoothPrincipalSeriesRep P₂ K₂ χ₂) →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ T.val φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁)
        (smoothSphericalVector hIwa₂ hUnram₂ hHecke₂)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun T₁ T₂ h ↦
    Subtype.ext (sub_eq_zero.mp (thetaCoinvariant_eq_zero_of_spherical_proj hφ₀ hgen
      (smoothPrincipalSeries_spherical_proj hIwa₁ hUnram₁ hHecke₁)
      (smoothPrincipalSeries_spherical_proj hIwa₂ hUnram₂ hHecke₂)
      (fun g₁ g₂ φ v₁ v₂ ↦ by
        simp only [LinearMap.sub_apply, T₁.property g₁ g₂ φ v₁ v₂, T₂.property g₁ g₂ φ v₁ v₂])
      (sub_eq_zero.mpr h)))
  exact ⟨Module.Finite.of_injective ev hev,
    by simpa using LinearMap.finrank_le_finrank_of_injective hev⟩

/-- Equivalent bilinear formulation of `unramified_theta_coinvariant_unique` on
`S × (I_{P₁}^{G₁}(χ₁)^{sm} ⊗[ℂ] I_{P₂}^{G₂}(χ₂)^{sm})`. -/
theorem unramified_theta_coinvariant_bilinear_unique
    {B₁ B₂ : S →ₗ[ℂ] (smoothPrincipalSeriesSubmodule P₁ K₁ χ₁ ⊗[ℂ]
      smoothPrincipalSeriesSubmodule P₂ K₂ χ₂) →ₗ[ℂ] ℂ}
    (hB₁ : IsGroupInvariantBilinear ω
      (Representation.tprod
        ((smoothPrincipalSeriesRep P₁ K₁ χ₁).comp (MonoidHom.fst G₁ G₂))
        ((smoothPrincipalSeriesRep P₂ K₂ χ₂).comp (MonoidHom.snd G₁ G₂))) B₁)
    (hB₂ : IsGroupInvariantBilinear ω
      (Representation.tprod
        ((smoothPrincipalSeriesRep P₁ K₁ χ₁).comp (MonoidHom.fst G₁ G₂))
        ((smoothPrincipalSeriesRep P₂ K₂ χ₂).comp (MonoidHom.snd G₁ G₂))) B₂) :
    B₁ φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁ ⊗ₜ[ℂ]
        smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) • B₂ =
      B₂ φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁ ⊗ₜ[ℂ]
        smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) • B₁ := by
  let e := thetaCoinvariantToBilinear S (smoothPrincipalSeriesSubmodule P₁ K₁ χ₁)
    (smoothPrincipalSeriesSubmodule P₂ K₂ χ₂)
  have hT₁ := (isGroupInvariantBilinear_thetaCoinvariantToBilinear_iff ω
    (smoothPrincipalSeriesRep P₁ K₁ χ₁) (smoothPrincipalSeriesRep P₂ K₂ χ₂) (e.symm B₁)).mp
    (by simpa [e] using hB₁)
  have hT₂ := (isGroupInvariantBilinear_thetaCoinvariantToBilinear_iff ω
    (smoothPrincipalSeriesRep P₁ K₁ χ₁) (smoothPrincipalSeriesRep P₂ K₂ χ₂) (e.symm B₂)).mp
    (by simpa [e] using hB₂)
  have hev : ∀ B, e.symm B φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁)
      (smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) =
      B φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁ ⊗ₜ[ℂ]
        smoothSphericalVector hIwa₂ hUnram₂ hHecke₂) := fun B ↦
    congrArg (fun M ↦ M φ₀ (smoothSphericalVector hIwa₁ hUnram₁ hHecke₁ ⊗ₜ[ℂ]
      smoothSphericalVector hIwa₂ hUnram₂ hHecke₂)) (e.apply_symm_apply B)
  simpa only [map_smul, LinearEquiv.apply_symm_apply, hev] using congrArg e
    (unramified_theta_coinvariant_unique hIwa₁ hHecke₁ hUnram₁ hIwa₂ hHecke₂ hUnram₂ hφ₀ hgen
      hT₁ hT₂)
end DualPairUniqueness
/-- **Smooth-Admissible Topological Bridge (`Representation.smoothAverage`)**:
for smooth representations `(π₁, V₁)`, `(π₂, V₂)` of topological groups `G₁, G₂` with compact open
subgroups `K₁, K₂` and one-dimensional spherical lines `Vᵢ^{Kᵢ} = ℂ • vᵢ⁰`, any two
`(G₁ × G₂)`-invariant theta coinvariant forms satisfy `T₁ φ₀ v₁⁰ v₂⁰ • T₂ = T₂ φ₀ v₁⁰ v₂⁰ • T₁`. -/
theorem smooth_unramified_theta_coinvariant_unique {G₁ G₂ S V₁ V₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [AddCommMonoid S] [Module ℂ S] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂))
    {ω : Representation ℂ (G₁ × G₂) S} {π₁ : Representation ℂ G₁ V₁}
    {π₂ : Representation ℂ G₂ V₂} (hπ₁ : π₁.IsSmooth) (hπ₂ : π₂.IsSmooth)
    {φ₀ : S} {v₁₀ : V₁} {v₂₀ : V₂}
    (hφ₀ : ∀ (k₁ : K₁) (k₂ : K₂), ω ((k₁ : G₁), (k₂ : G₂)) φ₀ = φ₀)
    (hgen : IsSphericallyGenerated ω φ₀)
    (hsph₁ : ∀ u ∈ Representation.invariants (π₁.comp K₁.toSubgroup.subtype), ∃ c : ℂ, u = c • v₁₀)
    (hsph₂ : ∀ u ∈ Representation.invariants (π₂.comp K₂.toSubgroup.subtype), ∃ c : ℂ, u = c • v₂₀)
    {T₁ T₂ : S →ₗ[ℂ] V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ}
    (hT₁ : IsThetaCoinvariantForm ω π₁ π₂ T₁) (hT₂ : IsThetaCoinvariantForm ω π₁ π₂ T₂) :
    T₁ φ₀ v₁₀ v₂₀ • T₂ = T₂ φ₀ v₁₀ v₂₀ • T₁ :=
  sub_eq_zero.mp (thetaCoinvariant_eq_zero_of_spherical_proj (K₁ := K₁.toSubgroup)
    (K₂ := K₂.toSubgroup) (fun k₁ k₂ ↦ hφ₀ ⟨k₁.1, k₁.2⟩ ⟨k₂.1, k₂.2⟩) hgen
    (fun ℓ hℓ ↦ smoothAverage_spherical_proj hπ₁ K₁ hK₁ hsph₁ ℓ fun k ↦ hℓ ⟨k.1, k.2⟩)
    (fun ℓ hℓ ↦ smoothAverage_spherical_proj hπ₂ K₂ hK₂ hsph₂ ℓ fun k ↦ hℓ ⟨k.1, k.2⟩)
    (fun g₁ g₂ φ v₁ v₂ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hT₁ g₁ g₂ φ v₁ v₂, hT₂ g₁ g₂ φ v₁ v₂])
    (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring))
end CoinvariantUniqueness
/-! ## Section 3: Local Unramified Doubling Proportionality and Split/Inert Step Constants -/
section DoublingAndStepConstants
/-- **Local Unramified Doubling Zeta-Factor Proportionality**:
every `G`-invariant doubling pairing `Z` satisfies `Z f₁ f₂ = Z f₁⁰ f₂⁰ * B_can f₁ f₂`. -/
theorem unramified_doubling_zeta_proportional {G : Type*} [Group G]
    {P K : Subgroup G} {χ₁ χ₂ : P →* ℂˣ}
    (hIwa : IsIwasawaDecomposition P K) (hHecke : IsHeckePair K)
    (hUnram₁ : IsUnramifiedInducingChar P K χ₁) (hUnram₂ : IsUnramifiedInducingChar P K χ₂)
    (hgen : IsSphericallyGenerated (smoothPrincipalSeriesRep P K χ₁)
      (smoothSphericalVector hIwa hUnram₁ hHecke))
    {B_can Z : smoothPrincipalSeriesSubmodule P K χ₁ →ₗ[ℂ]
      smoothPrincipalSeriesSubmodule P K χ₂ →ₗ[ℂ] ℂ}
    (hB : IsGroupInvariantBilinear (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂) B_can)
    (hZ : IsGroupInvariantBilinear (smoothPrincipalSeriesRep P K χ₁)
      (smoothPrincipalSeriesRep P K χ₂) Z)
    (hnorm : B_can (smoothSphericalVector hIwa hUnram₁ hHecke)
      (smoothSphericalVector hIwa hUnram₂ hHecke) = 1)
    (f₁ : smoothPrincipalSeriesSubmodule P K χ₁) (f₂ : smoothPrincipalSeriesSubmodule P K χ₂) :
    Z f₁ f₂ = Z (smoothSphericalVector hIwa hUnram₁ hHecke)
      (smoothSphericalVector hIwa hUnram₂ hHecke) * B_can f₁ f₂ := by
  have huniq := unramified_bilinear_unique hIwa hHecke hUnram₁ hUnram₂ hgen hB hZ
  rw [hnorm, one_smul] at huniq
  simpa [LinearMap.smul_apply, smul_eq_mul] using congrArg (fun M ↦ M f₁ f₂) huniq

/-- Smooth-admissible topological version of `unramified_doubling_zeta_proportional`. -/
theorem smooth_unramified_doubling_zeta_proportional {G V₁ V₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {π₁ : Representation ℂ G V₁} {π₂ : Representation ℂ G V₂} (hπ₂ : π₂.IsSmooth)
    {v₁₀ : V₁} {v₂₀ : V₂}
    (hv₁₀ : ∀ k : K, π₁ (k : G) v₁₀ = v₁₀) (hgen : IsSphericallyGenerated π₁ v₁₀)
    (hsph₂ : ∀ u ∈ Representation.invariants (π₂.comp K.toSubgroup.subtype), ∃ c : ℂ, u = c • v₂₀)
    {B_can Z : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ}
    (hB : IsGroupInvariantBilinear π₁ π₂ B_can) (hZ : IsGroupInvariantBilinear π₁ π₂ Z)
    (hnorm : B_can v₁₀ v₂₀ = 1) (f₁ : V₁) (f₂ : V₂) :
    Z f₁ f₂ = Z v₁₀ v₂₀ * B_can f₁ f₂ := by
  have hzero := bilinear_eq_zero_of_spherical_proj (K := K.toSubgroup)
    (fun k ↦ hv₁₀ ⟨k.1, k.2⟩) hgen
    (fun ℓ hℓ ↦ smoothAverage_spherical_proj hπ₂ K hK hsph₂ ℓ fun k ↦ hℓ ⟨k.1, k.2⟩)
    (B := Z - Z v₁₀ v₂₀ • B_can)
    (fun g u₁ u₂ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hZ g u₁ u₂, hB g u₁ u₂])
    (by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hnorm, mul_one,
      sub_self])
  simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] using
    congrArg (fun M : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ ↦ M f₁ f₂) hzero

/-- Multi-place pure-tensor Euler product proportionality over any finite set of places. -/
theorem unramified_doubling_tensor_proportional {ι : Type*} (S : Finset ι)
    {V₁ V₂ : ι → Type*} (B_can Z : ∀ v, V₁ v → V₂ v → ℂ) (c : ι → ℂ)
    (hprop : ∀ v ∈ S, ∀ (u : V₁ v) (w : V₂ v), Z v u w = c v * B_can v u w)
    (u : ∀ v, V₁ v) (w : ∀ v, V₂ v) :
    (∏ v ∈ S, Z v (u v) (w v)) = (∏ v ∈ S, c v) * ∏ v ∈ S, B_can v (u v) (w v) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v hv ↦ hprop v hv (u v) (w v)
section LocalUnitaryFactors
variable {O F O_E E : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]
/-- Local unramified base-change doubling `L`-factor numerator (`quadSign = 1` split with `(α, β)`
over `q`; `quadSign = -1` inert with `α` over `q²`). -/
@[expose] def unitaryDoublingEulerNum (U : UnitarySiegel.UnramifiedQuadEtale O F O_E E)
    (n : ℕ) (α β : Fin n → ℂ) (s : ℂ) : ℂ :=
  if U.quadSign = 1 then
    ∏ i : Fin n, ((1 - α i * (U.resCard : ℂ) ^ (-(s + (1 / 2 : ℂ)))) *
      (1 - β i * (U.resCard : ℂ) ^ (-(s + (1 / 2 : ℂ)))))⁻¹
  else ∏ i : Fin n, (1 - α i * (U.resCard : ℂ) ^ (-(2 * s + 1)))⁻¹

/-- Local unramified doubling zeta factor `L_v(s + 1/2, BC(π_v)) / b_{n,v}(s, χ)`. -/
@[expose] def unitaryDoublingZetaFactor (U : UnitarySiegel.UnramifiedQuadEtale O F O_E E)
    (n : ℕ) (α β : Fin n → ℂ) (s χ : ℂ) : ℂ :=
  unitaryDoublingEulerNum U n α β s *
    UnitarySiegel.siegelEulerFactorS U n (s + (n : ℂ) / 2) χ

/-- Local unramified Siegel--Weil / Rallis one-plane step constant
`siegelEulerFactorS U n (s + 1) χ / siegelEulerFactorS U n s χ`. -/
@[expose] def unitarySiegelStepConst (U : UnitarySiegel.UnramifiedQuadEtale O F O_E E)
    (n : ℕ) (s χ : ℂ) : ℂ :=
  UnitarySiegel.siegelEulerFactorS U n (s + 1) χ /
    UnitarySiegel.siegelEulerFactorS U n s χ

/-- **Unimodular Local Siegel-Series Step Recursion**: shifting `s ↦ s + 1` multiplies
`localSiegelSeriesS ψ B s χ` by `unitarySiegelStepConst U n s χ`. -/
theorem localSiegelSeriesS_unimodular_step {U : UnitarySiegel.UnramifiedQuadEtale O F O_E E}
    (ψ : UnitarySiegel.UnramifiedAddChar U) {n : ℕ} {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hunit : IsUnit B.det) {s χ : ℂ} (hχ : ‖χ‖ ≤ 1)
    (hs : (n : ℝ) - 1 < 2 * s.re) :
    UnitarySiegel.localSiegelSeriesS ψ (B.map (algebraMap O_E E)) (s + 1) χ =
      unitarySiegelStepConst U n s χ *
        UnitarySiegel.localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ := by
  rw [UnitarySiegel.localSiegelSeriesS_unimodular ψ hB hunit (s + 1) χ,
    UnitarySiegel.localSiegelSeriesS_unimodular ψ hB hunit s χ]
  exact (div_mul_cancel₀ _ (UnitarySiegel.siegelEulerFactorS_ne_zero_of_re_gt U hχ hs)).symm
variable (U : UnitarySiegel.UnramifiedQuadEtale O F O_E E)
private lemma quadSign_sq_eq_one : (U.quadSign : ℂ) ^ 2 = 1 := by
  rcases U.quadSign_eq with h | h <;> simp [h]

private lemma norm_quadSign : ‖(U.quadSign : ℂ)‖ = 1 := by
  rcases U.quadSign_eq with h | h <;> simp [h]

private lemma one_lt_resCard_real : (1 : ℝ) < (U.resCard : ℝ) := by
  have h2 : (2 : ℝ) ≤ (U.resCard : ℝ) := by exact_mod_cast U.two_le_resCard
  linarith

private lemma norm_resCard_cpow (z : ℂ) : ‖(U.resCard : ℂ) ^ z‖ = (U.resCard : ℝ) ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast U.resCard_pos) z

private lemma norm_one_sub_euler {z χ : ℂ} (hχ : ‖χ‖ ≤ 1) (k : ℕ) :
    1 - (U.resCard : ℝ) ^ z.re ≤ ‖1 - (U.quadSign : ℂ) ^ k * χ * (U.resCard : ℂ) ^ z‖ ∧
    ‖1 - (U.quadSign : ℂ) ^ k * χ * (U.resCard : ℂ) ^ z‖ ≤ 1 + (U.resCard : ℝ) ^ z.re := by
  let w : ℂ := (U.quadSign : ℂ) ^ k * χ * (U.resCard : ℂ) ^ z
  have hz : ‖w‖ ≤ (U.resCard : ℝ) ^ z.re := by
    rw [norm_mul, norm_mul, norm_pow, norm_quadSign U, one_pow, one_mul, norm_resCard_cpow U]
    simpa using mul_le_mul_of_nonneg_right hχ (Real.rpow_nonneg (by positivity) z.re)
  exact ⟨by have h := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at h; linarith,
    by have h := norm_sub_le (1 : ℂ) w; rw [norm_one] at h; linarith⟩

private lemma one_sub_mul_cpow_ne_zero {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : z.re < 0) :
    1 - a * (U.resCard : ℂ) ^ z ≠ 0 := by
  have hlt : ‖a * (U.resCard : ℂ) ^ z‖ < 1 := by
    rw [norm_mul, norm_resCard_cpow U]
    exact lt_of_le_of_lt
      (by simpa using mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by positivity) z.re))
      (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_resCard_real U) hz)
  intro heq; have h1 := (sub_eq_zero.mp heq).symm; rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Exact rank-`1` evaluation of `unitarySiegelStepConst`. -/
theorem unitarySiegelStepConst_rank_one (s χ : ℂ) :
    unitarySiegelStepConst U 1 s χ =
      (1 - χ * (U.resCard : ℂ) ^ (-2 * (s + 1))) /
        (1 - χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  unfold unitarySiegelStepConst
  rw [UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, UnitarySiegel.siegelEulerFactorS_eq_prod_cpow]
  simp only [Finset.prod_range_one, pow_zero, one_mul, Nat.cast_zero, zero_sub]
  rw [show -(2 * (s + 1)) = -2 * (s + 1) by ring, show -(2 * s) = -2 * s by ring]

/-- **Closed Telescoping Identity for `unitarySiegelStepConst`**: for `n ≥ 2`, `‖χ‖ ≤ 1`, and
`n - 1 < 2 * s.re`, the middle `n - 2` factors cancel via `quadSign ^ 2 = 1`. -/
theorem unitarySiegelStepConst_telescope {n : ℕ} (hn : 2 ≤ n) {s χ : ℂ} (hχ : ‖χ‖ ≤ 1)
    (hs : (n : ℝ) - 1 < 2 * s.re) :
    unitarySiegelStepConst U n s χ =
      ((1 - χ * (U.resCard : ℂ) ^ (-2 * s - 2)) *
       (1 - (U.quadSign : ℂ) * χ * (U.resCard : ℂ) ^ (-2 * s - 1))) /
      ((1 - (U.quadSign : ℂ) ^ (n - 2) * χ * (U.resCard : ℂ) ^ (((n - 2 : ℕ) : ℂ) - 2 * s)) *
       (1 - (U.quadSign : ℂ) ^ (n - 1) * χ * (U.resCard : ℂ) ^ (((n - 1 : ℕ) : ℂ) - 2 * s))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  unfold unitarySiegelStepConst
  rw [UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, UnitarySiegel.siegelEulerFactorS_eq_prod_cpow]
  let f : ℕ → ℂ := fun j ↦ 1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * s)
  have hden : (∏ j ∈ Finset.range (m + 2), f j) = (∏ j ∈ Finset.range m, f j) * (f m * f (m + 1)) :=
    by rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
  have hnum : (∏ j ∈ Finset.range (m + 2),
      (1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * (s + 1)))) =
      ((1 - χ * (U.resCard : ℂ) ^ (-2 * s - 2)) *
       (1 - (U.quadSign : ℂ) * χ * (U.resCard : ℂ) ^ (-2 * s - 1))) *
      (∏ j ∈ Finset.range m, f j) := by
    have hshift := Finset.prod_range_add
      (fun j ↦ 1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * (s + 1))) 2 m
    rw [add_comm 2 m] at hshift; rw [hshift]; congr 1
    · rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, Nat.cast_one]
      rw [show (0 : ℂ) - 2 * (s + 1) = -2 * s - 2 by ring,
        show (1 : ℂ) - 2 * (s + 1) = -2 * s - 1 by ring]
    · exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [f, pow_add, quadSign_sq_eq_one U, one_mul,
          show ((2 + j : ℕ) : ℂ) - 2 * (s + 1) = (j : ℂ) - 2 * s by push_cast; ring]
  have hmid : (∏ j ∈ Finset.range m, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    one_sub_mul_cpow_ne_zero U
      (by rw [norm_mul, norm_pow, norm_quadSign U, one_pow, one_mul]; exact hχ)
      (by have : (j : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (show j ≤ m + 1 by
            have := Finset.mem_range.mp hj; omega)
          have : (m + 1 : ℝ) < 2 * s.re := by push_cast at hs; linarith
          simp; linarith)
  change (∏ j ∈ Finset.range (m + 2),
      (1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * (s + 1)))) /
      (∏ j ∈ Finset.range (m + 2), f j) = _
  rw [hnum, hden, mul_comm (∏ j ∈ Finset.range m, f j), mul_div_mul_right _ _ hmid]
  simp only [f, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]

/-- **Explicit Non-Vanishing of `unitarySiegelStepConst`** across split and inert places. -/
theorem unitarySiegelStepConst_ne_zero {n : ℕ} {s χ : ℂ} (hχ : ‖χ‖ ≤ 1)
    (hs : (n : ℝ) - 1 < 2 * s.re) : unitarySiegelStepConst U n s χ ≠ 0 :=
  div_ne_zero (UnitarySiegel.siegelEulerFactorS_ne_zero_of_re_gt U hχ (s := s + 1)
    (by simp only [Complex.add_re, Complex.one_re]; linarith))
    (UnitarySiegel.siegelEulerFactorS_ne_zero_of_re_gt U hχ hs)

/-- **Quantitative Two-Sided Norm Bounds on `unitarySiegelStepConst`** for `n ≥ 2`. -/
theorem unitarySiegelStepConst_norm_bounds {n : ℕ} (hn : 2 ≤ n) {s χ : ℂ} (hχ : ‖χ‖ ≤ 1)
    (hs : (n : ℝ) - 1 < 2 * s.re) :
    let q : ℝ := (U.resCard : ℝ); let σ : ℝ := s.re
    0 < (1 - q ^ (-2 * σ - 2)) * (1 - q ^ (-2 * σ - 1)) /
          ((1 + q ^ ((n : ℝ) - 2 - 2 * σ)) * (1 + q ^ ((n : ℝ) - 1 - 2 * σ))) ∧
    (1 - q ^ (-2 * σ - 2)) * (1 - q ^ (-2 * σ - 1)) /
        ((1 + q ^ ((n : ℝ) - 2 - 2 * σ)) * (1 + q ^ ((n : ℝ) - 1 - 2 * σ))) ≤
      ‖unitarySiegelStepConst U n s χ‖ ∧
    ‖unitarySiegelStepConst U n s χ‖ ≤
      (1 + q ^ (-2 * σ - 2)) * (1 + q ^ (-2 * σ - 1)) /
        ((1 - q ^ ((n : ℝ) - 2 - 2 * σ)) * (1 - q ^ ((n : ℝ) - 1 - 2 * σ))) := by
  intro q σ
  have hq : (1 : ℝ) < q := one_lt_resCard_real U; have hqpos : 0 < q := zero_lt_one.trans hq
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : ∀ r : ℝ, r < 0 → 0 < 1 - q ^ r := fun r hr ↦
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq hr)
  have hp1 := hp _ (show -2 * σ - 2 < 0 by linarith)
  have hp2 := hp _ (show -2 * σ - 1 < 0 by linarith)
  have hp3 := hp _ (show (n : ℝ) - 2 - 2 * σ < 0 by linarith)
  have hp4 := hp _ (show (n : ℝ) - 1 - 2 * σ < 0 by linarith)
  obtain ⟨h1L, h1U⟩ := norm_one_sub_euler U (z := -2 * s - 2) hχ 0
  obtain ⟨h2L, h2U⟩ := norm_one_sub_euler U (z := -2 * s - 1) hχ 1
  obtain ⟨h3L, h3U⟩ := norm_one_sub_euler U (z := ((n - 2 : ℕ) : ℂ) - 2 * s) hχ (n - 2)
  obtain ⟨h4L, h4U⟩ := norm_one_sub_euler U (z := ((n - 1 : ℕ) : ℂ) - 2 * s) hχ (n - 1)
  simp only [pow_zero, one_mul, pow_one, show (-2 * s - 2).re = -2 * σ - 2 by simp [σ],
    show (-2 * s - 1).re = -2 * σ - 1 by simp [σ],
    show (((n - 2 : ℕ) : ℂ) - 2 * s).re = (n : ℝ) - 2 - 2 * σ by simp [σ, Nat.cast_sub hn],
    show (((n - 1 : ℕ) : ℂ) - 2 * s).re = (n : ℝ) - 1 - 2 * σ by
      simp [σ, Nat.cast_sub (show 1 ≤ n by omega)]] at h1L h1U h2L h2U h3L h3U h4L h4U
  rw [unitarySiegelStepConst_telescope U hn hχ hs, norm_div, norm_mul, norm_mul]
  exact ⟨by positivity,
    div_le_div₀ (by positivity) (mul_le_mul h1L h2L hp2.le (by linarith))
      (mul_pos (by linarith) (by linarith)) (mul_le_mul h3U h4U (by linarith) (by positivity)),
    div_le_div₀ (by positivity) (mul_le_mul h1U h2U (norm_nonneg _) (by positivity))
      (mul_pos hp3 hp4) (mul_le_mul h3L h4L hp4.le (by linarith))⟩

/-- **Explicit Non-Vanishing of `unitaryDoublingZetaFactor`** across split and inert places. -/
theorem unitaryDoublingZetaFactor_ne_zero {n : ℕ} {α β : Fin n → ℂ} {s χ : ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) (hβ : ∀ i : Fin n, ‖β i‖ ≤ 1)
    (hχ : ‖χ‖ ≤ 1) (hs : -(1 / 2 : ℝ) < s.re) :
    unitaryDoublingZetaFactor U n α β s χ ≠ 0 := by
  unfold unitaryDoublingZetaFactor
  have hE := UnitarySiegel.siegelEulerFactorS_ne_zero_of_re_gt U (n := n) hχ
    (s := s + (n : ℂ) / 2) (by simp [Complex.div_ofNat_re]; linarith)
  have hL : unitaryDoublingEulerNum U n α β s ≠ 0 := by
    unfold unitaryDoublingEulerNum; split_ifs
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (mul_ne_zero
        (one_sub_mul_cpow_ne_zero U (hα i) (by simp; linarith))
        (one_sub_mul_cpow_ne_zero U (hβ i) (by simp; linarith)))
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        inv_ne_zero (one_sub_mul_cpow_ne_zero U (hα i) (by simp; linarith))
  exact mul_ne_zero hL hE

private lemma nc {a : ℕ} {z : ℂ} (k : ℤ) (h : z = (k : ℂ) := by norm_num) :
    (a : ℂ) ^ z = (a : ℂ) ^ k := by rw [h, Complex.cpow_intCast]

private lemma padic_ground_evals :
    UnitarySiegel.siegelEulerFactorS U 1 0 1 = 0 ∧
    (U.resCard = 3 → unitarySiegelStepConst U 1 2 1 = (91 : ℂ) / 90) ∧
    (U.resCard = 3 → UnitarySiegel.siegelEulerFactorS U 2 2 1 =
      (80 / 81 : ℂ) * (1 - (U.quadSign : ℂ) / 27)) ∧
    (U.resCard = 5 → U.quadSign = 1 → unitarySiegelStepConst U 2 2 1 = (16401 : ℂ) / 16250) ∧
    (U.resCard = 3 → U.quadSign = 1 →
      unitaryDoublingZetaFactor U 1 ![1] ![1] (3 / 2) 1 = (5 : ℂ) / 4) ∧
    (U.resCard = 3 → U.quadSign = -1 → unitaryDoublingZetaFactor U 1 ![1] ![1] (3 / 2) 1 = 1) ∧
    (U.resCard = 3 → U.quadSign = 1 →
      unitaryDoublingEulerNum U 1 ![-1] ![-1] (-(1 / 2)) = (1 / 4 : ℂ) ∧
      unitaryDoublingZetaFactor U 1 ![-1] ![-1] (-(1 / 2)) 1 = 0) :=
  ⟨by rw [UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, Finset.prod_range_one]; simp,
   fun hq ↦ by rw [unitarySiegelStepConst_rank_one, hq, nc (-6), nc (-4)]; norm_num,
   fun hq ↦ by rw [UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, Finset.prod_range_succ,
     Finset.prod_range_one, hq, nc (-4), nc (-3)]; norm_num; ring,
   fun hq hs ↦ by rw [unitarySiegelStepConst_telescope U le_rfl (by simp) (by norm_num), hq, hs,
     nc (-6), nc (-5), nc (-4), nc (-3)]; norm_num,
   fun hq hs ↦ by
     simp only [unitaryDoublingZetaFactor, unitaryDoublingEulerNum,
       UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, Finset.prod_range_one, Fin.prod_univ_one, hq,
       hs, pow_zero, one_mul, Nat.cast_zero, zero_sub, Nat.cast_one, Matrix.cons_val_zero,
       ↓reduceIte]; rw [nc (-2), nc (-4)]; norm_num,
   fun hq hs ↦ by
     simp only [unitaryDoublingZetaFactor, unitaryDoublingEulerNum,
       UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, Finset.prod_range_one, Fin.prod_univ_one, hq,
       hs, pow_zero, one_mul, Nat.cast_zero, zero_sub, Nat.cast_one, show (-1 : ℤ) ≠ 1 by decide,
       ↓reduceIte]; rw [nc (-4), nc (-4)]; norm_num,
   fun hq hs ↦
     have hnum : unitaryDoublingEulerNum U 1 ![-1] ![-1] (-(1 / 2)) = (1 / 4 : ℂ) := by
       simp only [unitaryDoublingEulerNum, Fin.prod_univ_one, hq, hs, Matrix.cons_val_zero,
         ↓reduceIte]; rw [nc 0]; norm_num
     ⟨hnum, by simp only [unitaryDoublingZetaFactor, hnum, Nat.cast_one, neg_add_cancel,
       UnitarySiegel.siegelEulerFactorS_eq_prod_cpow, Finset.prod_range_one]; simp⟩⟩
end LocalUnitaryFactors
end DoublingAndStepConstants
/-! ## Section 4: Closed `0`-Binder Ground Realizations and Drop-One Sharpness -/
section GroundRealizationsAndSharpness
private abbrev S3 : Type := Equiv.Perm (Fin 3)

private def s3C : S3 := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

private def s3T : S3 := Equiv.swap (0 : Fin 3) 1

private def s3P : Subgroup S3 := Subgroup.closure {s3C}

private def s3K : Subgroup S3 := Subgroup.closure {s3T}

private def smEval {G : Type*} [Group G] {P K : Subgroup G} {χ : P →* ℂˣ} (g : G) :
    smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ] ℂ where
  toFun f := f.val g; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def rankOneBilin {V : Type*} [AddCommGroup V] [Module ℂ V] (ℓ₁ ℓ₂ : V →ₗ[ℂ] ℂ) :
    V →ₗ[ℂ] V →ₗ[ℂ] ℂ where
  toFun x := (ℓ₁ x) • ℓ₂
  map_add' x y := by rw [map_add, add_smul]
  map_smul' c x := by rw [map_smul, smul_assoc]; rfl

private lemma finrank_eq_one_of_eval {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (ev : M →ₗ[ℂ] ℂ) (x₀ : M) (hx₀ : ev x₀ = 1) (huniq : ∀ x : M, x = ev x • x₀) :
    Module.finrank ℂ M = 1 := by
  let e : M ≃ₗ[ℂ] ℂ :=
    { toFun := ev, map_add' := ev.map_add, map_smul' := ev.map_smul, invFun := fun c ↦ c • x₀
      left_inv := fun x ↦ (huniq x).symm, right_inv := fun c ↦ by simp [hx₀] }
  rw [e.finrank_eq, Module.finrank_self]

private lemma s3_cases : ∀ σ : S3,
    σ = 1 ∨ σ = s3C ∨ σ = s3C ^ 2 ∨ σ = s3T ∨ σ = s3C * s3T ∨ σ = s3C ^ 2 * s3T := by decide

private lemma mem_s3P_iff (σ : S3) : σ ∈ s3P ↔ σ = 1 ∨ σ = s3C ∨ σ = s3C ^ 2 :=
  ⟨fun h ↦ Subgroup.closure_induction (fun _ hx ↦ Or.inr (Or.inl hx)) (Or.inl rfl)
      (fun _ _ _ _ hx hy ↦ by rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        decide) (fun _ _ hx ↦ by rcases hx with rfl | rfl | rfl <;> decide) h,
   fun h ↦ by
     have hc : s3C ∈ s3P := Subgroup.subset_closure rfl
     rcases h with rfl | rfl | rfl; exacts [one_mem _, hc, pow_mem hc 2]⟩

private lemma mem_s3K_iff (σ : S3) : σ ∈ s3K ↔ σ = 1 ∨ σ = s3T :=
  ⟨fun h ↦ Subgroup.closure_induction (fun _ hx ↦ Or.inr hx) (Or.inl rfl)
      (fun _ _ _ _ hx hy ↦ by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide)
      (fun _ _ hx ↦ by rcases hx with rfl | rfl <;> decide) h,
   fun h ↦ by rcases h with rfl | rfl; exacts [one_mem _, Subgroup.subset_closure rfl]⟩

private lemma s3_isIwasawa : IsIwasawaDecomposition s3P s3K := fun σ ↦ by
  have hc : s3C ∈ s3P := Subgroup.subset_closure rfl
  have ht : s3T ∈ s3K := Subgroup.subset_closure rfl
  rcases s3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨1, one_mem _, 1, one_mem _, by simp⟩, ⟨s3C, hc, 1, one_mem _, by simp⟩,
    ⟨s3C ^ 2, pow_mem hc 2, 1, one_mem _, by simp⟩, ⟨1, one_mem _, s3T, ht, by simp⟩,
    ⟨s3C, hc, s3T, ht, rfl⟩, ⟨s3C ^ 2, pow_mem hc 2, s3T, ht, rfl⟩]

private def z3Val : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private def z3 : ℂˣ :=
  Units.mk0 z3Val (fun h ↦ by have := congrArg Complex.re h; norm_num [z3Val] at this)

private lemma z3_cube : z3 ^ 3 = 1 := by
  apply Units.ext; change z3Val ^ 3 = 1; apply Complex.ext <;>
    (simp only [z3Val, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]; ring_nf
     try rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring]
     rw [Real.sq_sqrt (by norm_num)]; ring)

private lemma z3_sq_eq_inv : z3 ^ 2 = z3⁻¹ :=
  mul_left_cancel (a := z3) (by rw [mul_inv_cancel, ← pow_succ', z3_cube])

private lemma z3_ne_inv : (z3 : ℂ) ≠ (z3⁻¹ : ℂ) := fun heq ↦ by
  have him := congrArg Complex.im (show z3Val = z3Val ^ 2 by
    have : (z3 : ℂ) = (z3 ^ 2 : ℂˣ) := by rw [z3_sq_eq_inv]; exact heq
    simpa [z3] using this)
  simp only [z3Val, pow_two, Complex.mul_im] at him
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

private def s3Char : s3P →* ℂˣ where
  toFun x := if x.val = 1 then 1 else if x.val = s3C then z3 else z3 ^ 2
  map_one' := by simp
  map_mul' x y := by
    have ⟨h1, h2, h12, h3, h4, h5, h6⟩ : s3C ≠ 1 ∧ s3C ^ 2 ≠ 1 ∧ s3C ^ 2 ≠ s3C ∧
        s3C * s3C ^ 2 = 1 ∧ s3C ^ 2 * s3C = 1 ∧ s3C ^ 2 * s3C ^ 2 = s3C ∧
        s3C * s3C = s3C ^ 2 := by decide
    have hz0 : z3 * z3 = z3 ^ 2 := (pow_two z3).symm
    have hz1 : z3 * z3 ^ 2 = 1 := by rw [← pow_succ', z3_cube]
    have hz2 : z3 ^ 2 * z3 = 1 := by rw [← pow_succ, z3_cube]
    have hz3 : z3 ^ 2 * z3 ^ 2 = z3 := by
      rw [show z3 ^ 2 * z3 ^ 2 = z3 ^ 3 * z3 by group, z3_cube, one_mul]
    rcases (mem_s3P_iff x.val).mp x.2 with hx | hx | hx <;>
      rcases (mem_s3P_iff y.val).mp y.2 with hy | hy | hy <;>
      simp [Subgroup.coe_mul, hx, hy, h1, h2, h12, h3, h4, h5, h6, hz0, hz1, hz2, hz3]

private lemma s3Char_c : (s3Char ⟨s3C, Subgroup.subset_closure rfl⟩ : ℂ) = (z3 : ℂ) := by
  have h : s3C ≠ 1 := by decide
  change ((if s3C = 1 then (1 : ℂˣ) else if s3C = s3C then z3 else z3 ^ 2 : ℂˣ) : ℂ) = _; simp [h]

private lemma s3Char_c2 :
    (s3Char ⟨s3C ^ 2, pow_mem (Subgroup.subset_closure rfl) 2⟩ : ℂ) = (z3⁻¹ : ℂ) := by
  have ⟨h1, h2⟩ : s3C ^ 2 ≠ 1 ∧ s3C ^ 2 ≠ s3C := by decide
  change ((if s3C ^ 2 = 1 then (1 : ℂˣ) else if s3C ^ 2 = s3C then z3 else z3 ^ 2 : ℂˣ) : ℂ) = _
  simp [h1, h2, z3_sq_eq_inv]

private lemma s3_pk_eq_one {σ : S3} (hp : σ ∈ s3P) (hk : σ ∈ s3K) : σ = 1 := by
  rcases (mem_s3P_iff σ).mp hp with h | h | h <;> rcases (mem_s3K_iff σ).mp hk with h' | h' <;>
    first | exact h | exact h' | (rw [h] at h'; exact absurd h' (by decide))

private lemma s3Char_isUnram : IsUnramifiedInducingChar s3P s3K s3Char := fun x hxK ↦ by
  simp only [s3Char, MonoidHom.coe_mk, OneHom.coe_mk, s3_pk_eq_one x.2 hxK, ↓reduceIte]

private lemma s3_smoothSpherical_and_finrank :
    IsSphericallyGenerated (smoothPrincipalSeriesRep s3P s3K s3Char)
      (smoothSphericalVector s3_isIwasawa s3Char_isUnram (isHeckePair_of_finite s3K)) ∧
    Module.finrank ℂ (smoothPrincipalSeriesSubmodule s3P s3K s3Char) = 2 := by
  let hHecke := isHeckePair_of_finite s3K; let π := smoothPrincipalSeriesRep s3P s3K s3Char
  let f₀ := smoothSphericalVector s3_isIwasawa s3Char_isUnram hHecke
  have hne : (z3⁻¹ : ℂ) - (z3 : ℂ) ≠ 0 := sub_ne_zero.mpr z3_ne_inv.symm
  have hm := smoothSphericalVector_mul_eq s3_isIwasawa s3Char_isUnram hHecke
  have hf₀_1 : f₀.val 1 = 1 := sphericalVector_one s3_isIwasawa s3Char_isUnram
  have hf₀_t : f₀.val s3T = 1 := by simpa [f₀] using hm 1 ⟨s3T, Subgroup.subset_closure rfl⟩
  have hf₀_c : f₀.val s3C = (z3 : ℂ) := by
    simpa [f₀, s3Char_c] using hm ⟨s3C, Subgroup.subset_closure rfl⟩ 1
  have hf₀_tc : f₀.val (s3T * s3C) = (z3⁻¹ : ℂ) := by
    rw [show s3T * s3C = s3C ^ 2 * s3T by decide]
    simpa [f₀, s3Char_c2] using hm ⟨s3C ^ 2, pow_mem (Subgroup.subset_closure rfl) 2⟩
      ⟨s3T, Subgroup.subset_closure rfl⟩
  let inv : (Fin 2 → ℂ) → smoothPrincipalSeriesSubmodule s3P s3K s3Char := fun v ↦
    ((v 0 * (z3⁻¹ : ℂ) - v 1 * (z3 : ℂ)) / ((z3⁻¹ : ℂ) - (z3 : ℂ))) • f₀ +
    ((v 1 - v 0) / ((z3⁻¹ : ℂ) - (z3 : ℂ))) • π s3C f₀
  have hinv_1 : ∀ v : Fin 2 → ℂ, (inv v).val 1 = v 0 := fun v ↦ by
    change _ * f₀.val 1 + _ * f₀.val (1 * s3C) = v 0; rw [one_mul, hf₀_1, hf₀_c, mul_one]
    rw [div_mul_eq_mul_div, ← add_div, show (v 0 * (z3⁻¹ : ℂ) - v 1 * (z3 : ℂ)) +
      (v 1 - v 0) * (z3 : ℂ) = v 0 * ((z3⁻¹ : ℂ) - (z3 : ℂ)) by ring, mul_div_cancel_right₀ _ hne]
  have hinv_t : ∀ v : Fin 2 → ℂ, (inv v).val s3T = v 1 := fun v ↦ by
    change _ * f₀.val s3T + _ * f₀.val (s3T * s3C) = v 1; rw [hf₀_t, hf₀_tc, mul_one]
    rw [div_mul_eq_mul_div, ← add_div, show (v 0 * (z3⁻¹ : ℂ) - v 1 * (z3 : ℂ)) +
      (v 1 - v 0) * (z3⁻¹ : ℂ) = v 1 * ((z3⁻¹ : ℂ) - (z3 : ℂ)) by ring, mul_div_cancel_right₀ _ hne]
  have hleft : ∀ f : smoothPrincipalSeriesSubmodule s3P s3K s3Char,
      inv ![f.val 1, f.val s3T] = f := fun f ↦ by
    apply Subtype.ext; funext σ; obtain ⟨p, hp, k, hk, rfl⟩ := s3_isIwasawa σ
    rw [(inv ![f.val 1, f.val s3T]).property.1 ⟨p, hp⟩ k, f.property.1 ⟨p, hp⟩ k]; congr 1
    rcases (mem_s3K_iff k).mp hk with rfl | rfl
    exacts [hinv_1 ![f.val 1, f.val s3T], hinv_t ![f.val 1, f.val s3T]]
  let e : smoothPrincipalSeriesSubmodule s3P s3K s3Char ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f ↦ ![f.val 1, f.val s3T]
      map_add' := fun _ _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      map_smul' := fun _ _ ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      invFun := inv, left_inv := hleft
      right_inv := fun v ↦ funext (Fin.forall_fin_two.mpr ⟨hinv_1 v, hinv_t v⟩) }
  refine ⟨by
    rw [IsSphericallyGenerated, eq_top_iff]; intro f _; rw [← hleft f]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [f₀]⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s3C, rfl⟩)),
    by rw [e.finrank_eq, Module.finrank_fin_fun]⟩

private def s3Bilinear :
    smoothPrincipalSeriesSubmodule s3P s3K s3Char →ₗ[ℂ]
      smoothPrincipalSeriesSubmodule s3P s3K s3Char →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (rankOneBilin (smEval 1) (smEval s3T) + rankOneBilin (smEval s3T) (smEval 1))

private lemma s3Bilinear_invariant :
    IsGroupInvariantBilinear (smoothPrincipalSeriesRep s3P s3K s3Char)
      (smoothPrincipalSeriesRep s3P s3K s3Char) s3Bilinear := by
  let π := smoothPrincipalSeriesRep s3P s3K s3Char
  have hc : s3C ∈ s3P := Subgroup.subset_closure rfl
  have hzprod : (z3 : ℂ) * (z3⁻¹ : ℂ) = 1 := by simp
  have hC : ∀ f₁ f₂, s3Bilinear (π s3C f₁) (π s3C f₂) = s3Bilinear f₁ f₂ := fun f₁ f₂ ↦ by
    have h1 : ∀ f : smoothPrincipalSeriesSubmodule s3P s3K s3Char,
        f.val (1 * s3C) = (z3 : ℂ) * f.val 1 := fun f ↦ by
      rw [one_mul]; simpa [s3Char_c] using f.property.1 ⟨s3C, hc⟩ 1
    have h2 : ∀ f : smoothPrincipalSeriesSubmodule s3P s3K s3Char,
        f.val (s3T * s3C) = (z3⁻¹ : ℂ) * f.val s3T := fun f ↦ by
      rw [show s3T * s3C = s3C ^ 2 * s3T by decide]
      simpa [s3Char_c2] using f.property.1 ⟨s3C ^ 2, pow_mem hc 2⟩ s3T
    change (1 / 2 : ℂ) * (f₁.val (1 * s3C) * f₂.val (s3T * s3C) +
      f₁.val (s3T * s3C) * f₂.val (1 * s3C)) =
      (1 / 2 : ℂ) * (f₁.val 1 * f₂.val s3T + f₁.val s3T * f₂.val 1)
    rw [h1 f₁, h1 f₂, h2 f₁, h2 f₂]
    linear_combination (1 / 2 : ℂ) * (f₁.val 1 * f₂.val s3T + f₁.val s3T * f₂.val 1) * hzprod
  have hT : ∀ f₁ f₂, s3Bilinear (π s3T f₁) (π s3T f₂) = s3Bilinear f₁ f₂ := fun f₁ f₂ ↦ by
    change (1 / 2 : ℂ) * (f₁.val (1 * s3T) * f₂.val (s3T * s3T) +
      f₁.val (s3T * s3T) * f₂.val (1 * s3T)) =
      (1 / 2 : ℂ) * (f₁.val 1 * f₂.val s3T + f₁.val s3T * f₂.val 1)
    rw [one_mul, show s3T * s3T = 1 by decide]; ring
  have hmul : ∀ {g₁ g₂}, (∀ v₁ v₂, s3Bilinear (π g₁ v₁) (π g₁ v₂) = s3Bilinear v₁ v₂) →
      (∀ v₁ v₂, s3Bilinear (π g₂ v₁) (π g₂ v₂) = s3Bilinear v₁ v₂) →
      ∀ v₁ v₂, s3Bilinear (π (g₁ * g₂) v₁) (π (g₁ * g₂) v₂) = s3Bilinear v₁ v₂ :=
    fun h₁ h₂ v₁ v₂ ↦ by rw [← rep_mul_apply, ← rep_mul_apply, h₁, h₂]
  have hC2 := (pow_two s3C).symm ▸ hmul hC hC
  intro σ v₁ v₂; rcases s3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [by simp, hC v₁ v₂, hC2 v₁ v₂, hT v₁ v₂, hmul hC hT v₁ v₂, hmul hC2 hT v₁ v₂]

/-- **Closed `0`-Binder Non-Abelian Finite Iwasawa--Hecke Ground Realization**:
on `S₃ = Equiv.Perm (Fin 3)` with `P = ⟨(0 1 2)⟩` and `K = ⟨(0 1)⟩`, exhibits a nontrivial
unramified character `χ : P →* ℂˣ` realizing exact `finrank = 1` for spherical vectors, invariant
bilinear forms, and theta coinvariants on `S = π ⊗ π`. -/
theorem finiteIwasawa_ground_realization :
    let G := Equiv.Perm (Fin 3)
    let P : Subgroup G := Subgroup.closure {Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2}
    let K : Subgroup G := Subgroup.closure {Equiv.swap (0 : Fin 3) 1}
    IsIwasawaDecomposition P K ∧ IsHeckePair K ∧ P ⊓ K = ⊥ ∧
    ∃ (χ : P →* ℂˣ) (hUnram : IsUnramifiedInducingChar P K χ)
      (hIwa : IsIwasawaDecomposition P K) (hHecke : IsHeckePair K),
      let π := smoothPrincipalSeriesRep P K χ
      let f₀ := smoothSphericalVector hIwa hUnram hHecke
      let ω := Representation.tprod
        (π.comp (MonoidHom.fst G G)) (π.comp (MonoidHom.snd G G))
      χ ≠ 1 ∧ (∀ x : P, χ x ^ 3 = 1) ∧
      Module.finrank ℂ (smoothPrincipalSeriesSubmodule P K χ) = 2 ∧
      IsSphericallyGenerated π f₀ ∧
      Module.finrank ℂ (sphericalSubmodule P K χ) = 1 ∧
      Module.finrank ℂ (invariantBilinearSubmodule π π) = 1 ∧
      Module.finrank ℂ (thetaCoinvariantSubmodule ω π π) = 1 ∧
      ∃ B₀ : smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ]
          smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ] ℂ,
        B₀ f₀ f₀ = 1 ∧
        ∀ T : (smoothPrincipalSeriesSubmodule P K χ ⊗[ℂ]
            smoothPrincipalSeriesSubmodule P K χ) →ₗ[ℂ]
          smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ]
          smoothPrincipalSeriesSubmodule P K χ →ₗ[ℂ] ℂ,
          IsThetaCoinvariantForm ω π π T →
            ∀ φ₁ φ₂ v₁ v₂, T (φ₁ ⊗ₜ[ℂ] φ₂) v₁ v₂ =
              T (f₀ ⊗ₜ[ℂ] f₀) f₀ f₀ * (B₀ φ₁ v₁ * B₀ φ₂ v₂) := by
  have hHecke : IsHeckePair s3K := isHeckePair_of_finite s3K
  refine ⟨s3_isIwasawa, hHecke, eq_bot_iff.mpr fun _ h ↦ s3_pk_eq_one h.1 h.2,
    s3Char, s3Char_isUnram, s3_isIwasawa, hHecke, ?_⟩
  let V := smoothPrincipalSeriesSubmodule s3P s3K s3Char
  let π := smoothPrincipalSeriesRep s3P s3K s3Char
  let f₀ := smoothSphericalVector s3_isIwasawa s3Char_isUnram hHecke
  let ω := Representation.tprod (π.comp (MonoidHom.fst S3 S3)) (π.comp (MonoidHom.snd S3 S3))
  have hχ_ne : s3Char ≠ 1 := fun h ↦ z3_ne_inv <| by
    have h1 : (z3 : ℂ) = 1 := by
      simpa [s3Char_c] using congrArg
        (fun φ : s3P →* ℂˣ ↦ (φ ⟨s3C, Subgroup.subset_closure rfl⟩ : ℂ)) h
    simp [h1]
  have hχ_ord : ∀ x : s3P, s3Char x ^ 3 = 1 := fun x ↦ by
    change (if x.val = 1 then (1 : ℂˣ) else if x.val = s3C then z3 else z3 ^ 2) ^ 3 = 1
    split_ifs <;> first | simp | exact z3_cube | rw [← pow_mul, mul_comm, pow_mul, z3_cube, one_pow]
  have hB0_val : s3Bilinear f₀ f₀ = 1 := by
    have ht : f₀.val s3T = 1 := by
      simpa [f₀] using smoothSphericalVector_mul_eq s3_isIwasawa s3Char_isUnram hHecke
        (1 : s3P) ⟨s3T, Subgroup.subset_closure rfl⟩
    change (1 / 2 : ℂ) * (f₀.val 1 * f₀.val s3T + f₀.val s3T * f₀.val 1) = 1
    rw [show f₀.val 1 = 1 from sphericalVector_one s3_isIwasawa s3Char_isUnram, ht]; ring
  have hφ₀_fix : ∀ (k₁ k₂ : s3K), ω ((k₁ : S3), (k₂ : S3)) (f₀ ⊗ₜ[ℂ] f₀) = f₀ ⊗ₜ[ℂ] f₀ :=
    fun k₁ k₂ ↦ by change (π (k₁ : S3) f₀) ⊗ₜ[ℂ] (π (k₂ : S3) f₀) = f₀ ⊗ₜ[ℂ] f₀; simp [π, f₀]
  have hω_gen : IsSphericallyGenerated ω (f₀ ⊗ₜ[ℂ] f₀) := by
    rw [IsSphericallyGenerated, eq_top_iff]; intro t _
    refine TensorProduct.inductionOn (motive := fun x ↦
        x ∈ Submodule.span ℂ (Set.range fun g : S3 × S3 ↦ ω g (f₀ ⊗ₜ[ℂ] f₀))) t
      (fun v₁ v₂ ↦ Submodule.span_induction (fun _ ⟨g₁, hg₁⟩ ↦ hg₁ ▸ Submodule.span_induction
          (fun _ ⟨g₂, hg₂⟩ ↦ hg₂ ▸ Submodule.subset_span ⟨(g₁, g₂), rfl⟩) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact add_mem ha hb)
          (fun c _ _ ha ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c ha)
          (show v₂ ∈ Submodule.span ℂ (Set.range fun g : S3 ↦ π g f₀) by
            rw [s3_smoothSpherical_and_finrank.1]; trivial)) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.add_tmul]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c ha)
        (show v₁ ∈ Submodule.span ℂ (Set.range fun g : S3 ↦ π g f₀) by
          rw [s3_smoothSpherical_and_finrank.1]; trivial)) (fun _ _ hx hy ↦ add_mem hx hy)
  let T₀ : (V ⊗[ℂ] V) →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ := TensorProduct.lift
    { toFun := fun φ₁ ↦
        { toFun := fun φ₂ ↦ rankOneBilin (s3Bilinear φ₁) (s3Bilinear φ₂)
          map_add' := fun _ _ ↦ by ext _ _; simp [rankOneBilin]
          map_smul' := fun _ _ ↦ by ext _ _; simp [rankOneBilin, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext _ _ _; simp [rankOneBilin, add_mul]
      map_smul' := fun _ _ ↦ by ext _ _ _; simp [rankOneBilin, mul_assoc] }
  have hT₀_inv : IsThetaCoinvariantForm ω π π T₀ := fun g₁ g₂ φ v₁ v₂ ↦
    TensorProduct.inductionOn (motive := fun x ↦
        T₀ (ω (g₁, g₂) x) (π g₁ v₁) (π g₂ v₂) = T₀ x v₁ v₂) φ
      (fun φ₁ φ₂ ↦ by
        change s3Bilinear (π g₁ φ₁) (π g₁ v₁) * s3Bilinear (π g₂ φ₂) (π g₂ v₂) = _
        rw [s3Bilinear_invariant g₁ φ₁ v₁, s3Bilinear_invariant g₂ φ₂ v₂]; rfl)
      (fun _ _ hx hy ↦ by simp [map_add, hx, hy])
  have hT₀_val : T₀ (f₀ ⊗ₜ[ℂ] f₀) f₀ f₀ = 1 := by
    change s3Bilinear f₀ f₀ * s3Bilinear f₀ f₀ = 1; rw [hB0_val, one_mul]
  have hB_uniq : ∀ B : invariantBilinearSubmodule π π,
      B = B.val f₀ f₀ • (⟨s3Bilinear, s3Bilinear_invariant⟩ : invariantBilinearSubmodule π π) :=
    fun B ↦ Subtype.ext (by
      simpa [f₀, hB0_val] using unramified_bilinear_unique s3_isIwasawa hHecke s3Char_isUnram
        s3Char_isUnram s3_smoothSpherical_and_finrank.1 s3Bilinear_invariant B.property)
  have hT_uniq : ∀ T : thetaCoinvariantSubmodule ω π π,
      T = T.val (f₀ ⊗ₜ[ℂ] f₀) f₀ f₀ • (⟨T₀, hT₀_inv⟩ : thetaCoinvariantSubmodule ω π π) :=
    fun T ↦ Subtype.ext (by
      simpa [f₀, hT₀_val] using unramified_theta_coinvariant_unique s3_isIwasawa hHecke
        s3Char_isUnram s3_isIwasawa hHecke s3Char_isUnram hφ₀_fix hω_gen hT₀_inv T.property)
  exact ⟨hχ_ne, hχ_ord, s3_smoothSpherical_and_finrank.2, s3_smoothSpherical_and_finrank.1,
    finrank_sphericalSubmodule_eq_one s3_isIwasawa s3Char_isUnram,
    finrank_eq_one_of_eval ⟨⟨fun B ↦ B.val f₀ f₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      ⟨s3Bilinear, s3Bilinear_invariant⟩ hB0_val hB_uniq,
    finrank_eq_one_of_eval ⟨⟨fun T ↦ T.val (f₀ ⊗ₜ[ℂ] f₀) f₀ f₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      ⟨T₀, hT₀_inv⟩ hT₀_val hT_uniq,
    s3Bilinear, hB0_val, fun T hT φ₁ φ₂ v₁ v₂ ↦
      congrArg (fun M : thetaCoinvariantSubmodule ω π π ↦ M.val (φ₁ ⊗ₜ[ℂ] φ₂) v₁ v₂)
        (hT_uniq ⟨T, hT⟩)⟩

/-- **Closed `0`-Binder `p`-Adic Split and Inert Ground Realization**:
evaluates `siegelEulerFactorS`, `unitarySiegelStepConst`, and `unitaryDoublingZetaFactor` on
`padicSplitUnramified 3`, `padicSplitUnramified 5`, and `padicInertThreeUnramified`. -/
theorem padic_split_and_inert_ground_realization :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Algebra (UnitarySiegel.SwapProd ℤ_[3]) (UnitarySiegel.SwapProd ℚ_[3]) :=
      UnitarySiegel.SwapProd.algebra ℤ_[3] ℚ_[3]
    let _ : IsScalarTower ℤ_[3] (UnitarySiegel.SwapProd ℤ_[3]) (UnitarySiegel.SwapProd ℚ_[3]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ UnitarySiegel.SwapProd.ext rfl rfl
    let _ : Algebra (UnitarySiegel.SwapProd ℤ_[5]) (UnitarySiegel.SwapProd ℚ_[5]) :=
      UnitarySiegel.SwapProd.algebra ℤ_[5] ℚ_[5]
    let _ : IsScalarTower ℤ_[5] (UnitarySiegel.SwapProd ℤ_[5]) (UnitarySiegel.SwapProd ℚ_[5]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ UnitarySiegel.SwapProd.ext rfl rfl
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnitarySiegel.UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    let _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let U₃s := UnitarySiegel.padicSplitUnramified 3
    let U₅s := UnitarySiegel.padicSplitUnramified 5
    let U₃i := UnitarySiegel.padicInertThreeUnramified
    unitarySiegelStepConst U₃s 1 2 1 = (91 : ℂ) / 90 ∧
    unitarySiegelStepConst U₃i 1 2 1 = (91 : ℂ) / 90 ∧
    UnitarySiegel.siegelEulerFactorS U₃s 2 2 1 = (2080 : ℂ) / 2187 ∧
    UnitarySiegel.siegelEulerFactorS U₃i 2 2 1 = (2240 : ℂ) / 2187 ∧
    UnitarySiegel.siegelEulerFactorS U₃s 2 2 1 ≠ UnitarySiegel.siegelEulerFactorS U₃i 2 2 1 ∧
    unitarySiegelStepConst U₅s 2 2 1 = (16401 : ℂ) / 16250 ∧
    unitarySiegelStepConst U₅s 2 2 1 ≠ 0 ∧
    unitaryDoublingZetaFactor U₃s 1 ![1] ![1] (3 / 2) 1 = (5 : ℂ) / 4 ∧
    unitaryDoublingZetaFactor U₃i 1 ![1] ![1] (3 / 2) 1 = 1 ∧
    unitaryDoublingZetaFactor U₃s 1 ![1] ![1] (3 / 2) 1 ≠ 0 ∧
    unitaryDoublingZetaFactor U₃i 1 ![1] ![1] (3 / 2) 1 ≠ 0 := by
  intro _ _ _ _ _ _ _ _ U₃s U₅s U₃i
  have e3s := padic_ground_evals U₃s; have e5s := padic_ground_evals U₅s
  have e3i := padic_ground_evals U₃i
  have h3s_q := UnitarySiegel.padicSplitUnramified_resCard 3
  have h3i_q := UnitarySiegel.padicInertThreeUnramified_resCard
  have heul3s : UnitarySiegel.siegelEulerFactorS U₃s 2 2 1 = (2080 : ℂ) / 2187 := by
    rw [e3s.2.2.1 h3s_q, UnitarySiegel.padicSplitUnramified_quadSign 3]; norm_num
  have heul3i : UnitarySiegel.siegelEulerFactorS U₃i 2 2 1 = (2240 : ℂ) / 2187 := by
    rw [e3i.2.2.1 h3i_q, UnitarySiegel.padicInertThreeUnramified_quadSign]; norm_num
  have hstep5s := e5s.2.2.2.1 (UnitarySiegel.padicSplitUnramified_resCard 5)
    (UnitarySiegel.padicSplitUnramified_quadSign 5)
  have hzeta3s := e3s.2.2.2.2.1 h3s_q (UnitarySiegel.padicSplitUnramified_quadSign 3)
  have hzeta3i := e3i.2.2.2.2.2.1 h3i_q UnitarySiegel.padicInertThreeUnramified_quadSign
  exact ⟨e3s.2.1 h3s_q, e3i.2.1 h3i_q, heul3s, heul3i, by rw [heul3s, heul3i]; norm_num, hstep5s,
    by rw [hstep5s]; norm_num, hzeta3s, hzeta3i,
    by rw [hzeta3s]; norm_num, by rw [hzeta3i]; norm_num⟩

/-- **Closed `0`-Binder Drop-One Sharpness Counterexamples**:
dropping unramifiedness, Iwasawa decomposition, spherical generation, or abscissa/temperedness
each causes the corresponding conclusion to fail. -/
theorem coinvariant_uniqueness_drop_hypotheses_sharpness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Algebra (UnitarySiegel.SwapProd ℤ_[3]) (UnitarySiegel.SwapProd ℚ_[3]) :=
      UnitarySiegel.SwapProd.algebra ℤ_[3] ℚ_[3]
    let _ : IsScalarTower ℤ_[3] (UnitarySiegel.SwapProd ℤ_[3]) (UnitarySiegel.SwapProd ℚ_[3]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ UnitarySiegel.SwapProd.ext rfl rfl
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnitarySiegel.UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    let _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let U₃s := UnitarySiegel.padicSplitUnramified 3
    let U₃i := UnitarySiegel.padicInertThreeUnramified
    let G₂ := Multiplicative (ZMod 2)
    (∃ χ_ram : (⊤ : Subgroup G₂) →* ℂˣ,
      ¬ IsUnramifiedInducingChar (⊤ : Subgroup G₂) ⊤ χ_ram ∧
      sphericalSubmodule (⊤ : Subgroup G₂) ⊤ χ_ram = ⊥ ∧
      Module.finrank ℂ (sphericalSubmodule (⊤ : Subgroup G₂) ⊤ χ_ram) = 0) ∧
    (Module.finrank ℂ (sphericalSubmodule (⊥ : Subgroup G₂) ⊥ (1 : (⊥ : Subgroup G₂) →* ℂˣ)) = 2 ∧
      ∃ B₁ B₂ : smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) ⊥ 1 →ₗ[ℂ]
          smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) ⊥ 1 →ₗ[ℂ] ℂ,
        IsGroupInvariantBilinear (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊥ 1)
          (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊥ 1) B₁ ∧
        IsGroupInvariantBilinear (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊥ 1)
          (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊥ 1) B₂ ∧
        ∀ c₁ c₂ : ℂ, c₁ • B₁ + c₂ • B₂ = 0 → c₁ = 0 ∧ c₂ = 0) ∧
    (∃ (hIwa : IsIwasawaDecomposition (⊥ : Subgroup G₂) ⊤) (hHecke : IsHeckePair (⊤ : Subgroup G₂))
        (hU : IsUnramifiedInducingChar (⊥ : Subgroup G₂) ⊤ (1 : (⊥ : Subgroup G₂) →* ℂˣ))
        (B_sgn : smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) ⊤ 1 →ₗ[ℂ]
          smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) ⊤ 1 →ₗ[ℂ] ℂ),
      IsGroupInvariantBilinear (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊤ 1)
        (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) ⊤ 1) B_sgn ∧
      B_sgn (smoothSphericalVector hIwa hU hHecke) (smoothSphericalVector hIwa hU hHecke) = 0 ∧
      B_sgn ≠ 0) ∧
    (UnitarySiegel.siegelEulerFactorS U₃s 1 0 1 = 0 ∧
      UnitarySiegel.siegelEulerFactorS U₃i 1 0 1 = 0 ∧
      unitaryDoublingEulerNum U₃s 1 ![-1] ![-1] (-(1 / 2)) = (1 / 4 : ℂ) ∧
      unitaryDoublingZetaFactor U₃s 1 ![-1] ![-1] (-(1 / 2)) 1 = 0 ∧
      1 - (9 : ℂ) * (U₃s.resCard : ℂ) ^ (-((3 / 2 : ℂ) + 1 / 2)) = 0) := by
  intro _ _ _ _ _ U₃s U₃i G₂
  let g1 : G₂ := Multiplicative.ofAdd (1 : ZMod 2)
  have ⟨hg2, hg1_ne, hg1_sq⟩ : (∀ x : G₂, x = 1 ∨ x = g1) ∧ g1 ≠ 1 ∧ g1 * g1 = 1 := by decide
  let χ_ram : (⊤ : Subgroup G₂) →* ℂˣ :=
    { toFun := fun x ↦ if x.val = 1 then 1 else -1, map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases hg2 x.val with hx | hx <;> rcases hg2 y.val with hy | hy <;>
          simp [Subgroup.coe_mul, hx, hy, hg1_ne, hg1_sq] }
  have hram : ¬ IsUnramifiedInducingChar (⊤ : Subgroup G₂) ⊤ χ_ram := fun h ↦ by
    have h1 := congrArg Units.val (h ⟨g1, trivial⟩ trivial)
    change ((if g1 = 1 then (1 : ℂˣ) else -1 : ℂˣ) : ℂ) = 1 at h1; norm_num [hg1_ne] at h1
  have h1_bot := sphericalSubmodule_eq_bot_of_ramified
    (fun g ↦ ⟨g, trivial, 1, trivial, by simp⟩) hram
  have h2_fin : Module.finrank ℂ (sphericalSubmodule (⊥ : Subgroup G₂) ⊥ 1) = 2 := by
    let e : (G₂ → ℂ) ≃ₗ[ℂ] sphericalSubmodule (⊥ : Subgroup G₂) ⊥ 1 :=
      { toFun := fun f ↦ ⟨⟨f, fun ⟨_, hp⟩ _ ↦ by cases Subgroup.mem_bot.mp hp; simp⟩,
          fun ⟨_, hk⟩ ↦ Subtype.ext (funext fun g ↦ by
            cases Subgroup.mem_bot.mp hk; change f (g * 1) = f g; rw [mul_one])⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ f.val.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← e.finrank_eq, Module.finrank_pi_fintype]; simp [G₂, ZMod.card]
  let mkB2 : ∀ (K : Subgroup G₂), ℂ → smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) K 1 →ₗ[ℂ]
      smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) K 1 →ₗ[ℂ] ℂ := fun _ ε ↦
    rankOneBilin (smEval 1 + ε • smEval g1) (smEval 1 + ε • smEval g1)
  have hmkB2_inv : ∀ (K : Subgroup G₂) (ε : ℂ), ε ^ 2 = 1 →
      IsGroupInvariantBilinear (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) K 1)
        (smoothPrincipalSeriesRep (⊥ : Subgroup G₂) K 1) (mkB2 K ε) := fun _ ε hε g f₁ f₂ ↦ by
    rcases hg2 g with rfl | rfl
    · change (f₁.val (1 * 1) + ε * f₁.val (g1 * 1)) * (f₂.val (1 * 1) + ε * f₂.val (g1 * 1)) = _
      rw [mul_one, mul_one]; rfl
    · change (f₁.val (1 * g1) + ε * f₁.val (g1 * g1)) *
        (f₂.val (1 * g1) + ε * f₂.val (g1 * g1)) =
        (f₁.val 1 + ε * f₁.val g1) * (f₂.val 1 + ε * f₂.val g1)
      rw [one_mul, hg1_sq]
      linear_combination (f₁.val 1 * f₂.val 1 - f₁.val g1 * f₂.val g1) * hε
  let mkVec (K : Subgroup G₂) (f : G₂ → ℂ) : smoothPrincipalSeriesSubmodule (⊥ : Subgroup G₂) K 1 :=
    ⟨f, ⟨fun ⟨_, hp⟩ _ ↦ by cases Subgroup.mem_bot.mp hp; simp, fun _ ↦ Set.finite_range _⟩⟩
  let sgnFn : G₂ → ℂ := fun g ↦ if g = 1 then 1 else -1
  have hsgn1 : sgnFn 1 = 1 := rfl; have hsgng : sgnFn g1 = -1 := ite_eq_right hg1_ne
  have hB_indep : ∀ c₁ c₂ : ℂ, c₁ • mkB2 ⊥ 1 + c₂ • mkB2 ⊥ (-1) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ heq
    have h1 := congrArg (fun M ↦ M (mkVec ⊥ fun _ ↦ 1) (mkVec ⊥ fun _ ↦ 1)) heq
    have h2 := congrArg (fun M ↦ M (mkVec ⊥ sgnFn) (mkVec ⊥ sgnFn)) heq
    change c₁ * ((1 + 1 * 1) * (1 + 1 * 1)) + c₂ * ((1 + (-1) * 1) * (1 + (-1) * 1)) = 0 at h1
    change c₁ * ((sgnFn 1 + 1 * sgnFn g1) * (sgnFn 1 + 1 * sgnFn g1)) +
      c₂ * ((sgnFn 1 + (-1) * sgnFn g1) * (sgnFn 1 + (-1) * sgnFn g1)) = 0 at h2
    rw [hsgn1, hsgng] at h2
    exact ⟨by linear_combination h1 / 4, by linear_combination h2 / 4⟩
  let hIwa2 : IsIwasawaDecomposition (⊥ : Subgroup G₂) ⊤ :=
    fun g ↦ ⟨1, one_mem _, g, trivial, by simp⟩
  let hHecke2 := isHeckePair_of_finite (⊤ : Subgroup G₂)
  let hU2 : IsUnramifiedInducingChar (⊥ : Subgroup G₂) ⊤ 1 := fun _ _ ↦ rfl
  have hB_sgn_sph : mkB2 ⊤ (-1) (smoothSphericalVector hIwa2 hU2 hHecke2)
      (smoothSphericalVector hIwa2 hU2 hHecke2) = 0 := by
    have h2 : (sphericalVector hIwa2 hU2).val g1 = 1 := by
      simpa using sphericalVector_mul_eq hIwa2 hU2 (1 : (⊥ : Subgroup G₂)) ⟨g1, trivial⟩
    change ((sphericalVector hIwa2 hU2).val 1 + (-1) * (sphericalVector hIwa2 hU2).val g1) * _ = 0
    rw [sphericalVector_one hIwa2 hU2, h2]; ring
  have hB_sgn_ne : mkB2 ⊤ (-1) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun M ↦ M (mkVec ⊤ sgnFn) (mkVec ⊤ sgnFn)) h0
    change (sgnFn 1 + (-1) * sgnFn g1) * (sgnFn 1 + (-1) * sgnFn g1) = 0 at hv
    rw [hsgn1, hsgng] at hv; norm_num at hv
  have h3s := (padic_ground_evals U₃s).2.2.2.2.2.2 (UnitarySiegel.padicSplitUnramified_resCard 3)
    (UnitarySiegel.padicSplitUnramified_quadSign 3)
  exact ⟨⟨χ_ram, hram, h1_bot, by rw [h1_bot]; exact finrank_bot ℂ _⟩,
    ⟨h2_fin, mkB2 ⊥ 1, mkB2 ⊥ (-1), hmkB2_inv ⊥ 1 (by norm_num), hmkB2_inv ⊥ (-1) (by norm_num),
      hB_indep⟩,
    ⟨hIwa2, hHecke2, hU2, mkB2 ⊤ (-1), hmkB2_inv ⊤ (-1) (by norm_num), hB_sgn_sph, hB_sgn_ne⟩,
    ⟨(padic_ground_evals U₃s).1, (padic_ground_evals U₃i).1, h3s.1, h3s.2,
      by rw [UnitarySiegel.padicSplitUnramified_resCard 3, nc (-2)]; norm_num⟩⟩
end GroundRealizationsAndSharpness
end PaperLib.UnitaryWeil
end
end
