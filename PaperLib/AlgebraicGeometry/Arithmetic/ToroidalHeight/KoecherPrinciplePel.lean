module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Koecher Principle on PEL Shimura Varieties

Unconditional formalization (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of
the arithmetic Koecher principle on normal integral compactifications of PEL-type Shimura
varieties: (1) Matsumura Theorem 11.5 (`A = ⋂_{ht p = 1} A_p`) and Algebraic Hartogs Extension
across codimension `≥ 2`; (2) normal integral bundle covers `ToroidalBundleCover` and
`koecherRestrictionEquiv : H⁰(X̄, ℰ) ≃ₗ[R₀] H⁰(X̄ \ ∂, ℰ)` in boundary codimension `≥ 2` (modeling
the minimal Satake--Baily--Borel compactification `M^min` for locally free scalar bundles `ω^⊗k`,
distinct from the codimension-`1` boundary divisor of `π : M̄_Σ → M^min`); (3) Siegel/unitary
minimal boundary codimensions and algebraic Koecher cone-positivity (Type C and Type A over `ℤ[i]`);
(4) closed ground realizations (`g = 2` Siegel, `U(2, 2)` Witt index `2`) and counterexamples.

## References
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Springer, 1990, Ch. V §1.5.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, Princeton, 2013, Ch. 7.
* M. Harris, *Automorphic forms of ∂̄-cohomology type...*, J. Diff. Geom. 32 (1990), 1–63.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986, Theorem 11.5.
-/

public section

open Filter Matrix Topology
open scoped Matrix BigOperators ComplexOrder Pointwise

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight

/-! ## Section 1: Height-1 Prime Intersections and Algebraic Hartogs Extension -/

section AlgebraicHartogs

variable (A K : Type*) [CommRing A] [Field K] [Algebra A K]

/-- Subalgebra of rational functions in `K` regular at every prime ideal of `A` satisfying `P`. -/
@[expose] def regularAtPrimes (P : Ideal A → Prop) : Subalgebra A K where
  carrier :=
    {x : K | ∀ p : Ideal A, p.IsPrime → P p →
      ∃ s : A, s ∉ p ∧ ∃ a : A, algebraMap A K s * x = algebraMap A K a}
  mul_mem' := fun {x y} hx hy p hp hP ↦ by
    obtain ⟨s₁, hs₁, a₁, h₁⟩ := hx p hp hP; obtain ⟨s₂, hs₂, a₂, h₂⟩ := hy p hp hP
    exact ⟨s₁ * s₂, hp.mul_notMem hs₁ hs₂, a₁ * a₂, by
      rw [map_mul, map_mul, show algebraMap A K s₁ * algebraMap A K s₂ * (x * y) =
        (algebraMap A K s₁ * x) * (algebraMap A K s₂ * y) by ring, h₁, h₂]⟩
  add_mem' := fun {x y} hx hy p hp hP ↦ by
    obtain ⟨s₁, hs₁, a₁, h₁⟩ := hx p hp hP; obtain ⟨s₂, hs₂, a₂, h₂⟩ := hy p hp hP
    refine ⟨s₁ * s₂, hp.mul_notMem hs₁ hs₂, s₂ * a₁ + s₁ * a₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    calc algebraMap A K s₁ * algebraMap A K s₂ * (x + y)
        = algebraMap A K s₂ * (algebraMap A K s₁ * x) +
          algebraMap A K s₁ * (algebraMap A K s₂ * y) := by ring
      _ = algebraMap A K s₂ * algebraMap A K a₁ + algebraMap A K s₁ * algebraMap A K a₂ := by
          rw [h₁, h₂]
  algebraMap_mem' := fun a p hp _ ↦ ⟨1, hp.one_notMem, a, by rw [map_one, one_mul]⟩

/-- Subalgebra of rational functions in `K` regular on the open complement `Spec A \ V(J)`:
elements lying in the stalk `A_p` at every prime ideal `p` of `A` not containing `J`. -/
@[expose] def regularOnOpen (J : Ideal A) : Subalgebra A K :=
  regularAtPrimes A K (fun p ↦ ¬ J ≤ p)

/-- Subalgebra of rational functions in `K` regular at every height-`1` prime ideal of `A`. -/
@[expose] def regularAtHeightOne : Subalgebra A K :=
  regularAtPrimes A K (fun p ↦ p.height = 1)
variable {A K}
/-- Conductor ideal `(A :_A x) = {r ∈ A | r · x ∈ A}` of a rational element `x ∈ K`. -/
@[expose] def conductorIdeal (x : K) : Ideal A where
  carrier := {r : A | ∃ a : A, algebraMap A K r * x = algebraMap A K a}
  add_mem' := by
    rintro r₁ r₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩; exact ⟨a₁ + a₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c r ⟨a, ha⟩; exact ⟨c * a, by rw [smul_eq_mul, map_mul, mul_assoc, ha, map_mul]⟩

/-- Membership criterion for `conductorIdeal x`. -/
theorem mem_conductorIdeal_iff {x : K} {r : A} :
    r ∈ conductorIdeal (A := A) x ↔ ∃ a : A, algebraMap A K r * x = algebraMap A K a := Iff.rfl

/-- An element `x ∈ K` lies in the image of `A` iff `1 ∈ conductorIdeal x`. -/
theorem one_mem_conductorIdeal_iff {x : K} :
    (1 : A) ∈ conductorIdeal (A := A) x ↔ ∃ a : A, algebraMap A K a = x := by
  simp [conductorIdeal, eq_comm]

/-- **Principal-Open Characterization of Regular Functions**: an element `x ∈ K` is regular on
`Spec A \ V(J)` if and only if for every `f ∈ J`, `x` lies in the principal localization `A_f`. -/
theorem mem_regularOnOpen_iff_forall_pow_mul (J : Ideal A) (x : K) :
    x ∈ regularOnOpen A K J ↔
      ∀ f ∈ J, ∃ n : ℕ, ∃ a : A, algebraMap A K (f ^ n) * x = algebraMap A K a := by
  constructor
  · intro hx f hf
    have hrad : f ∈ (conductorIdeal (A := A) x).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro p ⟨hcond, hp⟩; by_contra hfp
      obtain ⟨s, hsp, a, hsa⟩ := hx p hp fun hle ↦ hfp (hle hf); exact hsp (hcond ⟨a, hsa⟩)
    exact hrad
  · intro hpow p hp hJp
    obtain ⟨f, hfJ, hfp⟩ := Set.not_subset.mp hJp; obtain ⟨n, a, ha⟩ := hpow f hfJ
    exact ⟨f ^ n, fun hpowp ↦ hfp (hp.mem_of_pow_mem n hpowp), a, ha⟩

/-- If `2 ≤ J.height`, then every height-`1` prime avoids `J`, so `regularOnOpen A K J` is
contained in `regularAtHeightOne A K`. -/
theorem regularOnOpen_le_regularAtHeightOne {J : Ideal A} (hJ : 2 ≤ J.height) :
    regularOnOpen A K J ≤ regularAtHeightOne A K := fun _ hx p hp hht ↦
  hx p hp fun hle ↦ absurd (hJ.trans (hht ▸ Ideal.height_mono hle) : (2 : ℕ∞) ≤ 1) (by decide)

private def elemColon (I : Ideal A) (c : A) : Ideal A where
  carrier := {r : A | r * c ∈ I}
  add_mem' := fun {a b} ha hb ↦ by change (a + b) * c ∈ I; rw [add_mul]; exact I.add_mem ha hb
  zero_mem' := by change (0 : A) * c ∈ I; rw [zero_mul]; exact I.zero_mem
  smul_mem' := fun r {a} ha ↦ by change (r * a) * c ∈ I; rw [mul_assoc]; exact I.mul_mem_left r ha

private lemma exists_maximal_colon_prime [IsNoetherianRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ (p : Ideal A) (c : A), p.IsPrime ∧ c ∉ I ∧ I ≤ p ∧ ∀ r : A, r ∈ p ↔ r * c ∈ I := by
  let S : Set (Ideal A) := {J : Ideal A | ∃ c : A, c ∉ I ∧ J = elemColon I c}
  have h1 : (1 : A) ∉ I := fun h ↦ hI (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
  obtain ⟨p, ⟨c, hcI, rfl⟩, hpMax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S ⟨_, 1, h1, rfl⟩
  refine ⟨elemColon I c, c, ⟨fun htop ↦ hcI (by
      have h1m : (1 : A) ∈ elemColon I c := by rw [htop]; trivial
      simpa [elemColon] using h1m), fun {a b} hab ↦ ?_⟩, hcI,
    fun r hr ↦ I.mul_mem_right c hr, fun _ ↦ Iff.rfl⟩
  by_cases hb : b ∈ elemColon I c
  · exact Or.inr hb
  · left
    have hle : elemColon I c ≤ elemColon I (b * c) := fun r hr ↦ by
      change r * (b * c) ∈ I; rw [show r * (b * c) = b * (r * c) by ring]; exact I.mul_mem_left b hr
    have heq : elemColon I c = elemColon I (b * c) := by
      by_contra hne; exact hpMax _ ⟨b * c, hb, rfl⟩ (lt_of_le_of_ne hle hne)
    rw [heq]; change a * (b * c) ∈ I; rw [← mul_assoc]; exact hab

/-- **Matsumura's Height-1 Localization Theorem (Theorem 11.5)**: in a Noetherian integrally closed
domain `A` with fraction field `K`, an element `x ∈ K` regular at every height-`1` prime ideal of
`A` belongs to `A`. -/
theorem mem_regularAtHeightOne_iff [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] (x : K) :
    x ∈ regularAtHeightOne A K ↔ ∃ a : A, algebraMap A K a = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ (regularAtHeightOne A K).algebraMap_mem a⟩
  rw [← one_mem_conductorIdeal_iff]; by_contra h1
  set I : Ideal A := conductorIdeal (A := A) x
  have hI_ne : I ≠ ⊤ := fun htop ↦ h1 (htop ▸ Submodule.mem_top)
  obtain ⟨a₀, b₀, hb₀_nzd, hx_eq⟩ := IsFractionRing.div_surjective (A := A) x
  have hb₀_ne : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀_nzd
  have hb₀_mem : b₀ ∈ I := ⟨a₀, by
    rw [← hx_eq, mul_div_cancel₀ _ ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb₀_ne)]⟩
  obtain ⟨p, c, hp, hcI, hIp, hp_iff⟩ := exists_maximal_colon_prime hI_ne
  have : p.IsPrime := hp
  have hp_ne_bot : p ≠ ⊥ := fun hbot ↦ hb₀_ne (by simpa [hbot] using hIp hb₀_mem)
  set y : K := algebraMap A K c * x; let R := Localization.AtPrime p
  have hp_le_nzd : p.primeCompl ≤ nonZeroDivisors A :=
    le_nonZeroDivisors_of_noZeroDivisors (fun h0 ↦ h0 p.zero_mem)
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hp_le_nzd
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R p.primeCompl hp_le_nzd
  let g : R →+* K := IsLocalization.lift (M := p.primeCompl) (g := algebraMap A K)
    (fun s ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
      s.2 ((IsFractionRing.injective A K (by simpa using h0)) ▸ p.zero_mem))
  let _ : Algebra R K := g.toAlgebra
  have htower : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq' <| by
    ext r; exact (IsLocalization.lift_eq (M := p.primeCompl) (g := algebraMap A K) _ r).symm
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl R K
  have hy_not_R : ∀ z : R, algebraMap R K z ≠ y := fun z hz ↦ by
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    have hmul : algebraMap A K s * y = algebraMap A K d := by
      rw [← hz, IsScalarTower.algebraMap_apply A R K s, ← map_mul,
        IsLocalization.mk'_spec' R d s, ← IsScalarTower.algebraMap_apply A R K d]
    exact s.2 ((hp_iff s).mpr ⟨d, by rw [map_mul, mul_assoc]; exact hmul⟩)
  set m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_eq : p.map (algebraMap A R) = m := Localization.AtPrime.map_eq_maximalIdeal
  have hmy_in_R : ∀ u ∈ m, ∃ v : R, algebraMap R K u * y = algebraMap R K v := fun u hu ↦ by
    rw [← hm_eq, IsLocalization.mem_map_algebraMap_iff p.primeCompl R] at hu
    obtain ⟨⟨⟨r, hr⟩, s⟩, hus⟩ := hu; obtain ⟨d, hd⟩ : r * c ∈ I := (hp_iff r).mp hr
    have hsK : algebraMap A K s ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr (fun hs0 ↦ s.2 (hs0 ▸ p.zero_mem))
    refine ⟨IsLocalization.mk' R d s, mul_left_cancel₀ hsK ?_⟩
    rw [← mul_assoc, show algebraMap A K s * algebraMap R K u = algebraMap A K r by
        rw [IsScalarTower.algebraMap_apply A R K s, ← map_mul, mul_comm, hus,
          ← IsScalarTower.algebraMap_apply A R K r],
      show algebraMap A K s * algebraMap R K (IsLocalization.mk' R d s) = algebraMap A K d by
        rw [IsScalarTower.algebraMap_apply A R K s, ← map_mul, IsLocalization.mk'_spec' R d s,
          ← IsScalarTower.algebraMap_apply A R K d]]
    simpa [y, map_mul, mul_assoc] using hd
  let M : Submodule R K := Submodule.map (Algebra.linearMap R K) m
  have hM_ne : M ≠ ⊥ := (Submodule.ne_bot_iff M).mpr
    ⟨algebraMap A K b₀, ⟨algebraMap A R b₀, hm_eq ▸ Ideal.mem_map_of_mem _ (hIp hb₀_mem),
      (IsScalarTower.algebraMap_apply A R K b₀).symm⟩,
      (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb₀_ne⟩
  have hm_principal : ∃ π : R, m = Ideal.span {π} := by
    by_cases hstab : ∀ w ∈ M, y • w ∈ M
    · obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
        (isIntegral_of_smul_mem_submodule M hM_ne (Submodule.FG.map _ (IsNoetherian.noetherian m))
          y hstab)
      exact absurd hz (hy_not_R z)
    · push Not at hstab; obtain ⟨_, ⟨u, hu, rfl⟩, hyw⟩ := hstab; obtain ⟨v, hv⟩ := hmy_in_R u hu
      have hv_not_m : v ∉ m := fun hvm ↦ hyw ⟨v, hvm, by
        change algebraMap R K v = y * algebraMap R K u; rw [← hv, mul_comm]⟩
      obtain ⟨vUnit, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hv_not_m
      let π : R := ((vUnit⁻¹ : Rˣ) : R) * u
      have hπy : algebraMap R K π * y = 1 := by
        change algebraMap R K (((vUnit⁻¹ : Rˣ) : R) * u) * y = 1
        rw [map_mul, mul_assoc, hv, ← map_mul, Units.inv_mul, map_one]
      refine ⟨π, le_antisymm (fun t ht ↦ ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (m.mul_mem_left _ hu)))⟩
      obtain ⟨wt, hwt⟩ := hmy_in_R t ht
      refine Ideal.mem_span_singleton'.mpr ⟨wt, IsFractionRing.injective R K ?_⟩
      rw [map_mul, mul_comm (algebraMap R K wt), ← mul_one (algebraMap R K t), ← hπy]
      linear_combination algebraMap R K π * hwt.symm
  obtain ⟨π, hπ_eq⟩ := hm_principal
  have hπ_nu : ¬ IsUnit π := fun hu ↦ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (by change m = ⊤; rw [hπ_eq, Ideal.span_singleton_eq_top]; exact hu)
  have hp_eq_m : p.height = m.height := WithBot.coe_injective
    ((IsLocalization.AtPrime.ringKrullDim_eq_height p R).symm.trans
      (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).symm)
  have hp_height_one : p.height = 1 :=
    (Order.le_one_iff.mp (hp_eq_m ▸ hπ_eq ▸ Ideal.height_span_singleton_le_one hπ_nu)).resolve_left
      fun h0 ↦ hp_ne_bot (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  obtain ⟨s, hsp, a, hsa⟩ := hx p hp hp_height_one; exact hsp (hIp ⟨a, hsa⟩)

/-- **Matsumura's Height-1 Intersection Identity**: `regularAtHeightOne A K = ⊥` (the image of `A`)
for every Noetherian integrally closed domain `A` with fraction field `K`. -/
theorem regularAtHeightOne_eq_bot [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] : regularAtHeightOne A K = ⊥ := by
  ext x; simp [mem_regularAtHeightOne_iff, Algebra.mem_bot]

/-- **Algebraic Hartogs Extension Theorem**: on a Noetherian integrally closed domain `A` with
fraction field `K`, every rational function regular outside a closed subset `V(J)` of codimension
`≥ 2` (`2 ≤ J.height`) extends uniquely to a regular function in `A`. -/
theorem algebraic_hartogs_extension [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [IsFractionRing A K] {J : Ideal A} (hJ : 2 ≤ J.height) (x : K) :
    x ∈ regularOnOpen A K J ↔ ∃ a : A, algebraMap A K a = x :=
  ⟨fun hx ↦ (mem_regularAtHeightOne_iff x).mp (regularOnOpen_le_regularAtHeightOne hJ hx),
    fun ⟨a, ha⟩ ↦ ha ▸ (regularOnOpen A K J).algebraMap_mem a⟩

/-- Subalgebra form of Algebraic Hartogs Extension: `regularOnOpen A K J = ⊥` (`2 ≤ J.height`). -/
theorem regularOnOpen_eq_bot_of_two_le_height [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsFractionRing A K] {J : Ideal A} (hJ : 2 ≤ J.height) :
    regularOnOpen A K J = ⊥ := by
  ext x; simp [algebraic_hartogs_extension hJ, Algebra.mem_bot]

/-- Explicit `A`-algebra restriction isomorphism `A ≃ₐ[A] regularOnOpen A K J` (`2 ≤ J.height`). -/
@[expose] noncomputable def hartogsRestrictionAlgEquiv [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsFractionRing A K] {J : Ideal A} (hJ : 2 ≤ J.height) :
    A ≃ₐ[A] regularOnOpen A K J :=
  AlgEquiv.ofBijective (Algebra.ofId A (regularOnOpen A K J))
    ⟨fun _ _ h ↦ IsFractionRing.injective A K (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
      let ⟨a, ha⟩ := (algebraic_hartogs_extension hJ x).mp hx; ⟨a, Subtype.ext ha⟩⟩

end AlgebraicHartogs

/-! ## Section 2: Normal Integral Compactification Covers & Arithmetic Koecher Isomorphism -/

section ToroidalBundleKoecher

/-- Data-only affine chart trivialization of a rank-`r` locally free bundle `ℰ` on an integral
compactification `X̄` over `R₀` with function field `K` and boundary ideals `J_i`. Under
`HasBoundaryCodimGeTwo` this models `M^min` (for locally free bundles such as scalar `ω^⊗k`) or an
abstract codimension-`≥ 2` normal integral model; without codimension `≥ 2`, it also models
codimension-`1` toroidal boundary divisors `∂M̄_Σ` (for formal boundary-ideal injectivity). -/
structure ToroidalBundleCover (R₀ K : Type*) [CommRing R₀] [Field K] [Algebra R₀ K]
    (ι : Type*) (r : ℕ) where
  /-- Affine coordinate subalgebra `A_i ⊂ K` of the `i`-th chart `Spec A_i ⊂ X̄`. -/
  chart : ι → Subalgebra R₀ K
  /-- Boundary ideal `J_i ⊂ A_i` cutting out `∂X̄ ∩ Spec A_i`. -/
  boundaryIdeal : (i : ι) → Ideal (chart i)
  /-- Transition cocycle matrix `g_{ij} ∈ M_r(K)` trivializing `ℰ` from chart `j` to `i`. -/
  cocycle : ι → ι → Matrix (Fin r) (Fin r) K

variable {R₀ K ι : Type*} [CommRing R₀] [Field K] [Algebra R₀ K]

/-- Predicate that every affine chart `A_i` is a Noetherian integrally closed domain with
fraction field `K`. -/
@[expose] def IsNormalNoetherianCover {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) : Prop :=
  ∀ i : ι, IsNoetherianRing (C.chart i) ∧ IsIntegrallyClosed (C.chart i) ∧
    IsFractionRing (C.chart i) K

/-- Predicate asserting that the boundary locus `V(J_i)` has codimension `≥ 2` on every chart. -/
@[expose] def HasBoundaryCodimGeTwo {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) : Prop :=
  ∀ i : ι, 2 ≤ (C.boundaryIdeal i).height

/-- Global sections `H⁰(X̄, ℰ)` on the compactification cover: cocycle-compatible local sections
regular on every affine chart `Spec A_i`. -/
@[expose] def compactSections {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) :
    Submodule R₀ (ι → Fin r → K) where
  carrier := {s | (∀ i a, s i a ∈ C.chart i) ∧ ∀ i j, (C.cocycle i j).mulVec (s j) = s i}
  add_mem' := fun {s t} ⟨hsR, hsG⟩ ⟨htR, htG⟩ ↦
    ⟨fun i a ↦ (C.chart i).add_mem (hsR i a) (htR i a), fun i j ↦ by
      change (C.cocycle i j).mulVec (s j + t j) = s i + t i; rw [Matrix.mulVec_add, hsG, htG]⟩
  zero_mem' := ⟨fun i _ ↦ (C.chart i).zero_mem, fun _ _ ↦ Matrix.mulVec_zero _⟩
  smul_mem' := fun c s ⟨hsR, hsG⟩ ↦
    ⟨fun i a ↦ by rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
                  exact (C.chart i).mul_mem ((C.chart i).algebraMap_mem c) (hsR i a),
      fun i j ↦ by
        rw [show (c • s) j = algebraMap R₀ K c • s j from funext fun _ ↦ Algebra.smul_def c _,
          show (c • s) i = algebraMap R₀ K c • s i from funext fun _ ↦ Algebra.smul_def c _,
          Matrix.mulVec_smul, hsG i j]⟩

/-- Open sections `H⁰(X̄ \ ∂, ℰ)` on the interior locus: cocycle-compatible families regular on
`Spec A_i \ V(J_i)` for every chart `i`. -/
@[expose] def openSections {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) :
    Submodule R₀ (ι → Fin r → K) where
  carrier := {s | (∀ i a, s i a ∈ regularOnOpen (C.chart i) K (C.boundaryIdeal i)) ∧
    ∀ i j, (C.cocycle i j).mulVec (s j) = s i}
  add_mem' := fun {s t} ⟨hsR, hsG⟩ ⟨htR, htG⟩ ↦
    ⟨fun i a ↦ (regularOnOpen (C.chart i) K (C.boundaryIdeal i)).add_mem (hsR i a) (htR i a),
      fun i j ↦ by
        change (C.cocycle i j).mulVec (s j + t j) = s i + t i; rw [Matrix.mulVec_add, hsG, htG]⟩
  zero_mem' := ⟨fun i _ ↦ (regularOnOpen (C.chart i) K (C.boundaryIdeal i)).zero_mem,
    fun _ _ ↦ Matrix.mulVec_zero _⟩
  smul_mem' := fun c s ⟨hsR, hsG⟩ ↦
    ⟨fun i a ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
        exact (regularOnOpen (C.chart i) K (C.boundaryIdeal i)).mul_mem
          ((regularOnOpen (C.chart i) K (C.boundaryIdeal i)).algebraMap_mem
            ⟨algebraMap R₀ K c, (C.chart i).algebraMap_mem c⟩) (hsR i a),
      fun i j ↦ by
        rw [show (c • s) j = algebraMap R₀ K c • s j from funext fun _ ↦ Algebra.smul_def c _,
          show (c • s) i = algebraMap R₀ K c • s i from funext fun _ ↦ Algebra.smul_def c _,
          Matrix.mulVec_smul, hsG i j]⟩

/-- Wrapper around a section submodule `S ≤ (ι → Fin r → K)` whose `AddCommGroup` `zsmul` agrees
definitionally with `R₀`-scalar multiplication (eliminating `ℤ`-module diamonds). -/
structure SectionSpace {r : ℕ} (S : Submodule R₀ (ι → Fin r → K)) where
  /-- Underlying element of the section submodule `S`. -/
  toSubtype : ↥S

/-- Extensionality for `SectionSpace`. -/
theorem SectionSpace.ext {r : ℕ} {S : Submodule R₀ (ι → Fin r → K)}
    {x y : SectionSpace S} (h : x.toSubtype = y.toSubtype) : x = y := by cases x; cases y; congr

instance {r : ℕ} (S : Submodule R₀ (ι → Fin r → K)) : AddCommGroup (SectionSpace S) where
  add x y := ⟨x.toSubtype + y.toSubtype⟩; zero := ⟨0⟩; neg x := ⟨-x.toSubtype⟩
  sub x y := ⟨x.toSubtype - y.toSubtype⟩; nsmul n x := ⟨(n : R₀) • x.toSubtype⟩
  zsmul n x := ⟨(n : R₀) • x.toSubtype⟩; add_assoc _ _ _ := SectionSpace.ext (add_assoc _ _ _)
  zero_add _ := SectionSpace.ext (zero_add _); add_zero _ := SectionSpace.ext (add_zero _)
  nsmul_zero x := SectionSpace.ext (by
    change ((0 : ℕ) : R₀) • x.toSubtype = 0; rw [Nat.cast_zero, zero_smul])
  nsmul_succ n x := SectionSpace.ext (by
    change (((n + 1 : ℕ) : R₀) • x.toSubtype) = (((n : ℕ) : R₀) • x.toSubtype) + x.toSubtype
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
  zsmul_zero' x := SectionSpace.ext (by
    change ((0 : ℤ) : R₀) • x.toSubtype = 0; rw [Int.cast_zero, zero_smul])
  zsmul_succ' n x := SectionSpace.ext (by
    change (((Int.ofNat n.succ : ℤ) : R₀) • x.toSubtype) =
      (((Int.ofNat n : ℤ) : R₀) • x.toSubtype) + x.toSubtype
    simp [Nat.succ_eq_add_one, add_smul])
  zsmul_neg' n x := SectionSpace.ext (by
    change (((Int.negSucc n : ℤ) : R₀) • x.toSubtype) = -(((n.succ : ℤ) : R₀) • x.toSubtype)
    rw [Int.cast_negSucc]
    exact (neg_smul ((n + 1 : ℕ) : R₀) x.toSubtype).trans (by simp [Nat.succ_eq_add_one]))
  neg_add_cancel _ := SectionSpace.ext (neg_add_cancel _)
  add_comm _ _ := SectionSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SectionSpace.ext (sub_eq_add_neg _ _)

instance {r : ℕ} (S : Submodule R₀ (ι → Fin r → K)) : Module R₀ (SectionSpace S) where
  smul c x := ⟨c • x.toSubtype⟩; one_smul _ := SectionSpace.ext (one_smul _ _)
  mul_smul _ _ _ := SectionSpace.ext (mul_smul _ _ _); smul_zero _ := SectionSpace.ext (smul_zero _)
  smul_add _ _ _ := SectionSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := SectionSpace.ext (add_smul _ _ _)
  zero_smul _ := SectionSpace.ext (zero_smul _ _)

/-- Every compact global section restricts to an open section on `X̄ \ ∂`. -/
theorem compactSections_le_openSections {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) :
    compactSections C ≤ openSections C := fun s ⟨hsR, hsG⟩ ↦
  ⟨fun i a ↦ (regularOnOpen (C.chart i) K (C.boundaryIdeal i)).algebraMap_mem ⟨s i a, hsR i a⟩, hsG⟩

/-- Canonical `R₀`-linear restriction map `H⁰(X̄, ℰ) → H⁰(X̄ \ ∂, ℰ)`. -/
@[expose] def koecherRestrictionMap {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) :
    SectionSpace (compactSections C) →ₗ[R₀] SectionSpace (openSections C) where
  toFun s := ⟨Submodule.inclusion (compactSections_le_openSections C) s.toSubtype⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Underlying-function projection of `koecherRestrictionMap C`. -/
@[simp] theorem koecherRestrictionMap_apply {r : ℕ} (C : ToroidalBundleCover R₀ K ι r)
    (s : SectionSpace (compactSections C)) :
    (koecherRestrictionMap C s).toSubtype.1 = s.toSubtype.1 := rfl

/-- The restriction map `H⁰(X̄, ℰ) → H⁰(X̄ \ ∂, ℰ)` is unconditionally injective. -/
theorem koecherRestrictionMap_injective {r : ℕ} (C : ToroidalBundleCover R₀ K ι r) :
    Function.Injective (koecherRestrictionMap C) := fun _ _ h ↦
  SectionSpace.ext (Submodule.inclusion_injective (compactSections_le_openSections C)
    (congrArg SectionSpace.toSubtype h))

/-- **Arithmetic Koecher Equality of Section Modules**: on a normal Noetherian integral
compactification cover with boundary codimension `≥ 2` (`M^min`), `H⁰(X̄, ℰ) = H⁰(X̄ \ ∂, ℰ)`. -/
theorem compactSections_eq_openSections_of_codimGeTwo {r : ℕ}
    (C : ToroidalBundleCover R₀ K ι r)
    (hnorm : IsNormalNoetherianCover C) (hcodim : HasBoundaryCodimGeTwo C) :
    compactSections C = openSections C :=
  le_antisymm (compactSections_le_openSections C) fun s ⟨hsO, hsG⟩ ↦
    ⟨fun i a ↦ by
      obtain ⟨hnoeth, hic, hfrac⟩ := hnorm i
      have : IsNoetherianRing (C.chart i) := hnoeth; have : IsIntegrallyClosed (C.chart i) := hic
      have : IsFractionRing (C.chart i) K := hfrac
      obtain ⟨⟨y, hy⟩, hyeq⟩ := (algebraic_hartogs_extension (hcodim i) (s i a)).mp (hsO i a)
      exact hyeq ▸ hy, hsG⟩

/-- **Arithmetic Koecher Principle (Bijectivity)**: when boundary codimension is `≥ 2` on a normal
Noetherian integral compactification cover (`M^min`), `koecherRestrictionMap C` is bijective. -/
theorem koecherRestrictionMap_bijective {r : ℕ} (C : ToroidalBundleCover R₀ K ι r)
    (hnorm : IsNormalNoetherianCover C) (hcodim : HasBoundaryCodimGeTwo C) :
    Function.Bijective (koecherRestrictionMap C) :=
  ⟨koecherRestrictionMap_injective C, fun ⟨⟨s, hs⟩⟩ ↦
    ⟨⟨⟨s, (compactSections_eq_openSections_of_codimGeTwo C hnorm hcodim).symm ▸ hs⟩⟩, rfl⟩⟩

/-- **Arithmetic Koecher Isomorphism**: explicit `R₀`-linear isomorphism
`H⁰(X̄, ℰ) ≃ₗ[R₀] H⁰(X̄ \ ∂, ℰ)` when boundary codimension is `≥ 2`. -/
@[expose] noncomputable def koecherRestrictionEquiv {r : ℕ} (C : ToroidalBundleCover R₀ K ι r)
    (hnorm : IsNormalNoetherianCover C) (hcodim : HasBoundaryCodimGeTwo C) :
    SectionSpace (compactSections C) ≃ₗ[R₀] SectionSpace (openSections C) :=
  LinearEquiv.ofBijective (koecherRestrictionMap C) (koecherRestrictionMap_bijective C hnorm hcodim)

/-- **Single-Chart Determination on an Integral Component**: two open (or compact) sections
agreeing on a single chart `i₀` are identically equal on every chart. -/
theorem openSections_eq_of_chart_eq {r : ℕ} {C : ToroidalBundleCover R₀ K ι r}
    {s t : SectionSpace (openSections C)} (i₀ : ι)
    (hchart : s.toSubtype.1 i₀ = t.toSubtype.1 i₀) : s = t :=
  SectionSpace.ext <| by ext i a; rw [← s.toSubtype.2.2 i i₀, ← t.toSubtype.2.2 i i₀, hchart]

/-- Tensor product of two automorphic line-bundle covers (`r = 1`) sharing the same affine charts
and boundary ideals, multiplying transition cocycles entrywise. -/
@[expose] def tensorLineBundleCover (C₁ C₂ : ToroidalBundleCover R₀ K ι 1) :
    ToroidalBundleCover R₀ K ι 1 where
  chart := C₁.chart; boundaryIdeal := C₁.boundaryIdeal
  cocycle := fun i j ↦ C₁.cocycle i j * C₂.cocycle i j

/-- Transition cocycle projection of `tensorLineBundleCover`. -/
@[simp] theorem tensorLineBundleCover_cocycle (C₁ C₂ : ToroidalBundleCover R₀ K ι 1) (i j : ι) :
    (tensorLineBundleCover C₁ C₂).cocycle i j = C₁.cocycle i j * C₂.cocycle i j := rfl

/-- Pointwise multiplication of rank-`1` compact sections lands in
`compactSections (tensorLineBundleCover C₁ C₂)` on covers sharing the same affine charts. -/
theorem mul_compactSections_mem_tensor {C₁ C₂ : ToroidalBundleCover R₀ K ι 1}
    (hchart : C₁.chart = C₂.chart)
    {s₁ s₂ : ι → Fin 1 → K} (hs₁ : s₁ ∈ compactSections C₁) (hs₂ : s₂ ∈ compactSections C₂) :
    (fun i a ↦ s₁ i a * s₂ i a) ∈ compactSections (tensorLineBundleCover C₁ C₂) := by
  refine ⟨fun i a ↦ (C₁.chart i).mul_mem (hs₁.1 i a) (by rw [hchart]; exact hs₂.1 i a),
    fun i j ↦ ?_⟩
  ext a; obtain rfl : a = 0 := Subsingleton.elim a 0
  have h1 := congrFun (hs₁.2 i j) 0; have h2 := congrFun (hs₂.2 i j) 0
  simp only [tensorLineBundleCover, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.mul_apply] at h1 h2 ⊢
  rw [← h1, ← h2]; ring
end ToroidalBundleKoecher
/-! ## Section 3: PEL Boundary Codimensions and Algebraic Cone-Positivity Support -/
section PelCodimAndConeSupport

/-- Complex dimension `g (g + 1) / 2` of the Siegel Shimura variety `𝒜_g` of genus `g`. -/
@[expose] def siegelVarietyDim (g : ℕ) : ℕ := g * (g + 1) / 2

/-- Minimal Satake--Baily--Borel boundary codimension of `𝒜_g`: `dim 𝒜_g - dim 𝒜_{g-1} = g`. -/
@[expose] def siegelMinBoundaryCodim (g : ℕ) : ℕ := g

/-- Exact Siegel boundary codimension identity `dim 𝒜_g - dim 𝒜_{g-1} = g` for `1 ≤ g`. -/
theorem siegelVarietyDim_sub_prev {g : ℕ} (hg : 1 ≤ g) :
    siegelVarietyDim g - siegelVarietyDim (g - 1) = siegelMinBoundaryCodim g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  simp only [siegelVarietyDim, siegelMinBoundaryCodim, Nat.add_sub_cancel, h1,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.add_sub_cancel_left]

/-- Koecher boundary codimension `≥ 2` holds on Siegel `𝒜_g` iff `2 ≤ g`. -/
theorem two_le_siegelMinBoundaryCodim_iff (g : ℕ) :
    2 ≤ siegelMinBoundaryCodim g ↔ 2 ≤ g := Iff.rfl

/-- Complex dimension `p · q` of the unitary PEL Shimura variety attached to `U(p, q)`. -/
@[expose] def unitaryVarietyDim (p q : ℕ) : ℕ := p * q

/-- Minimal Satake--Baily--Borel boundary codimension of `U(p, q)` (`p, q ≥ 1`): `p + q - 1`. -/
@[expose] def unitaryMinBoundaryCodim (p q : ℕ) : ℕ := p + q - 1

/-- Exact unitary boundary codimension `dim U(p, q) - dim U(p - 1, q - 1) = p + q - 1`. -/
theorem unitaryVarietyDim_sub_prev {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    unitaryVarietyDim p q - unitaryVarietyDim (p - 1) (q - 1) = unitaryMinBoundaryCodim p q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq
  simp only [unitaryVarietyDim, unitaryMinBoundaryCodim, Nat.add_sub_cancel]
  have hmul : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
  omega

/-- For non-compact unitary PEL varieties `U(p, q)` (`1 ≤ p`, `1 ≤ q`) with `p + q ≥ 3`, the
minimal boundary codimension is `≥ 2` (in particular for Picard `U(p, 1)`, `p ≥ 2`). -/
theorem two_le_unitaryMinBoundaryCodim {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : 3 ≤ p + q) :
    2 ≤ unitaryMinBoundaryCodim p q := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hp; obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hq
  unfold unitaryMinBoundaryCodim; omega

/-- Positive-semidefinite integral symmetric matrix predicate (Siegel Type C dual cone). -/
@[expose] def IsPosSemidefIntMatrix {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  T.IsSymm ∧ (T.map (Int.cast : ℤ → ℝ)).PosSemidef

/-- Positive-semidefinite Gaussian-integer Hermitian matrix predicate (Unitary Type A dual cone). -/
@[expose] def IsPosSemidefGaussianMatrix {g : ℕ} (H : Matrix (Fin g) (Fin g) GaussianInt) : Prop :=
  (H.map GaussianInt.toComplex).PosSemidef

/-- Entrywise bound `|T i j| ≤ T.trace` for any positive-semidefinite integral matrix `T`. -/
theorem abs_entry_le_trace_of_isPosSemidefIntMatrix {g : ℕ} {T : Matrix (Fin g) (Fin g) ℤ}
    (hT : IsPosSemidefIntMatrix T) (i j : Fin g) : |T i j| ≤ T.trace := by
  set A : Matrix (Fin g) (Fin g) ℝ := T.map Int.cast
  have hdiag : ∀ k : Fin g, 0 ≤ A k k := fun _ ↦ hT.2.diag_nonneg
  have hdiag_le : ∀ k : Fin g, A k k ≤ A.trace := fun k ↦
    Finset.single_le_sum (fun m _ ↦ hdiag m) (Finset.mem_univ k)
  have hsym : A j i = A i j := by simp only [A, Matrix.map_apply, hT.1.apply j i]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A i i + 2 * t * A i j + A j j := fun t ↦ by
    let v : Fin g → ℝ := fun k ↦ (if k = i then t else 0) + (if k = j then 1 else 0)
    have hv := hT.2.dotProduct_mulVec_nonneg v
    have hcalc : star v ⬝ᵥ (A *ᵥ v) = t ^ 2 * A i i + 2 * t * A i j + A j j := by
      simp only [v, star_trivial, dotProduct, mulVec, add_mul, mul_add, ite_mul, zero_mul, one_mul,
        mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hsym]; ring
    linarith
  have hij_sq : (A i j) ^ 2 ≤ A i i * A j j := by
    by_cases hii : A i i = 0
    · have hij0 : A i j = 0 := by
        by_contra hne; have hneg := hquad (-(A j j + 1) / (2 * A i j))
        have hsimp : (-(A j j + 1) / (2 * A i j)) ^ 2 * 0 +
            2 * (-(A j j + 1) / (2 * A i j)) * A i j + A j j = -1 := by
          field_simp [mul_ne_zero two_ne_zero hne]; ring
        rw [hii] at hneg; linarith
      rw [hij0, hii, zero_pow two_ne_zero, zero_mul]
    · have hii_pos : 0 < A i i := lt_of_le_of_ne (hdiag i) (Ne.symm hii)
      have hmin := hquad (-A i j / A i i)
      rw [show (-A i j / A i i) ^ 2 * A i i + 2 * (-A i j / A i i) * A i j + A j j =
          (A i i * A j j - (A i j) ^ 2) / A i i by field_simp [hii]; ring, div_nonneg_iff] at hmin
      rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have htr_eq : A.trace = (T.trace : ℝ) := by simp [A, Matrix.trace]
  have habs_R : |(T i j : ℝ)| ≤ (T.trace : ℝ) := by
    have hsq : |(T i j : ℝ)| ^ 2 ≤ (T.trace : ℝ) ^ 2 := by
      rw [sq_abs]
      exact hij_sq.trans ((mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag j)
        (le_trans (hdiag i) (hdiag_le i))).trans (by rw [htr_eq, sq]))
    nlinarith [abs_nonneg (T i j : ℝ), htr_eq ▸ hT.2.trace_nonneg]
  exact_mod_cast habs_R

private lemma trace_mul_posSemidef_nonneg {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  set U : Matrix (Fin g) (Fin g) ℝ := (hB.1.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ)
  set d : Fin g → ℝ := hB.1.eigenvalues
  have hspec : Matrix.trace (A * B) = ∑ i : Fin g, (star U * A * U) i i * d i := by
    rw [show B = U * Matrix.diagonal d * star U by
      simpa [U, d, Unitary.conjStarAlgAut_apply] using hB.1.spectral_theorem,
      show A * (U * Matrix.diagonal d * star U) = (A * (U * Matrix.diagonal d)) * star U by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show star U * (A * (U * Matrix.diagonal d)) =
        (star U * A * U) * Matrix.diagonal d by simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hspec]; exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hA.conjTranspose_mul_mul_same U).diag_nonneg (hB.eigenvalues_nonneg i)

/-- **Self-Duality of the Symmetric Positive-Semidefinite Cone**: an integral symmetric matrix `T`
is positive semidefinite iff `tr(T Y) ≥ 0` for every real positive-definite matrix `Y`. -/
theorem isPosSemidefIntMatrix_iff_forall_posDef_trace_nonneg {g : ℕ}
    {T : Matrix (Fin g) (Fin g) ℤ} (hTsymm : T.IsSymm) :
    IsPosSemidefIntMatrix T ↔
      ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef → 0 ≤ Matrix.trace (T.map Int.cast * Y) := by
  refine ⟨fun hT Y hY ↦ trace_mul_posSemidef_nonneg hT.2 hY.posSemidef, fun htr ↦ ⟨hTsymm,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by simp [hTsymm.apply i j]))
      fun x ↦ ?_⟩⟩
  change 0 ≤ x ⬝ᵥ ((T.map (Int.cast : ℤ → ℝ)) *ᵥ x)
  have hlim : ∀ ε : ℝ, 0 < ε →
      0 ≤ x ⬝ᵥ ((T.map (Int.cast : ℤ → ℝ)) *ᵥ x) + ε * (T.map (Int.cast : ℤ → ℝ)).trace := by
    intro ε hε
    have hY : (Matrix.vecMulVec x x + ε • (1 : Matrix (Fin g) (Fin g) ℝ)).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos
        ((Matrix.posSemidef_vecMulVec_self_star x).1.add (Matrix.PosDef.one.smul hε).1)
        fun v hv ↦ by
          rw [Matrix.add_mulVec, dotProduct_add]
          exact add_pos_of_nonneg_of_pos
            (by simpa [star_trivial] using
              (Matrix.posSemidef_vecMulVec_self_star x).dotProduct_mulVec_nonneg v)
            ((Matrix.PosDef.one.smul hε).dotProduct_mulVec_pos hv)
    have h1 : Matrix.trace (T.map (Int.cast : ℤ → ℝ) * Matrix.vecMulVec x x) =
        x ⬝ᵥ ((T.map (Int.cast : ℤ → ℝ)) *ᵥ x) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa [mul_add, Matrix.trace_add, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
      using htr _ hY
  by_contra hlt; push Not at hlt
  set q := x ⬝ᵥ ((T.map (Int.cast : ℤ → ℝ)) *ᵥ x); set t := (T.map (Int.cast : ℤ → ℝ)).trace
  let ε : ℝ := (-q) / (2 * (|t| + 1)); have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
  have hbd := hlim ε hε; have hden : |t| + 1 ≠ 0 := by positivity
  have hsimp : ε * (|t| + 1) = (-q) / 2 := by dsimp only [ε]; field_simp [hden]
  linarith [mul_le_mul_of_nonneg_left ((le_abs_self t).trans (by linarith : |t| ≤ |t| + 1)) hε.le]

private lemma quadratic_bounded_below_nonneg {A B C L : ℝ}
    (h : ∀ m : ℤ, L ≤ A + B * (m : ℝ) + C * (m : ℝ) ^ 2) : 0 ≤ C := by
  by_contra hC; push Not at hC
  let m : ℤ := Int.natAbs (Int.floor ((|A - L| + 1) / (-C))) + 1
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  have hm_gt : (|A - L| + 1) / (-C) < (m : ℝ) := by
    have hfl : (Int.floor ((|A - L| + 1) / (-C)) : ℝ) ≤
        ((Int.natAbs (Int.floor ((|A - L| + 1) / (-C))) : ℤ) : ℝ) := by
      exact_mod_cast (le_abs_self _).trans (by simp)
    linarith [Int.lt_floor_add_one ((|A - L| + 1) / (-C)),
      show (m : ℝ) = ((Int.natAbs (Int.floor ((|A - L| + 1) / (-C))) : ℤ) : ℝ) + 1 by simp [m]]
  have hpos := h m; have hneg := h (-m); push_cast at hneg
  have hmul : |A - L| + 1 < (-C) * (m : ℝ) := by
    have hlt := mul_lt_mul_of_pos_left hm_gt (neg_pos.mpr hC)
    rwa [mul_div_cancel₀ _ (ne_of_gt (neg_pos.mpr hC))] at hlt
  have hcm : (-C) * (m : ℝ) ≤ (-C) * (m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (neg_nonneg.mpr hC.le)
  linarith [le_abs_self (A - L)]

private lemma det_one_add_smul_vecMulVec_of_dot_eq_zero {R : Type*} [CommRing R] {g : ℕ}
    (c : R) (v w : Fin g → R) (hdot : w ⬝ᵥ v = 0) : (1 + c • Matrix.vecMulVec v w).det = 1 := by
  let B : Matrix (Fin 1) (Fin g) R := Matrix.of fun _ j ↦ w j
  let C : Matrix (Fin g) (Fin 1) R := Matrix.of fun i _ ↦ -(c * v i)
  let M : Matrix (Fin 1 ⊕ Fin g) (Fin 1 ⊕ Fin g) R := Matrix.fromBlocks 1 B C 1
  have : Invertible (1 : Matrix (Fin 1) (Fin 1) R) := invertibleOne
  have : Invertible (1 : Matrix (Fin g) (Fin g) R) := invertibleOne
  have h1 : M.det = (1 + c • Matrix.vecMulVec v w).det := by
    rw [Matrix.det_fromBlocks₁₁]; simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul]
    congr 1; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_one, B, C, Matrix.of_apply,
      smul_eq_mul, neg_mul, sub_neg_eq_add, mul_assoc]
  have hBC : B * C = 0 := Matrix.ext fun _ _ ↦ by
    simp only [B, C, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [show ∑ k : Fin g, w k * -(c * v k) = -(c * (w ⬝ᵥ v)) by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, hdot, mul_zero, neg_zero]
  exact h1.symm.trans (by
    rw [Matrix.det_fromBlocks₂₂]
    simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul, hBC, sub_zero])

private abbrev orthVec {R : Type*} [CommRing R] [StarRing R] [DecidableEq R] {g : ℕ} (hg : 2 ≤ g)
    (v : Fin g → R) : Fin g → R :=
  if v ⟨0, by omega⟩ = 0 then Pi.single ⟨0, by omega⟩ 1
  else if v ⟨1, by omega⟩ = 0 then Pi.single ⟨1, by omega⟩ 1
  else star (v ⟨1, by omega⟩) • Pi.single ⟨0, by omega⟩ 1 -
    star (v ⟨0, by omega⟩) • Pi.single ⟨1, by omega⟩ 1

private lemma orthVec_ne_zero {R : Type*} [CommRing R] [StarRing R] [DecidableEq R] [Nontrivial R]
    {g : ℕ} (hg : 2 ≤ g) (v : Fin g → R) : orthVec hg v ≠ 0 := by
  have h01 : (⟨0, by omega⟩ : Fin g) ≠ ⟨1, by omega⟩ := by intro h; cases h
  unfold orthVec; split_ifs with h0 h1
  · intro h; exact one_ne_zero (α := R) (by simpa using congrFun h ⟨0, by omega⟩)
  · intro h; exact one_ne_zero (α := R) (by simpa using congrFun h ⟨1, by omega⟩)
  · intro h; have hv := congrFun h ⟨0, by omega⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h01, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hv
    exact h1 (star_eq_zero.mp hv)

private lemma orthVec_star_dot_eq_zero {R : Type*} [CommRing R] [StarRing R] [DecidableEq R]
    {g : ℕ} (hg : 2 ≤ g) (v : Fin g → R) : star (orthVec hg v) ⬝ᵥ v = 0 := by
  unfold orthVec; split_ifs with h0 h1
  · simp [dotProduct, Pi.single_apply, apply_ite star, h0]
  · simp [dotProduct, Pi.single_apply, apply_ite star, h1]
  · simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, star_sub, star_star,
      smul_eq_mul, Pi.single_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]; ring

private lemma tendsto_floor_rat_approx (x : ℝ) :
    Tendsto (fun k : ℕ ↦ (((Int.floor (((k : ℝ) + 1) * x) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ))
      atTop (𝓝 x) := by
  have h1 : Tendsto (fun k : ℕ ↦ x - 1 / ((k : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have hcast : ∀ k : ℕ, (((Int.floor (((k : ℝ) + 1) * x) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) =
      (Int.floor (((k : ℝ) + 1) * x) : ℝ) / ((k : ℝ) + 1) := fun k ↦ by push_cast; rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · set m : ℝ := (k : ℝ) + 1; have hm : 0 < m := by positivity
    rw [hcast k, ← show (m * x - 1) / m = x - 1 / m by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (m * x)]) hm.le
  · rw [hcast k, div_le_iff₀ (by positivity)]; linarith [Int.floor_le (((k : ℝ) + 1) * x)]

private lemma ratVec_nonneg_of_intVec_nonneg {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hint : ∀ v : Fin g → ℤ, 0 ≤ (Int.cast ∘ v) ⬝ᵥ (A *ᵥ (Int.cast ∘ v)))
    (q : Fin g → ℚ) : 0 ≤ (Rat.cast ∘ q) ⬝ᵥ (A *ᵥ (Rat.cast ∘ q)) := by
  let D : ℕ := ∏ i : Fin g, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
  let v : Fin g → ℤ := fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hv_eq : (Int.cast ∘ v : Fin g → ℝ) = (D : ℝ) • (Rat.cast ∘ q) := funext fun i ↦ by
    set ki : ℕ := D / (q i).den
    have hD_cast : (D : ℝ) = ((q i).den : ℝ) * (ki : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel'
        (Finset.dvd_prod_of_mem (fun k ↦ (q k).den) (Finset.mem_univ i))).symm
    change (((q i).num * (ki : ℤ) : ℤ) : ℝ) = (D : ℝ) * ((q i : ℚ) : ℝ)
    rw [Rat.cast_def, hD_cast]; push_cast; field_simp
  have hnonneg := hint v
  rw [hv_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnonneg
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos; nlinarith [mul_pos hDR hDR]

private lemma trace_vecMulVec_quad {R : Type*} [CommRing R] [StarRing R] {g : ℕ}
    (H Y : Matrix (Fin g) (Fin g) R) (v w : Fin g → R) :
    Matrix.trace ((Matrix.vecMulVec v (star w))ᴴ * H * Matrix.vecMulVec v (star w) * Y) =
      (star v ⬝ᵥ (H *ᵥ v)) * (star w ⬝ᵥ (Y *ᵥ w)) := by
  have hE : (Matrix.vecMulVec v (star w))ᴴ * H * Matrix.vecMulVec v (star w) =
      (star v ⬝ᵥ (H *ᵥ v)) • Matrix.vecMulVec w (star w) := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec, Pi.star_apply, star_mul', star_star,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma conjTranspose_one_add_smul_expand {R : Type*} [CommRing R] [StarRing R] {g : ℕ}
    {s : R} (hs : star s = s) (H E : Matrix (Fin g) (Fin g) R) :
    (1 + s • E)ᴴ * H * (1 + s • E) = H + s • (Eᴴ * H + H * E) + (s ^ 2) • (Eᴴ * H * E) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hs,
    add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, sq, Matrix.mul_assoc]; abel

/-- **Purely Algebraic Koecher Cone-Positivity Theorem (Siegel Type C, `g ≥ 2`, arbitrary
coefficient type `M`)**: congruence `SL_g(ℤ)`-invariance plus a lower bound along one
positive-definite matrix `Y₀` forces support on positive-semidefinite symmetric matrices. -/
theorem koecher_symm_support_posSemidef {g N : ℕ} (hg : 2 ≤ g) (hN : 1 ≤ N)
    {M : Type*} [Zero M] {Y₀ : Matrix (Fin g) (Fin g) ℝ} (hY₀ : Y₀.PosDef)
    {a : Matrix (Fin g) (Fin g) ℤ → M}
    (hsymm : ∀ T, a T ≠ 0 → T.IsSymm)
    (hinv : ∀ U : Matrix (Fin g) (Fin g) ℤ, U.det = 1 →
      (∀ i j, (N : ℤ) ∣ (U - 1) i j) → ∀ T, a T ≠ 0 → a (Uᵀ * T * U) ≠ 0)
    (hbdd : ∃ L : ℝ, ∀ T, a T ≠ 0 → L ≤ Matrix.trace (T.map (Int.cast : ℤ → ℝ) * Y₀))
    {T : Matrix (Fin g) (Fin g) ℤ} (haT : a T ≠ 0) : IsPosSemidefIntMatrix T := by
  obtain ⟨L, hL⟩ := hbdd
  have hTsymm : T.IsSymm := hsymm T haT
  set A : Matrix (Fin g) (Fin g) ℝ := T.map Int.cast
  have hint : ∀ v : Fin g → ℤ, 0 ≤ (Int.cast ∘ v) ⬝ᵥ (A *ᵥ (Int.cast ∘ v)) := fun v ↦ by
    set vR : Fin g → ℝ := Int.cast ∘ v
    set wR : Fin g → ℝ := Int.cast ∘ orthVec hg v
    set E : Matrix (Fin g) (Fin g) ℝ := Matrix.vecMulVec vR (star wR)
    let B₀ : ℝ := (N : ℝ) * Matrix.trace ((Eᴴ * A + A * E) * Y₀)
    let C₀ : ℝ := (N : ℝ) ^ 2 * (vR ⬝ᵥ (A *ᵥ vR)) * (wR ⬝ᵥ (Y₀ *ᵥ wR))
    have hC₀ : 0 ≤ C₀ := quadratic_bounded_below_nonneg (A := Matrix.trace (A * Y₀)) (B := B₀)
      (C := C₀) (L := L) fun m ↦ by
        let Um : Matrix (Fin g) (Fin g) ℤ :=
          1 + ((N : ℤ) * m) • Matrix.vecMulVec v (orthVec hg v)
        have hdet : Um.det = 1 := det_one_add_smul_vecMulVec_of_dot_eq_zero _ v _
          (by simpa using orthVec_star_dot_eq_zero hg v)
        have hdvd : ∀ i j, (N : ℤ) ∣ (Um - 1) i j := fun i j ↦ by
          rw [add_sub_cancel_left]
          exact ⟨m * Matrix.vecMulVec v (orthVec hg v) i j, by simp [mul_assoc]⟩
        have hstep := hL (Umᵀ * T * Um) (hinv Um hdet hdvd T haT)
        have hUmR : Um.map (Int.cast : ℤ → ℝ) = 1 + ((N : ℝ) * (m : ℝ)) • E :=
          Matrix.ext fun i j ↦ by
            simp only [Um, E, vR, wR, star_trivial, Matrix.map_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Function.comp_apply]
            split_ifs <;> simp [smul_eq_mul, mul_assoc]
        have hmap : (Umᵀ * T * Um).map (Int.cast : ℤ → ℝ) =
            (Um.map Int.cast)ᴴ * A * Um.map Int.cast :=
          Matrix.ext fun _ _ ↦ by simp [A, Matrix.mul_apply]
        have hquad : Matrix.trace ((Eᴴ * A * E) * Y₀) =
            (vR ⬝ᵥ (A *ᵥ vR)) * (wR ⬝ᵥ (Y₀ *ᵥ wR)) := by
          simpa [E, star_trivial] using trace_vecMulVec_quad A Y₀ vR wR
        rw [hmap, hUmR, conjTranspose_one_add_smul_expand (star_trivial _) A E, add_mul, add_mul,
          Matrix.trace_add, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hquad] at hstep
        have heq : Matrix.trace (A * Y₀) + (N : ℝ) * (m : ℝ) * Matrix.trace ((Eᴴ * A + A * E) * Y₀)
            + ((N : ℝ) * (m : ℝ)) ^ 2 * (vR ⬝ᵥ (A *ᵥ vR) * (wR ⬝ᵥ (Y₀ *ᵥ wR))) =
            Matrix.trace (A * Y₀) + B₀ * (m : ℝ) + C₀ * (m : ℝ) ^ 2 := by dsimp only [B₀, C₀]; ring
        rwa [heq] at hstep
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_ne : wR ≠ 0 := fun hw0 ↦
      orthVec_ne_zero hg v (funext fun i ↦ Int.cast_eq_zero.mp (congrFun hw0 i))
    have hwY_pos : 0 < wR ⬝ᵥ (Y₀ *ᵥ wR) := by simpa using hY₀.dotProduct_mulVec_pos hw_ne
    exact nonneg_of_mul_nonneg_right
      ((show C₀ = ((N : ℝ) ^ 2 * (wR ⬝ᵥ (Y₀ *ᵥ wR))) * (vR ⬝ᵥ (A *ᵥ vR)) by
        dsimp only [C₀]; ring) ▸ hC₀) (mul_pos (by positivity) hwY_pos)
  refine ⟨hTsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by simp [hTsymm.apply i j]))
    fun x ↦ ?_⟩
  change 0 ≤ x ⬝ᵥ (A *ᵥ x)
  let qSeq : ℕ → Fin g → ℚ := fun k i ↦
    (Int.floor (((k : ℝ) + 1) * x i) : ℚ) / ((k : ℚ) + 1)
  have htend : Tendsto (fun k : ℕ ↦ (Rat.cast ∘ qSeq k) ⬝ᵥ (A *ᵥ (Rat.cast ∘ qSeq k)))
      atTop (𝓝 (x ⬝ᵥ (A *ᵥ x))) := by
    simp_rw [show ∀ v : Fin g → ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin g, ∑ j : Fin g, v i * (A i j * v j)
      from fun _ ↦ by simp [dotProduct, mulVec, Finset.mul_sum]]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      (tendsto_floor_rat_approx (x i)).mul (tendsto_const_nhds.mul (tendsto_floor_rat_approx (x j)))
  exact ge_of_tendsto' htend fun k ↦ ratVec_nonneg_of_intVec_nonneg hint (qSeq k)

/-- **Purely Algebraic Koecher Cone-Positivity Theorem (Unitary Type A over `ℤ[i]`, `g ≥ 2`,
arbitrary coefficient type `M`)**: congruence `SL_g(ℤ[i])`-invariance plus a lower bound along one
positive-definite Hermitian matrix `Y₀` forces support on positive-semidefinite Hermitian
matrices. -/
theorem koecher_hermitian_support_posSemidef {g N : ℕ} (hg : 2 ≤ g) (hN : 1 ≤ N)
    {M : Type*} [Zero M] {Y₀ : Matrix (Fin g) (Fin g) ℂ} (hY₀ : Y₀.PosDef)
    {a : Matrix (Fin g) (Fin g) GaussianInt → M}
    (hherm : ∀ H, a H ≠ 0 → (H.map GaussianInt.toComplex).IsHermitian)
    (hinv : ∀ U : Matrix (Fin g) (Fin g) GaussianInt, U.det = 1 →
      (∀ i j, (N : GaussianInt) ∣ (U - 1) i j) → ∀ H, a H ≠ 0 → a (Uᴴ * H * U) ≠ 0)
    (hbdd : ∃ L : ℝ, ∀ H, a H ≠ 0 →
      L ≤ (Matrix.trace (H.map GaussianInt.toComplex * Y₀)).re)
    {H : Matrix (Fin g) (Fin g) GaussianInt} (haH : a H ≠ 0) : IsPosSemidefGaussianMatrix H := by
  obtain ⟨L, hL⟩ := hbdd
  set HC : Matrix (Fin g) (Fin g) ℂ := H.map GaussianInt.toComplex
  have hH : HC.IsHermitian := hherm H haH
  have hgauss : ∀ v : Fin g → GaussianInt,
      0 ≤ (star (fun i ↦ GaussianInt.toComplex (v i)) ⬝ᵥ
        (HC *ᵥ fun i ↦ GaussianInt.toComplex (v i))).re := fun v ↦ by
    let vC : Fin g → ℂ := fun i ↦ GaussianInt.toComplex (v i)
    let wC : Fin g → ℂ := fun i ↦ GaussianInt.toComplex (orthVec hg v i)
    let EC : Matrix (Fin g) (Fin g) ℂ := Matrix.vecMulVec vC (star wC)
    have hvH_im := Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm vC vC)
    have hwY_im := Complex.conj_eq_iff_im.mp (hY₀.1.star_dotProduct_mulVec_comm wC wC)
    let B₀ : ℝ := (N : ℝ) * (Matrix.trace ((ECᴴ * HC + HC * EC) * Y₀)).re
    let C₀ : ℝ := (N : ℝ) ^ 2 * (star vC ⬝ᵥ (HC *ᵥ vC)).re * (star wC ⬝ᵥ (Y₀ *ᵥ wC)).re
    have hC₀ : 0 ≤ C₀ := quadratic_bounded_below_nonneg (A := (Matrix.trace (HC * Y₀)).re)
      (B := B₀) (C := C₀) (L := L) fun m ↦ by
        let Um : Matrix (Fin g) (Fin g) GaussianInt :=
          1 + (((N : ℤ) * m : ℤ) : GaussianInt) • Matrix.vecMulVec v (star (orthVec hg v))
        have hdet : Um.det = 1 :=
          det_one_add_smul_vecMulVec_of_dot_eq_zero _ v _ (orthVec_star_dot_eq_zero hg v)
        have hdvd : ∀ i j, (N : GaussianInt) ∣ (Um - 1) i j := fun i j ↦ by
          rw [add_sub_cancel_left]
          exact ⟨(m : GaussianInt) * Matrix.vecMulVec v (star (orthVec hg v)) i j,
            by simp [mul_assoc]⟩
        have hstep := hL (Umᴴ * H * Um) (hinv Um hdet hdvd H haH)
        let UC : Matrix (Fin g) (Fin g) ℂ := Um.map GaussianInt.toComplex
        have hUC_eq : UC = 1 + (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) • EC := Matrix.ext fun i j ↦ by
          simp only [UC, Um, EC, vC, wC, Matrix.map_apply, map_add, Matrix.add_apply,
            Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Complex.star_def]
          by_cases hij : i = j
          · subst hij; simp [GaussianInt.toComplex_star]
          · simp [hij, GaussianInt.toComplex_star]
        have hmap : (Umᴴ * H * Um).map GaussianInt.toComplex = UCᴴ * HC * UC :=
          Matrix.ext fun i j ↦ by
            simp only [UC, HC, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              map_sum, map_mul, GaussianInt.toComplex_star, Complex.star_def]
        have htr_re : (Matrix.trace ((UCᴴ * HC * UC) * Y₀)).re =
            (Matrix.trace (HC * Y₀)).re + B₀ * (m : ℝ) + C₀ * (m : ℝ) ^ 2 := by
          rw [hUC_eq, conjTranspose_one_add_smul_expand
            (by rw [Complex.star_def, Complex.conj_ofReal]) HC EC, add_mul, add_mul,
            Matrix.trace_add, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            trace_vecMulVec_quad HC Y₀ vC wC, Complex.add_re, Complex.add_re,
            Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.mul_re,
            hvH_im, hwY_im]
          dsimp only [B₀, C₀]; ring
        rwa [hmap, htr_re] at hstep
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwC_ne : wC ≠ 0 := fun hw0 ↦ orthVec_ne_zero hg v <| funext fun i ↦
      GaussianInt.toComplex_inj.mp (by simpa [wC] using congrFun hw0 i)
    exact nonneg_of_mul_nonneg_right
      ((show C₀ = ((N : ℝ) ^ 2 * (star wC ⬝ᵥ (Y₀ *ᵥ wC)).re) * (star vC ⬝ᵥ (HC *ᵥ vC)).re by
        dsimp only [C₀]; ring) ▸ hC₀) (mul_pos (by positivity) (hY₀.re_dotProduct_pos hwC_ne))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)).symm⟩
  let gSeq : ℕ → Fin g → GaussianInt := fun k i ↦
    ⟨Int.floor (((k : ℝ) + 1) * (z i).re), Int.floor (((k : ℝ) + 1) * (z i).im)⟩
  let zSeq : ℕ → Fin g → ℂ := fun k i ↦ (((k : ℂ) + 1)⁻¹) * GaussianInt.toComplex (gSeq k i)
  have hzSeq_nonneg : ∀ k : ℕ, 0 ≤ (star (zSeq k) ⬝ᵥ (HC *ᵥ zSeq k)).re := fun k ↦ by
    rw [show zSeq k = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • fun i ↦ GaussianInt.toComplex (gSeq k i) from
      funext fun _ ↦ by simp [zSeq], mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hgauss (gSeq k))
  have hz_coord : ∀ i : Fin g, Tendsto (fun k : ℕ ↦ zSeq k i) atTop (𝓝 (z i)) := fun i ↦ by
    simp_rw [show ∀ k : ℕ, zSeq k i =
        ((((Int.floor (((k : ℝ) + 1) * (z i).re) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) : ℂ) + Complex.I *
        ((((Int.floor (((k : ℝ) + 1) * (z i).im) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) : ℂ) from
      fun k ↦ by simp only [zSeq, gSeq, GaussianInt.toComplex_def']; push_cast; ring]
    simpa [mul_comm Complex.I, Complex.re_add_im] using
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_rat_approx (z i).re)).add
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_rat_approx (z i).im)))
  have htend : Tendsto (fun k : ℕ ↦ (star (zSeq k) ⬝ᵥ (HC *ᵥ zSeq k)).re) atTop
      (𝓝 (star z ⬝ᵥ (HC *ᵥ z)).re) := (Complex.continuous_re.tendsto _).comp <| by
    simp_rw [show ∀ u : Fin g → ℂ, star u ⬝ᵥ (HC *ᵥ u) =
      ∑ i : Fin g, ∑ j : Fin g, star (u i) * (HC i j * u j) from
        fun _ ↦ by simp [dotProduct, mulVec, Finset.mul_sum]]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((continuous_star.tendsto _).comp (hz_coord i)).mul (tendsto_const_nhds.mul (hz_coord j))
  exact ge_of_tendsto' htend hzSeq_nonneg

end PelCodimAndConeSupport

/-! ## Section 4: Closed Ground Realizations (`g = 2` Siegel and `U(2, 2)`) -/

section GroundRealizations

/-- Compatibility `(algebraMap A K).comp (algebraMap R₀ A) = algebraMap R₀ K`, independent of
`SMul` instances (avoiding `IsScalarTower` diamonds over `FractionRing A`). -/
class AlgebraMapTower (R₀ A K : Type*) [CommSemiring R₀] [CommSemiring A] [CommSemiring K]
    [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] : Prop where
  /-- The algebra map `R₀ →+* K` factors through `A`. -/
  algebraMap_comp : (algebraMap A K).comp (algebraMap R₀ A) = algebraMap R₀ K

instance {R₀ A K : Type*} [CommSemiring R₀] [CommSemiring A] [CommSemiring K]
    [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [Subsingleton (R₀ →+* K)] :
    AlgebraMapTower R₀ A K := ⟨Subsingleton.elim _ _⟩

instance (priority := low) {R₀ A K : Type*} [CommSemiring R₀] [CommSemiring A] [CommSemiring K]
    [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [IsScalarTower R₀ A K] :
    AlgebraMapTower R₀ A K := ⟨(IsScalarTower.algebraMap_eq R₀ A K).symm⟩

/-- Direct `R₀`-subalgebra image `Set.range (algebraMap A K)` inside a fraction field `K`,
preserving the ambient `[Algebra R₀ K]` instance without `restrictScalars`. -/
@[expose] def rangeSubalgebra (R₀ A K : Type*) [CommRing R₀] [CommRing A] [Field K]
    [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [AlgebraMapTower R₀ A K] : Subalgebra R₀ K where
  carrier := Set.range (algebraMap A K)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  algebraMap_mem' r := ⟨algebraMap R₀ A r,
    congrArg (fun f : R₀ →+* K ↦ f r) (AlgebraMapTower.algebraMap_comp (R₀ := R₀) (A := A))⟩

/-- Canonical ring isomorphism identifying an `R₀`-algebra `A` with its image
`rangeSubalgebra R₀ A K` inside any fraction field `K`. -/
@[expose] noncomputable def rangeRingEquiv (R₀ A K : Type*) [CommRing R₀] [CommRing A]
    [Field K] [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [IsFractionRing A K]
    [AlgebraMapTower R₀ A K] : A ≃+* rangeSubalgebra R₀ A K :=
  RingEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨algebraMap A K a, ⟨a, rfl⟩⟩, map_one' := Subtype.ext (map_one _),
       map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b), map_zero' := Subtype.ext (map_zero _),
       map_add' := fun a b ↦ Subtype.ext (map_add _ a b) } : A →+* rangeSubalgebra R₀ A K)
    ⟨fun _ _ h ↦ IsFractionRing.injective A K (congrArg Subtype.val h),
      fun ⟨_, ⟨a, ha⟩⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- Canonical single-chart bundle cover attached to an `R₀`-algebra `A` inside any
fraction field `K` with boundary ideal `J ⊂ A`. -/
@[expose] noncomputable def affineChartCover (R₀ A K : Type*) [CommRing R₀] [CommRing A]
    [Field K] [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [IsFractionRing A K]
    [AlgebraMapTower R₀ A K] (J : Ideal A) : ToroidalBundleCover R₀ K Unit 1 where
  chart := fun _ ↦ rangeSubalgebra R₀ A K
  boundaryIdeal := fun _ ↦ Ideal.map (rangeRingEquiv R₀ A K).toRingHom J
  cocycle := fun _ _ ↦ 1

private lemma isNormalNoetherianCover_affineChartCover {R₀ A K : Type*} [CommRing R₀] [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra R₀ A]
    [Algebra R₀ K] [Algebra A K] [IsFractionRing A K] [AlgebraMapTower R₀ A K] (J : Ideal A) :
    IsNormalNoetherianCover (affineChartCover R₀ A K J) := fun i ↦ by
  let e : A ≃+* ((affineChartCover R₀ A K J).chart i) := rangeRingEquiv R₀ A K
  have hnoeth : IsNoetherianRing ((affineChartCover R₀ A K J).chart i) :=
    isNoetherianRing_of_ringEquiv A e
  have hfrac : IsFractionRing ((affineChartCover R₀ A K J).chart i) K :=
    { map_units := fun ⟨s, hs⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero hs (Subtype.ext h0)
      surj := fun z ↦ by
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
        have hbnzd : (⟨algebraMap A K b, ⟨b, rfl⟩⟩ : (affineChartCover R₀ A K J).chart i) ∈
            nonZeroDivisors ((affineChartCover R₀ A K J).chart i) :=
          mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero b.2 <|
            IsFractionRing.injective A K ((congrArg Subtype.val h).trans (map_zero _).symm)
        exact ⟨⟨⟨algebraMap A K a, ⟨a, rfl⟩⟩, ⟨⟨algebraMap A K b, ⟨b, rfl⟩⟩, hbnzd⟩⟩, hab⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa using Subtype.ext h⟩ }
  have hic : IsIntegrallyClosed ((affineChartCover R₀ A K J).chart i) :=
    (isIntegrallyClosed_iff K).mpr fun {x} ⟨p, hpmon, hpeval⟩ ↦ by
      have hintA : IsIntegral A x := ⟨p.map e.symm.toRingHom, hpmon.map _, by
        rw [Polynomial.eval₂_map, show (algebraMap A K).comp e.symm.toRingHom =
            algebraMap ((affineChartCover R₀ A K J).chart i) K by
          ext s; change (e (e.symm s) : K) = (s : K); simp]; exact hpeval⟩
      obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp inferInstance hintA
      exact ⟨⟨x, ⟨a, ha⟩⟩, rfl⟩
  exact ⟨hnoeth, hic, hfrac⟩

private lemma hasBoundaryCodimGeTwo_affineChartCover {R₀ A K : Type*} [CommRing R₀] [CommRing A]
    [Field K] [Algebra R₀ A] [Algebra R₀ K] [Algebra A K] [IsFractionRing A K]
    [AlgebraMapTower R₀ A K] {J : Ideal A} (hJ : 2 ≤ J.height) :
    HasBoundaryCodimGeTwo (affineChartCover R₀ A K J) := fun _ ↦ by
  change 2 ≤ (Ideal.map (rangeRingEquiv R₀ A K) J).height; rw [RingEquiv.height_map]; exact hJ

/-- Height-`2` boundary ideal `(X₀, X₁)` in the normal integral surface `ℚ[X₀, X₁]`. -/
@[expose] noncomputable def siegelTwoBoundaryIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

private lemma siegelTwoBoundaryIdeal_height_ge_two : 2 ≤ siegelTwoBoundaryIdeal.height := by
  let φ₁ : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id ℚ)) ![0, Polynomial.X]
  let p₁ : Ideal (MvPolynomial (Fin 2) ℚ) := RingHom.ker φ₁
  let p₂ : Ideal (MvPolynomial (Fin 2) ℚ) := RingHom.ker (MvPolynomial.eval (![0, 0] : Fin 2 → ℚ))
  have : p₁.IsPrime := RingHom.ker_isPrime _; have : p₂.IsPrime := RingHom.ker_isPrime _
  have hbot_lt_p₁ : (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) < p₁ :=
    bot_lt_iff_ne_bot.mpr fun hbot ↦ MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2) <|
      (Ideal.mem_bot (R := MvPolynomial (Fin 2) ℚ)).mp (hbot ▸ (by simp [p₁, φ₁]))
  have hcomp_eval : ∀ g : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.eval (![0, 0] : Fin 2 → ℚ) g = Polynomial.eval 0 (φ₁ g) := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ₁]
    | add u v hu hv => simp [map_add, hu, hv]
    | mul_X u i hu => fin_cases i <;> simp [φ₁, hu]
  have hp₁_lt_p₂ : p₁ < p₂ := lt_of_le_of_ne
    (fun f hf ↦ by
      change MvPolynomial.eval ![0, 0] f = 0; rw [hcomp_eval f, hf, Polynomial.eval_zero])
    fun heq ↦ by
      have hX1 : MvPolynomial.X (1 : Fin 2) ∈ p₁ := heq ▸ (by simp [p₂] : MvPolynomial.X 1 ∈ p₂)
      simp [p₁, φ₁] at hX1
  have hJ_eq : siegelTwoBoundaryIdeal = p₂ := le_antisymm
    (Ideal.span_le.mpr <| by rintro f (rfl | rfl) <;> simp [p₂]) fun f hf ↦ by
      have hdecomp : ∀ g : MvPolynomial (Fin 2) ℚ,
          g - MvPolynomial.C (MvPolynomial.eval ![0, 0] g) ∈ siegelTwoBoundaryIdeal := fun g ↦ by
        induction g using MvPolynomial.induction_on with
        | C a => simp
        | add u v hu hv => convert Ideal.add_mem _ hu hv using 1; simp [map_add]; ring
        | mul_X u i _ =>
          have hXi : MvPolynomial.X i ∈ siegelTwoBoundaryIdeal := by
            fin_cases i <;> exact Ideal.subset_span (by simp)
          have h0 : (![0, 0] : Fin 2 → ℚ) i = 0 := by fin_cases i <;> rfl
          simpa [map_mul, MvPolynomial.eval_X, h0] using Ideal.mul_mem_left _ u hXi
      simpa [show MvPolynomial.eval (![0, 0] : Fin 2 → ℚ) f = 0 from hf] using hdecomp f
  rw [hJ_eq]
  have h1 : (1 : ℕ∞) ≤ p₁.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_p₁
  exact (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hp₁_lt_p₂)

/-- Concrete positive-definite `2 × 2` Siegel Gram matrix `[[2, 1], [1, 2]]`. -/
@[expose] def siegelTwoGramMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 2]]

/-- **Ground Realization 1 (Genus `g = 2` Siegel Koecher Check)**: closed `0`-binder realization
verifying `codim = 2`, the full Algebraic Hartogs Koecher isomorphism on `ℚ[X₀, X₁] \ V(X₀, X₁)`,
and positive-semidefiniteness of `siegelTwoGramMatrix`. -/
theorem siegelGenusTwo_koecher_ground_realization :
    let C := affineChartCover ℚ (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) siegelTwoBoundaryIdeal
    siegelVarietyDim 2 = 3 ∧ siegelMinBoundaryCodim 2 = 2 ∧
      IsNormalNoetherianCover C ∧ HasBoundaryCodimGeTwo C ∧
      Function.Bijective (koecherRestrictionMap C) ∧
      IsPosSemidefIntMatrix siegelTwoGramMatrix := by
  intro C
  have : IsIntegrallyClosed (MvPolynomial (Fin 2) ℚ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hnorm : IsNormalNoetherianCover C := isNormalNoetherianCover_affineChartCover _
  have hcodim : HasBoundaryCodimGeTwo C :=
    hasBoundaryCodimGeTwo_affineChartCover siegelTwoBoundaryIdeal_height_ge_two
  have hpsd : IsPosSemidefIntMatrix siegelTwoGramMatrix := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [siegelTwoGramMatrix])) fun x ↦ ?_⟩
    change 0 ≤ x ⬝ᵥ ((siegelTwoGramMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x)
    simp only [siegelTwoGramMatrix, dotProduct, mulVec, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ⟨by decide, rfl, hnorm, hcodim, koecherRestrictionMap_bijective C hnorm hcodim, hpsd⟩

/-- Height-`2` mixed-characteristic boundary ideal `(3, X)` in the arithmetic surface `ℤ[X]`. -/
@[expose] noncomputable def arithSurfaceBoundaryIdeal : Ideal (Polynomial ℤ) :=
  Ideal.span {(3 : Polynomial ℤ), Polynomial.X}

private lemma arithSurfaceBoundaryIdeal_height_ge_two :
    2 ≤ arithSurfaceBoundaryIdeal.height := by
  let p₁ : Ideal (Polynomial ℤ) := RingHom.ker (Polynomial.evalRingHom (0 : ℤ))
  have : p₁.IsPrime := RingHom.ker_isPrime _
  have hmem_J : ∀ f : Polynomial ℤ,
      f ∈ arithSurfaceBoundaryIdeal ↔ (3 : ℤ) ∣ Polynomial.eval 0 f := fun f ↦
    ⟨fun hf ↦ Submodule.span_induction
        (fun g hg ↦ by rcases hg with rfl | rfl <;> simp [Polynomial.eval_ofNat])
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [Polynomial.eval_add]; exact dvd_add ha hb)
        (fun _ _ _ hb ↦ by rw [smul_eq_mul, Polynomial.eval_mul]; exact dvd_mul_of_dvd_right hb _)
        hf,
      fun ⟨k, hk⟩ ↦ by
        obtain ⟨q, hq⟩ : Polynomial.X ∣ f - Polynomial.C (Polynomial.eval 0 f) :=
          Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])
        have hC : Polynomial.C (Polynomial.eval 0 f) = Polynomial.C k * (3 : Polynomial ℤ) := by
          rw [hk, map_mul, mul_comm]; norm_num
        rw [show f = Polynomial.C (Polynomial.eval 0 f) + Polynomial.X * q by linear_combination hq,
          hC, mul_comm Polynomial.X q]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))⟩
  have hJ_prime : arithSurfaceBoundaryIdeal.IsPrime :=
    ⟨fun htop ↦ by
      have h1 : (3 : ℤ) ∣ Polynomial.eval 0 (1 : Polynomial ℤ) :=
        (hmem_J 1).mp (htop ▸ Submodule.mem_top)
      rw [Polynomial.eval_one] at h1; omega,
     fun {f g} hfg ↦ by
      rw [hmem_J, Polynomial.eval_mul] at hfg
      have hnat : 3 ∣ (Polynomial.eval 0 f).natAbs * (Polynomial.eval 0 g).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hfg
      exact (Nat.prime_three.dvd_mul.mp hnat).imp
        (fun h ↦ (hmem_J f).mpr (Int.ofNat_dvd_left.mpr h))
        (fun h ↦ (hmem_J g).mpr (Int.ofNat_dvd_left.mpr h))⟩
  have hbot_lt_p₁ : (⊥ : Ideal (Polynomial ℤ)) < p₁ :=
    bot_lt_iff_ne_bot.mpr fun hbot ↦ Polynomial.X_ne_zero <|
      (Ideal.mem_bot (R := Polynomial ℤ)).mp (hbot ▸ (by simp [p₁] : Polynomial.X ∈ p₁))
  have hp₁_lt_J : p₁ < arithSurfaceBoundaryIdeal := lt_of_le_of_ne
    (fun f hf ↦ (hmem_J f).mpr (by rw [show Polynomial.eval 0 f = 0 from hf]; exact dvd_zero 3))
    fun heq ↦ by
      have h3 : (3 : Polynomial ℤ) ∈ p₁ := heq ▸ Ideal.subset_span (by simp)
      change Polynomial.eval 0 (3 : Polynomial ℤ) = 0 at h3; norm_num at h3
  have h1 : (1 : ℕ∞) ≤ p₁.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_p₁
  exact (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hp₁_lt_J)

/-- Concrete positive-definite `2 × 2` Hermitian matrix `[[2, 1+i], [1-i, 2]]` over `ℤ[i]`. -/
@[expose] def unitaryTwoHermMatrix : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of ![![⟨2, 0⟩, ⟨1, 1⟩], ![⟨1, -1⟩, ⟨2, 0⟩]]

/-- **Ground Realization 2 (`U(2, 2)` Witt-Index-2 & Mixed-Characteristic Hartogs Check)**: closed
`0`-binder realization verifying `U(2, 2)` invariants (`dim = 4`, minimal boundary codim `3 ≥ 2`,
Witt index `min 2 2 = 2` matching rank-`2` Hermitian cusps), the mixed-characteristic Hartogs
isomorphism on `ℤ[X] \ V(3, X)`, and `IsPosSemidefGaussianMatrix unitaryTwoHermMatrix`. -/
theorem unitaryTwoTwo_koecher_ground_realization :
    let C := affineChartCover ℤ (Polynomial ℤ)
      (FractionRing (Polynomial ℤ)) arithSurfaceBoundaryIdeal
    unitaryVarietyDim 2 2 = 4 ∧ unitaryMinBoundaryCodim 2 2 = 3 ∧
      2 ≤ unitaryMinBoundaryCodim 2 2 ∧ min (2 : ℕ) 2 = 2 ∧
      IsNormalNoetherianCover C ∧ HasBoundaryCodimGeTwo C ∧
      Function.Bijective (koecherRestrictionMap C) ∧
      IsPosSemidefGaussianMatrix unitaryTwoHermMatrix := by
  intro C
  have : IsIntegrallyClosed (Polynomial ℤ) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hnorm : IsNormalNoetherianCover C := isNormalNoetherianCover_affineChartCover _
  have hcodim : HasBoundaryCodimGeTwo C :=
    hasBoundaryCodimGeTwo_affineChartCover arithSurfaceBoundaryIdeal_height_ge_two
  have hHerm : (unitaryTwoHermMatrix.map GaussianInt.toComplex).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryTwoHermMatrix, GaussianInt.toComplex_def']
  have hpsd : IsPosSemidefGaussianMatrix unitaryTwoHermMatrix := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (Complex.conj_eq_iff_im.mp (hHerm.star_dotProduct_mulVec_comm z z)).symm⟩
    simp only [unitaryTwoHermMatrix, dotProduct, mulVec, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.star_apply, Complex.star_def, GaussianInt.toComplex_def', Int.cast_ofNat, Int.cast_one,
      Int.cast_neg, Int.cast_zero, zero_mul, add_zero, one_mul, neg_mul, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [sq_nonneg ((z 0).re + (z 1).re - (z 1).im),
      sq_nonneg ((z 0).im + (z 1).re + (z 1).im), sq_nonneg (z 0).re, sq_nonneg (z 0).im]
  exact ⟨by decide, by decide, two_le_unitaryMinBoundaryCodim (by decide) (by decide) (by decide),
    rfl, hnorm, hcodim, koecherRestrictionMap_bijective C hnorm hcodim, hpsd⟩

end GroundRealizations

/-! ## Section 5: Sharpness Counterexamples (Codimension-1 and Non-Normal Failures) -/

section SharpnessCounterexamples

/-- **Sharpness 1 (Genus `g = 1` Modular Curve Codimension-1 Failure)**: for `g = 1`
(`codim = 1 < 2`), on the smooth cusp neighborhood `Spec ℚ[q]` with height-`1` boundary ideal
`J = (q)`, the meromorphic function `q⁻¹` is regular on `Spec ℚ[q] \ V(q)` yet fails to extend
across `q = 0`, so `koecherRestrictionMap` is NOT surjective. -/
theorem modularCurve_codimOne_koecher_failure :
    let J : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
    let C := affineChartCover ℚ (Polynomial ℚ) (FractionRing (Polynomial ℚ)) J
    let qInv : FractionRing (Polynomial ℚ) := (algebraMap (Polynomial ℚ) _ Polynomial.X)⁻¹
    siegelMinBoundaryCodim 1 = 1 ∧ unitaryMinBoundaryCodim 1 1 = 1 ∧ J.height = 1 ∧
      qInv ∈ regularOnOpen (Polynomial ℚ) (FractionRing (Polynomial ℚ)) J ∧
      (∀ f : Polynomial ℚ, algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) f ≠ qInv) ∧
      ¬ Function.Surjective (koecherRestrictionMap C) := by
  intro J C qInv
  have hX_ne : (Polynomial.X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
  have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial ℚ) := Polynomial.not_isUnit_X
  have hht : J.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hX_ne)
      hX_nu
  have hXK_ne : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff).not.mpr hX_ne
  have hqInv_reg : qInv ∈ regularOnOpen (Polynomial ℚ) (FractionRing (Polynomial ℚ)) J :=
    fun p _ hJp ↦ ⟨Polynomial.X, fun hX ↦ hJp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX)),
      1, by rw [map_one, mul_inv_cancel₀ hXK_ne]⟩
  have hqInv_not_poly :
      ∀ f : Polynomial ℚ, algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) f ≠ qInv :=
    fun f hf ↦ hX_nu (isUnit_iff_exists_inv.mpr ⟨f,
      IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) <| by
        rw [map_mul, hf, mul_inv_cancel₀ hXK_ne, map_one]⟩)
  have hnot_surj : ¬ Function.Surjective (koecherRestrictionMap C) := fun hsurj ↦ by
    let s : Unit → Fin 1 → FractionRing (Polynomial ℚ) := fun _ _ ↦ qInv
    have hs_open : s ∈ openSections C :=
      ⟨fun _ _ p _ hJp ↦ ⟨rangeRingEquiv ℚ (Polynomial ℚ)
          (FractionRing (Polynomial ℚ)) Polynomial.X,
          fun hm ↦ hJp (Ideal.map_le_iff_le_comap.mpr
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))),
          1, mul_inv_cancel₀ hXK_ne⟩,
        fun _ _ ↦ by ext a; simp [C, affineChartCover, s]⟩
    obtain ⟨⟨⟨t, htC⟩⟩, ht_eq⟩ := hsurj ⟨⟨s, hs_open⟩⟩
    obtain ⟨f, hf⟩ : t () 0 ∈ rangeSubalgebra ℚ (Polynomial ℚ) (FractionRing (Polynomial ℚ)) :=
      htC.1 () 0
    exact hqInv_not_poly f
      (hf.trans (congrFun (congrFun (congrArg (fun u ↦ u.toSubtype.1) ht_eq) ()) 0))
  exact ⟨rfl, rfl, hht, hqInv_reg, hqInv_not_poly, hnot_surj⟩

/-- **Sharpness 2 (Arithmetic Codimension-1 Failure at a Single Prime)**: on `ℤ` with height-`1`
prime ideal `(2)`, `1/2 ∈ ℚ` is regular outside `(2)` yet does not belong to `ℤ`. -/
theorem arithPrimeDivisor_codimOne_failure :
    let J : Ideal ℤ := Ideal.span {(2 : ℤ)}
    J.height = 1 ∧ (1 / 2 : ℚ) ∈ regularOnOpen ℤ ℚ J ∧
      ∀ n : ℤ, algebraMap ℤ ℚ n ≠ (1 / 2 : ℚ) := by
  intro J
  refine ⟨Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (by decide)) (by rw [Int.isUnit_iff]; omega),
    fun p _ hJp ↦ ⟨2, fun h2 ↦ hJp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)),
      1, by norm_num⟩,
    fun n hn ↦ by
      have h2n : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith [show (n : ℚ) = 1 / 2 from hn] :
        (2 * n : ℚ) = 1)
      omega⟩

/-- Non-normal pinched plane subalgebra `A = {f ∈ ℚ[Y][X] | (coeff_X^1 f)(0) = 0}` inside
`ℚ[Y][X]`: `X` is integral over `A` (`X² ∈ A`) yet `X ∉ A`. -/
@[expose] noncomputable def pinchedPlaneSubalgebra : Subalgebra ℚ (Polynomial (Polynomial ℚ)) where
  carrier := {f | (f.coeff 1).eval 0 = 0}
  mul_mem' := fun {f g} hf hg ↦ by
    change ((f * g).coeff 1).eval 0 = 0
    rw [Polynomial.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide), Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      show (f.coeff 1).eval 0 = 0 from hf, show (g.coeff 1).eval 0 = 0 from hg]; ring
  add_mem' := fun {f g} hf hg ↦ by
    change ((f + g).coeff 1).eval 0 = 0; rw [Polynomial.coeff_add, Polynomial.eval_add, hf, hg]
    exact add_zero 0
  algebraMap_mem' := fun q ↦ by change ((Polynomial.C (Polynomial.C q)).coeff 1).eval 0 = 0; simp

/-- **Sharpness 3 (Normality Necessity in Codimension `≥ 2`)**: on the Noetherian non-normal
pinched plane `A = pinchedPlaneSubalgebra` with fraction field `K = Frac(ℚ[Y][X])`, the ideal
`J = (X², Y)` has `2 ≤ J.height`, yet `X ∈ K` is regular outside `J` and does not belong to `A`. -/
theorem nonNormalPinchedPlane_hartogs_failure :
    let A := pinchedPlaneSubalgebra
    let x2 : A := ⟨Polynomial.X ^ 2, by
      change ((Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 1).eval 0 = 0; simp⟩
    let y1 : A := ⟨Polynomial.C Polynomial.X, by
      change ((Polynomial.C (Polynomial.X : Polynomial ℚ)).coeff 1).eval 0 = 0; simp⟩
    let J : Ideal A := Ideal.span {x2, y1}
    let K := FractionRing (Polynomial (Polynomial ℚ))
    let x0K : K := algebraMap (Polynomial (Polynomial ℚ)) K Polynomial.X
    IsNoetherianRing A ∧ IsFractionRing A K ∧ 2 ≤ J.height ∧ ¬ IsIntegrallyClosed A ∧
      x0K ∈ regularOnOpen A K J ∧ ∀ a : A, algebraMap A K a ≠ x0K := by
  intro A x2 y1 J K x0K
  have hX0_not_A : (Polynomial.X : Polynomial (Polynomial ℚ)) ∉ A := fun hm ↦ by
    have h1 : ((Polynomial.X : Polynomial (Polynomial ℚ)).coeff 1).eval 0 = 0 := hm; simp at h1
  have hmulX2_mem : ∀ u : Polynomial (Polynomial ℚ), u * Polynomial.X ^ 2 ∈ A := fun u ↦ by
    change ((u * Polynomial.X ^ 2).coeff 1).eval 0 = 0
    rw [mul_comm, Polynomial.coeff_X_pow_mul']; simp
  have hC_A : ∀ p : Polynomial ℚ, Polynomial.C p ∈ A := fun p ↦ by
    change ((Polynomial.C p : Polynomial (Polynomial ℚ)).coeff 1).eval 0 = 0; simp
  let xy : A := ⟨Polynomial.C Polynomial.X * Polynomial.X, by
    change ((Polynomial.C (Polynomial.X : Polynomial ℚ) * Polynomial.X).coeff 1).eval 0 = 0; simp⟩
  let x3 : A := ⟨Polynomial.X ^ 3, by simpa [pow_succ, mul_comm] using hmulX2_mem Polynomial.X⟩
  let gens : Finset A := {y1, xy, x2, x3}
  let S : Subalgebra ℚ A := Algebra.adjoin ℚ (gens : Set A)
  have hS_top : S = ⊤ := eq_top_iff.mpr fun f _ ↦ by
    have hC_mem : ∀ p : Polynomial ℚ, (⟨Polynomial.C p, hC_A p⟩ : A) ∈ S := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add u v hu hv => convert S.add_mem hu hv using 1; exact Subtype.ext (map_add _ u v)
      | monomial n a =>
        convert S.mul_mem (S.algebraMap_mem a)
          (S.pow_mem (Algebra.subset_adjoin (by simp [gens] : y1 ∈ (gens : Set A))) n) using 1
        exact Subtype.ext (by
          change Polynomial.C (Polynomial.monomial n a) =
            Polynomial.C (Polynomial.C a) * (Polynomial.C Polynomial.X) ^ n
          rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial])
    have hXp : ∀ (n : ℕ) (hn : 2 ≤ n), (⟨Polynomial.X ^ n, by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simpa [pow_add] using hmulX2_mem (Polynomial.X ^ k)⟩ : A) ∈ S := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases h2 : n = 2
        · subst h2; exact Algebra.subset_adjoin (by simp [gens, x2])
        · by_cases h3 : n = 3
          · subst h3; exact Algebra.subset_adjoin (by simp [gens, x3])
          · convert S.mul_mem (ih (n - 2) (by omega) (by omega))
              (Algebra.subset_adjoin (by simp [gens] : x2 ∈ (gens : Set A))) using 1
            exact Subtype.ext (by
              change Polynomial.X ^ n = Polynomial.X ^ (n - 2) * Polynomial.X ^ 2
              rw [← pow_add, Nat.sub_add_cancel (by omega)])
    have hf1 : (f.1.coeff 1).eval 0 = 0 := f.2
    have hterm : ∀ n ∈ f.1.support, (⟨Polynomial.C (f.1.coeff n) * Polynomial.X ^ n, by
        rcases n with _ | _ | k
        · simpa using hC_A (f.1.coeff 0)
        · change ((Polynomial.C (f.1.coeff 1) * Polynomial.X ^ 1).coeff 1).eval 0 = 0
          simpa using hf1
        · exact (show Polynomial.C (f.1.coeff (k + 2)) * Polynomial.X ^ (k + 2) =
            (Polynomial.C (f.1.coeff (k + 2)) * Polynomial.X ^ k) * Polynomial.X ^ 2 by ring) ▸
            hmulX2_mem _⟩ : A) ∈ S := fun n _ ↦ by
      rcases n with _ | _ | k
      · simpa using hC_mem (f.1.coeff 0)
      · obtain ⟨q, hq⟩ : Polynomial.X ∣ f.1.coeff 1 :=
          Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hf1)
        convert S.mul_mem (hC_mem q)
          (Algebra.subset_adjoin (by simp [gens] : xy ∈ (gens : Set A))) using 1
        exact Subtype.ext (by
          change Polynomial.C (f.1.coeff 1) * Polynomial.X ^ 1 =
            Polynomial.C q * (Polynomial.C Polynomial.X * Polynomial.X)
          rw [hq, map_mul, pow_one]; ring)
      · convert S.mul_mem (hC_mem (f.1.coeff (k + 2))) (hXp (k + 2) (by omega)) using 1
    convert S.sum_mem hterm using 1
    exact Subtype.ext (by
      change f.1 = A.val _; rw [map_sum]; exact Polynomial.as_sum_support_C_mul_X_pow f.1)
  have hft : Algebra.FiniteType ℚ A := ⟨⟨gens, hS_top⟩⟩
  have hnoethA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  have hfracA : IsFractionRing A K :=
    { map_units := fun ⟨s, hs⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hs <|
        Subtype.ext <| IsFractionRing.injective (Polynomial (Polynomial ℚ)) K (by simpa using h0)
      surj := fun z ↦ by
        obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial (Polynomial ℚ))) z
        have hvnzd : (⟨(v : Polynomial (Polynomial ℚ)) * Polynomial.X ^ 2, hmulX2_mem v⟩ : A) ∈
            nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero fun h ↦
          mul_ne_zero (nonZeroDivisors.ne_zero v.2) (pow_ne_zero 2 Polynomial.X_ne_zero)
            (congrArg Subtype.val h)
        refine ⟨⟨⟨u * Polynomial.X ^ 2, hmulX2_mem u⟩, ⟨⟨_, hmulX2_mem v⟩, hvnzd⟩⟩, ?_⟩
        change z * algebraMap (Polynomial (Polynomial ℚ)) K
            ((v : Polynomial (Polynomial ℚ)) * Polynomial.X ^ 2) =
          algebraMap (Polynomial (Polynomial ℚ)) K (u * Polynomial.X ^ 2)
        rw [map_mul, map_mul, ← mul_assoc, huv]
      exists_of_eq := fun h ↦ ⟨1, by
        rw [Submonoid.coe_one, one_mul, one_mul]
        exact Subtype.ext (IsFractionRing.injective (Polynomial (Polynomial ℚ)) K h)⟩ }
  have hJ_ht : 2 ≤ J.height := by
    let evY0 : A →+* Polynomial ℚ :=
      (Polynomial.mapRingHom (Polynomial.evalRingHom 0)).comp A.val.toRingHom
    let ev00 : A →+* ℚ := (Polynomial.evalRingHom 0).comp evY0
    let q : Ideal A := RingHom.ker evY0; have : q.IsPrime := RingHom.ker_isPrime _
    have hbot_lt_q : (⊥ : Ideal A) < q := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
      have hy0 : y1 = 0 := (Ideal.mem_bot (R := A)).mp (hbot ▸ (by
        change Polynomial.map (Polynomial.evalRingHom 0) (Polynomial.C Polynomial.X) = 0; simp))
      exact (by simp : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)) ≠ 0)
        (congrArg Subtype.val hy0)
    rw [Ideal.height_eq_inf_minimalPrimes]; refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp_prime : p.IsPrime := hp.1.1; have hJp : J ≤ p := hp.1.2
    have hx2p : x2 ∈ p := hJp (Ideal.subset_span (by simp))
    have hy1p : y1 ∈ p := hJp (Ideal.subset_span (by simp))
    have hxyp : xy ∈ p := hp_prime.mem_of_pow_mem 2 <|
      (Subtype.ext (by change (Polynomial.C Polynomial.X * Polynomial.X) ^ 2 =
        (Polynomial.C Polynomial.X) ^ 2 * Polynomial.X ^ 2; ring) : xy ^ 2 = y1 ^ 2 * x2) ▸
      p.mul_mem_left _ hx2p
    have hx3p : x3 ∈ p := hp_prime.mem_of_pow_mem 2 <|
      (Subtype.ext (by change (Polynomial.X ^ 3) ^ 2 = (Polynomial.X ^ 2) ^ 3; ring) :
        x3 ^ 2 = x2 ^ 3) ▸ p.mul_mem_left (x2 ^ 2) hx2p
    have hsub : ∀ f : A, f - algebraMap ℚ A (ev00 f) ∈ p := fun f ↦
      Algebra.adjoin_induction (p := fun g _ ↦ g - algebraMap ℚ A (ev00 g) ∈ p)
        (fun g hg ↦ by
          rcases (by simpa [gens] using hg : g = y1 ∨ g = xy ∨ g = x2 ∨ g = x3) with
            rfl | rfl | rfl | rfl <;>
            [simpa [ev00, evY0, y1] using hy1p; simpa [ev00, evY0, xy] using hxyp;
             simpa [ev00, evY0, x2] using hx2p; simpa [ev00, evY0, x3] using hx3p])
        (fun c ↦ by rw [show ev00 (algebraMap ℚ A c) = c by simp [ev00, evY0], sub_self]
                    exact p.zero_mem)
        (fun _ _ _ _ hu hv ↦ by convert p.add_mem hu hv using 1; rw [map_add, map_add]; ring)
        (fun u v _ _ hu hv ↦ by
          convert p.add_mem (p.mul_mem_right v hu) (p.mul_mem_left (algebraMap ℚ A (ev00 u)) hv)
            using 1; rw [map_mul, map_mul]; ring)
        (hS_top.symm ▸ Algebra.mem_top (x := f))
    have hq_lt_p : q < p := lt_of_le_of_ne
      (fun f hf ↦ by
        have h0 : ev00 f = 0 := by change Polynomial.eval 0 (evY0 f) = 0; rw [hf]; simp
        simpa [h0] using hsub f)
      fun heq ↦ by
        have hx2q : x2 ∈ q := heq ▸ hx2p; rw [RingHom.mem_ker] at hx2q; simp [evY0, x2] at hx2q
    have h1 : (1 : ℕ∞) ≤ q.height := by
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt_q
    exact (add_le_add_left h1 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_p)
  have hnot_A_K : ∀ a : A, algebraMap A K a ≠ x0K := fun a ha ↦
    hX0_not_A ((IsFractionRing.injective (Polynomial (Polynomial ℚ)) K ha) ▸ a.2)
  have hreg : x0K ∈ regularOnOpen A K J := fun p _ hJp ↦ by
    by_cases hx2 : x2 ∉ p
    · exact ⟨x2, hx2, ⟨Polynomial.X * Polynomial.X ^ 2, hmulX2_mem _⟩, by
        change algebraMap (Polynomial (Polynomial ℚ)) K (Polynomial.X ^ 2) * x0K =
          algebraMap (Polynomial (Polynomial ℚ)) K (Polynomial.X * Polynomial.X ^ 2)
        rw [← map_mul, mul_comm]⟩
    · push Not at hx2
      exact ⟨y1, fun hy ↦ hJp (Ideal.span_le.mpr (by rintro z (rfl | rfl); exacts [hx2, hy])), xy,
        by change algebraMap (Polynomial (Polynomial ℚ)) K (Polynomial.C Polynomial.X) * x0K =
             algebraMap (Polynomial (Polynomial ℚ)) K (Polynomial.C Polynomial.X * Polynomial.X)
           rw [← map_mul]⟩
  have hnot_ic : ¬ IsIntegrallyClosed A := fun hic ↦ by
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).mp hic
      ⟨Polynomial.X ^ 2 - Polynomial.C x2, Polynomial.monic_X_pow_sub_C x2 (by decide), by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        change x0K ^ 2 - algebraMap (Polynomial (Polynomial ℚ)) K (Polynomial.X ^ 2) = 0
        rw [map_pow, sub_self]⟩
    exact hnot_A_K a ha
  exact ⟨hnoethA, hfracA, hJ_ht, hnot_ic, hreg, hnot_A_K⟩

/-- **Sharpness 4 (Rank-1 Cone-Positivity Failure)**: at `g = 1`, the polar support `{-1}` is
`SL_1(ℤ)`-invariant and bounded below along `Y₀ = 1`, yet `-1` is not positive semidefinite. -/
theorem rankOne_koecher_cone_failure :
    let a : Matrix (Fin 1) (Fin 1) ℤ → ℤ := fun T ↦ if T = -1 then 1 else 0
    (∀ U : Matrix (Fin 1) (Fin 1) ℤ, U.det = 1 → ∀ T, a T ≠ 0 → a (Uᵀ * T * U) ≠ 0) ∧
      (∀ T, a T ≠ 0 → (-1 : ℝ) ≤ Matrix.trace (T.map (Int.cast : ℤ → ℝ) * 1)) ∧
      a (-1) ≠ 0 ∧ ¬ IsPosSemidefIntMatrix (-1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  intro a
  refine ⟨fun U hdet T hT ↦ ?_, fun T hT ↦ ?_, by simp [a], fun hpsd ↦ ?_⟩
  · have hU1 : U = 1 := Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa [Matrix.det_fin_one] using hdet
    simpa [hU1] using hT
  · have hTm : T = -1 := by by_contra hne; exact hT (by simp [a, hne])
    subst hTm; simp [Matrix.trace]
  · have h0 := hpsd.2.diag_nonneg (i := (0 : Fin 1))
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply_eq, Int.cast_neg,
      Int.cast_one] at h0; linarith

end SharpnessCounterexamples

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight
end
