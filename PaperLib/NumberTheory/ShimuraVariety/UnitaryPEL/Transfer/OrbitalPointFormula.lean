/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TwistedOrbitalMatch
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EtaleCohomologyTrace

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Twisted Orbital Integrals and Kottwitz–Rapoport–Zink Fixed-Point Formulas

This module develops the finite-level twisted orbital integral calculus and canonical
Kottwitz–Rapoport–Zink double-coset trace and fixed-point counting formulas, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Twisted orbital integrals, Shintani norm fibers, and product factorization**:
   `twistedOrbitalIntegral`, `orbitalIntegral`, twisted-conjugacy invariance, orbit-sum and
   Shintani norm-fiber decompositions, prime-to-`p` × `p`-adic product factorization, and
   cyclic-shift / split-unitary base-change reductions including finite-field cuspidal vanishing.
2. **Kottwitz–Rapoport–Zink double-coset trace and fixed-point counting**:
   `AutomorphicSection ι K ξ`, `heckeOp`, `frobOp`, exact Kottwitz local-system trace formulas
   (general and prime-to-`p` × `p`-adic product), neat `doubleCosetCorrespondence` on `Γ \ (G / K)`,
   and exact Kottwitz–Rapoport–Zink fixed-point counts `#Fix_r`.

## Main definitions

* `twistedOrbitalIntegral`, `orbitalIntegral`, `twistedOrbitSetoid`: finite-level twisted/untwisted
  orbital integrals and twisted-conjugacy orbits.
* `AutomorphicSection`, `IsBiKInvariant`, `heckeOp`, `frobOp`: local-system sections on
  `Γ \ (G / K)` with right-convolution Hecke and geometric Frobenius endomorphisms.
* `IsFreeOnCosets`, `DoubleCosetSpace`, `DoubleCosetCorrSpace`, `doubleCosetCorrespondence`:
  neat double-coset quotient and its `FiniteEtaleCorrespondence`.

## Main results

* `twistedOrbitalIntegral_twistedConj`, `twistedOrbitalIntegral_eq_sum_orbit`,
  `sum_eq_sum_twistedOrbitalIntegral`, `sum_twistedOrbitalIntegral_eq_sum_normFibers`,
  `sum_twistedOrbitalIntegral_fiber_norm`, `twistedOrbitalIntegral_prod`,
  `twistedOrbitalIntegral_primeToP_mul_pAdic`, `twistedOrbitalIntegral_cyclicShiftAut_comp_prod`,
  `twistedOrbitalIntegral_splitUnitaryAut_comp_splitNormFst`,
  `twistedOrbitalIntegral_splitUnitaryAut_typeIdempotent_eq_zero`.
* `heckeOp_comm_frobOp`, `trace_heckeOp_comp_frobOp_pow_eq_kottwitzSum`,
  `trace_heckeOp_comp_frobOp_pow_prod_eq_kottwitzSum`,
  `card_fixedPoints_doubleCoset_correspondence_eq_kottwitzSum`,
  `card_fixedPoints_doubleCoset_prod_eq_kottwitzSum`.

## References

* R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. **269** (1984),
  no. 3, 287–300, DOI 10.1007/BF01450694.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Rapoport and Th. Zink, *Period Spaces for $p$-divisible Groups*, Annals of Mathematics Studies
  **141**, Princeton University Press (1996), DOI 10.1515/9781400882601.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
-/

public section

noncomputable section

namespace PaperLib.Transfer.OrbitalPointFormula

open PaperLib PaperLib.ArithmeticGeometry
open PaperLib.ArithmeticGeometry.TwistedOrbital PaperLib.EtaleCohomologyTrace

/-! ## Section 1: Finite-level twisted orbital integrals and Shintani norm-fiber decomposition -/

section TwistedOrbitalIntegrals

open Finset

variable {G : Type*} [Group G]

private lemma twistedConj_eq (θ : MulAut G) (h g : G) :
    twistedConj θ h g = h * g * (θ h)⁻¹ := by
  simpa only [cyclicNorm_one, pow_one] using cyclicNorm_twistedConj_step θ 1 h g

private lemma twistedConj_inv_eq (θ : MulAut G) (g δ : G) :
    twistedConj θ g⁻¹ δ = g⁻¹ * δ * θ g := by
  rw [twistedConj_eq, map_inv, inv_inv]

private lemma mem_twistedCentralizer_iff_twistedConj (θ : MulAut G) (δ h : G) :
    h ∈ twistedCentralizer θ δ ↔ twistedConj θ h δ = δ := by
  rw [mem_twistedCentralizer_iff, twistedConj_eq, mul_inv_eq_iff_eq_mul]

private lemma twistedCentralizer_one_eq_centralizer (δ : G) :
    twistedCentralizer (1 : MulAut G) δ = Subgroup.centralizer ({δ} : Set G) := by
  ext h
  rw [mem_twistedCentralizer_iff, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
  rfl

private lemma card_twistedCentralizer_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂) (δ₁ : G₁) (δ₂ : G₂) :
    Nat.card (twistedCentralizer (MulEquiv.prodCongr θ₁ θ₂) (δ₁, δ₂)) =
      Nat.card (twistedCentralizer θ₁ δ₁) * Nat.card (twistedCentralizer θ₂ δ₂) := by
  have hmem (z : G₁ × G₂) :
      z ∈ twistedCentralizer (MulEquiv.prodCongr θ₁ θ₂) (δ₁, δ₂) ↔
        z.1 ∈ twistedCentralizer θ₁ δ₁ ∧ z.2 ∈ twistedCentralizer θ₂ δ₂ := by
    rw [mem_twistedCentralizer_iff, mem_twistedCentralizer_iff, mem_twistedCentralizer_iff]
    exact Prod.ext_iff
  have e : twistedCentralizer (MulEquiv.prodCongr θ₁ θ₂) (δ₁, δ₂) ≃
      twistedCentralizer θ₁ δ₁ × twistedCentralizer θ₂ δ₂ :=
    ⟨fun z ↦ (⟨z.1.1, ((hmem z.1).mp z.2).1⟩, ⟨z.1.2, ((hmem z.1).mp z.2).2⟩),
     fun p ↦ ⟨(p.1.1, p.2.1), (hmem _).mpr ⟨p.1.2, p.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]

private lemma prodCongr_pow {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂) (r : ℕ) :
    MulEquiv.prodCongr θ₁ θ₂ ^ r = MulEquiv.prodCongr (θ₁ ^ r) (θ₂ ^ r) := by
  induction r with
  | zero => ext x <;> rfl
  | succ m ih => rw [pow_succ, ih, pow_succ, pow_succ]; ext x <;> rfl

/-- Exposed setoid of `θ`-twisted conjugacy on `G`. -/
@[expose]
def twistedOrbitSetoid (θ : MulAut G) : Setoid G where
  r g₁ g₂ := ∃ h : G, twistedConj θ h g₁ = g₂
  iseqv :=
    { refl := fun g ↦ ⟨1, twistedConj_one θ g⟩
      symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh, twistedConj_inv_left]⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by rw [twistedConj_mul, hh₁, hh₂]⟩ }

/-- Finite-level `θ`-twisted orbital integral of `φ : G → ℂ` at `δ : G`, normalized by the inverse
cardinality of `twistedCentralizer θ δ`:
`TO_{δ, θ}(φ) = |G_{δ, θ}|⁻¹ · ∑_{g ∈ G} φ(g⁻¹ · δ · θ(g))`. -/
def twistedOrbitalIntegral [Finite G] (θ : MulAut G) (δ : G) (φ : G → ℂ) : ℂ :=
  let _ : Fintype G := Fintype.ofFinite G
  (Nat.card (twistedCentralizer θ δ) : ℂ)⁻¹ * ∑ g : G, φ (g⁻¹ * δ * θ g)

/-- Finite-level untwisted orbital integral `O_δ(φ) = |Z_G(δ)|⁻¹ · ∑_{g ∈ G} φ(g⁻¹ · δ · g)`. -/
def orbitalIntegral [Finite G] (δ : G) (φ : G → ℂ) : ℂ :=
  twistedOrbitalIntegral (1 : MulAut G) δ φ

/-- `orbitalIntegral δ φ` expands directly with `Subgroup.centralizer {δ}`. -/
lemma orbitalIntegral_eq_centralizer_sum [Finite G] (δ : G) (φ : G → ℂ) :
    let _ : Fintype G := Fintype.ofFinite G
    orbitalIntegral δ φ =
      (Nat.card (Subgroup.centralizer ({δ} : Set G)) : ℂ)⁻¹ * ∑ g : G, φ (g⁻¹ * δ * g) := by
  simp only [orbitalIntegral, twistedOrbitalIntegral, twistedCentralizer_one_eq_centralizer]
  rfl

/-- `twistedOrbitalIntegral` is additive in `φ`. -/
lemma twistedOrbitalIntegral_add [Finite G] (θ : MulAut G) (δ : G) (φ₁ φ₂ : G → ℂ) :
    twistedOrbitalIntegral θ δ (φ₁ + φ₂) =
      twistedOrbitalIntegral θ δ φ₁ + twistedOrbitalIntegral θ δ φ₂ := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [twistedOrbitalIntegral, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- `twistedOrbitalIntegral` is homogeneous in `φ`. -/
lemma twistedOrbitalIntegral_smul [Finite G] (θ : MulAut G) (δ : G) (c : ℂ) (φ : G → ℂ) :
    twistedOrbitalIntegral θ δ (fun g ↦ c * φ g) = c * twistedOrbitalIntegral θ δ φ := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [twistedOrbitalIntegral, ← Finset.mul_sum]; ring

/-- `twistedOrbitalIntegral` is invariant under `θ`-twisted conjugation `δ ↦ twistedConj θ h δ`. -/
theorem twistedOrbitalIntegral_twistedConj [Finite G] (θ : MulAut G) (h δ : G) (φ : G → ℂ) :
    twistedOrbitalIntegral θ (twistedConj θ h δ) φ = twistedOrbitalIntegral θ δ φ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcard :
      Nat.card (twistedCentralizer θ (twistedConj θ h δ)) = Nat.card (twistedCentralizer θ δ) := by
    rw [twistedCentralizer_twistedConj]
    exact Nat.card_congr (Subgroup.equivMapOfInjective (twistedCentralizer θ δ)
      (MulAut.conj h).toMonoidHom (MulAut.conj h).injective).toEquiv.symm
  have hsum : ∑ g : G, φ (g⁻¹ * twistedConj θ h δ * θ g) = ∑ g : G, φ (g⁻¹ * δ * θ g) := by
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
    congr 1
    change g⁻¹ * twistedConj θ h δ * θ g = (h⁻¹ * g)⁻¹ * δ * θ (h⁻¹ * g)
    rw [twistedConj_eq, mul_inv_rev, inv_inv, map_mul, map_inv]; group
  simp only [twistedOrbitalIntegral, hcard, hsum]

/-- Exact orbit-sum identity: `twistedOrbitalIntegral θ δ φ` equals the unweighted sum of `φ` over
the `θ`-twisted conjugacy orbit `{x : G | ∃ h, twistedConj θ h δ = x}`. -/
theorem twistedOrbitalIntegral_eq_sum_orbit [Finite G] (θ : MulAut G) (δ : G) (φ : G → ℂ) :
    let _ : Fintype {x : G // ∃ h : G, twistedConj θ h δ = x} := Fintype.ofFinite _
    twistedOrbitalIntegral θ δ φ =
      ∑ x : {x : G // ∃ h : G, twistedConj θ h δ = x}, φ x.1 := by
  classical
  dsimp only
  let _ : Fintype G := Fintype.ofFinite G
  let Orb := {x : G // ∃ h : G, twistedConj θ h δ = x}
  let _ : Fintype Orb := Fintype.ofFinite Orb
  let C := twistedCentralizer θ δ
  have hC_ne : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [twistedOrbitalIntegral, inv_mul_eq_iff_eq_mul₀ hC_ne]
  have hinv_sum : ∑ g : G, φ (g⁻¹ * δ * θ g) = ∑ g : G, φ (twistedConj θ g δ) :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by rw [Equiv.inv_apply, twistedConj_inv_eq]
  rw [hinv_sum]
  let π : G → Orb := fun g ↦ ⟨twistedConj θ g δ, ⟨g, rfl⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : G ↦ π g = x), φ (twistedConj θ g δ) = φ x.1 :=
    fun g hg ↦ congrArg φ (congrArg Subtype.val (Finset.mem_filter.mp hg).2)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨g₀, hg₀⟩ := x.2
  have hfib_equiv : {g : G // π g = x} ≃ C :=
    { toFun := fun g ↦ ⟨g₀⁻¹ * g.1, (mem_twistedCentralizer_iff_twistedConj θ δ _).mpr (by
        have hgx : twistedConj θ g.1 δ = twistedConj θ g₀ δ :=
          (congrArg Subtype.val g.2).trans hg₀.symm
        rw [twistedConj_mul, hgx, twistedConj_inv_left])⟩
      invFun := fun c ↦ ⟨g₀ * c.1, Subtype.ext (by
        change twistedConj θ (g₀ * c.1) δ = x.1
        rw [twistedConj_mul, (mem_twistedCentralizer_iff_twistedConj θ δ c.1).mp c.2, hg₀])⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group) }
  rw [show (Finset.univ.filter (fun g : G ↦ π g = x)).card = Nat.card C by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((⟨fun g ↦ ⟨g.1, (Finset.mem_filter.mp g.2).2⟩,
      fun g ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ g.1, g.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {g // g ∈ Finset.univ.filter (fun g : G ↦ π g = x)} ≃ {g : G // π g = x}).trans hfib_equiv)]

/-- **Twisted class decomposition**: any global sum `∑ g : G, φ g` decomposes as the sum of
`twistedOrbitalIntegral θ c.out φ` over all `θ`-twisted conjugacy orbits `c`. -/
theorem sum_eq_sum_twistedOrbitalIntegral [Finite G] (θ : MulAut G) (φ : G → ℂ) :
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype (Quotient (twistedOrbitSetoid θ)) := Fintype.ofFinite _
    ∑ g : G, φ g = ∑ c : Quotient (twistedOrbitSetoid θ), twistedOrbitalIntegral θ c.out φ := by
  classical
  dsimp only
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Quotient (twistedOrbitSetoid θ)) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (twistedOrbitSetoid θ))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [twistedOrbitalIntegral_eq_sum_orbit θ c.out φ]
  let Orb := {x : G // ∃ h : G, twistedConj θ h c.out = x}
  let _ : Fintype Orb := Fintype.ofFinite Orb
  refine Finset.sum_bij
    (fun g hg ↦ ⟨g, Quotient.exact (s := twistedOrbitSetoid θ)
      ((Quotient.out_eq c).trans (Finset.mem_filter.mp hg).2.symm)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1,
      (Quotient.sound (s := twistedOrbitSetoid θ) x.2).symm.trans (Quotient.out_eq c)⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Shintani norm-fiber decomposition of weighted twisted orbital sums**: when `θ ^ r = 1`, any
weighted sum over `TwistedConjClasses θ` decomposes fiberwise along `cyclicNormMap θ r hr` over
ordinary conjugacy classes `γ₀ ∈ ConjClasses G`. -/
theorem sum_twistedOrbitalIntegral_eq_sum_normFibers [Finite G] (θ : MulAut G) {r : ℕ}
    (hr : θ ^ r = 1) (w : TwistedConjClasses θ → ℂ) (φ : G → ℂ) :
    let _ : Fintype (TwistedConjClasses θ) := Fintype.ofFinite _
    let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
    let _ : DecidableEq (ConjClasses G) := Classical.decEq _
    ∑ c : TwistedConjClasses θ, w c * twistedOrbitalIntegral θ c.out φ =
      ∑ γ₀ : ConjClasses G,
        ∑ c ∈ Finset.univ.filter (fun c : TwistedConjClasses θ ↦ cyclicNormMap θ r hr c = γ₀),
          w c * twistedOrbitalIntegral θ c.out φ := by
  intro _ _ _
  exact (Finset.sum_fiberwise_of_maps_to (g := cyclicNormMap θ r hr) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun c ↦ w c * twistedOrbitalIntegral θ c.out φ)).symm

/-- **Shintani norm-fiber mass evaluation**: for `θ ^ r = 1`, `γ : G`, and a conjugation-invariant
function `ψ : G → ℂ`, summing `twistedOrbitalIntegral θ c.out (ψ ∘ cyclicNorm θ r)` over all
twisted conjugacy classes in the Shintani norm fiber of `[γ]` equals
`(|G| · |{x | N_{θ, r}(x) = γ}| / |Z_G(γ)|) · ψ(γ)`. -/
theorem sum_twistedOrbitalIntegral_fiber_norm [Finite G] (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1)
    (γ : G) (ψ : G → ℂ) (hψ : ∀ h g : G, ψ (h * g * h⁻¹) = ψ g) :
    let _ : Fintype {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ} :=
      Fintype.ofFinite _
    ∑ c : {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ},
        twistedOrbitalIntegral θ c.1.out (fun x ↦ ψ (cyclicNorm θ r x)) =
      (Nat.card G : ℂ) *
        ((Nat.card {x : G // cyclicNorm θ r x = γ} : ℂ) /
          (Nat.card (Subgroup.centralizer ({γ} : Set G)) : ℂ)) * ψ γ := by
  dsimp only
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ} :=
    Fintype.ofFinite _
  have hterm : ∀ c : {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ},
      twistedOrbitalIntegral θ c.1.out (fun x ↦ ψ (cyclicNorm θ r x)) =
        (Nat.card (twistedCentralizer θ c.1.out) : ℂ)⁻¹ * (Nat.card G : ℂ) * ψ γ := fun c ↦ by
    have hconj : IsConj (cyclicNorm θ r c.1.out) γ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (by
        have h := c.2; rwa [← Quotient.out_eq c.1, cyclicNormMap_mk] at h)
    obtain ⟨k, hk⟩ := isConj_iff.mp hconj
    have hψ_out : ψ (cyclicNorm θ r c.1.out) = ψ γ := by
      have hk' := congrArg ψ hk; rwa [hψ k (cyclicNorm θ r c.1.out)] at hk'
    have hval : ∀ g : G, ψ (cyclicNorm θ r (g⁻¹ * c.1.out * θ g)) = ψ γ := fun g ↦ by
      rw [← twistedConj_inv_eq θ g c.1.out, cyclicNorm_twistedConj hr g⁻¹ c.1.out, hψ, hψ_out]
    rw [twistedOrbitalIntegral]
    simp_rw [hval]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
      mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul]
  have hmass :
      ∑ c : {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ},
          (Nat.card (twistedCentralizer θ c.1.out) : ℂ)⁻¹ =
        (Nat.card {x : G // cyclicNorm θ r x = γ} : ℂ) /
          (Nat.card (Subgroup.centralizer ({γ} : Set G)) : ℂ) := by
    have hq := congrArg ((↑) : ℚ → ℂ) (sum_inv_card_twistedCentralizer_fiber θ hr γ)
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_inv, Rat.cast_natCast] using hq
  rw [hmass]; ring

/-- **Product-group factorization of twisted orbital integrals**: for `G₁ × G₂` with product
automorphism `θ₁ × θ₂` and factorized test function `φ₁ ⊗ φ₂`, the twisted orbital integral factors
multiplicatively as `TO_{δ₁, θ₁}(φ₁) · TO_{δ₂, θ₂}(φ₂)`. -/
theorem twistedOrbitalIntegral_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (θ₁ : MulAut G₁) (θ₂ : MulAut G₂) (δ₁ : G₁) (δ₂ : G₂) (φ₁ : G₁ → ℂ) (φ₂ : G₂ → ℂ) :
    twistedOrbitalIntegral (MulEquiv.prodCongr θ₁ θ₂) (δ₁, δ₂) (fun p ↦ φ₁ p.1 * φ₂ p.2) =
      twistedOrbitalIntegral θ₁ δ₁ φ₁ * twistedOrbitalIntegral θ₂ δ₂ φ₂ := by
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  have hsum :
      (let _ : Fintype (G₁ × G₂) := Fintype.ofFinite (G₁ × G₂)
       ∑ g : G₁ × G₂,
         (fun p : G₁ × G₂ ↦ φ₁ p.1 * φ₂ p.2) (g⁻¹ * (δ₁, δ₂) * (MulEquiv.prodCongr θ₁ θ₂) g)) =
        (∑ g₁ : G₁, φ₁ (g₁⁻¹ * δ₁ * θ₁ g₁)) * ∑ g₂ : G₂, φ₂ (g₂⁻¹ * δ₂ * θ₂ g₂) := by
    have hprod :
        (let _ : Fintype (G₁ × G₂) := Fintype.ofFinite (G₁ × G₂)
         ∑ g : G₁ × G₂,
           (fun p : G₁ × G₂ ↦ φ₁ p.1 * φ₂ p.2) (g⁻¹ * (δ₁, δ₂) * (MulEquiv.prodCongr θ₁ θ₂) g)) =
          ∑ g : G₁ × G₂, φ₁ (g.1⁻¹ * δ₁ * θ₁ g.1) * φ₂ (g.2⁻¹ * δ₂ * θ₂ g.2) :=
      Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    rw [hprod, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finset.mul_sum]
  rw [twistedOrbitalIntegral, card_twistedCentralizer_prod, hsum, Nat.cast_mul, mul_inv]
  simp only [twistedOrbitalIntegral]; ring

/-- **Prime-to-`p` × `p`-adic Kottwitz factorization**: for `G^p × G_p` with Frobenius `(1, θ_p)`,
the twisted orbital integral of `φ^p ⊗ φ_p` at `(γ^p, δ_p)` equals
`O_{γ^p}(φ^p) · TO_{δ_p, θ_p}(φ_p)`. -/
theorem twistedOrbitalIntegral_primeToP_mul_pAdic {GpPrime Gp : Type*} [Group GpPrime] [Group Gp]
    [Finite GpPrime] [Finite Gp] (θp : MulAut Gp) (γp : GpPrime) (δp : Gp)
    (φpPrime : GpPrime → ℂ) (φp : Gp → ℂ) :
    twistedOrbitalIntegral (MulEquiv.prodCongr (1 : MulAut GpPrime) θp) (γp, δp)
        (fun x ↦ φpPrime x.1 * φp x.2) =
      orbitalIntegral γp φpPrime * twistedOrbitalIntegral θp δp φp :=
  twistedOrbitalIntegral_prod 1 θp γp δp φpPrime φp

/-- **Cyclic-shift Shintani twisted orbital integral reduction**: for any finite group `G`, `r ≥ 1`,
`f : Fin r → G`, and any function `ψ : G → ℂ`,
`TO_{f, cyclicShiftAut}(ψ ∘ cyclicShiftProd) = |G|^{r - 1} · O_{cyclicShiftProd f}(ψ)`. -/
theorem twistedOrbitalIntegral_cyclicShiftAut_comp_prod [Finite G] {r : ℕ} [NeZero r]
    (f : Fin r → G) (ψ : G → ℂ) :
    twistedOrbitalIntegral (cyclicShiftAut G r) f (fun x ↦ ψ (cyclicShiftProd x)) =
      (Nat.card G : ℂ) ^ (r - 1) * orbitalIntegral (cyclicShiftProd f) ψ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hC : Nat.card (twistedCentralizer (cyclicShiftAut G r) f) =
      Nat.card (Subgroup.centralizer ({cyclicShiftProd f} : Set G)) :=
    Nat.card_congr (twistedCentralizerCyclicShiftEquiv f).toEquiv
  have hprod_eq (h : Fin r → G) :
      cyclicShiftProd (h⁻¹ * f * cyclicShiftAut G r h) = (h 0)⁻¹ * cyclicShiftProd f * h 0 := by
    rw [← twistedConj_inv_eq (cyclicShiftAut G r) h f, ← cyclicNorm_cyclicShiftAut_zero,
      cyclicNorm_twistedConj (cyclicShiftAut_pow_eq_one G r) h⁻¹ f]
    simp [cyclicNorm_cyclicShiftAut_zero]
  cases r with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hsum :
        (let _ : Fintype (Fin (m + 1) → G) := Fintype.ofFinite _
         ∑ h : Fin (m + 1) → G, ψ (cyclicShiftProd (h⁻¹ * f * cyclicShiftAut G (m + 1) h))) =
          (Nat.card G : ℂ) ^ m * ∑ g : G, ψ (g⁻¹ * cyclicShiftProd f * g) := by
      have hpi :
          (let _ : Fintype (Fin (m + 1) → G) := Fintype.ofFinite _
           ∑ h : Fin (m + 1) → G, ψ (cyclicShiftProd (h⁻¹ * f * cyclicShiftAut G (m + 1) h))) =
            ∑ h : Fin (m + 1) → G, ψ (cyclicShiftProd (h⁻¹ * f * cyclicShiftAut G (m + 1) h)) :=
        Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [hpi]; simp_rw [hprod_eq]
      let e : (G × (Fin m → G)) ≃ (Fin (m + 1) → G) := Fin.consEquiv (fun _ : Fin (m + 1) ↦ G)
      rw [← Fintype.sum_equiv e (fun p ↦ ψ ((e p 0)⁻¹ * cyclicShiftProd f * e p 0))
        (fun h ↦ ψ ((h 0)⁻¹ * cyclicShiftProd f * h 0)) (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.card_eq_fintype_card,
        ← Finset.mul_sum]
    rw [twistedOrbitalIntegral, hC, hsum, orbitalIntegral_eq_centralizer_sum, Nat.add_sub_cancel]
    ring


end TwistedOrbitalIntegrals

/-! ## Section 2: Kottwitz–Rapoport–Zink double-coset trace and fixed-point counting -/

section KottwitzDoubleCosetTrace

open Finset LinearMap

variable {G Γ W : Type*} [Group G] [Group Γ]

/-- Space of finite-level automorphic local-system sections on `Γ \ (G / K)`: functions
`f : G ⧸ K → W` satisfying `f(ι(γ) · q) = ξ(γ)(f(q))`. -/
@[expose]
def AutomorphicSection [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) : Submodule ℂ (G ⧸ K → W) where
  carrier := {f | ∀ (γ : Γ) (q : G ⧸ K), f (ι γ • q) = ξ γ (f q)}
  zero_mem' _ _ := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ γ q := by simp [hf₁ γ q, hf₂ γ q]
  smul_mem' c {f} hf γ q := by simp [hf γ q]

/-- Membership characterization for `AutomorphicSection ι K ξ`. -/
lemma mem_automorphicSection_iff [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) (f : G ⧸ K → W) :
    f ∈ AutomorphicSection ι K ξ ↔ ∀ (γ : Γ) (q : G ⧸ K), f (ι γ • q) = ξ γ (f q) := by
  rfl

/-- Bi-`K`-invariance of a finite-level Hecke kernel `φ : G → ℂ`. -/
@[expose]
def IsBiKInvariant (K : Subgroup G) (φ : G → ℂ) : Prop :=
  (∀ k ∈ K, ∀ g : G, φ (k * g) = φ g) ∧ (∀ k ∈ K, ∀ g : G, φ (g * k) = φ g)

private lemma biKInvariant_apply_out {K : Subgroup G} {φ : G → ℂ} (hφ : IsBiKInvariant K φ)
    (x y : G) :
    φ ((QuotientGroup.mk x : G ⧸ K).out⁻¹ * (QuotientGroup.mk y : G ⧸ K).out) = φ (x⁻¹ * y) := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : K, (QuotientGroup.mk x : G ⧸ K).out = x * k₁.1 :=
    ⟨⟨x⁻¹ * (QuotientGroup.mk x : G ⧸ K).out,
      QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk x : G ⧸ K)).symm⟩, by group⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : K, (QuotientGroup.mk y : G ⧸ K).out = y * k₂.1 :=
    ⟨⟨y⁻¹ * (QuotientGroup.mk y : G ⧸ K).out,
      QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk y : G ⧸ K)).symm⟩, by group⟩
  rw [hk₁, hk₂]
  have hrew : (x * k₁.1)⁻¹ * (y * k₂.1) = k₁.1⁻¹ * ((x⁻¹ * y) * k₂.1) := by
    rw [mul_inv_rev]; group
  rw [hrew, hφ.1 _ (K.inv_mem k₁.2), hφ.2 _ k₂.2]

private lemma symm_mem_of_aut_mapsTo [Finite G] {S : Set G} {θ : MulAut G}
    (hS : ∀ g ∈ S, θ g ∈ S) {g : G} (hg : g ∈ S) : θ.symm g ∈ S := by
  let f : {x : G // x ∈ S} → {x : G // x ∈ S} := fun x ↦ ⟨θ x.1, hS x.1 x.2⟩
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (θ.injective (congrArg Subtype.val h))
  obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨g, hg⟩
  have h1 : θ a.1 = g := congrArg Subtype.val ha
  rw [← h1, MulEquiv.symm_apply_apply]; exact a.2

/-- Coset permutation induced by a `θ`-stable subgroup `K ≤ G` (`∀ k ∈ K, θ k ∈ K`). -/
def cosetFrobEquiv [Finite G] (K : Subgroup G) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) :
    (G ⧸ K) ≃ (G ⧸ K) where
  toFun q := Quotient.liftOn' q (fun g : G ↦ (QuotientGroup.mk (θ g) : G ⧸ K))
    fun g₁ g₂ hrel ↦ QuotientGroup.eq.mpr (by
      simpa [map_mul, map_inv] using hK _ (QuotientGroup.leftRel_apply.mp hrel))
  invFun q := Quotient.liftOn' q (fun g : G ↦ (QuotientGroup.mk (θ.symm g) : G ⧸ K))
    fun g₁ g₂ hrel ↦ QuotientGroup.eq.mpr (by
      simpa [map_mul, map_inv] using symm_mem_of_aut_mapsTo (S := (K : Set G)) hK
        (QuotientGroup.leftRel_apply.mp hrel))
  left_inv q := Quotient.inductionOn' q fun g ↦ by simp
  right_inv q := Quotient.inductionOn' q fun g ↦ by simp

@[simp]
lemma cosetFrobEquiv_mk [Finite G] (K : Subgroup G) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (g : G) :
    cosetFrobEquiv K θ hK (QuotientGroup.mk g) = QuotientGroup.mk (θ g) := by
  unfold cosetFrobEquiv; rfl

@[simp]
lemma cosetFrobEquiv_symm_mk [Finite G] (K : Subgroup G) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (g : G) :
    (cosetFrobEquiv K θ hK).symm (QuotientGroup.mk g) = QuotientGroup.mk (θ.symm g) := by
  unfold cosetFrobEquiv; rfl

lemma cosetFrobEquiv_pow_mk [Finite G] (K : Subgroup G) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (r : ℕ) (g : G) :
    (cosetFrobEquiv K θ hK)^[r] (QuotientGroup.mk g) = QuotientGroup.mk ((θ ^ r) g) := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, cosetFrobEquiv_mk, ih, pow_succ, MulAut.mul_apply]

private def ambientHeckeOp [Finite G] [AddCommGroup W] [Module ℂ W] (K : Subgroup G)
    (φ : G → ℂ) : Module.End ℂ (G ⧸ K → W) :=
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  { toFun := fun f q₁ ↦ ∑ q₂ : G ⧸ K, φ (q₁.out⁻¹ * q₂.out) • f q₂
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [smul_add, Finset.sum_add_distrib]
    map_smul' := fun c _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, RingHom.id_apply] }

private def ambientFrobOp [Finite G] [AddCommGroup W] [Module ℂ W] (K : Subgroup G)
    (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) : Module.End ℂ (G ⧸ K → W) where
  toFun f q := f ((cosetFrobEquiv K θ hK).symm q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ambientFrobOp_pow_apply [Finite G] [AddCommGroup W] [Module ℂ W] (K : Subgroup G)
    (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) (r : ℕ) (f : G ⧸ K → W) (q : G ⧸ K) :
    ((ambientFrobOp (W := W) K θ hK) ^ r) f q = f ((cosetFrobEquiv K θ hK).symm^[r] q) := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((ambientFrobOp (W := W) K θ hK) ^ r) f ((cosetFrobEquiv K θ hK).symm q) = _
    rw [ih, Function.iterate_succ_apply]

private lemma smul_coset_eq_mk {K : Subgroup G} (g : G) (q : G ⧸ K) :
    g • q = QuotientGroup.mk (g * q.out) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

private lemma ambientHeckeOp_mapsTo [Finite G] [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W) {φ : G → ℂ}
    (hφ : IsBiKInvariant K φ) {f : G ⧸ K → W} (hf : f ∈ AutomorphicSection ι K ξ) :
    ambientHeckeOp K φ f ∈ AutomorphicSection ι K ξ := by
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  intro γ q₁
  change ∑ q₂ : G ⧸ K, φ ((ι γ • q₁).out⁻¹ * q₂.out) • f q₂ =
    ξ γ (∑ q₂ : G ⧸ K, φ (q₁.out⁻¹ * q₂.out) • f q₂)
  rw [map_sum]
  let eγ : (G ⧸ K) ≃ (G ⧸ K) := MulAction.toPerm (ι γ)
  rw [← Fintype.sum_equiv eγ (fun q₂ ↦ φ ((ι γ • q₁).out⁻¹ * (eγ q₂).out) • f (eγ q₂))
    (fun q₂ ↦ φ ((ι γ • q₁).out⁻¹ * q₂.out) • f q₂) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [map_smul]
  have hφ_eq : φ ((ι γ • q₁).out⁻¹ * (eγ q₂).out) = φ (q₁.out⁻¹ * q₂.out) := by
    have h2 : eγ q₂ = QuotientGroup.mk (ι γ * q₂.out) := smul_coset_eq_mk (ι γ) q₂
    rw [smul_coset_eq_mk (ι γ) q₁, h2, biKInvariant_apply_out hφ]
    exact (congrArg φ (by group) : φ (q₁.out⁻¹ * q₂.out) = _).symm
  rw [hφ_eq, show f (eγ q₂) = ξ γ (f q₂) from hf γ q₂]

private lemma ambientFrobOp_mapsTo [Finite G] [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W) (θ : MulAut G)
    (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ)
    {f : G ⧸ K → W} (hf : f ∈ AutomorphicSection ι K ξ) :
    ambientFrobOp K θ hK f ∈ AutomorphicSection ι K ξ := by
  intro γ q
  induction q using QuotientGroup.induction_on with | H x =>
  change f ((cosetFrobEquiv K θ hK).symm (QuotientGroup.mk (ι γ * x))) =
    ξ γ (f ((cosetFrobEquiv K θ hK).symm (QuotientGroup.mk x)))
  rw [cosetFrobEquiv_symm_mk, cosetFrobEquiv_symm_mk, map_mul, θ.symm_apply_eq.mpr (hι γ).symm]
  exact hf γ (QuotientGroup.mk (θ.symm x))

/-- Right-convolution Hecke endomorphism on `AutomorphicSection ι K ξ` attached to a bi-`K`-
invariant kernel `φ : G → ℂ`. -/
def heckeOp [Finite G] [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) (φ : G → ℂ) (hφ : IsBiKInvariant K φ) :
    Module.End ℂ (AutomorphicSection ι K ξ) :=
  (ambientHeckeOp K φ).restrict fun _ hf ↦ ambientHeckeOp_mapsTo ι K ξ hφ hf

/-- Geometric Frobenius pushforward endomorphism on `AutomorphicSection ι K ξ` induced by `θ`. -/
def frobOp [Finite G] [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (hι : ∀ γ : Γ, θ (ι γ) = ι γ) :
    Module.End ℂ (AutomorphicSection ι K ξ) :=
  (ambientFrobOp K θ hK).restrict fun _ hf ↦ ambientFrobOp_mapsTo ι K ξ θ hK hι hf

/-- Pointwise evaluation of `frobOp` on a section `f : AutomorphicSection ι K ξ`. -/
@[simp]
lemma frobOp_apply [Finite G] [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (hι : ∀ γ : Γ, θ (ι γ) = ι γ) (f : AutomorphicSection ι K ξ) (q : G ⧸ K) :
    (frobOp ι K ξ θ hK hι f).1 q = f.1 ((cosetFrobEquiv K θ hK).symm q) := by
  rfl

/-- If `φ` is `θ`-invariant, `heckeOp` commutes with `frobOp` on `AutomorphicSection ι K ξ`. -/
theorem heckeOp_comm_frobOp [Finite G] [AddCommGroup W] [Module ℂ W] (ι : Γ →* G) (K : Subgroup G)
    (ξ : Representation ℂ Γ W) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (hι : ∀ γ : Γ, θ (ι γ) = ι γ) {φ : G → ℂ} (hφ : IsBiKInvariant K φ)
    (hφ_θ : ∀ g : G, φ (θ g) = φ g) :
    Commute (heckeOp ι K ξ φ hφ) (frobOp ι K ξ θ hK hι) := by
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  ext ⟨f, _⟩ q₁
  change ∑ q₂ : G ⧸ K, φ (q₁.out⁻¹ * q₂.out) • f ((cosetFrobEquiv K θ hK).symm q₂) =
    ∑ q₂ : G ⧸ K, φ (((cosetFrobEquiv K θ hK).symm q₁).out⁻¹ * q₂.out) • f q₂
  refine Fintype.sum_equiv (cosetFrobEquiv K θ hK).symm
    (fun q₂ ↦ φ (q₁.out⁻¹ * q₂.out) • f ((cosetFrobEquiv K θ hK).symm q₂))
    (fun q₂ ↦ φ (((cosetFrobEquiv K θ hK).symm q₁).out⁻¹ * q₂.out) • f q₂) fun q₂ ↦ ?_
  congr 1
  induction q₁ using QuotientGroup.induction_on with | H x =>
  induction q₂ using QuotientGroup.induction_on with | H y =>
  rw [cosetFrobEquiv_symm_mk, cosetFrobEquiv_symm_mk, biKInvariant_apply_out hφ x y,
    biKInvariant_apply_out hφ (θ.symm x) (θ.symm y), ← hφ_θ ((θ.symm x)⁻¹ * θ.symm y), map_mul,
    map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private def avgProjector [Finite Γ] [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W) :
    Module.End ℂ (G ⧸ K → W) :=
  let _ : Fintype Γ := Fintype.ofFinite Γ
  { toFun := fun f q ↦ (Nat.card Γ : ℂ)⁻¹ • ∑ γ : Γ, ξ γ⁻¹ (f (ι γ • q))
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.sum_add_distrib, smul_add]
    map_smul' := fun c _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_comm _ c, RingHom.id_apply] }

private lemma avgProjector_mem [Finite Γ] [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W) (f : G ⧸ K → W) :
    avgProjector ι K ξ f ∈ AutomorphicSection ι K ξ := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  intro γ₀ q
  change (Nat.card Γ : ℂ)⁻¹ • ∑ γ : Γ, ξ γ⁻¹ (f (ι γ • (ι γ₀ • q))) =
    ξ γ₀ ((Nat.card Γ : ℂ)⁻¹ • ∑ γ : Γ, ξ γ⁻¹ (f (ι γ • q)))
  rw [map_smul, map_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulRight γ₀) _ _ fun γ ↦ ?_
  change ξ γ⁻¹ (f (ι γ • (ι γ₀ • q))) = ξ γ₀ (ξ (γ * γ₀)⁻¹ (f (ι (γ * γ₀) • q)))
  rw [mul_inv_rev, map_mul, map_mul, mul_smul]
  have hact : ξ γ₀ ((ξ γ₀⁻¹ * ξ γ⁻¹) (f (ι γ • (ι γ₀ • q)))) =
      (ξ γ₀ * ξ γ₀⁻¹ * ξ γ⁻¹) (f (ι γ • (ι γ₀ • q))) := by simp only [mul_apply_eq_comp]
  rw [hact, ← map_mul, mul_inv_cancel, map_one, one_mul]

private lemma avgProjector_eq_self [Finite Γ] [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W)
    {f : G ⧸ K → W} (hf : f ∈ AutomorphicSection ι K ξ) :
    avgProjector ι K ξ f = f := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  ext q
  change (Nat.card Γ : ℂ)⁻¹ • ∑ γ : Γ, ξ γ⁻¹ (f (ι γ • q)) = f q
  have hterm : ∀ γ : Γ, ξ γ⁻¹ (f (ι γ • q)) = f q := fun γ ↦ by
    rw [hf γ q, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hne : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hne,
    one_smul]

private lemma avgProjector_comp_eq_trace_restrict [Finite G] [Finite Γ]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W)
    (T : Module.End ℂ (G ⧸ K → W))
    (hT : ∀ f ∈ AutomorphicSection ι K ξ, T f ∈ AutomorphicSection ι K ξ) :
    LinearMap.trace ℂ (AutomorphicSection ι K ξ) (T.restrict hT) =
      LinearMap.trace ℂ (G ⧸ K → W) (T.comp (avgProjector ι K ξ)) := by
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  let incl : AutomorphicSection ι K ξ →ₗ[ℂ] (G ⧸ K → W) := (AutomorphicSection ι K ξ).subtype
  let proj : (G ⧸ K → W) →ₗ[ℂ] AutomorphicSection ι K ξ :=
    (avgProjector ι K ξ).codRestrict (AutomorphicSection ι K ξ) (avgProjector_mem ι K ξ)
  have hpi : proj.comp incl = LinearMap.id :=
    LinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext (avgProjector_eq_self ι K ξ hf)
  have hcomp : T.comp (avgProjector ι K ξ) = (incl.comp (T.restrict hT)).comp proj := by
    ext f q; rfl
  rw [hcomp, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hpi, LinearMap.id_comp]

private lemma iterate_apply_symm_apply {α : Type*} (e : α ≃ α) (r : ℕ) (x : α) :
    e^[r] (e.symm^[r] x) = x := by
  induction r generalizing x with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply, ih]

private lemma iterate_symm_apply_apply {α : Type*} (e : α ≃ α) (r : ℕ) (x : α) :
    e.symm^[r] (e^[r] x) = x := by
  induction r generalizing x with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply, ih]

private lemma iterate_symm_eq_iff {α : Type*} (e : α ≃ α) (r : ℕ) (x y : α) :
    e.symm^[r] x = y ↔ x = e^[r] y :=
  ⟨fun h ↦ by rw [← h, iterate_apply_symm_apply], fun h ↦ by rw [h, iterate_symm_apply_apply]⟩

private lemma kottwitzSum_eq_avg_coset_sum [Finite G] [Finite Γ]
    [AddCommGroup W] [Module ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W)
    (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ)
    {φ : G → ℂ} (hφ : IsBiKInvariant K φ) (r : ℕ) :
    let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    let _ : Fintype Γ := Fintype.ofFinite Γ
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite (ConjClasses Γ)
    (Nat.card Γ : ℂ)⁻¹ * ∑ q : G ⧸ K, ∑ γ : Γ,
        φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) * LinearMap.trace ℂ W (ξ γ) =
      (Nat.card K : ℂ)⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W (ξ c.out) *
            (Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        twistedOrbitalIntegral (θ ^ r) (ι c.out) φ := by
  intro _ _ _
  classical
  let _ : Fintype G := Fintype.ofFinite G; rw [Finset.sum_comm]
  have hcoset_to_G (γ : Γ) :
      ∑ q : G ⧸ K, φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) =
        (Nat.card K : ℂ)⁻¹ * ∑ x : G, φ (x⁻¹ * ι γ * (θ ^ r) x) := by
    have hK_ne : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [eq_inv_mul_iff_mul_eq₀ hK_ne, ← Finset.sum_fiberwise_of_maps_to
      (g := (QuotientGroup.mk : G → G ⧸ K)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : G ↦ (QuotientGroup.mk x : G ⧸ K) = q),
        φ (x⁻¹ * ι γ * (θ ^ r) x) = φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) := by
      intro x hx
      obtain ⟨k, hk⟩ : ∃ k : K, x = q.out * k.1 :=
        ⟨⟨q.out⁻¹ * x, QuotientGroup.eq.mp
          ((QuotientGroup.out_eq' q).trans (Finset.mem_filter.mp hx).2.symm)⟩, by group⟩
      have hθk : ∀ m : ℕ, (θ ^ m) k.1 ∈ K := fun m ↦ by
        induction m with
        | zero => exact k.2
        | succ m ih => rw [pow_succ', MulAut.mul_apply]; exact hK _ ih
      rw [hk, mul_inv_rev, map_mul]
      have hrew : k.1⁻¹ * q.out⁻¹ * ι γ * ((θ ^ r) q.out * (θ ^ r) k.1) =
          k.1⁻¹ * ((q.out⁻¹ * ι γ * (θ ^ r) q.out) * (θ ^ r) k.1) := by group
      rw [hrew, hφ.1 _ (K.inv_mem k.2), hφ.2 _ (hθk r)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine congrArg Nat.cast (Nat.card_congr (α := K)
      (β := {x : G // x ∈ Finset.univ.filter (fun x : G ↦ (QuotientGroup.mk x : G ⧸ K) = q)})
      { toFun := fun k ↦ ⟨q.out * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (QuotientGroup.eq.mpr (by simp [mul_inv_rev, k.2])).trans (QuotientGroup.out_eq' q)⟩⟩
        invFun := fun x ↦ ⟨q.out⁻¹ * x.1, QuotientGroup.eq.mp
          ((QuotientGroup.out_eq' q).trans (Finset.mem_filter.mp x.2).2.symm)⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group) })
  have hterm_γ (γ : Γ) :
      ∑ q : G ⧸ K, φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) * LinearMap.trace ℂ W (ξ γ) =
        (Nat.card K : ℂ)⁻¹ *
          (LinearMap.trace ℂ W (ξ γ) * (Nat.card (twistedCentralizer (θ ^ r) (ι γ)) : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ι γ) φ) := by
    rw [← Finset.sum_mul, hcoset_to_G γ, twistedOrbitalIntegral]
    have hC_ne : (Nat.card (twistedCentralizer (θ ^ r) (ι γ)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hC_ne]
  simp_rw [hterm_γ, ← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hθr_ι : ∀ (m : ℕ) (α : Γ), (θ ^ m) (ι α) = ι α := fun m α ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hι α]
  have hconj_const (c : ConjClasses Γ) :
      ∑ γ ∈ Finset.univ.filter (fun γ : Γ ↦ ConjClasses.mk γ = c),
          LinearMap.trace ℂ W (ξ γ) * (Nat.card (twistedCentralizer (θ ^ r) (ι γ)) : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ι γ) φ =
        ((Nat.card Γ : ℂ) / (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
          (LinearMap.trace ℂ W (ξ c.out) * (Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ι c.out) φ) := by
    have hval : ∀ γ ∈ Finset.univ.filter (fun γ : Γ ↦ ConjClasses.mk γ = c),
        LinearMap.trace ℂ W (ξ γ) * (Nat.card (twistedCentralizer (θ ^ r) (ι γ)) : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ι γ) φ =
          LinearMap.trace ℂ W (ξ c.out) * (Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) : ℂ) *
            twistedOrbitalIntegral (θ ^ r) (ι c.out) φ := by
      intro γ hγ
      obtain ⟨α, hα⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((Quotient.out_eq c).trans (Finset.mem_filter.mp hγ).2.symm))
      have hι_tw : ι γ = twistedConj (θ ^ r) (ι α) (ι c.out) := by
        rw [← hα, map_mul, map_mul, map_inv, twistedConj_eq, hθr_ι r α]
      rw [show LinearMap.trace ℂ W (ξ γ) = LinearMap.trace ℂ W (ξ c.out) by
          rw [← hα, map_mul ξ, map_mul ξ, LinearMap.trace_mul_cycle, ← map_mul ξ, ← map_mul ξ,
            inv_mul_cancel, one_mul],
        show Nat.card (twistedCentralizer (θ ^ r) (ι γ)) =
          Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) by
          rw [hι_tw, twistedCentralizer_twistedConj]
          exact Nat.card_congr (Subgroup.equivMapOfInjective _ (MulAut.conj (ι α)).toMonoidHom
            (MulAut.conj (ι α)).injective).toEquiv.symm,
        hι_tw, twistedOrbitalIntegral_twistedConj]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [eq_div_iff (Nat.cast_ne_zero.mpr
      (Nat.card_pos (α := Subgroup.centralizer ({c.out} : Set Γ))).ne')]
    exact_mod_cast (by
      rw [← twistedCentralizer_one_eq_centralizer,
        show (Finset.univ.filter (fun γ : Γ ↦ ConjClasses.mk γ = c)).card =
          Nat.card {γ : Γ // ∃ α : Γ, twistedConj (1 : MulAut Γ) α c.out = γ} by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          exact Nat.card_congr
            ⟨fun γ ↦ ⟨γ.1, let ⟨α, hα⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
                ((Quotient.out_eq c).trans (Finset.mem_filter.mp γ.2).2.symm))
                ⟨α, by rw [twistedConj_eq]; exact hα⟩⟩,
              fun γ ↦ ⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ γ.1,
                let ⟨α, hα⟩ := γ.2
                (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
                  ⟨α, by rwa [twistedConj_eq] at hα⟩)).symm.trans (Quotient.out_eq c)⟩⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩]
      exact card_twistedOrbit_mul_card_twistedCentralizer (1 : MulAut Γ) c.out :
      (Finset.univ.filter (fun γ : Γ ↦ ConjClasses.mk γ = c)).card *
        Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) = Nat.card Γ)
  simp_rw [hconj_const]
  rw [mul_left_comm, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by
    field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := Γ)).ne'])

/-- **Kottwitz–Rapoport–Zink double-coset trace formula with local system**: for any finite group
`G`, automorphism `θ`, `θ`-stable level `K ≤ G`, finite Frobenius-fixed discrete group
`ι : Γ →* G`, finite-dimensional representation `ξ : Γ → End_ℂ(W)`, and bi-`K`-invariant Hecke
kernel `φ : G → ℂ`,
`Tr(T_φ ∘ Frob_θ^r | AutomorphicSection ι K ξ) = |K|⁻¹ · ∑_{[γ] ∈ ConjClasses Γ}
  (Tr(ξ γ) · |G_{ι γ, θ^r}| / |C_Γ(γ)|) · TO_{ι γ, θ^r}(φ)`. -/
theorem trace_heckeOp_comp_frobOp_pow_eq_kottwitzSum [Finite G] [Finite Γ]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ι : Γ →* G) (K : Subgroup G) (ξ : Representation ℂ Γ W)
    (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ)
    {φ : G → ℂ} (hφ : IsBiKInvariant K φ) (r : ℕ) :
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite (ConjClasses Γ)
    LinearMap.trace ℂ (AutomorphicSection ι K ξ)
        (heckeOp ι K ξ φ hφ * (frobOp ι K ξ θ hK hι) ^ r) =
      (Nat.card K : ℂ)⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W (ξ c.out) *
            (Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        twistedOrbitalIntegral (θ ^ r) (ι c.out) φ := by
  intro _
  classical
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K); let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype G := Fintype.ofFinite G
  have hfrob_pow_inv : ∀ (m : ℕ) (f : G ⧸ K → W),
      f ∈ AutomorphicSection ι K ξ →
        ((ambientFrobOp (W := W) K θ hK) ^ m) f ∈ AutomorphicSection ι K ξ := fun m ↦ by
    induction m with
    | zero => exact fun _ hf ↦ hf
    | succ _ ih =>
      intro f hf; rw [pow_succ', mul_apply_eq_comp]
      exact ambientFrobOp_mapsTo ι K ξ θ hK hι (ih f hf)
  have hfrob_pow_val : ∀ (m : ℕ) (f : AutomorphicSection ι K ξ),
      (((frobOp ι K ξ θ hK hι) ^ m) f).1 = ((ambientFrobOp (W := W) K θ hK) ^ m) f.1 := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ _ ih =>
      intro f; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change ambientFrobOp K θ hK (((frobOp ι K ξ θ hK hι) ^ _) f).1 = _; rw [ih f]
  let T_amb : Module.End ℂ (G ⧸ K → W) := (ambientHeckeOp K φ).comp ((ambientFrobOp K θ hK) ^ r)
  have hT_inv : ∀ f ∈ AutomorphicSection ι K ξ, T_amb f ∈ AutomorphicSection ι K ξ :=
    fun f hf ↦ ambientHeckeOp_mapsTo ι K ξ hφ (hfrob_pow_inv r f hf)
  have hop_eq : heckeOp ι K ξ φ hφ * (frobOp ι K ξ θ hK hι) ^ r = T_amb.restrict hT_inv := by
    ext ⟨f, hf⟩ q
    change ambientHeckeOp K φ (((frobOp ι K ξ θ hK hι) ^ r) ⟨f, hf⟩).1 q = _
    rw [hfrob_pow_val r ⟨f, hf⟩]; rfl
  rw [hop_eq, avgProjector_comp_eq_trace_restrict ι K ξ T_amb hT_inv, LinearMap.trace_comp_comm',
    trace_pi_eq_sum_diag]
  have hdiag (q : G ⧸ K) :
      LinearMap.trace ℂ W ((LinearMap.proj q).comp
          (((avgProjector ι K ξ).comp T_amb).comp (LinearMap.single ℂ (fun _ : G ⧸ K ↦ W) q))) =
        (Nat.card Γ : ℂ)⁻¹ * ∑ γ : Γ,
          φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) * LinearMap.trace ℂ W (ξ γ) := by
    have hblock :
        (LinearMap.proj q).comp
          (((avgProjector ι K ξ).comp T_amb).comp (LinearMap.single ℂ (fun _ : G ⧸ K ↦ W) q)) =
        (Nat.card Γ : ℂ)⁻¹ • ∑ γ : Γ, φ (q.out⁻¹ * ι γ * (θ ^ r) q.out) • ξ γ := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, avgProjector, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun γ ↦ ?_
      change ξ γ⁻¹ (∑ q₂ : G ⧸ K, φ ((ι γ • q).out⁻¹ * q₂.out) •
          ((ambientFrobOp (W := W) K θ hK) ^ r)
            (LinearMap.single ℂ (fun _ : G ⧸ K ↦ W) q w) q₂) =
        φ (q.out⁻¹ * ι γ⁻¹ * (θ ^ r) q.out) • ξ γ⁻¹ w
      have hsing (q₂ : G ⧸ K) :
          ((ambientFrobOp (W := W) K θ hK) ^ r)
            (LinearMap.single ℂ (fun _ : G ⧸ K ↦ W) q w) q₂ =
            if q₂ = (cosetFrobEquiv K θ hK)^[r] q then w else 0 := by
        rw [ambientFrobOp_pow_apply, LinearMap.single_apply, Pi.single_apply]
        have hiff := iterate_symm_eq_iff (cosetFrobEquiv K θ hK) r q₂ q
        by_cases hq : q₂ = (cosetFrobEquiv K θ hK)^[r] q
        · rw [ite_eq_left (hiff.mpr hq), ite_eq_left hq]
        · rw [ite_eq_right (mt hiff.mp hq), ite_eq_right hq]
      simp_rw [hsing]
      rw [Finset.sum_eq_single ((cosetFrobEquiv K θ hK)^[r] q)]
      · rw [ite_eq_left rfl, map_smul]; congr 1
        have h2 : (cosetFrobEquiv K θ hK)^[r] q = QuotientGroup.mk ((θ ^ r) q.out) := by
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          exact cosetFrobEquiv_pow_mk K θ hK r q.out
        rw [smul_coset_eq_mk (ι γ) q, h2, biKInvariant_apply_out hφ, map_inv]
        congr 1; group
      · intro _ _ hne; rw [ite_eq_right hne, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hblock, map_smul, map_sum, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul])
  simp_rw [hdiag, ← Finset.mul_sum]
  exact kottwitzSum_eq_avg_coset_sum ι K ξ θ hK hι hφ r

private lemma card_subgroup_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) :
    Nat.card (K₁.prod K₂) = Nat.card K₁ * Nat.card K₂ := by
  have e : K₁.prod K₂ ≃ K₁ × K₂ :=
    ⟨fun k ↦ (⟨k.1.1, k.2.1⟩, ⟨k.1.2, k.2.2⟩), fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]

/-- **Kottwitz–Rapoport–Zink prime-to-`p` × `p`-adic product trace formula**: specializing
`trace_heckeOp_comp_frobOp_pow_eq_kottwitzSum` to `G = G^p × G_p`, `K = K^p × K_p`,
`θ = (1, θ_p)`, and `φ = φ^p ⊗ φ_p` yields the exact product of prime-to-`p` untwisted orbital
integrals and `p`-adic twisted orbital integrals. -/
theorem trace_heckeOp_comp_frobOp_pow_prod_eq_kottwitzSum
    {GpPrime Gp : Type*} [Group GpPrime] [Group Gp] [Finite GpPrime] [Finite Gp] [Finite Γ]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ιpPrime : Γ →* GpPrime) (ιp : Γ →* Gp) (KpPrime : Subgroup GpPrime) (Kp : Subgroup Gp)
    (ξ : Representation ℂ Γ W) (θp : MulAut Gp) (hKp : ∀ k ∈ Kp, θp k ∈ Kp)
    (hιp : ∀ γ : Γ, θp (ιp γ) = ιp γ)
    {φpPrime : GpPrime → ℂ} {φp : Gp → ℂ}
    (hφpPrime : IsBiKInvariant KpPrime φpPrime) (hφp : IsBiKInvariant Kp φp) (r : ℕ) :
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite (ConjClasses Γ)
    let ι_prod : Γ →* GpPrime × Gp := ιpPrime.prod ιp
    let K : Subgroup (GpPrime × Gp) := KpPrime.prod Kp
    let θ : MulAut (GpPrime × Gp) := MulEquiv.prodCongr 1 θp
    let hK : ∀ k ∈ K, θ k ∈ K := fun k hk ↦ ⟨hk.1, hKp k.2 hk.2⟩
    let hι : ∀ γ : Γ, θ (ι_prod γ) = ι_prod γ := fun γ ↦ Prod.ext rfl (hιp γ)
    let hφ : IsBiKInvariant K (fun x ↦ φpPrime x.1 * φp x.2) :=
      ⟨fun k hk g ↦ congr_arg₂ (· * ·) (hφpPrime.1 k.1 hk.1 g.1) (hφp.1 k.2 hk.2 g.2),
       fun k hk g ↦ congr_arg₂ (· * ·) (hφpPrime.2 k.1 hk.1 g.1) (hφp.2 k.2 hk.2 g.2)⟩
    LinearMap.trace ℂ (AutomorphicSection ι_prod K ξ)
        (heckeOp ι_prod K ξ (fun x ↦ φpPrime x.1 * φp x.2) hφ *
          (frobOp ι_prod K ξ θ hK hι) ^ r) =
      ((Nat.card KpPrime : ℂ) * (Nat.card Kp : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        ((LinearMap.trace ℂ W (ξ c.out) *
            (Nat.card (Subgroup.centralizer ({ιpPrime c.out} : Set GpPrime)) : ℂ) *
            (Nat.card (twistedCentralizer (θp ^ r) (ιp c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιpPrime c.out) φpPrime *
        twistedOrbitalIntegral (θp ^ r) (ιp c.out) φp := by
  intro _ ι_prod K θ hK hι hφ
  rw [trace_heckeOp_comp_frobOp_pow_eq_kottwitzSum ι_prod K ξ θ hK hι hφ r, card_subgroup_prod,
    Nat.cast_mul]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hθ_pow : θ ^ r = MulEquiv.prodCongr (1 : MulAut GpPrime) (θp ^ r) := by
    simpa only [one_pow] using prodCongr_pow (1 : MulAut GpPrime) θp r
  rw [hθ_pow, twistedOrbitalIntegral_primeToP_mul_pAdic, card_twistedCentralizer_prod,
    twistedCentralizer_one_eq_centralizer, Nat.cast_mul]
  dsimp only [ι_prod, MonoidHom.prod_apply]; ring

/-- Neatness (freeness) of the left `Γ`-action on `G ⧸ K` induced by `ι : Γ →* G`. -/
def IsFreeOnCosets (ι : Γ →* G) (K : Subgroup G) : Prop :=
  ∀ (γ : Γ) (q : G ⧸ K), ι γ • q = q → γ = 1

/-- The setoid of left `Γ`-orbits on `G ⧸ K` via `ι : Γ →* G`. -/
def doubleCosetSetoid (ι : Γ →* G) (K : Subgroup G) : Setoid (G ⧸ K) where
  r q₁ q₂ := ∃ γ : Γ, ι γ • q₁ = q₂
  iseqv :=
    { refl := fun q ↦ ⟨1, by rw [map_one, one_smul]⟩
      symm := fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by rw [← hγ, map_inv, inv_smul_smul]⟩
      trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₂ * γ₁, by rw [map_mul, mul_smul, h₁, h₂]⟩ }

/-- Finite-level double-coset quotient `Γ \ (G / K)`. -/
abbrev DoubleCosetSpace (ι : Γ →* G) (K : Subgroup G) : Type _ :=
  Quotient (doubleCosetSetoid ι K)

/-- Graph pairs `(q₁, q₂) ∈ (G / K)²` with relative position `q₁⁻¹ · q₂ ∈ S`. -/
@[ext]
structure DoubleCosetCorrPair (K : Subgroup G) (S : Set G) where
  /-- Source left coset `q₁ ∈ G / K`. -/
  srcCoset : G ⧸ K
  /-- Target left coset `q₂ ∈ G / K`. -/
  tgtCoset : G ⧸ K
  /-- Relative-position membership `q₁.out⁻¹ * q₂.out ∈ S`. -/
  mem_subset : srcCoset.out⁻¹ * tgtCoset.out ∈ S

@[expose]
instance [Finite G] (K : Subgroup G) (S : Set G) : Finite (DoubleCosetCorrPair K S) :=
  Finite.of_injective (fun p : DoubleCosetCorrPair K S ↦ (p.srcCoset, p.tgtCoset))
    fun _ _ h ↦ DoubleCosetCorrPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Diagonal left `Γ`-orbit setoid on `DoubleCosetCorrPair K S`. -/
def doubleCosetCorrSetoid (ι : Γ →* G) (K : Subgroup G) (S : Set G) :
    Setoid (DoubleCosetCorrPair K S) where
  r p₁ p₂ := ∃ γ : Γ, ι γ • p₁.srcCoset = p₂.srcCoset ∧ ι γ • p₁.tgtCoset = p₂.tgtCoset
  iseqv :=
    { refl := fun _ ↦ ⟨1, by rw [map_one, one_smul], by rw [map_one, one_smul]⟩
      symm := fun ⟨γ, h₁, h₂⟩ ↦
        ⟨γ⁻¹, by rw [← h₁, map_inv, inv_smul_smul], by rw [← h₂, map_inv, inv_smul_smul]⟩
      trans := fun ⟨γ₁, h₁, h₂⟩ ⟨γ₂, h₃, h₄⟩ ↦
        ⟨γ₂ * γ₁, by rw [map_mul, mul_smul, h₁, h₃], by rw [map_mul, mul_smul, h₂, h₄]⟩ }

/-- Finite-level Hecke correspondence space `Γ \ {(q₁, q₂) ∈ (G/K)² | q₁⁻¹ q₂ ∈ S}`. -/
abbrev DoubleCosetCorrSpace (ι : Γ →* G) (K : Subgroup G) (S : Set G) : Type _ :=
  Quotient (doubleCosetCorrSetoid ι K S)

private lemma isBiKInvariant_indicator_of_mem {K : Subgroup G} {S : Set G}
    (hS_left : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S) (hS_right : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S) :
    IsBiKInvariant K (S.indicator (1 : G → ℂ)) :=
  ⟨fun k hk g ↦ by
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hS_left k hk g hg)]; rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem fun h ↦ hg (by
        simpa [inv_mul_cancel_left] using hS_left k⁻¹ (K.inv_mem hk) (k * g) h)],
   fun k hk g ↦ by
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hS_right k hk g hg)]; rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem fun h ↦ hg (by
        simpa [mul_inv_cancel_right] using hS_right k⁻¹ (K.inv_mem hk) (g * k) h)]⟩

private lemma mem_S_iff_out {K : Subgroup G} {S : Set G}
    (hS_left : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S) (hS_right : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S)
    (x y : G) :
    (QuotientGroup.mk x : G ⧸ K).out⁻¹ * (QuotientGroup.mk y : G ⧸ K).out ∈ S ↔ x⁻¹ * y ∈ S := by
  have heq := biKInvariant_apply_out (isBiKInvariant_indicator_of_mem hS_left hS_right) x y
  constructor <;> intro h <;> by_contra hnot
  · rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem h] at heq; exact zero_ne_one heq.symm
  · rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem h] at heq; exact zero_ne_one heq

private lemma cosetFrobEquiv_smul [Finite G] (ι : Γ →* G) (K : Subgroup G) (θ : MulAut G)
    (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ) (γ : Γ) (q : G ⧸ K) :
    cosetFrobEquiv K θ hK (ι γ • q) = ι γ • cosetFrobEquiv K θ hK q := by
  induction q using QuotientGroup.induction_on with | H x =>
  change cosetFrobEquiv K θ hK (QuotientGroup.mk (ι γ * x)) = QuotientGroup.mk (ι γ * θ x)
  rw [cosetFrobEquiv_mk, map_mul, hι γ]

private lemma cosetFrobEquiv_symm_smul [Finite G] (ι : Γ →* G) (K : Subgroup G) (θ : MulAut G)
    (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ) (γ : Γ) (q : G ⧸ K) :
    (cosetFrobEquiv K θ hK).symm (ι γ • q) = ι γ • (cosetFrobEquiv K θ hK).symm q := by
  induction q using QuotientGroup.induction_on with | H x =>
  change (cosetFrobEquiv K θ hK).symm (QuotientGroup.mk (ι γ * x)) =
    QuotientGroup.mk (ι γ * θ.symm x)
  rw [cosetFrobEquiv_symm_mk, map_mul, θ.symm_apply_eq.mpr (hι γ).symm]

private lemma cosetFrobEquiv_pow_smul [Finite G] (ι : Γ →* G) (K : Subgroup G) (θ : MulAut G)
    (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ) (r : ℕ) (γ : Γ) (q : G ⧸ K) :
    (cosetFrobEquiv K θ hK)^[r] (ι γ • q) = ι γ • (cosetFrobEquiv K θ hK)^[r] q := by
  induction r generalizing q with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      cosetFrobEquiv_smul ι K θ hK hι, ih]

private lemma cosetFrobEquiv_pair_mem [Finite G] {K : Subgroup G} {θ : MulAut G}
    (hK : ∀ k ∈ K, θ k ∈ K) {S : Set G} (hS_l : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S)
    (hS_r : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S) (hS_θ : ∀ g ∈ S, θ g ∈ S) (p : DoubleCosetCorrPair K S) :
    (cosetFrobEquiv K θ hK p.srcCoset).out⁻¹ * (cosetFrobEquiv K θ hK p.tgtCoset).out ∈ S := by
  rcases p with ⟨q₁, q₂, hp⟩
  have h1 := (mem_S_iff_out hS_l hS_r q₁.out q₂.out).mp (by simpa [QuotientGroup.out_eq'] using hp)
  have h2 := (mem_S_iff_out hS_l hS_r (θ q₁.out) (θ q₂.out)).mpr
    (by simpa [map_mul, map_inv] using hS_θ _ h1)
  rwa [← cosetFrobEquiv_mk K θ hK, ← cosetFrobEquiv_mk K θ hK, QuotientGroup.out_eq',
    QuotientGroup.out_eq'] at h2

private lemma cosetFrobEquiv_symm_pair_mem [Finite G] {K : Subgroup G} {θ : MulAut G}
    (hK : ∀ k ∈ K, θ k ∈ K) {S : Set G} (hS_l : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S)
    (hS_r : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S) (hS_θ : ∀ g ∈ S, θ g ∈ S) (p : DoubleCosetCorrPair K S) :
    ((cosetFrobEquiv K θ hK).symm p.srcCoset).out⁻¹ *
      ((cosetFrobEquiv K θ hK).symm p.tgtCoset).out ∈ S := by
  rcases p with ⟨q₁, q₂, hp⟩
  have h1 := (mem_S_iff_out hS_l hS_r q₁.out q₂.out).mp (by simpa [QuotientGroup.out_eq'] using hp)
  have h2 := (mem_S_iff_out hS_l hS_r (θ.symm q₁.out) (θ.symm q₂.out)).mpr
    (by simpa [map_mul, map_inv] using symm_mem_of_aut_mapsTo hS_θ h1)
  rwa [← cosetFrobEquiv_symm_mk K θ hK, ← cosetFrobEquiv_symm_mk K θ hK, QuotientGroup.out_eq',
    QuotientGroup.out_eq'] at h2

/-- Canonical `FiniteEtaleCorrespondence` on the double-coset quotient `Γ \ (G / K)` attached to a
`K`-bi-invariant, `θ`-stable subset `S ⊆ G`, with geometric Frobenius induced by `θ⁻¹`. -/
def doubleCosetCorrespondence [Finite G] (ι : Γ →* G) (K : Subgroup G) (θ : MulAut G)
    (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ) {S : Set G}
    (hS_left : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S) (hS_right : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S)
    (hS_θ : ∀ g ∈ S, θ g ∈ S) :
    FiniteEtaleCorrespondence (DoubleCosetSpace ι K) (DoubleCosetCorrSpace ι K S) where
  frobX :=
    ⟨fun x ↦ Quotient.liftOn' x
        (fun q ↦ Quotient.mk (doubleCosetSetoid ι K) ((cosetFrobEquiv K θ hK).symm q))
        fun q₁ _ ⟨γ, hγ⟩ ↦ Quotient.sound (s := doubleCosetSetoid ι K)
          ⟨γ, by rw [← cosetFrobEquiv_symm_smul ι K θ hK hι γ q₁, hγ]⟩,
      fun x ↦ Quotient.liftOn' x
        (fun q ↦ Quotient.mk (doubleCosetSetoid ι K) (cosetFrobEquiv K θ hK q))
        fun q₁ _ ⟨γ, hγ⟩ ↦ Quotient.sound (s := doubleCosetSetoid ι K)
          ⟨γ, by rw [← cosetFrobEquiv_smul ι K θ hK hι γ q₁, hγ]⟩,
      fun x ↦ Quotient.inductionOn' x fun q ↦
        congrArg (Quotient.mk (doubleCosetSetoid ι K)) (Equiv.apply_symm_apply _ q),
      fun x ↦ Quotient.inductionOn' x fun q ↦
        congrArg (Quotient.mk (doubleCosetSetoid ι K)) (Equiv.symm_apply_apply _ q)⟩
  frobC :=
    ⟨fun c ↦ Quotient.liftOn' c
        (fun p ↦ Quotient.mk (doubleCosetCorrSetoid ι K S)
          ⟨(cosetFrobEquiv K θ hK).symm p.srcCoset, (cosetFrobEquiv K θ hK).symm p.tgtCoset,
            cosetFrobEquiv_symm_pair_mem hK hS_left hS_right hS_θ p⟩)
        fun p₁ _ ⟨γ, h₁, h₂⟩ ↦ Quotient.sound (s := doubleCosetCorrSetoid ι K S)
          ⟨γ, by rw [← cosetFrobEquiv_symm_smul ι K θ hK hι γ p₁.srcCoset, h₁],
            by rw [← cosetFrobEquiv_symm_smul ι K θ hK hι γ p₁.tgtCoset, h₂]⟩,
      fun c ↦ Quotient.liftOn' c
        (fun p ↦ Quotient.mk (doubleCosetCorrSetoid ι K S)
          ⟨cosetFrobEquiv K θ hK p.srcCoset, cosetFrobEquiv K θ hK p.tgtCoset,
            cosetFrobEquiv_pair_mem hK hS_left hS_right hS_θ p⟩)
        fun p₁ _ ⟨γ, h₁, h₂⟩ ↦ Quotient.sound (s := doubleCosetCorrSetoid ι K S)
          ⟨γ, by rw [← cosetFrobEquiv_smul ι K θ hK hι γ p₁.srcCoset, h₁],
            by rw [← cosetFrobEquiv_smul ι K θ hK hι γ p₁.tgtCoset, h₂]⟩,
      fun c ↦ Quotient.inductionOn' c fun p ↦
        congrArg (Quotient.mk (doubleCosetCorrSetoid ι K S)) (DoubleCosetCorrPair.ext
          (Equiv.apply_symm_apply _ p.srcCoset) (Equiv.apply_symm_apply _ p.tgtCoset)),
      fun c ↦ Quotient.inductionOn' c fun p ↦
        congrArg (Quotient.mk (doubleCosetCorrSetoid ι K S)) (DoubleCosetCorrPair.ext
          (Equiv.symm_apply_apply _ p.srcCoset) (Equiv.symm_apply_apply _ p.tgtCoset))⟩
  src := fun c ↦ Quotient.liftOn' c (fun p ↦ Quotient.mk (doubleCosetSetoid ι K) p.srcCoset)
    fun _ _ ⟨γ, h₁, _⟩ ↦ Quotient.sound (s := doubleCosetSetoid ι K) ⟨γ, h₁⟩
  tgt := fun c ↦ Quotient.liftOn' c (fun p ↦ Quotient.mk (doubleCosetSetoid ι K) p.tgtCoset)
    fun _ _ ⟨γ, _, h₂⟩ ↦ Quotient.sound (s := doubleCosetSetoid ι K) ⟨γ, h₂⟩
  src_frob := fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl
  tgt_frob := fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl

private lemma doubleCosetCorrespondence_frobX_pow_mk [Finite G] (ι : Γ →* G) (K : Subgroup G)
    (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K) (hι : ∀ γ : Γ, θ (ι γ) = ι γ) {S : Set G}
    (hS_l : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S) (hS_r : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S)
    (hS_θ : ∀ g ∈ S, θ g ∈ S) (r : ℕ) (q : G ⧸ K) :
    (doubleCosetCorrespondence ι K θ hK hι hS_l hS_r hS_θ).frobX^[r]
        (Quotient.mk (doubleCosetSetoid ι K) q) =
      Quotient.mk (doubleCosetSetoid ι K) ((cosetFrobEquiv K θ hK).symm^[r] q) := by
  induction r generalizing q with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih ((cosetFrobEquiv K θ hK).symm q)

/-- **Kottwitz–Rapoport–Zink fixed-point count for finite étale double-coset correspondences**:
under neatness (`IsFreeOnCosets ι K`), the exact cardinality of twisted fixed points
`#Fix_r(doubleCosetCorrespondence)` equals the Kottwitz orbital-integral sum of `1_S`. -/
theorem card_fixedPoints_doubleCoset_correspondence_eq_kottwitzSum [Finite G] [Finite Γ]
    (ι : Γ →* G) (K : Subgroup G) (θ : MulAut G) (hK : ∀ k ∈ K, θ k ∈ K)
    (hι : ∀ γ : Γ, θ (ι γ) = ι γ) (hfree : IsFreeOnCosets ι K) {S : Set G}
    (hS_left : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S) (hS_right : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S)
    (hS_θ : ∀ g ∈ S, θ g ∈ S) (r : ℕ) :
    let _ : DecidableEq (DoubleCosetSpace ι K) := Classical.decEq _
    let _ : Fintype (DoubleCosetCorrSpace ι K S) := Fintype.ofFinite _
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    (((doubleCosetCorrespondence ι K θ hK hι hS_left hS_right hS_θ).fixedPoints r).card : ℂ) =
      (Nat.card K : ℂ)⁻¹ * ∑ c : ConjClasses Γ,
        ((Nat.card (twistedCentralizer (θ ^ r) (ι c.out)) : ℂ) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        twistedOrbitalIntegral (θ ^ r) (ι c.out) (S.indicator 1) := by
  intro _ _ _
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K); let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  let _ : DecidableEq (DoubleCosetCorrSpace ι K S) := Classical.decEq _
  let Γ_corr := doubleCosetCorrespondence ι K θ hK hι hS_left hS_right hS_θ
  have hbi := isBiKInvariant_indicator_of_mem hS_left hS_right
  have htr1 : ∀ γ : Γ, LinearMap.trace ℂ ℂ ((1 : Representation ℂ Γ ℂ) γ) = 1 := fun _ ↦ by
    change LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = 1
    rw [LinearMap.trace_one, Module.finrank_self, Nat.cast_one]
  have h_kott := kottwitzSum_eq_avg_coset_sum ι K (1 : Representation ℂ Γ ℂ) θ hK hι hbi r
  dsimp only at h_kott; simp_rw [htr1, mul_one, one_mul] at h_kott
  rw [← h_kott, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := Γ)).ne')]
  let Pairs := {p : (G ⧸ K) × Γ // p.1.out⁻¹ * ι p.2 * (θ ^ r) p.1.out ∈ S}
  let _ : Fintype Pairs := Fintype.ofFinite Pairs
  have hpow_out (q : G ⧸ K) : (cosetFrobEquiv K θ hK)^[r] q = QuotientGroup.mk ((θ ^ r) q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    exact cosetFrobEquiv_pow_mk K θ hK r q.out
  have h_rhs_card :
      ∑ q : G ⧸ K, ∑ γ : Γ, (S.indicator (1 : G → ℂ)) (q.out⁻¹ * ι γ * (θ ^ r) q.out) =
        (Nat.card Pairs : ℂ) := by
    rw [← Fintype.sum_prod_type
      (fun p : (G ⧸ K) × Γ ↦ (S.indicator (1 : G → ℂ)) (p.1.out⁻¹ * ι p.2 * (θ ^ r) p.1.out)),
      show (∑ p : (G ⧸ K) × Γ, (S.indicator (1 : G → ℂ)) (p.1.out⁻¹ * ι p.2 * (θ ^ r) p.1.out)) =
        ((Finset.univ.filter fun p : (G ⧸ K) × Γ ↦
          p.1.out⁻¹ * ι p.2 * (θ ^ r) p.1.out ∈ S).card : ℂ) by
        rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hm : p.1.out⁻¹ * ι p.2 * (θ ^ r) p.1.out ∈ S
        · rw [Set.indicator_of_mem hm, ite_eq_left hm]; rfl
        · rw [Set.indicator_of_notMem hm, ite_eq_right hm],
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast (Nat.card_congr
      ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
        fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩)
  rw [h_rhs_card]
  have hpair_mem (q : G ⧸ K) (γ : Γ) (hm : q.out⁻¹ * ι γ * (θ ^ r) q.out ∈ S) :
      q.out⁻¹ * (ι γ • (cosetFrobEquiv K θ hK)^[r] q).out ∈ S := by
    have hiff := mem_S_iff_out hS_left hS_right q.out (ι γ * (θ ^ r) q.out)
    rw [QuotientGroup.out_eq' q, show QuotientGroup.mk (ι γ * (θ ^ r) q.out) =
        ι γ • (cosetFrobEquiv K θ hK)^[r] q from by rw [hpow_out q]; rfl] at hiff
    exact hiff.mpr (by simpa [mul_assoc] using hm)
  let π : Pairs → Γ_corr.fixedPoints r := fun p ↦
    ⟨Quotient.mk (doubleCosetCorrSetoid ι K S)
        ⟨p.1.1, ι p.1.2 • (cosetFrobEquiv K θ hK)^[r] p.1.1, hpair_mem p.1.1 p.1.2 p.2⟩,
      (Γ_corr.mem_fixedPoints_iff r _).mpr (by
        change Γ_corr.frobX^[r] (Quotient.mk (doubleCosetSetoid ι K)
            (ι p.1.2 • (cosetFrobEquiv K θ hK)^[r] p.1.1)) =
          Quotient.mk (doubleCosetSetoid ι K) p.1.1
        rw [doubleCosetCorrespondence_frobX_pow_mk]
        refine (Quotient.sound (s := doubleCosetSetoid ι K) ⟨p.1.2, ?_⟩).symm
        have hsmul : ∀ (m : ℕ) (q : G ⧸ K), (cosetFrobEquiv K θ hK).symm^[m] (ι p.1.2 • q) =
            ι p.1.2 • (cosetFrobEquiv K θ hK).symm^[m] q := fun m ↦ by
          induction m with
          | zero => intro _; rfl
          | succ _ ihm => intro _; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
              cosetFrobEquiv_symm_smul ι K θ hK hι, ihm]
        rw [hsmul r, iterate_symm_apply_apply])⟩
  have hcard_nat : Nat.card Γ * (Γ_corr.fixedPoints r).card = Nat.card Pairs := by
    rw [Nat.card_eq_fintype_card (α := Γ), ← Fintype.card_coe (Γ_corr.fixedPoints r),
      ← Finset.card_univ (α := Γ_corr.fixedPoints r), mul_comm, ← smul_eq_mul, ← Finset.sum_const,
      Nat.card_eq_fintype_card (α := Pairs), ← Finset.card_univ (α := Pairs),
      Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases c with ⟨c_val, hc_fix⟩
    induction c_val using Quotient.inductionOn' with | h cp =>
    have hfix : Γ_corr.frobX^[r] (Quotient.mk (doubleCosetSetoid ι K) cp.tgtCoset) =
        Quotient.mk (doubleCosetSetoid ι K) cp.srcCoset :=
      (Γ_corr.mem_fixedPoints_iff r _).mp hc_fix
    rw [doubleCosetCorrespondence_frobX_pow_mk] at hfix
    obtain ⟨γ₀, hγ₀⟩ := Quotient.exact (s := doubleCosetSetoid ι K) hfix.symm
    have hq₂_eq : cp.tgtCoset = ι γ₀ • (cosetFrobEquiv K θ hK)^[r] cp.srcCoset := by
      rw [(iterate_symm_eq_iff (cosetFrobEquiv K θ hK) r cp.tgtCoset (ι γ₀ • cp.srcCoset)).mp
          hγ₀.symm,
        cosetFrobEquiv_pow_smul ι K θ hK hι]
    have hbase_mem : cp.srcCoset.out⁻¹ * ι γ₀ * (θ ^ r) cp.srcCoset.out ∈ S := by
      have hiff := mem_S_iff_out hS_left hS_right cp.srcCoset.out (ι γ₀ * (θ ^ r) cp.srcCoset.out)
      have hmk : QuotientGroup.mk (ι γ₀ * (θ ^ r) cp.srcCoset.out) = cp.tgtCoset := by
        rw [hq₂_eq, hpow_out cp.srcCoset]; rfl
      rw [QuotientGroup.out_eq' cp.srcCoset, hmk] at hiff
      simpa [mul_assoc] using hiff.mp cp.mem_subset
    have hfib_mem (α : Γ) :
        (ι α • cp.srcCoset).out⁻¹ * ι (α * γ₀ * α⁻¹) * (θ ^ r) (ι α • cp.srcCoset).out ∈ S := by
      have hθr_α : ∀ m : ℕ, (θ ^ m) (ι α) = ι α := fun m ↦ by
        induction m with
        | zero => rfl
        | succ _ ihm => rw [pow_succ', MulAut.mul_apply, ihm, hι α]
      have h2 : (QuotientGroup.mk (ι (α * γ₀ * α⁻¹) * (θ ^ r) (ι α • cp.srcCoset).out) : G ⧸ K) =
          QuotientGroup.mk (ι α * (ι γ₀ * (θ ^ r) cp.srcCoset.out)) := by
        change ι (α * γ₀ * α⁻¹) • (QuotientGroup.mk ((θ ^ r) (ι α • cp.srcCoset).out) : G ⧸ K) = _
        rw [← hpow_out (ι α • cp.srcCoset), smul_coset_eq_mk (ι α) cp.srcCoset,
          cosetFrobEquiv_pow_mk, map_mul (θ ^ r), hθr_α r]
        change (QuotientGroup.mk (ι (α * γ₀ * α⁻¹) * (ι α * (θ ^ r) cp.srcCoset.out)) : G ⧸ K) = _
        congr 1; simp only [map_mul, map_inv]; group
      have hiff1 := mem_S_iff_out hS_left hS_right (ι α * cp.srcCoset.out)
        (ι α * (ι γ₀ * (θ ^ r) cp.srcCoset.out))
      have hiff2 := mem_S_iff_out hS_left hS_right (ι α • cp.srcCoset).out
        (ι (α * γ₀ * α⁻¹) * (θ ^ r) (ι α • cp.srcCoset).out)
      rw [show (ι α * cp.srcCoset.out)⁻¹ * (ι α * (ι γ₀ * (θ ^ r) cp.srcCoset.out)) =
          cp.srcCoset.out⁻¹ * ι γ₀ * (θ ^ r) cp.srcCoset.out by group] at hiff1
      have hout := hiff1.mpr hbase_mem
      rw [← smul_coset_eq_mk (ι α) cp.srcCoset, ← h2] at hout
      rw [QuotientGroup.out_eq' (ι α • cp.srcCoset)] at hiff2
      simpa [mul_assoc] using hiff2.mp hout
    have hmem (α : Γ) :
        (⟨(ι α • cp.srcCoset, α * γ₀ * α⁻¹), hfib_mem α⟩ : Pairs) ∈
          Finset.univ.filter (fun p : Pairs ↦
            π p = ⟨Quotient.mk (doubleCosetCorrSetoid ι K S) cp, hc_fix⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (
        Quotient.sound (s := doubleCosetCorrSetoid ι K S) ⟨α⁻¹,
          by dsimp only; rw [map_inv, inv_smul_smul],
          by
            dsimp only
            rw [hq₂_eq, cosetFrobEquiv_pow_smul ι K θ hK hι, ← mul_smul, ← map_mul,
              ← mul_smul, ← map_mul]
            congr 2; group⟩)⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun α ↦ ⟨⟨(ι α • cp.srcCoset, α * γ₀ * α⁻¹), hfib_mem α⟩, hmem α⟩
        invFun := fun p ↦ (Quotient.exact (s := doubleCosetCorrSetoid ι K S)
          (congrArg Subtype.val (Finset.mem_filter.mp p.2).2).symm).choose
        left_inv := fun α ↦ by
          dsimp only
          have hrel := Quotient.exact (s := doubleCosetCorrSetoid ι K S)
            (congrArg Subtype.val (Finset.mem_filter.mp (hmem α)).2).symm
          have h1 : ι hrel.choose • cp.srcCoset = ι α • cp.srcCoset := hrel.choose_spec.1
          exact (eq_of_inv_mul_eq_one (hfree (α⁻¹ * hrel.choose) cp.srcCoset (by
            rw [map_mul, map_inv, mul_smul, h1, inv_smul_smul]))).symm
        right_inv := fun p ↦ by
          dsimp only
          have hrel := Quotient.exact (s := doubleCosetCorrSetoid ι K S)
            (congrArg Subtype.val (Finset.mem_filter.mp p.2).2).symm
          set α := hrel.choose
          have hα₁ : ι α • cp.srcCoset = p.1.1.1 := hrel.choose_spec.1
          have hα₂ : ι α • cp.tgtCoset = ι p.1.1.2 • (cosetFrobEquiv K θ hK)^[r] p.1.1.1 :=
            hrel.choose_spec.2
          rw [hq₂_eq, ← hα₁, cosetFrobEquiv_pow_smul ι K θ hK hι, ← mul_smul, ← map_mul,
            ← mul_smul, ← map_mul] at hα₂
          have h2 := eq_of_inv_mul_eq_one (hfree ((p.1.1.2 * α)⁻¹ * (α * γ₀))
            ((cosetFrobEquiv K θ hK)^[r] cp.srcCoset) (by
              rw [map_mul, map_inv, mul_smul, hα₂, inv_smul_smul]))
          exact Subtype.ext (Subtype.ext (Prod.ext hα₁
            (by change α * γ₀ * α⁻¹ = p.1.1.2; rw [← h2]; group))) }
  exact_mod_cast hcard_nat

/-- **Kottwitz–Rapoport–Zink prime-to-`p` × `p`-adic fixed-point count**: on a neat product
double-coset quotient `Γ \ ((G^p / K^p) × (G_p / K_p))` with Frobenius `(1, θ_p)`, the exact
twisted fixed-point count `#Fix_r` factors as the Kottwitz product of prime-to-`p` orbital
integrals and `p`-adic twisted orbital integrals. -/
theorem card_fixedPoints_doubleCoset_prod_eq_kottwitzSum
    {GpPrime Gp : Type*} [Group GpPrime] [Group Gp] [Finite GpPrime] [Finite Gp] [Finite Γ]
    (ιpPrime : Γ →* GpPrime) (ιp : Γ →* Gp) (KpPrime : Subgroup GpPrime) (Kp : Subgroup Gp)
    (θp : MulAut Gp) (hKp : ∀ k ∈ Kp, θp k ∈ Kp) (hιp : ∀ γ : Γ, θp (ιp γ) = ιp γ)
    (hfree : IsFreeOnCosets (ιpPrime.prod ιp) (KpPrime.prod Kp))
    {SpPrime : Set GpPrime} {Sp : Set Gp}
    (hSpP_l : ∀ k ∈ KpPrime, ∀ g ∈ SpPrime, k * g ∈ SpPrime)
    (hSpP_r : ∀ k ∈ KpPrime, ∀ g ∈ SpPrime, g * k ∈ SpPrime)
    (hSp_l : ∀ k ∈ Kp, ∀ g ∈ Sp, k * g ∈ Sp) (hSp_r : ∀ k ∈ Kp, ∀ g ∈ Sp, g * k ∈ Sp)
    (hSp_θ : ∀ g ∈ Sp, θp g ∈ Sp) (r : ℕ) :
    let ι_prod : Γ →* GpPrime × Gp := ιpPrime.prod ιp
    let K : Subgroup (GpPrime × Gp) := KpPrime.prod Kp
    let θ : MulAut (GpPrime × Gp) := MulEquiv.prodCongr 1 θp
    let hK : ∀ k ∈ K, θ k ∈ K := fun k hk ↦ ⟨hk.1, hKp k.2 hk.2⟩
    let hι : ∀ γ : Γ, θ (ι_prod γ) = ι_prod γ := fun γ ↦ Prod.ext rfl (hιp γ)
    let S : Set (GpPrime × Gp) := SpPrime ×ˢ Sp
    let hS_l : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S :=
      fun k hk g hg ↦ ⟨hSpP_l k.1 hk.1 g.1 hg.1, hSp_l k.2 hk.2 g.2 hg.2⟩
    let hS_r : ∀ k ∈ K, ∀ g ∈ S, g * k ∈ S :=
      fun k hk g hg ↦ ⟨hSpP_r k.1 hk.1 g.1 hg.1, hSp_r k.2 hk.2 g.2 hg.2⟩
    let hS_θ : ∀ g ∈ S, θ g ∈ S := fun g hg ↦ ⟨hg.1, hSp_θ g.2 hg.2⟩
    let _ : DecidableEq (DoubleCosetSpace ι_prod K) := Classical.decEq _
    let _ : Fintype (DoubleCosetCorrSpace ι_prod K S) := Fintype.ofFinite _
    let _ : Fintype (ConjClasses Γ) := Fintype.ofFinite _
    (((doubleCosetCorrespondence ι_prod K θ hK hι hS_l hS_r hS_θ).fixedPoints r).card : ℂ) =
      ((Nat.card KpPrime : ℂ) * (Nat.card Kp : ℂ))⁻¹ * ∑ c : ConjClasses Γ,
        (((Nat.card (Subgroup.centralizer ({ιpPrime c.out} : Set GpPrime)) : ℂ) *
            (Nat.card (twistedCentralizer (θp ^ r) (ιp c.out)) : ℂ)) /
          (Nat.card (Subgroup.centralizer ({c.out} : Set Γ)) : ℂ)) *
        orbitalIntegral (ιpPrime c.out) (SpPrime.indicator 1) *
        twistedOrbitalIntegral (θp ^ r) (ιp c.out) (Sp.indicator 1) := by
  intro ι_prod K θ hK hι S hS_l hS_r hS_θ _ _ _
  rw [card_fixedPoints_doubleCoset_correspondence_eq_kottwitzSum ι_prod K θ hK hι hfree
    hS_l hS_r hS_θ r, card_subgroup_prod, Nat.cast_mul]
  have hθ_pow : θ ^ r = MulEquiv.prodCongr (1 : MulAut GpPrime) (θp ^ r) := by
    simpa only [one_pow] using prodCongr_pow (1 : MulAut GpPrime) θp r
  have hind : (S.indicator (1 : GpPrime × Gp → ℂ)) =
      fun x ↦ SpPrime.indicator (1 : GpPrime → ℂ) x.1 * Sp.indicator (1 : Gp → ℂ) x.2 := by
    funext ⟨x₁, x₂⟩
    by_cases h1 : x₁ ∈ SpPrime <;> by_cases h2 : x₂ ∈ Sp <;> simp [S, h1, h2]
  rw [hθ_pow, hind]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [twistedOrbitalIntegral_primeToP_mul_pAdic, card_twistedCentralizer_prod,
    twistedCentralizer_one_eq_centralizer, Nat.cast_mul]
  dsimp only [ι_prod, MonoidHom.prod_apply]; ring

end KottwitzDoubleCosetTrace

/-! ## Section 3: Private non-degenerate concrete verification witness -/

section PrivateWitnesses

/-- Concrete non-degenerate Kottwitz point-counting check on `G = ZMod 2 × ZMod 2` with coordinate
swap `θ` (order 2), trivial level `K = ⊥`, diagonal fixed subgroup `Γ = ZMod 2`, and `S = {1}`:
verifies `#Fix_1 = 2` via `card_fixedPoints_doubleCoset_correspondence_eq_kottwitzSum`. -/
private theorem witness_kottwitz_doubleCoset_zmod2 :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let swap : G → G :=
      fun p ↦ Multiplicative.ofAdd ((Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1)
    let θ : MulAut G := ⟨⟨swap, swap, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let ι : Multiplicative (ZMod 2) →* G :=
      ⟨⟨fun a ↦ Multiplicative.ofAdd (Multiplicative.toAdd a, Multiplicative.toAdd a), rfl⟩,
        fun _ _ ↦ rfl⟩
    have hK : ∀ k ∈ (⊥ : Subgroup G), θ k ∈ (⊥ : Subgroup G) :=
      fun _ hk ↦ by rw [Subgroup.mem_bot] at hk ⊢; rw [hk, map_one]
    have hS_l : ∀ k ∈ (⊥ : Subgroup G), ∀ g ∈ ({1} : Set G), k * g ∈ ({1} : Set G) :=
      fun _ hk _ hg ↦ by rw [Subgroup.mem_bot.mp hk, Set.mem_singleton_iff.mp hg, mul_one]; rfl
    have hS_r : ∀ k ∈ (⊥ : Subgroup G), ∀ g ∈ ({1} : Set G), g * k ∈ ({1} : Set G) :=
      fun _ hk _ hg ↦ by rw [Subgroup.mem_bot.mp hk, Set.mem_singleton_iff.mp hg, mul_one]; rfl
    have hS_θ : ∀ g ∈ ({1} : Set G), θ g ∈ ({1} : Set G) :=
      fun _ hg ↦ by rw [Set.mem_singleton_iff.mp hg, map_one]; rfl
    let _ : DecidableEq (DoubleCosetSpace ι (⊥ : Subgroup G)) := Classical.decEq _
    let _ : Fintype (DoubleCosetCorrSpace ι (⊥ : Subgroup G) {1}) := Fintype.ofFinite _
    ((doubleCosetCorrespondence ι (⊥ : Subgroup G) θ hK (fun _ ↦ rfl) hS_l hS_r hS_θ).fixedPoints
      1).card = 2 := by
  intro G swap θ ι hK hS_l hS_r hS_θ _ _
  have hfree : IsFreeOnCosets ι (⊥ : Subgroup G) := fun γ q hq ↦ by
    induction q using QuotientGroup.induction_on with | H x =>
    have h1 : x⁻¹ * (ι γ * x) = 1 := Subgroup.mem_bot.mp (QuotientGroup.eq.mp hq.symm)
    have h2 : ι γ = 1 := by simpa [mul_assoc] using congrArg (fun z : G ↦ x * z * x⁻¹) h1
    exact Multiplicative.toAdd.injective (congrArg (fun z : G ↦ (Multiplicative.toAdd z).1) h2)
  let S : Set G := {1}
  have hmain := card_fixedPoints_doubleCoset_correspondence_eq_kottwitzSum ι (⊥ : Subgroup G)
    θ hK (fun _ ↦ rfl) hfree hS_l hS_r hS_θ 1
  have h1 : ∀ c : ConjClasses (Multiplicative (ZMod 2)),
      ((Nat.card (twistedCentralizer (θ ^ 1) (ι c.out)) : ℂ) /
        (Nat.card (Subgroup.centralizer ({c.out} : Set (Multiplicative (ZMod 2)))) : ℂ)) *
      twistedOrbitalIntegral (θ ^ 1) (ι c.out) (S.indicator 1) = 1 := fun c ↦ by
    have hZ : Nat.card (Subgroup.centralizer ({c.out} : Set (Multiplicative (ZMod 2)))) = 2 := by
      rw [show Subgroup.centralizer ({c.out} : Set (Multiplicative (ZMod 2))) = ⊤ from
        eq_top_iff.mpr fun _ _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr (Commute.all _ _),
        Nat.card_congr (⟨fun x ↦ Multiplicative.toAdd x.1,
          fun a ↦ ⟨Multiplicative.ofAdd a, Subgroup.mem_top _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          (⊤ : Subgroup (Multiplicative (ZMod 2))) ≃ ZMod 2), Nat.card_eq_fintype_card]; decide
    rw [twistedOrbitalIntegral, hZ]
    have hsum : (let _ : Fintype G := Fintype.ofFinite G
        ∑ g : G, (S.indicator (1 : G → ℂ)) (g⁻¹ * ι c.out * (θ ^ 1) g)) = 2 := by
      let _ : Fintype G := Fintype.ofFinite G; let _ : DecidablePred (· ∈ S) := Classical.decPred _
      have hiff : ∀ g : G, g⁻¹ * ι c.out * (θ ^ 1) g ∈ S ↔
          (Multiplicative.toAdd g).1 = (Multiplicative.toAdd g).2 + Multiplicative.toAdd c.out := by
        intro g; simp only [S, Set.mem_singleton_iff, pow_one]
        refine ⟨fun h ↦ ?_,
          fun h ↦ Multiplicative.toAdd.injective (Prod.ext
            (show -(Multiplicative.toAdd g).1 + Multiplicative.toAdd c.out +
              (Multiplicative.toAdd g).2 = 0 by rw [h]; ring)
            (show -(Multiplicative.toAdd g).2 + Multiplicative.toAdd c.out +
              (Multiplicative.toAdd g).1 = 0 by
              rw [h]; generalize (Multiplicative.toAdd g).2 = b
              generalize Multiplicative.toAdd c.out = a; fin_cases a <;> fin_cases b <;> decide))⟩
        have h2 : -(Multiplicative.toAdd g).1 + Multiplicative.toAdd c.out +
            (Multiplicative.toAdd g).2 = 0 := congrArg (fun z : G ↦ (Multiplicative.toAdd z).1) h
        exact (eq_of_sub_eq_zero (by rw [← h2]; ring)).symm
      rw [show (∑ g : G, (S.indicator (1 : G → ℂ)) (g⁻¹ * ι c.out * (θ ^ 1) g)) =
          ((Finset.univ.filter fun g : G ↦ g⁻¹ * ι c.out * (θ ^ 1) g ∈ S).card : ℂ) by
        rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hm : g⁻¹ * ι c.out * (θ ^ 1) g ∈ S
        · rw [Set.indicator_of_mem hm, ite_eq_left hm]; rfl
        · rw [Set.indicator_of_notMem hm, ite_eq_right hm],
        show (Finset.univ.filter fun g : G ↦ g⁻¹ * ι c.out * (θ ^ 1) g ∈ S).card = 2 by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
          Nat.card_congr (⟨fun g ↦ (Multiplicative.toAdd g.1).2,
            fun b ↦ ⟨Multiplicative.ofAdd (b + Multiplicative.toAdd c.out, b),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr rfl⟩⟩,
            fun g ↦ Subtype.ext (Multiplicative.toAdd.injective
              (Prod.ext ((hiff g.1).mp (Finset.mem_filter.mp g.2).2).symm rfl)),
            fun _ ↦ rfl⟩ :
            {g : G // g ∈ Finset.univ.filter fun g : G ↦ g⁻¹ * ι c.out * (θ ^ 1) g ∈ S} ≃ ZMod 2),
          Nat.card_eq_fintype_card]; decide]; norm_num
    rw [hsum, pow_one]
    have hC_ne : (Nat.card (twistedCentralizer θ (ι c.out)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hC_ne]; norm_num
  have hcast :
      (((doubleCosetCorrespondence ι (⊥ : Subgroup G) θ hK (fun _ ↦ rfl) hS_l hS_r
        hS_θ).fixedPoints 1).card : ℂ) = 2 := by
    rw [hmain]; simp only [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul]
    let _ : Fintype (ConjClasses (Multiplicative (ZMod 2))) := Fintype.ofFinite _
    rw [Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_const, Finset.card_univ,
      show Fintype.card (ConjClasses (Multiplicative (ZMod 2))) = 2 by
        rw [Fintype.card_congr (⟨fun c ↦ Quotient.liftOn' c (fun x ↦ Multiplicative.toAdd x)
          fun x y h ↦ by
            obtain ⟨k, hk⟩ := isConj_iff.mp h; rw [← hk, mul_comm k x, mul_inv_cancel_right],
          fun a ↦ ConjClasses.mk (Multiplicative.ofAdd a),
          fun c ↦ Quotient.inductionOn' c fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          ConjClasses (Multiplicative (ZMod 2)) ≃ ZMod 2)]; decide]; norm_num
  exact_mod_cast hcast

end PrivateWitnesses

end PaperLib.Transfer.OrbitalPointFormula

end
