/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.Huber.Prod
public import TauCeti.RingTheory.Huber.TateGauge.Normed
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Uniformization

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.UniformSpace.Completion
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Huber.Bounded
import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.RingTheory.Huber.Completion.Uniform
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.Padic.Field
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Huber.PowerBounded
import TauCeti.RingTheory.Huber.Prod
import TauCeti.RingTheory.Huber.TateGauge.Basic
import TauCeti.RingTheory.Huber.TateGauge.NormDatum
import TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm
import TauCeti.RingTheory.Huber.TateGauge.Spectral.Topology
import TauCeti.RingTheory.Huber.Uniform

/-!
# Finite-Product Huber Ring Adic Pairs, Max Gauge Norms, and Uniformization Commutation

This module connects Tate-Huber gauge norms, spectral seminorms, spectral topologies, and
uniformizations (`TauCeti.RingTheory.Huber.TateGauge.*`) with the finite-product theory of Huber
rings, pairs of definition, adic topologies, and quotient rings
(`PaperLib.RingTheory.Huber.Prod`).

## Main definitions

* `PaperLib.RingTheory.Huber.adicLevelQuotientProdEquiv`: canonical ring isomorphism
  `((R × S) ⧸ (I.prod J) ^ n) ≃+* (R ⧸ I ^ n) × (S ⧸ J ^ n)` at adic level `n`.
* `PaperLib.RingTheory.Huber.pairOfDefinitionProdQuotientEquiv`: adic-level quotient
  isomorphism for a product pair of definition `P.prod Q`.
* `PaperLib.RingTheory.Huber.prodTateNormDatum`: Tate norm datum on `A × B` with ring of
  definition `A₀ × B₀`, diagonal pseudo-uniformizer `(ϖ_A, ϖ_B)`, and shared radius `r`.
* `PaperLib.RingTheory.Huber.spectralTopProdEquiv`: topological ring isomorphism
  `SpectralTop (A × B) ≃+* SpectralTop A × SpectralTop B`.
* `PaperLib.RingTheory.Huber.uniformizationProdEquiv`: topological ring isomorphism
  `Uniformization (A × B) ≃+* Uniformization A × Uniformization B`.
* `PaperLib.RingTheory.Huber.pairUniformizationProdHom` and
  `PaperLib.RingTheory.Huber.pairUniformizationProdInvHom`: mutually inverse morphisms of
  Huber pairs showing `(S.prod T).uniformization ≅ S.uniformization.prod T.uniformization`.
* `PaperLib.RingTheory.Huber.prodPadicTwoThreeDatum`: concrete Tate norm datum on
  `ℚ_[2] × ℚ_[3]` with diagonal pseudo-uniformizer `(2, 3)` and common radius `1 / 2`.

## Main results

* `PaperLib.RingTheory.Huber.productHuber_isAdic_ringOfDefinition`: `P.prod Q` has ring of
  definition `P.ringOfDefinition.prod Q.ringOfDefinition`, finitely generated ideal of definition,
  and adic topology matching both `(P.prod Q).idealOfDefinition` and
  `P.idealOfDefinition.prod Q.idealOfDefinition`.
* `PaperLib.RingTheory.Huber.quotientProdEquiv_adicLevel_simp`: evaluation formula for
  `adicLevelQuotientProdEquiv` on quotient classes modulo `(I.prod J) ^ n`, together with inverse
  evaluation and transition-map compatibility.
* `PaperLib.RingTheory.Huber.productTateNorm_eq_max_componentNorm`: the Tate gauge norm of
  `prodTateNormDatum dA dB hr` equals `max (tateNorm dA p.1) (tateNorm dB p.2)` identically, and
  likewise for `tateRingNorm`, `tateNormedCommRing`, and `spectralSeminorm`.
* `PaperLib.RingTheory.Huber.isHomeomorph_spectralTopProdEquiv` and
  `PaperLib.RingTheory.Huber.isHomeomorph_uniformizationProdEquiv`: both the spectral
  topology and uniformization commute topologically and algebraically with finite products.
* `PaperLib.RingTheory.Huber.pairUniformizationProdHom_comp_inv` and
  `PaperLib.RingTheory.Huber.pairUniformizationProdInvHom_comp_fwd`: Huber-pair
  uniformization commutes with finite products up to canonical isomorphism.
-/

public section

open Filter Topology UniformSpace
open scoped Pointwise

namespace PaperLib.RingTheory.Huber

open TauCeti.Huber

/-! ### Section 1: Product Huber rings of definition and adic-level quotient equivalences -/

section ProductAdicLevels

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- **Product Huber ring of definition and adicness.** For pairs of definition `P` of `A` and `Q`
of `B`, the product pair of definition `P.prod Q` on `A × B` has ring of definition
`P.ringOfDefinition.prod Q.ringOfDefinition`, finitely generated ideal of definition, and adic
subspace topology matching both `(P.prod Q).idealOfDefinition` and
`P.idealOfDefinition.prod Q.idealOfDefinition`. -/
theorem productHuber_isAdic_ringOfDefinition (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    (P.prod Q).ringOfDefinition = P.ringOfDefinition.prod Q.ringOfDefinition ∧
      (P.prod Q).idealOfDefinition.FG ∧
      IsAdic (P.prod Q).idealOfDefinition ∧
      IsAdic (P.idealOfDefinition.prod Q.idealOfDefinition) :=
  ⟨PairOfDefinition.prod_ringOfDefinition P Q,
    (P.prod Q).fg_idealOfDefinition,
    (P.prod Q).isAdic_idealOfDefinition,
    P.isAdic_idealOfDefinition.prod Q.isAdic_idealOfDefinition⟩

/-- The diagonal pseudo-uniformizer `(ϖ_A, ϖ_B)` generates a finitely generated ideal of
definition inducing the subspace topology on `dA.ringOfDefinition.prod dB.ringOfDefinition`. -/
theorem productTate_isAdic_span_diagPseudoUniformizer
    [IsTopologicalRing A] [IsTopologicalRing B]
    (dA : TateNormDatum A) (dB : TateNormDatum B) :
    let R₀ : Subring (A × B) := dA.ringOfDefinition.prod dB.ringOfDefinition
    let ϖ : R₀ := ⟨((dA.pseudoUniformizer : A), (dB.pseudoUniformizer : B)),
      ⟨dA.pseudoUniformizer_mem, dB.pseudoUniformizer_mem⟩⟩
    (Ideal.span ({ϖ} : Set R₀)).FG ∧ IsAdic (Ideal.span ({ϖ} : Set R₀)) := by
  intro R₀ ϖ
  refine ⟨Submodule.fg_span_singleton ϖ, ?_⟩
  have hopen : IsOpen (R₀ : Set (A × B)) := by
    rw [Subring.coe_prod]
    exact dA.isOpen_ringOfDefinition.prod dB.isOpen_ringOfDefinition
  have hbdd : IsBounded (R₀ : Set (A × B)) := by
    rw [Subring.coe_prod]
    exact dA.isBounded_ringOfDefinition.prod dB.isBounded_ringOfDefinition
  have hpu : IsPseudoUniformizer (ϖ : A × B) :=
    isPseudoUniformizer_prod_iff.mpr ⟨dA.isPseudoUniformizer, dB.isPseudoUniformizer⟩
  exact Subring.isAdic_span_singleton_of_isOpen_of_isBounded R₀ hopen hbdd hpu ϖ.2

end ProductAdicLevels

section AdicLevelQuotient

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The canonical ring isomorphism `((R × S) ⧸ (I.prod J) ^ n) ≃+* (R ⧸ I ^ n) × (S ⧸ J ^ n)`
at adic level `n`, obtained by composing `Ideal.quotEquivOfEq (Ideal.prod_pow I J n)` with
`Ideal.quotientProdEquiv (I ^ n) (J ^ n)`. -/
def adicLevelQuotientProdEquiv (I : Ideal R) (J : Ideal S) (n : ℕ) :
    ((R × S) ⧸ (I.prod J) ^ n) ≃+* (R ⧸ I ^ n) × (S ⧸ J ^ n) :=
  (Ideal.quotEquivOfEq (Ideal.prod_pow I J n)).trans (Ideal.quotientProdEquiv (I ^ n) (J ^ n))

/-- Unfolding equation for `adicLevelQuotientProdEquiv`. -/
theorem adicLevelQuotientProdEquiv_def (I : Ideal R) (J : Ideal S) (n : ℕ) :
    adicLevelQuotientProdEquiv I J n =
      (Ideal.quotEquivOfEq (Ideal.prod_pow I J n)).trans
        (Ideal.quotientProdEquiv (I ^ n) (J ^ n)) := by
  rfl

/-- Evaluation of `adicLevelQuotientProdEquiv I J n` on a quotient class modulo `(I.prod J) ^ n`.
-/
theorem quotientProdEquiv_adicLevel_simp (I : Ideal R) (J : Ideal S) (n : ℕ) (x : R × S) :
    adicLevelQuotientProdEquiv I J n (Ideal.Quotient.mk ((I.prod J) ^ n) x) =
      (Ideal.Quotient.mk (I ^ n) x.1, Ideal.Quotient.mk (J ^ n) x.2) := by
  rfl

/-- Inverse evaluation of `(adicLevelQuotientProdEquiv I J n).symm` on a pair of level-`n`
quotient classes. -/
@[simp]
theorem quotientProdEquiv_adicLevel_symm_mk (I : Ideal R) (J : Ideal S) (n : ℕ) (r : R) (s : S) :
    (adicLevelQuotientProdEquiv I J n).symm
        (Ideal.Quotient.mk (I ^ n) r, Ideal.Quotient.mk (J ^ n) s) =
      Ideal.Quotient.mk ((I.prod J) ^ n) (r, s) := by
  rfl

/-- Compatibility of `adicLevelQuotientProdEquiv` with the adic transition maps
`Ideal.Quotient.factor` for `m ≤ n`. -/
theorem adicLevelQuotientProdEquiv_factor (I : Ideal R) (J : Ideal S) {m n : ℕ} (hmn : m ≤ n)
    (q : (R × S) ⧸ (I.prod J) ^ n) :
    adicLevelQuotientProdEquiv I J m
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) q) =
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
          (adicLevelQuotientProdEquiv I J n q).1,
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
          (adicLevelQuotientProdEquiv I J n q).2) := by
  refine Quotient.inductionOn q fun x ↦ ?_
  rfl

private def prodRingOfDefEquiv {A B : Type*} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (Q : PairOfDefinition B) :
    (P.prod Q).ringOfDefinition ≃+* P.ringOfDefinition × Q.ringOfDefinition :=
  Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition

private theorem map_prod_idealOfDefinition_pow {A B : Type*} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (Q : PairOfDefinition B) (n : ℕ) :
    (P.idealOfDefinition.prod Q.idealOfDefinition) ^ n =
      ((P.prod Q).idealOfDefinition ^ n).map (prodRingOfDefEquiv P Q).toRingHom := by
  symm
  rw [Ideal.map_pow]
  congr 1
  exact Ideal.map_comap_of_surjective (prodRingOfDefEquiv P Q).toRingHom
    (prodRingOfDefEquiv P Q).surjective (P.idealOfDefinition.prod Q.idealOfDefinition)

/-- Canonical level-`n` quotient ring equivalence for a product pair of definition `P.prod Q`. -/
def pairOfDefinitionProdQuotientEquiv {A B : Type*} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (Q : PairOfDefinition B) (n : ℕ) :
    ((P.prod Q).ringOfDefinition ⧸ (P.prod Q).idealOfDefinition ^ n) ≃+*
      (P.ringOfDefinition ⧸ P.idealOfDefinition ^ n) ×
        (Q.ringOfDefinition ⧸ Q.idealOfDefinition ^ n) :=
  (Ideal.quotientEquiv ((P.prod Q).idealOfDefinition ^ n)
      ((P.idealOfDefinition.prod Q.idealOfDefinition) ^ n)
      (prodRingOfDefEquiv P Q)
      (map_prod_idealOfDefinition_pow P Q n)).trans
    (adicLevelQuotientProdEquiv P.idealOfDefinition Q.idealOfDefinition n)

/-- Evaluation of `pairOfDefinitionProdQuotientEquiv P Q n` on a quotient class. -/
theorem pairOfDefinitionProdQuotientEquiv_mk {A B : Type*} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (Q : PairOfDefinition B) (n : ℕ)
    (x : (P.prod Q).ringOfDefinition) :
    pairOfDefinitionProdQuotientEquiv P Q n
        (Ideal.Quotient.mk ((P.prod Q).idealOfDefinition ^ n) x) =
      (Ideal.Quotient.mk (P.idealOfDefinition ^ n)
          (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition x).1,
        Ideal.Quotient.mk (Q.idealOfDefinition ^ n)
          (Subring.prodEquiv P.ringOfDefinition Q.ringOfDefinition x).2) := by
  rfl

end AdicLevelQuotient

/-! ### Section 2: Product Tate norm datum and exact `max` gauge and spectral norm formulas -/

section ProductTateDatum

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- The product Tate norm datum on `A × B` built from norm data `dA` on `A` and `dB` on `B`,
using ring of definition `dA.ringOfDefinition.prod dB.ringOfDefinition`, diagonal
pseudo-uniformizer `(dA.pseudoUniformizer, dB.pseudoUniformizer)`, and radius `dA.radius`. -/
def prodTateNormDatum (dA : TateNormDatum A) (dB : TateNormDatum B) :
    TateNormDatum (A × B) where
  ringOfDefinition := dA.ringOfDefinition.prod dB.ringOfDefinition
  isOpen_ringOfDefinition := by
    rw [Subring.coe_prod]
    exact dA.isOpen_ringOfDefinition.prod dB.isOpen_ringOfDefinition
  isBounded_ringOfDefinition := by
    rw [Subring.coe_prod]
    exact dA.isBounded_ringOfDefinition.prod dB.isBounded_ringOfDefinition
  pseudoUniformizer := MulEquiv.prodUnits.symm (dA.pseudoUniformizer, dB.pseudoUniformizer)
  isTopologicallyNilpotent_pseudoUniformizer :=
    (isPseudoUniformizer_prod_iff (x := ((dA.pseudoUniformizer : A), (dB.pseudoUniformizer : B)))
      |>.mpr ⟨dA.isPseudoUniformizer, dB.isPseudoUniformizer⟩).isTopologicallyNilpotent
  pseudoUniformizer_mem := ⟨dA.pseudoUniformizer_mem, dB.pseudoUniformizer_mem⟩
  radius := dA.radius
  radius_pos := dA.radius_pos
  radius_lt_one := dA.radius_lt_one

/-- The ring of definition of `prodTateNormDatum dA dB` is the product subring. -/
@[simp]
theorem prodTateNormDatum_ringOfDefinition (dA : TateNormDatum A) (dB : TateNormDatum B) :
    (prodTateNormDatum dA dB).ringOfDefinition =
      dA.ringOfDefinition.prod dB.ringOfDefinition := by
  rfl

/-- The pseudo-uniformizer of `prodTateNormDatum dA dB` is the diagonal element
`(dA.pseudoUniformizer, dB.pseudoUniformizer)`. -/
@[simp]
theorem prodTateNormDatum_pseudoUniformizer (dA : TateNormDatum A) (dB : TateNormDatum B) :
    ((prodTateNormDatum dA dB).pseudoUniformizer : A × B) =
      ((dA.pseudoUniformizer : A), (dB.pseudoUniformizer : B)) := by
  rfl

/-- The radius of `prodTateNormDatum dA dB` is `dA.radius`. -/
@[simp]
theorem prodTateNormDatum_radius (dA : TateNormDatum A) (dB : TateNormDatum B) :
    (prodTateNormDatum dA dB).radius = dA.radius := by
  rfl

/-- Integer powers of the diagonal pseudo-uniformizer act componentwise. -/
private theorem prodTateNormDatum_pseudoUniformizer_zpow
    (dA : TateNormDatum A) (dB : TateNormDatum B) (n : ℤ) :
    (((prodTateNormDatum dA dB).pseudoUniformizer ^ n : (A × B)ˣ) : A × B) =
      (((dA.pseudoUniformizer ^ n : Aˣ) : A), ((dB.pseudoUniformizer ^ n : Bˣ) : B)) := by
  rw [prodTateNormDatum, ← map_zpow]
  rfl

end ProductTateDatum

section ProductTateNorm

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- A product of two topological rings carrying Tate norm data is a Tate ring. -/
theorem isTateRing_prod_of_normData (dA : TateNormDatum A) (dB : TateNormDatum B) :
    IsTateRing (A × B) :=
  (prodTateNormDatum dA dB).isTateRing

/-- **Exact `max` formula for the product Tate gauge norm.** On `A × B` equipped with
`prodTateNormDatum dA dB` (when `dB.radius = dA.radius`), the gauge norm of `(x, y)` is
identically `max (tateNorm dA x) (tateNorm dB y)`. -/
theorem productTateNorm_eq_max_componentNorm (dA : TateNormDatum A) (dB : TateNormDatum B)
    (hr : dB.radius = dA.radius) (p : A × B) :
    tateNorm (prodTateNormDatum dA dB) p = max (tateNorm dA p.1) (tateNorm dB p.2) := by
  let d := prodTateNormDatum dA dB
  have hge1 : tateNorm dA p.1 ≤ tateNorm d p :=
    tateNorm_map_le d dA (RingHom.fst A B)
      (fun _ h ↦ ((Subring.mem_prod.mp (by rwa [prodTateNormDatum_ringOfDefinition] at h)).1))
      rfl rfl p
  have hge2 : tateNorm dB p.2 ≤ tateNorm d p :=
    tateNorm_map_le d dB (RingHom.snd A B)
      (fun _ h ↦ ((Subring.mem_prod.mp (by rwa [prodTateNormDatum_ringOfDefinition] at h)).2))
      rfl hr p
  have hge : max (tateNorm dA p.1) (tateNorm dB p.2) ≤ tateNorm d p := max_le hge1 hge2
  have hle : tateNorm d p ≤ max (tateNorm dA p.1) (tateNorm dB p.2) := by
    refine le_of_forall_gt fun t ht ↦ ?_
    have ht1 : tateNorm dA p.1 < t := (le_max_left _ _).trans_lt ht
    have ht2 : tateNorm dB p.2 < t := (le_max_right _ _).trans_lt ht
    have ha : 0 ≤ dA.radius⁻¹ := (inv_pos.mpr dA.radius_pos).le
    rw [tateNorm_apply] at ht1 ht2
    rw [hr] at ht2
    obtain ⟨n₁, hn₁, hnt₁⟩ := (tateGauge_lt_iff ha (dA.exists_zpow_mul_mem p.1)).mp ht1
    obtain ⟨n₂, hn₂, hnt₂⟩ := (tateGauge_lt_iff ha (dB.exists_zpow_mul_mem p.2)).mp ht2
    let n : ℤ := min n₁ n₂
    have hmemA : ((dA.pseudoUniformizer ^ (-n) : Aˣ) : A) * p.1 ∈ dA.ringOfDefinition :=
      zpow_neg_mul_mem_of_le dA.pseudoUniformizer_mem (min_le_left n₁ n₂) hn₁
    have hmemB : ((dB.pseudoUniformizer ^ (-n) : Bˣ) : B) * p.2 ∈ dB.ringOfDefinition :=
      zpow_neg_mul_mem_of_le dB.pseudoUniformizer_mem (min_le_right n₁ n₂) hn₂
    have hmem : ((d.pseudoUniformizer ^ (-n) : (A × B)ˣ) : A × B) * p ∈ d.ringOfDefinition := by
      rw [prodTateNormDatum_pseudoUniformizer_zpow]
      exact ⟨hmemA, hmemB⟩
    have hnorm_le : tateNorm d p ≤ d.radius ^ n := (tateNorm_le_zpow_iff d).mpr hmem
    have hpow_lt : d.radius ^ n < t := by
      rcases le_total n₁ n₂ with h12 | h21
      · have hn_eq : n = n₁ := min_eq_left h12
        rw [hn_eq, prodTateNormDatum_radius]
        simpa [inv_zpow', neg_neg] using hnt₁
      · have hn_eq : n = n₂ := min_eq_right h21
        rw [hn_eq, prodTateNormDatum_radius]
        simpa [inv_zpow', neg_neg] using hnt₂
    exact hnorm_le.trans_lt hpow_lt
  exact le_antisymm hle hge

/-- Exact `max` formula for `tateRingNorm` on a product of Hausdorff Tate rings. -/
theorem productTateRingNorm_eq_max_componentNorm [T1Space A] [T1Space B]
    (dA : TateNormDatum A) (dB : TateNormDatum B) (hr : dB.radius = dA.radius) (p : A × B) :
    tateRingNorm (prodTateNormDatum dA dB) p =
      max (tateRingNorm dA p.1) (tateRingNorm dB p.2) := by
  simpa only [tateRingNorm_apply] using productTateNorm_eq_max_componentNorm dA dB hr p

/-- Closed ball equivalence for the product Tate gauge norm. -/
theorem productTateNorm_le_zpow_iff (dA : TateNormDatum A) (dB : TateNormDatum B)
    (hr : dB.radius = dA.radius) (p : A × B) (n : ℤ) :
    tateNorm (prodTateNormDatum dA dB) p ≤ dA.radius ^ n ↔
      tateNorm dA p.1 ≤ dA.radius ^ n ∧ tateNorm dB p.2 ≤ dB.radius ^ n := by
  rw [productTateNorm_eq_max_componentNorm dA dB hr p, max_le_iff, hr]

/-- **Exact `max` formula for the product spectral seminorm.** On `A × B` with
`prodTateNormDatum dA dB` (when `dB.radius = dA.radius`), `spectralSeminorm` of `(x, y)` is
identically `max (spectralSeminorm dA x) (spectralSeminorm dB y)`. -/
theorem productSpectralSeminorm_eq_max_componentSpectralSeminorm
    (dA : TateNormDatum A) (dB : TateNormDatum B) (hr : dB.radius = dA.radius) (p : A × B) :
    spectralSeminorm (prodTateNormDatum dA dB) p =
      max (spectralSeminorm dA p.1) (spectralSeminorm dB p.2) := by
  let d := prodTateNormDatum dA dB
  have htA := tendsto_spectralSeminorm dA p.1
  have htB := tendsto_spectralSeminorm dB p.2
  have htMax : Tendsto
      (fun n : ℕ ↦ max (tateNorm dA (p.1 ^ n) ^ (1 / n : ℝ))
        (tateNorm dB (p.2 ^ n) ^ (1 / n : ℝ)))
      atTop (𝓝 (max (spectralSeminorm dA p.1) (spectralSeminorm dB p.2))) :=
    htA.max htB
  have htProd := tendsto_spectralSeminorm d p
  have heq :
      (fun n : ℕ ↦ tateNorm d (p ^ n) ^ (1 / n : ℝ)) =
        (fun n : ℕ ↦ max (tateNorm dA (p.1 ^ n) ^ (1 / n : ℝ))
          (tateNorm dB (p.2 ^ n) ^ (1 / n : ℝ))) := by
    funext n
    have hprod : tateNorm d (p ^ n) = max (tateNorm dA (p.1 ^ n)) (tateNorm dB (p.2 ^ n)) := by
      simpa using productTateNorm_eq_max_componentNorm dA dB hr (p ^ n)
    rw [hprod]
    have hnonneg : (0 : ℝ) ≤ (1 / n : ℝ) := by positivity
    rcases le_total (tateNorm dA (p.1 ^ n)) (tateNorm dB (p.2 ^ n)) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (apply_nonneg _ _) h hnonneg)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (apply_nonneg _ _) h hnonneg)]
  rw [heq] at htProd
  exact tendsto_nhds_unique htProd htMax

/-- Spectral unit-ball characterization on a product Tate ring. -/
theorem productSpectralSeminorm_le_one_iff (dA : TateNormDatum A) (dB : TateNormDatum B)
    (hr : dB.radius = dA.radius) (p : A × B) :
    spectralSeminorm (prodTateNormDatum dA dB) p ≤ 1 ↔
      spectralSeminorm dA p.1 ≤ 1 ∧ spectralSeminorm dB p.2 ≤ 1 := by
  rw [productSpectralSeminorm_eq_max_componentSpectralSeminorm dA dB hr p, max_le_iff]

end ProductTateNorm

section ProductNormedRing

variable {A B : Type*}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [T2Space B]

/-- Exact `max` formula for the compatible normed commutative ring `tateNormedCommRing` on a
product of uniform Hausdorff Tate rings. -/
theorem productNormedCommRing_norm_eq_max
    (dA : TateNormDatum A) (dB : TateNormDatum B) (hr : dB.radius = dA.radius) (p : A × B) :
    @norm (A × B) (tateNormedCommRing (prodTateNormDatum dA dB)).toNorm p =
      max (@norm A (tateNormedCommRing dA).toNorm p.1)
        (@norm B (tateNormedCommRing dB).toNorm p.2) := by
  simpa only [norm_tateNormedCommRing] using productTateNorm_eq_max_componentNorm dA dB hr p

/-- For nonzero uniform Hausdorff Tate rings with norm data, `prodTateNormDatum` makes `A × B`
normed Tate with diagonal multiplicative pseudo-uniformizer of norm `dA.radius`. -/
theorem prodTateNormDatum_normedPseudoUniformizer_bounds [Nontrivial A]
    (dA : TateNormDatum A) (dB : TateNormDatum B) :
    let d := prodTateNormDatum dA dB
    let _ := tateNormedCommRing d
    TauCeti.NormedRing.IsTate (A × B) ∧
      0 < ‖((tateNormedPseudoUniformizer d).unit : A × B)‖ ∧
      ‖((tateNormedPseudoUniformizer d).unit : A × B)‖ < 1 ∧
      ‖((tateNormedPseudoUniformizer d).unit : A × B)‖ = dA.radius := by
  let d := prodTateNormDatum dA dB
  let _ := tateNormedCommRing d
  have hnorm : ‖((tateNormedPseudoUniformizer d).unit : A × B)‖ = dA.radius := by
    rw [tateNormedPseudoUniformizer_unit, norm_tateNormedCommRing]
    simpa [d] using tateNorm_pseudoUniformizer_mul d 1
  exact ⟨isTate_tateNormedCommRing d, hnorm.symm ▸ dA.radius_pos, hnorm.symm ▸ dA.radius_lt_one,
    hnorm⟩

end ProductNormedRing

/-! ### Section 3: Spectral topology and uniformization commute with finite products -/

section ProductSpectralEquiv

variable (A B : Type*) [CommRing A] [CommRing B]

/-- The canonical ring isomorphism `SpectralTop (A × B) ≃+* SpectralTop A × SpectralTop B`. -/
def spectralTopProdEquiv : SpectralTop (A × B) ≃+* SpectralTop A × SpectralTop B :=
  (toSpectralTop (A × B)).symm.trans ((toSpectralTop A).prodCongr (toSpectralTop B))

/-- Forward evaluation of `spectralTopProdEquiv A B`. -/
@[simp]
theorem spectralTopProdEquiv_apply (p : A × B) :
    spectralTopProdEquiv A B (toSpectralTop (A × B) p) =
      (toSpectralTop A p.1, toSpectralTop B p.2) := by
  rcases p with ⟨a, b⟩
  simp [spectralTopProdEquiv]

/-- Inverse evaluation of `(spectralTopProdEquiv A B).symm`. -/
@[simp]
theorem spectralTopProdEquiv_symm_apply (a : A) (b : B) :
    (spectralTopProdEquiv A B).symm (toSpectralTop A a, toSpectralTop B b) =
      toSpectralTop (A × B) (a, b) := by
  simp [spectralTopProdEquiv]

end ProductSpectralEquiv

section ProductSpectralAndUniformization

variable (A B : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- `spectralTopProdEquiv A B` is continuous. -/
@[fun_prop]
theorem continuous_spectralTopProdEquiv : Continuous (spectralTopProdEquiv A B) := by
  have heq : (spectralTopProdEquiv A B : SpectralTop (A × B) → SpectralTop A × SpectralTop B) =
      fun x ↦ (SpectralTop.map (RingHom.fst A B) x, SpectralTop.map (RingHom.snd A B) x) := by
    funext x
    obtain ⟨p, rfl⟩ := (toSpectralTop (A × B)).surjective x
    simp
  rw [heq]
  exact (SpectralTop.continuous_map continuous_fst).prodMk
    (SpectralTop.continuous_map continuous_snd)

/-- `(spectralTopProdEquiv A B).symm` is continuous, proved via the exact `max` spectral seminorm
identity. -/
@[fun_prop]
theorem continuous_spectralTopProdEquiv_symm : Continuous (spectralTopProdEquiv A B).symm := by
  obtain ⟨dA⟩ := (inferInstance : Nonempty (TateNormDatum A))
  obtain ⟨dB0⟩ := (inferInstance : Nonempty (TateNormDatum B))
  let dB : TateNormDatum B :=
    { dB0 with
      radius := dA.radius
      radius_pos := dA.radius_pos
      radius_lt_one := dA.radius_lt_one }
  let d := prodTateNormDatum dA dB
  refine continuous_of_tendsto_nhds_zero
    ((spectralTopProdEquiv A B).symm : SpectralTop A × SpectralTop B →+* SpectralTop (A × B)) ?_
  rw [(SpectralTop.hasBasis_nhds_zero_spectralSeminorm d).tendsto_right_iff]
  intro ε hε
  have hA : (toSpectralTop A '' {a | spectralSeminorm dA a < ε}) ∈ 𝓝 (0 : SpectralTop A) :=
    (SpectralTop.hasBasis_nhds_zero_spectralSeminorm dA).mem_of_mem hε
  have hB : (toSpectralTop B '' {b | spectralSeminorm dB b < ε}) ∈ 𝓝 (0 : SpectralTop B) :=
    (SpectralTop.hasBasis_nhds_zero_spectralSeminorm dB).mem_of_mem hε
  have hprod :
      (toSpectralTop A '' {a | spectralSeminorm dA a < ε}) ×ˢ
        (toSpectralTop B '' {b | spectralSeminorm dB b < ε}) ∈
      𝓝 ((0 : SpectralTop A), (0 : SpectralTop B)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hA hB
  refine Filter.mem_of_superset hprod ?_
  rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  refine ⟨(a, b), ?_, by simp⟩
  change spectralSeminorm d (a, b) < ε
  rw [productSpectralSeminorm_eq_max_componentSpectralSeminorm dA dB rfl (a, b), max_lt_iff]
  exact ⟨ha, hb⟩

/-- **The spectral topology commutes with finite products**: `spectralTopProdEquiv A B` is a
homeomorphism. -/
theorem isHomeomorph_spectralTopProdEquiv : IsHomeomorph (spectralTopProdEquiv A B) :=
  (Homeomorph.mk (spectralTopProdEquiv A B).toEquiv
    (continuous_spectralTopProdEquiv A B)
    (continuous_spectralTopProdEquiv_symm A B)).isHomeomorph

/-- Forward ring homomorphism `Uniformization (A × B) →+* Uniformization A × Uniformization B`. -/
private noncomputable def uniformizationProdFwd :
    Uniformization (A × B) →+* Uniformization A × Uniformization B :=
  Uniformization.lift ((toUniformization A).prodMap (toUniformization B))
    (continuous_toUniformization.prodMap continuous_toUniformization)

private theorem continuous_uniformizationProdFwd :
    Continuous (uniformizationProdFwd A B) :=
  Uniformization.continuous_lift _ _

private theorem uniformizationProdFwd_toUniformization (p : A × B) :
    uniformizationProdFwd A B (toUniformization (A × B) p) =
      (toUniformization A p.1, toUniformization B p.2) :=
  Uniformization.lift_toUniformization _ _ p

/-- Underlying function of the inverse map
`Uniformization A × Uniformization B → Uniformization (A × B)`. -/
private noncomputable def uniformizationProdInvFun :
    Uniformization A × Uniformization B → Uniformization (A × B) :=
  fun p ↦ Completion.extension₂
    (fun (x : SpectralTop A) (y : SpectralTop B) ↦
      (((spectralTopProdEquiv A B).symm (x, y) : SpectralTop (A × B)) :
        Completion (SpectralTop (A × B))))
    p.1 p.2

private theorem uniformContinuous₂_spectralTopProdSymm_coe :
    UniformContinuous₂
      (fun (x : SpectralTop A) (y : SpectralTop B) ↦
        (((spectralTopProdEquiv A B).symm (x, y) : SpectralTop (A × B)) :
          Completion (SpectralTop (A × B)))) := by
  have hunifSymm : UniformContinuous ((spectralTopProdEquiv A B).symm.toAddMonoidHom) :=
    uniformContinuous_of_continuousAt_zero ((spectralTopProdEquiv A B).symm.toAddMonoidHom)
      (continuous_spectralTopProdEquiv_symm A B).continuousAt
  exact (Completion.uniformContinuous_coe (SpectralTop (A × B))).comp hunifSymm

private theorem continuous_uniformizationProdInvFun :
    Continuous (uniformizationProdInvFun A B) := by
  have huc : UniformContinuous₂ (Completion.extension₂
      (fun (x : SpectralTop A) (y : SpectralTop B) ↦
        (((spectralTopProdEquiv A B).symm (x, y) : SpectralTop (A × B)) :
          Completion (SpectralTop (A × B))))) :=
    Completion.uniformContinuous_extension₂ _
  exact huc.continuous

private theorem uniformizationProdInvFun_toUniformization (a : A) (b : B) :
    uniformizationProdInvFun A B (toUniformization A a, toUniformization B b) =
      toUniformization (A × B) (a, b) := by
  rw [uniformizationProdInvFun, toUniformization_apply, toUniformization_apply,
    Completion.extension₂_coe_coe (uniformContinuous₂_spectralTopProdSymm_coe A B),
    spectralTopProdEquiv_symm_apply, toUniformization_apply]

private theorem denseRange_prodMap_toUniformization :
    DenseRange (Prod.map (toUniformization A) (toUniformization B)) :=
  denseRange_toUniformization.prodMap denseRange_toUniformization

/-- Inverse ring homomorphism `Uniformization A × Uniformization B →+* Uniformization (A × B)`. -/
private noncomputable def uniformizationProdInv :
    Uniformization A × Uniformization B →+* Uniformization (A × B) where
  toFun := uniformizationProdInvFun A B
  map_one' := by
    have h := uniformizationProdInvFun_toUniformization A B 1 1
    rw [map_one, map_one, Prod.mk_one_one, Prod.mk_one_one, map_one] at h
    exact h
  map_zero' := by
    have h := uniformizationProdInvFun_toUniformization A B 0 0
    rw [map_zero, map_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero] at h
    exact h
  map_add' x y := by
    let hd := (denseRange_prodMap_toUniformization A B).prodMap
      (denseRange_prodMap_toUniformization A B)
    have hcont1 : Continuous (fun pq :
        (Uniformization A × Uniformization B) × (Uniformization A × Uniformization B) ↦
          uniformizationProdInvFun A B (pq.1 + pq.2)) :=
      (continuous_uniformizationProdInvFun A B).comp continuous_add
    have hcont2 : Continuous (fun pq :
        (Uniformization A × Uniformization B) × (Uniformization A × Uniformization B) ↦
          uniformizationProdInvFun A B pq.1 + uniformizationProdInvFun A B pq.2) :=
      ((continuous_uniformizationProdInvFun A B).comp continuous_fst).add
        ((continuous_uniformizationProdInvFun A B).comp continuous_snd)
    have heq := hd.equalizer hcont1 hcont2 (by
      funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      simp only [Function.comp_apply, Prod.map_apply, Prod.mk_add_mk, ← map_add,
        uniformizationProdInvFun_toUniformization])
    exact congrFun heq (x, y)
  map_mul' x y := by
    let hd := (denseRange_prodMap_toUniformization A B).prodMap
      (denseRange_prodMap_toUniformization A B)
    have hcont1 : Continuous (fun pq :
        (Uniformization A × Uniformization B) × (Uniformization A × Uniformization B) ↦
          uniformizationProdInvFun A B (pq.1 * pq.2)) :=
      (continuous_uniformizationProdInvFun A B).comp continuous_mul
    have hcont2 : Continuous (fun pq :
        (Uniformization A × Uniformization B) × (Uniformization A × Uniformization B) ↦
          uniformizationProdInvFun A B pq.1 * uniformizationProdInvFun A B pq.2) :=
      ((continuous_uniformizationProdInvFun A B).comp continuous_fst).mul
        ((continuous_uniformizationProdInvFun A B).comp continuous_snd)
    have heq := hd.equalizer hcont1 hcont2 (by
      funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
      simp only [Function.comp_apply, Prod.map_apply, Prod.mk_mul_mk, ← map_mul,
        uniformizationProdInvFun_toUniformization])
    exact congrFun heq (x, y)

/-- **Canonical ring isomorphism `Uniformization (A × B) ≃+* Uniformization A × Uniformization B`**,
showing that uniformization commutes with finite products. -/
noncomputable def uniformizationProdEquiv :
    Uniformization (A × B) ≃+* Uniformization A × Uniformization B where
  toFun := uniformizationProdFwd A B
  invFun := uniformizationProdInv A B
  left_inv x := by
    have hcomp :
        (uniformizationProdInv A B).comp (uniformizationProdFwd A B) =
          RingHom.id (Uniformization (A × B)) :=
      Uniformization.ringHom_ext
        ((continuous_uniformizationProdInvFun A B).comp (continuous_uniformizationProdFwd A B))
        continuous_id
        (RingHom.ext fun p ↦ by
          simp only [RingHom.comp_apply, RingHom.id_apply, uniformizationProdFwd_toUniformization]
          exact uniformizationProdInvFun_toUniformization A B p.1 p.2)
    exact RingHom.congr_fun hcomp x
  right_inv p := by
    have heq := (denseRange_prodMap_toUniformization A B).equalizer
      ((continuous_uniformizationProdFwd A B).comp (continuous_uniformizationProdInvFun A B))
      continuous_id
      (by
        funext ⟨a, b⟩
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        rw [uniformizationProdInvFun_toUniformization, uniformizationProdFwd_toUniformization])
    exact congrFun heq p
  map_mul' := map_mul (uniformizationProdFwd A B)
  map_add' := map_add (uniformizationProdFwd A B)

/-- Forward evaluation of `uniformizationProdEquiv A B` on `toUniformization (A × B) p`. -/
@[simp]
theorem uniformizationProdEquiv_toUniformization (p : A × B) :
    uniformizationProdEquiv A B (toUniformization (A × B) p) =
      (toUniformization A p.1, toUniformization B p.2) := by
  exact uniformizationProdFwd_toUniformization A B p

/-- Inverse evaluation of `(uniformizationProdEquiv A B).symm` on
`(toUniformization A a, toUniformization B b)`. -/
@[simp]
theorem uniformizationProdEquiv_symm_toUniformization (a : A) (b : B) :
    (uniformizationProdEquiv A B).symm (toUniformization A a, toUniformization B b) =
      toUniformization (A × B) (a, b) := by
  exact uniformizationProdInvFun_toUniformization A B a b

/-- `uniformizationProdEquiv A B` is continuous. -/
@[fun_prop]
theorem continuous_uniformizationProdEquiv : Continuous (uniformizationProdEquiv A B) := by
  exact continuous_uniformizationProdFwd A B

/-- `(uniformizationProdEquiv A B).symm` is continuous. -/
@[fun_prop]
theorem continuous_uniformizationProdEquiv_symm :
    Continuous (uniformizationProdEquiv A B).symm := by
  exact continuous_uniformizationProdInvFun A B

/-- **Topological commutation of uniformization with finite products**: `uniformizationProdEquiv`
is a homeomorphism. -/
theorem isHomeomorph_uniformizationProdEquiv : IsHomeomorph (uniformizationProdEquiv A B) :=
  (Homeomorph.mk (uniformizationProdEquiv A B).toEquiv
    (continuous_uniformizationProdEquiv A B)
    (continuous_uniformizationProdEquiv_symm A B)).isHomeomorph

variable {A B}

/-- Canonical forward morphism of Huber pairs
`(S.prod T).uniformization → S.uniformization.prod T.uniformization`. -/
noncomputable def pairUniformizationProdHom (S : Pair A) (T : Pair B) :
    Pair.Hom (S.prod T).uniformization (S.uniformization.prod T.uniformization) :=
  ((S.uniformizationHom.comp (Pair.Hom.fst S T)).prod
    (T.uniformizationHom.comp (Pair.Hom.snd S T))).uniformizationLift

/-- The underlying ring homomorphism of `pairUniformizationProdHom S T` is
`uniformizationProdEquiv A B`. -/
@[simp]
theorem toRingHom_pairUniformizationProdHom (S : Pair A) (T : Pair B) :
    (pairUniformizationProdHom S T).toRingHom =
      (uniformizationProdEquiv A B : Uniformization (A × B) →+*
        Uniformization A × Uniformization B) := by
  refine Uniformization.ringHom_ext (pairUniformizationProdHom S T).continuous_toRingHom
    (continuous_uniformizationProdEquiv A B) ?_
  have hcomp :
      ((pairUniformizationProdHom S T).comp (S.prod T).uniformizationHom).toRingHom =
        ((S.uniformizationHom.comp (Pair.Hom.fst S T)).prod
          (T.uniformizationHom.comp (Pair.Hom.snd S T))).toRingHom := by
    rw [pairUniformizationProdHom, Pair.Hom.uniformizationLift_comp_uniformizationHom]
  ext p
  · have h1 := congrArg (fun f ↦ (f p).1) hcomp
    simpa [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_prod] using h1
  · have h2 := congrArg (fun f ↦ (f p).2) hcomp
    simpa [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_prod] using h2

/-- Canonical inverse morphism of Huber pairs
`S.uniformization.prod T.uniformization → (S.prod T).uniformization`. -/
noncomputable def pairUniformizationProdInvHom (S : Pair A) (T : Pair B) :
    Pair.Hom (S.uniformization.prod T.uniformization) (S.prod T).uniformization where
  toRingHom := (uniformizationProdEquiv A B).symm
  continuous_toRingHom := continuous_uniformizationProdEquiv_symm A B
  map_mem_plus p hp := by
    rw [Pair.prod_plus, Subring.mem_prod, Pair.uniformization_plus, Pair.uniformization_plus] at hp
    have hmem : p ∈ closure ((S.plus.map (toUniformization A) : Set (Uniformization A)) ×ˢ
        (T.plus.map (toUniformization B) : Set (Uniformization B))) := by
      rw [closure_prod_eq]
      exact ⟨hp.1, hp.2⟩
    have himg : (uniformizationProdEquiv A B).symm p ∈
        closure ((uniformizationProdEquiv A B).symm ''
          ((S.plus.map (toUniformization A) : Set (Uniformization A)) ×ˢ
            (T.plus.map (toUniformization B) : Set (Uniformization B)))) :=
      image_closure_subset_closure_image (continuous_uniformizationProdEquiv_symm A B)
        (Set.mem_image_of_mem _ hmem)
    rw [Pair.uniformization_plus]
    refine closure_mono ?_ himg
    rintro _ ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    exact (uniformizationProdEquiv_symm_toUniformization A B a b).symm

/-- The underlying ring homomorphism of `pairUniformizationProdInvHom S T` is
`(uniformizationProdEquiv A B).symm`. -/
@[simp]
theorem toRingHom_pairUniformizationProdInvHom (S : Pair A) (T : Pair B) :
    (pairUniformizationProdInvHom S T).toRingHom =
      ((uniformizationProdEquiv A B).symm : Uniformization A × Uniformization B →+*
        Uniformization (A × B)) := by
  rfl

/-- **Huber-pair uniformization commutes with finite products (right inverse).** -/
theorem pairUniformizationProdHom_comp_inv (S : Pair A) (T : Pair B) :
    (pairUniformizationProdHom S T).comp (pairUniformizationProdInvHom S T) =
      Pair.Hom.id (S.uniformization.prod T.uniformization) := by
  refine Pair.Hom.ext (RingHom.ext fun p ↦ ?_)
  simp [Pair.Hom.toRingHom_comp]

/-- **Huber-pair uniformization commutes with finite products (left inverse).** -/
theorem pairUniformizationProdInvHom_comp_fwd (S : Pair A) (T : Pair B) :
    (pairUniformizationProdInvHom S T).comp (pairUniformizationProdHom S T) =
      Pair.Hom.id (S.prod T).uniformization := by
  refine Pair.Hom.ext (RingHom.ext fun x ↦ ?_)
  simp [Pair.Hom.toRingHom_comp]

end ProductSpectralAndUniformization

/-! ### Section 4: Concrete non-vacuity witnesses on `ℚ_[2] × ℚ_[3]` -/

section ProductPadicWitness

/-- Tate norm datum on `ℚ_[p]` with ring of definition `ℤ_[p]`, pseudo-uniformizer `p`, and
prescribed radius `1 / 2` (allowing equal-radius product data across distinct primes). -/
noncomputable def padicHalfRadiusDatum (p : ℕ) [Fact p.Prime] : TateNormDatum ℚ_[p] where
  ringOfDefinition := _root_.PadicInt.subring p
  isOpen_ringOfDefinition := by
    rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
    exact (Padic.pairOfDefinition (p := p)).isOpen_ringOfDefinition
  isBounded_ringOfDefinition := by
    rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
    exact (Padic.pairOfDefinition (p := p)).isBounded_ringOfDefinition
  pseudoUniformizer := (Padic.isPseudoUniformizer_p (p := p)).isUnit.unit
  isTopologicallyNilpotent_pseudoUniformizer :=
    (Padic.isPseudoUniformizer_p (p := p)).isTopologicallyNilpotent
  pseudoUniformizer_mem := by
    change ‖(p : ℚ_[p])‖ ≤ 1
    exact _root_.Padic.norm_p_lt_one.le
  radius := (1 / 2 : ℝ)
  radius_pos := by norm_num
  radius_lt_one := by norm_num

/-- The radius of `padicHalfRadiusDatum p` is `1 / 2`. -/
@[simp]
theorem padicHalfRadiusDatum_radius (p : ℕ) [Fact p.Prime] :
    (padicHalfRadiusDatum p).radius = (1 / 2 : ℝ) := by
  rfl

/-- The pseudo-uniformizer of `padicHalfRadiusDatum p` is `p : ℚ_[p]`. -/
@[simp]
theorem padicHalfRadiusDatum_pseudoUniformizer (p : ℕ) [Fact p.Prime] :
    ((padicHalfRadiusDatum p).pseudoUniformizer : ℚ_[p]) = (p : ℚ_[p]) := by
  rfl

/-- Concrete product Tate norm datum on `ℚ_[2] × ℚ_[3]` with diagonal pseudo-uniformizer `(2, 3)`
and shared radius `1 / 2`. -/
noncomputable def prodPadicTwoThreeDatum : TateNormDatum (ℚ_[2] × ℚ_[3]) :=
  prodTateNormDatum (padicHalfRadiusDatum 2) (padicHalfRadiusDatum 3)

/-- Unfolding equation for `prodPadicTwoThreeDatum`. -/
theorem prodPadicTwoThreeDatum_def :
    prodPadicTwoThreeDatum =
      prodTateNormDatum (padicHalfRadiusDatum 2) (padicHalfRadiusDatum 3) := by
  rfl

/-- Concrete non-vacuity witness on `ℚ_[2] × ℚ_[3]` instantiating the product adic ring of
definition, exact `max` gauge norm on `(2, 1)`, exact `max` spectral seminorm, and topological
commutation of uniformization with the product. -/
private theorem prodPadicTwoThree_witness :
    let P := Padic.pairOfDefinition (p := 2)
    let Q := Padic.pairOfDefinition (p := 3)
    (P.prod Q).idealOfDefinition.FG ∧
      IsAdic (P.prod Q).idealOfDefinition ∧
      tateNorm prodPadicTwoThreeDatum ((2 : ℚ_[2]), (1 : ℚ_[3])) = 1 ∧
      spectralSeminorm prodPadicTwoThreeDatum ((2 : ℚ_[2]), (1 : ℚ_[3])) = 1 ∧
      IsHomeomorph (uniformizationProdEquiv ℚ_[2] ℚ_[3]) := by
  have hprod := productHuber_isAdic_ringOfDefinition
    (Padic.pairOfDefinition (p := 2)) (Padic.pairOfDefinition (p := 3))
  have hr : (padicHalfRadiusDatum 3).radius = (padicHalfRadiusDatum 2).radius := by
    rw [padicHalfRadiusDatum_radius, padicHalfRadiusDatum_radius]
  have ht2 : tateNorm (padicHalfRadiusDatum 2) (2 : ℚ_[2]) = (1 / 2 : ℝ) := by
    simpa using tateNorm_pseudoUniformizer_mul (padicHalfRadiusDatum 2) 1
  have ht3 : tateNorm (padicHalfRadiusDatum 3) (1 : ℚ_[3]) = 1 :=
    tateNorm_one (padicHalfRadiusDatum 3)
  have htn : tateNorm prodPadicTwoThreeDatum ((2 : ℚ_[2]), (1 : ℚ_[3])) = 1 := by
    rw [prodPadicTwoThreeDatum_def, productTateNorm_eq_max_componentNorm _ _ hr, ht2, ht3]
    norm_num
  have hs2 : spectralSeminorm (padicHalfRadiusDatum 2) (2 : ℚ_[2]) = (1 / 2 : ℝ) := by
    simpa using spectralSeminorm_pseudoUniformizer_mul (padicHalfRadiusDatum 2) 1
  have hs3 : spectralSeminorm (padicHalfRadiusDatum 3) (1 : ℚ_[3]) = 1 :=
    spectralSeminorm_one (padicHalfRadiusDatum 3)
  have hsn : spectralSeminorm prodPadicTwoThreeDatum ((2 : ℚ_[2]), (1 : ℚ_[3])) = 1 := by
    rw [prodPadicTwoThreeDatum_def, productSpectralSeminorm_eq_max_componentSpectralSeminorm _ _ hr,
      hs2, hs3]
    norm_num
  exact ⟨hprod.2.1, hprod.2.2.1, htn, hsn, isHomeomorph_uniformizationProdEquiv ℚ_[2] ℚ_[3]⟩

end ProductPadicWitness

end PaperLib.RingTheory.Huber
