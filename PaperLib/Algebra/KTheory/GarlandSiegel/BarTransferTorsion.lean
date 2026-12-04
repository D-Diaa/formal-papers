/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Index Bar Homology Transfer and Minkowski Level-`3` Congruence Torsion-Freeness

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
finite-index right-coset transfer on `BarHomGroup` and Minkowski level-`3` congruence
torsion-freeness and finite relative index on `pureCongThree`:

1. **Right-Coset Schreier Transfer and Prism Chain Homotopy on `BarHomGroup`**:
   constructs for every finite-index subgroup `H ≤ G` the degree-two inhomogeneous bar homology
   transfer `barHomTransfer H : BarHomGroup G →+ BarHomGroup H`, proves the corestriction-transfer
   identity `barHomMap H.subtype (barHomTransfer H c) = Fintype.card (G ⧸ H) • c` via an explicit
   right-coset prism chain homotopy, and deduces torsion descent from `BarHomGroup H` to
   `BarHomGroup G`.
2. **Minkowski Level-`3` Congruence Torsion-Freeness and Finite Relative Index**:
   embeds `M_N(𝓞 F₀)` faithfully into an integral matrix ring over a `ℤ`-basis of `𝓞 F₀`, proves by
   `3`-adic binomial divisibility descent that every finite-order element of `pureCongThree F₀ N` is
   trivial, and establishes `FiniteIndex` for `pureCongThree F₀ N` in `SL_N(𝓞 F₀)` and for its
   intersection `(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))` inside
   `elemSubgroup N (𝓞 F₀)`.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion

universe u

/-! ### 1. Right-Coset Schreier System and Inhomogeneous Bar Homology Transfer -/

private def cosetRep {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) : G :=
  (Quotient.out q)⁻¹

private def cosetOf {G : Type u} [Group G] (H : Subgroup G) (x : G) : G ⧸ H :=
  QuotientGroup.mk x⁻¹

private theorem cosetOf_rep {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    cosetOf H (cosetRep H q) = q := by
  dsimp only [cosetOf, cosetRep]
  rw [inv_inv]
  exact QuotientGroup.out_eq' q

private theorem mul_cosetRep_inv_mem {G : Type u} [Group G] (H : Subgroup G) (x : G) :
    x * (cosetRep H (cosetOf H x))⁻¹ ∈ H := by
  dsimp only [cosetRep, cosetOf]
  rw [inv_inv]
  have hout :
      QuotientGroup.mk x⁻¹ = QuotientGroup.mk (Quotient.out (QuotientGroup.mk (s := H) x⁻¹)) :=
    (QuotientGroup.out_eq' _).symm
  have hmem := QuotientGroup.eq.mp hout
  rwa [inv_inv] at hmem

private theorem cosetOf_mul_left {G : Type u} [Group G] (H : Subgroup G) (h : H) (x : G) :
    cosetOf H ((h : G) * x) = cosetOf H x := by
  symm
  rw [cosetOf, cosetOf, QuotientGroup.eq]
  have heq : (x⁻¹)⁻¹ * ((h : G) * x)⁻¹ = (h : G)⁻¹ := by group
  rw [heq]
  exact H.inv_mem h.2

private def cosetEta {G : Type u} [Group G] (H : Subgroup G) (x : G) : H :=
  ⟨x * (cosetRep H (cosetOf H x))⁻¹, mul_cosetRep_inv_mem H x⟩

private theorem cosetEta_mul_rep {G : Type u} [Group G] (H : Subgroup G) (x : G) :
    (cosetEta H x : G) * cosetRep H (cosetOf H x) = x := by
  dsimp only [cosetEta]
  group

private theorem cosetEta_mul_left {G : Type u} [Group G] (H : Subgroup G) (h : H) (x : G) :
    cosetEta H ((h : G) * x) = h * cosetEta H x := by
  apply Subtype.ext
  change ((h : G) * x) * (cosetRep H (cosetOf H ((h : G) * x)))⁻¹ =
    (h : G) * (x * (cosetRep H (cosetOf H x))⁻¹)
  rw [cosetOf_mul_left, mul_assoc]

private def cosetAct {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) (g : G) : G ⧸ H :=
  cosetOf H (cosetRep H q * g)

private def schreierFactor {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) (g : G) : H :=
  cosetEta H (cosetRep H q * g)

private theorem schreier_mul_rep {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) (g : G) :
    (schreierFactor H q g : G) * cosetRep H (cosetAct H q g) = cosetRep H q * g :=
  cosetEta_mul_rep H (cosetRep H q * g)

private theorem cosetAct_one {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    cosetAct H q 1 = q := by
  dsimp only [cosetAct]
  rw [mul_one, cosetOf_rep]

private theorem cosetAct_mul {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H) (g₁ g₂ : G) :
    cosetAct H q (g₁ * g₂) = cosetAct H (cosetAct H q g₁) g₂ := by
  have hmul : cosetRep H q * (g₁ * g₂) =
      (schreierFactor H q g₁ : G) * (cosetRep H (cosetAct H q g₁) * g₂) := by
    rw [← mul_assoc, ← schreier_mul_rep H q g₁, mul_assoc]
  change cosetOf H (cosetRep H q * (g₁ * g₂)) = cosetOf H (cosetRep H (cosetAct H q g₁) * g₂)
  rw [hmul, cosetOf_mul_left]

private theorem schreierFactor_mul {G : Type u} [Group G] (H : Subgroup G) (q : G ⧸ H)
    (g₁ g₂ : G) :
    schreierFactor H q (g₁ * g₂) =
      schreierFactor H q g₁ * schreierFactor H (cosetAct H q g₁) g₂ := by
  have hmul : cosetRep H q * (g₁ * g₂) =
      (schreierFactor H q g₁ : G) * (cosetRep H (cosetAct H q g₁) * g₂) := by
    rw [← mul_assoc, ← schreier_mul_rep H q g₁, mul_assoc]
  change cosetEta H (cosetRep H q * (g₁ * g₂)) =
    schreierFactor H q g₁ * cosetEta H (cosetRep H (cosetAct H q g₁) * g₂)
  rw [hmul, cosetEta_mul_left]

private def cosetActEquiv {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    G ⧸ H ≃ G ⧸ H where
  toFun q := cosetAct H q g
  invFun q := cosetAct H q g⁻¹
  left_inv q := by
    dsimp only
    rw [← cosetAct_mul, mul_inv_cancel, cosetAct_one]
  right_inv q := by
    dsimp only
    rw [← cosetAct_mul, inv_mul_cancel, cosetAct_one]

private theorem barEdgeBdry_single {G : Type u} [Group G] (p : G × G) :
    barEdgeBdry G (Finsupp.single p 1) =
      Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1 := by
  change (Finsupp.linearCombination ℤ _ (Finsupp.single p 1)) = _
  simp

private theorem barFaceBdry_single {G : Type u} [Group G] (t : G × G × G) :
    barFaceBdry G (Finsupp.single t 1) =
      Finsupp.single (t.2.1, t.2.2) 1 - Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
        Finsupp.single (t.1, t.2.1 * t.2.2) 1 - Finsupp.single (t.1, t.2.1) 1 := by
  change (Finsupp.linearCombination ℤ _ (Finsupp.single t 1)) = _
  simp

private theorem barPairMap_single {H G : Type u} [Group H] [Group G] (f : H →* G) (p : H × H) :
    barPairMap f (Finsupp.single p 1) = Finsupp.single (f p.1, f p.2) 1 := by
  change (Finsupp.linearCombination ℤ _ (Finsupp.single p 1)) = _
  simp

private def barTransferOne {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    (G →₀ ℤ) →+ (H →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun g : G ↦
    ∑ q : G ⧸ H, Finsupp.single (schreierFactor H q g) (1 : ℤ)).toAddMonoidHom

private def barChainTransfer {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    ((G × G) →₀ ℤ) →+ ((H × H) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun p : G × G ↦
    ∑ q : G ⧸ H,
      Finsupp.single (schreierFactor H q p.1, schreierFactor H (cosetAct H q p.1) p.2)
        (1 : ℤ)).toAddMonoidHom

private def barTransferThree {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    ((G × G × G) →₀ ℤ) →+ ((H × H × H) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun t : G × G × G ↦
    ∑ q : G ⧸ H,
      Finsupp.single
        (schreierFactor H q t.1,
          schreierFactor H (cosetAct H q t.1) t.2.1,
          schreierFactor H (cosetAct H (cosetAct H q t.1) t.2.1) t.2.2)
        (1 : ℤ)).toAddMonoidHom

private theorem barEdge_transfer_comm {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    (barEdgeBdry H).comp (barChainTransfer H) = (barTransferOne H).comp (barEdgeBdry G) := by
  refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
  change barEdgeBdry H (barChainTransfer H (Finsupp.single p 1)) =
    barTransferOne H (barEdgeBdry G (Finsupp.single p 1))
  rw [barEdgeBdry_single, map_add, map_sub]
  dsimp only [barChainTransfer, barTransferOne]
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
    map_sum, barEdgeBdry_single]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ q : G ⧸ H, Finsupp.single (schreierFactor H (cosetAct H q p.1) p.2) (1 : ℤ)) =
      ∑ q : G ⧸ H, Finsupp.single (schreierFactor H q p.2) (1 : ℤ) :=
    Equiv.sum_comp (cosetActEquiv H p.1)
      (fun q ↦ Finsupp.single (schreierFactor H q p.2) (1 : ℤ))
  have h2 : (∑ q : G ⧸ H,
      Finsupp.single (schreierFactor H q p.1 * schreierFactor H (cosetAct H q p.1) p.2) (1 : ℤ)) =
      ∑ q : G ⧸ H, Finsupp.single (schreierFactor H q (p.1 * p.2)) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [schreierFactor_mul]
  rw [h1, h2]

private theorem barFace_transfer_comm {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    (barChainTransfer H).comp (barFaceBdry G) =
      (barFaceBdry H).comp (barTransferThree H) := by
  refine Finsupp.addHom_ext' fun t ↦ AddMonoidHom.ext_int ?_
  change barChainTransfer H (barFaceBdry G (Finsupp.single t 1)) =
    barFaceBdry H (barTransferThree H (Finsupp.single t 1))
  rw [barFaceBdry_single, map_sub, map_add, map_sub]
  dsimp only [barChainTransfer, barTransferThree]
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
    map_sum, barFaceBdry_single]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ q : G ⧸ H,
      Finsupp.single
        (schreierFactor H (cosetAct H q t.1) t.2.1,
          schreierFactor H (cosetAct H (cosetAct H q t.1) t.2.1) t.2.2) (1 : ℤ)) =
      ∑ q : G ⧸ H,
        Finsupp.single (schreierFactor H q t.2.1, schreierFactor H (cosetAct H q t.2.1) t.2.2)
          (1 : ℤ) :=
    Equiv.sum_comp (cosetActEquiv H t.1) fun q ↦
      Finsupp.single (schreierFactor H q t.2.1, schreierFactor H (cosetAct H q t.2.1) t.2.2)
        (1 : ℤ)
  have h2 : (∑ q : G ⧸ H,
      Finsupp.single
        (schreierFactor H q t.1 * schreierFactor H (cosetAct H q t.1) t.2.1,
          schreierFactor H (cosetAct H (cosetAct H q t.1) t.2.1) t.2.2) (1 : ℤ)) =
      ∑ q : G ⧸ H,
        Finsupp.single
          (schreierFactor H q (t.1 * t.2.1),
            schreierFactor H (cosetAct H q (t.1 * t.2.1)) t.2.2) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [schreierFactor_mul, cosetAct_mul]
  have h3 : (∑ q : G ⧸ H,
      Finsupp.single
        (schreierFactor H q t.1,
          schreierFactor H (cosetAct H q t.1) t.2.1 *
            schreierFactor H (cosetAct H (cosetAct H q t.1) t.2.1) t.2.2) (1 : ℤ)) =
      ∑ q : G ⧸ H,
        Finsupp.single
          (schreierFactor H q t.1,
            schreierFactor H (cosetAct H q t.1) (t.2.1 * t.2.2)) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [schreierFactor_mul]
  rw [h1, h2, h3]

private def barPrismOne {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    (G →₀ ℤ) →+ ((G × G) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun g : G ↦
    ∑ q : G ⧸ H,
      (Finsupp.single ((schreierFactor H q g : G), cosetRep H (cosetAct H q g)) (1 : ℤ) -
        Finsupp.single (cosetRep H q, g) (1 : ℤ))).toAddMonoidHom

private def barPrismTwo {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    ((G × G) →₀ ℤ) →+ ((G × G × G) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun p : G × G ↦
    ∑ q : G ⧸ H,
      (Finsupp.single ((schreierFactor H q p.1 : G), cosetRep H (cosetAct H q p.1), p.2) (1 : ℤ) -
        Finsupp.single (cosetRep H q, p.1, p.2) (1 : ℤ) -
        Finsupp.single
          ((schreierFactor H q p.1 : G),
            (schreierFactor H (cosetAct H q p.1) p.2 : G),
            cosetRep H (cosetAct H (cosetAct H q p.1) p.2))
          (1 : ℤ))).toAddMonoidHom

private theorem barChainTransfer_homotopy {G : Type u} [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] (x : (G × G) →₀ ℤ) :
    barPairMap H.subtype (barChainTransfer H x) - Fintype.card (G ⧸ H) • x =
      barFaceBdry G (barPrismTwo H x) + barPrismOne H (barEdgeBdry G x) := by
  have hhom : ((barPairMap H.subtype).comp (barChainTransfer H) -
      Fintype.card (G ⧸ H) • AddMonoidHom.id ((G × G) →₀ ℤ)) =
      (barFaceBdry G).comp (barPrismTwo H) + (barPrismOne H).comp (barEdgeBdry G) := by
    refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
    change barPairMap H.subtype (barChainTransfer H (Finsupp.single p 1)) -
        Fintype.card (G ⧸ H) • Finsupp.single p (1 : ℤ) =
      barFaceBdry G (barPrismTwo H (Finsupp.single p 1)) +
        barPrismOne H (barEdgeBdry G (Finsupp.single p 1))
    rw [barEdgeBdry_single, map_add, map_sub]
    dsimp only [barChainTransfer, barPrismTwo, barPrismOne]
    simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
      map_sum, barPairMap_single, Subgroup.coe_subtype]
    have hcard : Fintype.card (G ⧸ H) • Finsupp.single p (1 : ℤ) =
        ∑ _q : G ⧸ H, Finsupp.single (p.1, p.2) (1 : ℤ) := by
      simp
    have hshift : (∑ q : G ⧸ H,
        (Finsupp.single ((schreierFactor H q p.2 : G), cosetRep H (cosetAct H q p.2)) (1 : ℤ) -
          Finsupp.single (cosetRep H q, p.2) (1 : ℤ))) =
        ∑ q : G ⧸ H,
          (Finsupp.single
              ((schreierFactor H (cosetAct H q p.1) p.2 : G),
                cosetRep H (cosetAct H (cosetAct H q p.1) p.2)) (1 : ℤ) -
            Finsupp.single (cosetRep H (cosetAct H q p.1), p.2) (1 : ℤ)) :=
      (Equiv.sum_comp (cosetActEquiv H p.1) fun q ↦
        Finsupp.single ((schreierFactor H q p.2 : G), cosetRep H (cosetAct H q p.2)) (1 : ℤ) -
          Finsupp.single (cosetRep H q, p.2) (1 : ℤ)).symm
    rw [hcard, hshift, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [map_sub, barFaceBdry_single]
    rw [schreier_mul_rep H q p.1, schreier_mul_rep H (cosetAct H q p.1) p.2,
      ← Subgroup.coe_mul, ← schreierFactor_mul H q p.1 p.2, ← cosetAct_mul H q p.1 p.2]
    abel
  exact DFunLike.congr_fun hhom x

/-- Right-coset Schreier transfer homomorphism `BarHomGroup G →+ BarHomGroup H` on degree-two
integral bar homology for a subgroup `H ≤ G` with `[Fintype (G ⧸ H)]`
(`\label{def:gs-btt-transfer}`). -/
def barHomTransfer {G : Type u} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)] :
    BarHomGroup G →+ BarHomGroup H :=
  let cycleTr : (barEdgeBdry G).ker →+ (barEdgeBdry H).ker :=
    { toFun := fun z ↦ ⟨barChainTransfer H z.1, by
        rw [AddMonoidHom.mem_ker]
        have hz : barEdgeBdry G z.1 = 0 := z.2
        have hcomm := DFunLike.congr_fun (barEdge_transfer_comm H) z.1
        change barEdgeBdry H (barChainTransfer H z.1) = 0
        exact hcomm.trans (by rw [AddMonoidHom.comp_apply, hz, map_zero])⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  let qMap : (barEdgeBdry G).ker →+ BarHomGroup H :=
    (QuotientAddGroup.mk' ((barFaceBdry H).range.comap (barEdgeBdry H).ker.subtype)).comp cycleTr
  QuotientAddGroup.lift ((barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype) qMap (by
    rintro z ⟨w, hw⟩
    have hw' : barFaceBdry G w = z.1 := hw
    change QuotientAddGroup.mk' ((barFaceBdry H).range.comap (barEdgeBdry H).ker.subtype)
      (cycleTr z) = (0 : (barEdgeBdry H).ker ⧸ _)
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨barTransferThree H w, ?_⟩
    change barFaceBdry H (barTransferThree H w) = barChainTransfer H z.1
    rw [← hw']
    exact (DFunLike.congr_fun (barFace_transfer_comm H) w).symm)

/-- Corestriction after `barHomTransfer H` equals scalar multiplication by `Fintype.card (G ⧸ H)`
on `BarHomGroup G` (`\label{thm:gs-btt-transfer}`). -/
@[simp]
theorem barHomMap_barHomTransfer {G : Type u} [Group G] (H : Subgroup G)
    [Fintype (G ⧸ H)] (c : BarHomGroup G) :
    barHomMap H.subtype (barHomTransfer H c) = Fintype.card (G ⧸ H) • c := by
  let B := (barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype
  obtain ⟨z, hz_eq⟩ := Quotient.exists_rep c
  have hc : (QuotientAddGroup.mk' B z : BarHomGroup G) = c := hz_eq
  rw [← hc]
  have hz : barEdgeBdry G z.1 = 0 := z.2
  have hhom := barChainTransfer_homotopy H z.1
  rw [hz, map_zero, add_zero] at hhom
  have hker : barPairMap H.subtype (barChainTransfer H z.1) ∈ (barEdgeBdry G).ker := by
    rw [AddMonoidHom.mem_ker]
    have hsub : barPairMap H.subtype (barChainTransfer H z.1) =
        barFaceBdry G (barPrismTwo H z.1) + Fintype.card (G ⧸ H) • z.1 :=
      sub_eq_iff_eq_add.mp hhom
    rw [hsub, map_add, map_nsmul, hz, smul_zero, add_zero]
    exact DFunLike.congr_fun (barEdge_comp_face G) (barPrismTwo H z.1)
  have hlhs :
      barHomMap H.subtype (barHomTransfer H (QuotientAddGroup.mk' B z : BarHomGroup G)) =
        (QuotientAddGroup.mk' B ⟨barPairMap H.subtype (barChainTransfer H z.1), hker⟩ :
          BarHomGroup G) :=
    rfl
  rw [hlhs]
  change QuotientAddGroup.mk' B ⟨barPairMap H.subtype (barChainTransfer H z.1), hker⟩ =
    Fintype.card (G ⧸ H) • QuotientAddGroup.mk' B z
  rw [← map_nsmul (QuotientAddGroup.mk' B) (Fintype.card (G ⧸ H)) z, ← sub_eq_zero,
    ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨barPrismTwo H z.1, hhom.symm⟩

/-- Every finite-index subgroup `H ≤ G` admits an additive transfer homomorphism
`tr : BarHomGroup G →+ BarHomGroup H` satisfying `barHomMap H.subtype (tr c) = H.index • c` for all
`c : BarHomGroup G` (`\label{thm:gs-btt-transfer}`). -/
theorem exists_barHomTransfer_index (G : Type u) [Group G] (H : Subgroup G)
    (hFin : H.FiniteIndex) :
    ∃ tr : BarHomGroup G →+ BarHomGroup H,
      ∀ c : BarHomGroup G, barHomMap H.subtype (tr c) = H.index • c := by
  have hne : Nat.card (G ⧸ H) ≠ 0 := by
    rw [← Subgroup.index_eq_card]
    exact hFin.index_ne_zero
  have _ : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hne
  cases nonempty_fintype (G ⧸ H)
  refine ⟨barHomTransfer H, fun c ↦ ?_⟩
  rw [barHomMap_barHomTransfer]
  have hcard : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hcard]

/-- If `H ≤ G` has finite index and `BarHomGroup H` is elementwise torsion, then every homology
class in `BarHomGroup G` belongs to `addTorsionSubgroup (BarHomGroup G)`
(`\label{thm:gs-btt-transfer}`). -/
theorem addTorsionSubgroup_of_finiteIndex (G : Type u) [Group G] (H : Subgroup G)
    (hFin : H.FiniteIndex)
    (hTor : ∀ y : BarHomGroup H, y ∈ addTorsionSubgroup (BarHomGroup H))
    (c : BarHomGroup G) :
    c ∈ addTorsionSubgroup (BarHomGroup G) := by
  obtain ⟨tr, htr⟩ := exists_barHomTransfer_index G H hFin
  have htrc := hTor (tr c)
  rw [mem_addTorsionSubgroup_iff] at htrc ⊢
  obtain ⟨m, hm, hmc⟩ := htrc
  have hidx : 0 < H.index := Nat.pos_of_ne_zero hFin.index_ne_zero
  refine ⟨m * H.index, Nat.mul_pos hm hidx, ?_⟩
  rw [mul_nsmul', ← htr c, ← map_nsmul, hmc, map_zero]

/-! ### 2. Minkowski Level-`3` Torsion-Freeness and Finite Relative Index -/

private theorem matrix_dvd_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℤ} {d : ℤ} (hD : ∀ i j, d ∣ D i j) :
    ∀ {r : ℕ}, 1 ≤ r → ∀ i j, d ^ r ∣ (D ^ r) i j
  | 0, hr, _, _ => absurd hr (by norm_num)
  | 1, _, i, j => by simpa using hD i j
  | r + 2, _, i, j => by
      have ih := matrix_dvd_pow hD (Nat.le_add_left 1 r)
      rw [pow_succ D (r + 1), pow_succ d (r + 1), Matrix.mul_apply]
      refine Finset.dvd_sum fun l _ ↦ ?_
      exact mul_dvd_mul (ih i l) (hD l j)

private theorem int_matrix_three_pow_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℤ} {p : ℕ} (hp : p.Prime) (hpow : B ^ p = 1)
    (hmod : ∀ i j, (3 : ℤ) ∣ (B - 1) i j) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ i j, (3 : ℤ) ^ m ∣ (B - 1) i j
  | 0, hm, _, _ => absurd hm (by norm_num)
  | 1, _, i, j => by simpa using hmod i j
  | m + 2, _, i, j => by
      let D : Matrix ι ι ℤ := B - 1
      have ih : ∀ a b, (3 : ℤ) ^ (m + 1) ∣ D a b :=
        int_matrix_three_pow_dvd hp hpow hmod (Nat.le_add_left 1 m)
      have hB : B = D + 1 := (sub_add_cancel B 1).symm
      have hbin : (D + 1) ^ p = ∑ r ∈ Finset.range (p + 1), (p.choose r) • D ^ r := by
        rw [Commute.add_pow (Commute.one_right D) p]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [one_pow, mul_one, ← Nat.cast_comm, nsmul_eq_mul]
      have hsplit : (1 : Matrix ι ι ℤ) + p • D +
          ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r) • D ^ r = 1 := by
        have hp2 := hp.two_le
        have hrng : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        have hsum0 : ∑ r ∈ Finset.range (p + 1), (p.choose r) • D ^ r = 1 := by
          rw [← hbin, ← hB, hpow]
        rw [hrng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum0
        simpa [Nat.choose_zero_right, Nat.choose_one_right, add_assoc] using hsum0
      have hij := congrArg (fun M : Matrix ι ι ℤ ↦ M i j) hsplit
      have hsum_ij : (∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r) • D ^ r) i j =
          ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (D ^ r) i j := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.smul_apply, nsmul_eq_mul]
      have hpD_ij : (p • D) i j = (p : ℤ) * D i j := by
        rw [Matrix.smul_apply, nsmul_eq_mul]
      change (1 : Matrix ι ι ℤ) i j + (p • D) i j +
        (∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r) • D ^ r) i j = (1 : Matrix ι ι ℤ) i j at hij
      rw [hpD_ij, hsum_ij] at hij
      have hlin : (p : ℤ) * D i j =
          -∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (D ^ r) i j := by
        linarith
      by_cases hp3 : p = 3
      · subst hp3
        have hdvd3 : (3 : ℤ) ^ (m + 3) ∣ ((3 : ℕ) : ℤ) * D i j := by
          rw [hlin]
          apply dvd_neg.mpr
          refine Finset.dvd_sum fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          have hdr : ((3 : ℤ) ^ (m + 1)) ^ r ∣ (D ^ r) i j :=
            matrix_dvd_pow ih (by omega : 1 ≤ r) i j
          rw [← pow_mul] at hdr
          by_cases hr2 : r = 2
          · subst hr2
            have hchoose : ((3 : ℕ).choose 2 : ℤ) = 3 := by norm_num
            rw [hchoose]
            have hle : m + 2 ≤ (m + 1) * 2 := by omega
            have hd2' : (3 : ℤ) ^ (m + 2) ∣ (D ^ 2) i j := dvd_trans (pow_dvd_pow 3 hle) hdr
            have heq : (3 : ℤ) ^ (m + 3) = 3 * (3 : ℤ) ^ (m + 2) := by ring
            rw [heq]
            exact mul_dvd_mul_left 3 hd2'
          · have hr3 : 3 ≤ r := by omega
            have hle : m + 3 ≤ (m + 1) * r := by nlinarith
            exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 hle) hdr) _
        have hcast3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
        rw [hcast3] at hdvd3
        have heq : (3 : ℤ) ^ (m + 3) = 3 * (3 : ℤ) ^ (m + 2) := by ring
        rw [heq] at hdvd3
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd3
      · have hdvd_pD : (3 : ℤ) ^ (m + 2) ∣ (p : ℤ) * D i j := by
          rw [hlin]
          apply dvd_neg.mpr
          refine Finset.dvd_sum fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          have hdr : ((3 : ℤ) ^ (m + 1)) ^ r ∣ (D ^ r) i j :=
            matrix_dvd_pow ih (by omega : 1 ≤ r) i j
          rw [← pow_mul] at hdr
          have hexp : m + 2 ≤ (m + 1) * r := by nlinarith [hr.1]
          exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 hexp) hdr) _
        have hcop_nat : Nat.Coprime p 3 :=
          hp.coprime_iff_not_dvd.mpr fun hd ↦
            hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
        have hcop_int : IsCoprime ((3 : ℤ) ^ (m + 2)) (p : ℤ) :=
          (hcop_nat.symm.isCoprime).pow_left
        exact hcop_int.dvd_of_dvd_mul_left hdvd_pD

private theorem lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
      omega

private theorem int_matrix_eq_one_of_prime_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℤ} {p : ℕ} (hp : p.Prime) (hpow : B ^ p = 1)
    (hmod : ∀ i j, (3 : ℤ) ∣ (B - 1) i j) :
    B = 1 := by
  suffices hzero : B - 1 = 0 from sub_eq_zero.mp hzero
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.zero_apply]
  by_contra hne
  let a : ℕ := ((B - 1) i j).natAbs
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hne
  have hdvd_int : (3 : ℤ) ^ (a + 1) ∣ (B - 1) i j :=
    int_matrix_three_pow_dvd hp hpow hmod (Nat.le_add_left 1 a) i j
  have hdvd_nat : 3 ^ (a + 1) ∣ a := by
    have hdvd_abs : ((3 ^ (a + 1) : ℕ) : ℤ) ∣ ((a : ℕ) : ℤ) := by
      have h1 : ((3 ^ (a + 1) : ℕ) : ℤ) = (3 : ℤ) ^ (a + 1) := by
        push_cast
        rfl
      rw [h1]
      exact dvd_trans hdvd_int (Int.dvd_natAbs.mpr dvd_rfl)
    exact Int.ofNat_dvd.mp hdvd_abs
  have hle : 3 ^ (a + 1) ≤ a := Nat.le_of_dvd ha_pos hdvd_nat
  have hlt : a < 3 ^ (a + 1) := lt_three_pow_succ a
  omega

private theorem int_matrix_eq_one_of_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} :
    ∀ {B : Matrix ι ι ℤ}, 0 < k → B ^ k = 1 → (∀ i j, (3 : ℤ) ∣ (B - 1) i j) → B = 1 := by
  induction k using Nat.strongRecOn with
  | ind t ih =>
      intro B ht hBt hBmod
      by_cases ht1 : t = 1
      · subst ht1
        simpa using hBt
      · let p := t.minFac
        have hp : p.Prime := Nat.minFac_prime ht1
        have hdvd : p ∣ t := Nat.minFac_dvd t
        have hmul : (t / p) * p = t := Nat.div_mul_cancel hdvd
        have hs_pos : 0 < t / p :=
          Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, zero_mul] at hmul
            exact ht.ne hmul
        have hs_lt : t / p < t := Nat.div_lt_self ht hp.one_lt
        have hBs_pow : (B ^ (t / p)) ^ p = 1 := by rw [← pow_mul, hmul, hBt]
        have hBs_mod : ∀ i j, (3 : ℤ) ∣ (B ^ (t / p) - 1) i j := by
          have hmod_s : ∀ u : ℕ, ∀ i j, (3 : ℤ) ∣ (B ^ u - 1) i j := by
            intro u
            induction u with
            | zero =>
                intro i j
                simp
            | succ u ihu =>
                intro i j
                have hdecomp : B ^ (u + 1) - 1 = (B ^ u - 1) * B + (B - 1) := by
                  rw [pow_succ, sub_mul, one_mul, sub_add_sub_cancel]
                rw [hdecomp, Matrix.add_apply, Matrix.mul_apply]
                refine dvd_add ?_ (hBmod i j)
                refine Finset.dvd_sum fun l _ ↦ ?_
                exact dvd_mul_of_dvd_left (ihu i l) _
          exact hmod_s (t / p)
        have hBs_one : B ^ (t / p) = 1 := int_matrix_eq_one_of_prime_pow hp hBs_pow hBs_mod
        exact ih (t / p) hs_lt hs_pos hBs_one hBmod

private def intVecBasis (F₀ : Type u) [Field F₀] [NumberField F₀] (N : ℕ) :
    Module.Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F₀)) ℤ (Fin N → 𝓞 F₀) :=
  (Pi.basis fun _ : Fin N ↦ RingOfIntegers.basis F₀).reindex
    (Equiv.sigmaEquivProd (Fin N) (Module.Free.ChooseBasisIndex ℤ (𝓞 F₀)))

private def intRestrictMatHom (F₀ : Type u) [Field F₀] [NumberField F₀] (N : ℕ) :
    Matrix (Fin N) (Fin N) (𝓞 F₀) →+*
      Matrix (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F₀))
        (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F₀)) ℤ where
  toFun A :=
    LinearMap.toMatrix (intVecBasis F₀ N) (intVecBasis F₀ N) (A.mulVecLin.restrictScalars ℤ)
  map_one' := by
    have hid : (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)).mulVecLin.restrictScalars ℤ = LinearMap.id := by
      ext v i
      simp
    rw [hid, LinearMap.toMatrix_id]
  map_mul' A B := by
    have hmul : (A * B).mulVecLin.restrictScalars ℤ =
        (A.mulVecLin.restrictScalars ℤ).comp (B.mulVecLin.restrictScalars ℤ) := by
      ext v i
      simp
    rw [hmul, LinearMap.toMatrix_comp (intVecBasis F₀ N) (intVecBasis F₀ N) (intVecBasis F₀ N)]
  map_zero' := by
    have hzero : (0 : Matrix (Fin N) (Fin N) (𝓞 F₀)).mulVecLin.restrictScalars ℤ = 0 := by
      ext v i
      simp
    rw [hzero, map_zero]
  map_add' A B := by
    have hadd : (A + B).mulVecLin.restrictScalars ℤ =
        A.mulVecLin.restrictScalars ℤ + B.mulVecLin.restrictScalars ℤ := by
      ext v i
      simp
    rw [hadd, map_add]

private theorem intRestrictMatHom_injective (F₀ : Type u) [Field F₀] [NumberField F₀] (N : ℕ) :
    Function.Injective (intRestrictMatHom F₀ N) := by
  classical
  intro A B hAB
  have hlin : A.mulVecLin.restrictScalars ℤ = B.mulVecLin.restrictScalars ℤ :=
    (LinearMap.toMatrix (intVecBasis F₀ N) (intVecBasis F₀ N)).injective hAB
  refine Matrix.ext fun i j ↦ ?_
  have hcol := congrFun (LinearMap.congr_fun hlin (Pi.single j (1 : 𝓞 F₀))) i
  simpa using hcol

private theorem sl_coe_pow {R : Type u} [CommRing R] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) R) :
    ∀ k : ℕ, ((γ ^ k : Matrix.SpecialLinearGroup (Fin N) R) : Matrix (Fin N) (Fin N) R) =
      (γ : Matrix (Fin N) (Fin N) R) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, sl_coe_pow γ k, pow_succ]

/-- **Minkowski Level-`3` Congruence Torsion-Freeness**: over the ring of integers `𝓞 F₀` of any
number field `F₀`, any element `γ ∈ pureCongThree F₀ N` satisfying `γ ^ k = 1` for some `0 < k`
equals `1` (`\label{thm:gs-btt-minkowski}`). -/
theorem eq_one_of_pow_pureCongThree (F₀ : Type u) [Field F₀] [NumberField F₀] {N : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)} (hγ : γ ∈ pureCongThree F₀ N)
    {k : ℕ} (hk : 0 < k) (hpow : γ ^ k = 1) :
    γ = 1 := by
  classical
  let A : Matrix (Fin N) (Fin N) (𝓞 F₀) := γ
  let I : Ideal (𝓞 F₀) := Ideal.span {(3 : 𝓞 F₀)}
  have hγ_map : Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) γ = 1 :=
    mem_pureCongThree.mp hγ
  have hentry : ∀ i j : Fin N, ∃ c : 𝓞 F₀, (A - 1) i j = (3 : 𝓞 F₀) * c := by
    intro i j
    have hij := congrArg
      (fun g : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀ ⧸ I) ↦
        (g : Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ I)) i j) hγ_map
    have hmap : ((Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) γ :
        Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀ ⧸ I)) :
        Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ I)) i j = Ideal.Quotient.mk I (A i j) :=
      rfl
    have hone : ((1 : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀ ⧸ I)) :
        Matrix (Fin N) (Fin N) (𝓞 F₀ ⧸ I)) i j =
        Ideal.Quotient.mk I ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j) := by
      by_cases heq : i = j
      · subst heq
        simp
      · simp [Matrix.one_apply_ne heq]
    rw [hmap, hone, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hij
    exact Ideal.mem_span_singleton.mp hij
  have hexC : ∃ C : Matrix (Fin N) (Fin N) (𝓞 F₀), A - 1 = 3 • C := by
    refine ⟨Matrix.of fun i j ↦ (hentry i j).choose, Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact (hentry i j).choose_spec
  obtain ⟨C, hC⟩ := hexC
  let φ := intRestrictMatHom F₀ N
  have hφ_pow : (φ A) ^ k = 1 := by
    rw [← map_pow]
    have hval_pow : A ^ k = 1 := by
      have hcoe := sl_coe_pow γ k
      rw [hpow, Matrix.SpecialLinearGroup.coe_one] at hcoe
      exact hcoe.symm
    rw [hval_pow, map_one]
  have hφ_mod : ∀ a b, (3 : ℤ) ∣ (φ A - 1) a b := by
    intro a b
    have hsub : φ A - 1 = 3 • φ C := by
      rw [← map_one φ, ← map_sub, hC, map_nsmul]
    refine ⟨(φ C) a b, ?_⟩
    have hab := congrArg (fun M : Matrix _ _ ℤ ↦ M a b) hsub
    simpa [nsmul_eq_mul] using hab
  have hφ_one : φ A = φ 1 := by
    rw [map_one]
    exact int_matrix_eq_one_of_pow hk hφ_pow hφ_mod
  exact Subtype.ext (intRestrictMatHom_injective F₀ N hφ_one)

/-- Over any number field `F₀` and rank `N : ℕ`, the principal level-`3` congruence subgroup
`pureCongThree F₀ N` has finite index in `SL_N(𝓞 F₀)` and its intersection
`(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))` has finite index in
`elemSubgroup N (𝓞 F₀)` (`\label{thm:gs-btt-minkowski}`). -/
theorem finiteIndex_pureCongThree (F₀ : Type u) [Field F₀] [NumberField F₀] (N : ℕ) :
    (pureCongThree F₀ N).FiniteIndex ∧
      ((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))).FiniteIndex := by
  let I : Ideal (𝓞 F₀) := Ideal.span {(3 : 𝓞 F₀)}
  have hcard : Nat.card (𝓞 F₀ ⧸ I) = 3 ^ Module.finrank ℚ F₀ := by
    rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton]
    have hcast : (3 : 𝓞 F₀) = algebraMap ℤ (𝓞 F₀) (3 : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank F₀, Int.natAbs_pow]
    rfl
  have hpos : 0 < 3 ^ Module.finrank ℚ F₀ := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have _ : Finite (𝓞 F₀ ⧸ I) := Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')
  let f : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) →*
      Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀ ⧸ I) :=
    Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)
  have _ : Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀ ⧸ I)) := Subtype.finite
  have _ : Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ pureCongThree F₀ N) :=
    Finite.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  have _ : (pureCongThree F₀ N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨inferInstance, inferInstance⟩


/-- Closed ground witness over `PUnit` and `ℚ` exercising `exists_barHomTransfer_index`,
`finiteIndex_pureCongThree`, and `eq_one_of_pow_pureCongThree` (`\label{prop:gs-btt-ground}`). -/
theorem ground_bar_transfer_torsion :
    (∃ tr : BarHomGroup PUnit.{1} →+ BarHomGroup ↥(⊤ : Subgroup PUnit.{1}), tr 0 = 0) ∧
      (pureCongThree ℚ 3).FiniteIndex ∧
      ((pureCongThree ℚ 3).subgroupOf (elemSubgroup 3 (𝓞 ℚ))).FiniteIndex := by
  obtain ⟨tr, _⟩ :=
    exists_barHomTransfer_index PUnit.{1} ⊤ Subgroup.finiteIndex_of_finite_quotient
  exact ⟨⟨tr, map_zero tr⟩, (finiteIndex_pureCongThree ℚ 3).1, (finiteIndex_pureCongThree ℚ 3).2⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion

end
