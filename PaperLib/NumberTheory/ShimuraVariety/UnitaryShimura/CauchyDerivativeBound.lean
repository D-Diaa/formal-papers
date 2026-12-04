/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Polydisc Cauchy–Bergman Radial Envelope and Logarithmic Scaling Bounds

Develops the several-complex-variables Cauchy–Bergman radial Taylor remainder optimization on open
unit polydiscs (Steven G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS
Chelsea Publishing, 2001, Chapters 1–2) underlying the archimedean jet height bounds of Jan Hendrik
Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai Yang (*Modularity of
Generating Series of Divisors on Unitary Shimura Varieties*, *Astérisque* **421**, Société
Mathématique de France, 2020, Theorem B and Theorem 7.2.1):

1. **Single-Variable Cauchy–Bergman Radial Envelope (`radialCauchyFactor`)**: defines
   `radialCauchyFactor K u = (1 + K * u) * (1 - log u)` for derivation weight `K ≥ 0` and open-disc
   squared-complement `u = 1 - r ^ 2 ∈ (0, 1]`, proves the sharp logarithmic lower bound
   `1 + log (1 + K) ≤ radialCauchyFactor K u` (`one_add_log_le_radialCauchyFactor`), characterizes
   attainment of equality if and only if `K = 0 ∧ u = 1` (`radialCauchyFactor_eq_one_add_log_iff`),
   and proves on the interior rational radius `r = 63 / 64` at `K = 63` that omitting the Bergman
   logarithmic weight `bergmanLogWeight r` violates the logarithmic growth bound
   (`unweighted_disc_term_lt_one_add_log`).
2. **Multi-Place CM-Subgroup Polydisc Envelope (`polydiscRadialEnvelope`) and Tensor Scaling**:
   defines `polydiscRadialEnvelope` across `cmInflatedSubgroup ιK`, identifies it with
   `cauchyTaylorRemainder` at unit Taylor jet cutoff `ν = fun _ ↦ 1`, proves the sharp unit-scale
   inequality `(1 + log (1 + K_ord)) / R_ten ≤ cauchyTaylorRemainder`
   (`one_add_log_div_le_cauchyRemainder`), and establishes the tensor-normalized logarithmic
   product bound `cauchyTaylorRemainder_tensor_log_bound`.
3. **Exact Attainment, Cutoff Sharpness, and Ground Realization on `QuadNeg3`**: proves exact
   reciprocal attainment at `(K_ord, ν, rad) = (0, fun _ ↦ 1, fun _ ↦ 0)`, proves that relaxing
   `1 ≤ ν σ` to `0 ≤ ν σ` refutes the bound on every number-field embedding, and evaluates closed
   ground instances on `_root_.UnitaryShimura.QuadNeg3`.

## Main declarations

* `CauchyDerivativeBound.radialCauchyFactor`,
  `CauchyDerivativeBound.one_add_log_le_radialCauchyFactor`,
  `CauchyDerivativeBound.radialCauchyFactor_eq_one_add_log_iff`,
  `CauchyDerivativeBound.one_add_log_div_le_disc_term`,
  `CauchyDerivativeBound.unweighted_disc_term_lt_one_add_log`.
*
  `CauchyDerivativeBound.polydiscRadialEnvelope`,
  `CauchyDerivativeBound.polydiscRadialEnvelope_eq_one`,
  `CauchyDerivativeBound.one_add_log_div_le_radialEnvelope`,
  `CauchyDerivativeBound.one_add_log_div_le_cauchyRemainder`,
  `CauchyDerivativeBound.cauchyTaylorRemainder_tensor_log_bound`.
* `CauchyDerivativeBound.cauchyTaylorRemainder_zero_ord_eq_inv`,
  `CauchyDerivativeBound.not_cauchy_log_bound_of_zero_cutoff`,
  `CauchyDerivativeBound.quadNeg3IdHom`,
  `CauchyDerivativeBound.quadNeg3_polydisc_ground`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Finset NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound

/-! ### 0. Finite Subgroup Sets, Cauchy–Bergman Remainders, and Stirling Norm Functionals -/

/-- Canonical `Finset` enumeration of a subgroup `H` of a finite group `G`. -/
@[expose] noncomputable def subSet.{u} {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : Finset G :=
  let instFT : Fintype G := Fintype.ofFinite G
  @Finset.filter G (· ∈ H) (Classical.decPred _) (@Finset.univ G instFT)

/-- Definitional unfolding of `subSet`. -/
theorem subSet_def.{u} {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    let instFT : Fintype G := Fintype.ofFinite G
    subSet H = @Finset.filter G (· ∈ H) (Classical.decPred _) (@Finset.univ G instFT) :=
  rfl

/-- Membership characterization for `subSet`. -/
theorem mem_subSet.{u} {G : Type u} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    g ∈ subSet H ↔ g ∈ H := by
  simp [subSet]

/-- Identity membership `1 ∈ subSet H`. -/
theorem one_mem_sub.{u} {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    (1 : G) ∈ subSet H :=
  (mem_subSet H 1).mpr H.one_mem

/-- Strict cardinality positivity `0 < (subSet H).card`. -/
theorem subSet_pos.{u} {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    0 < (subSet H).card :=
  Finset.card_pos.mpr ⟨1, one_mem_sub H⟩

/-- Canonical `Finset` enumeration of `cmInflatedSubgroup ιK ≤ (E ≃ₐ[ℚ] E)`. -/
@[expose] noncomputable def cmSet {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) : Finset (E ≃ₐ[ℚ] E) :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)

/-- Definitional unfolding of `cmSet`. -/
theorem cmSet_def {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    cmSet ιK = @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT) :=
  rfl

/-- Membership characterization for `cmSet`. -/
theorem mem_cmSet {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (σ : E ≃ₐ[ℚ] E) :
    σ ∈ cmSet ιK ↔ σ ∈ cmInflatedSubgroup ιK := by
  simp [cmSet]

/-- Identity membership `1 ∈ cmSet ιK`. -/
theorem one_mem_cm {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) : (1 : E ≃ₐ[ℚ] E) ∈ cmSet ιK :=
  (mem_cmSet ιK 1).mpr (cmInflatedSubgroup ιK).one_mem

/-- Strict cardinality positivity `0 < (cmSet ιK).card`. -/
theorem cmSet_pos {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) : 0 < (cmSet ιK).card :=
  Finset.card_pos.mpr ⟨1, one_mem_cm ιK⟩

/-- Lagrange divisibility for `H_sub ≤ cmInflatedSubgroup ιK`. -/
theorem card_cm_mul {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) :
    (subSet H_sub).card ≤ (cmSet ιK).card ∧
      descendedCmDegree ιK H_sub * (subSet H_sub).card = (cmSet ιK).card := by
  have hle : (subSet H_sub).card ≤ (cmSet ιK).card := Finset.card_le_card fun σ hσ ↦
    (mem_cmSet ιK σ).mpr (hH_sub ((mem_subSet H_sub σ).mp hσ))
  have hcard_eq : ∀ S : Subgroup (E ≃ₐ[ℚ] E), Nat.card S = (subSet S).card := fun S ↦ by
    let eS : S ≃ {x // x ∈ subSet S} :=
      { toFun := fun x ↦ ⟨x.1, (mem_subSet S x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨y.1, (mem_subSet S y.1).mp y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_coe]
  let H_in_Φ : Subgroup (cmInflatedSubgroup ιK) := H_sub.subgroupOf (cmInflatedSubgroup ιK)
  have hcard_in : Nat.card H_in_Φ = Nat.card H_sub := Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hH_sub y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H_in_Φ
  rw [hcard_in, hcard_eq H_sub, hcard_eq (cmInflatedSubgroup ιK),
    show subSet (cmInflatedSubgroup ιK) = cmSet ιK from rfl] at hlag
  refine ⟨hle, ?_⟩; rw [descendedCmDegree_def]
  change ((cmSet ιK).card / max 1 (subSet H_sub).card) * (subSet H_sub).card = (cmSet ιK).card
  rw [max_eq_right (subSet_pos H_sub)]; exact Nat.div_mul_cancel ⟨_, hlag.trans (mul_comm _ _)⟩

/-- Reflex half-cardinality `2 * (cmSet ιK).card = Nat.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E`. -/
theorem two_card_cm.{u} {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E]
    (hneg : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E) :
    2 * (cmSet ιK).card = Nat.card (E ≃ₐ[ℚ] E) ∧
      2 * (cmSet ιK).card = Module.finrank ℚ E := by
  have hbot : (⊥ : Subgroup (E ≃ₐ[ℚ] E)) ≤ cmInflatedSubgroup ιK := bot_le
  have hq := two_mul_cmSubgroupQuotientDegree_eq_card_quotient hneg ιK ⊥ hbot
  have hbot_eq : subSet (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = {1} := by
    ext σ; rw [mem_subSet, Finset.mem_singleton, Subgroup.mem_bot]
  have hd_eq : descendedCmDegree ιK ⊥ = (cmSet ιK).card := by
    have hm := (card_cm_mul ιK hbot).2; rwa [hbot_eq, Finset.card_singleton, mul_one] at hm
  change 2 * descendedCmDegree ιK ⊥ = Nat.card ((E ≃ₐ[ℚ] E) ⧸ ⊥) at hq; rw [hd_eq] at hq
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup (E ≃ₐ[ℚ] E))
  rw [show Nat.card (⊥ : Subgroup (E ≃ₐ[ℚ] E)) = 1 by simp, mul_one] at hlag
  exact ⟨hq.trans hlag.symm, (hq.trans hlag.symm).trans (IsGalois.card_aut_eq_finrank ℚ E)⟩

/-- **Unit-Polydisc Cauchy–Bergman Taylor Remainder** for tensor power `R_ten : ℕ`, derivation order
`K_ord : ℕ`, Taylor jet cutoffs `ν : (E ≃ₐ[ℚ] E) → ℕ`, and open-polydisc radii `rad`. -/
@[expose] noncomputable def cauchyTaylorRemainder {K E : Type*} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) : ℝ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
    (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogWeight (rad σ)

/-- Definitional unfolding of `cauchyTaylorRemainder`. -/
theorem cauchyTaylorRemainder_def {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    cauchyTaylorRemainder ιK R_ten K_ord ν rad =
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
        (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad σ) :=
  rfl

/-- **Unit-Polydisc Bergman Curvature Scale** combining `cauchyTaylorRemainder` with the
Bergman `L²`-to-jet norm scale `(K_ord / R_ten) / √(1 - log(1 - (rad σ)²))`. -/
@[expose] noncomputable def bergmanCurvatureScale {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) : ℝ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  cauchyTaylorRemainder ιK R_ten K_ord ν rad +
    (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ))

/-- Definitional unfolding of `bergmanCurvatureScale`. -/
theorem bergmanCurvatureScale_def {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    bergmanCurvatureScale ιK R_ten K_ord ν rad =
      cauchyTaylorRemainder ιK R_ten K_ord ν rad +
        (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
          ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ)) :=
  rfl

/-- Inverse-rank lower bound `(R_ten : ℝ)⁻¹ ≤ cauchyTaylorRemainder`. -/
theorem inv_le_cauchy {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (R_ten : ℝ)⁻¹ ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  rw [show cauchyTaylorRemainder ιK R_ten K_ord ν rad = ((cmSet ιK).card : ℝ)⁻¹ *
      ∑ σ ∈ cmSet ιK,
        ((ν σ : ℝ) / (R_ten : ℝ) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad σ) by rw [cauchyTaylorRemainder_def]; rfl]
  have hsum_ge : ∑ _σ ∈ cmSet ιK, (R_ten : ℝ)⁻¹ ≤
      ∑ σ ∈ cmSet ιK,
        ((ν σ : ℝ) / (R_ten : ℝ) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad σ) := by
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hmem : σ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK σ).mp hσ
    obtain ⟨hr0, hr1⟩ := hrad σ hmem
    have hbw : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 hr1
    have hν_div : (R_ten : ℝ)⁻¹ ≤ (ν σ : ℝ) / (R_ten : ℝ) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (hν_pos σ hmem)) hR_pos.le
    have htail_nn : 0 ≤ (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) :=
      mul_nonneg (by nlinarith) (by positivity)
    exact (mul_one (R_ten : ℝ)⁻¹).symm.trans_le
      (mul_le_mul (by linarith) hbw zero_le_one (by linarith [inv_nonneg.mpr hR_pos.le]))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  exact (inv_mul_cancel_left₀ hcard_pos.ne' (R_ten : ℝ)⁻¹).symm.trans_le
    (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le))

/-- Main archimedean Chowla–Selberg jet norm functional prior to Stirling replacement. -/
@[expose] noncomputable def normMain.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
      (K_ord : ℝ) * chowlaSelbergLogPeriod D hD -
      (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK,
          Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))))) /
    (R_ten : ℝ)

/-- Definitional unfolding of `normMain`. -/
theorem normMain_def.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    normMain D hD ιK R_ten K_ord ν =
      (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
          (K_ord : ℝ) * chowlaSelbergLogPeriod D hD -
          (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK,
              Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))))) /
        (R_ten : ℝ) :=
  rfl

/-- **Transcendental Chowla–Selberg Cancellation in `normMain`**. -/
theorem normMain_cancel.{u} {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    normMain D hD ιK R_ten K_ord ν =
      (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
          (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) -
          (K_ord : ℝ) * Real.eulerMascheroniConstant +
          (K_ord : ℝ) * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) /
        (R_ten : ℝ) := by
  intro _instNZ
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hsum_eq :
      ∑ σ ∈ cmSet ιK,
          (Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) +
            chowlaSelbergLogPeriod D hD) =
        ∑ σ ∈ cmSet ιK,
          (Real.log ((ν σ : ℝ) / (R_ten : ℝ)) + Real.eulerMascheroniConstant -
            (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hw_pos : 0 < (ν σ : ℝ) / (R_ten : ℝ) :=
      div_pos (Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))) hR_pos
    exact chowlaSelberg_siegel_log_cancel D hD hw_pos
  have hsum_lhs :
      ∑ σ ∈ cmSet ιK,
          (Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) +
            chowlaSelbergLogPeriod D hD) =
        (∑ σ ∈ cmSet ιK,
          Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) +
          ((cmSet ιK).card : ℝ) * chowlaSelbergLogPeriod D hD := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsum_rhs :
      ∑ σ ∈ cmSet ιK,
          (Real.log ((ν σ : ℝ) / (R_ten : ℝ)) + Real.eulerMascheroniConstant -
            (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) =
        (∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) +
          ((cmSet ιK).card : ℝ) * (Real.eulerMascheroniConstant -
            (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) := by
    have hsplit : ∀ σ : E ≃ₐ[ℚ] E,
        Real.log ((ν σ : ℝ) / (R_ten : ℝ)) + Real.eulerMascheroniConstant -
            (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re =
          Real.log ((ν σ : ℝ) / (R_ten : ℝ)) +
            (Real.eulerMascheroniConstant -
              (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) := fun _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_lhs, hsum_rhs] at hsum_eq
  have havg_eq :
      chowlaSelbergLogPeriod D hD +
          ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) =
        ((cmSet ιK).card : ℝ)⁻¹ * (∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) +
          Real.eulerMascheroniConstant -
          (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
    have hm := congrArg (((cmSet ιK).card : ℝ)⁻¹ * ·) hsum_eq
    simp only [mul_add, inv_mul_cancel_left₀ hcard_pos.ne'] at hm
    linarith
  rw [normMain_def, show Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
        (K_ord : ℝ) * chowlaSelbergLogPeriod D hD -
        (K_ord : ℝ) * (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) =
      Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log (R_ten : ℝ) -
        (K_ord : ℝ) * (chowlaSelbergLogPeriod D hD +
          ((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) by ring,
    havg_eq]
  ring

/-- Continuous Stirling–Chowla–Selberg archimedean jet norm functional. -/
@[expose] noncomputable def stirlingNormFunctional.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
  A * Real.log A - A -
    A * (((cmSet ιK).card : ℝ)⁻¹ * ∑ σ ∈ cmSet ιK, Real.log ((ν σ : ℝ) / (R_ten : ℝ))) -
    A * Real.eulerMascheroniConstant +
    A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re

/-- Archimedean Colmez–Kronecker–Landau scale factor parameterized by archimedean period height
`archHeight : ℝ`. -/
@[expose] noncomputable def archColmezQuadScale.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (archHeight : ℝ) (N_lvl : ℕ) : ℝ :=
  |archHeight| +
    ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
      (quadLogDerivScale N_lvl +
        (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 +
        Real.log ((NumberField.discr E).natAbs : ℝ) / (Module.finrank ℚ E : ℝ))

/-! ### 1. Single-Variable Cauchy–Bergman Radial Envelope on the Open Unit Disc -/

/-- Single-variable Cauchy–Bergman radial Taylor remainder factor `(1 + K * u) * (1 - log u)` for
derivation weight `K : ℝ` and squared radial boundary distance `u = 1 - r ^ 2`. -/
@[expose] noncomputable def radialCauchyFactor (K u : ℝ) : ℝ :=
  (1 + K * u) * (1 - Real.log u)

/-- Definitional unfolding of `radialCauchyFactor`. -/
theorem radialCauchyFactor_def (K u : ℝ) :
    radialCauchyFactor K u = (1 + K * u) * (1 - Real.log u) := by
  rfl

/-- Evaluation at zero derivation weight `K = 0`: `radialCauchyFactor 0 u = 1 - log u`. -/
@[scoped simp]
theorem radialCauchyFactor_zero_left (u : ℝ) :
    radialCauchyFactor 0 u = 1 - Real.log u := by
  rw [radialCauchyFactor_def]
  ring

/-- Evaluation at full radial complement `u = 1`: `radialCauchyFactor K 1 = 1 + K`. -/
@[scoped simp]
theorem radialCauchyFactor_one_right (K : ℝ) :
    radialCauchyFactor K 1 = 1 + K := by
  rw [radialCauchyFactor_def, Real.log_one]
  ring

/-- Identification of `radialCauchyFactor K (1 - r ^ 2)` with `(1 + K * (1 - r ^ 2))` times
`bergmanLogWeight r`. -/
theorem radialCauchyFactor_one_sub_sq (K r : ℝ) :
    radialCauchyFactor K (1 - r ^ 2) = (1 + K * (1 - r ^ 2)) * bergmanLogWeight r := by
  rw [radialCauchyFactor_def, bergmanLogWeight_def]

/-- Positivity lower bound `1 ≤ radialCauchyFactor K u` for `0 ≤ K` and `u ∈ (0, 1]`. -/
theorem one_le_radialCauchyFactor {K u : ℝ} (hK : 0 ≤ K) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ radialCauchyFactor K u := by
  rw [radialCauchyFactor_def]
  have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hKu_nn : 0 ≤ K * u := mul_nonneg hK hu0.le
  nlinarith

/-- **Sharp Single-Variable Cauchy–Bergman Logarithmic Bound**: for every `0 ≤ K` and `u ∈ (0, 1]`,
`1 + log (1 + K) ≤ radialCauchyFactor K u`. -/
theorem one_add_log_le_radialCauchyFactor {K u : ℝ} (hK : 0 ≤ K) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + Real.log (1 + K) ≤ radialCauchyFactor K u := by
  rw [radialCauchyFactor_def]
  have h1K_pos : 0 < 1 + K := by linarith
  have h1Ku_pos : 0 < 1 + K * u := by nlinarith
  have hquot_ge : 1 + K ≤ (1 + K * u) / u := by
    rw [le_div_iff₀ hu0]
    nlinarith
  have hlog_quot : Real.log (1 + K) ≤ Real.log (1 + K * u) - Real.log u := by
    have hle := Real.log_le_log h1K_pos hquot_ge
    rwa [Real.log_div h1Ku_pos.ne' hu0.ne'] at hle
  have hlog_lin : Real.log (1 + K * u) ≤ K * u := by
    linarith [Real.log_le_sub_one_of_pos h1Ku_pos]
  have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hprod_nn : 0 ≤ (K * u) * (-Real.log u) :=
    mul_nonneg (mul_nonneg hK hu0.le) (by linarith)
  nlinarith

/-- **Exact Attainment Characterization**: for `0 ≤ K` and `u ∈ (0, 1]`, the inequality
`1 + log (1 + K) ≤ radialCauchyFactor K u` is an equality if and only if `K = 0 ∧ u = 1`. -/
theorem radialCauchyFactor_eq_one_add_log_iff {K u : ℝ} (hK : 0 ≤ K) (hu0 : 0 < u)
    (hu1 : u ≤ 1) :
    radialCauchyFactor K u = 1 + Real.log (1 + K) ↔ K = 0 ∧ u = 1 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hu_eq1 : u = 1 := by
      by_contra hne_u
      have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hne_u
      have h1K_pos : 0 < 1 + K := by linarith
      have h1Ku_pos : 0 < 1 + K * u := by nlinarith
      have hquot_lt : 1 + K < (1 + K * u) / u := by
        rw [lt_div_iff₀ hu0]
        linarith
      have hlog_lt : Real.log (1 + K) < Real.log (1 + K * u) - Real.log u := by
        have hlt := Real.log_lt_log h1K_pos hquot_lt
        rwa [Real.log_div h1Ku_pos.ne' hu0.ne'] at hlt
      have hlog_lin : Real.log (1 + K * u) ≤ K * u := by
        linarith [Real.log_le_sub_one_of_pos h1Ku_pos]
      have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
      have hprod_nn : 0 ≤ (K * u) * (-Real.log u) :=
        mul_nonneg (mul_nonneg hK hu0.le) (by linarith)
      rw [radialCauchyFactor_def] at heq
      nlinarith
    subst hu_eq1
    rw [radialCauchyFactor_one_right] at heq
    have hK_eq0 : K = 0 := by
      by_contra hne_K
      have h1K_pos : 0 < 1 + K := by linarith
      have h1K_ne1 : 1 + K ≠ 1 := fun h1 ↦ hne_K (by linarith)
      have hstrict := Real.log_lt_sub_one_of_pos h1K_pos h1K_ne1
      linarith
    exact ⟨hK_eq0, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [radialCauchyFactor_one_right]
    norm_num

/-- **Pointwise Open-Disc Cauchy–Bergman Lower Bound**: for `0 < R`, `0 ≤ K`, `1 ≤ w`, and open-disc
radius `r ∈ [0, 1)`, `(1 + log (1 + K)) / R ≤ (w / R + (1 - r ^ 2) * (K / R)) * bergmanLogWeight r`.
-/
theorem one_add_log_div_le_disc_term {R K w r : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hw : 1 ≤ w)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 + Real.log (1 + K)) / R ≤ (w / R + (1 - r ^ 2) * (K / R)) * bergmanLogWeight r := by
  have hu_fac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hu0 : 0 < 1 - r ^ 2 :=
    hu_fac ▸ mul_pos (by linarith [hr1]) (by linarith [hr0])
  have hu1 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hbw_nn : 0 ≤ bergmanLogWeight r := by
    linarith [one_le_bergmanLogWeight hr0 hr1]
  have hrad_ge : 1 + Real.log (1 + K) ≤ radialCauchyFactor K (1 - r ^ 2) :=
    one_add_log_le_radialCauchyFactor hK hu0 hu1
  have hdiv_ge : (1 + Real.log (1 + K)) / R ≤ radialCauchyFactor K (1 - r ^ 2) / R :=
    div_le_div_of_nonneg_right hrad_ge hR.le
  have hlin_ge : (1 + K * (1 - r ^ 2)) / R ≤ w / R + (1 - r ^ 2) * (K / R) := by
    have heq : (1 + K * (1 - r ^ 2)) / R = 1 / R + (1 - r ^ 2) * (K / R) := by
      field_simp [hR.ne']
    rw [heq]
    have hw_div : 1 / R ≤ w / R := div_le_div_of_nonneg_right hw hR.le
    linarith
  have hmul_ge : radialCauchyFactor K (1 - r ^ 2) / R ≤
      (w / R + (1 - r ^ 2) * (K / R)) * bergmanLogWeight r := by
    rw [radialCauchyFactor_one_sub_sq, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hlin_ge hbw_nn
  exact le_trans hdiv_ge hmul_ge

/-- **Indispensability of `bergmanLogWeight` on the Open Unit Disc**: at derivation weight `K = 63`
and interior rational radius `r = 63 / 64 ∈ [0, 1)`, the unweighted linear Cauchy factor
`1 + 63 * (1 - (63 / 64) ^ 2)` is strictly smaller than `1 + log (1 + 63)`. -/
theorem unweighted_disc_term_lt_one_add_log :
    (1 + 63 * (1 - (63 / 64 : ℝ) ^ 2) : ℝ) < 1 + Real.log (1 + 63) := by
  have hlog_half : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at hlog_half
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  have hlog64 : Real.log (1 + 63 : ℝ) = 6 * Real.log 2 := by
    rw [show (1 + 63 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hlin : (1 + 63 * (1 - (63 / 64 : ℝ) ^ 2) : ℝ) < 4 := by norm_num
  rw [hlog64]
  linarith

/-! ### 2. Multi-Place CM-Subgroup Polydisc Envelope and Tensor Scaling Inequality -/

private theorem card_cm_filter_pos.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    0 < (Φ.card : ℝ) := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have h1_mem : (1 : E ≃ₐ[ℚ] E) ∈ Φ := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨@Finset.mem_univ _ instFT 1, (cmInflatedSubgroup ιK).one_mem⟩
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)

/-- **Multi-Place Polydisc Cauchy–Bergman Radial Envelope** averaged across `cmInflatedSubgroup ιK`
at tensor power `R_ten : ℕ`, derivation order `K_ord : ℕ`, and open-polydisc radii `rad`. -/
@[expose] noncomputable def polydiscRadialEnvelope.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) : ℝ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
    radialCauchyFactor (K_ord : ℝ) (1 - (rad σ) ^ 2) / (R_ten : ℝ)

/-- Definitional unfolding of `polydiscRadialEnvelope`. -/
theorem polydiscRadialEnvelope_def.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    polydiscRadialEnvelope ιK R_ten K_ord rad =
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
        radialCauchyFactor (K_ord : ℝ) (1 - (rad σ) ^ 2) / (R_ten : ℝ) := by
  rfl

/-- Exact identification of `polydiscRadialEnvelope` with `cauchyTaylorRemainder` at the unit
Taylor jet cutoff profile `ν = fun _ ↦ 1`. -/
theorem polydiscRadialEnvelope_eq_one.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    polydiscRadialEnvelope ιK R_ten K_ord rad =
      cauchyTaylorRemainder ιK R_ten K_ord (fun _ ↦ 1) rad := by
  rw [polydiscRadialEnvelope_def, cauchyTaylorRemainder_def]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [radialCauchyFactor_one_sub_sq, Nat.cast_one]
  simp only [div_eq_mul_inv]
  ring

/-- Origin-radius evaluation
`polydiscRadialEnvelope ιK R_ten K_ord (fun _ ↦ 0) = (1 + K_ord) / R_ten`. -/
theorem polydiscRadialEnvelope_zero_rad.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten K_ord : ℕ) :
    polydiscRadialEnvelope ιK R_ten K_ord (fun _ ↦ 0) =
      (1 + (K_ord : ℝ)) / (R_ten : ℝ) := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have hcard_pos : 0 < (Φ.card : ℝ) := card_cm_filter_pos ιK
  rw [polydiscRadialEnvelope_def]
  change (Φ.card : ℝ)⁻¹ * ∑ _σ ∈ Φ,
      radialCauchyFactor (K_ord : ℝ) (1 - (0 : ℝ) ^ 2) / (R_ten : ℝ) =
    (1 + (K_ord : ℝ)) / (R_ten : ℝ)
  rw [show (1 - (0 : ℝ) ^ 2) = 1 by ring, radialCauchyFactor_one_right, Finset.sum_const,
    nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Monotonicity comparison `polydiscRadialEnvelope ≤ cauchyTaylorRemainder` whenever `1 ≤ ν σ`
and `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`. -/
theorem polydiscRadialEnvelope_le_cauchy.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ}
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    polydiscRadialEnvelope ιK R_ten K_ord rad ≤
      cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
  rw [polydiscRadialEnvelope_eq_one, cauchyTaylorRemainder_def,
    cauchyTaylorRemainder_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ hσ ↦ ?_) (by positivity)
  have hmem : σ ∈ cmInflatedSubgroup ιK :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
  obtain ⟨hr0, hr1⟩ := hrad σ hmem
  have hbw_nn : 0 ≤ bergmanLogWeight (rad σ) := by
    linarith [one_le_bergmanLogWeight hr0 hr1]
  have hν1 : (1 : ℝ) ≤ (ν σ : ℝ) := Nat.one_le_cast.mpr (hν_pos σ hmem)
  have hdiv : ((1 : ℕ) : ℝ) / (R_ten : ℝ) ≤ (ν σ : ℝ) / (R_ten : ℝ) := by
    rw [Nat.cast_one]
    exact div_le_div_of_nonneg_right hν1 (Nat.cast_nonneg R_ten)
  exact mul_le_mul_of_nonneg_right (by linarith) hbw_nn

/-- Lower bound `(1 + log (1 + K_ord)) / R_ten ≤ polydiscRadialEnvelope` across open-polydisc radii
`rad σ ∈ [0, 1)` for `1 ≤ R_ten`. -/
theorem one_add_log_div_le_radialEnvelope.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      polydiscRadialEnvelope ιK R_ten K_ord rad := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have hcard_pos : 0 < (Φ.card : ℝ) := card_cm_filter_pos ιK
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  rw [polydiscRadialEnvelope_def]
  change (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
    (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      radialCauchyFactor (K_ord : ℝ) (1 - (rad σ) ^ 2) / (R_ten : ℝ)
  have hpt : ∀ σ ∈ Φ,
      (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
        radialCauchyFactor (K_ord : ℝ) (1 - (rad σ) ^ 2) / (R_ten : ℝ) := fun σ hσ ↦ by
    have hmem : σ ∈ cmInflatedSubgroup ιK :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
    obtain ⟨hr0, hr1⟩ := hrad σ hmem
    have hu_fac : 1 - (rad σ) ^ 2 = (1 - rad σ) * (1 + rad σ) := by ring
    have hu0 : 0 < 1 - (rad σ) ^ 2 :=
      hu_fac ▸ mul_pos (by linarith [hr1]) (by linarith [hr0])
    have hu1 : 1 - (rad σ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (rad σ)]
    exact div_le_div_of_nonneg_right
      (one_add_log_le_radialCauchyFactor (Nat.cast_nonneg K_ord) hu0 hu1) hR_pos.le
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
  rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul

/-- **Sharp Unit-Constant Polydisc Cauchy–Bergman Logarithmic Bound**: for `1 ≤ R_ten`, `1 ≤ ν σ`,
and `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`,
`(1 + log (1 + K_ord)) / R_ten ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad`. -/
theorem one_add_log_div_le_cauchyRemainder.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
  exact le_trans (one_add_log_div_le_radialEnvelope ιK hR hrad)
    (polydiscRadialEnvelope_le_cauchy ιK hν_pos hrad)

/-- **Unit-Polydisc Cauchy–Bergman Tensor Logarithmic Scaling Inequality (`main_theorem`)**: for
every rational algebra embedding `ιK : K →ₐ[ℚ] E` into a number field `E`, integer tensor power
`1 ≤ R_ten`, derivation order `K_ord : ℕ`, positive jet cutoff profile `1 ≤ ν σ` on
`cmInflatedSubgroup ιK`, and open-polydisc radii `rad σ ∈ [0, 1)` on `cmInflatedSubgroup ιK`,
`(1 + log (1 + K_ord)) / R_ten ≤ 4 * cauchyTaylorRemainder * (1 + log (1 + K_ord / R_ten))`. -/
theorem cauchyTaylorRemainder_tensor_log_bound.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) := by
  have hsharp := one_add_log_div_le_cauchyRemainder ιK (K_ord := K_ord) hR hν_pos hrad
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hlogK_nn : 0 ≤ Real.log (1 + (K_ord : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K_ord])
  have hlhs_pos : 0 < (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) :=
    div_pos (by linarith) hR_pos
  have hrem_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    le_trans hlhs_pos.le hsharp
  have hratio_nn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := div_nonneg (Nat.cast_nonneg _) hR_pos.le
  have hlog_ratio_nn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hscale_ge1 : 1 ≤ 1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by linarith
  have hprod : cauchyTaylorRemainder ιK R_ten K_ord ν rad ≤
      cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) :=
    le_mul_of_one_le_right hrem_nn hscale_ge1
  have hprod_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad *
      (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) :=
    mul_nonneg hrem_nn (by linarith)
  linarith

/-! ### 3. Exact Reciprocal Attainment, Cutoff Sharpness, and `QuadNeg3` Ground Realization -/

/-- Exact attainment `cauchyTaylorRemainder ιK R_ten 0 (fun _ ↦ 1) (fun _ ↦ 0) = (R_ten : ℝ)⁻¹`,
matching `(1 + log (1 + 0)) / R_ten` with constant `1` on every number-field embedding `ιK`. -/
theorem cauchyTaylorRemainder_zero_ord_eq_inv.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (R_ten : ℕ) :
    cauchyTaylorRemainder ιK R_ten 0 (fun _ ↦ 1) (fun _ ↦ 0) = (R_ten : ℝ)⁻¹ := by
  rw [← polydiscRadialEnvelope_eq_one, polydiscRadialEnvelope_zero_rad,
    Nat.cast_zero, add_zero, one_div]

/-- **Necessity of Positive Jet Cutoffs (`1 ≤ ν σ`)**: at the degenerate zero cutoff profile
`ν = fun _ ↦ 0` (`K_ord = 0`, `rad = fun _ ↦ 0`), `cauchyTaylorRemainder` vanishes and the scaling
inequality of `cauchyTaylorRemainder_tensor_log_bound` fails for every `1 ≤ R_ten`. -/
theorem not_cauchy_log_bound_of_zero_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten : ℕ} (hR : 1 ≤ R_ten) :
    ¬ ((1 + Real.log (1 + (0 : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten 0 (fun _ ↦ 0) (fun _ ↦ 0) *
        (1 + Real.log (1 + (0 : ℝ) / (R_ten : ℝ)))) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hrem_zero : cauchyTaylorRemainder ιK R_ten 0 (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    rw [cauchyTaylorRemainder_def]
    simp
  rw [hrem_zero, mul_zero, zero_mul, add_zero, Real.log_one, add_zero]
  exact not_le_of_gt (div_pos zero_lt_one hR_pos)

/-- Canonical `ℚ`-algebra identity embedding on the imaginary quadratic field
`_root_.UnitaryShimura.QuadNeg3 = ℚ(√-3)`. -/
@[expose] noncomputable def quadNeg3IdHom : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ]
    _root_.UnitaryShimura.QuadNeg3 :=
  AlgHom.id ℚ _root_.UnitaryShimura.QuadNeg3

/-- **Closed `0`-Binder Ground Realization on `_root_.UnitaryShimura.QuadNeg3`**: evaluates
`polydiscRadialEnvelope quadNeg3IdHom 2 3 (fun _ ↦ 0) = 2` and verifies
  `cauchyTaylorRemainder_tensor_log_bound` at
nontrivial parameters `(R_ten, K_ord, ν, rad) = (2, 63, fun _ ↦ 2, fun _ ↦ 63 / 64)`. -/
theorem quadNeg3_polydisc_ground :
    polydiscRadialEnvelope quadNeg3IdHom 2 3 (fun _ ↦ 0) = 2 ∧
      (1 + Real.log (1 + (63 : ℝ))) / (2 : ℝ) ≤
        4 * cauchyTaylorRemainder quadNeg3IdHom 2 63 (fun _ ↦ 2) (fun _ ↦ 63 / 64) *
          (1 + Real.log (1 + (63 : ℝ) / (2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rw [polydiscRadialEnvelope_zero_rad]
    norm_num
  · exact cauchyTaylorRemainder_tensor_log_bound quadNeg3IdHom (R_ten := 2) (K_ord :=
    63) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
