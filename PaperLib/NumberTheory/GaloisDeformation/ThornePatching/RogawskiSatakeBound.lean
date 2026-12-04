/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Automorphic.ConjugateDualBc3
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.DominantSatakeBasis
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SatakeBaseChange
public import PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rogawski Arthur-Packet Classification, Satake Trichotomy, and CAP Exclusion for $U(3)$

This module formalizes the local and global arithmetic core of Jonathan Rogawski's classification
of Arthur packets for quasi-split $U(2, 1)$ and definite $U(3)$ over a CM quadratic extension
$E / \mathbb{Q}$, building on `ConjugateDualBc3`, `SatakeBaseChange`, `DominantSatakeBasis`, and
`EndoCongruenceU3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Local unramified Satake trichotomy**: `RogawskiPacketType` (generic `(3)`, tempered and
   non-tempered endoscopic `(2, 1)`, trivial CAP `(1, 1, 1)`), spectral-radius/minimum-norm/
   central-character invariants, $S_3$-Weyl invariance, contragredient duality, Frobenius-weight
   purity, and pairwise disjointness for all $q > 1$.
2. **Spherical Hecke bounds and inert Cartier–Macdonald separation**: tempered Ramanujan bounds,
   trace separation gaps for trivial CAP ($q > 1$) and endoscopic CAP ($q \ge 14$), all-$q$
   `satakePoly3` separation, and inert-place base-change classification on `satakeBaseChangeDiag 3`
   and `u3SphericalHeckePoly`.
3. **Regular-weight CAP exclusion**: exact $U(3)$ Weyl dimension `weylDim3`, Harish-Chandra
   infinitesimal character `hcParam3` bridged to `hodgeTateShift3`, characterization of CAP
   compatibility via parallel vs. non-strictly-regular weights, and regular-weight CAP exclusion.
4. **Determinant sign-flip separation and Rogawski multiplicity parity**: `detTwistSatake3`,
   `signFlipSatake3`, `endoBlockSignFlip`, unitary twist stability, local cubic-trace endoscopic
   splitting, and subset-parity multiplicity separation across definite $U(3)$ and Picard $U(2, 1)$.
5. **Sharpness theorems**: explicit tightness of $q > 1$, $q \ge 14$, $q_v > 2$, strict weight
   regularity, and non-parallel weights.

## References

* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Ann. of Math. Stud. **123**, Princeton Univ. Press, 1990, Chaps. 11–14 (§§12.2–12.3, §13.1,
  Thm. 13.3.6, §14.6).
* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $U(3)$ et conjectures de
  Bloch–Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662, §§1–2.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic
  Groups*, AMS Colloq. Publ. **61**, 2013.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound

open Matrix Polynomial
open NumberTheory.Automorphic.ConjugateDualBc3
open UnramifiedUnitarySatake.LanglandsDualTransfer
open UnramifiedUnitarySatake.SatakeBaseChange
open UnramifiedUnitarySatake.DominantSatakeBasis
open PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem perm_fin3_mem_values {α : Type*} (f : Fin 3 → α) (σ : Equiv.Perm (Fin 3))
    (i : Fin 3) : f i = f (σ 0) ∨ f i = f (σ 1) ∨ f i = f (σ 2) := by
  rcases fin3_cases (σ.symm i) with h | h | h
  · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
  · exact Or.inr (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
  · exact Or.inr (Or.inr (by rw [← h, Equiv.apply_symm_apply]))

private theorem le_max3 (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ max (f 0) (max (f 1) (f 2)) := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private theorem max3_perm {f : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3)) :
    max (f (σ 0)) (max (f (σ 1)) (f (σ 2))) = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (max_le (le_max3 f (σ 0)) (max_le (le_max3 f (σ 1)) (le_max3 f (σ 2)))) ?_
  have h := fun i : Fin 3 ↦ le_max3 (f ∘ σ) (σ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact max_le (h 0) (max_le (h 1) (h 2))

private theorem min3_perm {f : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3)) :
    min (f (σ 0)) (min (f (σ 1)) (f (σ 2))) = min (f 0) (min (f 1) (f 2)) := by
  have hneg := max3_perm (f := fun i ↦ -f i) σ
  have h1 : ∀ a b c : ℝ, max (-a) (max (-b) (-c)) = -min a (min b c) := fun a b c ↦ by
    simp only [max_def, min_def]; split_ifs <;> linarith
  rw [h1, h1] at hneg
  exact neg_inj.mp hneg

private theorem one_lt_sqrt_lt_self {q : ℝ} (hq : 1 < q) : 1 < Real.sqrt q ∧ Real.sqrt q < q := by
  have hsq : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  exact ⟨hsq, by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ q)]⟩

private theorem perm_fin3_mid_and_pair {σ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 ≠ 1) (h2 : σ 2 ≠ 1) :
    σ 1 = 1 ∧ ((σ 0 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 0)) := by
  have hσ1 : σ 1 = 1 := by
    rcases fin3_cases (σ.symm 1) with h | h | h
    · exact absurd (by simpa [h] using Equiv.apply_symm_apply σ 1) h0
    · simpa [h] using Equiv.apply_symm_apply σ 1
    · exact absurd (by simpa [h] using Equiv.apply_symm_apply σ 1) h2
  refine ⟨hσ1, ?_⟩
  rcases fin3_cases (σ 0) with hs0 | hs0 | hs0 <;> rcases fin3_cases (σ 2) with hs2 | hs2 | hs2 <;>
    (first
      | exact Or.inl ⟨hs0, hs2⟩
      | exact Or.inr ⟨hs0, hs2⟩
      | exact absurd hs0 h0
      | exact absurd hs2 h2
      | exact absurd (σ.injective (hs0.trans hs2.symm)) (by decide))

private theorem norm_heckeElem3_ladder {t r : ℝ} (ht : 0 < t) {α : Fin 3 → ℂˣ}
    {σ : Equiv.Perm (Fin 3)} {γ δ : ℂˣ} (hγ : ‖(γ : ℂ)‖ = r) (hδ : ‖(δ : ℂ)‖ = r)
    (h0 : (α (σ 0) : ℂ) = (t : ℂ) * (γ : ℂ)) (h1 : (α (σ 1) : ℂ) = (δ : ℂ))
    (h2 : (α (σ 2) : ℂ) = (t⁻¹ : ℂ) * (γ : ℂ)) :
    ‖(heckeElem3 α : ℂ)‖ = r ^ 3 := by
  rw [← heckeElem3_comp_perm α σ, heckeElem3_eq_prod, Fin.prod_univ_three, Units.val_mul,
    Units.val_mul]
  change ‖(α (σ 0) : ℂ) * (α (σ 1) : ℂ) * (α (σ 2) : ℂ)‖ = r ^ 3
  rw [h0, h1, h2, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ht.le, hγ, hδ]
  calc
    t * r * r * (t⁻¹ * r) = (t * t⁻¹) * r ^ 3 := by ring
    _ = r ^ 3 := by rw [mul_inv_cancel₀ ht.ne', one_mul]

private theorem satakePoly3_pair_factor {t : ℝ} (ht : 0 < t) (γ : ℂ) :
    (1 - C ((t : ℂ) * γ) * X) * (1 - C ((t⁻¹ : ℂ) * γ) * X) =
      1 - C (((t + t⁻¹ : ℝ) : ℂ) * γ) * X + C (γ ^ 2) * X ^ 2 := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hprod : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ht_ne
  have hmul : C ((t : ℂ) * γ) * C ((t⁻¹ : ℂ) * γ) = C (γ ^ 2) := by
    rw [← map_mul]; congr 1
    calc
      (t : ℂ) * γ * ((t : ℂ)⁻¹ * γ) = ((t : ℂ) * (t : ℂ)⁻¹) * γ ^ 2 := by ring
      _ = γ ^ 2 := by rw [hprod, one_mul]
  have hadd : C ((t : ℂ) * γ) + C ((t⁻¹ : ℂ) * γ) = C (((t + t⁻¹ : ℝ) : ℂ) * γ) := by
    rw [← map_add, Complex.ofReal_add, Complex.ofReal_inv]; congr 1; ring
  linear_combination -X * hadd + X ^ 2 * hmul

private theorem rogawskiMultiplicity_eq_of_prod_eq {r : ℕ} (εGlob : ℤˣ) (ε₁ ε₂ : Fin r → ℤˣ)
    (hprod : (∏ k : Fin r, ε₁ k) = ∏ k : Fin r, ε₂ k) :
    rogawskiMultiplicity εGlob ε₁ = rogawskiMultiplicity εGlob ε₂ := by
  have hiff : rogawskiMultiplicity εGlob ε₁ = 1 ↔ rogawskiMultiplicity εGlob ε₂ = 1 := by
    rw [rogawskiMultiplicity_eq_one_iff, rogawskiMultiplicity_eq_one_iff, hprod]
  have hle1 := rogawskiMultiplicity_le_one εGlob ε₁
  have hle2 := rogawskiMultiplicity_le_one εGlob ε₂
  by_cases h1 : rogawskiMultiplicity εGlob ε₁ = 1
  · rw [h1, hiff.mp h1]
  · have h2 : rogawskiMultiplicity εGlob ε₂ ≠ 1 := fun h ↦ h1 (hiff.mpr h)
    omega

private theorem rogawskiMultiplicity_add_eq_one_of_prod_neg {r : ℕ} (εGlob : ℤˣ)
    (ε₁ ε₂ : Fin r → ℤˣ) (hprod : (∏ k : Fin r, ε₂ k) = -(∏ k : Fin r, ε₁ k)) :
    rogawskiMultiplicity εGlob ε₁ + rogawskiMultiplicity εGlob ε₂ = 1 := by
  have hne : εGlob ≠ -εGlob := fun h ↦ by
    have hv := congrArg Units.val h
    rcases Int.units_eq_one_or εGlob with rfl | rfl <;> simp at hv
  have hcases : (∏ k : Fin r, ε₁ k) = εGlob ∨ (∏ k : Fin r, ε₁ k) = -εGlob := by
    rcases Int.units_eq_one_or (∏ k : Fin r, ε₁ k) with hp | hp <;>
      rcases Int.units_eq_one_or εGlob with hg | hg
    · exact Or.inl (hp.trans hg.symm)
    · exact Or.inr (by rw [hp, hg]; decide)
    · exact Or.inr (by rw [hp, hg])
    · exact Or.inl (hp.trans hg.symm)
  have hle1 := rogawskiMultiplicity_le_one εGlob ε₁
  have hle2 := rogawskiMultiplicity_le_one εGlob ε₂
  rcases hcases with hEq | hNeg
  · have hm1 := (rogawskiMultiplicity_eq_one_iff εGlob ε₁).mpr hEq
    have hne2 : rogawskiMultiplicity εGlob ε₂ ≠ 1 := fun h ↦ by
      have h' := (rogawskiMultiplicity_eq_one_iff εGlob ε₂).mp h
      rw [hprod, hEq] at h'
      exact hne h'.symm
    omega
  · have hne1 : rogawskiMultiplicity εGlob ε₁ ≠ 1 := fun h ↦ by
      have h' := (rogawskiMultiplicity_eq_one_iff εGlob ε₁).mp h
      rw [hNeg] at h'
      exact hne h'.symm
    have hm2 : rogawskiMultiplicity εGlob ε₂ = 1 := by
      rw [rogawskiMultiplicity_eq_one_iff, hprod, hNeg, neg_neg]
    omega

/-! ### Section 1: Rogawski Arthur-Packet Classification and Local Satake Parameter Trichotomy -/

section SatakeTrichotomy

/-- Rogawski's four Arthur-packet families for quasi-split and definite `U(3)`: generic tempered
`(3)`, tempered endoscopic `(2, 1)`, non-tempered endoscopic CAP `Π^n(ξ)` of type `(2, 1)`, and
one-dimensional trivial CAP of type `(1, 1, 1)`. -/
inductive RogawskiPacketType : Type
  /-- Stable generic tempered `A`-packet (partition `[3]`, trivial Arthur `SL_2`). -/
  | genericTempered
  /-- Tempered endoscopic `U(2) × U(1)` packet (partition `[2, 1]`, trivial Arthur `SL_2`). -/
  | endoscopicTempered
  /-- Non-tempered endoscopic CAP packet `Π^n(ξ)` (partition `[2, 1]`, `SL_2` block `2`). -/
  | endoscopicCAP
  /-- Non-tempered one-dimensional CAP packet `χ ∘ det` (partition `[1, 1, 1]`, block `3`). -/
  | trivialCAP
  deriving DecidableEq, Repr

/-- Isobaric base-change partition on `GL_3(𝔸_E)` attached to a `RogawskiPacketType`. -/
@[expose] def RogawskiPacketType.isobaricPartition : RogawskiPacketType → List ℕ
  | .genericTempered => [3]
  | .endoscopicTempered => [2, 1]
  | .endoscopicCAP => [2, 1]
  | .trivialCAP => [1, 1, 1]

/-- Arthur `SL_2(ℂ)` block dimensions attached to a `RogawskiPacketType`. -/
@[expose] def RogawskiPacketType.sl2BlockSizes : RogawskiPacketType → List ℕ
  | .genericTempered => [1, 1, 1]
  | .endoscopicTempered => [1, 1, 1]
  | .endoscopicCAP => [2, 1]
  | .trivialCAP => [3]

/-- Predicate characterizing tempered Rogawski Arthur packets (trivial Arthur `SL_2`-action). -/
@[expose] def RogawskiPacketType.isTempered : RogawskiPacketType → Prop
  | .genericTempered => True
  | .endoscopicTempered => True
  | .endoscopicCAP => False
  | .trivialCAP => False

/-- Order `|S_ψ|` of the Arthur component group (`1` for stable/trivial, `2` for endoscopic). -/
@[expose] def RogawskiPacketType.componentGroupOrder : RogawskiPacketType → ℕ
  | .genericTempered => 1
  | .endoscopicTempered => 2
  | .endoscopicCAP => 2
  | .trivialCAP => 1

/-- Every `RogawskiPacketType` yields a valid rank-`3` isobaric partition and `SL_2` partition. -/
theorem isIsobaricRank3_packet_partitions (t : RogawskiPacketType) :
    IsIsobaricRank3 t.isobaricPartition ∧ IsIsobaricRank3 t.sl2BlockSizes := by
  cases t
  · exact ⟨isIsobaricRank3_three, isIsobaricRank3_triple_one⟩
  · exact ⟨isIsobaricRank3_two_one, isIsobaricRank3_triple_one⟩
  · exact ⟨isIsobaricRank3_two_one, isIsobaricRank3_two_one⟩
  · exact ⟨isIsobaricRank3_triple_one, isIsobaricRank3_three⟩

/-- Temperedness of a `RogawskiPacketType` holds iff its Arthur `SL_2` partition is `[1, 1, 1]`. -/
theorem isTempered_iff_sl2BlockSizes_eq_triple_one (t : RogawskiPacketType) :
    t.isTempered ↔ t.sl2BlockSizes = [1, 1, 1] := by
  cases t <;> simp [RogawskiPacketType.isTempered, RogawskiPacketType.sl2BlockSizes]

/-- Spectral radius `max_i ‖α_i‖` of a complex `GL_3` unramified Satake parameter triple `α`. -/
@[expose] def satakeSpectralRadius (α : Fin 3 → ℂˣ) : ℝ :=
  max ‖(α 0 : ℂ)‖ (max ‖(α 1 : ℂ)‖ ‖(α 2 : ℂ)‖)

/-- Minimum modulus `min_i ‖α_i‖` of a complex `GL_3` unramified Satake parameter triple `α`. -/
@[expose] def satakeMinNorm (α : Fin 3 → ℂˣ) : ℝ :=
  min ‖(α 0 : ℂ)‖ (min ‖(α 1 : ℂ)‖ ‖(α 2 : ℂ)‖)

/-- Normalized Frobenius weight `2 · log ‖z‖ / log q` at residue cardinality `q`. -/
@[expose] def frobeniusWeight (q : ℝ) (z : ℂ) : ℝ :=
  2 * Real.log ‖z‖ / Real.log q

/-- `satakeSpectralRadius` is invariant under every `S_3`-Weyl permutation `σ`. -/
theorem satakeSpectralRadius_comp_perm (α : Fin 3 → ℂˣ) (σ : Equiv.Perm (Fin 3)) :
    satakeSpectralRadius (α ∘ σ) = satakeSpectralRadius α :=
  max3_perm (f := fun i ↦ ‖(α i : ℂ)‖) σ

/-- `satakeMinNorm` is invariant under every `S_3`-Weyl permutation `σ`. -/
theorem satakeMinNorm_comp_perm (α : Fin 3 → ℂˣ) (σ : Equiv.Perm (Fin 3)) :
    satakeMinNorm (α ∘ σ) = satakeMinNorm α :=
  min3_perm (f := fun i ↦ ‖(α i : ℂ)‖) σ

/-- Positivity of `satakeMinNorm` and `satakeMinNorm α ≤ satakeSpectralRadius α`. -/
theorem satakeMinNorm_pos_and_le_spectralRadius (α : Fin 3 → ℂˣ) :
    0 < satakeMinNorm α ∧ satakeMinNorm α ≤ satakeSpectralRadius α := by
  have hpos : ∀ i : Fin 3, 0 < ‖(α i : ℂ)‖ := fun i ↦ norm_pos_iff.mpr (Units.ne_zero (α i))
  exact ⟨lt_min (hpos 0) (lt_min (hpos 1) (hpos 2)), le_trans (min_le_left _ _) (le_max_left _ _)⟩

/-- **Type `(3)` / Tempered Satake Profile**: `‖α_i‖ = r` for every `i : Fin 3`. -/
@[expose] def IsTemperedSatake3 (r : ℝ) (α : Fin 3 → ℂˣ) : Prop :=
  ∀ i : Fin 3, ‖(α i : ℂ)‖ = r

/-- **Type `(2, 1)` Non-Tempered Endoscopic CAP Satake Profile**: up to `S_3`-Weyl permutation,
`α` has the Arthur `SL_2`-ladder form `(√q · γ, δ, (√q)⁻¹ · γ)` with `‖γ‖ = ‖δ‖ = r`. -/
@[expose] def IsEndoscopicCAPSatake3 (q r : ℝ) (α : Fin 3 → ℂˣ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (γ δ : ℂˣ),
    ‖(γ : ℂ)‖ = r ∧ ‖(δ : ℂ)‖ = r ∧
      (α (σ 0) : ℂ) = (Real.sqrt q : ℂ) * (γ : ℂ) ∧
      (α (σ 1) : ℂ) = (δ : ℂ) ∧
      (α (σ 2) : ℂ) = ((Real.sqrt q)⁻¹ : ℂ) * (γ : ℂ)

/-- **Type `(1, 1, 1)` Non-Tempered Trivial CAP Satake Profile**: up to `S_3`-Weyl permutation,
`α` has the 3-dimensional Arthur `SL_2`-ladder form `(q · γ, γ, q⁻¹ · γ)` with `‖γ‖ = r`. -/
@[expose] def IsTrivialCAPSatake3 (q r : ℝ) (α : Fin 3 → ℂˣ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (γ : ℂˣ),
    ‖(γ : ℂ)‖ = r ∧
      (α (σ 0) : ℂ) = (q : ℂ) * (γ : ℂ) ∧
      (α (σ 1) : ℂ) = (γ : ℂ) ∧
      (α (σ 2) : ℂ) = (q⁻¹ : ℂ) * (γ : ℂ)

/-- Realization predicate matching a complex Satake triple `α` to a `RogawskiPacketType`. -/
@[expose] def HasRogawskiSatakeProfile (q r : ℝ) :
    RogawskiPacketType → (Fin 3 → ℂˣ) → Prop
  | .genericTempered, α => IsTemperedSatake3 r α
  | .endoscopicTempered, α => IsTemperedSatake3 r α
  | .endoscopicCAP, α => IsEndoscopicCAPSatake3 q r α
  | .trivialCAP, α => IsTrivialCAPSatake3 q r α

private theorem spectralRadius_and_minNorm_ladder {t r : ℝ} (ht : 1 < t) (hr : 0 < r)
    {α : Fin 3 → ℂˣ} {σ : Equiv.Perm (Fin 3)} {γ δ : ℂˣ} (hγ : ‖(γ : ℂ)‖ = r) (hδ : ‖(δ : ℂ)‖ = r)
    (h0 : (α (σ 0) : ℂ) = (t : ℂ) * (γ : ℂ)) (h1 : (α (σ 1) : ℂ) = (δ : ℂ))
    (h2 : (α (σ 2) : ℂ) = (t⁻¹ : ℂ) * (γ : ℂ)) :
    satakeSpectralRadius α = t * r ∧ satakeMinNorm α = t⁻¹ * r := by
  have ht0 : 0 < t := by linarith
  have hinv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have hn0 : ‖(α (σ 0) : ℂ)‖ = t * r := by
    rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hγ]
  have hn1 : ‖(α (σ 1) : ℂ)‖ = r := by rw [h1, hδ]
  have hn2 : ‖(α (σ 2) : ℂ)‖ = t⁻¹ * r := by
    rw [h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le, hγ]
  rw [← satakeSpectralRadius_comp_perm α σ, ← satakeMinNorm_comp_perm α σ]
  simp only [satakeSpectralRadius, satakeMinNorm, Function.comp_apply, hn0, hn1, hn2]
  have hle1 : t⁻¹ * r ≤ r := by nlinarith
  have hle2 : r ≤ t * r := by nlinarith
  exact ⟨by rw [max_eq_left hle1, max_eq_left hle2],
    by rw [min_eq_right hle1, min_eq_right (le_trans hle1 hle2)]⟩

/-- Exact central-character norm `‖heckeElem3 α‖ = r ^ 3` for a tempered Satake triple. -/
theorem norm_heckeElem3_of_tempered {r : ℝ} {α : Fin 3 → ℂˣ} (h : IsTemperedSatake3 r α) :
    ‖(heckeElem3 α : ℂ)‖ = r ^ 3 := by
  rw [heckeElem3_eq_prod, Fin.prod_univ_three, Units.val_mul, Units.val_mul, norm_mul, norm_mul,
    h 0, h 1, h 2]
  ring

/-- Exact central-character norm `‖heckeElem3 α‖ = r ^ 3` for an endoscopic CAP Satake triple. -/
theorem norm_heckeElem3_of_endoscopicCAP {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsEndoscopicCAPSatake3 q r α) : ‖(heckeElem3 α : ℂ)‖ = r ^ 3 := by
  rcases h with ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  exact norm_heckeElem3_ladder (Real.sqrt_pos.mpr hq) hγ hδ h0 h1 h2

/-- Exact central-character norm `‖heckeElem3 α‖ = r ^ 3` for a trivial CAP Satake triple. -/
theorem norm_heckeElem3_of_trivialCAP {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsTrivialCAPSatake3 q r α) : ‖(heckeElem3 α : ℂ)‖ = r ^ 3 := by
  rcases h with ⟨σ, γ, hγ, h0, h1, h2⟩
  exact norm_heckeElem3_ladder hq hγ hγ h0 h1 h2

/-- Exact spectral radius and minimum norm of a tempered Satake triple: both equal `r`. -/
theorem satakeSpectralRadius_and_minNorm_of_tempered {r : ℝ} {α : Fin 3 → ℂˣ}
    (h : IsTemperedSatake3 r α) :
    satakeSpectralRadius α = r ∧ satakeMinNorm α = r := by
  simp [satakeSpectralRadius, satakeMinNorm, h 0, h 1, h 2]

/-- Exact spectral radius `√q · r` and minimum norm `(√q)⁻¹ · r` of an endoscopic CAP triple. -/
theorem satakeSpectralRadius_and_minNorm_of_endoscopicCAP {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    {α : Fin 3 → ℂˣ} (h : IsEndoscopicCAPSatake3 q r α) :
    satakeSpectralRadius α = Real.sqrt q * r ∧ satakeMinNorm α = (Real.sqrt q)⁻¹ * r := by
  rcases h with ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  exact spectralRadius_and_minNorm_ladder (one_lt_sqrt_lt_self hq).1 hr hγ hδ h0 h1 h2

/-- Exact spectral radius `q · r` and minimum norm `q⁻¹ · r` of a trivial CAP triple. -/
theorem satakeSpectralRadius_and_minNorm_of_trivialCAP {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    {α : Fin 3 → ℂˣ} (h : IsTrivialCAPSatake3 q r α) :
    satakeSpectralRadius α = q * r ∧ satakeMinNorm α = q⁻¹ * r := by
  rcases h with ⟨σ, γ, hγ, h0, h1, h2⟩
  exact spectralRadius_and_minNorm_ladder hq hr hγ hγ h0 h1 h2

/-- **Rogawski Local Satake Trichotomy Disjointness**: for every `q > 1` and `r > 0`, the tempered
`(3)`, endoscopic CAP `(2, 1)`, and trivial CAP `(1, 1, 1)` Satake profiles are strictly pairwise
disjoint, separated by `r < √q · r < q · r`. -/
theorem rogawski_satake_trichotomy_disjoint {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    (α : Fin 3 → ℂˣ) :
    ¬ (IsTemperedSatake3 r α ∧ IsEndoscopicCAPSatake3 q r α) ∧
      ¬ (IsTemperedSatake3 r α ∧ IsTrivialCAPSatake3 q r α) ∧
      ¬ (IsEndoscopicCAPSatake3 q r α ∧ IsTrivialCAPSatake3 q r α) := by
  have ⟨h1, h2⟩ := one_lt_sqrt_lt_self hq
  refine ⟨fun ⟨ht, he⟩ ↦ ?_, fun ⟨ht, htr⟩ ↦ ?_, fun ⟨he, htr⟩ ↦ ?_⟩
  · nlinarith [(satakeSpectralRadius_and_minNorm_of_tempered ht).1,
      (satakeSpectralRadius_and_minNorm_of_endoscopicCAP hq hr he).1]
  · nlinarith [(satakeSpectralRadius_and_minNorm_of_tempered ht).1,
      (satakeSpectralRadius_and_minNorm_of_trivialCAP hq hr htr).1]
  · nlinarith [(satakeSpectralRadius_and_minNorm_of_endoscopicCAP hq hr he).1,
      (satakeSpectralRadius_and_minNorm_of_trivialCAP hq hr htr).1]

/-- `S_3`-Weyl invariance of all three local Rogawski Satake profiles. -/
theorem rogawski_satake_profiles_comp_perm {q r : ℝ} (α : Fin 3 → ℂˣ) (τ : Equiv.Perm (Fin 3)) :
    (IsTemperedSatake3 r (α ∘ τ) ↔ IsTemperedSatake3 r α) ∧
      (IsEndoscopicCAPSatake3 q r (α ∘ τ) ↔ IsEndoscopicCAPSatake3 q r α) ∧
      (IsTrivialCAPSatake3 q r (α ∘ τ) ↔ IsTrivialCAPSatake3 q r α) := by
  refine ⟨⟨fun h i ↦ by simpa [Function.comp_apply] using h (τ.symm i), fun h i ↦ h (τ i)⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩; exact ⟨τ * σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  · rintro ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
    exact ⟨τ⁻¹ * σ, γ, δ, hγ, hδ, by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩; exact ⟨τ * σ, γ, hγ, h0, h1, h2⟩
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩
    exact ⟨τ⁻¹ * σ, γ, hγ, by simpa using h0, by simpa using h1, by simpa using h2⟩

private theorem dualSatake3_ladder_eq {t : ℝ} {α : Fin 3 → ℂˣ} {σ : Equiv.Perm (Fin 3)}
    {γ δ : ℂˣ} (h0 : (α (σ 0) : ℂ) = (t : ℂ) * (γ : ℂ)) (h1 : (α (σ 1) : ℂ) = (δ : ℂ))
    (h2 : (α (σ 2) : ℂ) = (t⁻¹ : ℂ) * (γ : ℂ)) :
    let τ : Equiv.Perm (Fin 3) := Fin.revPerm * σ * Fin.revPerm
    (dualSatake3 α (τ 0) : ℂ) = (t : ℂ) * (γ⁻¹ : ℂˣ) ∧
      (dualSatake3 α (τ 1) : ℂ) = (δ⁻¹ : ℂˣ) ∧
      (dualSatake3 α (τ 2) : ℂ) = (t⁻¹ : ℂ) * (γ⁻¹ : ℂˣ) := by
  intro τ
  refine ⟨?_, ?_, ?_⟩
  · rw [dualSatake3_apply, show Fin.rev (τ 0) = σ 2 by simp [τ, Fin.revPerm],
      Units.val_inv_eq_inv_val, h2, mul_inv, inv_inv, Units.val_inv_eq_inv_val]
  · rw [dualSatake3_apply, show Fin.rev (τ 1) = σ 1 by simp [τ, Fin.revPerm],
      Units.val_inv_eq_inv_val, h1, Units.val_inv_eq_inv_val]
  · rw [dualSatake3_apply, show Fin.rev (τ 2) = σ 0 by simp [τ, Fin.revPerm],
      Units.val_inv_eq_inv_val, h0, mul_inv, Units.val_inv_eq_inv_val]

/-- Contragredient duality `ConjugateDualBc3.dualSatake3` preserves all three Rogawski Satake
profiles while inverting the central radius `r ↦ r⁻¹`. -/
theorem rogawski_satake_profiles_dualSatake3 {q r : ℝ} (α : Fin 3 → ℂˣ) :
    (IsTemperedSatake3 r α → IsTemperedSatake3 r⁻¹ (dualSatake3 α)) ∧
      (IsEndoscopicCAPSatake3 q r α → IsEndoscopicCAPSatake3 q r⁻¹ (dualSatake3 α)) ∧
      (IsTrivialCAPSatake3 q r α → IsTrivialCAPSatake3 q r⁻¹ (dualSatake3 α)) := by
  refine ⟨fun ht i ↦ ?_, ?_, ?_⟩
  · rw [dualSatake3_apply, Units.val_inv_eq_inv_val, norm_inv, ht (Fin.rev i)]
  · rintro ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
    have ⟨d0, d1, d2⟩ := dualSatake3_ladder_eq h0 h1 h2
    exact ⟨Fin.revPerm * σ * Fin.revPerm, γ⁻¹, δ⁻¹, by simp [hγ], by simp [hδ], d0, d1, d2⟩
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩
    have ⟨d0, d1, d2⟩ := dualSatake3_ladder_eq h0 h1 h2
    exact ⟨Fin.revPerm * σ * Fin.revPerm, γ⁻¹, by simp [hγ], d0, d1, d2⟩

/-- Exact Frobenius-weight triples across the three Rogawski Satake profiles at `q > 1`, `r > 0`:
tempered `(w₀, w₀, w₀)`, endoscopic CAP `(w₀ + 1, w₀, w₀ - 1)`, and trivial CAP
`(w₀ + 2, w₀, w₀ - 2)`, where `w₀ = 2 · log r / log q`. -/
theorem frobeniusWeight_trichotomy {q r : ℝ} (hq : 1 < q) (hr : 0 < r) (α : Fin 3 → ℂˣ) :
    let w₀ : ℝ := 2 * Real.log r / Real.log q
    (IsTemperedSatake3 r α ↔ ∀ i : Fin 3, frobeniusWeight q (α i : ℂ) = w₀) ∧
      (IsEndoscopicCAPSatake3 q r α →
        ∃ σ : Equiv.Perm (Fin 3),
          frobeniusWeight q (α (σ 0) : ℂ) = w₀ + 1 ∧
          frobeniusWeight q (α (σ 1) : ℂ) = w₀ ∧
          frobeniusWeight q (α (σ 2) : ℂ) = w₀ - 1) ∧
      (IsTrivialCAPSatake3 q r α →
        ∃ σ : Equiv.Perm (Fin 3),
          frobeniusWeight q (α (σ 0) : ℂ) = w₀ + 2 ∧
          frobeniusWeight q (α (σ 1) : ℂ) = w₀ ∧
          frobeniusWeight q (α (σ 2) : ℂ) = w₀ - 2) := by
  intro w₀
  have hq0 : 0 < q := by linarith
  have hlogq_ne : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hfw_mul : ∀ {t : ℝ} {γ : ℂˣ}, 0 < t → ‖(γ : ℂ)‖ = r →
      frobeniusWeight q ((t : ℂ) * (γ : ℂ)) = w₀ + 2 * Real.log t / Real.log q := by
    intro t γ ht hγ
    simp only [frobeniusWeight, w₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hγ, Real.log_mul ht.ne' hr.ne']
    field_simp [hlogq_ne]; ring
  refine ⟨⟨fun ht i ↦ by simp only [frobeniusWeight, w₀, ht i], fun hw i ↦ ?_⟩, ?_, ?_⟩
  · have hmul := congrArg (· * Real.log q) (hw i)
    simp only [frobeniusWeight, w₀] at hmul
    rw [div_mul_cancel₀ _ hlogq_ne, div_mul_cancel₀ _ hlogq_ne] at hmul
    exact Real.log_injOn_pos (norm_pos_iff.mpr (Units.ne_zero (α i))) hr (by linarith)
  · rintro ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
    refine ⟨σ, ?_, by simp only [frobeniusWeight, w₀, h1, hδ], ?_⟩
    · rw [h0, hfw_mul (Real.sqrt_pos.mpr hq0) hγ, Real.log_sqrt hq0.le]
      field_simp [hlogq_ne]
    · rw [h2, ← Complex.ofReal_inv, hfw_mul (inv_pos.mpr (Real.sqrt_pos.mpr hq0)) hγ,
        Real.log_inv, Real.log_sqrt hq0.le]
      field_simp [hlogq_ne]; ring
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩
    refine ⟨σ, ?_, by simp only [frobeniusWeight, w₀, h1, hγ], ?_⟩
    · rw [h0, hfw_mul hq0 hγ]; field_simp [hlogq_ne]
    · rw [h2, ← Complex.ofReal_inv, hfw_mul (inv_pos.mpr hq0) hγ, Real.log_inv]
      field_simp [hlogq_ne]; ring

/-- **Frobenius-Purity Exclusion of CAP Profiles**: if all three eigenvalues of `α` share the same
Frobenius weight at `q > 1`, then `α` cannot be endoscopic CAP or trivial CAP for any `r > 0`. -/
theorem not_cap_of_frobeniusWeight_pure {q r : ℝ} (hq : 1 < q) (hr : 0 < r) {α : Fin 3 → ℂˣ}
    (hpure : ∀ i j : Fin 3, frobeniusWeight q (α i : ℂ) = frobeniusWeight q (α j : ℂ)) :
    ¬ IsEndoscopicCAPSatake3 q r α ∧ ¬ IsTrivialCAPSatake3 q r α := by
  have ⟨_, hEndo, hTriv⟩ := frobeniusWeight_trichotomy hq hr α
  exact ⟨fun h ↦ by obtain ⟨σ, h0, h1, _⟩ := hEndo h; linarith [hpure (σ 0) (σ 1)],
    fun h ↦ by obtain ⟨σ, h0, h1, _⟩ := hTriv h; linarith [hpure (σ 0) (σ 1)]⟩

end SatakeTrichotomy

/-! ### Section 2: Spherical Hecke Bounds, Euler Factorizations, and Inert Base-Change Bridge -/

section HeckeBoundsAndInertBridge

/-- **Tempered Ramanujan–Satake Bounds**: `‖e₁(α)‖ ≤ 3 r` and `‖e₂(α)‖ ≤ 3 r²`. -/
theorem norm_heckeElem1_and_two_le_of_tempered {r : ℝ} {α : Fin 3 → ℂˣ}
    (h : IsTemperedSatake3 r α) :
    ‖heckeElem1 α‖ ≤ 3 * r ∧ ‖heckeElem2 α‖ ≤ 3 * r ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [heckeElem1_eq_sum, Fin.sum_univ_three]
    have htri := le_trans (norm_add_le ((α 0 : ℂ) + (α 1 : ℂ)) (α 2 : ℂ))
      (add_le_add (norm_add_le (α 0 : ℂ) (α 1 : ℂ)) le_rfl)
    rw [h 0, h 1, h 2] at htri; linarith
  · change ‖(α 0 : ℂ) * (α 1 : ℂ) + (α 0 : ℂ) * (α 2 : ℂ) + (α 1 : ℂ) * (α 2 : ℂ)‖ ≤ 3 * r ^ 2
    have htri := le_trans
      (norm_add_le ((α 0 : ℂ) * (α 1 : ℂ) + (α 0 : ℂ) * (α 2 : ℂ)) ((α 1 : ℂ) * (α 2 : ℂ)))
      (add_le_add (norm_add_le ((α 0 : ℂ) * (α 1 : ℂ)) ((α 0 : ℂ) * (α 2 : ℂ))) le_rfl)
    rw [norm_mul, norm_mul, norm_mul, h 0, h 1, h 2] at htri; nlinarith

/-- Sharp two-sided first Hecke eigenvalue bounds for an endoscopic CAP Satake triple:
`(√q + (√q)⁻¹ - 1) · r ≤ ‖e₁(α)‖ ≤ (√q + 1 + (√q)⁻¹) · r`. -/
theorem norm_heckeElem1_bounds_of_endoscopicCAP {q r : ℝ} {α : Fin 3 → ℂˣ}
    (h : IsEndoscopicCAPSatake3 q r α) :
    (Real.sqrt q + (Real.sqrt q)⁻¹ - 1) * r ≤ ‖heckeElem1 α‖ ∧
      ‖heckeElem1 α‖ ≤ (Real.sqrt q + 1 + (Real.sqrt q)⁻¹) * r := by
  rcases h with ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  have hsum : heckeElem1 α = ((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ) + (δ : ℂ) := by
    rw [← heckeElem1_comp_perm α σ, heckeElem1_eq_sum, Fin.sum_univ_three]
    change (α (σ 0) : ℂ) + (α (σ 1) : ℂ) + (α (σ 2) : ℂ) = _
    rw [h0, h1, h2, Complex.ofReal_add, Complex.ofReal_inv]; ring
  have hnorm_pair :
      ‖((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ)‖ =
        (Real.sqrt q + (Real.sqrt q)⁻¹) * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hγ]
  rw [hsum]
  refine ⟨?_, ?_⟩
  · have htri := norm_add_le
      (((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ) + (δ : ℂ)) (-(δ : ℂ))
    rw [add_neg_cancel_right, hnorm_pair, norm_neg, hδ] at htri
    linarith
  · calc
      ‖((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ) + (δ : ℂ)‖
          ≤ ‖((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ)‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
      _ = (Real.sqrt q + 1 + (Real.sqrt q)⁻¹) * r := by rw [hnorm_pair, hδ]; ring

/-- Exact first Hecke eigenvalue norm `‖e₁(α)‖ = (q + 1 + q⁻¹) · r` for a trivial CAP triple. -/
theorem norm_heckeElem1_of_trivialCAP {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsTrivialCAPSatake3 q r α) :
    ‖heckeElem1 α‖ = (q + 1 + q⁻¹) * r := by
  rcases h with ⟨σ, γ, hγ, h0, h1, h2⟩
  have hsum : heckeElem1 α = ((q + 1 + q⁻¹ : ℝ) : ℂ) * (γ : ℂ) := by
    rw [← heckeElem1_comp_perm α σ, heckeElem1_eq_sum, Fin.sum_univ_three]
    change (α (σ 0) : ℂ) + (α (σ 1) : ℂ) + (α (σ 2) : ℂ) = _
    rw [h0, h1, h2, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_inv]; ring
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hγ]

/-- **Unconditional Trace Separation of Trivial CAP vs. Tempered and Endoscopic CAP**:
for every `q > 1` and `r > 0`, `‖e₁(α_c)‖` strictly exceeds both `‖e₁(α_t)‖` (with gap
`((q - 1)² / q) · r > 0`) and `‖e₁(α_e)‖`. -/
theorem norm_heckeElem1_trivialCAP_separation {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    {α_t α_e α_c : Fin 3 → ℂˣ}
    (ht : IsTemperedSatake3 r α_t)
    (he : IsEndoscopicCAPSatake3 q r α_e)
    (hc : IsTrivialCAPSatake3 q r α_c) :
    0 < (q - 1) ^ 2 / q * r ∧
      (q - 1) ^ 2 / q * r ≤ ‖heckeElem1 α_c - heckeElem1 α_t‖ ∧
      ‖heckeElem1 α_t‖ < ‖heckeElem1 α_c‖ ∧
      ‖heckeElem1 α_e‖ < ‖heckeElem1 α_c‖ := by
  have hq0 : 0 < q := by linarith
  have hnt := (norm_heckeElem1_and_two_le_of_tempered ht).1
  have hne := (norm_heckeElem1_bounds_of_endoscopicCAP he).2
  have hnc := norm_heckeElem1_of_trivialCAP hq0 hc
  have hgap_pos : 0 < (q - 1) ^ 2 / q * r := by positivity
  have hq_id : (q + 1 + q⁻¹) * r - 3 * r = (q - 1) ^ 2 / q * r := by
    field_simp [hq0.ne']; ring
  have hdiff : (q - 1) ^ 2 / q * r ≤ ‖heckeElem1 α_c - heckeElem1 α_t‖ := by
    have htri := norm_add_le (heckeElem1 α_c - heckeElem1 α_t) (heckeElem1 α_t)
    rw [sub_add_cancel, hnc] at htri; linarith
  have hs1 : 1 < Real.sqrt q := (one_lt_sqrt_lt_self hq).1
  have hsq_pos : 0 < Real.sqrt q := by linarith
  have hend_lt : Real.sqrt q + 1 + (Real.sqrt q)⁻¹ < q + 1 + q⁻¹ := by
    have hq_sq : q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq0.le).symm
    generalize Real.sqrt q = s at hs1 hsq_pos hq_sq ⊢
    subst hq_sq
    have hdiff_s : (s ^ 2 + 1 + (s ^ 2)⁻¹) - (s + 1 + s⁻¹) =
        (s - 1) * (s ^ 3 - 1) / s ^ 2 := by
      field_simp [hsq_pos.ne']; ring
    have hpow : 1 < s ^ 3 := one_lt_pow₀ hs1 (by decide)
    have hdiv_pos : 0 < (s - 1) * (s ^ 3 - 1) / s ^ 2 := by positivity
    linarith
  exact ⟨hgap_pos, hdiff, by linarith, by nlinarith⟩

/-- **Large-Residue Trace Separation of Endoscopic CAP vs. Tempered**:
for every `q ≥ 14` and `r > 0`, `√q + (√q)⁻¹ - 4 > 0`, separating `heckeElem1 α_e` from
`heckeElem1 α_t`. -/
theorem norm_heckeElem1_endoscopicCAP_gap_tempered {q r : ℝ} (hq : 14 ≤ q) (hr : 0 < r)
    {α_t α_e : Fin 3 → ℂˣ}
    (ht : IsTemperedSatake3 r α_t) (he : IsEndoscopicCAPSatake3 q r α_e) :
    0 < (Real.sqrt q + (Real.sqrt q)⁻¹ - 4) * r ∧
      (Real.sqrt q + (Real.sqrt q)⁻¹ - 4) * r ≤ ‖heckeElem1 α_e - heckeElem1 α_t‖ ∧
      ‖heckeElem1 α_t‖ < ‖heckeElem1 α_e‖ := by
  have hq0 : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have h4 : 4 < Real.sqrt q + (Real.sqrt q)⁻¹ := by
    have hmul : 4 * Real.sqrt q < (Real.sqrt q + (Real.sqrt q)⁻¹) * Real.sqrt q := by
      rw [add_mul, inv_mul_cancel₀ hsq_pos.ne', hsq_sq]; nlinarith [hsq_sq]
    exact lt_of_mul_lt_mul_right hmul hsq_pos.le
  have hgap_pos : 0 < (Real.sqrt q + (Real.sqrt q)⁻¹ - 4) * r := by nlinarith
  have hnt := (norm_heckeElem1_and_two_le_of_tempered ht).1
  have hne := (norm_heckeElem1_bounds_of_endoscopicCAP he).1
  have htri := norm_add_le (heckeElem1 α_e - heckeElem1 α_t) (heckeElem1 α_t)
  rw [sub_add_cancel] at htri
  exact ⟨hgap_pos, by linarith, by linarith⟩

/-- Exact bridge between `SatakeBaseChange.revCharpoly` on `frobDiagGL3` and `satakePoly3`. -/
theorem revCharpoly_frobDiagGL3_eq_satakePoly3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    revCharpoly (frobDiagGL3 α).val = satakePoly3 α := by
  rw [frobDiagGL3_val, revCharpoly_diagonal, Fin.prod_univ_three]; rfl

/-- Exact quadratic-times-linear Arthur-endoscopic factorization of `satakePoly3` for an
endoscopic CAP Satake triple `(√q · γ, δ, (√q)⁻¹ · γ)`. -/
theorem satakePoly3_of_endoscopicCAP {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsEndoscopicCAPSatake3 q r α) :
    ∃ (γ δ : ℂˣ), ‖(γ : ℂ)‖ = r ∧ ‖(δ : ℂ)‖ = r ∧
      satakePoly3 α =
        (1 - C (δ : ℂ) * X) *
          (1 - C (((Real.sqrt q + (Real.sqrt q)⁻¹ : ℝ) : ℂ) * (γ : ℂ)) * X +
            C ((γ : ℂ) ^ 2) * X ^ 2) := by
  rcases h with ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  refine ⟨γ, δ, hγ, hδ, ?_⟩
  rw [← satakePoly3_comp_perm α σ]
  change (1 - C (α (σ 0) : ℂ) * X) * (1 - C (α (σ 1) : ℂ) * X) * (1 - C (α (σ 2) : ℂ) * X) = _
  rw [h0, h1, h2]
  linear_combination (1 - C (δ : ℂ) * X) * satakePoly3_pair_factor (Real.sqrt_pos.mpr hq) (γ : ℂ)

/-- Exact quadratic-times-linear Arthur factorization of `satakePoly3` for a trivial CAP triple. -/
theorem satakePoly3_of_trivialCAP {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsTrivialCAPSatake3 q r α) :
    ∃ γ : ℂˣ, ‖(γ : ℂ)‖ = r ∧
      satakePoly3 α =
        (1 - C (γ : ℂ) * X) *
          (1 - C (((q + q⁻¹ : ℝ) : ℂ) * (γ : ℂ)) * X + C ((γ : ℂ) ^ 2) * X ^ 2) := by
  rcases h with ⟨σ, γ, hγ, h0, h1, h2⟩
  refine ⟨γ, hγ, ?_⟩
  rw [← satakePoly3_comp_perm α σ]
  change (1 - C (α (σ 0) : ℂ) * X) * (1 - C (α (σ 1) : ℂ) * X) * (1 - C (α (σ 2) : ℂ) * X) = _
  rw [h0, h1, h2]
  linear_combination (1 - C (γ : ℂ) * X) * satakePoly3_pair_factor hq (γ : ℂ)

/-- Exact root characterization: `(satakePoly3 α).eval z = 0 ↔ ∃ i, z = (α i)⁻¹`. -/
theorem eval_satakePoly3_eq_zero_iff {K : Type*} [Field K] (α : Fin 3 → Kˣ) (z : K) :
    (satakePoly3 α).eval z = 0 ↔ ∃ i : Fin 3, z = ((α i)⁻¹ : Kˣ) := by
  rw [eval_satakePoly3]
  have hlin : ∀ u : Kˣ, 1 - (u : K) * z = 0 ↔ z = ((u⁻¹ : Kˣ) : K) := fun u ↦
    ⟨fun h ↦ by
      simpa [← mul_assoc] using congrArg (((u⁻¹ : Kˣ) : K) * ·) (sub_eq_zero.mp h).symm,
     fun h ↦ by rw [h, Units.mul_inv, sub_self]⟩
  simp only [mul_eq_zero, hlin]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rcases h with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

/-- **All-`q` Satake Polynomial Separation**: for every `q > 1` and `r > 0`, `satakePoly3` strictly
separates the tempered `(3)`, endoscopic CAP `(2, 1)`, and trivial CAP `(1, 1, 1)` profiles. -/
theorem satakePoly3_ne_of_different_profile {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    {α_t α_e α_c : Fin 3 → ℂˣ}
    (ht : IsTemperedSatake3 r α_t)
    (he : IsEndoscopicCAPSatake3 q r α_e)
    (hc : IsTrivialCAPSatake3 q r α_c) :
    satakePoly3 α_t ≠ satakePoly3 α_e ∧
      satakePoly3 α_t ≠ satakePoly3 α_c ∧
      satakePoly3 α_e ≠ satakePoly3 α_c := by
  have hrad_le : ∀ {α β : Fin 3 → ℂˣ},
      satakePoly3 α = satakePoly3 β → satakeSpectralRadius α ≤ satakeSpectralRadius β := by
    intro α β hpoly
    have hbd : ∀ i : Fin 3, ‖(α i : ℂ)‖ ≤ satakeSpectralRadius β := fun i ↦ by
      have hz : (satakePoly3 α).eval (((α i)⁻¹ : ℂˣ) : ℂ) = 0 :=
        (eval_satakePoly3_eq_zero_iff α _).mpr ⟨i, rfl⟩
      rw [hpoly, eval_satakePoly3_eq_zero_iff] at hz
      rcases hz with ⟨j, hj⟩
      have hn := congrArg norm hj
      simp only [Units.val_inv_eq_inv_val, norm_inv] at hn
      rw [inv_injective hn]
      exact le_max3 (fun k ↦ ‖(β k : ℂ)‖) j
    exact max_le (hbd 0) (max_le (hbd 1) (hbd 2))
  have hrad_eq : ∀ {α β : Fin 3 → ℂˣ},
      satakePoly3 α = satakePoly3 β → satakeSpectralRadius α = satakeSpectralRadius β :=
    fun h ↦ le_antisymm (hrad_le h) (hrad_le h.symm)
  have ⟨h1, h2⟩ := one_lt_sqrt_lt_self hq
  have hrt := (satakeSpectralRadius_and_minNorm_of_tempered ht).1
  have hre := (satakeSpectralRadius_and_minNorm_of_endoscopicCAP hq hr he).1
  have hrc := (satakeSpectralRadius_and_minNorm_of_trivialCAP hq hr hc).1
  exact ⟨fun h ↦ by nlinarith [hrad_eq h], fun h ↦ by nlinarith [hrad_eq h],
    fun h ↦ by nlinarith [hrad_eq h]⟩

/-- Explicit rank-`3` inert base-change tuple `satakeBaseChangeDiag 3 ![β] = ![β, 1, β⁻¹]`. -/
theorem satakeBaseChangeDiag_three_eq {C : Type*} [CommRing C] (β : Cˣ) :
    satakeBaseChangeDiag 3 ![β] = ![β, 1, β⁻¹] := by
  ext i; fin_cases i
  · exact congrArg Units.val (satakeBaseChangeDiag_castLE 3 ![β] 0)
  · exact congrArg Units.val (satakeBaseChangeDiag_odd_mid 1 ![β])
  · exact congrArg Units.val (satakeBaseChangeDiag_rev_castLE 3 ![β] 0)

/-- Exact polynomial bridge between `revCharpoly` of `BC_3(c_3(β))` and `satakePoly3`. -/
theorem revCharpoly_baseChangeGL_satakeCosection_three_eq_satakePoly3 {C : Type*} [CommRing C]
    (β : Cˣ) :
    revCharpoly (baseChangeGL (satakeCosection 3 ![β])).val =
      satakePoly3 (satakeBaseChangeDiag 3 ![β]) := by
  rw [val_baseChangeGL_satakeCosection, revCharpoly_diagonal, Fin.prod_univ_three]; rfl

/-- Exact bridge to `ConjugateDualBc3.inertBaseChange3`: squaring recovers `![β², 1, β⁻²]`. -/
theorem satakeBaseChangeDiag_three_sq_eq_inertBaseChange3 {C : Type*} [CommRing C] (β : Cˣ) :
    satakeBaseChangeDiag 3 ![β * β] = inertBaseChange3 β := by
  rw [satakeBaseChangeDiag_three_eq]; funext i; fin_cases i
  · rfl
  · rfl
  · simp [inertBaseChange3_two]

/-- **Inert-Place Tempered Characterization**: `BC_3(c_3(β))` is tempered (at `r = 1`) iff
`‖β‖ = 1`. -/
theorem inertBaseChange_isTempered_iff (β : ℂˣ) :
    IsTemperedSatake3 1 (satakeBaseChangeDiag 3 ![β]) ↔ ‖(β : ℂ)‖ = 1 := by
  rw [satakeBaseChangeDiag_three_eq]
  refine ⟨fun h ↦ by simpa using h 0, fun hβ i ↦ ?_⟩
  fin_cases i <;> simp [hβ]

private theorem inert_perm_from_ladder {t : ℝ} (ht : 1 < t) {β γ : ℂˣ} {σ : Equiv.Perm (Fin 3)}
    (hγ : ‖(γ : ℂ)‖ = 1)
    (h0 : ((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 0) : ℂ) = (t : ℂ) * (γ : ℂ))
    (h2 : ((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 2) : ℂ) = (t⁻¹ : ℂ) * (γ : ℂ)) :
    σ 1 = 1 ∧ ((σ 0 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 0)) := by
  have ht0 : 0 < t := by linarith
  refine perm_fin3_mid_and_pair (fun h ↦ ?_) (fun h ↦ ?_)
  · have hn : ‖((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 0) : ℂ)‖ = t := by
      rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hγ, mul_one]
    rw [h] at hn; simp at hn; linarith
  · have hn : ‖((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 2) : ℂ)‖ = t⁻¹ := by
      rw [h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le, hγ, mul_one]
    rw [h] at hn; simp at hn; linarith [inv_lt_one_of_one_lt₀ ht]

/-- **Inert-Place Endoscopic CAP Rigidity**: for `q_v > 1`, `BC_3(c_3(β))` satisfies
`IsEndoscopicCAPSatake3 (q_v²) 1` iff `β ∈ {q_v, -q_v, q_v⁻¹, -q_v⁻¹}`. -/
theorem inertBaseChange_isEndoscopicCAP_iff {qv : ℝ} (hqv : 1 < qv) (β : ℂˣ) :
    IsEndoscopicCAPSatake3 (qv ^ 2) 1 (satakeBaseChangeDiag 3 ![β]) ↔
      (β : ℂ) = (qv : ℂ) ∨ (β : ℂ) = -(qv : ℂ) ∨
        (β : ℂ) = (qv⁻¹ : ℂ) ∨ (β : ℂ) = -(qv⁻¹ : ℂ) := by
  have hqv0 : 0 < qv := by linarith
  have hsq : Real.sqrt (qv ^ 2) = qv := Real.sqrt_sq hqv0.le
  have hqv_ne : (qv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqv0.ne'
  rw [satakeBaseChangeDiag_three_eq]
  constructor
  · rintro ⟨σ, γ, δ, hγ, _, h0, _, h2⟩
    rw [hsq] at h0 h2
    have ⟨_, hpair⟩ := inert_perm_from_ladder hqv hγ h0 h2
    have hγ_sq : (γ : ℂ) ^ 2 = 1 := by
      have hmul :
          ((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 0) : ℂ) *
            ((![β, 1, β⁻¹] : Fin 3 → ℂˣ) (σ 2) : ℂ) = 1 := by
        rcases hpair with ⟨hs0, hs2⟩ | ⟨hs0, hs2⟩ <;> rw [hs0, hs2]
        · exact Units.mul_inv β
        · exact Units.inv_mul β
      rw [h0, h2] at hmul
      have hqprod : (qv : ℂ) * (qv : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hqv_ne
      calc
        (γ : ℂ) ^ 2 = ((qv : ℂ) * (qv : ℂ)⁻¹) * (γ : ℂ) ^ 2 := by rw [hqprod, one_mul]
        _ = (qv : ℂ) * (γ : ℂ) * ((qv : ℂ)⁻¹ * (γ : ℂ)) := by ring
        _ = 1 := hmul
    rcases sq_eq_one_iff.mp hγ_sq with hγ1 | hγm1 <;> rcases hpair with ⟨hs0, _⟩ | ⟨_, hs2⟩
    · rw [hs0, hγ1, mul_one] at h0; exact Or.inl h0
    · rw [hs2, hγ1, mul_one] at h2; exact Or.inr (Or.inr (Or.inl h2))
    · rw [hs0, hγm1, mul_neg_one] at h0; exact Or.inr (Or.inl h0)
    · rw [hs2, hγm1, mul_neg_one] at h2; exact Or.inr (Or.inr (Or.inr h2))
  · rintro (hβ | hβ | hβ | hβ)
    · exact ⟨Equiv.refl _, 1, 1, by simp, by simp, by simp [hsq, hβ], by simp,
        by simp [hsq, Units.val_inv_eq_inv_val, hβ]⟩
    · exact ⟨Equiv.refl _, -1, 1, by simp, by simp, by simp [hsq, hβ], by simp,
        by simp [hsq, Units.val_inv_eq_inv_val, hβ]⟩
    · exact ⟨Fin.revPerm, 1, 1, by simp, by simp,
        by simp [Fin.revPerm, hsq, Units.val_inv_eq_inv_val, hβ], by simp [Fin.revPerm],
        by simp [Fin.revPerm, hsq, hβ]⟩
    · exact ⟨Fin.revPerm, -1, 1, by simp, by simp,
        by simp [Fin.revPerm, hsq, Units.val_inv_eq_inv_val, hβ], by simp [Fin.revPerm],
        by simp [Fin.revPerm, hsq, hβ]⟩

/-- **Inert-Place Trivial CAP Rigidity**: for `q_v > 1`, `BC_3(c_3(β))` satisfies
`IsTrivialCAPSatake3 (q_v²) 1` iff `β = q_v²` or `β = q_v⁻²`. -/
theorem inertBaseChange_isTrivialCAP_iff {qv : ℝ} (hqv : 1 < qv) (β : ℂˣ) :
    IsTrivialCAPSatake3 (qv ^ 2) 1 (satakeBaseChangeDiag 3 ![β]) ↔
      (β : ℂ) = ((qv ^ 2 : ℝ) : ℂ) ∨ (β : ℂ) = (((qv ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hq2 : 1 < qv ^ 2 := by nlinarith
  rw [satakeBaseChangeDiag_three_eq]
  constructor
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩
    have ⟨hσ1, hpair⟩ := inert_perm_from_ladder hq2 hγ h0 h2
    have hγ1 : (γ : ℂ) = 1 := by rw [hσ1] at h1; simpa using h1.symm
    rcases hpair with ⟨hs0, _⟩ | ⟨_, hs2⟩
    · rw [hs0, hγ1, mul_one] at h0; exact Or.inl (by simpa using h0)
    · rw [hs2, hγ1, mul_one] at h2; exact Or.inr (by simpa [Complex.ofReal_inv] using h2)
  · rintro (hβ | hβ)
    · exact ⟨Equiv.refl _, 1, by simp, by simpa using hβ, by simp,
        by simp [Units.val_inv_eq_inv_val, hβ]⟩
    · exact ⟨Fin.revPerm, 1, by simp,
        by simp [Fin.revPerm, Units.val_inv_eq_inv_val, hβ], by simp [Fin.revPerm],
        by simpa [Fin.revPerm, Complex.ofReal_inv] using hβ⟩

/-- Evaluation of `DominantSatakeBasis.u3SphericalHeckePoly q` at `β ∈ ℂˣ`:
`q² (β + β⁻¹) + (q - 1)`. -/
@[expose] def u3HeckeEval (q : ℂ) (β : ℂˣ) : ℂ :=
  (u3SphericalHeckePoly q).coeff 1 * (β : ℂ) +
    (u3SphericalHeckePoly q).coeff 0 +
    (u3SphericalHeckePoly q).coeff (-1) * ((β⁻¹ : ℂˣ) : ℂ)

/-- Explicit formula `u3HeckeEval q β = q² (β + β⁻¹) + (q - 1)`. -/
theorem u3HeckeEval_eq (q : ℂ) (β : ℂˣ) :
    u3HeckeEval q β = q ^ 2 * ((β : ℂ) + ((β⁻¹ : ℂˣ) : ℂ)) + (q - 1) := by
  simp only [u3HeckeEval, coeff_u3SphericalHeckePoly, ↓reduceIte,
    show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide, show (-1 : ℤ) ≠ 1 by decide]
  ring

/-- Relative Weyl invariance `u3HeckeEval q β⁻¹ = u3HeckeEval q β`. -/
@[scoped simp] theorem u3HeckeEval_inv (q : ℂ) (β : ℂˣ) :
    u3HeckeEval q β⁻¹ = u3HeckeEval q β := by
  rw [u3HeckeEval_eq, u3HeckeEval_eq, inv_inv]; ring

/-- **Inert Trivial CAP Macdonald–Cartier Value**: `u3HeckeEval q_v (q_v²) = q_v (q_v³ + 1)`. -/
theorem u3HeckeEval_trivial_eq (qv : ℂˣ) :
    u3HeckeEval (qv : ℂ) (qv ^ 2) = (qv : ℂ) * ((qv : ℂ) ^ 3 + 1) :=
  u3SphericalHeckePoly_trivial_deg qv

/-- **Inert Tempered Cartier–Macdonald Ramanujan Bound**: for `q_v > 1` and `‖β‖ = 1`,
`‖u3HeckeEval q_v β‖ ≤ 2 q_v² + q_v - 1`. -/
theorem norm_u3HeckeEval_le_of_tempered {qv : ℝ} (hqv : 1 < qv) {β : ℂˣ} (hβ : ‖(β : ℂ)‖ = 1) :
    ‖u3HeckeEval (qv : ℂ) β‖ ≤ 2 * qv ^ 2 + qv - 1 := by
  rw [u3HeckeEval_eq]
  have h1 : ‖(qv : ℂ) ^ 2 * ((β : ℂ) + ((β⁻¹ : ℂˣ) : ℂ))‖ ≤ 2 * qv ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ qv)]
    have hsum : ‖(β : ℂ) + ((β⁻¹ : ℂˣ) : ℂ)‖ ≤ 2 :=
      le_trans (norm_add_le _ _) (by rw [Units.val_inv_eq_inv_val, norm_inv, hβ]; norm_num)
    nlinarith [sq_nonneg qv]
  have h2 : ‖((qv : ℂ) - 1)‖ = qv - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  exact le_trans (norm_add_le _ _) (by linarith)

/-- **Inert Cartier–Macdonald Trichotomy Separation**: for `q_v > 1`, positive endoscopic CAP
(`β = q_v`) exceeds the tempered bound for all `q_v > 1`, negative endoscopic CAP (`β = -q_v`)
exceeds it for all `q_v > 2`, and trivial CAP (`β = q_v²`) exceeds both for all `q_v > 1`. -/
theorem inert_u3HeckeEval_trichotomy_separation {qv : ℝ} (hqv : 1 < qv) :
    let qU : ℂˣ := Units.mk0 (qv : ℂ) (Complex.ofReal_ne_zero.mpr (by linarith))
    u3HeckeEval (qv : ℂ) qU = ((qv ^ 3 + 2 * qv - 1 : ℝ) : ℂ) ∧
      u3HeckeEval (qv : ℂ) (-qU) = -((qv ^ 3 + 1 : ℝ) : ℂ) ∧
      2 * qv ^ 2 + qv - 1 < qv ^ 3 + 2 * qv - 1 ∧
      (2 < qv → 2 * qv ^ 2 + qv - 1 < qv ^ 3 + 1) ∧
      qv ^ 3 + 2 * qv - 1 < qv * (qv ^ 3 + 1) := by
  intro qU
  have hqne : (qv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hmul : (qv : ℂ) ^ 2 * (qv : ℂ)⁻¹ = (qv : ℂ) := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hqne, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [u3HeckeEval_eq, Units.val_inv_eq_inv_val]
    change (qv : ℂ) ^ 2 * ((qv : ℂ) + (qv : ℂ)⁻¹) + ((qv : ℂ) - 1) = _
    push_cast; linear_combination hmul
  · rw [u3HeckeEval_eq, Units.val_inv_eq_inv_val]
    change (qv : ℂ) ^ 2 * (-(qv : ℂ) + (-(qv : ℂ))⁻¹) + ((qv : ℂ) - 1) = _
    rw [inv_neg]; push_cast; linear_combination -hmul
  · have : 0 < qv * (qv - 1) ^ 2 := by positivity
    linarith
  · intro hgt2
    have : 0 < (qv - 2) * (qv - 1) * (qv + 1) := by positivity
    linarith
  · have h1 : 1 < qv ^ 3 := one_lt_pow₀ hqv (by decide)
    nlinarith

end HeckeBoundsAndInertBridge

/-! ### Section 3: Regular-Weight Exclusion of CAP Satake Profiles -/

section RegularWeightExclusion

/-- Parallel (one-dimensional / scalar-determinant) weight predicate `wt 0 = wt 1 = wt 2`. -/
@[expose] def IsParallelWeight3 (wt : Fin 3 → ℤ) : Prop :=
  wt 0 = wt 1 ∧ wt 1 = wt 2

/-- Strictly regular dominant algebraic weight predicate `wt 2 < wt 1 < wt 0` on `U(3)`. -/
@[expose] def IsStrictlyRegularWeight3 (wt : Fin 3 → ℤ) : Prop :=
  wt 2 < wt 1 ∧ wt 1 < wt 0

/-- Exact `U(3)` / `GL_3` Weyl dimension formula `((a₀ - a₁ + 1)(a₁ - a₂ + 1)(a₀ - a₂ + 2)) / 2`. -/
@[expose] def weylDim3 (wt : Fin 3 → ℤ) : ℤ :=
  ((wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2)) / 2

/-- Harish-Chandra infinitesimal character `(a₀ + 1, a₁, a₂ - 1)` of weight `wt = (a₀, a₁, a₂)`. -/
@[expose] def hcParam3 (wt : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![wt 0 + 1, wt 1, wt 2 - 1]

/-- Exact parity divisibility `2 ∣ (a₀ - a₁ + 1)(a₁ - a₂ + 1)(a₀ - a₂ + 2)`. -/
theorem two_dvd_weylDim3_num (wt : Fin 3 → ℤ) :
    (2 : ℤ) ∣ (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by
  let x : ℤ := wt 0 - wt 1 + 1
  let y : ℤ := wt 1 - wt 2 + 1
  rw [show (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) = x * y * (x + y) by
    dsimp [x, y]; ring]
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * y * (x + y), by rw [hk]; ring⟩
  · rcases Int.even_or_odd y with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨x * m * (x + y), by rw [hm]; ring⟩
    · exact ⟨x * y * (k + m + 1), by rw [hk, hm]; ring⟩

/-- Exact clearing of the factor `2` in `weylDim3`. -/
theorem two_mul_weylDim3 (wt : Fin 3 → ℤ) :
    2 * weylDim3 wt = (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) :=
  Int.mul_ediv_cancel' (two_dvd_weylDim3_num wt)

/-- Every dominant algebraic weight on `U(3)` satisfies `1 ≤ weylDim3 wt`, with equality iff `wt`
is parallel. -/
theorem weylDim3_pos_and_eq_one_iff {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    1 ≤ weylDim3 wt ∧ (weylDim3 wt = 1 ↔ IsParallelWeight3 wt) := by
  rcases hdom with ⟨h21, h10⟩
  have hmul := two_mul_weylDim3 wt
  have hx : 1 ≤ wt 0 - wt 1 + 1 := by omega
  have hy : 1 ≤ wt 1 - wt 2 + 1 := by omega
  have hz : 2 ≤ wt 0 - wt 2 + 2 := by omega
  have hxy : 1 ≤ (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) := by nlinarith
  have hprod_ge : 2 ≤ (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by nlinarith
  refine ⟨by omega, ⟨fun h1 ↦ ?_, fun ⟨h01, h12⟩ ↦ ?_⟩⟩
  · have hxy_le : (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) ≤ 1 := by nlinarith
    have hx1 : wt 0 - wt 1 + 1 = 1 := by nlinarith
    have hy1 : wt 1 - wt 2 + 1 = 1 := by nlinarith
    exact ⟨by omega, by omega⟩
  · have : (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) = 2 := by rw [h01, h12]; ring
    omega

/-- Every strictly regular algebraic weight on `U(3)` satisfies `8 ≤ weylDim3 wt`. -/
theorem eight_le_weylDim3_of_strictlyRegular {wt : Fin 3 → ℤ} (hreg : IsStrictlyRegularWeight3 wt) :
    8 ≤ weylDim3 wt := by
  rcases hreg with ⟨h21, h10⟩
  have hmul := two_mul_weylDim3 wt
  have hx : 2 ≤ wt 0 - wt 1 + 1 := by omega
  have hy : 2 ≤ wt 1 - wt 2 + 1 := by omega
  have hz : 4 ≤ wt 0 - wt 2 + 2 := by omega
  have hxy : 4 ≤ (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) := by nlinarith
  have hprod : 16 ≤ (wt 0 - wt 1 + 1) * (wt 1 - wt 2 + 1) * (wt 0 - wt 2 + 2) := by nlinarith
  omega

/-- Exact shift bridge `hcParam3 wt i + 1 = hodgeTateShift3 wt i`. -/
theorem hcParam3_add_one_eq_hodgeTateShift3 (wt : Fin 3 → ℤ) (i : Fin 3) :
    hcParam3 wt i + 1 = hodgeTateShift3 wt i := by
  fin_cases i
  · change (wt 0 + 1) + 1 = wt 0 + 2; omega
  · rfl
  · change (wt 2 - 1) + 1 = wt 2; omega

/-- Strict regularity is equivalent to consecutive shifted Hodge–Tate gaps being at least `2`. -/
theorem isStrictlyRegularWeight3_iff_htGaps_ge_two (wt : Fin 3 → ℤ) :
    IsStrictlyRegularWeight3 wt ↔
      2 ≤ hodgeTateShift3 wt 0 - hodgeTateShift3 wt 1 ∧
        2 ≤ hodgeTateShift3 wt 1 - hodgeTateShift3 wt 2 := by
  simp only [IsStrictlyRegularWeight3, hodgeTateShift3_zero, hodgeTateShift3_one,
    hodgeTateShift3_two]
  omega

/-- Infinitesimal-character compatibility for trivial CAP `ψ = χ ⊠ Sym²(SL_2)`. -/
@[expose] def MatchesTrivialCAPInfChar (wt : Fin 3 → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (m : ℤ), hcParam3 wt ∘ σ = ![m + 1, m, m - 1]

/-- Infinitesimal-character compatibility for endoscopic CAP `ψ = χ₁ ⊠ Sym¹(SL_2) ⊕ χ₂`. -/
@[expose] def MatchesEndoscopicCAPInfChar (wt : Fin 3 → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (m n : ℤ), hcParam3 wt ∘ σ = ![m + 1, m, n]

/-- Archimedean weight compatibility for a `RogawskiPacketType` at weight `wt` on `U(3)`. -/
@[expose] def IsWeightCompatiblePacket (wt : Fin 3 → ℤ) : RogawskiPacketType → Prop
  | .genericTempered => IsDominantWeight3 wt
  | .endoscopicTempered => IsDominantWeight3 wt
  | .endoscopicCAP => IsDominantWeight3 wt ∧ MatchesEndoscopicCAPInfChar wt
  | .trivialCAP => IsDominantWeight3 wt ∧ MatchesTrivialCAPInfChar wt

/-- **Type `(1, 1, 1)` Infinitesimal Character Characterization**: for dominant `wt`,
`MatchesTrivialCAPInfChar wt ↔ IsParallelWeight3 wt`. -/
theorem matchesTrivialCAPInfChar_iff_parallel {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    MatchesTrivialCAPInfChar wt ↔ IsParallelWeight3 wt := by
  rcases hdom with ⟨h21, h10⟩
  constructor
  · rintro ⟨σ, m, hσ⟩
    have h0 : hcParam3 wt (σ 0) = m + 1 := congrFun hσ 0
    have h1 : hcParam3 wt (σ 1) = m := congrFun hσ 1
    have h2 : hcParam3 wt (σ 2) = m - 1 := congrFun hσ 2
    have hlt01 : hcParam3 wt 1 < hcParam3 wt 0 := by simp [hcParam3]; omega
    have hlt12 : hcParam3 wt 2 < hcParam3 wt 1 := by simp [hcParam3]; omega
    have hσ0 : σ 0 = 0 := by
      have hle0 : hcParam3 wt 0 ≤ hcParam3 wt (σ 0) := by
        rw [h0]
        rcases perm_fin3_mem_values (hcParam3 wt) σ 0 with h | h | h <;> rw [h] <;> omega
      rcases fin3_cases (σ 0) with h | h | h <;> first | exact h | (rw [h] at hle0; omega)
    have hσ2 : σ 2 = 2 := by
      have hge2 : hcParam3 wt (σ 2) ≤ hcParam3 wt 2 := by
        rw [h2]
        rcases perm_fin3_mem_values (hcParam3 wt) σ 2 with h | h | h <;> rw [h] <;> omega
      rcases fin3_cases (σ 2) with h | h | h <;> first | exact h | (rw [h] at hge2; omega)
    have hσ1 : σ 1 = 1 :=
      (perm_fin3_mid_and_pair (by rw [hσ0]; decide) (by rw [hσ2]; decide)).1
    rw [hσ0] at h0; rw [hσ1] at h1; rw [hσ2] at h2
    change wt 0 + 1 = m + 1 at h0; change wt 1 = m at h1; change wt 2 - 1 = m - 1 at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨h01, h12⟩
    refine ⟨Equiv.refl _, wt 1, funext fun i ↦ ?_⟩
    fin_cases i
    · change wt 0 + 1 = wt 1 + 1; omega
    · rfl
    · change wt 2 - 1 = wt 1 - 1; omega

/-- **Type `(2, 1)` CAP Infinitesimal Character Characterization**: for dominant `wt`,
`MatchesEndoscopicCAPInfChar wt ↔ ¬ IsStrictlyRegularWeight3 wt`. -/
theorem matchesEndoscopicCAPInfChar_iff_not_strictlyRegular {wt : Fin 3 → ℤ}
    (hdom : IsDominantWeight3 wt) :
    MatchesEndoscopicCAPInfChar wt ↔ ¬ IsStrictlyRegularWeight3 wt := by
  rcases hdom with ⟨h21, h10⟩
  constructor
  · rintro ⟨σ, m, n, hσ⟩ ⟨hs21, hs10⟩
    have h0 : hcParam3 wt (σ 0) = m + 1 := congrFun hσ 0
    have h1 : hcParam3 wt (σ 1) = m := congrFun hσ 1
    have hdiff : hcParam3 wt (σ 0) - hcParam3 wt (σ 1) = 1 := by rw [h0, h1]; ring
    have hne : σ 0 ≠ σ 1 := fun heq ↦ absurd (σ.injective heq) (by decide)
    rcases fin3_cases (σ 0) with hs0 | hs0 | hs0 <;>
      rcases fin3_cases (σ 1) with hs1 | hs1 | hs1 <;>
      (first
        | exact hne (hs0.trans hs1.symm)
        | (rw [hs0, hs1] at hdiff; simp [hcParam3] at hdiff; omega))
  · intro hnotreg
    have hcase : wt 0 = wt 1 ∨ wt 1 = wt 2 := by
      by_contra h
      exact hnotreg ⟨lt_of_le_of_ne h21 fun e ↦ h (Or.inr e.symm),
        lt_of_le_of_ne h10 fun e ↦ h (Or.inl e.symm)⟩
    rcases hcase with h01 | h12
    · refine ⟨Equiv.refl _, wt 1, wt 2 - 1, funext fun i ↦ ?_⟩
      fin_cases i
      · change wt 0 + 1 = wt 1 + 1; omega
      · rfl
      · rfl
    · refine ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1, wt 2 - 1, wt 0 + 1,
        funext fun i ↦ ?_⟩
      fin_cases i
      · change hcParam3 wt 1 = wt 2 - 1 + 1; simp [hcParam3]; omega
      · rfl
      · rfl

/-- **Non-Parallel Weight Exclusion of Type `(1, 1, 1)` CAP**: `wt 2 < wt 0` implies
`1 < weylDim3 wt` and excludes trivial CAP packets. -/
theorem nonParallel_excludes_trivialCAP {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt)
    (hnp : wt 2 < wt 0) :
    1 < weylDim3 wt ∧ ¬ IsWeightCompatiblePacket wt .trivialCAP := by
  have ⟨hpos, h1iff⟩ := weylDim3_pos_and_eq_one_iff hdom
  have hnotpar : ¬ IsParallelWeight3 wt := fun ⟨h01, h12⟩ ↦ by omega
  exact ⟨by have hne : weylDim3 wt ≠ 1 := fun h ↦ hnotpar (h1iff.mp h); omega,
    fun ⟨_, htriv⟩ ↦ hnotpar ((matchesTrivialCAPInfChar_iff_parallel hdom).mp htriv)⟩

/-- **Regular-Weight Exclusion of All CAP Satake Profiles (Rogawski §14.6 / Bellaïche–Chenevier
§2.2)**: strict regularity `wt 2 < wt 1 < wt 0` forces `8 ≤ weylDim3 wt`, excludes both CAP
types, forces every compatible packet to be tempered, and enforces the Ramanujan bound. -/
theorem strictlyRegular_excludes_all_CAP_packets {wt : Fin 3 → ℤ}
    (hreg : IsStrictlyRegularWeight3 wt) :
    8 ≤ weylDim3 wt ∧
      ¬ IsWeightCompatiblePacket wt .endoscopicCAP ∧
      ¬ IsWeightCompatiblePacket wt .trivialCAP ∧
      (∀ t : RogawskiPacketType, IsWeightCompatiblePacket wt t → t.isTempered) ∧
      (∀ (q r : ℝ) (t : RogawskiPacketType) (α : Fin 3 → ℂˣ),
        IsWeightCompatiblePacket wt t → HasRogawskiSatakeProfile q r t α →
        IsTemperedSatake3 r α ∧ ‖heckeElem1 α‖ ≤ 3 * r ∧ satakeSpectralRadius α = r) := by
  have hdom : IsDominantWeight3 wt := ⟨hreg.1.le, hreg.2.le⟩
  have hno_endo : ¬ IsWeightCompatiblePacket wt .endoscopicCAP :=
    fun ⟨_, he⟩ ↦ (matchesEndoscopicCAPInfChar_iff_not_strictlyRegular hdom).mp he hreg
  have hno_triv : ¬ IsWeightCompatiblePacket wt .trivialCAP :=
    (nonParallel_excludes_trivialCAP hdom (lt_trans hreg.1 hreg.2)).2
  refine ⟨eight_le_weylDim3_of_strictlyRegular hreg, hno_endo, hno_triv, fun t ht ↦ ?_,
    fun q r t α hcomp hprof ↦ ?_⟩
  · cases t <;> trivial
  · cases t <;>
      (first
        | exact ⟨hprof, (norm_heckeElem1_and_two_le_of_tempered hprof).1,
            (satakeSpectralRadius_and_minNorm_of_tempered hprof).1⟩
        | exact absurd hcomp hno_endo
        | exact absurd hcomp hno_triv)

end RegularWeightExclusion

/-! ### Section 4: Determinant-Character Sign-Flip Separation and Global Multiplicity Parity -/

section DetSignFlipSeparation

/-- Determinant-character twist `α ↦ (c · α₀, c · α₁, c · α₂)` by `χ ∘ det`. -/
@[expose] def detTwistSatake3 {R : Type*} [CommRing R] (c : Rˣ) (α : Fin 3 → Rˣ) : Fin 3 → Rˣ :=
  fun i ↦ c * α i

/-- Quadratic determinant sign-flip twist `α ↦ (-α₀, -α₁, -α₂)` by `η ∘ det`. -/
@[expose] def signFlipSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : Fin 3 → Rˣ :=
  detTwistSatake3 (-1) α

/-- Endoscopic `U(2)`-block sign flip `![α₀, α₁, α₂] ↦ ![-α₀, α₁, -α₂]`. -/
@[expose] def endoBlockSignFlip {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : Fin 3 → Rˣ :=
  ![-α 0, α 1, -α 2]

/-- Pointwise evaluation of `detTwistSatake3`. -/
@[scoped simp] theorem detTwistSatake3_apply {R : Type*} [CommRing R] (c : Rˣ) (α : Fin 3 → Rˣ)
    (i : Fin 3) : detTwistSatake3 c α i = c * α i := rfl

/-- Twisting by the trivial determinant character `1` acts as the identity. -/
@[scoped simp] theorem detTwistSatake3_one {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    detTwistSatake3 1 α = α := by
  funext i; simp [detTwistSatake3]

/-- Composition law for determinant-character twists on Satake parameters. -/
theorem detTwistSatake3_mul {R : Type*} [CommRing R] (c₁ c₂ : Rˣ) (α : Fin 3 → Rˣ) :
    detTwistSatake3 c₁ (detTwistSatake3 c₂ α) = detTwistSatake3 (c₁ * c₂) α := by
  funext i; simp [detTwistSatake3, mul_assoc]

/-- Involutivity of the quadratic determinant sign flip `signFlipSatake3`. -/
@[scoped simp] theorem signFlipSatake3_involutive {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    signFlipSatake3 (signFlipSatake3 α) = α := by
  rw [signFlipSatake3, signFlipSatake3, detTwistSatake3_mul,
    show (-1 : Rˣ) * (-1 : Rˣ) = 1 by apply Units.ext; simp, detTwistSatake3_one]

/-- Transformation of `(e₁, e₂, e₃)` under a determinant-character twist `detTwistSatake3 c`. -/
theorem heckeElems_detTwistSatake3 {R : Type*} [CommRing R] (c : Rˣ) (α : Fin 3 → Rˣ) :
    heckeElem1 (detTwistSatake3 c α) = (c : R) * heckeElem1 α ∧
      heckeElem2 (detTwistSatake3 c α) = (c : R) ^ 2 * heckeElem2 α ∧
      heckeElem3 (detTwistSatake3 c α) = c ^ 3 * heckeElem3 α := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [heckeElem1_eq_sum, Fin.sum_univ_three, detTwistSatake3_apply, Units.val_mul]; ring
  · change (c : R) * (α 0 : R) * ((c : R) * (α 1 : R)) +
        (c : R) * (α 0 : R) * ((c : R) * (α 2 : R)) +
        (c : R) * (α 1 : R) * ((c : R) * (α 2 : R)) =
      (c : R) ^ 2 * ((α 0 : R) * (α 1 : R) + (α 0 : R) * (α 2 : R) + (α 1 : R) * (α 2 : R))
    ring
  · apply Units.ext
    simp only [heckeElem3_eq_prod, Fin.prod_univ_three, detTwistSatake3_apply, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring

/-- Under `signFlipSatake3`, `e₁` and `e₃` negate while `e₂` is invariant. -/
theorem heckeElems_signFlipSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem1 (signFlipSatake3 α) = -heckeElem1 α ∧
      heckeElem2 (signFlipSatake3 α) = heckeElem2 α ∧
      heckeElem3 (signFlipSatake3 α) = -heckeElem3 α := by
  have h := heckeElems_detTwistSatake3 (-1 : Rˣ) α
  refine ⟨by simpa [signFlipSatake3] using h.1, by simpa [signFlipSatake3] using h.2.1,
    Units.ext ?_⟩
  have h3 := congrArg Units.val h.2.2
  simp only [signFlipSatake3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h3 ⊢
  linear_combination h3

/-- Exact composition formula `satakePoly3 (detTwistSatake3 c α) = (satakePoly3 α).comp (c X)`. -/
theorem satakePoly3_detTwistSatake3 {R : Type*} [CommRing R] (c : Rˣ) (α : Fin 3 → Rˣ) :
    satakePoly3 (detTwistSatake3 c α) = (satakePoly3 α).comp (C (c : R) * X) := by
  have ⟨h1, h2, h3⟩ := heckeElems_detTwistSatake3 c α
  rw [satakePoly3_expand, satakePoly3_expand, h1, h2, h3]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp, Units.val_mul,
    Units.val_pow_eq_pow_val, map_mul, map_pow]
  ring

/-- **Determinant Sign-Flip Non-Invariance**: over any nontrivial commutative ring `R` in which `2`
is not a zero divisor, `satakePoly3 (signFlipSatake3 α) ≠ satakePoly3 α`. -/
theorem satakePoly3_signFlipSatake3_ne_self {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) (α : Fin 3 → Rˣ) :
    satakePoly3 (signFlipSatake3 α) ≠ satakePoly3 α := by
  intro heq
  have hc3 := congrArg (fun P : Polynomial R ↦ P.coeff 3) heq
  rw [(coeff_satakePoly3_one_two_three _).2.2, (coeff_satakePoly3_one_two_three _).2.2,
    (heckeElems_signFlipSatake3 α).2.2] at hc3
  simp only [Units.val_neg, neg_neg] at hc3
  exact Units.ne_zero (heckeElem3 α) (h2 _ (by linear_combination hc3))

/-- **Inert Standard vs. Unstable Sign-Flipped Base Change**: determinant `+1` and root `1` vs.
determinant `-1` and root `-1`. -/
theorem inertBaseChange_vs_signFlip_det_and_root {R : Type*} [CommRing R] (β : Rˣ) :
    heckeElem3 (satakeBaseChangeDiag 3 ![β]) = 1 ∧
      (satakePoly3 (satakeBaseChangeDiag 3 ![β])).eval 1 = 0 ∧
      heckeElem3 (signFlipSatake3 (satakeBaseChangeDiag 3 ![β])) = -1 ∧
      (satakePoly3 (signFlipSatake3 (satakeBaseChangeDiag 3 ![β]))).eval (-1) = 0 := by
  have hdet : heckeElem3 (satakeBaseChangeDiag 3 ![β]) = 1 := by
    rw [satakeBaseChangeDiag_three_eq, heckeElem3_eq_prod, Fin.prod_univ_three]; simp
  have hev1 : (satakePoly3 (satakeBaseChangeDiag 3 ![β])).eval 1 = 0 := by
    rw [satakeBaseChangeDiag_three_eq, eval_satakePoly3]; simp
  refine ⟨hdet, hev1, by rw [(heckeElems_signFlipSatake3 _).2.2, hdet], ?_⟩
  rw [signFlipSatake3, satakePoly3_detTwistSatake3, Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Units.val_neg,
    Units.val_one, neg_mul, one_mul, neg_neg]
  exact hev1

/-- **Determinant-Twist Stability of the Rogawski Trichotomy**: twisting by `c ∈ ℂˣ` preserves
all three Satake profiles while scaling `r ↦ ‖c‖ · r`. -/
theorem detTwistSatake3_preserves_trichotomy {q r : ℝ} (c : ℂˣ) (α : Fin 3 → ℂˣ) :
    (IsTemperedSatake3 r α → IsTemperedSatake3 (‖(c : ℂ)‖ * r) (detTwistSatake3 c α)) ∧
      (IsEndoscopicCAPSatake3 q r α →
        IsEndoscopicCAPSatake3 q (‖(c : ℂ)‖ * r) (detTwistSatake3 c α)) ∧
      (IsTrivialCAPSatake3 q r α →
        IsTrivialCAPSatake3 q (‖(c : ℂ)‖ * r) (detTwistSatake3 c α)) := by
  refine ⟨fun ht i ↦ by rw [detTwistSatake3_apply, Units.val_mul, norm_mul, ht i], ?_, ?_⟩
  · rintro ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
    refine ⟨σ, c * γ, c * δ, by simp [hγ], by simp [hδ], ?_, ?_, ?_⟩
    · simp only [detTwistSatake3_apply, Units.val_mul, h0]; ring
    · simp only [detTwistSatake3_apply, Units.val_mul, h1]
    · simp only [detTwistSatake3_apply, Units.val_mul, h2]; ring
  · rintro ⟨σ, γ, hγ, h0, h1, h2⟩
    refine ⟨σ, c * γ, by simp [hγ], ?_, ?_, ?_⟩
    · simp only [detTwistSatake3_apply, Units.val_mul, h0]; ring
    · simp only [detTwistSatake3_apply, Units.val_mul, h1]
    · simp only [detTwistSatake3_apply, Units.val_mul, h2]; ring

/-- **Unitary Determinant-Character Separation of Tempered vs. CAP**: for `q > 1`, `r > 0`, and
any unitary twist `‖u‖ = 1`, `detTwistSatake3 u α_t` remains separated from both CAP profiles in
`satakePoly3` and in `heckeElem1` (for all `q > 1` against trivial CAP and `q ≥ 14` against
endoscopic CAP). -/
theorem unitary_detTwist_separation_of_tempered_and_CAP {q r : ℝ} (hq : 1 < q) (hr : 0 < r)
    {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) {α_t α_e α_c : Fin 3 → ℂˣ}
    (ht : IsTemperedSatake3 r α_t)
    (he : IsEndoscopicCAPSatake3 q r α_e)
    (hc : IsTrivialCAPSatake3 q r α_c) :
    satakePoly3 (detTwistSatake3 u α_t) ≠ satakePoly3 α_e ∧
      satakePoly3 (detTwistSatake3 u α_t) ≠ satakePoly3 α_c ∧
      (q - 1) ^ 2 / q * r ≤ ‖heckeElem1 α_c - heckeElem1 (detTwistSatake3 u α_t)‖ ∧
      (14 ≤ q →
        (Real.sqrt q + (Real.sqrt q)⁻¹ - 4) * r ≤
          ‖heckeElem1 α_e - heckeElem1 (detTwistSatake3 u α_t)‖) := by
  have ht' : IsTemperedSatake3 r (detTwistSatake3 u α_t) := by
    simpa [hu, one_mul] using (detTwistSatake3_preserves_trichotomy (q := q) u α_t).1 ht
  have hpoly := satakePoly3_ne_of_different_profile hq hr ht' he hc
  exact ⟨hpoly.1, hpoly.2.1, (norm_heckeElem1_trivialCAP_separation hq hr ht' he hc).2.1,
    fun h14 ↦ (norm_heckeElem1_endoscopicCAP_gap_tempered h14 hr ht' he).2.1⟩

/-- **Endoscopic `U(2)`-Block Sign-Flip Trace Separation**: on `![q_v, 1, q_v⁻¹]`,
`endoBlockSignFlip` preserves `heckeElem3`, separates `heckeElem1` by `2 (q_v + q_v⁻¹) > 4`, and
sums the two traces to `2`. -/
theorem endoBlockSignFlip_preserves_det_and_separates_trace {qv : ℝ} (hqv : 1 < qv) :
    let qU : ℂˣ := Units.mk0 (qv : ℂ) (Complex.ofReal_ne_zero.mpr (by linarith))
    let α_pos : Fin 3 → ℂˣ := satakeBaseChangeDiag 3 ![qU]
    let α_neg : Fin 3 → ℂˣ := endoBlockSignFlip α_pos
    heckeElem3 α_neg = heckeElem3 α_pos ∧
      heckeElem1 α_pos - heckeElem1 α_neg = 2 * ((qv + qv⁻¹ : ℝ) : ℂ) ∧
      heckeElem1 α_pos + heckeElem1 α_neg = 2 ∧
      (4 : ℝ) < ‖heckeElem1 α_pos - heckeElem1 α_neg‖ := by
  intro qU α_pos α_neg
  have hqv0 : 0 < qv := by linarith
  have hpos_eq : α_pos = ![qU, 1, qU⁻¹] := satakeBaseChangeDiag_three_eq qU
  have hneg_eq : α_neg = ![-qU, 1, -(qU⁻¹)] := by
    simp only [α_neg, endoBlockSignFlip, hpos_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hqinv : ((qU⁻¹ : ℂˣ) : ℂ) = (qv : ℂ)⁻¹ := Units.val_inv_eq_inv_val qU
  have hdet : heckeElem3 α_neg = heckeElem3 α_pos := by
    rw [hpos_eq, hneg_eq, heckeElem3_eq_prod, heckeElem3_eq_prod, Fin.prod_univ_three,
      Fin.prod_univ_three]
    apply Units.ext; simp
  have he1_pos : heckeElem1 α_pos = (qv : ℂ) + 1 + (qv : ℂ)⁻¹ := by
    rw [hpos_eq, heckeElem1_eq_sum, Fin.sum_univ_three]; simp [hqinv, qU]
  have he1_neg : heckeElem1 α_neg = -(qv : ℂ) + 1 - (qv : ℂ)⁻¹ := by
    rw [hneg_eq, heckeElem1_eq_sum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Units.val_neg, Units.val_one, hqinv]
    change -(qv : ℂ) + 1 + -(qv : ℂ)⁻¹ = _; ring
  have hdiff : heckeElem1 α_pos - heckeElem1 α_neg = 2 * ((qv + qv⁻¹ : ℝ) : ℂ) := by
    rw [he1_pos, he1_neg, Complex.ofReal_add, Complex.ofReal_inv]; ring
  have h4 : (4 : ℝ) < ‖heckeElem1 α_pos - heckeElem1 α_neg‖ := by
    rw [show heckeElem1 α_pos - heckeElem1 α_neg = ((2 * (qv + qv⁻¹) : ℝ) : ℂ) by
        rw [hdiff]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsq : 0 < (qv - 1) ^ 2 / qv := by positivity
    have hid : qv + qv⁻¹ - 2 = (qv - 1) ^ 2 / qv := by field_simp [hqv0.ne']; ring
    linarith
  exact ⟨hdet, hdiff, by rw [he1_pos, he1_neg]; ring, h4⟩

/-- Subset local sign flip negating `ε k` for `k ∈ S` and leaving `k ∉ S` fixed. -/
@[expose] def flipPlacesSign {r : ℕ} (S : Finset (Fin r)) (ε : Fin r → ℤˣ) : Fin r → ℤˣ :=
  fun k ↦ if k ∈ S then -ε k else ε k

/-- Flipping local signs on `S ⊆ Fin r` multiplies the global sign product by `(-1) ^ S.card`. -/
theorem prod_flipPlacesSign {r : ℕ} (S : Finset (Fin r)) (ε : Fin r → ℤˣ) :
    (∏ k : Fin r, flipPlacesSign S ε k) = (-1 : ℤˣ) ^ S.card * ∏ k : Fin r, ε k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [flipPlacesSign]
  | insert a T ha ih =>
    have hrest :
        (∏ k ∈ Finset.univ.erase a, flipPlacesSign (insert a T) ε k) =
          ∏ k ∈ Finset.univ.erase a, flipPlacesSign T ε k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [flipPlacesSign, Finset.ne_of_mem_erase hk]
    have hstep :
        (∏ k : Fin r, flipPlacesSign (insert a T) ε k) =
          (-1 : ℤˣ) * ∏ k : Fin r, flipPlacesSign T ε k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), hrest,
        ← Finset.mul_prod_erase Finset.univ (flipPlacesSign T ε) (Finset.mem_univ a)]
      apply Units.ext; simp [flipPlacesSign, ha]
    rw [hstep, ih, Finset.card_insert_of_notMem ha, pow_succ']
    apply Units.ext; simp

/-- **Rogawski Single-Place Generic vs. Non-Tempered Sign-Flip Separation**:
`m(εGlob, ε) + m(εGlob, flipPlaceSign i ε) = 1`. -/
theorem rogawskiMultiplicity_flip_single_add_eq_one {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ)
    (i : Fin r) :
    rogawskiMultiplicity εGlob ε + rogawskiMultiplicity εGlob (flipPlaceSign i ε) = 1 :=
  rogawskiMultiplicity_add_eq_one_of_prod_neg εGlob ε (flipPlaceSign i ε) (prod_flipPlaceSign i ε)

/-- **Even-Subset vs. Odd-Subset Rogawski Multiplicity Parity**: even sign-flip subsets preserve
`rogawskiMultiplicity`, while odd sign-flip subsets toggle it between `0` and `1`. -/
theorem rogawskiMultiplicity_flipPlaces_parity {r : ℕ} (εGlob : ℤˣ) (S : Finset (Fin r))
    (ε : Fin r → ℤˣ) :
    (Even S.card → rogawskiMultiplicity εGlob (flipPlacesSign S ε) = rogawskiMultiplicity εGlob ε) ∧
      (Odd S.card →
        rogawskiMultiplicity εGlob ε + rogawskiMultiplicity εGlob (flipPlacesSign S ε) = 1) := by
  refine ⟨fun heven ↦ rogawskiMultiplicity_eq_of_prod_eq εGlob _ _ ?_,
    fun hodd ↦ rogawskiMultiplicity_add_eq_one_of_prod_neg εGlob _ _ ?_⟩
  · rw [prod_flipPlacesSign, heven.neg_one_pow, one_mul]
  · rw [prod_flipPlacesSign, hodd.neg_one_pow]; apply Units.ext; simp

/-- **Definite `U(3)` vs. Picard `U(2, 1)` Unramified Sign Pinning**: the relative Kottwitz sign
is `+1`, and unramifiedness away from `i_∞` pins `ε i_∞ = εGlob` and forbids its sign flip. -/
theorem definite_vs_picard_sign_pinning {r : ℕ} (εGlob : ℤˣ) (i_inf : Fin r) (ε : Fin r → ℤˣ)
    (hunram : ∀ k : Fin r, k ≠ i_inf → ε k = 1) :
    relKottwitzSign (oddQuasiSplitSig 1) (definiteSig 3) = 1 ∧
      (rogawskiMultiplicity εGlob ε = 1 ↔ ε i_inf = εGlob) ∧
      (ε i_inf = εGlob → rogawskiMultiplicity εGlob (flipPlaceSign i_inf ε) = 0) := by
  have hprod : (∏ k : Fin r, ε k) = ε i_inf := by
    rw [← Finset.mul_prod_erase Finset.univ ε (Finset.mem_univ i_inf),
      Finset.prod_eq_one fun k hk ↦ hunram k (Finset.ne_of_mem_erase hk), mul_one]
  have hiff : rogawskiMultiplicity εGlob ε = 1 ↔ ε i_inf = εGlob := by
    rw [rogawskiMultiplicity_eq_one_iff, hprod]
  refine ⟨relKottwitzSign_odd_eq_one 1 (isFixedRankSig_definiteSig 3), hiff, fun heq ↦ ?_⟩
  have hsum := rogawskiMultiplicity_flip_single_add_eq_one εGlob ε i_inf
  have hm1 := hiff.mpr heq
  omega

/-- Local Frobenius `CubicTraceTriple` on `Multiplicative ℤ` attached to `α : Fin 3 → ℂˣ`. -/
@[expose] def satakeFrobTriple (α : Fin 3 → ℂˣ) : CubicTraceTriple (Multiplicative ℤ) ℂ :=
  cubicOfMatrixHom
    { toFun := fun g ↦ (frobDiagGL3 (fun i ↦ α i ^ g.toAdd)).val
      map_one' := by ext i j; simp [frobDiagGL3_val]
      map_mul' := fun g₁ g₂ ↦ by
        ext i j
        simp only [frobDiagGL3_val, Matrix.diagonal_mul_diagonal, toAdd_mul, _root_.zpow_add,
          Units.val_mul] }

/-- Two-dimensional Arthur `SL_2`-ladder `QuadraticTracePair` on `Multiplicative ℤ` attached to
`q > 0` and `γ ∈ ℂˣ`. -/
@[expose] def endoscopicSL2QuadPair {q : ℝ} (hq : 0 < q) (γ : ℂˣ) :
    QuadraticTracePair (Multiplicative ℤ) ℂ :=
  let sU : ℂˣ := Units.mk0 (Real.sqrt q : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')
  quadOfMatrixHom
    { toFun := fun g ↦
        Matrix.diagonal ![(((sU * γ) ^ g.toAdd : ℂˣ) : ℂ), (((sU⁻¹ * γ) ^ g.toAdd : ℂˣ) : ℂ)]
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
        fin_cases i <;> simp [toAdd_mul, _root_.zpow_add] }

/-- **Local Endoscopic CAP Splitting of `CubicTraceTriple`**: an endoscopic CAP triple splits
identically as `endoscopicCubicSplit (endoscopicSL2QuadPair hq γ) χ` with matching
`cubicCharpoly` factorization. -/
theorem endoscopicCAP_frobTriple_eq_endoscopicSplit {q r : ℝ} (hq : 0 < q) {α : Fin 3 → ℂˣ}
    (h : IsEndoscopicCAPSatake3 q r α) :
    ∃ (γ δ : ℂˣ), ‖(γ : ℂ)‖ = r ∧ ‖(δ : ℂ)‖ = r ∧
      let χ : Multiplicative ℤ →* ℂ :=
        { toFun := fun g ↦ ((δ ^ g.toAdd : ℂˣ) : ℂ)
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [toAdd_mul, _root_.zpow_add] }
      satakeFrobTriple α = endoscopicCubicSplit (endoscopicSL2QuadPair hq γ) χ ∧
        ∀ g : Multiplicative ℤ,
          cubicCharpoly (satakeFrobTriple α) g =
            quadCharpoly (endoscopicSL2QuadPair hq γ) g * (X - C (χ g)) := by
  rcases h with ⟨σ, γ, δ, hγ, hδ, h0, h1, h2⟩
  let sU : ℂˣ := Units.mk0 (Real.sqrt q : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')
  let χ : Multiplicative ℤ →* ℂ :=
    { toFun := fun g ↦ ((δ ^ g.toAdd : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [toAdd_mul, _root_.zpow_add] }
  have hα0 : α (σ 0) = sU * γ := Units.ext (by simpa [sU] using h0)
  have hα1 : α (σ 1) = δ := Units.ext h1
  have hα2 : α (σ 2) = sU⁻¹ * γ := Units.ext (by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]; simpa [sU] using h2)
  have htr_eq : (satakeFrobTriple α).trace1 =
      (endoscopicCubicSplit (endoscopicSL2QuadPair hq γ) χ).trace1 := by
    funext g
    change Matrix.trace (frobDiagGL3 (fun i ↦ α i ^ g.toAdd)).val =
      (endoscopicSL2QuadPair hq γ).trace g + χ g
    rw [trace_frobDiagGL3, ← heckeElem1_comp_perm (fun i ↦ α i ^ g.toAdd) σ, heckeElem1_eq_sum,
      Fin.sum_univ_three]
    change ((α (σ 0) ^ g.toAdd : ℂˣ) : ℂ) + ((α (σ 1) ^ g.toAdd : ℂˣ) : ℂ) +
        ((α (σ 2) ^ g.toAdd : ℂˣ) : ℂ) =
      Matrix.trace (Matrix.diagonal
        ![(((sU * γ) ^ g.toAdd : ℂˣ) : ℂ), (((sU⁻¹ * γ) ^ g.toAdd : ℂˣ) : ℂ)]) +
        ((δ ^ g.toAdd : ℂˣ) : ℂ)
    rw [hα0, hα1, hα2, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hEq : satakeFrobTriple α = endoscopicCubicSplit (endoscopicSL2QuadPair hq γ) χ :=
    ext_of_isNewtonCubicTriple (isNewtonCubicTriple_ofMatrixHom _)
      (isNewtonCubic_endoscopicSplit (isQuadraticPseudorep_ofMatrixHom _) χ) htr_eq
  exact ⟨γ, δ, hγ, hδ, hEq, fun g ↦ by rw [hEq, cubicCharpoly_endoscopicSplit]⟩

end DetSignFlipSeparation

/-! ### Section 5: Hypothesis-Sharpness Theorems and Ground Verifications -/

section Sharpness

/-- **Sharpness of `1 < q`**: at `q = 1`, `r = 1`, all three Satake profiles coincide on `1`. -/
theorem exists_all_profiles_coincide_at_q_one :
    ∃ α : Fin 3 → ℂˣ,
      IsTemperedSatake3 1 α ∧ IsEndoscopicCAPSatake3 1 1 α ∧ IsTrivialCAPSatake3 1 1 α := by
  refine ⟨1, fun _ ↦ by simp, ⟨Equiv.refl _, 1, 1, by simp, by simp, ?_, ?_, ?_⟩,
    ⟨Equiv.refl _, 1, by simp, ?_, ?_, ?_⟩⟩
  all_goals simp

/-- **Sharpness of `14 ≤ q` for `heckeElem1`-Only Endoscopic Separation**: at `q = 4`, `r = 1`,
the endoscopic CAP triple `![2, -1, 1/2]` satisfies `‖heckeElem1 α‖ = 3/2 ≤ 3`. -/
theorem exists_endoscopicCAP_trace_le_tempered_bound_at_small_q :
    ∃ α : Fin 3 → ℂˣ,
      IsEndoscopicCAPSatake3 4 1 α ∧ ‖heckeElem1 α‖ ≤ 3 := by
  let twoC : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨![twoC, -1, twoC⁻¹],
    ⟨Equiv.refl _, 1, -1, by simp, by simp, by simp [hsq4, twoC], by simp, ?_⟩, ?_⟩
  · rw [hsq4]; change ((twoC⁻¹ : ℂˣ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) * 1
    rw [Units.val_inv_eq_inv_val]; simp [twoC]
  · rw [heckeElem1_eq_sum, Fin.sum_univ_three]
    have heq : ((twoC : ℂ) + (-1 : ℂ) + ((twoC⁻¹ : ℂˣ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val]; change (2 : ℂ) + (-1 : ℂ) + (2 : ℂ)⁻¹ = ((3 / 2 : ℝ) : ℂ)
      push_cast; norm_num
    change ‖(twoC : ℂ) + (-1 : ℂ) + ((twoC⁻¹ : ℂˣ) : ℂ)‖ ≤ 3
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num

/-- **Sharpness of `2 < q_v` for Inert Negative Endoscopic CAP**: at `q_v = 2`, `β = -2` has
`‖u3HeckeEval 2 (-2)‖ = 9 = 2 · 2² + 2 - 1`. -/
theorem exists_inert_endoscopicCAP_neg_eq_tempered_bound_at_two :
    ∃ β : ℂˣ,
      IsEndoscopicCAPSatake3 ((2 : ℝ) ^ 2) 1 (satakeBaseChangeDiag 3 ![β]) ∧
        ‖u3HeckeEval (2 : ℂ) β‖ = 2 * (2 : ℝ) ^ 2 + 2 - 1 := by
  let negTwoC : ℂˣ := Units.mk0 (-2 : ℂ) (by norm_num)
  refine ⟨negTwoC, ?_, ?_⟩
  · rw [inertBaseChange_isEndoscopicCAP_iff (by norm_num : (1 : ℝ) < 2)]
    exact Or.inr (Or.inl (by simp [negTwoC]))
  · have hq := (inert_u3HeckeEval_trichotomy_separation (by norm_num : (1 : ℝ) < 2)).2.1
    rw [show negTwoC = -(Units.mk0 ((2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (by norm_num))) from
      Units.ext (by simp [negTwoC])]
    have hval : u3HeckeEval (2 : ℂ)
        (-(Units.mk0 ((2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (by norm_num)))) = -((9 : ℝ) : ℂ) :=
      by simpa [show ((2 : ℝ) ^ 3 + 1 : ℝ) = 9 by norm_num] using hq
    rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num

/-- **Sharpness of Strict Weight Regularity**: `![1, 1, 0]` has `weylDim3 = 3`, excludes
`trivialCAP`, yet still admits `endoscopicCAP`. -/
theorem exists_nonParallel_weight_admitting_endoscopicCAP :
    ∃ wt : Fin 3 → ℤ,
      IsDominantWeight3 wt ∧
        weylDim3 wt = 3 ∧
        ¬ IsWeightCompatiblePacket wt .trivialCAP ∧
        IsWeightCompatiblePacket wt .endoscopicCAP := by
  refine ⟨![1, 1, 0], ⟨by decide, by decide⟩, by decide,
    (nonParallel_excludes_trivialCAP ⟨by decide, by decide⟩ (by decide)).2,
    ⟨⟨by decide, by decide⟩, ?_⟩⟩
  rw [matchesEndoscopicCAPInfChar_iff_not_strictlyRegular ⟨by decide, by decide⟩]
  rintro ⟨_, h10⟩; simp at h10

/-- **Sharpness of Non-Parallelism for Trivial CAP**: every parallel weight `![k, k, k]` has
`weylDim3 = 1` and admits a compatible trivial CAP packet. -/
theorem parallel_weight_admits_trivialCAP (k : ℤ) :
    IsDominantWeight3 ![k, k, k] ∧
      weylDim3 ![k, k, k] = 1 ∧
      IsWeightCompatiblePacket ![k, k, k] .trivialCAP := by
  have hdom : IsDominantWeight3 ![k, k, k] := ⟨le_rfl, le_rfl⟩
  have hpar : IsParallelWeight3 ![k, k, k] := ⟨rfl, rfl⟩
  exact ⟨hdom, (weylDim3_pos_and_eq_one_iff hdom).2.mpr hpar,
    ⟨hdom, (matchesTrivialCAPInfChar_iff_parallel hdom).mpr hpar⟩⟩

example : weylDim3 ![1, 0, -1] = 8 ∧ IsStrictlyRegularWeight3 ![1, 0, -1] :=
  ⟨by decide, ⟨by decide, by decide⟩⟩

example :
    rogawskiMultiplicity (-1 : ℤˣ) ![1, 1, -1] = 1 ∧
      rogawskiMultiplicity (-1 : ℤˣ) (flipPlaceSign 2 ![1, 1, -1]) = 0 := by
  have h := definite_vs_picard_sign_pinning (-1 : ℤˣ) (2 : Fin 3) ![1, 1, -1] fun k hk ↦ by
    fin_cases k
    · rfl
    · rfl
    · exact absurd rfl hk
  exact ⟨h.2.1.mpr rfl, h.2.2 rfl⟩

end Sharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.RogawskiSatakeBound
