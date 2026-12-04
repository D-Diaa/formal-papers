/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Moduli Quasi-Canonical Reflex Averaging and Uniform Kudla–Rapoport Finite Jets

Develops the Lubin–Tate and Serre–Tate formal-moduli reflex-partner coset averaging theory
identifying the full-subgroup averaged Serre–Tate valuation functional `jetAvg` on
`cmInflatedSubgroup ιK` with the Kronecker-character weighted finite-place Kudla–Rapoport jet
pairing `krUniformFiniteJet` (B. H. Gross, *On canonical and quasi-canonical liftings*, *Invent.
Math.* **84** (1986), 321–326, and J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and
T. Yang, *Modularity of Generating Series of Divisors on Unitary Shimura Varieties*, *Astérisque*
**421**, Société Mathématique de France, 2020, Section 5.2):

1. **Reflex-Partner Subgroup Closure and Involutive Right-Shear Bijection on `cmSet`**:
   proves negative-discriminant extraction `discr_neg_of_fundamental`, off-CM Frobenius coset
   reflex closure `reflexPartner_mem_cmSet_of_offCm`, the involutive right-shear equivalence
   `cmReflexShearEquiv` on `cmSet ιK` in abelian Galois groups `Gal(E / ℚ)`, and the general finite
   reindexing identity `sum_cmSet_inv_mul_eq`.
2. **Local Serre–Tate Multiplicity Averaging and Whittaker Density Factorization**:
   defines the local full-CM averaged Serre–Tate multiplicity `cmAvgJetMult` and proves
   nonnegativity, constant-cutoff evaluation, high-cutoff vanishing, monotonicity, and the exact
   local Whittaker-times-multiplicity factorization `local_serreTate_avg_eq_whittaker_mul`.
3. **Global Whittaker Finite Jet Functional and Full-Subgroup Identity
  (`jetAvg_cmInflated_eq_krUniformFiniteJet`)**:
   defines `krWhittakerFiniteJet`, proves the unconditional identity
   `jetAvg_cmInflated_eq_krWhittakerFiniteJet`, substitutes local Whittaker–Siegel–Weil matching via
   `krWhittakerFiniteJet_eq_krUniformFiniteJet`, and establishes
     `jetAvg_cmInflated_eq_krUniformFiniteJet`.
4. **Uniform Jet Properties, Cyclotomic Ground Realization, and Real-Quadratic Sharpness**:
   proves `krQuadDensity_nonneg`, nonnegativity, vanishing, translation invariance, and monotonicity
   of `krUniformFiniteJet`, constructs a closed ground realization on
   `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ` (`twelve_quasiCanon_ground`), and proves
   `exists_real_subfield_jetAvg_ne_uniform` demonstrating that the imaginary-quadratic hypothesis
   `NumberField.discr K < 0` cannot be omitted.

## Main declarations

* `QuasiCanonicalModuli.cmReflexShearEquiv`,
  `QuasiCanonicalModuli.sum_cmSet_inv_mul_eq`,
  `QuasiCanonicalModuli.cmAvgJetMult`,
  `QuasiCanonicalModuli.local_serreTate_avg_eq_whittaker_mul`.
* `QuasiCanonicalModuli.krWhittakerFiniteJet`,
  `QuasiCanonicalModuli.jetAvg_cmInflated_eq_krWhittakerFiniteJet`,
  `QuasiCanonicalModuli.krWhittakerFiniteJet_eq_krUniformFiniteJet`,
  `QuasiCanonicalModuli.jetAvg_cmInflated_eq_krUniformFiniteJet`.
* `QuasiCanonicalModuli.krQuadDensity_nonneg`,
  `QuasiCanonicalModuli.krUniformFiniteJet_nonneg`,
  `QuasiCanonicalModuli.twelve_quasiCanon_ground`,
  `QuasiCanonicalModuli.exists_real_subfield_jetAvg_ne_uniform`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli

/-! ### 0. Full-CM Averaged Finite-Place Kudla–Rapoport Pairing -/

/-- Full-`cmSet` averaged finite-place Kudla–Rapoport pairing at truncation `N_cut`. -/
@[expose] noncomputable def krUniformFiniteJet.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 N_cut,
      krQuadDensity D hD p i *
        (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))

/-! ### 1. Reflex-Partner Subgroup Closure and Involutive Right-Shear Bijection on `cmSet` -/

section ReflexCosetBijection

/-- Every negative fundamental discriminant `-(D : ℤ)` satisfies `1 ≤ D`, and any number field `K`
with `NumberField.discr K = -(D : ℤ)` has strictly negative discriminant `NumberField.discr K < 0`.
-/
theorem discr_neg_of_fundamental.{u}
    {K : Type u} [Field K] [NumberField K]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) :
    1 ≤ D ∧ NumberField.discr K < 0 := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hpos : 0 < D := NeZero.pos D
  refine ⟨Nat.one_le_of_lt hpos, ?_⟩
  rw [hdiscr]
  omega

/-- At the full inflated CM subgroup `H_sub = cmInflatedSubgroup ιK`, the subgroup carrier `Finset`
`subSet (cmInflatedSubgroup ιK)` coincides definitionally with `cmSet ιK`. -/
theorem subSet_cmInflated_eq_cmSet.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) :
    subSet (cmInflatedSubgroup ιK) = cmSet ιK :=
  by rfl

/-- Membership characterization for the off-CM Frobenius–inertia coset `frobOffCmSet ιK p i`. -/
theorem mem_frobOffCmSet_iff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i : ℕ) (σ : E ≃ₐ[ℚ] E) :
    σ ∈ frobOffCmSet ιK p i ↔
      isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  change σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
    (fun τ ↦ isPrimePowFrobeniusCoset E p i τ ∧ τ ∉ cmInflatedSubgroup ιK)
    (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) ↔ _
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

attribute [local simp] mem_frobOffCmSet_iff
/-- For an imaginary quadratic subfield `ιK : K →ₐ[ℚ] E` (`NumberField.discr K < 0`) of a CM number
field `E`, every off-CM Frobenius–inertia automorphism `σ ∈ frobOffCmSet ιK p i` has reflex partner
`cmReflexPartner ιK 1 σ` inside `cmSet ιK`. -/
theorem reflexPartner_mem_cmSet_of_offCm.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {p i : ℕ} {σ : E ≃ₐ[ℚ] E} (hσ : σ ∈ frobOffCmSet ιK p i) :
    cmReflexPartner ιK 1 σ ∈ cmSet ιK := by
  have hnot : σ ∉ cmInflatedSubgroup ιK := ((mem_frobOffCmSet_iff ιK p i σ).mp hσ).2
  rw [mem_cmSet]
  exact (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr ιK
    (cmInflatedSubgroup ιK).one_mem σ).mpr hnot

/-- Involutive right-shear permutation `u ↦ u⁻¹ * r` of the finite Galois carrier
`{τ // τ ∈ cmSet ιK}` attached to an element `r ∈ cmInflatedSubgroup ιK` inside an abelian Galois
extension `E / ℚ`. -/
@[expose] noncomputable def cmReflexShearEquiv.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (r : E ≃ₐ[ℚ] E)
    (hr : r ∈ cmInflatedSubgroup ιK) :
    {τ // τ ∈ cmSet ιK} ≃ {τ // τ ∈ cmSet ιK} where
  toFun u := ⟨u.1⁻¹ * r, (mem_cmSet ιK _).mpr
    ((cmInflatedSubgroup ιK).mul_mem
      ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK u.1).mp u.2)) hr)⟩
  invFun u := ⟨u.1⁻¹ * r, (mem_cmSet ιK _).mpr
    ((cmInflatedSubgroup ιK).mul_mem
      ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK u.1).mp u.2)) hr)⟩
  left_inv u := by
    ext1
    change (u.1⁻¹ * r)⁻¹ * r = u.1
    rw [mul_inv_rev, inv_inv, mul_comm' r⁻¹ u.1, mul_assoc, inv_mul_cancel, mul_one]
  right_inv u := by
    ext1
    change (u.1⁻¹ * r)⁻¹ * r = u.1
    rw [mul_inv_rev, inv_inv, mul_comm' r⁻¹ u.1, mul_assoc, inv_mul_cancel, mul_one]

@[scoped simp]
theorem cmReflexShearEquiv_apply.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (r : E ≃ₐ[ℚ] E)
    (hr : r ∈ cmInflatedSubgroup ιK) (u : {τ // τ ∈ cmSet ιK}) :
    (cmReflexShearEquiv ιK r hr u).1 = u.1⁻¹ * r :=
  by rfl

@[scoped simp]
theorem cmReflexShearEquiv_symm_apply.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (r : E ≃ₐ[ℚ] E)
    (hr : r ∈ cmInflatedSubgroup ιK) (u : {τ // τ ∈ cmSet ιK}) :
    ((cmReflexShearEquiv ιK r hr).symm u).1 = u.1⁻¹ * r :=
  by rfl

/-- **Abelian Right-Shear Reindexing on `cmSet`**: for every `r ∈ cmInflatedSubgroup ιK` in an
abelian extension `E / ℚ` and every map `f : (E ≃ₐ[ℚ] E) → M` into an additive commutative monoid,
summing `f (u⁻¹ * r)` over `u ∈ cmSet ιK` equals summing `f τ` over `τ ∈ cmSet ιK`. -/
theorem sum_cmSet_inv_mul_eq.{u, v}
    {K E : Type u} {M : Type v} [Field K] [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] [Algebra ℚ K] [AddCommMonoid M]
    (ιK : K →ₐ[ℚ] E) {r : E ≃ₐ[ℚ] E} (hr : r ∈ cmInflatedSubgroup ιK)
    (f : (E ≃ₐ[ℚ] E) → M) :
    ∑ u ∈ cmSet ιK, f (u⁻¹ * r) = ∑ τ ∈ cmSet ιK, f τ := by
  refine Finset.sum_bij
    (fun u hu ↦ (cmReflexShearEquiv ιK r hr ⟨u, hu⟩).1)
    (fun u hu ↦ (cmReflexShearEquiv ιK r hr ⟨u, hu⟩).2)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    (fun τ hτ ↦ ?_)
    (fun u hu ↦ by rw [cmReflexShearEquiv_apply])
  · exact congrArg Subtype.val
      ((cmReflexShearEquiv ιK r hr).injective (Subtype.ext heq))
  · refine ⟨((cmReflexShearEquiv ιK r hr).symm ⟨τ, hτ⟩).1,
      ((cmReflexShearEquiv ιK r hr).symm ⟨τ, hτ⟩).2, ?_⟩
    rw [cmReflexShearEquiv_apply, cmReflexShearEquiv_symm_apply]
    change ((τ⁻¹ * r)⁻¹ * r) = τ
    rw [mul_inv_rev, inv_inv, mul_comm' r⁻¹ τ, mul_assoc, inv_mul_cancel, mul_one]

end ReflexCosetBijection

/-! ### 2. Local Serre–Tate Multiplicity Averaging and Whittaker Density Factorization -/

section LocalMultiplicityAveraging

/-- Local full-`cmSet` averaged Serre–Tate Taylor jet multiplicity at prime power `p ^ i`,
derivation order `K_ord`, and integer cutoff profile `ν : (E ≃ₐ[ℚ] E) → ℕ`. -/
@[expose] noncomputable def cmAvgJetMult.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((cmSet ιK).card : ℝ)⁻¹ *
    ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)

/-- Definitional unfolding of `cmAvgJetMult`. -/
theorem cmAvgJetMult_def.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    cmAvgJetMult ιK p i K_ord ν =
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) :=
  by rfl

/-- Nonnegativity of `cmAvgJetMult`. -/
theorem cmAvgJetMult_nonneg.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ cmAvgJetMult ιK p i K_ord ν := by
  rw [cmAvgJetMult_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- When `ν` takes a constant value `ν₀` across `cmInflatedSubgroup ιK`, `cmAvgJetMult` evaluates to
the single integer difference `((K_ord / p ^ i - ν₀ : ℕ) : ℝ)`. -/
theorem cmAvgJetMult_const.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    cmAvgJetMult ιK p i K_ord ν = (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
  rw [cmAvgJetMult_def]
  have hcongr : ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) =
      ∑ _τ ∈ cmSet ιK, (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) :=
    Finset.sum_congr rfl fun τ hτ ↦ by rw [hν τ ((mem_cmSet ιK τ).mp hτ)]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  exact inv_mul_cancel_left₀ hpos.ne' _

/-- High-cutoff vanishing of `cmAvgJetMult` whenever `K_ord / p ^ i ≤ ν τ` on
`cmInflatedSubgroup ιK`. -/
theorem cmAvgJetMult_vanish_of_le.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hle : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord / p ^ i ≤ ν τ) :
    cmAvgJetMult ιK p i K_ord ν = 0 := by
  rw [cmAvgJetMult_def]
  have hzero : ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) = 0 :=
    Finset.sum_eq_zero fun τ hτ ↦ by
      rw [Nat.sub_eq_zero_of_le (hle τ ((mem_cmSet ιK τ).mp hτ)), Nat.cast_zero]
  rw [hzero, mul_zero]

/-- Monotonicity of `cmAvgJetMult` in `K_ord` and antitonicity in `ν` on `cmInflatedSubgroup ιK`. -/
theorem cmAvgJetMult_mono_and_anti.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    cmAvgJetMult ιK p i K₁ ν₂ ≤ cmAvgJetMult ιK p i K₂ ν₂ ∧
      cmAvgJetMult ιK p i K₂ ν₂ ≤ cmAvgJetMult ιK p i K₂ ν₁ := by
  refine ⟨?_, ?_⟩
  · rw [cmAvgJetMult_def, cmAvgJetMult_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_) (by positivity)
    exact Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.div_le_div_right hK) _)
  · rw [cmAvgJetMult_def, cmAvgJetMult_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ ↦ ?_) (by positivity)
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (hν τ ((mem_cmSet ιK τ).mp hτ)) _)

/-- **Local Quasi-Canonical Serre–Tate Whittaker Factorization**: for an imaginary quadratic
subfield `ιK : K →ₐ[ℚ] E` (`NumberField.discr K < 0`) of an abelian CM extension `E / ℚ`, averaging
the local Serre–Tate Frobenius–inertia valuation sum over `u ∈ cmSet ιK` factors as
`krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν`. -/
theorem local_serreTate_avg_eq_whittaker_mul.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (p i K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    ((cmSet ιK).card : ℝ)⁻¹ *
      ∑ u ∈ cmSet ιK,
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ σ ∈ frobOffCmSet ιK p i,
            (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
      krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν := by
  set c_wt : ℝ := (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have Dinner : ∑ σ ∈ frobOffCmSet ιK p i,
        ∑ u ∈ cmSet ιK, (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
      ∑ _σ ∈ frobOffCmSet ιK p i,
        ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      have hr : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
        (mem_cmSet ιK _).mp (reflexPartner_mem_cmSet_of_offCm hdiscr ιK hσ)
      exact sum_cmSet_inv_mul_eq ιK hr (fun τ ↦ (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))
  rw [Dinner, Finset.sum_const, nsmul_eq_mul, cmAvgJetMult_def]
  change ((cmSet ιK).card : ℝ)⁻¹ *
      (c_wt * (((frobOffCmSet ιK p i).card : ℝ) *
        ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))) =
    ((2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) * ((frobOffCmSet ιK p i).card : ℝ)) *
      (((cmSet ιK).card : ℝ)⁻¹ * ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ))
  dsimp only [c_wt]
  ring

end LocalMultiplicityAveraging

/-! ### 3. Global Whittaker Finite Jet Functional and Full-Subgroup Identity
(`jetAvg_cmInflated_eq_krUniformFiniteJet`)
-/

section GlobalFullSubgroupIdentity

/-- Global finite-place Serre–Tate jet pairing weighted by `krLocalWhittakerWeight ιK p i` and
`cmAvgJetMult ιK p i K_ord ν` up to truncation `N_cut`. -/
@[expose] noncomputable def krWhittakerFiniteJet.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 N_cut,
      krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν

/-- Definitional unfolding of `krWhittakerFiniteJet`. -/
theorem krWhittakerFiniteJet_def.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krWhittakerFiniteJet ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krLocalWhittakerWeight ιK p i * cmAvgJetMult ιK p i K_ord ν :=
  by rfl

/-- Expresses `krUniformFiniteJet` as the prime-power sum of `krQuadDensity * cmAvgJetMult`. -/
theorem krUniformFiniteJet_eq_sum_cmAvgJetMult.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i * cmAvgJetMult ιK p i K_ord ν :=
  by rfl

private theorem serreTate_filter_eq_frobOffCmSet.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (p i : ℕ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    @Finset.filter (E ≃ₐ[ℚ] E)
      (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
      (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) =
      frobOffCmSet ιK p i := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  ext σ
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_frobOffCmSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ _ instFT σ, h⟩⟩

/-- **Unconditional Full-Subgroup Serre–Tate Whittaker Averaging Identity**: for every imaginary
quadratic subfield `ιK : K →ₐ[ℚ] E` (`NumberField.discr K < 0`) of an abelian CM extension `E / ℚ`,
`jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν` equals `krWhittakerFiniteJet ιK N_cut K_ord ν`. -/
theorem jetAvg_cmInflated_eq_krWhittakerFiniteJet.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
      krWhittakerFiniteJet ιK N_cut K_ord ν := by
  rw [jetAvg_def, subSet_cmInflated_eq_cmSet, krWhittakerFiniteJet_def]
  have hexpand : ∀ u ∈ cmSet ιK,
      frobeniusValuationSum ιK N_cut K_ord (fun σ ↦ ν (u⁻¹ * σ)) =
        ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
          ∑ i ∈ Finset.Icc 1 N_cut,
            (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
              ∑ σ ∈ frobOffCmSet ιK p i,
                (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := fun u _ ↦ by
    rw [frobeniusValuationSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [serreTate_filter_eq_frobOffCmSet ιK p i]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact local_serreTate_avg_eq_whittaker_mul hdiscr ιK p i K_ord ν

/-- Substitutes local Whittaker–Siegel–Weil weight matching `krLocalWhittakerWeight = krQuadDensity`
across all primes `p` and exponents `1 ≤ i` to identify `krWhittakerFiniteJet` with
`krUniformFiniteJet`. -/
theorem krWhittakerFiniteJet_eq_krUniformFiniteJet.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (hkr : ∀ {p i : ℕ}, p.Prime → 1 ≤ i →
      krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i) :
    krWhittakerFiniteJet ιK N_cut K_ord ν =
      krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  rw [krWhittakerFiniteJet_def, krUniformFiniteJet_eq_sum_cmAvgJetMult]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hkr (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp hi).1]

/-- **Lubin–Tate / Serre–Tate Full-Subgroup Quasi-Canonical Reflex Averaging Theorem
(`Main Theorem`)** (B. H. Gross, *Invent. Math.* **84** (1986), 321–326, and Bruinier, Howard,
Kudla, Rapoport, and Yang, *Astérisque* **421**, 2020, Section 5.2):
for every imaginary quadratic field `K` of fundamental discriminant `-(D : ℤ)` embedded via
`ιK : K →ₐ[ℚ] E` into an abelian CM extension `E / ℚ` satisfying local Kudla–Rapoport Whittaker
weight matching `hkr`, the full-subgroup Serre–Tate valuation average
`jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν` equals `krUniformFiniteJet D hD ιK N_cut K_ord ν`.
-/
theorem jetAvg_cmInflated_eq_krUniformFiniteJet.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (hkr : ∀ {p i : ℕ}, p.Prime → 1 ≤ i →
      krLocalWhittakerWeight ιK p i = krQuadDensity D hD p i) :
    jetAvg ιK (cmInflatedSubgroup ιK) N_cut K_ord ν =
      krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  have hneg : NumberField.discr K < 0 := (discr_neg_of_fundamental hD hdiscr).2
  exact (jetAvg_cmInflated_eq_krWhittakerFiniteJet hneg ιK N_cut K_ord ν).trans
    (krWhittakerFiniteJet_eq_krUniformFiniteJet hD ιK N_cut K_ord ν hkr)

end GlobalFullSubgroupIdentity

/-! ### 4. Uniform Jet Properties, Cyclotomic Ground Realization, and Real-Quadratic Sharpness -/

section UniformJetAndSharpness

/-- Nonnegativity of the Kronecker–Siegel–Weil local derivative weight `krQuadDensity D hD p i` at
every `p ≥ 1` and `i ≥ 1`. -/
theorem krQuadDensity_nonneg
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p i : ℕ} (hp1 : 1 ≤ p) (hi1 : 1 ≤ i) :
    0 ≤ krQuadDensity D hD p i := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1)
  change 0 ≤
    (if p ∣ D then Real.log (p : ℝ)
     else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ))
  split_ifs with hdvd
  · exact hlog_nn
  · refine mul_nonneg ?_ hlog_nn
    have hquad := _root_.UnitaryShimura.quadChar_isQuadratic D hD (p : ZMod D)
    rcases hquad with h0 | h1 | hm1
    · rw [h0, Complex.zero_re, zero_pow (Nat.ne_of_gt hi1)]
      norm_num
    · rw [h1, Complex.one_re, one_pow]
      norm_num
    · rw [hm1, Complex.neg_re, Complex.one_re]
      have habs : |(-1 : ℝ) ^ i| = 1 := by
        rw [abs_pow, abs_neg, abs_one, one_pow]
      linarith [(abs_le.mp habs.le).2]

/-- Unconditional nonnegativity of `krUniformFiniteJet`. -/
theorem krUniformFiniteJet_nonneg.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    0 ≤ krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  rw [krUniformFiniteJet_eq_sum_cmAvgJetMult]
  refine Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun i hi ↦ ?_
  exact mul_nonneg
    (krQuadDensity_nonneg hD (Finset.mem_filter.mp hp).2.one_le (Finset.mem_Icc.mp hi).1)
    (cmAvgJetMult_nonneg ιK p i K_ord ν)

/-- High-cutoff vanishing of `krUniformFiniteJet` whenever `K_ord ≤ 2 * ν τ` across
`cmInflatedSubgroup ιK`. -/
theorem krUniformFiniteJet_vanish.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hcut : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord ≤ 2 * ν τ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν = 0 := by
  rw [krUniformFiniteJet_eq_sum_cmAvgJetMult]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hpow2 : 2 ≤ p ^ i := le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt hi1) p)
  have hle : ∀ τ, τ ∈ cmInflatedSubgroup ιK → K_ord / p ^ i ≤ ν τ := fun τ hτ ↦
    Nat.div_le_of_le_mul ((hcut τ hτ).trans (Nat.mul_le_mul_right _ hpow2))
  rw [cmAvgJetMult_vanish_of_le ιK p i K_ord hle, mul_zero]

/-- Constant-cutoff simplification of `krUniformFiniteJet` when `ν τ = ν₀` on
`cmInflatedSubgroup ιK`. -/
theorem krUniformFiniteJet_const.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord ν₀ : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i * (((K_ord / p ^ i - ν₀ : ℕ)) : ℝ) := by
  rw [krUniformFiniteJet_eq_sum_cmAvgJetMult]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cmAvgJetMult_const ιK p i K_ord ν₀ hν]

/-- Left-translation invariance of `krUniformFiniteJet` under `h ∈ cmInflatedSubgroup ιK` in an
abelian Galois extension `E / ℚ`. -/
theorem krUniformFiniteJet_shift.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsAbelianGalois ℚ E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {h : E ≃ₐ[ℚ] E} (hh : h ∈ cmInflatedSubgroup ιK) :
    krUniformFiniteJet D hD ιK N_cut K_ord (fun τ ↦ ν (h * τ)) =
      krUniformFiniteJet D hD ιK N_cut K_ord ν := by
  rw [krUniformFiniteJet_eq_sum_cmAvgJetMult, krUniformFiniteJet_eq_sum_cmAvgJetMult]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [cmAvgJetMult_def, cmAvgJetMult_def]
  refine congrArg _ ?_
  have hsum := sum_cmSet_inv_mul_eq ιK hh
    (fun σ ↦ (((K_ord / p ^ i - ν σ : ℕ)) : ℝ))
  have hinv := sum_cmSet_inv_mul_eq ιK (cmInflatedSubgroup ιK).one_mem
    (fun σ ↦ (((K_ord / p ^ i - ν (h * σ⁻¹) : ℕ)) : ℝ))
  have hcongr : ∑ u ∈ cmSet ιK, (((K_ord / p ^ i - ν (h * (u⁻¹ * 1)⁻¹) : ℕ)) : ℝ) =
      ∑ u ∈ cmSet ιK, (((K_ord / p ^ i - ν (h * u) : ℕ)) : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [mul_one, inv_inv]
  have hcomm : ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν (h * τ⁻¹) : ℕ)) : ℝ) =
      ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν (τ⁻¹ * h) : ℕ)) : ℝ) :=
    Finset.sum_congr rfl fun τ _ ↦ by rw [mul_comm' h τ⁻¹]
  exact hcongr.symm.trans (hinv.trans (hcomm.trans hsum))

/-- Monotonicity of `krUniformFiniteJet` in `K_ord` and antitonicity in `ν` on
`cmInflatedSubgroup ιK`. -/
theorem krUniformFiniteJet_mono_and_anti.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {ν₁ ν₂ : (E ≃ₐ[ℚ] E) → ℕ}
    (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν₁ τ ≤ ν₂ τ) :
    krUniformFiniteJet D hD ιK N_cut K₁ ν₂ ≤ krUniformFiniteJet D hD ιK N_cut K₂ ν₂ ∧
      krUniformFiniteJet D hD ιK N_cut K₂ ν₂ ≤ krUniformFiniteJet D hD ιK N_cut K₂ ν₁ := by
  refine ⟨?_, ?_⟩
  · rw [krUniformFiniteJet_eq_sum_cmAvgJetMult, krUniformFiniteJet_eq_sum_cmAvgJetMult]
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (cmAvgJetMult_mono_and_anti ιK p i hK hν).1
      (krQuadDensity_nonneg hD (Finset.mem_filter.mp hp).2.one_le (Finset.mem_Icc.mp hi).1)
  · rw [krUniformFiniteJet_eq_sum_cmAvgJetMult, krUniformFiniteJet_eq_sum_cmAvgJetMult]
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (cmAvgJetMult_mono_and_anti ιK p i hK hν).2
      (krQuadDensity_nonneg hD (Finset.mem_filter.mp hp).2.one_le (Finset.mem_Icc.mp hi).1)

/-- **Closed `0`-Binder Ground Realization on `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ`**: verifies
strict positivity `0 < krWhittakerFiniteJet ιK 5 10 (fun _ ↦ 1)`, exact half-weight scaling on the
asymmetric cutoff profile `τ ↦ if τ = 1 then 10 else 1`, and high-cutoff vanishing at `K_ord = 2`.
-/
theorem twelve_quasiCanon_ground :
    let E := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    let _instDec : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq (E ≃ₐ[ℚ] E)
    ∃ ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] E,
      0 < krWhittakerFiniteJet ιK 5 10 (fun _ ↦ 1) ∧
      krWhittakerFiniteJet ιK 5 10 (fun τ ↦ if τ = 1 then 10 else 1) =
        (1 / 2 : ℝ) * krWhittakerFiniteJet ιK 5 10 (fun _ ↦ 1) ∧
      krWhittakerFiniteJet ιK 5 2 (fun _ ↦ 1) = 0 := by
  let E := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let _instDec : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq (E ≃ₐ[ℚ] E)
  obtain ⟨hD3, _, hdiscr3, _, _, _⟩ := cyclotomicTwelve_cmProps
  have hneg : NumberField.discr _root_.UnitaryShimura.QuadNeg3 < 0 :=
    (discr_neg_of_fundamental (D := 3) hD3 hdiscr3).2
  obtain ⟨ιK, hcard2, hpos_jet⟩ := twelve_jet_pos
  have heq_one := jetAvg_cmInflated_eq_krWhittakerFiniteJet hneg ιK 5 10 (fun _ ↦ 1)
  have hpos_whit : 0 < krWhittakerFiniteJet ιK 5 10 (fun _ ↦ 1) := heq_one ▸ hpos_jet
  have hvan : krWhittakerFiniteJet ιK 5 2 (fun _ ↦ 1) = 0 := by
    rw [← jetAvg_cmInflated_eq_krWhittakerFiniteJet hneg ιK 5 2 (fun _ ↦ 1)]
    exact jetAvg_vanish hneg ιK le_rfl 5 2 (fun _ _ ↦ by norm_num)
  refine ⟨ιK, hpos_whit, ?_, hvan⟩
  have h1_mem : (1 : E ≃ₐ[ℚ] E) ∈ cmSet ιK := one_mem_cm ιK
  have herase_card : ((cmSet ιK).erase 1).card = 1 := by
    rw [Finset.card_erase_of_mem h1_mem, hcard2]
  obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp herase_card
  have hu₁_mem_erase : u₁ ∈ (cmSet ιK).erase 1 := hu₁_eq ▸ Finset.mem_singleton_self u₁
  have hu₁_ne : u₁ ≠ 1 := (Finset.mem_erase.mp hu₁_mem_erase).1
  have hpair_eq : cmSet ιK = {1, u₁} := by
    rw [← Finset.insert_erase h1_mem, hu₁_eq]
  rw [krWhittakerFiniteJet_def, krWhittakerFiniteJet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmult : cmAvgJetMult ιK p i 10 (fun τ ↦ if τ = 1 then 10 else 1) =
      (1 / 2 : ℝ) * cmAvgJetMult ιK p i 10 (fun _ ↦ 1) := by
    rw [cmAvgJetMult_def, cmAvgJetMult_const ιK p i 10 1 (fun _ _ ↦ rfl), hcard2, hpair_eq,
      Finset.sum_pair hu₁_ne.symm]
    have hdiv_le : 10 / p ^ i ≤ 10 := Nat.div_le_self 10 (p ^ i)
    simp only [ ↓reduceIte, hu₁_ne, Nat.sub_eq_zero_of_le hdiv_le, Nat.cast_zero, zero_add,
      Nat.cast_ofNat]
    ring
  rw [hmult]
  ring

/-- **Real-Subfield Reflex Disjointness**: whenever complex conjugation `cmConjAut E` fixes an
embedded subfield `ιK(K)` (`cmConjAut E ∈ cmInflatedSubgroup ιK`), every translated reflex partner
`u⁻¹ * cmReflexPartner ιK 1 σ` with `u ∈ cmInflatedSubgroup ιK` and `σ ∉ cmInflatedSubgroup ιK` lies
strictly outside `cmInflatedSubgroup ιK`. -/
theorem reflexPartner_notMem_of_conj_mem.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [IsCMField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) (hc : cmConjAut E ∈ cmInflatedSubgroup ιK)
    {u σ : E ≃ₐ[ℚ] E} (hu : u ∈ cmInflatedSubgroup ιK)
    (hσ : σ ∉ cmInflatedSubgroup ιK) :
    u⁻¹ * cmReflexPartner ιK 1 σ ∉ cmInflatedSubgroup ιK := by
  intro hmem
  have href : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK := by
    have hmul := (cmInflatedSubgroup ιK).mul_mem hu hmem
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at hmul
  rw [cmReflexPartner_apply, one_mul] at href
  have hinv : σ⁻¹ ∈ cmInflatedSubgroup ιK := by
    have hmul := (cmInflatedSubgroup ιK).mul_mem href ((cmInflatedSubgroup ιK).inv_mem hc)
    rwa [mul_assoc, mul_inv_cancel, mul_one] at hmul
  exact hσ (inv_inv σ ▸ (cmInflatedSubgroup ιK).inv_mem hinv)

/-- **Imaginary-Quadratic Hypothesis Sharpness**: on the real quadratic maximal totally real
subfield `K = NumberField.maximalRealSubfield (CyclotomicField 12 ℚ)` (`discr K > 0`) embedded into
`E = CyclotomicField 12 ℚ`, there exists a positive Taylor jet cutoff profile `ν` (`1 ≤ ν τ`) for
which `jetAvg ιK (cmInflatedSubgroup ιK) 3 10 ν = 0` while
`0 < krUniformFiniteJet 3 hD3 ιK 3 10 ν`, confirming that `NumberField.discr K = -(D : ℤ) < 0` in
`jetAvg_cmInflated_eq_krUniformFiniteJet` cannot be dropped. -/
theorem exists_real_subfield_jetAvg_ne_uniform :
    let E : Type := CyclotomicField 12 ℚ
    let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
    let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
    let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
    let K_sub : Subfield E := NumberField.maximalRealSubfield E
    let ιK : K_sub →ₐ[ℚ] E := { K_sub.subtype with commutes' := fun _ ↦ rfl }
    Algebra.IsQuadraticExtension ℚ K_sub ∧
    ∃ (hD3 : Int.IsFundamentalDiscr (-(3 : ℤ))) (ν : (E ≃ₐ[ℚ] E) → ℕ),
      (∀ τ, 1 ≤ ν τ) ∧
      jetAvg ιK (cmInflatedSubgroup ιK) 3 10 ν ≠
        krUniformFiniteJet 3 hD3 ιK 3 10 ν := by
  let E : Type := CyclotomicField 12 ℚ
  let _instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let _instAb : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {12} ℚ E
  let _instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by norm_num)
  let K_sub : Subfield E := NumberField.maximalRealSubfield E
  let ιK : K_sub →ₐ[ℚ] E := { K_sub.subtype with commutes' := fun _ ↦ rfl }
  let K : Type := K_sub
  have hrankE : Module.finrank ℚ E = 4 := by
    have hnr := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 12 E
    have hfin := NumberField.IsTotallyComplex.finrank (K := E)
    have htot : Nat.totient 12 = 4 := by decide
    omega
  have hrankKE : Module.finrank K E = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two K E
  have hrankK : Module.finrank ℚ K = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ K E
    rw [hrankKE, hrankE] at hmul
    omega
  have hquad : Algebra.IsQuadraticExtension ℚ K_sub := ⟨hrankK⟩
  obtain ⟨hD3, _, _, _, _, _⟩ := cyclotomicTwelve_cmProps
  let _ : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq (E ≃ₐ[ℚ] E)
  let ν : (E ≃ₐ[ℚ] E) → ℕ := fun τ ↦ if τ ∈ cmSet ιK then 1 else 10
  have hν_pos : ∀ τ, 1 ≤ ν τ := fun τ ↦ by
    dsimp only [ν]
    split_ifs with hcm
    · norm_num
    · norm_num
  have hc_mem : cmConjAut E ∈ cmInflatedSubgroup ιK := by
    rw [mem_cmInflatedSubgroup_iff]
    intro x
    exact NumberField.IsCMField.complexConj_apply_eq_self E x
  have hjet_zero : jetAvg ιK (cmInflatedSubgroup ιK) 3 10 ν = 0 := by
    rw [jetAvg_def]
    have hterm : ∀ u ∈ subSet (cmInflatedSubgroup ιK),
        frobeniusValuationSum ιK 3 10 (fun σ ↦ ν (u⁻¹ * σ)) = 0 := fun u hu ↦ by
      have hu_mem : u ∈ cmInflatedSubgroup ιK := (mem_subSet _ u).mp hu
      rw [frobeniusValuationSum_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hi_z : ∑ i ∈ Finset.Icc 1 3,
          ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
            (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
            (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) (Fintype.ofFinite _)),
            (((10 / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun σ hσ ↦ by
          have hnot : σ ∉ cmInflatedSubgroup ιK :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2
          have hnot_cm : u⁻¹ * cmReflexPartner ιK 1 σ ∉ cmSet ιK := by
            rw [mem_cmSet]
            exact reflexPartner_notMem_of_conj_mem ιK hc_mem hu_mem hnot
          have hν10 : ν (u⁻¹ * cmReflexPartner ιK 1 σ) = 10 := by
            simp only [ν, hnot_cm, ↓reduceIte]
          rw [hν10, Nat.sub_eq_zero_of_le (Nat.div_le_self 10 (p ^ i)), Nat.cast_zero]
      rw [hi_z, mul_zero]
    rw [Finset.sum_eq_zero hterm, mul_zero]
  have hunif_pos : 0 < krUniformFiniteJet 3 hD3 ιK 3 10 ν := by
    rw [krUniformFiniteJet_const 3 hD3 ιK 3 10 1 (fun τ hτ ↦ by
      simp only [ν, (mem_cmSet ιK τ).mpr hτ, ↓reduceIte])]
    have h3_mem : 3 ∈ (Finset.range 4).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_three⟩
    refine Finset.sum_pos' (fun p hp ↦ Finset.sum_nonneg fun i hi ↦
      mul_nonneg (krQuadDensity_nonneg hD3 (Finset.mem_filter.mp hp).2.one_le
        (Finset.mem_Icc.mp hi).1) (Nat.cast_nonneg _)) ⟨3, h3_mem, ?_⟩
    have h1_mem : 1 ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
    refine Finset.sum_pos' (fun i hi ↦ mul_nonneg (krQuadDensity_nonneg hD3 (by norm_num)
      (Finset.mem_Icc.mp hi).1) (Nat.cast_nonneg _)) ⟨1, h1_mem, ?_⟩
    have hkr3 : krQuadDensity 3 hD3 3 1 = Real.log (3 : ℝ) := by
      let _instNZ : NeZero 3 := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD3
      change (if 3 ∣ 3 then Real.log ((3 : ℕ) : ℝ)
        else (1 - ((_root_.UnitaryShimura.quadChar 3 hD3 (3 : ZMod 3)).re) ^ 1) *
          Real.log ((3 : ℕ) : ℝ)) = Real.log (3 : ℝ)
      simp only [dvd_refl, ↓reduceIte, Nat.cast_ofNat]
    rw [hkr3]
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hval : (((10 / 3 ^ 1 - 1 : ℕ)) : ℝ) = 2 := by norm_num
    rw [hval]
    positivity
  refine ⟨hquad, hD3, ν, hν_pos, ?_⟩
  rw [hjet_zero]
  exact hunif_pos.ne

end UniformJetAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
