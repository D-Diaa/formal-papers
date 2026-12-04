/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.NumberTheory.VectorValuedModular.Basic
public import PaperLib.NumberTheory.VectorValuedModular.SpectralAlpha

import Mathlib.GroupTheory.QuotientGroup.Finite
import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CyclicCharacterDimension
import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CyclicTrace
import PaperLib.NumberTheory.ModularForms.VectorValuedModular.GammaThree
import PaperLib.NumberTheory.ModularForms.VectorValuedModular.TraceAveraging
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Proof of the Skoruppa–Borcherds–Freitag Dimension Formula

This module completes the proof of the Skoruppa–Borcherds–Freitag dimension formula for
vector-valued modular forms `VectorValuedModularForm ρ k` and vector-valued cusp forms
`VectorValuedCuspForm ρ k` (`k ≥ 2`) when `ρ : SL(2, ℤ) →* Module.End ℂ V` has finite image and
satisfies `ρ (-1) = (-1)^k • 1`:

1. Expands the traces of `modularFormLeftRep Γ k` and `cuspFormLeftRep Γ k` at every element
   `g₀ ∈ SL(2, ℤ)` into explicit conjugation-indicator sums over `SL(2, ℤ) ⧸ Γ` via
   `CyclicTrace`, `CyclicCharacterDimension`, and `TraceAveraging`.
2. Taking `Γ = ρ.ker ⊓ CongruenceSubgroup.Gamma 3`, averages the expanded trace formulas against
   `tr(ρ(g₀))` over `SL(2, ℤ) ⧸ Γ` and evaluates the resulting elliptic and parabolic Fourier sums
   via `spectralAlpha_eq_trace_fourier` and `finrank_ker_sub_one_eq_avg_trace`.

## References

- N.-P. Skoruppa, *Über den Zusammenhang zwischen Jacobiformen und Modulformen halbganzen
  Gewichts*, Bonner Mathematische Schriften 159, 1985.
- W. Eholzer and N.-P. Skoruppa, *Modular invariance and uniqueness of conformal characters*,
  Commun. Math. Phys. 174 (1995), 117–136.
- R. E. Borcherds, *Reflection groups of Lorentzian lattices*, Duke Math. J. 104 (2000),
  319–366, §4.
- E. Freitag and R. Salvati Manni, *Some Siegel threefolds with a Calabi–Yau model*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 11 (2012), 457–482.
-/

public noncomputable section

universe u

open UpperHalfPlane Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup
open Subgroup
open TauCeti TauCeti.Fuchsian
open scoped MatrixGroups ModularForm

open ModularForm

namespace PaperLib.VectorValuedModular

/-! ### 4. Conjugation Averaging and Per-Element Trace Expansion -/

private lemma neg_one_zpow_mul_self_C (k : ℤ) :
    ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
  rw [← mul_zpow]; norm_num

private lemma trace_quot_conj_avg {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) {Γ : Subgroup SL(2, ℤ)}
    [Γ.Normal] [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (hΓker : Γ ≤ ρ.ker)
    {k : ℤ} (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V))
    (y : SL(2, ℤ)) :
    (by
      classical
      exact ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ) g₀) *
          if (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
          else if (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
          else 0) =
      2 * LinearMap.trace ℂ V (ρ y) := by
  classical
  let ρQ : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ V := QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ)
  have hne : (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) ≠ QuotientGroup.mk (-y) := fun h ↦ by
    have hmem : y⁻¹ * (-y) ∈ Γ := QuotientGroup.eq.mp h
    have h1 : y⁻¹ * (-y) = -1 := by simp
    exact neg_one_notMem_of_le_gamma3 hΓ (h1 ▸ hmem)
  have hsplit : ∀ g₀ : SL(2, ℤ) ⧸ Γ,
      LinearMap.trace ℂ V (ρQ g₀) *
        (if (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
         else if (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
         else 0) =
      (if g₀ = QuotientGroup.mk y then LinearMap.trace ℂ V (ρQ g₀) else 0) +
      (if g₀ = QuotientGroup.mk (-y) then
        ((-1 : ℂ) ^ k) * LinearMap.trace ℂ V (ρQ g₀) else 0) := fun g₀ ↦ by
    by_cases h1 : g₀ = QuotientGroup.mk y
    · subst h1
      simp only [↓reduceIte, mul_one, hne, add_zero]
    · by_cases h2 : g₀ = QuotientGroup.mk (-y)
      · subst h2
        simp only [hne, hne.symm, ↓reduceIte, zero_add, mul_comm]
      · have h1' : ¬ (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = g₀ := fun h ↦ h1 h.symm
        have h2' : ¬ (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = g₀ := fun h ↦ h2 h.symm
        simp only [h1, h2, h1', h2', ↓reduceIte, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun g₀ _ ↦ hsplit g₀]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have htr_y : LinearMap.trace ℂ V (ρQ (QuotientGroup.mk y)) = LinearMap.trace ℂ V (ρ y) := rfl
  have htr_ny : LinearMap.trace ℂ V (ρQ (QuotientGroup.mk (-y))) =
      ((-1 : ℂ) ^ k) * LinearMap.trace ℂ V (ρ y) := by
    change LinearMap.trace ℂ V (ρ (-y)) = _
    have hny : (-y : SL(2, ℤ)) = (-1 : SL(2, ℤ)) * y := by simp
    rw [hny, map_mul, hZ, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rw [htr_y, htr_ny, ← mul_assoc, show ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 by
    rw [← mul_zpow]; norm_num, one_mul]
  ring

private lemma trace_conj_right {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (g u : SL(2, ℤ)) :
    LinearMap.trace ℂ V (ρ (g⁻¹ * u * g)) = LinearMap.trace ℂ V (ρ u) := by
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul, mul_inv_cancel,
    ρ.map_one, one_mul]

private lemma trace_conj_left {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (g u : SL(2, ℤ)) :
    LinearMap.trace ℂ V (ρ (g * u * g⁻¹)) = LinearMap.trace ℂ V (ρ u) := by
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul, inv_mul_cancel,
    ρ.map_one, one_mul]

private lemma inv_conj_pow (x a : SL(2, ℤ)) (n : ℕ) : (x⁻¹ * a * x) ^ n = x⁻¹ * a ^ n * x := by
  have h : x⁻¹ * a * x = x⁻¹ * a * (x⁻¹)⁻¹ := by simp
  rw [h, conj_pow]; simp

private lemma trace_modularFormLeftRep_expanded {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ.Normal]
    [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 2 ≤ k) (g₀ : SL(2, ℤ)) :
    let wΓ := cuspWidth Γ (Γ.cuspOrbitOfSL2Z 1)
    let ind : SL(2, ℤ) → ℂ := fun y ↦ by
      classical
      exact if (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g₀ then (1 : ℂ)
        else if (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g₀ then
          (-1 : ℂ) ^ k
        else 0
    LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k)
        (modularFormLeftRep Γ k (QuotientGroup.mk g₀)) =
      (((k : ℂ) - 1) / 24 + 1 / (4 * (wΓ : ℂ))) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) * ind 1 +
      (1 / 8) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
        ∑ g : SL(2, ℤ) ⧸ Γ, ind ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g) +
      (1 / 6) *
        ∑ r ∈ Finset.Ico (1 : ℕ) 3,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            ind ((Quotient.out g)⁻¹ * ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r *
              Quotient.out g) +
      (1 / (2 * (wΓ : ℂ))) *
        ∑ s ∈ Finset.Ico 1 wΓ,
          (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := by
  classical
  intro wΓ ind
  let H := cyclicSubgroup Γ g₀
  have _ : H.FiniteIndex := finiteIndex_cyclicSubgroup g₀
  have _ : Finite (SL(2, ℤ) ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL(2, ℤ) ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (H.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  have hle : Γ ≤ H := le_cyclicSubgroup Γ g₀
  have hneg : (-1 : SL(2, ℤ)) ∈ H := neg_one_mem_cyclicSubgroup Γ g₀
  let N := cyclicOrder Γ g₀
  have hN_pos : 0 < N := cyclicOrder_pos g₀
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hwΓ_pos : 0 < wΓ := cuspWidth_pos Γ _
  have hwΓC : (wΓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwΓ_pos.ne'
  have hcard : (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) = (H.index : ℂ) * (2 * (N : ℂ)) := by
    exact_mod_cast card_quot_eq_index_mul_two_mul_order hΓ g₀
  -- Step 1: Expand trace over cyclic characters and apply `finrank_modularFormEigenspace_eq`.
  rw [trace_modularFormLeftRep_eq_sum hΓ k g₀]
  have hfin : ∀ j : ℕ,
      (Module.finrank ℂ (modularFormEigenspace Γ H (cyclicChar hΓ k g₀ j) k) : ℂ) =
        ((k : ℂ) - 1) * (H.index : ℂ) / 12 +
          ∑ c ∈ (ellipticTwoCosets H).attach,
            (1 / 4 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
              (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ))) +
          ∑ c ∈ (ellipticThreeCosets H).attach,
            (1 / 3 - scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ))) +
          ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
            (1 / 2 - scalarAlpha (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ)) := fun j ↦
    finrank_modularFormEigenspace_eq hΓ hle hneg hk (cyclicChar hΓ k g₀ j)
      (cyclicChar_of_mem_Gamma hΓ k g₀ j) (cyclicChar_neg_one hΓ k g₀ j)
  rw [Finset.sum_congr rfl fun j _ ↦ congrArg _ (hfin j)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Helper: orthogonality for `y`
  have horth : ∀ y : SL(2, ℤ),
      (if hy : y ∈ H then
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            (cyclicChar hΓ k g₀ j ⟨y, hy⟩ : ℂ)
       else 0) = (N : ℂ) * ind y := fun y ↦ cyclicChar_orthogonality hΓ k g₀ y
  have horth1 :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ = (N : ℂ) * ind 1 := by
    have h := horth 1
    have h1 : (⟨1, H.one_mem⟩ : H) = 1 := rfl
    simp only [H.one_mem, ↓reduceDIte, h1, map_one, Units.val_one, mul_one] at h
    exact h
  -- Term 1: Leading term
  have hT1 :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          (((k : ℂ) - 1) * (H.index : ℂ) / 12) =
      ((k : ℂ) - 1) / 24 * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) * ind 1 := by
    rw [← Finset.sum_mul, horth1, hcard]; ring
  -- Term 2: Elliptic order 2
  have hT2 :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          ∑ c ∈ (ellipticTwoCosets H).attach,
            (1 / 4 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
              (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ))) =
      (1 / 8) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
        ∑ g : SL(2, ℤ) ⧸ Γ, ind ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g) := by
    have h2_pt : ∀ (j : ℕ) (c : {x // x ∈ ellipticTwoCosets H}),
        1 / 4 - scalarAlpha (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ)) =
          (1 / 4) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) := by
      intro j ⟨c, hc⟩
      induction c using QuotientGroup.induction_on with
      | H x =>
        rw [ellipticTwoChar_mk]
        set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
          (cyclicChar hΓ k g₀ j ⟨x⁻¹ * ModularGroup.S * x, mem_ellipticTwoCosets_iff.mp hc⟩ : ℂ)
        have hζ2 : ζ ^ 2 = 1 := by
          dsimp only [ζ]
          rw [mul_pow, ← Complex.exp_nat_mul]
          have harg : (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4) =
              (k : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Units.val_pow_eq_pow_val,
            ← map_pow]
          have hsq : (⟨x⁻¹ * ModularGroup.S * x, mem_ellipticTwoCosets_iff.mp hc⟩ : H) ^ 2 =
              ⟨-1, hneg⟩ := by
            apply Subtype.ext
            change (x⁻¹ * ModularGroup.S * x) ^ 2 = -1
            rw [inv_conj_pow, modularGroup_S_sq_proof]; simp
          rw [hsq, cyclicChar_neg_one hΓ k g₀ j ⟨-1, hneg⟩ rfl, neg_one_zpow_mul_self_C]
        have hf := scalarAlpha_fourier (m := 2) (by norm_num) hζ2
        have hIco : Finset.Ico 1 2 = {1} := by decide
        rw [hIco, Finset.sum_singleton, pow_one] at hf
        have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
            -1 := by
          have ha : -2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
              -(Real.pi * Complex.I) := by push_cast; ring
          rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp] at hf
        push_cast at hf
        linear_combination hf
    simp_rw [h2_pt]
    let π : SL(2, ℤ) ⧸ Γ → SL(2, ℤ) ⧸ H := cyclicQuotProj Γ g₀
    have hstep : ∀ j : ℕ,
        ∑ c ∈ (ellipticTwoCosets H).attach,
          (1 / 4) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) =
        (2 * (N : ℂ))⁻¹ * ((1 / 4) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4)) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            if hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
            else 0 := fun j ↦ by
      let F : SL(2, ℤ) ⧸ H → ℂ := fun c ↦
        if hc : c ∈ ellipticTwoCosets H then (ellipticTwoChar (cyclicChar hΓ k g₀ j) c hc : ℂ)
        else 0
      have hlift := sum_quot_eq_two_mul_order_sum_coset hΓ g₀ F
      have hFsum : ∑ c : SL(2, ℤ) ⧸ H, F c =
          ∑ c ∈ (ellipticTwoCosets H).attach,
            (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (ellipticTwoCosets H))]
        · rw [← Finset.sum_attach (ellipticTwoCosets H) F]
          refine Finset.sum_congr rfl fun c _ ↦ by dsimp only [F]; simp only [c.2, ↓reduceDIte]
        · intro c _ hc; dsimp only [F]; simp only [hc, ↓reduceDIte]
      have hFπ : ∀ g : SL(2, ℤ) ⧸ Γ, F (π g) =
          if hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H then
            (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
          else 0 := fun g ↦ by
        have hπg : π g = (QuotientGroup.mk (Quotient.out g) : SL(2, ℤ) ⧸ H) := by
          conv_lhs => rw [← Quotient.out_eq g]
          exact cyclicQuotProj_mk Γ g₀ (Quotient.out g)
        rw [hπg]
        dsimp only [F]
        by_cases hc : (QuotientGroup.mk (Quotient.out g) : SL(2, ℤ) ⧸ H) ∈ ellipticTwoCosets H
        · have hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H :=
            mem_ellipticTwoCosets_iff.mp hc
          simp only [hc, ↓reduceDIte]; simp only [hy, ellipticTwoChar_mk, ↓reduceDIte]
        · have hy : ¬ (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H :=
            fun h ↦ hc (mem_ellipticTwoCosets_iff.mpr h)
          simp only [hc, ↓reduceDIte]; simp only [hy, ↓reduceDIte]
      rw [← Finset.mul_sum, ← hFsum]
      have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hNC
      have hsum_eq : ∑ c : SL(2, ℤ) ⧸ H, F c = (2 * (N : ℂ))⁻¹ * ∑ g : SL(2, ℤ) ⧸ Γ, F (π g) := by
        rw [hlift, ← mul_assoc, inv_mul_cancel₀ h2N, one_mul]
      rw [hsum_eq, Finset.sum_congr rfl fun g _ ↦ hFπ g]
      ring
    have hstep_sum :
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ∑ c ∈ (ellipticTwoCosets H).attach,
              (1 / 4) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
                (ellipticTwoChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) =
        ((2 * (N : ℂ))⁻¹ * ((1 / 4) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4))) *
          ∑ j ∈ Finset.range N,
            ∑ g : SL(2, ℤ) ⧸ Γ,
              (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                (if hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstep j, ← mul_assoc, mul_comm _ ((2 * (N : ℂ))⁻¹ * _), mul_assoc, Finset.mul_sum]
    rw [hstep_sum, Finset.sum_comm]
    have hinner : ∀ g : SL(2, ℤ) ⧸ Γ,
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            (if hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
             else 0) =
        (N : ℂ) * ind ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g) := fun g ↦ by
      rw [← horth ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g)]
      by_cases hy : (Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g ∈ H
      · simp [hy]
      · simp [hy]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    field_simp [hNC]
    ring
  -- Term 3: Elliptic order 3
  have hT3 :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          ∑ c ∈ (ellipticThreeCosets H).attach,
            (1 / 3 - scalarAlpha (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) *
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ))) =
      (1 / 6) *
        ∑ r ∈ Finset.Ico (1 : ℕ) 3,
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            ind ((Quotient.out g)⁻¹ * ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r *
              Quotient.out g) := by
    let U : SL(2, ℤ) := (ModularGroup.S * ModularGroup.T)⁻¹
    let ωk : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6)
    have h3_pt : ∀ (j : ℕ) (c : {x // x ∈ ellipticThreeCosets H}),
        1 / 3 - scalarAlpha (ωk * (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ)) =
          (1 / 3) * ∑ r ∈ Finset.Ico (1 : ℕ) 3,
            (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) ^ r := by
      intro j ⟨c, hc⟩
      induction c using QuotientGroup.induction_on with
      | H x =>
        rw [ellipticThreeChar_mk]
        set ζ : ℂ := ωk *
          (cyclicChar hΓ k g₀ j ⟨x⁻¹ * U * x, mem_ellipticThreeCosets_iff.mp hc⟩ : ℂ)
        have hζ3 : ζ ^ 3 = 1 := by
          dsimp only [ζ, ωk]
          rw [mul_pow, ← Complex.exp_nat_mul]
          have harg : (3 : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6) =
              ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, neg_one_zpow_inv_C,
            ← Units.val_pow_eq_pow_val, ← map_pow]
          have hcube : (⟨x⁻¹ * U * x, mem_ellipticThreeCosets_iff.mp hc⟩ : H) ^ 3 = ⟨-1, hneg⟩ := by
            apply Subtype.ext
            change (x⁻¹ * U * x) ^ 3 = -1
            rw [inv_conj_pow, modularGroup_ST_inv_cube_proof]; simp
          rw [hcube, cyclicChar_neg_one hΓ k g₀ j ⟨-1, hneg⟩ rfl, neg_one_zpow_mul_self_C]
        have hf := scalarAlpha_fourier (m := 3) (by norm_num) hζ3
        have hsum_eq :
            ∑ r ∈ Finset.Ico (1 : ℕ) 3,
              ζ ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / ((3 : ℕ) : ℂ))) =
            ∑ r ∈ Finset.Ico (1 : ℕ) 3,
              (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
                (cyclicChar hΓ k g₀ j
                  ⟨x⁻¹ * U * x, mem_ellipticThreeCosets_iff.mp hc⟩ : ℂ) ^ r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [ζ]; push_cast; rw [mul_pow]; ring
        rw [hsum_eq] at hf
        push_cast at hf
        linear_combination hf
    rw [Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun c _ ↦ h3_pt j c)]
    let π : SL(2, ℤ) ⧸ Γ → SL(2, ℤ) ⧸ H := cyclicQuotProj Γ g₀
    have hstep : ∀ j : ℕ,
        ∑ c ∈ (ellipticThreeCosets H).attach,
          (1 / 3) * ∑ r ∈ Finset.Ico (1 : ℕ) 3,
            (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) ^ r =
        (2 * (N : ℂ))⁻¹ * (1 / 3) * ∑ r ∈ Finset.Ico (1 : ℕ) 3,
          (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
            else 0 := fun j ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hper_r : ∀ r ∈ Finset.Ico (1 : ℕ) 3,
          ∑ c ∈ (ellipticThreeCosets H).attach,
            (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) ^ r =
          (2 * (N : ℂ))⁻¹ *
            ((ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
              else 0) := fun r hr ↦ by
        rw [← Finset.mul_sum]
        let F : SL(2, ℤ) ⧸ H → ℂ := fun c ↦
          if hc : c ∈ ellipticThreeCosets H then
            (ellipticThreeChar (cyclicChar hΓ k g₀ j) c hc : ℂ) ^ r
          else 0
        have hlift := sum_quot_eq_two_mul_order_sum_coset hΓ g₀ F
        have hFsum : ∑ c : SL(2, ℤ) ⧸ H, F c =
            ∑ c ∈ (ellipticThreeCosets H).attach,
              (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) ^ r := by
          rw [← Finset.sum_subset (Finset.subset_univ (ellipticThreeCosets H))]
          · rw [← Finset.sum_attach (ellipticThreeCosets H) F]
            refine Finset.sum_congr rfl fun c _ ↦ by dsimp only [F]; simp only [c.2, ↓reduceDIte]
          · intro c _ hc; dsimp only [F]; simp only [hc, ↓reduceDIte]
        have hr12 : r = 1 ∨ r = 2 := by
          have := Finset.mem_Ico.mp hr; omega
        have hmem_iff : ∀ x : SL(2, ℤ), x⁻¹ * U * x ∈ H ↔ x⁻¹ * U ^ r * x ∈ H := fun x ↦ by
          rcases hr12 with rfl | rfl
          · simp
          · constructor
            · intro h1
              have h2 : x⁻¹ * U ^ 2 * x = (x⁻¹ * U * x) ^ 2 := by rw [inv_conj_pow]
              exact h2 ▸ H.pow_mem h1 2
            · intro h2
              have hcube : (x⁻¹ * U * x) ^ 3 = -1 := by
                rw [inv_conj_pow, modularGroup_ST_inv_cube_proof]; simp
              have h1 : x⁻¹ * U * x = (-1 : SL(2, ℤ)) * (x⁻¹ * U ^ 2 * x)⁻¹ := by
                have h3 : (x⁻¹ * U * x) * (x⁻¹ * U ^ 2 * x) = -1 := by
                  have : (x⁻¹ * U * x) * (x⁻¹ * U ^ 2 * x) = (x⁻¹ * U * x) ^ 3 := by
                    rw [← inv_conj_pow, ← pow_succ']
                  rw [this, hcube]
                have h4 := congrArg (· * (x⁻¹ * U ^ 2 * x)⁻¹) h3
                simpa [mul_assoc] using h4
              exact h1 ▸ H.mul_mem hneg (H.inv_mem h2)
        have hFπ : ∀ g : SL(2, ℤ) ⧸ Γ, F (π g) =
            if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
            else 0 := fun g ↦ by
          have hπg : π g = (QuotientGroup.mk (Quotient.out g) : SL(2, ℤ) ⧸ H) := by
            conv_lhs => rw [← Quotient.out_eq g]
            exact cyclicQuotProj_mk Γ g₀ (Quotient.out g)
          rw [hπg]; dsimp only [F]
          by_cases hc : (QuotientGroup.mk (Quotient.out g) : SL(2, ℤ) ⧸ H) ∈
              ellipticThreeCosets H
          · have h1 : (Quotient.out g)⁻¹ * U * Quotient.out g ∈ H :=
              mem_ellipticThreeCosets_iff.mp hc
            have hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H := (hmem_iff _).mp h1
            simp only [hc, ↓reduceDIte]; simp only [hy, ellipticThreeChar_mk, ↓reduceDIte]
            have hpow : (⟨(Quotient.out g)⁻¹ * U * Quotient.out g, h1⟩ : H) ^ r =
                ⟨(Quotient.out g)⁻¹ * U ^ r * Quotient.out g, hy⟩ := by
              apply Subtype.ext; change ((Quotient.out g)⁻¹ * U * Quotient.out g) ^ r = _
              rw [inv_conj_pow]
            rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow]
          · have h1 : ¬ (Quotient.out g)⁻¹ * U * Quotient.out g ∈ H :=
              fun h ↦ hc (mem_ellipticThreeCosets_iff.mpr h)
            have hy : ¬ (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H :=
              mt (hmem_iff _).mpr h1
            simp only [hc, ↓reduceDIte]; simp only [hy, ↓reduceDIte]
        have h2N : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hNC
        rw [← hFsum]
        have hsum_eq : ∑ c : SL(2, ℤ) ⧸ H, F c =
            (2 * (N : ℂ))⁻¹ * ∑ g : SL(2, ℤ) ⧸ Γ, F (π g) := by
          rw [hlift, ← mul_assoc, inv_mul_cancel₀ h2N, one_mul]
        rw [hsum_eq, Finset.sum_congr rfl fun g _ ↦ hFπ g]
        ring
      rw [Finset.sum_congr rfl hper_r, ← Finset.mul_sum]
      ring
    have hstep_sum :
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ∑ c ∈ (ellipticThreeCosets H).attach,
              (1 / 3) * ∑ r ∈ Finset.Ico (1 : ℕ) 3,
                (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
                  (ellipticThreeChar (cyclicChar hΓ k g₀ j) c.1 c.2 : ℂ) ^ r =
        ((2 * (N : ℂ))⁻¹ * (1 / 3)) *
          ∑ j ∈ Finset.range N,
            ∑ r ∈ Finset.Ico (1 : ℕ) 3,
              (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                ((ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                    (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                  else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstep j, ← mul_assoc, mul_comm _ ((2 * (N : ℂ))⁻¹ * (1 / 3)), mul_assoc, Finset.mul_sum]
    rw [hstep_sum, Finset.sum_comm]
    have hinner_r : ∀ r ∈ Finset.Ico (1 : ℕ) 3,
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ((ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
              else 0) =
        (N : ℂ) * ((ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            ind ((Quotient.out g)⁻¹ * U ^ r * Quotient.out g)) := fun r _ ↦ by
      have hrew : ∀ j : ℕ,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ((ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
              else 0) =
          (ωk ^ r / (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                (if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                 else 0) := fun j ↦ by
        rw [mul_left_comm, Finset.mul_sum]
      simp_rw [hrew]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner_g : ∀ g : SL(2, ℤ) ⧸ Γ,
          ∑ j ∈ Finset.range N,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              (if hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
               else 0) =
          (N : ℂ) * ind ((Quotient.out g)⁻¹ * U ^ r * Quotient.out g) := fun g ↦ by
        rw [← horth ((Quotient.out g)⁻¹ * U ^ r * Quotient.out g)]
        by_cases hy : (Quotient.out g)⁻¹ * U ^ r * Quotient.out g ∈ H <;> simp [hy]
      simp_rw [hinner_g]
      rw [← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hinner_r, ← Finset.mul_sum]
    dsimp only [ωk, U]
    field_simp [hNC]
    ring
  -- Term 4: Cusp term
  have hT4 :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
            (1 / 2 - scalarAlpha (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ)) =
      (1 / (4 * (wΓ : ℂ))) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) * ind 1 +
      (1 / (2 * (wΓ : ℂ))) *
        ∑ s ∈ Finset.Ico 1 wΓ,
          (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := by
    let qCusp : SL(2, ℤ) ⧸ Γ → (H.map sl2zToPSL2R).CuspOrbit :=
      Quotient.lift (fun g ↦ H.cuspOrbitOfSL2Z g) fun g₁ g₂ hrel ↦
        cuspOrbit_wellDefined_on_quot g₀ g₁ g₂ (Quotient.sound hrel)
    have h4_per_j : ∀ j : ℕ,
        ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
          (1 / 2 - scalarAlpha (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ)) =
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ((1 / 2) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) +
           ∑ s ∈ Finset.Ico 1 wΓ,
             (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
             ∑ g : SL(2, ℤ) ⧸ Γ,
               if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                 (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
               else 0) := fun j ↦ by
      have hC_fourier : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
          1 / 2 - scalarAlpha (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) =
          (1 / ((wΓ / cuspWidth H C : ℕ) : ℂ)) *
            (1 / 2 + ∑ r ∈ Finset.Ico 1 (wΓ / cuspWidth H C),
              (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) ^ r /
                (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) /
                  ((wΓ / cuspWidth H C : ℕ) : ℂ)))) := fun C ↦ by
        obtain ⟨x, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
        have hdvd := cuspWidth_dvd_base hΓ g₀ x
        have heC_pos : 0 < wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x) :=
          Nat.div_pos (Nat.le_of_dvd hwΓ_pos hdvd) (cuspWidth_pos H _)
        have hζ_pow :
            (cuspChar H hneg (cyclicChar hΓ k g₀ j) (H.cuspOrbitOfSL2Z x) : ℂ) ^
              (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x)) = 1 := by
          rw [cuspChar_ofSL2Z, ← Units.val_pow_eq_pow_val, ← map_pow]
          have hmemΓ : ((⟨x * ModularGroup.T ^ cuspWidth H (H.cuspOrbitOfSL2Z x) * x⁻¹,
              conj_T_pow_cuspWidth_mem hneg x⟩ : H) ^
              (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x))).1 ∈ Γ := by
            change (x * ModularGroup.T ^ cuspWidth H (H.cuspOrbitOfSL2Z x) * x⁻¹) ^
              (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x)) ∈ Γ
            rw [conj_pow, ← pow_mul, Nat.mul_div_cancel' hdvd]
            exact ‹Γ.Normal›.conj_mem _ (T_pow_cuspWidth_mem_Gamma hΓ) x
          rw [cyclicChar_of_mem_Gamma hΓ k g₀ j _ hmemΓ, Units.val_one]
        rw [scalarAlpha_fourier heC_pos hζ_pow]
        ring
      rw [Finset.sum_congr rfl fun C _ ↦ hC_fourier C]
      have hlift := sum_cuspOrbit_div_ramif_eq_sum_quot hΓ g₀
        (fun C ↦ (1 / 2 : ℂ) + ∑ r ∈ Finset.Ico 1 (wΓ / cuspWidth H C),
          (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) ^ r /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) /
              ((wΓ / cuspWidth H C : ℕ) : ℂ))))
      rw [hlift]
      have hden_cast : ((2 * N * wΓ : ℕ) : ℂ) = 2 * (N : ℂ) * (wΓ : ℂ) := by push_cast; ring
      rw [hden_cast]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      congr 1
      have hreidx : ∀ g : SL(2, ℤ) ⧸ Γ,
          ∑ r ∈ Finset.Ico 1 (wΓ / cuspWidth H (qCusp g)),
            (cuspChar H hneg (cyclicChar hΓ k g₀ j) (qCusp g) : ℂ) ^ r /
              (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) /
                ((wΓ / cuspWidth H (qCusp g) : ℕ) : ℂ))) =
          ∑ s ∈ Finset.Ico 1 wΓ,
            (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
              (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
               else 0) := fun g ↦ by
        let x := Quotient.out g
        have hq : qCusp g = H.cuspOrbitOfSL2Z x := by
          conv_lhs => rw [← Quotient.out_eq g]
          rfl
        rw [hq]
        let wH := cuspWidth H (H.cuspOrbitOfSL2Z x)
        have hwH_pos : 0 < wH := cuspWidth_pos H _
        have hdvd : wH ∣ wΓ := cuspWidth_dvd_base hΓ g₀ x
        have heC_mul : wH * (wΓ / wH) = wΓ := Nat.mul_div_cancel' hdvd
        have hfilt :
            ∑ s ∈ Finset.Ico 1 wΓ,
              (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                (if hy : x * ModularGroup.T ^ s * x⁻¹ ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                 else 0) =
            ∑ s ∈ (Finset.Ico 1 wΓ).filter (fun s ↦ wH ∣ s),
              (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                (if hy : x * ModularGroup.T ^ s * x⁻¹ ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                 else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hd : wH ∣ s
          · simp only [hd, ↓reduceIte]
          · have hnot : ¬ x * ModularGroup.T ^ s * x⁻¹ ∈ H :=
              mt (conj_T_pow_mem_iff_cuspWidth_dvd hneg x s).mp hd
            simp only [hd, ↓reduceIte]; simp only [hnot, ↓reduceDIte]; rw [mul_zero]
        rw [hfilt]
        refine Finset.sum_bij (fun r _ ↦ wH * r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_Ico]
          have hr' := Finset.mem_Ico.mp hr
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right wH r⟩
          calc wH * r < wH * (wΓ / wH) := Nat.mul_lt_mul_of_pos_left hr'.2 hwH_pos
            _ = wΓ := heC_mul
        · intro r₁ _ r₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hwH_pos heq
        · intro s hs
          rw [Finset.mem_filter, Finset.mem_Ico] at hs
          obtain ⟨⟨hs1, hsw⟩, ⟨r, rfl⟩⟩ := hs
          refine ⟨r, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra h0; have : r = 0 := by omega
            subst this; simp at hs1
          · exact Nat.lt_of_mul_lt_mul_left (heC_mul.symm ▸ hsw)
        · intro r _
          have hy : x * ModularGroup.T ^ (wH * r) * x⁻¹ ∈ H :=
            (conj_T_pow_mem_iff_cuspWidth_dvd hneg x (wH * r)).mpr (dvd_mul_right wH r)
          simp only [hy, ↓reduceDIte]; rw [cuspChar_ofSL2Z, ← Units.val_pow_eq_pow_val, ← map_pow]
          have hpow : (⟨x * ModularGroup.T ^ wH * x⁻¹, conj_T_pow_cuspWidth_mem hneg x⟩ : H) ^ r =
              ⟨x * ModularGroup.T ^ (wH * r) * x⁻¹, hy⟩ := by
            apply Subtype.ext; change (x * ModularGroup.T ^ wH * x⁻¹) ^ r = _
            rw [conj_pow, ← pow_mul]
          rw [hpow]
          have hdiv : (r : ℂ) / ((wΓ / wH : ℕ) : ℂ) = ((wH * r : ℕ) : ℂ) / (wΓ : ℂ) := by
            have hwHC : (wH : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwH_pos.ne'
            have heCC : ((wΓ / wH : ℕ) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hwΓ_pos hdvd) hwH_pos).ne'
            have hmulC : (wH : ℂ) * ((wΓ / wH : ℕ) : ℂ) = (wΓ : ℂ) := by exact_mod_cast heC_mul
            push_cast
            field_simp [heCC, hwΓC]
            linear_combination -(r : ℂ) * hmulC
          have hdiv' : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / ((wΓ / wH : ℕ) : ℂ) =
              -2 * (Real.pi : ℂ) * Complex.I * ((wH * r : ℕ) : ℂ) / (wΓ : ℂ) := by
            rw [mul_div_assoc, mul_div_assoc, hdiv]
          rw [hdiv']
          ring
      rw [Finset.sum_congr rfl fun g _ ↦ hreidx g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    have h4_split :
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ∑ C : (H.map sl2zToPSL2R).CuspOrbit,
              (1 / 2 - scalarAlpha (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ)) =
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ∑ j ∈ Finset.range N,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              ((1 / 2) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ)) +
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ∑ j ∈ Finset.range N,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              ∑ s ∈ Finset.Ico 1 wΓ,
                (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                    (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                  else 0 := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h4_per_j j, ← mul_add]; ring
    rw [h4_split]
    have h4a :
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ∑ j ∈ Finset.range N,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              ((1 / 2) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ)) =
        (1 / (4 * (wΓ : ℂ))) * (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ) * ind 1 := by
      rw [← Finset.sum_mul, horth1]
      field_simp [hNC, hwΓC]
      ring
    have h4b :
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ∑ j ∈ Finset.range N,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              ∑ s ∈ Finset.Ico 1 wΓ,
                (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                    (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                   else 0) =
        (1 / (2 * (wΓ : ℂ))) *
          ∑ s ∈ Finset.Ico 1 wΓ,
            (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := by
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]]
      rw [Finset.sum_comm]
      have hper_s : ∀ s ∈ Finset.Ico 1 wΓ,
          ∑ j ∈ Finset.range N,
            (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
              ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                ((1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                  ∑ g : SL(2, ℤ) ⧸ Γ,
                    if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                      (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                    else 0)) =
          (1 / (2 * (wΓ : ℂ))) *
            ((1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹)) := fun s _ ↦ by
        have hrew : ∀ j : ℕ,
            (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
              ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                ((1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                  ∑ g : SL(2, ℤ) ⧸ Γ,
                    if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                      (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                    else 0)) =
            (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
              (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                  (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                    (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                   else 0) := fun j ↦ by
          rw [mul_left_comm ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹)
            (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))),
            ← mul_assoc, Finset.mul_sum]
        simp_rw [hrew]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner_g : ∀ g : SL(2, ℤ) ⧸ Γ,
            ∑ j ∈ Finset.range N,
              (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
                (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                 else 0) =
            (N : ℂ) * ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := fun g ↦ by
          rw [← horth (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹)]
          by_cases hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H <;> simp [hy]
        simp_rw [hinner_g]
        rw [← Finset.mul_sum]
        field_simp [hNC, hwΓC]
      rw [Finset.sum_congr rfl hper_s, ← Finset.mul_sum]
    rw [h4a, h4b]
  rw [hT1, hT2, hT3, hT4]
  ring

private lemma trace_cuspFormLeftRep_diff_expanded {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    [Γ.Normal] [Fintype (SL(2, ℤ) ⧸ Γ)]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 2 ≤ k) (g₀ : SL(2, ℤ)) :
    let wΓ := cuspWidth Γ (Γ.cuspOrbitOfSL2Z 1)
    let ind : SL(2, ℤ) → ℂ := fun y ↦ by
      classical
      exact if (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g₀ then (1 : ℂ)
        else if (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = QuotientGroup.mk g₀ then
          (-1 : ℂ) ^ k
        else 0
    LinearMap.trace ℂ (CuspForm (Γ.map (mapGL ℝ)) k)
        (cuspFormLeftRep Γ k (QuotientGroup.mk g₀)) =
      LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k)
          (modularFormLeftRep Γ k (QuotientGroup.mk g₀)) -
        (1 / (2 * (wΓ : ℂ))) *
          ∑ s ∈ Finset.range wΓ,
            ∑ g : SL(2, ℤ) ⧸ Γ,
              ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) +
        if k = 2 then (1 : ℂ) else 0 := by
  classical
  intro wΓ ind
  let H := cyclicSubgroup Γ g₀
  have _ : H.FiniteIndex := finiteIndex_cyclicSubgroup g₀
  let _ : Fintype (H.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  have hle : Γ ≤ H := le_cyclicSubgroup Γ g₀
  have hneg : (-1 : SL(2, ℤ)) ∈ H := neg_one_mem_cyclicSubgroup Γ g₀
  let N := cyclicOrder Γ g₀
  have hN_pos : 0 < N := cyclicOrder_pos g₀
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hwΓ_pos : 0 < wΓ := cuspWidth_pos Γ _
  have hwΓC : (wΓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwΓ_pos.ne'
  rw [trace_cuspFormLeftRep_eq_sum hΓ k g₀, trace_modularFormLeftRep_eq_sum hΓ k g₀]
  have hfin : ∀ j : ℕ,
      (Module.finrank ℂ (cuspFormEigenspace Γ H (cyclicChar hΓ k g₀ j) k) : ℂ) =
        (Module.finrank ℂ (modularFormEigenspace Γ H (cyclicChar hΓ k g₀ j) k) : ℂ) -
          (∑ C : (H.map sl2zToPSL2R).CuspOrbit,
            if (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) = 1 then (1 : ℂ) else 0) +
          if k = 2 ∧ cyclicChar hΓ k g₀ j = 1 then (1 : ℂ) else 0 := fun j ↦
    finrank_cuspFormEigenspace_eq hΓ hle hneg hk (cyclicChar hΓ k g₀ j)
      (cyclicChar_of_mem_Gamma hΓ k g₀ j) (cyclicChar_neg_one hΓ k g₀ j)
  have hfin_sum :
      ∑ j ∈ Finset.range (cyclicOrder Γ g₀),
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          (Module.finrank ℂ
            (cuspFormEigenspace Γ (cyclicSubgroup Γ g₀) (cyclicChar hΓ k g₀ j) k) : ℂ) =
      ∑ j ∈ Finset.range (cyclicOrder Γ g₀),
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          ((Module.finrank ℂ
            (modularFormEigenspace Γ (cyclicSubgroup Γ g₀) (cyclicChar hΓ k g₀ j) k) : ℂ) -
            (∑ C : (H.map sl2zToPSL2R).CuspOrbit,
              if (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) = 1 then (1 : ℂ) else 0) +
            if k = 2 ∧ cyclicChar hΓ k g₀ j = 1 then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg _ (hfin j)
  rw [hfin_sum]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [cyclicChar_sum_trivial_weight_two hΓ k g₀]
  congr 1; congr 1
  let qCusp : SL(2, ℤ) ⧸ Γ → (H.map sl2zToPSL2R).CuspOrbit :=
    Quotient.lift (fun g ↦ H.cuspOrbitOfSL2Z g) fun g₁ g₂ hrel ↦
      cuspOrbit_wellDefined_on_quot g₀ g₁ g₂ (Quotient.sound hrel)
  have hper_j : ∀ j : ℕ,
      (∑ C : (H.map sl2zToPSL2R).CuspOrbit,
        if (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) = 1 then (1 : ℂ) else 0) =
      (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
        ∑ s ∈ Finset.range wΓ,
          ∑ g : SL(2, ℤ) ⧸ Γ,
            if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
            else 0 := fun j ↦ by
    have hC_ind : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
        (if (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) = 1 then (1 : ℂ) else 0) =
        (1 / ((wΓ / cuspWidth H C : ℕ) : ℂ)) *
          ∑ r ∈ Finset.range (wΓ / cuspWidth H C),
            (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) ^ r := fun C ↦ by
      obtain ⟨x, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
      have hdvd := cuspWidth_dvd_base hΓ g₀ x
      have heC_pos : 0 < wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x) :=
        Nat.div_pos (Nat.le_of_dvd hwΓ_pos hdvd) (cuspWidth_pos H _)
      have hζ_pow :
          (cuspChar H hneg (cyclicChar hΓ k g₀ j) (H.cuspOrbitOfSL2Z x) : ℂ) ^
            (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x)) = 1 := by
        rw [cuspChar_ofSL2Z, ← Units.val_pow_eq_pow_val, ← map_pow]
        have hmemΓ : ((⟨x * ModularGroup.T ^ cuspWidth H (H.cuspOrbitOfSL2Z x) * x⁻¹,
            conj_T_pow_cuspWidth_mem hneg x⟩ : H) ^
            (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x))).1 ∈ Γ := by
          change (x * ModularGroup.T ^ cuspWidth H (H.cuspOrbitOfSL2Z x) * x⁻¹) ^
            (wΓ / cuspWidth H (H.cuspOrbitOfSL2Z x)) ∈ Γ
          rw [conj_pow, ← pow_mul, Nat.mul_div_cancel' hdvd]
          exact ‹Γ.Normal›.conj_mem _ (T_pow_cuspWidth_mem_Gamma hΓ) x
        rw [cyclicChar_of_mem_Gamma hΓ k g₀ j _ hmemΓ, Units.val_one]
      exact indicator_eq_one_fourier heC_pos hζ_pow
    rw [Finset.sum_congr rfl fun C _ ↦ hC_ind C]
    have hlift := sum_cuspOrbit_div_ramif_eq_sum_quot hΓ g₀
      (fun C ↦ ∑ r ∈ Finset.range (wΓ / cuspWidth H C),
        (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) ^ r)
    rw [hlift]
    have hden_cast : ((2 * N * wΓ : ℕ) : ℂ) = 2 * (N : ℂ) * (wΓ : ℂ) := by push_cast; ring
    rw [hden_cast]
    congr 1
    have hreidx : ∀ g : SL(2, ℤ) ⧸ Γ,
        ∑ r ∈ Finset.range (wΓ / cuspWidth H (qCusp g)),
          (cuspChar H hneg (cyclicChar hΓ k g₀ j) (qCusp g) : ℂ) ^ r =
        ∑ s ∈ Finset.range wΓ,
          if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
            (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
          else 0 := fun g ↦ by
      let x := Quotient.out g
      have hq : qCusp g = H.cuspOrbitOfSL2Z x := by
        conv_lhs => rw [← Quotient.out_eq g]
        rfl
      rw [hq]
      let wH := cuspWidth H (H.cuspOrbitOfSL2Z x)
      have hwH_pos : 0 < wH := cuspWidth_pos H _
      have hdvd : wH ∣ wΓ := cuspWidth_dvd_base hΓ g₀ x
      have heC_mul : wH * (wΓ / wH) = wΓ := Nat.mul_div_cancel' hdvd
      have hfilt :
          ∑ s ∈ Finset.range wΓ,
            (if hy : x * ModularGroup.T ^ s * x⁻¹ ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
             else 0) =
          ∑ s ∈ (Finset.range wΓ).filter (fun s ↦ wH ∣ s),
            (if hy : x * ModularGroup.T ^ s * x⁻¹ ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
             else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hd : wH ∣ s
        · simp only [hd, ↓reduceIte]
        · have hnot : ¬ x * ModularGroup.T ^ s * x⁻¹ ∈ H :=
            mt (conj_T_pow_mem_iff_cuspWidth_dvd hneg x s).mp hd
          simp only [hd, ↓reduceIte]; simp only [hnot, ↓reduceDIte]
      rw [hfilt]
      refine Finset.sum_bij (fun r _ ↦ wH * r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right wH r⟩
        calc wH * r < wH * (wΓ / wH) :=
              Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hwH_pos
          _ = wΓ := heC_mul
      · intro r₁ _ r₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hwH_pos heq
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨hsw, ⟨r, rfl⟩⟩ := hs
        exact ⟨r, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (heC_mul.symm ▸ hsw)), rfl⟩
      · intro r _
        have hy : x * ModularGroup.T ^ (wH * r) * x⁻¹ ∈ H :=
          (conj_T_pow_mem_iff_cuspWidth_dvd hneg x (wH * r)).mpr (dvd_mul_right wH r)
        simp only [hy, ↓reduceDIte]; rw [cuspChar_ofSL2Z, ← Units.val_pow_eq_pow_val, ← map_pow]
        have hpow : (⟨x * ModularGroup.T ^ wH * x⁻¹, conj_T_pow_cuspWidth_mem hneg x⟩ : H) ^ r =
            ⟨x * ModularGroup.T ^ (wH * r) * x⁻¹, hy⟩ := by
          apply Subtype.ext; change (x * ModularGroup.T ^ wH * x⁻¹) ^ r = _
          rw [conj_pow, ← pow_mul]
        rw [hpow]
    rw [Finset.sum_congr rfl fun g _ ↦ hreidx g]
    exact Finset.sum_comm
  have hstep :
      ∑ j ∈ Finset.range N,
        (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
          (∑ C : (H.map sl2zToPSL2R).CuspOrbit,
            if (cuspChar H hneg (cyclicChar hΓ k g₀ j) C : ℂ) = 1 then (1 : ℂ) else 0) =
      ∑ j ∈ Finset.range N,
        ∑ s ∈ Finset.range wΓ,
          (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
            ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                  (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
                else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hper_j j, ← mul_assoc, mul_comm _ (1 / (2 * (N : ℂ) * (wΓ : ℂ))), mul_assoc,
        Finset.mul_sum, Finset.mul_sum]
  rw [hstep, Finset.sum_comm]
  have hper_s : ∀ s ∈ Finset.range wΓ,
      ∑ j ∈ Finset.range N,
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
              else 0) =
      (1 / (2 * (wΓ : ℂ))) *
        ∑ g : SL(2, ℤ) ⧸ Γ,
          ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := fun s _ ↦ by
    have hrew : ∀ j : ℕ,
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ((cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
              else 0) =
        (1 / (2 * (N : ℂ) * (wΓ : ℂ))) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
              (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
                (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
               else 0) := fun j ↦ by
      rw [Finset.mul_sum]
    simp_rw [hrew]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner_g : ∀ g : SL(2, ℤ) ⧸ Γ,
        ∑ j ∈ Finset.range N,
          (cyclicChar hΓ k g₀ j ⟨g₀, gen_mem_cyclicSubgroup Γ g₀⟩ : ℂ)⁻¹ *
            (if hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H then
              (cyclicChar hΓ k g₀ j ⟨_, hy⟩ : ℂ)
             else 0) =
        (N : ℂ) * ind (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) := fun g ↦ by
      rw [← cyclicChar_orthogonality hΓ k g₀ (Quotient.out g * ModularGroup.T ^ s *
        (Quotient.out g)⁻¹)]
      by_cases hy : Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹ ∈ H <;>
        simp [H, N, hy]
    simp_rw [hinner_g]
    rw [← Finset.mul_sum]
    field_simp [hNC, hwΓC]
  rw [Finset.sum_congr rfl hper_s, ← Finset.mul_sum]

/-! ### 5. Assembly of the Skoruppa–Borcherds–Freitag Dimension Formula -/

/-- Direct proof of the Skoruppa–Borcherds–Freitag dimension formula under standard Lean axioms.
-/
theorem finrank_vectorValuedModularForm_and_cuspForm_proof
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, ℤ) →* Module.End ℂ V) (hfin : (Set.range ρ).Finite)
    {k : ℤ} (hk : 2 ≤ k)
    (hZ : ρ (-1 : SL(2, ℤ)) = ((-1 : ℂ) ^ k) • (1 : Module.End ℂ V)) :
    ((Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
            ρ (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (ρ ModularGroup.T)) ∧
    ((Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ V : ℂ) + (Module.finrank ℂ V : ℂ) * (k : ℂ) / 12 -
        LinearMap.spectralAlpha
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S) -
        LinearMap.spectralAlpha
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
            ρ (ModularGroup.S * ModularGroup.T)⁻¹) -
        LinearMap.spectralAlpha (ρ ModularGroup.T) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0) := by
  classical
  -- Construct `Γ := ρ.ker ⊓ CongruenceSubgroup.Gamma 3`
  have _ : ρ.ker.FiniteIndex := finiteIndex_ker_of_finite_range hfin
  have _ : (CongruenceSubgroup.Gamma 3).Normal := CongruenceSubgroup.Gamma_normal 3
  let Γ : Subgroup SL(2, ℤ) := ρ.ker ⊓ CongruenceSubgroup.Gamma 3
  have _ : Γ.FiniteIndex := inferInstance
  have _ : Γ.Normal := Subgroup.normal_inf_normal ρ.ker (CongruenceSubgroup.Gamma 3)
  have _ : Finite (SL(2, ℤ) ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  have hΓ3 : Γ ≤ CongruenceSubgroup.Gamma 3 := inf_le_right
  have hΓker : Γ ≤ ρ.ker := inf_le_left
  let ρQ : (SL(2, ℤ) ⧸ Γ) →* Module.End ℂ V := QuotientGroup.lift Γ ρ (fun _ hγ ↦ hΓker hγ)
  let Gcard : ℂ := (Fintype.card (SL(2, ℤ) ⧸ Γ) : ℂ)
  have hGcard : Gcard ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let wΓ : ℕ := cuspWidth Γ (Γ.cuspOrbitOfSL2Z 1)
  have hwΓ_pos : 0 < wΓ := cuspWidth_pos Γ _
  have hwΓC : (wΓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwΓ_pos.ne'
  let d : ℂ := (Module.finrank ℂ V : ℂ)
  -- Helper averaging lemma for a single element `y`
  have havg_y : ∀ y : SL(2, ℤ),
      ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (ρQ g₀) *
          (if (QuotientGroup.mk y : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
           else if (QuotientGroup.mk (-y) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
           else 0) =
      2 * LinearMap.trace ℂ V (ρ y) := fun y ↦ trace_quot_conj_avg ρ hΓ3 hΓker hZ y
  -- Helper averaging lemma for a right-conjugacy sum over `g : SL(2, ℤ) ⧸ Γ`
  have havg_conjR : ∀ u : SL(2, ℤ),
      ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (ρQ g₀) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            (if (QuotientGroup.mk ((Quotient.out g)⁻¹ * u * Quotient.out g) : SL(2, ℤ) ⧸ Γ) =
                g₀ then (1 : ℂ)
             else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ * u * Quotient.out g)) :
                SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
             else 0) =
      2 * Gcard * LinearMap.trace ℂ V (ρ u) := fun u ↦ by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ g : SL(2, ℤ) ⧸ Γ,
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            (if (QuotientGroup.mk ((Quotient.out g)⁻¹ * u * Quotient.out g) : SL(2, ℤ) ⧸ Γ) =
                g₀ then (1 : ℂ)
             else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ * u * Quotient.out g)) :
                SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
             else 0) =
        2 * LinearMap.trace ℂ V (ρ u) := fun g ↦ by
      rw [havg_y, trace_conj_right]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [Gcard]; ring
  -- Helper averaging lemma for a left-conjugacy sum over `g : SL(2, ℤ) ⧸ Γ`
  have havg_conjL : ∀ u : SL(2, ℤ),
      ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (ρQ g₀) *
          ∑ g : SL(2, ℤ) ⧸ Γ,
            (if (QuotientGroup.mk (Quotient.out g * u * (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) =
                g₀ then (1 : ℂ)
             else if (QuotientGroup.mk (-(Quotient.out g * u * (Quotient.out g)⁻¹)) :
                SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
             else 0) =
      2 * Gcard * LinearMap.trace ℂ V (ρ u) := fun u ↦ by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ g : SL(2, ℤ) ⧸ Γ,
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            (if (QuotientGroup.mk (Quotient.out g * u * (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) =
                g₀ then (1 : ℂ)
             else if (QuotientGroup.mk (-(Quotient.out g * u * (Quotient.out g)⁻¹)) :
                SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
             else 0) =
        2 * LinearMap.trace ℂ V (ρ u) := fun g ↦ by
      rw [havg_y, trace_conj_left]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [Gcard]; ring
  -- Monodromy powers for spectralAlpha_eq_trace_fourier
  let M2 : Module.End ℂ V :=
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) • ρ ModularGroup.S
  have hM2 : M2 ^ 2 = 1 := by
    dsimp only [M2]
    rw [smul_pow, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 4) =
        (k : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← map_pow, modularGroup_S_sq_proof, hZ,
      smul_smul, neg_one_zpow_mul_self_C, one_smul]
  let M3 : Module.End ℂ V :=
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) •
      ρ (ModularGroup.S * ModularGroup.T)⁻¹
  have hM3 : M3 ^ 3 = 1 := by
    dsimp only [M3]
    rw [smul_pow, ← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 6) =
        ((-k : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, neg_one_zpow_inv_C,
      ← map_pow, modularGroup_ST_inv_cube_proof, hZ, smul_smul, neg_one_zpow_mul_self_C, one_smul]
  have hMT : (ρ ModularGroup.T) ^ wΓ = 1 := by
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (hΓker (T_pow_cuspWidth_mem_Gamma hΓ3))
  -- Part 1: Modular form dimension formula
  have hMod : (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) =
      d + d * (k : ℂ) / 12 -
        LinearMap.spectralAlpha M2 - LinearMap.spectralAlpha M3 -
        LinearMap.spectralAlpha (ρ ModularGroup.T) := by
    rw [finrank_vectorValuedModularForm_eq_avg_trace ρ Γ hΓker k]
    have hexp : ∀ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k) (modularFormLeftRep Γ k g₀) =
          (((k : ℂ) - 1) / 24 + 1 / (4 * (wΓ : ℂ))) * Gcard *
            (if (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
             else if (QuotientGroup.mk (-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
             else 0) +
          (1 / 8) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            ∑ g : SL(2, ℤ) ⧸ Γ,
              (if (QuotientGroup.mk ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g) :
                  SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
               else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g)) :
                  SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
               else 0) +
          (1 / 6) *
            ∑ r ∈ Finset.Ico (1 : ℕ) 3,
              (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r /
                (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk ((Quotient.out g)⁻¹ *
                    ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ *
                    ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g)) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0) +
          (1 / (2 * (wΓ : ℂ))) *
            ∑ s ∈ Finset.Ico 1 wΓ,
              (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s * (Quotient.out g)⁻¹) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                    (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0) := fun g₀ ↦ by
      induction g₀ using QuotientGroup.induction_on with
      | H x => exact trace_modularFormLeftRep_expanded hΓ3 hk x
    change Gcard⁻¹ * ∑ g₀ : SL(2, ℤ) ⧸ Γ,
      LinearMap.trace ℂ V (ρQ g₀) *
        LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k) (modularFormLeftRep Γ k g₀) = _
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    -- Evaluate each of the 4 averaged sums
    have hS1 :
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((((k : ℂ) - 1) / 24 + 1 / (4 * (wΓ : ℂ))) * Gcard *
              (if (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
               else if (QuotientGroup.mk (-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
               else 0)) =
        Gcard * (d * ((k : ℂ) - 1) / 12 + d / (2 * (wΓ : ℂ))) := by
      have hrew : ∀ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((((k : ℂ) - 1) / 24 + 1 / (4 * (wΓ : ℂ))) * Gcard *
              (if (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
               else if (QuotientGroup.mk (-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
               else 0)) =
          (((k : ℂ) - 1) / 24 + 1 / (4 * (wΓ : ℂ))) * Gcard *
            (LinearMap.trace ℂ V (ρQ g₀) *
              (if (QuotientGroup.mk 1 : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
               else if (QuotientGroup.mk (-1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
               else 0)) := fun _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [havg_y 1, map_one]
      have htr1 : LinearMap.trace ℂ V (1 : Module.End ℂ V) = d := LinearMap.trace_id ℂ V
      rw [htr1]; ring
    have hS2 :
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((1 / 8) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk ((Quotient.out g)⁻¹ * ModularGroup.S * Quotient.out g) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ * ModularGroup.S *
                    Quotient.out g)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0)) =
        Gcard * ((1 / 4) * LinearMap.trace ℂ V M2) := by
      have hrew : ∀ (a b c : ℂ), a * (b * c) = b * (a * c) := fun _ _ _ ↦ by ring
      simp_rw [hrew (LinearMap.trace ℂ V (ρQ _)), ← Finset.mul_sum]
      rw [havg_conjR ModularGroup.S]
      have htr2 : LinearMap.trace ℂ V M2 =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 4) *
            LinearMap.trace ℂ V (ρ ModularGroup.S) := by
        dsimp only [M2]; rw [map_smul, smul_eq_mul]
      rw [htr2]; ring
    have hS3 :
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((1 / 6) *
              ∑ r ∈ Finset.Ico (1 : ℕ) 3,
                (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r /
                  (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  (if (QuotientGroup.mk ((Quotient.out g)⁻¹ *
                      ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g) :
                      SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                   else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ *
                      ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g)) :
                      SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                   else 0)) =
        Gcard * ((1 / 3) *
          ∑ r ∈ Finset.Ico (1 : ℕ) 3,
            LinearMap.trace ℂ V (M3 ^ r) /
              (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / ((3 : ℕ) : ℂ)))) := by
      have hrew : ∀ (a b : ℂ) (f : ℕ → ℂ) (g : ℕ → ℂ),
          a * (b * ∑ r ∈ Finset.Ico (1 : ℕ) 3, f r * g r) =
          b * ∑ r ∈ Finset.Ico (1 : ℕ) 3, f r * (a * g r) := fun a b f g ↦ by
        rw [← mul_assoc, mul_comm a b, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_r : ∀ r ∈ Finset.Ico (1 : ℕ) 3,
          ∑ g₀ : SL(2, ℤ) ⧸ Γ,
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r /
              (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (3 : ℂ)))) *
            (LinearMap.trace ℂ V (ρQ g₀) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk ((Quotient.out g)⁻¹ *
                    ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-((Quotient.out g)⁻¹ *
                    ((ModularGroup.S * ModularGroup.T)⁻¹) ^ r * Quotient.out g)) :
                    SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0)) =
          2 * Gcard * (LinearMap.trace ℂ V (M3 ^ r) /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / ((3 : ℕ) : ℂ)))) := fun r _ ↦ by
        rw [← Finset.mul_sum, havg_conjR (((ModularGroup.S * ModularGroup.T)⁻¹) ^ r)]
        have htr3 : LinearMap.trace ℂ V (M3 ^ r) =
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 6) ^ r *
              LinearMap.trace ℂ V (ρ (((ModularGroup.S * ModularGroup.T)⁻¹) ^ r)) := by
          dsimp only [M3]; rw [smul_pow, map_smul, smul_eq_mul, ρ.map_pow]
        rw [htr3]; push_cast; ring
      rw [Finset.sum_congr rfl hper_r, ← Finset.mul_sum]
      ring
    have hS4 :
        ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((1 / (2 * (wΓ : ℂ))) *
              ∑ s ∈ Finset.Ico 1 wΓ,
                (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                   else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                   else 0)) =
        Gcard * ((1 / (wΓ : ℂ)) *
          ∑ s ∈ Finset.Ico 1 wΓ,
            LinearMap.trace ℂ V ((ρ ModularGroup.T) ^ s) /
              (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) := by
      have hrew : ∀ (a b : ℂ) (f : ℕ → ℂ) (g : ℕ → ℂ),
          a * (b * ∑ s ∈ Finset.Ico 1 wΓ, f s * g s) =
          b * ∑ s ∈ Finset.Ico 1 wΓ, f s * (a * g s) := fun a b f g ↦ by
        rw [← mul_assoc, mul_comm a b, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_s : ∀ s ∈ Finset.Ico 1 wΓ,
          ∑ g₀ : SL(2, ℤ) ⧸ Γ,
            (1 / (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) *
            (LinearMap.trace ℂ V (ρQ g₀) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s *
                    (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                    (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0)) =
          2 * Gcard * (LinearMap.trace ℂ V ((ρ ModularGroup.T) ^ s) /
            (1 - Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) / (wΓ : ℂ)))) := fun s _ ↦ by
        rw [← Finset.mul_sum, havg_conjL (ModularGroup.T ^ s), map_pow]
        ring
      rw [Finset.sum_congr rfl hper_s, ← Finset.mul_sum]
      field_simp [hwΓC]
    rw [hS1, hS2, hS3, hS4]
    have hα2 := spectralAlpha_eq_trace_fourier (m := 2) (by norm_num) hM2
    have hIco2 : Finset.Ico 1 2 = {1} := by decide
    rw [hIco2, Finset.sum_singleton, pow_one] at hα2
    have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
      have ha : -2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
          -(Real.pi * Complex.I) := by push_cast; ring
      rw [ha, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp2] at hα2
    push_cast at hα2
    have hα3 := spectralAlpha_eq_trace_fourier (m := 3) (by norm_num) hM3
    have hαT := spectralAlpha_eq_trace_fourier hwΓ_pos hMT
    have hGcancel : ∀ x : ℂ, Gcard⁻¹ * (Gcard * x) = x := fun x ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hGcard, one_mul]
    rw [← mul_add, ← mul_add, ← mul_add, hGcancel]
    dsimp only [d] at hα2 hα3 hαT ⊢
    linear_combination -hα2 - hα3 - hαT
  -- Part 2: Cusp form dimension formula
  have hCusp : (Module.finrank ℂ (VectorValuedCuspForm ρ k) : ℂ) =
      (Module.finrank ℂ (VectorValuedModularForm ρ k) : ℂ) -
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) +
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by
    rw [finrank_vectorValuedCuspForm_eq_avg_trace ρ Γ hΓker k,
      finrank_vectorValuedModularForm_eq_avg_trace ρ Γ hΓker k]
    have hexp : ∀ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ (CuspForm (Γ.map (mapGL ℝ)) k) (cuspFormLeftRep Γ k g₀) =
          LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k) (modularFormLeftRep Γ k g₀) -
            (1 / (2 * (wΓ : ℂ))) *
              ∑ s ∈ Finset.range wΓ,
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                   else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                   else 0) +
            if k = 2 then (1 : ℂ) else 0 := fun g₀ ↦ by
      induction g₀ using QuotientGroup.induction_on with
      | H x => exact trace_cuspFormLeftRep_diff_expanded hΓ3 hk x
    change Gcard⁻¹ * ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (ρQ g₀) *
          LinearMap.trace ℂ (CuspForm (Γ.map (mapGL ℝ)) k) (cuspFormLeftRep Γ k g₀) =
      Gcard⁻¹ * ∑ g₀ : SL(2, ℤ) ⧸ Γ,
        LinearMap.trace ℂ V (ρQ g₀) *
          LinearMap.trace ℂ (ModularForm (Γ.map (mapGL ℝ)) k) (modularFormLeftRep Γ k g₀) - _ + _
    simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_add, mul_sub]
    have hkerT :
        Gcard⁻¹ * ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) *
            ((1 / (2 * (wΓ : ℂ))) *
              ∑ s ∈ Finset.range wΓ,
                ∑ g : SL(2, ℤ) ⧸ Γ,
                  (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                   else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                      (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                   else 0)) =
        (Module.finrank ℂ (LinearMap.ker (ρ ModularGroup.T - 1)) : ℂ) := by
      have hrew : ∀ (a b : ℂ) (f : ℕ → ℂ),
          a * (b * ∑ s ∈ Finset.range wΓ, f s) =
          b * ∑ s ∈ Finset.range wΓ, a * f s := fun a b f ↦ by
        rw [← mul_assoc, mul_comm a b, mul_assoc, Finset.mul_sum]
      simp_rw [hrew]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hper_s : ∀ s ∈ Finset.range wΓ,
          ∑ g₀ : SL(2, ℤ) ⧸ Γ,
            LinearMap.trace ℂ V (ρQ g₀) *
              ∑ g : SL(2, ℤ) ⧸ Γ,
                (if (QuotientGroup.mk (Quotient.out g * ModularGroup.T ^ s *
                    (Quotient.out g)⁻¹) : SL(2, ℤ) ⧸ Γ) = g₀ then (1 : ℂ)
                 else if (QuotientGroup.mk (-(Quotient.out g * ModularGroup.T ^ s *
                    (Quotient.out g)⁻¹)) : SL(2, ℤ) ⧸ Γ) = g₀ then (-1 : ℂ) ^ k
                 else 0) =
          2 * Gcard * LinearMap.trace ℂ V ((ρ ModularGroup.T) ^ s) := fun s _ ↦ by
        rw [havg_conjL (ModularGroup.T ^ s), map_pow]
      rw [Finset.sum_congr rfl hper_s, ← Finset.mul_sum,
        finrank_ker_sub_one_eq_avg_trace hwΓ_pos hMT]
      field_simp [hGcard, hwΓC]
    have hinv :
        Gcard⁻¹ * ∑ g₀ : SL(2, ℤ) ⧸ Γ,
          LinearMap.trace ℂ V (ρQ g₀) * (if k = 2 then (1 : ℂ) else 0) =
        if k = 2 then (Module.finrank ℂ (Representation.invariants ρ) : ℂ) else 0 := by
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte, mul_one]
        have hinv_eq : Representation.invariants ρQ = Representation.invariants ρ := by
          ext v
          simp only [Representation.mem_invariants]
          constructor
          · intro h g; exact h (QuotientGroup.mk g)
          · intro h g
            induction g using QuotientGroup.induction_on with
            | H x => exact h x
        rw [← hinv_eq, finrank_fixedSubmodule_eq_avg_trace ρQ]
      · simp [hk2]
    rw [hkerT, hinv]
  exact ⟨hMod, by rw [hCusp, hMod]⟩

end PaperLib.VectorValuedModular
