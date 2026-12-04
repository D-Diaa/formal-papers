/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PeriodLifts
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Unramified Artin–Schreier Roots and Witt-Vector Frobenius Matrix Trivialization

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes
Galois refinement of open subgroups of $G_{\mathbb{Q}_\ell}$, unramified Artin–Schreier root
descent in $\mathbb{Q}_\ell^{\mathrm{ur}}$, and the $\ell$-adic Witt-vector Hensel matrix
trivialization `exists_witt_frob_matrix_trivialization` over
$B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$, following Lang (1956), Fontaine (1990,
1994), and Katz (1973).

## Source correspondence

Corresponds to `WittPeriodMatrix.tex` (`\label{sec:pra-wpm-overview}`).
-/

public noncomputable section

open Ideal IsLocalRing Matrix Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid ValuativeRel
open scoped BigOperators PaperLib.FontaineTheory.DeRhamValuation MatrixGroups Topology

namespace PaperLib
namespace GaloisRepresentation

/-- Every open subgroup of `M₀.fixingSubgroup` contains `M.fixingSubgroup` for a finite Galois
extension `M / ℚ_[ℓ]` containing `M₀`. -/
theorem exists_galois_intermediateField_le_open_subgroup
    (ℓ : ℕ) [Fact ℓ.Prime]
    (M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] M₀]
    (U : Subgroup M₀.fixingSubgroup) (hU : IsOpen (U : Set M₀.fixingSubgroup)) :
    ∃ (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] M)
      (_ : IsGalois ℚ_[ℓ] M),
      M₀ ≤ M ∧ ∀ g : M₀.fixingSubgroup, g.1 ∈ M.fixingSubgroup → g ∈ U := by
  have hmap_open : IsOpen ((U.map M₀.fixingSubgroup.subtype :
      Subgroup Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :=
    M₀.fixingSubgroup_isOpen.isOpenMap_subtype_val U hU
  have hmem_nhds : ((U.map M₀.fixingSubgroup.subtype :
      Subgroup Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ])) ∈
      𝓝 (1 : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) :=
    hmap_open.mem_nhds (U.map M₀.fixingSubgroup.subtype).one_mem
  have _ : Algebra.IsSeparable ℚ_[ℓ] (PadicAlgCl ℓ) :=
    Algebra.IsSeparable.of_integral ℚ_[ℓ] (PadicAlgCl ℓ)
  have _ : IsGalois ℚ_[ℓ] (PadicAlgCl ℓ) := ⟨⟩
  obtain ⟨F_gal, hFU⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hmem_nhds
  let F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := F_gal.1
  let K₁ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := M₀ ⊔ F
  have _ : FiniteDimensional ℚ_[ℓ] K₁ := IntermediateField.finiteDimensional_sup M₀ F
  let M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    IntermediateField.normalClosure ℚ_[ℓ] K₁ (PadicAlgCl ℓ)
  have hM_fin : FiniteDimensional ℚ_[ℓ] M := normalClosure.is_finiteDimensional ℚ_[ℓ] K₁ _
  have _ : Algebra.IsSeparable ℚ_[ℓ] M := Algebra.IsSeparable.of_integral ℚ_[ℓ] M
  have hM_gal : IsGalois ℚ_[ℓ] M := ⟨⟩
  have hK₁M : K₁ ≤ M := IntermediateField.le_normalClosure K₁
  have hM₀M : M₀ ≤ M := le_sup_left.trans hK₁M
  have hFM : F ≤ M := le_sup_right.trans hK₁M
  refine ⟨M, hM_fin, hM_gal, hM₀M, fun g hgM ↦ ?_⟩
  obtain ⟨u, huU, hu_eq⟩ := hFU (IntermediateField.fixingSubgroup_antitone hFM hgM)
  exact (Subtype.ext hu_eq : u = g) ▸ huU

section UnramifiedWittPeriodMatrix

variable (ℓ : ℕ) [hp : Fact ℓ.Prime]

/-- Compatibility between the standard norm on `PadicAlgCl ℓ` and TauCeti's spectral norm. -/
theorem norm_eq_algebraicExtensionNormedField (x : PadicAlgCl ℓ) :
    @Norm.norm (PadicAlgCl ℓ) (algebraicExtensionNormedField ℚ_[ℓ] (PadicAlgCl ℓ)).toNorm x =
      ‖x‖ := by
  let f : AbsoluteValue (PadicAlgCl ℓ) ℝ :=
    { toFun := fun z : PadicAlgCl ℓ ↦ ‖z‖
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun {_} ↦ norm_eq_zero
      add_le' := norm_add_le }
  exact (algebraicExtensionNormedField_norm_unique ℚ_[ℓ] (f := f) (fun c ↦ by
    change ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c‖ = (normalizedAbsoluteValue ℚ_[ℓ] c : ℝ)
    rw [PadicAlgCl.norm_extends, ← coe_nnNorm]
    exact congrArg ((↑) : NNReal → ℝ) (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm ℓ c).symm)
    x).symm
private lemma mem_maxUnramified_of_artin_schreier_root {s : ℕ} (hs : 1 ≤ s)
    {x y : PadicAlgCl ℓ} (hxU : x ∈ maximalUnramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ))
    (hxN : ‖x‖ ≤ 1) (hy_eq : y ^ (ℓ ^ s) - y + x = 0) :
    ‖y‖ ≤ 1 ∧ y ∈ maximalUnramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) := by
  have hqs_ge : 2 ≤ ℓ ^ s := (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hs) ℓ).trans' hp.out.two_le
  have hyN : ‖y‖ ≤ 1 := by
    by_contra! hgt
    have hpow_gt : ‖y‖ < ‖y‖ ^ (ℓ ^ s) := by
      obtain ⟨d, hd⟩ : ∃ d, ℓ ^ s = d + 2 := ⟨ℓ ^ s - 2, by omega⟩
      rw [hd, pow_add, pow_two]
      have h1 : 1 ≤ ‖y‖ ^ d := one_le_pow₀ hgt.le
      have h2 : ‖y‖ < ‖y‖ * ‖y‖ := lt_mul_of_one_lt_left (zero_lt_one.trans hgt) hgt
      calc ‖y‖ = 1 * ‖y‖ := (one_mul _).symm
        _ < 1 * (‖y‖ * ‖y‖) := mul_lt_mul_of_pos_left h2 zero_lt_one
        _ ≤ ‖y‖ ^ d * (‖y‖ * ‖y‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq_pow : y ^ (ℓ ^ s) = y - x := by linear_combination hy_eq
    have hle_max : ‖y ^ (ℓ ^ s)‖ ≤ max ‖y‖ ‖x‖ := by
      rw [heq_pow, sub_eq_add_neg]
      simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max y (-x)
    rw [norm_pow, max_eq_left (hxN.trans hgt.le)] at hle_max
    exact not_lt_of_ge hle_max hpow_gt
  refine ⟨hyN, ?_⟩
  rw [maximalUnramifiedExtension_eq_fixedField_inf_separableClosure]
  refine ⟨(IntermediateField.mem_fixedField_iff _ y).mpr fun i hi ↦ ?_,
    Algebra.IsSeparable.isSeparable ℚ_[ℓ] y⟩
  let F₀ := IntermediateField.adjoin ℚ_[ℓ] ({x, y} : Set (PadicAlgCl ℓ))
  have _ : FiniteDimensional ℚ_[ℓ] F₀ := IntermediateField.finiteDimensional_adjoin fun z _ ↦
      Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) z
  let F := IntermediateField.normalClosure ℚ_[ℓ] F₀ (PadicAlgCl ℓ)
  have _ : FiniteDimensional ℚ_[ℓ] F := normalClosure.is_finiteDimensional ℚ_[ℓ] F₀ _
  have _ : Normal ℚ_[ℓ] F := normalClosure.normal ℚ_[ℓ] F₀ _
  let _ : ValuativeRel F := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) F
  let _ : TopologicalSpace F := finiteIntermediateFieldTopology ℚ_[ℓ] (PadicAlgCl ℓ) F
  have _ : IsNonarchimedeanLocalField F :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[ℓ] (PadicAlgCl ℓ) F
  have _ : ValuativeExtension ℚ_[ℓ] F :=
    finiteIntermediateField_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) F
  let _ : ValuativeRel (PadicAlgCl ℓ) := algebraicExtensionValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ)
  have _ : ValuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) :=
    algebraicExtension_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ)
  have hve := F.valuativeExtension
  have hyF : y ∈ F := IntermediateField.le_normalClosure F₀
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ (by simp))
  have hyO : (⟨y, hyF⟩ : F) ∈ 𝒪[F] := by
    rw [Valuation.mem_integer_iff, ← map_one (valuation F), ← (valuation F).vle_iff_le]
    change (⟨y, hyF⟩ : F) ≤ᵥ 1
    rw [← hve.vle_iff_vle, IntermediateField.algebraMap_apply F _, map_one,
      algebraicExtensionValuativeRel_vle_iff, norm_eq_algebraicExtensionNormedField ℓ y,
      norm_eq_algebraicExtensionNormedField ℓ 1, norm_one]
    exact hyN
  have hmem_max : AlgEquiv.restrictNormal i F • (⟨⟨y, hyF⟩, hyO⟩ : 𝒪[F]) -
      ⟨⟨y, hyF⟩, hyO⟩ ∈ (𝓂[F] ^ (((0 : ℤ) + 1).toNat) : Ideal 𝒪[F]) :=
    (LocalFieldsRamification.mem_lowerRamificationGroup_iff.mp
      (restrictNormal_mem_lowerRamificationGroup_zero F hi)) ⟨⟨y, hyF⟩, hyO⟩
  rw [zero_add, Int.toNat_one, pow_one] at hmem_max
  have hδ_lt_one : ‖(i y : PadicAlgCl ℓ) - y‖ < 1 := by
    let zO : 𝒪[F] := AlgEquiv.restrictNormal i F • (⟨⟨y, hyF⟩, hyO⟩ : 𝒪[F]) - ⟨⟨y, hyF⟩, hyO⟩
    have hz_nonunit : ¬IsUnit zO := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem_max
    have hval_lt : valuation F (zO : F) < 1 := by
      refine lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).mp zO.2) fun hv1 ↦ hz_nonunit ?_
      have hz_ne : (zO : F) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hv1
        exact zero_ne_one hv1
      have hinv_mem : (zO : F)⁻¹ ∈ 𝒪[F] := by
        rw [Valuation.mem_integer_iff, map_inv₀, hv1, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨(zO : F)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hz_ne)⟩
    have hcoe_eq : ((zO : F) : PadicAlgCl ℓ) = i y - y := by
      change (((AlgEquiv.restrictNormal i F • (⟨⟨y, hyF⟩, hyO⟩ : 𝒪[F]) : 𝒪[F]) : F) :
        PadicAlgCl ℓ) - y = i y - y
      rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
    by_contra! hge
    have hle_cl : (1 : PadicAlgCl ℓ) ≤ᵥ (i y - y) := by
      rw [algebraicExtensionValuativeRel_vle_iff, norm_eq_algebraicExtensionNormedField ℓ 1,
        norm_one, norm_eq_algebraicExtensionNormedField ℓ (i y - y)]
      exact hge
    have hle_F : (1 : F) ≤ᵥ (zO : F) := by
      rw [← hve.vle_iff_vle, map_one, IntermediateField.algebraMap_apply F _, hcoe_eq]
      exact hle_cl
    exact not_le_of_gt hval_lt ((map_one (valuation F)) ▸ ((valuation F).vle_iff_le).mp hle_F)
  let δ : PadicAlgCl ℓ := i y - y
  by_contra hne
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
  have hix : i x = x := (mem_inertiaSubgroup_iff.mp hi) x hxU
  have hiy_eq : (y + δ) ^ (ℓ ^ s) - (y + δ) + x = 0 := by
    have hsum : y + δ = i y := add_sub_cancel y (i y)
    rw [hsum, ← hix, ← map_pow, ← map_sub, ← map_add, hy_eq, map_zero]
  have hdiff_eq : δ = (y + δ) ^ (ℓ ^ s) - y ^ (ℓ ^ s) := by linear_combination hy_eq - hiy_eq
  have hbinom : (y + δ) ^ (ℓ ^ s) - y ^ (ℓ ^ s) =
      δ ^ (ℓ ^ s) + ∑ j ∈ Finset.Ico 1 (ℓ ^ s),
        ((ℓ ^ s).choose j : PadicAlgCl ℓ) * y ^ (ℓ ^ s - j) * δ ^ j := by
    rw [add_comm y δ, add_pow]
    have hrange : Finset.range (ℓ ^ s + 1) =
        insert 0 (insert (ℓ ^ s) (Finset.Ico 1 (ℓ ^ s))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, tsub_zero,
      Nat.choose_self, Nat.cast_one, one_mul, tsub_self]
    have hsum_comm : (∑ j ∈ Finset.Ico 1 (ℓ ^ s),
          δ ^ j * y ^ (ℓ ^ s - j) * ((ℓ ^ s).choose j : PadicAlgCl ℓ)) =
        ∑ j ∈ Finset.Ico 1 (ℓ ^ s), ((ℓ ^ s).choose j : PadicAlgCl ℓ) * y ^ (ℓ ^ s - j) * δ ^ j :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_comm]
    ring
  have hℓ_lt_one : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
    have hcast : (ℓ : PadicAlgCl ℓ) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (ℓ : ℚ_[ℓ]) :=
      (map_natCast _ ℓ).symm
    rw [hcast, PadicAlgCl.norm_extends]
    exact _root_.Padic.norm_p_lt_one
  have hultra_sum : ∀ (S : Finset ℕ) (f : ℕ → PadicAlgCl ℓ) (B : ℝ), 0 ≤ B →
      (∀ j ∈ S, ‖f j‖ ≤ B) → ‖∑ j ∈ S, f j‖ ≤ B := by
    intro S f B hB
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, norm_zero] using hB
    | cons a S ha ih =>
      intro hle
      rw [Finset.sum_cons]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hle a (Finset.mem_cons_self a S))
          (ih fun j hj ↦ hle j (Finset.mem_cons_of_mem hj)))
  have hsum_lt : ‖∑ j ∈ Finset.Ico 1 (ℓ ^ s),
      ((ℓ ^ s).choose j : PadicAlgCl ℓ) * y ^ (ℓ ^ s - j) * δ ^ j‖ ≤
      ‖(ℓ : PadicAlgCl ℓ)‖ * ‖δ‖ := by
    refine hultra_sum _ _ _ (by positivity) fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_pow (by omega : j ≠ 0) (by omega : j ≠ ℓ ^ s)
    have hc_norm : ‖((ℓ ^ s).choose j : PadicAlgCl ℓ)‖ ≤ ‖(ℓ : PadicAlgCl ℓ)‖ := by
      rw [hc, Nat.cast_mul, norm_mul]
      have hc1 : ‖(c : PadicAlgCl ℓ)‖ ≤ 1 := by
        rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
        simpa only [Int.cast_natCast] using _root_.Padic.norm_int_le_one (p := ℓ) (c : ℤ)
      exact mul_le_of_le_one_right (norm_nonneg _) hc1
    have hy_pow : ‖y ^ (ℓ ^ s - j)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg y) hyN
    have hδ_pow : ‖δ ^ j‖ ≤ ‖δ‖ := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ', norm_mul, norm_pow]
      exact mul_le_of_le_one_right hδ_pos.le (pow_le_one₀ hδ_pos.le hδ_lt_one.le)
    rw [norm_mul, norm_mul]
    calc ‖((ℓ ^ s).choose j : PadicAlgCl ℓ)‖ * ‖y ^ (ℓ ^ s - j)‖ * ‖δ ^ j‖
        ≤ (‖(ℓ : PadicAlgCl ℓ)‖ * 1) * ‖δ‖ :=
          mul_le_mul (mul_le_mul hc_norm hy_pow (norm_nonneg _) (norm_nonneg _))
            hδ_pow (norm_nonneg _) (by positivity)
      _ = ‖(ℓ : PadicAlgCl ℓ)‖ * ‖δ‖ := by rw [mul_one]
  have hpow_lt : ‖δ ^ (ℓ ^ s)‖ < ‖δ‖ := by
    rw [norm_pow]
    obtain ⟨d, hd⟩ : ∃ d, ℓ ^ s = d + 2 := ⟨ℓ ^ s - 2, by omega⟩
    rw [hd, pow_add, pow_two]
    calc ‖δ‖ ^ d * (‖δ‖ * ‖δ‖)
        ≤ 1 * (‖δ‖ * ‖δ‖) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hδ_pos.le hδ_lt_one.le) (by positivity)
      _ = ‖δ‖ * ‖δ‖ := one_mul _
      _ < ‖δ‖ := mul_lt_of_lt_one_left hδ_pos hδ_lt_one
  have hrhs_lt : ‖(y + δ) ^ (ℓ ^ s) - y ^ (ℓ ^ s)‖ < ‖δ‖ := by
    rw [hbinom]
    calc ‖δ ^ (ℓ ^ s) + ∑ j ∈ Finset.Ico 1 (ℓ ^ s),
            ((ℓ ^ s).choose j : PadicAlgCl ℓ) * y ^ (ℓ ^ s - j) * δ ^ j‖
        ≤ max ‖δ ^ (ℓ ^ s)‖ ‖∑ j ∈ Finset.Ico 1 (ℓ ^ s),
            ((ℓ ^ s).choose j : PadicAlgCl ℓ) * y ^ (ℓ ^ s - j) * δ ^ j‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < ‖δ‖ := max_lt hpow_lt (hsum_lt.trans_lt (mul_lt_of_lt_one_left hδ_pos hℓ_lt_one))
  rw [← hdiff_eq] at hrhs_lt
  exact lt_irrefl ‖δ‖ hrhs_lt
private abbrev MaxUnram : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
  maximalUnramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ)
private instance instValuativeRelMaxUnram : ValuativeRel (MaxUnram ℓ) :=
  algebraicExtensionValuativeRel ℚ_[ℓ] (MaxUnram ℓ)
private instance instValuativeExtensionMaxUnram : ValuativeExtension ℚ_[ℓ] (MaxUnram ℓ) :=
  algebraicExtension_valuativeExtension ℚ_[ℓ] (MaxUnram ℓ)
private lemma norm_maxUnramInt_le_one (x : 𝒪[MaxUnram ℓ]) :
    ‖(x.1 : PadicAlgCl ℓ)‖ ≤ 1 := by
  let _ : ValuativeRel (PadicAlgCl ℓ) := algebraicExtensionValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ)
  have _ : ValuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) :=
    algebraicExtension_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ)
  have hveU := (MaxUnram ℓ).valuativeExtension
  have hx1 : valuation (MaxUnram ℓ) x.1 ≤ valuation (MaxUnram ℓ) 1 := by
    simpa only [map_one] using (Valuation.mem_integer_iff _ _).mp x.2
  have hle_ur : (x.1 : MaxUnram ℓ) ≤ᵥ (1 : MaxUnram ℓ) :=
    ((valuation (MaxUnram ℓ)).vle_iff_le).mpr hx1
  have hleCl : (algebraMap (MaxUnram ℓ) (PadicAlgCl ℓ)) x.1 ≤ᵥ
      (algebraMap (MaxUnram ℓ) (PadicAlgCl ℓ)) 1 := (hveU.vle_iff_vle).mpr hle_ur
  rw [IntermediateField.algebraMap_apply (MaxUnram ℓ) _, map_one,
    algebraicExtensionValuativeRel_vle_iff,
    norm_eq_algebraicExtensionNormedField ℓ (x.1 : PadicAlgCl ℓ),
    norm_eq_algebraicExtensionNormedField ℓ 1, norm_one] at hleCl
  exact hleCl
private lemma mem_maxUnramInt_of_norm_le_one (y : PadicAlgCl ℓ) (hyU : y ∈ MaxUnram ℓ)
    (hyN : ‖y‖ ≤ 1) : (⟨y, hyU⟩ : MaxUnram ℓ) ∈ 𝒪[MaxUnram ℓ] := by
  let _ : ValuativeRel (PadicAlgCl ℓ) := algebraicExtensionValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ)
  have _ : ValuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) :=
    algebraicExtension_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ)
  have hveU := (MaxUnram ℓ).valuativeExtension
  rw [Valuation.mem_integer_iff, ← map_one (valuation (MaxUnram ℓ)),
    ← (valuation (MaxUnram ℓ)).vle_iff_le, ← hveU.vle_iff_vle,
    IntermediateField.algebraMap_apply (MaxUnram ℓ) _, map_one,
    algebraicExtensionValuativeRel_vle_iff, norm_eq_algebraicExtensionNormedField ℓ y,
    norm_eq_algebraicExtensionNormedField ℓ 1, norm_one]
  exact hyN
private def maxUnramIntToPB : 𝒪[MaxUnram ℓ] →+* powerBoundedSubring ℂ_[ℓ] where
  toFun x := ⟨algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (x.1 : PadicAlgCl ℓ),
    mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr <| by
      rw [← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ]
      exact norm_maxUnramInt_le_one ℓ x)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
private lemma mem_unramifiedInt_of_maxUnramInt (x : 𝒪[MaxUnram ℓ]) (f : ℕ)
    (hxf : x.1.1 ∈ unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f) :
    let Uf := unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f
    let _ : ValuativeRel Uf := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) Uf
    (⟨x.1.1, hxf⟩ : Uf) ∈ 𝒪[Uf] := by
  let Uf := unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f
  let _ : ValuativeRel Uf := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : ValuativeExtension ℚ_[ℓ] Uf :=
    finiteIntermediateField_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  let _ : ValuativeRel (PadicAlgCl ℓ) := algebraicExtensionValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ)
  have _ : ValuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) :=
    algebraicExtension_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ)
  have hveUf := Uf.valuativeExtension
  rw [Valuation.mem_integer_iff, ← map_one (valuation Uf), ← (valuation Uf).vle_iff_le,
    ← hveUf.vle_iff_vle, IntermediateField.algebraMap_apply Uf _, map_one,
    algebraicExtensionValuativeRel_vle_iff, norm_eq_algebraicExtensionNormedField ℓ x.1.1,
    norm_eq_algebraicExtensionNormedField ℓ 1, norm_one]
  exact norm_maxUnramInt_le_one ℓ x
private lemma maxUnramIntToPB_mem_span_of_mem_maxIdeal
    (x : 𝒪[MaxUnram ℓ]) (hx : x ∈ 𝓂[MaxUnram ℓ]) :
    maxUnramIntToPB ℓ x ∈ Ideal.span {(ℓ : powerBoundedSubring ℂ_[ℓ])} := by
  have hx_nonunit : ¬IsUnit x := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.1.2
  let Uf := unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f
  let _ : ValuativeRel Uf := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  let _ : TopologicalSpace Uf := finiteIntermediateFieldTopology ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsNonarchimedeanLocalField Uf :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : ValuativeExtension ℚ_[ℓ] Uf :=
    finiteIntermediateField_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsUnramified ℚ_[ℓ] Uf := isUnramified_unramifiedExtension
  let incUf : Uf →ₐ[ℚ_[ℓ]] MaxUnram ℓ :=
    IntermediateField.inclusion (unramifiedExtension_le_maximalUnramifiedExtension _ _ f)
  let x_f : 𝒪[Uf] := ⟨⟨x.1.1, hxf⟩, mem_unramifiedInt_of_maxUnramInt ℓ x f hxf⟩
  have hmap_xf : incUf.integerRingHom x_f = x :=
    Subtype.ext (AlgHom.coe_integerRingHom_apply incUf x_f)
  have hxf_max : x_f ∈ 𝓂[Uf] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ hx_nonunit (hmap_xf ▸ hu.map incUf.integerRingHom.toRingHom)
  have hirr_ℓ : Irreducible (ℓ : 𝒪[Uf]) := by
    simpa only [map_natCast] using IsUnramified.irreducible_algebraMap (K := ℚ_[ℓ]) (L := Uf)
        (TauCeti.Padic.irreducible_natCast_self ℓ)
  rw [hirr_ℓ.maximalIdeal_eq, Ideal.mem_span_singleton] at hxf_max
  obtain ⟨q_f, hqf⟩ := hxf_max
  have hx_eq : x = (ℓ : 𝒪[MaxUnram ℓ]) * incUf.integerRingHom q_f := by
    rw [← hmap_xf, hqf, map_mul, map_natCast]
  rw [hx_eq, map_mul, map_natCast]
  exact Ideal.mem_span_singleton.mpr ⟨maxUnramIntToPB ℓ (incUf.integerRingHom q_f), rfl⟩
private def kurToModP : 𝓀[MaxUnram ℓ] →+* ModP (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  Ideal.Quotient.lift 𝓂[MaxUnram ℓ]
    ((Ideal.Quotient.mk (Ideal.span {(ℓ : powerBoundedSubring ℂ_[ℓ])})).comp (maxUnramIntToPB ℓ))
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (maxUnramIntToPB_mem_span_of_mem_maxIdeal ℓ x hx)
private lemma not_isUnit_ell_powerBounded : ¬IsUnit (ℓ : powerBoundedSubring ℂ_[ℓ]) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  rintro ⟨u, hu⟩
  have hm : ((u : PB) : ℂ_[ℓ]) * (((u⁻¹ : PBˣ) : PB) : ℂ_[ℓ]) = 1 :=
    congrArg (fun z : PB ↦ (z : ℂ_[ℓ])) (Units.mul_inv u)
  have h1 : ‖(((u : PB) : ℂ_[ℓ]) * (((u⁻¹ : PBˣ) : PB) : ℂ_[ℓ]))‖ = 1 := by rw [hm, norm_one]
  have hu_c : ((u : PB) : ℂ_[ℓ]) = (ℓ : ℂ_[ℓ]) := congrArg Subtype.val hu
  rw [norm_mul, hu_c] at h1
  have hlt1 : ‖(ℓ : ℂ_[ℓ])‖ < 1 := by
    have hc1 : (ℓ : ℂ_[ℓ]) = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ℓ : PadicAlgCl ℓ) :=
      (map_natCast _ ℓ).symm
    have hc2 : (ℓ : PadicAlgCl ℓ) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (ℓ : ℚ_[ℓ]) :=
      (map_natCast _ ℓ).symm
    rw [hc1, ← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ, hc2, PadicAlgCl.norm_extends]
    exact _root_.Padic.norm_p_lt_one
  have hle1 : ‖(((u⁻¹ : PBˣ) : PB) : ℂ_[ℓ])‖ ≤ 1 :=
    isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp ((u⁻¹ : PBˣ) : PB).2)
  have hprod_lt : ‖(ℓ : ℂ_[ℓ])‖ * ‖(((u⁻¹ : PBˣ) : PB) : ℂ_[ℓ])‖ < 1 :=
    calc ‖(ℓ : ℂ_[ℓ])‖ * ‖(((u⁻¹ : PBˣ) : PB) : ℂ_[ℓ])‖
        ≤ ‖(ℓ : ℂ_[ℓ])‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖(ℓ : ℂ_[ℓ])‖ := mul_one _
      _ < 1 := hlt1
  linarith
private instance instCharPMaxUnramResidue : CharP 𝓀[MaxUnram ℓ] ℓ := ⟨fun n ↦ ⟨fun hn0 ↦ by
    let PB := powerBoundedSubring ℂ_[ℓ]
    have hmk0 : (n : ModP PB ℓ) = 0 := by rw [← map_natCast (kurToModP ℓ), hn0, map_zero]
    have hmem : (n : PB) ∈ Ideal.span {(ℓ : PB)} := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    by_contra hndvd
    have hcop : Nat.Coprime n ℓ := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez : (n : ℤ) * Nat.gcdA n ℓ + (ℓ : ℤ) * Nat.gcdB n ℓ = 1 := by
      have hg := Nat.gcd_eq_gcd_ab n ℓ
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg.symm
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have h1_eq : (1 : PB) = (ℓ : PB) * (q * (Nat.gcdA n ℓ : PB) + (Nat.gcdB n ℓ : PB)) := by
      have hb := congrArg (Int.cast : ℤ → PB) hbez
      push_cast at hb
      rw [hq] at hb
      linear_combination -hb
    exact not_isUnit_ell_powerBounded ℓ (IsUnit.of_mul_eq_one _ h1_eq.symm),
    fun ⟨k, hk⟩ ↦ by
      have hℓ_mem : (ℓ : 𝒪[MaxUnram ℓ]) ∈ 𝓂[MaxUnram ℓ] := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun hu ↦ not_isUnit_ell_powerBounded ℓ
          (by simpa only [map_natCast] using hu.map (maxUnramIntToPB ℓ))
      have hres0 : IsLocalRing.residue 𝒪[MaxUnram ℓ] (ℓ : 𝒪[MaxUnram ℓ]) = 0 :=
        (IsLocalRing.residue_eq_zero_iff (ℓ : 𝒪[MaxUnram ℓ])).mpr hℓ_mem
      change IsLocalRing.residue 𝒪[MaxUnram ℓ] (n : 𝒪[MaxUnram ℓ]) = 0
      rw [hk, Nat.cast_mul, map_mul, hres0, zero_mul]⟩⟩
private instance instPerfectRingMaxUnramResidue : PerfectRing 𝓀[MaxUnram ℓ] ℓ := by
  refine PerfectRing.ofSurjective 𝓀[MaxUnram ℓ] ℓ fun α ↦ ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective α
  obtain ⟨f, hf_ne, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.1.2
  let Uf := unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f
  let _ : ValuativeRel Uf := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  let _ : TopologicalSpace Uf := finiteIntermediateFieldTopology ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsNonarchimedeanLocalField Uf :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : ValuativeExtension ℚ_[ℓ] Uf :=
    finiteIntermediateField_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsUnramified ℚ_[ℓ] Uf := isUnramified_unramifiedExtension
  let incUf : Uf →ₐ[ℚ_[ℓ]] MaxUnram ℓ :=
    IntermediateField.inclusion (unramifiedExtension_le_maximalUnramifiedExtension _ _ f)
  let x_f : 𝒪[Uf] := ⟨⟨x.1.1, hxf⟩, mem_unramifiedInt_of_maxUnramInt ℓ x f hxf⟩
  have hcard_f : Nat.card 𝓀[Uf] = ℓ ^ f := by
    rw [natCard_residueField ℚ_[ℓ] Uf, _root_.Padic.natCard_residueField,
      IsUnramified.inertiaDegree_eq_finrank, finrank_unramifiedExtension hf_ne]
  let ω_f : 𝒪[Uf] := teichmullerLift Uf (IsLocalRing.residue 𝒪[Uf] x_f)
  have hω_pow : ω_f ^ (ℓ ^ f) = ω_f := hcard_f ▸ teichmullerLift_pow_natCard Uf _
  let y_f : 𝒪[Uf] := ω_f ^ (ℓ ^ (f - 1))
  have hy_pow : y_f ^ ℓ = ω_f := by
    dsimp only [y_f]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hf_ne), hω_pow]
  refine ⟨IsLocalRing.residue 𝒪[MaxUnram ℓ] (incUf.integerRingHom y_f), ?_⟩
  change (IsLocalRing.residue 𝒪[MaxUnram ℓ] (incUf.integerRingHom y_f)) ^ ℓ =
    IsLocalRing.residue 𝒪[MaxUnram ℓ] x
  have hx_eq : incUf.integerRingHom x_f = x :=
    Subtype.ext (AlgHom.coe_integerRingHom_apply incUf x_f)
  rw [← map_pow, ← map_pow, hy_pow, ← AlgHom.residueFieldHom_residue,
    residue_teichmullerLift Uf _, AlgHom.residueFieldHom_residue, hx_eq]
private def perfectionSection (R : Type*) [CommRing R] [CharP R ℓ] [PerfectRing R ℓ] :
    R →+* Perfection R ℓ where
  toFun α :=
    { val := fun n ↦ ((frobeniusEquiv R ℓ).symm ^ n) α
      property := fun n ↦ by
        change (((frobeniusEquiv R ℓ).symm ^ (n + 1)) α) ^ ℓ = ((frobeniusEquiv R ℓ).symm ^ n) α
        rw [pow_succ']
        exact (frobeniusEquiv R ℓ).apply_symm_apply (((frobeniusEquiv R ℓ).symm ^ n) α) }
  map_one' := Perfection.ext fun n ↦ by
    change ((frobeniusEquiv R ℓ).symm ^ n) 1 = 1
    exact map_one _
  map_mul' a b := Perfection.ext fun n ↦ by
    change ((frobeniusEquiv R ℓ).symm ^ n) (a * b) =
      ((frobeniusEquiv R ℓ).symm ^ n) a * ((frobeniusEquiv R ℓ).symm ^ n) b
    exact map_mul _ a b
  map_zero' := Perfection.ext fun n ↦ by
    change ((frobeniusEquiv R ℓ).symm ^ n) 0 = 0
    exact map_zero _
  map_add' a b := Perfection.ext fun n ↦ by
    change ((frobeniusEquiv R ℓ).symm ^ n) (a + b) =
      ((frobeniusEquiv R ℓ).symm ^ n) a + ((frobeniusEquiv R ℓ).symm ^ n) b
    exact map_add _ a b
private lemma frobeniusEquiv_symm_pow_comm {R : Type*} [CommRing R] [CharP R ℓ] [PerfectRing R ℓ]
    (e : R ≃+* R) (n : ℕ) (z : R) :
    ((frobeniusEquiv R ℓ).symm ^ n) (e z) = e (((frobeniusEquiv R ℓ).symm ^ n) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (frobeniusEquiv R ℓ).symm (((frobeniusEquiv R ℓ).symm ^ n) (e z)) =
      e ((frobeniusEquiv R ℓ).symm (((frobeniusEquiv R ℓ).symm ^ n) z))
    rw [ih]
    apply (frobeniusEquiv R ℓ).injective
    rw [(frobeniusEquiv R ℓ).apply_symm_apply]
    have hrhs : frobeniusEquiv R ℓ
        (e ((frobeniusEquiv R ℓ).symm (((frobeniusEquiv R ℓ).symm ^ n) z))) =
        (e ((frobeniusEquiv R ℓ).symm (((frobeniusEquiv R ℓ).symm ^ n) z))) ^ ℓ := rfl
    rw [hrhs, ← map_pow]
    exact congrArg e ((frobeniusEquiv R ℓ).apply_symm_apply _).symm
private def kurToPreTilt : 𝓀[MaxUnram ℓ] →+* PreTilt (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (Perfection.map ℓ (kurToModP ℓ)).comp (perfectionSection ℓ 𝓀[MaxUnram ℓ])
private def kurGalEquiv : Gal(MaxUnram ℓ/ℚ_[ℓ]) →* (𝓀[MaxUnram ℓ] ≃+* 𝓀[MaxUnram ℓ]) where
  toFun γ :=
    { toFun := γ.toAlgHom.residueFieldHom
      invFun := γ.symm.toAlgHom.residueFieldHom
      left_inv := fun α ↦ by
        change (γ.symm.toAlgHom.residueFieldHom.comp γ.toAlgHom.residueFieldHom) α = α
        rw [← AlgHom.residueFieldHom_comp]
        have h1 : γ.symm.toAlgHom.comp γ.toAlgHom = AlgHom.id ℚ_[ℓ] (MaxUnram ℓ) :=
          AlgEquiv.symm_comp γ
        rw [h1, AlgHom.residueFieldHom_id, AlgHom.id_apply]
      right_inv := fun α ↦ by
        change (γ.toAlgHom.residueFieldHom.comp γ.symm.toAlgHom.residueFieldHom) α = α
        rw [← AlgHom.residueFieldHom_comp]
        have h1 : γ.toAlgHom.comp γ.symm.toAlgHom = AlgHom.id ℚ_[ℓ] (MaxUnram ℓ) :=
          AlgHom.ext γ.apply_symm_apply
        rw [h1, AlgHom.residueFieldHom_id, AlgHom.id_apply]
      map_mul' := map_mul γ.toAlgHom.residueFieldHom
      map_add' := map_add γ.toAlgHom.residueFieldHom }
  map_one' := RingEquiv.ext fun α ↦ by
    change (AlgHom.id ℚ_[ℓ] (MaxUnram ℓ)).residueFieldHom α = α
    rw [AlgHom.residueFieldHom_id, AlgHom.id_apply]
  map_mul' γ₁ γ₂ := RingEquiv.ext fun α ↦ by
    change (γ₁ * γ₂).toAlgHom.residueFieldHom α =
      γ₁.toAlgHom.residueFieldHom (γ₂.toAlgHom.residueFieldHom α)
    have hmul : (γ₁ * γ₂).toAlgHom = γ₁.toAlgHom.comp γ₂.toAlgHom := rfl
    rw [hmul, AlgHom.residueFieldHom_comp, AlgHom.comp_apply]

private lemma kurGalEquiv_apply (γ : Gal(MaxUnram ℓ/ℚ_[ℓ])) (α : 𝓀[MaxUnram ℓ]) :
    kurGalEquiv ℓ γ α = γ.toAlgHom.residueFieldHom α := rfl

private lemma kurToPreTilt_coeff (m : ℕ) (z : 𝓀[MaxUnram ℓ]) :
    Perfection.coeff (ModP (powerBoundedSubring ℂ_[ℓ]) ℓ) ℓ m (kurToPreTilt ℓ z) =
      kurToModP ℓ (((frobeniusEquiv 𝓀[MaxUnram ℓ] ℓ).symm ^ m) z) :=
  Perfection.coeff_map ℓ (kurToModP ℓ) (perfectionSection ℓ 𝓀[MaxUnram ℓ] z) m

private lemma kurToModP_galEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : 𝒪[MaxUnram ℓ]) :
    PadicHodge.modPRingHom ℓ
        (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
          (powerBoundedSubring ℂ_[ℓ]) g)
        (kurToModP ℓ (IsLocalRing.residue 𝒪[MaxUnram ℓ] x)) =
      kurToModP ℓ (kurGalEquiv ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] g)
        (IsLocalRing.residue 𝒪[MaxUnram ℓ] x)) := by
  let γ := restrictMaximalUnramifiedHom ℚ_[ℓ] g
  have h1 : PadicHodge.modPRingHom ℓ
      (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g)
      (kurToModP ℓ (IsLocalRing.residue 𝒪[MaxUnram ℓ] x)) =
      Ideal.Quotient.mk (Ideal.span {(ℓ : powerBoundedSubring ℂ_[ℓ])})
        (g • maxUnramIntToPB ℓ x) := PadicHodge.modPRingHom_mk ℓ _ (maxUnramIntToPB ℓ x)
  have h2 : kurToModP ℓ (kurGalEquiv ℓ γ (IsLocalRing.residue 𝒪[MaxUnram ℓ] x)) =
      Ideal.Quotient.mk (Ideal.span {(ℓ : powerBoundedSubring ℂ_[ℓ])})
        (maxUnramIntToPB ℓ (γ.toAlgHom.integerRingHom x)) := by
    rw [kurGalEquiv_apply, AlgHom.residueFieldHom_residue]
    rfl
  rw [h1, h2]
  congr 1; apply Subtype.ext
  have hgx : (((γ.toAlgHom.integerRingHom x) : MaxUnram ℓ) : PadicAlgCl ℓ) =
      ((γ x.1 : MaxUnram ℓ) : PadicAlgCl ℓ) :=
    congrArg Subtype.val (AlgHom.coe_integerRingHom_apply γ.toAlgHom x)
  change padicComplexGalEquiv ℓ g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x.1.1) =
    algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (((γ.toAlgHom.integerRingHom x) : MaxUnram ℓ) : PadicAlgCl ℓ)
  rw [hgx, ← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe,
    restrictMaximalUnramifiedHom_coe_apply, PadicComplex.coe_eq ℓ]
  rfl

private lemma kurToModP_galEquiv_elem (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (β : 𝓀[MaxUnram ℓ]) :
    PadicHodge.modPRingHom ℓ
        (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
          (powerBoundedSubring ℂ_[ℓ]) g)
        (kurToModP ℓ β) =
      kurToModP ℓ (kurGalEquiv ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] g) β) :=
  let ⟨x, hx⟩ := IsLocalRing.residue_surjective β
  hx ▸ kurToModP_galEquiv ℓ g x

private lemma periodTiltMap_kurToPreTilt (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (α : 𝓀[MaxUnram ℓ]) :
    PadicHodge.periodTiltMap ℓ (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
        (powerBoundedSubring ℂ_[ℓ]) g)
      (kurToPreTilt ℓ α) =
      kurToPreTilt ℓ (kurGalEquiv ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] g) α) :=
  let γ := restrictMaximalUnramifiedHom ℚ_[ℓ] g
  Perfection.ext fun n ↦
    (PadicHodge.coeff_periodTiltMap ℓ
      (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g)
      n (kurToPreTilt ℓ α)).trans <|
      (congrArg
        (PadicHodge.modPRingHom ℓ (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
          (powerBoundedSubring ℂ_[ℓ]) g))
        (kurToPreTilt_coeff ℓ n α)).trans <|
        (kurToModP_galEquiv_elem ℓ g (((frobeniusEquiv 𝓀[MaxUnram ℓ] ℓ).symm ^ n) α)).trans <|
          (congrArg (kurToModP ℓ)
            (frobeniusEquiv_symm_pow_comm ℓ (kurGalEquiv ℓ γ) n α).symm).trans
            (kurToPreTilt_coeff ℓ n (kurGalEquiv ℓ γ α)).symm

private lemma exists_teichmuller_rep_in_unramified {f : ℕ} (hf_ne : f ≠ 0)
    (x : 𝒪[MaxUnram ℓ]) (hxf : x.1.1 ∈ unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f) :
    ∃ y : 𝒪[MaxUnram ℓ],
      IsLocalRing.residue 𝒪[MaxUnram ℓ] x = IsLocalRing.residue 𝒪[MaxUnram ℓ] y ∧
      y.1 ^ (Nat.card 𝓀[ℚ_[ℓ]] ^ f) = y.1 := by
  let Uf := unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f
  let _ : ValuativeRel Uf := finiteIntermediateFieldValuativeRel ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  let _ : TopologicalSpace Uf := finiteIntermediateFieldTopology ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsNonarchimedeanLocalField Uf :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : ValuativeExtension ℚ_[ℓ] Uf :=
    finiteIntermediateField_valuativeExtension ℚ_[ℓ] (PadicAlgCl ℓ) Uf
  have _ : IsUnramified ℚ_[ℓ] Uf := isUnramified_unramifiedExtension
  let incUf : Uf →ₐ[ℚ_[ℓ]] MaxUnram ℓ :=
    IntermediateField.inclusion (unramifiedExtension_le_maximalUnramifiedExtension _ _ f)
  let x_f : 𝒪[Uf] := ⟨⟨x.1.1, hxf⟩, mem_unramifiedInt_of_maxUnramInt ℓ x f hxf⟩
  let ω_f : 𝒪[Uf] := teichmullerLift Uf (IsLocalRing.residue 𝒪[Uf] x_f)
  have hcard_f : Nat.card 𝓀[Uf] = ℓ ^ f := by
    rw [natCard_residueField ℚ_[ℓ] Uf, _root_.Padic.natCard_residueField,
      IsUnramified.inertiaDegree_eq_finrank, finrank_unramifiedExtension hf_ne]
  have hω_pow : (incUf.integerRingHom ω_f).1 ^ (Nat.card 𝓀[ℚ_[ℓ]] ^ f) =
      (incUf.integerRingHom ω_f).1 := by
    rw [_root_.Padic.natCard_residueField]
    have h1 : ω_f ^ (ℓ ^ f) = ω_f := hcard_f ▸ teichmullerLift_pow_natCard Uf _
    have h2 : ((ω_f : Uf) : PadicAlgCl ℓ) ^ (ℓ ^ f) = ((ω_f : Uf) : PadicAlgCl ℓ) := by
      simpa only [Subring.coe_pow, IntermediateField.coe_pow] using
        congrArg (fun u : 𝒪[Uf] ↦ ((u : Uf) : PadicAlgCl ℓ)) h1
    apply Subtype.ext
    simpa only [incUf, IntermediateField.coe_pow, AlgHom.coe_integerRingHom_apply,
      IntermediateField.coe_inclusion] using h2
  have hres_eq : IsLocalRing.residue 𝒪[MaxUnram ℓ] x =
      IsLocalRing.residue 𝒪[MaxUnram ℓ] (incUf.integerRingHom ω_f) := by
    have hx_eq : x = incUf.integerRingHom x_f :=
      Subtype.ext (AlgHom.coe_integerRingHom_apply incUf x_f).symm
    have hres_f : IsLocalRing.residue 𝒪[Uf] x_f = IsLocalRing.residue 𝒪[Uf] ω_f :=
      (residue_teichmullerLift Uf _).symm
    have hmap := congrArg incUf.residueFieldHom hres_f
    rw [AlgHom.residueFieldHom_residue, AlgHom.residueFieldHom_residue] at hmap
    exact hx_eq.symm ▸ hmap
  exact ⟨incUf.integerRingHom ω_f, hres_eq, hω_pow⟩

private lemma maxUnram_frob_integerRingHom_eq_pow {f : ℕ} (hf_ne : f ≠ 0)
    (y : 𝒪[MaxUnram ℓ]) (hy_pow : y.1 ^ (Nat.card 𝓀[ℚ_[ℓ]] ^ f) = y.1) :
    (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ)).toAlgHom.integerRingHom y = y ^ ℓ := by
  have hfrob_y := maximalUnramifiedFrobenius_pow_apply_of_pow_natCard_pow_eq_self
    (K := ℚ_[ℓ]) (Ω := PadicAlgCl ℓ) (n := 1) hf_ne hy_pow
  rw [pow_one, _root_.Padic.natCard_residueField, pow_one] at hfrob_y
  apply Subtype.ext
  rw [AlgHom.coe_integerRingHom_apply, Subring.coe_pow, AlgEquiv.coe_toAlgHom]
  exact hfrob_y

private lemma kurGalEquiv_frobenius_residue (x : 𝒪[MaxUnram ℓ]) :
    kurGalEquiv ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ))
      (IsLocalRing.residue 𝒪[MaxUnram ℓ] x) =
      (IsLocalRing.residue 𝒪[MaxUnram ℓ] x) ^ ℓ :=
  let ⟨_, hf_ne, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.1.2
  let ⟨y, hres_eq, hy_pow⟩ := exists_teichmuller_rep_in_unramified ℓ hf_ne x hxf
  let h_int := maxUnram_frob_integerRingHom_eq_pow ℓ hf_ne y hy_pow
  (congrArg (kurGalEquiv ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ))) hres_eq).trans <|
    (kurGalEquiv_apply ℓ _ _).trans <|
      (AlgHom.residueFieldHom_residue _ y).trans <|
        (congrArg (IsLocalRing.residue 𝒪[MaxUnram ℓ]) h_int).trans <|
          (map_pow (IsLocalRing.residue 𝒪[MaxUnram ℓ]) y ℓ).trans <|
            congrArg (· ^ ℓ) hres_eq.symm

private lemma kurGalEquiv_frobenius (α : 𝓀[MaxUnram ℓ]) :
    kurGalEquiv ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ)) α = α ^ ℓ :=
  let ⟨x, hx⟩ := IsLocalRing.residue_surjective α
  hx ▸ kurGalEquiv_frobenius_residue ℓ x
private lemma exists_artin_schreier_root_kur {s : ℕ} (hs : 1 ≤ s) (α : 𝓀[MaxUnram ℓ]) :
    ∃ c : 𝓀[MaxUnram ℓ], c ^ (ℓ ^ s) - c + α = 0 := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective α
  let P : (PadicAlgCl ℓ)[X] := X ^ (ℓ ^ s) - X + C (x.1 : PadicAlgCl ℓ)
  have hqs_gt : 1 < ℓ ^ s := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hs) hp.out.one_lt
  have hdeg1 : (X ^ (ℓ ^ s) - X : (PadicAlgCl ℓ)[X]).degree = (ℓ ^ s : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow (ℓ ^ s)
    · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast hqs_gt
  have hdegP : 0 < P.degree := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt, hdeg1]
    · exact_mod_cast (zero_lt_one.trans hqs_gt)
    · rw [hdeg1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (zero_lt_one.trans hqs_gt))
  obtain ⟨y, hy_root⟩ := IsAlgClosed.exists_root P (ne_of_gt hdegP)
  have hy_eq : y ^ (ℓ ^ s) - y + (x.1 : PadicAlgCl ℓ) = 0 := by
    simpa only [Polynomial.IsRoot.def, P, eval_add, eval_sub, eval_pow, eval_X, eval_C]
      using hy_root
  obtain ⟨hyN, hyU⟩ :=
    mem_maxUnramified_of_artin_schreier_root ℓ hs x.1.2 (norm_maxUnramInt_le_one ℓ x) hy_eq
  let y_O : 𝒪[MaxUnram ℓ] := ⟨⟨y, hyU⟩, mem_maxUnramInt_of_norm_le_one ℓ y hyU hyN⟩
  refine ⟨IsLocalRing.residue 𝒪[MaxUnram ℓ] y_O, ?_⟩
  have hsumO : y_O ^ (ℓ ^ s) - y_O + x = 0 := Subtype.ext (Subtype.ext hy_eq)
  rw [← map_pow, ← map_sub, ← map_add, hsumO, map_zero]

omit hp in
/-- Abstract $(\ell)$-adic Hensel matrix solver over any $(\ell)$-adically complete ring $W$:
given $B_0 \equiv I_d \pmod{\ell}$, an endomorphism $E : W \to W$, and a root-lifting operator
solving $D + E(\mathrm{lift}(D)) - \mathrm{lift}(D) \in (\ell)$, there exists a matrix
$X \equiv I_d \pmod{\ell}$ satisfying $B_0 E(X) = X$. -/
private lemma exists_hensel_frob_matrix_abstract {W : Type*} [CommRing W]
    [IsAdicComplete (Ideal.span {(ℓ : W)}) W] {d : ℕ}
    (E : W →+* W) (B₀ : Matrix (Fin d) (Fin d) W)
    (hB₀_mod : ∀ i j : Fin d, B₀ i j - (1 : Matrix (Fin d) (Fin d) W) i j ∈ Ideal.span {(ℓ : W)})
    (liftW : W → W) (hlift : ∀ w : W, w + E (liftW w) - liftW w ∈ Ideal.span {(ℓ : W)}) :
    ∃ X_mat : Matrix (Fin d) (Fin d) W,
      (∀ i j : Fin d, X_mat i j - (1 : Matrix (Fin d) (Fin d) W) i j ∈ Ideal.span {(ℓ : W)}) ∧
      B₀ * X_mat.map E = X_mat := by
  have hstep : ∀ (m : ℕ) (Xm : Matrix (Fin d) (Fin d) W),
      (∀ i j : Fin d, (B₀ * Xm.map E) i j - Xm i j ∈ Ideal.span {((ℓ : W) ^ m)}) →
      ∃ Xm' : Matrix (Fin d) (Fin d) W,
        (∀ i j : Fin d, Xm' i j - Xm i j ∈ Ideal.span {((ℓ : W) ^ m)}) ∧
        (∀ i j : Fin d, (B₀ * Xm'.map E) i j - Xm' i j ∈ Ideal.span {((ℓ : W) ^ (m + 1))}) := by
    intro m Xm hXm
    choose Dm hDm using fun i j ↦ Ideal.mem_span_singleton.mp (hXm i j)
    let Ym : Matrix (Fin d) (Fin d) W := fun i j ↦ liftW (Dm i j)
    let Xm' : Matrix (Fin d) (Fin d) W := fun i j ↦ Xm i j + (ℓ : W) ^ m * Ym i j
    refine ⟨Xm', fun i j ↦ Ideal.mem_span_singleton.mpr ⟨Ym i j, by dsimp only [Xm']; ring⟩,
      fun i j ↦ ?_⟩
    have hlhs : (B₀ * Xm'.map E) i j - Xm' i j =
        ((B₀ * Xm.map E) i j - Xm i j) +
          (ℓ : W) ^ m * ((∑ k : Fin d, B₀ i k * E (Ym k j)) - Ym i j) := by
      dsimp only [Matrix.mul_apply, Matrix.map_apply]
      dsimp only [Xm']
      simp only [map_add, map_mul, map_pow, map_natCast]
      have hsplit : (∑ k : Fin d, B₀ i k * (E (Xm k j) + (ℓ : W) ^ m * E (Ym k j))) =
          (∑ k : Fin d, B₀ i k * E (Xm k j)) + (ℓ : W) ^ m * ∑ k : Fin d, B₀ i k * E (Ym k j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]
      ring
    have h1sum : ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) W) i k * E (Ym k j) = E (Ym i j) := by
      simpa only [Matrix.mul_apply, Matrix.map_apply] using
        congrFun (congrFun (Matrix.one_mul (Ym.map E)) i) j
    have hsub_sum : (∑ k : Fin d, B₀ i k * E (Ym k j)) - Ym i j =
        (Dm i j + E (Ym i j) - Ym i j) - Dm i j +
          ∑ k : Fin d, (B₀ i k - (1 : Matrix (Fin d) (Fin d) W) i k) * E (Ym k j) := by
      have hs : ∑ k : Fin d, B₀ i k * E (Ym k j) =
          E (Ym i j) + ∑ k : Fin d, (B₀ i k - (1 : Matrix (Fin d) (Fin d) W) i k) * E (Ym k j) := by
        rw [← h1sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs]
      ring
    have hexp_ij : (B₀ * Xm'.map E) i j - Xm' i j =
        (ℓ : W) ^ m * ((Dm i j + E (Ym i j) - Ym i j) +
            ∑ k : Fin d, (B₀ i k - (1 : Matrix (Fin d) (Fin d) W) i k) * E (Ym k j)) := by
      rw [hlhs, hDm i j, hsub_sum]
      ring
    have hterm1 : Dm i j + E (Ym i j) - Ym i j ∈ Ideal.span {(ℓ : W)} := hlift (Dm i j)
    have hterm2 : (∑ k : Fin d, (B₀ i k - (1 : Matrix (Fin d) (Fin d) W) i k) *
        E (Ym k j)) ∈ Ideal.span {(ℓ : W)} :=
      Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (hB₀_mod i k)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.add_mem _ hterm1 hterm2)
    rw [hexp_ij, hq, pow_succ]
    exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩
  let recX : ∀ n : ℕ, {Xm : Matrix (Fin d) (Fin d) W //
      ∀ i j : Fin d, (B₀ * Xm.map E) i j - Xm i j ∈ Ideal.span {((ℓ : W) ^ (n + 1))}} :=
    Nat.rec ⟨1, fun i j ↦ by
      rw [pow_one]
      have h1 : (1 : Matrix (Fin d) (Fin d) W).map E = 1 := by
        ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
      rw [h1, Matrix.mul_one]
      exact hB₀_mod i j⟩
      fun n prev ↦ ⟨(hstep (n + 1) prev.1 prev.2).choose,
        (hstep (n + 1) prev.1 prev.2).choose_spec.2⟩
  have hrec_diff : ∀ (n : ℕ) (i j : Fin d),
      (recX (n + 1)).1 i j - (recX n).1 i j ∈ Ideal.span {((ℓ : W) ^ (n + 1))} :=
    fun n ↦ (hstep (n + 1) (recX n).1 (recX n).2).choose_spec.1
  have hrec_cauchy : ∀ (i j : Fin d) {m n : ℕ}, m ≤ n →
      (recX m).1 i j ≡ (recX n).1 i j [SMOD (Ideal.span {(ℓ : W)} ^ (m + 1) • ⊤ : Ideal W)] := by
    intro i j m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (Nat.le_add_right m k)
      have h2 := Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow _ (Nat.succ_le_succ (Nat.le_add_right m k))) (hrec_diff (m + k) i j)
      have hsplit : (recX m).1 i j - (recX (m + (k + 1))).1 i j =
          ((recX m).1 i j - (recX (m + k)).1 i j) -
            ((recX (m + k + 1)).1 i j - (recX (m + k)).1 i j) := by
        rw [show m + (k + 1) = m + k + 1 by omega]
        ring
      rw [hsplit]
      exact Ideal.sub_mem _ h1 h2
  have hex_lim : ∀ i j : Fin d, ∃ x : W, ∀ m : ℕ,
      (recX m).1 i j - x ∈ Ideal.span {((ℓ : W) ^ (m + 1))} := fun i j ↦ by
    have hc : ∀ {m n : ℕ}, m ≤ n →
        (recX m).1 i j ≡ (recX n).1 i j
          [SMOD (Ideal.span {(ℓ : W)} ^ m • ⊤ : Ideal W)] := fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
      have h1 := hrec_cauchy i j hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at h1
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ m)) h1
    obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := Ideal.span {(ℓ : W)}) (fun m ↦ (recX m).1 i j) hc
    refine ⟨x, fun m ↦ ?_⟩
    have hm1 := hx (m + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at hm1
    have hsub : (recX m).1 i j - x =
        ((recX (m + 1)).1 i j - x) - ((recX (m + 1)).1 i j - (recX m).1 i j) := by ring
    rw [hsub]
    exact Ideal.sub_mem _ hm1 (hrec_diff m i j)
  let X_mat : Matrix (Fin d) (Fin d) W := fun i j ↦ (hex_lim i j).choose
  have hX_lim : ∀ (m : ℕ) (i j : Fin d),
      (recX m).1 i j - X_mat i j ∈ Ideal.span {((ℓ : W) ^ (m + 1))} :=
    fun m i j ↦ (hex_lim i j).choose_spec m
  refine ⟨X_mat, fun i j ↦ by
    have h0 := Submodule.neg_mem _ (hX_lim 0 i j)
    change -((1 : Matrix (Fin d) (Fin d) W) i j - X_mat i j) ∈ Ideal.span {((ℓ : W) ^ 1)} at h0
    simpa only [pow_one, neg_sub] using h0, ?_⟩
  ext i j
  suffices h0 : (B₀ * X_mat.map E) i j - X_mat i j = 0 from eq_of_sub_eq_zero h0
  refine IsHausdorff.haus' (I := Ideal.span {(ℓ : W)}) _ fun m ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  have hdiff : ((B₀ * X_mat.map E) i j - X_mat i j) -
      ((B₀ * (recX m).1.map E) i j - (recX m).1 i j) ∈
      Ideal.span {((ℓ : W) ^ (m + 1))} := by
    have hrew : ((B₀ * X_mat.map E) i j - X_mat i j) -
        ((B₀ * (recX m).1.map E) i j - (recX m).1 i j) =
        (∑ k : Fin d, B₀ i k * E (X_mat k j - (recX m).1 k j)) - (X_mat i j - (recX m).1 i j) := by
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
      have hs_eq : (∑ k : Fin d, (B₀ i k * E (X_mat k j) - B₀ i k * E ((recX m).1 k j))) =
          ∑ k : Fin d, B₀ i k * E (X_mat k j - (recX m).1 k j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [map_sub, mul_sub]
      rw [hs_eq]
    rw [hrew]
    refine Ideal.sub_mem _ (Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ ?_) ?_
    · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Submodule.neg_mem _ (hX_lim m k j))
      rw [neg_sub] at hq
      rw [hq, map_mul, map_pow, map_natCast]
      exact Ideal.mem_span_singleton.mpr ⟨E q, rfl⟩
    · simpa only [neg_sub] using Submodule.neg_mem _ (hX_lim m i j)
  have htot := Ideal.add_mem _ hdiff ((recX m).2 i j)
  rw [sub_add_cancel] at htot
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ m)) htot

/-- Abstract subgroup stabilizer and $(\ell)$-adic approximation lemma for unramified matrix
cocycles over a Hausdorff ring $W$. -/
private lemma cocycle_matrix_eq_of_dense_frob {H Q W : Type*} [Group H] [Group Q] [CommRing W]
    [IsHausdorff (Ideal.span {(ℓ : W)}) W] {d : ℕ}
    (res : H →* Q) (wAct : Q →* (W ≃+* W)) (zToW : ℤ_[ℓ] →+* W)
    (hzToW : ∀ (q : Q) (c : ℤ_[ℓ]), wAct q (zToW c) = zToW c) (A : H →* GL (Fin d) ℤ_[ℓ])
    (X_mat : Matrix (Fin d) (Fin d) W)
    (σ : H) (hσ : ((A σ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
      (X_mat.map (wAct (res σ))) = X_mat) (hinert : ∀ i : H, res i = 1 → A i = 1)
    (happrox : ∀ (g : H) (N : ℕ), ∃ (k : ℤ) (i_h w : H), res i_h = 1 ∧ g = σ ^ k * i_h * w ∧
      (∀ a b : Fin d, ((A w : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) a b -
        (1 : Matrix (Fin d) (Fin d) W) a b ∈ Ideal.span {((ℓ : W) ^ N)}) ∧
      (∀ a b : Fin d, wAct (res w) (X_mat a b) - X_mat a b ∈ Ideal.span {((ℓ : W) ^ N)})) (g : H) :
    ((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * (X_mat.map (wAct (res g))) = X_mat := by
  let S_good : Subgroup H :=
    { carrier := {h | ((A h : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
          (X_mat.map (wAct (res h))) = X_mat}
      one_mem' := by
        change ((A 1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * (X_mat.map (wAct (res 1))) = X_mat
        rw [map_one, Units.val_one, map_one, map_one]
        have h1 : ((1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) = 1 := by
          ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
        have h2 : X_mat.map (1 : W ≃+* W) = X_mat := by ext a b; rfl
        rw [h1, h2, one_mul]
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change ((A (g₁ * g₂) : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
          (X_mat.map (wAct (res (g₁ * g₂)))) = X_mat
        have hmA : (A (g₁ * g₂) : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW =
            ((A g₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
              ((A g₂ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) := by
          rw [map_mul, Units.val_mul, Matrix.map_mul]
        have hmX : X_mat.map (wAct (res (g₁ * g₂))) =
            (X_mat.map (wAct (res g₂))).map (wAct (res g₁)) := by
          ext a b
          change wAct (res (g₁ * g₂)) (X_mat a b) = _
          rw [map_mul, map_mul]
          rfl
        have hmA2 : ((A g₂ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) =
            ((A g₂ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW).map (wAct (res g₁)) := by
          ext a b
          exact (hzToW _ _).symm
        rw [hmA, hmX, mul_assoc, hmA2, ← Matrix.map_mul, h₂, h₁]
      inv_mem' := fun {g₁} h₁ ↦ by
        let q := res g₁
        have hmap_inv := congrArg (fun Z : Matrix (Fin d) (Fin d) W ↦ Z.map (wAct q⁻¹)) h₁
        have hX_inv : (X_mat.map (wAct q)).map (wAct q⁻¹) = X_mat := by
          ext a b
          change (wAct q⁻¹ * wAct q) (X_mat a b) = X_mat a b
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
        have hA_inv : ((A g₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW).map (wAct q⁻¹) =
            (A g₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW := by
          ext a b
          exact hzToW _ _
        rw [Matrix.map_mul, hA_inv, hX_inv] at hmap_inv
        have hmul_left := congrArg (((A g₁⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * ·)
          hmap_inv.symm
        have hcancel : ((A g₁⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
            ((A g₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) = 1 := by
          rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
          ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
        rw [← mul_assoc, hcancel, one_mul] at hmul_left
        have hq_eq : wAct (res g₁⁻¹) = wAct q⁻¹ := congrArg wAct (map_inv res g₁)
        change ((A g₁⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
          (X_mat.map (wAct (res g₁⁻¹))) = X_mat
        rw [hq_eq]
        exact hmul_left }
  have hinert_good : ∀ i_h : H, res i_h = 1 → i_h ∈ S_good := fun i_h hi ↦ by
    change ((A i_h : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * (X_mat.map (wAct (res i_h))) = X_mat
    rw [hinert i_h hi, Units.val_one, hi, map_one]
    have h1 : ((1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) = 1 := by
      ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
    have h2 : X_mat.map (1 : W ≃+* W) = X_mat := by ext a b; rfl
    rw [h1, h2, one_mul]
  ext i j
  suffices h0 : (((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
      (X_mat.map (wAct (res g)))) i j - X_mat i j = 0 from eq_of_sub_eq_zero h0
  refine IsHausdorff.haus' (I := Ideal.span {(ℓ : W)}) _ fun N ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  obtain ⟨k, i_h, w₁, hi_res, hg_decomp, hw₁_A, hw₁_X⟩ := happrox g N
  let s₀ : H := σ ^ k * i_h
  have hs₀_good : s₀ ∈ S_good := S_good.mul_mem (S_good.zpow_mem hσ k) (hinert_good i_h hi_res)
  let q_s := res s₀
  let q_w := res w₁
  let A_s : Matrix (Fin d) (Fin d) W := (A s₀ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW
  let A_w : Matrix (Fin d) (Fin d) W := (A w₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW
  let Δ_w : Matrix (Fin d) (Fin d) W := A_w * (X_mat.map (wAct q_w)) - X_mat
  have hΔ_mem : ∀ a b : Fin d, Δ_w a b ∈ Ideal.span {((ℓ : W) ^ N)} := fun a b ↦ by
    have hsplit : Δ_w a b =
        (∑ r : Fin d, (A_w a r - (1 : Matrix (Fin d) (Fin d) W) a r) * wAct q_w (X_mat r b)) +
          (wAct q_w (X_mat a b) - X_mat a b) := by
      dsimp only [Δ_w, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
      have h1sum : ∑ r : Fin d, (1 : Matrix (Fin d) (Fin d) W) a r * wAct q_w (X_mat r b) =
          wAct q_w (X_mat a b) := by
        simpa only [Matrix.mul_apply, Matrix.map_apply] using
          congrFun (congrFun (Matrix.one_mul (X_mat.map (wAct q_w))) a) b
      rw [← h1sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
      have hs : (∑ r : Fin d, ((A_w a r - (1 : Matrix (Fin d) (Fin d) W) a r) *
          wAct q_w (X_mat r b) + (1 : Matrix (Fin d) (Fin d) W) a r * wAct q_w (X_mat r b))) =
          ∑ r : Fin d, A_w a r * wAct q_w (X_mat r b) := Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hs]
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_right _ _ (hw₁_A a r))
      (hw₁_X a b)
  have hprod_eq : (((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
      (X_mat.map (wAct (res g)))) - X_mat = A_s * (Δ_w.map (wAct q_s)) := by
    have hg_s : g = s₀ * w₁ := hg_decomp
    have hmA : (A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW = A_s * A_w := by
      rw [hg_s, map_mul, Units.val_mul, Matrix.map_mul]
    have hmX : X_mat.map (wAct (res g)) = (X_mat.map (wAct q_w)).map (wAct q_s) := by
      ext a b
      rw [hg_s, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, map_mul, map_mul]
      rfl
    have hAw_inv : A_w.map (wAct q_s) = A_w := by ext a b; exact hzToW _ _
    have hs₀_eq : A_s * (X_mat.map (wAct q_s)) = X_mat := hs₀_good
    calc (((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * (X_mat.map (wAct (res g)))) - X_mat
        = A_s * (A_w * (X_mat.map (wAct q_w)).map (wAct q_s)) - A_s * (X_mat.map (wAct q_s)) := by
            rw [hmA, hmX, mul_assoc, hs₀_eq]
      _ = A_s * ((A_w * X_mat.map (wAct q_w)).map (wAct q_s) - X_mat.map (wAct q_s)) := by
            rw [Matrix.map_mul, hAw_inv, mul_sub]
      _ = A_s * (Δ_w.map (wAct q_s)) := by
            congr 1
            ext a b
            simp only [Δ_w, Matrix.sub_apply, Matrix.map_apply, map_sub]
  rw [← Matrix.sub_apply, hprod_eq, Matrix.mul_apply]
  simp only [Matrix.map_apply]
  refine Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ ?_
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hΔ_mem r j)
  rw [hq, map_mul, map_pow, map_natCast]
  exact Ideal.mem_span_singleton.mpr ⟨wAct q_s q, rfl⟩
private lemma bDeRhamPlusGalEquiv_ainf (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (a : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) :
    bDeRhamPlusGalEquiv ℓ g
      (algebraMap (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
        (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
          (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))) a)) =
    algebraMap (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
        (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
        (WittVector.map (PadicHodge.periodTiltMap ℓ
            (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
              (powerBoundedSubring ℂ_[ℓ]) g)) a)) := by
  change FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
    (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)) _
      (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) _ a)) = _
  rw [FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of,
    FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap]
  rfl
private def wittMapMulHom (R : Type*) [CommRing R] :
    (R ≃+* R) →* (WittVector ℓ R ≃+* WittVector ℓ R) where
  toFun e := RingEquiv.ofRingHom (WittVector.map e.toRingHom)
    (WittVector.map e.symm.toRingHom)
    (RingHom.ext fun w ↦ WittVector.ext fun n ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff, WittVector.map_coeff]
      exact e.apply_symm_apply (w.coeff n))
    (RingHom.ext fun w ↦ WittVector.ext fun n ↦ by
      rw [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff, WittVector.map_coeff]
      exact e.symm_apply_apply (w.coeff n))
  map_one' := RingEquiv.ext fun w ↦ WittVector.ext fun n ↦ by
    change (WittVector.map (1 : R ≃+* R).toRingHom w).coeff n = w.coeff n
    rw [WittVector.map_coeff]
    rfl
  map_mul' e₁ e₂ := RingEquiv.ext fun w ↦ WittVector.ext fun n ↦ by
    change (WittVector.map (e₁ * e₂).toRingHom w).coeff n =
      (WittVector.map e₁.toRingHom (WittVector.map e₂.toRingHom w)).coeff n
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    rfl

private def wGalEquivAux :
    Gal(MaxUnram ℓ/ℚ_[ℓ]) →* (WittVector ℓ 𝓀[MaxUnram ℓ] ≃+* WittVector ℓ 𝓀[MaxUnram ℓ]) :=
  (wittMapMulHom ℓ 𝓀[MaxUnram ℓ]).comp (kurGalEquiv ℓ)
private def zToWAux : ℤ_[ℓ] →+* WittVector ℓ 𝓀[MaxUnram ℓ] :=
  (WittVector.map (ZMod.castHom dvd_rfl 𝓀[MaxUnram ℓ])).comp (WittVector.fromPadicInt ℓ)
private lemma wGalEquivAux_zToWAux (γ : Gal(MaxUnram ℓ/ℚ_[ℓ])) (c : ℤ_[ℓ]) :
    wGalEquivAux ℓ γ (zToWAux ℓ c) = zToWAux ℓ c := by
  refine WittVector.ext fun n ↦ ?_
  change (WittVector.map (kurGalEquiv ℓ γ).toRingHom (zToWAux ℓ c)).coeff n = (zToWAux ℓ c).coeff n
  rw [WittVector.map_coeff]
  dsimp only [zToWAux, RingHom.comp_apply]
  rw [WittVector.map_coeff]
  exact RingHom.congr_fun
    (RingHom.ext_zmod ((kurGalEquiv ℓ γ).toRingHom.comp (ZMod.castHom dvd_rfl 𝓀[MaxUnram ℓ]))
      (ZMod.castHom dvd_rfl 𝓀[MaxUnram ℓ])) _
private def wToBdrPlus :
    WittVector ℓ 𝓀[MaxUnram ℓ] →+* BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
    ((algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
      (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))).comp
        (WittVector.map (kurToPreTilt ℓ)))

private lemma bDeRhamPlusGalEquiv_wToBdrPlus (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (w : WittVector ℓ 𝓀[MaxUnram ℓ]) :
    bDeRhamPlusGalEquiv ℓ g (wToBdrPlus ℓ w) =
      wToBdrPlus ℓ (wGalEquivAux ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] g) w) := by
  dsimp only [wToBdrPlus, RingHom.comp_apply]
  rw [bDeRhamPlusGalEquiv_ainf ℓ g]
  congr 2
  refine WittVector.ext fun n ↦ ?_
  change (WittVector.map _ (WittVector.map (kurToPreTilt ℓ) w)).coeff n =
    (WittVector.map (kurToPreTilt ℓ) (WittVector.map (kurGalEquiv ℓ _).toRingHom w)).coeff n
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact periodTiltMap_kurToPreTilt ℓ g (w.coeff n)
private lemma padicInt_decomp_pow_ell (n : ℕ) (x : ℤ_[ℓ]) :
    ∃ (m : ℕ) (y : ℤ_[ℓ]), x = (m : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ n * y := by
  induction n with
  | zero => exact ⟨0, x, by simp⟩
  | succ n ih =>
    obtain ⟨m, y, hxy⟩ := ih
    let r : ℕ := (PadicInt.toZMod y).val
    have hr_ker : y - (r : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hr_ker
    refine ⟨m + ℓ ^ n * r, z, ?_⟩
    rw [hxy, eq_add_of_sub_eq' hz, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    ring

private lemma wToBdrPlus_zToWAux (c : ℤ_[ℓ]) :
    wToBdrPlus ℓ (zToWAux ℓ c) = padicToBDeRhamPlus ℓ (c : ℚ_[ℓ]) := by
  let φ₁ : ℤ_[ℓ] →+* PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]) :=
    (WittVector.map (kurToPreTilt ℓ)).comp (zToWAux ℓ)
  let φ₂ : ℤ_[ℓ] →+* PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]) :=
    PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ])
  have hainf_eq : φ₁ c = φ₂ c := by
    refine sub_eq_zero.mp (IsHausdorff.haus'
      (I := Ideal.span {(ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))}) _ fun n ↦ ?_)
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    obtain ⟨m, y, rfl⟩ := padicInt_decomp_pow_ell ℓ n c
    rw [map_add, map_natCast, map_mul, map_pow, map_natCast, map_add, map_natCast, map_mul,
      map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub]
    exact Ideal.mem_span_singleton.mpr ⟨φ₁ y - φ₂ y, rfl⟩
  rw [padicToBDeRhamPlus_coe_int ℓ c, ← hainf_eq]
  rfl
private lemma exists_frob_inertia_open_decomp
    {d s : ℕ}
    (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] M]
    (σ_M : M.fixingSubgroup)
    (hσ_M : restrictMaximalUnramifiedHom ℚ_[ℓ] σ_M.1 =
      maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)
    (hsurj_ur : ∀ g : M.fixingSubgroup, restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
        (Subgroup.zpowers (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).topologicalClosure)
    (A : M.fixingSubgroup →* GL (Fin d) ℤ_[ℓ])
    (hA_cont : Continuous (fun g : M.fixingSubgroup ↦ (A g : Matrix (Fin d) (Fin d) ℤ_[ℓ])))
    (F_X : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] F_X]
    (g : M.fixingSubgroup) (N : ℕ) :
    ∃ (k : ℤ) (i_h w₁ : M.fixingSubgroup), restrictMaximalUnramifiedHom ℚ_[ℓ] i_h.1 = 1 ∧
      g = σ_M ^ k * i_h * w₁ ∧
      (∀ a b : Fin d, (A w₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) a b -
          (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) a b ∈ Ideal.span {((ℓ : ℤ_[ℓ]) ^ N)}) ∧
      w₁.1 ∈ F_X.fixingSubgroup := by
  let mapModN : M.fixingSubgroup →* GL (Fin d) (ZMod (ℓ ^ N)) :=
    (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow N)).comp A
  have hcont_zmodN : Continuous (PadicInt.toZModPow N : ℤ_[ℓ] →+* ZMod (ℓ ^ N)) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, @nhds_discrete (ZMod (ℓ ^ N)), Filter.tendsto_pure]
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (-(N : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hpos) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hmem : z - z₀ ∈ Ideal.span {((ℓ : ℤ_[ℓ]) ^ N)} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (z - z₀) N).mp hz.le
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub] at hmem
    exact sub_eq_zero.mp hmem
  have hmapModN_cont : Continuous (fun w : M.fixingSubgroup ↦
      (mapModN w : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N)))) := by
    change Continuous (fun (w : M.fixingSubgroup) (a b : Fin d) ↦
      (mapModN w : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N))) a b)
    rw [continuous_pi_iff]
    intro a; rw [continuous_pi_iff]
    intro b
    have hent : Continuous (fun w : M.fixingSubgroup ↦
        (A w : Matrix (Fin d) (Fin d) ℤ_[ℓ]) a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp hA_cont)
    exact hcont_zmodN.comp hent
  have hkerA_open : IsOpen (mapModN.ker : Set M.fixingSubgroup) := by
    have heq_set : (mapModN.ker : Set M.fixingSubgroup) =
        (fun w : M.fixingSubgroup ↦ (mapModN w : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N)))) ⁻¹'
          {(1 : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N)))} := by
      ext w; rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        Units.ext_iff]
      rfl
    rw [heq_set]
    exact (isOpen_discrete _).preimage hmapModN_cont
  let U_comb : Subgroup M.fixingSubgroup :=
    mapModN.ker ⊓ (F_X.fixingSubgroup.comap M.fixingSubgroup.subtype)
  have hU_comb_open : IsOpen (U_comb : Set M.fixingSubgroup) :=
    hkerA_open.inter (F_X.fixingSubgroup_isOpen.preimage continuous_subtype_val)
  obtain ⟨M_N, _, _, hMM_N, hMN_sub⟩ :=
    exists_galois_intermediateField_le_open_subgroup ℓ M U_comb hU_comb_open
  let H_N : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
    { carrier := (M_N.fixingSubgroup : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
      mul_mem' := M_N.fixingSubgroup.mul_mem'
      one_mem' := M_N.fixingSubgroup.one_mem'
      inv_mem' := M_N.fixingSubgroup.inv_mem' }
  have hHN_open : IsOpen (H_N : Set (Field.absoluteGaloisGroup ℚ_[ℓ])) := M_N.fixingSubgroup_isOpen
  have _ : Finite (Field.absoluteGaloisGroup ℚ_[ℓ] ⧸ H_N) :=
    Subgroup.quotient_finite_of_isOpen H_N hHN_open
  have _ : H_N.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  let U_ur_N := H_N.map (restrictMaximalUnramifiedHom ℚ_[ℓ])
  have _ : U_ur_N.FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
      (H_N.index_map_dvd (restrictMaximalUnramifiedHom_surjective ℚ_[ℓ]))⟩
  have _ : T2Space Gal(MaxUnram ℓ/ℚ_[ℓ]) := krullTopology_t2
  have hWN_open_ur : IsOpen (U_ur_N : Set Gal(MaxUnram ℓ/ℚ_[ℓ])) :=
    U_ur_N.isOpen_of_isClosed_of_finiteIndex
      (by
        rw [Subgroup.coe_map]
        exact ((H_N.isClosed_of_isOpen hHN_open).isCompact.image
          (continuous_restrictMaximalUnramifiedHom ℚ_[ℓ])).isClosed)
  let V_nhds : Set Gal(MaxUnram ℓ/ℚ_[ℓ]) :=
    (fun γ : Gal(MaxUnram ℓ/ℚ_[ℓ]) ↦ (restrictMaximalUnramifiedHom ℚ_[ℓ] g.1)⁻¹ * γ) ⁻¹'
      (U_ur_N : Set Gal(MaxUnram ℓ/ℚ_[ℓ]))
  have hV_open : IsOpen V_nhds := hWN_open_ur.preimage (continuous_const.mul continuous_id)
  have hg_mem_V : restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈ V_nhds := by
    dsimp only [V_nhds]
    rw [Set.mem_preimage, inv_mul_cancel]
    exact U_ur_N.one_mem
  have hcl_mem : restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
      closure (Subgroup.zpowers
        (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s) :
          Set Gal(MaxUnram ℓ/ℚ_[ℓ])) := hsurj_ur g
  obtain ⟨γ_k, hγ_V, k, hγ_pow⟩ := mem_closure_iff.mp hcl_mem V_nhds hV_open hg_mem_V
  obtain ⟨w₀, hw₀_MN, hw₀_ur⟩ := hγ_V
  let σk_g : Field.absoluteGaloisGroup ℚ_[ℓ] := (σ_M ^ k).1
  let g_g : Field.absoluteGaloisGroup ℚ_[ℓ] := g.1
  let w₀_g : Field.absoluteGaloisGroup ℚ_[ℓ] := w₀
  let i₀_g : Field.absoluteGaloisGroup ℚ_[ℓ] := σk_g⁻¹ * g_g * w₀_g
  have hi₀_res1 : restrictMaximalUnramifiedHom ℚ_[ℓ] i₀_g = 1 := by
    dsimp only [i₀_g]
    rw [map_mul, map_mul, map_inv]
    have hσk : restrictMaximalUnramifiedHom ℚ_[ℓ] σk_g = γ_k :=
      (map_zpow ((restrictMaximalUnramifiedHom ℚ_[ℓ]).comp M.fixingSubgroup.subtype) σ_M k).trans
        ((congrArg (· ^ k) hσ_M).trans hγ_pow)
    dsimp only [g_g, w₀_g]
    dsimp only at hw₀_ur
    rw [hσk, hw₀_ur]
    group
  let σk_cl : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) := (σ_M ^ k).1
  let g_cl : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) := g.1
  let w₀_cl : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) := w₀
  let i₀ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) := σk_cl⁻¹ * g_cl * w₀_cl
  have hw₀_M : w₀_cl ∈ M.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hMM_N hw₀_MN
  have hi₀_M : i₀ ∈ M.fixingSubgroup :=
    M.fixingSubgroup.mul_mem
      (M.fixingSubgroup.mul_mem (M.fixingSubgroup.inv_mem (σ_M ^ k).2) g.2) hw₀_M
  let w₁ : M.fixingSubgroup := ⟨w₀_cl, hw₀_M⟩⁻¹
  have hw₁_MN : w₁.1 ∈ M_N.fixingSubgroup := M_N.fixingSubgroup.inv_mem hw₀_MN
  have hw₁_comb : w₁ ∈ U_comb := hMN_sub w₁ hw₁_MN
  refine ⟨k, ⟨i₀, hi₀_M⟩, w₁, hi₀_res1, Subtype.ext (by
      change g_cl = σk_cl * (σk_cl⁻¹ * g_cl * w₀_cl) * w₀_cl⁻¹
      group),
    fun a b ↦ ?_, hw₁_comb.2⟩
  have hm_z : (mapModN w₁ : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N))) a b =
      (1 : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N))) a b := by
    rw [MonoidHom.mem_ker.mp hw₁_comb.1, Units.val_one]
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
  change (mapModN w₁ : Matrix (Fin d) (Fin d) (ZMod (ℓ ^ N))) a b - _ = 0
  rw [hm_z]
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

private lemma isUnit_det_witt_of_mod_p {d : ℕ}
    (X_mat : Matrix (Fin d) (Fin d) (WittVector ℓ 𝓀[MaxUnram ℓ]))
    (hX_mod1 : ∀ i j : Fin d,
      X_mat i j - (1 : Matrix (Fin d) (Fin d) (WittVector ℓ 𝓀[MaxUnram ℓ])) i j ∈
        Ideal.span {(ℓ : WittVector ℓ 𝓀[MaxUnram ℓ])}) :
    IsUnit X_mat.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  let cc := WittVector.constantCoeff (p := ℓ) (R := 𝓀[MaxUnram ℓ])
  change cc X_mat.det ≠ 0
  rw [RingHom.map_det]
  have hmap1 : cc.mapMatrix X_mat = 1 := by
    ext i j; have hm := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mp (hX_mod1 i j)
    change cc (X_mat i j - (1 : Matrix (Fin d) (Fin d) _) i j) = 0 at hm
    rw [map_sub] at hm
    change cc (X_mat i j) = (1 : Matrix (Fin d) (Fin d) 𝓀[MaxUnram ℓ]) i j
    rw [sub_eq_zero.mp hm]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmap1, Matrix.det_one]
  exact one_ne_zero

private lemma exists_unramified_fixing_kur_elem (α : 𝓀[MaxUnram ℓ]) :
    ∃ f : ℕ, ∀ h ∈ (unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f).fixingSubgroup,
      kurGalEquiv ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] h) α = α := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective α
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.1.2
  refine ⟨f, fun h hh ↦ ?_⟩
  change (restrictMaximalUnramifiedHom ℚ_[ℓ] h).toAlgHom.residueFieldHom
    (IsLocalRing.residue 𝒪[MaxUnram ℓ] x) = IsLocalRing.residue 𝒪[MaxUnram ℓ] x
  rw [AlgHom.residueFieldHom_residue]
  congr 1; apply Subtype.ext
  apply Subtype.ext; rw [AlgHom.coe_integerRingHom_apply, AlgEquiv.coe_toAlgHom]
  exact (restrictMaximalUnramifiedHom_coe_apply (h : Field.absoluteGaloisGroup ℚ_[ℓ]) x.1).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ h).mp hh x.1.1 hxf)

private lemma exists_finite_field_fixing_witt_mod_pow {d : ℕ}
    (X_mat : Matrix (Fin d) (Fin d) (WittVector ℓ 𝓀[MaxUnram ℓ])) (N : ℕ) :
    ∃ (F_X : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)), FiniteDimensional ℚ_[ℓ] F_X ∧
      ∀ h ∈ F_X.fixingSubgroup, ∀ a b : Fin d,
        wGalEquivAux ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] h) (X_mat a b) - X_mat a b ∈
          Ideal.span {((ℓ : WittVector ℓ 𝓀[MaxUnram ℓ]) ^ N)} := by
  have hex_f : ∀ (a b : Fin d) (n : Fin N), ∃ f : ℕ,
      ∀ h ∈ (unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) f).fixingSubgroup,
        kurGalEquiv ℓ (restrictMaximalUnramifiedHom ℚ_[ℓ] h) ((X_mat a b).coeff n.1) =
          (X_mat a b).coeff n.1 :=
    fun a b n ↦ exists_unramified_fixing_kur_elem ℓ ((X_mat a b).coeff n.1)
  choose f_ab hf_fix using hex_f
  let S_gen : Set (PadicAlgCl ℓ) := ⋃ (a : Fin d) (b : Fin d) (n : Fin N),
      Set.range fun r ↦
        (Module.finBasis ℚ_[ℓ] (unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) (f_ab a b n)) r).1
  have hS_fin : S_gen.Finite :=
    Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      Set.finite_range _
  let F_X := IntermediateField.adjoin ℚ_[ℓ] (hS_fin.toFinset : Set (PadicAlgCl ℓ))
  have hFX_fin : FiniteDimensional ℚ_[ℓ] F_X := IntermediateField.finiteDimensional_adjoin fun z _ ↦
      Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) z
  refine ⟨F_X, hFX_fin, fun h hh a b ↦ ?_⟩
  rw [WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro n hn
  have hh_f : h ∈ (unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ)
      (f_ab a b ⟨n, hn⟩)).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    let bU := Module.finBasis ℚ_[ℓ] (unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) (f_ab a b ⟨n, hn⟩))
    have hz_eq := congrArg Subtype.val (bU.sum_repr ⟨z, hz⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hz_eq
    rw [← hz_eq, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hh_b : h (bU r).1 = (bU r).1 :=
      (IntermediateField.mem_fixingSubgroup_iff F_X h).mp hh (bU r).1
        (IntermediateField.subset_adjoin ℚ_[ℓ] _ (hS_fin.mem_toFinset.mpr
          (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨⟨n, hn⟩, r, rfl⟩⟩⟩)))
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hh_b]
  change (WittVector.map (kurGalEquiv ℓ _).toRingHom (X_mat a b)).coeff n = _
  rw [WittVector.map_coeff]
  exact hf_fix a b ⟨n, hn⟩ h hh_f

private lemma witt_frobeniusEquiv_pow_coeff (k : ℕ) (w : WittVector ℓ 𝓀[MaxUnram ℓ]) (n : ℕ) :
    (((WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ]) ^ k) w).coeff n = (w.coeff n) ^ (ℓ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ]
      (((WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ]) ^ k) w)).coeff n = _
    rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP, ih, ← pow_mul,
      pow_succ]

private lemma wGalEquivAux_frobenius_pow (s : ℕ) :
    wGalEquivAux ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s) =
      (WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ]) ^ s := by
  rw [map_pow]
  have h1 : wGalEquivAux ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ)) =
      WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ] := by
    apply RingEquiv.ext; intro w
    refine WittVector.ext fun n ↦ ?_
    change (WittVector.map (kurGalEquiv ℓ _).toRingHom w).coeff n = _
    rw [WittVector.map_coeff, WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]
    exact kurGalEquiv_frobenius ℓ (w.coeff n)
  rw [h1]

private lemma exists_witt_artin_schreier_lift {s : ℕ} (hs : 1 ≤ s) :
    ∃ liftW : WittVector ℓ 𝓀[MaxUnram ℓ] → WittVector ℓ 𝓀[MaxUnram ℓ],
      ∀ w : WittVector ℓ 𝓀[MaxUnram ℓ],
        w + (wGalEquivAux ℓ (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).toRingHom
          (liftW w) - liftW w ∈ Ideal.span {(ℓ : WittVector ℓ 𝓀[MaxUnram ℓ])} := by
  let E_s := (WittVector.frobeniusEquiv ℓ 𝓀[MaxUnram ℓ]) ^ s
  choose asRoot hasRoot using exists_artin_schreier_root_kur ℓ hs
  refine ⟨fun w ↦ WittVector.teichmuller ℓ (asRoot (w.coeff 0)), fun w ↦ ?_⟩
  rw [wGalEquivAux_frobenius_pow ℓ s, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  change WittVector.constantCoeff (w + E_s (WittVector.teichmuller ℓ (asRoot (w.coeff 0))) -
      WittVector.teichmuller ℓ (asRoot (w.coeff 0))) = 0
  rw [map_sub, map_add]
  have htc : WittVector.constantCoeff (WittVector.teichmuller ℓ (asRoot (w.coeff 0))) =
      asRoot (w.coeff 0) := WittVector.teichmuller_coeff_zero ℓ _
  have hEtc : WittVector.constantCoeff (E_s (WittVector.teichmuller ℓ (asRoot (w.coeff 0)))) =
      (asRoot (w.coeff 0)) ^ (ℓ ^ s) := by
    change (E_s (WittVector.teichmuller ℓ (asRoot (w.coeff 0)))).coeff 0 = _
    rw [witt_frobeniusEquiv_pow_coeff ℓ s, WittVector.teichmuller_coeff_zero]
  rw [htc, hEtc]
  change w.coeff 0 + (asRoot (w.coeff 0)) ^ (ℓ ^ s) - asRoot (w.coeff 0) = 0
  linear_combination hasRoot (w.coeff 0)
private lemma exists_abstract_frob_matrix_ur
    {W : Type*} [CommRing W] [IsAdicComplete (Ideal.span {(ℓ : W)}) W]
    {d s : ℕ}
    (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] M]
    (σ_M : M.fixingSubgroup)
    (hσ_M : restrictMaximalUnramifiedHom ℚ_[ℓ] σ_M.1 =
      maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)
    (hsurj_ur : ∀ g : M.fixingSubgroup, restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
        (Subgroup.zpowers (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).topologicalClosure)
    (A : M.fixingSubgroup →* GL (Fin d) ℤ_[ℓ])
    (hA_cont : Continuous (fun g : M.fixingSubgroup ↦ (A g : Matrix (Fin d) (Fin d) ℤ_[ℓ])))
    (hA_inert : ∀ g : M.fixingSubgroup, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → A g = 1)
    (hA_mod : Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := ℓ)) (A σ_M) = 1)
    (wGal : Gal(MaxUnram ℓ/ℚ_[ℓ]) →* (W ≃+* W)) (zToW : ℤ_[ℓ] →+* W)
    (hzToW_gal : ∀ (γ : Gal(MaxUnram ℓ/ℚ_[ℓ])) (c : ℤ_[ℓ]), wGal γ (zToW c) = zToW c)
    (liftW : W → W)
    (hliftW : ∀ w : W,
      w + (wGal (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).toRingHom (liftW w) -
        liftW w ∈ Ideal.span {(ℓ : W)})
    (hisUnit_det : ∀ X_mat : Matrix (Fin d) (Fin d) W,
      (∀ i j : Fin d, X_mat i j - (1 : Matrix (Fin d) (Fin d) W) i j ∈ Ideal.span {(ℓ : W)}) →
        IsUnit X_mat.det)
    (hfix_field : ∀ (X_mat : Matrix (Fin d) (Fin d) W) (N : ℕ),
      ∃ (F_X : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)), FiniteDimensional ℚ_[ℓ] F_X ∧
        ∀ h ∈ F_X.fixingSubgroup, ∀ a b : Fin d,
          wGal (restrictMaximalUnramifiedHom ℚ_[ℓ] h) (X_mat a b) - X_mat a b ∈
            Ideal.span {((ℓ : W) ^ N)}) :
    ∃ (X_mat Y_mat : Matrix (Fin d) (Fin d) W), X_mat * Y_mat = 1 ∧
      ∀ g : M.fixingSubgroup, X_mat.map (wGal (restrictMaximalUnramifiedHom ℚ_[ℓ] g.1)) =
          ((A g⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * X_mat := by
  let B₀ : Matrix (Fin d) (Fin d) W := (A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW
  have hB₀_mod : ∀ i j : Fin d, B₀ i j - (1 : Matrix (Fin d) (Fin d) W) i j ∈
      Ideal.span {(ℓ : W)} := fun i j ↦ by
    have hij := congrArg (fun Z : GL (Fin d) (ZMod ℓ) ↦ (Z : Matrix (Fin d) (Fin d) (ZMod ℓ)) i j)
      hA_mod
    change PadicInt.toZMod ((A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j) =
      (1 : Matrix (Fin d) (Fin d) (ZMod ℓ)) i j at hij
    have hdiff_zmod : PadicInt.toZMod
        ((A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j -
          (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j) = 0 := by
      rw [map_sub, hij]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hker_z : (A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j -
        (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j ∈ Ideal.span {(ℓ : ℤ_[ℓ])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact hdiff_zmod
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hker_z
    have hmat_sub : B₀ i j - (1 : Matrix (Fin d) (Fin d) W) i j =
        zToW ((A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j -
          (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i j) := by
      dsimp only [B₀]
      rw [Matrix.map_apply, map_sub]
      congr 1; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hmat_sub, hq, map_mul, map_natCast]
    exact Ideal.mem_span_singleton.mpr ⟨zToW q, rfl⟩
  obtain ⟨X_mat, hX_mod1, hB₀_X⟩ := exists_hensel_frob_matrix_abstract ℓ
      (wGal (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).toRingHom B₀ hB₀_mod liftW
      hliftW
  let resHom : M.fixingSubgroup →* Gal(MaxUnram ℓ/ℚ_[ℓ]) :=
    (restrictMaximalUnramifiedHom ℚ_[ℓ]).comp M.fixingSubgroup.subtype
  have hB₀_X' : ((A σ_M : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
      (X_mat.map (wGal (resHom σ_M))) = X_mat := by
    change B₀ * (X_mat.map (wGal (restrictMaximalUnramifiedHom ℚ_[ℓ] σ_M.1))) = X_mat
    rw [hσ_M]
    exact hB₀_X
  have hinert_res : ∀ i : M.fixingSubgroup, resHom i = 1 → A i = 1 := fun i hi ↦
    hA_inert i (ker_restrictMaximalUnramifiedHom ℚ_[ℓ] ▸ MonoidHom.mem_ker.mpr hi)
  have hX_all : ∀ g : M.fixingSubgroup,
      ((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * (X_mat.map (wGal (resHom g))) = X_mat := by
    refine cocycle_matrix_eq_of_dense_frob ℓ resHom wGal zToW hzToW_gal A X_mat σ_M hB₀_X'
      hinert_res (fun g N ↦ ?_)
    obtain ⟨F_X, hFX_fin, hFX_mod⟩ := hfix_field X_mat N
    obtain ⟨k, i_h, w₁, hi_res, hg_eq, hw₁_z, hw₁_FX⟩ :=
      @exists_frob_inertia_open_decomp ℓ hp d s M _ σ_M hσ_M hsurj_ur A hA_cont F_X hFX_fin g N
    refine ⟨k, i_h, w₁, hi_res, hg_eq, fun a b ↦ ?_, hFX_mod w₁.1 hw₁_FX⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hw₁_z a b)
    have hsub_w : ((A w₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) a b -
        (1 : Matrix (Fin d) (Fin d) W) a b =
        zToW ((A w₁ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) a b -
          (1 : Matrix (Fin d) (Fin d) ℤ_[ℓ]) a b) := by
      rw [Matrix.map_apply, map_sub]
      congr 1; by_cases h : a = b <;> simp [Matrix.one_apply, h]
    rw [hsub_w, hq, map_mul, map_pow, map_natCast]
    exact Ideal.mem_span_singleton.mpr ⟨zToW q, rfl⟩
  obtain ⟨uX, huX⟩ := (Matrix.isUnit_iff_isUnit_det X_mat).mpr (hisUnit_det X_mat hX_mod1)
  refine ⟨X_mat, (uX⁻¹ : (Matrix (Fin d) (Fin d) W)ˣ), by rw [← huX, Units.mul_inv], fun g ↦ ?_⟩
  have hm := congrArg (((A g⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) * ·) (hX_all g)
  have hcancel : ((A g⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) *
      ((A g : Matrix (Fin d) (Fin d) ℤ_[ℓ]).map zToW) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  rw [← mul_assoc, hcancel, one_mul] at hm
  exact hm

/-- **Witt-Vector Frobenius Matrix Hensel Trivialization**: any continuous unramified
$\mathrm{GL}_d(\mathbb{Z}_\ell)$-cocycle on $G_M$ trivial modulo $\ell$ on an arithmetic
Frobenius generator admits an invertible matrix trivialization over
$B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$. -/
theorem exists_witt_frob_matrix_trivialization
    {d s : ℕ} (hs : 1 ≤ s)
    (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] M]
    (σ_M : M.fixingSubgroup)
    (hσ_M : restrictMaximalUnramifiedHom ℚ_[ℓ] σ_M.1 =
      maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)
    (hsurj_ur : ∀ g : M.fixingSubgroup, restrictMaximalUnramifiedHom ℚ_[ℓ] g.1 ∈
        (Subgroup.zpowers (maximalUnramifiedFrobenius ℚ_[ℓ] (PadicAlgCl ℓ) ^ s)).topologicalClosure)
    (A : M.fixingSubgroup →* GL (Fin d) ℤ_[ℓ])
    (hA_cont : Continuous (fun g : M.fixingSubgroup ↦ (A g : Matrix (Fin d) (Fin d) ℤ_[ℓ])))
    (hA_inert : ∀ g : M.fixingSubgroup, g.1 ∈ inertiaSubgroup ℚ_[ℓ] → A g = 1)
    (hA_mod : Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := ℓ)) (A σ_M) = 1) :
    ∃ (X Y : Matrix (Fin d) (Fin d) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)), X * Y = 1 ∧
      ∀ (g : M.fixingSubgroup) (i r : Fin d), bDeRhamPlusGalEquiv ℓ g.1 (X i r) =
          ∑ k : Fin d,
            padicToBDeRhamPlus ℓ (((A g⁻¹ : Matrix (Fin d) (Fin d) ℤ_[ℓ]) i k : ℤ_[ℓ]) : ℚ_[ℓ]) *
              X k r := by
  have hcomp : IsAdicComplete (Ideal.span {(ℓ : WittVector ℓ 𝓀[MaxUnram ℓ])})
      (WittVector ℓ 𝓀[MaxUnram ℓ]) :=
    WittVector.isAdicCompleteIdealSpanP (p := ℓ) (k := 𝓀[MaxUnram ℓ])
  let liftPair := exists_witt_artin_schreier_lift ℓ hs
  have hpair := @exists_abstract_frob_matrix_ur ℓ hp (WittVector ℓ 𝓀[MaxUnram ℓ]) _ hcomp d s
    M _ σ_M hσ_M hsurj_ur A hA_cont hA_inert hA_mod (wGalEquivAux ℓ) (zToWAux ℓ)
    (wGalEquivAux_zToWAux ℓ) liftPair.choose liftPair.choose_spec
    (isUnit_det_witt_of_mod_p ℓ) (exists_finite_field_fixing_witt_mod_pow ℓ)
  let X_mat := hpair.choose
  let Y_mat := hpair.choose_spec.choose
  have hXY_mat := hpair.choose_spec.choose_spec.1
  have hX_gal := hpair.choose_spec.choose_spec.2
  refine ⟨X_mat.map (wToBdrPlus ℓ), Y_mat.map (wToBdrPlus ℓ), ?_, fun g i r ↦ ?_⟩
  · rw [← Matrix.map_mul, hXY_mat]
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · rw [Matrix.map_apply, bDeRhamPlusGalEquiv_wToBdrPlus ℓ g.1]
    have hij := congrFun (congrFun (hX_gal g) i) r
    dsimp only [Matrix.map_apply, Matrix.mul_apply] at hij
    rw [hij, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Matrix.map_apply]
    rw [map_mul, wToBdrPlus_zToWAux ℓ]

end UnramifiedWittPeriodMatrix

end GaloisRepresentation
end PaperLib
