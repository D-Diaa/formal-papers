/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.Different.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient

import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.GroupTheory.Nilpotent
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.LocalField.Different.Hilbert
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two
import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Krasner's Lemma, Ostrowski's Theorem, Hilbert Ramification, and Herbrand's Theorem

This module develops results in valuation theory and local-field ramification, covering
Krasner's lemma and local density, Ostrowski's theorem and the rational product formula,
Hilbert's lower ramification filtration and different formula, and Herbrand's upper numbering.

## Main results

1. **Krasner's Lemma, Polynomial Continuity, and Local Density**:
   * `PaperLib.FieldTheory.Valuation.conjugateGap_pos`,
     `PaperLib.FieldTheory.Valuation.conjugateFinset_erase_nonempty`: conjugate separation gaps.
   * `PaperLib.FieldTheory.Valuation.krasnerLemma_completeNonarchimedean`,
     `PaperLib.FieldTheory.Valuation.krasnerLemma_completeNonarchimedean_mem`,
     `PaperLib.FieldTheory.Valuation.krasnerLemma_completeNonarchimedean_le`,
     `PaperLib.FieldTheory.Valuation.krasnerLemma_completeNonarchimedean_inf'`, and
     `PaperLib.FieldTheory.Valuation.krasnerLemma_completeNonarchimedean_galois`: Krasner's lemma
     over complete nontrivially normed nonarchimedean fields in conjugate-distance, minimum
     conjugate-gap (`Finset.inf'`), and Galois-automorphism forms.
   * `PaperLib.FieldTheory.Valuation.krasner_polynomial_perturbation`: sufficiently close monic
     perturbations of `minpoly K α` admit roots generating `K⟮α⟯ = K⟮β⟯` and remain irreducible.
   * `PaperLib.FieldTheory.Valuation.numberField_denseRange_adicCompletion`,
     `PaperLib.FieldTheory.Valuation.nontriviallyNormedField_adicCompletion`,
     `PaperLib.FieldTheory.Valuation.exists_global_root_of_dense_complete`,
     `PaperLib.FieldTheory.Valuation.adicCompletion_finiteExtension_generated_by_global_root`, and
     `PaperLib.FieldTheory.Valuation.adicCompletion_finiteExtension_primitive_global_root`: density
     of number fields in their completions, nontrivial norm on `v.adicCompletion F`, and
     generation of finite extensions by roots of monic irreducible global polynomials.
   * `PaperLib.FieldTheory.Valuation.padic_algebraicClosure_isKrasner`: spectral norm equips
     `AlgebraicClosure ℚ_[p]` with a Krasner extension structure over `ℚ_[p]`.

2. **Ostrowski's Theorem on `ℚ` and the Rational Product Formula**:
   * `PaperLib.FieldTheory.Valuation.ostrowski_rat_classification` and
     `PaperLib.FieldTheory.Valuation.ostrowski_padic_not_isEquiv_of_ne`: classification of
     nontrivial real-valued absolute values on `ℚ` with pairwise distinctness of all places.
   * `PaperLib.FieldTheory.Valuation.ostrowski_isEquiv_real_iff_rpow`,
     `PaperLib.FieldTheory.Valuation.ostrowski_real_rpow_exists_absoluteValue`,
     `PaperLib.FieldTheory.Valuation.ostrowski_real_rpow_triangle_fails_of_one_lt`,
     `PaperLib.FieldTheory.Valuation.ostrowski_isEquiv_padic_iff_rpow`, and
     `PaperLib.FieldTheory.Valuation.ostrowski_padic_rpow_exists_absoluteValue`: power-law
     characterizations and sharpness (`c ∈ (0, 1]` for the real place, `c > 0` for `p`-adic places).
   * `PaperLib.FieldTheory.Valuation.ostrowski_isNonarchimedean_iff_nat_le_one`,
     `PaperLib.FieldTheory.Valuation.ostrowski_isNonarchimedean_iff_padic`, and
     `PaperLib.FieldTheory.Valuation.rat_product_formula`.

3. **Hilbert's Lower Ramification Filtration, Graded Quotients, Sylow `p`-Subgroup, and
   Solvability**:
   * `PaperLib.FieldTheory.Valuation.isSolvable_lowerRamificationGroup_one`,
     `PaperLib.FieldTheory.Valuation.isSolvable_lowerRamificationGroup_zero`,
     `PaperLib.FieldTheory.Valuation.isSolvable_gal_of_isNonarchimedeanLocalField`, and
     `PaperLib.FieldTheory.Valuation.hilbertRamification_filtration_quotients`: antitone normal
     filtration `G_{-1} = ⊤`, eventual vanishing, cyclic tame quotient `G_0 / G_1 ↪ 𝓀[L]ˣ`,
     additive wild quotients `G_{n+1} / G_{n+2} ↪ (𝓀[L], +)`, uniqueness and normality of `G_1` as
     the Sylow `p`-subgroup of `G_0`, and solvability of `G_0` and `Gal(L/K)`.

4. **Hilbert's Different Formula and Herbrand's Upper Numbering**:
   * `PaperLib.FieldTheory.Valuation.isTamelyRamified_iff_lowerRamificationGroup_one_eq_bot`,
     `PaperLib.FieldTheory.Valuation.isWildlyRamified_iff_lowerRamificationGroup_one_ne_bot`, and
     `PaperLib.FieldTheory.Valuation.differentExponent_hilbertRamification_sum`: `𝔇_{L/K} =
     𝔪_L^{d(L/K)}`, Hilbert's sum formula `d(L/K) = ∑_{i ≥ 0} (#G_i - 1)`, finite truncations, and
     exact tame/wild criteria.
   * `PaperLib.FieldTheory.Valuation.herbrand_integral_and_nat_sum` and
     `PaperLib.FieldTheory.Valuation.herbrand_ramification_quotient_bridge`: strict monotonicity,
     integral and finite-sum formulas, upper-lower transition, and quotient compatibility.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII,
  2nd ed., Hermann, Paris, Chapters II--IV, MR354618.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Springer-Verlag, Berlin, Chapters II--III, doi:10.1007/978-3-662-03983-0,
  ISBN 3-540-65399-6.
* [A. Ostrowski, *Über einige Lösungen der Funktionalgleichung ψ(x)·ψ(y) = ψ(xy)*][ostrowski1916]
  (1916), Acta Math. 41(1), 271--284, doi:10.1007/BF02422947, MR1555153.
-/

public section

open IntermediateField Polynomial Filter Topology
open scoped ValuativeRel

namespace PaperLib.FieldTheory.Valuation

/-! ### Section 1: Krasner's Lemma, Polynomial Continuity, and Local Density -/

section ConjugateGap

/-- The minimum distance from `α` to its distinct conjugates in `L` is strictly positive whenever
the set of distinct conjugates is nonempty. -/
theorem conjugateGap_pos {K L : Type*} [Field K] [NormedField L] [Algebra K L] [DecidableEq L]
    {α : L} (hne : (((minpoly K α).aroots L).toFinset.erase α).Nonempty) :
    0 < (((minpoly K α).aroots L).toFinset.erase α).inf' hne (fun α' ↦ ‖α' - α‖) := by
  rw [Finset.lt_inf'_iff]
  intro α' hα'
  exact norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hα')

/-- If `α` is separable with splitting minimal polynomial of degree strictly greater than `1`, then
`α` has at least one distinct conjugate in `L`. -/
theorem conjugateFinset_erase_nonempty {K L : Type*} [Field K] [NormedField L] [Algebra K L]
    [DecidableEq L] {α : L} (hsep : IsSeparable K α)
    (hsplit : ((minpoly K α).map (algebraMap K L)).Splits)
    (hdeg : 1 < (minpoly K α).natDegree) :
    (((minpoly K α).aroots L).toFinset.erase α).Nonempty := by
  have hnodup : ((minpoly K α).aroots L).Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map hsep)
  have hcard : ((minpoly K α).aroots L).toFinset.card = (minpoly K α).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← Polynomial.Splits.natDegree_eq_card_roots hsplit, Polynomial.natDegree_map]
  have hα_mem : α ∈ ((minpoly K α).aroots L).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hsep.isIntegral, minpoly.aeval K α⟩
  have hcard_erase : 0 < (((minpoly K α).aroots L).toFinset.erase α).card := by
    rw [Finset.card_erase_of_mem hα_mem, hcard]
    omega
  exact Finset.card_pos.mp hcard_erase

/-- Helper: every distinct `K`-conjugate `α'` of `α` lies in `(aroots L).toFinset.erase α`. -/
private lemma mem_conjugateFinset_erase {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] {α α' : L} (hα : IsIntegral K α) (hconj : IsConjRoot K α α')
    (hne : α' ≠ α) :
    α' ∈ ((minpoly K α).aroots L).toFinset.erase α := by
  rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_aroots]
  refine ⟨hne, minpoly.ne_zero hα, ?_⟩
  exact (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hα)).mp
    ((isConjRoot_iff_mem_minpoly_rootSet hα).mp hconj)

end ConjugateGap

section Krasner

variable {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

/-- **Krasner's Lemma (complete nonarchimedean form).**
If `α : L` is separable over a complete nontrivially normed nonarchimedean field `K` with minimal
polynomial splitting in `L`, and `β : L` is strictly closer to `α` than every distinct `K`-conjugate
`α'` of `α`, then `K⟮α⟯ ≤ K⟮β⟯` and `α ∈ K⟮β⟯`. -/
theorem krasnerLemma_completeNonarchimedean {α β : L}
    (hsep : IsSeparable K α) (hsplit : ((minpoly K α).map (algebraMap K L)).Splits)
    (hdist : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → ‖β - α‖ < ‖α' - α‖) :
    K⟮α⟯ ≤ K⟮β⟯ ∧ α ∈ K⟮β⟯ := by
  have hmem : α ∈ K⟮β⟯ := by
    refine IsKrasner.krasner hsep hsplit (Algebra.IsIntegral.isIntegral β) ?_
    intro α' hconj hne
    rw [norm_sub_rev α β, norm_sub_rev α α']
    exact hdist α' hconj hne.symm
  exact ⟨IntermediateField.adjoin_simple_le_iff.mpr hmem, hmem⟩

/-- Membership projection of `krasnerLemma_completeNonarchimedean`. -/
theorem krasnerLemma_completeNonarchimedean_mem {α β : L}
    (hsep : IsSeparable K α) (hsplit : ((minpoly K α).map (algebraMap K L)).Splits)
    (hdist : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → ‖β - α‖ < ‖α' - α‖) :
    α ∈ K⟮β⟯ :=
  (krasnerLemma_completeNonarchimedean hsep hsplit hdist).2

/-- Intermediate-field inclusion projection of `krasnerLemma_completeNonarchimedean`. -/
theorem krasnerLemma_completeNonarchimedean_le {α β : L}
    (hsep : IsSeparable K α) (hsplit : ((minpoly K α).map (algebraMap K L)).Splits)
    (hdist : ∀ α' : L, IsConjRoot K α α' → α' ≠ α → ‖β - α‖ < ‖α' - α‖) :
    K⟮α⟯ ≤ K⟮β⟯ :=
  (krasnerLemma_completeNonarchimedean hsep hsplit hdist).1

/-- **Krasner's Lemma (minimum conjugate-gap form).**
If `‖β - α‖` is strictly smaller than the minimum distance `Finset.inf'` from `α` to its distinct
conjugates in `((minpoly K α).aroots L).toFinset.erase α`, then `K⟮α⟯ ≤ K⟮β⟯` and `α ∈ K⟮β⟯`. -/
theorem krasnerLemma_completeNonarchimedean_inf' [DecidableEq L] {α β : L}
    (hsep : IsSeparable K α) (hsplit : ((minpoly K α).map (algebraMap K L)).Splits)
    (hne : (((minpoly K α).aroots L).toFinset.erase α).Nonempty)
    (hgap : ‖β - α‖ <
      (((minpoly K α).aroots L).toFinset.erase α).inf' hne (fun α' ↦ ‖α' - α‖)) :
    K⟮α⟯ ≤ K⟮β⟯ ∧ α ∈ K⟮β⟯ :=
  krasnerLemma_completeNonarchimedean hsep hsplit fun _ hconj hne' ↦
    lt_of_lt_of_le hgap
      (Finset.inf'_le (fun z ↦ ‖z - α‖) (mem_conjugateFinset_erase hsep.isIntegral hconj hne'))

/-- Helper computing a positive coefficient-perturbation radius guaranteeing root displacement
strictly below a target threshold `r > 0`. -/
private lemma exists_coeff_radius_of_root_bound {d : ℕ} (hd : 0 < d) {M r : ℝ}
    (hM : 0 < M) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ((d + 1 : ℝ) * δ) ^ (d : ℝ)⁻¹ * M ≤ r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  refine ⟨(r / M) ^ (d : ℝ) / ((d : ℝ) + 1), by positivity, ?_⟩
  have hcancel : (d + 1 : ℝ) * ((r / M) ^ (d : ℝ) / ((d : ℝ) + 1)) = (r / M) ^ (d : ℝ) := by
    field_simp [ne_of_gt hd1_pos]
  rw [hcancel, ← Real.rpow_mul (by positivity : 0 ≤ r / M),
    mul_inv_cancel₀ (ne_of_gt hd_pos), Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hM)]

/-- Helper: if `K⟮α⟯ ≤ K⟮β⟯` and `β` is a root of a monic polynomial `g : K[X]` of the same degree
as `minpoly K α`, then `K⟮α⟯ = K⟮β⟯`, `minpoly K β = g`, and `g` is irreducible. -/
private lemma eq_adjoin_and_minpoly_of_le_of_root {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α β : E} (hα : IsIntegral F α) {g : F[X]} (hgm : g.Monic)
    (hdeg : g.natDegree = (minpoly F α).natDegree) (hroot : Polynomial.aeval β g = 0)
    (hle : F⟮α⟯ ≤ F⟮β⟯) :
    F⟮α⟯ = F⟮β⟯ ∧ Irreducible g ∧ minpoly F β = g := by
  have hβ : IsIntegral F β := ⟨g, hgm, hroot⟩
  have : FiniteDimensional F F⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have : FiniteDimensional F F⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβ
  have hdvd : minpoly F β ∣ g := minpoly.dvd F β hroot
  have hdeg_le : (minpoly F β).natDegree ≤ g.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hgm.ne_zero
  have hfin_le : Module.finrank F F⟮β⟯ ≤ Module.finrank F F⟮α⟯ := by
    rw [IntermediateField.adjoin.finrank hβ, IntermediateField.adjoin.finrank hα, ← hdeg]
    exact hdeg_le
  have heq : F⟮α⟯ = F⟮β⟯ := by
    have hsub_eq : F⟮α⟯.toSubmodule = F⟮β⟯.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hle hfin_le
    exact SetLike.ext fun x ↦ SetLike.ext_iff.mp hsub_eq x
  have hdeg_eq : (minpoly F β).natDegree = g.natDegree := by
    have hfin_eq : Module.finrank F F⟮β⟯ = Module.finrank F F⟮α⟯ := by rw [heq]
    rw [IntermediateField.adjoin.finrank hβ, IntermediateField.adjoin.finrank hα, ← hdeg] at hfin_eq
    exact hfin_eq
  have hmin_eq : minpoly F β = g :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ) hgm hdvd hdeg_eq.ge).symm
  refine ⟨heq, ?_, hmin_eq⟩
  rw [← hmin_eq]
  exact minpoly.irreducible hβ

/-- **Krasner's Lemma for Polynomial Perturbations.**
Let `α : L` be separable over `K` with splitting minimal polynomial `f = minpoly K α`. Then there
exists `δ > 0` such that every monic polynomial `g : K[X]` of the same degree whose coefficients
are within `δ` of those of `f` and which splits over `L` has a root `β ∈ g.aroots L` with
`K⟮α⟯ = K⟮β⟯`, `minpoly K β = g`, and `Irreducible g`. -/
theorem krasner_polynomial_perturbation {α : L}
    (hsep : IsSeparable K α) (hsplit : ((minpoly K α).map (algebraMap K L)).Splits) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : K[X], g.Monic → g.natDegree = (minpoly K α).natDegree →
      (g.map (algebraMap K L)).Splits →
      (∀ i : ℕ, ‖g.coeff i - (minpoly K α).coeff i‖ < δ) →
      ∃ β ∈ g.aroots L, K⟮α⟯ = K⟮β⟯ ∧ α ∈ K⟮β⟯ ∧ Irreducible g ∧ minpoly K β = g := by
  classical
  set f := minpoly K α
  have hfm : f.Monic := minpoly.monic hsep.isIntegral
  have hdeg_pos : 0 < f.natDegree := minpoly.natDegree_pos hsep.isIntegral
  set S : Finset L := (f.aroots L).toFinset.erase α
  set r : ℝ := if hne : S.Nonempty then S.inf' hne (fun α' ↦ ‖α' - α‖) else 1
  have hr : 0 < r := by
    dsimp only [r]
    split_ifs with hne
    · exact conjugateGap_pos hne
    · exact zero_lt_one
  have hM : 0 < max ‖α‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_coeff_radius_of_root_bound hdeg_pos hM hr
  refine ⟨δ, hδ_pos, fun g hgm hdeg hg_split hcoeff ↦ ?_⟩
  obtain ⟨β, hβ_mem, hβ_dist⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hδ_pos (minpoly.aeval K α) hfm hgm hdeg hcoeff hg_split
  have hβ_lt_r : ‖β - α‖ < r := by
    rw [norm_sub_rev]
    exact lt_of_lt_of_le hβ_dist hδ_le
  have hle_and_mem : K⟮α⟯ ≤ K⟮β⟯ ∧ α ∈ K⟮β⟯ := by
    by_cases hne : S.Nonempty
    · have hgap : ‖β - α‖ < S.inf' hne (fun α' ↦ ‖α' - α‖) := by
        simpa only [r, dite_eq_left hne] using hβ_lt_r
      exact krasnerLemma_completeNonarchimedean_inf' hsep hsplit hne hgap
    · refine krasnerLemma_completeNonarchimedean hsep hsplit ?_
      intro α' hconj hne'
      exact False.elim (hne ⟨α', mem_conjugateFinset_erase hsep.isIntegral hconj hne'⟩)
  have hroot : Polynomial.aeval β g = 0 := (Polynomial.mem_aroots.mp hβ_mem).2
  obtain ⟨heq, hirr, hmin⟩ :=
    eq_adjoin_and_minpoly_of_le_of_root hsep.isIntegral hgm hdeg hroot hle_and_mem.1
  exact ⟨β, hβ_mem, heq, hle_and_mem.2, hirr, hmin⟩

end Krasner

section KrasnerGalois

/-- **Krasner's Lemma (Galois-automorphism form).**
When `L / K` is normal over a complete nontrivially normed nonarchimedean field `K`, it suffices
to compare `‖β - α‖` against `‖σ α - α‖` over all `K`-automorphisms `σ : L ≃ₐ[K] L` moving `α`. -/
theorem krasnerLemma_completeNonarchimedean_galois
    {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] [Normal K L] {α β : L}
    (hsep : IsSeparable K α)
    (hdist : ∀ σ : L ≃ₐ[K] L, σ α ≠ α → ‖β - α‖ < ‖σ α - α‖) :
    K⟮α⟯ ≤ K⟮β⟯ ∧ α ∈ K⟮β⟯ := by
  refine krasnerLemma_completeNonarchimedean hsep (Normal.splits (F := K) inferInstance α) ?_
  intro α' hconj hne
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hconj
  have hsymm : σ.symm α = α' := by
    rw [← hσ, AlgEquiv.symm_apply_apply]
  rw [← hsymm]
  exact hdist σ.symm (hsymm.symm ▸ hne)

end KrasnerGalois

section LocalDensity

/-- Helper: `NumberField.FinitePlace.embedding v` coincides with `algebraMap`. -/
private lemma embedding_eq_algebraMap {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    (NumberField.FinitePlace.embedding v : F → v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) := by
  ext x
  rw [NumberField.FinitePlace.embedding_apply,
    IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
  rfl

/-- Every number field `F` has dense image in its `v`-adic completion `v.adicCompletion F` under
`NumberField.FinitePlace.embedding v`. -/
theorem numberField_denseRange_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    DenseRange (NumberField.FinitePlace.embedding v : F → v.adicCompletion F) := by
  rw [embedding_eq_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap
    (R := NumberField.RingOfIntegers F) (K := F) (v := v)

/-- Helper: `v.adicCompletion F` is nontrivially normed for every finite place `v` of a number
field `F`. -/
@[instance_reducible]
private noncomputable def nontriviallyNormedField_adicCompletion {F : Type*} [Field F]
    [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    NontriviallyNormedField (v.adicCompletion F) where
  toNormedField := inferInstance
  non_trivial := by
    obtain ⟨ϖ, hϖ_mem, hϖ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    set x : v.adicCompletion F :=
      NumberField.FinitePlace.embedding v (algebraMap (NumberField.RingOfIntegers F) F ϖ)
    have hx_ne : x ≠ 0 := by
      intro hx
      apply hϖ_ne
      have h0 : algebraMap (NumberField.RingOfIntegers F) F ϖ = 0 :=
        (NumberField.FinitePlace.embedding v).injective (by simpa [x] using hx)
      exact (IsFractionRing.injective (NumberField.RingOfIntegers F) F)
        (by simpa using h0)
    have hx_lt : ‖x‖ < 1 :=
      (NumberField.FinitePlace.norm_lt_one_iff_mem F v ϖ).mpr hϖ_mem
    refine ⟨x⁻¹, ?_⟩
    rw [norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hx_ne, hx_lt⟩

/-- Helper: if a monic polynomial `g : F[X]` maps to an irreducible polynomial under a ring
homomorphism `φ : F →+* K`, then `g` itself is irreducible over `F`. -/
private lemma irreducible_of_monic_of_irreducible_map {F K : Type*} [Field F] [Field K]
    (φ : F →+* K) {g : F[X]} (hgm : g.Monic) (hirr : Irreducible (g.map φ)) :
    Irreducible g := by
  refine ⟨fun hu ↦ hirr.not_isUnit (hu.map (Polynomial.mapRingHom φ)), fun a b hab ↦ ?_⟩
  have hmap : g.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have ha0 : a ≠ 0 := fun h ↦ hgm.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hgm.ne_zero (by rw [hab, h, mul_zero])
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left
    have hdeg : (a.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree ha0).trans (by exact_mod_cast hdeg))
  · right
    have hdeg : (b.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree hb0).trans (by exact_mod_cast hdeg))

/-- Helper: global-to-local generation over any dense subfield `F` of a complete nontrivially
normed nonarchimedean characteristic-zero field `K`. -/
private lemma exists_global_root_of_dense_complete
    {F K L : Type*} [Field F] [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] [Field L] [Algebra F K] [Algebra K L]
    [FiniteDimensional K L] (hdense : DenseRange (algebraMap F K)) (α : L) :
    ∃ (g : F[X]) (β : L), g.Monic ∧ Irreducible g ∧
      Irreducible (g.map (algebraMap F K)) ∧
      g.natDegree = (minpoly K α).natDegree ∧
      Polynomial.aeval β (g.map (algebraMap F K)) = 0 ∧
      K⟮α⟯ = K⟮β⟯ := by
  -- Step 1: Embed `L` into `AlgebraicClosure K` with the spectral norm and perturb `minpoly K α`.
  let : NontriviallyNormedField (AlgebraicClosure K) :=
    spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)
  let : NormedAlgebra K (AlgebraicClosure K) :=
    spectralNorm.normedAlgebra K (AlgebraicClosure K)
  let iL : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have hiα_sep : IsSeparable K (iL α) := Algebra.IsSeparable.isSeparable K (iL α)
  have hmin_eq : minpoly K (iL α) = minpoly K α := minpoly.algHom_eq iL iL.injective α
  obtain ⟨δ, hδ_pos, hpert⟩ :=
    krasner_polynomial_perturbation (K := K) (L := AlgebraicClosure K)
      hiα_sep (IsAlgClosed.splits _)
  have hfm : (minpoly K (iL α)).Monic := minpoly.monic hiα_sep.isIntegral
  obtain ⟨g, hgm, hdeg_eq, hcoeff⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      hdense hfm hδ_pos
  set gv : K[X] := g.map (algebraMap F K)
  have hgvm : gv.Monic := hgm.map _
  have hgv_deg : gv.natDegree = (minpoly K (iL α)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, ← hdeg_eq]
  obtain ⟨βΩ, hβΩ_mem, hΩ_eq, _, hgv_irr, _⟩ :=
    hpert gv hgvm hgv_deg (IsAlgClosed.splits _) hcoeff
  -- Step 2: Pull the Krasner root `βΩ` back from `(K⟮α⟯).map iL` to `β : L`.
  have hβΩ_in_img : βΩ ∈ (K⟮α⟯).map iL := by
    have h1 : βΩ ∈ K⟮βΩ⟯ := IntermediateField.mem_adjoin_simple_self K βΩ
    rw [← hΩ_eq, ← Set.image_singleton, ← IntermediateField.adjoin_map] at h1
    exact h1
  obtain ⟨β, hβ_in, hβ_img⟩ := hβΩ_in_img
  have hβ_img' : iL β = βΩ := hβ_img
  have hβ_root : Polynomial.aeval β gv = 0 := by
    apply iL.injective
    change iL (Polynomial.aeval β gv) = iL 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply iL, hβ_img']
    exact (Polynomial.mem_aroots.mp hβΩ_mem).2
  -- Step 3: Conclude `K⟮α⟯ = K⟮β⟯` and global irreducibility of `g` over `F`.
  have hα_le_β : K⟮α⟯ ≤ K⟮β⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have hmem_map : iL α ∈ (K⟮β⟯).map iL := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, hβ_img', ← hΩ_eq]
      exact IntermediateField.mem_adjoin_simple_self K (iL α)
    obtain ⟨x, hx, hxe⟩ := hmem_map
    exact iL.injective hxe ▸ hx
  have hfield_eq : K⟮α⟯ = K⟮β⟯ :=
    le_antisymm hα_le_β (IntermediateField.adjoin_simple_le_iff.mpr hβ_in)
  have hg_irr : Irreducible g :=
    irreducible_of_monic_of_irreducible_map (algebraMap F K) hgm hgv_irr
  have hdeg_final : g.natDegree = (minpoly K α).natDegree := by
    rw [← hmin_eq, ← hdeg_eq]
  exact ⟨g, β, hgm, hg_irr, hgv_irr, hdeg_final, hβ_root, hfield_eq⟩

/-- **Global-to-Local Generation by Krasner's Lemma.**
Let `F` be a number field, `v` a finite place of `F`, and `L` a finite extension of the `v`-adic
completion `K_v = v.adicCompletion F`. Then for every element `α : L`, there exist a monic
irreducible global polynomial `g : F[X]` (whose image in `K_v[X]` is also irreducible of degree
`(minpoly K_v α).natDegree`) and a root `β : L` of `g.map (embedding v)` such that
`K_v⟮α⟯ = K_v⟮β⟯`. -/
theorem adicCompletion_finiteExtension_generated_by_global_root
    {F L : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [Field L] [Algebra (v.adicCompletion F) L] [FiniteDimensional (v.adicCompletion F) L]
    (α : L) :
    ∃ (g : F[X]) (β : L), g.Monic ∧ Irreducible g ∧
      Irreducible (g.map (NumberField.FinitePlace.embedding v)) ∧
      g.natDegree = (minpoly (v.adicCompletion F) α).natDegree ∧
      Polynomial.aeval β (g.map (NumberField.FinitePlace.embedding v)) = 0 ∧
      (v.adicCompletion F)⟮α⟯ = (v.adicCompletion F)⟮β⟯ := by
  let _instNT : NontriviallyNormedField (v.adicCompletion F) :=
    nontriviallyNormedField_adicCompletion v
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_ringHom (NumberField.FinitePlace.embedding v).injective
  have hdense : DenseRange (algebraMap F (v.adicCompletion F)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap
      (R := NumberField.RingOfIntegers F) (K := F) (v := v)
  obtain ⟨g, β, hgm, hgirr, hgvirr, hdeg, hroot, heq⟩ :=
    exists_global_root_of_dense_complete (F := F) (K := v.adicCompletion F) (L := L) hdense α
  have hring : algebraMap F (v.adicCompletion F) = NumberField.FinitePlace.embedding v :=
    RingHom.ext fun x ↦ congrFun (embedding_eq_algebraMap v).symm x
  rw [hring] at hgvirr hroot
  exact ⟨g, β, hgm, hgirr, hgvirr, hdeg, hroot, heq⟩

/-- **Primitive-Element Global-to-Local Realization.**
Every finite extension `L` of a `v`-adic completion `v.adicCompletion F` of a number field `F` is
generated over `v.adicCompletion F` by a root `β : L` of a monic irreducible global polynomial
`g : F[X]`. -/
theorem adicCompletion_finiteExtension_primitive_global_root
    {F L : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [Field L] [Algebra (v.adicCompletion F) L] [FiniteDimensional (v.adicCompletion F) L] :
    ∃ (g : F[X]) (β : L), g.Monic ∧ Irreducible g ∧
      Irreducible (g.map (NumberField.FinitePlace.embedding v)) ∧
      Polynomial.aeval β (g.map (NumberField.FinitePlace.embedding v)) = 0 ∧
      (v.adicCompletion F)⟮β⟯ = ⊤ := by
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_ringHom (NumberField.FinitePlace.embedding v).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (v.adicCompletion F) L
  obtain ⟨g, β, hgm, hgirr, hgvirr, _, hroot, heq⟩ :=
    adicCompletion_finiteExtension_generated_by_global_root v α
  exact ⟨g, β, hgm, hgirr, hgvirr, hroot, heq.symm.trans hα⟩

end LocalDensity

/-! ### Section 2: Ostrowski's Theorem on `ℚ` and the Rational Product Formula -/

section Ostrowski

/-- Distinct primes yield inequivalent `p`-adic absolute values on `ℚ`. -/
theorem ostrowski_padic_not_isEquiv_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) :
    ¬ (Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q) := by
  intro heq
  have hp_lt : Rat.AbsoluteValue.padic p p < 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p)
  have hq_lt : Rat.AbsoluteValue.padic q p < 1 := heq.lt_one_iff.mp hp_lt
  have hq_eq : Rat.AbsoluteValue.padic q p = 1 := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.padicNorm_of_prime_of_ne (p := q) (q := p) hpq.symm
  linarith

/-- **Ostrowski's Theorem on `ℚ` (complete classification with pairwise distinctness).**
Every nontrivial real-valued absolute value on `ℚ` is equivalent either to the standard archimedean
absolute value or to the `p`-adic absolute value for a unique prime `p`, and all these equivalence
classes are pairwise distinct. -/
theorem ostrowski_rat_classification (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    (f ≈ Rat.AbsoluteValue.real ∨
      ∃! p : ℕ, ∃ (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p) ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ Rat.AbsoluteValue.real.IsEquiv (Rat.AbsoluteValue.padic p)) ∧
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      ¬ (Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q)) :=
  ⟨Rat.AbsoluteValue.equiv_real_or_padic f hf,
    fun p _ ↦ Rat.AbsoluteValue.not_real_isEquiv_padic p,
    fun _ _ _ _ hpq ↦ ostrowski_padic_not_isEquiv_of_ne hpq⟩

/-- An absolute value `f : AbsoluteValue ℚ ℝ` is equivalent to the standard real absolute value
if and only if `f q = |q| ^ c` for some exponent `c ∈ (0, 1]`. -/
theorem ostrowski_isEquiv_real_iff_rpow (f : AbsoluteValue ℚ ℝ) :
    f ≈ Rat.AbsoluteValue.real ↔
      ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ q : ℚ, f q = |(q : ℝ)| ^ c := by
  constructor
  · intro h
    obtain ⟨c, hc_pos, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h.symm
    have hfun : ∀ q : ℚ, f q = |(q : ℝ)| ^ c := by
      intro q
      simpa [Rat.AbsoluteValue.real_eq_abs] using (congrFun hc_eq q).symm
    have htri : f (1 + 1) ≤ f 1 + f 1 := f.add_le 1 1
    have h2 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := by
      have h2' : f 2 ≤ 2 := by simpa [one_add_one_eq_two, map_one] using htri
      have hf2 : f 2 = (2 : ℝ) ^ c := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hfun 2
      simpa [hf2, Real.rpow_one] using h2'
    have hc_le : c ≤ 1 :=
      (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2
    exact ⟨c, ⟨hc_pos, hc_le⟩, hfun⟩
  · rintro ⟨c, ⟨hc_pos, _⟩, hfun⟩
    have h' : Rat.AbsoluteValue.real.IsEquiv f := by
      rw [AbsoluteValue.isEquiv_iff_exists_rpow_eq]
      refine ⟨c, hc_pos, ?_⟩
      ext q
      simpa [Rat.AbsoluteValue.real_eq_abs] using (hfun q).symm
    exact h'.symm

/-- Sharpness for the archimedean power-law range: every `c ∈ (0, 1]` defines a genuine real-valued
absolute value `q ↦ |q| ^ c` on `ℚ` equivalent to `Rat.AbsoluteValue.real`. -/
theorem ostrowski_real_rpow_exists_absoluteValue {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ f : AbsoluteValue ℚ ℝ, f ≈ Rat.AbsoluteValue.real ∧ ∀ q : ℚ, f q = |(q : ℝ)| ^ c := by
  let f : AbsoluteValue ℚ ℝ :=
    { toFun := fun q ↦ |(q : ℝ)| ^ c
      map_mul' := fun x y ↦ by
        simp [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      nonneg' := fun x ↦ Real.rpow_nonneg (abs_nonneg _) c
      eq_zero' := fun x ↦ by
        rw [Real.rpow_eq_zero (abs_nonneg _) (ne_of_gt hc.1)]
        simp
      add_le' := fun x y ↦ by
        calc |((x + y : ℚ) : ℝ)| ^ c
            = |(x : ℝ) + (y : ℝ)| ^ c := by push_cast; rfl
          _ ≤ (|(x : ℝ)| + |(y : ℝ)|) ^ c :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hc.1.le
          _ ≤ |(x : ℝ)| ^ c + |(y : ℝ)| ^ c :=
            Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hc.1.le hc.2 }
  refine ⟨f, (ostrowski_isEquiv_real_iff_rpow f).mpr ⟨c, hc, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Triangle-inequality obstruction above `1`: for every `c > 1`, the map `q ↦ |q| ^ c` fails
subadditivity at `1 + 1 = 2`. -/
theorem ostrowski_real_rpow_triangle_fails_of_one_lt {c : ℝ} (hc : 1 < c) :
    |(1 : ℝ)| ^ c + |(1 : ℝ)| ^ c < |((1 + 1 : ℚ) : ℝ)| ^ c := by
  have h1 : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ c :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hc
  simpa [one_add_one_eq_two, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_one] using h1

/-- An absolute value `f : AbsoluteValue ℚ ℝ` is equivalent to `Rat.AbsoluteValue.padic p` if and
only if `f q = (padic p q) ^ c` for some `c > 0`. -/
theorem ostrowski_isEquiv_padic_iff_rpow (f : AbsoluteValue ℚ ℝ) (p : ℕ) [Fact p.Prime] :
    f ≈ Rat.AbsoluteValue.padic p ↔
      ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, f q = (Rat.AbsoluteValue.padic p q) ^ c := by
  constructor
  · intro h
    obtain ⟨c, hc_pos, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h.symm
    exact ⟨c, hc_pos, fun q ↦ (congrFun hc_eq q).symm⟩
  · rintro ⟨c, hc_pos, hfun⟩
    have h' : (Rat.AbsoluteValue.padic p).IsEquiv f := by
      rw [AbsoluteValue.isEquiv_iff_exists_rpow_eq]
      refine ⟨c, hc_pos, ?_⟩
      ext q
      exact (hfun q).symm
    exact h'.symm

/-- Helper: raising a `p`-adic absolute value to any positive real power preserves the ultrametric
inequality. -/
private lemma padic_rpow_nonarchimedean (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : 0 < c) :
    IsNonarchimedean (fun q : ℚ ↦ (Rat.AbsoluteValue.padic p q) ^ c) := by
  intro x y
  have hle : Rat.AbsoluteValue.padic p (x + y) ≤
      max (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) := by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean (p := p) (q := x) (r := y)
  have hpow := Real.rpow_le_rpow ((Rat.AbsoluteValue.padic p).nonneg (x + y)) hle hc.le
  rcases le_total (Rat.AbsoluteValue.padic p x) (Rat.AbsoluteValue.padic p y) with hxy | hyx
  · rw [max_eq_right hxy] at hpow
    exact hpow.trans (le_max_right _ _)
  · rw [max_eq_left hyx] at hpow
    exact hpow.trans (le_max_left _ _)

/-- Sharpness for the `p`-adic power-law range: every `c > 0` defines a nonarchimedean absolute
value `q ↦ (padic p q) ^ c` on `ℚ` equivalent to `Rat.AbsoluteValue.padic p`. -/
theorem ostrowski_padic_rpow_exists_absoluteValue (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : 0 < c) :
    ∃ f : AbsoluteValue ℚ ℝ, IsNonarchimedean f ∧ f ≈ Rat.AbsoluteValue.padic p ∧
      ∀ q : ℚ, f q = (Rat.AbsoluteValue.padic p q) ^ c := by
  have hnonarch := padic_rpow_nonarchimedean p hc
  let f : AbsoluteValue ℚ ℝ :=
    { toFun := fun q ↦ (Rat.AbsoluteValue.padic p q) ^ c
      map_mul' := fun x y ↦ by
        rw [map_mul, Real.mul_rpow ((Rat.AbsoluteValue.padic p).nonneg x)
          ((Rat.AbsoluteValue.padic p).nonneg y)]
      nonneg' := fun x ↦ Real.rpow_nonneg ((Rat.AbsoluteValue.padic p).nonneg x) c
      eq_zero' := fun x ↦ by
        rw [Real.rpow_eq_zero ((Rat.AbsoluteValue.padic p).nonneg x) (ne_of_gt hc)]
        exact (Rat.AbsoluteValue.padic p).eq_zero
      add_le' := fun x y ↦ (hnonarch x y).trans <|
        max_le (le_add_of_nonneg_right (Real.rpow_nonneg ((Rat.AbsoluteValue.padic p).nonneg y) c))
          (le_add_of_nonneg_left (Real.rpow_nonneg ((Rat.AbsoluteValue.padic p).nonneg x) c)) }
  refine ⟨f, hnonarch, (ostrowski_isEquiv_padic_iff_rpow f p).mpr ⟨c, hc, fun _ ↦ rfl⟩,
    fun _ ↦ rfl⟩

/-- Helper: an absolute value on `ℚ` bounded by `1` on `ℕ` cannot be equivalent to `real`. -/
private lemma not_isEquiv_real_of_forall_nat_le_one {f : AbsoluteValue ℚ ℝ}
    (hbdd : ∀ n : ℕ, f n ≤ 1) : ¬ f ≈ Rat.AbsoluteValue.real := by
  intro hreal
  have h2_real : (1 : ℝ) < Rat.AbsoluteValue.real 2 := by
    rw [Rat.AbsoluteValue.real_eq_abs]; norm_num
  have h2_f : (1 : ℝ) < f 2 := hreal.one_lt_iff.mpr h2_real
  have h2_le : f 2 ≤ 1 := by simpa using hbdd 2
  linarith

/-- A nontrivial real-valued absolute value on `ℚ` is nonarchimedean if and only if it is bounded
by `1` on `ℕ`. -/
theorem ostrowski_isNonarchimedean_iff_nat_le_one (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    IsNonarchimedean f ↔ ∀ n : ℕ, f n ≤ 1 := by
  constructor
  · intro hna n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hna n 1).trans (max_le ih (by simp))
  · intro hbdd
    rcases Rat.AbsoluteValue.equiv_real_or_padic f hf with hreal | ⟨p, ⟨_, hpad⟩, _⟩
    · exact absurd hreal (not_isEquiv_real_of_forall_nat_le_one hbdd)
    · obtain ⟨c, hc_pos, hfun⟩ := (ostrowski_isEquiv_padic_iff_rpow f p).mp hpad
      intro x y
      rw [hfun (x + y), hfun x, hfun y]
      exact padic_rpow_nonarchimedean p hc_pos x y

/-- A nontrivial real-valued absolute value on `ℚ` is nonarchimedean if and only if it is equivalent
to `Rat.AbsoluteValue.padic p` for some prime `p`. -/
theorem ostrowski_isNonarchimedean_iff_padic (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    IsNonarchimedean f ↔ ∃ (p : ℕ) (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p := by
  constructor
  · intro hna
    have hnat := (ostrowski_isNonarchimedean_iff_nat_le_one f hf).mp hna
    rcases Rat.AbsoluteValue.equiv_real_or_padic f hf with hreal | ⟨p, ⟨hp, hpad⟩, _⟩
    · exact absurd hreal (not_isEquiv_real_of_forall_nat_le_one hnat)
    · exact ⟨p, hp, hpad⟩
  · rintro ⟨p, _, heq⟩
    obtain ⟨c, hc_pos, hfun⟩ := (ostrowski_isEquiv_padic_iff_rpow f p).mp heq
    intro x y
    rw [hfun (x + y), hfun x, hfun y]
    exact padic_rpow_nonarchimedean p hc_pos x y

/-- **Product Formula on `ℚ`.**
For every nonzero rational number `q`, the product of its archimedean absolute value and all its
`p`-adic absolute values equals `1`. -/
theorem rat_product_formula :
    ∀ q : ℚ, q ≠ 0 →
      Rat.AbsoluteValue.real q *
        ∏ᶠ p : Nat.Primes, @Rat.AbsoluteValue.padic p ⟨p.2⟩ q = 1 := by
  intro q hq
  let e : Nat.Primes ≃ NumberField.FinitePlace ℚ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm.trans
      NumberField.FinitePlace.equivHeightOneSpectrum.symm
  have hprod_eq :
      (∏ᶠ p : Nat.Primes, @Rat.AbsoluteValue.padic p ⟨p.2⟩ q) =
        ∏ᶠ w : NumberField.FinitePlace ℚ, w q := by
    rw [← finprod_comp_equiv e (f := fun w : NumberField.FinitePlace ℚ ↦ w q)]
    congr 1
    ext p
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have hval : e p q = (padicNorm p q : ℝ) := by
      change (NumberField.FinitePlace.equivHeightOneSpectrum.symm
        ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p)) q = _
      simpa [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.mk_apply] using Nat.Primes.finitePlace_mk_apply p q
    rw [hval, Rat.AbsoluteValue.padic_eq_padicNorm]
  rw [hprod_eq, NumberField.FinitePlace.prod_eq_inv_abs_norm hq, Rat.AbsoluteValue.real_eq_abs]
  have hnorm : Algebra.norm ℚ q = q := DFunLike.congr_fun (Algebra.norm_self ℚ) q
  rw [hnorm, Rat.cast_inv]
  exact mul_inv_cancel₀ (G₀ := ℝ) (Rat.cast_ne_zero.mpr (abs_ne_zero.mpr hq))

end Ostrowski

/-! ### Section 3: Hilbert's Lower Ramification Filtration, Quotients, Sylow & Solvability -/

section HilbertRamification

/-- Helper: `ringChar 𝓀[K] = ringChar 𝓀[L]` for a valuative extension of local fields. -/
private lemma ringChar_residueField_eq {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] :
    ringChar 𝓀[K] = ringChar 𝓀[L] := by
  let f : 𝓀[K] →+* 𝓀[L] := algebraMap 𝓀[K] 𝓀[L]
  have hL : CharP 𝓀[L] (ringChar 𝓀[K]) :=
    (RingHom.charP_iff_charP f (ringChar 𝓀[K])).mp (ringChar.charP 𝓀[K])
  exact (ringChar.eq_iff.mpr hL).symm

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- The wild inertia group `G_1 = lowerRamificationGroup K L 1` is solvable (via being a
`p`-group). -/
theorem isSolvable_lowerRamificationGroup_one :
    Group.IsSolvable (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1) := by
  let p := ringChar 𝓀[L]
  have : Fact p.Prime := ⟨CharP.prime_ringChar 𝓀[L]⟩
  have : CharP 𝓀[L] p := ringChar.charP 𝓀[L]
  have hp : IsPGroup p (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1) := by
    rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
    exact TauCeti.isPGroup_ramificationGroup (G := L ≃ₐ[K] L) (L := L) p (by norm_num)
  have : Group.IsNilpotent (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1) :=
    hp.isNilpotent
  infer_instance

/-- The inertia group `G_0 = lowerRamificationGroup K L 0` is solvable (extension of the cyclic
tame quotient `G_0 / G_1` by the finite `p`-group `G_1`). -/
theorem isSolvable_lowerRamificationGroup_zero :
    Group.IsSolvable (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) := by
  rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
  let G0 := TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0
  let G1 := TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 1
  let H : Subgroup G0 := G1.subgroupOf G0
  have : H.Normal := Subgroup.normal_subgroupOf
  have : Group.IsSolvable H := by
    let e : H ≃* G1 := Subgroup.subgroupOfEquivOfLe
      (TauCeti.IsLocalRing.ramificationGroup_antitone (L ≃ₐ[K] L) 𝒪[L]
        (by norm_num : (0 : ℤ) ≤ 1))
    have : Group.IsSolvable G1 := by
      change Group.IsSolvable (TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 1)
      rw [← TauCeti.LocalFieldsRamification.lowerRamificationGroup_def K L 1]
      exact isSolvable_lowerRamificationGroup_one (K := K) (L := L)
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hCycQ : IsCyclic (G0 ⧸ H) :=
    TauCeti.isCyclic_ramificationGroupGraded_zero (G := L ≃ₐ[K] L) (L := L)
  have : Group.IsSolvable (G0 ⧸ H) :=
    Group.isSolvable_of_comm (fun a b ↦ (IsCyclic.commGroup.mul_comm a b))
  exact Group.isSolvable_of_subgroup_quotient H

/-- **Solvability of Local Galois Groups.**
The Galois group `L ≃ₐ[K] L` of every finite extension of nonarchimedean local fields is
solvable. -/
theorem isSolvable_gal_of_isNonarchimedeanLocalField :
    Group.IsSolvable (L ≃ₐ[K] L) := by
  let G0 := TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0
  have : Group.IsSolvable G0 := isSolvable_lowerRamificationGroup_zero (K := K) (L := L)
  have hCycQ : IsCyclic ((L ≃ₐ[K] L) ⧸ G0) :=
    TauCeti.LocalFieldsRamification.isCyclic_quotient_lowerRamificationGroup_zero K L
  have : Group.IsSolvable ((L ≃ₐ[K] L) ⧸ G0) :=
    Group.isSolvable_of_comm (fun a b ↦ (IsCyclic.commGroup.mul_comm a b))
  exact Group.isSolvable_of_subgroup_quotient G0

/-- **Hilbert's Lower Ramification Filtration, Graded Quotients, Sylow Subgroup, and Solvability.**
For any finite extension `L / K` of nonarchimedean local fields:
1. `G_{-1} = ⊤`, the filtration `i ↦ G_i` is antitone consisting of normal subgroups, and
   eventually vanishes (`∃ N : ℕ, ∀ i ≥ N, G_i = ⊥`);
2. the tame quotient `G_0 / G_1` injects multiplicatively into `𝓀[L]ˣ`, is cyclic, and has order
   dividing `Nat.card 𝓀[L] - 1`;
3. each wild quotient `G_{n+1} / G_{n+2}` injects additively into `𝓀[L]` and is a `p`-group for
   `p = ringChar 𝓀[L]`;
4. `G_1` is the unique normal Sylow `p`-subgroup of `G_0`;
5. both `G_0` and `Gal(L/K)` are solvable. -/
theorem hilbertRamification_filtration_quotients :
    (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (-1) = ⊤ ∧
      Antitone (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L) ∧
      (∀ i : ℤ, (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i).Normal) ∧
      ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i = ⊥) ∧
    ((∃ φ : TauCeti.IsLocalRing.RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] (0 : ℤ) →* 𝓀[L]ˣ,
        Function.Injective φ) ∧
      IsCyclic (TauCeti.IsLocalRing.RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] (0 : ℤ)) ∧
      Nat.card (TauCeti.IsLocalRing.RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] (0 : ℤ)) ∣
        Nat.card 𝓀[L] - 1) ∧
    (∀ n : ℕ,
      (∃ ψ : Additive
          (TauCeti.IsLocalRing.RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] ((n : ℤ) + 1)) →+ 𝓀[L],
        Function.Injective ψ) ∧
      IsPGroup (ringChar 𝓀[L])
        (TauCeti.IsLocalRing.RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] ((n : ℤ) + 1))) ∧
    (∃ P : Sylow (ringChar 𝓀[L]) (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0),
      (P : Subgroup (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0)) =
        (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1).subgroupOf
          (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) ∧
      (P : Subgroup (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0)).Normal ∧
      ∀ Q : Sylow (ringChar 𝓀[L])
        (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0), Q = P) ∧
    (Group.IsSolvable (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) ∧
      Group.IsSolvable (L ≃ₐ[K] L)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  let p := ringChar 𝓀[L]
  have : CharP 𝓀[L] p := ringChar.charP 𝓀[L]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨TauCeti.LocalFieldsRamification.lowerRamificationGroup_eq_top_of_le_neg_one K L le_rfl,
      TauCeti.LocalFieldsRamification.lowerRamificationGroup_antitone K L,
      fun i ↦ inferInstance,
      TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_natCast_eq_bot K L⟩
  · exact ⟨⟨TauCeti.tameCharacterGraded (G := L ≃ₐ[K] L) hϖ,
        TauCeti.tameCharacterGraded_injective (G := L ≃ₐ[K] L) hϖ⟩,
      TauCeti.isCyclic_ramificationGroupGraded_zero (G := L ≃ₐ[K] L) (L := L),
      TauCeti.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one
        (G := L ≃ₐ[K] L) (L := L)⟩
  · intro n
    exact ⟨⟨TauCeti.ramificationGroupGradedToResidueField (G := L ≃ₐ[K] L) (L := L) n ϖ hϖ,
        TauCeti.ramificationGroupGradedToResidueField_injective (G := L ≃ₐ[K] L) (L := L) n ϖ hϖ⟩,
      TauCeti.isPGroup_ramificationGroupGraded_natCast_succ (G := L ≃ₐ[K] L) (L := L) p n⟩
  · rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
      TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
    refine ⟨TauCeti.ramificationGroupOneSylow (G := L ≃ₐ[K] L) (L := L) p, ?_, ?_, ?_⟩
    · exact TauCeti.ramificationGroupOneSylow_coe (G := L ≃ₐ[K] L) (L := L) p
    · exact TauCeti.ramificationGroupOneSylow_normal (G := L ≃ₐ[K] L) (L := L) p
    · intro Q
      exact TauCeti.eq_ramificationGroupOneSylow (G := L ≃ₐ[K] L) (L := L) p Q
  · exact ⟨isSolvable_lowerRamificationGroup_zero (K := K) (L := L),
      isSolvable_gal_of_isNonarchimedeanLocalField⟩

end HilbertRamification

/-! ### Section 4: Hilbert's Different Formula and Herbrand's Upper Numbering -/

section DifferentAndHerbrand

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- A finite Galois extension of nonarchimedean local fields is tamely ramified if and only if its
first lower ramification group `G_1` is trivial. -/
theorem isTamelyRamified_iff_lowerRamificationGroup_one_eq_bot :
    TauCeti.IsTamelyRamified K L ↔
      TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1 = ⊥ := by
  let p := ringChar 𝓀[L]
  have : CharP 𝓀[L] p := ringChar.charP 𝓀[L]
  have hchar : ringChar 𝓀[K] = p := ringChar_residueField_eq
  rw [TauCeti.isTamelyRamified_iff, hchar,
    ← TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero K L,
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def,
    TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
  exact (TauCeti.ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero
    (G := L ≃ₐ[K] L) (L := L) p).symm

/-- A finite Galois extension of nonarchimedean local fields is wildly ramified if and only if its
first lower ramification group `G_1` is nontrivial. -/
theorem isWildlyRamified_iff_lowerRamificationGroup_one_ne_bot :
    TauCeti.IsWildlyRamified K L ↔
      TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1 ≠ ⊥ := by
  rw [← TauCeti.not_isTamelyRamified_iff, isTamelyRamified_iff_lowerRamificationGroup_one_eq_bot]

/-- **Hilbert's Different Formula and Tame/Wild Characterization.**
For any finite Galois extension `L / K` of nonarchimedean local fields:
1. `differentIdeal 𝒪[K] 𝒪[L] = maximalIdeal 𝒪[L] ^ differentExponent K L`;
2. `differentExponent K L = ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) - 1)`;
3. for every `N : ℕ` with `lowerRamificationGroup K L N = ⊥`, the finsum truncates to
   `∑ i ∈ Finset.range N, (Nat.card (lowerRamificationGroup K L i) - 1)`;
4. `IsTamelyRamified K L ↔ G_1 = ⊥`, and tame ramification implies `d(L/K) = e(L/K) - 1`;
5. `IsWildlyRamified K L ↔ G_1 ≠ ⊥`, and wild ramification implies `e(L/K) ≤ d(L/K)`. -/
theorem differentExponent_hilbertRamification_sum :
    (differentIdeal 𝒪[K] 𝒪[L] = IsLocalRing.maximalIdeal 𝒪[L] ^ TauCeti.differentExponent K L) ∧
    (TauCeti.differentExponent K L =
      ∑ᶠ i : ℕ, (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i) - 1)) ∧
    (∀ N : ℕ, TauCeti.LocalFieldsRamification.lowerRamificationGroup K L N = ⊥ →
      TauCeti.differentExponent K L =
        ∑ i ∈ Finset.range N,
          (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i) - 1)) ∧
    ((TauCeti.IsTamelyRamified K L ↔
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1 = ⊥) ∧
      (TauCeti.IsTamelyRamified K L →
        TauCeti.differentExponent K L = TauCeti.ramificationIndex K L - 1)) ∧
    ((TauCeti.IsWildlyRamified K L ↔
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1 ≠ ⊥) ∧
      (TauCeti.IsWildlyRamified K L →
        TauCeti.ramificationIndex K L ≤ TauCeti.differentExponent K L)) := by
  refine ⟨TauCeti.differentIdeal_eq_maximalIdeal_pow K L,
    TauCeti.differentExponent_eq_finsum_lowerRamificationGroup K L,
    fun N hN ↦ TauCeti.differentExponent_eq_sum_range_lowerRamificationGroup K L hN,
    ⟨isTamelyRamified_iff_lowerRamificationGroup_one_eq_bot,
      fun h ↦ (TauCeti.differentExponent_eq_ramificationIndex_sub_one_iff K L).mpr h⟩,
    ⟨isWildlyRamified_iff_lowerRamificationGroup_one_ne_bot,
      fun h ↦ (TauCeti.ramificationIndex_le_differentExponent_iff K L).mpr h⟩⟩

/-- Integral and integer-argument finite-sum formulas for Herbrand's function `φ_{L/K}`. -/
theorem herbrand_integral_and_nat_sum :
    (∀ u : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      (TauCeti.LocalFieldsRamification.herbrand K L u : ℝ) =
        ∫ t in (0 : ℝ)..u,
          (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroupReal K L t) : ℝ) /
            Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0)) ∧
    (∀ m : ℕ,
      (TauCeti.LocalFieldsRamification.herbrand K L
          ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) =
        (∑ i ∈ Finset.Icc 1 m,
          (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i) : ℝ)) /
          Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0)) :=
  ⟨fun u ↦ TauCeti.LocalFieldsRamification.coe_herbrand K L u,
    fun m ↦ TauCeti.LocalFieldsRamification.coe_herbrand_of_coe_eq_natCast K L m rfl⟩

/-- **Herbrand's Theorem and Upper-Numbering Quotient Compatibility.**
For a tower `K / L / M` of finite Galois extensions of nonarchimedean local fields and any normal
subgroup `H ⊴ Gal(M/K)`:
1. `herbrand L M` is strictly increasing;
2. `upperRamificationGroup L M (herbrand L M u) = lowerRamificationGroupReal L M u`;
3. `lowerRamificationGroupReal K M u` maps onto `lowerRamificationGroupReal K L (herbrand L M u)`
   under restriction `Gal(M/K) → Gal(L/K)`;
4. `upperRamificationGroup K M v` maps onto `upperRamificationGroup K L v` under restriction;
5. the quotient upper filtration satisfies `G^v(M/K) ⧸ H = (G^v ⊔ H) / H`;
6. `herbrand L M` is given by the integral of `#G_t(M/L) / #G_0(M/L)` from `0` to `u`. -/
theorem herbrand_ramification_quotient_bridge {M : Type*} [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [ValuativeExtension L M] [ValuativeExtension K M]
    [FiniteDimensional L M] [FiniteDimensional K M] [IsGalois L M] [IsGalois K M]
    (H : Subgroup (M ≃ₐ[K] M)) [H.Normal] :
    StrictMono (TauCeti.LocalFieldsRamification.herbrand L M) ∧
    (∀ u : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      TauCeti.LocalFieldsRamification.upperRamificationGroup L M
        (TauCeti.LocalFieldsRamification.herbrand L M u) =
        TauCeti.LocalFieldsRamification.lowerRamificationGroupReal L M u) ∧
    (∀ u : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      (TauCeti.LocalFieldsRamification.lowerRamificationGroupReal K M u).map
          (AlgEquiv.restrictNormalHom L) =
        TauCeti.LocalFieldsRamification.lowerRamificationGroupReal K L
          (TauCeti.LocalFieldsRamification.herbrand L M u)) ∧
    (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      (TauCeti.LocalFieldsRamification.upperRamificationGroup K M v).map
          (AlgEquiv.restrictNormalHom L) =
        TauCeti.LocalFieldsRamification.upperRamificationGroup K L v) ∧
    (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      Subgroup.upperRamificationGroupQuotient H v =
        (TauCeti.LocalFieldsRamification.upperRamificationGroup K M v ⊔ H).map
          (QuotientGroup.mk' H)) ∧
    (∀ u : TauCeti.LocalFieldsRamification.RamificationIndexDomain,
      (TauCeti.LocalFieldsRamification.herbrand L M u : ℝ) =
        ∫ t in (0 : ℝ)..u,
          (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroupReal L M t) : ℝ) /
            Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup L M 0)) :=
  ⟨TauCeti.LocalFieldsRamification.herbrand_strictMono L M,
    fun u ↦ TauCeti.LocalFieldsRamification.upperRamificationGroup_herbrand L M u,
    fun u ↦
      TauCeti.LocalFieldsRamification.map_restrictNormalHom_lowerRamificationGroupReal
        (K := K) (L := L) (M := M) u,
    fun v ↦ TauCeti.LocalFieldsRamification.map_restrictNormalHom_upperRamificationGroup K L M v,
    fun v ↦ Subgroup.upperRamificationGroup_quotient H v,
    fun u ↦ TauCeti.LocalFieldsRamification.coe_herbrand L M u⟩

end DifferentAndHerbrand

/-! ### Section 5: Krasner Property for `ℚ_[p]` and Non-Vacuity Examples -/

section Witnesses

/-- Helper evaluating `Rat.AbsoluteValue.padic p (p : ℚ)` as `(p : ℝ)⁻¹`. -/
private lemma rat_padic_prime_self (p : ℕ) [Fact p.Prime] :
    Rat.AbsoluteValue.padic p (p : ℚ) = (p : ℝ)⁻¹ := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm,
    show padicNorm p (p : ℚ) = (p : ℚ)⁻¹ by simp]
  push_cast
  rfl

/-- Helper evaluating `Rat.AbsoluteValue.padic p (q : ℚ) = 1` for distinct primes `p ≠ q`. -/
private lemma rat_padic_prime_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    Rat.AbsoluteValue.padic p (q : ℚ) = 1 := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm]
  exact_mod_cast padicNorm.padicNorm_of_prime_of_ne (p := p) (q := q) hpq

/-- Helper evaluating `Rat.AbsoluteValue.padic p (6 / 5)` via prime values at `2, 3, 5`. -/
private lemma padic_six_fifths_eq (p : ℕ) [Fact p.Prime] :
    Rat.AbsoluteValue.padic p (6 / 5 : ℚ) =
      Rat.AbsoluteValue.padic p ((2 : ℕ) : ℚ) *
        Rat.AbsoluteValue.padic p ((3 : ℕ) : ℚ) /
        Rat.AbsoluteValue.padic p ((5 : ℕ) : ℚ) := by
  have hsplit : (6 / 5 : ℚ) = ((2 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by norm_num
  rw [hsplit, map_div₀, map_mul]

/-- For every prime `p`, the spectral norm equips `AlgebraicClosure ℚ_[p]` with a
`NontriviallyNormedField` and `NormedAlgebra ℚ_[p]` structure satisfying
`IsKrasner ℚ_[p] (AlgebraicClosure ℚ_[p])`. -/
theorem padic_algebraicClosure_isKrasner (p : ℕ) [Fact p.Prime] :
    ∃ (_ : NontriviallyNormedField (AlgebraicClosure ℚ_[p]))
      (_ : NormedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p])),
      IsKrasner ℚ_[p] (AlgebraicClosure ℚ_[p]) := by
  let : NontriviallyNormedField (AlgebraicClosure ℚ_[p]) :=
    spectralNorm.nontriviallyNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  let : NormedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
    spectralNorm.normedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p])
  exact ⟨inferInstance, inferInstance, IsKrasner.of_completeSpace ℚ_[p] (AlgebraicClosure ℚ_[p])⟩

-- Concrete Ostrowski and product-formula check on `ℚ` at `6 / 5`.
example :
    Rat.AbsoluteValue.real (6 / 5 : ℚ) = 6 / 5 ∧
    @Rat.AbsoluteValue.padic 2 ⟨Nat.prime_two⟩ (6 / 5 : ℚ) = 1 / 2 ∧
    @Rat.AbsoluteValue.padic 3 ⟨Nat.prime_three⟩ (6 / 5 : ℚ) = 1 / 3 ∧
    @Rat.AbsoluteValue.padic 5 ⟨Nat.prime_five⟩ (6 / 5 : ℚ) = 5 ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 5 →
      Rat.AbsoluteValue.padic p (6 / 5 : ℚ) = 1) ∧
    Rat.AbsoluteValue.real (6 / 5 : ℚ) *
      @Rat.AbsoluteValue.padic 2 ⟨Nat.prime_two⟩ (6 / 5 : ℚ) *
      @Rat.AbsoluteValue.padic 3 ⟨Nat.prime_three⟩ (6 / 5 : ℚ) *
      @Rat.AbsoluteValue.padic 5 ⟨Nat.prime_five⟩ (6 / 5 : ℚ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hreal : Rat.AbsoluteValue.real (6 / 5 : ℚ) = 6 / 5 := by
    rw [Rat.AbsoluteValue.real_eq_abs]; norm_num
  have h2 : @Rat.AbsoluteValue.padic 2 ⟨Nat.prime_two⟩ (6 / 5 : ℚ) = 1 / 2 := by
    rw [padic_six_fifths_eq 2, rat_padic_prime_self 2,
      rat_padic_prime_ne (p := 2) (q := 3) (by decide),
      rat_padic_prime_ne (p := 2) (q := 5) (by decide)]
    norm_num
  have h3 : @Rat.AbsoluteValue.padic 3 ⟨Nat.prime_three⟩ (6 / 5 : ℚ) = 1 / 3 := by
    rw [padic_six_fifths_eq 3, rat_padic_prime_ne (p := 3) (q := 2) (by decide),
      rat_padic_prime_self 3, rat_padic_prime_ne (p := 3) (q := 5) (by decide)]
    norm_num
  have h5 : @Rat.AbsoluteValue.padic 5 ⟨Nat.prime_five⟩ (6 / 5 : ℚ) = 5 := by
    rw [padic_six_fifths_eq 5, rat_padic_prime_ne (p := 5) (q := 2) (by decide),
      rat_padic_prime_ne (p := 5) (q := 3) (by decide), rat_padic_prime_self 5]
    norm_num
  have hother : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → p ≠ 5 →
      Rat.AbsoluteValue.padic p (6 / 5 : ℚ) = 1 := by
    intro p _ hp2 hp3 hp5
    rw [padic_six_fifths_eq p, rat_padic_prime_ne hp2, rat_padic_prime_ne hp3,
      rat_padic_prime_ne hp5]
    norm_num
  refine ⟨hreal, h2, h3, h5, hother, ?_⟩
  rw [hreal, h2, h3, h5]; norm_num

/-- Helper: every quadratic extension of a characteristic-zero field is Galois. -/
private lemma isGalois_of_isQuadraticExtension {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] : IsGalois K L := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one (K := K) (L := L)
  exact Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K L hσ

-- Unramified local-field non-vacuity check over `ℚ_[2]` via `TauCeti.UnramifiedQuadratic`.
example :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra ℚ_[2] L)
      (_ : ValuativeExtension ℚ_[2] L) (_ : FiniteDimensional ℚ_[2] L)
      (_ : IsGalois ℚ_[2] L),
      Module.finrank ℚ_[2] L = 2 ∧
      TauCeti.IsUnramified ℚ_[2] L ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[2] L 0 = ⊥ ∧
      TauCeti.differentExponent ℚ_[2] L = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGal : IsGalois ℚ_[2] TauCeti.UnramifiedQuadratic := isGalois_of_isQuadraticExtension
  have : Algebra.IsSeparable ℚ_[2] TauCeti.UnramifiedQuadratic := IsGalois.to_isSeparable
  refine ⟨TauCeti.UnramifiedQuadratic, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hGal,
    TauCeti.UnramifiedQuadratic.finrank_eq_two, inferInstance, ?_, ?_⟩
  · rw [TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero]
    exact TauCeti.IsUnramified.inertia_eq_bot
  · exact (TauCeti.differentExponent_eq_zero_iff ℚ_[2] TauCeti.UnramifiedQuadratic).mpr
      inferInstance

-- Tamely ramified local-field non-vacuity check over `ℚ_[3]` via `TauCeti.TriadicSqrtThree`.
example :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra ℚ_[3] L)
      (_ : ValuativeExtension ℚ_[3] L) (_ : FiniteDimensional ℚ_[3] L)
      (_ : IsGalois ℚ_[3] L),
      Module.finrank ℚ_[3] L = 2 ∧
      TauCeti.IsTotallyRamified ℚ_[3] L ∧
      TauCeti.IsTamelyRamified ℚ_[3] L ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[3] L 0 = ⊤ ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[3] L 1 = ⊥ ∧
      TauCeti.ramificationIndex ℚ_[3] L = 2 ∧
      TauCeti.differentExponent ℚ_[3] L = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hGal : IsGalois ℚ_[3] TauCeti.TriadicSqrtThree := isGalois_of_isQuadraticExtension
  refine ⟨TauCeti.TriadicSqrtThree, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hGal,
    TauCeti.TriadicSqrtThree.finrank_eq_two,
    TauCeti.TriadicSqrtThree.isTotallyRamified,
    TauCeti.TriadicSqrtThree.isTamelyRamified, ?_, ?_,
    TauCeti.TriadicSqrtThree.ramificationIndex_eq_two,
    TauCeti.TriadicSqrtThree.differentExponent_eq_one⟩
  · simp [TauCeti.TriadicSqrtThree.lowerRamificationGroup_eq 0]
  · simp [TauCeti.TriadicSqrtThree.lowerRamificationGroup_eq 1]

-- Wildly ramified local-field non-vacuity check over `ℚ_[2]` via `TauCeti.DyadicSqrtTwo`.
example :
    ∃ (L : Type) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra ℚ_[2] L)
      (_ : ValuativeExtension ℚ_[2] L) (_ : FiniteDimensional ℚ_[2] L)
      (_ : IsGalois ℚ_[2] L),
      Module.finrank ℚ_[2] L = 2 ∧
      TauCeti.IsTotallyRamified ℚ_[2] L ∧
      TauCeti.IsWildlyRamified ℚ_[2] L ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[2] L 0 = ⊤ ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[2] L 1 = ⊤ ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[2] L 2 = ⊤ ∧
      TauCeti.LocalFieldsRamification.lowerRamificationGroup ℚ_[2] L 3 = ⊥ ∧
      TauCeti.ramificationIndex ℚ_[2] L = 2 ∧
      TauCeti.differentExponent ℚ_[2] L = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hGal : IsGalois ℚ_[2] TauCeti.DyadicSqrtTwo := isGalois_of_isQuadraticExtension
  have : Algebra.IsSeparable ℚ_[2] TauCeti.DyadicSqrtTwo := IsGalois.to_isSeparable
  refine ⟨TauCeti.DyadicSqrtTwo, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hGal,
    TauCeti.DyadicSqrtTwo.finrank_eq_two,
    TauCeti.DyadicSqrtTwo.isTotallyRamified, ?_, ?_, ?_, ?_, ?_,
    TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two,
    TauCeti.DyadicSqrtTwo.differentExponent_eq_three⟩
  · rw [← TauCeti.ramificationIndex_le_differentExponent_iff,
      TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two,
      TauCeti.DyadicSqrtTwo.differentExponent_eq_three]
    omega
  · simp [TauCeti.DyadicSqrtTwo.lowerRamificationGroup_eq 0]
  · simp [TauCeti.DyadicSqrtTwo.lowerRamificationGroup_eq 1]
  · simp [TauCeti.DyadicSqrtTwo.lowerRamificationGroup_eq 2]
  · simp [TauCeti.DyadicSqrtTwo.lowerRamificationGroup_eq 3]

end Witnesses

end PaperLib.FieldTheory.Valuation

end
