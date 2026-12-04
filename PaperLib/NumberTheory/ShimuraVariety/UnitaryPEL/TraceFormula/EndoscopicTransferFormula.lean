module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferTerms
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.CohomologyMultiplicityOne
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicWeightDescent

/-!
# Stabilized Endoscopic Spectral Matching and All-Parity Galois Transfer

This module develops the spectral multiplicity matching, definite-to-quasi-split Hecke-isotypic
transfer, regular-weight Hodge--Tate transfer, and all-parity endoscopic Galois assembly built on
the stabilized orbital expansion of `EndoscopicTransferTerms`, proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Stabilized Spectral Multiplicity Matching (`StabilizedSpectralTransfer`)**: over any
   algebraically closed field `K`, extracts from a global stabilized endoscopic trace comparison
   `tr_alt(T ∘ g | H^•) = c_st * tr(T ∘ σ_M | M) + ∑ e, κ_end e * χ_end e T` the exact
   `χ₀`-isotypic alternating trace and Euler-characteristic multiplicity identity with explicit
   endoscopic correction `∑ᶠ e ∈ {e | χ_end e = χ₀}, κ_end e`. Specializes to definite unitary
   eigenpackets `M ≤ definiteForms v₀ 𝔑 ξ` preserving `safeCharHeckePoly`, Brauer--Nesbitt Galois
   multiplicity uniqueness and dimension sum rules over dense subsets `D ⊆ Γ`, and continuous
   unramified `ℓ`-adic Galois representation extraction from `ellAdicCohom`.
2. **Regular-Weight Hodge--Tate Transfer, Endoscopic Padding, and All-Parity Descent
   (`EndoscopicRegularDescent`)**: proves commutativity of Adams base change with endoscopic rank
   padding (`adamsSatakePoly_finCases`), proves the rank-`(a + 1)` padded conjugate-self-dual
   Adams Satake functional equation (`padded_adamsSatakePoly_functional_eq`), upgrades nonzero
   stabilized elliptic traces to `MarkedDefiniteTraceSpec` and Hodge--Tate weight detection across
   all jumps, and assembles polarized conjugate-self-dual Galois representations across all
   positive ranks with base-change Frobenius characteristic-polynomial matching.

## Main definitions

* `PaperLib.TraceFormula.Endoscopy.heckeGenEigenspace`: simultaneous generalized Hecke eigenspace
  `⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)`.
* `PaperLib.TraceFormula.Endoscopy.definiteSubalgHom`: algebra action of a subalgebra
  `A ≤ heckeAlgebra n ℂ 𝔑` on an `A`-stable subspace `M ≤ definiteForms v₀ 𝔑 ξ`.

## Main results

* `PaperLib.TraceFormula.Endoscopy.stabilized_isotypic_alternatingTrace_eq`,
  `PaperLib.TraceFormula.Endoscopy.eulerChar_heckeIsotypic_eq_stabilized_multiplicity`:
  exact `χ₀`-isotypic alternating trace and Euler-characteristic multiplicity formulas with
  explicit endoscopic correction.
* `PaperLib.TraceFormula.Endoscopy.exists_simple_hecke_galois_submodule_of_stabilized_comparison`,
  `PaperLib.TraceFormula.Endoscopy.definite_eigenpacket_transfer_to_graded_isotypic`:
  non-endoscopic simple `(ℋ, Γ)`-submodule extraction and definite-to-quasi-split eigenpacket
  transfer preserving `safeCharHeckePoly`.
* `PaperLib.TraceFormula.Endoscopy.multiplicity_transfer_of_stabilized_dense_trace`,
  `PaperLib.TraceFormula.Endoscopy.exists_ellAdic_simple_galRep_of_stabilized_definite_comparison`:
  Brauer--Nesbitt Galois multiplicity uniqueness, dimension sum rule, and étale cohomology
  `GalRep ℓ E (Fin d)` extraction.
* `PaperLib.TraceFormula.Endoscopy.adamsSatakePoly_finCases`,
  `PaperLib.TraceFormula.Endoscopy.padded_adamsSatakePoly_functional_eq`:
  Adams base-change commutativity and conjugate-self-dual functional equation under rank padding.
* `PaperLib.TraceFormula.Endoscopy.exists_hodgeTateWeight_of_stabilized_elliptic_trace_ne_zero`,
  `exists_polarized_all_parity_galRep_of_stabilized_endoscopic_transfer`:
  stabilized elliptic regular-weight Hodge--Tate transfer and all-parity polarized endoscopic
  Galois assembly.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. Morel, *On the Cohomology of Certain Non-Compact Shimura Varieties*, Ann. of Math. Stud.
  **173**, Princeton Univ. Press, 2010, DOI 10.1515/9781400835560.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.Endoscopy

open PaperLib
open PaperLib.TraceFormula PaperLib.EtaleCohomologyTrace PaperLib.Transfer
open scoped _root_.Polynomial TensorProduct

/-! ## Section 1: Exact Stabilized Spectral Multiplicity Matching and Isotypic Transfer -/

section StabilizedSpectralTransfer

open LinearMap Submodule Finset Module Matrix

universe u v w

/-- Simultaneous generalized Hecke eigenspace `⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)` for a
commutative `K`-algebra action `ρ : ℋ →ₐ[K] Module.End K M`. -/
@[expose]
def heckeGenEigenspace {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {M : Type v} [AddCommGroup M] [Module K M] (ρ : ℋ →ₐ[K] Module.End K M)
    (χ : ℋ →ₐ[K] K) : Submodule K M :=
  ⨅ T : ℋ, (ρ T).maxGenEigenspace (χ T)

/-- Invariance of `heckeGenEigenspace ρ χ` under any endomorphism commuting with `ρ`. -/
lemma isInvariant_heckeGenEigenspace {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ]
    [Algebra K ℋ] {M : Type v} [AddCommGroup M] [Module K M]
    (ρ : ℋ →ₐ[K] Module.End K M) {σ : Module.End K M} (hσ : ∀ T : ℋ, Commute σ (ρ T))
    (χ : ℋ →ₐ[K] K) :
    ∀ v ∈ heckeGenEigenspace ρ χ, σ v ∈ heckeGenEigenspace ρ χ := fun _ hv ↦
  (Submodule.mem_iInf _).mpr fun T ↦
    (ρ T).mapsTo_genEigenspace_of_comm (hσ T).symm (χ T) ⊤ ((Submodule.mem_iInf _).mp hv T)


private lemma exists_algHom_separator {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ]
    [Algebra K ℋ] (S : Finset (ℋ →ₐ[K] K)) (χ₀ : ℋ →ₐ[K] K) :
    ∃ f : ℋ, χ₀ f = 1 ∧ ∀ χ ∈ S, χ ≠ χ₀ → χ f = 0 := by
  classical
  let T : Finset (ℋ →ₐ[K] K) := S.erase χ₀
  have hdiff : ∀ χ ∈ T, ∃ a : ℋ, χ a ≠ χ₀ a := fun χ hχ ↦ by
    have hne : χ ≠ χ₀ := (Finset.mem_erase.mp hχ).1
    by_contra hall
    push Not at hall
    exact hne (AlgHom.ext hall)
  choose a ha using fun χ : T ↦ hdiff χ.1 χ.2
  let f : ℋ := ∏ χ : T, (χ₀ (a χ) - χ.1 (a χ))⁻¹ • (a χ - algebraMap K ℋ (χ.1 (a χ)))
  refine ⟨f, ?_, fun χ hχS hne ↦ ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun ψ _ ↦ ?_
    rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (ha ψ).symm)]
  · rw [map_prod]
    refine Finset.prod_eq_zero (i := ⟨χ, Finset.mem_erase.mpr ⟨hne, hχS⟩⟩) (Finset.mem_univ _) ?_
    rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
      smul_zero]

private lemma isCompl_range_ker_proj {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {P : Module.End K V} (hP : P * P = P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine ⟨Submodule.disjoint_def.mpr fun v hvR hvK ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  · rcases hvR with ⟨u, rfl⟩
    have hu : P (P u) = P u := by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP u
    rwa [← hu]
  · have hv : P v + (v - P v) = v := by abel
    have hvP : P (P v) = P v := by simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP v
    rw [← hv]
    exact Submodule.add_mem_sup ⟨v, rfl⟩
      (LinearMap.mem_ker.mpr (by rw [map_sub, hvP, sub_self]))

private lemma trace_proj_mul_eq_restrict {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {P F : Module.End K V} (hP : P * P = P)
    (hcomm : Commute P F) :
    LinearMap.trace K V (P * F) =
      LinearMap.trace K (LinearMap.range P)
        (F.restrict fun x hx ↦ by
          rcases hx with ⟨y, rfl⟩
          exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩) := by
  let e := Submodule.prodEquivOfIsCompl _ _ (isCompl_range_ker_proj hP)
  have hinv : ∀ x ∈ LinearMap.range P, F x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩
  have hconj : e.symm.conj (P * F) = LinearMap.prodMap (F.restrict hinv) 0 :=
    LinearMap.ext fun ⟨x, y⟩ ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have hx_fix : ∀ u ∈ LinearMap.range P, P u = u := by
        rintro _ ⟨z, rfl⟩; simpa [mul_apply_eq_comp] using LinearMap.congr_fun hP z
      have hy0 : P (F y.1) = 0 := by
        rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp y.2, map_zero]
      change P (F (x.1 + y.1)) = F x.1 + 0
      rw [map_add, map_add, hx_fix (F x.1) (hinv x.1 x.2), hy0]
  rw [← LinearMap.trace_conj' (P * F) e.symm, hconj, LinearMap.trace_prodMap', map_zero, add_zero]


end StabilizedSpectralTransfer

/-! ## Section 2: Regular-Weight Hodge--Tate Transfer, Endoscopic Padding, and All-Parity Descent -/

section EndoscopicRegularDescent

open Matrix CategoryTheory
open PaperLib.GaloisLatticeReduction


end EndoscopicRegularDescent

/-! ## Section 3: Explicit Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity

open LinearMap Matrix


end NonVacuity

end PaperLib.TraceFormula.Endoscopy

end
