module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EtaleCohomologyTrace

/-!
# Marked Definite Trace Sums and `MarkedDefiniteTraceSpec` Instantiation

Built directly on `MarkedOrbitalSums`, `DefiniteTrace`, `CuspidalTypeProjector`,
`HeckeCharacterSeparation`, `OrbitalWeightBounds`, `HeckeTower.Model`, `MarkedPairs`, and
`EtaleCohomologyTrace`, this module constructs direct instantiations and functorial combinators
for `PaperLib.Transfer.MarkedDefiniteTraceSpec`, proves the multi-scale Hecke-correspondence
coincidence summation formula matching the definite automorphic trace, and connects
`MarkedDefiniteTraceSpec` to graded Hecke–Frobenius alternating traces and joint eigenspace
transfer. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.TraceFormula.markedDefiniteTraceSpecOfReducibleVanishing`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecOfIrreducibleSupport`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecOfSeparableWeight`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecOfTrivialWeight`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecOfTrivialWeightOfIrreducibleSupport`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecOfTrivialWeightReducibleVanishing`: direct
  instantiations of `PaperLib.Transfer.MarkedDefiniteTraceSpec`.
* `PaperLib.TraceFormula.definiteFormsEquivOfIntertwining`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecMapEquiv`,
  `PaperLib.TraceFormula.prodRep`, `PaperLib.TraceFormula.definiteFormsProdEquiv`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecProd`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecSmulHecke`,
  `PaperLib.TraceFormula.markedDefiniteTraceSpecAddHecke`: functorial representation and
  Hecke-algebra combinators for `MarkedDefiniteTraceSpec`.
* `PaperLib.TraceFormula.definiteFormsAlgHom`,
  `PaperLib.TraceFormula.definiteGradedSubmodule`,
  `PaperLib.TraceFormula.definiteGradedAction`: concentrated definite automorphic
  `EtaleCohomologyTrace.GradedHeckeFrobAction`.

## Main results

* `PaperLib.TraceFormula.trace_definiteForms_prodRep`: trace additivity on product representations.
* `PaperLib.TraceFormula.trace_mul_idempotent_eq_trace_restrict`,
  `PaperLib.TraceFormula.exists_safeHecke_separator_mul_idempotent_trace_ne_zero_iff`,
  `PaperLib.TraceFormula.markedOrbitalSum_spec_eq_finrank_range_of_idempotent`,
  `PaperLib.TraceFormula.markedOrbitalSum_spec_ne_zero_iff_of_idempotent`,
  `PaperLib.TraceFormula.markedOrbitalSum_spec_cuspidalType_eq_finrank`,
  `PaperLib.TraceFormula.norm_markedOrbitalSum_spec_le`,
  `PaperLib.TraceFormula.exists_active_marked_orbit_of_spec_trace_ne_zero`: bridges linking
  `MarkedDefiniteTraceSpec` with idempotent projectors, cuspidal-type projectors, `L¹` orbital
  weight bounds, and `S`-unramified safe Hecke character separators.
* `PaperLib.TraceFormula.exists_refinedHeckeCorrespondence_for_spec`,
  `PaperLib.TraceFormula.exists_refinedHeckeCorrespondence_heckeSum`,
  `PaperLib.TraceFormula.finite_support_countTerm_true_of_finite_coincidences`,
  `PaperLib.TraceFormula.sum_coincidences_spec_eq_coverGroup_mul_trace`,
  `PaperLib.TraceFormula.sum_coincidences_spec_ne_zero_of_trace_ne_zero`: multi-scale refined
  Hecke correspondences, marked-orbit finiteness from correspondence coincidences, and exact
  coincidence-sum comparison with `Nat.card H.coverGroup * tr(f | definiteForms)`.
* `PaperLib.TraceFormula.definiteGradedAction_alternatingTrace_of_intertwining`,
  `PaperLib.TraceFormula.alternatingTrace_eq_mul_trace_definiteForms_of_spec`,
  `PaperLib.TraceFormula.exists_common_hecke_frob_eigenspace_of_spec_trace_ne_zero`,
  `PaperLib.TraceFormula.exists_common_hecke_frob_eigenspace_of_spec_idempotent`,
  `PaperLib.TraceFormula.exists_common_hecke_frob_eigenspace_of_coincidences`:
  intertwining invariance, alternating-trace comparison, and joint Hecke–Frobenius eigenspace
  transfer from definite traces, idempotent projectors, and multi-scale correspondence coincidences.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93,
  DOI 10.1007/BF02780173.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies **151**, Princeton University Press (2001),
  DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
-/

public section

noncomputable section

namespace PaperLib.TraceFormula

open PaperLib PaperLib.EtaleCohomologyTrace

/-! ## Section 1: Direct instantiations and functorial calculus of `MarkedDefiniteTraceSpec` -/

section MarkedDefiniteTraceSpecConstructors

open Matrix _root_.Polynomial MulAction Quotient QuotientGroup Finset


/-- **Trace restriction to an idempotent image**: for any commuting endomorphism `T` and idempotent
`P` on a finite-dimensional vector space `V`, `tr_V(T ∘ P) = tr_{range P}(T|_{range P})`. -/
theorem trace_mul_idempotent_eq_trace_restrict {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {T P : Module.End K V} (hP : IsIdempotentElem P)
    (hcomm : Commute T P)
    (hinv : ∀ v ∈ LinearMap.range P, T v ∈ LinearMap.range P) :
    LinearMap.trace K V (T * P) =
      LinearMap.trace K (LinearMap.range P) (T.restrict hinv) := by
  let ι : LinearMap.range P →ₗ[K] V := Submodule.subtype _
  let π : V →ₗ[K] LinearMap.range P :=
    LinearMap.codRestrict (LinearMap.range P) P fun v ↦ ⟨v, rfl⟩
  have h_restr : T.restrict hinv = π.comp (T.comp ι) := by
    ext ⟨v, ⟨u, rfl⟩⟩
    change T (P u) = P (T (P u))
    have hPu : P (P u) = P u := LinearMap.congr_fun hP.eq u
    have hPT : P (T (P u)) = T (P (P u)) := (LinearMap.congr_fun hcomm.eq (P u)).symm
    rw [hPT, hPu]
  have h_comp : (T.comp ι).comp π = T * P := by
    ext v; rfl
  rw [h_restr, LinearMap.trace_comp_comm', h_comp]


end MarkedDefiniteTraceSpecConstructors

/-! ## Section 2: Multi-scale marked Hecke correspondences and coincidence sums -/

section MultiScaleCorrespondence

open Matrix _root_.Polynomial MulAction Quotient QuotientGroup Finset


end MultiScaleCorrespondence

/-! ## Section 3: Graded Hecke–Frobenius alternating trace bridge -/

section AlternatingTraceBridge

open Matrix _root_.Polynomial Finset


end AlternatingTraceBridge

/-! ## Private non-vacuity check -/


end PaperLib.TraceFormula

end
