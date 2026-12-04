/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.FellUnitaryDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.MatrixCoeffContainment
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Integrated $L^1$-Representations, Compact Discreteness, and the Abelian Unitary Dual

This module connects the Fell topology on the unitary dual $\widehat{G}$ with integrated
$L^1$-representations, Schur orthogonality on compact groups, and Pontryagin duality for abelian
topological groups.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.integratedRep`: the integrated
  $L^1$-representation operator $\pi(f) \in \mathcal{B}(H)$ of a strongly continuous unitary
  representation $\pi$ for $f \in L^1(G, \mu)$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.repCStarSeminorm`: the $C^*$-seminorm
  $\|f\|_\pi := \|\pi(f)\|$ on $L^1(G, \mu)$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.charRep`: one-dimensional unitary
  representation $\rho_\chi$ attached to $\chi \in \mathrm{PontryaginDual}(G)$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.pontryaginToUnitaryDual`: canonical map
  sending a continuous character to its unitary equivalence class in $\widehat{G}$.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.abelianDualPontryaginHomeomorph`: canonical
  homeomorphism $\widehat{A} \simeq_t \mathrm{PontryaginDual}(A)$ for an abelian topological group.

## Main results

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.norm_integratedRep_le`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.inner_integratedRep_apply`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.IsUnitarilyEquivRep.repCStarSeminorm_eq`:
  contraction bound, matrix-element formula, and unitary-equivalence invariance for integrated
  representations and $C^*$-seminorms.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.repCStarSeminorm_le_of_weaklyContained`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.repCStarSeminorm_le_sSup_of_weaklyContainedSet`:
  monotonicity of $C^*$-seminorms under weak containment and hull-kernel domination.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.discreteTopology_unitaryDual_of_compactSpace`
  and `integral_diagMatrixCoeff_mul_conj_eq_zero_of_not_equiv` (in the same namespace):
  Schur orthogonality of diagonal matrix coefficients and discreteness of $\widehat{G}$ for
  compact Hausdorff groups.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.pontryaginToUnitaryDual_injective`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.pontryaginToUnitaryDual_surjective`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.fellTopology_abelianDual_pontryaginHomeomorph`:
  bijectivity of the character representation map and the Fell--Pontryagin homeomorphism for
  abelian topological groups.

## References

* J. M. G. Fell, *The dual spaces of C\*-algebras*, Trans. Amer. Math. Soc. **94** (1960),
  365–403.
* J. M. G. Fell, *Weak containment and induced representations of groups*, Canad. J. Math. **14**
  (1962), 237–268.
* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, 2008, Appendix F.
* J. Dixmier, *C\*-Algebras*, North-Holland, 1977, Chapter 18.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016,
  Chapters 4 and 7.

## Tags

unitary dual, Fell topology, integrated representation, C*-seminorm, Schur orthogonality,
Pontryagin dual
-/

public section

universe u

open Filter MeasureTheory Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped ComplexOrder InnerProductSpace Pointwise

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

/-! ### Integrated $L^1$-representation and hull-kernel $C^*$-seminorm -/

section IntegratedRepresentation

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (F : ι → α → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x : α ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    exact h1 ▸ (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun a : α ↦ ∑ i ∈ s, F i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x : α ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    exact h1 ▸ (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (F : ι → α → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ a : α, (∑ i ∈ s, F i a) ∂μ = ∑ i ∈ s, ∫ a : α, F i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x : α ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma aestronglyMeasurable_compactSupport_continuous_smul
    {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) {π : ContRepresentation ℂ G H} (hc : IsStronglyContinuousRep π)
    (f₀ : CompactlySupportedContinuousMap G ℂ) (ξ : H) :
    AEStronglyMeasurable (fun g : G ↦ f₀ g • π g ξ) μ := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let F : G → H := fun g ↦ f₀ g • π g ξ
  have hF_cont : Continuous F := f₀.continuous.smul ((isStronglyContinuousRep_iff π).mp hc ξ)
  have hrange : Set.range F ⊆ insert (0 : H) (F '' tsupport (f₀ : G → ℂ)) := by
    rintro _ ⟨g, rfl⟩
    by_cases hg : g ∈ tsupport (f₀ : G → ℂ)
    · exact Or.inr ⟨g, hg, rfl⟩
    · left; simp only [F, image_eq_zero_of_notMem_tsupport hg, zero_smul]
  have hsep : TopologicalSpace.IsSeparable (Set.range F) :=
    ((f₀.hasCompactSupport.image hF_cont).insert 0).isSeparable.mono hrange
  exact (stronglyMeasurable_iff_measurable_separable.mpr
    ⟨hF_cont.measurable, hsep⟩).aestronglyMeasurable

private lemma integrable_cc_smul_orbit
    {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (f₀ : CompactlySupportedContinuousMap G ℂ) (ξ : H) :
    Integrable (fun g : G ↦ f₀ g • π g ξ) μ := by
  have hf₀_int : Integrable (fun g : G ↦ f₀ g) μ :=
    f₀.continuous.integrable_of_hasCompactSupport f₀.hasCompactSupport
  refine (hf₀_int.norm.mul_const ‖ξ‖).mono'
    (aestronglyMeasurable_compactSupport_continuous_smul μ hc f₀ ξ)
    (Eventually.of_forall fun g ↦ ?_)
  rw [norm_smul, hπ.norm_map]

private lemma integrable_conj_mul_shift
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f₀ : CompactlySupportedContinuousMap G ℂ) {ψ : G → ℂ} (hψ_cont : Continuous ψ) (h : G) :
    Integrable (fun g : G ↦ starRingEnd ℂ (f₀ g) * ψ (h⁻¹ * g)) μ :=
  ((Complex.continuous_conj.comp f₀.continuous).mul
    (hψ_cont.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (f₀.hasCompactSupport.mono fun g hg ↦ by
      by_contra h0; rw [Function.mem_support, not_not] at h0; exact hg (by simp [h0]))

private lemma integrable_kernel_inner
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f₀ : CompactlySupportedContinuousMap G ℂ) {ψ : G → ℂ} (hψ_cont : Continuous ψ) (h : G) :
    Integrable (fun g : G ↦ starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g)) μ := by
  have heq : (fun g : G ↦ starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g)) =
      fun g : G ↦ f₀ h * (starRingEnd ℂ (f₀ g) * ψ (h⁻¹ * g)) := by ext g; ring
  exact heq ▸ (integrable_conj_mul_shift μ f₀ hψ_cont h).const_mul (f₀ h)

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

private lemma aestronglyMeasurable_lp_smul_orbit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {π : ContRepresentation ℂ G H} (hc : IsStronglyContinuousRep π)
    (f : Lp ℂ 1 μ) (ξ : H) :
    AEStronglyMeasurable (fun g : G ↦ f g • π g ξ) μ := by
  have hdense := CompactlySupportedContinuousMap.denseRange_toLp (X := G) (E := ℂ) (p := 1)
    ENNReal.one_ne_top μ ℂ
  have hmem : f ∈ closure (Set.range (CompactlySupportedContinuousMap.toLp 1 μ ℂ)) := hdense f
  rw [Metric.mem_closure_range_iff] at hmem
  choose fseq hfseq using fun n : ℕ ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ CompactlySupportedContinuousMap.toLp 1 μ ℂ (fseq n))
      atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    exact (hfseq n).trans_le
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
  have hmeas_tend : TendstoInMeasure μ
      (fun n : ℕ ↦ (CompactlySupportedContinuousMap.toLp 1 μ ℂ (fseq n) : G → ℂ)) atTop f :=
    tendstoInMeasure_of_tendsto_Lp htend
  obtain ⟨φ, _, hφ_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ g ∂μ, ∀ k : ℕ,
      (CompactlySupportedContinuousMap.toLp 1 μ ℂ (fseq (φ k))) g = fseq (φ k) g :=
    ae_all_iff.mpr fun k ↦ CompactlySupportedContinuousMap.coeFn_toLp ℂ (fseq (φ k))
  have hae_lim : ∀ᵐ g ∂μ, Tendsto (fun k : ℕ ↦ fseq (φ k) g • π g ξ) atTop (𝓝 (f g • π g ξ)) := by
    filter_upwards [hφ_ae, hcoe_all] with g hg hcoe
    have hg' : Tendsto (fun k : ℕ ↦ fseq (φ k) g) atTop (𝓝 (f g)) := by simpa [hcoe] using hg
    exact hg'.smul_const (π g ξ)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ aestronglyMeasurable_compactSupport_continuous_smul μ hc (fseq (φ k)) ξ) hae_lim

private lemma integrable_lp_smul_orbit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (f : Lp ℂ 1 μ) (ξ : H) :
    Integrable (fun g : G ↦ f g • π g ξ) μ := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖ξ‖).mono'
    (aestronglyMeasurable_lp_smul_orbit μ hc f ξ) (Eventually.of_forall fun g ↦ ?_)
  rw [norm_smul, hπ.norm_map]

section IntegratedRepAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
  (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)

/-- The integrated $L^1$-representation operator $\pi(f) \in \mathcal{B}(H)$ of a strongly
continuous unitary representation $\pi$ on a Hilbert space $H$, acting by
$\pi(f)\xi = \int_G f(g)\,\pi(g)\xi\,d\mu(g)$. -/
noncomputable def integratedRep (f : Lp ℂ 1 μ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∫ g : G, f g • π g ξ ∂μ
      map_add' := fun ξ η ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrable_lp_smul_orbit μ hπ hc f ξ)
          (integrable_lp_smul_orbit μ hπ hc f η)
      map_smul' := fun c ξ ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm (f _) c]
        exact integral_smul c (fun g : G ↦ f g • π g ξ) }
    ‖f‖
    (fun ξ ↦ by
      calc ‖∫ g : G, f g • π g ξ ∂μ‖
          ≤ ∫ g : G, ‖f g • π g ξ‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ g : G, ‖f g‖ * ‖ξ‖ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
          dsimp only; rw [norm_smul, hπ.norm_map]
        _ = (∫ g : G, ‖f g‖ ∂μ) * ‖ξ‖ := integral_mul_const _ _
        _ = ‖f‖ * ‖ξ‖ := by rw [L1.norm_eq_integral_norm])

/-- Pointwise evaluation formula for `integratedRep`. -/
@[simp, grind =]
theorem integratedRep_apply (f : Lp ℂ 1 μ) (ξ : H) :
    integratedRep μ π hπ hc f ξ = ∫ g : G, f g • π g ξ ∂μ := by rfl

/-- Contraction bound $\|\pi(f)\| \le \|f\|_1$ for the integrated representation. -/
theorem norm_integratedRep_le (f : Lp ℂ 1 μ) : ‖integratedRep μ π hπ hc f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Subtraction linearity of the integrated representation in $L^1(G, \mu)$. -/
theorem integratedRep_sub (f₁ f₂ : Lp ℂ 1 μ) :
    integratedRep μ π hπ hc (f₁ - f₂) =
      integratedRep μ π hπ hc f₁ - integratedRep μ π hπ hc f₂ := by
  ext ξ
  simp only [integratedRep_apply, sub_apply]
  have hsub : (fun g : G ↦ (f₁ - f₂) g • π g ξ) =ᵐ[μ]
      fun g : G ↦ f₁ g • π g ξ - f₂ g • π g ξ := by
    filter_upwards [Lp.coeFn_sub f₁ f₂] with g hg
    rw [hg, Pi.sub_apply, sub_smul]
  rw [integral_congr_ae hsub, integral_sub (integrable_lp_smul_orbit μ hπ hc f₁ ξ)
    (integrable_lp_smul_orbit μ hπ hc f₂ ξ)]

/-- Matrix element formula for the integrated representation (note Mathlib's inner product is
conjugate-linear in the first slot). -/
theorem inner_integratedRep_apply [CompleteSpace H] (f : Lp ℂ 1 μ) (ξ η : H) :
    ⟪integratedRep μ π hπ hc f ξ, η⟫_ℂ =
      ∫ g : G, starRingEnd ℂ (f g) * polarizedMatrixCoeff π ξ η g ∂μ := by
  rw [integratedRep_apply, ← integral_inner_left (integrable_lp_smul_orbit μ hπ hc f ξ) η]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only; rw [inner_smul_left, polarizedMatrixCoeff_apply]

/-- The $C^*$-seminorm $\|f\|_\pi := \|\pi(f)\|$ on $L^1(G, \mu)$ induced by a strongly continuous
unitary representation $\pi$. -/
noncomputable def repCStarSeminorm (f : Lp ℂ 1 μ) : ℝ := ‖integratedRep μ π hπ hc f‖

/-- Definitional unfolding of `repCStarSeminorm`. -/
lemma repCStarSeminorm_def (f : Lp ℂ 1 μ) :
    repCStarSeminorm μ π hπ hc f = ‖integratedRep μ π hπ hc f‖ := by rfl

/-- The representation $C^*$-seminorm is nonnegative. -/
theorem repCStarSeminorm_nonneg (f : Lp ℂ 1 μ) : 0 ≤ repCStarSeminorm μ π hπ hc f :=
  norm_nonneg _

/-- The representation $C^*$-seminorm is bounded above by the $L^1$-norm. -/
theorem repCStarSeminorm_le_norm (f : Lp ℂ 1 μ) : repCStarSeminorm μ π hπ hc f ≤ ‖f‖ :=
  norm_integratedRep_le μ π hπ hc f

/-- Uniform $1$-Lipschitz continuity of the representation $C^*$-seminorm on $L^1(G, \mu)$. -/
theorem abs_repCStarSeminorm_sub_le (f₁ f₂ : Lp ℂ 1 μ) :
    |repCStarSeminorm μ π hπ hc f₁ - repCStarSeminorm μ π hπ hc f₂| ≤ ‖f₁ - f₂‖ := by
  rw [repCStarSeminorm_def, repCStarSeminorm_def]
  calc |‖integratedRep μ π hπ hc f₁‖ - ‖integratedRep μ π hπ hc f₂‖|
      ≤ ‖integratedRep μ π hπ hc f₁ - integratedRep μ π hπ hc f₂‖ := abs_norm_sub_norm_le _ _
    _ = ‖integratedRep μ π hπ hc (f₁ - f₂)‖ := by rw [← integratedRep_sub]
    _ ≤ ‖f₁ - f₂‖ := norm_integratedRep_le μ π hπ hc (f₁ - f₂)

end IntegratedRepAPI

/-- Unitarily equivalent representations induce the same $C^*$-seminorm on $L^1(G, \mu)$. -/
theorem IsUnitarilyEquivRep.repCStarSeminorm_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (heq : IsUnitarilyEquivRep π₁ π₂)
    (hπ₁ : π₁.IsUnitary) (hc₁ : IsStronglyContinuousRep π₁)
    (hπ₂ : π₂.IsUnitary) (hc₂ : IsStronglyContinuousRep π₂)
    (f : Lp ℂ 1 μ) :
    repCStarSeminorm μ π₁ hπ₁ hc₁ f = repCStarSeminorm μ π₂ hπ₂ hc₂ f := by
  obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff π₁ π₂).mp heq
  have hinter : ∀ ξ : H₁,
      U (integratedRep μ π₁ hπ₁ hc₁ f ξ) = integratedRep μ π₂ hπ₂ hc₂ f (U ξ) := fun ξ ↦ by
    rw [integratedRep_apply, integratedRep_apply]
    have hcomp := (U.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm
      (integrable_lp_smul_orbit μ hπ₁ hc₁ f ξ)
    change (U.toContinuousLinearEquiv.toContinuousLinearMap) (∫ g : G, f g • π₁ g ξ ∂μ) = _
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change U (f g • π₁ g ξ) = f g • π₂ g (U ξ)
    rw [map_smul, hU g ξ]
  rw [repCStarSeminorm_def, repCStarSeminorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    rw [← U.norm_map, hinter ξ]
    calc ‖integratedRep μ π₂ hπ₂ hc₂ f (U ξ)‖
        ≤ ‖integratedRep μ π₂ hπ₂ hc₂ f‖ * ‖U ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖integratedRep μ π₂ hπ₂ hc₂ f‖ * ‖ξ‖ := by rw [U.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
    have h1 := hinter (U.symm η)
    rw [U.apply_symm_apply] at h1
    rw [← h1, U.norm_map]
    calc ‖integratedRep μ π₁ hπ₁ hc₁ f (U.symm η)‖
        ≤ ‖integratedRep μ π₁ hπ₁ hc₁ f‖ * ‖U.symm η‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖integratedRep μ π₁ hπ₁ hc₁ f‖ * ‖η‖ := by rw [U.symm.norm_map]

private lemma integratedRep_toLp_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (f₀ : CompactlySupportedContinuousMap G ℂ) (ξ : H) :
    integratedRep μ π hπ hc (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) ξ =
      ∫ g : G, f₀ g • π g ξ ∂μ := by
  rw [integratedRep_apply]
  refine integral_congr_ae ?_
  filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp ℂ f₀] with g hg
  rw [hg]

private lemma norm_integratedRep_toLp_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (f₀ : CompactlySupportedContinuousMap G ℂ) (ξ : H) :
    ((‖integratedRep μ π hπ hc (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ h : G, ∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff π ξ (h⁻¹ * g) ∂μ ∂μ := by
  have hint := integrable_cc_smul_orbit μ hπ hc f₀ ξ
  let w : H := integratedRep μ π hπ hc (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) ξ
  have hsq : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [hsq]
  dsimp only [w]
  rw [integratedRep_toLp_apply, ← integral_inner hint]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [inner_smul_right, ← integral_inner_left hint, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [inner_smul_left, diagMatrixCoeff_apply]
  have hunit : ⟪π g ξ, π h ξ⟫_ℂ = ⟪π (h⁻¹ * g) ξ, ξ⟫_ℂ := by
    have hmul : π g ξ = π h (π (h⁻¹ * g) ξ) := by
      change π g ξ = (π h * π (h⁻¹ * g)) ξ
      rw [← map_mul, mul_inv_cancel_left]
    rw [hmul, hπ.inner_map_map]
  rw [hunit]; ring

omit [LocallyCompactSpace G] [T2Space G] in
private lemma integrable_kernel_outer [IsTopologicalGroup G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f₀ : CompactlySupportedContinuousMap G ℂ) {ψ : G → ℂ} (hψ_cont : Continuous ψ) :
    Integrable (fun h : G ↦ ∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g) ∂μ) μ := by
  have hf₀_int : Integrable (fun g : G ↦ f₀ g) μ :=
    f₀.continuous.integrable_of_hasCompactSupport f₀.hasCompactSupport
  let J : G → ℂ := fun h ↦ ∫ g : G, starRingEnd ℂ (f₀ g) * ψ (h⁻¹ * g) ∂μ
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun h₀ ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      let I : ℝ := ∫ g : G, ‖f₀ g‖ ∂μ
      have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
      let δ : ℝ := ε / (I + 1)
      have hδ : 0 < δ := by positivity
      have hpair : Continuous (fun p : G × G ↦ ψ (p.1⁻¹ * p.2) - ψ (h₀⁻¹ * p.2)) :=
        (hψ_cont.comp (continuous_fst.inv.mul continuous_snd)).sub
          (hψ_cont.comp (continuous_const.mul continuous_snd))
      have hev : ∀ᶠ h in 𝓝 h₀, ∀ g ∈ tsupport (f₀ : G → ℂ), ‖ψ (h⁻¹ * g) - ψ (h₀⁻¹ * g)‖ < δ :=
        f₀.hasCompactSupport.eventually_forall_of_forall_eventually fun g _ ↦ by
          filter_upwards [Metric.tendsto_nhds.mp (hpair.continuousAt (x := (h₀, g))).tendsto δ hδ]
            with p hp; simpa [dist_eq_norm] using hp
      filter_upwards [hev] with h hh
      rw [dist_eq_norm]; dsimp only [J]
      rw [← integral_sub (integrable_conj_mul_shift μ f₀ hψ_cont h)
        (integrable_conj_mul_shift μ f₀ hψ_cont h₀)]
      calc ‖∫ g : G, (starRingEnd ℂ (f₀ g) * ψ (h⁻¹ * g) -
            starRingEnd ℂ (f₀ g) * ψ (h₀⁻¹ * g)) ∂μ‖
          ≤ ∫ g : G, ‖starRingEnd ℂ (f₀ g) * ψ (h⁻¹ * g) -
            starRingEnd ℂ (f₀ g) * ψ (h₀⁻¹ * g)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ g : G, δ * ‖f₀ g‖ ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hf₀_int.norm.const_mul δ) (Eventually.of_forall fun g ↦ by
                dsimp only
                by_cases hg : g ∈ tsupport (f₀ : G → ℂ)
                · rw [← mul_sub, norm_mul, RCLike.norm_conj, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hh g hg).le (norm_nonneg _)
                · simp [image_eq_zero_of_notMem_tsupport hg])
        _ = δ * I := integral_const_mul _ _
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  have heq : (fun h : G ↦ ∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g) ∂μ) =
      fun h : G ↦ f₀ h * J h := by
    ext h; dsimp only [J]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun g ↦ by dsimp only; ring)
  rw [heq]
  exact (f₀.continuous.mul hJ_cont).integrable_of_hasCompactSupport
    (f₀.hasCompactSupport.mono fun h hh ↦ by
      by_contra h0; rw [Function.mem_support, not_not] at h0; exact hh (by simp [h0]))

private lemma norm_sq_sub_doubleIntegral_le [IsTopologicalGroup G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (f₀ : CompactlySupportedContinuousMap G ℂ) (ξ : H) {ψ : G → ℂ} (hψ_cont : Continuous ψ)
    {δ : ℝ} (happrox : ∀ x ∈ (tsupport (f₀ : G → ℂ))⁻¹ * tsupport (f₀ : G → ℂ),
      ‖diagMatrixCoeff π ξ x - ψ x‖ ≤ δ) :
    ‖((‖integratedRep μ π hπ hc (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) ξ‖ ^ 2 : ℝ) : ℂ) -
      ∫ h : G, ∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g) ∂μ ∂μ‖ ≤
      δ * (∫ g : G, ‖f₀ g‖ ∂μ) ^ 2 := by
  have hf₀_int : Integrable (fun g : G ↦ f₀ g) μ :=
    f₀.continuous.integrable_of_hasCompactSupport f₀.hasCompactSupport
  have hφ_cont : Continuous (diagMatrixCoeff π ξ) := continuous_diagMatrixCoeff hc ξ
  rw [norm_integratedRep_toLp_sq μ π hπ hc f₀ ξ,
    ← integral_sub
      (integrable_kernel_outer μ f₀ hφ_cont)
      (integrable_kernel_outer μ f₀ hψ_cont)]
  calc ‖∫ h : G, ((∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff π ξ (h⁻¹ * g) ∂μ) -
        (∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g) ∂μ)) ∂μ‖
      ≤ ∫ h : G, ‖(∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff π ξ (h⁻¹ * g) ∂μ) -
        (∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g) ∂μ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ h : G, δ * (∫ g : G, ‖f₀ g‖ ∂μ) * ‖f₀ h‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hf₀_int.norm.const_mul _) (Eventually.of_forall fun h ↦ ?_)
        dsimp only
        rw [← integral_sub (integrable_kernel_inner μ f₀ hφ_cont h)
          (integrable_kernel_inner μ f₀ hψ_cont h)]
        calc ‖∫ g : G, (starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff π ξ (h⁻¹ * g) -
              starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g)) ∂μ‖
            ≤ ∫ g : G, ‖starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff π ξ (h⁻¹ * g) -
              starRingEnd ℂ (f₀ g) * f₀ h * ψ (h⁻¹ * g)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ g : G, δ * ‖f₀ g‖ * ‖f₀ h‖ ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((hf₀_int.norm.const_mul δ).mul_const _) (Eventually.of_forall fun g ↦ ?_)
              dsimp only
              by_cases hg : g ∈ tsupport (f₀ : G → ℂ)
              · by_cases hh : h ∈ tsupport (f₀ : G → ℂ)
                · have hmem : h⁻¹ * g ∈ (tsupport (f₀ : G → ℂ))⁻¹ * tsupport (f₀ : G → ℂ) :=
                    Set.mul_mem_mul (Set.inv_mem_inv.mpr hh) hg
                  rw [← mul_sub, norm_mul, norm_mul, RCLike.norm_conj]
                  calc ‖f₀ g‖ * ‖f₀ h‖ * ‖diagMatrixCoeff π ξ (h⁻¹ * g) - ψ (h⁻¹ * g)‖
                      ≤ ‖f₀ g‖ * ‖f₀ h‖ * δ := by gcongr; exact happrox _ hmem
                    _ = δ * ‖f₀ g‖ * ‖f₀ h‖ := by ring
                · simp [image_eq_zero_of_notMem_tsupport hh]
              · simp [image_eq_zero_of_notMem_tsupport hg]
          _ = δ * (∫ g : G, ‖f₀ g‖ ∂μ) * ‖f₀ h‖ := by rw [integral_mul_const, integral_const_mul]
    _ = δ * (∫ g : G, ‖f₀ g‖ ∂μ) ^ 2 := by rw [integral_const_mul]; ring

private lemma doubleIntegral_convexCombo_eq [IsTopologicalGroup G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (f₀ : CompactlySupportedContinuousMap G ℂ) {n : ℕ} (c : Fin n → ℝ)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ : ContRepresentation ℂ G H') (hσ : σ.IsUnitary) (hcσ : IsStronglyContinuousRep σ)
    (u : Fin n → H') :
    ∫ h : G, ∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h *
        (∑ i : Fin n, c i • diagMatrixCoeff σ (u i) (h⁻¹ * g)) ∂μ ∂μ =
      ∑ i : Fin n, (c i : ℂ) *
        ((‖integratedRep μ σ hσ hcσ
          (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) (u i)‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ∀ h : G,
      (∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h *
        (∑ i : Fin n, c i • diagMatrixCoeff σ (u i) (h⁻¹ * g)) ∂μ) =
      ∑ i : Fin n, (c i : ℂ) *
        (∫ g : G, starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff σ (u i) (h⁻¹ * g) ∂μ) := by
    intro h
    have hrew : (fun g : G ↦ starRingEnd ℂ (f₀ g) * f₀ h *
        (∑ i : Fin n, c i • diagMatrixCoeff σ (u i) (h⁻¹ * g))) =
        fun g : G ↦ ∑ i : Fin n, (c i : ℂ) *
          (starRingEnd ℂ (f₀ g) * f₀ h * diagMatrixCoeff σ (u i) (h⁻¹ * g)) := by
      ext g; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.real_smul]; ring
    rw [hrew, integral_finset_sum']
    · refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    · intro i _
      exact (integrable_kernel_inner μ f₀ (continuous_diagMatrixCoeff hcσ (u i)) h).const_mul _
  simp_rw [hinner]
  rw [integral_finset_sum']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, ← norm_integratedRep_toLp_sq μ σ hσ hcσ f₀ (u i)]
  · intro i _
    exact (integrable_kernel_outer μ f₀ (continuous_diagMatrixCoeff hcσ (u i))).const_mul _

/-- Weak containment $\pi \prec \sigma$ implies domination of the induced $C^*$-seminorms
$\|f\|_\pi \le \|f\|_\sigma$ for every $f \in L^1(G, \mu)$. -/
theorem repCStarSeminorm_le_of_weaklyContained [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hcπ : IsStronglyContinuousRep π)
    (hσ : σ.IsUnitary) (hcσ : IsStronglyContinuousRep σ)
    (hwc : WeaklyContained π σ) (f : Lp ℂ 1 μ) :
    repCStarSeminorm μ π hπ hcπ f ≤ repCStarSeminorm μ σ hσ hcσ f := by
  have hcc : ∀ f₀ : CompactlySupportedContinuousMap G ℂ,
      repCStarSeminorm μ π hπ hcπ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) ≤
      repCStarSeminorm μ σ hσ hcσ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) := by
    intro f₀
    let fL := CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀
    let K : Set G := (tsupport (f₀ : G → ℂ))⁻¹ * tsupport (f₀ : G → ℂ)
    have hK : IsCompact K := f₀.hasCompactSupport.inv.mul f₀.hasCompactSupport
    rw [repCStarSeminorm_def, repCStarSeminorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    let u : H₁ := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
    have hu : ‖u‖ = 1 := by
      change ‖((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξpos.le),
        inv_mul_cancel₀ hξpos.ne']
    have hunit_bd : ‖integratedRep μ π hπ hcπ fL u‖ ≤ ‖integratedRep μ σ hσ hcσ fL‖ := by
      have hsq : ‖integratedRep μ π hπ hcπ fL u‖ ^ 2 ≤ ‖integratedRep μ σ hσ hcσ fL‖ ^ 2 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let I : ℝ := ∫ g : G, ‖f₀ g‖ ∂μ
        let δ : ℝ := ε / (I ^ 2 + 1)
        obtain ⟨n, c, v, hc_nn, hc_sum, hv_norm, happrox⟩ :=
          (weaklyContained_iff_convexCombo hπ).mp hwc u hu K hK δ (by positivity)
        let ψ : G → ℂ := fun g ↦ ∑ i : Fin n, c i • diagMatrixCoeff σ (v i) g
        have hψ_cont : Continuous ψ :=
          continuous_finset_sum' _ _ fun i _ ↦
            (continuous_diagMatrixCoeff hcσ (v i)).const_smul (c i)
        have hdiff := norm_sq_sub_doubleIntegral_le μ π hπ hcπ f₀ u hψ_cont
          (fun x hx ↦ (happrox x hx).le)
        rw [doubleIntegral_convexCombo_eq μ f₀ c σ hσ hcσ v] at hdiff
        let R : ℝ := ∑ i : Fin n, c i * ‖integratedRep μ σ hσ hcσ fL (v i)‖ ^ 2
        have hR_eq : (∑ i : Fin n, (c i : ℂ) *
            ((‖integratedRep μ σ hσ hcσ fL (v i)‖ ^ 2 : ℝ) : ℂ)) = (R : ℂ) := by
          dsimp only [R]; push_cast; rfl
        rw [hR_eq, ← Complex.ofReal_sub, Complex.norm_real] at hdiff
        have hle : ‖integratedRep μ π hπ hcπ fL u‖ ^ 2 - R ≤ δ * I ^ 2 :=
          (le_abs_self _).trans hdiff
        have hRM : R ≤ ‖integratedRep μ σ hσ hcσ fL‖ ^ 2 := by
          calc R ≤ ∑ i : Fin n, c i * ‖integratedRep μ σ hσ hcσ fL‖ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  have h1 : ‖integratedRep μ σ hσ hcσ fL (v i)‖ ≤
                      ‖integratedRep μ σ hσ hcσ fL‖ := by
                    simpa [hv_norm i] using
                      ContinuousLinearMap.le_opNorm (integratedRep μ σ hσ hcσ fL) (v i)
                  exact mul_le_mul_of_nonneg_left
                    (by nlinarith [norm_nonneg (integratedRep μ σ hσ hcσ fL (v i))]) (hc_nn i)
            _ = (∑ i : Fin n, c i) * ‖integratedRep μ σ hσ hcσ fL‖ ^ 2 := by rw [Finset.sum_mul]
            _ = ‖integratedRep μ σ hσ hcσ fL‖ ^ 2 := by rw [hc_sum, one_mul]
        have hδI : δ * I ^ 2 ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < I ^ 2 + 1)]
          nlinarith [sq_nonneg I]
        linarith
      nlinarith [norm_nonneg (integratedRep μ π hπ hcπ fL u),
        norm_nonneg (integratedRep μ σ hσ hcσ fL)]
    have hξeq : ξ = (‖ξ‖ : ℂ) • u := by
      simp only [u, smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hξpos.ne', Complex.ofReal_one, one_smul]
    calc ‖integratedRep μ π hπ hcπ fL ξ‖
        = ‖(‖ξ‖ : ℂ) • integratedRep μ π hπ hcπ fL u‖ := by conv_lhs => rw [hξeq, map_smul]
      _ = ‖ξ‖ * ‖integratedRep μ π hπ hcπ fL u‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ)]
      _ ≤ ‖ξ‖ * ‖integratedRep μ σ hσ hcσ fL‖ := mul_le_mul_of_nonneg_left hunit_bd (norm_nonneg ξ)
      _ = ‖integratedRep μ σ hσ hcσ fL‖ * ‖ξ‖ := mul_comm _ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdense := CompactlySupportedContinuousMap.denseRange_toLp (X := G) (E := ℂ) (p := 1)
    ENNReal.one_ne_top μ ℂ
  obtain ⟨f₀, hf₀⟩ := Metric.mem_closure_range_iff.mp (hdense f) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hf₀
  have h1 := (abs_le.mp (abs_repCStarSeminorm_sub_le μ π hπ hcπ f
    (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀))).2
  have h2 := (abs_le.mp (abs_repCStarSeminorm_sub_le μ σ hσ hcσ
    (CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀) f)).2
  rw [norm_sub_rev] at h2
  linarith [hcc f₀]

/-- Hull-kernel $C^*$-seminorm comparison: if $\pi$ is weakly contained in a nonempty subset
$S \subseteq \widehat{G}$, then $\|f\|_\pi \le \sup_{y \in S} \|f\|_y$ for every
$f \in L^1(G, \mu)$. -/
theorem repCStarSeminorm_le_sSup_of_weaklyContainedSet [IsTopologicalGroup G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcπ : IsStronglyContinuousRep π)
    {S : Set (UnitaryDual G)} (hS : S.Nonempty) (hwc : WeaklyContainedSet π S)
    (f : Lp ℂ 1 μ) :
    repCStarSeminorm μ π hπ hcπ f ≤
      ⨆ y : S, repCStarSeminorm μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f := by
  have : Nonempty S := hS.to_subtype
  let σ := ContRepresentation.hilbertSum (H := fun y : S ↦ y.1.repSpace)
    (fun y : S ↦ y.1.rep) (fun y : S ↦ y.1.isUnitary)
  have hσ : σ.IsUnitary := ContRepresentation.isUnitary_hilbertSum _ _
  have hcσ : IsStronglyContinuousRep σ :=
    isStronglyContinuousRep_hilbertSum _ _ fun y ↦ y.1.isStronglyContinuous
  have hwc' : WeaklyContained π σ := (weaklyContainedSet_iff_hilbertSum π S).mp hwc
  refine (repCStarSeminorm_le_of_weaklyContained μ hπ hcπ hσ hcσ hwc' f).trans ?_
  let M : ℝ := ⨆ y : S, repCStarSeminorm μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f
  have hbdd : BddAbove (Set.range fun y : S ↦
      repCStarSeminorm μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f) :=
    ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact repCStarSeminorm_le_norm μ _ _ _ f⟩
  have hM_nn : 0 ≤ M :=
    (repCStarSeminorm_nonneg μ hS.some.rep hS.some.isUnitary hS.some.isStronglyContinuous f).trans
      (le_ciSup hbdd ⟨hS.some, hS.some_mem⟩)
  rw [repCStarSeminorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
  have heval : ∀ y : S,
      (integratedRep μ σ hσ hcσ f v) y =
        integratedRep μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f (v y) := fun y ↦ by
    rw [integratedRep_apply, integratedRep_apply]
    have hcomp := (lp.evalCLM ℂ (fun y : S ↦ y.1.repSpace) 2 y).integral_comp_comm
      (integrable_lp_smul_orbit μ hσ hcσ f v)
    change (lp.evalCLM ℂ (fun y : S ↦ y.1.repSpace) 2 y) (∫ g : G, f g • σ g v ∂μ) = _
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change (f g • σ g v) y = f g • y.1.rep g (v y)
    rw [lp.coeFn_smul, Pi.smul_apply, ContRepresentation.hilbertSum_apply_apply]
  have hsq : ‖integratedRep μ σ hσ hcσ f v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hlhs : ‖integratedRep μ σ hσ hcσ f v‖ ^ (2 : ℝ) =
        ∑' y : S, ‖(integratedRep μ σ hσ hcσ f v) y‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum h2 (integratedRep μ σ hσ hcσ f v)
    have hrhs : ‖v‖ ^ (2 : ℝ) = ∑' y : S, ‖v y‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum h2 v
    have hsumm_u : Summable (fun y : S ↦ ‖(integratedRep μ σ hσ hcσ f v) y‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp (integratedRep μ σ hσ hcσ f v)).summable h2
    have hsumm_v : Summable (fun y : S ↦ ‖v y‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp v).summable h2
    have hle : ∑' y : S, ‖(integratedRep μ σ hσ hcσ f v) y‖ ^ (2 : ℝ) ≤
        ∑' y : S, (M ^ 2 * ‖v y‖ ^ (2 : ℝ)) := by
      refine hsumm_u.tsum_le_tsum (fun y ↦ ?_) (hsumm_v.mul_left (M ^ 2))
      rw [heval y]
      have h1 : ‖integratedRep μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f (v y)‖ ≤
          M * ‖v y‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (le_ciSup hbdd y) (norm_nonneg _))
      have hsq_y :
          ‖integratedRep μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f (v y)‖ ^ 2 ≤
            M ^ 2 * ‖v y‖ ^ 2 := by
        nlinarith [norm_nonneg
          (integratedRep μ y.1.rep y.1.isUnitary y.1.isStronglyContinuous f (v y)),
          mul_nonneg hM_nn (norm_nonneg (v y))]
      simpa [Real.rpow_two] using hsq_y
    rw [tsum_mul_left, ← hrhs] at hle
    simpa [Real.rpow_two, mul_pow] using hlhs.trans_le hle
  nlinarith [norm_nonneg (integratedRep μ σ hσ hcσ f v), mul_nonneg hM_nn (norm_nonneg v)]

end IntegratedRepresentation

/-! ### Schur orthogonality and discreteness for compact groups -/

section CompactSchurAndDiscreteness

private lemma exists_unit_vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h : Nontrivial H) : ∃ ξ : H, ‖ξ‖ = 1 := by
  obtain ⟨a, b, hab⟩ := h.exists_pair_ne
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  refine ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma integrable_continuous_compact {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E]
    {F : G → E} (hF : Continuous F) : Integrable F μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hsep : TopologicalSpace.IsSeparable (Set.range F) :=
    (isCompact_univ.image hF).isSeparable.mono fun _ ⟨g, hg⟩ ↦ ⟨g, Set.mem_univ g, hg⟩
  have haes : AEStronglyMeasurable F μ :=
    (stronglyMeasurable_iff_measurable_separable.mpr ⟨hF.measurable, hsep⟩).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact (integrable_const C).mono' haes (Eventually.of_forall fun g ↦ hC g (Set.mem_univ g))

/-- Schur orthogonality of diagonal matrix coefficients on a compact Hausdorff topological group:
if $\pi_1$ and $\pi_2$ are inequivalent irreducible strongly continuous unitary representations on
complete Hilbert spaces, then their diagonal matrix coefficients are $L^2$-orthogonal with respect
to any left Haar measure $\mu$. -/
theorem integral_diagMatrixCoeff_mul_conj_eq_zero_of_not_equiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hirr₁ : IsIrreducibleUnitaryRep π₁) (hc₁ : IsStronglyContinuousRep π₁)
    (hirr₂ : IsIrreducibleUnitaryRep π₂) (hc₂ : IsStronglyContinuousRep π₂)
    (hne : ¬ IsUnitarilyEquivRep π₁ π₂) (ξ₁ : H₁) (ξ₂ : H₂) :
    ∫ g : G, diagMatrixCoeff π₁ ξ₁ g * starRingEnd ℂ (diagMatrixCoeff π₂ ξ₂ g) ∂μ = 0 := by
  have hirr₁' := (isIrreducibleUnitaryRep_iff π₁).mp hirr₁
  have hirr₂' := (isIrreducibleUnitaryRep_iff π₂).mp hirr₂
  have hπ₁ : π₁.IsUnitary := hirr₁'.2.1
  have hπ₂ : π₂.IsUnitary := hirr₂'.2.1
  have hint : ∀ v : H₂, Integrable (fun g : G ↦ ⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁) μ := fun v ↦
    integrable_continuous_compact μ
      ((((isStronglyContinuousRep_iff π₂).mp hc₂ ξ₂).inner continuous_const).smul
        ((isStronglyContinuousRep_iff π₁).mp hc₁ ξ₁))
  let T : H₂ →L[ℂ] H₁ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ g : G, ⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁ ∂μ
      map_add' := fun v w ↦ by
        simp only [inner_add_right, add_smul]
        exact integral_add (hint v) (hint w)
      map_smul' := fun c v ↦ by
        simp only [inner_smul_right, RingHom.id_apply, mul_smul]
        exact integral_smul c (fun g : G ↦ ⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁) }
    (‖ξ₂‖ * ‖ξ₁‖ * μ.real Set.univ)
    (fun v ↦ by
      calc ‖∫ g : G, ⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁ ∂μ‖
          ≤ ∫ g : G, ‖⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖ξ₂‖ * ‖v‖ * ‖ξ₁‖ ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun g ↦ ?_)
            dsimp only
            rw [norm_smul, hπ₁.norm_map]
            have hcs : ‖⟪π₂ g ξ₂, v⟫_ℂ‖ ≤ ‖ξ₂‖ * ‖v‖ := by
              simpa [hπ₂.norm_map] using norm_inner_le_norm (π₂ g ξ₂) v
            exact mul_le_mul_of_nonneg_right hcs (norm_nonneg ξ₁)
        _ = ‖ξ₂‖ * ‖ξ₁‖ * μ.real Set.univ * ‖v‖ := by
            rw [integral_const, smul_eq_mul]; ring)
  have hT_apply : ∀ v : H₂, T v = ∫ g : G, ⟪π₂ g ξ₂, v⟫_ℂ • π₁ g ξ₁ ∂μ := fun _ ↦ rfl
  have hT_inter : ∀ (h : G) (v : H₂), T (π₂ h v) = π₁ h (T v) := fun h v ↦ by
    rw [hT_apply, hT_apply, ← (π₁ h).integral_comp_comm (hint v)]
    have hleft := MeasureTheory.integral_mul_left_eq_self (μ := μ)
      (fun g : G ↦ ⟪π₂ g ξ₂, π₂ h v⟫_ℂ • π₁ g ξ₁) h
    rw [← hleft]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have hmul₂ : π₂ (h * g) ξ₂ = π₂ h (π₂ g ξ₂) := by rw [map_mul]; rfl
    have hmul₁ : π₁ (h * g) ξ₁ = π₁ h (π₁ g ξ₁) := by rw [map_mul]; rfl
    rw [hmul₂, hπ₂.inner_map_map, hmul₁, map_smul]
  have hTadj_inter : ∀ (h : G) (w : H₁), T.adjoint (π₁ h w) = π₂ h (T.adjoint w) := fun h w ↦ by
    refine ext_inner_right ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪π₁ h w, T u⟫_ℂ = ⟪w, π₁ h⁻¹ (T u)⟫_ℂ := by
      rw [← hπ₁.inner_map_map h⁻¹]
      have hinv : π₁ h⁻¹ (π₁ h w) = w := by
        change (π₁ h⁻¹ * π₁ h) w = w; rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hinv]
    rw [h1, ← hT_inter h⁻¹ u, ← ContinuousLinearMap.adjoint_inner_left, ← hπ₂.inner_map_map h]
    have hinv₂ : π₂ h (π₂ h⁻¹ u) = u := by
      change (π₂ h * π₂ h⁻¹) u = u; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hinv₂]
  have hTT_inter : ∀ h : G, (T.adjoint ∘L T) ∘L π₂ h = π₂ h ∘L (T.adjoint ∘L T) := fun h ↦ by
    ext v; simp only [ContinuousLinearMap.comp_apply, hT_inter, hTadj_inter]
  obtain ⟨c, hc⟩ := hirr₂'.2.2 (T.adjoint ∘L T) hTT_inter
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hirr₂'.1
  have hc_eq : c = ((‖T v₀‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪v₀, (T.adjoint ∘L T) v₀⟫_ℂ = ⟪v₀, c • v₀⟫_ℂ := by rw [hc]; rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀] at h1
    simpa [Complex.ofReal_pow] using h1.symm
  have hnorm_T : ∀ v : H₂, ‖T v‖ = ‖T v₀‖ * ‖v‖ := fun v ↦ by
    have hsq : ‖T v‖ ^ 2 = (‖T v₀‖ * ‖v‖) ^ 2 := by
      have h1 : ⟪v, (T.adjoint ∘L T) v⟫_ℂ = ⟪v, c • v⟫_ℂ := by rw [hc]; rfl
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, inner_smul_right, inner_self_eq_norm_sq_to_K, hc_eq] at h1
      have h1' : ((‖T v‖ ^ 2 : ℝ) : ℂ) = ((‖T v₀‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow, Complex.ofReal_mul] using h1
      have hreal : ‖T v‖ ^ 2 = ‖T v₀‖ ^ 2 * ‖v‖ ^ 2 := Complex.ofReal_injective h1'
      linarith [mul_pow ‖T v₀‖ ‖v‖ 2]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  have hTv₀ : ‖T v₀‖ = 0 := by
    by_contra hα0
    have hαpos : 0 < ‖T v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα0)
    let S : H₂ →ₗᵢ[ℂ] H₁ :=
      { toLinearMap := (((‖T v₀‖⁻¹ : ℝ) : ℂ) • T).toLinearMap
        norm_map' := fun v ↦ by
          change ‖((‖T v₀‖⁻¹ : ℝ) : ℂ) • T v‖ = ‖v‖
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le),
            hnorm_T v, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
    have hS_inter : ∀ (g : G) (v : H₂), S (π₂ g v) = π₁ g (S v) := fun g v ↦ by
      change ((‖T v₀‖⁻¹ : ℝ) : ℂ) • T (π₂ g v) = π₁ g (((‖T v₀‖⁻¹ : ℝ) : ℂ) • T v)
      rw [hT_inter g v, map_smul]
    let W : Submodule ℂ H₁ := LinearMap.range S.toLinearMap
    have hW_closed : IsClosed (W : Set H₁) := S.isometry.isClosedEmbedding.isClosed_range
    have hW_inv : ∀ g : G, ∀ w ∈ W, π₁ g w ∈ W := by
      rintro g _ ⟨v, rfl⟩; exact ⟨π₂ g v, hS_inter g v⟩
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hmem : S v₀ ∈ W := ⟨v₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : ‖S v₀‖ = 1 := by rw [S.norm_map, hv₀]
      rw [hmem, norm_zero] at h1; norm_num at h1
    have hW_top : W = ⊤ := (hirr₁.eq_bot_or_eq_top hW_closed hW_inv).resolve_left hW_ne_bot
    have hS_surj : Function.Surjective S := fun w ↦ by
      have : w ∈ W := hW_top.symm ▸ Submodule.mem_top; exact this
    exact hne (IsUnitarilyEquivRep.symm ((isUnitarilyEquivRep_iff π₂ π₁).mpr
      ⟨LinearIsometryEquiv.ofSurjective S hS_surj, hS_inter⟩))
  have hT_zero : T ξ₂ = 0 := norm_eq_zero.mp (by rw [hnorm_T ξ₂, hTv₀, zero_mul])
  have h0 : ⟪T ξ₂, ξ₁⟫_ℂ = 0 := by rw [hT_zero, inner_zero_left]
  rw [hT_apply, ← integral_inner_left (hint ξ₂) ξ₁] at h0
  rw [← h0]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only; rw [inner_smul_left, diagMatrixCoeff_apply, diagMatrixCoeff_apply, mul_comm]

/-- For a compact topological group $G$, the Fell topology on the unitary dual $\widehat{G}$ is
discrete. -/
theorem discreteTopology_unitaryDual_of_compactSpace
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] :
    DiscreteTopology (UnitaryDual G) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨ξ, hξ⟩ := exists_unit_vec ((isIrreducibleUnitaryRep_iff x.rep).mp x.isIrreducible).1
  let φ : G → ℂ := diagMatrixCoeff x.rep ξ
  have hφ_cont : Continuous φ := continuous_diagMatrixCoeff x.isStronglyContinuous ξ
  let f : G → ℝ := fun g ↦ ‖φ g‖ ^ 2
  have hf_cont : Continuous f := hφ_cont.norm.pow 2
  have hf_int : Integrable f μ := integrable_continuous_compact μ hf_cont
  have hf_one : f 1 ≠ 0 := by simp [f, φ, diagMatrixCoeff_one, hξ]
  let I : ℝ := ∫ g : G, f g ∂μ
  have hI_pos : 0 < I :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
      (fun _ ↦ sq_nonneg _) hf_one
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty)
      (measure_ne_top μ Set.univ)
  let ε : ℝ := I / (2 * μ.real Set.univ)
  have hε_pos : 0 < ε := by positivity
  let W : Set (UnitaryDual G) := fellBasicSet x Set.univ ε (fun _ : Fin 1 ↦ ξ)
  have hW_open : IsOpen W := isOpen_fellBasicSet isCompact_univ hε_pos _
  have hW_eq : W = {x} := by
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ self_mem_fellBasicSet hε_pos _⟩
    by_contra hyx
    have hne : ¬ IsUnitarilyEquivRep y.rep x.rep :=
      fun heq ↦ hyx (UnitaryDual.eq_iff_isUnitarilyEquivRep.mpr heq)
    obtain ⟨η, hη⟩ := (mem_fellBasicSet_iff.mp hy) 0
    have horth : ∫ g : G, diagMatrixCoeff y.rep η g * starRingEnd ℂ (φ g) ∂μ = 0 :=
      integral_diagMatrixCoeff_mul_conj_eq_zero_of_not_equiv μ
        y.isIrreducible y.isStronglyContinuous x.isIrreducible x.isStronglyContinuous hne η ξ
    have hself : ∫ g : G, φ g * starRingEnd ℂ (φ g) ∂μ = (I : ℂ) := by
      have hpt : (fun g : G ↦ φ g * starRingEnd ℂ (φ g)) = fun g : G ↦ ((f g : ℝ) : ℂ) := by
        ext g; simpa [f, mul_comm] using (Complex.mul_conj' (φ g))
      rw [hpt]; exact Complex.ofRealCLM.integral_comp_comm hf_int
    have hint₁ : Integrable (fun g : G ↦ φ g * starRingEnd ℂ (φ g)) μ :=
      integrable_continuous_compact μ (hφ_cont.mul (Complex.continuous_conj.comp hφ_cont))
    have hint₂ : Integrable (fun g : G ↦ diagMatrixCoeff y.rep η g * starRingEnd ℂ (φ g)) μ :=
      integrable_continuous_compact μ
        ((continuous_diagMatrixCoeff y.isStronglyContinuous η).mul
          (Complex.continuous_conj.comp hφ_cont))
    have hbound : I ≤ ε * μ.real Set.univ := by
      have hnorm : ‖(I : ℂ)‖ = I := by rw [Complex.norm_real, Real.norm_of_nonneg hI_pos.le]
      rw [← hnorm, ← sub_zero (I : ℂ), ← hself, ← horth, ← integral_sub hint₁ hint₂]
      calc ‖∫ g : G, (φ g * starRingEnd ℂ (φ g) -
            diagMatrixCoeff y.rep η g * starRingEnd ℂ (φ g)) ∂μ‖
          ≤ ∫ g : G, ‖φ g * starRingEnd ℂ (φ g) -
            diagMatrixCoeff y.rep η g * starRingEnd ℂ (φ g)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ε ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const ε) (Eventually.of_forall fun g ↦ ?_)
            dsimp only
            rw [← sub_mul, norm_mul, RCLike.norm_conj]
            have h1 : ‖φ g - diagMatrixCoeff y.rep η g‖ ≤ ε := (hη g (Set.mem_univ g)).le
            have h2 : ‖φ g‖ ≤ 1 := by simpa [hξ] using norm_diagMatrixCoeff_le x.isUnitary ξ g
            calc ‖φ g - diagMatrixCoeff y.rep η g‖ * ‖φ g‖
                ≤ ε * 1 := mul_le_mul h1 h2 (norm_nonneg _) hε_pos.le
              _ = ε := mul_one ε
        _ = ε * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hhalf : ε * μ.real Set.univ = I / 2 := by dsimp only [ε]; field_simp [hμ_pos.ne']
    linarith
  exact hW_eq ▸ hW_open

end CompactSchurAndDiscreteness

/-! ### Canonical homeomorphism with `PontryaginDual G` for abelian groups -/

section AbelianPontryaginDual

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- One-dimensional unitary representation on $\mathbb{C}$ induced by a continuous character
$\chi \in \mathrm{PontryaginDual}(G)$. -/
noncomputable def charRep (χ : PontryaginDual G) : ContRepresentation ℂ G ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' := fun g h ↦ by
        ext
        simp only [smul_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp,
          map_mul, Circle.coe_mul, smul_eq_mul]
        ring }

/-- Pointwise evaluation formula for `charRep`. -/
@[simp, grind =]
theorem charRep_apply (χ : PontryaginDual G) (g : G) (z : ℂ) :
    charRep χ g z = (χ g : ℂ) * z := by
  change ((χ g : ℂ) • ContinuousLinearMap.id ℂ ℂ) z = (χ g : ℂ) * z
  simp

/-- Every character representation `charRep χ` is unitary. -/
theorem isUnitary_charRep (χ : PontryaginDual G) : (charRep χ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z ↦ by
    rw [charRep_apply, norm_mul, Circle.norm_coe, one_mul]

/-- Every character representation `charRep χ` is strongly continuous. -/
theorem isStronglyContinuousRep_charRep (χ : PontryaginDual G) :
    IsStronglyContinuousRep (charRep χ) :=
  (isStronglyContinuousRep_iff _).mpr fun z ↦ by
    have hfun : (fun g : G ↦ charRep χ g z) = fun g : G ↦ (χ g : ℂ) * z := by
      ext g; exact charRep_apply χ g z
    rw [hfun]
    exact (continuous_subtype_val.comp χ.continuous).mul continuous_const

/-- Every character representation `charRep χ` is irreducible. -/
theorem isIrreducibleUnitaryRep_charRep (χ : PontryaginDual G) :
    IsIrreducibleUnitaryRep (charRep χ) :=
  isIrreducibleUnitaryRep_complex (isUnitary_charRep χ)

/-- Diagonal matrix coefficient of a character representation (using Mathlib's conjugate-linear
first slot convention). -/
@[simp, grind =]
theorem diagMatrixCoeff_charRep (χ : PontryaginDual G) (z : ℂ) (g : G) :
    diagMatrixCoeff (charRep χ) z g = starRingEnd ℂ (χ g : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [diagMatrixCoeff_apply, charRep_apply, RCLike.inner_apply]
  have h1 : z * starRingEnd ℂ ((χ g : ℂ) * z) =
      starRingEnd ℂ (χ g : ℂ) * (z * starRingEnd ℂ z) := by rw [map_mul]; ring
  rw [h1, Complex.mul_conj', Complex.ofReal_pow]

/-- Canonical map sending a continuous character $\chi \in \mathrm{PontryaginDual}(G)$ to its
unitary equivalence class in $\widehat{G}$. -/
noncomputable def pontryaginToUnitaryDual [IsTopologicalGroup G] (χ : PontryaginDual G) :
    UnitaryDual G :=
  UnitaryDual.mkRep (charRep χ) (isIrreducibleUnitaryRep_charRep χ)
    (isStronglyContinuousRep_charRep χ)

/-- Definitional unfolding of `pontryaginToUnitaryDual`. -/
lemma pontryaginToUnitaryDual_def [IsTopologicalGroup G] (χ : PontryaginDual G) :
    pontryaginToUnitaryDual χ =
      UnitaryDual.mkRep (charRep χ) (isIrreducibleUnitaryRep_charRep χ)
        (isStronglyContinuousRep_charRep χ) := by rfl

private lemma isUnitarilyEquivRep_pontryaginToUnitaryDual [IsTopologicalGroup G]
    (χ : PontryaginDual G) :
    IsUnitarilyEquivRep (pontryaginToUnitaryDual χ).rep (charRep χ) :=
  UnitaryDual.isUnitarilyEquivRep_mkRep (charRep χ)
    (isIrreducibleUnitaryRep_charRep χ) (isStronglyContinuousRep_charRep χ)

/-- Distinct continuous characters induce inequivalent representations, so
`pontryaginToUnitaryDual` is injective. -/
theorem pontryaginToUnitaryDual_injective [IsTopologicalGroup G] :
    Function.Injective (pontryaginToUnitaryDual (G := G)) := by
  intro χ₁ χ₂ heq
  rw [pontryaginToUnitaryDual_def, pontryaginToUnitaryDual_def, UnitaryDual.mkRep_eq_iff] at heq
  obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff (charRep χ₁) (charRep χ₂)).mp heq
  have hU1_ne : U 1 ≠ 0 := by
    intro h0
    have hnorm := U.norm_map 1
    rw [h0, norm_zero, norm_one] at hnorm; norm_num at hnorm
  ext g
  have hg := hU g 1
  rw [charRep_apply, charRep_apply, mul_one] at hg
  have hlin : U (χ₁ g : ℂ) = (χ₁ g : ℂ) * U 1 := by
    simpa [smul_eq_mul] using U.map_smul (χ₁ g : ℂ) (1 : ℂ)
  rw [hlin] at hg
  exact mul_right_cancel₀ hU1_ne hg

private lemma diagMatrixCoeff_pontryaginToUnitaryDual [IsTopologicalGroup G]
    (χ : PontryaginDual G) (v : (pontryaginToUnitaryDual χ).repSpace) (g : G) :
    diagMatrixCoeff (pontryaginToUnitaryDual χ).rep v g =
      starRingEnd ℂ (χ g : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff _ _).mp
    (isUnitarilyEquivRep_pontryaginToUnitaryDual χ)
  rw [diagMatrixCoeff_apply, ← U.inner_map_map, hU g v, ← diagMatrixCoeff_apply,
    diagMatrixCoeff_charRep, U.norm_map]

/-- On an abelian topological group $G$, every irreducible strongly continuous unitary
representation is one-dimensional and arises from a continuous character in
$\mathrm{PontryaginDual}(G)$. -/
theorem pontryaginToUnitaryDual_surjective {A : Type u} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] :
    Function.Surjective (pontryaginToUnitaryDual (G := A)) := by
  intro x
  have hirr := (isIrreducibleUnitaryRep_iff x.rep).mp x.isIrreducible
  obtain ⟨ξ, hξ⟩ := exists_unit_vec hirr.1
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ
  have hscalar : ∀ g : A, ∃ c : ℂ, x.rep g = c • ContinuousLinearMap.id ℂ x.repSpace := fun g ↦
    hirr.2.2 (x.rep g) fun h ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (x.rep g * x.rep h) v = (x.rep h * x.rep g) v
      rw [← map_mul, ← map_mul, mul_comm]
  let c : A → ℂ := fun g ↦ ⟪ξ, x.rep g ξ⟫_ℂ
  have hrep_eq : ∀ g : A, x.rep g = c g • ContinuousLinearMap.id ℂ x.repSpace := fun g ↦ by
    obtain ⟨lam, hlam⟩ := hscalar g
    have hcg : c g = lam := by
      dsimp only [c]
      rw [hlam, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hξ]
      simp
    rwa [hcg]
  have hc_one : c 1 = 1 := by simp [c, hξ, inner_self_eq_norm_sq_to_K]
  have hc_mul : ∀ g h : A, c (g * h) = c g * c h := fun g h ↦ by
    have h1 : x.rep (g * h) ξ = c (g * h) • ξ := by rw [hrep_eq]; rfl
    have h2 : x.rep (g * h) ξ = (c g * c h) • ξ := by
      rw [map_mul]
      change x.rep g (x.rep h ξ) = _
      rw [hrep_eq g, hrep_eq h]
      simp [smul_smul, mul_comm]
    exact smul_left_injective ℂ hξ_ne (h1.symm.trans h2)
  have hc_norm : ∀ g : A, ‖c g‖ = 1 := fun g ↦ by
    have h1 : ‖c g • ξ‖ = ‖x.rep g ξ‖ := by rw [hrep_eq g]; rfl
    rw [norm_smul, x.isUnitary.norm_map, hξ, mul_one] at h1
    exact h1
  have hc_cont : Continuous c :=
    continuous_const.inner ((isStronglyContinuousRep_iff x.rep).mp x.isStronglyContinuous ξ)
  let χ : PontryaginDual A :=
    { toFun := fun g ↦ ⟨c g, mem_sphere_zero_iff_norm.mpr (hc_norm g)⟩
      map_one' := Subtype.ext hc_one
      map_mul' := fun g h ↦ Subtype.ext (hc_mul g h)
      continuous_toFun := hc_cont.subtype_mk _ }
  refine ⟨χ, ?_⟩
  rw [pontryaginToUnitaryDual_def, ← UnitaryDual.mkRep_rep x, UnitaryDual.mkRep_eq_iff]
  let S : ℂ →ₗᵢ[ℂ] x.repSpace :=
    { toLinearMap := LinearMap.toSpanSingleton ℂ x.repSpace ξ
      norm_map' := fun z ↦ by change ‖z • ξ‖ = ‖z‖; rw [norm_smul, hξ, mul_one] }
  have hS_inter : ∀ (g : A) (z : ℂ), S (charRep χ g z) = x.rep g (S z) := fun g z ↦ by
    change ((c g) * z) • ξ = x.rep g (z • ξ)
    rw [hrep_eq g, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  let W : Submodule ℂ x.repSpace := LinearMap.range S.toLinearMap
  have hW_closed : IsClosed (W : Set x.repSpace) := S.isometry.isClosedEmbedding.isClosed_range
  have hW_inv : ∀ g : A, ∀ w ∈ W, x.rep g w ∈ W := by
    rintro g _ ⟨z, rfl⟩; exact ⟨charRep χ g z, hS_inter g z⟩
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : ξ ∈ W := ⟨1, by simp [S]⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hξ_ne hmem
  have hW_top : W = ⊤ := (x.isIrreducible.eq_bot_or_eq_top hW_closed hW_inv).resolve_left hW_ne_bot
  have hS_surj : Function.Surjective S := fun w ↦ by
    have : w ∈ W := hW_top.symm ▸ Submodule.mem_top; exact this
  exact (isUnitarilyEquivRep_iff (charRep χ) x.rep).mpr
    ⟨LinearIsometryEquiv.ofSurjective S hS_surj, hS_inter⟩

/-- Canonical homeomorphism between the Fell unitary dual $\widehat{G}$ and the Pontryagin dual
$\mathrm{PontryaginDual}(G)$ for any abelian topological group $G$. -/
noncomputable def abelianDualPontryaginHomeomorph
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] :
    UnitaryDual A ≃ₜ PontryaginDual A := by
  let e : PontryaginDual A ≃ UnitaryDual A :=
    Equiv.ofBijective (pontryaginToUnitaryDual (G := A))
      ⟨pontryaginToUnitaryDual_injective, pontryaginToUnitaryDual_surjective⟩
  have he_cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro χ
    rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨K, hK, ε, hε, m, ξ, hsub⟩ := mem_nhds_fellTopology_iff.mp hU
    let M : ℝ := (∑ i : Fin m, ‖ξ i‖ ^ 2) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin m, ‖ξ i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have htend_unif : TendstoUniformlyOn (fun ψ : PontryaginDual A ↦ fun g : A ↦ ψ g)
        (fun g : A ↦ χ g) (𝓝 χ) K := by
      have h1 : Tendsto (fun ψ : PontryaginDual A ↦ ContinuousMonoidHom.toContinuousMap ψ)
          (𝓝 χ) (𝓝 (ContinuousMonoidHom.toContinuousMap χ)) :=
        (ContinuousMonoidHom.isInducing_toContinuousMap A Circle).continuous.continuousAt
      exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h1) K hK
    have hev := (Metric.tendstoUniformlyOn_iff.mp htend_unif) (ε / M) (by positivity)
    filter_upwards [hev] with ψ hψ
    apply hsub
    rw [mem_fellBasicSet_iff]
    intro i
    obtain ⟨V, _⟩ := (isUnitarilyEquivRep_iff _ _).mp
      (isUnitarilyEquivRep_pontryaginToUnitaryDual ψ)
    let η : (pontryaginToUnitaryDual ψ).repSpace := V.symm ((‖ξ i‖ : ℝ) : ℂ)
    have hη_norm : ‖η‖ = ‖ξ i‖ := by
      dsimp only [η]
      rw [V.symm.norm_map, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    refine ⟨η, fun g hg ↦ ?_⟩
    change ‖diagMatrixCoeff (pontryaginToUnitaryDual χ).rep (ξ i) g -
      diagMatrixCoeff (pontryaginToUnitaryDual ψ).rep η g‖ < ε
    rw [diagMatrixCoeff_pontryaginToUnitaryDual, diagMatrixCoeff_pontryaginToUnitaryDual,
      hη_norm, ← sub_mul, norm_mul, ← map_sub, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hdist : ‖(χ g : ℂ) - (ψ g : ℂ)‖ < ε / M := by
      have hdg : dist (χ g : ℂ) (ψ g : ℂ) < ε / M := hψ g hg
      rwa [dist_eq_norm] at hdg
    calc ‖(χ g : ℂ) - (ψ g : ℂ)‖ * ‖ξ i‖ ^ 2
        ≤ (ε / M) * ‖ξ i‖ ^ 2 := mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)
      _ < (ε / M) * M := by
          have hlt : ‖ξ i‖ ^ 2 < M := by
            have h1 : ‖ξ i‖ ^ 2 ≤ ∑ j : Fin m, ‖ξ j‖ ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ξ j‖) (Finset.mem_univ i)
            linarith
          exact mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt]
    let f : UnitaryDual A → (A →ₜ* Circle) := fun y ↦ e.symm y
    have htend_cm : Tendsto (fun y : UnitaryDual A ↦ ContinuousMonoidHom.toContinuousMap (f y))
        (𝓝 x) (𝓝 (ContinuousMonoidHom.toContinuousMap (f x))) := by
      rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K hK
      refine (Metric.tendstoUniformlyOn_iff (F := fun y g ↦ f y g) (f := fun g ↦ f x g)
        (p := 𝓝 x) (s := K)).mpr fun ε hε ↦ ?_
      let χ : PontryaginDual A := e.symm x
      have hx_equiv : IsUnitarilyEquivRep x.rep (charRep χ) :=
        (UnitaryDual.eq_iff_isUnitarilyEquivRep.mp (e.apply_symm_apply x).symm).trans
          (isUnitarilyEquivRep_pontryaginToUnitaryDual χ)
      obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff _ _).mp hx_equiv
      let ξ : x.repSpace := U.symm 1
      have hξ_coeff : ∀ g : A, diagMatrixCoeff x.rep ξ g = starRingEnd ℂ (χ g : ℂ) := fun g ↦ by
        rw [diagMatrixCoeff_apply, ← U.inner_map_map, hU g ξ, ← diagMatrixCoeff_apply,
          diagMatrixCoeff_charRep]
        simp [ξ]
      have hnhds : fellBasicSet x (insert 1 K) (ε / 2) (fun _ : Fin 1 ↦ ξ) ∈ 𝓝 x :=
        fellBasicSet_mem_nhds (hK.insert 1) (by positivity) _
      filter_upwards [hnhds] with y hy
      obtain ⟨η, hη⟩ := (mem_fellBasicSet_iff.mp hy) 0
      let ψ : PontryaginDual A := e.symm y
      have hy_equiv : IsUnitarilyEquivRep y.rep (charRep ψ) :=
        (UnitaryDual.eq_iff_isUnitarilyEquivRep.mp (e.apply_symm_apply y).symm).trans
          (isUnitarilyEquivRep_pontryaginToUnitaryDual ψ)
      obtain ⟨V, hV⟩ := (isUnitarilyEquivRep_iff _ _).mp hy_equiv
      have hy_coeff : ∀ g : A,
          diagMatrixCoeff y.rep η g = starRingEnd ℂ (ψ g : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
        rw [diagMatrixCoeff_apply, ← V.inner_map_map, hV g η, ← diagMatrixCoeff_apply,
          diagMatrixCoeff_charRep, V.norm_map]
      have h1 : |1 - ‖η‖ ^ 2| < ε / 2 := by
        have hmem := hη 1 (Set.mem_insert 1 K)
        have hχ1 : (χ 1 : ℂ) = 1 := by rw [map_one, Circle.coe_one]
        have hψ1 : (ψ 1 : ℂ) = 1 := by rw [map_one, Circle.coe_one]
        rw [hξ_coeff 1, hy_coeff 1, hχ1, hψ1, map_one, one_mul,
          ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at hmem
        exact hmem
      intro g hg
      have hmem := hη g (Set.mem_insert_of_mem 1 hg)
      rw [hξ_coeff g, hy_coeff g] at hmem
      change dist (χ g : ℂ) (ψ g : ℂ) < ε
      rw [dist_eq_norm, ← RCLike.norm_conj ((χ g : ℂ) - (ψ g : ℂ)), map_sub]
      have hsplit : starRingEnd ℂ (χ g : ℂ) - starRingEnd ℂ (ψ g : ℂ) =
          (starRingEnd ℂ (χ g : ℂ) - starRingEnd ℂ (ψ g : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) -
          starRingEnd ℂ (ψ g : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsplit]
      calc ‖(starRingEnd ℂ (χ g : ℂ) - starRingEnd ℂ (ψ g : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) -
            starRingEnd ℂ (ψ g : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖starRingEnd ℂ (χ g : ℂ) - starRingEnd ℂ (ψ g : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)‖ +
            ‖starRingEnd ℂ (ψ g : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := by
            refine add_lt_add hmem ?_
            rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, Complex.norm_real]
            exact h1
        _ = ε := add_halves ε
    exact ((ContinuousMonoidHom.isInducing_toContinuousMap A Circle).tendsto_nhds_iff (f := f)
      (y := f x)).mpr htend_cm
  exact
    { toEquiv := e.symm
      continuous_toFun := he_symm_cont
      continuous_invFun := he_cont }

/-- The inverse of `abelianDualPontryaginHomeomorph` is `pontryaginToUnitaryDual`. -/
@[simp, grind =]
theorem abelianDualPontryaginHomeomorph_symm_apply
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (χ : PontryaginDual A) :
    (abelianDualPontryaginHomeomorph (A := A)).symm χ =
      pontryaginToUnitaryDual χ := by rfl

/-- The canonical Pontryagin homeomorphism sends the trivial representation class to the trivial
character $1 \in \mathrm{PontryaginDual}(A)$. -/
@[simp, grind =]
theorem abelianDualPontryaginHomeomorph_trivial
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] :
    abelianDualPontryaginHomeomorph (UnitaryDual.trivial A) = 1 := by
  apply (abelianDualPontryaginHomeomorph (A := A)).symm.injective
  rw [Homeomorph.symm_apply_apply, abelianDualPontryaginHomeomorph_symm_apply,
    UnitaryDual.eq_iff_isUnitarilyEquivRep]
  have htriv_char : IsUnitarilyEquivRep (ContRepresentation.trivial ℂ A ℂ)
      (charRep (1 : PontryaginDual A)) := by
    refine (isUnitarilyEquivRep_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℂ ℂ, fun g z ↦ ?_⟩
    change ContRepresentation.trivial ℂ A ℂ g z = charRep (1 : PontryaginDual A) g z
    rw [charRep_apply, PontryaginDual.one_apply, Circle.coe_one, one_mul]; rfl
  exact ((UnitaryDual.isUnitarilyEquivRep_trivial A).trans htriv_char).trans
    (isUnitarilyEquivRep_pontryaginToUnitaryDual (1 : PontryaginDual A)).symm

/-- **Headline Theorem (Fell--Pontryagin Homeomorphism)**: for every abelian topological group $A$,
there exists a canonical homeomorphism $\Phi : \widehat{A} \simeq_t \mathrm{PontryaginDual}(A)$
between the Fell unitary dual and the Pontryagin dual whose inverse is `pontryaginToUnitaryDual`
and which maps the trivial representation class to the trivial character $1$. -/
theorem fellTopology_abelianDual_pontryaginHomeomorph
    {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] :
    ∃ e : UnitaryDual A ≃ₜ PontryaginDual A,
      (∀ χ : PontryaginDual A, e.symm χ = pontryaginToUnitaryDual χ) ∧
      e (UnitaryDual.trivial A) = 1 :=
  ⟨abelianDualPontryaginHomeomorph,
    abelianDualPontryaginHomeomorph_symm_apply,
    abelianDualPontryaginHomeomorph_trivial⟩

end AbelianPontryaginDual

/-! ### Concrete witness on $\mathbb{Z}/2\mathbb{Z}$ -/

section Witnesses

/-- Concrete compact-abelian witness on $G = \mathbb{Z}/2\mathbb{Z}$:
1. The Fell topology on $\widehat{G}$ is discrete.
2. $\widehat{G}$ is homeomorphic to $\mathrm{PontryaginDual}(G)$ and consists of exactly two
   elements (the trivial class and the sign character class).
3. With respect to counting Haar measure, the constant function $f \equiv 1 \in L^1(G)$ has
   $C^*$-seminorm $2$ on the trivial representation and $0$ on the sign representation. -/
private theorem zmodTwo_compactAbelianDual_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    let μ : Measure G := Measure.count
    let _ : μ.IsHaarMeasure := by
      refine
        { lt_top_of_isCompact := fun K _ ↦ by simp [μ]
          open_pos := fun U _ ⟨x, hx⟩ ↦ by
            have h1 : (1 : ENNReal) ≤ μ U :=
              (show (1 : ENNReal) = μ {x} by simp [μ]).trans_le
                (measure_mono (Set.singleton_subset_iff.mpr hx))
            exact (zero_lt_one.trans_le h1).ne' }
    let _ : μ.InnerRegularCompactLTTop :=
      ⟨fun A _ _ hr ↦ ⟨A, Subset.rfl, (Set.toFinite A).isCompact, hr⟩⟩
    DiscreteTopology (UnitaryDual G) ∧
      ∃ (e : UnitaryDual G ≃ₜ PontryaginDual G) (x₁ : UnitaryDual G) (f : Lp ℂ 1 μ),
        e (UnitaryDual.trivial G) = 1 ∧
        x₁ ≠ UnitaryDual.trivial G ∧
        (∀ x : UnitaryDual G, x = UnitaryDual.trivial G ∨ x = x₁) ∧
        repCStarSeminorm μ (UnitaryDual.trivial G).rep (UnitaryDual.trivial G).isUnitary
          (UnitaryDual.trivial G).isStronglyContinuous f = 2 ∧
        repCStarSeminorm μ x₁.rep x₁.isUnitary x₁.isStronglyContinuous f = 0 := by
  intro G _ _ _ _ _ μ _ _
  have : CompactSpace G := Finite.compactSpace
  have : T2Space G := inferInstance
  refine ⟨discreteTopology_unitaryDual_of_compactSpace, ?_⟩
  let e := abelianDualPontryaginHomeomorph (A := G)
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let χ_fun : G → ℂ := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
  have hχ_norm : ∀ g : G, ‖χ_fun g‖ = 1 := fun g ↦ by dsimp [χ_fun]; split_ifs <;> simp
  have hχ_mul : ∀ g h : G, χ_fun (g * h) = χ_fun g * χ_fun h := fun g h ↦ by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then (1 : ℂ) else -1) =
      (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) *
      (if Multiplicative.toAdd h = 0 then (1 : ℂ) else -1)
    rcases hval (Multiplicative.toAdd g) with ha | ha <;>
      rcases hval (Multiplicative.toAdd h) with hb | hb <;> simp [ha, hb, h10, h11]
  let χ₁ : PontryaginDual G :=
    { toFun := fun g ↦ ⟨χ_fun g, mem_sphere_zero_iff_norm.mpr (hχ_norm g)⟩
      map_one' := Subtype.ext (by simp [χ_fun])
      map_mul' := fun g h ↦ Subtype.ext (hχ_mul g h)
      continuous_toFun := continuous_of_discreteTopology }
  let x₁ : UnitaryDual G := pontryaginToUnitaryDual χ₁
  have hex₁ : e x₁ = χ₁ := by
    apply e.symm.injective
    rw [Homeomorph.symm_apply_apply]; rfl
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg_cases : ∀ g : G, g = 1 ∨ g = g₁ := fun g ↦ by
    rcases hval (Multiplicative.toAdd g) with hg | hg
    · left; change Multiplicative.ofAdd (Multiplicative.toAdd g) = Multiplicative.ofAdd 0; rw [hg]
    · right; change Multiplicative.ofAdd (Multiplicative.toAdd g) = Multiplicative.ofAdd 1; rw [hg]
  have hχ₁_g₁ : (χ₁ g₁ : ℂ) = -1 := by
    change (if Multiplicative.toAdd g₁ = 0 then (1 : ℂ) else -1) = -1; simp [g₁, h10]
  have hne : x₁ ≠ UnitaryDual.trivial G := fun heq ↦ by
    have h1 := congrArg e heq
    rw [hex₁, abelianDualPontryaginHomeomorph_trivial] at h1
    have h2 : (χ₁ g₁ : ℂ) = ((1 : PontryaginDual G) g₁ : ℂ) := by rw [h1]
    rw [hχ₁_g₁, PontryaginDual.one_apply, Circle.coe_one] at h2; norm_num at h2
  have hall : ∀ x : UnitaryDual G, x = UnitaryDual.trivial G ∨ x = x₁ := fun x ↦ by
    let ψ : PontryaginDual G := e x
    have hsq : (ψ g₁ : ℂ) * (ψ g₁ : ℂ) = 1 := by
      have hm : g₁ * g₁ = 1 := by
        change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; rw [h11]
      have := congrArg (fun z : Circle ↦ (z : ℂ)) (map_mul ψ g₁ g₁)
      rw [hm, map_one, Circle.coe_one, Circle.coe_mul] at this; exact this.symm
    rcases mul_eq_zero.mp (show ((ψ g₁ : ℂ) - 1) * ((ψ g₁ : ℂ) + 1) = 0 by
      linear_combination hsq) with h | h
    · left; apply e.injective; rw [abelianDualPontryaginHomeomorph_trivial]; ext g
      rcases hg_cases g with rfl | rfl
      · simp
      · change (ψ g₁ : ℂ) = 1; linear_combination h
    · right; apply e.injective; rw [hex₁]; ext g
      rcases hg_cases g with rfl | rfl
      · simp
      · change (ψ g₁ : ℂ) = (χ₁ g₁ : ℂ); rw [hχ₁_g₁]; linear_combination h
  let f₀ : CompactlySupportedContinuousMap G ℂ :=
    { toFun := fun _ ↦ 1
      continuous_toFun := continuous_const
      hasCompactSupport' := isCompact_univ.of_isClosed_subset (isClosed_tsupport _)
        (Set.subset_univ _) }
  let f : Lp ℂ 1 μ := CompactlySupportedContinuousMap.toLp 1 μ ℂ f₀
  have htriv_norm : repCStarSeminorm μ (UnitaryDual.trivial G).rep (UnitaryDual.trivial G).isUnitary
      (UnitaryDual.trivial G).isStronglyContinuous f = 2 := by
    rw [IsUnitarilyEquivRep.repCStarSeminorm_eq μ (UnitaryDual.isUnitarilyEquivRep_trivial G) _ _
      ContRepresentation.isUnitary_trivial isStronglyContinuousRep_trivial f, repCStarSeminorm_def]
    have hop : integratedRep μ (ContRepresentation.trivial ℂ G ℂ)
        ContRepresentation.isUnitary_trivial isStronglyContinuousRep_trivial f =
        (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      rw [integratedRep_toLp_apply]
      change (∫ _ : G, (1 : ℂ) • z ∂Measure.count) = 2 * z
      rw [one_smul, integral_const, Complex.real_smul]
      have hcard : (Measure.count : Measure G).real Set.univ = 2 := by
        rw [Measure.real, Measure.count_univ, ENat.card_eq_coe_natCard, ENat.toENNReal_coe,
          ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
        change (Fintype.card (ZMod 2) : ℝ) = 2; norm_num
      rw [hcard]; push_cast; rfl
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one]; norm_num
  have hx₁_norm : repCStarSeminorm μ x₁.rep x₁.isUnitary x₁.isStronglyContinuous f = 0 := by
    rw [IsUnitarilyEquivRep.repCStarSeminorm_eq μ (isUnitarilyEquivRep_pontryaginToUnitaryDual χ₁)
      _ _ (isUnitary_charRep χ₁) (isStronglyContinuousRep_charRep χ₁) f, repCStarSeminorm_def]
    have hop : integratedRep μ (charRep χ₁) (isUnitary_charRep χ₁)
        (isStronglyContinuousRep_charRep χ₁) f = 0 := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      rw [integratedRep_toLp_apply, zero_apply]
      have hsum : ∫ g : G, (f₀ g) • charRep χ₁ g z ∂Measure.count = ∑ g : G, (χ₁ g : ℂ) * z := by
        rw [integral_fintype (.of_finite)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        change (Measure.count : Measure G).real {g} • ((1 : ℂ) • charRep χ₁ g z) = (χ₁ g : ℂ) * z
        simp [charRep_apply, Measure.real]
      rw [hsum, ← Finset.sum_mul]
      have huniv : (Finset.univ : Finset G) = {1, g₁} := by
        ext g; simpa using hg_cases g
      have h1g1 : (1 : G) ≠ g₁ := fun heq ↦ h10 (by
        simpa [g₁] using (congrArg Multiplicative.toAdd heq).symm)
      rw [huniv, Finset.sum_pair h1g1, map_one, Circle.coe_one, hχ₁_g₁]
      ring
    rw [hop, norm_zero]
  exact ⟨e, x₁, f, abelianDualPontryaginHomeomorph_trivial, hne, hall,
    htriv_norm, hx₁_norm⟩

end Witnesses

end PaperLib.RepresentationTheory.FellUnitaryDualTop
