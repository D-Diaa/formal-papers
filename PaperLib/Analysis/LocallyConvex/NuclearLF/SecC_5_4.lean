module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.Holomorphic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.Meromorphic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.StrongDualComplete
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.VectorIntegral
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Meromorphic.Identity

/-!
# Vector-Valued Residue, Removable Singularity, and Identity Theorems

This module establishes the three main complex-analytic theorems for functions
$f : \mathbb{C} \to E$ taking values in a Hausdorff quasi-complete locally convex complex
topological vector space $E$:

1. **Vector-valued Residue Theorem**: for a null-homologous contour cycle $\Gamma$ in an open set
   $\Omega \subseteq \mathbb{C}$ avoiding the singularities of a meromorphic function $f$,
   $$(2\pi i)^{-1} \int_\Gamma f(z)\,dz = \sum_{\xi_0} n(\Gamma, \xi_0)\,\mathrm{Res}_{\xi_0}(f),$$
   proved in finite-pole, relatively closed discrete, singular-set, full-domain, $\mathbb{C}$-linear
   operator, and small-circle forms.
2. **Vector-valued Removable Singularity Theorem**: a holomorphic function on $\Omega \setminus Z$
   (with $Z$ relatively closed and discrete in $\Omega$) that is locally von Neumann bounded—or
   equivalently weakly locally bounded by Mackey's theorem—near every point of $\Omega$ extends
   uniquely to a holomorphic function on $\Omega$.
3. **Vector-valued Identity Theorem**: two meromorphic functions on a connected open set
   $\Omega \subseteq \mathbb{C}$ agreeing on a nonempty open disc (or a punctured neighborhood of a
   point in $\Omega$) coincide off the union of their singular sets, without requiring
   quasi-completeness.

Concrete non-vacuity and hypothesis-sharpness witnesses are included on tempered distributions
`StrongDual ℂ (SchwartzMap ℝ ℂ)` and on the non-normable Fréchet sequence space `ℕ → ℂ` (including a
meromorphic function with infinitely many discrete poles).

## Main declarations

- Topological shrinking for null-homologous cycles:
  `LocallyConvex.windingSupportUnionTrace`,
  `LocallyConvex.mem_windingSupportUnionTrace_iff`,
  `LocallyConvex.windingSupportUnionTrace_subset`,
  `LocallyConvex.isCompact_windingSupportUnionTrace`,
  `LocallyConvex.exists_relativelyCompact_open_of_isNullHomologous`,
  `LocallyConvex.finite_inter_windingNumber_ne_zero`,
  `LocallyConvex.finite_support_windingNumber_smul_vectorResidue`.
- Vector-valued Residue Theorem:
  `LocallyConvex.vectorResidueTheorem_finset`,
  `LocallyConvex.vectorResidueTheorem_of_isClosedDiscreteIn`,
  `LocallyConvex.vectorResidueTheorem`,
  `LocallyConvex.vectorResidueTheorem_sum_domain`,
  `LocallyConvex.normalizedCycleIntegralLinearMap`,
  `LocallyConvex.weightedResidueSumLinearMap`,
  `LocallyConvex.vectorResidueTheorem_linearMap`,
  `LocallyConvex.vectorResidue_eq_circleIntegral`.
- Vector-valued Removable Singularity Theorem:
  `LocallyConvex.removableSingularity_exists_and_unique`,
  `LocallyConvex.existsUnique_holomorphic_extension_subtype`,
  `LocallyConvex.removableSingularity_of_forall_strongDual_bddAbove`.
- Vector-valued Identity Theorem:
  `LocallyConvex.vectorIdentityTheorem_meromorphic_of_eventuallyEq_nhdsNE`,
  `LocallyConvex.vectorIdentityTheorem_meromorphic`,
  `LocallyConvex.vectorIdentityTheorem_holomorphic`.
- Intended-domain non-vacuity and hypothesis-sharpness witnesses:
  `LocallyConvex.witness_residueTheorem_temperedDistributions`,
  `LocallyConvex.witness_removableSingularity_temperedDistributions`,
  `LocallyConvex.witness_identityTheorem_temperedDistributions`,
  `LocallyConvex.witness_residueTheorem_seqSpace_infinitePoles`,
  `LocallyConvex.counterexample_identityTheorem_disconnected`,
  `LocallyConvex.counterexample_removableSingularity_unbounded`,
  `LocallyConvex.counterexample_residueTheorem_not_nullHomologous`.
-/

public section

open Bornology Filter Metric Set Topology
open scoped Real

namespace LocallyConvex

/-! ### Internal arithmetic and holomorphic helpers -/

section InternalHelpers

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma vectorHolomorphicOn_inv_smul_const {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (v : E) :
    VectorHolomorphicOn (fun z : ℂ ↦ z⁻¹ • v) ((Set.univ : Set ℂ) \ {0}) := fun _ hz ↦
  (HasComplexDerivAt.smul_const (hasDerivAt_inv hz.2) v).complexDifferentiableAt

private lemma hasComplexDerivAt_pi_nat {g : ℂ → ℕ → ℂ} {g' : ℕ → ℂ} {z₀ : ℂ}
    (hg : ∀ n : ℕ, HasDerivAt (fun z ↦ g z n) (g' n) z₀) :
    HasComplexDerivAt g g' z₀ := by
  rw [hasComplexDerivAt_iff, tendsto_pi_nhds]
  intro n
  exact hasComplexDerivAt_iff_hasDerivAt.mpr (hg n)

end InternalHelpers

/-! ### Topological shrinking for null-homologous contour cycles -/

section TopologicalShrinking

/-- The union of the nonvanishing locus of the winding number of a contour cycle `Γ` and its
geometric trace `Γ.trace`. -/
noncomputable def windingSupportUnionTrace (Γ : TauCeti.Contour.Cycle) : Set ℂ :=
  {z : ℂ | TauCeti.Contour.Cycle.windingNumber z Γ ≠ 0} ∪ Γ.trace

/-- Membership characterization for `windingSupportUnionTrace`. -/
@[simp]
theorem mem_windingSupportUnionTrace_iff {Γ : TauCeti.Contour.Cycle} {z : ℂ} :
    z ∈ windingSupportUnionTrace Γ ↔
      TauCeti.Contour.Cycle.windingNumber z Γ ≠ 0 ∨ z ∈ Γ.trace := by
  rfl

/-- If a contour cycle `Γ` lies in `Ω` and is null-homologous in `Ω`, then
`windingSupportUnionTrace Γ ⊆ Ω`. -/
theorem windingSupportUnionTrace_subset {Ω : Set ℂ} {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    windingSupportUnionTrace Γ ⊆ Ω := by
  intro z hz
  rcases hz with hwind | htr
  · by_contra hzΩ
    exact hwind (TauCeti.Contour.Cycle.isNullHomologous_iff.mp hnull z hzΩ)
  · exact TauCeti.Contour.Cycle.isIn_iff.mp hΓΩ htr

/-- For every contour cycle `Γ`, the set `windingSupportUnionTrace Γ` is compact. -/
theorem isCompact_windingSupportUnionTrace (Γ : TauCeti.Contour.Cycle) :
    IsCompact (windingSupportUnionTrace Γ) := by
  have hcompl_eq :
      (windingSupportUnionTrace Γ)ᶜ =
        Subtype.val ''
          {w : {z : ℂ // z ∉ Γ.trace} | TauCeti.Contour.Cycle.windingNumber w.1 Γ = 0} := by
    ext z
    simp only [mem_compl_iff, mem_windingSupportUnionTrace_iff, not_or, not_not, mem_image,
      mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨hw, ht⟩
      exact ⟨z, ht, hw, rfl⟩
    · rintro ⟨w, ht, hw, rfl⟩
      exact ⟨hw, ht⟩
  have hcompl_open : IsOpen (windingSupportUnionTrace Γ)ᶜ := by
    rw [hcompl_eq]
    have htrace_compl_open : IsOpen (Γ.trace)ᶜ := Γ.isCompact_trace.isClosed.isOpen_compl
    exact htrace_compl_open.isOpenMap_subtype_val _
      ((TauCeti.Contour.Cycle.isLocallyConstant_windingNumber Γ).isOpen_fiber 0)
  have hclosed : IsClosed (windingSupportUnionTrace Γ) := isOpen_compl_iff.mp hcompl_open
  obtain ⟨K, hK_compact, hK_good⟩ :=
    Filter.mem_cocompact.mp (TauCeti.Contour.Cycle.windingNumber_eventually_zero_cocompact Γ)
  have hsub : windingSupportUnionTrace Γ ⊆ K := by
    intro z hz
    by_contra hzK
    rcases hz with hwind | htr
    · exact hwind (hK_good hzK).2
    · exact (hK_good hzK).1 htr
  exact hK_compact.of_isClosed_subset hclosed hsub

/-- Every contour cycle `Γ` that is null-homologous in an open set `Ω ⊆ ℂ` admits a relatively
compact open neighborhood `U` of `windingSupportUnionTrace Γ` with `closure U ⊆ Ω`, in which `Γ`
remains contained and null-homologous. -/
theorem exists_relativelyCompact_open_of_isNullHomologous {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {Γ : TauCeti.Contour.Cycle} (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    ∃ U : Set ℂ, IsOpen U ∧ windingSupportUnionTrace Γ ⊆ U ∧ closure U ⊆ Ω ∧
      IsCompact (closure U) ∧ Γ.IsIn U ∧ Γ.IsNullHomologous U := by
  obtain ⟨U, hU_open, hKU, hclU_sub, hclU_compact⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_windingSupportUnionTrace Γ) hΩ
      (windingSupportUnionTrace_subset hΓΩ hnull)
  refine ⟨U, hU_open, hKU, hclU_sub, hclU_compact, ?_, ?_⟩
  · exact TauCeti.Contour.Cycle.isIn_iff.mpr
      (fun z hz ↦ hKU (mem_windingSupportUnionTrace_iff.mpr (Or.inr hz)))
  · rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro z hzU
    by_contra hwind
    exact hzU (hKU (mem_windingSupportUnionTrace_iff.mpr (Or.inl hwind)))

/-- A relatively closed discrete subset `D` of an open set `Ω` contains only finitely many points
about which a cycle null-homologous in `Ω` has nonzero winding number. -/
theorem finite_inter_windingNumber_ne_zero {Ω D : Set ℂ} (hD : IsClosedDiscreteIn D Ω)
    {Γ : TauCeti.Contour.Cycle} (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    {ξ₀ ∈ D | TauCeti.Contour.Cycle.windingNumber ξ₀ Γ ≠ 0}.Finite := by
  have hfin : (D ∩ windingSupportUnionTrace Γ).Finite :=
    hD.finite_inter_isCompact (isCompact_windingSupportUnionTrace Γ)
      (windingSupportUnionTrace_subset hΓΩ hnull)
  exact hfin.subset fun ξ₀ hξ₀ ↦ ⟨hξ₀.1, mem_windingSupportUnionTrace_iff.mpr (Or.inl hξ₀.2)⟩

/-- For any relatively closed discrete subset `D` of `Ω` and any cycle `Γ` null-homologous in `Ω`,
only finitely many terms `windingNumber ξ₀ Γ • vectorResidue f ξ₀` (`ξ₀ ∈ D`) are nonzero. -/
theorem finite_support_windingNumber_smul_vectorResidue {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {Ω D : Set ℂ} (hD : IsClosedDiscreteIn D Ω) (f : ℂ → E)
    {Γ : TauCeti.Contour.Cycle} (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    {ξ₀ ∈ D | TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀ ≠ 0}.Finite :=
  (finite_inter_windingNumber_ne_zero hD hΓΩ hnull).subset fun ξ₀ hξ₀ ↦
    ⟨hξ₀.1, fun hzero ↦ hξ₀.2 (by rw [hzero, zero_smul])⟩

end TopologicalShrinking

/-! ### Vector-valued Residue Theorem -/

section VectorResidueTheorem

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Vector-valued Residue Theorem (finite singular set form)**: for `f : ℂ → E` holomorphic on
`Ω \ S` and meromorphic at each `s ∈ S ∩ Ω`, and a cycle `Γ` null-homologous in `Ω` avoiding `S`,
the normalized vector-valued cycle integral equals the winding-weighted finite sum of residues. -/
theorem vectorResidueTheorem_finset [QuasiCompleteSpace ℂ E] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {S : Finset ℂ} {f : ℂ → E} (hf_hol : VectorHolomorphicOn f (Ω \ (S : Set ℂ)))
    (hf_mero : ∀ s ∈ S, s ∈ Ω → VectorMeromorphicAt f s)
    {Γ : TauCeti.Contour.Cycle} (hΓΩ : Γ.IsIn Ω) (hoff : ∀ s ∈ S, s ∉ Γ.trace)
    (hnull : Γ.IsNullHomologous Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ =
      ∑ s ∈ S, TauCeti.Contour.Cycle.windingNumber s Γ • vectorResidue f s := by
  have htrace_sub : Γ.trace ⊆ Ω \ (S : Set ℂ) := fun z hz ↦
    ⟨TauCeti.Contour.Cycle.isIn_iff.mp hΓΩ hz, fun hzS ↦ hoff z (Finset.mem_coe.mp hzS) hz⟩
  have hf_cont : ContinuousOn f Γ.trace := hf_hol.continuousOn.mono htrace_sub
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  rw [map_smul, apply_vectorCycleIntegral hf_cont φ, map_sum,
    TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous hΩ
      (hf_hol.isWeaklyHolomorphicOn φ)
      (fun s hs hsΩ ↦ (hf_mero s hs hsΩ).comp_strongDual φ) hΓΩ hoff hnull,
    smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_smul, smul_eq_mul]
  by_cases hsΩ : s ∈ Ω
  · rw [apply_vectorResidue (hf_mero s hs hsΩ) φ]
  · rw [TauCeti.Contour.Cycle.isNullHomologous_iff.mp hnull s hsΩ, zero_mul, zero_mul]

/-- **Vector-valued Residue Theorem (relatively closed discrete singular set form)**: for a
relatively closed discrete subset `D ⊆ Ω`, a function `f : ℂ → E` meromorphic on `Ω` and
holomorphic on `Ω \ D`, and a cycle `Γ` null-homologous in `Ω` disjoint from `D`, the normalized
vector cycle integral equals the (finitely supported) winding-weighted residue sum over `D`. -/
theorem vectorResidueTheorem_of_isClosedDiscreteIn [QuasiCompleteSpace ℂ E] {Ω D : Set ℂ}
    (hΩ : IsOpen Ω) (hD : IsClosedDiscreteIn D Ω) {f : ℂ → E}
    (hf_hol : VectorHolomorphicOn f (Ω \ D)) (hf_mero : VectorMeromorphicOn f Ω)
    {Γ : TauCeti.Contour.Cycle} (hΓΩ : Γ.IsIn Ω) (hoff : Disjoint D Γ.trace)
    (hnull : Γ.IsNullHomologous Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ =
      ∑ᶠ ξ₀ ∈ D, TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀ := by
  obtain ⟨U, hU_open, hKU, hclU_sub, hclU_compact, hΓU, hnullU⟩ :=
    exists_relativelyCompact_open_of_isNullHomologous hΩ hΓΩ hnull
  have hfin : (D ∩ closure U).Finite := hD.finite_inter_isCompact hclU_compact hclU_sub
  let S : Finset ℂ := hfin.toFinset
  have hUS_sub : U \ (S : Set ℂ) ⊆ Ω \ D := fun z hz ↦
    ⟨hclU_sub (subset_closure hz.1), fun hzD ↦
      hz.2 (Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ⟨hzD, subset_closure hz.1⟩))⟩
  have hfinset := vectorResidueTheorem_finset hU_open (hf_hol.mono hUS_sub)
    (fun s _ hsU ↦ vectorMeromorphicOn_iff.mp hf_mero s (hclU_sub (subset_closure hsU))) hΓU
    (fun s hs ↦ Set.disjoint_left.mp hoff (hfin.mem_toFinset.mp hs).1) hnullU
  rw [hfinset]
  symm
  refine finsum_mem_eq_sum_of_subset
    (fun ξ₀ ↦ TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀) ?_ ?_
  · intro ξ₀ hξ₀
    have hwind : TauCeti.Contour.Cycle.windingNumber ξ₀ Γ ≠ 0 := by
      intro hzero
      exact hξ₀.2 (by dsimp only; rw [hzero, zero_smul])
    exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr
      ⟨hξ₀.1, subset_closure (hKU (mem_windingSupportUnionTrace_iff.mpr (Or.inl hwind)))⟩)
  · intro ξ₀ hξ₀
    exact (hfin.mem_toFinset.mp (Finset.mem_coe.mp hξ₀)).1

/-- **Vector-valued Residue Theorem (canonical singular set form)**: for `f : ℂ → E` meromorphic on
an open set `Ω` and holomorphic at every point of `Γ.trace`, where `Γ` is null-homologous in `Ω`,
the normalized vector cycle integral equals the winding-weighted residue sum over
`vectorSingularSet f Ω`. -/
theorem vectorResidueTheorem [QuasiCompleteSpace ℂ E] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → E} (hf_mero : VectorMeromorphicOn f Ω) {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hoff : ∀ z ∈ Γ.trace, VectorHolomorphicAt f z)
    (hnull : Γ.IsNullHomologous Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ =
      ∑ᶠ ξ₀ ∈ vectorSingularSet f Ω,
        TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀ := by
  have hdisj : Disjoint (vectorSingularSet f Ω) Γ.trace :=
    Set.disjoint_left.mpr fun z hsing htr ↦ (mem_vectorSingularSet_iff.mp hsing).2 (hoff z htr)
  exact vectorResidueTheorem_of_isClosedDiscreteIn hΩ hf_mero.isClosedDiscreteIn_vectorSingularSet
    (vectorHolomorphicOn_diff_vectorSingularSet f Ω) hf_mero hΓΩ hdisj hnull

/-- **Vector-valued Residue Theorem (full-domain sum form)**: because `vectorResidue f ξ₀ = 0` at
every point of holomorphy, the winding-weighted residue sum may be indexed over all of `Ω`. -/
theorem vectorResidueTheorem_sum_domain [QuasiCompleteSpace ℂ E] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → E} (hf_mero : VectorMeromorphicOn f Ω) {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hoff : ∀ z ∈ Γ.trace, VectorHolomorphicAt f z)
    (hnull : Γ.IsNullHomologous Ω) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ =
      ∑ᶠ ξ₀ ∈ Ω, TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀ := by
  rw [vectorResidueTheorem hΩ hf_mero hΓΩ hoff hnull]
  let g : ℂ → E := fun ξ₀ ↦ TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀
  have hfin : (vectorSingularSet f Ω ∩ Function.support g).Finite :=
    finite_support_windingNumber_smul_vectorResidue
      hf_mero.isClosedDiscreteIn_vectorSingularSet f hΓΩ hnull
  have hinter : Ω ∩ Function.support g = ↑hfin.toFinset ∩ Function.support g := by
    ext ξ₀
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hfin.mem_toFinset,
      mem_vectorSingularSet_iff, g]
    constructor
    · rintro ⟨hξ₀Ω, hne⟩
      refine ⟨⟨⟨hξ₀Ω, ?_⟩, hne⟩, hne⟩
      intro hhol
      exact hne (by rw [vectorResidue_eq_zero_of_vectorHolomorphicAt hhol, smul_zero])
    · rintro ⟨⟨⟨hξ₀Ω, _⟩, _⟩, hne⟩
      exact ⟨hξ₀Ω, hne⟩
  rw [finsum_mem_eq_sum g hfin, ← finsum_mem_eq_sum_of_inter_support_eq g hinter]

/-- The normalized contour cycle integral `(2πi)⁻¹ • ∮_Γ f(z) dz` as a `ℂ`-linear operator from
`meromorphicOffTraceSubmodule Ω Γ E` to `E`. -/
noncomputable def normalizedCycleIntegralLinearMap [QuasiCompleteSpace ℂ E]
    (Ω : Set ℂ) (Γ : TauCeti.Contour.Cycle) :
    meromorphicOffTraceSubmodule Ω Γ E →ₗ[ℂ] E where
  toFun f := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f.1 Γ
  map_add' f g := by
    have hf : ContinuousOn f.1 Γ.trace := ContinuousOn.of_mem_meromorphicOffTraceSubmodule f.2
    have hg : ContinuousOn g.1 Γ.trace := ContinuousOn.of_mem_meromorphicOffTraceSubmodule g.2
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        vectorCycleIntegral (fun z ↦ f.1 z + g.1 z) Γ = _
    rw [vectorCycleIntegral_add hf hg, smul_add]
  map_smul' c f := by
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        vectorCycleIntegral (fun z ↦ c • f.1 z) Γ = _
    rw [vectorCycleIntegral_const_smul, smul_comm]
    rfl

/-- Evaluation formula for `normalizedCycleIntegralLinearMap`. -/
@[simp]
theorem normalizedCycleIntegralLinearMap_apply [QuasiCompleteSpace ℂ E]
    (Ω : Set ℂ) (Γ : TauCeti.Contour.Cycle) (f : meromorphicOffTraceSubmodule Ω Γ E) :
    normalizedCycleIntegralLinearMap Ω Γ f =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f.1 Γ := by
  rfl

/-- The winding-weighted residue sum `∑ᶠ ξ₀ ∈ Ω, n(Γ, ξ₀) • Res_{ξ₀}(f)` as a `ℂ`-linear operator
from `meromorphicOffTraceSubmodule Ω Γ E` to `E` for a cycle `Γ` null-homologous in open `Ω`. -/
noncomputable def weightedResidueSumLinearMap [QuasiCompleteSpace ℂ E]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    meromorphicOffTraceSubmodule Ω Γ E →ₗ[ℂ] E where
  toFun f := ∑ᶠ ξ₀ ∈ Ω, TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f.1 ξ₀
  map_add' f g := by
    have hfg := mem_meromorphicOffTraceSubmodule_iff.mp (f + g).2
    have hf := mem_meromorphicOffTraceSubmodule_iff.mp f.2
    have hg := mem_meromorphicOffTraceSubmodule_iff.mp g.2
    rw [← vectorResidueTheorem_sum_domain hΩ hfg.1 hΓΩ hfg.2 hnull,
      ← vectorResidueTheorem_sum_domain hΩ hf.1 hΓΩ hf.2 hnull,
      ← vectorResidueTheorem_sum_domain hΩ hg.1 hΓΩ hg.2 hnull]
    exact (normalizedCycleIntegralLinearMap Ω Γ).map_add f g
  map_smul' c f := by
    have hcf := mem_meromorphicOffTraceSubmodule_iff.mp (c • f).2
    have hf := mem_meromorphicOffTraceSubmodule_iff.mp f.2
    rw [← vectorResidueTheorem_sum_domain hΩ hcf.1 hΓΩ hcf.2 hnull,
      ← vectorResidueTheorem_sum_domain hΩ hf.1 hΓΩ hf.2 hnull]
    exact (normalizedCycleIntegralLinearMap Ω Γ).map_smul c f

/-- Evaluation formula for `weightedResidueSumLinearMap`. -/
@[simp]
theorem weightedResidueSumLinearMap_apply [QuasiCompleteSpace ℂ E]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω)
    (f : meromorphicOffTraceSubmodule Ω Γ E) :
    weightedResidueSumLinearMap hΩ hΓΩ hnull f =
      ∑ᶠ ξ₀ ∈ Ω, TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f.1 ξ₀ := by
  rfl

/-- **Vector-valued Residue Theorem (linear-operator form)**: for a cycle `Γ` null-homologous in
an open set `Ω`, the normalized cycle integral and the winding-weighted residue sum coincide as
`ℂ`-linear maps `meromorphicOffTraceSubmodule Ω Γ E →ₗ[ℂ] E`. -/
theorem vectorResidueTheorem_linearMap [QuasiCompleteSpace ℂ E]
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {Γ : TauCeti.Contour.Cycle}
    (hΓΩ : Γ.IsIn Ω) (hnull : Γ.IsNullHomologous Ω) :
    normalizedCycleIntegralLinearMap (E := E) Ω Γ =
      weightedResidueSumLinearMap hΩ hΓΩ hnull := by
  ext f
  have hf := mem_meromorphicOffTraceSubmodule_iff.mp f.2
  exact vectorResidueTheorem_sum_domain hΩ hf.1 hΓΩ hf.2 hnull

/-- **Small-circle integral formula for the vector-valued residue**: if `f : ℂ → E` is meromorphic
at `z₀` and holomorphic on `U \ {z₀}` for an open neighborhood `U` of `closedBall z₀ r` (`r > 0`),
then `vectorResidue f z₀ = (2πi)⁻¹ • vectorCircleIntegral f z₀ r`. -/
theorem vectorResidue_eq_circleIntegral [QuasiCompleteSpace ℂ E] {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall z₀ r ⊆ U)
    (hf_mero : VectorMeromorphicAt f z₀) (hf_hol : VectorHolomorphicOn f (U \ {z₀})) :
    vectorResidue f z₀ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCircleIntegral f z₀ r := by
  let Γ : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle z₀ r
  have htrace : Γ.trace = Metric.sphere z₀ r := by
    simp only [Γ, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hr]
  have hΓU : Γ.IsIn U := TauCeti.Contour.Cycle.isIn_iff.mpr (by
    rw [htrace]
    exact Metric.sphere_subset_closedBall.trans hball)
  have hoff : ∀ s ∈ ({z₀} : Finset ℂ), s ∉ Γ.trace := by
    intro s hs htr
    rw [Finset.mem_singleton.mp hs, htrace, Metric.mem_sphere, dist_self] at htr
    exact hr.ne htr
  have hnull : Γ.IsNullHomologous U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hwU
    have hdist : r < dist w z₀ := by
      by_contra hle
      exact hwU (hball (Metric.mem_closedBall.mpr (not_lt.mp hle)))
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le hdist
  have hf_hol' : VectorHolomorphicOn f (U \ (({z₀} : Finset ℂ) : Set ℂ)) := by
    simpa only [Finset.coe_singleton] using hf_hol
  have hres := vectorResidueTheorem_finset hU hf_hol'
    (fun s hs _ ↦ by rwa [Finset.mem_singleton.mp hs]) hΓU hoff hnull
  have hwind : TauCeti.Contour.Cycle.windingNumber z₀ Γ = 1 :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr)
  have hf_cont : ContinuousOn f (Metric.sphere z₀ |r|) := by
    rw [abs_of_pos hr]
    refine hf_hol.continuousOn.mono fun w hw ↦
      ⟨hball (Metric.sphere_subset_closedBall hw), fun hweq ↦ ?_⟩
    rw [hweq, Metric.mem_sphere, dist_self] at hw
    exact hr.ne hw
  rw [vectorCircleIntegral_eq_vectorCycleIntegral_circleCycle hf_cont]
  simpa only [Finset.sum_singleton, hwind, one_smul] using hres.symm

end VectorResidueTheorem

/-! ### Vector-valued Removable Singularity Theorem -/

section RemovableSingularity

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Vector-valued Removable Singularity Theorem**: if `Z` is relatively closed and discrete in an
open set `Ω ⊆ ℂ`, `f : ℂ → E` is holomorphic on `Ω \ Z`, and `f` is locally von Neumann bounded
near every point of `Ω` (away from `Z`), then `f` extends to a holomorphic function `F` on `Ω`,
and any two holomorphic extensions on `Ω` coincide on `Ω`. -/
theorem removableSingularity_exists_and_unique [QuasiCompleteSpace ℂ E] {Ω Z : Set ℂ}
    (hΩ : IsOpen Ω) (hZ : IsClosedDiscreteIn Z Ω) {f : ℂ → E}
    (hf : VectorHolomorphicOn f (Ω \ Z))
    (hbdd : ∀ ξ₀ ∈ Ω, ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ξ₀ ∈ Metric.ball c r ∧
      Metric.ball c r ⊆ Ω ∧ Bornology.IsVonNBounded ℂ (f '' (Metric.ball c r \ Z))) :
    (∃ F : ℂ → E, VectorHolomorphicOn F Ω ∧ Set.EqOn F f (Ω \ Z)) ∧
      ∀ F₁ F₂ : ℂ → E, VectorHolomorphicOn F₁ Ω → VectorHolomorphicOn F₂ Ω →
        Set.EqOn F₁ f (Ω \ Z) → Set.EqOn F₂ f (Ω \ Z) → Set.EqOn F₁ F₂ Ω := by
  classical
  have huniq : ∀ F₁ F₂ : ℂ → E, VectorHolomorphicOn F₁ Ω → VectorHolomorphicOn F₂ Ω →
      Set.EqOn F₁ f (Ω \ Z) → Set.EqOn F₂ f (Ω \ Z) → Set.EqOn F₁ F₂ Ω :=
    fun F₁ F₂ hF₁ hF₂ h₁ h₂ ↦
      (h₁.trans h₂.symm).of_subset_closure hF₁.continuousOn hF₂.continuousOn
        Set.sdiff_subset (hZ.subset_closure_diff hΩ)
  refine ⟨?_, huniq⟩
  have hloc : ∀ ξ₀ ∈ Z, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball ξ₀ (2 * ρ) ⊆ Ω ∧
      Metric.ball ξ₀ (2 * ρ) ∩ Z ⊆ {ξ₀} ∧
      Bornology.IsVonNBounded ℂ (f '' (Metric.ball ξ₀ (2 * ρ) \ {ξ₀})) := by
    intro ξ₀ hξ₀Z
    have hξ₀Ω : ξ₀ ∈ Ω := hZ.subset_domain hξ₀Z
    obtain ⟨c, r, _, hξ₀_ball, hballΩ, hball_bdd⟩ := hbdd ξ₀ hξ₀Ω
    obtain ⟨r₁, hr₁, _, hr₁Z⟩ := hZ.exists_closedBall_inter_subset_singleton hΩ hξ₀Ω
    obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
      Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hξ₀_ball)
    let ρ : ℝ := min r₁ r₂ / 3
    have hρ_pos : 0 < ρ := by positivity
    have h2ρ_lt_r₁ : 2 * ρ < r₁ := by
      have : 2 * ρ ≤ 2 * (r₁ / 3) := by
        dsimp [ρ]
        linarith [min_le_left r₁ r₂]
      linarith
    have h2ρ_lt_r₂ : 2 * ρ < r₂ := by
      have : 2 * ρ ≤ 2 * (r₂ / 3) := by
        dsimp [ρ]
        linarith [min_le_right r₁ r₂]
      linarith
    have hsub_r₂ : Metric.ball ξ₀ (2 * ρ) ⊆ Metric.ball c r :=
      (Metric.ball_subset_ball h2ρ_lt_r₂.le).trans hr₂_sub
    have hsub_r₁ : Metric.ball ξ₀ (2 * ρ) ⊆ Metric.closedBall ξ₀ r₁ :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h2ρ_lt_r₁.le)
    have hZinter : Metric.ball ξ₀ (2 * ρ) ∩ Z ⊆ {ξ₀} :=
      (inter_subset_inter_left Z hsub_r₁).trans hr₁Z
    refine ⟨ρ, hρ_pos, hsub_r₂.trans hballΩ, hZinter, hball_bdd.subset ?_⟩
    refine Set.image_mono fun z hz ↦ ⟨hsub_r₂ hz.1, fun hzZ ↦ hz.2 (hZinter ⟨hz.1, hzZ⟩)⟩
  let rad : ℂ → ℝ := fun ξ₀ ↦ if h : ξ₀ ∈ Z then (hloc ξ₀ h).choose else 1
  let F : ℂ → E := fun z ↦
    if z ∈ Z then
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        vectorCircleIntegral (fun w ↦ (w - z)⁻¹ • f w) z (rad z)
    else f z
  have hEqOn : Set.EqOn F f (Ω \ Z) := fun z hz ↦ by
    simp only [F, ite_eq_right hz.2]
  refine ⟨F, vectorHolomorphicOn_of_isWeaklyHolomorphicOn hΩ fun φ ξ₀ hξ₀Ω ↦ ?_, hEqOn⟩
  by_cases hξ₀Z : ξ₀ ∈ Z
  · have hspec := (hloc ξ₀ hξ₀Z).choose_spec
    have hrad_eq : rad ξ₀ = (hloc ξ₀ hξ₀Z).choose := dite_eq_left hξ₀Z
    set ρ : ℝ := rad ξ₀
    have hρ : 0 < ρ := by rw [← hrad_eq] at hspec; exact hspec.1
    have hballΩ : Metric.ball ξ₀ (2 * ρ) ⊆ Ω := by rw [← hrad_eq] at hspec; exact hspec.2.1
    have hballZ : Metric.ball ξ₀ (2 * ρ) ∩ Z ⊆ {ξ₀} := by
      rw [← hrad_eq] at hspec; exact hspec.2.2.1
    have hball_bdd : Bornology.IsVonNBounded ℂ (f '' (Metric.ball ξ₀ (2 * ρ) \ {ξ₀})) := by
      rw [← hrad_eq] at hspec; exact hspec.2.2.2
    have hdiff_sub : Metric.ball ξ₀ (2 * ρ) \ {ξ₀} ⊆ Ω \ Z := fun z hz ↦
      ⟨hballΩ hz.1, fun hzZ ↦ hz.2 (hballZ ⟨hz.1, hzZ⟩)⟩
    have hφ_bdd : BddAbove ((norm ∘ fun z ↦ φ (f z)) '' (Metric.ball ξ₀ (2 * ρ) \ {ξ₀})) := by
      have hbd : IsBounded (φ '' (f '' (Metric.ball ξ₀ (2 * ρ) \ {ξ₀}))) :=
        Bornology.isVonNBounded_iff_forall_strongDual_isBounded.mp hball_bdd φ
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
      refine ⟨C, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hC (φ (f z)) ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
    let g : ℂ → ℂ := Function.update (fun z ↦ φ (f z)) ξ₀ (limUnder (𝓝[≠] ξ₀) (fun z ↦ φ (f z)))
    have hg_diff : DifferentiableOn ℂ g (Metric.ball ξ₀ (2 * ρ)) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove
        (Metric.ball_mem_nhds ξ₀ (show 0 < 2 * ρ by linarith))
        ((hf.isWeaklyHolomorphicOn φ).mono hdiff_sub) hφ_bdd
    have hcb : Metric.closedBall ξ₀ ρ ⊆ Metric.ball ξ₀ (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    have hg_cauchy :
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(ξ₀, ρ), (w - ξ₀)⁻¹ • g w = g ξ₀ :=
      (hg_diff.diffContOnCl_ball hcb).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
        (Metric.mem_ball_self hρ)
    have hsph_sub : Metric.sphere ξ₀ ρ ⊆ Metric.ball ξ₀ (2 * ρ) \ {ξ₀} := fun w hw ↦
      ⟨hcb (Metric.sphere_subset_closedBall hw), fun hweq ↦ by
        rw [hweq, Metric.mem_sphere, dist_self] at hw
        exact hρ.ne hw⟩
    have hker_cont : ContinuousOn (fun w ↦ (w - ξ₀)⁻¹ • f w) (Metric.sphere ξ₀ |ρ|) := by
      rw [abs_of_pos hρ]
      refine ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦ ?_).smul
        (hf.continuousOn.mono (hsph_sub.trans hdiff_sub))
      exact sub_ne_zero.mpr (hsph_sub hw).2
    have hF_val : φ (F ξ₀) = g ξ₀ := by
      have hFξ : F ξ₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          vectorCircleIntegral (fun w ↦ (w - ξ₀)⁻¹ • f w) ξ₀ ρ := by
        simp only [F, ite_eq_left hξ₀Z, ρ]
      rw [hFξ, map_smul, apply_vectorCircleIntegral hker_cont φ, ← hg_cauchy]
      congr 1
      refine circleIntegral.integral_congr hρ.le fun w hw ↦ ?_
      have hw_ne : w ≠ ξ₀ := (hsph_sub hw).2
      simp only [map_smul, g, Function.update_of_ne hw_ne]
    have hEq_ball : (fun z ↦ φ (F z)) =ᶠ[𝓝 ξ₀] g := by
      refine eventuallyEq_of_mem
        (Metric.ball_mem_nhds ξ₀ (show 0 < 2 * ρ by linarith)) fun z hz ↦ ?_
      by_cases hzeq : z = ξ₀
      · subst hzeq
        exact hF_val
      · have hzZ : z ∉ Z := fun hzZ ↦ hzeq (hballZ ⟨hz, hzZ⟩)
        simp only [F, ite_eq_right hzZ, g, Function.update_of_ne hzeq]
    exact ((hg_diff.differentiableAt
      (Metric.ball_mem_nhds ξ₀ (show 0 < 2 * ρ by linarith))).congr_of_eventuallyEq
      hEq_ball).differentiableWithinAt
  · have hopen_diff : IsOpen (Ω \ Z) := hZ.isOpen_diff hΩ
    have hnhds : Ω \ Z ∈ 𝓝 ξ₀ := hopen_diff.mem_nhds ⟨hξ₀Ω, hξ₀Z⟩
    have hdiff_f : DifferentiableAt ℂ (fun z ↦ φ (f z)) ξ₀ :=
      (hf.isWeaklyHolomorphicOn φ).differentiableAt hnhds
    exact (hdiff_f.congr_of_eventuallyEq
      (eventuallyEq_of_mem hnhds fun z hz ↦ congrArg φ (hEqOn hz))).differentiableWithinAt

/-- Subtype `∃!` formulation of the vector-valued removable singularity theorem on `Ω → E`. -/
theorem existsUnique_holomorphic_extension_subtype [QuasiCompleteSpace ℂ E] {Ω Z : Set ℂ}
    (hΩ : IsOpen Ω) (hZ : IsClosedDiscreteIn Z Ω) {f : ℂ → E}
    (hf : VectorHolomorphicOn f (Ω \ Z))
    (hbdd : ∀ ξ₀ ∈ Ω, ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ξ₀ ∈ Metric.ball c r ∧
      Metric.ball c r ⊆ Ω ∧ Bornology.IsVonNBounded ℂ (f '' (Metric.ball c r \ Z))) :
    ∃! F : Ω → E,
      VectorHolomorphicOn (Function.extend Subtype.val F 0) Ω ∧
        ∀ z : Ω, z.1 ∉ Z → F z = f z.1 := by
  obtain ⟨⟨F₀, hF₀_hol, hF₀_eq⟩, huniq⟩ :=
    removableSingularity_exists_and_unique hΩ hZ hf hbdd
  refine ⟨fun z : Ω ↦ F₀ z.1, ⟨?_, fun z hz ↦ hF₀_eq ⟨z.2, hz⟩⟩, ?_⟩
  · refine hF₀_hol.congr hΩ fun z hz ↦ ?_
    exact Subtype.val_injective.extend_apply (fun w : Ω ↦ F₀ w.1) 0 ⟨z, hz⟩
  · rintro F₁ ⟨hF₁_hol, hF₁_eq⟩
    have hEq_ext : Set.EqOn (Function.extend Subtype.val F₁ 0) f (Ω \ Z) := fun z hz ↦ by
      rw [Subtype.val_injective.extend_apply F₁ 0 ⟨z, hz.1⟩]
      exact hF₁_eq ⟨z, hz.1⟩ hz.2
    have hEq_Ω := huniq (Function.extend Subtype.val F₁ 0) F₀ hF₁_hol hF₀_hol hEq_ext hF₀_eq
    funext z
    have hz_eq := hEq_Ω z.2
    rwa [Subtype.val_injective.extend_apply F₁ 0 z] at hz_eq

/-- Weak-boundedness form of the vector-valued removable singularity theorem: by Mackey's dual
boundedness theorem, local scalar boundedness of `φ ∘ f` for every `φ ∈ E'` suffices for a unique
holomorphic extension across `Z`. -/
theorem removableSingularity_of_forall_strongDual_bddAbove [QuasiCompleteSpace ℂ E]
    {Ω Z : Set ℂ} (hΩ : IsOpen Ω) (hZ : IsClosedDiscreteIn Z Ω) {f : ℂ → E}
    (hf : VectorHolomorphicOn f (Ω \ Z))
    (hbdd : ∀ ξ₀ ∈ Ω, ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ξ₀ ∈ Metric.ball c r ∧
      Metric.ball c r ⊆ Ω ∧
      ∀ φ : StrongDual ℂ E, Bornology.IsBounded ((fun z ↦ φ (f z)) '' (Metric.ball c r \ Z))) :
    (∃ F : ℂ → E, VectorHolomorphicOn F Ω ∧ Set.EqOn F f (Ω \ Z)) ∧
      ∀ F₁ F₂ : ℂ → E, VectorHolomorphicOn F₁ Ω → VectorHolomorphicOn F₂ Ω →
        Set.EqOn F₁ f (Ω \ Z) → Set.EqOn F₂ f (Ω \ Z) → Set.EqOn F₁ F₂ Ω := by
  refine removableSingularity_exists_and_unique hΩ hZ hf fun ξ₀ hξ₀ ↦ ?_
  obtain ⟨c, r, hr, hξ₀_ball, hballΩ, hweak⟩ := hbdd ξ₀ hξ₀
  refine ⟨c, r, hr, hξ₀_ball, hballΩ,
    Bornology.isVonNBounded_iff_forall_strongDual_isBounded.mpr fun φ ↦ ?_⟩
  simpa only [← Set.image_comp, Function.comp_def] using hweak φ

end RemovableSingularity

/-! ### Vector-valued Identity Theorem -/

section VectorIdentityTheorem

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Vector-valued Identity Theorem (punctured-germ form)**: two meromorphic functions on a
connected open set `Ω ⊆ ℂ` taking values in a Hausdorff locally convex complex TVS `E` that agree
on a punctured neighborhood of some `c ∈ Ω` agree everywhere on `Ω \ (D₁ ∪ D₂)`. -/
theorem vectorIdentityTheorem_meromorphic_of_eventuallyEq_nhdsNE
    {Ω D₁ D₂ : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hD₁ : IsClosedDiscreteIn D₁ Ω) (hD₂ : IsClosedDiscreteIn D₂ Ω)
    {f₁ f₂ : ℂ → E} (hf₁_mero : VectorMeromorphicOn f₁ Ω)
    (hf₂_mero : VectorMeromorphicOn f₂ Ω)
    (hf₁_hol : VectorHolomorphicOn f₁ (Ω \ D₁))
    (hf₂_hol : VectorHolomorphicOn f₂ (Ω \ D₂))
    {c : ℂ} (hc : c ∈ Ω) (heq : f₁ =ᶠ[𝓝[≠] c] f₂) :
    Set.EqOn f₁ f₂ (Ω \ (D₁ ∪ D₂)) := by
  intro z hz
  have hzΩ : z ∈ Ω := hz.1
  have hzD₁ : z ∉ D₁ := fun h ↦ hz.2 (Or.inl h)
  have hzD₂ : z ∉ D₂ := fun h ↦ hz.2 (Or.inr h)
  refine eq_iff_forall_strongDual_eq.mpr fun φ ↦ ?_
  have hgerm_c : (fun w ↦ φ (f₁ w)) =ᶠ[𝓝[≠] c] fun w ↦ φ (f₂ w) :=
    heq.mono fun _ hw ↦ congrArg φ hw
  have hgerm_z : (fun w ↦ φ (f₁ w)) =ᶠ[𝓝[≠] z] fun w ↦ φ (f₂ w) :=
    (hf₁_mero.comp_strongDual φ).eventuallyEq_of_isPreconnected
      (hf₂_mero.comp_strongDual φ) hΩ_conn hc hzΩ hgerm_c
  have hcont₁ : ContinuousAt (fun w ↦ φ (f₁ w)) z :=
    ((hf₁_hol.isWeaklyHolomorphicOn φ).differentiableAt
      ((hD₁.isOpen_diff hΩ_open).mem_nhds ⟨hzΩ, hzD₁⟩)).continuousAt
  have hcont₂ : ContinuousAt (fun w ↦ φ (f₂ w)) z :=
    ((hf₂_hol.isWeaklyHolomorphicOn φ).differentiableAt
      ((hD₂.isOpen_diff hΩ_open).mem_nhds ⟨hzΩ, hzD₂⟩)).continuousAt
  exact tendsto_nhds_unique_of_eventuallyEq
    (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
    (hcont₂.tendsto.mono_left nhdsWithin_le_nhds) hgerm_z

/-- **Vector-valued Identity Theorem (open-disc form)**: two meromorphic functions `(f₁, D₁)` and
`(f₂, D₂)` on a connected open set `Ω ⊆ ℂ` agreeing on a nonempty open disc
`ball c r ⊆ Ω \ (D₁ ∪ D₂)` coincide everywhere on `Ω \ (D₁ ∪ D₂)`. -/
theorem vectorIdentityTheorem_meromorphic
    {Ω D₁ D₂ : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hD₁ : IsClosedDiscreteIn D₁ Ω) (hD₂ : IsClosedDiscreteIn D₂ Ω)
    {f₁ f₂ : ℂ → E} (hf₁_mero : VectorMeromorphicOn f₁ Ω)
    (hf₂_mero : VectorMeromorphicOn f₂ Ω)
    (hf₁_hol : VectorHolomorphicOn f₁ (Ω \ D₁))
    (hf₂_hol : VectorHolomorphicOn f₂ (Ω \ D₂))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ Ω \ (D₁ ∪ D₂))
    (heq : Set.EqOn f₁ f₂ (Metric.ball c r)) :
    Set.EqOn f₁ f₂ (Ω \ (D₁ ∪ D₂)) :=
  vectorIdentityTheorem_meromorphic_of_eventuallyEq_nhdsNE hΩ_open hΩ_conn hD₁ hD₂
    hf₁_mero hf₂_mero hf₁_hol hf₂_hol (hball (Metric.mem_ball_self hr)).1
    (eventuallyEq_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr)) heq)

/-- **Vector-valued Identity Theorem (holomorphic specialization)**: two holomorphic functions on a
connected open set `Ω ⊆ ℂ` agreeing on a nonempty open disc inside `Ω` coincide on all of `Ω`. -/
theorem vectorIdentityTheorem_holomorphic
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {f₁ f₂ : ℂ → E} (hf₁ : VectorHolomorphicOn f₁ Ω) (hf₂ : VectorHolomorphicOn f₂ Ω)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ Ω)
    (heq : Set.EqOn f₁ f₂ (Metric.ball c r)) :
    Set.EqOn f₁ f₂ Ω := by
  have hres := vectorIdentityTheorem_meromorphic hΩ_open hΩ_conn
    (isClosedDiscreteIn_empty Ω) (isClosedDiscreteIn_empty Ω)
    (hf₁.vectorMeromorphicOn hΩ_open) (hf₂.vectorMeromorphicOn hΩ_open)
    (by simpa only [Set.sdiff_empty] using hf₁)
    (by simpa only [Set.sdiff_empty] using hf₂)
    hr (by simpa only [Set.union_empty, Set.sdiff_empty] using hball) heq
  simpa only [Set.union_empty, Set.sdiff_empty] using hres

end VectorIdentityTheorem

/-! ### Concrete intended-domain non-vacuity and hypothesis-sharpness witnesses -/

section ConcreteWitnesses

/-- Non-vacuity witness for the vector-valued residue theorem on the space of complex tempered
distributions `StrongDual ℂ (SchwartzMap ℝ ℂ)`: integrating `z ↦ z⁻¹ • δ₀` around the unit circle
recovers the nonzero Dirac distribution `schwartzDiracZero`. -/
theorem witness_residueTheorem_temperedDistributions :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        vectorCycleIntegral (fun z : ℂ ↦ z⁻¹ • schwartzDiracZero)
          (TauCeti.Contour.circleCycle 0 1) = schwartzDiracZero ∧
      schwartzDiracZero ≠ 0 := by
  have _ : QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ)) :=
    strongDual_schwartzMap_quasiCompleteSpace
  refine ⟨?_, schwartzDiracZero_ne_zero⟩
  have hf_hol : VectorHolomorphicOn (fun z : ℂ ↦ z⁻¹ • schwartzDiracZero)
      ((Set.univ : Set ℂ) \ (({0} : Finset ℂ) : Set ℂ)) := by
    simpa only [Finset.coe_singleton] using vectorHolomorphicOn_inv_smul_const schwartzDiracZero
  have hf_mero : ∀ s ∈ ({0} : Finset ℂ), s ∈ (Set.univ : Set ℂ) →
      VectorMeromorphicAt (fun z : ℂ ↦ z⁻¹ • schwartzDiracZero) s := by
    intro s hs _
    rw [Finset.mem_singleton.mp hs]
    simpa only [sub_zero] using vectorMeromorphicAt_inv_sub_smul_const schwartzDiracZero 0 0
  have hoff : ∀ s ∈ ({0} : Finset ℂ), s ∉ (TauCeti.Contour.circleCycle 0 1).trace := by
    intro s hs htr
    rw [Finset.mem_singleton.mp hs, TauCeti.Contour.Cycle.trace_circleCycle, abs_one,
      Metric.mem_sphere, dist_self] at htr
    exact zero_ne_one htr
  have hres := vectorResidueTheorem_finset isOpen_univ hf_hol hf_mero
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff
    (TauCeti.Contour.Cycle.isNullHomologous_univ _)
  have hwind : TauCeti.Contour.Cycle.windingNumber 0 (TauCeti.Contour.circleCycle 0 1) = 1 :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp)
  have hpole : vectorResidue (fun z : ℂ ↦ z⁻¹ • schwartzDiracZero) 0 = schwartzDiracZero := by
    simpa only [sub_zero] using vectorResidue_simplePole schwartzDiracZero 0
  simpa only [Finset.sum_singleton, hwind, one_smul, hpole] using hres

/-- Non-vacuity witness for the vector-valued removable singularity theorem on tempered
distributions `StrongDual ℂ (SchwartzMap ℝ ℂ)`: a bounded function punctured at `0` extends
uniquely to the constant distribution `schwartzDiracZero`. -/
theorem witness_removableSingularity_temperedDistributions :
    ∃ F : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ),
      VectorHolomorphicOn F Set.univ ∧
        Set.EqOn F (fun z : ℂ ↦ if z = 0 then 0 else (z / z) • schwartzDiracZero)
          (Set.univ \ {0}) ∧
        ∀ z : ℂ, F z = schwartzDiracZero := by
  have _ : QuasiCompleteSpace ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ)) :=
    strongDual_schwartzMap_quasiCompleteSpace
  let g : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) :=
    fun z ↦ if z = 0 then 0 else (z / z) • schwartzDiracZero
  have hg_eq : Set.EqOn g (fun _ ↦ schwartzDiracZero) (Set.univ \ {0}) := fun z hz ↦ by
    have hz0 : z ≠ 0 := hz.2
    simp only [g, ite_eq_right hz0, div_self hz0, one_smul]
  have hZ : IsClosedDiscreteIn ({0} : Set ℂ) Set.univ :=
    IsClosedDiscreteIn.of_finite (Set.finite_singleton 0) (Set.subset_univ _)
  have hg_hol : VectorHolomorphicOn g (Set.univ \ {0}) :=
    (VectorHolomorphicOn.const schwartzDiracZero (Set.univ \ {0})).congr
      (hZ.isOpen_diff isOpen_univ) hg_eq
  have hbdd : ∀ ξ₀ ∈ (Set.univ : Set ℂ), ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ξ₀ ∈ Metric.ball c r ∧
      Metric.ball c r ⊆ Set.univ ∧
      Bornology.IsVonNBounded ℂ (g '' (Metric.ball c r \ {0})) := by
    intro ξ₀ _
    refine ⟨ξ₀, 1, one_pos, Metric.mem_ball_self one_pos, Set.subset_univ _,
      (isVonNBounded_singleton (𝕜 := ℂ) schwartzDiracZero).subset ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_singleton_iff.mpr (hg_eq ⟨trivial, hz.2⟩)
  obtain ⟨⟨F, hF_hol, hF_eq⟩, huniq⟩ :=
    removableSingularity_exists_and_unique isOpen_univ hZ hg_hol hbdd
  refine ⟨F, hF_hol, hF_eq, fun z ↦ ?_⟩
  exact huniq F (fun _ ↦ schwartzDiracZero) hF_hol
    (VectorHolomorphicOn.const schwartzDiracZero Set.univ) hF_eq hg_eq.symm trivial

/-- Non-vacuity witness for the vector-valued identity theorem on tempered distributions
`StrongDual ℂ (SchwartzMap ℝ ℂ)`: two meromorphic functions differing at the pole `0` but agreeing
on `ball 2 1` coincide on all of `ℂ \ {0}`. -/
theorem witness_identityTheorem_temperedDistributions :
    let f₁ : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) := fun z ↦ z⁻¹ • schwartzDiracZero
    let f₂ : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) :=
      fun z ↦ if z = 0 then schwartzDiracZero else z⁻¹ • schwartzDiracZero
    f₁ 0 ≠ f₂ 0 ∧ Set.EqOn f₁ f₂ ((Set.univ : Set ℂ) \ ({0} ∪ {0})) := by
  intro f₁ f₂
  have hne0 : f₁ 0 ≠ f₂ 0 := by
    simp only [f₁, f₂, inv_zero, zero_smul, ↓reduceIte]
    exact schwartzDiracZero_ne_zero.symm
  have hZ : IsClosedDiscreteIn ({0} : Set ℂ) Set.univ :=
    IsClosedDiscreteIn.of_finite (Set.finite_singleton 0) (Set.subset_univ _)
  have hf₁_mero : VectorMeromorphicOn f₁ Set.univ :=
    vectorMeromorphicOn_iff.mpr fun z _ ↦ by
      simpa only [f₁, sub_zero] using vectorMeromorphicAt_inv_sub_smul_const schwartzDiracZero 0 z
  have hf₁_hol : VectorHolomorphicOn f₁ (Set.univ \ {0}) :=
    vectorHolomorphicOn_inv_smul_const schwartzDiracZero
  have hEq_diff : Set.EqOn f₂ f₁ (Set.univ \ {0}) := fun z hz ↦ by
    have hz0 : z ≠ 0 := hz.2
    simp only [f₁, f₂, ite_eq_right hz0]
  have hf₂_mero : VectorMeromorphicOn f₂ Set.univ :=
    vectorMeromorphicOn_iff.mpr fun z _ ↦ by
      refine (vectorMeromorphicOn_iff.mp hf₁_mero z trivial).congr_of_eventuallyEq_nhdsNE ?_
      by_cases hz : z = 0
      · subst hz
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hEq_diff ⟨trivial, hw⟩).symm
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hw
        exact (hEq_diff ⟨trivial, hw⟩).symm
  have hf₂_hol : VectorHolomorphicOn f₂ (Set.univ \ {0}) :=
    hf₁_hol.congr (hZ.isOpen_diff isOpen_univ) hEq_diff
  have hball : Metric.ball (2 : ℂ) 1 ⊆ (Set.univ : Set ℂ) \ ({0} ∪ {0}) := fun z hz ↦ by
    refine ⟨trivial, fun hmem ↦ ?_⟩
    have hz0 : z = 0 := by simpa only [Set.union_self, Set.mem_singleton_iff] using hmem
    rw [hz0, Metric.mem_ball, dist_zero_left] at hz
    norm_num at hz
  refine ⟨hne0, vectorIdentityTheorem_meromorphic isOpen_univ isPreconnected_univ hZ hZ
    hf₁_mero hf₂_mero hf₁_hol hf₂_hol one_pos hball fun z hz ↦ (hEq_diff ⟨trivial, fun h ↦
      (hball hz).2 (Or.inl h)⟩).symm⟩

/-- Non-vacuity witness on the non-normable Fréchet sequence space `ℕ → ℂ` with infinitely many
discrete poles: the meromorphic function `f z n = (z - n)⁻¹` has simple poles at every `n : ℕ`
with residue `Pi.single n 1`, and integrating around the circle `|z| = 3 / 2` picks up the exact
sum `Pi.single 0 1 + Pi.single 1 1`. -/
theorem witness_residueTheorem_seqSpace_infinitePoles :
    let D : Set ℂ := Set.range (fun n : ℕ ↦ (n : ℂ))
    let f : ℂ → ℕ → ℂ := fun z n ↦ (z - (n : ℂ))⁻¹
    D.Infinite ∧ IsClosedDiscreteIn D Set.univ ∧ VectorMeromorphicOn f Set.univ ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        vectorCycleIntegral f (TauCeti.Contour.circleCycle 0 (3 / 2)) =
        Pi.single (0 : ℕ) (1 : ℂ) + Pi.single (1 : ℕ) (1 : ℂ) := by
  intro D f
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  have hF : IsFrechetSpace ℂ (ℕ → ℂ) := IsFrechetSpace.pi
  have _ : LocallyConvexSpace ℝ (ℕ → ℂ) := hF.locallyConvexSpace
  have hD_inf : D.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  have hD_cd : IsClosedDiscreteIn D Set.univ := by
    rw [isClosedDiscreteIn_iff_forall_isCompact_finite isOpen_univ]
    refine ⟨Set.subset_univ _, fun K _ hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    refine ((Finset.range (⌊max R 0⌋₊ + 1)).finite_toSet.image (fun n : ℕ ↦ (n : ℂ))).subset ?_
    rintro z ⟨⟨n, rfl⟩, hzK⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
    have hnR : (n : ℝ) ≤ max R 0 := by
      have h1 : ‖(n : ℂ)‖ ≤ R := hR (n : ℂ) hzK
      rw [Complex.norm_natCast] at h1
      exact h1.trans (le_max_left R 0)
    exact Nat.lt_floor_add_one (max R 0) |> fun hlt ↦ by
      exact_mod_cast hnR.trans_lt hlt
  have hinv_sub_deriv : ∀ (z : ℂ) (n : ℕ), z - (n : ℂ) ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ (w - (n : ℂ))⁻¹) (-((z - (n : ℂ)) ^ 2)⁻¹) z := fun z n hne ↦ by
    have hcomp := (hasDerivAt_inv hne).comp z ((hasDerivAt_id z).sub_const (n : ℂ))
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hf_hol : VectorHolomorphicOn f (Set.univ \ D) := fun z hz ↦ by
    refine ⟨fun n ↦ -((z - (n : ℂ)) ^ 2)⁻¹, hasComplexDerivAt_pi_nat fun n ↦ ?_⟩
    have hne : z - (n : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 ⟨n, h.symm⟩
    exact hinv_sub_deriv z n hne
  have hdist_nat : ∀ k m : ℕ, m ≠ k → (1 : ℝ) ≤ dist (k : ℂ) (m : ℂ) := fun k m hmk ↦ by
    rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hne : (k : ℤ) ≠ (m : ℤ) := by exact_mod_cast hmk.symm
    have hge : (1 : ℤ) ≤ |(k : ℤ) - (m : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast hge
  have hball_ne : ∀ k m : ℕ, m ≠ k → ∀ z ∈ Metric.ball (k : ℂ) (1 / 2), z - (m : ℂ) ≠ 0 := by
    intro k m hmk z hz hzero
    have hzm : z = (m : ℂ) := sub_eq_zero.mp hzero
    have hlt : dist (m : ℂ) (k : ℂ) < 1 / 2 := by
      simpa only [hzm] using Metric.mem_ball.mp hz
    have hge := hdist_nat k m hmk
    rw [dist_comm] at hlt
    linarith
  have haux_hol : ∀ k : ℕ, VectorHolomorphicAt
      (fun z n ↦ if n = k then (1 : ℂ) else (z - (k : ℂ)) * (z - (n : ℂ))⁻¹) (k : ℂ) := by
    intro k
    refine ⟨Metric.ball (k : ℂ) (1 / 2), Metric.ball_mem_nhds (k : ℂ) (by norm_num),
      fun z hz ↦ ?_⟩
    refine ⟨fun n ↦ if n = k then 0 else
      1 * (z - (n : ℂ))⁻¹ + (z - (k : ℂ)) * (-((z - (n : ℂ)) ^ 2)⁻¹),
      hasComplexDerivAt_pi_nat fun n ↦ ?_⟩
    by_cases hnk : n = k
    · simpa only [hnk, ↓reduceIte] using hasDerivAt_const z (1 : ℂ)
    · simp only [ite_eq_right hnk]
      have hne : z - (n : ℂ) ≠ 0 := hball_ne k n hnk z hz
      have h1 : HasDerivAt (fun w : ℂ ↦ w - (k : ℂ)) 1 z := (hasDerivAt_id z).sub_const (k : ℂ)
      exact h1.mul (hinv_sub_deriv z n hne)
  have haux_eq : ∀ k : ℕ,
      (fun z ↦ (z - (k : ℂ)) ^ (0 + 1) • f z) =ᶠ[𝓝[≠] (k : ℂ)]
        fun z n ↦ if n = k then (1 : ℂ) else (z - (k : ℂ)) * (z - (n : ℂ))⁻¹ := by
    intro k
    filter_upwards [self_mem_nhdsWithin] with z hz
    funext n
    simp only [zero_add, pow_one, Pi.smul_apply, smul_eq_mul, f]
    by_cases hnk : n = k
    · subst hnk
      simp only [↓reduceIte, mul_inv_cancel₀ (sub_ne_zero.mpr hz)]
    · simp only [ite_eq_right hnk]
  have hf_mero : VectorMeromorphicOn f Set.univ :=
    vectorMeromorphicOn_iff.mpr fun z _ ↦ by
      by_cases hzD : z ∈ D
      · rcases hzD with ⟨k, rfl⟩
        exact vectorMeromorphicAt_iff_exists_eventuallyEq_pow_smul.mpr
          ⟨1, _, haux_hol k, haux_eq k⟩
      · exact ((vectorHolomorphicOn_iff_forall_vectorHolomorphicAt
          (hD_cd.isOpen_diff isOpen_univ)).mp hf_hol z ⟨trivial, hzD⟩).vectorMeromorphicAt
  have hres_nat : ∀ k : ℕ, vectorResidue f (k : ℂ) = Pi.single k (1 : ℂ) := fun k ↦ by
    rw [vectorResidue_eq_of_eventuallyEq_pow_smul (haux_hol k) (haux_eq k)]
    funext n
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedComplexDeriv_zero]
    by_cases hnk : n = k
    · subst hnk
      simp only [↓reduceIte, Pi.single_eq_same]
    · simp only [ite_eq_right hnk, sub_self, zero_mul, Pi.single_eq_of_ne hnk]
  let Γ : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle 0 (3 / 2)
  have hdisj : Disjoint D Γ.trace := Set.disjoint_left.mpr fun z hzD htr ↦ by
    rcases hzD with ⟨n, rfl⟩
    rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      Metric.mem_sphere, dist_zero_right, Complex.norm_natCast] at htr
    have h2n : 2 * n = 3 := by
      have : (2 * n : ℝ) = 3 := by linarith
      exact_mod_cast this
    omega
  have hthm := vectorResidueTheorem_of_isClosedDiscreteIn isOpen_univ hD_cd hf_hol hf_mero
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _)) hdisj
    (TauCeti.Contour.Cycle.isNullHomologous_univ _)
  have hwind0 : TauCeti.Contour.Cycle.windingNumber (0 : ℂ) Γ = 1 :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)
  have hwind1 : TauCeti.Contour.Cycle.windingNumber (1 : ℂ) Γ = 1 :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)
  have hwind_ge2 : ∀ n : ℕ, 2 ≤ n → TauCeti.Contour.Cycle.windingNumber (n : ℂ) Γ = 0 :=
    fun n hn ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num)
      (by
        rw [dist_zero_right, Complex.norm_natCast]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)
  have hsum : (∑ᶠ ξ₀ ∈ D, TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀) =
      Pi.single (0 : ℕ) (1 : ℂ) + Pi.single (1 : ℕ) (1 : ℂ) := by
    let T : Finset ℂ := {0, 1}
    have heq := finsum_mem_eq_sum_of_subset
      (fun ξ₀ ↦ TauCeti.Contour.Cycle.windingNumber ξ₀ Γ • vectorResidue f ξ₀) (s := D) (t := T)
      ?_ ?_
    · rw [heq, Finset.sum_pair (zero_ne_one : (0 : ℂ) ≠ 1)]
      have h0 : vectorResidue f (0 : ℂ) = Pi.single (0 : ℕ) (1 : ℂ) := by
        simpa only [Nat.cast_zero] using hres_nat 0
      have h1 : vectorResidue f (1 : ℂ) = Pi.single (1 : ℕ) (1 : ℂ) := by
        simpa only [Nat.cast_one] using hres_nat 1
      rw [hwind0, hwind1, h0, h1, one_smul, one_smul]
    · rintro ξ₀ ⟨⟨n, rfl⟩, hne⟩
      rcases n with _ | _ | m
      · exact Finset.mem_coe.mpr (by simp [T])
      · exact Finset.mem_coe.mpr (by simp [T])
      · exfalso
        exact hne (by
          dsimp only
          rw [show m + 1 + 1 = m + 2 from rfl, hwind_ge2 (m + 2) (by omega), zero_smul])
    · intro ξ₀ hξ₀
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hξ₀) with rfl | h1
      · exact ⟨0, by simp⟩
      · rw [Finset.mem_singleton.mp h1]
        exact ⟨1, by simp⟩
  exact ⟨hD_inf, hD_cd, hf_mero, hthm.trans hsum⟩

/-- Hypothesis-sharpness counterexample for the vector-valued identity theorem: connectedness of
`Ω` is essential, as two holomorphic functions on the disconnected union
`ball 0 1 ∪ ball 4 1` valued in tempered distributions can agree on `ball 0 1` yet differ at `4`. -/
theorem counterexample_identityTheorem_disconnected :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ Metric.ball (4 : ℂ) 1
    let f₁ : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) := fun _ ↦ 0
    let f₂ : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) :=
      fun z ↦ if dist z 0 < 1 then 0 else schwartzDiracZero
    IsOpen Ω ∧ ¬ IsPreconnected Ω ∧ VectorHolomorphicOn f₁ Ω ∧ VectorHolomorphicOn f₂ Ω ∧
      Metric.ball (0 : ℂ) 1 ⊆ Ω ∧ Set.EqOn f₁ f₂ (Metric.ball 0 1) ∧
      (4 : ℂ) ∈ Ω ∧ f₁ 4 ≠ f₂ 4 := by
  intro Ω f₁ f₂
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.union Metric.isOpen_ball
  have hdisj_balls : Disjoint (Metric.ball (0 : ℂ) 1) (Metric.ball (4 : ℂ) 1) :=
    Set.disjoint_left.mpr fun z hz0 hz4 ↦ by
      have h0 : dist z 0 < 1 := Metric.mem_ball.mp hz0
      have h4 : dist z 4 < 1 := Metric.mem_ball.mp hz4
      have h04 : dist (0 : ℂ) 4 = 4 := by
        rw [dist_zero_left]
        norm_num
      have htri : dist (0 : ℂ) 4 ≤ dist (0 : ℂ) z + dist z 4 := dist_triangle 0 z 4
      rw [dist_comm (0 : ℂ) z] at htri
      linarith
  have hnot_conn : ¬ IsPreconnected Ω := fun hconn ↦ by
    have h0 : (Ω ∩ Metric.ball (0 : ℂ) 1).Nonempty :=
      ⟨0, Or.inl (Metric.mem_ball_self one_pos), Metric.mem_ball_self one_pos⟩
    have h4 : (Ω ∩ Metric.ball (4 : ℂ) 1).Nonempty :=
      ⟨4, Or.inr (Metric.mem_ball_self one_pos), Metric.mem_ball_self one_pos⟩
    obtain ⟨z, _, hz0, hz4⟩ := hconn (Metric.ball 0 1) (Metric.ball 4 1)
      Metric.isOpen_ball Metric.isOpen_ball Subset.rfl h0 h4
    exact Set.disjoint_left.mp hdisj_balls hz0 hz4
  have hf₂_hol : VectorHolomorphicOn f₂ Ω := fun z hz ↦ by
    rcases hz with hz0 | hz4
    · have heq : f₂ =ᶠ[𝓝 z] fun _ ↦ (0 : StrongDual ℂ (SchwartzMap ℝ ℂ)) :=
        eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz0) fun w hw ↦ by
          simp only [f₂, ite_eq_left (Metric.mem_ball.mp hw)]
      exact (HasComplexDerivAt.const (0 : StrongDual ℂ (SchwartzMap ℝ ℂ))
        z).complexDifferentiableAt.congr_of_eventuallyEq heq.symm
    · have heq : f₂ =ᶠ[𝓝 z] fun _ ↦ schwartzDiracZero :=
        eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz4) fun w hw ↦ by
          have hnot : ¬ dist w 0 < 1 := fun hlt ↦
            Set.disjoint_left.mp hdisj_balls (Metric.mem_ball.mpr hlt) hw
          simp only [f₂, ite_eq_right hnot]
      exact (HasComplexDerivAt.const schwartzDiracZero
        z).complexDifferentiableAt.congr_of_eventuallyEq heq.symm
  have h4_not : ¬ dist (4 : ℂ) 0 < 1 := by
    rw [dist_zero_right]
    norm_num
  refine ⟨hΩ_open, hnot_conn, VectorHolomorphicOn.const 0 Ω, hf₂_hol, Set.subset_union_left,
    fun z hz ↦ by simp only [f₁, f₂, ite_eq_left (Metric.mem_ball.mp hz)],
    Or.inr (Metric.mem_ball_self one_pos), ?_⟩
  simp only [f₁, f₂, ite_eq_right h4_not]
  exact schwartzDiracZero_ne_zero.symm

/-- Hypothesis-sharpness counterexample for the vector-valued removable singularity theorem:
local boundedness cannot be omitted, as `z ↦ z⁻¹ • δ₀` is holomorphic on `ℂ \ {0}` yet admits no
holomorphic extension to `ℂ`. -/
theorem counterexample_removableSingularity_unbounded :
    let f : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) := fun z ↦ z⁻¹ • schwartzDiracZero
    VectorHolomorphicOn f (Set.univ \ {0}) ∧
      ¬ ∃ F : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ),
        VectorHolomorphicOn F Set.univ ∧ Set.EqOn F f (Set.univ \ {0}) := by
  intro f
  refine ⟨vectorHolomorphicOn_inv_smul_const schwartzDiracZero, ?_⟩
  rintro ⟨F, hF_hol, hF_eq⟩
  have hdual : ∃ Φ : StrongDual ℂ (StrongDual ℂ (SchwartzMap ℝ ℂ)), Φ schwartzDiracZero ≠ 0 := by
    by_contra hall
    push Not at hall
    exact schwartzDiracZero_ne_zero (eq_zero_iff_forall_strongDual_eq_zero.mpr hall)
  obtain ⟨Φ, hΦ⟩ := hdual
  have hcont : ContinuousAt (fun z ↦ Φ (F z)) 0 :=
    ((hF_hol.isWeaklyHolomorphicOn Φ).differentiableAt Filter.univ_mem).continuousAt
  have hlim0 : Tendsto (fun z : ℂ ↦ z * Φ (F z)) (𝓝[≠] 0) (𝓝 0) := by
    have hmul : Tendsto (fun z : ℂ ↦ z * Φ (F z)) (𝓝 0) (𝓝 (0 * Φ (F 0))) :=
      continuousAt_id.tendsto.mul hcont.tendsto
    rw [zero_mul] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds
  have hlim_const : Tendsto (fun z : ℂ ↦ z * Φ (F z)) (𝓝[≠] 0) (𝓝 (Φ schwartzDiracZero)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hF_eq ⟨trivial, hz⟩]
    simp only [f, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  exact hΦ (tendsto_nhds_unique hlim_const hlim0)

/-- Hypothesis-sharpness counterexample for the vector-valued residue theorem: null-homology of
the cycle in `Ω` is essential, as `z ↦ z⁻¹ • δ₀` is holomorphic on `ℂ \ {0}` yet its normalized
integral around the unit circle (which is not null-homologous in `ℂ \ {0}`) is nonzero. -/
theorem counterexample_residueTheorem_not_nullHomologous :
    let Ω : Set ℂ := (Set.univ : Set ℂ) \ {0}
    let f : ℂ → StrongDual ℂ (SchwartzMap ℝ ℂ) := fun z ↦ z⁻¹ • schwartzDiracZero
    let Γ : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle 0 1
    IsOpen Ω ∧ VectorHolomorphicOn f Ω ∧ Γ.IsIn Ω ∧ ¬ Γ.IsNullHomologous Ω ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ ≠ 0 := by
  intro Ω f Γ
  have hΩ_open : IsOpen Ω := isOpen_univ.sdiff isClosed_singleton
  have hΓΩ : Γ.IsIn Ω := TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦ by
    rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_one, Metric.mem_sphere, dist_zero_right] at hz
    refine ⟨trivial, fun h0 ↦ ?_⟩
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  have hnot_null : ¬ Γ.IsNullHomologous Ω := fun hnull ↦ by
    have h0 : TauCeti.Contour.Cycle.windingNumber 0 Γ = 0 :=
      TauCeti.Contour.Cycle.isNullHomologous_iff.mp hnull 0 (fun h ↦ h.2 rfl)
    have h1 : TauCeti.Contour.Cycle.windingNumber 0 Γ = 1 :=
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp)
    exact one_ne_zero (h1.symm.trans h0)
  have hne : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • vectorCycleIntegral f Γ ≠ 0 := by
    rw [witness_residueTheorem_temperedDistributions.1]
    exact witness_residueTheorem_temperedDistributions.2
  exact ⟨hΩ_open, vectorHolomorphicOn_inv_smul_const schwartzDiracZero, hΓΩ, hnot_null, hne⟩

end ConcreteWitnesses

end LocallyConvex
