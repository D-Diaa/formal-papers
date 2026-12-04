/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_5.OrthogonalProjections
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_5.StrongTraceConvergence

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Nuclear and Trace-Class Projection Convergence on Hilbert Spaces

This module develops the trace-norm, nuclear-norm, and operator-trace convergence theory for
nuclear (trace-class) operators on Hilbert spaces under left, right, and two-sided composition
with orthogonal projection nets and monotone directed subspace exhaustions, proved under standard
Lean axioms.

## Main results

- **Unconditional nuclear and trace convergence for pairwise orthogonal projections**:
  - `PaperLib.ContinuousLinearMap.tendsto_nuclearENorm_toReal_sum_starProjection_comp_sub_zero`
  - `PaperLib.ContinuousLinearMap.hasSum_operatorTrace_starProjection_comp`
  - `PaperLib.ContinuousLinearMap.hasSum_operatorTrace_starProjection_comp_of_dense`
  - `PaperLib.ContinuousLinearMap.hasSum_operatorTrace_comp_starProjection`
  - `PaperLib.OperatorIdealFamily.hasSum_traceClassLeftComp_starProjection`
  - `PaperLib.NuclearOperator.hasSum_compLeft_starProjection`
  - `PaperLib.NuclearOperator.hasSum_compRight_starProjection`
- **Monotone directed subspace exhaustions**:
  - `PaperLib.ContinuousLinearMap.tendsto_nuclearENorm_toReal_*_of_monotone` (left, right, and
    two-sided trace-norm convergence)
  - `PaperLib.ContinuousLinearMap.tendsto_operatorTrace_*_of_monotone_dense` (left, right, and
    two-sided trace convergence)
  - `PaperLib.ContinuousLinearMap.operatorTrace_starProjection_comp_eq_sum_orthogonalIncrement`
  - `PaperLib.OperatorIdealFamily.tendsto_traceClassLeftComp_starProjection_of_monotone_dense`
  - `PaperLib.OperatorIdealFamily.tendsto_traceClassRightComp_starProjection_of_monotone_dense`
  - `PaperLib.NuclearOperator.tendsto_compLeft_starProjection_of_monotone_dense`
  - `PaperLib.NuclearOperator.tendsto_compRight_starProjection_of_monotone_dense`
  - `PaperLib.NuclearOperator.tendsto_compLeft_compRight_starProjection_of_monotone_dense`

## References

- Barry Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  120, American Mathematical Society, 2010, DOI: `10.1090/surv/120`.
- I. Gohberg and M. Kreĭn, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs 18, American Mathematical Society, 1969,
  DOI: `10.1090/mmono/018`.
- Joachim Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics 68,
  Springer, 1980, DOI: `10.1007/978-1-4612-6027-1`.
- Israel Gohberg, Seymour Goldberg, and Nahum Krupnik, *Traces and Determinants of Linear
  Operators*, Operator Theory: Advances and Applications 116, Birkhäuser, 2000,
  DOI: `10.1007/978-3-0348-8401-3`.
- Hermann König, *Eigenvalue Distribution of Compact Operators*, Operator Theory: Advances and
  Applications 16, Birkhäuser, 1986, DOI: `10.1007/978-3-0348-6278-3`.
-/

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace PaperLib

section Helpers

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

private theorem sum_comp_clm (s : Finset ι) (A : ι → F →L[𝕜] G) (T : E →L[𝕜] F) :
    (∑ i ∈ s, A i) ∘L T = ∑ i ∈ s, A i ∘L T := by
  ext x
  simp

private theorem comp_sum_clm (T : F →L[𝕜] G) (s : Finset ι) (B : ι → E →L[𝕜] F) :
    T ∘L (∑ i ∈ s, B i) = ∑ i ∈ s, T ∘L B i := by
  ext x
  simp [map_sum]

private theorem toContinuousLinearMap_carrier_sum {g : TauCeti.OperatorGauge 𝕜 E F}
    (s : Finset ι) (f : ι → g.Carrier) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g) f s

private theorem hasSum_carrier_of_tendsto_sum {g : TauCeti.OperatorGauge 𝕜 E F}
    {F : Finset ι → g.Carrier} {f : ι → g.Carrier} {T : g.Carrier}
    (hF : Tendsto F atTop (𝓝 T))
    (hEq : ∀ s : Finset ι, (F s).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap) :
    HasSum f T := by
  rw [HasSum]
  refine hF.congr fun s ↦ ?_
  apply TauCeti.OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_carrier_sum, hEq s]

end Helpers

section SOTHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem sot_of_sot_sum_starProjection {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection]
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E)))) (x : E) :
    Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, (H i).starProjection) x) atTop (𝓝 x) :=
  (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hsot) x

private theorem sot_starProjection_of_monotone_dense [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection] (hmono : Monotone H)
    (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E)) (x : E) :
    Tendsto (fun i ↦ (H i).starProjection x) atTop
      (𝓝 ((_root_.ContinuousLinearMap.id 𝕜 E) x)) :=
  (fun (_ : (atTop : Filter ι).NeBot) ↦
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
      (Submodule.tendsto_starProjection_sot_of_monotone_dense hmono hdense) x)
    Filter.atTop_neBot

private theorem sot_adjoint_starProjection_of_monotone_dense [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] [CompleteSpace E]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection] (hmono : Monotone H)
    (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E)) (x : E) :
    Tendsto (fun i ↦ ((H i).starProjection).adjoint x) atTop
      (𝓝 ((_root_.ContinuousLinearMap.id 𝕜 E).adjoint x)) := by
  have hpt : Tendsto (fun i ↦ (H i).starProjection x) atTop (𝓝 x) :=
    sot_starProjection_of_monotone_dense hmono hdense x
  rw [_root_.ContinuousLinearMap.adjoint_id, _root_.ContinuousLinearMap.id_apply]
  refine hpt.congr fun i ↦ ?_
  have hsa : ((H i).starProjection).adjoint = (H i).starProjection :=
    isSelfAdjoint_starProjection (H i)
  rw [hsa]

end SOTHelpers

namespace ContinuousLinearMap

section PairwiseOrthogonalNuclear

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For pairwise orthogonal closed subspaces `{H i}` whose finite projection sums converge strongly
to the identity and any trace-class endomorphism `T : E →L[𝕜] E`, the finite sums
`∑ i ∈ s, (H i).starProjection ∘L T` converge to `T` in trace-class norm. -/
public theorem tendsto_nuclearENorm_toReal_sum_starProjection_comp_sub_zero
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto
      (fun s : Finset ι ↦ ((∑ i ∈ s, (H i).starProjection ∘L T) - T).nuclearENorm.toReal)
      atTop (𝓝 0) := by
  have h := _root_.ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_left_sub_zero hT
    (B := fun s : Finset ι ↦ ∑ i ∈ s, (H i).starProjection)
    (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall (Submodule.norm_sum_starProjection_le hH)⟩
    (sot_of_sot_sum_starProjection hsot)
  refine h.congr fun s ↦ ?_
  rw [sum_comp_clm, _root_.ContinuousLinearMap.id_comp]

/-- **Unconditional trace decomposition over pairwise orthogonal closed subspaces (left).**
If `{H i}` are pairwise orthogonal closed subspaces whose projection sums converge strongly to the
identity and `T : E →L[𝕜] E` has finite nuclear gauge, then
`∑' i, ((H i).starProjection ∘L T).operatorTrace = T.operatorTrace` unconditionally. -/
public theorem hasSum_operatorTrace_starProjection_comp {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    HasSum (fun i ↦ ((H i).starProjection ∘L T).operatorTrace) T.operatorTrace := by
  have h := _root_.ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_tendsto_sot hT
    (B := fun s : Finset ι ↦ ∑ i ∈ s, (H i).starProjection)
    (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall (Submodule.norm_sum_starProjection_le hH)⟩
    (sot_of_sot_sum_starProjection hsot)
  rw [_root_.ContinuousLinearMap.id_comp] at h
  rw [HasSum]
  refine h.congr fun s ↦ ?_
  let Tc : ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).Carrier :=
    ⟨T, by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] using hT⟩
  have hcarrier :
      TauCeti.OperatorIdealFamily.traceClassLeftComp (∑ i ∈ s, (H i).starProjection) Tc =
        ∑ i ∈ s, TauCeti.OperatorIdealFamily.traceClassLeftComp (H i).starProjection Tc := by
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_carrier_sum]
    simp only [TauCeti.OperatorIdealFamily.toContinuousLinearMap_traceClassLeftComp, sum_comp_clm]
  have htr := congrArg (TauCeti.traceClassTraceCLM 𝕜 E) hcarrier
  rw [map_sum] at htr
  simpa [Tc] using htr

/-- Density-hypothesis version of `hasSum_operatorTrace_starProjection_comp`. -/
public theorem hasSum_operatorTrace_starProjection_comp_of_dense {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    HasSum (fun i ↦ ((H i).starProjection ∘L T).operatorTrace) T.operatorTrace :=
  hasSum_operatorTrace_starProjection_comp hH
    ((Submodule.tendsto_sum_starProjection_sot_iff_dense hH).mpr hdense) hT

/-- **Unconditional trace decomposition over pairwise orthogonal closed subspaces (right).** -/
public theorem hasSum_operatorTrace_comp_starProjection {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    HasSum (fun i ↦ (T ∘L (H i).starProjection).operatorTrace) T.operatorTrace :=
  (hasSum_operatorTrace_starProjection_comp hH hsot hT).congr_fun fun i ↦
    (_root_.ContinuousLinearMap.operatorTrace_comp_comm hT (H i).starProjection).symm

end PairwiseOrthogonalNuclear

section MonotoneNuclear

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Left-composition trace-norm convergence for a nonempty monotone directed family of closed
subspaces with dense union. -/
public theorem tendsto_nuclearENorm_toReal_starProjection_comp_sub_zero_of_monotone
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto (fun i ↦ ((H i).starProjection ∘L T - T).nuclearENorm.toReal) atTop (𝓝 0) := by
  simpa [_root_.ContinuousLinearMap.id_comp] using
    _root_.ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_left_sub_zero hT
      (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_starProjection_of_monotone_dense hmono hdense)

/-- Right-composition trace-norm convergence for a nonempty monotone directed family of closed
subspaces with dense union (via adjoint invariance of `nuclearENorm` and self-adjointness of
orthogonal projections). -/
public theorem tendsto_nuclearENorm_toReal_comp_starProjection_sub_zero_of_monotone
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto (fun i ↦ (T ∘L (H i).starProjection - T).nuclearENorm.toReal) atTop (𝓝 0) := by
  simpa [_root_.ContinuousLinearMap.comp_id] using
    _root_.ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_right_sub_zero hT
      (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_adjoint_starProjection_of_monotone_dense hmono hdense)

/-- Two-sided trace-norm convergence `‖P_i T P_i - T‖₁ → 0` for a nonempty monotone directed
family of closed subspaces with dense union. -/
public theorem tendsto_nuclearENorm_toReal_starProjection_comp_starProjection_sub_zero_of_monotone
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto
      (fun i ↦ ((H i).starProjection ∘L T ∘L (H i).starProjection - T).nuclearENorm.toReal)
      atTop (𝓝 0) := by
  simpa [_root_.ContinuousLinearMap.id_comp, _root_.ContinuousLinearMap.comp_id] using
    _root_.ContinuousLinearMap.tendsto_nuclearENorm_toReal_comp_two_sided_sub_zero hT
      (A := fun i ↦ (H i).starProjection) (A₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_starProjection_of_monotone_dense hmono hdense)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_adjoint_starProjection_of_monotone_dense hmono hdense)

/-- Convergence of `((H i).starProjection ∘L T).operatorTrace` to `T.operatorTrace` along a
nonempty monotone directed exhaustion with dense union. -/
public theorem tendsto_operatorTrace_starProjection_comp_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto (fun i ↦ ((H i).starProjection ∘L T).operatorTrace) atTop (𝓝 T.operatorTrace) := by
  simpa [_root_.ContinuousLinearMap.id_comp] using
    _root_.ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_tendsto_sot hT
      (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_starProjection_of_monotone_dense hmono hdense)

/-- Convergence of `(T ∘L (H i).starProjection).operatorTrace` to `T.operatorTrace` along a
nonempty monotone directed exhaustion with dense union. -/
public theorem tendsto_operatorTrace_comp_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto (fun i ↦ (T ∘L (H i).starProjection).operatorTrace) atTop (𝓝 T.operatorTrace) :=
  (tendsto_operatorTrace_starProjection_comp_of_monotone_dense hmono hdense hT).congr fun i ↦
    _root_.ContinuousLinearMap.operatorTrace_comp_comm hT (H i).starProjection

/-- Convergence of `((H i).starProjection ∘L T ∘L (H i).starProjection).operatorTrace` to
`T.operatorTrace` along a nonempty monotone directed exhaustion with dense union. -/
public theorem tendsto_operatorTrace_starProjection_comp_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) :
    Tendsto (fun i ↦ ((H i).starProjection ∘L T ∘L (H i).starProjection).operatorTrace)
      atTop (𝓝 T.operatorTrace) := by
  simpa [_root_.ContinuousLinearMap.id_comp, _root_.ContinuousLinearMap.comp_id] using
    _root_.ContinuousLinearMap.tendsto_operatorTrace_comp_two_sided_of_tendsto_sot hT
      (A := fun i ↦ (H i).starProjection) (A₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_starProjection_of_monotone_dense hmono hdense)
      ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
      (sot_adjoint_starProjection_of_monotone_dense hmono hdense)

/-- **Orthogonal-increment trace identity.** For a monotone sequence of closed subspaces
`H : ℕ → Submodule 𝕜 E` and any trace-class endomorphism `T : E →L[𝕜] E`,
`((H n).starProjection ∘L T).operatorTrace` decomposes as the finite sum over the first `n + 1`
orthogonal increments `Q_m := (Submodule.orthogonalIncrement H m).starProjection`. -/
public theorem operatorTrace_starProjection_comp_eq_sum_orthogonalIncrement
    {H : ℕ → Submodule 𝕜 E} (hmono : Monotone H) [∀ n, (H n).HasOrthogonalProjection]
    {T : E →L[𝕜] E} (hT : T.nuclearENorm < ∞) (n : ℕ) :
    ((H n).starProjection ∘L T).operatorTrace =
      ∑ m ∈ Finset.range (n + 1),
        ((Submodule.orthogonalIncrement H m).starProjection ∘L T).operatorTrace := by
  let Tc : ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).Carrier :=
    ⟨T, by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] using hT⟩
  have hcarrier :
      TauCeti.OperatorIdealFamily.traceClassLeftComp (H n).starProjection Tc =
        ∑ m ∈ Finset.range (n + 1),
          TauCeti.OperatorIdealFamily.traceClassLeftComp
            (Submodule.orthogonalIncrement H m).starProjection Tc := by
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_carrier_sum]
    simp only [TauCeti.OperatorIdealFamily.toContinuousLinearMap_traceClassLeftComp,
      ← sum_comp_clm, Submodule.sum_starProjection_orthogonalIncrement hmono n]
  have htr := congrArg (TauCeti.traceClassTraceCLM 𝕜 E) hcarrier
  rw [map_sum] at htr
  simpa [Tc] using htr

end MonotoneNuclear

end ContinuousLinearMap

section CarrierProjectionConvergence

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

namespace OperatorIdealFamily

/-- Unconditional trace-norm convergence `∑' i, P_i T = T` in the trace-class Banach carrier for
pairwise orthogonal closed subspaces whose projections sum strongly to the identity. -/
public theorem hasSum_traceClassLeftComp_starProjection {ι : Type*}
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).Carrier) :
    HasSum (fun i ↦ TauCeti.OperatorIdealFamily.traceClassLeftComp (H i).starProjection T) T := by
  have h := TauCeti.OperatorIdealFamily.tendsto_traceClassLeftComp_of_tendsto_sot T
    (B := fun s : Finset ι ↦ ∑ i ∈ s, (H i).starProjection)
    (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall (Submodule.norm_sum_starProjection_le hH)⟩
    (sot_of_sot_sum_starProjection hsot)
  rw [show TauCeti.OperatorIdealFamily.traceClassLeftComp
      (_root_.ContinuousLinearMap.id 𝕜 E) T = T from
    TauCeti.OperatorGauge.Carrier.ext (by simp)] at h
  exact hasSum_carrier_of_tendsto_sum h fun s ↦ by
    simp only [TauCeti.OperatorIdealFamily.toContinuousLinearMap_traceClassLeftComp, sum_comp_clm]

/-- Left-composition convergence in the trace-class Banach carrier along a nonempty monotone
directed exhaustion with dense union. -/
public theorem tendsto_traceClassLeftComp_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).Carrier) :
    Tendsto (fun i ↦ TauCeti.OperatorIdealFamily.traceClassLeftComp (H i).starProjection T)
      atTop (𝓝 T) := by
  have h := TauCeti.OperatorIdealFamily.tendsto_traceClassLeftComp_of_tendsto_sot T
    (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
    (sot_starProjection_of_monotone_dense hmono hdense)
  have hlim : TauCeti.OperatorIdealFamily.traceClassLeftComp
      (_root_.ContinuousLinearMap.id 𝕜 E) T = T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp
  rwa [hlim] at h

/-- Right-composition convergence in the trace-class Banach carrier along a nonempty monotone
directed exhaustion with dense union. -/
public theorem tendsto_traceClassRightComp_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).Carrier) :
    Tendsto (fun i ↦ TauCeti.OperatorIdealFamily.traceClassRightComp T (H i).starProjection)
      atTop (𝓝 T) := by
  have h := TauCeti.OperatorIdealFamily.tendsto_traceClassRightComp_of_tendsto_sot_adjoint T
    (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
    (sot_adjoint_starProjection_of_monotone_dense hmono hdense)
  have hlim : TauCeti.OperatorIdealFamily.traceClassRightComp T
      (_root_.ContinuousLinearMap.id 𝕜 E) = T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp
  rwa [hlim] at h

end OperatorIdealFamily

namespace NuclearOperator

/-- Unconditional nuclear-norm convergence `∑' i, P_i T = T` in the Banach space
`TauCeti.NuclearOperator 𝕜 E E`. -/
public theorem hasSum_compLeft_starProjection {ι : Type*}
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    (T : TauCeti.NuclearOperator 𝕜 E E) :
    HasSum (fun i ↦ T.compLeft (H i).starProjection) T := by
  have h := TauCeti.NuclearOperator.tendsto_compLeft_of_tendsto_sot T
    (B := fun s : Finset ι ↦ ∑ i ∈ s, (H i).starProjection)
    (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall (Submodule.norm_sum_starProjection_le hH)⟩
    (sot_of_sot_sum_starProjection hsot)
  rw [show T.compLeft (_root_.ContinuousLinearMap.id 𝕜 E) = T from
    TauCeti.OperatorGauge.Carrier.ext (by simp)] at h
  exact hasSum_carrier_of_tendsto_sum h fun s ↦ by
    simp only [TauCeti.NuclearOperator.toContinuousLinearMap_compLeft, sum_comp_clm]

/-- Unconditional nuclear-norm convergence `∑' i, T P_i = T` in `TauCeti.NuclearOperator 𝕜 E E`
for right composition with pairwise orthogonal projections. -/
public theorem hasSum_compRight_starProjection {ι : Type*}
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j)
    (hsot : Tendsto
      (fun s : Finset ι ↦
        _root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (_root_.ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (_root_.ContinuousLinearMap.id 𝕜 E))))
    (T : TauCeti.NuclearOperator 𝕜 E E) :
    HasSum (fun i ↦ T.compRight (H i).starProjection) T := by
  have hsot_adj : ∀ x : E,
      Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, (H i).starProjection).adjoint x) atTop
        (𝓝 ((_root_.ContinuousLinearMap.id 𝕜 E).adjoint x)) := fun x ↦ by
    have hpt := sot_of_sot_sum_starProjection hsot x
    rw [_root_.ContinuousLinearMap.adjoint_id, _root_.ContinuousLinearMap.id_apply]
    refine hpt.congr fun s ↦ ?_
    have hsa : (∑ i ∈ s, (H i).starProjection).adjoint = ∑ i ∈ s, (H i).starProjection :=
      Submodule.isSelfAdjoint_sum_starProjection hH s
    rw [hsa]
  have h := TauCeti.NuclearOperator.tendsto_compRight_of_tendsto_sot_adjoint T
    (B := fun s : Finset ι ↦ ∑ i ∈ s, (H i).starProjection)
    (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall (Submodule.norm_sum_starProjection_le hH)⟩ hsot_adj
  rw [show T.compRight (_root_.ContinuousLinearMap.id 𝕜 E) = T from
    TauCeti.OperatorGauge.Carrier.ext (by simp)] at h
  exact hasSum_carrier_of_tendsto_sum h fun s ↦ by
    simp only [TauCeti.NuclearOperator.toContinuousLinearMap_compRight, comp_sum_clm]

/-- Left-composition convergence `P_i T → T` in `TauCeti.NuclearOperator 𝕜 E E` along a nonempty
monotone directed exhaustion with dense union. -/
public theorem tendsto_compLeft_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    (T : TauCeti.NuclearOperator 𝕜 E E) :
    Tendsto (fun i ↦ T.compLeft (H i).starProjection) atTop (𝓝 T) := by
  have h := TauCeti.NuclearOperator.tendsto_compLeft_of_tendsto_sot T
    (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
    (sot_starProjection_of_monotone_dense hmono hdense)
  have hlim : T.compLeft (_root_.ContinuousLinearMap.id 𝕜 E) = T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp
  rwa [hlim] at h

/-- Right-composition convergence `T P_i → T` in `TauCeti.NuclearOperator 𝕜 E E` along a nonempty
monotone directed exhaustion with dense union. -/
public theorem tendsto_compRight_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    (T : TauCeti.NuclearOperator 𝕜 E E) :
    Tendsto (fun i ↦ T.compRight (H i).starProjection) atTop (𝓝 T) := by
  have h := TauCeti.NuclearOperator.tendsto_compRight_of_tendsto_sot_adjoint T
    (B := fun i ↦ (H i).starProjection) (B₀ := _root_.ContinuousLinearMap.id 𝕜 E)
    ⟨1, Eventually.of_forall fun i ↦ (H i).starProjection_norm_le⟩
    (sot_adjoint_starProjection_of_monotone_dense hmono hdense)
  have hlim : T.compRight (_root_.ContinuousLinearMap.id 𝕜 E) = T := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp
  rwa [hlim] at h

/-- Two-sided convergence `P_i T P_i → T` in `TauCeti.NuclearOperator 𝕜 E E` along a nonempty
monotone directed exhaustion with dense union. -/
public theorem tendsto_compLeft_compRight_starProjection_of_monotone_dense
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hmono : Monotone H) (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E))
    (T : TauCeti.NuclearOperator 𝕜 E E) :
    Tendsto (fun i ↦ (T.compRight (H i).starProjection).compLeft (H i).starProjection)
      atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT_fin : T.toContinuousLinearMap.nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top (𝕜 := 𝕜)).mp T.toContinuousLinearMap_mem
  have h := by
    open _root_.PaperLib.ContinuousLinearMap in
    exact tendsto_nuclearENorm_toReal_starProjection_comp_starProjection_sub_zero_of_monotone
      hmono hdense hT_fin
  refine h.congr fun i ↦ ?_
  rw [TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.NuclearOperator.toContinuousLinearMap_compLeft,
    TauCeti.NuclearOperator.toContinuousLinearMap_compRight,
    TauCeti.nuclearGauge_eq_nuclearENorm]

end NuclearOperator

end CarrierProjectionConvergence

section NonVacuity

private theorem geometricHalfNNSeq_antitone :
    Antitone (fun j : ℕ ↦ ((1 / 2 : ℝ≥0) ^ (j + 1))) := fun i j hij ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)

/-- Non-vacuity check on `ℓ²(ℕ, ℂ)` exhibiting an infinite-rank nuclear operator, pairwise
orthogonal one-dimensional subspaces, and monotone finite-dimensional exhaustions jointly
satisfying the convergence and trace-decomposition theorems with trace `1`. -/
example :
    ∃ (T : TauCeti.NuclearOperator ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ))
      (H V : ℕ → Submodule ℂ ℓ^2(ℕ, ℂ))
      (_ : ∀ n, (H n).HasOrthogonalProjection)
      (_ : ∀ n, (V n).HasOrthogonalProjection),
      (∀ n, T.toContinuousLinearMap.singularValue n = (1 / 2 : ℝ≥0) ^ (n + 1)) ∧
      (∀ n, H n ≠ ⊥) ∧
      (Pairwise fun i j ↦ H i ⟂ H j) ∧
      Dense ((⨆ n, H n : Submodule ℂ ℓ^2(ℕ, ℂ)) : Set ℓ^2(ℕ, ℂ)) ∧
      Monotone V ∧
      Dense ((⨆ n, V n : Submodule ℂ ℓ^2(ℕ, ℂ)) : Set ℓ^2(ℕ, ℂ)) ∧
      HasSum (fun n ↦ T.compLeft (H n).starProjection) T ∧
      Tendsto (fun n ↦ T.compLeft (V n).starProjection) atTop (𝓝 T) ∧
      Tendsto (fun n ↦ T.compRight (V n).starProjection) atTop (𝓝 T) ∧
      T.toContinuousLinearMap.operatorTrace = 1 ∧
      (∀ n, ((H n).starProjection ∘L T.toContinuousLinearMap).operatorTrace =
        (1 / 2 : ℂ) ^ (n + 1)) ∧
      HasSum (fun n ↦ ((H n).starProjection ∘L T.toContinuousLinearMap).operatorTrace) 1 := by
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hb_eq (n : ℕ) : b n = lp.single 2 n (1 : ℂ) := by
    rw [← b.repr_symm_single n]
    rfl
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ geometricHalfNNSeq_antitone
  let T₀ : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hsing (n : ℕ) : T₀.singularValue n = (1 / 2 : ℝ≥0) ^ (n + 1) :=
    lp.singularValue_diagonalCLM_ofAntitone geometricHalfNNSeq_antitone n
  have hT₀_summ : Summable T₀.singularValue := by
    rw [← NNReal.summable_coe]
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) := hgeom.mul_right _
    exact hmul.congr fun n ↦ by
      rw [hsing n]
      push_cast
      rw [pow_succ]
  have hT₀_fin : T₀.nuclearENorm < ∞ :=
    lt_top_iff_ne_top.mpr ((T₀.nuclearENorm_ne_top_iff_summable).mpr hT₀_summ)
  have hT₀_nuc : T₀ ∈ TauCeti.nuclearOperators ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top (𝕜 := ℂ)).mpr hT₀_fin
  let T : TauCeti.NuclearOperator ℂ ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) := TauCeti.NuclearOperator.mk' hT₀_nuc
  have hT_coe : T.toContinuousLinearMap = T₀ :=
    TauCeti.NuclearOperator.toContinuousLinearMap_mk' hT₀_nuc
  let H : ℕ → Submodule ℂ ℓ^2(ℕ, ℂ) := fun n ↦ Submodule.span ℂ ({b n} : Set ℓ^2(ℕ, ℂ))
  have hH_fin (n : ℕ) : FiniteDimensional ℂ (H n) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton (b n))
  have hH_proj : ∀ n, (H n).HasOrthogonalProjection := fun n ↦ inferInstance
  have hH_ne : ∀ n, H n ≠ ⊥ := fun n hbot ↦ by
    have hmem : b n ∈ H n := Submodule.subset_span (Set.mem_singleton (b n))
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm : ‖b n‖ = 1 := b.orthonormal.1 n
    rw [hmem, norm_zero] at hnorm
    norm_num at hnorm
  have hH_ortho : Pairwise fun i j ↦ H i ⟂ H j := by
    intro i j hij
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hH_iSup : (⨆ n, H n) = Submodule.span ℂ (Set.range b) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ Submodule.span_mono ?_
      exact Set.singleton_subset_iff.mpr ⟨n, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact le_iSup H n (Submodule.subset_span (Set.mem_singleton (b n)))
  have hH_dense : Dense ((⨆ n, H n : Submodule ℂ ℓ^2(ℕ, ℂ)) : Set ℓ^2(ℕ, ℂ)) := by
    rw [hH_iSup, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  let V : ℕ → Submodule ℂ ℓ^2(ℕ, ℂ) := fun n ↦ ⨆ m ∈ Finset.range (n + 1), H m
  have hV_proj : ∀ n, (V n).HasOrthogonalProjection := fun n ↦
    Submodule.hasOrthogonalProjection_biSup_finset hH_ortho (Finset.range (n + 1))
  have hV_mono : Monotone V := fun i j hij ↦
    iSup₂_le fun m hm ↦ le_biSup H (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.add_le_add_right hij 1)))
  have hV_iSup : (⨆ n, V n) = ⨆ n, H n := by
    refine le_antisymm (iSup_le fun n ↦ iSup₂_le fun m _ ↦ le_iSup H m) ?_
    exact iSup_le fun m ↦ le_trans (le_biSup H (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      (le_iSup V m)
  have hV_dense : Dense ((⨆ n, V n : Submodule ℂ ℓ^2(ℕ, ℂ)) : Set ℓ^2(ℕ, ℂ)) := by
    rw [hV_iSup]
    exact hH_dense
  have hT₀_apply (n : ℕ) : T₀ (b n) = ((1 / 2 : ℂ) ^ (n + 1)) • b n := by
    ext k
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.diagonalCLM_apply, hb_eq n,
      lp.single_apply]
    by_cases hkn : k = n
    · subst hkn
      simp [d, lp.ofAntitone_apply]
    · simp [hkn]
  have hH_proj_self (n : ℕ) : (H n).starProjection (b n) = b n :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton (b n)))
  have hH_proj_ne {n m : ℕ} (hnm : m ≠ n) : (H n).starProjection (b m) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (H n)).mpr <|
      (hH_ortho hnm.symm).symm (Submodule.subset_span (Set.mem_singleton (b m)))
  have hT₀_mem_tc :
      T₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
    (TauCeti.mem_nuclearOperators_iff_mem_traceClass (𝕜 := ℂ)).mp hT₀_nuc
  have hT₀_tr : T₀.operatorTrace = 1 := by
    rw [← _root_.ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      hT₀_mem_tc b]
    have hdiag : (fun n : ℕ ↦ ⟪b n, T₀ (b n)⟫_ℂ) = fun n : ℕ ↦ (1 / 2 : ℂ) ^ (n + 1) := by
      ext n
      rw [hT₀_apply n, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
      simp
    rw [hdiag]
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) (1 - (1 / 2 : ℂ))⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by norm_num)
    have hgeom1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℂ) ^ (n + 1)) 1 := by
      have hmul := hgeom.mul_right (1 / 2 : ℂ)
      have hval : (1 - (1 / 2 : ℂ))⁻¹ * (1 / 2 : ℂ) = 1 := by norm_num
      rw [hval] at hmul
      exact hmul.congr_fun fun n ↦ (pow_succ (1 / 2 : ℂ) n).symm
    exact hgeom1.tsum_eq
  have hP_tr (n : ℕ) : ((H n).starProjection ∘L T₀).operatorTrace = (1 / 2 : ℂ) ^ (n + 1) := by
    have hmem : (H n).starProjection ∘L T₀ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
      _root_.ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT₀_fin _
    rw [← _root_.ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
    rw [tsum_eq_single n]
    · rw [_root_.ContinuousLinearMap.comp_apply, hT₀_apply n, map_smul, hH_proj_self n,
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
      simp
    · intro m hmn
      rw [_root_.ContinuousLinearMap.comp_apply, hT₀_apply m, map_smul, hH_proj_ne hmn, smul_zero,
        inner_zero_right]
  have hsot_H := (Submodule.tendsto_sum_starProjection_sot_iff_dense hH_ortho).mpr hH_dense
  have hhasSum_T := NuclearOperator.hasSum_compLeft_starProjection hH_ortho hsot_H T
  have htend_L :=
    NuclearOperator.tendsto_compLeft_starProjection_of_monotone_dense hV_mono hV_dense T
  have htend_R :=
    NuclearOperator.tendsto_compRight_starProjection_of_monotone_dense hV_mono hV_dense T
  have hhasSum_tr :=
    ContinuousLinearMap.hasSum_operatorTrace_starProjection_comp hH_ortho hsot_H hT₀_fin
  rw [hT₀_tr] at hhasSum_tr
  refine ⟨T, H, V, hH_proj, hV_proj, ?_, hH_ne, hH_ortho, hH_dense, hV_mono, hV_dense,
    hhasSum_T, htend_L, htend_R, ?_, ?_, ?_⟩
  · simpa only [hT_coe] using hsing
  · simpa only [hT_coe] using hT₀_tr
  · simpa only [hT_coe] using hP_tr
  · simpa only [hT_coe] using hhasSum_tr

end NonVacuity

end PaperLib
